//! Write-ahead persistent XMSS leaf counter store.
//!
//! Ensures an XMSS key never reuses a one-time WOTS+ leaf across process restarts:
//! [`FileLeafStore::reserve_leaf`] atomically writes, `sync_all`s, and renames
//! the incremented counter (plus parent directory `sync_all`) *before* returning
//! the reserved leaf index to the caller.
//!
//! Binary format (`b"MPXMSS01"`):
//! - `magic: [u8; 8]` (`b"MPXMSS01"`)
//! - `producer: u64` (LE)
//! - `count: u64` (LE)
//! - `count` entries sorted by `key_index`, each 56 bytes:
//!   - `key_index: u64` (LE)
//!   - `next_leaf: u64` (LE)
//!   - `max_leaves: u64` (LE)
//!   - `pk_digest: [u64; 4]` (4 x 8 B LE; another XMSS pk under the same
//!     `key_index` is refused. The same pk under a second `key_index` gets a second
//!     counter, so never install one XMSS key under two indices)
//! - `mac: [u64; 4]` (32 B LE unkeyed Poseidon checksum over all preceding fields;
//!   detects corruption, not tampering)

use std::cell::RefCell;
use std::collections::BTreeMap;
use std::ffi::OsString;
use std::fs::{File, OpenOptions};
use std::io::{Read, Seek, SeekFrom, Write};
use std::path::{Path, PathBuf};
use std::sync::Arc;

use anyhow::{bail, ensure, Context, Result};
use plonky2::field::types::{Field, PrimeField64};
use plonky2::hash::poseidon::PoseidonHash;
use plonky2::plonk::config::Hasher;

use crate::types::F;
use crate::xmss;

const MAGIC: &[u8; 8] = b"MPXMSS01";
const MAGIC_U64: u64 = u64::from_le_bytes(*MAGIC);
const HEADER_LEN: usize = 24;
const ENTRY_LEN: usize = 56;
const MAC_LEN: usize = 32;

/// Compute a 4-limb canonical Poseidon digest of an XMSS public key `[pk_seed, pk_root]`.
pub fn pk_digest(pk: &[F]) -> [u64; 4] {
    let d = PoseidonHash::hash_no_pad(pk).elements;
    [
        d[0].to_canonical_u64(),
        d[1].to_canonical_u64(),
        d[2].to_canonical_u64(),
        d[3].to_canonical_u64(),
    ]
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Entry {
    next_leaf: u64,
    max_leaves: u64,
    pk_digest: [u64; 4],
}

fn push_u64_halves(elems: &mut Vec<F>, x: u64) {
    elems.push(F::from_canonical_u64(x & 0xffff_ffff));
    elems.push(F::from_canonical_u64(x >> 32));
}

fn compute_mac(producer: u64, entries: &BTreeMap<u64, Entry>) -> [u64; 4] {
    let mut elems = Vec::with_capacity(6 + entries.len() * 14);
    push_u64_halves(&mut elems, MAGIC_U64);
    push_u64_halves(&mut elems, producer);
    push_u64_halves(&mut elems, entries.len() as u64);
    for (&ki, e) in entries {
        push_u64_halves(&mut elems, ki);
        push_u64_halves(&mut elems, e.next_leaf);
        push_u64_halves(&mut elems, e.max_leaves);
        for &limb in &e.pk_digest {
            push_u64_halves(&mut elems, limb);
        }
    }
    let d = PoseidonHash::hash_no_pad(&elems).elements;
    [
        d[0].to_canonical_u64(),
        d[1].to_canonical_u64(),
        d[2].to_canonical_u64(),
        d[3].to_canonical_u64(),
    ]
}

fn read_u64_le(bytes: &[u8], off: usize) -> u64 {
    let mut arr = [0u8; 8];
    arr.copy_from_slice(&bytes[off..off + 8]);
    u64::from_le_bytes(arr)
}

fn encode_state(producer: u64, entries: &BTreeMap<u64, Entry>) -> Vec<u8> {
    let mut buf = Vec::with_capacity(HEADER_LEN + entries.len() * ENTRY_LEN + MAC_LEN);
    buf.extend_from_slice(MAGIC);
    buf.extend_from_slice(&producer.to_le_bytes());
    buf.extend_from_slice(&(entries.len() as u64).to_le_bytes());
    for (&ki, e) in entries {
        buf.extend_from_slice(&ki.to_le_bytes());
        buf.extend_from_slice(&e.next_leaf.to_le_bytes());
        buf.extend_from_slice(&e.max_leaves.to_le_bytes());
        for &limb in &e.pk_digest {
            buf.extend_from_slice(&limb.to_le_bytes());
        }
    }
    let mac = compute_mac(producer, entries);
    for limb in mac {
        buf.extend_from_slice(&limb.to_le_bytes());
    }
    buf
}

fn decode_state(expected_producer: u64, bytes: &[u8]) -> Result<BTreeMap<u64, Entry>> {
    ensure!(
        bytes.len() >= HEADER_LEN + MAC_LEN,
        "xmss leaf state file truncated ({} bytes)",
        bytes.len()
    );
    ensure!(&bytes[0..8] == MAGIC, "invalid xmss leaf state magic");
    let producer = read_u64_le(bytes, 8);
    ensure!(
        producer == expected_producer,
        "xmss leaf state producer mismatch: expected {expected_producer}, found {producer}"
    );
    let count = read_u64_le(bytes, 16) as usize;
    let expected_len = HEADER_LEN
        .checked_add(count.checked_mul(ENTRY_LEN).context("count overflow")?)
        .and_then(|x| x.checked_add(MAC_LEN))
        .context("length overflow")?;
    ensure!(
        bytes.len() == expected_len,
        "xmss leaf state length mismatch: expected {expected_len}, found {}",
        bytes.len()
    );

    let mut entries = BTreeMap::new();
    let mut off = HEADER_LEN;
    for _ in 0..count {
        let ki = read_u64_le(bytes, off);
        let next_leaf = read_u64_le(bytes, off + 8);
        let max_leaves = read_u64_le(bytes, off + 16);
        let pk_digest = [
            read_u64_le(bytes, off + 24),
            read_u64_le(bytes, off + 32),
            read_u64_le(bytes, off + 40),
            read_u64_le(bytes, off + 48),
        ];
        ensure!(
            next_leaf <= max_leaves,
            "corrupted leaf counter for key_index {ki}: next_leaf {next_leaf} > max_leaves {max_leaves}"
        );
        ensure!(
            entries
                .insert(
                    ki,
                    Entry {
                        next_leaf,
                        max_leaves,
                        pk_digest,
                    }
                )
                .is_none(),
            "duplicate key_index {ki} in leaf state"
        );
        off += ENTRY_LEN;
    }

    let got_mac = [
        read_u64_le(bytes, off),
        read_u64_le(bytes, off + 8),
        read_u64_le(bytes, off + 16),
        read_u64_le(bytes, off + 24),
    ];
    let expected_mac = compute_mac(producer, &entries);
    ensure!(
        got_mac == expected_mac,
        "xmss leaf state checksum verification failed (corrupted state)"
    );
    Ok(entries)
}

fn suffixed_path(path: &Path, suffix: &str) -> PathBuf {
    let mut os: OsString = path.as_os_str().to_os_string();
    os.push(suffix);
    PathBuf::from(os)
}

/// The locked sidecar file. Unlocks explicitly on drop, because a child process
/// being spawned holds a copy of the descriptor until it calls `exec`. Only the
/// process that took the lock unlocks it, so a forked child cannot release it.
struct LockGuard {
    file: File,
    pid: u32,
}

impl Drop for LockGuard {
    fn drop(&mut self) {
        if std::process::id() == self.pid {
            let _ = self.file.unlock();
        }
    }
}

/// Write-ahead persistent leaf-counter store backed by a single self-verifying file.
///
/// Holds an OS exclusive lock (`File::try_lock`) on the open sidecar file
/// `<path>.lock` for its lifetime so two signer instances (in the same process
/// or across processes) cannot open the same state file concurrently. The OS
/// automatically releases the lock when the store is dropped or the process
/// exits or crashes; `<path>.lock` stays on disk and never blocks a later open.
///
/// A symlink as the last path component is refused; do not hard-link or copy
/// the state file.
///
/// Never delete or replace `<path>.lock`: it never needs cleaning up, and
/// removing it while a signer runs lets a second signer open the same state and
/// reuse leaves. Never delete the state file itself: that restarts at leaf 0 and
/// reuses leaves.
pub struct FileLeafStore {
    path: PathBuf,
    lock: LockGuard,
    producer: u64,
    entries: RefCell<BTreeMap<u64, Entry>>,
}

impl FileLeafStore {
    /// Open or initialize a persistent leaf counter store for `producer` at `path`.
    ///
    /// Returns an error if the parent directory is missing/unwritable, if `path`
    /// is a symlink (it would get its own lock and counter), if another
    /// `FileLeafStore` already holds the OS lock on `<path>.lock`, or if an
    /// existing state file fails magic/producer/checksum verification.
    pub fn open(path: impl AsRef<Path>, producer: u64) -> Result<Arc<Self>> {
        let raw = path.as_ref();
        let name = raw.file_name().context("leaf store path has no file name")?;
        let parent = raw
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or_else(|| Path::new("."));
        let path = parent
            .canonicalize()
            .with_context(|| format!("resolve leaf store directory {}", parent.display()))?
            .join(name);
        if let Ok(m) = std::fs::symlink_metadata(&path) {
            ensure!(
                !m.file_type().is_symlink(),
                "leaf store {} is a symlink; open the real file",
                path.display()
            );
        }
        let lock_path = suffixed_path(&path, ".lock");
        let lock_file = OpenOptions::new()
            .read(true)
            .write(true)
            .create(true)
            .truncate(false)
            .open(&lock_path)
            .with_context(|| format!("open leaf store lock {}", lock_path.display()))?;
        lock_file
            .try_lock()
            .map_err(|e| anyhow::anyhow!("acquire exclusive leaf store lock {}: {e}", lock_path.display()))?;
        let mut lock = LockGuard {
            file: lock_file,
            pid: std::process::id(),
        };
        let _ = lock.file.set_len(0);
        let _ = lock.file.seek(SeekFrom::Start(0));
        let _ = writeln!(lock.file, "pid={}", lock.pid);
        let _ = lock.file.sync_all();

        let entries = match File::open(&path) {
            Ok(mut f) => {
                let mut bytes = Vec::new();
                f.read_to_end(&mut bytes)?;
                decode_state(producer, &bytes)?
            }
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => BTreeMap::new(),
            Err(e) => return Err(e).with_context(|| format!("open leaf store {}", path.display())),
        };

        Ok(Arc::new(Self {
            path,
            lock,
            producer,
            entries: RefCell::new(entries),
        }))
    }

    pub fn path(&self) -> &Path {
        &self.path
    }

    pub fn producer(&self) -> u64 {
        self.producer
    }

    /// Return the next unreserved leaf index for `key_index` (0 if never used).
    pub fn peek_next_leaf(&self, key_index: u64) -> u64 {
        self.entries
            .borrow()
            .get(&key_index)
            .map(|e| e.next_leaf)
            .unwrap_or(0)
    }

    /// Verify that if `key_index` already has persisted state, it belongs to
    /// `pk_dig` and `max_leaves`.
    pub fn verify_key_binding(&self, key_index: u64, max_leaves: u64, pk_dig: [u64; 4]) -> Result<()> {
        let entries = self.entries.borrow();
        if let Some(existing) = entries.get(&key_index) {
            ensure!(
                existing.pk_digest == pk_dig,
                "XMSS public key mismatch for producer {} key_index {}",
                self.producer,
                key_index
            );
            ensure!(
                existing.max_leaves == max_leaves,
                "XMSS max_leaves mismatch for producer {} key_index {}: stored {}, got {}",
                self.producer,
                key_index,
                existing.max_leaves,
                max_leaves
            );
        }
        Ok(())
    }

    /// Atomically reserve and persist the next unused leaf for `(key_index, pk_dig)`
    /// BEFORE any signature is generated.
    pub fn reserve_leaf(&self, key_index: u64, max_leaves: u64, pk_dig: [u64; 4]) -> Result<u64> {
        // A forked child has its own copy of the counter, so it could reuse the parent's leaves.
        ensure!(
            std::process::id() == self.lock.pid,
            "leaf store was opened by another process; open it again after a fork"
        );
        let mut entries = self.entries.borrow_mut();
        let mut staged = entries.clone();
        let entry = staged.entry(key_index).or_insert(Entry {
            next_leaf: 0,
            max_leaves,
            pk_digest: pk_dig,
        });
        ensure!(
            entry.pk_digest == pk_dig,
            "XMSS public key mismatch for producer {} key_index {}",
            self.producer,
            key_index
        );
        ensure!(
            entry.max_leaves == max_leaves,
            "XMSS max_leaves mismatch for producer {} key_index {}",
            self.producer,
            key_index
        );
        ensure!(
            entry.next_leaf < max_leaves,
            "XMSS key leaves exhausted for producer {} at key index {} (max {} leaves; key must be rotated)",
            self.producer,
            key_index,
            max_leaves
        );

        let leaf = entry.next_leaf;
        entry.next_leaf += 1;

        let encoded = encode_state(self.producer, &staged);
        let tmp_path = suffixed_path(&self.path, &format!(".tmp.{}", std::process::id()));
        let persist_res: Result<()> = (|| {
            let mut tmp = OpenOptions::new()
                .write(true)
                .create(true)
                .truncate(true)
                .open(&tmp_path)
                .with_context(|| format!("create temp leaf store {}", tmp_path.display()))?;
            tmp.write_all(&encoded)?;
            tmp.sync_all()?;
            drop(tmp);
            std::fs::rename(&tmp_path, &self.path)?;
            let parent = self
                .path
                .parent()
                .filter(|p| !p.as_os_str().is_empty())
                .unwrap_or_else(|| Path::new("."));
            let dir = File::open(parent)?;
            dir.sync_all()?;
            Ok(())
        })();

        if let Err(e) = persist_res {
            let _ = std::fs::remove_file(&tmp_path);
            bail!("persist XMSS leaf counter before signing failed: {e:#}");
        }

        *entries = staged;
        Ok(leaf)
    }
}

/// An XMSS signing key coupled to a persistent [`FileLeafStore`]: it is
/// structurally impossible to sign without first durably advancing the counter.
pub struct StatefulXmssKey {
    key: xmss::Key,
    key_index: u64,
    pk_dig: [u64; 4],
    store: Arc<FileLeafStore>,
}

impl StatefulXmssKey {
    pub fn new(key: xmss::Key, key_index: u64, store: Arc<FileLeafStore>) -> Result<Self> {
        let pk_dig = pk_digest(&key.public_key());
        let max_leaves = 1u64 << key.p.sub_h;
        store.verify_key_binding(key_index, max_leaves, pk_dig)?;
        Ok(Self {
            key,
            key_index,
            pk_dig,
            store,
        })
    }

    pub fn public_key(&self) -> Vec<F> {
        self.key.public_key()
    }

    pub fn params(&self) -> &crate::sphincs::Params {
        &self.key.p
    }

    pub fn key_index(&self) -> u64 {
        self.key_index
    }

    /// Reserve the next unused leaf durably on disk, then produce the XMSS signature.
    pub fn sign(&self, digest: &[F; 4]) -> Result<xmss::Sig> {
        let max_leaves = 1u64 << self.key.p.sub_h;
        let leaf = self
            .store
            .reserve_leaf(self.key_index, max_leaves, self.pk_dig)?;
        Ok(self.key.sign(digest, leaf))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::sphincs::Params;
    use std::sync::atomic::{AtomicU64, Ordering};

    static SEQ: AtomicU64 = AtomicU64::new(0);

    fn temp_dir(tag: &str) -> PathBuf {
        let n = SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "molt_petit_leaf_store_{}_{}_{}",
            tag,
            std::process::id(),
            n
        ));
        std::fs::create_dir_all(&dir).unwrap();
        dir
    }

    fn msg(i: u64) -> [F; 4] {
        PoseidonHash::hash_no_pad(&[F::from_canonical_u64(i), F::from_canonical_u64(77)]).elements
    }

    #[test]
    fn leaf_store_persists_across_restart() {
        let dir = temp_dir("persist");
        let path = dir.join("leaves.bin");
        let p = Params::xmss("t", 2, 3);
        let pk;
        let mut sigs = Vec::new();
        {
            let store = FileLeafStore::open(&path, 2).unwrap();
            let sk = StatefulXmssKey::new(xmss::Key::keygen(p.clone(), 42), 0, store).unwrap();
            pk = sk.public_key();
            for i in 0..3u64 {
                let s = sk.sign(&msg(i)).unwrap();
                assert_eq!(s.leaf, i);
                sigs.push(s);
            }
        }
        {
            let store = FileLeafStore::open(&path, 2).unwrap();
            assert_eq!(store.peek_next_leaf(0), 3);
            let sk = StatefulXmssKey::new(xmss::Key::keygen(p.clone(), 42), 0, store).unwrap();
            for i in 3..5u64 {
                let s = sk.sign(&msg(i)).unwrap();
                assert_eq!(s.leaf, i);
                sigs.push(s);
            }
        }
        for (i, s) in sigs.iter().enumerate() {
            assert!(xmss::verify(&pk, &msg(i as u64), s, &p));
        }
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn leaf_store_exhaustion_refuses_after_restart() {
        let dir = temp_dir("exhaust");
        let path = dir.join("leaves.bin");
        let p = Params::xmss("t", 2, 3); // 8 leaves
        {
            let store = FileLeafStore::open(&path, 0).unwrap();
            let sk = StatefulXmssKey::new(xmss::Key::keygen(p.clone(), 100), 1, store).unwrap();
            for i in 0..5u64 {
                assert_eq!(sk.sign(&msg(i)).unwrap().leaf, i);
            }
        }
        {
            let store = FileLeafStore::open(&path, 0).unwrap();
            let sk = StatefulXmssKey::new(xmss::Key::keygen(p.clone(), 100), 1, store.clone()).unwrap();
            for i in 5..8u64 {
                assert_eq!(sk.sign(&msg(i)).unwrap().leaf, i);
            }
            assert!(sk.sign(&msg(8)).is_err(), "exhausted XMSS key must error");
            assert_eq!(store.peek_next_leaf(1), 8);
        }
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn leaf_store_rejects_corrupted_file() {
        let dir = temp_dir("corrupt");
        let path = dir.join("leaves.bin");
        let p = Params::xmss("t", 2, 3);
        {
            let store = FileLeafStore::open(&path, 1).unwrap();
            let sk = StatefulXmssKey::new(xmss::Key::keygen(p.clone(), 7), 0, store).unwrap();
            assert_eq!(sk.sign(&msg(0)).unwrap().leaf, 0);
        }
        let mut bytes = std::fs::read(&path).unwrap();
        let last = bytes.len() - 1;
        bytes[last] ^= 0x01;
        std::fs::write(&path, &bytes).unwrap();
        assert!(
            FileLeafStore::open(&path, 1).is_err(),
            "corrupted leaf state file must fail instead of resetting to 0"
        );
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn leaf_store_rejects_pk_mismatch() {
        let dir = temp_dir("pk_mismatch");
        let path = dir.join("leaves.bin");
        let p = Params::xmss("t", 2, 3);
        {
            let store = FileLeafStore::open(&path, 0).unwrap();
            let sk = StatefulXmssKey::new(xmss::Key::keygen(p.clone(), 111), 0, store).unwrap();
            let _ = sk.sign(&msg(0)).unwrap();
        }
        let store = FileLeafStore::open(&path, 0).unwrap();
        let other_key = xmss::Key::keygen(p, 222);
        assert!(
            StatefulXmssKey::new(other_key, 0, store).is_err(),
            "mismatched XMSS key must be rejected against persisted counter"
        );
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn leaf_store_unwritable_path_fails_before_signing() {
        let dir = temp_dir("unwritable");
        let bogus = dir.join("nonexistent_subdir").join("leaves.bin");
        assert!(FileLeafStore::open(&bogus, 0).is_err());
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn leaf_store_concurrent_open_rejected() {
        let dir = temp_dir("concurrent");
        let path = dir.join("leaves.bin");
        let _s1 = FileLeafStore::open(&path, 0).unwrap();
        assert!(
            FileLeafStore::open(&path, 0).is_err(),
            "second concurrent FileLeafStore on same path must be rejected"
        );
        drop(_s1);
        assert!(
            FileLeafStore::open(&path, 0).is_ok(),
            "reopening after lock drop succeeds"
        );
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn leaf_store_stale_lock_file_allows_open() {
        let dir = temp_dir("stale_lock");
        let path = dir.join("leaves.bin");
        let lock_path = suffixed_path(&path, ".lock");
        std::fs::write(&lock_path, b"pid=999999\n").unwrap();

        let store = FileLeafStore::open(&path, 0).expect("stale lock file must not block open");
        assert!(
            FileLeafStore::open(&path, 0).is_err(),
            "live lock must still block a concurrent second open"
        );
        drop(store);
        assert!(lock_path.exists(), "lock file must not be unlinked on drop");
        assert!(
            FileLeafStore::open(&path, 0).is_ok(),
            "reopen after drop must succeed with lock file still present"
        );
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn leaf_store_failed_open_releases_lock() {
        let dir = temp_dir("failed_open");
        let path = dir.join("leaves.bin");
        std::fs::write(&path, b"corrupt-state").unwrap();

        assert!(FileLeafStore::open(&path, 0).is_err());
        // Fix state by removing the corrupt file; if the failed open leaked a lock,
        // a subsequent open would fail.
        std::fs::remove_file(&path).unwrap();
        assert!(
            FileLeafStore::open(&path, 0).is_ok(),
            "failed open must release the exclusive lock"
        );
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[cfg(unix)]
    #[test]
    fn leaf_store_refuses_symlinked_state_file() {
        let dir = temp_dir("symlink");
        let path = dir.join("leaves.bin");
        let alias = dir.join("alias.bin");
        std::os::unix::fs::symlink(&path, &alias).unwrap();
        // Dangling link: must not start a new counter at leaf 0.
        let err = FileLeafStore::open(&alias, 0).err().unwrap();
        assert!(err.to_string().contains("is a symlink"), "{err}");

        let store = FileLeafStore::open(&path, 0).unwrap();
        assert_eq!(store.reserve_leaf(0, 8, [1, 2, 3, 4]).unwrap(), 0);
        let err = FileLeafStore::open(&alias, 0).err().unwrap();
        assert!(err.to_string().contains("is a symlink"), "{err}");
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn reserve_leaf_refuses_in_another_process() {
        let dir = temp_dir("fork");
        let mut store = FileLeafStore::open(dir.join("leaves.bin"), 0).unwrap();
        let pk = [1, 2, 3, 4];
        assert_eq!(store.reserve_leaf(0, 8, pk).unwrap(), 0);
        // Stand in for a forked child: the process id differs from the one that opened the store.
        let own = store.lock.pid;
        std::sync::Arc::get_mut(&mut store).unwrap().lock.pid = own.wrapping_add(1);
        let res = store.reserve_leaf(0, 8, pk);
        std::sync::Arc::get_mut(&mut store).unwrap().lock.pid = own;
        let err = res.err().unwrap();
        assert!(err.to_string().contains("another process"), "{err}");
        assert_eq!(store.reserve_leaf(0, 8, pk).unwrap(), 1);
        drop(store);
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn leaf_store_sigkill_releases_lock_and_preserves_counter() {
        use std::io::{BufRead, BufReader};
        use std::process::{Command, Stdio};

        if let Some(child_path) = std::env::var_os("MOLT_LEAF_LOCK_CHILD_PATH") {
            let store = FileLeafStore::open(PathBuf::from(child_path), 0).unwrap();
            let p = Params::xmss("t", 2, 3);
            let sk = StatefulXmssKey::new(xmss::Key::keygen(p, 4242), 0, store).unwrap();
            assert_eq!(sk.sign(&msg(0)).unwrap().leaf, 0);
            assert_eq!(sk.sign(&msg(1)).unwrap().leaf, 1);
            // With one test thread, libtest prints "test ... " without a newline first.
            println!("\nREADY");
            std::io::stdout().flush().unwrap();
            // Bounded, so a parent that missed READY or died leaves no process behind.
            std::thread::sleep(std::time::Duration::from_secs(60));
            std::process::exit(2);
        }

        let dir = temp_dir("sigkill");
        let path = dir.join("leaves.bin");
        let exe = std::env::current_exe().unwrap();
        let mut child = Command::new(exe)
            .args([
                "--exact",
                "leaf_store::tests::leaf_store_sigkill_releases_lock_and_preserves_counter",
                "--nocapture",
            ])
            .env("MOLT_LEAF_LOCK_CHILD_PATH", &path)
            .stdout(Stdio::piped())
            .spawn()
            .unwrap();

        let stdout = child.stdout.take().unwrap();
        let mut reader = BufReader::new(stdout);
        let mut ready = false;
        let mut line = String::new();
        while reader.read_line(&mut line).unwrap() > 0 {
            if line.trim() == "READY" {
                ready = true;
                break;
            }
            line.clear();
        }
        // Stop the child before any assertion, so a failure leaves no process behind.
        let second_open_refused = FileLeafStore::open(&path, 0).is_err();
        child.kill().unwrap();
        let status = child.wait().unwrap();
        assert!(ready, "child process never signaled READY");
        assert!(
            second_open_refused,
            "second open from parent process must fail while child holds lock"
        );
        assert!(!status.success(), "child should exit via SIGKILL");

        let store =
            FileLeafStore::open(&path, 0).expect("open after child SIGKILL must succeed");
        assert_eq!(store.peek_next_leaf(0), 2);
        let p = Params::xmss("t", 2, 3);
        let sk = StatefulXmssKey::new(xmss::Key::keygen(p.clone(), 4242), 0, store).unwrap();
        let s2 = sk.sign(&msg(2)).unwrap();
        assert_eq!(s2.leaf, 2, "leaf counter must resume after persisted value");
        assert!(xmss::verify(&sk.public_key(), &msg(2), &s2, &p));

        let _ = std::fs::remove_dir_all(&dir);
    }
}
