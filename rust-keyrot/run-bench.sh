#!/usr/bin/env bash
# Reproduce the prototype measurements reported in the paper (the benchmark table and the
# fold certificate): records the host, builds, runs the tests, then runs both
# benchmarks REPS times and writes per-run logs plus a summary of medians.
#
#   rust-keyrot/run-bench.sh [OUT_DIR]     (OUT_DIR relative to the caller)
#   env: REPS=3            repetitions of each benchmark (>= 1)
#        THREADS=<cores>   RAYON_NUM_THREADS (default: physical cores)
#        SKIP_TESTS=1      skip `cargo test --release`
#        LOAD_MAX=2        before each benchmark run, wait until the 1-minute
#        SETTLE_MAX=1800   load average is below LOAD_MAX (at most SETTLE_MAX s)
#        BENCH_TC=path     force `cargo` on PATH instead of `nix develop ..#bench`
#
# Toolchain: the repository's lightweight `bench` nix devshell if `nix` is
# available (pinned cargo+rustc, without charon/aeneas), else `cargo` on PATH
# (or BENCH_TC=path). Run from anywhere; it works inside rust-keyrot/ so
# that .cargo/config.toml (RUSTC_BOOTSTRAP=1, needed by plonky2) applies.
# Measure on an otherwise idle machine. The load average lags by about a
# minute, so each benchmark run first waits for it to settle (this also lets
# our own previous run decay). The load at the start and end of every run is
# recorded; a run is flagged if it started at or above LOAD_MAX, or ended at
# or above THREADS + LOAD_MAX (its own worker threads count towards the load).
set -euo pipefail
export LC_ALL=C
here=$(cd "$(dirname "$0")" && pwd)
out=${1:-$here/bench-out/$(date -u +%Y%m%dT%H%M%SZ)}
mkdir -p "$out"
out=$(cd "$out" && pwd)
cd "$here"
reps=${REPS:-3}
case $reps in ''|*[!0-9]*|0*) echo "REPS must be a positive integer" >&2; exit 1;; esac
threads=${THREADS:-$( { lscpu -p=core,socket 2>/dev/null || true; } | awk '!/^#/' | sort -u | wc -l)}
[ "$threads" -ge 1 ] 2>/dev/null || threads=$(nproc)
load_max=${LOAD_MAX:-2}; settle_max=${SETTLE_MAX:-1800}; loaded=0
if [ "${BENCH_TC:-}" = path ]; then
  command -v cargo >/dev/null 2>&1 || { echo "BENCH_TC=path but cargo not on PATH" >&2; exit 1; }
  tc=(env)
elif command -v nix >/dev/null 2>&1; then tc=(nix develop "$here/..#bench" -c)
elif command -v cargo >/dev/null 2>&1; then tc=(env)
else echo "need nix or cargo" >&2; exit 1; fi
# the benchmark selects its mode from these; start from a clean slate
unset BENCH_FOLD BENCH_XMSS BENCH_SIGTABLE BENCH_ES256 BENCH_CORES BENCH_FOLD_BLOCKS

log() { echo "$*" | tee -a "$out/summary.txt"; }
fail() { log "FAILED: $1 (see $2)"; exit 1; }
# one read of /proc/loadavg per record; prints load1 for the caller
load() { local l1 l5 l15 rest; read -r l1 l5 l15 rest < /proc/loadavg
  echo "$1 $(date -u +%FT%TZ) $l1 $l5 $l15" >> "$out/load.txt"; echo "$l1"; }
high() { awk -v a="$1" -v m="${2:-$load_max}" 'BEGIN{exit !(a >= m)}'; }
med() { sort -g | awk '{a[NR]=$1} END{if(!NR){print "-";exit}
  print (NR%2)?a[(NR+1)/2]:(a[NR/2]+a[NR/2+1])/2}'; }
mx() { sort -g | awk 'END{print NR?$1:"-"}'; }
settle() { # wait for load1 < LOAD_MAX (at most SETTLE_MAX s), then record it
  local t=0 l1
  while read -r l1 _ < /proc/loadavg && high "$l1" && [ "$t" -lt "$settle_max" ]; do
    sleep 10; t=$((t + 10)); done
  l1=$(load "$1-start (waited ${t}s)")
  if high "$l1"; then loaded=$((loaded + 1)); echo "$1 start load1=$l1 LOADED" >> "$out/load.txt"; fi
}
ended() { # our own THREADS workers are still in the average: flag only the excess
  local l1 lim; l1=$(load "$1-end"); lim=$(awk -v t="$threads" -v m="$load_max" 'BEGIN{print t + m}')
  if high "$l1" "$lim"; then loaded=$((loaded + 1)); echo "$1 end load1=$l1 >= $lim LOADED" >> "$out/load.txt"; fi; }

: > "$out/summary.txt"; : > "$out/load.txt"
rm -f "$out"/table2-r*.log "$out"/fold-r*.log
log "== host"
log "commit    $(git -C "$here/.." rev-parse HEAD 2>/dev/null || echo unknown)$(git -C "$here/.." diff --quiet HEAD -- rust-keyrot rust 2>/dev/null || echo ' (dirty)')"
log "cpu       $( { lscpu 2>/dev/null || true; } | awk -F': *' '/^Model name:/{print $2; exit}'), $(nproc) hw threads, RAYON_NUM_THREADS=$threads"
log "memory    $(awk '/MemTotal/{printf "%.0f GiB", $2/1048576}' /proc/meminfo)"
log "rustc     $("${tc[@]}" rustc -V 2>/dev/null | tail -1)"
log "RUSTFLAGS ${RUSTFLAGS:-<unset>}"

load build-start > /dev/null
"${tc[@]}" cargo build --release --bin bench > "$out/build.log" 2>&1 || fail "cargo build" build.log
if [ "${SKIP_TESTS:-0}" != 1 ]; then
  load tests-start > /dev/null
  "${tc[@]}" cargo test --release > "$out/tests.log" 2>&1 || fail "cargo test" tests.log
  log "tests     $(awk '/^test result/{p+=$4; f+=$6; i+=$8} END{print p" passed, "f" failed, "i" ignored"}' "$out/tests.log")"
fi

bin=$here/target/release/bench   # run through the toolchain wrapper: a nix-linked
t2logs=(); foldlogs=()           # binary may not start outside it
for r in $(seq 1 "$reps"); do
  settle "table2-r$r"
  RAYON_NUM_THREADS=$threads "${tc[@]}" "$bin" > "$out/table2-r$r.log" 2>&1 || fail "bench (paper table) rep $r" "table2-r$r.log"
  ended "table2-r$r"; t2logs+=("$out/table2-r$r.log")
  settle "fold-r$r"
  BENCH_FOLD=1 RAYON_NUM_THREADS=$threads "${tc[@]}" "$bin" > "$out/fold-r$r.log" 2>&1 || fail "bench (fold) rep $r" "fold-r$r.log"
  ended "fold-r$r"; foldlogs+=("$out/fold-r$r.log")
done

num() { sed -nE "s#$1#\\1#p"; }   # print the captured number of matching lines
row() { log "$(printf '%-44s %s' "$1" "$2")"; }
log ""; log "== paper table rows (median of $reps runs)"
row "validator alone, 8 blocks (ms)" "$(for f in "${t2logs[@]}"; do awk '/^4b\. Verified consensus/{f=1} f&&/build\+PROVE/{match($0,/PROVE [0-9.]+/); print substr($0,RSTART+6,RLENGTH-6); exit}' "$f"; done | med)"
row "one signature subproof, PROVE (ms)" "$(for f in "${t2logs[@]}"; do awk '/^2\. One signature SUBPROOF/{f=1} f&&/PROVE/{match($0,/PROVE [0-9.]+/); print substr($0,RSTART+6,RLENGTH-6); exit}' "$f"; done | med)"
row "recursion floor, PROVE (ms)" "$(for f in "${t2logs[@]}"; do awk '/^3\. Verify ONE/{f=1} f&&/PROVE/{match($0,/PROVE [0-9.]+/); print substr($0,RSTART+6,RLENGTH-6); exit}' "$f"; done | med)"
row "certificate, 8 inline (s)" "$(for f in "${t2logs[@]}"; do num '.*2 sig/block \(8 total\): build\+PROVE ([0-9.]+) s.*' < "$f" | awk 'NR==1'; done | med)"
row "certificate, 8 recursive (s)" "$(for f in "${t2logs[@]}"; do num '.*\(secret keys NOT shared\) build\+PROVE ([0-9.]+) s.*' < "$f" | awk 'NR==1'; done | med)"
row "2048 subproofs, tree critical path (s)" "$(for f in "${t2logs[@]}"; do num '.*PARALLEL critical path.* ([0-9.]+) s$' < "$f" | tail -1; done | med)"

log ""; log "== fold certificate, unsigned per-block PROVE (s, median of $reps runs)"
for m in "mode 1 (K)" "mode 2 (Sched, era = n)" "mode 3 (Lock)"; do
  row "$m" "$(cat "${foldlogs[@]}" | { grep -F "   $m:" || true; } | num '.*per block PROVE ([0-9.]+) s.*' | med)"
done
log ""; log "== fold certificate, signed: per-block cost p = sign + subproof + fold step"
log "$(printf '%-40s %5s %9s %10s %10s %9s %9s' scheme/mode steps sign_ms subproof_s fold_prv_s p_med_s p_max_s)"
steps=$(cat "${foldlogs[@]}" | grep 'FOLD_STEP' || true)
[ -n "$steps" ] || log "(no FOLD_STEP lines)"
echo "$steps" | sed -nE 's/.*scheme="([^"]*)" mode="([^"]*)".*/\1 | \2/p' | sort -u | while read -r key; do
  s=${key%% | *}; m=${key#* | }
  rows=$(echo "$steps" | grep -F "scheme=\"$s\" mode=\"$m\"")
  f() { echo "$rows" | num ".* $1=([0-9.]+).*"; }
  log "$(printf '%-40s %5s %9s %10s %10s %9s %9s' "$s / $m" "$(echo "$rows" | wc -l)" "$(f sign_ms | med)" "$(f subproof_s | med)" "$(f fold_prove_s | med)" "$(f p_meas_s | med)" "$(f p_meas_s | mx)")"
done
log ""; log "== load averages (1/5/15 min) at the start and end of each run: $out/load.txt"
awk '{print "   "$0}' "$out/load.txt" | tee -a "$out/summary.txt"
[ "$loaded" -eq 0 ] || log "WARNING: $loaded benchmark start/end reading(s) marked LOADED (start load1 >= $load_max, or end load1 >= THREADS + $load_max)"
