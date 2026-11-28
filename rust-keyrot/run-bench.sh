#!/usr/bin/env bash
# Reproduce the prototype measurements reported in the paper (Table 2 and the
# fold certificate): records the host, builds, runs the tests, then runs both
# benchmarks REPS times and writes per-run logs plus a summary of medians.
#
#   rust-keyrot/run-bench.sh [OUT_DIR]
#   env: REPS=3            repetitions of each benchmark
#        THREADS=<cores>   RAYON_NUM_THREADS (default: physical cores)
#        SKIP_TESTS=1      skip `cargo test --release`
#        LOAD_MAX=2        before each benchmark run, wait until the 1-minute
#        SETTLE_MAX=1800   load average is below LOAD_MAX (at most SETTLE_MAX s)
#
# Toolchain: the repository's nix devshell if `nix` is available (pinned),
# else `cargo` on PATH. Run from anywhere; it works inside rust-keyrot/ so
# that .cargo/config.toml (RUSTC_BOOTSTRAP=1, needed by plonky2) applies.
# Measure on an otherwise idle machine. The load average lags by about a
# minute, so each benchmark run first waits for it to settle (this also lets
# our own previous run decay); the value at the start of every run is
# recorded, and a run that started at or above LOAD_MAX is flagged.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
cd "$here"
out=${1:-$here/bench-out/$(date -u +%Y%m%dT%H%M%SZ)}
mkdir -p "$out"
out=$(cd "$out" && pwd)
reps=${REPS:-3}
threads=${THREADS:-$(lscpu -p=core,socket 2>/dev/null | grep -v '^#' | sort -u | wc -l)}
[ "$threads" -ge 1 ] 2>/dev/null || threads=$(nproc)
if command -v nix >/dev/null 2>&1; then tc=(nix develop -c)
elif command -v cargo >/dev/null 2>&1; then tc=()
else echo "need nix or cargo" >&2; exit 1; fi

log() { echo "$*" | tee -a "$out/summary.txt"; }
load() { echo "$1 $(date -u +%FT%TZ) $(cut -d' ' -f1-3 /proc/loadavg)" >> "$out/load.txt"; }
med() { sort -g | awk '{a[NR]=$1} END{if(!NR){print "-";exit}
  print (NR%2)?a[(NR+1)/2]:(a[NR/2]+a[NR/2+1])/2}'; }
mx() { sort -g | tail -1; }
load_max=${LOAD_MAX:-2}; settle_max=${SETTLE_MAX:-1800}; loaded=0
settle() { # wait for load1 < LOAD_MAX, then record the start-of-run line
  local t=0
  while awk -v m="$load_max" '{exit !($1 >= m)}' /proc/loadavg && [ "$t" -lt "$settle_max" ]; do
    sleep 10; t=$((t + 10)); done
  if awk -v m="$load_max" '{exit !($1 >= m)}' /proc/loadavg; then
    loaded=$((loaded + 1)); load "$1 LOADED(waited ${t}s)"; else load "$1 (waited ${t}s)"; fi
}

: > "$out/summary.txt"; : > "$out/load.txt"
log "== host"
log "commit   $(git -C "$here" rev-parse HEAD 2>/dev/null || echo unknown)$(git -C "$here" diff --quiet HEAD -- . 2>/dev/null || echo ' (dirty)')"
log "cpu      $(lscpu 2>/dev/null | sed -n 's/^Model name: *//p' | head -1), $(nproc) hw threads, RAYON_NUM_THREADS=$threads"
log "memory   $(awk '/MemTotal/{printf "%.0f GiB", $2/1048576}' /proc/meminfo)"
log "rustc    $("${tc[@]}" rustc -V 2>/dev/null | tail -1)"

load build-start
"${tc[@]}" cargo build --release --bin bench > "$out/build.log" 2>&1
if [ "${SKIP_TESTS:-0}" != 1 ]; then
  load tests-start
  "${tc[@]}" cargo test --release > "$out/tests.log" 2>&1 || { log "TESTS FAILED (see tests.log)"; exit 1; }
  log "tests    $(grep -E '^test result' "$out/tests.log" | awk '{p+=$4; f+=$6; i+=$8} END{print p" passed, "f" failed, "i" ignored"}')"
fi

bin=$here/target/release/bench   # run through the toolchain wrapper: a nix-linked
for r in $(seq 1 "$reps"); do    # binary may not start outside it
  settle "table2-r$r"; RAYON_NUM_THREADS=$threads "${tc[@]}" "$bin" > "$out/table2-r$r.log" 2>&1
  settle "fold-r$r";   BENCH_FOLD=1 RAYON_NUM_THREADS=$threads "${tc[@]}" "$bin" > "$out/fold-r$r.log" 2>&1
done
load end

t2() { # $1 = label, $2 = awk program printing one number per log
  v=$(for f in "$out"/table2-r*.log; do awk "$2" "$f"; done | med); log "$(printf '%-44s %s' "$1" "$v")"; }
log ""; log "== Table 2 rows (median of $reps runs)"
t2 "validator alone, 8 blocks (ms)"        '/degree 2\^9, build\+PROVE/{match($0,/PROVE [0-9.]+/); print substr($0,RSTART+6,RLENGTH-6)}'
t2 "one signature subproof, PROVE (ms)"    'f2&&/PROVE/{match($0,/PROVE [0-9.]+/); print substr($0,RSTART+6,RLENGTH-6); f2=0} /^2\. One signature SUBPROOF/{f2=1}'
t2 "recursion floor, PROVE (ms)"           'f3&&/PROVE/{match($0,/PROVE [0-9.]+/); print substr($0,RSTART+6,RLENGTH-6); f3=0} /^3\. Verify ONE/{f3=1}'
t2 "certificate, 8 inline (s)"             '/2 sig\/block \(8 total\)/{match($0,/PROVE [0-9.]+/); print substr($0,RSTART+6,RLENGTH-6)}'
t2 "certificate, 8 recursive (s)"          '/secret keys NOT shared\) build\+PROVE/&&!d{match($0,/PROVE [0-9.]+/); print substr($0,RSTART+6,RLENGTH-6); d=1}'
v=$(for f in "$out"/table2-r*.log; do grep 'PARALLEL critical path' "$f" | tail -1 | sed -E 's/.* ([0-9.]+) s$/\1/'; done | med)
log "$(printf '%-44s %s' "2048 subproofs, tree critical path (s)" "$v")"

log ""; log "== fold certificate, unsigned per-block PROVE (s, median of $reps runs)"
for m in "mode 1 (K)" "mode 2 (Sched, era = n)" "mode 3 (Lock)"; do
  v=$(grep -hF "   $m:" "$out"/fold-r*.log | grep 'per block PROVE' | sed -E 's/.*per block PROVE ([0-9.]+) s.*/\1/' | med)
  log "$(printf '%-44s %s' "$m" "$v")"
done
log ""; log "== fold certificate, signed: per-block cost p = sign + subproof + fold step"
log "$(printf '%-40s %5s %9s %9s %9s %9s %9s' scheme/mode steps sign_ms subproof fold_prv p_med p_max)"
grep -h 'FOLD_STEP' "$out"/fold-r*.log | sed -E 's/.*scheme="([^"]*)" mode="([^"]*)".*/\1 | \2/' | sort -u | while read -r key; do
  s=${key%% | *}; m=${key#* | }
  rows=$(grep -hF "scheme=\"$s\" mode=\"$m\"" "$out"/fold-r*.log)
  f() { echo "$rows" | sed -E "s/.* $1=([0-9.]+).*/\1/"; }
  log "$(printf '%-40s %5s %9s %9s %9s %9s %9s' "$s / $m" "$(echo "$rows" | wc -l)" "$(f sign_ms | med)" "$(f subproof_s | med)" "$(f fold_prove_s | med)" "$(f p_meas_s | med)" "$(f p_meas_s | mx)")"
done
log ""; log "== load averages (1/5/15 min) at the start of each run: $out/load.txt"
[ "$loaded" -eq 0 ] || log "WARNING: $loaded benchmark run(s) started with load1 >= $load_max (marked LOADED)"
awk '{print "   "$0}' "$out/load.txt" | tee -a "$out/summary.txt"
