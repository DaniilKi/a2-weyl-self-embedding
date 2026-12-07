#!/usr/bin/env bash
# Kernel replay of the 201 cubic-chain modules with `leanchecker` (NON-fresh mode), in ORDER.txt order.
#
# What non-fresh mode does: for module M, leanchecker reads build/M.olean, loads M's imports from their
# .olean files (Mathlib, algebraicAnalysis, ... and the earlier chain modules), then sends every constant
# stored in M.olean through the Lean kernel again (Lean.Kernel.Environment.replay) on top of that
# environment. It re-checks M's own declarations; it does NOT re-check the imported declarations, which
# are trusted as they stand in their .olean files. Because the 201 chain modules are each replayed here,
# every chain declaration is kernel-checked once; Mathlib/algebraicAnalysis/Lean core are not.
#
# Resource rules (same as claude/papers/hardening/tools/leanrun.sh, which can only run `lake env lean`
# and so cannot run leanchecker itself): one gate lock slot from the shared lock folder, >= 6 GB free RAM
# before each start, 2 h timeout per module. Stricter than the gate: before each module the script waits
# until NO other lean/lake/leanchecker/lean4lean/nanoda process is running, so exactly one runs at a time.
# Never calls lean or lake; writes only under logs/ of this folder; reads build/*.olean.
#
# Usage: bash kernel_replay.sh            (resumable: modules already PASS in the status file are skipped)
#
# Shipped copy (7 December 2026): the three absolute paths of the working copy that produced
# KERNEL_REPLAY_RECEIPT_2026-12-07.txt (Lean bin folder, packages folder of the project build.ps1 was run
# against, shared lock folder of the research workspace) are replaced by the environment variables
# LEAN_BIN_DIR (required), PACKAGES_DIR and LOCKROOT below; nothing else differs. Git Bash on Windows.
set -u
HERE="$(cd "$(dirname "$0")" && pwd)"
HEREW="$(cd "$HERE" && pwd -W)"
BIN="${LEAN_BIN_DIR:?set LEAN_BIN_DIR to the bin folder of the Lean 4.35.0-rc3 toolchain}"
CHECKER="$BIN/leanchecker.exe"
PK="${PACKAGES_DIR:-$HEREW/../../../../lean/.lake/packages}"   # .lake/packages of the project build.ps1 was run against (default: the repository's lean/ folder, as in build.ps1)
LOCKROOT="${LOCKROOT:-$HERE/logs/.locks}"   # lock slots shared with other Lean jobs
OUTDIR="$HERE/logs/kernel_replay"
STATUS="$OUTDIR/status.tsv"
mkdir -p "$OUTDIR" "$LOCKROOT"; touch "$STATUS"

# LEAN_PATH exactly as build.ps1 builds it: build/ first, then every package with a built lib dir.
LP="$HEREW/build"
for d in "$PK"/*/; do p="${d%/}/.lake/build/lib/lean"; [ -d "$p" ] && LP="$LP;$p"; done
export LEAN_PATH="$LP"

free_gb() { powershell -NoProfile -Command "[math]::Floor((Get-CimInstance Win32_OperatingSystem).FreePhysicalMemory/1MB)" 2>/dev/null | tr -d '\r'; }
others() { powershell -NoProfile -Command "@(Get-Process | Where-Object { \$_.ProcessName -match '^(lean|lake|leanchecker|leanchecker-paranoid|lean4lean|leanexport|nanoda_bin)\$' }).Count" 2>/dev/null | tr -d '\r'; }

echo "kernel_replay: start $(date -u '+%F %T') UTC"
echo "kernel_replay: binary leanchecker.exe sha256 $(sha256sum "$CHECKER" | cut -c1-64)"
echo "kernel_replay: toolchain $("$BIN/lean.exe" --version | tr -d '\r')"
echo "kernel_replay: mode non-fresh (leanchecker --verbose <Module>, one module per process)"
echo "kernel_replay: LEAN_PATH entries: build $(echo "$LP" | tr ';' '\n' | sed 1d | sed 's#.*/packages/\([^/]*\)/.*#\1#' | tr '\n' ' ')"
# Fingerprint of what is replayed: sha256 of each olean in ORDER.txt order, and of that list.
mapfile -t MODS < <(tr -d '\r' < "$HERE/ORDER.txt" | sed '/^[[:space:]]*$/d')
N=${#MODS[@]}
: > "$OUTDIR/oleans_sha256_before.txt"
for m in "${MODS[@]}"; do printf "%s  %s.olean\n" "$(sha256sum "$HERE/build/$m.olean" | cut -c1-64)" "$m" >> "$OUTDIR/oleans_sha256_before.txt"; done
echo "kernel_replay: $N modules; sha256 of the olean list $(sha256sum "$OUTDIR/oleans_sha256_before.txt" | cut -c1-64)"

T0=$(date +%s); i=0; fail=0
for m in "${MODS[@]}"; do
  i=$((i+1))
  if awk -F'\t' -v m="$m" '$1==m && $2=="PASS"{f=1} END{exit !f}' "$STATUS"; then
    echo "[$i/$N] $m SKIP (PASS in an earlier run)"; continue; fi
  # exactly one Lean-family process at a time
  w=0; while :; do c=$(others); c=${c:-1}; [ "$c" -eq 0 ] && break; [ $((w % 300)) -eq 0 ] && echo "  waiting: $c other lean-family process(es) running"; sleep 30; w=$((w+30)); done
  slot=""
  while [ -z "$slot" ]; do
    for k in 1 2 3 4 5 6; do d="$LOCKROOT/slot$k"
      if [ -d "$d" ] && [ -n "$(find "$d" -maxdepth 0 -mmin +30 2>/dev/null)" ]; then rm -rf "$d"; fi
      if mkdir "$d" 2>/dev/null; then slot="$d"; echo "$$ leanchecker $m" > "$d/owner"; break; fi
    done
    [ -z "$slot" ] && sleep 15
  done
  while :; do f=$(free_gb); f=${f:-0}; [ "$f" -ge 6 ] && break; sleep 20; touch "$slot"; done
  ( while sleep 300; do touch "$slot" 2>/dev/null || exit 0; done ) & toucher=$!
  t=$(date +%s)
  timeout 7200 "$CHECKER" --verbose "$m" > "$OUTDIR/$m.out" 2>&1
  rc=$?
  kill $toucher 2>/dev/null; wait $toucher 2>/dev/null
  rm -rf "$slot"
  s=$(( $(date +%s) - t ))
  # PASS = exit 0 and the only output is the verbose "replaying <M>" line
  extra=$(grep -v -x "replaying $m" "$OUTDIR/$m.out" | tr -d '\r' | sed '/^$/d' | wc -l)
  if [ $rc -eq 0 ] && [ "$extra" -eq 0 ]; then r=PASS; else r=FAIL; fail=$((fail+1)); fi
  printf "%s\t%s\t%s\t%s\t%s\n" "$m" "$r" "$rc" "$s" "$(date -u '+%F %T')" >> "$STATUS"
  echo "[$i/$N] $m $r rc=$rc ${s}s free_at_start=${f}GB"
  if [ "$r" = FAIL ]; then echo "  output:"; sed 's/^/    /' "$OUTDIR/$m.out" | head -20; break; fi
done

: > "$OUTDIR/oleans_sha256_after.txt"
for m in "${MODS[@]}"; do printf "%s  %s.olean\n" "$(sha256sum "$HERE/build/$m.olean" | cut -c1-64)" "$m" >> "$OUTDIR/oleans_sha256_after.txt"; done
same=no; cmp -s "$OUTDIR/oleans_sha256_before.txt" "$OUTDIR/oleans_sha256_after.txt" && same=yes
npass=$(awk -F'\t' '$2=="PASS"{print $1}' "$STATUS" | sort -u | wc -l)
echo "kernel_replay: end $(date -u '+%F %T') UTC; this run $(( $(date +%s) - T0 ))s; oleans unchanged during run: $same"
echo "kernel_replay: modules PASS $npass of $N; failures this run $fail"
if [ "$npass" -eq "$N" ] && [ "$fail" -eq 0 ] && [ "$same" = yes ]; then echo "RESULT: PASS"; exit 0; else echo "RESULT: FAIL"; exit 1; fi
