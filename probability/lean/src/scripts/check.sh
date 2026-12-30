#!/usr/bin/env bash
# check.sh — build the current checkout and report, per module: build status, sorry count,
# and the axioms of every theorem (standard = propext, Classical.choice, Quot.sound).
# Usage: scripts/check.sh [Module ...]   (default: every DynadLean/*.lean)
set -u
cd "$(dirname "$0")/.."
mods=("$@"); if [ ${#mods[@]} -eq 0 ]; then mods=($(ls DynadLean/*.lean | sed 's#DynadLean/##; s#\.lean$##')); fi
echo "HEAD $(git rev-parse --short HEAD) on $(git branch --show-current)  ($(date -u +%FT%TZ))"
lake build > /tmp/check_build.log 2>&1; rc=$?
echo "full build exit $rc"; [ $rc -ne 0 ] && grep -A4 "error:" /tmp/check_build.log | head -40
for m in "${mods[@]}"; do
  f="DynadLean/$m.lean"; [ -f "$f" ] || { echo "$m: no such file"; continue; }
  # count `sorry` outside comments (headers say "no sorry"; that is not a sorry)
  s=$(python3 -c 'import re,sys;t=open(sys.argv[1]).read();t=re.sub(r"/-.*?-/","",t,flags=re.S);t=re.sub(r"--[^\n]*","",t);print(len(re.findall(r"\bsorry\b",t)))' "$f")
  thms=$(grep -oE '^(theorem|lemma) [A-Za-z0-9_'"'"'.]+' "$f" | awk '{print $2}')
  ns=$(grep -oE '^namespace [A-Za-z0-9_.]+' "$f" | head -1 | awk '{print $2}')
  tmp=$(mktemp /tmp/axXXXX.lean); { echo "import DynadLean.$m"; for t in $thms; do echo "#print axioms ${ns:+$ns.}$t"; done; } > "$tmp"
  nonstd=$(lake env lean "$tmp" 2>&1 | grep "depends on axioms" | grep -vE "\[(propext|Classical.choice|Quot.sound)(, (propext|Classical.choice|Quot.sound))*\]" | grep -v "\[\]" | sed 's/^/    /')
  printf '%-28s sorry=%s theorems=%s %s\n' "$m" "$s" "$(echo $thms | wc -w | tr -d ' ')" "${nonstd:+NON-STANDARD AXIOMS:}"
  [ -n "$nonstd" ] && echo "$nonstd"
  rm -f "$tmp"
done
