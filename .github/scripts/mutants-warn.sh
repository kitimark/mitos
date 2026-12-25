#!/usr/bin/env bash
# A warning job, not a gate: for each core/Mitos/Impl file a pull request changes, generate
# candidate mutants with a fixed seed, judge the first $cap of them with the runner, and write
# the outcome to the job summary. A candidate that SURVIVED is a mutation the approved proofs do
# not catch: the job warns in an annotation and the summary and still exits 0. Nothing needs this
# job, and ci.yml may not hide a failure with continue-on-error (gate's CiShape check), so a
# warning is how it reports.
# Usage: mutants-warn.sh <base-ref>
set -euo pipefail
cd "$(dirname "$0")/../.."
base=${1:?usage: mutants-warn.sh <base-ref>}
cap=${MUTANTS_WARN_CAP:-12}
seed=0
summary=${GITHUB_STEP_SUMMARY:-/dev/null}
work=${RUNNER_TEMP:-/tmp}/mutants-warn

mapfile -t files < <(git diff --name-only --no-renames "origin/$base...HEAD" -- 'core/Mitos/Impl/*.lean')
if [ "${#files[@]}" -eq 0 ]; then
  echo "No core/Mitos/Impl file changed, so no candidate is generated." | tee -a "$summary"
  exit 0
fi

lake --dir eval/mutants build --wfail
rm -rf "$work"
survived=0
{
  echo "### Generated mutants (warning only: fixed seed $seed, first $cap candidates per file)"
  echo
  echo "| file | candidates | judged | caught by proofs | ill-typed (UNBOUND) | SURVIVED |"
  echo "|---|---|---|---|---|---|"
} >> "$summary"
for f in "${files[@]}"; do
  [ -f "$f" ] || continue
  # The contract that this file's proofs answer.
  case $f in
    core/Mitos/Impl/JsonText.lean | core/Mitos/Impl/JsonText/*) contract=json ;;
    core/Mitos/Impl/Query.lean) contract=response ;;
    core/Mitos/Impl/Snapshot.lean) contract=snapshot ;;
    core/Mitos/Impl/Respond.lean | core/Mitos/Impl/Respond/*) contract=query ;;
    core/Mitos/Impl/Modules.lean | core/Mitos/Impl/Modules/*) contract=modules ;;
    *) contract=rules ;;
  esac
  dir="$work/$(basename "$f" .lean)"
  total=$(lake --dir eval/mutants exe mitos-mutants --generate "$f" --out "$dir" | sed -n 's/^generate [^:]*: [0-9]* candidates, \([0-9]*\) usable.*/\1/p')
  rm -rf "$dir"
  lake --dir eval/mutants exe mitos-mutants --generate "$f" --seed "$seed" --limit "$cap" --out "$dir" > /dev/null
  mapfile -t ids < <(ls "$dir")
  log="$work/$(basename "$f" .lean).log"
  timeout 1500 lake --dir eval/mutants exe mitos-mutants --contract "$contract" --cases-dir "$dir" "${ids[@]}" > "$log" 2>&1 || true
  rows=$(awk -v ids="${ids[*]}" 'BEGIN { n = split(ids, a, " "); for (i = 1; i <= n; i++) want[a[i]] = 1 } ($1 in want) { print }' "$log")
  judged=$(printf '%s\n' "$rows" | grep -c . || true)
  caught=$(printf '%s\n' "$rows" | grep -c 'REJECTED' || true)
  unbound=$(printf '%s\n' "$rows" | grep -c 'UNBOUND' || true)
  surv=$(printf '%s\n' "$rows" | grep -c 'SURVIVED' || true)
  survived=$((survived + surv))
  echo "| \`$f\` | ${total:-?} | $judged | $caught | $unbound | $surv |" >> "$summary"
  if [ "$surv" -gt 0 ]; then
    {
      echo
      echo "Survivors in \`$f\` (the approved proofs accept these mutants; each folder is a manifest in the same format as eval/mutants/cases):"
      printf '%s\n' "$rows" | grep 'SURVIVED' | awk '{print "- `" $1 "`"}'
      for id in $(printf '%s\n' "$rows" | grep 'SURVIVED' | awk '{print $1}'); do
        echo "  - $(grep '^why=' "$dir/$id/mutant")"
      done
    } >> "$summary"
  fi
done
if [ "$survived" -gt 0 ]; then
  echo "::warning::$survived generated mutant(s) survive the approved proofs; see the job summary"
fi
