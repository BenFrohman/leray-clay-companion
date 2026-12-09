#!/usr/bin/env bash
# Author: Benjamin Stanley Frohman
# SPDX-License-Identifier: Apache-2.0
# Lean audit for the LerayClay package:
#   1. `lake build` succeeds with no error and no `sorry` warning;
#   2. no `sorry`, custom `axiom`, `native_decide`, `unsafe`, `opaque`, `implemented_by` in the sources;
#   3. `#print axioms` (LerayClay/Audit.lean) lists, for every theorem, only propext,
#      Classical.choice, Quot.sound (or nothing);
#   4. every theorem declared in LerayClay/Symbol.lean appears in the audit.
# Writes lean-audit/audit.txt (raw `#print axioms` output) and lean-audit/summary.txt.
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p lean-audit
fail=0

echo "== lake build =="
lake build 2>&1 | tee lean-audit/lake-build.log
if grep -Eq "declaration uses 'sorry'|error:" lean-audit/lake-build.log; then
  echo "FAIL: lake build reported errors or sorry"; fail=1
fi

echo "== source scan =="
if grep -nE "\bsorry\b|^\s*(private |protected )?axiom\b|native_decide|\bunsafe\b|\bopaque\b|implemented_by" \
     LerayClay.lean LerayClay/Basic.lean LerayClay/Symbol.lean; then
  echo "FAIL: forbidden construct in sources"; fail=1
else
  echo "ok: no sorry / axiom / native_decide / unsafe / opaque / implemented_by"
fi

echo "== axiom audit =="
lake env lean LerayClay/Audit.lean > lean-audit/audit.txt 2>&1 || { echo "FAIL: Audit.lean did not compile"; cat lean-audit/audit.txt; exit 1; }
n_audit=$(grep -c "depends on axioms\|does not depend on any axioms" lean-audit/audit.txt || true)
bad=$(grep "depends on axioms" lean-audit/audit.txt \
      | sed -E 's/.*depends on axioms: \[(.*)\]/\1/' | tr ',' '\n' | sed 's/^ *//' \
      | grep -vxE "propext|Classical.choice|Quot.sound" || true)
if [ -n "$bad" ]; then echo "FAIL: non-standard axioms: $bad"; fail=1; fi
if grep -q "sorryAx" lean-audit/audit.txt; then echo "FAIL: sorryAx in audit"; fail=1; fi

n_thm=$(grep -cE "^theorem " LerayClay/Symbol.lean || true)
if [ "$n_audit" -ne "$n_thm" ]; then
  echo "FAIL: audit lists $n_audit theorems but Symbol.lean declares $n_thm"; fail=1
fi

{
  echo "theorems_declared=$n_thm"
  echo "theorems_audited=$n_audit"
  echo "sorry_count=$(grep -cE '\bsorry\b' LerayClay/Basic.lean LerayClay/Symbol.lean | awk -F: '{s+=$2} END{print s+0}')"
  echo "toolchain=$(cat lean-toolchain)"
} | tee lean-audit/summary.txt

if [ "$fail" -ne 0 ]; then echo "AUDIT FAILED"; exit 1; fi
echo "AUDIT OK: $n_thm theorems, standard axioms only, 0 sorry"
