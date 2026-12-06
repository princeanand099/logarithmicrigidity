#!/usr/bin/env bash
set -euo pipefail

echo "=== 1. STATIC HYGIENE CHECK ==="
hygiene_hits=$(grep -rnE '\b(sorry|sorryAx|admit|axiom|opaque|native_decide|unsafe|unsafeCast|implemented_by|extern|partial|skipKernelTC|local instance|ofReduceBool|trustCompiler)\b' \
  LogarithmicRigidity.lean LogarithmicRigidity/ comparator/ChallengeDefs.lean comparator/Solution.lean \
  | grep -vE '^[^:]+:[0-9]+:[[:space:]]*(--|/[-!]|/-)' \
  | grep -vE 'AuditAxioms\.lean' || true)
if [ -n "$hygiene_hits" ]; then
  echo "HYGIENE_CHECK_FAILED:"
  echo "$hygiene_hits"
  exit 1
fi
echo "HYGIENE_CHECK_PASSED (0 forbidden constructs)"

echo "=== 2. LAKE BUILD ==="
lake exe cache get || true
lake build LogarithmicRigidity Solution

echo "=== 3. AXIOM AUDIT ==="
lake env lean LogarithmicRigidity/AuditAxioms.lean

echo "=== 4. COMPARATOR VERIFICATION ==="
lake comparator --paranoid
