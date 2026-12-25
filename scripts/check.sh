#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
lake build
lake test
cli=.lake/build/bin/alaya
for f in fixtures/*.json; do
  name=$(basename "$f" .json)
  "$cli" emit "$name" | diff -u "$f" -
  case "$name" in
    bad-map|unbound) continue ;;
    *) "$cli" check "$f" ;;
  esac
done
reject() {
  local actual code
  code=0
  actual=$("$cli" check "fixtures/$1.json" 2>&1) || code=$?
  [[ "$code" == 1 && "$actual" == "$2" ]] || {
    echo "unexpected rejection for $1 ($code): $actual" >&2
    exit 1
  }
}
reject bad-map 'type: expected List Nat, got List Bool'
reject unbound 'scope: unbound variable #0'
[[ $("$cli" normalize fixtures/binders.json) == '["alaya/1",0,["lam",["con","Nat",[]],["lam",["con","Nat",[]],["var",1]]]]' ]]
echo "All fixture checks passed."
