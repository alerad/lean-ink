#!/usr/bin/env bash
set -euo pipefail

# Include examples and tests, even declarations never used by Ink.
if git grep -nE -w 'sorry|admit|sorryAx|axiom' -- '*.lean'; then
  echo "Remove proof placeholders and axiom declarations (including mentions in Lean comments)." >&2
  exit 1
else
  status=$?
  if [[ $status != 1 ]]; then exit "$status"; fi
fi
python3 Tests/Imports.py
lake exe cache get
lake build
git diff --exit-code -- lake-manifest.json lean-toolchain lakefile.toml
lake env lean scripts/Audit.lean
for file in Tests/*.lean; do lake env lean "$file"; done
python3 Tests/Docs.py
for suite in Arcs Exports; do
  lake env lean --run "Tests/$suite.lean" "out/$suite"
  /usr/bin/python3 "Tests/$suite.py" "out/$suite"
done
