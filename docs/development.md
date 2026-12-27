# Building and testing Ink

Ink is a standard Lake project on Lean `v4.35.0`. It depends on Mathlib.

```bash
lake exe cache get                 # fetch prebuilt Mathlib
lake build                         # build Ink
lake env lean Tests/Quickstart.lean # check examples and proofs
```

## Regression checks

After the build, check the import boundaries and documentation with Python 3. The docs test checks local file links, compiles all standalone examples and elaborates the Lean snippets in the guides. It typechecks export commands without running the encoders.

```sh
python3 Tests/Imports.py
python3 Tests/Docs.py
for file in Tests/*.lean; do lake env lean "$file" || exit 1; done
```

For pixel comparisons, install Pillow, librsvg and FFmpeg with libx264. See [animation export](animation.md#export) for backend differences.

```sh
lake env lean --run Tests/Arcs.lean out/arcs
python3 Tests/Arcs.py out/arcs
lake env lean --run Tests/Exports.lean out/exports
python3 Tests/Exports.py out/exports
```

The optional `sh Tests/Viewer.sh` fixture runs the widget in Chromium outside Lean. It needs npm and Python Playwright with Chromium installed.

## Regenerate the gallery

Run from the repository root. Each example’s `main` names the output file. GIFs need librsvg and FFmpeg; the other examples need only Lean. The annotated still in the reasoning guide is a separate illustration.

```sh
for name in Diameter Bisector Casteljau Leaf Symmetry SvgProof Time; do
  lake env lean --run "docs/examples/$name.lean" || exit 1
done
lake env lean --run scripts/GenDocsAssets.lean
```

[Docs index](README.md)

## Continuous integration

[Ink CI](../.github/workflows/ci.yml) runs on pushes, pull requests and manual dispatch.
Run `bash scripts/ci.sh` in a Lake checkout with the tools above (the Linux runner
uses system Python for Pillow). The source gate rejects the standalone words
`sorry`, `admit`, `sorryAx` and `axiom` in tracked Lean files, including comments.
[The audit](../scripts/Audit.lean) checks transitive axiom dependencies of all
declarations defined by Ink modules, including private ones. Only `propext`,
`Classical.choice` and `Quot.sound` are allowed. The import test checks that
the root module covers every library file.

[Update Mathlib](../.github/workflows/mathlib.yml) checks stable releases each
Monday at 06:23 UTC or on manual dispatch from main. A newer release must pass
the same checks before a versioned branch is pushed. The workflow tries to open
a PR and includes a manual comparison link in the run summary if Actions cannot
create PRs. Nothing is merged automatically. Failed upgrades leave main unchanged.
