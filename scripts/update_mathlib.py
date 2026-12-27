"""Select a newer stable Mathlib release and align the Lean and Lake pins."""
from pathlib import Path
import re
import sys
import tomllib


def version(tag):
    if not re.fullmatch(r"v4\.\d+\.\d+", tag):
        raise ValueError(f"Expected a stable Lean 4 release, got {tag!r}")
    return tuple(map(int, tag[1:].split(".")))


def update(tag, toolchain):
    lake = Path("lakefile.toml")
    config = lake.read_text()
    current = next(dep["rev"] for dep in tomllib.loads(config)["require"]
                   if dep["name"] == "mathlib")
    if version(tag) <= version(current):
        return
    if toolchain != f"leanprover/lean4:{tag}":
        raise ValueError(f"Unexpected Mathlib toolchain: {toolchain!r}")
    pin = f'rev = "{current}"'
    if config.count(pin) != 1:
        raise ValueError("Cannot uniquely identify the Mathlib pin")
    lake.write_text(config.replace(pin, f'rev = "{tag}"'))
    Path("lean-toolchain").write_text(toolchain + "\n")
    for path in (Path("README.md"), Path("docs/development.md")):
        path.write_text(path.read_text().replace(current, tag))
    print(tag)


if __name__ == "__main__":
    update(*sys.argv[1:])
