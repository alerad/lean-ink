"""From the project root after lake build: python3 Tests/Docs.py"""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import re
import subprocess
import sys
import tempfile

docs = Path("docs")
examples = docs / "examples"
lean = sys.argv[1:] or ["lake", "env", "lean"]


def check(path):
    print(path, flush=True)
    subprocess.run([*lean, str(path)], check=True)


files = sorted(examples.glob("*.lean"))

front_page = Path("README.md").read_text().split("```lean\n", 1)[1].split("```", 1)[0]


def guide(page, tmp):
    text = page.read_text()
    for link in re.findall(r"\]\(([^)]+)\)", text):
        if "://" not in link:
            path, _, fragment = link.partition("#")
            target = page.parent / path if path else page
            assert target.is_file(), (page, link)
            if fragment and target.suffix == ".md":
                # Simple, unique Markdown headings used in Ink's guides.
                titles = re.findall(r"^#+ (.+)$", target.read_text(), re.M)
                anchors = {re.sub(r"[^\w -]", "", t.lower()).replace(" ", "-") for t in titles}
                assert fragment in anchors, (page, link)
    blocks = re.findall(r"^```lean\n(.*?)^```", text, re.M | re.S)
    if not blocks:
        return
    if page == Path("README.md"):
        assert front_page in (examples / "Diameter.lean").read_text()
    # Most guides build up one example. An import starts a new one.
    groups = [front_page] if page.name == "reasoning.md" else []
    for block in blocks:
        if block.startswith("import "):
            groups.append("")
        elif page.name == "recipes.md":
            groups.append((examples / "First.lean").read_text() + "\n")
        # Typecheck export commands without invoking encoders or writing files.
        groups[-1] += re.sub(r"^#eval write", "#check write", block, flags=re.M) + "\n"
    for i, group in enumerate(groups):
        path = Path(tmp) / f"{page.stem.replace('-', '_')}{i}.lean"
        path.write_text(group)
        files.append(path)


with tempfile.TemporaryDirectory(dir=".") as tmp:
    for page in [Path("README.md"), Path("CHANGELOG.md"), *sorted(docs.glob("*.md"))]:
        guide(page, tmp)
    with ThreadPoolExecutor(max_workers=3) as pool:
        list(pool.map(check, files))
