"""Check Ink's import boundaries without building optional frontends."""
from pathlib import Path
import re

root = Path(__file__).resolve().parents[1]
imports = {'.'.join(p.relative_to(root).with_suffix('').parts):
           re.findall(r'^(?:public )?import (\S+)', p.read_text(), re.M)
           for p in (root / 'Ink').rglob('*.lean')}


def check(module, allowed):
    pending, seen = [module], set()
    while pending:
        name = pending.pop()
        if name in seen:
            continue
        seen.add(name)
        if name == 'Ink' or name.startswith('Ink.'):
            assert name in imports, f'Missing module: {name}'
            pending.extend(imports[name])
        assert name.split('.')[0] in {'Lean', 'Std', 'Init'} or any(
            name == path or name.startswith(path + '.') for path in allowed
        ), f'{module} pulls in {name}'
    return seen


graphics = ['Ink.Core', 'Ink.Graphics']
math = ['Mathlib', 'Ink.Core', 'Ink.Geometry', 'Ink.Construction']
check('Ink.Graphics', graphics)
assert 'Ink.Graphics.Raster' not in check('Ink.Graphics.Svg', graphics)
check('Ink.Construction', math)
check('Ink.Motion', ['Mathlib', 'Ink.Motion'])
check('Ink.Animation.Output', math + graphics + ['Ink.Page', 'Ink.Interaction', 'Ink.Figure', 'Ink.Motion', 'Ink.Animation'])

# The axiom audit imports Ink. No source module may sit outside that closure.
imports['Ink'] = re.findall(r'^(?:public )?import (\S+)', (root / 'Ink.lean').read_text(), re.M)
missing = set(imports) - check('Ink', ['Ink', 'Mathlib', 'ProofWidgets'])
assert not missing, f'Modules outside the Ink audit: {sorted(missing)}'
