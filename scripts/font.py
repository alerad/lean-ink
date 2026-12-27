"""Regenerate the bundled subset with matplotlib and fonttools."""
from pathlib import Path
import matplotlib
import hashlib, json, math, fontTools
from fontTools.ttLib import TTFont
from fontTools.pens.svgPathPen import SVGPathPen
from fontTools.pens.boundsPen import ControlBoundsPen
from fontTools.pens.transformPen import TransformPen

src = Path(matplotlib.get_data_path()) / 'fonts/ttf'
out = Path(__file__).resolve().parents[1] / 'assets/fonts/dejavu'
license_text = (src / 'LICENSE_DEJAVU').read_text()
(out / 'LICENSE_DEJAVU').write_text(''.join(line.rstrip() + '\n' for line in license_text.splitlines()))
font = TTFont(src / 'DejaVuSans.ttf')
assert (font['head'].unitsPerEm, font['hhea'].ascent, font['hhea'].descent) == (2048,1901,-483)
glyphs = font.getGlyphSet()
chars = {c:n for c,n in font.getBestCmap().items() if 32 <= c <= 383 or
         880 <= c <= 1023 or 8192 <= c <= 8351 or 8448 <= c <= 8527 or 8592 <= c <= 8959 or c == 65533}
with (out / 'sans.txt').open('w') as f:
    for c,n in sorted(chars.items()):
        pen = SVGPathPen(glyphs)
        box = ControlBoundsPen(glyphs)
        for p in (pen,box):
            glyphs[n].draw(TransformPen(p,(1,0,0,-1,0,0)))
        x,y,u,v = box.bounds or (0,0,0,0)
        print(c, glyphs[n].width, math.floor(x), math.floor(y), math.ceil(u), math.ceil(v),
              pen.getCommands(),sep='|',file=f)
ids = {n:c for c,n in chars.items()}
with (out / 'kern.txt').open('w') as f:
    for (a,b),k in sorted(font['kern'].kernTables[0].kernTable.items()):
        if a in ids and b in ids:
            print(ids[a],ids[b],k,sep='|',file=f)

(out / 'provenance.json').write_text(json.dumps({
    'source': 'matplotlib/mpl-data/fonts/ttf/DejaVuSans.ttf',
    'sha256': hashlib.sha256((src / 'DejaVuSans.ttf').read_bytes()).hexdigest(),
    'matplotlib': matplotlib.__version__, 'fonttools': fontTools.__version__,
    'generator': 'python3 scripts/font.py', 'glyphs': len(chars),
    'license': 'LICENSE_DEJAVU'
}, indent=2) + '\n')
