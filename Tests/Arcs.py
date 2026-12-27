"""Run after lake env lean --run Tests/Arcs.lean DIR."""
import io
from pathlib import Path
import subprocess
import sys

from PIL import Image

root = Path(sys.argv[1])
# NE, NW, SW, SE in mathematical coordinates.
for name, expected in [('minor', '1000'), ('reverse', '1000'), ('major', '0111'),
                       ('reflected', '0001'), ('half', '1100'), ('zero', '0000')]:
    svg = root / (name + '.svg')
    if name != 'zero':
        assert ' A ' in svg.read_text()
    color = subprocess.check_output(['rsvg-convert', str(svg)])
    for backend, src in [('native', root / (name + '.png')), ('svg', io.BytesIO(color))]:
        frame = Image.open(src).convert('L')
        assert frame.size == (200, 200)
        hits = ''.join('1' if frame.getpixel(p) < 128 else '0'
                       for p in [(135, 65), (65, 65), (65, 135), (135, 135)])
        assert hits == expected, (backend, name, hits)
print('Arc quadrants passed for both native and SVG rendering')
