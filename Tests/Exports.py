"""Run after lake env lean --run Tests/Exports.lean DIR, passing the same DIR."""
import io
from pathlib import Path
import subprocess
import sys
import xml.etree.ElementTree as ET

from PIL import Image

root = Path(sys.argv[1])
ET.register_namespace('', 'http://www.w3.org/2000/svg')
sweep = root / 'sweep.svg'
assert sweep.stat().st_size < 2_000_000
groups = ET.parse(sweep).getroot()
assert len(groups) == 100
for i, group in enumerate(groups):
    png = subprocess.check_output(['rsvg-convert'], input=ET.tostring(group[1]))
    assert Image.open(io.BytesIO(png)).convert('L').getextrema()[0] < 128, i

sheet = ET.parse(root / 'sheet.svg').getroot()
assert sheet.get('viewBox') == '0 0 752 421'
assert sheet.get('width') == '752' and sheet.get('height') == '421'
assert ET.parse(root / 'panels.svg').getroot().get('viewBox') == sheet.get('viewBox')
silent = ET.parse(root / 'silent.svg').getroot()
assert silent.get('height') == '360' and 'A & B' not in ''.join(silent.itertext())
native = Image.open(root / 'native.png').convert('L')
assert native.getpixel((0, 0)) == 0 and native.getextrema()[1] == 255
story = ET.parse(root / 'story.svg').getroot()
assert 'A & B' in ''.join(story.itertext())


def footer(frame, visible):
    assert frame.size == (360, 388)
    dark = frame.convert('L').crop((0, 360, 360, 388)).getextrema()[0]
    assert (dark < 128) == visible, dark


gif = Image.open(root / 'story.gif')
video = subprocess.check_output(['ffmpeg', '-v', 'error', '-i', str(root / 'story.mp4'),
                                 '-pix_fmt', 'gray', '-f', 'rawvideo', '-'])
n = 360 * 388
assert len(video) == 2 * n
for i in range(2):
    for folder in ('color', 'native'):
        footer(Image.open(root / folder / f'{i}.png'), bool(i))
    gif.seek(i)
    footer(gif, bool(i))
    footer(Image.frombytes('L', (360, 388), video[i*n:(i+1)*n]), bool(i))
print('100 visible sweep frames; sheet, paper and caption checks passed')

svg = ET.parse(root / 'mixed.svg').getroot()
assert svg.get('viewBox') == '0 0 100 100' and len(svg) == 2
mixed = Image.open(root / 'mixed.gif')
assert mixed.size == (100, 100) and mixed.n_frames == 2
video = subprocess.check_output(['ffmpeg', '-v', 'error', '-i', str(root / 'mixed.mp4'),
                                 '-pix_fmt', 'gray', '-f', 'rawvideo', '-'])
assert len(video) == 20000
for i, expected in enumerate([(5, 30, 35, 60), (30, 5, 60, 35)]):
    mixed.seek(i)
    png = subprocess.check_output(['rsvg-convert'], input=ET.tostring(svg[i][1]))
    for frame in (Image.open(io.BytesIO(png)).convert('L'), mixed.convert('L'), Image.frombytes('L', (100, 100), video[i*10000:(i+1)*10000])):
        box = frame.point(lambda v: 255 if v < 128 else 0).getbbox()
        assert box and all(abs(x-y) <= 1 for x, y in zip(box, expected)), box
print('Mixed-size SVG/GIF/MP4 retained both round strokes and the short final state')
