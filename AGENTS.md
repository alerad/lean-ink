For AI context, select `Ink/` for library sources. Skip the generated tables
`assets/fonts/dejavu/sans.txt` and `assets/fonts/dejavu/kern.txt` unless
debugging glyph data. Keep both tracked: Lean embeds them at build time.
See `Ink/Graphics/Text/Vector.lean` for the reader and `scripts/font.py`
for the generator.
