# Scheduling and cameras

For a two-second animation at 25 fps, Ink samples 50 frames. Should frame 50 show the endpoint? Choose `.once` if it must, or `.loop` if the next frame will be the start again.

## Sampling

The player and writers share `Animation.plan`. The player materializes the frames
with `prepare`; writers evaluate them as needed. Shared framing of functional
animations takes a bounds pass first. Storyboards build an explicit timeline. For a function, the number of
frames is duration × fps rounded up, with equal dwell times. Both must be
positive. A single frame samples zero (a one-frame storyboard clip uses its final state). For N > 1, `.once` samples i/(N−1),
`.loop` (default) samples i/N, and `.pingPong` spends one cycle going out and
back without repeating the turn. Odd counts give the return one extra interval.
Timelines use their own durations; ping-pong appends the interior in reverse.
Their displayed t is normalized by frame index, not dwell time.

## Framing

The default `.auto` fits sampled geometry once, except that a scene with
explicit bounds or non-unit zoom keeps its own camera. Choose `.shared`
to override those settings and lock every frame to the same fit. Arc fitting
uses endpoints and the cardinal extrema on the selected arc. The projected
arc warning allows a relative squared-radius error of one part per million;
`CircularArc.Valid` remains exact. Camera fitting is not
a containment proof. Use `camera := .fixed ((-3,-2),(3,2))` for known bounds,
`.animated boxes` for a moving window, or `.perFrame` to respect each scene's
own settings. Other Drawable values use their own canvas. Give marks stable
`.ref` values for tracking, not indices. Inspection is player-only.
Animated SVG fits the largest frame dimensions, including sheets and panels.
If any cue has a caption, exports reserve a 28 px footer throughout.
Set `captions := false` to omit it. Native export uses the [bundled vector face](pages.md)
for mixed-case captions, Greek and common math symbols.

## Export timing

GIF timing is in
centiseconds; 25 fps works well. Unequal holds are rounded cumulatively to
video frames. The default `.preserveDuration` may skip short observations
(at least one frame in total). With `.once`, the last observation gets the
last tick even if its duration rounds to zero. Choosing
`quantization := .preserveObservations` keeps
at least one frame per observation and can extend the video. MP4 stores one cycle, not a loop flag.

[Animation](animation.md) · [Docs index](README.md)
