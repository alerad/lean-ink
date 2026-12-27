# How to build a diagram around a theorem

**Design brief.** Fix a diameter AB. Move a third point P above it and draw AP and PB. What would convince you the angle at P stays square?

![A triangle changes shape as P moves along a semicircle. Small squares mark the angle at P.](assets/diameter.svg)

Open [Diameter.lean](examples/Diameter.lean) alongside this guide. It is a standalone file. The snippets below isolate decisions in the design.

## 1. Try the simplest motion and break it

A straight tween from A to B gets both endpoints right. Test the middle before you write a theorem. P would be (0, 0). Both arms lie along the diameter and point in opposite directions. Their dot product is −1.

This gives you a small test for any replacement motion. It also tells you that knowing the endpoints alone is insufficient.

## 2. Choose the smallest state that determines the drawing

Only P changes. Store the motion as `Animation (Point ℚ)`. Compute both arms from that one point. If you animate the arms independently, you now owe an extra proof that their tips coincide.

| Decision | Lean object | Reason |
| --- | --- | --- |
| What stays fixed? | `A`, `B`, `upper` | These specify the problem |
| What moves? | `tip : Animation (Point ℚ)` | One time gives one shared point |
| How do we draw it? | `frameAt : Point ℚ → Figure ℚ` | A paused frame is easy to inspect |
| What must hold? | `arms_perpendicular` | A claim about the point used by both arms |

## 3. Translate the picture into an equation

Write P = (x, y). The vectors from P to the endpoints are (−1−x, −y) and (1−x, −y). Their dot product simplifies to

$$
(A-P)\cdot(B-P)=(x+1)(x-1)+y^2=x^2+y^2-1.
$$

The unit circle equation makes the last expression zero. This is the key design decision. **Ask the motion for circle incidence.** You can ignore how Ink computes the next intersection, the speed of travel and the number of frames.

At A or B the equation remains true because a vector vanishes. To claim a geometric right angle, add the hypotheses P ≠ A and P ≠ B. To claim the triangle is above the diameter, you need another fact. Both semicircles satisfy the same equation.

## 4. Find a theorem with the right conclusion

Use Lean to inspect the contracts.

```lean
#check Ink.Animation.followArc_on_circle
#check Ink.Animation.followArc_on
#check Ink.Animation.Always.retime
```

The first theorem gives circle incidence. The second also identifies the selected side of the chord. Choose the first for perpendicularity. Its only geometric obligation is that both endpoints lie on the circle.

In the [complete proof](examples/Diameter.lean), read the tactics as three separate steps.

1. `norm_num` checks the two fixed endpoints once.
2. `followArc_on_circle` gives the equation for an arbitrary time. Unfolding `Circle.On` and `dist2` exposes the sum of squares.
3. `linear_combination h` uses that equation with coefficient 1. The difference between the equations vanishes by polynomial algebra.

You never have to unfold `tip` into the tangent construction.

## 5. Change the animation and predict what survives

Look at the second animation in the diameter example.

```lean
def easedTip := Animation.retime tip Easing.easeIn

#animate (Animation.map frameAt easedTip) with { playback := .pingPong }

example (t : Time) :
    ((easedTip t).x + 1) * ((easedTip t).x - 1) + (easedTip t).y ^ 2 = 0 :=
  arms_perpendicular (Easing.easeIn t)
```

The last line is the payoff. The old theorem accepts **any** time. Feed it the new clock. You don’t need a theorem about squaring to prove perpendicularity.

Now consider a different claim. Does the new clock visit every old time? Over rational time, ½ has no rational square root. This is why a theorem about every observed state can survive a change that loses some states. [Read about swept support](semantics.md).

## 6. Transfer the method

**Exercise.** Replace the unit circle with one centered at (2, 1) and radius 3. Choose the horizontal diameter. Write down the endpoints, the stored squared radius and the new dot product before opening Lean.

<details>
<summary>Solution and next generalization</summary>

Use A = (−1, 1), B = (5, 1) and squared radius 9. The residual is

$$
(x+1)(x-5)+(y-1)^2=(x-2)^2+(y-1)^2-9.
$$

For arbitrary endpoints A and B, set M = (A+B)/2. Expand the identity

$$
(A-P)\cdot(B-P)=\lVert P-M\rVert^2-\lVert A-B\rVert^2/4.
$$

Prove that identity once for an arbitrary point. Then any motion with the right incidence theorem can reuse it.

</details>

For your own construction, start with four questions. What can change independently? What can be derived from it? Which equation would catch a wrong frame? Which theorem supplies that equation for arbitrary time?
