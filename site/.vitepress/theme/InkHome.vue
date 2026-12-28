<script setup lang="ts">
import { computed, ref, onUnmounted } from 'vue'
import { withBase } from 'vitepress'
import bisector from '../../content/assets/bisector.gif'
import casteljau from '../../content/assets/casteljau.gif'
import leaf from '../../content/assets/leaf.svg'

const drawings = [
  [bisector, 'Bisector', 'Intersect two circles'],
  [casteljau, 'Casteljau', 'Trace a Bézier curve'],
  [leaf, 'Leaf', 'Reflect a leaf'],
]

// Browser illustration, not the parameterization used by Animation.followArc.
// Keep P off the endpoints where the triangle would degenerate.
const degrees = ref(55)
const angle = computed(() => degrees.value * Math.PI / 180)
const x = computed(() => 240 + 190 * Math.cos(angle.value))
const y = computed(() => 240 - 190 * Math.sin(angle.value))
const playing = ref(false)
let frame = 0
function stop() {
  playing.value = false
  cancelAnimationFrame(frame)
}
function toggle() {
  if (playing.value) return stop()
  playing.value = true
  const start = performance.now()
  const phase = Math.acos((degrees.value - 90) / 80)
  function tick(now: number) {
    degrees.value = 90 + 80 * Math.cos(phase + (now - start) / 1600)
    frame = requestAnimationFrame(tick)
  }
  frame = requestAnimationFrame(tick)
}
onUnmounted(stop)
function drag(e: PointerEvent) {
  const svg = e.currentTarget as SVGSVGElement
  if (e.type === 'pointerdown') {
    stop()
    svg.setPointerCapture(e.pointerId)
  }
  if (!svg.hasPointerCapture(e.pointerId)) return
  const p = new DOMPoint(e.clientX, e.clientY).matrixTransform(svg.getScreenCTM()!.inverse())
  const a = Math.atan2(Math.max(0, 240 - p.y), p.x - 240)
  degrees.value = Math.min(170, Math.max(10, a * 180 / Math.PI))
}
</script>

<template>
  <div class="folio">
    <section class="opening">
      <div>
        <small>Mathematics in Lean 4</small>
        <h1>Draw it. Move it.<br><em>Prove it.</em></h1>
        <p>Ink lets you draw a figure, animate it, and prove what stays true between frames using the same Lean definitions.</p>
        <div class="actions">
          <a class="start" :href="withBase('/install.html')">Get started →</a>
          <a :href="withBase('/gallery.html')">Browse the gallery</a>
        </div>
      </div>
      <figure>
        <svg viewBox="0 0 480 284" @pointerdown="drag" @pointermove="drag"
             role="img" aria-label="P moves on a semicircle with diameter AB. The angle APB stays at 90 degrees.">
          <path d="M50 240 A190 190 0 0 1 430 240 Z" fill="none" stroke="currentColor" stroke-opacity=".5" stroke-width="1.5"/>
          <path :d="'M50 240 L'+x+' '+y+' L430 240'" stroke="var(--blue)" stroke-width="3" fill="var(--blue)" fill-opacity=".055"/>
          <g :transform="'translate('+x+' '+y+')'">
            <path d="M0 16 H16 V0" :transform="'rotate('+(90-degrees/2)+')'" stroke="var(--red)" stroke-width="2" fill="none"/>
            <circle r="17" fill="var(--red)" opacity=".15"/>
            <circle r="8" fill="var(--red)"/>
            <text y="-23" fill="var(--red)">P</text>
          </g>
          <g fill="currentColor">
            <circle cx="50" cy="240" r="5"/><circle cx="430" cy="240" r="5"/>
            <text x="50" y="270">A</text><text x="430" y="270">B</text>
          </g>
        </svg>
        <div class="controls">
          <button @click="toggle">{{ playing ? 'Pause' : 'Play' }}</button>
          <input type="range" min="10" max="170" step="1" :value="degrees" aria-label="Position of P along the arc"
                 @input="stop(); degrees = Number(($event.target as HTMLInputElement).value)">
          <span>∠APB = 90°</span>
        </div>
        <figcaption>Drag P along the arc. <a :href="withBase('/examples/Diameter.html')">See the Lean proof ↗</a></figcaption>
      </figure>
    </section>
    <section class="studies">
      <small>From the gallery</small>
      <div>
        <a v-for="[image, file, title] in drawings" :key="file" :href="withBase('/examples/'+file+'.html')">
          <img :src="image" alt="">
          {{ title }} ↗
        </a>
      </div>
    </section>
  </div>
</template>
