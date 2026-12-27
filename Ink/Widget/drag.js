import * as React from 'react'
import { useRpcSession } from '@leanprover/infoview'
const h = React.createElement

export default function Drag(props) {
  return h(Canvas, {...props, key: JSON.stringify(props.model)})
}

function Canvas({model, initial}) {
  const rpc = useRpcSession()
  const [frame, show] = React.useState(initial)
  const [error, report] = React.useState('')
  const pointer = React.useRef(null)
  const queue = React.useRef({busy:false, next:null}).current

  // Keep one call in flight and coalesce moves, never losing the release.
  async function move(e) {
    if (pointer.current !== e.pointerId) return
    const box = e.currentTarget.getBoundingClientRect()
    const grid = v => Math.max(0, Math.min(3600, Math.round(v * 3600)))
    queue.next = {model, x:grid((e.clientX-box.left)/box.width),
                         y:grid((e.clientY-box.top)/box.height)}
    if (queue.busy) return
    queue.busy = true
    while (queue.next) {
      const request = queue.next
      queue.next = null
      try {
        show(await rpc.call('Ink.Draggable.move', request))
        report('')
      } catch (err) {
        report(err?.message ?? String(err))
      }
    }
    queue.busy = false
  }

  return h('div', {style:{maxWidth:360}},
    h('div', {
      style:{position:'relative',touchAction:'none',cursor:'crosshair',userSelect:'none'},
      onPointerDown:e=>{
        if (pointer.current !== null || e.button !== 0) return
        pointer.current = e.pointerId
        e.currentTarget.setPointerCapture(e.pointerId)
        move(e)
      },
      onPointerMove:move,
      onPointerUp:e=>{ if (pointer.current === e.pointerId) { move(e); pointer.current = null } },
      onLostPointerCapture:e=>{ if (pointer.current === e.pointerId) pointer.current = null }
    },
      h('img',{alt:'Drag to move the free point',draggable:false,
        src:'data:image/svg+xml;charset=utf-8,'+encodeURIComponent(frame.svg),
        style:{display:'block',width:'100%',pointerEvents:'none'}}),
      h('span',{style:{position:'absolute',left:frame.x/3.6+'%',top:frame.y/3.6+'%',
        transform:'translate(-50%,-50%)',width:16,height:16,borderRadius:'50%',
        border:'2px solid #358de6',background:'#358de633',pointerEvents:'none'}})),
    h('code',null,frame.coords),
    ...frame.checks.map(([label,ok],i)=>h('div',{key:i},(ok?'✓ ':'✗ ')+label)),
    error && h('div',{role:'alert'},error))
}
