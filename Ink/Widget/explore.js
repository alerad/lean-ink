import * as React from 'react'
const h = React.createElement

const button = (text,onClick) => h('button',{onClick},text)

export default function Explorer(props) {
  const {protocol} = props
  if (protocol?.version !== 1) return h('div',{role:'alert'},'Unsupported Ink explorer protocol: '+protocol?.version)
  return h(ExplorerV1, props)
}
function ExplorerV1({protocol, children, linked, timeline, captions, info, issues=[], durations, once=false}) {
  const {refsAttr,layerAttr,occurrenceAttr} = protocol
  const refs = el => (el.getAttribute(refsAttr) ?? '').split(' ').filter(Boolean)
  const selector = 'g['+occurrenceAttr+']'
  const root = React.useRef(null), drag = React.useRef(null)
  const [step,seek] = React.useState(0), [playing,play] = React.useState(false)
  const [hover,over] = React.useState(null), [pins,pin] = React.useState([])
  const [hidden,hide] = React.useState([]), [layers,setLayers] = React.useState([])
  const [zoom,scale] = React.useState(1), [pan,move] = React.useState([0,0])
  const frames = React.useMemo(()=>React.Children.toArray(children),[children])
  const [speed,setSpeed] = React.useState(1)
  const [loop,setLoop] = React.useState(!once)
  const position = React.useRef(0)
  const starts = React.useMemo(()=>{
    const times = [0]
    for(let i=0;i<frames.length;i++)
      times.push(times[i] + (durations?.length ? Number(durations[i])*1000 : 1200))
    return times
  },[frames.length,durations])
  const total = starts[frames.length]
  const frameIndex = ms => {
    let lo=0, hi=frames.length
    while(hi-lo>1){
      const mid=(lo+hi)>>1
      if(starts[mid]<=ms) lo=mid
      else hi=mid
    }
    return lo
  }
  function jump(i){
    const next=Math.max(0,Math.min(i,frames.length-1))
    position.current=starts[next];seek(next);play(false);over(null)
  }
  const current = a=> !timeline || a.refs.length || a.panel===step
  const active = (hover && (!timeline || hover.panel===step) ? [...pins,hover] : pins).filter(current)
  React.useEffect(()=>{
    jump(0);pin([]);setLoop(!once);setLayers([])
  },[children,once])
  React.useEffect(()=>{
    if (!playing || !total) return
    let request
    const start=performance.now(), offset=position.current>=total?0:position.current
    function tick(now){
      const ms=offset+Math.max(0,now-start)*speed
      if(!loop && ms>=total){
        position.current=total;seek(frames.length-1);play(false);return
      }
      position.current=ms%total
      seek(frameIndex(position.current))
      request=requestAnimationFrame(tick)
    }
    request=requestAnimationFrame(tick)
    return ()=>cancelAnimationFrame(request)
  },[playing,starts,speed,loop])
  React.useEffect(()=>{
    const names = new Set()
    for(const el of root.current.querySelectorAll(selector)){
      if(el.getAttribute(layerAttr)) names.add(el.getAttribute(layerAttr))
    }
    setLayers(old=>[...new Set([...old,...names])])
  },[children,step])
  React.useLayoutEffect(()=>{
    for(const el of root.current.querySelectorAll(selector)){
      const panel = +el.closest('[data-panel]').dataset.panel
      const hit = active.some(a=>(panel===a.panel && a.id===el.getAttribute(occurrenceAttr)) ||
        ((linked || panel===a.panel) && refs(el).some(r=>a.refs.includes(r))))
      el.style.display = hidden.includes(el.getAttribute(layerAttr)) ? 'none' : ''
      el.style.opacity = active.length && !hit ? '0.32' : '1'
      el.style.filter = hit ? 'drop-shadow(0 0 3px #ff9300)' : ''
      el.style.cursor = 'pointer'
      el.setAttribute('tabindex','0')
      el.setAttribute('aria-label',refs(el).map(r=>info[panel][r]).join(', ') || 'mark '+el.getAttribute(occurrenceAttr))
    }
  })
  const pick = e => {
    const el = e.target.closest(selector)
    return el && {panel:+el.closest('[data-panel]').dataset.panel,id:el.getAttribute(occurrenceAttr),refs:refs(el)}
  }
  function select(e){
    if(drag.current?.moved) return
    const a = pick(e)
    if(!a) return pin([])
    const same=b=>timeline && a.refs.length ? a.refs.join(' ')===b.refs.join(' ') :
      a.panel===b.panel && a.id===b.id
    pin(old=>old.some(same) ?
      old.filter(b=>!same(b)) : e.shiftKey ? [...old,a] : [a])
  }
  function reset(){scale(1);move([0,0]);pin([]);over(null);hide([]);jump(0)}
  return h('div',{ref:root,onKeyDown:e=>{
    if(e.key==='Escape') reset()
    if(e.key==='Enter' && pick(e)){drag.current=null;select(e)}
  }},
    h('div',null,button('−',()=>scale(Math.max(.25,zoom/1.25))),
      button('+',()=>scale(Math.min(16,zoom*1.25))),button('Reset',reset),
      ...layers.map(l=>button((hidden.includes(l)?'○ ':'● ')+l,()=>
        hide(hidden.includes(l)?hidden.filter(x=>x!==l):[...hidden,l]))),
      timeline && frames.length>0 ? h('span',null,
        button('‹',()=>jump(step-1)),button('›',()=>jump(step+1)),
        button(loop?'Loop':'Once',()=>setLoop(!loop)),
        h('select',{'aria-label':'Speed',value:speed,onChange:e=>setSpeed(+e.target.value)},
          ...[.25,.5,1,1.5,2].map(x=>h('option',{key:x,value:x},x+'×'))),
        button(playing?'Pause':'Play',()=>play(!playing)),
        h('input',{type:'range',min:0,max:frames.length-1,value:step,
          'aria-label':'Frame',onChange:e=>jump(+e.target.value)}),
        ((starts[step]||0)/1000).toFixed(2)+' s · '+(captions[step]||'')) : null),
    h('div',{style:{display:'flex',flexWrap:'wrap'}},(timeline?[step]:frames.map((_,i)=>i)).map(i=>
      h('div',{key:i,'data-panel':i,style:{display:timeline && i!==step?'none':'block',
        overflow:'hidden',touchAction:'none',maxWidth:'100%'},
        onPointerOver:e=>over(pick(e)),onPointerLeave:()=>over(null),
        onFocus:e=>over(pick(e)),onBlur:()=>over(null),onClick:select,
        onPointerDown:e=>{drag.current={x:e.clientX-pan[0],y:e.clientY-pan[1]}},
        onPointerMove:e=>{if(e.buttons===1 && drag.current){
          const d=drag.current, x=e.clientX-d.x,y=e.clientY-d.y
          if(d.moved || Math.hypot(x-pan[0],y-pan[1])>3){
            d.moved=true;move([x,y]);e.currentTarget.setPointerCapture(e.pointerId)
          }
        }}},
        h('div',{style:{transform:'translate('+pan[0]+'px,'+pan[1]+'px) scale('+zoom+')'}},frames[i]),
        !timeline && captions[i]))),
    issues.length ? h('div',{role:'alert'},issues.join(' · ')) : null,
    h('pre',{style:{whiteSpace:'pre-wrap'}},active.length ?
      [...new Set(active.flatMap(a=>a.refs.length?a.refs.map(r=>info[timeline?step:a.panel]?.[r]):['Mark '+a.id]))].join('\n') :
      'Hover to inspect · Shift-click to pin several · Drag to pan'))
}
