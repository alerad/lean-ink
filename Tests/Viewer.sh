#!/bin/sh
# Optional Chromium fixture for the actual ProofWidgets component outside Lean.
# Requires npm and Python Playwright with Chromium installed.
set -eu
cd "$(dirname "$0")/.."
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
cp Ink/Widget/explore.js "$d/"
cd "$d"
npm install --no-audit --no-fund react@18.3.1 react-dom@18.3.1 esbuild@0.28.2
cat > demo.js <<'JS'
import React from 'react'
import {createRoot} from 'react-dom/client'
import Explorer from './explore.js'
const protocol = {version:1,refsAttr:'data-r',layerAttr:'data-l',occurrenceAttr:'data-o'}
const h = React.createElement
createRoot(document.body.appendChild(document.createElement('aside'))).render(h(Explorer,{protocol:{version:2}}))
const drawing = (i) => h('svg',{key:i,width:200,height:200},
  h('g',{'data-o':i,'data-r':'0','data-l':'dots'},
    h('circle',{cx:50,cy:50,r:10})))
createRoot(document.body.appendChild(document.createElement('div'))).render(
  h(Explorer,{protocol,linked:true,timeline:false,captions:['A','B'],info:[['upper'],['image']]},
    [drawing(0),drawing(1)]))
const host = document.body.appendChild(document.createElement('section'))
createRoot(host).render(h(Explorer,{protocol,linked:true,timeline:true,once:true,
  durations:['0.15','0.15','0.15'],captions:['Start','Middle','Finish'],
  info:[['first'],['absent'],['last']]},[drawing(0),h('svg',{key:1}),drawing(7)]))
JS
node_modules/.bin/esbuild demo.js --bundle --outfile=bundle.js
python3 - <<'PY'
from playwright.sync_api import sync_playwright
with sync_playwright() as pw:
    browser = pw.chromium.launch()
    page = browser.new_page()
    page.set_default_timeout(5000)
    page.add_script_tag(path="bundle.js")
    assert 'Unsupported Ink explorer protocol: 2' in page.get_by_role('alert').inner_text()
    page.locator('circle').first.hover()
    page.wait_for_function("document.querySelector('pre').innerText.includes('upper')")
    assert 'drop-shadow' in page.locator('g').nth(1).evaluate('e=>e.style.filter')
    page.locator('circle').first.click()
    page.mouse.move(700,400)
    assert 'upper' in page.locator('pre').first.inner_text()
    page.locator('body > div').get_by_text('Reset').click()
    page.locator('body > div').get_by_text('● dots').click()
    page.locator('circle').first.wait_for(state="hidden")
    movie = page.locator('section')
    movie.locator('circle').click()
    movie.get_by_text('›').click()
    assert movie.locator('circle').count() == 0
    movie.get_by_text('›').click()
    assert movie.locator('svg').count() == 1
    assert 'last' in movie.locator('pre').inner_text()
    assert 'drop-shadow' in movie.locator('g').evaluate('e=>e.style.filter')
    movie.get_by_text('Reset').click()
    movie.get_by_text('Play').click()
    movie.get_by_text('Finish',exact=False).wait_for()
    movie.get_by_text('Play').wait_for()
    browser.close()
PY
