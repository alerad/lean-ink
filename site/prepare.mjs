// Keep Markdown portable on GitHub and keep the tested Lean files as the only examples.
import { cpSync, mkdirSync, readdirSync, readFileSync, rmSync, writeFileSync } from 'node:fs'

const read = path => readFileSync(path, 'utf8')
const repo = 'https://github.com/alerad/lean-ink/blob/main/'
const write = (name, body) => writeFileSync('content/' + name, body)
rmSync('content', { recursive: true, force: true })
mkdirSync('content/examples', { recursive: true })
cpSync('../docs/assets', 'content/assets', { recursive: true })

function page(name, markdown) {
  write(name, markdown
    .replaceAll('](../README.md#try-it)', '](install.md#try-it)')
    .replaceAll('](README.md)', '](guide.md)')
    .replaceAll('](../', '](' + repo)
    .replaceAll('](docs/', '](')
    .replace(/\]\(examples\/(\w+)\.lean\)/g, '](examples/$1.md)'))
}

for (const file of readdirSync('../docs').filter(f => f.endsWith('.md'))) {
  page(file === 'README.md' ? 'guide.md' : file, read('../docs/' + file))
}
for (const file of readdirSync('../docs/examples').filter(f => f.endsWith('.lean'))) {
  const path = 'docs/examples/' + file
  write('examples/' + file.replace(/\.lean$/, '.md'),
    '# ' + file + '\n\n[Gallery](../gallery.md) · [Source on GitHub](' + repo + path +
    ')\n\n```lean\n' + read('../' + path) + '\n```\n')
}
const install = read('../README.md').match(/^## Try it\n[\s\S]*?(?=^## )/m)
if (!install) throw Error('Missing README install section')
page('install.md', '# Install Ink\n\n' + install[0] + '[Start drawing →](getting-started.md)\n')
page('releases.md', read('../CHANGELOG.md'))
write('index.md', '---\nlayout: page\nsidebar: false\n---\n\n<InkHome />\n')
