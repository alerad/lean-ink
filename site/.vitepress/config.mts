import { defineConfig } from 'vitepress'
import { katex } from '@mdit/plugin-katex'

export default defineConfig({
  title: 'Ink',
  description: 'Draw, animate and prove mathematics in Lean 4.',
  base: '/lean-ink/',
  srcDir: 'content',
  appearance: 'dark',
  markdown: {
    theme: { light: 'github-light-high-contrast', dark: 'github-dark-high-contrast' },
    config: md => md.use(katex),
  },
  themeConfig: {
    search: { provider: 'local' },
    socialLinks: [{ icon: 'github', link: 'https://github.com/alerad/lean-ink' }],
    nav: [
      { text: 'Guides', link: '/guide' },
      { text: 'Gallery', link: '/gallery' },
      { text: 'API', link: '/api' },
    ],
    sidebar: [
      { text: 'Learn', items: [
        { text: 'Overview', link: '/guide' },
        { text: 'Installation', link: '/install' },
        { text: 'Getting started', link: '/getting-started' },
        { text: 'Reasoning with Ink', link: '/reasoning' },
        { text: 'Gallery', link: '/gallery' },
      ] },
      { text: 'Create', items: [
        { text: 'Figures and scenes', link: '/figures' },
        { text: 'Pages and typography', link: '/pages' },
        { text: 'Animation', link: '/animation' },
        { text: 'Scheduling and cameras', link: '/scheduling' },
        { text: 'Plans', link: '/plans' },
        { text: 'Recipes', link: '/recipes' },
      ] },
      { text: 'Reference', items: [
        { text: 'API map', link: '/api' },
        { text: 'Semantics', link: '/semantics' },
        { text: 'Development', link: '/development' },
        { text: 'Release notes', link: '/releases' },
      ] },
    ],
  },
})
