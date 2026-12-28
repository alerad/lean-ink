import DefaultTheme from 'vitepress/theme'
import type { Theme } from 'vitepress'
import '@fontsource-variable/source-serif-4'
import '@fontsource-variable/jetbrains-mono'
import 'katex/dist/katex.min.css'
import InkHome from './InkHome.vue'
import './style.css'

export default {
  extends: DefaultTheme,
  enhanceApp({ app }) {
    app.component('InkHome', InkHome)
  },
} satisfies Theme
