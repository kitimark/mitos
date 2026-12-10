# Third-party notices

**pstack**, part of https://github.com/cursor/plugins, is used under the MIT License reproduced
below.

Unmodified copies, byte for byte at the commit that `.claude/skills/pstack/PIN.md` names (pstack
version 0.15.51):

- `.claude/skills/pstack/`: upstream's `harness/pstack/claude-code`, with its `LICENSE`. Only
  `PIN.md` is mitos's own.
- `.agents/skills/<name>/` for each skill under `.claude/skills/pstack/skills/`, and
  `.agents/agents/poteto-agent.md` and `.agents/agents/comment-sicko.md`: copies of the files
  above. `.agents/skills/<name>/agents/openai.yaml` is added to an explicit-only skill that ships
  none.

Adapted from pstack 0.15.36 (`.claude/README.md`, Old ports):

- `.claude/skills/mitos-poteto-mode/playbooks/orchestrate.md` and its `.agents` copy: upstream's
  `poteto-mode/playbooks/orchestrate.md`, which upstream later moved out of pstack, with Claude
  Code tool names, models and paths.
- Passages of the other `mitos-*` skills and agents under `.claude/skills/`, `.claude/agents/`,
  `.agents/skills/` and `.agents/agents/`, such as `mitos-architect`'s Build depth and Outputs.
  The rest of those files is mitos's own text about how to run the pstack skills here.

---

MIT License

Copyright (c) 2026 Lauren Tan

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
