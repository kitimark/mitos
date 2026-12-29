#!/usr/bin/env python3
"""Split Wired.lean, Direct.lean and Main.lean of cli/ into one job a file. It only moves lines. Run at the root of a clean checkout.
`python3 dl-split.py wired|direct|main ...`: each is a pull request of its own, in this order."""
import re, sys, os
def text(name, imports, doc, *parts, ns='Cli', opens='open Mitos', meta=(), tail=''):
    out = ['module', ''] + ['public import ' + i for i in imports] + ['meta import ' + i for i in meta] + ['', 'public section', '', '/-!', '# ' + doc, '-/', '', 'namespace ' + ns] + ([opens] if opens else []) + ['']
    s = '\n'.join(out) + '\n' + '\n\n'.join(p.strip('\n') for p in parts) + '\n\nend ' + ns + '\n'
    os.makedirs(os.path.dirname('cli/' + name), exist_ok=True)
    open('cli/' + name + '.lean', 'w').write(s); print(f'{name:22} {len(s.splitlines()):4} lines')
def cut(L, a, b):
    """From the line that begins with `a`, with its doc comment, up to the one that begins with `b`."""
    def at(s):
        i = next(i for i, l in enumerate(L) if l.startswith(s))
        while i and L[i-1].rstrip().endswith('-/'):
            i -= 1
            while not L[i].startswith('/-'): i -= 1
        return i
    return '\n'.join(L[at(a):at(b)])
def sub(f, *rs):
    s = open(f).read()
    for a, b in rs:
        assert s.count(a) >= 1, (f, a); s = s.replace(a, b)
    open(f, 'w').write(s)
def pub(s): return re.sub(r'(?m)^private ', '', s)
for what in sys.argv[1:]:
    if what == 'wired':
        L = open('cli/Cli/Wired.lean').read().split('\n')
        c = lambda a, b: cut(L, a, b)
        text('Cli/Start', ['Cli.Config'], 'Two points for one thing: where a question starts, and what people see', pub(c('/-! A wire from', 'private def kindsAt')))
        text('Cli/Names', ['Cli.Wired'], 'What a name in a question stands for', c('def names', '/-- One step'), c('def Wired.unlisted', 'def givenOf'), meta=['Cli.Repo'])
        text('Cli/Walked', ['Cli.Names'], 'One walk, as people see it', c('structure Hop', 'def Wired.unlisted'), c('def givenOf', 'end Cli'))
        text('Cli/Wired', ['Cli.Start', 'Cli.Extension', 'Mitos.Views', 'Std.Data.HashSet'], 'What a walk goes over: the wiring of a project and what its readers found',
            c('structure Wired', '/-! A wire from'), c('private def kindsAt', 'def names'))
        sub('cli/Cli/Code.lean', ('public import Cli.Wired', 'public import Cli.Walked'))
    if what == 'direct':
        L = open('cli/Cli/Direct.lean').read().split('\n')
        c = lambda a, b: cut(L, a, b)
        text('Cli/Homes', ['Cli.Wired'], 'Which names are in a folder\n\n`Mitos/Direct.lean` asks that no name of the folder is left out. So a name that nobody can place counts as one of it.',
            pub(c('structure Scope', 'private def oneSignature')), meta=['Cli.Repo', 'Cli.Found'])
        text('Cli/Direct', ['Cli.Code', 'Cli.Homes', 'Mitos.Direct'], '`mitos uses A --in folder`: each direct use, from one part of the code\n\nBefore an edit, the question is who has to change with it. That is one step and not all of a walk, so a file elsewhere\nthat nobody could read does not matter. `Mitos/Direct.lean` has the proof.',
            re.sub(r'(?m)^private def word', 'def word', c('private def oneSignature', 'def Direct.complete')), meta=['Cli.Found'])
        text('Cli/DirectText', ['Cli.Direct'], 'What `mitos uses` prints', c('def Direct.complete', 'end Cli'))
        sub('cli/Main.lean', ('public import Cli.Direct', 'public import Cli.DirectText'))
    if what == 'main':
        L = open('cli/Main.lean').read().split('\n')
        c = lambda a, b: cut(L, a, b)
        end = lambda a: '\n'.join(L[next(i for i, l in enumerate(L) if l.startswith(a)):])
        kw = dict(ns='Cli.Commands', opens='')
        text('Cli/Commands/Options', ['Cli.Repo'], 'The words of a command line', c('def fromRoot', 'def answer'), c('structure Options', 'def nothing'), **kw)
        text('Cli/Commands/Checks', ['Cli.Commands.Options', 'Cli.Show', 'Cli.Passed'], '`mitos checks`', c('def answer', 'structure Options'), **kw)
        text('Cli/Commands/Ask', ['Cli.Commands.Options', 'Cli.Lead', 'Cli.Ask', 'Cli.DirectText' if os.path.exists('cli/Cli/DirectText.lean') else 'Cli.Direct'], '`mitos ask` and `mitos uses`', c('def nothing', 'def rules'), **kw)
        text('Cli/Commands/Rules', ['Cli.Commands.Options', 'Cli.Rules'], '`mitos rules`', c('def rules', 'def run '), **kw)
        text('Cli/Commands/Run', ['Cli.Commands.Checks', 'Cli.Before', 'Cli.Run'], '`mitos run`', c('def run ', 'def main'), **kw)
        head = ['module', '', 'public import Cli.Commands.Ask', 'public import Cli.Commands.Rules', 'public import Cli.Commands.Run', 'public import Cli.Setup', '', 'public section', '', 'open Cli Commands', '']
        s = '\n'.join(head) + '\n' + c('def usage', 'def fromRoot') + '\n' + end('def main')
        open('cli/Main.lean', 'w').write(s); print(f"{'Main':22} {len(s.splitlines()):4} lines")
