"""Split cli/Cli/Scripts.lean without changing a definition. Run at ab4599a4 from the root of the repository.
Only `private` goes (names that another file needs) and each file gets its imports and head."""
import re
L = open('cli/Cli/Scripts.lean').read().split('\n')
def at(start, stop=None):
    """From the line that begins with `start` (with its doc comment) up to the one that begins with `stop`."""
    def find(s):
        i = next(i for i, l in enumerate(L) if l.startswith(s))
        while L[i-1].startswith('/--') or (L[i-1].endswith('-/') and not L[i-1].startswith('/--')):
            i -= 1
            while not L[i].startswith('/--'): i -= 1
        return i
    return L[find(start):find(stop)]
FILES = {
 'Named': ('What a script is, and the paths that a line names', ['public import Cli.Repo'], [('structure Spot', '/-! ### The values')]),
 'Word': ('One word of a command, as it is written', ['public import Cli.Repo'],
   [('private def unquote', 'def yaml'), ('private def folder', 'structure Step'), ('private def assigned', 'private def lakeOptions')]),
 'Yaml': ('As much of YAML as a workflow uses', ['public import Cli.Word', 'meta import Cli.Word'], [('structure Entry', 'private def unquote'), ('def yaml', 'private def folder')]),
 'Steps': ('The steps of a workflow', ['public import Cli.Yaml', 'meta import Cli.Yaml', 'meta import Cli.Word', 'meta import Cli.Repo'],
   [('structure Step', '/-! ### The commands'), ('def ofCi', 'partial def Scripts.reach')]),
 'Pieces': ('The commands of one line, with their words as they are written', ['public import Cli.Word'], [('private partial def unit', 'structure Call')]),
 'Calls': ('What a line or a script runs of Lake', ['public import Cli.Ci', 'public import Cli.Named', 'public import Cli.Pieces', 'meta import Cli.Ci', 'meta import Cli.Pieces', 'meta import Cli.Word', 'meta import Cli.Repo'],
   [('structure Call', 'private def assigned'), ('private def lakeOptions', 'private def ofAction')]),
 'CiCalls': ('What CI runs of Lake', ['public import Cli.Calls', 'public import Cli.Steps', 'public import Cli.Lake'], [('private def ofAction', 'structure Files')]),
 'Tracked': ('The tracked file that a path means', ['public import Cli.Named', 'public import Std.Data.HashMap', 'public import Std.Data.HashSet'], [('structure Files', 'structure Scripts')]),
 'Scripts': ('The scripts that CI runs, and the files that they name', ['public import Cli.CiCalls', 'public import Cli.Shell', 'public import Cli.Tracked'], [('structure Scripts', 'def ofCi'), ('partial def Scripts.reach', 'end Cli')]),
}
total = 0
for name, (title, imports, parts) in FILES.items():
    body = [l for p in parts for l in at(*p)]
    total += len(body)
    body = [re.sub(r'^private ', '', l) for l in body]
    text = '\n'.join(['module', ''] + imports + ['', 'public section', '', '/-!', '# ' + title, '-/', '', 'namespace Cli', ''] + body).rstrip() + '\n\nend Cli\n'
    open(f'cli/Cli/{name}.lean', 'w').write(text)
    print(f'{name:8} {len(text.splitlines()):4} lines')
print(total, 'lines moved')
