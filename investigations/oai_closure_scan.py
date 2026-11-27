"""Static scan of a Lean module's OAI import closure in openai/math at a fixed commit.

Usage (inside a clone of https://github.com/openai/math):
    python3 oai_closure_scan.py <commit> <root module>
Prints the number of modules and lines in the closure and every match of
sorry / native_decide / decide +native / axiom / implemented_by / extern / unsafe / ofReduceBool.
"""
import os, re, subprocess, sys

C, root = sys.argv[1], sys.argv[2]
files = set(subprocess.run(['git', 'ls-tree', '-r', '--name-only', C, 'lean/OAI'],
                           capture_output=True, text=True).stdout.split())
path = lambda m: 'lean/' + m.replace('.', '/') + '.lean'

def get(p):
    if not os.path.exists(p):
        subprocess.run(['git', 'checkout', '-q', C, '--', p])
    return open(p, encoding='utf-8').read()

seen, stack = set(), [root]
while stack:
    m = stack.pop()
    if m in seen or path(m) not in files:
        continue
    seen.add(m)
    stack += [i for i in re.findall(r'^(?:public\s+)?import\s+(\S+)', get(path(m)), re.M)
              if i.startswith('OAI')]
pat = re.compile(r'\bsorry\b|native_decide|decide\s*\+native|^\s*axiom\b|implemented_by|'
                 r'@\[extern|\bunsafe\b|ofReduceBool|Lean\.trustCompiler|skipKernelTC', re.M)
lines, hits = 0, []
for m in sorted(seen):
    s = get(path(m)); lines += s.count('\n')
    hits += [(m, x.group(0).strip()) for x in pat.finditer(s)]
print(f'{root}: {len(seen)} modules, {lines} lines, {len(hits)} matches')
for h in hits:
    print('  ', *h)
