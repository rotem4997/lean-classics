#!/usr/bin/env python3
"""List formal-conjectures statements that are `research solved` but still `sorry`, with no
`formal_proof` attribute. Sorted by statement length; flags docstrings that hint at an easy proof.

Usage: fc_candidates.py <formal-conjectures checkout> [--exclude proved.txt] [--grep REGEX] [--top N]
`proved.txt` holds one declaration name per line (for example the isitsolved "proved here" list).
"""
import argparse, glob, os, re

EASY = re.compile(r'\b(trivial|easy|easily|obvious|observ\w*|simple|elementary|construction|'
                  r'straightforward|follows (?:from|by)|immediate)', re.I)
ATTR = re.compile(r'@\[([^\]]*category research solved[^\]]*)\]\s*\n\s*theorem\s+(\S+)')

def scan(root):
    for f in glob.glob(os.path.join(root, 'FormalConjectures', '**', '*.lean'), recursive=True):
        s = open(f, encoding='utf-8').read()
        for m in ATTR.finditer(s):
            if 'formal_proof' in m.group(1):
                continue
            rest = s[m.end():m.end() + 4000]
            stop = re.search(r'\n@\[|\nend |\n/--', rest)
            body = rest[:stop.start()] if stop else rest
            if 'sorry' not in body:
                continue
            doc_start = s.rfind('/--', 0, m.start())
            doc = ' '.join(s[doc_start:m.start()].split()) if doc_start >= 0 else ''
            stmt = ' '.join(body.split(':= by')[0].split())
            rel = os.path.relpath(f, os.path.join(root, 'FormalConjectures'))[:-5]
            name = m.group(2)
            stack = []
            for t in re.finditer(r'^(namespace|end) (\S+)', s[:m.start()], re.M):
                if t.group(1) == 'namespace':
                    stack.append(t.group(2))
                elif stack and stack[-1] == t.group(2):
                    stack.pop()
            full = '.'.join(stack + [name])
            yield dict(id=f'{rel}#{full}', decl=full, stmt=stmt, doc=doc,
                       easy=bool(EASY.search(doc)))

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('root'); ap.add_argument('--exclude'); ap.add_argument('--grep')
    ap.add_argument('--top', type=int, default=60); ap.add_argument('--easy', action='store_true')
    a = ap.parse_args()
    skip = set(open(a.exclude).read().split()) if a.exclude else set()
    rows = [r for r in scan(a.root) if r['decl'] not in skip]
    if a.easy:
        rows = [r for r in rows if r['easy']]
    if a.grep:
        g = re.compile(a.grep, re.I)
        rows = [r for r in rows if g.search(r['doc'] + r['stmt'] + r['id'])]
    rows.sort(key=lambda r: len(r['stmt']))
    print(f'# {len(rows)} candidates')
    for r in rows[:a.top]:
        print(f"{'*' if r['easy'] else ' '} {r['id']}\n    {r['stmt'][:220]}\n    {r['doc'][3:200]}")

if __name__ == '__main__':
    main()
