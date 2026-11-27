#!/usr/bin/env python3
"""Turn a proof file into an isitsolved.com submission.

Usage: make_submission.py <proof.lean> <template.lean> <proof term> <out.lean>
`template.lean` is the `template` field of GET /api/lean/template?conjecture=<id>.
The template's `theorem solution … := by sorry` is replaced by `… := <proof term>` and appended
after the proof file's own declarations, inside the template's namespace.
"""
import re, sys

proof, tmpl, term, out = sys.argv[1:5]
p = open(proof, encoding='utf-8').read()
p = re.sub(r'^#print axioms.*\n?', '', p, flags=re.M).rstrip() + '\n'
t = open(tmpl, encoding='utf-8').read()
m = re.search(r'(theorem solution.*?):=\s*by\s*\n\s*sorry', t, re.S)
if not m:
    sys.exit('template: no `theorem solution … := by sorry` found')
ns = re.search(r'^namespace (\S+)', t, re.M)
sol = m.group(1).rstrip() + f' :=\n  {term}\n'
block = f'\nnamespace {ns.group(1)}\n\n{sol}\nend {ns.group(1)}\n' if ns else '\n' + sol
open(out, 'w', encoding='utf-8').write(p + block)
print('wrote', out)
