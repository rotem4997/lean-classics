# Tools

- `fc_candidates.py <fc checkout> [--easy] [--grep RE] [--exclude ../isitsolved/PROVED.txt]`:
  formal-conjectures statements that are `research solved`, still `sorry`, and have no
  `formal_proof` attribute. Sorted by statement length; `*` marks docstrings hinting at an easy
  proof.
- `setup_fc_pin.sh <fc clone> <commit> <dest> <dir with built .lake>`: a worktree at the
  isitsolved pin that reuses an existing Mathlib build.
- `check.sh <project> <file.lean> <decl>...`: compile and fail on `sorryAx`, `ofReduceBool` and
  other non-standard axioms.
- `make_submission.py <proof.lean> <template.lean> <term> <out.lean>`: append the template's
  `theorem solution` to a proof file.
