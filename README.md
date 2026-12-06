# Classical Voronovskaja Theorem for Bernstein Operators (alpha = 1)

Palomar v0.4 formalization package proving `VoronovskajaTypeFormula.voronovskaja_theorem.bernstein_operators` from `google-deepmind/formal-conjectures` (`FormalConjectures/Paper/VoronovskajaTypeFormula.lean`, commit `d9f6ffa8dd7fc2b8b597dd1f7a824d27b12b88af`).

## Author
Alp Albayrak, Independent researcher, Istanbul, Turkiye (ORCID: 0009-0008-9737-4477).

## Scope
- Proved universally in Lean v4.37.0-rc1 with Mathlib (`propext`, `Classical.choice`, `Quot.sound`; no `sorry`, no `decide`/`native_decide`).
- Does not prove the `alpha != 1` Bezier-Bernstein variant (`voronovskaja_theorem.bezier_bernstein_operators`), which already has a linked formal proof upstream.

## Local Verification
```bash
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb
scripts/verify-comparator.sh
```

Palomar submissions go through <https://submit.palomar-registry.org/>.
