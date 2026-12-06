/-
Copyright 2026 Alp Albayrak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VoronovskajaBernstein

@[expose] public section

/-!
# Classical Voronovskaja Theorem for Bernstein Operators (alpha = 1), proved

The statement is that of `Challenge.lean`; the proof is in `VoronovskajaBernstein.Proof`.
-/

open Topology Filter Real unitInterval Polynomial

namespace VoronovskajaTypeFormula

/--
Classical Voronovskaja theorem (α = 1).

For functions f that are C^2 on [0, 1], the limit of n * (B_n f(x) - f(x))
as n -> infty is (1 / 2) * x * (1 - x) * f''(x).
-/
theorem voronovskaja_theorem.bernstein_operators
    (f : ℝ → ℝ) (x : ℝ) (hx : x ∈ I)
    (hf : ContDiffOn ℝ 2 f I) :
    let f'' : ℝ := iteratedDerivWithin 2 f I x
    Tendsto (fun (n : ℕ) => (n : ℝ) * (bezierBernstein n 1 f x - f x))
    atTop
    (𝓝 ((1 / 2) * x * (1 - x) * f'')) :=
  voronovskaja_bernstein_operators_proof f x hx hf

end VoronovskajaTypeFormula
