/-
Copyright 2026 Alp Albayrak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.Polynomial.Bernstein
public import Mathlib.Topology.UnitInterval

@[expose] public section

/-!
# Classical Voronovskaja Theorem for Bernstein Operators (alpha = 1)

The definitions `bernsteinTail` and `bezierBernstein` and the theorem statement
`voronovskaja_theorem.bernstein_operators` are copied verbatim from
`FormalConjectures/Paper/VoronovskajaTypeFormula.lean` of `google-deepmind/formal-conjectures`
(commit `d9f6ffa8dd7fc2b8b597dd1f7a824d27b12b88af`).
-/

open Topology Filter Real unitInterval Polynomial

namespace VoronovskajaTypeFormula

/-- Cumulative sum J_{n,k}(x) = sum_{j=k}^n p_{n,j}(x). -/
noncomputable def bernsteinTail (n k : ℕ) : Polynomial ℝ :=
  ∑ j ∈ Finset.Icc k n, bernsteinPolynomial ℝ n j

/-- Bézier–type Bernstein operator B_{n,alpha} f(x). -/
noncomputable def bezierBernstein (n : ℕ) (α : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1),
    f (k / n) * ((bernsteinTail n k).eval x ^ α - (bernsteinTail n (k + 1)).eval x ^ α)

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
    (𝓝 ((1 / 2) * x * (1 - x) * f'')) := by
  sorry

end VoronovskajaTypeFormula
