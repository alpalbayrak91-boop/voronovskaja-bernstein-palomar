/-
Copyright 2026 Alp Albayrak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import VoronovskajaBernstein.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Topology.UnitInterval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Classical Voronovskaja Theorem for Bernstein Operators (alpha = 1): Proof

## Scope (What is proved vs. what is not proved)
- Proved universally (no sorry, no decide/native_decide): for every f : ℝ → ℝ with
  `ContDiffOn ℝ 2 f I` and every `x ∈ I`,
  `n * (bezierBernstein n 1 f x - f x) → (1 / 2) * x * (1 - x) * iteratedDerivWithin 2 f I x`.
- Not proved here: the `α ≠ 1` Bézier–Bernstein case (`voronovskaja_theorem.bezier_bernstein_operators`).
-/

open Topology Filter Real unitInterval Polynomial

namespace VoronovskajaTypeFormula

private lemma bernsteinTail_eq_add {n k : ℕ} (hk : k ≤ n) :
    bernsteinTail n k = bernsteinPolynomial ℝ n k + bernsteinTail n (k + 1) := by
  rw [bernsteinTail, bernsteinTail, ← Finset.insert_Icc_add_one_left_eq_Icc hk,
    Finset.sum_insert]
  simp

private lemma bernsteinPolynomial_eval_nonneg {n k : ℕ} {x : ℝ} (hx : x ∈ I) :
    0 ≤ (bernsteinPolynomial ℝ n k).eval x := by
  rw [bernsteinPolynomial]
  simp only [eval_mul, eval_natCast, eval_pow, eval_X, eval_sub, eval_one]
  rcases hx with ⟨hx0, hx1⟩
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx0 _))
    (pow_nonneg (sub_nonneg.mpr hx1) _)

/-- At `α = 1`, `bezierBernstein n 1 f x` reduces to the classical Bernstein polynomial. -/
lemma bezierBernstein_one_eq_sum (n : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    bezierBernstein n 1 f x =
      ∑ k ∈ Finset.range (n + 1), f ((k : ℝ) / n) * (bernsteinPolynomial ℝ n k).eval x := by
  unfold bezierBernstein
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [Real.rpow_one, Real.rpow_one, bernsteinTail_eq_add hk_le, eval_add, add_sub_cancel_right]

/-- Pascal recurrence for evaluated Bernstein polynomials. -/
private lemma bernsteinPolynomial_eval_succ_succ (n k : ℕ) (x : ℝ) :
    (bernsteinPolynomial ℝ (n + 1) (k + 1)).eval x =
      x * (bernsteinPolynomial ℝ n k).eval x +
      (1 - x) * (bernsteinPolynomial ℝ n (k + 1)).eval x := by
  by_cases hk : k + 1 ≤ n
  · have hsub : n - k = (n - (k + 1)) + 1 := by omega
    simp only [bernsteinPolynomial, eval_mul, eval_natCast, eval_pow, eval_X, eval_sub, eval_one]
    rw [Nat.choose_succ_succ, Nat.cast_add, Nat.succ_sub_succ_eq_sub, hsub, pow_succ, pow_succ]
    ring
  · by_cases hkn : k = n
    · subst hkn
      simp [bernsteinPolynomial, pow_succ]; ring
    · have hlt1 : n < k := by omega
      have hlt2 : n < k + 1 := by omega
      have hlt3 : n + 1 < k + 1 := by omega
      simp [bernsteinPolynomial, Nat.choose_eq_zero_of_lt hlt1,
        Nat.choose_eq_zero_of_lt hlt2, Nat.choose_eq_zero_of_lt hlt3]

/-- One-step binomial recurrence for weighted sums against Bernstein polynomials. -/
lemma bernstein_sum_succ (n : ℕ) (x : ℝ) (g : ℕ → ℝ) :
    ∑ k ∈ Finset.range (n + 2), g k * (bernsteinPolynomial ℝ (n + 1) k).eval x =
      (1 - x) * ∑ k ∈ Finset.range (n + 1), g k * (bernsteinPolynomial ℝ n k).eval x +
      x * ∑ k ∈ Finset.range (n + 1), g (k + 1) * (bernsteinPolynomial ℝ n k).eval x := by
  rw [Finset.sum_range_succ']
  have h0 : (bernsteinPolynomial ℝ (n + 1) 0).eval x =
      (1 - x) * (bernsteinPolynomial ℝ n 0).eval x := by
    simp [bernsteinPolynomial, pow_succ]; ring
  have hsucc : ∀ k ∈ Finset.range (n + 1),
      g (k + 1) * (bernsteinPolynomial ℝ (n + 1) (k + 1)).eval x =
        x * (g (k + 1) * (bernsteinPolynomial ℝ n k).eval x) +
        (1 - x) * (g (k + 1) * (bernsteinPolynomial ℝ n (k + 1)).eval x) := by
    intro k _
    rw [bernsteinPolynomial_eval_succ_succ]
    ring
  rw [Finset.sum_congr rfl hsucc, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h0]
  have htail : (bernsteinPolynomial ℝ n (n + 1)).eval x = 0 := by
    simp [bernsteinPolynomial]
  have hshift : ∑ k ∈ Finset.range (n + 1), g k * (bernsteinPolynomial ℝ n k).eval x =
      (∑ k ∈ Finset.range (n + 1), g (k + 1) * (bernsteinPolynomial ℝ n (k + 1)).eval x) +
        g 0 * (bernsteinPolynomial ℝ n 0).eval x := by
    have h1 := Finset.sum_range_succ' (fun k => g k * (bernsteinPolynomial ℝ n k).eval x) n
    have h2 := Finset.sum_range_succ (fun k => g (k + 1) * (bernsteinPolynomial ℝ n (k + 1)).eval x) n
    rw [h1, h2, htail, mul_zero, add_zero]
  rw [hshift]
  ring

/-- 0th central moment: `∑ p_{n,k}(x) = 1`. -/
lemma bernstein_moment0 (n : ℕ) (x : ℝ) :
    ∑ k ∈ Finset.range (n + 1), (bernsteinPolynomial ℝ n k).eval x = 1 := by
  have h := congr_arg (Polynomial.eval x) (bernsteinPolynomial.sum ℝ n)
  simpa [Polynomial.eval_finsetSum] using h

/-- 1st central moment: `∑ (k - n x) p_{n,k}(x) = 0`. -/
lemma bernstein_moment1 (n : ℕ) (x : ℝ) :
    ∑ k ∈ Finset.range (n + 1), ((k : ℝ) - n * x) * (bernsteinPolynomial ℝ n k).eval x = 0 := by
  induction n with
  | zero => simp [bernsteinPolynomial]
  | succ n ih =>
    have h := bernstein_sum_succ n x (fun k => ((k : ℝ) - ((n + 1 : ℕ) : ℝ) * x))
    rw [h]
    have hL : ∑ k ∈ Finset.range (n + 1),
        ((k : ℝ) - ((n + 1 : ℕ) : ℝ) * x) * (bernsteinPolynomial ℝ n k).eval x =
        (∑ k ∈ Finset.range (n + 1), ((k : ℝ) - n * x) * (bernsteinPolynomial ℝ n k).eval x) -
        x * (∑ k ∈ Finset.range (n + 1), (bernsteinPolynomial ℝ n k).eval x) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      push_cast; ring
    have hR : ∑ k ∈ Finset.range (n + 1),
        (((k + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ) * x) * (bernsteinPolynomial ℝ n k).eval x =
        (∑ k ∈ Finset.range (n + 1), ((k : ℝ) - n * x) * (bernsteinPolynomial ℝ n k).eval x) +
        (1 - x) * (∑ k ∈ Finset.range (n + 1), (bernsteinPolynomial ℝ n k).eval x) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      push_cast; ring
    rw [hL, hR, ih, bernstein_moment0]
    ring

/-- 2nd central moment: `∑ (k - n x)^2 p_{n,k}(x) = n x (1 - x)`. -/
lemma bernstein_moment2 (n : ℕ) (x : ℝ) :
    ∑ k ∈ Finset.range (n + 1), ((k : ℝ) - n * x) ^ 2 * (bernsteinPolynomial ℝ n k).eval x =
      n * x * (1 - x) := by
  induction n with
  | zero => simp [bernsteinPolynomial]
  | succ n ih =>
    have h := bernstein_sum_succ n x (fun k => ((k : ℝ) - ((n + 1 : ℕ) : ℝ) * x) ^ 2)
    rw [h]
    have hL : ∑ k ∈ Finset.range (n + 1),
        ((k : ℝ) - ((n + 1 : ℕ) : ℝ) * x) ^ 2 * (bernsteinPolynomial ℝ n k).eval x =
        (∑ k ∈ Finset.range (n + 1), ((k : ℝ) - n * x) ^ 2 * (bernsteinPolynomial ℝ n k).eval x) -
        2 * x * (∑ k ∈ Finset.range (n + 1), ((k : ℝ) - n * x) * (bernsteinPolynomial ℝ n k).eval x) +
        x ^ 2 * (∑ k ∈ Finset.range (n + 1), (bernsteinPolynomial ℝ n k).eval x) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      push_cast; ring
    have hR : ∑ k ∈ Finset.range (n + 1),
        (((k + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ) * x) ^ 2 * (bernsteinPolynomial ℝ n k).eval x =
        (∑ k ∈ Finset.range (n + 1), ((k : ℝ) - n * x) ^ 2 * (bernsteinPolynomial ℝ n k).eval x) +
        2 * (1 - x) * (∑ k ∈ Finset.range (n + 1), ((k : ℝ) - n * x) * (bernsteinPolynomial ℝ n k).eval x) +
        (1 - x) ^ 2 * (∑ k ∈ Finset.range (n + 1), (bernsteinPolynomial ℝ n k).eval x) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      push_cast; ring
    rw [hL, hR, ih, bernstein_moment1, bernstein_moment0]
    push_cast; ring

/-- 3rd central moment: `∑ (k - n x)^3 p_{n,k}(x) = n x (1 - x) (1 - 2 x)`. -/
lemma bernstein_moment3 (n : ℕ) (x : ℝ) :
    ∑ k ∈ Finset.range (n + 1), ((k : ℝ) - n * x) ^ 3 * (bernsteinPolynomial ℝ n k).eval x =
      n * x * (1 - x) * (1 - 2 * x) := by
  induction n with
  | zero => simp [bernsteinPolynomial]
  | succ n ih =>
    have h := bernstein_sum_succ n x (fun k => ((k : ℝ) - ((n + 1 : ℕ) : ℝ) * x) ^ 3)
    rw [h]
    have hL : ∑ k ∈ Finset.range (n + 1),
        ((k : ℝ) - ((n + 1 : ℕ) : ℝ) * x) ^ 3 * (bernsteinPolynomial ℝ n k).eval x =
        (∑ k ∈ Finset.range (n + 1), ((k : ℝ) - n * x) ^ 3 * (bernsteinPolynomial ℝ n k).eval x) -
        3 * x * (∑ k ∈ Finset.range (n + 1), ((k : ℝ) - n * x) ^ 2 * (bernsteinPolynomial ℝ n k).eval x) +
        3 * x ^ 2 * (∑ k ∈ Finset.range (n + 1), ((k : ℝ) - n * x) * (bernsteinPolynomial ℝ n k).eval x) -
        x ^ 3 * (∑ k ∈ Finset.range (n + 1), (bernsteinPolynomial ℝ n k).eval x) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      push_cast; ring
    have hR : ∑ k ∈ Finset.range (n + 1),
        (((k + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ) * x) ^ 3 * (bernsteinPolynomial ℝ n k).eval x =
        (∑ k ∈ Finset.range (n + 1), ((k : ℝ) - n * x) ^ 3 * (bernsteinPolynomial ℝ n k).eval x) +
        3 * (1 - x) * (∑ k ∈ Finset.range (n + 1), ((k : ℝ) - n * x) ^ 2 * (bernsteinPolynomial ℝ n k).eval x) +
        3 * (1 - x) ^ 2 * (∑ k ∈ Finset.range (n + 1), ((k : ℝ) - n * x) * (bernsteinPolynomial ℝ n k).eval x) +
        (1 - x) ^ 3 * (∑ k ∈ Finset.range (n + 1), (bernsteinPolynomial ℝ n k).eval x) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      push_cast; ring
    rw [hL, hR, ih, bernstein_moment2, bernstein_moment1, bernstein_moment0]
    push_cast; ring

/-- 4th central moment: `∑ (k - n x)^4 p_{n,k}(x) = 3 n^2 x^2 (1-x)^2 + n x (1-x) (1 - 6 x (1-x))`. -/
lemma bernstein_moment4 (n : ℕ) (x : ℝ) :
    ∑ k ∈ Finset.range (n + 1), ((k : ℝ) - n * x) ^ 4 * (bernsteinPolynomial ℝ n k).eval x =
      3 * (n : ℝ) ^ 2 * x ^ 2 * (1 - x) ^ 2 + (n : ℝ) * x * (1 - x) * (1 - 6 * x * (1 - x)) := by
  induction n with
  | zero => simp [bernsteinPolynomial]
  | succ n ih =>
    have h := bernstein_sum_succ n x (fun k => ((k : ℝ) - ((n + 1 : ℕ) : ℝ) * x) ^ 4)
    rw [h]
    have hL : ∑ k ∈ Finset.range (n + 1),
        ((k : ℝ) - ((n + 1 : ℕ) : ℝ) * x) ^ 4 * (bernsteinPolynomial ℝ n k).eval x =
        (∑ k ∈ Finset.range (n + 1), ((k : ℝ) - n * x) ^ 4 * (bernsteinPolynomial ℝ n k).eval x) -
        4 * x * (∑ k ∈ Finset.range (n + 1), ((k : ℝ) - n * x) ^ 3 * (bernsteinPolynomial ℝ n k).eval x) +
        6 * x ^ 2 * (∑ k ∈ Finset.range (n + 1), ((k : ℝ) - n * x) ^ 2 * (bernsteinPolynomial ℝ n k).eval x) -
        4 * x ^ 3 * (∑ k ∈ Finset.range (n + 1), ((k : ℝ) - n * x) * (bernsteinPolynomial ℝ n k).eval x) +
        x ^ 4 * (∑ k ∈ Finset.range (n + 1), (bernsteinPolynomial ℝ n k).eval x) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      push_cast; ring
    have hR : ∑ k ∈ Finset.range (n + 1),
        (((k + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ) * x) ^ 4 * (bernsteinPolynomial ℝ n k).eval x =
        (∑ k ∈ Finset.range (n + 1), ((k : ℝ) - n * x) ^ 4 * (bernsteinPolynomial ℝ n k).eval x) +
        4 * (1 - x) * (∑ k ∈ Finset.range (n + 1), ((k : ℝ) - n * x) ^ 3 * (bernsteinPolynomial ℝ n k).eval x) +
        6 * (1 - x) ^ 2 * (∑ k ∈ Finset.range (n + 1), ((k : ℝ) - n * x) ^ 2 * (bernsteinPolynomial ℝ n k).eval x) +
        4 * (1 - x) ^ 3 * (∑ k ∈ Finset.range (n + 1), ((k : ℝ) - n * x) * (bernsteinPolynomial ℝ n k).eval x) +
        (1 - x) ^ 4 * (∑ k ∈ Finset.range (n + 1), (bernsteinPolynomial ℝ n k).eval x) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      push_cast; ring
    rw [hL, hR, ih, bernstein_moment3, bernstein_moment2, bernstein_moment1, bernstein_moment0]
    push_cast; ring

/-- Normalized 4th central moment bound for `x ∈ [0, 1]` and `n ≥ 1`. -/
lemma bernstein_norm_moment4_le {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ I) :
    ∑ k ∈ Finset.range (n + 1),
        ((k : ℝ) / n - x) ^ 4 * (bernsteinPolynomial ℝ n k).eval x ≤ 1 / (n : ℝ) ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hscale : ∑ k ∈ Finset.range (n + 1),
      ((k : ℝ) / n - x) ^ 4 * (bernsteinPolynomial ℝ n k).eval x =
      (∑ k ∈ Finset.range (n + 1), ((k : ℝ) - n * x) ^ 4 * (bernsteinPolynomial ℝ n k).eval x) / (n : ℝ) ^ 4 := by
    rw [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hne : (n : ℝ) ≠ 0 := hn_pos.ne'
    field_simp [hne]
  rw [hscale, bernstein_moment4]
  have hp0 : 0 ≤ x * (1 - x) := mul_nonneg hx.1 (sub_nonneg.mpr hx.2)
  have hp4 : x * (1 - x) ≤ 1 / 4 := by nlinarith [sq_nonneg (x - 1 / 2)]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnum : 3 * (n : ℝ) ^ 2 * x ^ 2 * (1 - x) ^ 2 +
      (n : ℝ) * x * (1 - x) * (1 - 6 * x * (1 - x)) ≤ (n : ℝ) ^ 2 := by
    have h1 : 3 * (n : ℝ) ^ 2 * x ^ 2 * (1 - x) ^ 2 = 3 * (n : ℝ) ^ 2 * (x * (1 - x)) ^ 2 := by ring
    have h2 : (x * (1 - x)) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by nlinarith
    have h3 : (n : ℝ) * (x * (1 - x)) * (1 - 6 * (x * (1 - x))) ≤ (n : ℝ) * (1 / 4) := by
      nlinarith
    nlinarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- Derivative of `s ↦ (c / 2) * (s - x)^2` is `c * (t - x)`. -/
private lemma hasDerivAt_half_mul_sq (c x t : ℝ) :
    HasDerivAt (fun s => (c / 2) * (s - x) ^ 2) (c * (t - x)) t := by
  have h1 : HasDerivAt (fun s : ℝ => s - x) 1 t := (hasDerivAt_id t).sub_const x
  have h2 : HasDerivAt (fun s : ℝ => (s - x) * (s - x)) (1 * (t - x) + (t - x) * 1) t :=
    h1.mul h1
  have h3 : HasDerivAt (fun s : ℝ => (c / 2) * ((s - x) * (s - x)))
      ((c / 2) * (1 * (t - x) + (t - x) * 1)) t := h2.const_mul (c / 2)
  convert h3 using 1
  · funext s; ring
  · ring

/-- Quadratic remainder bound on a subinterval `[x, y]` from a uniform bound on `|g''|`. -/
private lemma quad_remainder_bound_right {g g' g'' : ℝ → ℝ} {x y C : ℝ}
    (hxy : x ≤ y)
    (hgx : g x = 0) (hg'x : g' x = 0)
    (hg_cont : ContinuousOn g (Set.Icc x y))
    (hg'_cont : ContinuousOn g' (Set.Icc x y))
    (hg_deriv : ∀ t ∈ Set.Ioo x y, HasDerivAt g (g' t) t)
    (hg'_deriv : ∀ t ∈ Set.Ioo x y, HasDerivAt g' (g'' t) t)
    (hC : ∀ t ∈ Set.Ioo x y, |g'' t| ≤ C) :
    |g y| ≤ (C / 2) * (y - x) ^ 2 := by
  have h_upper : g y ≤ (C / 2) * (y - x) ^ 2 := by
    let h' : ℝ → ℝ := fun t => C * (t - x) - g' t
    let h : ℝ → ℝ := fun t => (C / 2) * (t - x) ^ 2 - g t
    have hh'_mono : MonotoneOn h' (Set.Icc x y) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc x y)
      · exact ((continuousOn_const.mul (continuousOn_id.sub continuousOn_const)).sub hg'_cont)
      · intro t ht
        rw [interior_Icc] at ht
        have hd : HasDerivAt h' (C - g'' t) t := by
          have h1 : HasDerivAt (fun s => C * (s - x)) C t := by
            simpa using ((hasDerivAt_id t).sub_const x).const_mul C
          exact h1.sub (hg'_deriv t ht)
        exact hd.differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have hd : HasDerivAt h' (C - g'' t) t := by
          have h1 : HasDerivAt (fun s => C * (s - x)) C t := by
            simpa using ((hasDerivAt_id t).sub_const x).const_mul C
          exact h1.sub (hg'_deriv t ht)
        rw [hd.deriv]
        linarith [(abs_le.mp (hC t ht)).2]
    have hh_mono : MonotoneOn h (Set.Icc x y) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc x y)
      · exact ((continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).pow 2)).sub hg_cont)
      · intro t ht
        rw [interior_Icc] at ht
        have hd : HasDerivAt h (h' t) t :=
          (hasDerivAt_half_mul_sq C x t).sub (hg_deriv t ht)
        exact hd.differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have hd : HasDerivAt h (h' t) t :=
          (hasDerivAt_half_mul_sq C x t).sub (hg_deriv t ht)
        rw [hd.deriv]
        have hle := hh'_mono ⟨le_rfl, hxy⟩ ⟨ht.1.le, ht.2.le⟩ ht.1.le
        simp only [h', sub_self, mul_zero, hg'x] at hle
        linarith
    have hle := hh_mono ⟨le_rfl, hxy⟩ ⟨hxy, le_rfl⟩ hxy
    simp only [h, sub_self, zero_pow (by norm_num : 2 ≠ 0), mul_zero, hgx] at hle
    linarith
  have h_lower : -(C / 2) * (y - x) ^ 2 ≤ g y := by
    let h' : ℝ → ℝ := fun t => C * (t - x) + g' t
    let h : ℝ → ℝ := fun t => (C / 2) * (t - x) ^ 2 + g t
    have hh'_mono : MonotoneOn h' (Set.Icc x y) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc x y)
      · exact ((continuousOn_const.mul (continuousOn_id.sub continuousOn_const)).add hg'_cont)
      · intro t ht
        rw [interior_Icc] at ht
        have hd : HasDerivAt h' (C + g'' t) t := by
          have h1 : HasDerivAt (fun s => C * (s - x)) C t := by
            simpa using ((hasDerivAt_id t).sub_const x).const_mul C
          exact h1.add (hg'_deriv t ht)
        exact hd.differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have hd : HasDerivAt h' (C + g'' t) t := by
          have h1 : HasDerivAt (fun s => C * (s - x)) C t := by
            simpa using ((hasDerivAt_id t).sub_const x).const_mul C
          exact h1.add (hg'_deriv t ht)
        rw [hd.deriv]
        linarith [(abs_le.mp (hC t ht)).1]
    have hh_mono : MonotoneOn h (Set.Icc x y) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc x y)
      · exact ((continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).pow 2)).add hg_cont)
      · intro t ht
        rw [interior_Icc] at ht
        have hd : HasDerivAt h (h' t) t :=
          (hasDerivAt_half_mul_sq C x t).add (hg_deriv t ht)
        exact hd.differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have hd : HasDerivAt h (h' t) t :=
          (hasDerivAt_half_mul_sq C x t).add (hg_deriv t ht)
        rw [hd.deriv]
        have hle := hh'_mono ⟨le_rfl, hxy⟩ ⟨ht.1.le, ht.2.le⟩ ht.1.le
        simp only [h', sub_self, mul_zero, hg'x, add_zero] at hle
        linarith
    have hle := hh_mono ⟨le_rfl, hxy⟩ ⟨hxy, le_rfl⟩ hxy
    simp only [h, sub_self, zero_pow (by norm_num : 2 ≠ 0), mul_zero, hgx, add_zero] at hle
    linarith
  exact abs_le.mpr ⟨by linarith, h_upper⟩

/-- Two-sided quadratic remainder bound on `[0, 1]` via reflection `t ↦ -t`. -/
private lemma quad_remainder_bound {g g' g'' : ℝ → ℝ} {x y C : ℝ}
    (hgx : g x = 0) (hg'x : g' x = 0)
    (hg_cont : ContinuousOn g (Set.uIcc x y))
    (hg'_cont : ContinuousOn g' (Set.uIcc x y))
    (hg_deriv : ∀ t ∈ Set.Ioo (min x y) (max x y), HasDerivAt g (g' t) t)
    (hg'_deriv : ∀ t ∈ Set.Ioo (min x y) (max x y), HasDerivAt g' (g'' t) t)
    (hC : ∀ t ∈ Set.Ioo (min x y) (max x y), |g'' t| ≤ C) :
    |g y| ≤ (C / 2) * (y - x) ^ 2 := by
  rcases le_total x y with hxy | hyx
  · rw [Set.uIcc_of_le hxy] at hg_cont hg'_cont
    rw [min_eq_left hxy, max_eq_right hxy] at hg_deriv hg'_deriv hC
    exact quad_remainder_bound_right hxy hgx hg'x hg_cont hg'_cont hg_deriv hg'_deriv hC
  · have hneg : -x ≤ -y := neg_le_neg hyx
    have hmap : ∀ t ∈ Set.Icc (-x) (-y), -t ∈ Set.uIcc x y := by
      intro t ht
      rw [Set.uIcc_of_ge hyx]
      exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hmap_oo : ∀ t ∈ Set.Ioo (-x) (-y), -t ∈ Set.Ioo (min x y) (max x y) := by
      intro t ht
      rw [min_eq_right hyx, max_eq_left hyx]
      exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hres := quad_remainder_bound_right (g := fun t => g (-t)) (g' := fun t => -g' (-t))
      (g'' := fun t => g'' (-t)) (x := -x) (y := -y) (C := C) hneg
      (by simpa using hgx) (by simpa using hg'x)
      (hg_cont.comp continuous_neg.continuousOn hmap)
      ((hg'_cont.comp continuous_neg.continuousOn hmap).neg)
      (fun t ht => by
        have hd := (hg_deriv (-t) (hmap_oo t ht)).comp t (hasDerivAt_neg t)
        convert hd using 1
        · funext s; rfl
        · ring)
      (fun t ht => by
        have hd := ((hg'_deriv (-t) (hmap_oo t ht)).comp t (hasDerivAt_neg t)).neg
        convert hd using 1
        · funext s; rfl
        · ring)
      (fun t ht => hC (-t) (hmap_oo t ht))
    have hsq : (-y - -x) ^ 2 = (y - x) ^ 2 := by ring
    rw [neg_neg, hsq] at hres
    exact hres

/--
Classical Voronovskaja theorem (`α = 1`).

For functions `f` that are `C^2` on `[0, 1]` and every `x ∈ [0, 1]`,
`n * (B_n f(x) - f(x)) → (1 / 2) * x * (1 - x) * f''(x)`.
-/
theorem voronovskaja_bernstein_operators_proof
    (f : ℝ → ℝ) (x : ℝ) (hx : x ∈ I)
    (hf : ContDiffOn ℝ 2 f I) :
    let f'' : ℝ := iteratedDerivWithin 2 f I x
    Tendsto (fun (n : ℕ) => (n : ℝ) * (bezierBernstein n 1 f x - f x))
    atTop
    (𝓝 ((1 / 2) * x * (1 - x) * f'')) := by
  intro f''
  rcases hx.1.eq_or_lt with rfl | hx0
  · simp only [mul_zero, zero_mul]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [bezierBernstein_one_eq_sum]
    have hsum : ∑ k ∈ Finset.range (n + 1),
        f ((k : ℝ) / n) * (bernsteinPolynomial ℝ n k).eval 0 = f 0 := by
      rw [Finset.sum_eq_single 0]
      · simp [bernsteinPolynomial]
      · intro k _ hk0
        simp [bernsteinPolynomial, zero_pow hk0]
      · intro h0; exact (h0 (Finset.mem_range.mpr (Nat.succ_pos n))).elim
    rw [hsum]; ring
  rcases hx.2.eq_or_lt with rfl | hx1
  · simp only [sub_self, mul_zero, zero_mul]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [bezierBernstein_one_eq_sum]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsum : ∑ k ∈ Finset.range (n + 1),
        f ((k : ℝ) / n) * (bernsteinPolynomial ℝ n k).eval 1 = f 1 := by
      rw [Finset.sum_eq_single n]
      · simp [bernsteinPolynomial, div_self hn_ne]
      · intro k hk hkn
        have hlt : k < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hkn
        have hsub : n - k ≠ 0 := by omega
        simp [bernsteinPolynomial, zero_pow hsub]
      · intro hn_mem; exact (hn_mem (Finset.mem_range.mpr (Nat.lt_succ_self n))).elim
    rw [hsum]; ring
  have hU : UniqueDiffOn ℝ I := uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1)
  have hf_cont : ContinuousOn f I := hf.continuousOn
  have hf1_cont : ContinuousOn (iteratedDerivWithin 1 f I) I :=
    hf.continuousOn_iteratedDerivWithin (by norm_num) hU
  have hf2_cont : ContinuousOn (iteratedDerivWithin 2 f I) I :=
    hf.continuousOn_iteratedDerivWithin (by norm_num) hU
  have hf_hasDeriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f (iteratedDerivWithin 1 f I t) t := by
    intro t ht
    have hdiff : DifferentiableWithinAt ℝ f I t :=
      (hf.differentiableOn (by norm_num)) t ⟨ht.1.le, ht.2.le⟩
    rw [iteratedDerivWithin_one]
    exact hdiff.hasDerivWithinAt.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hf1_hasDeriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (iteratedDerivWithin 1 f I) (iteratedDerivWithin 2 f I t) t := by
    intro t ht
    have hf11 : ContDiffOn ℝ ((1 : ℕ) + 1) f I := hf.of_le (by norm_num)
    have h1_deriv : ContDiffOn ℝ 1 (derivWithin f I) I :=
      ((contDiffOn_succ_iff_derivWithin hU).mp hf11).2.2
    have h1 : ContDiffOn ℝ 1 (iteratedDerivWithin 1 f I) I := by
      refine h1_deriv.congr fun s _ => ?_
      exact congr_fun iteratedDerivWithin_one s
    have hdiff : DifferentiableWithinAt ℝ (iteratedDerivWithin 1 f I) I t :=
      (h1.differentiableOn (by norm_num)) t ⟨ht.1.le, ht.2.le⟩
    have heq : iteratedDerivWithin 2 f I t = derivWithin (iteratedDerivWithin 1 f I) I t := by
      rw [iteratedDerivWithin_succ]
    rw [heq]
    exact hdiff.hasDerivWithinAt.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  let f' : ℝ := iteratedDerivWithin 1 f I x
  let g : ℝ → ℝ := fun t => f t - f x - f' * (t - x) - (1 / 2) * f'' * (t - x) ^ 2
  let g' : ℝ → ℝ := fun t => iteratedDerivWithin 1 f I t - f' - f'' * (t - x)
  let g'' : ℝ → ℝ := fun t => iteratedDerivWithin 2 f I t - f''
  have hg_cont : ContinuousOn g I := by
    exact (((hf_cont.sub continuousOn_const).sub
      (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))).sub
      (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).pow 2)))
  have hg'_cont : ContinuousOn g' I := by
    exact ((hf1_cont.sub continuousOn_const).sub
      (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)))
  have hg''_cont : ContinuousOn g'' I := hf2_cont.sub continuousOn_const
  have hg_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (g' t) t := by
    intro t ht
    have h1 := ((hf_hasDeriv t ht).sub_const (f x)).sub
      (((hasDerivAt_id t).sub_const x).const_mul f')
    have h2 : HasDerivAt (fun s => (1 / 2) * f'' * (s - x) ^ 2) (f'' * (t - x)) t := by
      convert hasDerivAt_half_mul_sq f'' x t using 1
      funext s; ring
    convert h1.sub h2 using 1
    · funext s; simp only [g, Pi.sub_apply, id_eq]
    · simp only [g']; ring
  have hg'_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g' (g'' t) t := by
    intro t ht
    have h1 := (hf1_hasDeriv t ht).sub_const f'
    have h2 : HasDerivAt (fun s => f'' * (s - x)) f'' t := by
      simpa using ((hasDerivAt_id t).sub_const x).const_mul f''
    exact h1.sub h2
  obtain ⟨M0, hM0⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hg''_cont
  let M : ℝ := max M0 0
  have hM_nonneg : 0 ≤ M := le_max_right _ _
  have hM_bound : ∀ t ∈ I, |g'' t| ≤ M := by
    intro t ht
    exact (Real.norm_eq_abs _ ▸ hM0 t ht).trans (le_max_left _ _)
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hg''_at : ContinuousWithinAt g'' I x := hg''_cont x ⟨hx0.le, hx1.le⟩
  rw [Metric.continuousWithinAt_iff] at hg''_at
  obtain ⟨δ, hδ_pos, hδ⟩ := hg''_at ε hε
  have h_ptwise : ∀ y ∈ I,
      |g y| ≤ (ε / 2) * (y - x) ^ 2 + (M / (2 * δ ^ 2)) * (y - x) ^ 4 := by
    intro y hy
    have huIcc_sub : Set.uIcc x y ⊆ I := Set.uIcc_subset_Icc ⟨hx0.le, hx1.le⟩ hy
    have hIoo_sub : Set.Ioo (min x y) (max x y) ⊆ Set.Ioo (0 : ℝ) 1 := by
      intro t ht
      have hmin0 : (0 : ℝ) ≤ min x y := le_min hx0.le hy.1
      have hmax1 : max x y ≤ 1 := max_le hx1.le hy.2
      exact ⟨lt_of_le_of_lt hmin0 ht.1, lt_of_lt_of_le ht.2 hmax1⟩
    by_cases hyx : |y - x| < δ
    · have hloc : |g y| ≤ (ε / 2) * (y - x) ^ 2 := by
        refine quad_remainder_bound (g := g) (g' := g') (g'' := g'') (C := ε)
          (by simp [g]) (by simp [g', f'])
          (hg_cont.mono huIcc_sub) (hg'_cont.mono huIcc_sub)
          (fun t ht => hg_deriv t (hIoo_sub ht))
          (fun t ht => hg'_deriv t (hIoo_sub ht))
          (fun t ht => ?_)
        have htI : t ∈ I := ⟨(hIoo_sub ht).1.le, (hIoo_sub ht).2.le⟩
        have htx : |t - x| < δ := by
          have h1 : min x y < t := ht.1
          have h2 : t < max x y := ht.2
          rw [abs_lt] at hyx ⊢
          rcases le_total x y with hxy | hxy
          · rw [min_eq_left hxy] at h1
            rw [max_eq_right hxy] at h2
            constructor <;> linarith
          · rw [min_eq_right hxy] at h1
            rw [max_eq_left hxy] at h2
            constructor <;> linarith
        have hdist := hδ htI (by simpa [Real.dist_eq] using htx)
        simp only [g'', f'', Real.dist_eq, sub_self, sub_zero] at hdist
        exact hdist.le
      have hnonneg : 0 ≤ (M / (2 * δ ^ 2)) * (y - x) ^ 4 := by positivity
      linarith
    · push Not at hyx
      have hglob : |g y| ≤ (M / 2) * (y - x) ^ 2 := by
        refine quad_remainder_bound (g := g) (g' := g') (g'' := g'') (C := M)
          (by simp [g]) (by simp [g', f'])
          (hg_cont.mono huIcc_sub) (hg'_cont.mono huIcc_sub)
          (fun t ht => hg_deriv t (hIoo_sub ht))
          (fun t ht => hg'_deriv t (hIoo_sub ht))
          (fun t ht => hM_bound t ⟨(hIoo_sub ht).1.le, (hIoo_sub ht).2.le⟩)
      have hsq : δ ^ 2 ≤ (y - x) ^ 2 := by
        have h1 : δ ^ 2 ≤ |y - x| ^ 2 := sq_le_sq' (by linarith) hyx
        simpa [sq_abs] using h1
      have h4 : (M / 2) * (y - x) ^ 2 ≤ (M / (2 * δ ^ 2)) * (y - x) ^ 4 := by
        have hdiv : (M / (2 * δ ^ 2)) * (y - x) ^ 4 = ((M / 2) * (y - x) ^ 2) * ((y - x) ^ 2 / δ ^ 2) := by
          field_simp [hδ_pos.ne']
        rw [hdiv]
        have hge1 : 1 ≤ (y - x) ^ 2 / δ ^ 2 := (one_le_div (by positivity)).mpr hsq
        have hfac : 0 ≤ (M / 2) * (y - x) ^ 2 := by positivity
        nlinarith
      have hnonneg : 0 ≤ (ε / 2) * (y - x) ^ 2 := by positivity
      linarith
  obtain ⟨N0, hN0⟩ := exists_nat_gt (M / (δ ^ 2 * ε))
  refine ⟨max N0 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hnN0 : N0 ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h_id : (n : ℝ) * (bezierBernstein n 1 f x - f x) - (1 / 2) * x * (1 - x) * f'' =
      (n : ℝ) * ∑ k ∈ Finset.range (n + 1),
        g ((k : ℝ) / n) * (bernsteinPolynomial ℝ n k).eval x := by
    rw [bezierBernstein_one_eq_sum]
    have h0 := bernstein_moment0 n x
    have h1 := bernstein_moment1 n x
    have h2 := bernstein_moment2 n x
    have h1_div : ∑ k ∈ Finset.range (n + 1),
        ((k : ℝ) / n - x) * (bernsteinPolynomial ℝ n k).eval x = 0 := by
      have hsc : ∑ k ∈ Finset.range (n + 1),
          ((k : ℝ) / n - x) * (bernsteinPolynomial ℝ n k).eval x =
          (∑ k ∈ Finset.range (n + 1), ((k : ℝ) - n * x) * (bernsteinPolynomial ℝ n k).eval x) / n := by
        rw [div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        field_simp [hn_pos.ne']
      rw [hsc, h1, zero_div]
    have h2_div : ∑ k ∈ Finset.range (n + 1),
        ((k : ℝ) / n - x) ^ 2 * (bernsteinPolynomial ℝ n k).eval x = x * (1 - x) / n := by
      have hsc : ∑ k ∈ Finset.range (n + 1),
          ((k : ℝ) / n - x) ^ 2 * (bernsteinPolynomial ℝ n k).eval x =
          (∑ k ∈ Finset.range (n + 1), ((k : ℝ) - n * x) ^ 2 * (bernsteinPolynomial ℝ n k).eval x) / (n : ℝ) ^ 2 := by
        rw [div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        field_simp [hn_pos.ne']
      rw [hsc, h2]
      field_simp [hn_pos.ne']
    have hsum_g : ∑ k ∈ Finset.range (n + 1),
        g ((k : ℝ) / n) * (bernsteinPolynomial ℝ n k).eval x =
        (∑ k ∈ Finset.range (n + 1), f ((k : ℝ) / n) * (bernsteinPolynomial ℝ n k).eval x) -
        f x * (∑ k ∈ Finset.range (n + 1), (bernsteinPolynomial ℝ n k).eval x) -
        f' * (∑ k ∈ Finset.range (n + 1), ((k : ℝ) / n - x) * (bernsteinPolynomial ℝ n k).eval x) -
        (1 / 2) * f'' * (∑ k ∈ Finset.range (n + 1), ((k : ℝ) / n - x) ^ 2 * (bernsteinPolynomial ℝ n k).eval x) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [g]; ring
    rw [hsum_g, h0, h1_div, h2_div]
    field_simp [hn_pos.ne']
    ring
  rw [Real.dist_eq, h_id, abs_mul, abs_of_pos hn_pos]
  have hsum_abs : |∑ k ∈ Finset.range (n + 1),
      g ((k : ℝ) / n) * (bernsteinPolynomial ℝ n k).eval x| ≤
      (ε / 2) * (x * (1 - x) / n) + (M / (2 * δ ^ 2)) * (1 / (n : ℝ) ^ 2) := by
    calc |∑ k ∈ Finset.range (n + 1), g ((k : ℝ) / n) * (bernsteinPolynomial ℝ n k).eval x|
      _ ≤ ∑ k ∈ Finset.range (n + 1), |g ((k : ℝ) / n) * (bernsteinPolynomial ℝ n k).eval x| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k ∈ Finset.range (n + 1), |g ((k : ℝ) / n)| * (bernsteinPolynomial ℝ n k).eval x := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [abs_mul, abs_of_nonneg (bernsteinPolynomial_eval_nonneg ⟨hx0.le, hx1.le⟩)]
      _ ≤ ∑ k ∈ Finset.range (n + 1),
            ((ε / 2) * ((k : ℝ) / n - x) ^ 2 + (M / (2 * δ ^ 2)) * ((k : ℝ) / n - x) ^ 4) *
            (bernsteinPolynomial ℝ n k).eval x := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hyI : ((k : ℝ) / n) ∈ I := by
            exact ⟨div_nonneg (Nat.cast_nonneg k) hn_pos.le,
              (div_le_one hn_pos).mpr (by exact_mod_cast hk_le)⟩
          exact mul_le_mul_of_nonneg_right (h_ptwise _ hyI)
            (bernsteinPolynomial_eval_nonneg ⟨hx0.le, hx1.le⟩)
      _ = (ε / 2) * (∑ k ∈ Finset.range (n + 1),
            ((k : ℝ) / n - x) ^ 2 * (bernsteinPolynomial ℝ n k).eval x) +
          (M / (2 * δ ^ 2)) * (∑ k ∈ Finset.range (n + 1),
            ((k : ℝ) / n - x) ^ 4 * (bernsteinPolynomial ℝ n k).eval x) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => by ring
      _ ≤ (ε / 2) * (x * (1 - x) / n) + (M / (2 * δ ^ 2)) * (1 / (n : ℝ) ^ 2) := by
          have h2_div : ∑ k ∈ Finset.range (n + 1),
              ((k : ℝ) / n - x) ^ 2 * (bernsteinPolynomial ℝ n k).eval x = x * (1 - x) / n := by
            have hsc : ∑ k ∈ Finset.range (n + 1),
                ((k : ℝ) / n - x) ^ 2 * (bernsteinPolynomial ℝ n k).eval x =
                (∑ k ∈ Finset.range (n + 1), ((k : ℝ) - n * x) ^ 2 * (bernsteinPolynomial ℝ n k).eval x) / (n : ℝ) ^ 2 := by
              rw [div_eq_mul_inv, Finset.sum_mul]
              refine Finset.sum_congr rfl fun k _ => ?_
              field_simp [hn_pos.ne']
            rw [hsc, bernstein_moment2]
            field_simp [hn_pos.ne']
          rw [h2_div]
          have h4_le := bernstein_norm_moment4_le hn1 ⟨hx0.le, hx1.le⟩
          have hfac : 0 ≤ M / (2 * δ ^ 2) := by positivity
          linarith [mul_le_mul_of_nonneg_left h4_le hfac]
  have hmul : (n : ℝ) * |∑ k ∈ Finset.range (n + 1),
      g ((k : ℝ) / n) * (bernsteinPolynomial ℝ n k).eval x| ≤
      (ε / 2) * (x * (1 - x)) + M / (2 * δ ^ 2 * n) := by
    have hstep := mul_le_mul_of_nonneg_left hsum_abs hn_pos.le
    have hsimp : (n : ℝ) * ((ε / 2) * (x * (1 - x) / n) + (M / (2 * δ ^ 2)) * (1 / (n : ℝ) ^ 2)) =
        (ε / 2) * (x * (1 - x)) + M / (2 * δ ^ 2 * n) := by
      field_simp [hn_pos.ne']
    linarith
  have hx_le1 : x * (1 - x) ≤ 1 := by nlinarith
  have hterm1 : (ε / 2) * (x * (1 - x)) ≤ ε / 2 := by nlinarith
  have hterm2 : M / (2 * δ ^ 2 * n) < ε / 2 := by
    have hn_gt : M / (δ ^ 2 * ε) < n := lt_of_lt_of_le hN0 (by exact_mod_cast hnN0)
    rw [div_lt_iff₀ (by positivity)] at hn_gt ⊢
    nlinarith
  linarith

end VoronovskajaTypeFormula
