/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.Moments.Tilted
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Integration

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Sakhanenko Moment and Smoothness Classes and Exponential Tail Lemmas

This module defines the non-i.i.d. Sakhanenko moment class `ProbabilityTheory.HasSakhanenkoCond`,
finite independent sum laws `ProbabilityTheory.finsetSumLaw`, the Sakhanenko sum class
`ProbabilityTheory.IsSakhanenkoSum` ($\mathfrak{D}(\lambda)$), and the smooth Sakhanenko sum class
`ProbabilityTheory.IsSmoothSakhanenkoSum` ($\mathfrak{D}_0(\lambda, \mu)$), together with
rescaling properties, Gaussian membership, and the three auxiliary exponential moment inequalities
used in functional Komlós–Major–Tusnády strong approximations.

## Main declarations

* `ProbabilityTheory.HasSakhanenkoCond`: single-variable Sakhanenko exponential cubic-moment
  condition (`λ * ∫ |x| ^ 3 * exp (λ * |x|) ∂ν ≤ ∫ x ^ 2 ∂ν`), zero mean, positive variance.
* `ProbabilityTheory.finsetSumLaw`: law of `∑ i : Fin n, X_i` for independent laws `μ`.
* `ProbabilityTheory.IsSakhanenkoSum`, `ProbabilityTheory.IsSmoothSakhanenkoSum`: the Sakhanenko
  sum class $\mathfrak{D}(\lambda)$ and smooth subclass $\mathfrak{D}_0(\lambda, \mu)$ controlled by
  the tilted $L^1$ characteristic-function tail bound.
* `ProbabilityTheory.HasSakhanenkoCond.mgf_le_exp`: quadratic MGF bound
  `∫ exp (t * x) ∂ν ≤ exp (t ^ 2 * ∫ x ^ 2 ∂ν)` for `|t| ≤ λ` (in particular `|t| ≤ λ / 3`).
* `ProbabilityTheory.mgf_le_exp_of_integrable_exp_abs`: quadratic MGF bound from a symmetric
  exponential moment `∫ exp (λ * |x|) ∂ν ≤ c₁`.
* `ProbabilityTheory.truncSq_exp_moment_le`: uniform exponential moment bound on the truncated
  quadratic statistic `(S_n^* / B_n)^2` for independent Sakhanenko summands.

## References

* Ion Grama, Michael Nussbaum, *A functional Hungarian construction for sums of independent
  random variables*, arXiv:2412.15043 (2002) (source licensed under CC0 1.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Elementary Exponential Taylor Bounds -/

section ExpTaylor

private lemma nonneg_on_Ici_of_hasDerivAt {g : ℝ → ℝ} (g' : ℝ → ℝ) (hg0 : g 0 = 0)
    (hderiv : ∀ x : ℝ, HasDerivAt g (g' x) x)
    (hg' : ∀ x : ℝ, 0 ≤ x → 0 ≤ g' x) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ g u := by
  have hmono : MonotoneOn g (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hderiv x).differentiableAt.differentiableWithinAt)
      fun x hx ↦ ?_
    rw [(hderiv x).deriv]
    exact hg' x (interior_subset hx)
  have hgu := hmono (le_rfl : (0 : ℝ) ∈ Ici 0) (hu : u ∈ Ici 0) hu
  linarith

private lemma exp_sub_one_sub_id_le {u : ℝ} (hu : 0 ≤ u) :
    Real.exp u - 1 - u ≤ u ^ 2 / 2 * Real.exp u := by
  let g : ℝ → ℝ := fun x ↦ x ^ 2 / 2 - (1 - Real.exp (-x) - x * Real.exp (-x))
  have hg_nonneg : 0 ≤ g u := by
    refine nonneg_on_Ici_of_hasDerivAt (fun x ↦ x - x * Real.exp (-x)) (by simp [g])
      (fun x ↦ ?_) (fun x hx ↦ ?_) hu
    · have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x := by
        convert (hasDerivAt_pow 2 x).div_const 2 using 1; ring
      have he : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-x)) x := by
        simpa [mul_neg_one] using (hasDerivAt_neg x).exp
      have hx_e : HasDerivAt (fun t : ℝ ↦ t * Real.exp (-t))
          (Real.exp (-x) - x * Real.exp (-x)) x :=
        ((hasDerivAt_id x).mul he).congr_deriv (by dsimp only [id]; ring)
      exact (h1.sub (((hasDerivAt_const x (1 : ℝ)).sub he).sub hx_e)).congr_deriv (by ring)
    · have hexp : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      nlinarith
  have hgu : 1 - Real.exp (-u) - u * Real.exp (-u) ≤ u ^ 2 / 2 := by
    dsimp only [g] at hg_nonneg; linarith
  have hmul := mul_le_mul_of_nonneg_right hgu (Real.exp_pos u).le
  have hid : (1 - Real.exp (-u) - u * Real.exp (-u)) * Real.exp u = Real.exp u - 1 - u := by
    rw [sub_mul, sub_mul, one_mul, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    ring
  linarith

/-- For every `u : ℝ`, `Real.exp u ≤ 1 + u + u ^ 2 / 2 * Real.exp |u|`. -/
lemma exp_le_one_add_sq_mul_exp_abs (u : ℝ) :
    Real.exp u ≤ 1 + u + u ^ 2 / 2 * Real.exp |u| := by
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu]
    linarith [exp_sub_one_sub_id_le hu]
  · rw [abs_of_nonpos hu]
    have hneg : 0 ≤ -u := neg_nonneg.mpr hu
    let g : ℝ → ℝ := fun t ↦ t ^ 2 / 2 - (Real.exp (-t) - 1 + t)
    have hnonneg : 0 ≤ g (-u) := by
      refine nonneg_on_Ici_of_hasDerivAt (fun x ↦ x + Real.exp (-x) - 1) (by simp [g])
        (fun x ↦ ?_) (fun x _ ↦ ?_) hneg
      · have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x := by
          convert (hasDerivAt_pow 2 x).div_const 2 using 1; ring
        have he : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-x)) x := by
          simpa [mul_neg_one] using (hasDerivAt_neg x).exp
        exact (h1.sub ((he.sub_const 1).add (hasDerivAt_id x))).congr_deriv (by ring)
      · linarith [Real.add_one_le_exp (-x)]
    have h2 : Real.exp u - 1 - u ≤ u ^ 2 / 2 := by
      dsimp only [g] at hnonneg
      rw [neg_neg, even_two.neg_pow] at hnonneg
      linarith
    have hexp_ge : 1 ≤ Real.exp (-u) := Real.one_le_exp hneg
    nlinarith [sq_nonneg u]

private lemma exp_sub_quad_le_nonneg {u : ℝ} (hu : 0 ≤ u) :
    Real.exp u - 1 - u - u ^ 2 / 2 ≤ u ^ 3 / 6 * Real.exp u := by
  let g : ℝ → ℝ := fun x ↦
    x ^ 3 / 6 - (1 - Real.exp (-x) - x * Real.exp (-x) - x ^ 2 / 2 * Real.exp (-x))
  have hnonneg : 0 ≤ g u := by
    refine nonneg_on_Ici_of_hasDerivAt (fun x ↦ x ^ 2 / 2 * (1 - Real.exp (-x))) (by simp [g])
      (fun x ↦ ?_) (fun x _ ↦ ?_) hu
    · have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 3 / 6) (x ^ 2 / 2) x := by
        convert (hasDerivAt_pow 3 x).div_const 6 using 1; ring
      have he : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-x)) x := by
        simpa [mul_neg_one] using (hasDerivAt_neg x).exp
      have hx : HasDerivAt (fun t : ℝ ↦ t * Real.exp (-t))
          (Real.exp (-x) - x * Real.exp (-x)) x :=
        ((hasDerivAt_id x).mul he).congr_deriv (by dsimp only [id]; ring)
      have hx2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2 * Real.exp (-t))
          (x * Real.exp (-x) - x ^ 2 / 2 * Real.exp (-x)) x := by
        have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x := by
          convert (hasDerivAt_pow 2 x).div_const 2 using 1; ring
        exact (hsq.mul he).congr_deriv (by ring)
      exact (h1.sub ((((hasDerivAt_const x (1 : ℝ)).sub he).sub hx).sub hx2)).congr_deriv
        (by ring)
    · have hexp : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      exact mul_nonneg (by positivity) (by linarith)
  have hgu : 1 - Real.exp (-u) - u * Real.exp (-u) - u ^ 2 / 2 * Real.exp (-u) ≤ u ^ 3 / 6 := by
    dsimp only [g] at hnonneg; linarith
  have hmul := mul_le_mul_of_nonneg_right hgu (Real.exp_pos u).le
  have hid : (1 - Real.exp (-u) - u * Real.exp (-u) - u ^ 2 / 2 * Real.exp (-u)) * Real.exp u =
      Real.exp u - 1 - u - u ^ 2 / 2 := by
    rw [sub_mul, sub_mul, sub_mul, one_mul, mul_assoc, mul_assoc,
      ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    ring
  linarith

/-- For every `u : ℝ`, `Real.exp u ≤ 1 + u + u ^ 2 / 2 + |u| ^ 3 / 6 * Real.exp |u|`. -/
lemma exp_le_one_add_quad_add_cube_mul_exp_abs (u : ℝ) :
    Real.exp u ≤ 1 + u + u ^ 2 / 2 + |u| ^ 3 / 6 * Real.exp |u| := by
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu]
    linarith [exp_sub_quad_le_nonneg hu]
  · rw [abs_of_nonpos hu]
    have hneg : 0 ≤ -u := neg_nonneg.mpr hu
    let f2 : ℝ → ℝ := fun t ↦ t ^ 2 / 2 - t + 1 - Real.exp (-t)
    have hf2_nonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ f2 x := fun x hx ↦ by
      refine nonneg_on_Ici_of_hasDerivAt (fun y ↦ y - 1 + Real.exp (-y)) (by simp [f2])
        (fun y ↦ ?_) (fun y _ ↦ ?_) hx
      · have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) y y := by
          convert (hasDerivAt_pow 2 y).div_const 2 using 1; ring
        have he : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-y)) y := by
          simpa [mul_neg_one] using (hasDerivAt_neg y).exp
        exact (((hsq.sub (hasDerivAt_id y)).add (hasDerivAt_const y (1 : ℝ))).sub he).congr_deriv
          (by ring)
      · linarith [Real.add_one_le_exp (-y)]
    have h2 := hf2_nonneg (-u) hneg
    dsimp only [f2] at h2
    rw [neg_neg, even_two.neg_pow] at h2
    have hpow : 0 ≤ (-u) ^ 3 / 6 * Real.exp (-u) := by positivity
    linarith

end ExpTaylor

/-! ### Sakhanenko Condition and Sum Classes -/

section SakhanenkoClasses

/-- Single-variable Sakhanenko exponential cubic-moment condition at rate `lam > 0`:
`ν` is a centered probability measure with positive variance and satisfies
`lam * ∫ |x| ^ 3 * exp (lam * |x|) ∂ν ≤ ∫ x ^ 2 ∂ν`. -/
def HasSakhanenkoCond (ν : Measure ℝ) (lam : ℝ) : Prop :=
  0 < lam ∧ IsProbabilityMeasure ν ∧ (∫ x, x ∂ν = 0) ∧ (0 < ∫ x, x ^ 2 ∂ν) ∧
    Integrable (fun x : ℝ ↦ |x| ^ 3 * Real.exp (lam * |x|)) ν ∧
    lam * ∫ x, |x| ^ 3 * Real.exp (lam * |x|) ∂ν ≤ ∫ x, x ^ 2 ∂ν

lemma hasSakhanenkoCond_def (ν : Measure ℝ) (lam : ℝ) :
    HasSakhanenkoCond ν lam ↔
      0 < lam ∧ IsProbabilityMeasure ν ∧ (∫ x, x ∂ν = 0) ∧ (0 < ∫ x, x ^ 2 ∂ν) ∧
        Integrable (fun x : ℝ ↦ |x| ^ 3 * Real.exp (lam * |x|)) ν ∧
        lam * ∫ x, |x| ^ 3 * Real.exp (lam * |x|) ∂ν ≤ ∫ x, x ^ 2 ∂ν := Iff.rfl

namespace HasSakhanenkoCond

lemma lam_pos {ν : Measure ℝ} {lam : ℝ} (h : HasSakhanenkoCond ν lam) : 0 < lam := h.1

lemma isProbabilityMeasure {ν : Measure ℝ} {lam : ℝ} (h : HasSakhanenkoCond ν lam) :
    IsProbabilityMeasure ν := h.2.1

lemma integral_id {ν : Measure ℝ} {lam : ℝ} (h : HasSakhanenkoCond ν lam) :
    ∫ x, x ∂ν = 0 := h.2.2.1

lemma integral_sq_pos {ν : Measure ℝ} {lam : ℝ} (h : HasSakhanenkoCond ν lam) :
    0 < ∫ x, x ^ 2 ∂ν := h.2.2.2.1

lemma integrable_abs_cube_exp {ν : Measure ℝ} {lam : ℝ} (h : HasSakhanenkoCond ν lam) :
    Integrable (fun x : ℝ ↦ |x| ^ 3 * Real.exp (lam * |x|)) ν := h.2.2.2.2.1

lemma moment_le {ν : Measure ℝ} {lam : ℝ} (h : HasSakhanenkoCond ν lam) :
    lam * ∫ x, |x| ^ 3 * Real.exp (lam * |x|) ∂ν ≤ ∫ x, x ^ 2 ∂ν := h.2.2.2.2.2

lemma integrable_abs_cube {ν : Measure ℝ} {lam : ℝ} (h : HasSakhanenkoCond ν lam) :
    Integrable (fun x : ℝ ↦ |x| ^ 3) ν := by
  refine h.integrable_abs_cube_exp.mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg x) 3)]
  exact le_mul_of_one_le_right (pow_nonneg (abs_nonneg x) 3)
    (Real.one_le_exp (mul_nonneg h.lam_pos.le (abs_nonneg x)))

lemma integrable_sq {ν : Measure ℝ} {lam : ℝ} (h : HasSakhanenkoCond ν lam) :
    Integrable (fun x : ℝ ↦ x ^ 2) ν := by
  have _ : IsProbabilityMeasure ν := h.isProbabilityMeasure
  refine ((integrable_const (1 : ℝ)).add h.integrable_abs_cube).mono' (by fun_prop)
    (ae_of_all _ fun x ↦ ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg x)]
  rcases le_total |x| 1 with hx | hx
  · have : x ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
    linarith [pow_nonneg (abs_nonneg x) 3]
  · have : x ^ 2 ≤ |x| ^ 3 := by rw [← sq_abs]; nlinarith [sq_nonneg (|x|)]
    linarith

lemma integrable_id {ν : Measure ℝ} {lam : ℝ} (h : HasSakhanenkoCond ν lam) :
    Integrable (fun x : ℝ ↦ x) ν := by
  have _ : IsProbabilityMeasure ν := h.isProbabilityMeasure
  refine ((integrable_const (1 : ℝ)).add h.integrable_abs_cube).mono'
    measurable_id.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs]
  rcases le_total |x| 1 with hx | hx
  · linarith [pow_nonneg (abs_nonneg x) 3]
  · have : |x| ≤ |x| ^ 3 := by nlinarith [sq_nonneg (|x|)]
    linarith

lemma integrable_exp_abs {ν : Measure ℝ} {lam t : ℝ} (h : HasSakhanenkoCond ν lam)
    (ht : |t| ≤ lam) :
    Integrable (fun x : ℝ ↦ Real.exp (|t| * |x|)) ν := by
  have _ : IsProbabilityMeasure ν := h.isProbabilityMeasure
  have hexp1 : Integrable (fun x : ℝ ↦ Real.exp (lam * |x|)) ν := by
    refine ((integrable_const (Real.exp lam)).add h.integrable_abs_cube_exp).mono' (by fun_prop)
      (ae_of_all _ fun x ↦ ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    rcases le_total |x| 1 with hx | hx
    · have : Real.exp (lam * |x|) ≤ Real.exp lam :=
        Real.exp_le_exp.mpr (by nlinarith [h.lam_pos.le])
      linarith [mul_nonneg (pow_nonneg (abs_nonneg x) 3) (Real.exp_pos (lam * |x|)).le]
    · have : Real.exp (lam * |x|) ≤ |x| ^ 3 * Real.exp (lam * |x|) :=
        le_mul_of_one_le_left (Real.exp_pos _).le (one_le_pow₀ hx)
      linarith [Real.exp_pos lam]
  refine hexp1.mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht (abs_nonneg x))

lemma integrable_exp_mul {ν : Measure ℝ} {lam t : ℝ} (h : HasSakhanenkoCond ν lam)
    (ht : |t| ≤ lam) :
    Integrable (fun x : ℝ ↦ Real.exp (t * x)) ν := by
  refine (h.integrable_exp_abs ht).mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine Real.exp_le_exp.mpr ?_
  calc t * x ≤ |t * x| := le_abs_self _
    _ = |t| * |x| := abs_mul t x

lemma mem_integrableExpSet_of_abs_le {ν : Measure ℝ} {lam t : ℝ} (h : HasSakhanenkoCond ν lam)
    (ht : |t| ≤ lam) : t ∈ integrableExpSet id ν := by
  simpa [integrableExpSet] using h.integrable_exp_mul ht

lemma abs_cube_exp_integrable_of_le {ν : Measure ℝ} {lam lam' : ℝ} (h : HasSakhanenkoCond ν lam)
    (hle : lam' ≤ lam) :
    Integrable (fun x : ℝ ↦ |x| ^ 3 * Real.exp (lam' * |x|)) ν := by
  refine h.integrable_abs_cube_exp.mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg x) 3)
    (Real.exp_pos _).le)]
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hle (abs_nonneg x)))
    (pow_nonneg (abs_nonneg x) 3)

/-- Monotonicity in the Sakhanenko rate: if `0 < lam' ≤ lam`, then `HasSakhanenkoCond ν lam`
implies `HasSakhanenkoCond ν lam'`. -/
lemma mono {ν : Measure ℝ} {lam lam' : ℝ} (h : HasSakhanenkoCond ν lam)
    (hlam' : 0 < lam') (hle : lam' ≤ lam) :
    HasSakhanenkoCond ν lam' := by
  refine ⟨hlam', h.isProbabilityMeasure, h.integral_id, h.integral_sq_pos,
    h.abs_cube_exp_integrable_of_le hle, ?_⟩
  have hint_le : ∫ x, |x| ^ 3 * Real.exp (lam' * |x|) ∂ν ≤
      ∫ x, |x| ^ 3 * Real.exp (lam * |x|) ∂ν :=
    integral_mono (h.abs_cube_exp_integrable_of_le hle) h.integrable_abs_cube_exp fun x ↦
      mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hle (abs_nonneg x)))
        (pow_nonneg (abs_nonneg x) 3)
  have hnn : 0 ≤ ∫ x, |x| ^ 3 * Real.exp (lam' * |x|) ∂ν :=
    integral_nonneg fun x ↦ mul_nonneg (pow_nonneg (abs_nonneg x) 3) (Real.exp_pos _).le
  calc lam' * ∫ x, |x| ^ 3 * Real.exp (lam' * |x|) ∂ν
      ≤ lam * ∫ x, |x| ^ 3 * Real.exp (lam' * |x|) ∂ν := mul_le_mul_of_nonneg_right hle hnn
    _ ≤ lam * ∫ x, |x| ^ 3 * Real.exp (lam * |x|) ∂ν :=
        mul_le_mul_of_nonneg_left hint_le h.lam_pos.le
    _ ≤ ∫ x, x ^ 2 ∂ν := h.moment_le

/-- Positive scalar rescaling of `HasSakhanenkoCond`: if `ν` satisfies `HasSakhanenkoCond ν lam`
and `c > 0`, then `ν.map (c * ·)` satisfies `HasSakhanenkoCond _ (lam / c)`. -/
lemma smul {ν : Measure ℝ} {lam c : ℝ} (h : HasSakhanenkoCond ν lam) (hc : 0 < c) :
    HasSakhanenkoCond (ν.map (fun x : ℝ ↦ c * x)) (lam / c) := by
  have _ : IsProbabilityMeasure ν := h.isProbabilityMeasure
  have hm : Measurable (fun x : ℝ ↦ c * x) := measurable_const_mul c
  have hprob : IsProbabilityMeasure (ν.map (fun x : ℝ ↦ c * x)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hmean : ∫ y, y ∂(ν.map (fun x : ℝ ↦ c * x)) = 0 := by
    rw [integral_map hm.aemeasurable
      (measurable_id' : Measurable fun y : ℝ ↦ y).aestronglyMeasurable,
      integral_const_mul c (fun x : ℝ ↦ x), h.integral_id, mul_zero]
  have hsq : ∫ y, y ^ 2 ∂(ν.map (fun x : ℝ ↦ c * x)) = c ^ 2 * ∫ x, x ^ 2 ∂ν := by
    rw [integral_map hm.aemeasurable (by fun_prop)]
    simp_rw [mul_pow, integral_const_mul]
  have heq : (fun x : ℝ ↦ |c * x| ^ 3 * Real.exp ((lam / c) * |c * x|)) =
      fun x ↦ c ^ 3 * (|x| ^ 3 * Real.exp (lam * |x|)) := by
    ext x
    rw [abs_mul, abs_of_pos hc, mul_pow, show (lam / c) * (c * |x|) = lam * |x| by
      field_simp [hc.ne']]
    ring
  have hint : Integrable (fun y : ℝ ↦ |y| ^ 3 * Real.exp ((lam / c) * |y|))
      (ν.map (fun x : ℝ ↦ c * x)) := by
    refine (integrable_map_measure (by fun_prop) hm.aemeasurable).mpr ?_
    change Integrable (fun x : ℝ ↦ |c * x| ^ 3 * Real.exp ((lam / c) * |c * x|)) ν
    rw [heq]
    exact h.integrable_abs_cube_exp.const_mul (c ^ 3)
  refine ⟨div_pos h.lam_pos hc, hprob, hmean, ?_, hint, ?_⟩
  · rw [hsq]; positivity [h.integral_sq_pos]
  · rw [integral_map hm.aemeasurable (by fun_prop), hsq]
    simp_rw [heq, integral_const_mul]
    calc (lam / c) * (c ^ 3 * ∫ x, |x| ^ 3 * Real.exp (lam * |x|) ∂ν)
        = c ^ 2 * (lam * ∫ x, |x| ^ 3 * Real.exp (lam * |x|) ∂ν) := by
            field_simp [hc.ne']
      _ ≤ c ^ 2 * ∫ x, x ^ 2 ∂ν := mul_le_mul_of_nonneg_left h.moment_le (sq_nonneg c)

/-- Jensen/Lyapunov bound implied by Sakhanenko's condition: `lam * √(∫ x ^ 2 ∂ν) ≤ 1`. -/
lemma mul_sqrt_integral_sq_le_one {ν : Measure ℝ} {lam : ℝ} (h : HasSakhanenkoCond ν lam) :
    lam * Real.sqrt (∫ x, x ^ 2 ∂ν) ≤ 1 := by
  have _ : IsProbabilityMeasure ν := h.isProbabilityMeasure
  let σ : ℝ := Real.sqrt (∫ x, x ^ 2 ∂ν)
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr h.integral_sq_pos
  have hσ_sq : σ ^ 2 = ∫ x, x ^ 2 ∂ν := Real.sq_sqrt h.integral_sq_pos.le
  have hlyap : σ ^ 3 ≤ ∫ x, |x| ^ 3 ∂ν := by
    have hmono : ∫ x : ℝ, (3 * σ * x ^ 2 - σ ^ 3) ∂ν ≤ ∫ x : ℝ, 2 * |x| ^ 3 ∂ν :=
      integral_mono ((h.integrable_sq.const_mul (3 * σ)).sub (integrable_const _))
        (h.integrable_abs_cube.const_mul 2) fun x ↦ by
          rw [← sq_abs x]
          linarith [mul_nonneg (by positivity : 0 ≤ 2 * |x| + σ) (sq_nonneg (|x| - σ))]
    rw [integral_sub (h.integrable_sq.const_mul _) (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, one_smul, integral_const_mul, ← hσ_sq] at hmono
    linarith
  have hcube_le : ∫ x, |x| ^ 3 ∂ν ≤ ∫ x, |x| ^ 3 * Real.exp (lam * |x|) ∂ν :=
    integral_mono h.integrable_abs_cube h.integrable_abs_cube_exp fun x ↦
      le_mul_of_one_le_right (pow_nonneg (abs_nonneg x) 3)
        (Real.one_le_exp (mul_nonneg h.lam_pos.le (abs_nonneg x)))
  have hcomb : lam * σ ^ 3 ≤ σ ^ 2 := by
    calc lam * σ ^ 3 ≤ lam * ∫ x, |x| ^ 3 ∂ν := mul_le_mul_of_nonneg_left hlyap h.lam_pos.le
      _ ≤ lam * ∫ x, |x| ^ 3 * Real.exp (lam * |x|) ∂ν :=
          mul_le_mul_of_nonneg_left hcube_le h.lam_pos.le
      _ ≤ ∫ x, x ^ 2 ∂ν := h.moment_le
      _ = σ ^ 2 := hσ_sq.symm
  nlinarith [sq_pos_of_pos hσ_pos]

/-- **Sakhanenko Exponential MGF Bound**: if `ν` satisfies `HasSakhanenkoCond ν lam`, then for
all `|t| ≤ lam` (and in particular for all `|t| ≤ lam / 3`),
`∫ x, Real.exp (t * x) ∂ν ≤ Real.exp (t ^ 2 * ∫ x, x ^ 2 ∂ν)`. -/
theorem mgf_le_exp {ν : Measure ℝ} {lam t : ℝ} (h : HasSakhanenkoCond ν lam) (ht : |t| ≤ lam) :
    ∫ x, Real.exp (t * x) ∂ν ≤ Real.exp (t ^ 2 * ∫ x, x ^ 2 ∂ν) := by
  have _ : IsProbabilityMeasure ν := h.isProbabilityMeasure
  have hexp_pt : ∀ x : ℝ,
      Real.exp (t * x) ≤ 1 + t * x + t ^ 2 / 2 * x ^ 2 +
        (|t| ^ 3 / 6) * (|x| ^ 3 * Real.exp (lam * |x|)) := fun x ↦ by
    have hbase := exp_le_one_add_quad_add_cube_mul_exp_abs (t * x)
    have hpow : (t * x) ^ 2 / 2 = t ^ 2 / 2 * x ^ 2 := by ring
    have hcube : |t * x| ^ 3 = |t| ^ 3 * |x| ^ 3 := by rw [abs_mul, mul_pow]
    have hexp_le : Real.exp |t * x| ≤ Real.exp (lam * |x|) := by
      rw [abs_mul]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht (abs_nonneg x))
    have hle_term : |t * x| ^ 3 / 6 * Real.exp |t * x| ≤
        (|t| ^ 3 / 6) * (|x| ^ 3 * Real.exp (lam * |x|)) := by
      rw [hcube]
      calc |t| ^ 3 * |x| ^ 3 / 6 * Real.exp |t * x|
          = (|t| ^ 3 / 6) * (|x| ^ 3 * Real.exp |t * x|) := by ring
        _ ≤ (|t| ^ 3 / 6) * (|x| ^ 3 * Real.exp (lam * |x|)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hexp_le (pow_nonneg (abs_nonneg x) 3)) (by positivity)
    linarith
  have hi0 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) ν := integrable_const (1 : ℝ)
  have hi1 : Integrable (fun x : ℝ ↦ t * x) ν := h.integrable_id.const_mul t
  have hi2 : Integrable (fun x : ℝ ↦ t ^ 2 / 2 * x ^ 2) ν := h.integrable_sq.const_mul (t ^ 2 / 2)
  have hi3 : Integrable (fun x : ℝ ↦ (|t| ^ 3 / 6) * (|x| ^ 3 * Real.exp (lam * |x|))) ν :=
    h.integrable_abs_cube_exp.const_mul (|t| ^ 3 / 6)
  have hi01 : Integrable (fun x : ℝ ↦ 1 + t * x) ν := hi0.add hi1
  have hi012 : Integrable (fun x : ℝ ↦ 1 + t * x + t ^ 2 / 2 * x ^ 2) ν := hi01.add hi2
  have hint_rhs : Integrable (fun x : ℝ ↦
      1 + t * x + t ^ 2 / 2 * x ^ 2 +
        (|t| ^ 3 / 6) * (|x| ^ 3 * Real.exp (lam * |x|))) ν :=
    hi012.add hi3
  have hint_lhs : Integrable (fun x : ℝ ↦ Real.exp (t * x)) ν := h.integrable_exp_mul ht
  have hmono : ∫ x, Real.exp (t * x) ∂ν ≤
      1 + 0 + t ^ 2 / 2 * (∫ x, x ^ 2 ∂ν) +
        (|t| ^ 3 / 6) * ∫ x, |x| ^ 3 * Real.exp (lam * |x|) ∂ν := by
    have h1 := integral_mono hint_lhs hint_rhs hexp_pt
    have heq : ∫ x, (1 + t * x + t ^ 2 / 2 * x ^ 2 +
        (|t| ^ 3 / 6) * (|x| ^ 3 * Real.exp (lam * |x|))) ∂ν =
        1 + 0 + t ^ 2 / 2 * (∫ x, x ^ 2 ∂ν) +
          (|t| ^ 3 / 6) * ∫ x, |x| ^ 3 * Real.exp (lam * |x|) ∂ν := by
      rw [integral_add hi012 hi3, integral_add hi01 hi2, integral_add hi0 hi1,
        integral_const, probReal_univ, one_smul, integral_const_mul, h.integral_id, mul_zero,
        integral_const_mul, integral_const_mul]
    linarith
  have hthird : (|t| ^ 3 / 6) * ∫ x, |x| ^ 3 * Real.exp (lam * |x|) ∂ν ≤
      t ^ 2 / 2 * ∫ x, x ^ 2 ∂ν := by
    have hcoeff : |t| ^ 3 / 6 = (|t| ^ 2 / (6 * lam)) * (|t| * lam) := by
      rw [pow_succ, sq_abs]; field_simp [h.lam_pos.ne']
    have hmul_le : |t| ^ 3 / 6 * ∫ x, |x| ^ 3 * Real.exp (lam * |x|) ∂ν =
        (|t| ^ 2 / (6 * lam)) * (|t| * (lam * ∫ x, |x| ^ 3 * Real.exp (lam * |x|) ∂ν)) := by
      rw [hcoeff]; ring
    rw [hmul_le]
    have h1 : |t| * (lam * ∫ x, |x| ^ 3 * Real.exp (lam * |x|) ∂ν) ≤ lam * ∫ x, x ^ 2 ∂ν := by
      have hnn : 0 ≤ lam * ∫ x, |x| ^ 3 * Real.exp (lam * |x|) ∂ν :=
        mul_nonneg h.lam_pos.le (integral_nonneg fun x ↦
          mul_nonneg (pow_nonneg (abs_nonneg x) 3) (Real.exp_pos _).le)
      exact (mul_le_mul_of_nonneg_right ht hnn).trans
        (mul_le_mul_of_nonneg_left h.moment_le h.lam_pos.le)
    have hdiv_nn : 0 ≤ |t| ^ 2 / (6 * lam) :=
      div_nonneg (sq_nonneg _) (mul_pos (by norm_num) h.lam_pos).le
    calc (|t| ^ 2 / (6 * lam)) * (|t| * (lam * ∫ x, |x| ^ 3 * Real.exp (lam * |x|) ∂ν))
        ≤ (|t| ^ 2 / (6 * lam)) * (lam * ∫ x, x ^ 2 ∂ν) :=
          mul_le_mul_of_nonneg_left h1 hdiv_nn
      _ = t ^ 2 / 6 * ∫ x, x ^ 2 ∂ν := by
          rw [sq_abs]; field_simp [h.lam_pos.ne']
      _ ≤ t ^ 2 / 2 * ∫ x, x ^ 2 ∂ν := by
          nlinarith [sq_nonneg t, h.integral_sq_pos]
  have hbound : ∫ x, Real.exp (t * x) ∂ν ≤ 1 + t ^ 2 * ∫ x, x ^ 2 ∂ν := by linarith
  exact hbound.trans (by linarith [Real.add_one_le_exp (t ^ 2 * ∫ x, x ^ 2 ∂ν)])

end HasSakhanenkoCond

/-- **Subexponential Quadratic MGF Bound**: if `ν` is a centered probability measure satisfying
`∫ exp (lam * |x|) ∂ν ≤ c₁` for `lam > 0`, then for all `|t| ≤ lam / 2`,
`∫ exp (t * x) ∂ν ≤ exp (4 * c₁ / lam ^ 2 * t ^ 2)`. -/
theorem mgf_le_exp_of_integrable_exp_abs {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hmean : ∫ x, x ∂ν = 0) {lam c₁ t : ℝ} (hlam : 0 < lam)
    (hexp : Integrable (fun x : ℝ ↦ Real.exp (lam * |x|)) ν)
    (hc₁ : ∫ x, Real.exp (lam * |x|) ∂ν ≤ c₁) (ht : |t| ≤ lam / 2) :
    ∫ x, Real.exp (t * x) ∂ν ≤ Real.exp ((4 * c₁ / lam ^ 2) * t ^ 2) := by
  have hint_id : Integrable (fun x : ℝ ↦ x) ν := by
    refine (hexp.const_mul (1 / lam)).mono' measurable_id.aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs]
    have h1 : lam * |x| ≤ Real.exp (lam * |x|) := by linarith [Real.add_one_le_exp (lam * |x|)]
    calc |x| = (1 / lam) * (lam * |x|) := by field_simp [hlam.ne']
      _ ≤ (1 / lam) * Real.exp (lam * |x|) := mul_le_mul_of_nonneg_left h1 (by positivity)
  have hint_lhs : Integrable (fun x : ℝ ↦ Real.exp (t * x)) ν := by
    refine hexp.mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.mpr ?_
    calc t * x ≤ |t * x| := le_abs_self _
      _ = |t| * |x| := abs_mul t x
      _ ≤ lam * |x| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg x)
  have hexp_pt : ∀ x : ℝ,
      Real.exp (t * x) ≤ 1 + t * x + (4 * t ^ 2 / lam ^ 2) * Real.exp (lam * |x|) := fun x ↦ by
    have h1 := exp_le_one_add_sq_mul_exp_abs (t * x)
    have hx2 : x ^ 2 ≤ (8 / lam ^ 2) * Real.exp (lam / 2 * |x|) := by
      have hy : (lam / 2 * |x|) ^ 2 / 2 ≤ Real.exp (lam / 2 * |x|) := by
        have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ lam / 2 * |x| by positivity) 3
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
        norm_num at hsum
        linarith [show 0 ≤ lam / 2 * |x| by positivity]
      calc x ^ 2 = (8 / lam ^ 2) * ((lam / 2 * |x|) ^ 2 / 2) := by
            rw [mul_pow, sq_abs]; field_simp [hlam.ne']; ring
        _ ≤ (8 / lam ^ 2) * Real.exp (lam / 2 * |x|) :=
            mul_le_mul_of_nonneg_left hy (by positivity)
    have htx_exp : Real.exp |t * x| ≤ Real.exp (lam / 2 * |x|) := by
      rw [abs_mul]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht (abs_nonneg x))
    have hterm : (t * x) ^ 2 / 2 * Real.exp |t * x| ≤
        (4 * t ^ 2 / lam ^ 2) * Real.exp (lam * |x|) := by
      calc (t * x) ^ 2 / 2 * Real.exp |t * x|
          = (t ^ 2 / 2) * (x ^ 2 * Real.exp |t * x|) := by ring
        _ ≤ (t ^ 2 / 2) * ((8 / lam ^ 2 * Real.exp (lam / 2 * |x|)) *
              Real.exp (lam / 2 * |x|)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hx2 htx_exp (Real.exp_pos _).le (by positivity)) (by positivity)
        _ = (4 * t ^ 2 / lam ^ 2) * (Real.exp (lam / 2 * |x|) * Real.exp (lam / 2 * |x|)) := by
            ring
        _ = (4 * t ^ 2 / lam ^ 2) * Real.exp (lam * |x|) := by
            rw [← Real.exp_add, show lam / 2 * |x| + lam / 2 * |x| = lam * |x| by ring]
    linarith
  have hi0 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) ν := integrable_const (1 : ℝ)
  have hi1 : Integrable (fun x : ℝ ↦ t * x) ν := hint_id.const_mul t
  have hi2 : Integrable (fun x : ℝ ↦ (4 * t ^ 2 / lam ^ 2) * Real.exp (lam * |x|)) ν :=
    hexp.const_mul (4 * t ^ 2 / lam ^ 2)
  have hi01 : Integrable (fun x : ℝ ↦ 1 + t * x) ν := hi0.add hi1
  have hint_rhs : Integrable (fun x : ℝ ↦
      1 + t * x + (4 * t ^ 2 / lam ^ 2) * Real.exp (lam * |x|)) ν :=
    hi01.add hi2
  have hmono := integral_mono hint_lhs hint_rhs hexp_pt
  rw [integral_add hi01 hi2, integral_add hi0 hi1,
    integral_const, probReal_univ, one_smul, integral_const_mul, hmean, mul_zero, add_zero,
    integral_const_mul] at hmono
  have hmul : (4 * t ^ 2 / lam ^ 2) * ∫ x, Real.exp (lam * |x|) ∂ν ≤
      (4 * c₁ / lam ^ 2) * t ^ 2 := by
    calc (4 * t ^ 2 / lam ^ 2) * ∫ x, Real.exp (lam * |x|) ∂ν
        ≤ (4 * t ^ 2 / lam ^ 2) * c₁ := mul_le_mul_of_nonneg_left hc₁ (by positivity)
      _ = (4 * c₁ / lam ^ 2) * t ^ 2 := by ring
  have hbound : ∫ x, Real.exp (t * x) ∂ν ≤ 1 + (4 * c₁ / lam ^ 2) * t ^ 2 := by linarith
  exact hbound.trans (by linarith [Real.add_one_le_exp ((4 * c₁ / lam ^ 2) * t ^ 2)])

/-- Law of the finite sum `∑ i : Fin n, X_i` for independent laws `μ : Fin n → Measure ℝ`. -/
noncomputable def finsetSumLaw {n : ℕ} (μ : Fin n → Measure ℝ) : Measure ℝ :=
  (Measure.pi μ).map (fun x : Fin n → ℝ ↦ ∑ i : Fin n, x i)

lemma finsetSumLaw_def {n : ℕ} (μ : Fin n → Measure ℝ) :
    finsetSumLaw μ = (Measure.pi μ).map (fun x : Fin n → ℝ ↦ ∑ i : Fin n, x i) := rfl

@[simp]
lemma finsetSumLaw_zero (μ : Fin 0 → Measure ℝ) : finsetSumLaw μ = Measure.dirac 0 := by
  have _ : ∀ i : Fin 0, IsProbabilityMeasure (μ i) := fun i ↦ Fin.elim0 i
  have _ : IsProbabilityMeasure (Measure.pi μ) := inferInstance
  rw [finsetSumLaw_def]
  have h0 : (fun x : Fin 0 → ℝ ↦ ∑ i : Fin 0, x i) = fun _ ↦ (0 : ℝ) := by ext x; simp
  rw [h0, Measure.map_const, measure_univ, one_smul]

@[simp]
lemma finsetSumLaw_one (μ : Fin 1 → Measure ℝ) [IsProbabilityMeasure (μ 0)] :
    finsetSumLaw μ = μ 0 := by
  have _ : ∀ i : Fin 1, IsProbabilityMeasure (μ i) := fun i ↦ by
    rw [Fin.eq_zero i]; infer_instance
  rw [finsetSumLaw_def]
  have hsum : (fun x : Fin 1 → ℝ ↦ ∑ i : Fin 1, x i) = fun x ↦ x 0 := by ext x; simp
  rw [hsum]
  exact (measurePreserving_eval μ 0).map_eq

instance isProbabilityMeasure_finsetSumLaw {n : ℕ} (μ : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] : IsProbabilityMeasure (finsetSumLaw μ) := by
  unfold finsetSumLaw
  exact (Measure.isProbabilityMeasure_map_iff
    (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i).aemeasurable).mpr inferInstance

lemma hasLaw_sum_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {X : Fin n → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X P) :
    HasLaw (fun ω ↦ ∑ i : Fin n, X i ω) (finsetSumLaw (fun i ↦ P.map (X i))) P := by
  have hpi : P.map (fun ω i ↦ X i ω) = Measure.pi (fun i ↦ P.map (X i)) :=
    (iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (hX i).aemeasurable)).mp hind
  have hsum_meas : Measurable (fun x : Fin n → ℝ ↦ ∑ i : Fin n, x i) :=
    Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i
  have hvec_meas : Measurable (fun (ω : Ω) (i : Fin n) ↦ X i ω) := measurable_pi_iff.mpr hX
  refine ⟨(Finset.measurable_sum _ fun i _ ↦ hX i).aemeasurable, ?_⟩
  rw [finsetSumLaw_def, ← hpi, Measure.map_map hsum_meas hvec_meas]
  rfl

/-- **Truncated Sum Quadratic Exponential Moment Bound**: for independent random variables `X_i`
satisfying `HasSakhanenkoCond (P.map (X i)) lam`, letting `S_n = ∑ i, X_i`, `B_n = √(E S_n ^ 2)`,
`S_n^* = S_n * 1(|S_n| ≤ B_n ^ 2)`, and `c₁ = (1 / 4) * min (lam / 3) (1 / 2)`,
`∫ ω, exp (c₁ * (S_n^* ω / B_n) ^ 2) ∂P ≤ 1 + 2 / c₁`. -/
theorem truncSq_exp_moment_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) {X : Fin n → Ω → ℝ} {lam : ℝ}
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hsakh : ∀ i, HasSakhanenkoCond (P.map (X i)) lam) :
    let S : Ω → ℝ := fun ω ↦ ∑ i : Fin n, X i ω
    let Bsq : ℝ := ∫ ω, S ω ^ 2 ∂P
    let Sstar : Ω → ℝ := fun ω ↦ if |S ω| ≤ Bsq then S ω else 0
    let c₁ : ℝ := (1 / 4 : ℝ) * min (lam / 3) (1 / 2)
    Integrable (fun ω ↦ Real.exp (c₁ * (Sstar ω ^ 2 / Bsq))) P ∧
      ∫ ω, Real.exp (c₁ * (Sstar ω ^ 2 / Bsq)) ∂P ≤ 1 + 2 / c₁ := by
  intro S Bsq Sstar c₁
  have hlam : 0 < lam := (hsakh ⟨0, hn⟩).lam_pos
  have hc₁_pos : 0 < c₁ := by dsimp only [c₁]; positivity
  set c₂ : ℝ := 2 * c₁
  have hc₂_pos : 0 < c₂ := by positivity
  have hc₂_le_lam : 2 * c₂ ≤ lam / 3 := by
    dsimp only [c₂, c₁]
    linarith [min_le_left (lam / 3) (1 / 2)]
  have hc₂_le_half : 2 * c₂ ≤ 1 / 2 := by
    dsimp only [c₂, c₁]
    linarith [min_le_right (lam / 3) (1 / 2)]
  have hX_sq_int : ∀ i : Fin n, Integrable (fun ω ↦ X i ω ^ 2) P := fun i ↦ by
    have h1 := (hsakh i).integrable_sq
    rwa [integrable_map_measure (by fun_prop) (hX i).aemeasurable] at h1
  have hX_mean : ∀ i : Fin n, ∫ ω, X i ω ∂P = 0 := fun i ↦ by
    have h1 := (hsakh i).integral_id
    rwa [integral_map (hX i).aemeasurable (f := fun y : ℝ ↦ y)
      continuous_id.aestronglyMeasurable] at h1
  have hX_int : ∀ i : Fin n, Integrable (X i) P := fun i ↦ by
    have h1 : Integrable (fun y : ℝ ↦ y) (P.map (X i)) := (hsakh i).integrable_id
    exact (integrable_map_measure (measurable_id' : Measurable fun y : ℝ ↦ y).aestronglyMeasurable
      (hX i).aemeasurable).mp h1
  have hBsq_eq : Bsq = ∑ i : Fin n, ∫ ω, X i ω ^ 2 ∂P := by
    dsimp only [Bsq, S]
    have hsq_exp : ∀ ω, (∑ i : Fin n, X i ω) ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n, X i ω * X j ω := fun ω ↦ by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
    simp_rw [hsq_exp]
    have hint_ij : ∀ i j : Fin n, Integrable (fun ω ↦ X i ω * X j ω) P := fun i j ↦ by
      by_cases hij : i = j
      · subst hij; simpa only [sq] using hX_sq_int i
      · exact (hind.indepFun hij).integrable_mul (hX_int i) (hX_int j)
    rw [integral_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ hint_ij i j]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ hint_ij i j, Finset.sum_eq_single i]
    · simp_rw [sq]
    · intro j _ hji
      rw [(hind.indepFun hji.symm).integral_fun_mul_eq_mul_integral
        (hX_int i).aestronglyMeasurable (hX_int j).aestronglyMeasurable,
        hX_mean i, zero_mul]
    · intro hnot; exact (hnot (Finset.mem_univ i)).elim
  have hBsq_pos : 0 < Bsq := by
    rw [hBsq_eq]
    refine Finset.sum_pos' (fun i _ ↦ integral_nonneg fun ω ↦ sq_nonneg (X i ω))
      ⟨⟨0, hn⟩, Finset.mem_univ _, ?_⟩
    have h0 := (hsakh ⟨0, hn⟩).integral_sq_pos
    rwa [integral_map (hX ⟨0, hn⟩).aemeasurable (by fun_prop)] at h0
  set B : ℝ := Real.sqrt Bsq
  have hB_pos : 0 < B := Real.sqrt_pos.mpr hBsq_pos
  have hB_sq : B ^ 2 = Bsq := Real.sq_sqrt hBsq_pos.le
  have hprob_le_one : ∀ u : Set Ω, P.real u ≤ 1 := fun u ↦
    (measureReal_mono (subset_univ u)).trans_eq probReal_univ
  have htail : ∀ x : ℝ, 0 ≤ x → P.real {ω | x < Sstar ω ^ 2 / Bsq} ≤ 2 * Real.exp (-c₂ * x) := by
    intro x hx
    by_cases hbig : Bsq < x
    · have hempty : {ω | x < Sstar ω ^ 2 / Bsq} = ∅ := by
        ext ω
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
        have hle_Bsq : Sstar ω ^ 2 ≤ Bsq ^ 2 := by
          dsimp only [Sstar]
          split_ifs with hS
          · rw [← sq_abs (S ω)]; exact pow_le_pow_left₀ (abs_nonneg _) hS 2
          · rw [sq, mul_zero]; exact sq_nonneg Bsq
        rw [div_le_iff₀ hBsq_pos]
        calc Sstar ω ^ 2 ≤ Bsq ^ 2 := hle_Bsq
          _ = Bsq * Bsq := sq Bsq
          _ ≤ x * Bsq := mul_le_mul_of_nonneg_right hbig.le hBsq_pos.le
      rw [hempty, measureReal_empty]
      positivity
    · replace hbig : x ≤ Bsq := not_lt.mp hbig
      set t : ℝ := 2 * c₂ * Real.sqrt x
      have ht_nn : 0 ≤ t := by positivity
      have ht_B_le : t / B ≤ lam / 3 := by
        have hsqrt_le : Real.sqrt x ≤ B := Real.sqrt_le_sqrt hbig
        calc t / B = 2 * c₂ * (Real.sqrt x / B) := by dsimp only [t]; ring
          _ ≤ 2 * c₂ * 1 :=
              mul_le_mul_of_nonneg_left ((div_le_one hB_pos).mpr hsqrt_le) (by positivity)
          _ = 2 * c₂ := mul_one _
          _ ≤ lam / 3 := hc₂_le_lam
      have hside : ∀ s : ℝ, s = t / B ∨ s = -(t / B) →
          P.real {ω | Real.sqrt x * B < s / (t / B) * S ω} ≤ Real.exp (-c₂ * x) := by
        intro s hs
        have habs_s : |s| ≤ lam := by
          rcases hs with rfl | rfl
          · rw [abs_of_nonneg (div_nonneg ht_nn hB_pos.le)]; linarith
          · rw [abs_neg, abs_of_nonneg (div_nonneg ht_nn hB_pos.le)]; linarith
        have hprod_eq : (fun ω ↦ Real.exp (s * S ω)) =
            fun ω ↦ ∏ i : Fin n, Real.exp (s * X i ω) := by
          ext ω; simp only [S, Finset.mul_sum, Real.exp_sum]
        have hind_exp : iIndepFun (fun i ω ↦ Real.exp (s * X i ω)) P :=
          hind.comp (fun _ u ↦ Real.exp (s * u)) (fun _ ↦ by fun_prop)
        have hint_i : ∀ i : Fin n, Integrable (fun ω ↦ Real.exp (s * X i ω)) P := fun i ↦ by
          have h1 := (hsakh i).integrable_exp_mul habs_s
          rwa [integrable_map_measure (by fun_prop) (hX i).aemeasurable] at h1
        have hmgf_prod : ∫ ω, Real.exp (s * S ω) ∂P ≤ Real.exp (s ^ 2 * Bsq) := by
          rw [hprod_eq, hind_exp.integral_fun_prod_eq_prod_integral fun i ↦
            (hint_i i).aestronglyMeasurable]
          have hle_i : ∀ i : Fin n,
              ∫ ω, Real.exp (s * X i ω) ∂P ≤ Real.exp (s ^ 2 * ∫ ω, X i ω ^ 2 ∂P) := fun i ↦ by
            have h1 := (hsakh i).mgf_le_exp habs_s
            rwa [integral_map (hX i).aemeasurable (by fun_prop),
              integral_map (hX i).aemeasurable (by fun_prop)] at h1
          calc ∏ i : Fin n, ∫ ω, Real.exp (s * X i ω) ∂P
              ≤ ∏ i : Fin n, Real.exp (s ^ 2 * ∫ ω, X i ω ^ 2 ∂P) :=
                Finset.prod_le_prod₀ (fun i _ ↦ integral_nonneg fun _ ↦ (Real.exp_pos _).le)
                  fun i _ ↦ hle_i i
            _ = Real.exp (∑ i : Fin n, s ^ 2 * ∫ ω, X i ω ^ 2 ∂P) := (Real.exp_sum _ _).symm
            _ = Real.exp (s ^ 2 * Bsq) := by rw [← Finset.mul_sum, ← hBsq_eq]
        have hint_S : Integrable (fun ω ↦ Real.exp (s * S ω)) P := by
          have hpi : P.map (fun ω i ↦ X i ω) = Measure.pi (fun i ↦ P.map (X i)) :=
            hind.map_fun_eq_pi_map (fun i ↦ (hX i).aemeasurable)
          have hvec : Measurable (fun ω (i : Fin n) ↦ X i ω) := measurable_pi_iff.mpr hX
          have hint_pi : Integrable (fun z : Fin n → ℝ ↦ ∏ i : Fin n, Real.exp (s * z i))
              (Measure.pi fun i ↦ P.map (X i)) :=
            Integrable.fintype_prod fun i ↦ (hsakh i).integrable_exp_mul habs_s
          have hm_prod : Measurable (fun z : Fin n → ℝ ↦ ∏ i : Fin n, Real.exp (s * z i)) :=
            Finset.measurable_prod _ fun i _ ↦
              Real.measurable_exp.comp (measurable_const.mul (measurable_pi_apply i))
          rw [← hpi, integrable_map_measure hm_prod.aestronglyMeasurable hvec.aemeasurable]
            at hint_pi
          simpa only [Function.comp_def, ← hprod_eq] using hint_pi
        rcases eq_or_lt_of_le hx with rfl | hx_pos
        · simp only [Real.sqrt_zero, zero_mul, Real.exp_zero, mul_zero]
          exact hprob_le_one _
        · have ht_pos : 0 < t := by positivity
          have hsb : 0 < t / B := div_pos ht_pos hB_pos
          have hmul_sub : {ω | Real.sqrt x * B < s / (t / B) * S ω} ⊆
              {ω | Real.exp (t * Real.sqrt x) ≤ Real.exp (s * S ω)} := by
            intro ω hω
            refine Real.exp_le_exp.mpr ?_
            rcases hs with rfl | rfl
            · simp only [mem_ofPred_eq, div_self hsb.ne', one_mul] at hω
              have h1 := mul_le_mul_of_nonneg_left hω.le hsb.le
              rwa [show (t / B) * (Real.sqrt x * B) = t * Real.sqrt x by
                field_simp [hB_pos.ne']] at h1
            · simp only [mem_ofPred_eq, neg_div, div_self hsb.ne', neg_one_mul] at hω
              have h1 := mul_le_mul_of_nonneg_left hω.le hsb.le
              have h2 : (t / B) * (-S ω) = -(t / B) * S ω := by ring
              rwa [show (t / B) * (Real.sqrt x * B) = t * Real.sqrt x by
                field_simp [hB_pos.ne'], h2] at h1
          have hmk := mul_meas_ge_le_integral_of_nonneg
            (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) hint_S (Real.exp (t * Real.sqrt x))
          have hprob_le : Real.exp (t * Real.sqrt x) *
              P.real {ω | Real.sqrt x * B < s / (t / B) * S ω} ≤ Real.exp (s ^ 2 * Bsq) :=
            (mul_le_mul_of_nonneg_left (measureReal_mono hmul_sub) (Real.exp_pos _).le).trans
              (hmk.trans hmgf_prod)
          have hs_sq : s ^ 2 * Bsq = t ^ 2 := by
            rcases hs with rfl | rfl
            · rw [div_pow, hB_sq]; field_simp [hBsq_pos.ne']
            · rw [neg_sq, div_pow, hB_sq]; field_simp [hBsq_pos.ne']
          rw [hs_sq] at hprob_le
          have hexp_eq : -t * Real.sqrt x + t ^ 2 ≤ -c₂ * x := by
            have hsqrt_sq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx_pos.le
            have ht_eq : -t * Real.sqrt x + t ^ 2 = -(2 * c₂ - 4 * c₂ ^ 2) * x := by
              dsimp only [t]; nlinarith [hsqrt_sq]
            have hc2_bd : 4 * c₂ ^ 2 ≤ c₂ := by nlinarith
            nlinarith [hx_pos]
          calc P.real {ω | Real.sqrt x * B < s / (t / B) * S ω}
              = Real.exp (-t * Real.sqrt x) *
                  (Real.exp (t * Real.sqrt x) *
                    P.real {ω | Real.sqrt x * B < s / (t / B) * S ω}) := by
                rw [← mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_mul]
            _ ≤ Real.exp (-t * Real.sqrt x) * Real.exp (t ^ 2) :=
                mul_le_mul_of_nonneg_left hprob_le (Real.exp_pos _).le
            _ = Real.exp (-t * Real.sqrt x + t ^ 2) := (Real.exp_add _ _).symm
            _ ≤ Real.exp (-c₂ * x) := Real.exp_le_exp.mpr hexp_eq
      rcases eq_or_lt_of_le hx with rfl | hx_pos
      · calc P.real {ω | 0 < Sstar ω ^ 2 / Bsq} ≤ 1 := hprob_le_one _
          _ ≤ 2 * Real.exp (-c₂ * 0) := by simp
      · have ht_pos : 0 < t := by positivity
        have hsb : 0 < t / B := div_pos ht_pos hB_pos
        have hsub : {ω | x < Sstar ω ^ 2 / Bsq} ⊆
            {ω | Real.sqrt x * B < S ω} ∪ {ω | Real.sqrt x * B < -S ω} := by
          intro ω hω
          rw [mem_ofPred_eq, lt_div_iff₀ hBsq_pos] at hω
          have hS_pos : 0 < |Sstar ω| := by
            have hsq_pos : 0 < Sstar ω ^ 2 := lt_of_le_of_lt (by positivity) hω
            exact abs_pos.mpr (sq_pos_iff.mp hsq_pos)
          have hS_gt : Real.sqrt (x * Bsq) < |Sstar ω| := by
            rw [Real.sqrt_lt' hS_pos, sq_abs]
            exact hω
          have hSstar_le : |Sstar ω| ≤ |S ω| := by
            dsimp only [Sstar]; split_ifs <;> simp [abs_nonneg]
          have hsqrt_prod : Real.sqrt (x * Bsq) = Real.sqrt x * B := by
            rw [Real.sqrt_mul hx_pos.le]
          have hS_abs : Real.sqrt x * B < |S ω| := lt_of_lt_of_le (hsqrt_prod ▸ hS_gt) hSstar_le
          rcases le_total 0 (S ω) with hS0 | hS0
          · exact Or.inl (by rwa [abs_of_nonneg hS0] at hS_abs)
          · exact Or.inr (by rwa [abs_of_nonpos hS0] at hS_abs)
        have hpos := hside (t / B) (Or.inl rfl)
        have hneg := hside (-(t / B)) (Or.inr rfl)
        simp only [div_self hsb.ne', one_mul, neg_div, neg_one_mul] at hpos hneg
        calc P.real {ω | x < Sstar ω ^ 2 / Bsq}
            ≤ P.real ({ω | Real.sqrt x * B < S ω} ∪ {ω | Real.sqrt x * B < -S ω}) :=
              measureReal_mono hsub
          _ ≤ P.real {ω | Real.sqrt x * B < S ω} + P.real {ω | Real.sqrt x * B < -S ω} :=
              measureReal_union_le _ _
          _ ≤ Real.exp (-c₂ * x) + Real.exp (-c₂ * x) := add_le_add hpos hneg
          _ = 2 * Real.exp (-c₂ * x) := by ring
  have hS_meas : Measurable S := Finset.measurable_sum _ fun i _ ↦ hX i
  have hSstar_meas : Measurable Sstar :=
    Measurable.ite (measurableSet_le (continuous_abs.measurable.comp hS_meas) measurable_const)
      hS_meas measurable_const
  let f : Ω → ℝ := fun ω ↦ Real.exp (c₁ * (Sstar ω ^ 2 / Bsq))
  have hf_meas : Measurable f := by
    dsimp only [f]
    exact Real.measurable_exp.comp (measurable_const.mul ((hSstar_meas.pow_const 2).div_const Bsq))
  have hf_nn : ∀ ω, 0 ≤ f ω := fun ω ↦ (Real.exp_pos _).le
  have hlayer : ∫⁻ ω, ENNReal.ofReal (f ω) ∂P = ∫⁻ t in Ioi (0 : ℝ), P {ω | t < f ω} :=
    lintegral_eq_lintegral_meas_lt P (Eventually.of_forall hf_nn) hf_meas.aemeasurable
  have hpart1 : ∫⁻ t in Ioc (0 : ℝ) 1, P {ω | t < f ω} ≤ ENNReal.ofReal 1 := by
    calc ∫⁻ t in Ioc (0 : ℝ) 1, P {ω | t < f ω}
        ≤ ∫⁻ _ in Ioc (0 : ℝ) 1, (1 : ℝ≥0∞) :=
          setLIntegral_mono' measurableSet_Ioc fun _ _ ↦ prob_le_one
      _ = ENNReal.ofReal 1 := by simp [Real.volume_Ioc]
  have hpart2 : ∫⁻ t in Ioi (1 : ℝ), P {ω | t < f ω} ≤ ENNReal.ofReal 2 := by
    have hpt : ∀ t ∈ Ioi (1 : ℝ), P {ω | t < f ω} ≤ ENNReal.ofReal (2 * t ^ (-2 : ℝ)) := by
      intro t ht
      have ht1 : (1 : ℝ) < t := ht
      have ht_pos : 0 < t := by linarith
      have hlog_pos : 0 < Real.log t := Real.log_pos ht1
      have hx_nn : 0 ≤ Real.log t / c₁ := div_nonneg hlog_pos.le hc₁_pos.le
      have hsub : {ω | t < f ω} = {ω | Real.log t / c₁ < Sstar ω ^ 2 / Bsq} := by
        ext ω
        simp only [f, mem_ofPred_eq]
        rw [← Real.log_lt_iff_lt_exp ht_pos, div_lt_iff₀' hc₁_pos]
      rw [hsub, ← ENNReal.ofReal_toReal (measure_ne_top P _), ← Measure.real]
      refine ENNReal.ofReal_le_ofReal ?_
      refine (htail (Real.log t / c₁) hx_nn).trans_eq ?_
      have hexp_eq : -c₂ * (Real.log t / c₁) = (-2 : ℝ) * Real.log t := by
        dsimp only [c₂]; field_simp [hc₁_pos.ne']
      rw [hexp_eq, mul_comm (-2 : ℝ) (Real.log t), Real.exp_mul, Real.exp_log ht_pos]
    have hle : ∫⁻ t in Ioi (1 : ℝ), P {ω | t < f ω} ≤
        ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (2 * t ^ (-2 : ℝ)) :=
      setLIntegral_mono' measurableSet_Ioi hpt
    have hint_rpow : IntegrableOn (fun t : ℝ ↦ 2 * t ^ (-2 : ℝ)) (Ioi (1 : ℝ)) volume :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul 2
    have hnn_rpow : ∀ᵐ t ∂volume.restrict (Ioi (1 : ℝ)), 0 ≤ 2 * t ^ (-2 : ℝ) :=
      (ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦
        mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith [ht.out]) _)
    have hval : ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (2 * t ^ (-2 : ℝ)) = ENNReal.ofReal 2 := by
      rw [← ofReal_integral_eq_lintegral_ofReal hint_rpow hnn_rpow,
        integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one]
      norm_num
    exact hle.trans_eq hval
  have hlint_le : ∫⁻ ω, ENNReal.ofReal (f ω) ∂P ≤ ENNReal.ofReal 3 := by
    rw [hlayer, ← Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 1),
      lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same,
      show (3 : ℝ) = 1 + 2 by norm_num, ENNReal.ofReal_add zero_le_one (by norm_num)]
    exact add_le_add hpart1 hpart2
  have hint_f : Integrable f P := by
    refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, show (fun ω ↦ ‖f ω‖ₑ) = fun ω ↦ ENNReal.ofReal (f ω) from
      funext fun ω ↦ Real.eNorm_eq_ofReal (hf_nn ω)]
    exact lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top
  refine ⟨hint_f, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hf_nn) hint_f.aestronglyMeasurable]
  have hc₁_le_one : c₁ ≤ 1 := by
    dsimp only [c₁]
    linarith [min_le_right (lam / 3) (1 / 2)]
  have hthree_le : (3 : ℝ) ≤ 1 + 2 / c₁ := by
    have : 2 ≤ 2 / c₁ := (le_div_iff₀ hc₁_pos).mpr (by linarith)
    linarith
  exact ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint_le).trans_eq
    (ENNReal.toReal_ofReal (by norm_num))).trans hthree_le

/-- Non-i.i.d. Sakhanenko sum class `\mathfrak{D}(\lambda)` for a finite sequence of independent
laws `μ : Fin n → Measure ℝ`. -/
def IsSakhanenkoSum {n : ℕ} (μ : Fin n → Measure ℝ) (lam : ℝ) : Prop :=
  0 < lam ∧ 0 < n ∧ ∀ i : Fin n, HasSakhanenkoCond (μ i) lam

lemma isSakhanenkoSum_def {n : ℕ} (μ : Fin n → Measure ℝ) (lam : ℝ) :
    IsSakhanenkoSum μ lam ↔ 0 < lam ∧ 0 < n ∧ ∀ i : Fin n, HasSakhanenkoCond (μ i) lam := Iff.rfl

/-- Smooth Sakhanenko sum class `\mathfrak{D}_0(\lambda, \mu)` with `0 < ε < lam` and
`|h| ≤ ε` in the characteristic-function integrability condition. -/
def IsSmoothSakhanenkoSum {n : ℕ} (μ : Fin n → Measure ℝ) (lam mu : ℝ) : Prop :=
  IsSakhanenkoSum μ lam ∧ 0 < mu ∧
    ∀ ε ∈ Set.Ioo 0 lam, ∀ h : ℝ, |h| ≤ ε →
      ∫⁻ t in {t : ℝ | ε < |t|}, ‖charFun ((finsetSumLaw μ).tilted (h * ·)) t‖ₑ ∂volume ≤
        ENNReal.ofReal (mu / (ε * ∫ x, x ^ 2 ∂finsetSumLaw μ))

lemma isSmoothSakhanenkoSum_def {n : ℕ} (μ : Fin n → Measure ℝ) (lam mu : ℝ) :
    IsSmoothSakhanenkoSum μ lam mu ↔
      IsSakhanenkoSum μ lam ∧ 0 < mu ∧
        ∀ ε ∈ Set.Ioo 0 lam, ∀ h : ℝ, |h| ≤ ε →
          ∫⁻ t in {t : ℝ | ε < |t|}, ‖charFun ((finsetSumLaw μ).tilted (h * ·)) t‖ₑ ∂volume ≤
            ENNReal.ofReal (mu / (ε * ∫ x, x ^ 2 ∂finsetSumLaw μ)) := Iff.rfl

namespace IsSakhanenkoSum

lemma lam_pos {n : ℕ} {μ : Fin n → Measure ℝ} {lam : ℝ} (h : IsSakhanenkoSum μ lam) :
    0 < lam := h.1

lemma n_pos {n : ℕ} {μ : Fin n → Measure ℝ} {lam : ℝ} (h : IsSakhanenkoSum μ lam) :
    0 < n := h.2.1

lemma cond {n : ℕ} {μ : Fin n → Measure ℝ} {lam : ℝ} (h : IsSakhanenkoSum μ lam)
    (i : Fin n) : HasSakhanenkoCond (μ i) lam := h.2.2 i

lemma mono {n : ℕ} {μ : Fin n → Measure ℝ} {lam lam' : ℝ} (h : IsSakhanenkoSum μ lam)
    (hlam' : 0 < lam') (hle : lam' ≤ lam) :
    IsSakhanenkoSum μ lam' :=
  ⟨hlam', h.n_pos, fun i ↦ (h.cond i).mono hlam' hle⟩

lemma isProbabilityMeasure_coord {n : ℕ} {μ : Fin n → Measure ℝ} {lam : ℝ}
    (h : IsSakhanenkoSum μ lam) (i : Fin n) : IsProbabilityMeasure (μ i) :=
  (h.cond i).isProbabilityMeasure

lemma isProbabilityMeasure_sum {n : ℕ} {μ : Fin n → Measure ℝ} {lam : ℝ}
    (h : IsSakhanenkoSum μ lam) : IsProbabilityMeasure (finsetSumLaw μ) := by
  have _ : ∀ i, IsProbabilityMeasure (μ i) := h.isProbabilityMeasure_coord
  infer_instance

lemma smul {n : ℕ} {μ : Fin n → Measure ℝ} {lam c : ℝ} (h : IsSakhanenkoSum μ lam)
    (hc : 0 < c) :
    IsSakhanenkoSum (fun i ↦ (μ i).map (fun x : ℝ ↦ c * x)) (lam / c) :=
  ⟨div_pos h.lam_pos hc, h.n_pos, fun i ↦ (h.cond i).smul hc⟩

lemma finsetSumLaw_smul {n : ℕ} (μ : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (c : ℝ) :
    finsetSumLaw (fun i ↦ (μ i).map (fun x : ℝ ↦ c * x)) =
      (finsetSumLaw μ).map (fun x : ℝ ↦ c * x) := by
  have hm : Measurable (fun x : ℝ ↦ c * x) := measurable_const_mul c
  have _ : ∀ i, IsProbabilityMeasure ((μ i).map (fun x : ℝ ↦ c * x)) := fun i ↦
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hsum : Measurable (fun x : Fin n → ℝ ↦ ∑ i : Fin n, x i) :=
    Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i
  have hmul_vec : Measurable (fun x : Fin n → ℝ ↦ fun i : Fin n ↦ c * x i) :=
    measurable_pi_iff.mpr fun i ↦ hm.comp (measurable_pi_apply i)
  have hmap_pi : Measure.pi (fun i ↦ (μ i).map (fun x : ℝ ↦ c * x)) =
      (Measure.pi μ).map (fun x i ↦ c * x i) :=
    (Measure.pi_map_pi fun _ ↦ hm.aemeasurable).symm
  rw [finsetSumLaw_def, finsetSumLaw_def, hmap_pi,
    Measure.map_map hsum hmul_vec, Measure.map_map hm hsum]
  congr 1; ext x; simp [Finset.mul_sum]

lemma integral_sq_finsetSumLaw {n : ℕ} {μ : Fin n → Measure ℝ} {lam : ℝ}
    (h : IsSakhanenkoSum μ lam) :
    ∫ x, x ^ 2 ∂finsetSumLaw μ = ∑ i : Fin n, ∫ x, x ^ 2 ∂(μ i) := by
  have _ : ∀ i, IsProbabilityMeasure (μ i) := h.isProbabilityMeasure_coord
  have hsum : Measurable (fun x : Fin n → ℝ ↦ ∑ i : Fin n, x i) :=
    Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i
  rw [finsetSumLaw_def, integral_map hsum.aemeasurable (by fun_prop)]
  set P : Measure (Fin n → ℝ) := Measure.pi μ
  have hind : iIndepFun (fun i (x : Fin n → ℝ) ↦ x i) P :=
    iIndepFun_pi (μ := μ) (X := fun _ ↦ id) fun _ ↦ aemeasurable_id
  have hmp (i : Fin n) : MeasurePreserving (fun x : Fin n → ℝ ↦ x i) P (μ i) :=
    measurePreserving_eval μ i
  have hX_int (i : Fin n) : Integrable (fun x : Fin n → ℝ ↦ x i) P :=
    (hmp i).integrable_comp_of_integrable (h.cond i).integrable_id
  have hX_sq (i : Fin n) : Integrable (fun x : Fin n → ℝ ↦ x i ^ 2) P :=
    (hmp i).integrable_comp_of_integrable (h.cond i).integrable_sq
  have hX_mean (i : Fin n) : ∫ x : Fin n → ℝ, x i ∂P = 0 := by
    have h1 : ∫ y : ℝ, y ∂(P.map fun x : Fin n → ℝ ↦ x i) = ∫ x : Fin n → ℝ, x i ∂P :=
      integral_map (μ := P) (φ := fun x : Fin n → ℝ ↦ x i) (measurable_pi_apply i).aemeasurable
        (by fun_prop : Continuous fun y : ℝ ↦ y).aestronglyMeasurable
    rw [← h1, (hmp i).map_eq]
    exact (h.cond i).integral_id
  have hsq_exp : (fun x : Fin n → ℝ ↦ (∑ i : Fin n, x i) ^ 2) =
      fun x ↦ ∑ i : Fin n, ∑ j : Fin n, x i * x j := by
    ext x; rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
  rw [hsq_exp]
  have hint_ij (i j : Fin n) : Integrable (fun x : Fin n → ℝ ↦ x i * x j) P := by
    by_cases hij : i = j
    · subst hij; simpa only [sq] using hX_sq i
    · exact (hind.indepFun hij).integrable_mul (hX_int i) (hX_int j)
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_ij i j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ hint_ij i j, Finset.sum_eq_single i]
  · have h1 : ∫ y : ℝ, y * y ∂(P.map fun x : Fin n → ℝ ↦ x i) =
        ∫ x : Fin n → ℝ, x i * x i ∂P :=
      integral_map (μ := P) (φ := fun x : Fin n → ℝ ↦ x i) (measurable_pi_apply i).aemeasurable
        (by fun_prop : Continuous fun y : ℝ ↦ y * y).aestronglyMeasurable
    rw [← h1, (hmp i).map_eq]
    simp_rw [← sq]
  · intro j _ hji
    rw [(hind.indepFun hji.symm).integral_fun_mul_eq_mul_integral
      (hX_int i).aestronglyMeasurable (hX_int j).aestronglyMeasurable,
      hX_mean i, zero_mul]
  · intro hnot; exact (hnot (Finset.mem_univ i)).elim

lemma integral_sq_finsetSumLaw_pos {n : ℕ} {μ : Fin n → Measure ℝ} {lam : ℝ}
    (h : IsSakhanenkoSum μ lam) :
    0 < ∫ x, x ^ 2 ∂finsetSumLaw μ := by
  rw [h.integral_sq_finsetSumLaw]
  exact Finset.sum_pos' (fun i _ ↦ (h.cond i).integral_sq_pos.le)
    ⟨⟨0, h.n_pos⟩, Finset.mem_univ _, (h.cond ⟨0, h.n_pos⟩).integral_sq_pos⟩

lemma integral_id_finsetSumLaw {n : ℕ} {μ : Fin n → Measure ℝ} {lam : ℝ}
    (h : IsSakhanenkoSum μ lam) :
    ∫ x, x ∂finsetSumLaw μ = 0 := by
  have _ : ∀ i, IsProbabilityMeasure (μ i) := h.isProbabilityMeasure_coord
  have hsum : Measurable (fun x : Fin n → ℝ ↦ ∑ i : Fin n, x i) :=
    Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i
  rw [finsetSumLaw_def, integral_map hsum.aemeasurable
    (measurable_id' : Measurable fun y : ℝ ↦ y).aestronglyMeasurable]
  have hmp (i : Fin n) : MeasurePreserving (fun x : Fin n → ℝ ↦ x i) (Measure.pi μ) (μ i) :=
    measurePreserving_eval μ i
  have hX_int (i : Fin n) : Integrable (fun x : Fin n → ℝ ↦ x i) (Measure.pi μ) :=
    (hmp i).integrable_comp_of_integrable (h.cond i).integrable_id
  rw [integral_finsetSum _ fun i _ ↦ hX_int i]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have h1 : ∫ y : ℝ, y ∂((Measure.pi μ).map fun x : Fin n → ℝ ↦ x i) =
      ∫ x : Fin n → ℝ, x i ∂(Measure.pi μ) :=
    integral_map (μ := Measure.pi μ) (φ := fun x : Fin n → ℝ ↦ x i)
      (measurable_pi_apply i).aemeasurable
      (by fun_prop : Continuous fun y : ℝ ↦ y).aestronglyMeasurable
  rw [← h1, (hmp i).map_eq]
  exact (h.cond i).integral_id

lemma integrable_exp_mul_finsetSumLaw {n : ℕ} {μ : Fin n → Measure ℝ} {lam h_t : ℝ}
    (h : IsSakhanenkoSum μ lam) (ht : |h_t| ≤ lam) :
    Integrable (fun x : ℝ ↦ Real.exp (h_t * x)) (finsetSumLaw μ) := by
  have _ : ∀ i, IsProbabilityMeasure (μ i) := h.isProbabilityMeasure_coord
  have hsum : Measurable (fun x : Fin n → ℝ ↦ ∑ i : Fin n, x i) :=
    Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i
  rw [finsetSumLaw_def, integrable_map_measure (by fun_prop) hsum.aemeasurable]
  have hprod : (fun x : Fin n → ℝ ↦ Real.exp (h_t * ∑ i : Fin n, x i)) =
      fun x ↦ ∏ i : Fin n, Real.exp (h_t * x i) := by
    ext x; simp [Finset.mul_sum, Real.exp_sum]
  change Integrable (fun x : Fin n → ℝ ↦ Real.exp (h_t * ∑ i : Fin n, x i)) (Measure.pi μ)
  rw [hprod]
  exact Integrable.fintype_prod fun i ↦ (h.cond i).integrable_exp_mul ht

end IsSakhanenkoSum

namespace IsSmoothSakhanenkoSum

lemma of_charFun_bound_all {n : ℕ} {μ : Fin n → Measure ℝ} {lam mu : ℝ}
    (hsakh : IsSakhanenkoSum μ lam) (hmu : 0 < mu)
    (hcf : ∀ ε : ℝ, 0 < ε → ∀ h : ℝ, |h| ≤ lam →
      ∫⁻ t in {t : ℝ | ε < |t|}, ‖charFun ((finsetSumLaw μ).tilted (h * ·)) t‖ₑ ∂volume ≤
        ENNReal.ofReal (mu / (ε * ∫ x, x ^ 2 ∂finsetSumLaw μ))) :
    IsSmoothSakhanenkoSum μ lam mu :=
  ⟨hsakh, hmu, fun ε hε h hh ↦ hcf ε hε.1 h (hh.trans hε.2.le)⟩

lemma mono {n : ℕ} {μ : Fin n → Measure ℝ} {lam lam' mu : ℝ}
    (h : IsSmoothSakhanenkoSum μ lam mu) (hlam' : 0 < lam') (hle : lam' ≤ lam) :
    IsSmoothSakhanenkoSum μ lam' mu :=
  ⟨h.1.mono hlam' hle, h.2.1, fun ε hε ↦ h.2.2 ε ⟨hε.1, hε.2.trans_le hle⟩⟩

lemma tilted_map_mul {ν : Measure ℝ} {c h : ℝ} (hc : 0 < c) :
    (ν.map (fun x : ℝ ↦ c * x)).tilted ((h / c) * ·) =
      (ν.tilted (h * ·)).map (fun x : ℝ ↦ c * x) := by
  have hm : Measurable (fun x : ℝ ↦ c * x) := measurable_const_mul c
  have hZ : ∫ y, Real.exp ((h / c) * y) ∂(ν.map (fun x : ℝ ↦ c * x)) =
      ∫ x, Real.exp (h * x) ∂ν := by
    rw [integral_map hm.aemeasurable (by fun_prop)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [← mul_assoc, div_mul_cancel₀ _ hc.ne']
  refine Measure.ext fun s hs ↦ ?_
  rw [tilted_apply' _ _ hs, Measure.map_apply hm hs, tilted_apply' _ _ (hm hs),
    setLIntegral_map hs (by fun_prop) hm, hZ]
  refine setLIntegral_congr_fun (hm hs) fun x _ ↦ ?_
  congr 2; rw [← mul_assoc, div_mul_cancel₀ _ hc.ne']

lemma charFun_map_mul (ν : Measure ℝ) (c t : ℝ) :
    charFun (ν.map (fun x : ℝ ↦ c * x)) t = charFun ν (c * t) := by
  have hm : Measurable (fun x : ℝ ↦ c * x) := measurable_const_mul c
  rw [charFun_apply_real, charFun_apply_real,
    integral_map hm.aemeasurable (by fun_prop)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  congr 1; push_cast; ring

/-- Positive scalar rescaling of `IsSmoothSakhanenkoSum` preserves the smoothness constant `mu`. -/
lemma smul {n : ℕ} {μ : Fin n → Measure ℝ} {lam mu c : ℝ}
    (h : IsSmoothSakhanenkoSum μ lam mu) (hc : 0 < c) :
    IsSmoothSakhanenkoSum (fun i ↦ (μ i).map (fun x : ℝ ↦ c * x)) (lam / c) mu := by
  have _ : ∀ i, IsProbabilityMeasure (μ i) := h.1.isProbabilityMeasure_coord
  refine ⟨h.1.smul hc, h.2.1, fun ε hε h_t hh_t ↦ ?_⟩
  have hlaw_smul : finsetSumLaw (fun i ↦ (μ i).map (fun x : ℝ ↦ c * x)) =
      (finsetSumLaw μ).map (fun x : ℝ ↦ c * x) :=
    IsSakhanenkoSum.finsetSumLaw_smul μ c
  have hcε_mem : c * ε ∈ Set.Ioo 0 lam := ⟨mul_pos hc hε.1, (lt_div_iff₀' hc).mp hε.2⟩
  have hch_le : |c * h_t| ≤ c * ε := by
    rw [abs_mul, abs_of_pos hc]
    exact mul_le_mul_of_nonneg_left hh_t hc.le
  have htil_eq : (finsetSumLaw (fun i ↦ (μ i).map (fun x : ℝ ↦ c * x))).tilted (h_t * ·) =
      ((finsetSumLaw μ).tilted ((c * h_t) * ·)).map (fun x : ℝ ↦ c * x) := by
    rw [hlaw_smul]
    have h1 := tilted_map_mul (ν := finsetSumLaw μ) (c := c) (h := c * h_t) hc
    rwa [mul_div_cancel_left₀ h_t hc.ne'] at h1
  have hcf_eq : ∀ t : ℝ,
      charFun ((finsetSumLaw (fun i ↦ (μ i).map (fun x : ℝ ↦ c * x))).tilted (h_t * ·)) t =
        charFun ((finsetSumLaw μ).tilted ((c * h_t) * ·)) (c * t) := fun t ↦ by
    rw [htil_eq, charFun_map_mul]
  have hvar_eq : ∫ x, x ^ 2 ∂finsetSumLaw (fun i ↦ (μ i).map (fun x : ℝ ↦ c * x)) =
      c ^ 2 * ∫ x, x ^ 2 ∂finsetSumLaw μ := by
    rw [hlaw_smul, integral_map (measurable_const_mul c).aemeasurable (by fun_prop)]
    simp_rw [mul_pow, integral_const_mul]
  have hmap_vol : Measure.map (fun t : ℝ ↦ c * t) volume =
      ENNReal.ofReal |c⁻¹| • volume := Real.map_volume_mul_left hc.ne'
  have hset_meas : MeasurableSet {u : ℝ | c * ε < |u|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  have hset_pre : (fun t : ℝ ↦ c * t) ⁻¹' {u : ℝ | c * ε < |u|} = {t : ℝ | ε < |t|} := by
    ext t
    simp only [mem_preimage, mem_ofPred_eq, abs_mul, abs_of_pos hc, mul_lt_mul_iff_right₀ hc]
  have hlint_cov :
      ∫⁻ t in {t : ℝ | ε < |t|},
          ‖charFun ((finsetSumLaw μ).tilted ((c * h_t) * ·)) (c * t)‖ₑ ∂volume =
        ENNReal.ofReal c⁻¹ *
          ∫⁻ u in {u : ℝ | c * ε < |u|},
            ‖charFun ((finsetSumLaw μ).tilted ((c * h_t) * ·)) u‖ₑ ∂volume := by
    have h1 := setLIntegral_map (μ := volume) (f := fun u : ℝ ↦
        ‖charFun ((finsetSumLaw μ).tilted ((c * h_t) * ·)) u‖ₑ)
      hset_meas (by fun_prop) (measurable_const_mul c)
    rw [hmap_vol, Measure.restrict_smul, lintegral_smul_measure,
      abs_of_pos (inv_pos.mpr hc)] at h1
    rw [← hset_pre]
    calc ∫⁻ t in (fun t : ℝ ↦ c * t) ⁻¹' {u : ℝ | c * ε < |u|},
            ‖charFun ((finsetSumLaw μ).tilted ((c * h_t) * ·)) (c * t)‖ₑ ∂volume
        = ENNReal.ofReal c⁻¹ * (ENNReal.ofReal c *
            ∫⁻ t in (fun t : ℝ ↦ c * t) ⁻¹' {u : ℝ | c * ε < |u|},
              ‖charFun ((finsetSumLaw μ).tilted ((c * h_t) * ·)) (c * t)‖ₑ ∂volume) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_pos.mpr hc).le, inv_mul_cancel₀ hc.ne',
              ENNReal.ofReal_one, one_mul]
      _ = ENNReal.ofReal c⁻¹ * (ENNReal.ofReal c * (ENNReal.ofReal c⁻¹ *
            ∫⁻ u in {u : ℝ | c * ε < |u|},
              ‖charFun ((finsetSumLaw μ).tilted ((c * h_t) * ·)) u‖ₑ ∂volume)) := by
            congr 2; exact h1.symm
      _ = ENNReal.ofReal c⁻¹ *
            ∫⁻ u in {u : ℝ | c * ε < |u|},
              ‖charFun ((finsetSumLaw μ).tilted ((c * h_t) * ·)) u‖ₑ ∂volume := by
            rw [← mul_assoc (ENNReal.ofReal c), ← ENNReal.ofReal_mul hc.le,
              mul_inv_cancel₀ hc.ne', ENNReal.ofReal_one, one_mul]
  simp_rw [hcf_eq]
  rw [hlint_cov, hvar_eq]
  have hbase := h.2.2 (c * ε) hcε_mem (c * h_t) hch_le
  calc ENNReal.ofReal c⁻¹ *
          ∫⁻ u in {u : ℝ | c * ε < |u|},
            ‖charFun ((finsetSumLaw μ).tilted ((c * h_t) * ·)) u‖ₑ ∂volume
      ≤ ENNReal.ofReal c⁻¹ *
          ENNReal.ofReal (mu / (c * ε * ∫ x, x ^ 2 ∂finsetSumLaw μ)) := by
          gcongr
    _ = ENNReal.ofReal (mu / (ε * (c ^ 2 * ∫ x, x ^ 2 ∂finsetSumLaw μ))) := by
          rw [← ENNReal.ofReal_mul (inv_pos.mpr hc).le]
          congr 1; field_simp [hc.ne']

/-- For `|h| < lam`, the tilted sum law `(finsetSumLaw μ).tilted (h * ·)` has an `L¹`
characteristic function and explicit tail bound on `{t | ε < |t|}`. -/
lemma integrable_charFun_tilted {n : ℕ} {μ : Fin n → Measure ℝ} {lam mu h : ℝ}
    (hs : IsSmoothSakhanenkoSum μ lam mu) (hh : |h| < lam) :
    Integrable (charFun ((finsetSumLaw μ).tilted (h * ·))) volume := by
  have _ : ∀ i, IsProbabilityMeasure (μ i) := hs.1.isProbabilityMeasure_coord
  have _ : IsProbabilityMeasure (finsetSumLaw μ) := hs.1.isProbabilityMeasure_sum
  have hint_exp : Integrable (fun x : ℝ ↦ Real.exp (h * x)) (finsetSumLaw μ) :=
    hs.1.integrable_exp_mul_finsetSumLaw hh.le
  have _ : IsProbabilityMeasure ((finsetSumLaw μ).tilted (h * ·)) :=
    isProbabilityMeasure_tilted hint_exp
  let ε : ℝ := max |h| (lam / 2)
  have hε_pos : 0 < ε := lt_of_lt_of_le (half_pos hs.1.lam_pos) (le_max_right _ _)
  have hε_lt : ε < lam := max_lt hh (half_lt_self hs.1.lam_pos)
  have hh_le : |h| ≤ ε := le_max_left _ _
  have htail : ∫⁻ t in {t : ℝ | ε < |t|},
      ‖charFun ((finsetSumLaw μ).tilted (h * ·)) t‖ₑ ∂volume < ⊤ :=
    lt_of_le_of_lt (hs.2.2 ε ⟨hε_pos, hε_lt⟩ h hh_le) ENNReal.ofReal_lt_top
  have hinner : ∫⁻ t in Icc (-ε) ε,
      ‖charFun ((finsetSumLaw μ).tilted (h * ·)) t‖ₑ ∂volume < ⊤ := by
    have hle1 : ∀ t : ℝ, ‖charFun ((finsetSumLaw μ).tilted (h * ·)) t‖ₑ ≤ 1 := fun t ↦ by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_one.mpr (norm_charFun_le_one _)
    calc ∫⁻ t in Icc (-ε) ε, ‖charFun ((finsetSumLaw μ).tilted (h * ·)) t‖ₑ ∂volume
        ≤ ∫⁻ _ in Icc (-ε) ε, (1 : ℝ≥0∞) ∂volume :=
          setLIntegral_mono' measurableSet_Icc fun t _ ↦ hle1 t
      _ = volume (Icc (-ε) ε) := setLIntegral_one _
      _ < ⊤ := measure_Icc_lt_top
  have huniv : ({t : ℝ | ε < |t|} ∪ Icc (-ε) ε) = Set.univ := by
    ext t
    simp only [mem_union, mem_ofPred_eq, mem_Icc, mem_univ, iff_true]
    by_cases ht : ε < |t|
    · exact Or.inl ht
    · exact Or.inr (abs_le.mp (not_lt.mp ht))
  refine ⟨Continuous.aestronglyMeasurable continuous_charFun, ?_⟩
  rw [HasFiniteIntegral, ← setLIntegral_univ, ← huniv]
  refine lt_of_le_of_lt (lintegral_union_le _ _ _) (ENNReal.add_lt_top.mpr ⟨htail, hinner⟩)

end IsSmoothSakhanenkoSum

/-- **Gaussian Sakhanenko Membership**: a centered normal law `gaussianReal 0 v` with `0 < (v : ℝ)`
satisfies `HasSakhanenkoCond (gaussianReal 0 v) lam` whenever `lam > 0` is small enough,
specifically `lam * √v ≤ 1 / 8`. -/
theorem hasSakhanenkoCond_gaussianReal {v : ℝ≥0} (hv : 0 < (v : ℝ)) {lam : ℝ}
    (hlam : 0 < lam) (hbound : lam * Real.sqrt (v : ℝ) ≤ 1 / 8) :
    HasSakhanenkoCond (gaussianReal 0 v) lam := by
  set σ : ℝ := Real.sqrt (v : ℝ)
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hv
  have hmean : ∫ x, x ∂(gaussianReal 0 v) = 0 := integral_id_gaussianReal
  have hvar : ∫ x, x ^ 2 ∂(gaussianReal 0 v) = (v : ℝ) := by
    have hsq := TauCeti.Probability.integral_sq_gaussianReal 0 v
    simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] using hsq
  have hint_pos : Integrable (fun x : ℝ ↦ |x| ^ 3 * Real.exp (lam * |x|)) (gaussianReal 0 v) := by
    have h1 := integrable_exp_mul_gaussianReal (μ := (0 : ℝ)) (v := v) (2 * lam)
    have h2 := integrable_exp_mul_gaussianReal (μ := (0 : ℝ)) (v := v) (-(2 * lam))
    refine ((h1.add h2).const_mul ((Nat.factorial 3 : ℝ) / lam ^ 3)).mono'
      (by fun_prop) (ae_of_all _ fun x ↦ ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg x) 3) (Real.exp_pos _).le)]
    have hpow := Real.pow_div_factorial_le_exp (lam * |x|) (by positivity) 3
    have hfac : (Nat.factorial 3 : ℝ) ≠ 0 := by norm_num
    have hlam3 : lam ^ 3 ≠ 0 := by positivity
    have hx3 : |x| ^ 3 ≤ ((Nat.factorial 3 : ℝ) / lam ^ 3) * Real.exp (lam * |x|) := by
      calc |x| ^ 3 = ((Nat.factorial 3 : ℝ) / lam ^ 3) *
            ((lam * |x|) ^ 3 / (Nat.factorial 3 : ℝ)) := by
            rw [mul_pow]; field_simp [hfac, hlam3]
        _ ≤ ((Nat.factorial 3 : ℝ) / lam ^ 3) * Real.exp (lam * |x|) :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
    have hexp_add : Real.exp (lam * |x|) * Real.exp (lam * |x|) ≤
        Real.exp (2 * lam * x) + Real.exp (-(2 * lam) * x) := by
      rw [← Real.exp_add, show lam * |x| + lam * |x| = 2 * lam * |x| by ring]
      rcases le_total 0 x with hx0 | hx0
      · rw [abs_of_nonneg hx0]; linarith [Real.exp_pos (-(2 * lam) * x)]
      · rw [abs_of_nonpos hx0]; have : 2 * lam * -x = -(2 * lam) * x := by ring
        rw [this]; linarith [Real.exp_pos (2 * lam * x)]
    calc |x| ^ 3 * Real.exp (lam * |x|)
        ≤ (((Nat.factorial 3 : ℝ) / lam ^ 3) * Real.exp (lam * |x|)) * Real.exp (lam * |x|) :=
          mul_le_mul_of_nonneg_right hx3 (Real.exp_pos _).le
      _ = ((Nat.factorial 3 : ℝ) / lam ^ 3) * (Real.exp (lam * |x|) * Real.exp (lam * |x|)) := by
          ring
      _ ≤ ((Nat.factorial 3 : ℝ) / lam ^ 3) *
            (Real.exp (2 * lam * x) + Real.exp (-(2 * lam) * x)) :=
          mul_le_mul_of_nonneg_left hexp_add (by positivity)
  refine ⟨hlam, inferInstance, hmean, by rw [hvar]; exact hv, hint_pos, ?_⟩
  rw [hvar]
  have hpt_young : ∀ x : ℝ,
      |x| ^ 3 * Real.exp (lam * |x|) ≤
        σ ^ 3 * ((3 / 4 : ℝ) * (|x| / σ) ^ 4 + (1 / 4 : ℝ) * Real.exp (|x| / (2 * σ))) := by
    intro x
    set z : ℝ := |x| / σ
    have hz : 0 ≤ z := div_nonneg (abs_nonneg x) hσ_pos.le
    have hz2 : z / 2 = |x| / (2 * σ) := by dsimp only [z]; ring
    have hlam_le : lam * |x| ≤ z / 8 := by
      have : lam * |x| = (lam * σ) * z := by dsimp only [z]; field_simp [hσ_pos.ne']
      rw [this]
      nlinarith
    have hexp_le : Real.exp (lam * |x|) ≤ Real.exp (z / 8) := Real.exp_le_exp.mpr hlam_le
    have hyoung : z ^ 3 * Real.exp (z / 8) ≤
        (3 / 4 : ℝ) * z ^ 4 + (1 / 4 : ℝ) * Real.exp (z / 2) := by
      set v' : ℝ := Real.exp (z / 8)
      have hv'_pow : v' ^ 4 = Real.exp (z / 2) := by
        dsimp only [v']; rw [← Real.exp_natCast_mul]; congr 1; ring
      rw [← hv'_pow]
      have hring : 3 * z ^ 4 + v' ^ 4 - 4 * z ^ 3 * v' =
          (z - v') ^ 2 * (3 * z ^ 2 + 2 * z * v' + v' ^ 2) := by ring
      have hnn : 0 ≤ (z - v') ^ 2 * (3 * z ^ 2 + 2 * z * v' + v' ^ 2) :=
        mul_nonneg (sq_nonneg _) (by positivity [Real.exp_pos (z / 8)])
      linarith
    have hx_eq : |x| ^ 3 = σ ^ 3 * z ^ 3 := by
      dsimp only [z]; rw [div_pow]; field_simp [hσ_pos.ne']
    calc |x| ^ 3 * Real.exp (lam * |x|)
        ≤ (σ ^ 3 * z ^ 3) * Real.exp (z / 8) := by
          rw [hx_eq]; exact mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = σ ^ 3 * (z ^ 3 * Real.exp (z / 8)) := by ring
      _ ≤ σ ^ 3 * ((3 / 4 : ℝ) * z ^ 4 + (1 / 4 : ℝ) * Real.exp (z / 2)) :=
          mul_le_mul_of_nonneg_left hyoung (by positivity)
      _ = σ ^ 3 * ((3 / 4 : ℝ) * (|x| / σ) ^ 4 + (1 / 4 : ℝ) * Real.exp (|x| / (2 * σ))) := by
          rw [hz2]
  have hint_x4 : Integrable (fun x : ℝ ↦ x ^ 4) (gaussianReal 0 v) := by
    have h1 := integrable_exp_mul_gaussianReal (μ := (0 : ℝ)) (v := v) 1
    have h2 := integrable_exp_mul_gaussianReal (μ := (0 : ℝ)) (v := v) (-1)
    refine ((h1.add h2).const_mul (Nat.factorial 4 : ℝ)).mono' (by fun_prop)
      (ae_of_all _ fun x ↦ ?_)
    have hx4 : x ^ 4 = |x| ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
    simp only [Pi.add_apply, Real.norm_eq_abs, hx4, abs_of_nonneg (pow_nonneg (abs_nonneg x) 4)]
    have hpow := Real.pow_div_factorial_le_exp |x| (abs_nonneg x) 4
    have hfac4 : (0 : ℝ) < (Nat.factorial 4 : ℝ) := by norm_num
    have hexp_le : Real.exp |x| ≤ Real.exp (1 * x) + Real.exp (-1 * x) := by
      rcases le_total 0 x with hx | hx
      · rw [abs_of_nonneg hx, one_mul]; linarith [Real.exp_pos (-1 * x)]
      · rw [abs_of_nonpos hx, neg_one_mul]; linarith [Real.exp_pos (1 * x)]
    calc |x| ^ 4 ≤ (Nat.factorial 4 : ℝ) * Real.exp |x| := by
          rwa [div_le_iff₀' hfac4] at hpow
      _ ≤ (Nat.factorial 4 : ℝ) * (Real.exp (1 * x) + Real.exp (-1 * x)) :=
          mul_le_mul_of_nonneg_left hexp_le hfac4.le
  have hint_4 : Integrable (fun x : ℝ ↦ (|x| / σ) ^ 4) (gaussianReal 0 v) := by
    have heq : (fun x : ℝ ↦ (|x| / σ) ^ 4) = fun x ↦ (σ ^ 4)⁻¹ * x ^ 4 := by
      ext x; rw [div_pow, show |x| ^ 4 = x ^ 4 by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul,
        pow_mul, sq_abs]]; ring
    rw [heq]; exact hint_x4.const_mul _
  have hint_e : Integrable (fun x : ℝ ↦ Real.exp (|x| / (2 * σ))) (gaussianReal 0 v) := by
    have hp := integrable_exp_mul_gaussianReal (μ := (0 : ℝ)) (v := v) (1 / (2 * σ))
    have hn := integrable_exp_mul_gaussianReal (μ := (0 : ℝ)) (v := v) (-(1 / (2 * σ)))
    refine (hp.add hn).mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx, show x / (2 * σ) = 1 / (2 * σ) * x by ring]
      linarith [Real.exp_pos (-(1 / (2 * σ)) * x)]
    · rw [abs_of_nonpos hx, show -x / (2 * σ) = -(1 / (2 * σ)) * x by ring]
      linarith [Real.exp_pos (1 / (2 * σ) * x)]
  have hint_rhs : Integrable (fun x : ℝ ↦
      σ ^ 3 * ((3 / 4 : ℝ) * (|x| / σ) ^ 4 + (1 / 4 : ℝ) * Real.exp (|x| / (2 * σ))))
      (gaussianReal 0 v) :=
    ((hint_4.const_mul (3 / 4)).add (hint_e.const_mul (1 / 4))).const_mul (σ ^ 3)
  have hint_4_val : ∫ x, (|x| / σ) ^ 4 ∂(gaussianReal 0 v) = 3 := by
    have h4 := TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 v
    simp only [sub_zero] at h4
    have heq : (fun x : ℝ ↦ (|x| / σ) ^ 4) = fun x ↦ (σ ^ 4)⁻¹ * x ^ 4 := by
      ext x; rw [div_pow, show |x| ^ 4 = x ^ 4 by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul,
        pow_mul, sq_abs]]; ring
    rw [heq, integral_const_mul, h4]
    have hσ4 : σ ^ 4 = (v : ℝ) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hv.le]
    rw [hσ4]; field_simp [hv.ne']
  have hint_e_val : ∫ x, Real.exp (|x| / (2 * σ)) ∂(gaussianReal 0 v) ≤ 3 := by
    have hp := integrable_exp_mul_gaussianReal (μ := (0 : ℝ)) (v := v) (1 / (2 * σ))
    have hn := integrable_exp_mul_gaussianReal (μ := (0 : ℝ)) (v := v) (-(1 / (2 * σ)))
    have hle : ∀ x : ℝ, Real.exp (|x| / (2 * σ)) ≤
        Real.exp (1 / (2 * σ) * x) + Real.exp (-(1 / (2 * σ)) * x) := fun x ↦ by
      rcases le_total 0 x with hx | hx
      · rw [abs_of_nonneg hx, show x / (2 * σ) = 1 / (2 * σ) * x by ring]
        linarith [Real.exp_pos (-(1 / (2 * σ)) * x)]
      · rw [abs_of_nonpos hx, show -x / (2 * σ) = -(1 / (2 * σ)) * x by ring]
        linarith [Real.exp_pos (1 / (2 * σ) * x)]
    have hmono := integral_mono hint_e (hp.add hn) hle
    simp only [Pi.add_apply] at hmono
    rw [integral_add hp hn] at hmono
    have hm1 := congrFun (mgf_id_gaussianReal (μ := 0) (v := v)) (1 / (2 * σ))
    have hm2 := congrFun (mgf_id_gaussianReal (μ := 0) (v := v)) (-(1 / (2 * σ)))
    simp only [mgf, id_eq, zero_mul, zero_add] at hm1 hm2
    have harg : (v : ℝ) * (1 / (2 * σ)) ^ 2 / 2 = 1 / 8 := by
      have hσ2 : σ ^ 2 = (v : ℝ) := Real.sq_sqrt hv.le
      rw [div_pow, one_pow, mul_pow, ← hσ2]; field_simp [hσ_pos.ne']; norm_num
    have harg2 : (v : ℝ) * (-(1 / (2 * σ))) ^ 2 / 2 = 1 / 8 := by
      rw [neg_sq]; exact harg
    rw [hm1, hm2, harg, harg2] at hmono
    have he18 : Real.exp (1 / 8 : ℝ) ≤ 3 / 2 := by
      have hneg : (7 / 8 : ℝ) ≤ Real.exp (-(1 / 8 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 8 : ℝ))]
      rw [Real.exp_neg] at hneg
      have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 7 / 8) hneg
      rw [inv_inv] at hinv
      linarith
    linarith
  have hmono_int := integral_mono hint_pos hint_rhs hpt_young
  rw [integral_const_mul, integral_add (hint_4.const_mul (3 / 4)) (hint_e.const_mul (1 / 4)),
    integral_const_mul, integral_const_mul, hint_4_val] at hmono_int
  have hbound_int : ∫ x, |x| ^ 3 * Real.exp (lam * |x|) ∂(gaussianReal 0 v) ≤ 3 * σ ^ 3 := by
    calc ∫ x, |x| ^ 3 * Real.exp (lam * |x|) ∂(gaussianReal 0 v)
        ≤ σ ^ 3 * ((3 / 4 : ℝ) * 3 +
            (1 / 4 : ℝ) * ∫ x, Real.exp (|x| / (2 * σ)) ∂(gaussianReal 0 v)) :=
          hmono_int
      _ ≤ σ ^ 3 * ((3 / 4 : ℝ) * 3 + (1 / 4 : ℝ) * 3) := by gcongr
      _ = 3 * σ ^ 3 := by ring
  have hσ2 : σ ^ 2 = (v : ℝ) := Real.sq_sqrt hv.le
  calc lam * ∫ x, |x| ^ 3 * Real.exp (lam * |x|) ∂(gaussianReal 0 v)
      ≤ lam * (3 * σ ^ 3) := mul_le_mul_of_nonneg_left hbound_int hlam.le
    _ = 3 * (lam * σ) * σ ^ 2 := by ring
    _ ≤ 3 * (1 / 8 : ℝ) * (v : ℝ) := by rw [hσ2]; gcongr
    _ ≤ (v : ℝ) := by linarith [hv]

end SakhanenkoClasses

end ProbabilityTheory
