module

public import TauCeti.Analysis.CompletelyMonotone.FiniteDifference.Basic
public import TauCeti.Analysis.PositiveDefinite.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.CompletelyMonotone.Bernstein.HausdorffBernsteinWidder
import TauCeti.Analysis.CompletelyMonotone.Bernstein.OpenHalfLine
import TauCeti.Analysis.CompletelyMonotone.OpenClosure
import TauCeti.Analysis.PositiveDefinite.Function.Difference
import TauCeti.Analysis.PositiveDefinite.Function.Kernel

/-!
# Additive Hankel Kernels, Logarithmic Convexity, and Turán–Fink Inequalities

This module establishes four structural results for completely monotone functions on `(0, ∞)` and
`[0, ∞)`:

1. **Strict positivity dichotomy**: a function completely monotone on `(0, ∞)` that vanishes at
   some `t₀ > 0` vanishes on all of `(0, ∞)` (and on `[0, ∞)` when continuous on `[0, ∞)`),
   yielding `(∀ t > 0, f t = 0) ∨ (∀ t > 0, 0 < f t)`.
2. **Bounded additive Hankel characterizations**: `TauCeti.additiveHankelKernel`
   `(t, u) ↦ f (t + u)` on `ℝ≥0` characterizes `TauCeti.IsDifferenceCompletelyMonotone` when paired
   with boundedness on `[0, ∞)`, and characterizes `TauCeti.IsContinuousCompletelyMonotoneOnIoi`
   when further paired with right-continuity at `0`. Moreover, every difference-completely monotone
   function on `[0, ∞)` is automatically smooth and completely monotone on `(0, ∞)`.
3. **Sharpness counterexamples**: `Real.exp` shows boundedness cannot be omitted in the Hankel
   criterion, while `Set.indicator {0} 1` shows right-continuity at `0` cannot be omitted for the
   closed-half-line upgrade.
4. **Multiplicative/logarithmic convexity and Turán–Fink inequalities**: Hölder's inequality on
   Laplace representations yields `f ((1 - θ) * s + θ * t) ≤ f s ^ (1 - θ) * f t ^ θ`, midpoint
   bounds `f ((s + t) / 2) ^ 2 ≤ f s * f t`, convexity of `t ↦ Real.log (f t)` when `f` is not
   identically zero, and `(iteratedDeriv (n + 1) f t) ^ 2 ≤ iteratedDeriv n f t *
   iteratedDeriv (n + 2) f t`.

## Main declarations

* `TauCeti.IsCompletelyMonotoneOnIoi.eq_zero_of_eq_zero`,
  `TauCeti.IsCompletelyMonotoneOnIoi.pos_of_ne_zero`,
  `TauCeti.IsCompletelyMonotoneOnIoi.eq_zero_or_forall_pos`,
  `TauCeti.IsContinuousCompletelyMonotoneOnIoi.eq_zero_of_eq_zero`,
  `TauCeti.IsContinuousCompletelyMonotoneOnIoi.eq_zero_or_forall_pos`:
  strict positivity dichotomy on `(0, ∞)` and `[0, ∞)`.
* `TauCeti.additiveHankelKernel`, `TauCeti.additiveHankelKernel_def`,
  `TauCeti.additiveHankelKernel_apply`,
  `TauCeti.isPositiveDefinite_ofReal_iff_posSemidef_additiveHankelKernel`,
  `TauCeti.posSemidef_additiveHankelKernel_iff_real_sum`:
  the additive Hankel kernel on `ℝ≥0` and equivalence of complex and real quadratic forms.
* `TauCeti.IsDifferenceCompletelyMonotone.continuousOn_Ioi`,
  `TauCeti.IsDifferenceCompletelyMonotone.isCompletelyMonotoneOnIoi`,
  `TauCeti.isDifferenceCompletelyMonotone_iff_bdd_and_posSemidef`,
  `TauCeti.isContinuousCompletelyMonotoneOnIoi_iff_posSemidef`:
  interior regularity and bounded additive Hankel kernel characterizations.
* `TauCeti.sharpness_additiveHankelKernel_exp`,
  `TauCeti.sharpness_additiveHankelKernel_indicator_zero_one`,
  `TauCeti.not_posSemidef_additiveHankelKernel_neg_one`:
  sharpness and non-tautology witnesses.
* `TauCeti.IsCompletelyMonotoneOnIoi.apply_combo_le_rpow_mul_rpow`,
  `TauCeti.IsCompletelyMonotoneOnIoi.sq_apply_midpoint_le`,
  `TauCeti.IsContinuousCompletelyMonotoneOnIoi.apply_combo_le_rpow_mul_rpow`,
  `TauCeti.IsContinuousCompletelyMonotoneOnIoi.sq_apply_midpoint_le`,
  `TauCeti.IsCompletelyMonotoneOnIoi.convexOn_log`,
  `TauCeti.IsContinuousCompletelyMonotoneOnIoi.convexOn_log`:
  multiplicative and logarithmic convexity on `(0, ∞)` and `[0, ∞)`.
* `TauCeti.IsCompletelyMonotoneOnIoi.sq_deriv_le_mul_iteratedDeriv_two`,
  `TauCeti.IsCompletelyMonotoneOnIoi.sq_iteratedDeriv_succ_le`,
  `TauCeti.IsCompletelyMonotone.sq_derivWithin_le_mul_iteratedDerivWithin_two`,
  `TauCeti.IsCompletelyMonotone.sq_iteratedDerivWithin_succ_le`:
  Turán–Fink iterated derivative inequalities on `(0, ∞)` and `[0, ∞)`.
-/

public section

open Filter MeasureTheory Matrix Set
open scoped ComplexConjugate ComplexOrder ContDiff ENNReal NNReal Topology

namespace TauCeti

/-! ### Strict positivity dichotomy -/

section ZeroDichotomy

variable {f : ℝ → ℝ}

/-- **Strict positivity dichotomy on `(0, ∞)` (vanishing propagation).** If a function completely
monotone on `(0, ∞)` vanishes at some `t₀ > 0`, then it vanishes at every `t > 0`. -/
theorem IsCompletelyMonotoneOnIoi.eq_zero_of_eq_zero (hf : IsCompletelyMonotoneOnIoi f) {t₀ : ℝ}
    (ht₀ : 0 < t₀) (h₀ : f t₀ = 0) {t : ℝ} (ht : 0 < t) : f t = 0 := by
  obtain ⟨μ, hμ⟩ := exists_representsLaplaceOnIoi_of_isCompletelyMonotoneOnIoi hf
  have hint : ∫ x : ℝ≥0, Real.exp (-(t₀ * (x : ℝ))) ∂μ = 0 := by
    rw [← laplaceTransform_apply, ← hμ.eq_laplaceTransform ht₀, h₀]
  have hae : (fun x : ℝ≥0 ↦ Real.exp (-(t₀ * (x : ℝ)))) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun x ↦ (Real.exp_pos _).le)
      (hμ.integrable ht₀)).mp hint
  have hμ_zero : μ = 0 := by
    rw [← Measure.measure_univ_eq_zero]
    have huniv : (univ : Set ℝ≥0) = {x : ℝ≥0 | Real.exp (-(t₀ * (x : ℝ))) ≠ 0} := by
      ext x; simp [(Real.exp_pos _).ne']
    rw [huniv]; exact ae_iff.mp hae
  rw [hμ.eq_laplaceTransform ht, hμ_zero, laplaceTransform_zero_measure]

/-- If `f` is completely monotone on `(0, ∞)` and nonzero at some `t₀ > 0`, then `0 < f t` for all
`t > 0`. -/
theorem IsCompletelyMonotoneOnIoi.pos_of_ne_zero (hf : IsCompletelyMonotoneOnIoi f) {t₀ : ℝ}
    (ht₀ : 0 < t₀) (h₀ : f t₀ ≠ 0) {t : ℝ} (ht : 0 < t) : 0 < f t :=
  (hf.nonneg ht).lt_of_ne' fun hft ↦ h₀ (hf.eq_zero_of_eq_zero ht hft ht₀)

/-- **Global positivity dichotomy on `(0, ∞)`.** Every function completely monotone on `(0, ∞)`
either vanishes identically on `(0, ∞)` or is strictly positive throughout `(0, ∞)`. -/
theorem IsCompletelyMonotoneOnIoi.eq_zero_or_forall_pos (hf : IsCompletelyMonotoneOnIoi f) :
    (∀ t > 0, f t = 0) ∨ (∀ t > 0, 0 < f t) := by
  by_cases h : ∃ t₀ > 0, f t₀ ≠ 0
  · obtain ⟨t₀, ht₀, h₀⟩ := h; exact Or.inr fun t ht ↦ hf.pos_of_ne_zero ht₀ h₀ ht
  · push Not at h; exact Or.inl h

/-- If `f` is continuous on `[0, ∞)`, completely monotone on `(0, ∞)`, and vanishes at some
`t₀ > 0`, then `f` vanishes throughout `[0, ∞)`. -/
theorem IsContinuousCompletelyMonotoneOnIoi.eq_zero_of_eq_zero
    (hf : IsContinuousCompletelyMonotoneOnIoi f) {t₀ : ℝ} (ht₀ : 0 < t₀) (h₀ : f t₀ = 0)
    {t : ℝ} (ht : 0 ≤ t) : f t = 0 := by
  rcases ht.lt_or_eq with hpos | rfl
  · exact hf.isCompletelyMonotoneOnIoi.eq_zero_of_eq_zero ht₀ h₀ hpos
  · have hright : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (f 0)) :=
      (hf.continuousOn.continuousWithinAt (mem_Ici.mpr le_rfl)).tendsto.mono_left
        (nhdsWithin_mono _ Ioi_subset_Ici_self)
    have hzero : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_const_nhds.congr' <| eventually_mem_nhdsWithin.mono fun s hs ↦
        (hf.isCompletelyMonotoneOnIoi.eq_zero_of_eq_zero ht₀ h₀ hs).symm
    exact tendsto_nhds_unique hright hzero

/-- If `f` is continuous on `[0, ∞)`, completely monotone on `(0, ∞)`, and nonzero at some
`t₀ ≥ 0`, then `0 < f t` for all `t ≥ 0`. -/
theorem IsContinuousCompletelyMonotoneOnIoi.pos_of_ne_zero
    (hf : IsContinuousCompletelyMonotoneOnIoi f) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (h₀ : f t₀ ≠ 0)
    {t : ℝ} (ht : 0 ≤ t) : 0 < f t := by
  refine (hf.nonneg ht).lt_of_ne' fun hft ↦ h₀ ?_
  rcases ht.lt_or_eq with hpos | rfl
  · exact hf.eq_zero_of_eq_zero hpos hft ht₀
  · exact le_antisymm ((hf.le_apply_zero ht₀).trans_eq hft) (hf.nonneg ht₀)

/-- **Global positivity dichotomy on `[0, ∞)`.** Every function continuous on `[0, ∞)` and
completely monotone on `(0, ∞)` either vanishes identically on `[0, ∞)` or is strictly positive
throughout `[0, ∞)`. -/
theorem IsContinuousCompletelyMonotoneOnIoi.eq_zero_or_forall_pos
    (hf : IsContinuousCompletelyMonotoneOnIoi f) :
    (∀ t ≥ 0, f t = 0) ∨ (∀ t ≥ 0, 0 < f t) := by
  by_cases h : ∃ t₀ ≥ 0, f t₀ ≠ 0
  · obtain ⟨t₀, ht₀, h₀⟩ := h; exact Or.inr fun t ht ↦ hf.pos_of_ne_zero ht₀ h₀ ht
  · push Not at h; exact Or.inl h

/-- Smooth closed-half-line specialization of vanishing propagation on `[0, ∞)`. -/
theorem IsCompletelyMonotone.eq_zero_of_eq_zero (hf : IsCompletelyMonotone f) {t₀ : ℝ}
    (ht₀ : 0 < t₀) (h₀ : f t₀ = 0) {t : ℝ} (ht : 0 ≤ t) : f t = 0 :=
  (IsContinuousCompletelyMonotoneOnIoi.of_isCompletelyMonotone hf).eq_zero_of_eq_zero ht₀ h₀ ht

end ZeroDichotomy

/-! ### The additive Hankel kernel on `ℝ≥0` -/

section AdditiveHankelKernel

private lemma coe_add_coe_eq_zero_iff {t u : ℝ≥0} : (t : ℝ) + (u : ℝ) = 0 ↔ t = 0 ∧ u = 0 := by
  refine ⟨fun h ↦ ⟨NNReal.coe_eq_zero.mp ?_, NNReal.coe_eq_zero.mp ?_⟩, ?_⟩
  · linarith [t.coe_nonneg, u.coe_nonneg]
  · linarith [t.coe_nonneg, u.coe_nonneg]
  · rintro ⟨rfl, rfl⟩; simp

/-- The **additive Hankel kernel** on `ℝ≥0` attached to `f : ℝ → ℝ`, sending `(t, u)` to
`(f (t + u) : ℂ)`. -/
def additiveHankelKernel (f : ℝ → ℝ) (t u : ℝ≥0) : ℂ := (f ((t : ℝ) + (u : ℝ)) : ℂ)

/-- Function-level unfolding of `additiveHankelKernel`. -/
theorem additiveHankelKernel_def (f : ℝ → ℝ) :
    additiveHankelKernel f = fun t u : ℝ≥0 ↦ (f ((t : ℝ) + (u : ℝ)) : ℂ) := by rfl

/-- Pointwise evaluation of `additiveHankelKernel f` at `(t, u) : ℝ≥0 × ℝ≥0`. -/
@[simp, grind =]
theorem additiveHankelKernel_apply (f : ℝ → ℝ) (t u : ℝ≥0) :
    additiveHankelKernel f t u = (f ((t : ℝ) + (u : ℝ)) : ℂ) := by rfl

/-- Positive semidefiniteness of `additiveHankelKernel f` is equivalent to positive definiteness of
`t ↦ (f t : ℂ)` on `(ℝ≥0, +)` equipped with its trivial involution. -/
theorem isPositiveDefinite_ofReal_iff_posSemidef_additiveHankelKernel {f : ℝ → ℝ} :
    IsPositiveDefinite (fun t : ℝ≥0 ↦ (f t : ℂ)) ↔
      Matrix.PosSemidef (additiveHankelKernel f) := by
  rw [isPositiveDefinite_iff_posSemidef]
  have hfun : (fun a b : ℝ≥0 ↦ (f ((a + star b : ℝ≥0) : ℝ) : ℂ)) = additiveHankelKernel f := by
    ext a b; simp [star_trivial]
  rw [hfun]

/-- **Equivalence of complex and real quadratic-form positivity for the additive Hankel kernel.**
Hermitian positive semidefiniteness of `additiveHankelKernel f` over `ℂ` coincides with
nonnegativity of all finite real quadratic forms `∑ i, ∑ j, c i * c j * f (t i + t j)`. -/
theorem posSemidef_additiveHankelKernel_iff_real_sum {f : ℝ → ℝ} :
    Matrix.PosSemidef (additiveHankelKernel f) ↔
      ∀ (n : ℕ) (c : Fin n → ℝ) (t : Fin n → ℝ≥0),
        0 ≤ ∑ i, ∑ j, c i * c j * f ((t i : ℝ) + (t j : ℝ)) := by
  constructor
  · intro hK n c t
    have hsum := (posSemidef_iff_finite_sum.mp hK).2 t (fun i ↦ (c i : ℂ))
    have hcast : (∑ i, ∑ j, star (c i : ℂ) * additiveHankelKernel f (t i) (t j) * (c j : ℂ)) =
        ((∑ i, ∑ j, c i * c j * f ((t i : ℝ) + (t j : ℝ)) : ℝ) : ℂ) := by
      push_cast; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [additiveHankelKernel_apply, RCLike.star_def, Complex.conj_ofReal]; ring
    rw [hcast] at hsum; exact RCLike.ofReal_nonneg.mp hsum
  · intro hreal
    refine posSemidef_iff_finite_sum.mpr ⟨fun a b ↦ ?_, fun {ι : Type} _ v x ↦ ?_⟩
    · simp only [additiveHankelKernel_apply, RCLike.star_def, Complex.conj_ofReal, add_comm]
    · classical
      let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
      let α : Fin (Fintype.card ι) → ℝ := fun i ↦ (x (e i)).re
      let β : Fin (Fintype.card ι) → ℝ := fun i ↦ (x (e i)).im
      let t : Fin (Fintype.card ι) → ℝ≥0 := fun i ↦ v (e i)
      let S : ℂ := ∑ i : Fin (Fintype.card ι), ∑ j : Fin (Fintype.card ι),
        star (x (e i)) * additiveHankelKernel f (t i) (t j) * x (e j)
      have hterm_re (z w : ℂ) (r : ℝ) :
          (star z * (r : ℂ) * w).re = z.re * w.re * r + z.im * w.im * r := by
        simp only [RCLike.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re,
          Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]; ring
      have hterm_im (z w : ℂ) (r : ℝ) :
          (star z * (r : ℂ) * w).im = z.re * w.im * r - z.im * w.re * r := by
        simp only [RCLike.star_def, Complex.mul_im, Complex.mul_re, Complex.conj_re,
          Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]; ring
      have hre : S.re = (∑ i, ∑ j, α i * α j * f ((t i : ℝ) + (t j : ℝ))) +
          ∑ i, ∑ j, β i * β j * f ((t i : ℝ) + (t j : ℝ)) := by
        simp only [S, Complex.re_sum, additiveHankelKernel_apply, hterm_re]
        simp_rw [Finset.sum_add_distrib]; rfl
      have him : S.im = 0 := by
        simp only [S, Complex.im_sum, additiveHankelKernel_apply, hterm_im]
        simp_rw [Finset.sum_sub_distrib]; rw [sub_eq_zero, Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [add_comm (t j : ℝ) (t i : ℝ)]; ring
      have hS : 0 ≤ S :=
        Complex.nonneg_iff.mpr ⟨hre ▸ add_nonneg (hreal _ α t) (hreal _ β t), him.symm⟩
      exact hS.trans_eq (Fintype.sum_equiv e _ _ fun i ↦ Fintype.sum_equiv e _ _ fun j ↦ rfl)

/-- Every function whose additive Hankel kernel is positive semidefinite is nonnegative on
`[0, ∞)`. -/
theorem nonneg_of_posSemidef_additiveHankelKernel {f : ℝ → ℝ}
    (hK : Matrix.PosSemidef (additiveHankelKernel f)) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ f t := by
  have hdiag := (isPositiveDefinite_ofReal_iff_posSemidef_additiveHankelKernel.mpr hK)
    |>.add_star_self_nonneg (t.toNNReal / 2)
  have harg : ((t.toNNReal / 2 + star (t.toNNReal / 2) : ℝ≥0) : ℝ) = t := by
    rw [star_trivial, add_halves, Real.coe_toNNReal t ht]
  rw [harg] at hdiag; exact RCLike.ofReal_nonneg.mp hdiag

/-- Scalar Cauchy–Schwarz for a positive-semidefinite additive Hankel kernel yields midpoint
multiplicative convexity `f ((s + t) / 2) ^ 2 ≤ f s * f t` on `[0, ∞)`. -/
theorem sq_apply_midpoint_le_of_posSemidef_additiveHankelKernel {f : ℝ → ℝ}
    (hK : Matrix.PosSemidef (additiveHankelKernel f)) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    f ((s + t) / 2) ^ 2 ≤ f s * f t := by
  have hcs := (isPositiveDefinite_ofReal_iff_posSemidef_additiveHankelKernel.mpr hK)
    |>.normSq_le (s.toNNReal / 2) (t.toNNReal / 2)
  have hmid : ((s.toNNReal / 2 + star (t.toNNReal / 2) : ℝ≥0) : ℝ) = (s + t) / 2 := by
    rw [star_trivial, NNReal.coe_add, NNReal.coe_div, NNReal.coe_div, NNReal.coe_ofNat,
      Real.coe_toNNReal s hs, Real.coe_toNNReal t ht]; ring
  have hs' : ((s.toNNReal / 2 + star (s.toNNReal / 2) : ℝ≥0) : ℝ) = s := by
    rw [star_trivial, add_halves, Real.coe_toNNReal s hs]
  have ht' : ((t.toNNReal / 2 + star (t.toNNReal / 2) : ℝ≥0) : ℝ) = t := by
    rw [star_trivial, add_halves, Real.coe_toNNReal t ht]
  rw [hmid, hs', ht', Complex.normSq_ofReal, Complex.ofReal_re, Complex.ofReal_re, ← sq] at hcs
  exact hcs

end AdditiveHankelKernel

/-! ### Bounded additive Hankel characterizations of complete monotonicity -/

section HankelCharacterization

variable {f : ℝ → ℝ}

private lemma fwdDiffList_comp_add_const {M G : Type*} [AddCommMonoid M] [AddCommGroup G]
    (l : List M) (g : M → G) (a t : M) :
    fwdDiffList l (fun s ↦ g (s + a)) t = fwdDiffList l g (t + a) := by
  induction l generalizing t with
  | nil => simp
  | cons h l ih => simp only [fwdDiffList_cons, fwdDiff, ih (t + h), ih t, add_right_comm t h a]

/-- Difference-complete monotonicity on `[0, ∞)` is preserved under nonnegative shifts `a ≥ 0`. -/
theorem IsDifferenceCompletelyMonotone.comp_add_const (hf : IsDifferenceCompletelyMonotone f)
    {a : ℝ} (ha : 0 ≤ a) : IsDifferenceCompletelyMonotone (fun t ↦ f (t + a)) := by
  rw [isDifferenceCompletelyMonotone_iff] at hf ⊢
  intro l hl t ht; rw [fwdDiffList_comp_add_const]; exact hf l hl (t + a) (add_nonneg ht ha)

private lemma sub_le_of_isDifferenceCompletelyMonotone (hf : IsDifferenceCompletelyMonotone f)
    {u y : ℝ} (hu : 0 < u) (huy : u < y) (hclose : y - u < u / 4) :
    f u - f y ≤ (8 * f 0 / u) * (y - u) := by
  set ε : ℝ := y - u
  set x : ℝ := u - ε
  set δ : ℝ := u / 2
  have hδ : 0 < δ := half_pos hu
  have hδx : δ < x := by dsimp [δ, x, ε]; linarith
  have hxy : x < y := by dsimp [x]; linarith
  have hyδ : u / 4 < y - δ := by dsimp [δ]; linarith
  have hyδ_pos : 0 < y - δ := (by positivity : (0 : ℝ) < u / 4).trans hyδ
  obtain ⟨g, hg, hgle⟩ := hf.exists_isCompletelyMonotone_between_shift (sub_pos.mpr huy)
  have hfu : f u ≤ g x := (sub_add_cancel u ε) ▸ (hgle x (hδ.trans hδx).le).1
  have hgy : g y ≤ f y := (hgle y (hu.trans huy).le).2
  set a : ℝ := (y - x) / (y - δ)
  set b : ℝ := (x - δ) / (y - δ)
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hxy.le) hyδ_pos.le
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hδx.le) hyδ_pos.le
  have hab : a + b = 1 := by dsimp [a, b]; rw [← add_div, div_eq_iff hyδ_pos.ne']; ring
  have hcomb : a • δ + b • y = x := by
    rw [smul_eq_mul, smul_eq_mul]; dsimp [a, b]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hyδ_pos.ne']; ring
  have hconv := hg.isCompletelyMonotoneOnIoi.convexOn.2 (mem_Ioi.mpr hδ)
    (mem_Ioi.mpr (hu.trans huy)) ha hb hab
  rw [hcomb] at hconv; simp only [smul_eq_mul] at hconv
  have hg_diff : g x - g y ≤ a * f 0 := by
    have hb_eq : b = 1 - a := by linarith
    have hgδ : g δ ≤ f 0 :=
      (hgle δ hδ.le).2.trans (hf.antitoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr hδ.le) hδ.le)
    have hstep1 : g x - g y ≤ a * (g δ - g y) := by rw [hb_eq] at hconv; nlinarith
    exact hstep1.trans (mul_le_mul_of_nonneg_left (by linarith [hg.nonneg (hu.trans huy).le]) ha)
  have ha_le : a ≤ 8 * (y - u) / u := calc
    a = 2 * (y - u) / (y - δ) := by dsimp [a, x, ε]; ring
    _ ≤ 2 * (y - u) / (u / 4) := div_le_div_of_nonneg_left (by positivity) (by positivity) hyδ.le
    _ = 8 * (y - u) / u := by ring
  calc
    f u - f y ≤ g x - g y := by linarith
    _ ≤ a * f 0 := hg_diff
    _ ≤ (8 * (y - u) / u) * f 0 := mul_le_mul_of_nonneg_right ha_le (hf.nonneg le_rfl)
    _ = (8 * f 0 / u) * (y - u) := by ring

private lemma abs_sub_le_of_isDifferenceCompletelyMonotone (hf : IsDifferenceCompletelyMonotone f)
    {a u v : ℝ} (ha : 0 < a) (hu : a ≤ u) (huv : u ≤ v) (hclose : v - u < a / 4) :
    |f u - f v| ≤ (8 * f 0 / a) * (v - u) := by
  rcases huv.eq_or_lt with rfl | hlt
  · simp
  · have hu_pos : 0 < u := ha.trans_le hu
    rw [abs_of_nonneg (sub_nonneg.mpr
      (hf.antitoneOn (mem_Ici.mpr hu_pos.le) (mem_Ici.mpr (hu_pos.trans hlt).le) hlt.le))]
    exact (sub_le_of_isDifferenceCompletelyMonotone hf hu_pos hlt (by linarith)).trans
      (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (hf.nonneg le_rfl)) ha hu)
        (sub_nonneg.mpr huv))

/-- Every difference-completely monotone function on `[0, ∞)` is continuous on `(0, ∞)`. -/
theorem IsDifferenceCompletelyMonotone.continuousOn_Ioi (hf : IsDifferenceCompletelyMonotone f) :
    ContinuousOn f (Ioi 0) := by
  rw [Metric.continuousOn_iff]
  intro t₀ ht₀ η hη
  have ht₀_pos : 0 < t₀ := mem_Ioi.mp ht₀
  have hden : 0 < 8 * f 0 + 1 := by linarith [hf.nonneg (le_rfl : (0 : ℝ) ≤ 0)]
  let r : ℝ := min (t₀ / 8) (η * (t₀ / 2) / (8 * f 0 + 1))
  refine ⟨r, lt_min (by positivity) (by positivity), fun t _ hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have hr1 : r ≤ t₀ / 8 := min_le_left _ _
  have hr2 : r ≤ η * (t₀ / 2) / (8 * f 0 + 1) := min_le_right _ _
  have habs := abs_lt.mp hdist
  have hbound : |f t - f t₀| ≤ (8 * f 0 / (t₀ / 2)) * |t - t₀| := by
    rcases le_total t t₀ with hle | hle
    · rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
      exact abs_sub_le_of_isDifferenceCompletelyMonotone hf (half_pos ht₀_pos) (by linarith) hle
        (by linarith)
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
      exact abs_sub_le_of_isDifferenceCompletelyMonotone hf (half_pos ht₀_pos)
        (half_lt_self ht₀_pos).le hle (by linarith)
  have hpos_half : 0 < t₀ / 2 := half_pos ht₀_pos
  calc
    |f t - f t₀| ≤ ((8 * f 0 + 1) / (t₀ / 2)) * |t - t₀| := hbound.trans
      (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by linarith) hpos_half.le) (abs_nonneg _))
    _ < ((8 * f 0 + 1) / (t₀ / 2)) * r := mul_lt_mul_of_pos_left hdist (div_pos hden hpos_half)
    _ ≤ ((8 * f 0 + 1) / (t₀ / 2)) * (η * (t₀ / 2) / (8 * f 0 + 1)) :=
      mul_le_mul_of_nonneg_left hr2 (div_nonneg hden.le hpos_half.le)
    _ = η := by field_simp [hden.ne', hpos_half.ne']

/-- **Automatic open-half-line smoothness and complete monotonicity.** Every function that is
difference-completely monotone on `[0, ∞)` is `C^∞` and completely monotone on `(0, ∞)`. -/
theorem IsDifferenceCompletelyMonotone.isCompletelyMonotoneOnIoi
    (hf : IsDifferenceCompletelyMonotone f) : IsCompletelyMonotoneOnIoi f := by
  refine isCompletelyMonotoneOnIoi_of_forall_comp_add_const fun a ha ↦ ?_
  have hfa : ContinuousAt f a :=
    hf.continuousOn_Ioi.continuousAt (isOpen_Ioi.mem_nhds (mem_Ioi.mpr ha))
  have hcomp : ContinuousAt (f ∘ fun s : ℝ ↦ s + a) 0 :=
    hfa.comp_of_eq (by fun_prop : ContinuousAt (fun s : ℝ ↦ s + a) 0) (zero_add a)
  exact ((hf.comp_add_const ha.le).isContinuousCompletelyMonotoneOnIoi
    (by simpa only [Function.comp_def] using
      hcomp.continuousWithinAt (s := Ici 0))).isCompletelyMonotoneOnIoi

/-- Every difference-completely monotone function is bounded on `[0, ∞)`, lying in `[0, f 0]`. -/
theorem IsDifferenceCompletelyMonotone.isBounded_image_Ici
    (hf : IsDifferenceCompletelyMonotone f) : Bornology.IsBounded (f '' Ici 0) := by
  refine Metric.isBounded_Icc (0 : ℝ) (f 0) |>.subset ?_
  rintro _ ⟨t, ht, rfl⟩; exact ⟨hf.nonneg ht, hf.antitoneOn (mem_Ici.mpr le_rfl) ht ht⟩

private lemma real_sum_laplaceTransform_nonneg (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (n : ℕ)
    (c : Fin n → ℝ) (t : Fin n → ℝ≥0) :
    0 ≤ ∑ i, ∑ j, c i * c j * laplaceTransform μ ((t i : ℝ) + (t j : ℝ)) := by
  have hterm (i j : Fin n) : c i * c j * laplaceTransform μ ((t i : ℝ) + (t j : ℝ)) =
      ∫ p : ℝ≥0, c i * c j * Real.exp (-(((t i : ℝ) + (t j : ℝ)) * (p : ℝ))) ∂μ := by
    rw [laplaceTransform_apply, ← integral_const_mul]
  simp_rw [hterm]
  have hint (i j : Fin n) : Integrable (fun p : ℝ≥0 ↦
      c i * c j * Real.exp (-(((t i : ℝ) + (t j : ℝ)) * (p : ℝ)))) μ :=
    (integrable_exp_neg_mul μ (add_nonneg (t i).coe_nonneg (t j).coe_nonneg)).const_mul _
  have hsum_int : (∑ i, ∑ j, ∫ p : ℝ≥0,
        c i * c j * Real.exp (-(((t i : ℝ) + (t j : ℝ)) * (p : ℝ))) ∂μ) =
      ∫ p : ℝ≥0, (∑ i, c i * Real.exp (-((t i : ℝ) * (p : ℝ)))) ^ 2 ∂μ := by
    simp_rw [← integral_finsetSum Finset.univ fun j _ ↦ hint _ j]
    rw [← integral_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    dsimp only; rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hexp : Real.exp (-(((t i : ℝ) + (t j : ℝ)) * (p : ℝ))) =
        Real.exp (-((t i : ℝ) * (p : ℝ))) * Real.exp (-((t j : ℝ) * (p : ℝ))) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp]; ring
  rw [hsum_int]; exact integral_nonneg fun p ↦ sq_nonneg _

/-- Every difference-completely monotone function induces a positive-semidefinite additive Hankel
kernel on `ℝ≥0`. -/
theorem IsDifferenceCompletelyMonotone.posSemidef_additiveHankelKernel
    (hf : IsDifferenceCompletelyMonotone f) :
    Matrix.PosSemidef (additiveHankelKernel f) := by
  rw [posSemidef_additiveHankelKernel_iff_real_sum]; intro n c t
  have hne : (f '' Ioi (0 : ℝ)).Nonempty := ⟨f 1, 1, one_pos, rfl⟩
  have hmaj : ∀ y ∈ f '' Ioi (0 : ℝ), y ≤ f 0 := by
    rintro _ ⟨s, hs, rfl⟩; exact hf.antitoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr hs.le) hs.le
  have hbdd : BddAbove (f '' Ioi (0 : ℝ)) := ⟨f 0, hmaj⟩
  set L : ℝ := sSup (f '' Ioi (0 : ℝ))
  have hLf0 : L ≤ f 0 := csSup_le hne hmaj
  let g : ℝ → ℝ := fun s ↦ if s = 0 then L else f s
  let δ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hδ_pos (k : ℕ) : 0 < δ k := by positivity
  have hδ_lim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim (s : ℝ) (hs : 0 ≤ s) : Tendsto (fun k ↦ f (s + δ k)) atTop (𝓝 (g s)) := by
    rcases hs.eq_or_lt with rfl | hs_pos
    · simp only [zero_add, g, ↓reduceIte]
      refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
      · obtain ⟨_, ⟨r, hr, rfl⟩, har⟩ := (lt_csSup_iff hbdd hne).mp ha
        filter_upwards [hδ_lim.eventually (eventually_lt_nhds hr)] with k hk
        exact har.trans_le (hf.antitoneOn (mem_Ici.mpr (hδ_pos k).le) (mem_Ici.mpr hr.le) hk.le)
      · exact .of_forall fun k ↦ (le_csSup hbdd ⟨δ k, hδ_pos k, rfl⟩).trans_lt ha
    · simp only [g, hs_pos.ne', ↓reduceIte]
      exact (hf.continuousOn_Ioi.continuousAt (isOpen_Ioi.mem_nhds hs_pos)).tendsto.comp
        (by simpa only [add_zero] using tendsto_const_nhds.add hδ_lim)
  have hshift_nonneg (k : ℕ) :
      0 ≤ ∑ i, ∑ j, c i * c j * f ((t i : ℝ) + (t j : ℝ) + δ k) := by
    have hcm : IsContinuousCompletelyMonotoneOnIoi (fun s ↦ f (s + δ k)) :=
      IsContinuousCompletelyMonotoneOnIoi.of_isCompletelyMonotone
        (hf.isCompletelyMonotoneOnIoi.isCompletelyMonotone_comp_add_const (hδ_pos k))
    have hlap (i j : Fin n) : f ((t i : ℝ) + (t j : ℝ) + δ k) =
        laplaceTransform (bernsteinMeasure (fun s ↦ f (s + δ k))) ((t i : ℝ) + (t j : ℝ)) :=
      (laplaceTransform_bernsteinMeasure hcm (add_nonneg (t i).coe_nonneg (t j).coe_nonneg)).symm
    simp_rw [hlap]; exact real_sum_laplaceTransform_nonneg _ n c t
  have hg_nonneg : 0 ≤ ∑ i, ∑ j, c i * c j * g ((t i : ℝ) + (t j : ℝ)) :=
    ge_of_tendsto (tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun j _ ↦
      tendsto_const_nhds.mul (hlim _ (add_nonneg (t i).coe_nonneg (t j).coe_nonneg)))
      (.of_forall hshift_nonneg)
  have hsplit (u v : ℝ≥0) : f ((u : ℝ) + (v : ℝ)) = g ((u : ℝ) + (v : ℝ)) +
      (f 0 - L) * (if u = 0 then 1 else 0) * (if v = 0 then 1 else 0) := by
    by_cases huv : (u : ℝ) + (v : ℝ) = 0
    · obtain ⟨rfl, rfl⟩ := coe_add_coe_eq_zero_iff.mp huv; simp [g]
    · by_cases hu : u = 0
      · subst hu
        have hv : v ≠ 0 := fun hv ↦ huv (coe_add_coe_eq_zero_iff.mpr ⟨rfl, hv⟩)
        simp [g, hv]
      · simp [g, huv, hu]
  have hsum_eq : (∑ i, ∑ j, c i * c j * f ((t i : ℝ) + (t j : ℝ))) =
      (∑ i, ∑ j, c i * c j * g ((t i : ℝ) + (t j : ℝ))) +
        (f 0 - L) * (∑ i, c i * (if t i = 0 then 1 else 0)) ^ 2 := by
    simp_rw [hsplit (t _) (t _), mul_add, Finset.sum_add_distrib]
    congr 1; rw [sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
  rw [hsum_eq]; exact add_nonneg hg_nonneg (mul_nonneg (sub_nonneg.mpr hLf0) (sq_nonneg _))

private lemma exists_norm_fwdDiffList_le (l : List ℝ≥0) {H : ℝ≥0 → ℂ}
    (hbdd : ∃ C : ℝ, ∀ u : ℝ≥0, ‖H u‖ ≤ C) :
    ∃ C' : ℝ, ∀ u : ℝ≥0, ‖fwdDiffList l H u‖ ≤ C' := by
  induction l with
  | nil => simpa using hbdd
  | cons h l ih =>
      obtain ⟨C', hC'⟩ := ih
      exact ⟨C' + C', fun u ↦ by
        simp only [fwdDiffList_cons, fwdDiff]
        exact (norm_sub_le _ _).trans (add_le_add (hC' (u + h)) (hC' u))⟩

private lemma isPositiveDefinite_neg_one_pow_mul_fwdDiffList (l : List ℝ≥0) {H : ℝ≥0 → ℂ}
    (hH : IsPositiveDefinite H) (hbdd : ∃ C : ℝ, ∀ u : ℝ≥0, ‖H u‖ ≤ C) :
    IsPositiveDefinite (fun u : ℝ≥0 ↦ (-1 : ℂ) ^ l.length * fwdDiffList l H u) := by
  induction l with
  | nil => simpa using hH
  | cons h l ih =>
      obtain ⟨C', hC'⟩ := exists_norm_fwdDiffList_le l hbdd
      have hGbdd (a : ℝ≥0) : ‖(-1 : ℂ) ^ l.length * fwdDiffList l H (a + star a)‖ ≤ C' := by
        simpa [norm_mul] using hC' (a + star a)
      have hstep := ih.sub_shift hGbdd (star_trivial h)
      have heq : (fun u : ℝ≥0 ↦ (-1 : ℂ) ^ l.length * fwdDiffList l H u -
            (-1 : ℂ) ^ l.length * fwdDiffList l H (u + h)) =
          fun u : ℝ≥0 ↦ (-1 : ℂ) ^ (h :: l).length * fwdDiffList (h :: l) H u := by
        ext u; simp only [List.length_cons, fwdDiffList_cons, fwdDiff, pow_succ]; ring
      rwa [← heq]

private lemma fwdDiffList_map_toNNReal {l : List ℝ} (hl : ∀ h ∈ l, 0 ≤ h) (g : ℝ → ℝ) (u : ℝ≥0) :
    fwdDiffList (l.map Real.toNNReal) (fun s : ℝ≥0 ↦ (g (s : ℝ) : ℂ)) u =
      ((fwdDiffList l g (u : ℝ) : ℝ) : ℂ) := by
  induction l generalizing u with
  | nil => simp
  | cons h l ih =>
      have hh : 0 ≤ h := hl h (by simp)
      have hrest : ∀ k ∈ l, 0 ≤ k := fun k hk ↦ hl k (List.mem_cons_of_mem h hk)
      simp only [List.map_cons, fwdDiffList_cons, fwdDiff]
      rw [ih hrest (u + h.toNNReal), ih hrest u, NNReal.coe_add, Real.coe_toNNReal h hh]
      push_cast; rfl

/-- **Reverse direction of the bounded additive Hankel characterization.** If `f` is bounded on
`[0, ∞)` and `additiveHankelKernel f` is positive semidefinite, then `f` is difference-completely
monotone on `[0, ∞)`. -/
theorem isDifferenceCompletelyMonotone_of_isBounded_of_posSemidef
    (hbdd : Bornology.IsBounded (f '' Ici 0)) (hK : Matrix.PosSemidef (additiveHankelKernel f)) :
    IsDifferenceCompletelyMonotone f := by
  rw [isDifferenceCompletelyMonotone_iff]
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hbdd
  have hF : IsPositiveDefinite (fun u : ℝ≥0 ↦ (f (u : ℝ) : ℂ)) :=
    isPositiveDefinite_ofReal_iff_posSemidef_additiveHankelKernel.mpr hK
  have hFbdd : ∃ B : ℝ, ∀ u : ℝ≥0, ‖(f (u : ℝ) : ℂ)‖ ≤ B :=
    ⟨C, fun u ↦ by simpa only [Complex.norm_real] using hC (f u) ⟨u, u.coe_nonneg, rfl⟩⟩
  intro l hl t ht
  have hnorm := (isPositiveDefinite_neg_one_pow_mul_fwdDiffList (l.map Real.toNNReal) hF hFbdd)
    |>.add_star_self_nonneg (t.toNNReal / 2)
  have harg : (t.toNNReal / 2 : ℝ≥0) + star (t.toNNReal / 2 : ℝ≥0) = t.toNNReal := by
    rw [star_trivial, add_halves]
  rw [harg, List.length_map, fwdDiffList_map_toNNReal hl f, Real.coe_toNNReal t ht] at hnorm
  have hcast : (-1 : ℂ) ^ l.length * ((fwdDiffList l f t : ℝ) : ℂ) =
      (((-1 : ℝ) ^ l.length * fwdDiffList l f t : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast] at hnorm; exact RCLike.ofReal_nonneg.mp hnorm

/-- **Bounded additive Hankel kernel characterization of difference-complete monotonicity.**
`f : ℝ → ℝ` is difference-completely monotone on `[0, ∞)` if and only if `f` is bounded on `[0, ∞)`
and `additiveHankelKernel f` is positive semidefinite. -/
theorem isDifferenceCompletelyMonotone_iff_bdd_and_posSemidef {f : ℝ → ℝ} :
    IsDifferenceCompletelyMonotone f ↔
      Bornology.IsBounded (f '' Ici 0) ∧ Matrix.PosSemidef (additiveHankelKernel f) :=
  ⟨fun hf ↦ ⟨hf.isBounded_image_Ici, hf.posSemidef_additiveHankelKernel⟩,
    fun ⟨hbdd, hK⟩ ↦ isDifferenceCompletelyMonotone_of_isBounded_of_posSemidef hbdd hK⟩

/-- Upper-boundedness variant of `isDifferenceCompletelyMonotone_iff_bdd_and_posSemidef`. -/
theorem isDifferenceCompletelyMonotone_iff_bddAbove_and_posSemidef {f : ℝ → ℝ} :
    IsDifferenceCompletelyMonotone f ↔
      BddAbove (f '' Ici 0) ∧ Matrix.PosSemidef (additiveHankelKernel f) := by
  rw [isDifferenceCompletelyMonotone_iff_bdd_and_posSemidef]
  refine ⟨fun ⟨hbdd, hK⟩ ↦ ⟨hbdd.bddAbove, hK⟩, fun ⟨⟨B, hB⟩, hK⟩ ↦ ⟨?_, hK⟩⟩
  refine Metric.isBounded_Icc (0 : ℝ) B |>.subset ?_
  rintro _ ⟨t, ht, rfl⟩; exact ⟨nonneg_of_posSemidef_additiveHankelKernel hK ht, hB ⟨t, ht, rfl⟩⟩

/-- **Bounded additive Hankel kernel characterization of continuous closed-half-line complete
monotonicity.** `f : ℝ → ℝ` is continuous on `[0, ∞)` and completely monotone on `(0, ∞)` if and
only if `f` is right-continuous at `0` within `[0, ∞)`, bounded on `[0, ∞)`, and
`additiveHankelKernel f` is positive semidefinite. -/
theorem isContinuousCompletelyMonotoneOnIoi_iff_posSemidef {f : ℝ → ℝ} :
    IsContinuousCompletelyMonotoneOnIoi f ↔
      ContinuousWithinAt f (Ici 0) 0 ∧ Bornology.IsBounded (f '' Ici 0) ∧
        Matrix.PosSemidef (additiveHankelKernel f) := by
  rw [isContinuousCompletelyMonotoneOnIoi_iff_isDifferenceCompletelyMonotone_and_continuousWithinAt,
    isDifferenceCompletelyMonotone_iff_bdd_and_posSemidef]
  tauto

end HankelCharacterization

/-! ### Sharpness counterexamples and non-vacuity witnesses -/

section SharpnessWitnesses

/-- `Real.exp` has a rank-one positive-semidefinite additive Hankel kernel `(t, u) ↦ e^t e^u`. -/
theorem posSemidef_additiveHankelKernel_exp :
    Matrix.PosSemidef (additiveHankelKernel Real.exp) := by
  have hrank : additiveHankelKernel Real.exp =
      Matrix.vecMulVec (star fun t : ℝ≥0 ↦ (Real.exp (t : ℝ) : ℂ))
        (fun t : ℝ≥0 ↦ (Real.exp (t : ℝ) : ℂ)) := by
    ext t u
    simp only [additiveHankelKernel_apply, Matrix.vecMulVec_apply, Pi.star_apply,
      Real.exp_add, Complex.ofReal_mul, RCLike.star_def, Complex.conj_ofReal]
  rw [hrank]; exact Matrix.posSemidef_vecMulVec_star_self _

/-- `Real.exp` is unbounded on `[0, ∞)`. -/
theorem not_isBounded_image_exp_Ici : ¬ Bornology.IsBounded (Real.exp '' Ici (0 : ℝ)) := by
  intro hbdd
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hbdd
  have ht : 0 ≤ max C 0 + 1 := by positivity
  have hnorm := hC (Real.exp (max C 0 + 1)) ⟨max C 0 + 1, ht, rfl⟩
  rw [Real.norm_of_nonneg (Real.exp_nonneg _)] at hnorm
  linarith [Real.add_one_le_exp (max C 0 + 1), le_max_left C 0, le_max_right C 0]

/-- `Real.exp` is not difference-completely monotone on `[0, ∞)`. -/
theorem not_isDifferenceCompletelyMonotone_exp : ¬ IsDifferenceCompletelyMonotone Real.exp := by
  intro hf
  have hle := hf.apply_add_le le_rfl zero_le_one
  rw [zero_add, Real.exp_zero] at hle; linarith [Real.one_lt_exp_iff.mpr one_pos]

/-- **Sharpness of boundedness in the additive Hankel criterion.** -/
theorem sharpness_additiveHankelKernel_exp :
    ContinuousWithinAt Real.exp (Ici 0) 0 ∧
      Matrix.PosSemidef (additiveHankelKernel Real.exp) ∧
        ¬ IsDifferenceCompletelyMonotone Real.exp :=
  ⟨Real.continuous_exp.continuousWithinAt, posSemidef_additiveHankelKernel_exp,
    not_isDifferenceCompletelyMonotone_exp⟩

/-- The origin indicator `Set.indicator {0} 1` is bounded on `[0, ∞)`. -/
theorem isBounded_image_indicator_zero_one :
    Bornology.IsBounded (Set.indicator {(0 : ℝ)} (1 : ℝ → ℝ) '' Ici 0) := by
  refine Metric.isBounded_Icc (0 : ℝ) 1 |>.subset ?_
  rintro _ ⟨t, _, rfl⟩; by_cases ht : t = 0 <;> simp [ht]

/-- `Set.indicator {0} 1` has a rank-one positive-semidefinite additive Hankel kernel on `ℝ≥0`. -/
theorem posSemidef_additiveHankelKernel_indicator_zero_one :
    Matrix.PosSemidef (additiveHankelKernel (Set.indicator {(0 : ℝ)} 1)) := by
  let χ : ℝ≥0 → ℂ := fun t ↦ if t = 0 then 1 else 0
  have hrank : additiveHankelKernel (Set.indicator {(0 : ℝ)} 1) =
      Matrix.vecMulVec (star χ) χ := by
    ext t u
    simp only [additiveHankelKernel_apply, Matrix.vecMulVec_apply, Pi.star_apply,
      Set.indicator_apply, Set.mem_singleton_iff, Pi.one_apply]
    by_cases htu : (t : ℝ) + (u : ℝ) = 0
    · obtain ⟨rfl, rfl⟩ := coe_add_coe_eq_zero_iff.mp htu; simp [χ]
    · simp only [htu, ↓reduceIte, Complex.ofReal_zero]
      by_cases ht : t = 0
      · subst ht
        have hu : u ≠ 0 := fun hu ↦ htu (coe_add_coe_eq_zero_iff.mpr ⟨rfl, hu⟩)
        simp [χ, hu]
      · simp [χ, ht]
  rw [hrank]; exact Matrix.posSemidef_vecMulVec_star_self χ

/-- The origin indicator `Set.indicator {0} 1` is difference-completely monotone on `[0, ∞)`. -/
theorem isDifferenceCompletelyMonotone_indicator_zero_one :
    IsDifferenceCompletelyMonotone (Set.indicator {(0 : ℝ)} 1) :=
  isDifferenceCompletelyMonotone_iff_bdd_and_posSemidef.mpr
    ⟨isBounded_image_indicator_zero_one, posSemidef_additiveHankelKernel_indicator_zero_one⟩

/-- `Set.indicator {0} 1` is not right-continuous at `0` within `[0, ∞)`. -/
theorem not_continuousWithinAt_indicator_zero_one :
    ¬ ContinuousWithinAt (Set.indicator {(0 : ℝ)} (1 : ℝ → ℝ)) (Ici 0) 0 := by
  intro hc
  have hright : Tendsto (Set.indicator {(0 : ℝ)} (1 : ℝ → ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa using hc.tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  have hzero : Tendsto (Set.indicator {(0 : ℝ)} (1 : ℝ → ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_const_nhds.congr' <| eventually_mem_nhdsWithin.mono fun s hs ↦ by
      simp [(mem_Ioi.mp hs).ne']
  exact one_ne_zero (tendsto_nhds_unique hright hzero)

/-- `Set.indicator {0} 1` fails `IsContinuousCompletelyMonotoneOnIoi`. -/
theorem not_isContinuousCompletelyMonotoneOnIoi_indicator_zero_one :
    ¬ IsContinuousCompletelyMonotoneOnIoi (Set.indicator {(0 : ℝ)} 1) := fun hf ↦
  not_continuousWithinAt_indicator_zero_one
    (hf.continuousOn.continuousWithinAt (mem_Ici.mpr le_rfl))

/-- **Sharpness of right-continuity at `0` in the closed-half-line Hankel criterion.** -/
theorem sharpness_additiveHankelKernel_indicator_zero_one :
    Bornology.IsBounded (Set.indicator {(0 : ℝ)} (1 : ℝ → ℝ) '' Ici 0) ∧
      Matrix.PosSemidef (additiveHankelKernel (Set.indicator {(0 : ℝ)} 1)) ∧
        IsDifferenceCompletelyMonotone (Set.indicator {(0 : ℝ)} 1) ∧
          ¬ IsContinuousCompletelyMonotoneOnIoi (Set.indicator {(0 : ℝ)} 1) :=
  ⟨isBounded_image_indicator_zero_one, posSemidef_additiveHankelKernel_indicator_zero_one,
    isDifferenceCompletelyMonotone_indicator_zero_one,
    not_isContinuousCompletelyMonotoneOnIoi_indicator_zero_one⟩

/-- Negative witness for positive semidefiniteness of `additiveHankelKernel`. -/
theorem not_posSemidef_additiveHankelKernel_neg_one :
    ¬ Matrix.PosSemidef (additiveHankelKernel (-1 : ℝ → ℝ)) := by
  intro hK
  have h := nonneg_of_posSemidef_additiveHankelKernel hK (le_rfl : (0 : ℝ) ≤ 0); norm_num at h

end SharpnessWitnesses

/-! ### Multiplicative and logarithmic convexity -/

section LogConvexity

variable {f : ℝ → ℝ}

private lemma laplaceTransform_combo_le_rpow_mul_rpow (μ : Measure ℝ≥0) {s t θ : ℝ}
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (hs : Integrable (fun x : ℝ≥0 ↦ Real.exp (-(s * (x : ℝ)))) μ)
    (ht : Integrable (fun x : ℝ≥0 ↦ Real.exp (-(t * (x : ℝ)))) μ)
    (hst : Integrable (fun x : ℝ≥0 ↦ Real.exp (-(((1 - θ) * s + θ * t) * (x : ℝ)))) μ) :
    laplaceTransform μ ((1 - θ) * s + θ * t) ≤
      laplaceTransform μ s ^ (1 - θ) * laplaceTransform μ t ^ θ := by
  rcases hθ₀.eq_or_lt with rfl | hθ_pos
  · simp
  rcases hθ₁.eq_or_lt with rfl | hθ_lt
  · simp
  have h1θ_pos : 0 < 1 - θ := sub_pos.mpr hθ_lt
  set p : ℝ := (1 - θ)⁻¹
  set q : ℝ := θ⁻¹
  have hp_pos : 0 < p := inv_pos.mpr h1θ_pos
  have hq_pos : 0 < q := inv_pos.mpr hθ_pos
  have hp1 : 1 < p := by rw [lt_inv_comm₀ zero_lt_one h1θ_pos]; linarith
  have hpq : p.HolderConjugate q := Real.holderConjugate_iff.mpr ⟨hp1, by simp [p, q]⟩
  let u : ℝ≥0 → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (Real.exp (-((1 - θ) * s * (x : ℝ))))
  let v : ℝ≥0 → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (Real.exp (-(θ * t * (x : ℝ))))
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq (by fun_prop : AEMeasurable u μ)
    (by fun_prop : AEMeasurable v μ)
  simp only [Pi.mul_apply] at hholder
  have huv_eq :
      (∫⁻ x, u x * v x ∂μ) = ENNReal.ofReal (laplaceTransform μ ((1 - θ) * s + θ * t)) := by
    rw [laplaceTransform_apply,
      ofReal_integral_eq_lintegral_ofReal hst (.of_forall fun _ ↦ (Real.exp_pos _).le)]
    refine lintegral_congr fun x ↦ ?_
    dsimp [u, v]; rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]; congr 2; ring
  have hup_eq : (∫⁻ x, u x ^ p ∂μ) = ENNReal.ofReal (laplaceTransform μ s) := by
    rw [laplaceTransform_apply,
      ofReal_integral_eq_lintegral_ofReal hs (.of_forall fun _ ↦ (Real.exp_pos _).le)]
    refine lintegral_congr fun x ↦ ?_
    dsimp [u]; rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_nonneg _) hp_pos.le, ← Real.exp_mul]
    congr 2; dsimp [p]; field_simp [h1θ_pos.ne']
  have hvq_eq : (∫⁻ x, v x ^ q ∂μ) = ENNReal.ofReal (laplaceTransform μ t) := by
    rw [laplaceTransform_apply,
      ofReal_integral_eq_lintegral_ofReal ht (.of_forall fun _ ↦ (Real.exp_pos _).le)]
    refine lintegral_congr fun x ↦ ?_
    dsimp [v]; rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_nonneg _) hq_pos.le, ← Real.exp_mul]
    congr 2; dsimp [q]; field_simp [hθ_pos.ne']
  have h1p : 1 / p = 1 - θ := by simp [p]
  have h1q : 1 / q = θ := by simp [q]
  rw [huv_eq, hup_eq, hvq_eq, h1p, h1q,
    ENNReal.ofReal_rpow_of_nonneg (laplaceTransform_nonneg μ s) h1θ_pos.le,
    ENNReal.ofReal_rpow_of_nonneg (laplaceTransform_nonneg μ t) hθ_pos.le,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (laplaceTransform_nonneg μ s) _)] at hholder
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (Real.rpow_nonneg (laplaceTransform_nonneg μ s) _)
      (Real.rpow_nonneg (laplaceTransform_nonneg μ t) _))).mp hholder

/-- **Multiplicative convexity on `(0, ∞)`.** Every function completely monotone on `(0, ∞)`
satisfies `f ((1 - θ) * s + θ * t) ≤ f s ^ (1 - θ) * f t ^ θ` for all `s, t > 0` and
`θ ∈ [0, 1]`. -/
theorem IsCompletelyMonotoneOnIoi.apply_combo_le_rpow_mul_rpow (hf : IsCompletelyMonotoneOnIoi f)
    {s t θ : ℝ} (hs : 0 < s) (ht : 0 < t) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    f ((1 - θ) * s + θ * t) ≤ f s ^ (1 - θ) * f t ^ θ := by
  obtain ⟨μ, hμ⟩ := exists_representsLaplaceOnIoi_of_isCompletelyMonotoneOnIoi hf
  have hcomb : 0 < (1 - θ) * s + θ * t :=
    convex_Ioi (0 : ℝ) hs ht (sub_nonneg.mpr hθ₁) hθ₀ (sub_add_cancel 1 θ)
  rw [hμ.eq_laplaceTransform hcomb, hμ.eq_laplaceTransform hs, hμ.eq_laplaceTransform ht]
  exact laplaceTransform_combo_le_rpow_mul_rpow μ hθ₀ hθ₁ (hμ.integrable hs) (hμ.integrable ht)
    (hμ.integrable hcomb)

/-- **Midpoint multiplicative convexity on `(0, ∞)`.** For `f` completely monotone on `(0, ∞)` and
`s, t > 0`, `f ((s + t) / 2) ^ 2 ≤ f s * f t`. -/
theorem IsCompletelyMonotoneOnIoi.sq_apply_midpoint_le (hf : IsCompletelyMonotoneOnIoi f)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    f ((s + t) / 2) ^ 2 ≤ f s * f t := by
  have h := sq_apply_midpoint_le_of_posSemidef_additiveHankelKernel
    (hf.isCompletelyMonotone_comp_add_const (lt_min hs ht) |>.isDifferenceCompletelyMonotone
      |>.posSemidef_additiveHankelKernel)
    (sub_nonneg.mpr (min_le_left s t)) (sub_nonneg.mpr (min_le_right s t))
  have hs_eq : s - min s t + min s t = s := sub_add_cancel s (min s t)
  have ht_eq : t - min s t + min s t = t := sub_add_cancel t (min s t)
  have hm_eq : (s - min s t + (t - min s t)) / 2 + min s t = (s + t) / 2 := by ring
  simpa only [hs_eq, ht_eq, hm_eq] using h

/-- **Multiplicative convexity on `[0, ∞)`.** Every function continuous on `[0, ∞)` and completely
monotone on `(0, ∞)` satisfies `f ((1 - θ) * s + θ * t) ≤ f s ^ (1 - θ) * f t ^ θ` for all
`s, t ≥ 0` and `θ ∈ [0, 1]`. -/
theorem IsContinuousCompletelyMonotoneOnIoi.apply_combo_le_rpow_mul_rpow
    (hf : IsContinuousCompletelyMonotoneOnIoi f) {s t θ : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    f ((1 - θ) * s + θ * t) ≤ f s ^ (1 - θ) * f t ^ θ := by
  have hcomb : 0 ≤ (1 - θ) * s + θ * t :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr hθ₁) hs) (mul_nonneg hθ₀ ht)
  rw [← laplaceTransform_bernsteinMeasure hf hcomb, ← laplaceTransform_bernsteinMeasure hf hs,
    ← laplaceTransform_bernsteinMeasure hf ht]
  exact laplaceTransform_combo_le_rpow_mul_rpow (bernsteinMeasure f) hθ₀ hθ₁
    (integrable_exp_neg_mul _ hs) (integrable_exp_neg_mul _ ht) (integrable_exp_neg_mul _ hcomb)

/-- **Midpoint multiplicative convexity on `[0, ∞)`.** For `f` continuous on `[0, ∞)` and
completely monotone on `(0, ∞)`, `f ((s + t) / 2) ^ 2 ≤ f s * f t` for all `s, t ≥ 0`. -/
theorem IsContinuousCompletelyMonotoneOnIoi.sq_apply_midpoint_le
    (hf : IsContinuousCompletelyMonotoneOnIoi f) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    f ((s + t) / 2) ^ 2 ≤ f s * f t :=
  sq_apply_midpoint_le_of_posSemidef_additiveHankelKernel
    hf.isDifferenceCompletelyMonotone.posSemidef_additiveHankelKernel hs ht

private lemma convexOn_log_of_apply_combo_le {D : Set ℝ} (hD : Convex ℝ D)
    (hpos : ∀ t ∈ D, 0 < f t)
    (hmult : ∀ s ∈ D, ∀ t ∈ D, ∀ θ, 0 ≤ θ → θ ≤ 1 →
      f ((1 - θ) * s + θ * t) ≤ f s ^ (1 - θ) * f t ^ θ) :
    ConvexOn ℝ D (fun t ↦ Real.log (f t)) := by
  refine ⟨hD, fun s hs t ht a b ha hb hab ↦ ?_⟩
  have hfs : 0 < f s := hpos s hs
  have hft : 0 < f t := hpos t ht
  have hfcomb : 0 < f (a * s + b * t) := hpos _ (hD hs ht ha hb hab)
  have ha_eq : a = 1 - b := by linarith
  have hle : f (a * s + b * t) ≤ f s ^ a * f t ^ b := by
    rw [ha_eq]; exact hmult s hs t ht b hb (by linarith)
  simp only [smul_eq_mul]
  calc
    Real.log (f (a * s + b * t)) ≤ Real.log (f s ^ a * f t ^ b) := Real.log_le_log hfcomb hle
    _ = Real.log (f s ^ a) + Real.log (f t ^ b) :=
      Real.log_mul (Real.rpow_pos_of_pos hfs a).ne' (Real.rpow_pos_of_pos hft b).ne'
    _ = a * Real.log (f s) + b * Real.log (f t) := by rw [Real.log_rpow hfs, Real.log_rpow hft]

/-- **Logarithmic convexity on `(0, ∞)`.** If `f` is completely monotone on `(0, ∞)` and nonzero
at some `t₀ > 0`, then `t ↦ Real.log (f t)` is convex on `(0, ∞)`. -/
theorem IsCompletelyMonotoneOnIoi.convexOn_log (hf : IsCompletelyMonotoneOnIoi f)
    (hne : ∃ t₀ > 0, f t₀ ≠ 0) :
    ConvexOn ℝ (Ioi 0) (fun t ↦ Real.log (f t)) := by
  obtain ⟨t₀, ht₀, h₀⟩ := hne
  exact convexOn_log_of_apply_combo_le (convex_Ioi 0) (fun _ ht ↦ hf.pos_of_ne_zero ht₀ h₀ ht)
    fun _ hs _ ht _ hθ₀ hθ₁ ↦ hf.apply_combo_le_rpow_mul_rpow hs ht hθ₀ hθ₁

/-- **Logarithmic convexity on `[0, ∞)`.** If `f` is continuous on `[0, ∞)`, completely monotone on
`(0, ∞)`, and nonzero at some `t₀ ≥ 0`, then `t ↦ Real.log (f t)` is convex on `[0, ∞)`. -/
theorem IsContinuousCompletelyMonotoneOnIoi.convexOn_log
    (hf : IsContinuousCompletelyMonotoneOnIoi f) (hne : ∃ t₀ ≥ 0, f t₀ ≠ 0) :
    ConvexOn ℝ (Ici 0) (fun t ↦ Real.log (f t)) := by
  obtain ⟨t₀, ht₀, h₀⟩ := hne
  exact convexOn_log_of_apply_combo_le (convex_Ici 0) (fun _ ht ↦ hf.pos_of_ne_zero ht₀ h₀ ht)
    fun _ hs _ ht _ hθ₀ hθ₁ ↦ hf.apply_combo_le_rpow_mul_rpow hs ht hθ₀ hθ₁

end LogConvexity

/-! ### Turán–Fink iterated derivative inequalities -/

section TuranFink

variable {f : ℝ → ℝ}

private lemma nonneg_of_monotoneOn_Ioi_of_hasDerivAt {g : ℝ → ℝ} (hmono : MonotoneOn g (Ioi 0))
    {t d : ℝ} (ht : 0 < t) (hd : HasDerivAt g d t) : 0 ≤ d := by
  have hlim : Tendsto (slope g t) (𝓝[>] t) (𝓝 d) :=
    (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
      (nhdsWithin_mono t fun y hy ↦ ne_of_gt (mem_Ioi.mp hy))
  refine ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun y hy ↦ ?_)
  have hty : t < y := mem_Ioi.mp hy
  rw [slope_def_field]
  exact div_nonneg (sub_nonneg.mpr (hmono ht (ht.trans hty) hty.le)) (sub_pos.mpr hty).le

/-- **Second-order log-convexity derivative inequality on `(0, ∞)`.** Every function completely
monotone on `(0, ∞)` satisfies `(deriv f t) ^ 2 ≤ f t * iteratedDeriv 2 f t` for all `t > 0`. -/
theorem IsCompletelyMonotoneOnIoi.sq_deriv_le_mul_iteratedDeriv_two
    (hf : IsCompletelyMonotoneOnIoi f) {t : ℝ} (ht : 0 < t) :
    (deriv f t) ^ 2 ≤ f t * iteratedDeriv 2 f t := by
  rcases hf.eq_zero_or_forall_pos with hzero | hpos
  · have hev : f =ᶠ[𝓝 t] 0 :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ioi 0, isOpen_Ioi.mem_nhds ht, fun u hu ↦ hzero u hu⟩
    rw [hev.deriv_eq, hzero t ht]; simp
  · have hne : ∃ t₀ > 0, f t₀ ≠ 0 := ⟨t, ht, (hpos t ht).ne'⟩
    let h : ℝ → ℝ := fun u ↦ Real.log (f u)
    have hdf (u : ℝ) (hu : 0 < u) : HasDerivAt f (deriv f u) u :=
      ((hf.contDiffOn.differentiableOn (by simp)).differentiableAt
        (isOpen_Ioi.mem_nhds hu)).hasDerivAt
    have hdh (u : ℝ) (hu : 0 < u) : HasDerivAt h (deriv f u / f u) u :=
      (hdf u hu).log (hpos u hu).ne'
    have hmono : MonotoneOn (deriv h) (Ioi 0) :=
      (hf.convexOn_log hne).monotoneOn_deriv fun u hu ↦ (hdh u hu).differentiableAt
    have hd_eq : EqOn (deriv f / f) (deriv h) (Ioi 0) := fun u hu ↦ ((hdh u hu).deriv).symm
    have hmono_quot : MonotoneOn (fun u ↦ deriv f u / f u) (Ioi 0) := hmono.congr hd_eq.symm
    have hcd_deriv : ContDiffOn ℝ ∞ (deriv f) (Ioi 0) :=
      hf.contDiffOn.deriv_of_isOpen isOpen_Ioi (by simp)
    have hd2f : HasDerivAt (deriv f) (deriv (deriv f) t) t :=
      ((hcd_deriv.differentiableOn (by simp)).differentiableAt
        (isOpen_Ioi.mem_nhds ht)).hasDerivAt
    have hd_quot : HasDerivAt (fun u ↦ deriv f u / f u)
        ((deriv (deriv f) t * f t - deriv f t * deriv f t) / f t ^ 2) t :=
      hd2f.div (hdf t ht) (hpos t ht).ne'
    have hnonneg := nonneg_of_monotoneOn_Ioi_of_hasDerivAt hmono_quot ht hd_quot
    have hnum : 0 ≤ deriv (deriv f) t * f t - deriv f t * deriv f t := by
      have hmul := mul_nonneg hnonneg (sq_nonneg (f t))
      rwa [div_mul_cancel₀ _ (pow_ne_zero 2 (hpos t ht).ne')] at hmul
    rw [iteratedDeriv_succ, iteratedDeriv_one]; nlinarith

/-- **Turán–Fink iterated derivative inequality on `(0, ∞)`.** For every function `f` completely
monotone on `(0, ∞)`, every order `n : ℕ`, and every `t > 0`,
`(iteratedDeriv (n + 1) f t) ^ 2 ≤ iteratedDeriv n f t * iteratedDeriv (n + 2) f t`. -/
theorem IsCompletelyMonotoneOnIoi.sq_iteratedDeriv_succ_le
    (hf : IsCompletelyMonotoneOnIoi f) (n : ℕ) {t : ℝ} (ht : 0 < t) :
    (iteratedDeriv (n + 1) f t) ^ 2 ≤ iteratedDeriv n f t * iteratedDeriv (n + 2) f t := by
  let g : ℝ → ℝ := fun u ↦ (-1 : ℝ) ^ n * iteratedDeriv n f u
  have hg : IsCompletelyMonotoneOnIoi g := hf.neg_one_pow_mul_iteratedDeriv n
  have hbase := hg.sq_deriv_le_mul_iteratedDeriv_two ht
  have hdg : deriv g t = (-1 : ℝ) ^ n * iteratedDeriv (n + 1) f t := by
    change deriv (fun u ↦ (-1 : ℝ) ^ n * iteratedDeriv n f u) t = _
    rw [deriv_const_mul_field, ← iteratedDeriv_succ]
  have hd2g : iteratedDeriv 2 g t = (-1 : ℝ) ^ n * iteratedDeriv (n + 2) f t := by
    change iteratedDeriv 2 (fun u ↦ (-1 : ℝ) ^ n * iteratedDeriv n f u) t = _
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate,
      iteratedDeriv_eq_iterate, ← Function.iterate_add_apply, Nat.add_comm 2 n]
  have hsign : ((-1 : ℝ) ^ n) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [hdg, hd2g] at hbase
  have hlhs : ((-1 : ℝ) ^ n * iteratedDeriv (n + 1) f t) ^ 2 =
      (iteratedDeriv (n + 1) f t) ^ 2 := by rw [mul_pow, hsign, one_mul]
  have hrhs : g t * ((-1 : ℝ) ^ n * iteratedDeriv (n + 2) f t) =
      iteratedDeriv n f t * iteratedDeriv (n + 2) f t := by
    dsimp [g]
    calc
      (-1 : ℝ) ^ n * iteratedDeriv n f t * ((-1 : ℝ) ^ n * iteratedDeriv (n + 2) f t)
          = ((-1 : ℝ) ^ n) ^ 2 * (iteratedDeriv n f t * iteratedDeriv (n + 2) f t) := by ring
      _ = iteratedDeriv n f t * iteratedDeriv (n + 2) f t := by rw [hsign, one_mul]
  rwa [hlhs, hrhs] at hbase

private lemma contDiffOn_iteratedDerivWithin_Ici (hf : ContDiffOn ℝ ∞ f (Ici 0)) (k : ℕ) :
    ContDiffOn ℝ ∞ (iteratedDerivWithin k f (Ici 0)) (Ici 0) := by
  induction k with
  | zero => simpa [iteratedDerivWithin_zero] using hf
  | succ k ih =>
      simpa [iteratedDerivWithin_succ] using ih.derivWithin (m := ∞) (uniqueDiffOn_Ici 0) (by simp)

/-- **Turán–Fink iterated derivative inequality on the closed half-line `[0, ∞)`.** For every
smooth completely monotone function `f` on `[0, ∞)`, every `n : ℕ`, and every `t ≥ 0`,
`(iteratedDerivWithin (n + 1) f (Ici 0) t) ^ 2 ≤
  iteratedDerivWithin n f (Ici 0) t * iteratedDerivWithin (n + 2) f (Ici 0) t`. -/
theorem IsCompletelyMonotone.sq_iteratedDerivWithin_succ_le
    (hf : IsCompletelyMonotone f) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (iteratedDerivWithin (n + 1) f (Ici 0) t) ^ 2 ≤
      iteratedDerivWithin n f (Ici 0) t * iteratedDerivWithin (n + 2) f (Ici 0) t := by
  have hpos_eq (k : ℕ) {s : ℝ} (hs : 0 < s) :
      iteratedDerivWithin k f (Ici 0) s = iteratedDeriv k f s :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0)
      ((hf.contDiffOn.contDiffAt (Ici_mem_nhds hs)).of_le (by exact_mod_cast le_top))
      (mem_Ici.mpr hs.le)
  rcases ht.lt_or_eq with hpos | rfl
  · rw [hpos_eq (n + 1) hpos, hpos_eq n hpos, hpos_eq (n + 2) hpos]
    exact hf.isCompletelyMonotoneOnIoi.sq_iteratedDeriv_succ_le n hpos
  · have htend (k : ℕ) : Tendsto (iteratedDerivWithin k f (Ici 0)) (𝓝[>] (0 : ℝ))
        (𝓝 (iteratedDerivWithin k f (Ici 0) 0)) :=
      ((contDiffOn_iteratedDerivWithin_Ici hf.contDiffOn k).continuousOn.continuousWithinAt
        (mem_Ici.mpr le_rfl)).tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
    refine le_of_tendsto_of_tendsto ((htend (n + 1)).pow 2)
      ((htend n).mul (htend (n + 2))) (eventually_mem_nhdsWithin.mono fun s hs ↦ ?_)
    dsimp only; rw [hpos_eq (n + 1) hs, hpos_eq n hs, hpos_eq (n + 2) hs]
    exact hf.isCompletelyMonotoneOnIoi.sq_iteratedDeriv_succ_le n hs

/-- Closed-half-line specialization `n = 0` of the Turán–Fink inequality:
`(derivWithin f (Ici 0) t) ^ 2 ≤ f t * iteratedDerivWithin 2 f (Ici 0) t` for all `t ≥ 0`. -/
theorem IsCompletelyMonotone.sq_derivWithin_le_mul_iteratedDerivWithin_two
    (hf : IsCompletelyMonotone f) {t : ℝ} (ht : 0 ≤ t) :
    (derivWithin f (Ici 0) t) ^ 2 ≤ f t * iteratedDerivWithin 2 f (Ici 0) t := by
  simpa only [zero_add, iteratedDerivWithin_zero, iteratedDerivWithin_one] using
    hf.sq_iteratedDerivWithin_succ_le 0 ht

end TuranFink

end TauCeti
