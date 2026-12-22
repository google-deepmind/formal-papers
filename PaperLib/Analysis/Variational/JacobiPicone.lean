/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.Sturm

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Fourier.SineCosineSeries
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Sturm–Liouville Quadratic Forms, Jacobi–Picone Conjugate Points, and Wirtinger's Inequality

One-dimensional variational theory for second-order self-adjoint Sturm–Liouville operators
`L u = (p u')' + q u` on compact intervals `[a, b]`: quadratic and bilinear Dirichlet energy
forms, Jacobi–Picone conjugate-point dichotomy, orthonormal Dirichlet sine modes, the sharp
Wirtinger inequality, and Rayleigh–Ritz variational bounds.

## Main declarations

* `Variational.sturmQuadForm`, `Variational.sturmBilinForm`: quadratic/bilinear forms and IBP API
  under standard Lean axioms.
* `Variational.sturmQuadForm_nonneg_of_ne_zero_Ioo`, `Variational.sturmQuadForm_pos_of_ne_zero_Ioc`,
  `Variational.sturmQuadForm_eq_zero_iff_of_first_conjugate`,
  `Variational.exists_sturmQuadForm_neg_of_exists_zero_Ioo`,
  `Variational.forall_sturmQuadForm_pos_iff_ne_zero_Ioc`: Jacobi–Picone conjugate-point dichotomy.
* `Variational.dirichletSineMode`, `Variational.integral_dirichletSineMode_mul`,
  `Variational.eq_zero_on_Icc_of_forall_integral_mul_dirichletSineMode_eq_zero`,
  `Variational.sturmQuadForm_sum_dirichletSineMode`: orthonormal Dirichlet sine modes,
  completeness, and spectral diagonalization.
* `Variational.wirtinger_inequality_Icc`: sharp 1D Wirtinger / Poincaré inequality on `[a, b]`.
* `Variational.sturmRayleighQuotient`, `Variational.exists_mem_Ioo_eq_zero_of_sturmQuadForm_neg`,
  `Variational.rayleigh_le_sturmRayleighQuotient`,
  `Variational.sturmRayleighQuotient_eq_eigenvalue_iff`: Rayleigh–Ritz criteria.
* `Variational.exists_jacobiPicone_witnesses`: concrete witnesses on `[0, 1]`, `[0, π]`, `[0, 4]`.

## References

* Joseph Ryan, *When action is not least for systems with action-dependent Lagrangians*,
  arXiv:2205.10318 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set TauCeti
open scoped ContDiff Interval Topology

namespace Variational

private theorem intervalIntegral_congr_Ioo {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ t ∈ Ioo a b, f t = g t) : (∫ t in a..b, f t) = ∫ t in a..b, g t := by
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(Ioo_ae_eq_Ioc : (Ioo a b : Set ℝ) =ᵐ[volume] Ioc a b).mem_iff] with t ht hIoc
  rw [uIoc_of_le hab] at hIoc; exact h t (ht.2 hIoc)

private theorem derivWithin_Icc_of_mem_Ioo {f : ℝ → ℝ} {a b t : ℝ} (ht : t ∈ Ioo a b) :
    derivWithin f (Icc a b) t = deriv f t := derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)

private theorem hasDerivAt_of_Icc {f : ℝ → ℝ} {f' a b t : ℝ} (ht : t ∈ Ioo a b)
    (h : HasDerivWithinAt f f' (Icc a b) t) : HasDerivAt f f' t :=
  h.hasDerivAt (Icc_mem_nhds ht.1 ht.2)

private theorem exists_abs_bound_Icc {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc a b, |f t| ≤ M :=
  let ⟨x, _, hx⟩ := isCompact_Icc.exists_isMaxOn ⟨a, left_mem_Icc.2 hab⟩
    (continuous_abs.comp_continuousOn hf)
  ⟨|f x|, abs_nonneg _, fun _ ht ↦ hx ht⟩

private theorem mem_Ioo_of_mem_edge {a t₀ δ t : ℝ} (hδ : 0 < δ) (hδ2 : δ < (t₀ - a) / 2)
    (ht : t ∈ Ioo a (a + δ) ∪ Ioo (t₀ - δ) t₀) : t ∈ Ioo a t₀ :=
  ht.elim (fun h ↦ ⟨h.1, h.2.trans (by linarith)⟩) fun h ↦ ⟨by linarith [h.1], h.2⟩

/-! ### Sturm–Liouville Quadratic and Bilinear Forms -/

section SturmForms

/-- The **Sturm–Liouville quadratic form**
`∫ t in a..b, (p t * derivWithin η (Icc a b) t ^ 2 - q t * η t ^ 2)` on `[a, b]`. -/
def sturmQuadForm (p q η : ℝ → ℝ) (a b : ℝ) : ℝ :=
  ∫ t in a..b, (p t * derivWithin η (Icc a b) t ^ 2 - q t * η t ^ 2)

/-- The **Sturm–Liouville bilinear form**
`∫ t in a..b, (p t * derivWithin η₁ (Icc a b) t * derivWithin η₂ (Icc a b) t - q t * η₁ t * η₂ t)`
on `[a, b]`. -/
def sturmBilinForm (p q η₁ η₂ : ℝ → ℝ) (a b : ℝ) : ℝ :=
  ∫ t in a..b,
    (p t * derivWithin η₁ (Icc a b) t * derivWithin η₂ (Icc a b) t - q t * η₁ t * η₂ t)

/-- Defining interval-integral formula for `Variational.sturmQuadForm`. -/
theorem sturmQuadForm_def (p q η : ℝ → ℝ) (a b : ℝ) : sturmQuadForm p q η a b =
    ∫ t in a..b, (p t * derivWithin η (Icc a b) t ^ 2 - q t * η t ^ 2) := by rfl

/-- Defining interval-integral formula for `Variational.sturmBilinForm`. -/
theorem sturmBilinForm_def (p q η₁ η₂ : ℝ → ℝ) (a b : ℝ) : sturmBilinForm p q η₁ η₂ a b =
    ∫ t in a..b,
      (p t * derivWithin η₁ (Icc a b) t * derivWithin η₂ (Icc a b) t - q t * η₁ t * η₂ t) := by rfl

@[simp, grind =] theorem sturmQuadForm_same (p q η : ℝ → ℝ) (a : ℝ) :
    sturmQuadForm p q η a a = 0 := intervalIntegral.integral_same

@[simp, grind =] theorem sturmBilinForm_same (p q η₁ η₂ : ℝ → ℝ) (a : ℝ) :
    sturmBilinForm p q η₁ η₂ a a = 0 := intervalIntegral.integral_same

@[simp, grind =] theorem sturmQuadForm_zero (p q : ℝ → ℝ) (a b : ℝ) :
    sturmQuadForm p q 0 a b = 0 := by simp [sturmQuadForm_def]

@[simp, grind =] theorem sturmBilinForm_zero_left (p q η : ℝ → ℝ) (a b : ℝ) :
    sturmBilinForm p q 0 η a b = 0 := by simp [sturmBilinForm_def]

@[simp, grind =] theorem sturmBilinForm_zero_right (p q η : ℝ → ℝ) (a b : ℝ) :
    sturmBilinForm p q η 0 a b = 0 := by simp [sturmBilinForm_def]

/-- Symmetry of `Variational.sturmBilinForm` in its two curve arguments. -/
theorem sturmBilinForm_comm (p q η₁ η₂ : ℝ → ℝ) (a b : ℝ) :
    sturmBilinForm p q η₁ η₂ a b = sturmBilinForm p q η₂ η₁ a b :=
  intervalIntegral.integral_congr fun _ _ ↦ by ring

/-- Evaluating `Variational.sturmBilinForm` on the diagonal recovers `Variational.sturmQuadForm`. -/
theorem sturmBilinForm_self (p q η : ℝ → ℝ) (a b : ℝ) :
    sturmBilinForm p q η η a b = sturmQuadForm p q η a b :=
  intervalIntegral.integral_congr fun _ _ ↦ by ring

@[simp, grind =] theorem sturmQuadForm_smul (p q : ℝ → ℝ) (c : ℝ) (η : ℝ → ℝ) (a b : ℝ) :
    sturmQuadForm p q (c • η) a b = c ^ 2 * sturmQuadForm p q η a b := by
  rw [sturmQuadForm_def, sturmQuadForm_def, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun _ _ ↦ by
    rw [Pi.smul_apply, smul_eq_mul, derivWithin_const_smul_field]; ring

@[simp, grind =] theorem sturmQuadForm_neg (p q η : ℝ → ℝ) (a b : ℝ) :
    sturmQuadForm p q (-η) a b = sturmQuadForm p q η a b := by
  simpa using sturmQuadForm_smul p q (-1) η a b

@[simp, grind =] theorem sturmBilinForm_smul_left (p q : ℝ → ℝ) (c : ℝ) (η₁ η₂ : ℝ → ℝ)
    (a b : ℝ) : sturmBilinForm p q (c • η₁) η₂ a b = c * sturmBilinForm p q η₁ η₂ a b := by
  rw [sturmBilinForm_def, sturmBilinForm_def, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun _ _ ↦ by
    rw [Pi.smul_apply, smul_eq_mul, derivWithin_const_smul_field]; ring

@[simp, grind =] theorem sturmBilinForm_smul_right (p q : ℝ → ℝ) (c : ℝ) (η₁ η₂ : ℝ → ℝ)
    (a b : ℝ) : sturmBilinForm p q η₁ (c • η₂) a b = c * sturmBilinForm p q η₁ η₂ a b := by
  rw [sturmBilinForm_comm, sturmBilinForm_smul_left, sturmBilinForm_comm]

private theorem intervalIntegrable_sturmBilinForm {p q η₁ η₂ : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hp : ContinuousOn p (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hη₁ : ContDiffOn ℝ 1 η₁ (Icc a b)) (hη₂ : ContDiffOn ℝ 1 η₂ (Icc a b)) :
    IntervalIntegrable (fun t ↦ p t * derivWithin η₁ (Icc a b) t * derivWithin η₂ (Icc a b) t -
      q t * η₁ t * η₂ t) volume a b :=
  (((hp.mul (hη₁.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl)).mul
    (hη₂.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl)).sub
    ((hq.mul hη₁.continuousOn).mul hη₂.continuousOn)).intervalIntegrable_of_Icc hab.le

private theorem intervalIntegrable_sturmQuadForm {p q η : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hp : ContinuousOn p (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hη : ContDiffOn ℝ 1 η (Icc a b)) :
    IntervalIntegrable (fun t ↦ p t * derivWithin η (Icc a b) t ^ 2 - q t * η t ^ 2)
      volume a b := by
  simpa only [sq, mul_assoc] using
    (intervalIntegrable_sturmBilinForm hab hp hq hη hη).congr fun _ _ ↦ by ring

/-- Left additivity of `Variational.sturmBilinForm` on `C¹` curves on `[a, b]` (`a ≤ b`). -/
theorem sturmBilinForm_add_left {p q η₁ η₂ ζ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hp : ContinuousOn p (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hη₁ : ContDiffOn ℝ 1 η₁ (Icc a b)) (hη₂ : ContDiffOn ℝ 1 η₂ (Icc a b))
    (hζ : ContDiffOn ℝ 1 ζ (Icc a b)) : sturmBilinForm p q (η₁ + η₂) ζ a b =
    sturmBilinForm p q η₁ ζ a b + sturmBilinForm p q η₂ ζ a b := by
  rcases eq_or_lt_of_le hab with rfl | hab'; · simp
  rw [sturmBilinForm_def, sturmBilinForm_def, sturmBilinForm_def,
    ← intervalIntegral.integral_add (intervalIntegrable_sturmBilinForm hab' hp hq hη₁ hζ)
      (intervalIntegrable_sturmBilinForm hab' hp hq hη₂ hζ)]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le hab] at ht; rw [Pi.add_apply, derivWithin_add
    (hη₁.differentiableOn one_ne_zero t ht) (hη₂.differentiableOn one_ne_zero t ht)]; ring

/-- Right additivity of `Variational.sturmBilinForm` on `C¹` curves on `[a, b]` (`a ≤ b`). -/
theorem sturmBilinForm_add_right {p q η ζ₁ ζ₂ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hp : ContinuousOn p (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hη : ContDiffOn ℝ 1 η (Icc a b)) (hζ₁ : ContDiffOn ℝ 1 ζ₁ (Icc a b))
    (hζ₂ : ContDiffOn ℝ 1 ζ₂ (Icc a b)) : sturmBilinForm p q η (ζ₁ + ζ₂) a b =
    sturmBilinForm p q η ζ₁ a b + sturmBilinForm p q η ζ₂ a b := by
  rw [sturmBilinForm_comm, sturmBilinForm_add_left hab hp hq hζ₁ hζ₂ hη,
    sturmBilinForm_comm p q ζ₁ η, sturmBilinForm_comm p q ζ₂ η]

/-- Polarization expansion of `Variational.sturmQuadForm` on sums of `C¹` curves on `[a, b]`. -/
theorem sturmQuadForm_add {p q η₁ η₂ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hp : ContinuousOn p (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hη₁ : ContDiffOn ℝ 1 η₁ (Icc a b)) (hη₂ : ContDiffOn ℝ 1 η₂ (Icc a b)) :
    sturmQuadForm p q (η₁ + η₂) a b =
      sturmQuadForm p q η₁ a b + 2 * sturmBilinForm p q η₁ η₂ a b +
        sturmQuadForm p q η₂ a b := by
  have hsum : ContDiffOn ℝ 1 (η₁ + η₂) (Icc a b) := hη₁.add hη₂
  rw [← sturmBilinForm_self, sturmBilinForm_add_left hab hp hq hη₁ hη₂ hsum,
    sturmBilinForm_add_right hab hp hq hη₁ hη₁ hη₂,
    sturmBilinForm_add_right hab hp hq hη₂ hη₁ hη₂,
    sturmBilinForm_self, sturmBilinForm_self, sturmBilinForm_comm p q η₂ η₁]; ring

/-- Congruence of `Variational.sturmQuadForm` for functions agreeing on `Icc a b` (`a ≤ b`). -/
theorem sturmQuadForm_congr_Icc {p q η₁ η₂ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : EqOn η₁ η₂ (Icc a b)) : sturmQuadForm p q η₁ a b = sturmQuadForm p q η₂ a b :=
  intervalIntegral_congr_Ioo hab fun t ht ↦ by
    rw [h (Ioo_subset_Icc_self ht), Filter.EventuallyEq.derivWithin_eq
      (eventually_of_mem (nhdsWithin_le_nhds (Icc_mem_nhds ht.1 ht.2)) fun _ hs ↦ h hs)
      (h (Ioo_subset_Icc_self ht))]

private theorem contDiffOn_one_of_isSturmLiouvilleSolOn {p q u u₁ : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hp : ContinuousOn p (Icc a b)) (hu : ODE.IsSturmLiouvilleSolOn p q u u₁ (Icc a b)) :
    ContDiffOn ℝ 1 u (Icc a b) :=
  (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hab)).2
    ⟨fun _ ht ↦ (hu.hasDerivWithinAt_left ht).differentiableWithinAt,
      (hu.continuousOn_right.div hp fun _ ht ↦ hu.ne_zero_weight ht).congr
        fun t ht ↦ (hu.hasDerivWithinAt_left ht).derivWithin (uniqueDiffOn_Icc hab t ht)⟩

/-- **Sturm–Liouville bilinear integration by parts.** -/
theorem sturmBilinForm_eq_sub_of_isSturmLiouvilleSolOn {p q u u₁ η : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hp : ContinuousOn p (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hu : ODE.IsSturmLiouvilleSolOn p q u u₁ (Icc a b)) (hη : ContDiffOn ℝ 1 η (Icc a b)) :
    sturmBilinForm p q u η a b = u₁ b * η b - u₁ a * η a := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le
    (hu.continuousOn_right.mul hη.continuousOn) (fun t ht ↦ ?_)
    (intervalIntegrable_sturmBilinForm hab hp hq
      (contDiffOn_one_of_isSturmLiouvilleSolOn hab hp hu) hη)
  have hticc := Ioo_subset_Icc_self ht
  have hdu : derivWithin u (Icc a b) t = u₁ t / p t :=
    (hu.hasDerivWithinAt_left hticc).derivWithin (uniqueDiffOn_Icc hab t hticc)
  refine ((hasDerivAt_of_Icc ht (hu.hasDerivWithinAt_right hticc)).mul
    (hasDerivAt_of_Icc ht (hη.differentiableOn one_ne_zero t hticc).hasDerivWithinAt)).congr_deriv
    ?_
  rw [hdu, mul_div_cancel₀ _ (hu.ne_zero_weight hticc)]; ring

/-- **Boundary formula for `Variational.sturmQuadForm` on Sturm–Liouville solutions.** -/
theorem sturmQuadForm_eq_sub_of_isSturmLiouvilleSolOn {p q u u₁ : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hp : ContinuousOn p (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hu : ODE.IsSturmLiouvilleSolOn p q u u₁ (Icc a b)) :
    sturmQuadForm p q u a b = u b * u₁ b - u a * u₁ a := by
  rw [← sturmBilinForm_self, sturmBilinForm_eq_sub_of_isSturmLiouvilleSolOn hab hp hq hu
    (contDiffOn_one_of_isSturmLiouvilleSolOn hab hp hu)]; ring

/-- A Sturm–Liouville solution vanishing at `a` and `b` has zero `Variational.sturmQuadForm`. -/
theorem sturmQuadForm_eq_zero_of_isSturmLiouvilleSolOn {p q u u₁ : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hp : ContinuousOn p (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hu : ODE.IsSturmLiouvilleSolOn p q u u₁ (Icc a b)) (hua : u a = 0) (hub : u b = 0) :
    sturmQuadForm p q u a b = 0 := by
  rw [sturmQuadForm_eq_sub_of_isSturmLiouvilleSolOn hab hp hq hu, hua, hub]; ring

/-- **Classical `C²` integration by parts with boundary terms** for `Variational.sturmQuadForm`. -/
theorem sturmQuadForm_eq_sub_integral_mul_op {p q η : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hp : ContDiffOn ℝ 1 p (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hη : ContDiffOn ℝ 2 η (Icc a b)) :
    sturmQuadForm p q η a b =
      (η b * p b * derivWithin η (Icc a b) b - η a * p a * derivWithin η (Icc a b) a) -
        ∫ t in a..b, η t *
          (derivWithin (fun s ↦ p s * derivWithin η (Icc a b) s) (Icc a b) t + q t * η t) := by
  have hu := uniqueDiffOn_Icc hab
  have hη1 : ContDiffOn ℝ 1 η (Icc a b) := hη.of_le one_le_two
  have hη' : ContDiffOn ℝ 1 (derivWithin η (Icc a b)) (Icc a b) := hη.derivWithin hu (by norm_num)
  have hflux : ContDiffOn ℝ 1 (fun s ↦ p s * derivWithin η (Icc a b) s) (Icc a b) := hp.mul hη'
  have hflux_c := hflux.continuousOn_derivWithin hu le_rfl
  have hint_op : IntervalIntegrable (fun t ↦ η t * (derivWithin (fun s ↦
      p s * derivWithin η (Icc a b) s) (Icc a b) t + q t * η t)) volume a b :=
    (hη1.continuousOn.mul (hflux_c.add (hq.mul hη1.continuousOn))).intervalIntegrable_of_Icc hab.le
  have hint_sum : IntervalIntegrable (fun t ↦ p t * derivWithin η (Icc a b) t ^ 2 +
      η t * derivWithin (fun s ↦ p s * derivWithin η (Icc a b) s) (Icc a b) t) volume a b :=
    ((hp.continuousOn.mul (hη'.continuousOn.pow 2)).add
      (hη1.continuousOn.mul hflux_c)).intervalIntegrable_of_Icc hab.le
  have hibp := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le
    (hη1.continuousOn.mul hflux.continuousOn) (fun t ht ↦ ((hasDerivAt_of_Icc ht
      (hη1.differentiableOn one_ne_zero t (Ioo_subset_Icc_self ht)).hasDerivWithinAt).mul
      (hasDerivAt_of_Icc ht (hflux.differentiableOn one_ne_zero t
        (Ioo_subset_Icc_self ht)).hasDerivWithinAt)).congr_deriv (by ring)) hint_sum
  have hadd := intervalIntegral.integral_add
    (intervalIntegrable_sturmQuadForm hab hp.continuousOn hq hη1) hint_op
  have heq : (∫ t in a..b, ((p t * derivWithin η (Icc a b) t ^ 2 - q t * η t ^ 2) +
        η t * (derivWithin (fun s ↦ p s * derivWithin η (Icc a b) s) (Icc a b) t + q t * η t))) =
      ∫ t in a..b, (p t * derivWithin η (Icc a b) t ^ 2 +
        η t * derivWithin (fun s ↦ p s * derivWithin η (Icc a b) s) (Icc a b) t) :=
    intervalIntegral.integral_congr fun _ _ ↦ by ring
  dsimp only [Pi.mul_apply] at hibp; rw [sturmQuadForm_def]; linarith

/-- **Integration by parts for `Variational.sturmQuadForm`** on `C²` variations vanishing at `a`
and `b`. -/
theorem sturmQuadForm_eq_integral_mul_op {p q η : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hp : ContDiffOn ℝ 1 p (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hη : ContDiffOn ℝ 2 η (Icc a b)) (hηa : η a = 0) (hηb : η b = 0) :
    sturmQuadForm p q η a b = -∫ t in a..b,
      η t * (derivWithin (fun s ↦ p s * derivWithin η (Icc a b) s) (Icc a b) t + q t * η t) := by
  rw [sturmQuadForm_eq_sub_integral_mul_op hab hp hq hη, hηa, hηb]; ring

end SturmForms

/-! ### Jacobi–Picone Conjugate-Point Dichotomy -/

section JacobiPicone

private theorem ne_zero_on_Icc_of_quasiDeriv_ne_zero {p q w w₁ : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hw : ODE.IsSturmLiouvilleSolOn p q w w₁ (Icc a b)) (hw₁a : w₁ a ≠ 0) :
    ∃ t ∈ Icc a b, w t ≠ 0 := by
  by_contra hzero; push Not at hzero
  have ha := left_mem_Icc.2 hab.le
  have hd1 := (hw.hasDerivWithinAt_left ha).derivWithin (uniqueDiffOn_Icc hab a ha)
  have hd0 := ((hasDerivWithinAt_const a (Icc a b) (0 : ℝ)).congr hzero
    (hzero a ha)).derivWithin (uniqueDiffOn_Icc hab a ha)
  exact hw₁a ((div_eq_zero_iff.1 (hd1.symm.trans hd0)).resolve_right (hw.ne_zero_weight ha))

private theorem tendsto_sq_mul_quasiDeriv_div_nhdsWithin_Ioo_zero
    {p q w w₁ η : ℝ → ℝ} {a b x₀ : ℝ} (hab : a < b)
    (hp : ContinuousOn p (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hw : ODE.IsSturmLiouvilleSolOn p q w w₁ (Icc a b)) (hw_ioo : ∀ t ∈ Ioo a b, w t ≠ 0)
    (hη : ContDiffOn ℝ 1 η (Icc a b)) (hx₀ : x₀ ∈ Icc a b) (hx₀_not : x₀ ∉ Ioo a b)
    (hηx₀ : η x₀ = 0) : Tendsto (fun t ↦ η t ^ 2 * w₁ t / w t) (𝓝[Ioo a b] x₀) (𝓝 0) := by
  have hmid : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have hw_nt : ∃ t ∈ Icc a b, w t ≠ 0 := ⟨_, Ioo_subset_Icc_self hmid, hw_ioo _ hmid⟩
  have hη_lim : Tendsto η (𝓝[Ioo a b] x₀) (𝓝 0) := by
    simpa only [hηx₀] using ((hη.continuousOn x₀ hx₀).mono Ioo_subset_Icc_self).tendsto
  have hw_lim := ((hw.continuousOn_left x₀ hx₀).mono Ioo_subset_Icc_self).tendsto
  have hw₁_lim := ((hw.continuousOn_right x₀ hx₀).mono Ioo_subset_Icc_self).tendsto
  by_cases hwx₀ : w x₀ = 0
  · have hw'_ne := div_ne_zero (ODE.quasiDeriv_ne_zero_of_eq_zero hp hq hw hw_nt hx₀ hwx₀)
      (hw.ne_zero_weight hx₀)
    have hslope_η := (hasDerivWithinAt_iff_tendsto_slope' hx₀_not).1
      (((hη.differentiableOn one_ne_zero x₀ hx₀).hasDerivWithinAt).mono Ioo_subset_Icc_self)
    have hslope_w := (hasDerivWithinAt_iff_tendsto_slope' hx₀_not).1
      ((hw.hasDerivWithinAt_left hx₀).mono Ioo_subset_Icc_self)
    refine (by simpa only [zero_mul] using ((hη_lim.mul hslope_η).mul
      (hslope_w.inv₀ hw'_ne)).mul hw₁_lim : Tendsto (fun t ↦
      η t * slope η x₀ t * (slope w x₀ t)⁻¹ * w₁ t) (𝓝[Ioo a b] x₀) (𝓝 0)).congr'
      (Eventually.mono self_mem_nhdsWithin fun t ht ↦ ?_)
    have hne : t - x₀ ≠ 0 := sub_ne_zero.2 fun hEq ↦ hx₀_not (hEq ▸ ht)
    simp only [slope_def_field, hηx₀, hwx₀, sub_zero]; field_simp [hne, hw_ioo t ht]
  · have hdiv := ((hη_lim.pow 2).mul hw₁_lim).div hw_lim hwx₀
    rwa [zero_pow two_ne_zero, zero_mul, zero_div] at hdiv

private theorem hasDerivAt_sq_mul_quasiDeriv_div {p q w w₁ η : ℝ → ℝ} {a b t : ℝ}
    (hw : ODE.IsSturmLiouvilleSolOn p q w w₁ (Icc a b)) (hη : ContDiffOn ℝ 1 η (Icc a b))
    (ht : t ∈ Ioo a b) (hwt : w t ≠ 0) : HasDerivAt (fun s ↦ η s ^ 2 * w₁ s / w s)
      ((p t * derivWithin η (Icc a b) t ^ 2 - q t * η t ^ 2) -
        p t * (derivWithin η (Icc a b) t - η t * w₁ t / (p t * w t)) ^ 2) t := by
  have hticc := Ioo_subset_Icc_self ht
  have hdη_sq : HasDerivAt (fun s ↦ η s ^ 2) (2 * η t * derivWithin η (Icc a b) t) t := by
    simpa only [Pi.pow_def, Nat.add_one_sub_one, pow_one, Nat.cast_ofNat] using
      (hasDerivAt_of_Icc ht (hη.differentiableOn one_ne_zero t hticc).hasDerivWithinAt).pow 2
  refine ((hdη_sq.mul (hasDerivAt_of_Icc ht (hw.hasDerivWithinAt_right hticc))).div
    (hasDerivAt_of_Icc ht (hw.hasDerivWithinAt_left hticc)) hwt).congr_deriv ?_
  have hpt := hw.ne_zero_weight hticc; simp only [Pi.mul_apply]; field_simp [hpt, hwt]; ring

private theorem continuousOn_piconeRem {p q w w₁ η : ℝ → ℝ} {a b c d : ℝ} (hab : a < b)
    (hp : ContinuousOn p (Icc a b)) (hw : ODE.IsSturmLiouvilleSolOn p q w w₁ (Icc a b))
    (hw_ioo : ∀ t ∈ Ioo a b, w t ≠ 0) (hη : ContDiffOn ℝ 1 η (Icc a b)) (hac : a < c)
    (hdb : d < b) : ContinuousOn
      (fun t ↦ p t * (derivWithin η (Icc a b) t - η t * w₁ t / (p t * w t)) ^ 2) (Icc c d) := by
  have hsub : Icc c d ⊆ Ioo a b := fun _ ht ↦ ⟨hac.trans_le ht.1, ht.2.trans_lt hdb⟩
  have hs := hsub.trans Ioo_subset_Icc_self
  exact (hp.mono hs).mul (((hη.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl).mono hs).sub
    (((hη.continuousOn.mono hs).mul (hw.continuousOn_right.mono hs)).div ((hp.mono hs).mul
      (hw.continuousOn_left.mono hs)) fun t ht ↦ mul_ne_zero (hw.ne_zero_weight (hs ht))
        (hw_ioo t (hsub ht))) |>.pow 2)

private theorem continuousWithinAt_primitive_Icc {f : ℝ → ℝ} {a b t : ℝ}
    (hf : ContinuousOn f (Icc a b)) (ht : t ∈ Icc a b) :
    ContinuousWithinAt (fun x ↦ ∫ s in a..x, f s) (Icc a b) t := by
  have : Fact (t ∈ Icc a b) := ⟨ht⟩
  exact (intervalIntegral.integral_hasDerivWithinAt_right
    ((hf.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
    (hf.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hf t ht)).continuousWithinAt

private theorem integral_picone_rem_le_sturmQuadForm {p q w w₁ η : ℝ → ℝ} {a b c₀ d₀ : ℝ}
    (hab : a < b) (hp : ContinuousOn p (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hw : ODE.IsSturmLiouvilleSolOn p q w w₁ (Icc a b)) (hw_ioo : ∀ t ∈ Ioo a b, w t ≠ 0)
    (hη : ContDiffOn ℝ 1 η (Icc a b)) (hηa : η a = 0) (hηb : η b = 0)
    (hac₀ : a < c₀) (hc₀d₀ : c₀ ≤ d₀) (hd₀b : d₀ < b) :
    0 ≤ ∫ t in c₀..d₀, p t * (derivWithin η (Icc a b) t - η t * w₁ t / (p t * w t)) ^ 2 ∧
      (∫ t in c₀..d₀, p t * (derivWithin η (Icc a b) t - η t * w₁ t / (p t * w t)) ^ 2) ≤
        sturmQuadForm p q η a b := by
  let g : ℝ → ℝ := fun t ↦ p t * (derivWithin η (Icc a b) t - η t * w₁ t / (p t * w t)) ^ 2
  let h : ℝ → ℝ := fun t ↦ p t * derivWithin η (Icc a b) t ^ 2 - q t * η t ^ 2
  let F : ℝ → ℝ := fun t ↦ η t ^ 2 * w₁ t / w t
  have hh_cont : ContinuousOn h (Icc a b) :=
    (hp.mul ((hη.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl).pow 2)).sub
      (hq.mul (hη.continuousOn.pow 2))
  have hg_nn : ∀ {c d : ℝ}, a < c → d < b → ∀ t ∈ Icc c d, 0 ≤ g t := fun _ _ t ht ↦
    mul_nonneg (hw.pos_weight ⟨by linarith [ht.1], by linarith [ht.2]⟩).le (sq_nonneg _)
  refine ⟨intervalIntegral.integral_nonneg hc₀d₀ (hg_nn hac₀ hd₀b), ?_⟩
  have hsub_bound : ∀ c ∈ Ioo a c₀, ∀ d ∈ Ioo d₀ b,
      (∫ t in c₀..d₀, g t) ≤ (∫ t in a..d, h t) - (∫ t in a..c, h t) - (F d - F c) := by
    intro c hc d hd
    have hcd : c ≤ d := hc.2.le.trans (hc₀d₀.trans hd.1.le)
    have hgc := continuousOn_piconeRem hab hp hw hw_ioo hη hc.1 hd.2
    have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      ((hgc.mono (Icc_subset_Icc_right (hc₀d₀.trans hd.1.le))).intervalIntegrable_of_Icc hc.2.le)
      ((continuousOn_piconeRem hab hp hw hw_ioo hη hac₀ hd₀b).intervalIntegrable_of_Icc hc₀d₀)
    have h2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      ((hgc.mono (Icc_subset_Icc_right hd.1.le)).intervalIntegrable_of_Icc (hc.2.le.trans hc₀d₀))
      ((hgc.mono (Icc_subset_Icc_left (hc.2.le.trans hc₀d₀))).intervalIntegrable_of_Icc hd.1.le)
    have hl_nn : 0 ≤ ∫ t in c..c₀, g t :=
      intervalIntegral.integral_nonneg hc.2.le (hg_nn hc.1 (hc₀d₀.trans_lt hd₀b))
    have hr_nn : 0 ≤ ∫ t in d₀..d, g t :=
      intervalIntegral.integral_nonneg hd.1.le (hg_nn (hac₀.trans_le hc₀d₀) hd.2)
    have hh_cd : IntervalIntegrable h volume c d :=
      (hh_cont.mono (Icc_subset_Icc hc.1.le hd.2.le)).intervalIntegrable_of_Icc hcd
    have hsub : Icc c d ⊆ Ioo a b := fun t ht ↦ ⟨hc.1.trans_le ht.1, ht.2.trans_lt hd.2⟩
    have hftc : (∫ t in c..d, h t) - (∫ t in c..d, g t) = F d - F c := by
      rw [← intervalIntegral.integral_sub hh_cd (hgc.intervalIntegrable_of_Icc hcd)]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hcd
        (((hη.continuousOn.mono (hsub.trans Ioo_subset_Icc_self)).pow 2 |>.mul
            (hw.continuousOn_right.mono (hsub.trans Ioo_subset_Icc_self))).div
          (hw.continuousOn_left.mono (hsub.trans Ioo_subset_Icc_self))
          fun t ht ↦ hw_ioo t (hsub ht))
        (fun t ht ↦ hasDerivAt_sq_mul_quasiDeriv_div hw hη ⟨hc.1.trans ht.1, ht.2.trans hd.2⟩
          (hw_ioo t ⟨hc.1.trans ht.1, ht.2.trans hd.2⟩))
        (hh_cd.sub (hgc.intervalIntegrable_of_Icc hcd))
    have hh_split := intervalIntegral.integral_add_adjacent_intervals
      ((hh_cont.mono (Icc_subset_Icc_right (hc.2.le.trans (hc₀d₀.trans hd₀b.le)))
        ).intervalIntegrable_of_Icc hc.1.le) hh_cd
    linarith
  have hlim_a := tendsto_sq_mul_quasiDeriv_div_nhdsWithin_Ioo_zero hab hp hq hw hw_ioo hη
    (left_mem_Icc.2 hab.le) (fun ha ↦ lt_irrefl a ha.1) hηa
  have hlim_b := tendsto_sq_mul_quasiDeriv_div_nhdsWithin_Ioo_zero hab hp hq hw hw_ioo hη
    (right_mem_Icc.2 hab.le) (fun hb ↦ lt_irrefl b hb.2) hηb
  have hstep_c : ∀ c ∈ Ioo a c₀,
      (∫ t in c₀..d₀, g t) ≤ (∫ t in a..b, h t) - (∫ t in a..c, h t) - (0 - F c) := fun c hc ↦ by
    have : (𝓝[Ioo d₀ b] b).NeBot := mem_closure_iff_nhdsWithin_neBot.1 <| by
      rw [closure_Ioo hd₀b.ne]; exact right_mem_Icc.2 hd₀b.le
    have hId := (continuousWithinAt_primitive_Icc hh_cont
      (right_mem_Icc.2 hab.le)).tendsto.mono_left (nhdsWithin_mono b fun (t : ℝ) (ht : t ∈ Ioo d₀ b)
        ↦ ⟨(hac₀.trans_le hc₀d₀).le.trans ht.1.le, ht.2.le⟩)
    exact ge_of_tendsto ((hId.sub_const (∫ t in a..c, h t)).sub ((hlim_b.mono_left
      (nhdsWithin_mono b (Ioo_subset_Ioo_left (hac₀.trans_le hc₀d₀).le))).sub_const (F c)))
      (eventually_nhdsWithin_of_forall fun d hd ↦ hsub_bound c hc d hd)
  have : (𝓝[Ioo a c₀] a).NeBot := mem_closure_iff_nhdsWithin_neBot.1 <| by
    rw [closure_Ioo hac₀.ne]; exact left_mem_Icc.2 hac₀.le
  have hIc : Tendsto (fun c ↦ ∫ t in a..c, h t) (𝓝[Ioo a c₀] a) (𝓝 0) := by
    have hc := (continuousWithinAt_primitive_Icc hh_cont (left_mem_Icc.2 hab.le)).tendsto
    rw [intervalIntegral.integral_same] at hc
    exact hc.mono_left (nhdsWithin_mono a fun (t : ℝ) (ht : t ∈ Ioo a c₀) ↦
      ⟨ht.1.le, ht.2.le.trans (hc₀d₀.trans hd₀b.le)⟩)
  simpa only [sub_zero, sturmQuadForm_def] using ge_of_tendsto
    (((tendsto_const_nhds.sub hIc).sub (tendsto_const_nhds.sub
      (hlim_a.mono_left (nhdsWithin_mono a (Ioo_subset_Ioo_right (hc₀d₀.trans hd₀b.le)))))) :
      Tendsto (fun c ↦ (∫ t in a..b, h t) - (∫ t in a..c, h t) - (0 - F c))
        (𝓝[Ioo a c₀] a) (𝓝 ((∫ t in a..b, h t) - 0 - (0 - 0))))
    (eventually_nhdsWithin_of_forall hstep_c)

/-- **Jacobi–Picone nonnegativity at or before the first conjugate point.** -/
theorem sturmQuadForm_nonneg_of_ne_zero_Ioo {p q w w₁ η : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hp : ContinuousOn p (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hw : ODE.IsSturmLiouvilleSolOn p q w w₁ (Icc a b)) (hw_ioo : ∀ t ∈ Ioo a b, w t ≠ 0)
    (hη : ContDiffOn ℝ 1 η (Icc a b)) (hηa : η a = 0) (hηb : η b = 0) :
    0 ≤ sturmQuadForm p q η a b := by
  have hm := integral_picone_rem_le_sturmQuadForm hab hp hq hw hw_ioo hη hηa hηb
    (c₀ := (a + b) / 2) (d₀ := (a + b) / 2) (by linarith) le_rfl (by linarith)
  rw [intervalIntegral.integral_same] at hm; exact hm.2

/-- **Jacobi–Picone nonnegativity before the first conjugate point.** -/
theorem sturmQuadForm_nonneg_of_ne_zero_Ioc {p q w w₁ η : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hp : ContinuousOn p (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hw : ODE.IsSturmLiouvilleSolOn p q w w₁ (Icc a b)) (hw_ioc : ∀ t ∈ Ioc a b, w t ≠ 0)
    (hη : ContDiffOn ℝ 1 η (Icc a b)) (hηa : η a = 0) (hηb : η b = 0) :
    0 ≤ sturmQuadForm p q η a b :=
  sturmQuadForm_nonneg_of_ne_zero_Ioo hab hp hq hw (fun t ht ↦ hw_ioc t (Ioo_subset_Ioc_self ht))
    hη hηa hηb

private theorem eq_const_mul_of_sturmQuadForm_eq_zero {p q w w₁ η : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hp : ContinuousOn p (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hw : ODE.IsSturmLiouvilleSolOn p q w w₁ (Icc a b)) (hw_ioo : ∀ t ∈ Ioo a b, w t ≠ 0)
    (hη : ContDiffOn ℝ 1 η (Icc a b)) (hηa : η a = 0) (hηb : η b = 0)
    (hQ0 : sturmQuadForm p q η a b = 0) : ∃ c : ℝ, ∀ t ∈ Icc a b, η t = c * w t := by
  let g : ℝ → ℝ := fun t ↦ p t * (derivWithin η (Icc a b) t - η t * w₁ t / (p t * w t)) ^ 2
  have hg_ioo : ∀ t ∈ Ioo a b, g t = 0 := fun t ht ↦ by
    have hb := integral_picone_rem_le_sturmQuadForm hab hp hq hw hw_ioo hη hηa hηb
      (by linarith [ht.1] : a < (a + t) / 2) (by linarith [ht.1, ht.2])
      (by linarith [ht.2] : (t + b) / 2 < b)
    by_contra hne
    have hpos := intervalIntegral.integral_pos (by linarith [ht.1, ht.2] :
        (a + t) / 2 < (t + b) / 2)
      (continuousOn_piconeRem hab hp hw hw_ioo hη (by linarith [ht.1]) (by linarith [ht.2]))
      (fun s hs ↦ mul_nonneg (hw.pos_weight ⟨by linarith [ht.1, hs.1],
        hs.2.trans (by linarith [ht.2])⟩).le (sq_nonneg _))
      ⟨t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, lt_of_le_of_ne
        (mul_nonneg (hw.pos_weight (Ioo_subset_Icc_self ht)).le (sq_nonneg _)) (Ne.symm hne)⟩
    linarith [hb.2, hQ0]
  have hquot_deriv : ∀ t ∈ Ioo a b, HasDerivWithinAt (fun s ↦ η s / w s) 0 (Ioo a b) t := by
    intro t ht; have hticc := Ioo_subset_Icc_self ht
    have hwt := hw_ioo t ht; have hpt := hw.ne_zero_weight hticc
    have hdiff0 : derivWithin η (Icc a b) t - η t * w₁ t / (p t * w t) = 0 :=
      sq_eq_zero_iff.1 ((mul_eq_zero.1 (hg_ioo t ht)).resolve_left (hw.pos_weight hticc).ne')
    refine ((((hη.differentiableOn one_ne_zero t hticc).hasDerivWithinAt).mono
      Ioo_subset_Icc_self).div ((hw.hasDerivWithinAt_left hticc).mono Ioo_subset_Icc_self)
      hwt).congr_deriv ?_
    calc (derivWithin η (Icc a b) t * w t - η t * (w₁ t / p t)) / w t ^ 2
        = (derivWithin η (Icc a b) t - η t * w₁ t / (p t * w t)) / w t := by field_simp [hpt, hwt]
      _ = 0 := by rw [hdiff0, zero_div]
  exact ⟨η ((a + b) / 2) / w ((a + b) / 2), fun t ht ↦ (EqOn.of_subset_closure (fun s hs ↦ by
    have h := (convex_Ioo a b).norm_image_sub_le_of_norm_hasDerivWithin_le hquot_deriv (C := 0)
      (fun _ _ ↦ norm_zero.le) (⟨by linarith, by linarith⟩ : (a + b) / 2 ∈ Ioo a b) hs
    rwa [zero_mul, norm_le_zero_iff, sub_eq_zero, div_eq_iff (hw_ioo s hs)] at h)
    hη.continuousOn (continuousOn_const.mul hw.continuousOn_left)
    Ioo_subset_Icc_self (closure_Ioo hab.ne).ge) ht⟩

/-- **Jacobi–Picone strict positive definiteness before the first conjugate point.** -/
theorem sturmQuadForm_pos_of_ne_zero_Ioc {p q w w₁ η : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hp : ContinuousOn p (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hw : ODE.IsSturmLiouvilleSolOn p q w w₁ (Icc a b)) (hw_ioc : ∀ t ∈ Ioc a b, w t ≠ 0)
    (hη : ContDiffOn ℝ 1 η (Icc a b)) (hηa : η a = 0) (hηb : η b = 0)
    (hη_ne : ∃ t ∈ Icc a b, η t ≠ 0) : 0 < sturmQuadForm p q η a b := by
  refine lt_of_le_of_ne (sturmQuadForm_nonneg_of_ne_zero_Ioc hab hp hq hw hw_ioc hη hηa hηb)
    fun h0 ↦ ?_
  obtain ⟨c, hc⟩ := eq_const_mul_of_sturmQuadForm_eq_zero hab hp hq hw
    (fun t ht ↦ hw_ioc t (Ioo_subset_Ioc_self ht)) hη hηa hηb h0.symm
  have hc0 : c = 0 := (mul_eq_zero.1 (hηb.symm.trans (hc b (right_mem_Icc.2 hab.le))).symm
    ).resolve_right (hw_ioc b (right_mem_Ioc.2 hab))
  exact hη_ne.elim fun t ⟨ht, hηt⟩ ↦ hηt (by simpa only [hc0, zero_mul] using hc t ht)

/-- **Jacobi–Picone rigidity at the first conjugate point.** -/
theorem sturmQuadForm_eq_zero_iff_of_first_conjugate {p q w w₁ η : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hp : ContinuousOn p (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hw : ODE.IsSturmLiouvilleSolOn p q w w₁ (Icc a b)) (hwa : w a = 0) (hwb : w b = 0)
    (hw_ioo : ∀ t ∈ Ioo a b, w t ≠ 0) (hη : ContDiffOn ℝ 1 η (Icc a b))
    (hηa : η a = 0) (hηb : η b = 0) :
    sturmQuadForm p q η a b = 0 ↔ ∃ c : ℝ, ∀ t ∈ Icc a b, η t = c * w t := by
  refine ⟨eq_const_mul_of_sturmQuadForm_eq_zero hab hp hq hw hw_ioo hη hηa hηb, fun ⟨c, hc⟩ ↦ ?_⟩
  rw [sturmQuadForm_congr_Icc hab.le (η₂ := c • w) hc, sturmQuadForm_smul,
    sturmQuadForm_eq_zero_of_isSturmLiouvilleSolOn hab hp hq hw hwa hwb, mul_zero]

private def hermiteStep (s : ℝ) : ℝ :=
  if s ≤ 0 then 0 else if s < 1 then 3 * s ^ 2 - 2 * s ^ 3 else 1

private def hermiteStepDeriv (s : ℝ) : ℝ := max 0 (6 * s * (1 - s))

private theorem hermiteStep_of_nonpos {s : ℝ} (hs : s ≤ 0) : hermiteStep s = 0 := by
  simp [hermiteStep, hs]

private theorem hermiteStep_of_one_le {s : ℝ} (hs : 1 ≤ s) : hermiteStep s = 1 := by
  simp [hermiteStep, not_le.2 (zero_lt_one.trans_le hs), not_lt.2 hs]

private theorem hermiteStep_bnd (s : ℝ) : 0 ≤ hermiteStep s ∧ hermiteStep s ≤ 1 := by
  unfold hermiteStep; split_ifs with h1 h2
  · exact ⟨le_rfl, zero_le_one⟩
  · have h0 := not_le.1 h1; exact ⟨by nlinarith [sq_nonneg s], by nlinarith [sq_nonneg (1 - s)]⟩
  · exact ⟨zero_le_one, le_rfl⟩

private theorem abs_hermiteStepDeriv_le (s : ℝ) : |hermiteStepDeriv s| ≤ 2 := by
  rw [abs_of_nonneg (le_max_left _ _)]
  exact max_le zero_le_two (by nlinarith [sq_nonneg (s - 1 / 2)])

private theorem hasDerivAt_hermiteStep (s : ℝ) :
    HasDerivAt hermiteStep (hermiteStepDeriv s) s := by
  have hp : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ 3 * t ^ 2 - 2 * t ^ 3) (6 * x * (1 - x)) x :=
    fun x ↦ (((hasDerivAt_pow 2 x).const_mul 3).sub ((hasDerivAt_pow 3 x).const_mul 2)).congr_deriv
      (by ring)
  rcases lt_trichotomy s 0 with hs0 | rfl | hs0
  · rw [show hermiteStepDeriv s = 0 from max_eq_left (by nlinarith)]
    exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
      (Eventually.mono (Iio_mem_nhds hs0) fun _ hx ↦ hermiteStep_of_nonpos hx.le)
  · rw [show hermiteStepDeriv 0 = 0 by simp [hermiteStepDeriv], ← hasDerivWithinAt_univ,
      ← Iic_union_Ici (a := (0 : ℝ))]
    refine ((hasDerivWithinAt_const (0 : ℝ) (Iic 0) (0 : ℝ)).congr
      (fun _ hx ↦ hermiteStep_of_nonpos hx) (hermiteStep_of_nonpos le_rfl)).union ?_
    refine (by simpa using (hp 0).hasDerivWithinAt :
      HasDerivWithinAt (fun x : ℝ ↦ 3 * x ^ 2 - 2 * x ^ 3) 0 (Ici 0) 0).congr_of_eventuallyEq
      (Eventually.mono (Ico_mem_nhdsGE zero_lt_one) fun x hx ↦ ?_) (by simp [hermiteStep])
    rcases eq_or_lt_of_le hx.1 with rfl | h0 <;> simp [hermiteStep, *, hx.2]
  · rcases lt_trichotomy s 1 with hs1 | rfl | hs1
    · rw [show hermiteStepDeriv s = 6 * s * (1 - s) from max_eq_right (by nlinarith)]
      exact (hp s).congr_of_eventuallyEq (Eventually.mono (Ioo_mem_nhds hs0 hs1)
        fun x hx ↦ by simp [hermiteStep, not_le.2 hx.1, hx.2])
    · rw [show hermiteStepDeriv 1 = 0 by simp [hermiteStepDeriv], ← hasDerivWithinAt_univ,
        ← Iic_union_Ici (a := (1 : ℝ))]
      refine HasDerivWithinAt.union ?_ ((hasDerivWithinAt_const (1 : ℝ) (Ici 1) (1 : ℝ)).congr
        (fun _ hx ↦ hermiteStep_of_one_le hx) (hermiteStep_of_one_le le_rfl))
      refine (by simpa using (hp 1).hasDerivWithinAt :
        HasDerivWithinAt (fun x : ℝ ↦ 3 * x ^ 2 - 2 * x ^ 3) 0 (Iic 1) 1).congr_of_eventuallyEq
        (Eventually.mono (Ioc_mem_nhdsLE zero_lt_one) fun x hx ↦ ?_)
        (by simp [hermiteStep]; norm_num)
      rcases eq_or_lt_of_le hx.2 with rfl | hx1
      · simp [hermiteStep]; norm_num
      · simp [hermiteStep, not_le.2 hx.1, hx1]
    · rw [show hermiteStepDeriv s = 0 from max_eq_left (by nlinarith)]
      exact (hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq
        (Eventually.mono (Ioi_mem_nhds hs1) fun _ hx ↦ hermiteStep_of_one_le hx.le)

private theorem contDiff_hermiteStep : ContDiff ℝ 1 hermiteStep :=
  contDiff_one_iff_deriv.2 ⟨fun s ↦ (hasDerivAt_hermiteStep s).differentiableAt,
    by simpa only [funext fun s ↦ (hasDerivAt_hermiteStep s).deriv] using
      (by unfold hermiteStepDeriv; fun_prop : Continuous hermiteStepDeriv)⟩

private def jacobiBump (c₁ c₂ r t : ℝ) : ℝ :=
  hermiteStep ((t - c₁) / r) * hermiteStep ((c₂ - t) / r)

private theorem contDiff_jacobiBump (c₁ c₂ r : ℝ) : ContDiff ℝ 1 (jacobiBump c₁ c₂ r) :=
  (contDiff_hermiteStep.comp ((contDiff_id.sub contDiff_const).div_const r)).mul
    (contDiff_hermiteStep.comp ((contDiff_const.sub contDiff_id).div_const r))

private theorem jacobiBump_eq_zero {c₁ c₂ r t : ℝ} (hr : 0 < r) (ht : t ∉ Ioo c₁ c₂) :
    jacobiBump c₁ c₂ r t = 0 := by
  rw [mem_Ioo, not_and_or, not_lt, not_lt] at ht
  rcases ht with h | h <;>
    simp [jacobiBump, hermiteStep_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h) hr.le)]

private theorem jacobiBump_eq_one {c₁ c₂ r t : ℝ} (hr : 0 < r) (h1 : c₁ + r ≤ t) (h2 : t ≤ c₂ - r) :
    jacobiBump c₁ c₂ r t = 1 := by
  rw [jacobiBump, hermiteStep_of_one_le ((one_le_div hr).2 (by linarith)),
    hermiteStep_of_one_le ((one_le_div hr).2 (by linarith)), mul_one]

private theorem jacobiBump_bnd {c₁ c₂ r : ℝ} (hr : 0 < r) (t : ℝ) :
    |jacobiBump c₁ c₂ r t| ≤ 1 ∧ |deriv (jacobiBump c₁ c₂ r) t| ≤ 4 / r := by
  have hd1 := (hasDerivAt_hermiteStep ((t - c₁) / r)).scomp t
    (by simpa using ((hasDerivAt_id t).sub_const c₁).div_const r)
  have hd2 := (hasDerivAt_hermiteStep ((c₂ - t) / r)).scomp t
    (by simpa [neg_div] using ((hasDerivAt_const t c₂).sub (hasDerivAt_id t)).div_const r)
  have hb1 : |hermiteStep ((t - c₁) / r)| ≤ 1 :=
    abs_le.2 ⟨by linarith [(hermiteStep_bnd ((t - c₁) / r)).1], (hermiteStep_bnd _).2⟩
  have hb2 : |hermiteStep ((c₂ - t) / r)| ≤ 1 :=
    abs_le.2 ⟨by linarith [(hermiteStep_bnd ((c₂ - t) / r)).1], (hermiteStep_bnd _).2⟩
  refine ⟨by rw [jacobiBump, abs_mul]; nlinarith [abs_nonneg (hermiteStep ((t - c₁) / r)),
    abs_nonneg (hermiteStep ((c₂ - t) / r))], ?_⟩
  have hd : deriv (jacobiBump c₁ c₂ r) t = _ := (hd1.mul hd2).deriv
  simp only [smul_eq_mul, Function.comp_apply] at hd; rw [hd]
  have ha1 := abs_hermiteStepDeriv_le ((t - c₁) / r)
  have ha2 := abs_hermiteStepDeriv_le ((c₂ - t) / r)
  have hr_abs : |r⁻¹| = r⁻¹ ∧ |-r⁻¹| = r⁻¹ := by simp [abs_of_pos hr]
  calc |r⁻¹ * hermiteStepDeriv ((t - c₁) / r) * hermiteStep ((c₂ - t) / r) +
        hermiteStep ((t - c₁) / r) * (-r⁻¹ * hermiteStepDeriv ((c₂ - t) / r))|
      ≤ |r⁻¹| * |hermiteStepDeriv ((t - c₁) / r)| * |hermiteStep ((c₂ - t) / r)| +
        |hermiteStep ((t - c₁) / r)| * (|-r⁻¹| * |hermiteStepDeriv ((c₂ - t) / r)|) :=
        (abs_add_le _ _).trans (add_le_add (by simp only [abs_mul, le_rfl])
          (by simp only [abs_mul, le_rfl]))
    _ ≤ r⁻¹ * 2 * 1 + 1 * (r⁻¹ * 2) := by rw [hr_abs.1, hr_abs.2]; gcongr
    _ = 4 / r := by ring

private theorem contDiff_jacobiTruncSol {p q w w₁ : ℝ → ℝ} {a b t₀ δ : ℝ} (hab : a < b)
    (ht₀ : t₀ ∈ Ioo a b) (hδ : 0 < δ) (hp : ContinuousOn p (Icc a b))
    (hw : ODE.IsSturmLiouvilleSolOn p q w w₁ (Icc a b)) :
    let χ := jacobiBump (a + δ / 2) (t₀ - δ / 2) (δ / 2)
    let u : ℝ → ℝ := fun t ↦ if t ∈ Ioo a t₀ then χ t * w t else 0
    ContDiff ℝ 1 u ∧ ∀ t ∈ Ioo a t₀, HasDerivAt u (deriv χ t * w t + χ t * (w₁ t / p t)) t := by
  intro χ u
  have hχ := contDiff_jacobiBump (a + δ / 2) (t₀ - δ / 2) (δ / 2)
  have hw_cd := contDiffOn_one_of_isSturmLiouvilleSolOn hab hp hw
  refine ⟨contDiff_iff_contDiffAt.2 fun t ↦ ?_, fun t ht ↦ ?_⟩
  · by_cases ht_oo : t ∈ Ioo a t₀
    · have ht_ab : t ∈ Ioo a b := ⟨ht_oo.1, ht_oo.2.trans ht₀.2⟩
      exact (hχ.contDiffAt.mul ((hw_cd.contDiffWithinAt (Ioo_subset_Icc_self ht_ab)).contDiffAt
        (Icc_mem_nhds ht_ab.1 ht_ab.2))).congr_of_eventuallyEq
        (Eventually.mono (isOpen_Ioo.mem_nhds ht_oo) fun s hs ↦ ite_eq_left hs)
    · have hS : (Iio (a + δ / 2) ∪ Ioi (t₀ - δ / 2)) ∈ 𝓝 t :=
        (isOpen_Iio.union isOpen_Ioi).mem_nhds <| by
          rw [mem_Ioo, not_and_or, not_lt, not_lt] at ht_oo
          rcases ht_oo with h | h
          · exact Or.inl (show t < a + δ / 2 by linarith)
          · exact Or.inr (show t₀ - δ / 2 < t by linarith)
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        (Eventually.mono hS fun s hs ↦ ?_)
      by_cases hs_oo : s ∈ Ioo a t₀
      · have hs_not : s ∉ Ioo (a + δ / 2) (t₀ - δ / 2) := fun hm ↦
          hs.elim (fun h ↦ hm.1.not_ge h.le) (fun h ↦ hm.2.not_ge h.le)
        dsimp only [u, χ]
        rw [ite_eq_left hs_oo, jacobiBump_eq_zero (half_pos hδ) hs_not, zero_mul]
      · dsimp only [u]; rw [ite_eq_right hs_oo]
  · have ht_ab : t ∈ Ioo a b := ⟨ht.1, ht.2.trans ht₀.2⟩
    exact (((hχ.differentiable one_ne_zero t).hasDerivAt).mul
      (hasDerivAt_of_Icc ht_ab (hw.hasDerivWithinAt_left (Ioo_subset_Icc_self ht_ab)))
      ).congr_of_eventuallyEq (Eventually.mono (isOpen_Ioo.mem_nhds ht) fun s hs ↦ ite_eq_left hs)

private theorem abs_integral_sub_Icc_le {G F : ℝ → ℝ} {a t₀ b δ C : ℝ}
    (hδ : 0 < δ) (hδ2 : δ < (t₀ - a) / 2) (ht₀b : t₀ ≤ b)
    (hG : IntervalIntegrable G volume a b) (hF : IntervalIntegrable F volume a t₀)
    (hG_tail : ∀ t ∈ Ioo t₀ b, G t = 0) (hG_mid : EqOn G F (Ioo (a + δ) (t₀ - δ)))
    (hG_edge : ∀ t ∈ Ioo a (a + δ) ∪ Ioo (t₀ - δ) t₀, |G t| ≤ C ∧ |F t| ≤ C) :
    |(∫ t in a..b, G t) - ∫ t in a..t₀, F t| ≤ 4 * C * δ := by
  have hat₀ : a ≤ t₀ := by linarith
  have hGt₀ := hG.mono_set (by rw [uIcc_of_le hat₀, uIcc_of_le (hat₀.trans ht₀b)]
                               exact Icc_subset_Icc_right ht₀b)
  have hGb := hG.mono_set (by rw [uIcc_of_le ht₀b, uIcc_of_le (hat₀.trans ht₀b)]
                              exact Icc_subset_Icc_left hat₀)
  have htail : (∫ t in t₀..b, G t) = 0 := by
    rw [← intervalIntegral.integral_zero (a := t₀) (b := b)]
    exact intervalIntegral_congr_Ioo ht₀b hG_tail
  have hsplitG := intervalIntegral.integral_add_adjacent_intervals hGt₀ hGb
  rw [htail, add_zero] at hsplitG
  have hD := hGt₀.sub hF
  have hd1 := hD.mono_set (by
    rw [uIcc_of_le (by linarith : a ≤ a + δ), uIcc_of_le hat₀]
    exact Icc_subset_Icc_right (by linarith))
  have hd2 := hD.mono_set (by
    rw [uIcc_of_le (by linarith : a + δ ≤ t₀ - δ), uIcc_of_le hat₀]
    exact Icc_subset_Icc (by linarith) (by linarith))
  have hd3 := hD.mono_set (by
    rw [uIcc_of_le (by linarith : t₀ - δ ≤ t₀), uIcc_of_le hat₀]
    exact Icc_subset_Icc_left (by linarith))
  have hmid : (∫ t in (a + δ)..(t₀ - δ), (G t - F t)) = 0 :=
    (intervalIntegral_congr_Ioo (by linarith) fun t ht ↦ sub_eq_zero.2 (hG_mid ht)).trans
      intervalIntegral.integral_zero
  have hs1 := intervalIntegral.integral_add_adjacent_intervals hd1 hd2
  have hs2 := intervalIntegral.integral_add_adjacent_intervals (hd1.trans hd2) hd3
  have hstrip : ∀ {x y : ℝ}, x ≤ y → (∀ t ∈ Ioo x y, |G t| ≤ C ∧ |F t| ≤ C) →
      |∫ t in x..y, (G t - F t)| ≤ 2 * C * (y - x) := fun {x y} hxy hbd ↦ by
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const_ae (a := x) (b := y)
      (C := 2 * C) (f := fun t ↦ G t - F t) ?_
    · simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hxy)] using hle
    · filter_upwards [(Ioo_ae_eq_Ioc : (Ioo x y : Set ℝ) =ᵐ[volume] Ioc x y).mem_iff] with
          t ht hioc
      rw [uIoc_of_le hxy] at hioc; have := hbd t (ht.2 hioc)
      rw [Real.norm_eq_abs]; exact (abs_sub _ _).trans (by linarith)
  have hl := hstrip (by linarith) fun t ht ↦ hG_edge t (Or.inl ht)
  have hr := hstrip (by linarith) fun t ht ↦ hG_edge t (Or.inr ht)
  rw [← hsplitG, ← intervalIntegral.integral_sub hGt₀ hF,
    show (∫ t in a..t₀, (G t - F t)) =
      (∫ t in a..(a + δ), (G t - F t)) + ∫ t in (t₀ - δ)..t₀, (G t - F t) by linarith]
  exact (abs_add_le _ _).trans (by linarith)

private theorem abs_sturmBilinForm_cutoff_sub_le {p q w w₁ u ζ ζ_ref : ℝ → ℝ}
    {a b t₀ δ Mw Mζ Mζ' Mp Mq : ℝ} (hab : a < b) (ht₀ : t₀ ∈ Ioo a b) (hδ : 0 < δ)
    (hδ2 : δ < (t₀ - a) / 2) (hp : ContinuousOn p (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hw : ODE.IsSturmLiouvilleSolOn p q w w₁ (Icc a b))
    (hMp : ∀ t ∈ Icc a b, |p t| ≤ Mp) (hMq : ∀ t ∈ Icc a b, |q t| ≤ Mq) (hMw_nn : 0 ≤ Mw)
    (hu_cd : ContDiff ℝ 1 u) (hu_tail : ∀ t ∈ Ioo t₀ b, u t = 0)
    (hu_mid : EqOn u w (Ioo (a + δ) (t₀ - δ)))
    (hu_edge : ∀ t ∈ Ioo a (a + δ) ∪ Ioo (t₀ - δ) t₀,
      |u t| ≤ Mw * (t₀ - a) ∧ |deriv u t| ≤ 9 * Mw)
    (hw_edge : ∀ t ∈ Ioo a t₀, |w t| ≤ Mw * (t₀ - a) ∧ |w₁ t / p t| ≤ Mw)
    (hζ : ContDiffOn ℝ 1 ζ (Icc a b)) (hζ_ref : ContDiffOn ℝ 1 ζ_ref (Icc a t₀))
    (hζ_mid : EqOn ζ ζ_ref (Ioo (a + δ) (t₀ - δ)))
    (hζ_bnd : ∀ t ∈ Ioo a (a + δ) ∪ Ioo (t₀ - δ) t₀, |ζ t| ≤ Mζ ∧ |deriv ζ t| ≤ Mζ')
    (hζ_ref_bnd : ∀ t ∈ Ioo a (a + δ) ∪ Ioo (t₀ - δ) t₀,
      |ζ_ref t| ≤ Mζ ∧ |deriv ζ_ref t| ≤ Mζ') :
    |sturmBilinForm p q u ζ a b - sturmBilinForm p q w ζ_ref a t₀| ≤
      4 * (Mp * (9 * Mw) * Mζ' + Mq * (Mw * (t₀ - a)) * Mζ) * δ := by
  have hIcc : Icc a t₀ ⊆ Icc a b := Icc_subset_Icc_right ht₀.2.le
  have hMp_nn : 0 ≤ Mp := (abs_nonneg _).trans (hMp a (left_mem_Icc.2 hab.le))
  have hMq_nn : 0 ≤ Mq := (abs_nonneg _).trans (hMq a (left_mem_Icc.2 hab.le))
  have hpair : ∀ t ∈ Ioo a (a + δ) ∪ Ioo (t₀ - δ) t₀,
      |p t * derivWithin u (Icc a b) t * derivWithin ζ (Icc a b) t - q t * u t * ζ t| ≤
          Mp * (9 * Mw) * Mζ' + Mq * (Mw * (t₀ - a)) * Mζ ∧
        |p t * derivWithin w (Icc a t₀) t * derivWithin ζ_ref (Icc a t₀) t -
            q t * w t * ζ_ref t| ≤
          Mp * (9 * Mw) * Mζ' + Mq * (Mw * (t₀ - a)) * Mζ := fun t ht ↦ by
    have ht_ioo := mem_Ioo_of_mem_edge hδ hδ2 ht
    have ht_ab : t ∈ Ioo a b := ⟨ht_ioo.1, ht_ioo.2.trans ht₀.2⟩
    have ht_icc := Ioo_subset_Icc_self ht_ab
    obtain ⟨hu1, hu2⟩ := hu_edge t ht; obtain ⟨hw1, hw2⟩ := hw_edge t ht_ioo
    obtain ⟨hζ1, hζ2⟩ := hζ_bnd t ht; obtain ⟨hζr1, hζr2⟩ := hζ_ref_bnd t ht
    have hdw_le : |deriv w t| ≤ 9 * Mw :=
      ((hasDerivAt_of_Icc ht_ab (hw.hasDerivWithinAt_left ht_icc)).deriv) ▸ hw2.trans (by linarith)
    have hp_le := hMp t ht_icc; have hq_le := hMq t ht_icc
    have h9Mw : 0 ≤ 9 * Mw := by linarith
    have hMwa : 0 ≤ Mw * (t₀ - a) := mul_nonneg hMw_nn (sub_nonneg.2 ht₀.1.le)
    have hMζ_nn : 0 ≤ Mζ := (abs_nonneg _).trans hζ1
    have hMζ'_nn : 0 ≤ Mζ' := (abs_nonneg _).trans hζ2
    simp only [derivWithin_Icc_of_mem_Ioo ht_ab, derivWithin_Icc_of_mem_Ioo ht_ioo]
    refine ⟨(abs_sub _ _).trans ?_, (abs_sub _ _).trans ?_⟩ <;> · simp only [abs_mul]; gcongr
  rw [sturmBilinForm_def, sturmBilinForm_def]
  refine abs_integral_sub_Icc_le hδ hδ2 ht₀.2.le
    (intervalIntegrable_sturmBilinForm hab hp hq hu_cd.contDiffOn hζ)
    (intervalIntegrable_sturmBilinForm ht₀.1 (hp.mono hIcc) (hq.mono hIcc)
      (contDiffOn_one_of_isSturmLiouvilleSolOn ht₀.1 (hp.mono hIcc) (hw.mono hIcc)) hζ_ref)
    (fun t ht ↦ by
      have ht_ab : t ∈ Ioo a b := ⟨ht₀.1.trans ht.1, ht.2⟩
      have hev : u =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
        Filter.Eventually.mono (isOpen_Ioo.mem_nhds ht) fun s hs ↦ hu_tail s hs
      rw [derivWithin_Icc_of_mem_Ioo ht_ab, hev.deriv_eq, deriv_const, hu_tail t ht]; simp)
    (fun t ht ↦ by
      have ht_ioo : t ∈ Ioo a t₀ := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have ht_ab : t ∈ Ioo a b := ⟨ht_ioo.1, ht_ioo.2.trans ht₀.2⟩
      simp only [derivWithin_Icc_of_mem_Ioo ht_ab, derivWithin_Icc_of_mem_Ioo ht_ioo,
        (hu_mid.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht)).deriv_eq,
        (hζ_mid.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht)).deriv_eq, hu_mid ht, hζ_mid ht])
    hpair

private theorem jacobiTruncSol_bounds {p q w w₁ : ℝ → ℝ} {a b t₀ δ Mw : ℝ} (hab : a < b)
    (ht₀ : t₀ ∈ Ioo a b) (hδ : 0 < δ) (hδ2 : δ < (t₀ - a) / 2)
    (hp : ContinuousOn p (Icc a b)) (hw : ODE.IsSturmLiouvilleSolOn p q w w₁ (Icc a b))
    (hwa : w a = 0) (hwt₀ : w t₀ = 0) (hMw_nn : 0 ≤ Mw)
    (htw : ∀ t ∈ Icc a b, |w₁ t / p t| ≤ Mw) :
    let χ := jacobiBump (a + δ / 2) (t₀ - δ / 2) (δ / 2)
    let u : ℝ → ℝ := fun t ↦ if t ∈ Ioo a t₀ then χ t * w t else 0
    ContDiff ℝ 1 u ∧ (∀ t ∈ Ioo t₀ b, u t = 0) ∧ EqOn u w (Ioo (a + δ) (t₀ - δ)) ∧
      (∀ t ∈ Ioo a (a + δ) ∪ Ioo (t₀ - δ) t₀, |u t| ≤ Mw * (t₀ - a) ∧ |deriv u t| ≤ 9 * Mw) ∧
      (∀ t ∈ Ioo a t₀, |w t| ≤ Mw * (t₀ - a) ∧ |w₁ t / p t| ≤ Mw) ∧
      (∀ t ∈ Ioo a (a + δ) ∪ Ioo (t₀ - δ) t₀, |w t| ≤ Mw * (t₀ - a) ∧ |deriv w t| ≤ 9 * Mw) := by
  intro χ u
  obtain ⟨hu_cd, hdu_ioo⟩ := contDiff_jacobiTruncSol hab ht₀ hδ hp hw
  have hw_lip : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, |w t - w s| ≤ Mw * |t - s| := fun s hs t ht ↦ by
    simpa only [Real.norm_eq_abs] using (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x hx ↦ hw.hasDerivWithinAt_left hx) (fun x hx ↦ htw x hx) hs ht
  have hw_edge : ∀ t ∈ Ioo a t₀, |w t| ≤ Mw * (t₀ - a) ∧ |w₁ t / p t| ≤ Mw := fun t ht ↦ by
    have ht_icc := Ioo_subset_Icc_self ⟨ht.1, ht.2.trans ht₀.2⟩
    have hwa' := hw_lip a (left_mem_Icc.2 hab.le) t ht_icc
    rw [hwa, sub_zero, abs_of_nonneg (sub_nonneg.2 ht.1.le)] at hwa'
    exact ⟨hwa'.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2.le a) hMw_nn), htw t ht_icc⟩
  have hu_edge : ∀ t ∈ Ioo a (a + δ) ∪ Ioo (t₀ - δ) t₀,
      |u t| ≤ Mw * (t₀ - a) ∧ |deriv u t| ≤ 9 * Mw := fun t ht ↦ by
    have ht_ioo := mem_Ioo_of_mem_edge hδ hδ2 ht
    have ht_icc := Ioo_subset_Icc_self ⟨ht_ioo.1, ht_ioo.2.trans ht₀.2⟩
    have hdist : |w t| ≤ Mw * δ := ht.elim
      (fun h ↦ by
        have hwa' := hw_lip a (left_mem_Icc.2 hab.le) t ht_icc
        rw [hwa, sub_zero, abs_of_nonneg (sub_nonneg.2 h.1.le)] at hwa'
        exact hwa'.trans (mul_le_mul_of_nonneg_left (by linarith [h.2]) hMw_nn))
      fun h ↦ by
        have hwt₀' := hw_lip t₀ (Ioo_subset_Icc_self ht₀) t ht_icc
        rw [hwt₀, sub_zero, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h.2.le)] at hwt₀'
        exact hwt₀'.trans (mul_le_mul_of_nonneg_left (by linarith [h.1]) hMw_nn)
    have hχb := jacobiBump_bnd (c₁ := a + δ / 2) (c₂ := t₀ - δ / 2) (half_pos hδ) t
    refine ⟨?_, ?_⟩
    · simp only [u, ite_eq_left ht_ioo, abs_mul]
      exact (mul_le_mul hχb.1 hdist (abs_nonneg _) zero_le_one).trans
        (by rw [one_mul]; exact mul_le_mul_of_nonneg_left (by linarith) hMw_nn)
    · rw [(hdu_ioo t ht_ioo).deriv]
      have htri : |deriv χ t * w t + χ t * (w₁ t / p t)| ≤
          |deriv χ t| * |w t| + |χ t| * |w₁ t / p t| :=
        (abs_add_le _ _).trans (add_le_add (by simp only [abs_mul, le_rfl])
          (by simp only [abs_mul, le_rfl]))
      have hbnd : |deriv χ t| * |w t| + |χ t| * |w₁ t / p t| ≤
          (4 / (δ / 2)) * (Mw * δ) + 1 * Mw :=
        add_le_add (mul_le_mul hχb.2 hdist (abs_nonneg _) (by positivity))
          (mul_le_mul hχb.1 (htw t ht_icc) (abs_nonneg _) zero_le_one)
      exact htri.trans (hbnd.trans_eq (by field_simp [hδ.ne']; ring))
  refine ⟨hu_cd, fun t ht ↦ by simp only [u, ite_eq_right fun h : t ∈ Ioo a t₀ ↦ ht.1.not_gt h.2],
    fun t ht ↦ ?_, hu_edge, hw_edge, fun t ht ↦ ?_⟩
  · have ht_ioo : t ∈ Ioo a t₀ := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hχ1 : χ t = 1 := jacobiBump_eq_one (half_pos hδ) (by linarith [ht.1]) (by linarith [ht.2])
    simp only [u, ite_eq_left ht_ioo, hχ1, one_mul]
  · have ht_ioo := mem_Ioo_of_mem_edge hδ hδ2 ht
    have ht_icc := Ioo_subset_Icc_self ⟨ht_ioo.1, ht_ioo.2.trans ht₀.2⟩
    have hdw := (hasDerivAt_of_Icc ⟨ht_ioo.1, ht_ioo.2.trans ht₀.2⟩
      (hw.hasDerivWithinAt_left ht_icc)).deriv
    exact ⟨(hw_edge t ht_ioo).1, hdw ▸ (hw_edge t ht_ioo).2.trans (by linarith)⟩

/-- **Jacobi–Picone instability past the first conjugate point.** -/
theorem exists_sturmQuadForm_neg_of_exists_zero_Ioo {p q w w₁ : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hp : ContinuousOn p (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hw : ODE.IsSturmLiouvilleSolOn p q w w₁ (Icc a b)) (hwa : w a = 0) (hw₁a : w₁ a ≠ 0)
    (hz : ∃ t ∈ Ioo a b, w t = 0) :
    ∃ η : ℝ → ℝ, ContDiff ℝ 1 η ∧ η a = 0 ∧ η b = 0 ∧ (∀ t ∉ Ioo a b, η t = 0) ∧
      sturmQuadForm p q η a b < 0 := by
  obtain ⟨t₀, ht₀, hwt₀⟩ := hz
  have hw₁t₀ := ODE.quasiDeriv_ne_zero_of_eq_zero hp hq hw
    (ne_zero_on_Icc_of_quasiDeriv_ne_zero hab hw hw₁a) (Ioo_subset_Icc_self ht₀) hwt₀
  set r : ℝ := min (t₀ - a) (b - t₀) / 2
  have hr : 0 < r := div_pos (lt_min (sub_pos.2 ht₀.1) (sub_pos.2 ht₀.2)) two_pos
  have hr_l : r ≤ (t₀ - a) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two
  have hr_r : r ≤ (b - t₀) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two
  let φ : ℝ → ℝ := jacobiBump (t₀ - r) (t₀ + r) r
  have hφ : ContDiff ℝ 1 φ := contDiff_jacobiBump _ _ _
  have hφt₀ : φ t₀ = 1 := jacobiBump_eq_one hr (by linarith) (by linarith)
  have hφ_out : ∀ t ∉ Ioo a b, φ t = 0 := fun t ht ↦ jacobiBump_eq_zero hr fun h ↦
    ht ⟨(by linarith [ht₀.1, hr_l] : a < t₀ - r).trans h.1,
      h.2.trans (by linarith [ht₀.2, hr_r])⟩
  set c₀ : ℝ := w₁ t₀; set Cφ : ℝ := sturmQuadForm p q φ a b; set α : ℝ := -c₀ / (1 + |Cφ|)
  have hD : 0 < 1 + |Cφ| := by positivity
  have hL : 0 < -(2 * α * c₀ + α ^ 2 * Cφ) := by
    have h1 : α ^ 2 * Cφ ≤ α ^ 2 * |Cφ| := mul_le_mul_of_nonneg_left (le_abs_self Cφ) (sq_nonneg α)
    have h2 : 2 * α * c₀ + α ^ 2 * |Cφ| = -(c₀ ^ 2 * (2 + |Cφ|) / (1 + |Cφ|) ^ 2) := by
      simp only [α]; field_simp [hD.ne']; ring
    have h3 : -(c₀ ^ 2 * (2 + |Cφ|) / (1 + |Cφ|) ^ 2) ≤ -(c₀ ^ 2 / (1 + |Cφ|)) := by
      rw [neg_le_neg_iff, div_le_div_iff₀ hD (sq_pos_of_pos hD)]; nlinarith [abs_nonneg Cφ]
    linarith [div_pos (sq_pos_of_ne_zero hw₁t₀) hD]
  obtain ⟨Mw, hMw_nn, htw⟩ := exists_abs_bound_Icc hab.le
    (hw.continuousOn_right.div hp fun _ ht ↦ hw.ne_zero_weight ht)
  obtain ⟨Mp, hMp_nn, htp⟩ := exists_abs_bound_Icc hab.le hp
  obtain ⟨Mq, hMq_nn, htq⟩ := exists_abs_bound_Icc hab.le hq
  obtain ⟨Mφ, hMφ_nn, htφ⟩ := exists_abs_bound_Icc hab.le hφ.continuous.continuousOn
  obtain ⟨Mφ', hMφ'_nn, htφ'⟩ :=
    exists_abs_bound_Icc hab.le (hφ.continuous_deriv le_rfl).continuousOn
  have ht₀a_nn : 0 ≤ t₀ - a := sub_nonneg.2 ht₀.1.le
  let Cu : ℝ := Mp * (9 * Mw) ^ 2 + Mq * (Mw * (t₀ - a)) ^ 2
  let Cb : ℝ := Mp * (9 * Mw) * Mφ' + Mq * (Mw * (t₀ - a)) * Mφ
  let L : ℝ := -(2 * α * c₀ + α ^ 2 * Cφ)
  let K : ℝ := 4 * Cu + 8 * |α| * Cb + 1
  have hK : 0 < K := by dsimp [K, Cu, Cb]; positivity
  set δ : ℝ := min ((t₀ - a) / 4) (L / (2 * K))
  have hδ : 0 < δ := lt_min (by linarith [ht₀.1]) (div_pos hL (by positivity))
  have hδ2 : δ < (t₀ - a) / 2 := (min_le_left _ _).trans_lt (by linarith [ht₀.1])
  have hKδ : K * δ ≤ L / 2 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hK.le).trans_eq (by field_simp [hK.ne'])
  let u : ℝ → ℝ := fun t ↦
    if t ∈ Ioo a t₀ then jacobiBump (a + δ / 2) (t₀ - δ / 2) (δ / 2) t * w t else 0
  obtain ⟨hu_cd, hu_tail, hu_mid, hu_edge, hw_edge, hw_edge_9⟩ :=
    jacobiTruncSol_bounds hab ht₀ hδ hδ2 hp hw hwa hwt₀ hMw_nn htw
  have hIcc : Icc a t₀ ⊆ Icc a b := Icc_subset_Icc_right ht₀.2.le
  have hQ_bnd : |sturmQuadForm p q u a b| ≤ 4 * Cu * δ := by
    have hst := abs_sturmBilinForm_cutoff_sub_le hab ht₀ hδ hδ2 hp hq hw htp htq hMw_nn hu_cd
      hu_tail hu_mid hu_edge hw_edge hu_cd.contDiffOn
      (contDiffOn_one_of_isSturmLiouvilleSolOn ht₀.1 (hp.mono hIcc) (hw.mono hIcc))
      hu_mid hu_edge hw_edge_9
    rw [sturmBilinForm_self, sturmBilinForm_self, sturmQuadForm_eq_zero_of_isSturmLiouvilleSolOn
      ht₀.1 (hp.mono hIcc) (hq.mono hIcc) (hw.mono hIcc) hwa hwt₀, sub_zero] at hst
    simpa only [Cu, sq, mul_assoc] using hst
  have hB_bnd : |sturmBilinForm p q u φ a b - c₀| ≤ 4 * Cb * δ := by
    have hbf : sturmBilinForm p q w φ a t₀ = c₀ := by
      have hb := sturmBilinForm_eq_sub_of_isSturmLiouvilleSolOn ht₀.1 (hp.mono hIcc) (hq.mono hIcc)
        (hw.mono hIcc) hφ.contDiffOn
      rwa [hφt₀, hφ_out a (fun h ↦ lt_irrefl a h.1), mul_one, mul_zero, sub_zero] at hb
    have hφ_e : ∀ t ∈ Ioo a (a + δ) ∪ Ioo (t₀ - δ) t₀, |φ t| ≤ Mφ ∧ |deriv φ t| ≤ Mφ' :=
      fun t ht ↦ by
        have ht_ioo := mem_Ioo_of_mem_edge hδ hδ2 ht
        exact ⟨htφ t (Ioo_subset_Icc_self ⟨ht_ioo.1, ht_ioo.2.trans ht₀.2⟩),
          htφ' t (Ioo_subset_Icc_self ⟨ht_ioo.1, ht_ioo.2.trans ht₀.2⟩)⟩
    exact hbf ▸ abs_sturmBilinForm_cutoff_sub_le hab ht₀ hδ hδ2 hp hq hw htp htq hMw_nn hu_cd
      hu_tail hu_mid hu_edge hw_edge hφ.contDiffOn hφ.contDiffOn (fun _ _ ↦ rfl) hφ_e hφ_e
  have hQ_sum : sturmQuadForm p q (u + α • φ) a b =
      sturmQuadForm p q u a b + 2 * α * sturmBilinForm p q u φ a b + α ^ 2 * Cφ := by
    have hadd : sturmQuadForm p q (u + α • φ) a b =
        sturmQuadForm p q u a b + 2 * sturmBilinForm p q u (α • φ) a b +
          sturmQuadForm p q (α • φ) a b :=
      sturmQuadForm_add hab.le hp hq (hu_cd.contDiffOn : ContDiffOn ℝ 1 u (Icc a b))
        (hφ.const_smul α).contDiffOn
    rw [hadd, sturmBilinForm_smul_right, sturmQuadForm_smul]; ring
  have hQ_neg : sturmQuadForm p q (u + α • φ) a b < 0 := by
    have h1 := (abs_le.1 hQ_bnd).2
    have h2 : α * (sturmBilinForm p q u φ a b - c₀) ≤ |α| * (4 * Cb * δ) :=
      (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hB_bnd (abs_nonneg _))
    have h3 : sturmQuadForm p q (u + α • φ) a b ≤ -L + K * δ := by
      rw [hQ_sum]; dsimp [L, K]; nlinarith [hδ.le]
    linarith
  refine ⟨u + α • φ, hu_cd.add (hφ.const_smul α),
    by simp [u, hφ_out a (fun h ↦ lt_irrefl a h.1)],
    by simp [u, hφ_out b (fun h ↦ lt_irrefl b h.2), ht₀.2.not_gt], fun t ht ↦ ?_, hQ_neg⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, u,
    ite_eq_right (fun h : t ∈ Ioo a t₀ ↦ ht ⟨h.1, h.2.trans ht₀.2⟩), hφ_out t ht, mul_zero,
    add_zero]

/-- **Jacobi–Picone positive-definiteness equivalence.** -/
theorem forall_sturmQuadForm_pos_iff_ne_zero_Ioc {p q w w₁ : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hp : ContinuousOn p (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hw : ODE.IsSturmLiouvilleSolOn p q w w₁ (Icc a b)) (hwa : w a = 0) (hw₁a : w₁ a ≠ 0) :
    (∀ η : ℝ → ℝ, ContDiffOn ℝ 1 η (Icc a b) → η a = 0 → η b = 0 → (∃ t ∈ Icc a b, η t ≠ 0) →
      0 < sturmQuadForm p q η a b) ↔ ∀ t ∈ Ioc a b, w t ≠ 0 := by
  refine ⟨fun hpos t ht hwt ↦ ?_, fun hw_ioc η hη hηa hηb hη_ne ↦
    sturmQuadForm_pos_of_ne_zero_Ioc hab hp hq hw hw_ioc hη hηa hηb hη_ne⟩
  rcases eq_or_lt_of_le ht.2 with rfl | htb
  · linarith [hpos w (contDiffOn_one_of_isSturmLiouvilleSolOn hab hp hw) hwa hwt
        (ne_zero_on_Icc_of_quasiDeriv_ne_zero hab hw hw₁a),
      sturmQuadForm_eq_zero_of_isSturmLiouvilleSolOn hab hp hq hw hwa hwt]
  · obtain ⟨η, hη, hηa, hηb, _, hη_neg⟩ :=
      exists_sturmQuadForm_neg_of_exists_zero_Ioo hab hp hq hw hwa hw₁a ⟨t, ⟨ht.1, htb⟩, hwt⟩
    have hη_ne : ∃ s ∈ Icc a b, η s ≠ 0 := by
      by_contra hzero; push Not at hzero
      linarith [show sturmQuadForm p q η a b = 0 by
        rw [sturmQuadForm_congr_Icc hab.le (η₂ := 0) hzero, sturmQuadForm_zero] ]
    linarith [hpos η hη.contDiffOn hηa hηb hη_ne]

end JacobiPicone

/-! ### Orthonormal Dirichlet Sine Modes, Wirtinger Inequality, and Sturm Rayleigh Criteria -/

section DirichletSineAndRayleigh

/-- The `n`-th `L²(a, b)`-normalized Dirichlet sine mode
`√(2 / (b - a)) * Real.sin (n * Real.pi * (t - a) / (b - a))` on `[a, b]`. -/
def dirichletSineMode (a b : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  √(2 / (b - a)) * Real.sin (n * Real.pi * (t - a) / (b - a))

/-- Defining formula for `Variational.dirichletSineMode`. -/
theorem dirichletSineMode_def (a b : ℝ) (n : ℕ) (t : ℝ) :
    dirichletSineMode a b n t = √(2 / (b - a)) * Real.sin (n * Real.pi * (t - a) / (b - a)) :=
  by rfl

@[simp, grind =] theorem dirichletSineMode_zero (a b t : ℝ) :
    dirichletSineMode a b 0 t = 0 := by simp [dirichletSineMode_def]

@[simp, grind =] theorem dirichletSineMode_left (a b : ℝ) (n : ℕ) :
    dirichletSineMode a b n a = 0 := by simp [dirichletSineMode_def]

@[simp, grind =] theorem dirichletSineMode_right {a b : ℝ} (hab : a < b) (n : ℕ) :
    dirichletSineMode a b n b = 0 := by
  rw [dirichletSineMode_def, mul_div_assoc, div_self (sub_pos.2 hab).ne', mul_one,
    Real.sin_nat_mul_pi, mul_zero]

/-- Smoothness (`ContDiff ℝ ⊤`) of `Variational.dirichletSineMode a b n`. -/
theorem contDiff_dirichletSineMode (a b : ℝ) (n : ℕ) :
    ContDiff ℝ ⊤ (dirichletSineMode a b n) := by unfold dirichletSineMode; fun_prop

private theorem hasDerivAt_dirichletArg (a b : ℝ) (n : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (n : ℝ) * Real.pi * (s - a) / (b - a)) (n * Real.pi / (b - a)) t := by
  simpa using (((hasDerivAt_id t).sub_const a).const_mul ((n : ℝ) * Real.pi)).div_const (b - a)

/-- First derivative formula for `Variational.dirichletSineMode a b n` (`a < b`). -/
theorem hasDerivAt_dirichletSineMode {a b : ℝ} (hab : a < b) (n : ℕ) (t : ℝ) :
    HasDerivAt (dirichletSineMode a b n)
      (√(2 / (b - a)) * (n * Real.pi / (b - a)) *
        Real.cos (n * Real.pi * (t - a) / (b - a))) t :=
  (((hasDerivAt_dirichletArg a b n t).sin).const_mul (√(2 / (b - a)))).congr_deriv
    (by field_simp [(sub_pos.2 hab).ne'])

/-- Pointwise derivative value of `Variational.dirichletSineMode a b n` (`a < b`). -/
theorem deriv_dirichletSineMode {a b : ℝ} (hab : a < b) (n : ℕ) (t : ℝ) :
    deriv (dirichletSineMode a b n) t =
      √(2 / (b - a)) * (n * Real.pi / (b - a)) * Real.cos (n * Real.pi * (t - a) / (b - a)) :=
  (hasDerivAt_dirichletSineMode hab n t).deriv

/-- Second derivative formula for `Variational.dirichletSineMode a b n` (`a < b`). -/
theorem hasDerivAt_deriv_dirichletSineMode {a b : ℝ} (hab : a < b) (n : ℕ) (t : ℝ) :
    HasDerivAt (deriv (dirichletSineMode a b n))
      (-((n * Real.pi / (b - a)) ^ 2 * dirichletSineMode a b n t)) t := by
  rw [show deriv (dirichletSineMode a b n) = fun s ↦
      √(2 / (b - a)) * (n * Real.pi / (b - a)) * Real.cos (n * Real.pi * (s - a) / (b - a))
    from funext (deriv_dirichletSineMode hab n)]
  refine (((hasDerivAt_dirichletArg a b n t).cos).const_mul
    (√(2 / (b - a)) * (n * Real.pi / (b - a)))).congr_deriv ?_
  rw [dirichletSineMode_def]; ring

/-- Dirichlet eigenmode ODE (`a < b`):
`-(dirichletSineMode a b n)'' = (n * π / (b - a))² * dirichletSineMode a b n`. -/
theorem neg_deriv_deriv_dirichletSineMode {a b : ℝ} (hab : a < b) (n : ℕ) (t : ℝ) :
    -(deriv (deriv (dirichletSineMode a b n)) t) =
      (n * Real.pi / (b - a)) ^ 2 * dirichletSineMode a b n t := by
  rw [(hasDerivAt_deriv_dirichletSineMode hab n t).deriv, neg_neg]

/-- `Variational.dirichletSineMode a b n` solves `ODE.IsSturmLiouvilleSolOn` for `p = 1` and
`q = (n * π / (b - a))²` on every `S : Set ℝ` (`a < b`). -/
theorem isSturmLiouvilleSolOn_dirichletSineMode {a b : ℝ} (hab : a < b) (n : ℕ) (S : Set ℝ) :
    ODE.IsSturmLiouvilleSolOn (fun _ ↦ 1) (fun _ ↦ (n * Real.pi / (b - a)) ^ 2)
      (dirichletSineMode a b n) (deriv (dirichletSineMode a b n)) S :=
  ODE.isSturmLiouvilleSolOn_iff.2 fun t _ ↦ ⟨zero_lt_one,
    by simpa only [div_one, ← deriv_dirichletSineMode hab] using
      (hasDerivAt_dirichletSineMode hab n t).hasDerivWithinAt,
    (hasDerivAt_deriv_dirichletSineMode hab n t).hasDerivWithinAt⟩

/-- **`L²(a, b)` orthonormality of Dirichlet sine modes.** -/
theorem integral_dirichletSineMode_mul {a b : ℝ} (hab : a < b) {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) :
    (∫ t in a..b, dirichletSineMode a b m t * dirichletSineMode a b n t) =
      if m = n then 1 else 0 := by
  have hba := sub_pos.2 hab
  by_cases hmn : m = n
  · subst hmn; simp only [↓reduceIte]
    let w0 : ℝ := m * Real.pi / (b - a)
    have hw0 : w0 ≠ 0 :=
      div_ne_zero (mul_ne_zero (Nat.cast_ne_zero.2 hm.ne') Real.pi_ne_zero) hba.ne'
    let F : ℝ → ℝ := fun t ↦ t / 2 - Real.sin (2 * w0 * (t - a)) / (4 * w0)
    have hF : ∀ t : ℝ, HasDerivAt F (Real.sin (w0 * (t - a)) ^ 2) t := fun t ↦ by
      have harg : HasDerivAt (fun s : ℝ ↦ 2 * w0 * (s - a)) (2 * w0) t := by
        simpa using ((hasDerivAt_id t).sub_const a).const_mul (2 * w0)
      refine (((hasDerivAt_id t).div_const 2).sub ((harg.sin).div_const (4 * w0))).congr_deriv ?_
      have hcos : Real.cos (2 * w0 * (t - a)) = 1 - 2 * Real.sin (w0 * (t - a)) ^ 2 := by
        rw [show 2 * w0 * (t - a) = 2 * (w0 * (t - a)) by ring, Real.cos_two_mul]
        linarith [Real.sin_sq_add_cos_sq (w0 * (t - a))]
      rw [hcos]; field_simp [hw0]; ring
    have hsin_int : (∫ t in a..b, Real.sin (w0 * (t - a)) ^ 2) = (b - a) / 2 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hF t)
        ((by fun_prop : Continuous fun t : ℝ ↦ Real.sin (w0 * (t - a)) ^ 2).intervalIntegrable _ _)]
      have h2m : 2 * w0 * (b - a) = ((2 * m : ℕ) : ℝ) * Real.pi := by
        simp only [w0]; push_cast; field_simp [hba.ne']
      have hsin_b : Real.sin (2 * w0 * (b - a)) = 0 := by
        rw [h2m]; exact Real.sin_nat_mul_pi (2 * m)
      simp only [F, sub_self, mul_zero, Real.sin_zero, zero_div, sub_zero, hsin_b]; ring
    have hprod : (fun t ↦ dirichletSineMode a b m t * dirichletSineMode a b m t) =
        fun t ↦ (2 / (b - a)) * Real.sin (w0 * (t - a)) ^ 2 := funext fun t ↦ by
      rw [dirichletSineMode_def, show (m : ℝ) * Real.pi * (t - a) / (b - a) = w0 * (t - a) by
        simp only [w0]; ring]
      calc √(2 / (b - a)) * Real.sin (w0 * (t - a)) *
            (√(2 / (b - a)) * Real.sin (w0 * (t - a)))
          = (√(2 / (b - a)) * √(2 / (b - a))) * Real.sin (w0 * (t - a)) ^ 2 := by ring
        _ = (2 / (b - a)) * Real.sin (w0 * (t - a)) ^ 2 := by
          rw [Real.mul_self_sqrt (by positivity)]
    rw [hprod, intervalIntegral.integral_const_mul, hsin_int]; field_simp [hba.ne']
  · simp only [ite_eq_right hmn]
    let u := dirichletSineMode a b m; let v := dirichletSineMode a b n
    let lamM : ℝ := (m * Real.pi / (b - a)) ^ 2; let lamN : ℝ := (n * Real.pi / (b - a)) ^ 2
    have hW_deriv : ∀ t : ℝ, HasDerivAt (fun s ↦ deriv u s * v s - u s * deriv v s)
        ((lamN - lamM) * (u t * v t)) t := fun t ↦
      (((hasDerivAt_deriv_dirichletSineMode hab m t).mul
          (hasDerivAt_dirichletSineMode hab n t)).sub
        ((hasDerivAt_dirichletSineMode hab m t).mul
          (hasDerivAt_deriv_dirichletSineMode hab n t))).congr_deriv
        (by simp only [u, v, lamM, lamN, deriv_dirichletSineMode hab]; ring)
    have hint : (lamN - lamM) * ∫ t in a..b, u t * v t = 0 := by
      have hc : Continuous fun t ↦ (lamN - lamM) * (u t * v t) := continuous_const.mul
        ((contDiff_dirichletSineMode a b m).continuous.mul
          (contDiff_dirichletSineMode a b n).continuous)
      rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ hW_deriv t) (hc.intervalIntegrable _ _)]
      simp [u, v, dirichletSineMode_right hab]
    have hlam_ne : lamN - lamM ≠ 0 := fun h0 ↦ by
      have h1 : lamN = lamM := sub_eq_zero.1 h0
      simp only [lamN, lamM, div_pow, mul_pow, mul_div_assoc] at h1
      have hsq : (n : ℝ) ^ 2 = (m : ℝ) ^ 2 := mul_right_cancel₀
        (div_ne_zero (sq_pos_of_pos Real.pi_pos).ne' (sq_pos_of_pos hba).ne') h1
      exact hmn (Nat.cast_injective (show (n : ℝ) = m by
        nlinarith [show (0 : ℝ) ≤ n by positivity, show (0 : ℝ) ≤ m by positivity]).symm)
    exact (mul_eq_zero.1 hint).resolve_left hlam_ne

/-- `L²(a, b)` orthogonality of derivatives of Dirichlet sine modes. -/
theorem integral_deriv_dirichletSineMode_mul {a b : ℝ} (hab : a < b) {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) :
    (∫ t in a..b, deriv (dirichletSineMode a b m) t * deriv (dirichletSineMode a b n) t) =
      if m = n then (m * Real.pi / (b - a)) ^ 2 else 0 := by
  have hbm := sturmBilinForm_eq_sub_of_isSturmLiouvilleSolOn hab continuousOn_const
    continuousOn_const (isSturmLiouvilleSolOn_dirichletSineMode hab m (Icc a b))
    ((contDiff_dirichletSineMode a b n).of_le le_top).contDiffOn
  simp only [dirichletSineMode_left, dirichletSineMode_right hab, mul_zero, sub_zero,
    sturmBilinForm_def, one_mul] at hbm
  have hi1 : IntervalIntegrable
      (fun t ↦ deriv (dirichletSineMode a b m) t * deriv (dirichletSineMode a b n) t)
      volume a b :=
    (((contDiff_dirichletSineMode a b m).continuous_deriv (by simp)).mul
      ((contDiff_dirichletSineMode a b n).continuous_deriv (by simp))).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun t ↦ (m * Real.pi / (b - a)) ^ 2 *
      (dirichletSineMode a b m t * dirichletSineMode a b n t)) volume a b :=
    (continuous_const.mul ((contDiff_dirichletSineMode a b m).continuous.mul
      (contDiff_dirichletSineMode a b n).continuous)).intervalIntegrable _ _
  have hint_congr : (∫ t in a..b, derivWithin (dirichletSineMode a b m) (Icc a b) t *
      derivWithin (dirichletSineMode a b n) (Icc a b) t -
      (m * Real.pi / (b - a)) ^ 2 * dirichletSineMode a b m t * dirichletSineMode a b n t) =
      (∫ t in a..b, deriv (dirichletSineMode a b m) t * deriv (dirichletSineMode a b n) t) -
        (m * Real.pi / (b - a)) ^ 2 *
          ∫ t in a..b, dirichletSineMode a b m t * dirichletSineMode a b n t := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hi1 hi2]
    refine intervalIntegral_congr_Ioo hab.le fun t ht ↦ ?_
    rw [derivWithin_Icc_of_mem_Ioo ht, derivWithin_Icc_of_mem_Ioo ht]; ring
  rw [hint_congr, integral_dirichletSineMode_mul hab hm hn] at hbm
  by_cases h : m = n <;> simp [h] at hbm ⊢ <;> linarith

/-- **Completeness of `Variational.dirichletSineMode` in `L²(a, b)`.** -/
theorem ae_eq_zero_of_forall_integral_mul_dirichletSineMode_eq_zero {a b : ℝ} (hab : a < b)
    {g : ℝ → ℝ} (hg : MemLp g 2 (volume.restrict (Ioc a b)))
    (h : ∀ n : ℕ, 0 < n → ∫ t in a..b, g t * dirichletSineMode a b n t = 0) :
    g =ᵐ[volume.restrict (Ioc a b)] 0 := by
  refine ae_eq_zero_of_forall_integral_mul_sin_eq_zero (hg.integrable one_le_two) fun n hn ↦ ?_
  have h0 := h n hn
  have heq : (fun t ↦ g t * dirichletSineMode a b n t) =
      fun t ↦ √(2 / (b - a)) * (g t * Real.sin (n * Real.pi * (t - a) / (b - a))) :=
    funext fun t ↦ by rw [dirichletSineMode_def]; ring
  rw [heq, intervalIntegral.integral_const_mul] at h0
  exact (mul_eq_zero.1 h0).resolve_left (Real.sqrt_pos.2 (div_pos two_pos (sub_pos.2 hab))).ne'

/-- **Completeness of `Variational.dirichletSineMode` for continuous functions on `[a, b]`.** -/
theorem eq_zero_on_Icc_of_forall_integral_mul_dirichletSineMode_eq_zero {a b : ℝ} (hab : a < b)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc a b))
    (h : ∀ n : ℕ, 0 < n → ∫ t in a..b, g t * dirichletSineMode a b n t = 0) :
    ∀ t ∈ Icc a b, g t = 0 := by
  have hae := ae_eq_zero_of_forall_integral_mul_dirichletSineMode_eq_zero hab
    (hg.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioc Ioc_subset_Icc_self 2) h
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hae
  exact fun t ht ↦ (Measure.eqOn_open_of_ae_eq hae isOpen_Ioo (hg.mono Ioo_subset_Icc_self)
    continuousOn_const).of_subset_closure hg continuousOn_const Ioo_subset_Icc_self
      (closure_Ioo hab.ne).ge ht

private theorem integral_sum_mul_self_of_orthog {a b : ℝ} (N : ℕ) {f : ℕ → ℝ → ℝ}
    {c : ℕ → ℝ} (hf : ∀ k : ℕ, Continuous (f k))
    (horth : ∀ m ∈ Finset.Icc 1 N, ∀ n ∈ Finset.Icc 1 N,
      (∫ t in a..b, f m t * f n t) = if m = n then c m else 0) (β : ℕ → ℝ) :
    (∫ t in a..b, (∑ n ∈ Finset.Icc 1 N, β n * f n t) ^ 2) =
      ∑ n ∈ Finset.Icc 1 N, c n * β n ^ 2 := by
  let s := Finset.Icc 1 N
  have hpt : ∀ t : ℝ, (∑ n ∈ s, β n * f n t) ^ 2 =
      ∑ m ∈ s, ∑ n ∈ s, (β m * β n) * (f m t * f n t) := fun t ↦ by
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ by ring
  have hint_mn : ∀ m n : ℕ, IntervalIntegrable
      (fun t ↦ (β m * β n) * (f m t * f n t)) volume a b := fun m n ↦
    (continuous_const.mul ((hf m).mul (hf n))).intervalIntegrable a b
  have hint : ∀ m ∈ s, IntervalIntegrable
      (fun t ↦ ∑ n ∈ s, (β m * β n) * (f m t * f n t)) volume a b := fun m _ ↦ by
    have hfun : (fun t ↦ ∑ n ∈ s, (β m * β n) * (f m t * f n t)) =
        ∑ n ∈ s, fun t ↦ (β m * β n) * (f m t * f n t) := by ext t; simp [Finset.sum_apply]
    rw [hfun]; exact IntervalIntegrable.sum s fun n _ ↦ hint_mn m n
  change (∫ t in a..b, (∑ n ∈ s, β n * f n t) ^ 2) = ∑ n ∈ s, c n * β n ^ 2
  simp_rw [hpt]
  rw [intervalIntegral.integral_finsetSum hint]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [intervalIntegral.integral_finsetSum fun n _ ↦ hint_mn m n]
  calc ∑ n ∈ s, ∫ t in a..b, (β m * β n) * (f m t * f n t)
      = ∑ n ∈ s, (β m * β n) * (if m = n then c m else 0) :=
        Finset.sum_congr rfl fun n hn ↦ by rw [intervalIntegral.integral_const_mul, horth m hm n hn]
    _ = c m * β m ^ 2 := by
        rw [Finset.sum_eq_single m (fun n _ hnm ↦ by simp [hnm.symm]) fun hm' ↦ (hm' hm).elim]
        simp only [↓reduceIte]; ring

/-- `L²(a, b)` norm squared of a finite linear combination of Dirichlet sine modes. -/
theorem integral_sum_dirichletSineMode_sq {a b : ℝ} (hab : a < b) (N : ℕ) (β : ℕ → ℝ) :
    (∫ t in a..b, (∑ n ∈ Finset.Icc 1 N, β n • dirichletSineMode a b n) t ^ 2) =
      ∑ n ∈ Finset.Icc 1 N, β n ^ 2 := by
  have hcongr : (∫ t in a..b, (∑ n ∈ Finset.Icc 1 N, β n • dirichletSineMode a b n) t ^ 2) =
      ∫ t in a..b, (∑ n ∈ Finset.Icc 1 N, β n * dirichletSineMode a b n t) ^ 2 :=
    intervalIntegral.integral_congr fun _ _ ↦ by simp [Finset.sum_apply, smul_eq_mul]
  rw [hcongr, integral_sum_mul_self_of_orthog N
    (fun k ↦ (contDiff_dirichletSineMode a b k).continuous)
    (fun m hm n hn ↦ integral_dirichletSineMode_mul hab (Finset.mem_Icc.1 hm).1
      (Finset.mem_Icc.1 hn).1) β]
  exact Finset.sum_congr rfl fun n _ ↦ one_mul _

/-- **Spectral diagonalization of constant-coefficient `sturmQuadForm` on Dirichlet sine sums.** -/
theorem sturmQuadForm_sum_dirichletSineMode {a b p₀ q₀ : ℝ} (hab : a < b) (N : ℕ) (β : ℕ → ℝ) :
    sturmQuadForm (fun _ ↦ p₀) (fun _ ↦ q₀)
      (∑ n ∈ Finset.Icc 1 N, β n • dirichletSineMode a b n) a b =
      ∑ n ∈ Finset.Icc 1 N, (p₀ * (n * Real.pi / (b - a)) ^ 2 - q₀) * β n ^ 2 := by
  let s := Finset.Icc 1 N
  let u : ℝ → ℝ := ∑ n ∈ s, β n • dirichletSineMode a b n
  have hfun : u = fun x ↦ ∑ n ∈ s, β n * dirichletSineMode a b n x := by
    ext x; simp [u, Finset.sum_apply, smul_eq_mul]
  have hu_deriv : ∀ t : ℝ, HasDerivAt u (∑ n ∈ s, β n * deriv (dirichletSineMode a b n) t) t :=
    fun t ↦ hfun ▸ HasDerivAt.fun_sum fun n _ ↦ ((hasDerivAt_dirichletSineMode hab n t).congr_deriv
      (deriv_dirichletSineMode hab n t).symm).const_mul (β n)
  have huc : ContDiff ℝ 1 u := hfun ▸ ContDiff.sum fun n _ ↦
    contDiff_const.mul ((contDiff_dirichletSineMode a b n).of_le le_top)
  have hint_d : IntervalIntegrable (fun t ↦ p₀ * derivWithin u (Icc a b) t ^ 2) volume a b :=
    (continuousOn_const.mul ((huc.contDiffOn.continuousOn_derivWithin (uniqueDiffOn_Icc hab)
      le_rfl).pow 2)).intervalIntegrable_of_Icc hab.le
  have hint_u : IntervalIntegrable (fun t ↦ q₀ * u t ^ 2) volume a b :=
    (continuous_const.mul (huc.continuous.pow 2)).intervalIntegrable _ _
  rw [sturmQuadForm_def, intervalIntegral.integral_sub hint_d hint_u,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_sum_dirichletSineMode_sq hab N β]
  have hkin : (∫ t in a..b, derivWithin u (Icc a b) t ^ 2) =
      ∑ n ∈ s, (n * Real.pi / (b - a)) ^ 2 * β n ^ 2 := by
    rw [intervalIntegral_congr_Ioo (g := fun t ↦
        (∑ n ∈ s, β n * deriv (dirichletSineMode a b n) t) ^ 2) hab.le fun t ht ↦ by
      rw [(hu_deriv t).hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc hab t (Ioo_subset_Icc_self ht))] ]
    exact integral_sum_mul_self_of_orthog N
      (fun m ↦ (contDiff_dirichletSineMode a b m).continuous_deriv (by simp))
      (fun m hm n hn ↦ integral_deriv_dirichletSineMode_mul hab (Finset.mem_Icc.1 hm).1
        (Finset.mem_Icc.1 hn).1) β
  rw [hkin, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun n _ ↦ by ring

/-- **Sharp 1D Wirtinger / Poincaré inequality on `[a, b]`.** -/
theorem wirtinger_inequality_Icc {a b : ℝ} {η : ℝ → ℝ} (hab : a < b)
    (hη : ContDiffOn ℝ 1 η (Icc a b)) (hηa : η a = 0) (hηb : η b = 0) :
    ((Real.pi / (b - a)) ^ 2 * ∫ t in a..b, η t ^ 2 ≤
      ∫ t in a..b, derivWithin η (Icc a b) t ^ 2) ∧
    ((Real.pi / (b - a)) ^ 2 * ∫ t in a..b, η t ^ 2 <
      ∫ t in a..b, derivWithin η (Icc a b) t ^ 2 ↔
      ¬ ∃ c : ℝ, ∀ t ∈ Icc a b, η t = c * Real.sin (Real.pi * (t - a) / (b - a))) := by
  set lam : ℝ := Real.pi / (b - a)
  have hlam : 0 < lam := div_pos Real.pi_pos (sub_pos.2 hab)
  let w : ℝ → ℝ := fun t ↦ Real.sin (lam * (t - a))
  let w₁ : ℝ → ℝ := fun t ↦ lam * Real.cos (lam * (t - a))
  have hw_sol : ODE.IsSturmLiouvilleSolOn (fun _ ↦ 1) (fun _ ↦ lam ^ 2) w w₁ (Icc a b) :=
    ODE.isSturmLiouvilleSolOn_iff.2 fun t _ ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ lam * (s - a)) lam t := by
        simpa using ((hasDerivAt_id t).sub_const a).const_mul lam
      exact ⟨zero_lt_one,
        by simpa only [div_one] using hlin.sin.hasDerivWithinAt.congr_deriv (by ring),
        (hlin.cos.const_mul lam).hasDerivWithinAt.congr_deriv (by ring)⟩
  have hwb : w b = 0 := by simp [w, lam, div_mul_cancel₀ _ (sub_ne_zero.2 hab.ne'), Real.sin_pi]
  have hw_ioo : ∀ t ∈ Ioo a b, w t ≠ 0 := fun t ht ↦ (Real.sin_pos_of_pos_of_lt_pi
    (mul_pos hlam (sub_pos.2 ht.1))
    ((mul_lt_mul_of_pos_left (sub_lt_sub_right ht.2 a) hlam).trans_eq
      (div_mul_cancel₀ Real.pi (sub_ne_zero.2 hab.ne')))).ne'
  have hQ_eq : sturmQuadForm (fun _ ↦ 1) (fun _ ↦ lam ^ 2) η a b =
      (∫ t in a..b, derivWithin η (Icc a b) t ^ 2) - lam ^ 2 * ∫ t in a..b, η t ^ 2 := by
    have hi1 : IntervalIntegrable (fun t ↦ derivWithin η (Icc a b) t ^ 2) volume a b :=
      ((hη.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl).pow
        2).intervalIntegrable_of_Icc hab.le
    have hi2 : IntervalIntegrable (fun t ↦ lam ^ 2 * η t ^ 2) volume a b :=
      (continuousOn_const.mul (hη.continuousOn.pow 2)).intervalIntegrable_of_Icc hab.le
    rw [sturmQuadForm_def, show (fun t ↦ 1 * derivWithin η (Icc a b) t ^ 2 - lam ^ 2 * η t ^ 2) =
      fun t ↦ derivWithin η (Icc a b) t ^ 2 - lam ^ 2 * η t ^ 2 by ext t; ring,
      intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul]
  have hnn := sturmQuadForm_nonneg_of_ne_zero_Ioo hab continuousOn_const continuousOn_const
    hw_sol hw_ioo hη hηa hηb
  have heq_iff := sturmQuadForm_eq_zero_iff_of_first_conjugate hab continuousOn_const
    continuousOn_const hw_sol (by simp [w]) hwb hw_ioo hη hηa hηb
  simp_rw [show ∀ t : ℝ, w t = Real.sin (Real.pi * (t - a) / (b - a)) from
    fun t ↦ by simp only [w, lam]; ring_nf] at heq_iff
  refine ⟨by linarith, ?_⟩
  rw [← sub_pos, ← hQ_eq, lt_iff_le_and_ne, and_iff_right hnn, ne_comm, not_iff_not, heq_iff]

/-- The **Sturm–Liouville Rayleigh quotient**
`sturmQuadForm p q η a b / ∫ t in a..b, η t ^ 2` on `[a, b]`. -/
def sturmRayleighQuotient (p q η : ℝ → ℝ) (a b : ℝ) : ℝ :=
  sturmQuadForm p q η a b / ∫ t in a..b, η t ^ 2

/-- Defining formula for `Variational.sturmRayleighQuotient`. -/
theorem sturmRayleighQuotient_def (p q η : ℝ → ℝ) (a b : ℝ) :
    sturmRayleighQuotient p q η a b = sturmQuadForm p q η a b / ∫ t in a..b, η t ^ 2 := by rfl

@[simp, grind =] theorem sturmRayleighQuotient_same (p q η : ℝ → ℝ) (a : ℝ) :
    sturmRayleighQuotient p q η a a = 0 := by simp [sturmRayleighQuotient_def]

@[simp, grind =] theorem sturmRayleighQuotient_zero (p q : ℝ → ℝ) (a b : ℝ) :
    sturmRayleighQuotient p q 0 a b = 0 := by simp [sturmRayleighQuotient_def]

/-- Scale invariance of `Variational.sturmRayleighQuotient` under nonzero scalar multiplication. -/
theorem sturmRayleighQuotient_smul (p q : ℝ → ℝ) {c : ℝ} (hc : c ≠ 0) (η : ℝ → ℝ) (a b : ℝ) :
    sturmRayleighQuotient p q (c • η) a b = sturmRayleighQuotient p q η a b := by
  have hden : (∫ t in a..b, (c • η) t ^ 2) = c ^ 2 * ∫ t in a..b, η t ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [sturmRayleighQuotient_def, sturmRayleighQuotient_def, sturmQuadForm_smul, hden,
    mul_div_mul_left _ _ (pow_ne_zero 2 hc)]

private theorem intervalIntegral_sq_pos {η : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hη : ContinuousOn η (Icc a b)) (hη_ne : ∃ t ∈ Icc a b, η t ≠ 0) :
    0 < ∫ t in a..b, η t ^ 2 :=
  let ⟨t, ht, hηt⟩ := hη_ne
  intervalIntegral.integral_pos hab (hη.pow 2) (fun _ _ ↦ sq_nonneg _)
    ⟨t, ht, sq_pos_of_ne_zero hηt⟩

/-- **Variational Rayleigh lower bound under coefficient bounds.** -/
theorem sturmRayleighQuotient_ge_of_bound {p q η : ℝ → ℝ} {a b m₀ Mq : ℝ} (hab : a < b)
    (hp : ContinuousOn p (Icc a b)) (hq : ContinuousOn q (Icc a b)) (hm₀ : 0 < m₀)
    (hp_ge : ∀ t ∈ Icc a b, m₀ ≤ p t) (hq_le : ∀ t ∈ Icc a b, q t ≤ Mq)
    (hη : ContDiffOn ℝ 1 η (Icc a b)) (hηa : η a = 0) (hηb : η b = 0)
    (hη_ne : ∃ t ∈ Icc a b, η t ≠ 0) :
    m₀ * (Real.pi / (b - a)) ^ 2 - Mq ≤ sturmRayleighQuotient p q η a b := by
  have hden := intervalIntegral_sq_pos hab hη.continuousOn hη_ne
  have hi_d : IntervalIntegrable (fun t ↦ m₀ * derivWithin η (Icc a b) t ^ 2) volume a b :=
    (continuousOn_const.mul ((hη.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl).pow
      2)).intervalIntegrable_of_Icc hab.le
  have hi_u : IntervalIntegrable (fun t ↦ Mq * η t ^ 2) volume a b :=
    (continuousOn_const.mul (hη.continuousOn.pow 2)).intervalIntegrable_of_Icc hab.le
  have hmono := intervalIntegral.integral_mono_on hab.le (hi_d.sub hi_u)
    (intervalIntegrable_sturmQuadForm hab hp hq hη) fun t ht ↦ by
      have h1 := mul_le_mul_of_nonneg_right (hp_ge t ht) (sq_nonneg (derivWithin η (Icc a b) t))
      have h2 := mul_le_mul_of_nonneg_right (hq_le t ht) (sq_nonneg (η t)); linarith
  rw [intervalIntegral.integral_sub hi_d hi_u, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, ← sturmQuadForm_def] at hmono
  rw [sturmRayleighQuotient_def, le_div_iff₀ hden]
  nlinarith [(wirtinger_inequality_Icc hab hη hηa hηb).1, hmono]

/-- **Variational positivity under Wirtinger potential bound.** -/
theorem sturmQuadForm_pos_of_bound {p q η : ℝ → ℝ} {a b m₀ Mq : ℝ} (hab : a < b)
    (hp : ContinuousOn p (Icc a b)) (hq : ContinuousOn q (Icc a b)) (hm₀ : 0 < m₀)
    (hp_ge : ∀ t ∈ Icc a b, m₀ ≤ p t) (hq_le : ∀ t ∈ Icc a b, q t ≤ Mq)
    (hMq : Mq < m₀ * (Real.pi / (b - a)) ^ 2)
    (hη : ContDiffOn ℝ 1 η (Icc a b)) (hηa : η a = 0) (hηb : η b = 0)
    (hη_ne : ∃ t ∈ Icc a b, η t ≠ 0) : 0 < sturmQuadForm p q η a b := by
  have hden := intervalIntegral_sq_pos hab hη.continuousOn hη_ne
  have hray := sturmRayleighQuotient_ge_of_bound hab hp hq hm₀ hp_ge hq_le hη hηa hηb hη_ne
  rw [sturmRayleighQuotient_def, le_div_iff₀ hden] at hray
  exact lt_of_lt_of_le (mul_pos (sub_pos.2 hMq) hden) hray

/-- **Disconjugacy criterion from Wirtinger potential bound.** -/
theorem ne_zero_Ioc_of_bound {p q w w₁ : ℝ → ℝ} {a b m₀ Mq : ℝ} (hab : a < b)
    (hp : ContinuousOn p (Icc a b)) (hq : ContinuousOn q (Icc a b)) (hm₀ : 0 < m₀)
    (hp_ge : ∀ t ∈ Icc a b, m₀ ≤ p t) (hq_le : ∀ t ∈ Icc a b, q t ≤ Mq)
    (hMq : Mq < m₀ * (Real.pi / (b - a)) ^ 2)
    (hw : ODE.IsSturmLiouvilleSolOn p q w w₁ (Icc a b)) (hwa : w a = 0) (hw₁a : w₁ a ≠ 0) :
    ∀ t ∈ Ioc a b, w t ≠ 0 :=
  (forall_sturmQuadForm_pos_iff_ne_zero_Ioc hab hp hq hw hwa hw₁a).1 fun _ hη hηa hηb hη_ne ↦
    sturmQuadForm_pos_of_bound hab hp hq hm₀ hp_ge hq_le hMq hη hηa hηb hη_ne

/-- **Variational oscillation criterion (`≤ 0`).** -/
theorem exists_mem_Ioc_eq_zero_of_sturmQuadForm_nonpos {p q w w₁ η : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hp : ContinuousOn p (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hw : ODE.IsSturmLiouvilleSolOn p q w w₁ (Icc a b))
    (hη : ContDiffOn ℝ 1 η (Icc a b)) (hηa : η a = 0) (hηb : η b = 0)
    (hη_ne : ∃ t ∈ Icc a b, η t ≠ 0) (hle : sturmQuadForm p q η a b ≤ 0) :
    ∃ t ∈ Ioc a b, w t = 0 := by
  by_contra hne; push Not at hne
  linarith [sturmQuadForm_pos_of_ne_zero_Ioc hab hp hq hw hne hη hηa hηb hη_ne]

/-- **Variational oscillation criterion (`< 0`).** -/
theorem exists_mem_Ioo_eq_zero_of_sturmQuadForm_neg {p q w w₁ η : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hp : ContinuousOn p (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hw : ODE.IsSturmLiouvilleSolOn p q w w₁ (Icc a b))
    (hη : ContDiffOn ℝ 1 η (Icc a b)) (hηa : η a = 0) (hηb : η b = 0)
    (hlt : sturmQuadForm p q η a b < 0) : ∃ t ∈ Ioo a b, w t = 0 := by
  by_contra hne; push Not at hne
  linarith [sturmQuadForm_nonneg_of_ne_zero_Ioo hab hp hq hw hne hη hηa hηb]

private theorem sturmQuadForm_add_const_potential {p q η : ℝ → ℝ} {a b lam : ℝ} (hab : a < b)
    (hp : ContinuousOn p (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hη : ContDiffOn ℝ 1 η (Icc a b)) : sturmQuadForm p (fun t ↦ q t + lam) η a b =
    sturmQuadForm p q η a b - lam * ∫ t in a..b, η t ^ 2 := by
  have hi_l : IntervalIntegrable (fun t ↦ lam * η t ^ 2) volume a b :=
    (continuousOn_const.mul (hη.continuousOn.pow 2)).intervalIntegrable_of_Icc hab.le
  rw [sturmQuadForm_def, sturmQuadForm_def, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (intervalIntegrable_sturmQuadForm hab hp hq hη) hi_l]
  exact intervalIntegral.integral_congr fun _ _ ↦ by ring

/-- **Rayleigh–Ritz ground-state lower bound.** -/
theorem rayleigh_le_sturmRayleighQuotient {p q φ φ₁ η : ℝ → ℝ} {a b lam : ℝ} (hab : a < b)
    (hp : ContinuousOn p (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hφ : ODE.IsSturmLiouvilleSolOn p (fun t ↦ q t + lam) φ φ₁ (Icc a b))
    (hφ_pos : ∀ t ∈ Ioo a b, 0 < φ t) (hη : ContDiffOn ℝ 1 η (Icc a b))
    (hηa : η a = 0) (hηb : η b = 0) (hη_ne : ∃ t ∈ Icc a b, η t ≠ 0) :
    lam ≤ sturmRayleighQuotient p q η a b := by
  have hden := intervalIntegral_sq_pos hab hη.continuousOn hη_ne
  have hqlam : ContinuousOn (fun t ↦ q t + lam) (Icc a b) := hq.add continuousOn_const
  have hnn := sturmQuadForm_nonneg_of_ne_zero_Ioo hab hp hqlam hφ
    (fun t ht ↦ (hφ_pos t ht).ne') hη hηa hηb
  rw [sturmQuadForm_add_const_potential hab hp hq hη] at hnn
  rw [sturmRayleighQuotient_def, le_div_iff₀ hden]; linarith

/-- Evaluating `Variational.sturmRayleighQuotient` on a positive Dirichlet eigenfunction
recovers `λ`. -/
theorem sturmRayleighQuotient_eigenfunction_eq {p q φ φ₁ : ℝ → ℝ} {a b lam : ℝ} (hab : a < b)
    (hp : ContinuousOn p (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hφ : ODE.IsSturmLiouvilleSolOn p (fun t ↦ q t + lam) φ φ₁ (Icc a b))
    (hφ_pos : ∀ t ∈ Ioo a b, 0 < φ t) (hφa : φ a = 0) (hφb : φ b = 0) :
    sturmRayleighQuotient p q φ a b = lam := by
  have hmid : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have hden := intervalIntegral_sq_pos hab hφ.continuousOn_left
    ⟨_, Ioo_subset_Icc_self hmid, (hφ_pos _ hmid).ne'⟩
  have hqlam : ContinuousOn (fun t ↦ q t + lam) (Icc a b) := hq.add continuousOn_const
  have hQ0 := sturmQuadForm_eq_zero_of_isSturmLiouvilleSolOn hab hp hqlam hφ hφa hφb
  rw [sturmQuadForm_add_const_potential hab hp hq
    (contDiffOn_one_of_isSturmLiouvilleSolOn hab hp hφ)] at hQ0
  rw [sturmRayleighQuotient_def, div_eq_iff hden.ne']; linarith

/-- **Rayleigh–Ritz equality characterization.** -/
theorem sturmRayleighQuotient_eq_eigenvalue_iff {p q φ φ₁ η : ℝ → ℝ} {a b lam : ℝ} (hab : a < b)
    (hp : ContinuousOn p (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hφ : ODE.IsSturmLiouvilleSolOn p (fun t ↦ q t + lam) φ φ₁ (Icc a b))
    (hφ_pos : ∀ t ∈ Ioo a b, 0 < φ t) (hφa : φ a = 0) (hφb : φ b = 0)
    (hη : ContDiffOn ℝ 1 η (Icc a b)) (hηa : η a = 0) (hηb : η b = 0)
    (hη_ne : ∃ t ∈ Icc a b, η t ≠ 0) :
    sturmRayleighQuotient p q η a b = lam ↔ ∃ c : ℝ, c ≠ 0 ∧ ∀ t ∈ Icc a b, η t = c * φ t := by
  have hden := intervalIntegral_sq_pos hab hη.continuousOn hη_ne
  have hqlam : ContinuousOn (fun t ↦ q t + lam) (Icc a b) := hq.add continuousOn_const
  rw [sturmRayleighQuotient_def, div_eq_iff hden.ne', ← sub_eq_zero,
    ← sturmQuadForm_add_const_potential hab hp hq hη,
    sturmQuadForm_eq_zero_iff_of_first_conjugate hab hp hqlam hφ hφa hφb
      (fun t ht ↦ (hφ_pos t ht).ne') hη hηa hηb]
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨c, fun hc0 ↦ ?_, hc⟩, fun ⟨c, _, hc⟩ ↦ ⟨c, hc⟩⟩
  obtain ⟨t, ht, hηt⟩ := hη_ne
  exact hηt (by simpa only [hc0, zero_mul] using hc t ht)

end DirichletSineAndRayleigh

/-! ### Nontrivial Witnesses (`p = 1, q = 1` on `[0, 1]`, `[0, π]`, and `[0, 4]`) -/

section Witnesses

/-- **Positive-definite witness (`[0, 1]`, `p = 1, q = 1`).** -/
theorem sturmQuadForm_pos_one_one_Icc_zero_one {η : ℝ → ℝ}
    (hη : ContDiffOn ℝ 1 η (Icc 0 1)) (hη0 : η 0 = 0) (hη1 : η 1 = 0)
    (hη_ne : ∃ t ∈ Icc (0 : ℝ) 1, η t ≠ 0) :
    0 < sturmQuadForm (fun _ ↦ 1) (fun _ ↦ 1) η 0 1 :=
  sturmQuadForm_pos_of_ne_zero_Ioc zero_lt_one continuousOn_const continuousOn_const
    (ODE.isSturmLiouvilleSolOn_sin_cos (Icc 0 1))
    (fun _ ht ↦ (Real.sin_pos_of_pos_of_lt_pi ht.1
      (ht.2.trans_lt (by linarith [Real.two_le_pi]))).ne')
    hη hη0 hη1 hη_ne

/-- **First conjugate-point witness (`[0, π]`, `p = 1, q = 1`).** -/
theorem sturmQuadForm_nonneg_one_one_Icc_zero_pi {η : ℝ → ℝ}
    (hη : ContDiffOn ℝ 1 η (Icc 0 Real.pi)) (hη0 : η 0 = 0) (hηpi : η Real.pi = 0) :
    0 ≤ sturmQuadForm (fun _ ↦ 1) (fun _ ↦ 1) η 0 Real.pi ∧
      (sturmQuadForm (fun _ ↦ 1) (fun _ ↦ 1) η 0 Real.pi = 0 ↔
        ∃ c : ℝ, ∀ t ∈ Icc 0 Real.pi, η t = c * Real.sin t) :=
  have hw := ODE.isSturmLiouvilleSolOn_sin_cos (Icc 0 Real.pi)
  have hioo : ∀ t ∈ Ioo 0 Real.pi, Real.sin t ≠ 0 :=
    fun _ ht ↦ (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2).ne'
  ⟨sturmQuadForm_nonneg_of_ne_zero_Ioo Real.pi_pos continuousOn_const continuousOn_const
      hw hioo hη hη0 hηpi,
    sturmQuadForm_eq_zero_iff_of_first_conjugate Real.pi_pos continuousOn_const continuousOn_const
      hw Real.sin_zero Real.sin_pi hioo hη hη0 hηpi⟩

/-- **Negative-mode witness (`[0, 4]`, `p = 1, q = 1`).** -/
theorem exists_sturmQuadForm_neg_one_one_Icc_zero_four :
    sturmQuadForm (fun _ ↦ 1) (fun _ ↦ 1) (dirichletSineMode 0 4 1) 0 4 =
        (Real.pi / 4) ^ 2 - 1 ∧
      sturmQuadForm (fun _ ↦ 1) (fun _ ↦ 1) (dirichletSineMode 0 4 1) 0 4 < 0 ∧
      ∃ η : ℝ → ℝ, ContDiff ℝ 1 η ∧ η 0 = 0 ∧ η 4 = 0 ∧ (∀ t ∉ Ioo 0 4, η t = 0) ∧
        sturmQuadForm (fun _ ↦ 1) (fun _ ↦ 1) η 0 4 < 0 := by
  have hsum := sturmQuadForm_sum_dirichletSineMode (a := (0 : ℝ)) (b := 4) (p₀ := 1) (q₀ := 1)
    (by norm_num) 1 (fun _ ↦ 1)
  simp only [Finset.Icc_self, Finset.sum_singleton, one_smul, Nat.cast_one, one_mul, sub_zero,
    one_pow, mul_one] at hsum
  have hlt : (Real.pi / 4) ^ 2 - 1 < 0 := by
    have h1 : Real.pi / 4 < 1 := (div_lt_one (by norm_num)).2 Real.pi_lt_four
    nlinarith [Real.pi_pos]
  exact ⟨hsum, hsum ▸ hlt, exists_sturmQuadForm_neg_of_exists_zero_Ioo (by norm_num)
    continuousOn_const continuousOn_const (ODE.isSturmLiouvilleSolOn_sin_cos (Icc 0 4))
    Real.sin_zero (by norm_num) ⟨Real.pi, ⟨Real.pi_pos, Real.pi_lt_four⟩, Real.sin_pi⟩⟩

/-- Combined `[Nontrivial]` Jacobi–Picone trichotomy witness for `p = 1, q = 1` across `[0, 1]`,
`[0, π]`, and `[0, 4]`. -/
theorem exists_jacobiPicone_witnesses :
    (0 < sturmQuadForm (fun _ ↦ 1) (fun _ ↦ 1) (dirichletSineMode 0 1 1) 0 1) ∧
      (sturmQuadForm (fun _ ↦ 1) (fun _ ↦ 1) Real.sin 0 Real.pi = 0 ∧
        Real.sin (Real.pi / 2) ≠ 0) ∧
      (∃ η : ℝ → ℝ, ContDiff ℝ 1 η ∧ (∀ t ∉ Ioo 0 4, η t = 0) ∧
        sturmQuadForm (fun _ ↦ 1) (fun _ ↦ 1) η 0 4 < 0) := by
  have h01 := sturmQuadForm_pos_one_one_Icc_zero_one
    ((contDiff_dirichletSineMode 0 1 1).of_le le_top).contDiffOn
    (dirichletSineMode_left 0 1 1) (dirichletSineMode_right zero_lt_one 1)
    ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by
      rw [dirichletSineMode_def, show (1 : ℕ) * Real.pi * (1 / 2 - 0) / (1 - 0) = Real.pi / 2 by
        simp; ring, Real.sin_pi_div_two, mul_one]
      exact (Real.sqrt_pos.2 (by norm_num)).ne'⟩
  obtain ⟨_, h0pi⟩ := sturmQuadForm_nonneg_one_one_Icc_zero_pi
    (Real.contDiff_sin.of_le le_top).contDiffOn Real.sin_zero Real.sin_pi
  obtain ⟨_, _, η, hη, _, _, hη_out, hη_neg⟩ := exists_sturmQuadForm_neg_one_one_Icc_zero_four
  exact ⟨h01, ⟨h0pi.2 ⟨1, fun _ _ ↦ (one_mul _).symm⟩, by rw [Real.sin_pi_div_two]; norm_num⟩,
    ⟨η, hη, hη_out, hη_neg⟩⟩

end Witnesses

end Variational

end
