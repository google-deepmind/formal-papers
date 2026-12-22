/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Half-Line Neumann Helmholtz Resolvent and 1D Elliptic Maximum Principles

Constructs the half-line Neumann Green's kernel and integral resolvent for `-u'' + λ u = w` on
`[0, ∞)` with homogeneous Neumann boundary condition `u'(0) = 0` (`λ > 0`), explicit kernel
integral estimates, and classical 1D elliptic weak/strong maximum principles and Hopf boundary-point
lemmas on bounded intervals and half-lines.

## Main declarations

* `TauCeti.PDE.neumannHelmholtzKernel`, `TauCeti.PDE.integral_neumannHelmholtzKernel`,
  `TauCeti.PDE.intervalIntegral_neumannHelmholtzKernel`: Green's kernel and exact mass identities.
* `TauCeti.PDE.neumannHelmholtzOp`, `TauCeti.PDE.neumannHelmholtzDeriv`,
  `TauCeti.PDE.integral_sq_neumannHelmholtzOp_le`, `TauCeti.PDE.integral_mul_neumannHelmholtzOp_eq`:
  integral resolvent, `L²(0, ∞)` Schur bound, and self-adjointness.
* `TauCeti.PDE.hasDerivAt_neumannHelmholtzOp`,
  `TauCeti.PDE.hasDerivWithinAt_neumannHelmholtzOp_zero`,
  `TauCeti.PDE.hasDerivAt_neumannHelmholtzDeriv`, `TauCeti.PDE.tendsto_neumannHelmholtzOp_atTop`,
  `TauCeti.PDE.tendsto_neumannHelmholtzDeriv_atTop`: classical ODE solution, Neumann BC, and decay.
* `TauCeti.PDE.neumannHelmholtzOp_ge_of_ge_on_Ioc`,
  `TauCeti.PDE.intervalIntegral_neumannHelmholtzOp_ge`,
  `TauCeti.PDE.intervalIntegral_neumannHelmholtzOp_ge_sub`,
  `TauCeti.PDE.neumannHelmholtzOp_le_of_eq_zero_on_Ioo`,
  `TauCeti.PDE.intervalIntegral_neumannHelmholtzOp_le_of_eq_zero_on_Ioo`,
  `TauCeti.PDE.neumannHelmholtzOp_le_of_eq_zero_on_Ioi`,
  `TauCeti.PDE.integral_Ioi_neumannHelmholtzOp_le_of_eq_zero_on_Ioi`: explicit kernel estimates.
* `TauCeti.PDE.nonneg_on_Icc_of_deriv_deriv_sub_mul_nonpos`,
  `TauCeti.PDE.pos_of_hasDerivWithinAt_Ici_of_deriv_deriv_sub_mul_nonpos`,
  `TauCeti.PDE.neg_of_hasDerivWithinAt_Iic_of_deriv_deriv_sub_mul_nonpos`,
  `TauCeti.PDE.eq_zero_on_Icc_of_deriv_deriv_sub_mul_nonpos_of_exists_Ioo_eq_zero`,
  `TauCeti.PDE.nonneg_on_Ici_of_deriv_deriv_sub_mul_nonpos`,
  `TauCeti.PDE.eq_zero_on_Ici_of_deriv_deriv_sub_mul_nonpos_of_exists_eq_zero`: 1D MPs & Hopf.
-/

public section

noncomputable section

namespace TauCeti.PDE

open MeasureTheory Set Filter Topology Real
open scoped ENNReal Interval

/-! ### Private calculus and integration helpers -/

private lemma hasDerivAt_exp_const_mul (c x : ℝ) :
    HasDerivAt (fun s ↦ exp (c * s)) (c * exp (c * x)) x := by
  have h1 : HasDerivAt (fun s ↦ c * s) c x := by simpa using (hasDerivAt_id x).const_mul c
  simpa [Function.comp_def, mul_comm] using (hasDerivAt_exp (c * x)).comp x h1

private lemma hasDerivAt_exp_mul_sub (α a x : ℝ) :
    HasDerivAt (fun s ↦ exp (α * (s - a))) (α * exp (α * (x - a))) x := by
  have h1 : HasDerivAt (fun s ↦ α * (s - a)) α x := by
    simpa using ((hasDerivAt_id x).sub_const a).const_mul α
  simpa [Function.comp_def, mul_comm] using (hasDerivAt_exp (α * (x - a))).comp x h1

private lemma hasDerivAt_cosh_const_mul (c x : ℝ) :
    HasDerivAt (fun s ↦ cosh (c * s)) (c * sinh (c * x)) x := by
  have h1 : HasDerivAt (fun s ↦ c * s) c x := by simpa using (hasDerivAt_id x).const_mul c
  simpa [Function.comp_def, mul_comm] using (hasDerivAt_cosh (c * x)).comp x h1

private lemma hasDerivAt_sinh_const_mul (c x : ℝ) :
    HasDerivAt (fun s ↦ sinh (c * s)) (c * cosh (c * x)) x := by
  have h1 : HasDerivAt (fun s ↦ c * s) c x := by simpa using (hasDerivAt_id x).const_mul c
  simpa [Function.comp_def, mul_comm] using (hasDerivAt_sinh (c * x)).comp x h1

private lemma integral_cosh_mul_interval {k a b : ℝ} (hk : k ≠ 0) :
    ∫ s in a..b, cosh (k * s) = (sinh (k * b) - sinh (k * a)) / k := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ by
      simpa [mul_div_cancel_left₀ _ hk] using (hasDerivAt_sinh_const_mul k x).div_const k)
    ((by fun_prop : Continuous fun s ↦ cosh (k * s)).intervalIntegrable a b), sub_div]

private lemma integral_exp_const_mul_interval {c a b : ℝ} (hc : c ≠ 0) :
    ∫ s in a..b, exp (c * s) = (exp (c * b) - exp (c * a)) / c := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ by
      simpa [mul_div_cancel_left₀ _ hc] using (hasDerivAt_exp_const_mul c x).div_const c)
    ((by fun_prop : Continuous fun s ↦ exp (c * s)).intervalIntegrable a b), sub_div]

private lemma integral_exp_neg_mul_Ioi_eq {k c : ℝ} (hk : 0 < k) :
    ∫ s in Ioi c, exp (-k * s) = exp (-k * c) / k := by
  rw [integral_exp_mul_Ioi (a := -k) (neg_lt_zero.mpr hk) c]; ring

private lemma inv_sqrt_mul_inv_sqrt {lam : ℝ} (hlam : 0 ≤ lam) :
    (sqrt lam)⁻¹ * (sqrt lam)⁻¹ = lam⁻¹ := by
  rw [← mul_inv, mul_self_sqrt hlam]

private lemma exp_neg_mul_add_sinh_cosh (t : ℝ) : exp (-t) * (sinh t + cosh t) = 1 := by
  rw [show sinh t + cosh t = exp t by rw [sinh_eq, cosh_eq]; ring, ← exp_add, neg_add_cancel,
    exp_zero]

private lemma exp_neg_mul_sinh_eq (t : ℝ) : exp (-t) * sinh t = (1 - exp (-2 * t)) / 2 := by
  rw [sinh_eq, mul_div_assoc', mul_sub, ← exp_add, ← exp_add, neg_add_cancel, exp_zero,
    show -t + -t = -2 * t by ring]

private lemma exp_neg_mul_sinh_div_le {lam x₂ C : ℝ} (hlam : 0 < lam) (hC : 0 ≤ C) :
    (C / lam) * exp (-sqrt lam * x₂) * (sinh (sqrt lam * x₂) / sqrt lam) ≤
      C / (2 * lam * sqrt lam) := by
  set k := sqrt lam; have hk : 0 < k := sqrt_pos.mpr hlam
  have hsh := exp_neg_mul_sinh_eq (k * x₂); rw [← neg_mul] at hsh
  rw [show (C / lam) * exp (-k * x₂) * (sinh (k * x₂) / k) =
      (C / (lam * k)) * (exp (-k * x₂) * sinh (k * x₂)) by ring, hsh,
    show (C / (lam * k)) * ((1 - exp (-2 * (k * x₂))) / 2) =
      (C / (2 * lam * k)) * (1 - exp (-2 * (k * x₂))) by ring]
  have hcoeff : 0 ≤ C / (2 * lam * k) := by positivity
  nlinarith [exp_pos (-2 * (k * x₂))]

private lemma cosh_le_exp_of_nonneg {t : ℝ} (ht : 0 ≤ t) : cosh t ≤ exp t := by
  rw [cosh_eq]; linarith [exp_le_exp.mpr (show -t ≤ t by linarith)]

private lemma sq_integral_le_mul_integral_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf2 : Integrable (fun x ↦ f x ^ 2) μ) (hg2 : Integrable (fun x ↦ g x ^ 2) μ)
    (hfg : Integrable (fun x ↦ f x * g x) μ) :
    (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, f x ^ 2 ∂μ) * (∫ x, g x ^ 2 ∂μ) := by
  set A := ∫ x, f x ^ 2 ∂μ; set B := ∫ x, f x * g x ∂μ; set C := ∫ x, g x ^ 2 ∂μ
  have hA : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * B + C := fun t ↦ by
    have hnn : 0 ≤ ∫ x, ((t ^ 2 * f x ^ 2 - 2 * t * (f x * g x)) + g x ^ 2) ∂μ :=
      integral_nonneg fun x ↦ by
        rw [show (t ^ 2 * f x ^ 2 - 2 * t * (f x * g x)) + g x ^ 2 = (t * f x - g x) ^ 2 by ring]
        exact sq_nonneg _
    have h1 := integral_add ((hf2.const_mul (t ^ 2)).sub (hfg.const_mul (2 * t))) hg2
    have h2 := integral_sub (hf2.const_mul (t ^ 2)) (hfg.const_mul (2 * t))
    dsimp only [Pi.sub_apply] at h1 h2; rwa [h1, h2, integral_const_mul, integral_const_mul] at hnn
  rcases hA.eq_or_lt with hA0 | hApos
  · have hB0 : B = 0 := by
      by_contra hBne
      have h := hquad ((C + 1) / (2 * B)); rw [← hA0] at h
      have hsimp : 2 * ((C + 1) / (2 * B)) * B = C + 1 := by field_simp
      linarith
    rw [hB0, ← hA0]; norm_num
  · have hmul : 0 ≤ A * ((B / A) ^ 2 * A - 2 * (B / A) * B + C) := mul_nonneg hA (hquad (B / A))
    have hne : A ≠ 0 := hApos.ne'
    have hid : A * ((B / A) ^ 2 * A - 2 * (B / A) * B + C) = A * C - B ^ 2 := by field_simp; ring
    linarith

private lemma integral_Ioi_eq_sub_intervalIntegral {f : ℝ → ℝ} {x : ℝ} (hx : 0 ≤ x)
    (hf : IntegrableOn f (Ioi 0)) :
    ∫ s in Ioi x, f s = (∫ s in Ioi (0 : ℝ), f s) - ∫ s in (0 : ℝ)..x, f s := by
  have hunion : ∫ s in Ioi (0 : ℝ), f s = (∫ s in Ioc (0 : ℝ) x, f s) + ∫ s in Ioi x, f s := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hx,
      setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hf.mono_set Set.Ioc_subset_Ioi_self) (hf.mono_set (Set.Ioi_subset_Ioi hx))]
  rw [← intervalIntegral.integral_of_le hx] at hunion; linarith

private lemma integrable_mul_of_memLp_two {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x ↦ f x * g x) μ := by
  have hf2 := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf
  have hg2 := (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mp hg
  refine ((hf2.add hg2).div_const 2).mono' (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable) ?_
  filter_upwards with x
  dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs, abs_mul]
  have h1 : 0 ≤ (|f x| - |g x|) ^ 2 := sq_nonneg _; rw [sub_sq, sq_abs, sq_abs] at h1; linarith

private lemma memLp_exp_neg_mul_Ioi {k : ℝ} (hk : 0 < k) :
    MemLp (fun s : ℝ ↦ exp (-k * s)) 2 (volume.restrict (Ioi 0)) := by
  refine (memLp_two_iff_integrable_sq (by fun_prop)).mpr ?_
  rw [show (fun s : ℝ ↦ exp (-k * s) ^ 2) = fun s ↦ exp (-(2 * k) * s) from
    funext fun s ↦ by rw [← exp_natCast_mul]; congr 1; ring]
  exact integrableOn_exp_mul_Ioi (a := -(2 * k)) (by linarith) 0

private lemma integrableOn_exp_neg_mul_mul_of_memLp {k : ℝ} {w : ℝ → ℝ} (hk : 0 < k)
    (hw : MemLp w 2 (volume.restrict (Ioi 0))) :
    IntegrableOn (fun s ↦ exp (-k * s) * w s) (Ioi 0) :=
  integrable_mul_of_memLp_two (memLp_exp_neg_mul_Ioi hk) hw

private lemma intervalIntegrable_cosh_mul_of_memLp {k x : ℝ} {w : ℝ → ℝ} (hx : 0 ≤ x)
    (hw : MemLp w 2 (volume.restrict (Ioi 0))) :
    IntervalIntegrable (fun s ↦ cosh (k * s) * w s) volume 0 x := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx]
  have hcosh_lp : MemLp (fun s : ℝ ↦ cosh (k * s)) 2 (volume.restrict (Ioc 0 x)) :=
    (memLp_two_iff_integrable_sq (by fun_prop)).mpr
      ((continuous_cosh.comp (continuous_const_mul k)).pow 2).integrableOn_Ioc
  exact integrable_mul_of_memLp_two hcosh_lp
    (hw.mono_measure (Measure.restrict_mono Set.Ioc_subset_Ioi_self le_rfl))

/-! ### Half-line Neumann Helmholtz Green's kernel -/

/-- Half-line Neumann Helmholtz Green's kernel for `-u'' + lam * u = w` on `[0, ∞)` with
`u'(0) = 0`: `K_lam(x, s) = (√lam)⁻¹ * exp(-√lam * max x s) * cosh(√lam * min x s)`. -/
def neumannHelmholtzKernel (lam x s : ℝ) : ℝ :=
  (sqrt lam)⁻¹ * exp (-sqrt lam * max x s) * cosh (sqrt lam * min x s)

/-- Unfolding formula for `neumannHelmholtzKernel`. -/
theorem neumannHelmholtzKernel_def (lam x s : ℝ) :
    neumannHelmholtzKernel lam x s =
      (sqrt lam)⁻¹ * exp (-sqrt lam * max x s) * cosh (sqrt lam * min x s) := by rfl

/-- Symmetry of `neumannHelmholtzKernel` in `(x, s)`. -/
theorem neumannHelmholtzKernel_symm (lam x s : ℝ) :
    neumannHelmholtzKernel lam x s = neumannHelmholtzKernel lam s x := by
  simp only [neumannHelmholtzKernel_def, max_comm, min_comm]

/-- Piecewise formula for `neumannHelmholtzKernel` when `x ≤ s`. -/
theorem neumannHelmholtzKernel_of_le {lam x s : ℝ} (h : x ≤ s) :
    neumannHelmholtzKernel lam x s =
      (sqrt lam)⁻¹ * exp (-sqrt lam * s) * cosh (sqrt lam * x) := by
  simp only [neumannHelmholtzKernel_def, max_eq_right h, min_eq_left h]

/-- Piecewise formula for `neumannHelmholtzKernel` when `s ≤ x`. -/
theorem neumannHelmholtzKernel_of_ge {lam x s : ℝ} (h : s ≤ x) :
    neumannHelmholtzKernel lam x s =
      (sqrt lam)⁻¹ * exp (-sqrt lam * x) * cosh (sqrt lam * s) := by
  simp only [neumannHelmholtzKernel_def, max_eq_left h, min_eq_right h]

/-- Strict positivity of `neumannHelmholtzKernel` for `lam > 0`. -/
theorem neumannHelmholtzKernel_pos {lam : ℝ} (hlam : 0 < lam) (x s : ℝ) :
    0 < neumannHelmholtzKernel lam x s := by
  rw [neumannHelmholtzKernel_def]
  exact mul_pos (mul_pos (inv_pos.mpr (sqrt_pos.mpr hlam)) (exp_pos _)) (cosh_pos _)

/-- Nonnegativity of `neumannHelmholtzKernel` for `lam ≥ 0`. -/
theorem neumannHelmholtzKernel_nonneg {lam : ℝ} (hlam : 0 ≤ lam) (x s : ℝ) :
    0 ≤ neumannHelmholtzKernel lam x s := by
  rcases hlam.eq_or_lt with rfl | hpos
  · simp [neumannHelmholtzKernel_def]
  · exact (neumannHelmholtzKernel_pos hpos x s).le

/-- Exponential decay bound on `[0, ∞)²`:
`neumannHelmholtzKernel lam x s ≤ (√lam)⁻¹ * exp(-√lam * |x - s|)` for `lam > 0`, `x, s ≥ 0`. -/
theorem neumannHelmholtzKernel_le {lam x s : ℝ} (hlam : 0 < lam) (hx : 0 ≤ x) (hs : 0 ≤ s) :
    neumannHelmholtzKernel lam x s ≤ (sqrt lam)⁻¹ * exp (-sqrt lam * |x - s|) := by
  rw [neumannHelmholtzKernel_def]
  have hcosh := cosh_le_exp_of_nonneg (mul_nonneg (sqrt_pos.mpr hlam).le (le_min hx hs))
  have hdiff : max x s - min x s = |x - s| := by rw [max_sub_min_eq_abs, abs_sub_comm]
  calc (sqrt lam)⁻¹ * exp (-sqrt lam * max x s) * cosh (sqrt lam * min x s)
      ≤ (sqrt lam)⁻¹ * exp (-sqrt lam * max x s) * exp (sqrt lam * min x s) := by gcongr
    _ = (sqrt lam)⁻¹ * exp (-sqrt lam * |x - s|) := by
          rw [mul_assoc, ← exp_add, ← hdiff]; congr 2; ring

private lemma neumannHelmholtzKernel_le_exp_neg {lam x s : ℝ} (hlam : 0 < lam) (hs : 0 ≤ s) :
    neumannHelmholtzKernel lam x s ≤
      (sqrt lam)⁻¹ * exp (sqrt lam * |x|) * exp (-sqrt lam * s) := by
  set k := sqrt lam; have hk : 0 < k := sqrt_pos.mpr hlam
  rcases le_total x s with hxs | hsx
  · rw [neumannHelmholtzKernel_of_le hxs]
    have hcosh : cosh (k * x) ≤ exp (k * |x|) := by
      rw [← cosh_abs, abs_mul, abs_of_pos hk]
      exact cosh_le_exp_of_nonneg (mul_nonneg hk.le (abs_nonneg x))
    calc k⁻¹ * exp (-k * s) * cosh (k * x) ≤ k⁻¹ * exp (-k * s) * exp (k * |x|) := by gcongr
      _ = _ := by ring
  · rw [neumannHelmholtzKernel_of_ge hsx, abs_of_nonneg (hs.trans hsx)]
    have hcosh := cosh_le_exp_of_nonneg (mul_nonneg hk.le hs)
    have hle : k * (s - x) ≤ k * (x - s) := by nlinarith
    calc k⁻¹ * exp (-k * x) * cosh (k * s) ≤ k⁻¹ * exp (-k * x) * exp (k * s) := by gcongr
      _ = k⁻¹ * exp (k * (s - x)) := by rw [mul_assoc, ← exp_add]; congr 2; ring
      _ ≤ k⁻¹ * exp (k * (x - s)) := by gcongr
      _ = _ := by rw [mul_assoc, ← exp_add]; congr 2; ring

/-- Continuity of `s ↦ neumannHelmholtzKernel lam x s`. -/
theorem continuous_neumannHelmholtzKernel_right (lam x : ℝ) :
    Continuous (neumannHelmholtzKernel lam x) := by unfold neumannHelmholtzKernel; fun_prop

/-- Joint continuity of `(x, s) ↦ neumannHelmholtzKernel lam x s`. -/
theorem continuous_neumannHelmholtzKernel_uncurry (lam : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ neumannHelmholtzKernel lam p.1 p.2) := by
  unfold neumannHelmholtzKernel; fun_prop

/-- Integrability of `neumannHelmholtzKernel lam x` on `(0, ∞)` for `lam > 0`. -/
theorem integrableOn_neumannHelmholtzKernel {lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    IntegrableOn (neumannHelmholtzKernel lam x) (Ioi 0) := by
  have hsq : 0 < sqrt lam := sqrt_pos.mpr hlam
  set C := (sqrt lam)⁻¹ * exp (sqrt lam * |x|)
  refine ((integrableOn_exp_mul_Ioi (a := -sqrt lam) (neg_lt_zero.mpr hsq) 0).const_mul
    C).mono' (continuous_neumannHelmholtzKernel_right lam x).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [Real.norm_of_nonneg (neumannHelmholtzKernel_nonneg hlam.le x s)]
  exact neumannHelmholtzKernel_le_exp_neg (x := x) hlam hs.le

/-- `L²(0, ∞)` membership of `neumannHelmholtzKernel lam x` for `lam > 0`. -/
theorem memLp_neumannHelmholtzKernel {lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    MemLp (neumannHelmholtzKernel lam x) 2 (volume.restrict (Ioi 0)) := by
  have hsq : 0 < sqrt lam := sqrt_pos.mpr hlam
  rw [memLp_two_iff_integrable_sq
    (continuous_neumannHelmholtzKernel_right lam x).aestronglyMeasurable]
  set C := (sqrt lam)⁻¹ * exp (sqrt lam * |x|)
  refine ((integrableOn_exp_mul_Ioi (a := -(2 * sqrt lam)) (by linarith) 0).const_mul
    (C ^ 2)).mono' ((continuous_neumannHelmholtzKernel_right lam x).pow 2).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hle := neumannHelmholtzKernel_le_exp_neg (x := x) hlam hs.le
  have hnn := neumannHelmholtzKernel_nonneg hlam.le x s
  calc neumannHelmholtzKernel lam x s ^ 2 ≤ (C * exp (-sqrt lam * s)) ^ 2 := by gcongr
    _ = C ^ 2 * exp (-(2 * sqrt lam) * s) := by rw [mul_pow, ← exp_natCast_mul]; congr 2; ring

/-- Exact finite-interval mass of the Green's kernel on `[0, x₁]` for `0 ≤ x ≤ x₁`:
`∫ s in 0..x₁, K_lam(x, s) = lam⁻¹ * (1 - exp(-√lam * x₁) * cosh(√lam * x))`. -/
theorem intervalIntegral_neumannHelmholtzKernel {lam x x₁ : ℝ} (hlam : 0 < lam)
    (hx : 0 ≤ x) (hxx₁ : x ≤ x₁) :
    ∫ s in (0 : ℝ)..x₁, neumannHelmholtzKernel lam x s =
      lam⁻¹ * (1 - exp (-sqrt lam * x₁) * cosh (sqrt lam * x)) := by
  set k := sqrt lam; have hk : 0 < k := sqrt_pos.mpr hlam
  have hinv : k⁻¹ * k⁻¹ = lam⁻¹ := inv_sqrt_mul_inv_sqrt hlam.le
  have hcont := continuous_neumannHelmholtzKernel_right lam x
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 x) (hcont.intervalIntegrable x x₁)]
  have hL : ∫ s in (0 : ℝ)..x, neumannHelmholtzKernel lam x s =
      lam⁻¹ * (exp (-k * x) * sinh (k * x)) := by
    rw [intervalIntegral.integral_congr fun s hs ↦
          neumannHelmholtzKernel_of_ge (Set.uIcc_of_le hx ▸ hs).2,
      intervalIntegral.integral_const_mul, integral_cosh_mul_interval hk.ne']
    simp only [mul_zero, sinh_zero, sub_zero, div_eq_mul_inv]
    rw [show k⁻¹ * exp (-k * x) * (sinh (k * x) * k⁻¹) =
      (k⁻¹ * k⁻¹) * (exp (-k * x) * sinh (k * x)) by ring, hinv]
  have hR : ∫ s in x..x₁, neumannHelmholtzKernel lam x s =
      lam⁻¹ * (cosh (k * x) * (exp (-k * x) - exp (-k * x₁))) := by
    have hcongr : ∫ s in x..x₁, neumannHelmholtzKernel lam x s =
        ∫ s in x..x₁, (k⁻¹ * cosh (k * x)) * exp (-k * s) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [neumannHelmholtzKernel_of_le (Set.uIcc_of_le hxx₁ ▸ hs).1]; ring
    rw [hcongr, intervalIntegral.integral_const_mul,
      integral_exp_const_mul_interval (neg_ne_zero.mpr hk.ne')]
    simp only [div_eq_mul_inv, inv_neg]
    rw [show k⁻¹ * cosh (k * x) * ((exp (-k * x₁) - exp (-k * x)) * -k⁻¹) =
      (k⁻¹ * k⁻¹) * (cosh (k * x) * (exp (-k * x) - exp (-k * x₁))) by ring, hinv]
  rw [hL, hR]
  have hid := exp_neg_mul_add_sinh_cosh (k * x); rw [← neg_mul] at hid
  rw [show lam⁻¹ * (exp (-k * x) * sinh (k * x)) +
      lam⁻¹ * (cosh (k * x) * (exp (-k * x) - exp (-k * x₁))) =
      lam⁻¹ * (exp (-k * x) * (sinh (k * x) + cosh (k * x)) -
        exp (-k * x₁) * cosh (k * x)) by ring, hid]

/-- Exact mass identity on `(0, ∞)`: `∫ s in Ioi 0, neumannHelmholtzKernel lam x s = lam⁻¹` for
`lam > 0` and `x ≥ 0`. -/
theorem integral_neumannHelmholtzKernel {lam x : ℝ} (hlam : 0 < lam) (hx : 0 ≤ x) :
    ∫ s in Ioi (0 : ℝ), neumannHelmholtzKernel lam x s = lam⁻¹ := by
  have ht_int := intervalIntegral_tendsto_integral_Ioi (0 : ℝ)
    (integrableOn_neumannHelmholtzKernel hlam x) tendsto_id
  have ht_exp : Tendsto (fun x₁ ↦ exp (-sqrt lam * x₁)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr (sqrt_pos.mpr hlam)))
  have ht_rhs : Tendsto (fun x₁ ↦ lam⁻¹ * (1 - exp (-sqrt lam * x₁) * cosh (sqrt lam * x)))
      atTop (𝓝 lam⁻¹) := by
    simpa only [zero_mul, sub_zero, mul_one] using ((tendsto_const_nhds (x := (1 : ℝ))).sub
      (ht_exp.mul_const (cosh (sqrt lam * x)))).const_mul lam⁻¹
  exact tendsto_nhds_unique ht_int <| ht_rhs.congr' <| (eventually_ge_atTop x).mono fun _ hx₁ ↦
    (intervalIntegral_neumannHelmholtzKernel hlam hx hx₁).symm

/-! ### Half-line Neumann Helmholtz integral operator and classical ODE solution -/

/-- Half-line Neumann Helmholtz integral operator:
`neumannHelmholtzOp lam w x = ∫ s in Ioi 0, neumannHelmholtzKernel lam x s * w s`. -/
def neumannHelmholtzOp (lam : ℝ) (w : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ s in Ioi (0 : ℝ), neumannHelmholtzKernel lam x s * w s

/-- Unfolding formula for `neumannHelmholtzOp`. -/
theorem neumannHelmholtzOp_def (lam : ℝ) (w : ℝ → ℝ) (x : ℝ) :
    neumannHelmholtzOp lam w x = ∫ s in Ioi (0 : ℝ), neumannHelmholtzKernel lam x s * w s := by rfl

@[simp]
theorem neumannHelmholtzOp_zero (lam x : ℝ) : neumannHelmholtzOp lam 0 x = 0 := by
  simp [neumannHelmholtzOp_def]

/-- Explicit first derivative of `neumannHelmholtzOp lam w` on `[0, ∞)`. -/
def neumannHelmholtzDeriv (lam : ℝ) (w : ℝ → ℝ) (x : ℝ) : ℝ :=
  -exp (-sqrt lam * x) * (∫ s in (0 : ℝ)..x, cosh (sqrt lam * s) * w s) +
    sinh (sqrt lam * x) * (∫ s in Ioi x, exp (-sqrt lam * s) * w s)

/-- Unfolding formula for `neumannHelmholtzDeriv`. -/
theorem neumannHelmholtzDeriv_def (lam : ℝ) (w : ℝ → ℝ) (x : ℝ) :
    neumannHelmholtzDeriv lam w x =
      -exp (-sqrt lam * x) * (∫ s in (0 : ℝ)..x, cosh (sqrt lam * s) * w s) +
        sinh (sqrt lam * x) * (∫ s in Ioi x, exp (-sqrt lam * s) * w s) := by rfl

@[simp]
theorem neumannHelmholtzDeriv_zero (lam : ℝ) (w : ℝ → ℝ) :
    neumannHelmholtzDeriv lam w 0 = 0 := by simp [neumannHelmholtzDeriv_def]

/-- Integrability of `s ↦ K_lam(x, s) * w s` on `(0, ∞)` for `w ∈ L²(0, ∞)`. -/
theorem integrableOn_neumannHelmholtzKernel_mul_of_memLp {lam : ℝ} {w : ℝ → ℝ} (hlam : 0 < lam)
    (hw : MemLp w 2 (volume.restrict (Ioi 0))) (x : ℝ) :
    IntegrableOn (fun s ↦ neumannHelmholtzKernel lam x s * w s) (Ioi 0) :=
  integrable_mul_of_memLp_two (memLp_neumannHelmholtzKernel hlam x) hw

/-- Integrability of `s ↦ K_lam(x, s) * w s` on `(0, ∞)` for bounded measurable `w`. -/
theorem integrableOn_neumannHelmholtzKernel_mul_of_bdd {lam M : ℝ} {w : ℝ → ℝ} (hlam : 0 < lam)
    (hw_meas : AEStronglyMeasurable w (volume.restrict (Ioi 0)))
    (hw_bdd : ∀ s ∈ Ioi (0 : ℝ), |w s| ≤ M) (x : ℝ) :
    IntegrableOn (fun s ↦ neumannHelmholtzKernel lam x s * w s) (Ioi 0) := by
  refine ((integrableOn_neumannHelmholtzKernel hlam x).const_mul M).mono'
    ((continuous_neumannHelmholtzKernel_right lam x).aestronglyMeasurable.mul hw_meas) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (neumannHelmholtzKernel_nonneg hlam.le x s)]
  nlinarith [neumannHelmholtzKernel_nonneg hlam.le x s, hw_bdd s hs]

/-- Explicit split formula for `neumannHelmholtzOp lam w x` when `x ≥ 0`. -/
theorem neumannHelmholtzOp_eq_split {lam x : ℝ} {w : ℝ → ℝ} (hx : 0 ≤ x)
    (hint : IntegrableOn (fun s ↦ neumannHelmholtzKernel lam x s * w s) (Ioi 0)) :
    neumannHelmholtzOp lam w x =
      (sqrt lam)⁻¹ * exp (-sqrt lam * x) * (∫ s in (0 : ℝ)..x, cosh (sqrt lam * s) * w s) +
        (sqrt lam)⁻¹ * cosh (sqrt lam * x) * (∫ s in Ioi x, exp (-sqrt lam * s) * w s) := by
  rw [neumannHelmholtzOp_def, ← Set.Ioc_union_Ioi_eq_Ioi hx,
    setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint.mono_set Set.Ioc_subset_Ioi_self) (hint.mono_set (Set.Ioi_subset_Ioi hx))]
  congr 1
  · rw [← intervalIntegral.integral_of_le hx, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun s hs ↦ by
      rw [neumannHelmholtzKernel_of_ge (Set.uIcc_of_le hx ▸ hs).2]; ring
  · rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ by
      rw [neumannHelmholtzKernel_of_le (le_of_lt hs)]; ring

private lemma continuousOn_neumannHelmholtzOp_of_int {lam : ℝ} {w : ℝ → ℝ}
    (hint_ker : ∀ x ≥ 0, IntegrableOn (fun s ↦ neumannHelmholtzKernel lam x s * w s) (Ioi 0))
    (hexp_int : IntegrableOn (fun s ↦ exp (-sqrt lam * s) * w s) (Ioi 0))
    (hcosh_int : ∀ b ≥ 0, IntegrableOn (fun s ↦ cosh (sqrt lam * s) * w s) (Ioc 0 b)) :
    ContinuousOn (neumannHelmholtzOp lam w) (Ici 0) := by
  refine ContinuousOn.congr ?_ fun x hx ↦ by
    rw [neumannHelmholtzOp_eq_split hx (hint_ker x hx),
      integral_Ioi_eq_sub_intervalIntegral hx hexp_int]
  have hprim : ∀ {g : ℝ → ℝ}, (∀ b ≥ 0, IntegrableOn g (Ioc 0 b)) →
      ContinuousOn (fun x ↦ ∫ s in (0 : ℝ)..x, g s) (Ici 0) := fun {g} hg x hx ↦ by
    have hb : (0 : ℝ) ≤ x + 1 := by linarith [mem_Ici.mp hx]
    have hg_uIcc : IntegrableOn g (uIcc 0 (x + 1)) volume := by
      rw [uIcc_of_le hb, integrableOn_Icc_iff_integrableOn_Ioc]; exact hg (x + 1) hb
    have hc := intervalIntegral.continuousOn_primitive_interval hg_uIcc; rw [uIcc_of_le hb] at hc
    exact (hc x ⟨hx, by linarith⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr
      ⟨Iio (x + 1), isOpen_Iio, show x < x + 1 by linarith, fun y hy ↦ ⟨hy.2, le_of_lt hy.1⟩⟩)
  exact ((by fun_prop : Continuous fun x ↦ (sqrt lam)⁻¹ * exp (-sqrt lam * x)).continuousOn.mul
      (hprim hcosh_int)).add
    ((by fun_prop : Continuous fun x ↦ (sqrt lam)⁻¹ * cosh (sqrt lam * x)).continuousOn.mul
      (continuousOn_const.sub (hprim fun _ _ ↦ hexp_int.mono_set Ioc_subset_Ioi_self)))

/-- Continuity of `neumannHelmholtzOp lam w` on `[0, ∞)` for `w ∈ L²(0, ∞)`. -/
theorem continuousOn_neumannHelmholtzOp_of_memLp {lam : ℝ} {w : ℝ → ℝ} (hlam : 0 < lam)
    (hw : MemLp w 2 (volume.restrict (Ioi 0))) :
    ContinuousOn (neumannHelmholtzOp lam w) (Ici 0) :=
  continuousOn_neumannHelmholtzOp_of_int
    (fun x _ ↦ integrableOn_neumannHelmholtzKernel_mul_of_memLp hlam hw x)
    (integrableOn_exp_neg_mul_mul_of_memLp (sqrt_pos.mpr hlam) hw)
    (fun _ hb ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mp
      (intervalIntegrable_cosh_mul_of_memLp hb hw))

/-- Continuity of `neumannHelmholtzOp lam w` on `[0, ∞)` for bounded measurable `w`. -/
theorem continuousOn_neumannHelmholtzOp_of_bdd {lam M : ℝ} {w : ℝ → ℝ} (hlam : 0 < lam)
    (hw_meas : AEStronglyMeasurable w (volume.restrict (Ioi 0)))
    (hw_bdd : ∀ s ∈ Ioi (0 : ℝ), |w s| ≤ M) :
    ContinuousOn (neumannHelmholtzOp lam w) (Ici 0) := by
  have hsq : 0 < sqrt lam := sqrt_pos.mpr hlam
  refine continuousOn_neumannHelmholtzOp_of_int
    (fun x _ ↦ integrableOn_neumannHelmholtzKernel_mul_of_bdd hlam hw_meas hw_bdd x) ?_ ?_
  · refine ((integrableOn_exp_mul_Ioi (a := -sqrt lam) (neg_lt_zero.mpr hsq) 0).const_mul M).mono'
      ((by fun_prop : Continuous fun s ↦ exp (-sqrt lam * s)).aestronglyMeasurable.mul hw_meas) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
    nlinarith [exp_pos (-sqrt lam * s), hw_bdd s hs]
  · intro b _
    have hc : Continuous (fun s ↦ cosh (sqrt lam * s)) := by fun_prop
    refine (hc.integrableOn_Ioc.const_mul M).mono'
      (hc.aestronglyMeasurable.mul (hw_meas.mono_set Ioc_subset_Ioi_self)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (cosh_pos _)]
    nlinarith [cosh_pos (sqrt lam * s), hw_bdd s hs.1]

/-- Pointwise nonnegativity of `neumannHelmholtzOp lam w` when `w ≥ 0` on `(0, ∞)`. -/
theorem neumannHelmholtzOp_nonneg {lam : ℝ} {w : ℝ → ℝ} (hlam : 0 < lam)
    (hw : ∀ s ∈ Ioi (0 : ℝ), 0 ≤ w s) (x : ℝ) : 0 ≤ neumannHelmholtzOp lam w x := by
  rw [neumannHelmholtzOp_def]
  exact setIntegral_nonneg measurableSet_Ioi fun s hs ↦
    mul_nonneg (neumannHelmholtzKernel_nonneg hlam.le x s) (hw s hs)

/-- Pointwise monotonicity of `neumannHelmholtzOp lam`. -/
theorem neumannHelmholtzOp_mono {lam : ℝ} {w₁ w₂ : ℝ → ℝ} (hlam : 0 < lam) {x : ℝ}
    (h1 : IntegrableOn (fun s ↦ neumannHelmholtzKernel lam x s * w₁ s) (Ioi 0))
    (h2 : IntegrableOn (fun s ↦ neumannHelmholtzKernel lam x s * w₂ s) (Ioi 0))
    (hle : ∀ s ∈ Ioi (0 : ℝ), w₁ s ≤ w₂ s) :
    neumannHelmholtzOp lam w₁ x ≤ neumannHelmholtzOp lam w₂ x := by
  rw [neumannHelmholtzOp_def, neumannHelmholtzOp_def]
  exact setIntegral_mono_on h1 h2 measurableSet_Ioi fun s hs ↦
    mul_le_mul_of_nonneg_left (hle s hs) (neumannHelmholtzKernel_nonneg hlam.le x s)

/-- Strict positivity of `neumannHelmholtzOp lam w x` when `w ≥ 0` is continuous on `(0, ∞)` and
strictly positive at some point of `(0, ∞)`. -/
theorem neumannHelmholtzOp_pos {lam : ℝ} {w : ℝ → ℝ} (hlam : 0 < lam) {x : ℝ}
    (hw_cont : ContinuousOn w (Ioi 0))
    (hint : IntegrableOn (fun s ↦ neumannHelmholtzKernel lam x s * w s) (Ioi 0))
    (hw_nonneg : ∀ s ∈ Ioi (0 : ℝ), 0 ≤ w s)
    (hw_pos : ∃ s₀ ∈ Ioi (0 : ℝ), 0 < w s₀) : 0 < neumannHelmholtzOp lam w x := by
  obtain ⟨s₀, hs₀, hws₀⟩ := hw_pos
  let f : ℝ → ℝ := fun s ↦ neumannHelmholtzKernel lam x s * w s
  have hf_pos : 0 < f s₀ := mul_pos (neumannHelmholtzKernel_pos hlam x s₀) hws₀
  have hf_cont : ContinuousAt f s₀ :=
    ((continuous_neumannHelmholtzKernel_right lam x).continuousOn.mul hw_cont).continuousAt
      (isOpen_Ioi.mem_nhds hs₀)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp <| Filter.inter_mem
    (hf_cont.preimage_mem_nhds (Ioi_mem_nhds (half_lt_self hf_pos))) (isOpen_Ioi.mem_nhds hs₀)
  have hsub : Ioc (s₀ - δ / 2) (s₀ + δ / 2) ⊆ {s | f s₀ / 2 < f s} ∩ Ioi (0 : ℝ) := fun s hs ↦ by
    apply hball; rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hle1 : ∫ _ in Ioc (s₀ - δ / 2) (s₀ + δ / 2), f s₀ / 2 ≤
      ∫ s in Ioc (s₀ - δ / 2) (s₀ + δ / 2), f s :=
    setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (hint.mono_set (hsub.trans inter_subset_right)) measurableSet_Ioc fun s hs ↦ (hsub hs).1.le
  have hle2 : ∫ s in Ioc (s₀ - δ / 2) (s₀ + δ / 2), f s ≤ ∫ s in Ioi (0 : ℝ), f s :=
    setIntegral_mono_set hint (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦
      mul_nonneg (neumannHelmholtzKernel_nonneg hlam.le x s) (hw_nonneg s hs))
      (hsub.trans inter_subset_right).eventuallySubset
  have hconst : ∫ _ in Ioc (s₀ - δ / 2) (s₀ + δ / 2), f s₀ / 2 = δ * (f s₀ / 2) := by
    rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioc,
      ENNReal.toReal_ofReal (by linarith)]; ring
  rw [neumannHelmholtzOp_def]; linarith [show 0 < δ * (f s₀ / 2) by positivity]

/-- Pointwise `L^∞` bound: `|w s| ≤ M` on `(0, ∞)` and `x ≥ 0` imply
`|neumannHelmholtzOp lam w x| ≤ M / lam`. -/
theorem abs_neumannHelmholtzOp_le {lam M x : ℝ} {w : ℝ → ℝ} (hlam : 0 < lam) (hx : 0 ≤ x)
    (hw_meas : AEStronglyMeasurable w (volume.restrict (Ioi 0)))
    (hw_bdd : ∀ s ∈ Ioi (0 : ℝ), |w s| ≤ M) : |neumannHelmholtzOp lam w x| ≤ M / lam := by
  have hint := integrableOn_neumannHelmholtzKernel_mul_of_bdd hlam hw_meas hw_bdd x
  rw [neumannHelmholtzOp_def]
  calc |∫ s in Ioi (0 : ℝ), neumannHelmholtzKernel lam x s * w s|
      ≤ ∫ s in Ioi (0 : ℝ), |neumannHelmholtzKernel lam x s * w s| := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun s ↦ neumannHelmholtzKernel lam x s * w s)
    _ ≤ ∫ s in Ioi (0 : ℝ), M * neumannHelmholtzKernel lam x s :=
        setIntegral_mono_on hint.abs ((integrableOn_neumannHelmholtzKernel hlam x).const_mul M)
          measurableSet_Ioi fun s hs ↦ by
            rw [abs_mul, abs_of_nonneg (neumannHelmholtzKernel_nonneg hlam.le x s)]
            nlinarith [neumannHelmholtzKernel_nonneg hlam.le x s, hw_bdd s hs]
    _ = M / lam := by
        rw [integral_const_mul, integral_neumannHelmholtzKernel hlam hx, div_eq_mul_inv]

/-- Two-sided pointwise bound: `0 ≤ w ≤ M` on `(0, ∞)` and `x ≥ 0` imply
`0 ≤ neumannHelmholtzOp lam w x ≤ M / lam`. -/
theorem neumannHelmholtzOp_le_of_nonneg_le {lam M x : ℝ} {w : ℝ → ℝ} (hlam : 0 < lam)
    (hx : 0 ≤ x) (hw_meas : AEStronglyMeasurable w (volume.restrict (Ioi 0)))
    (hw_nonneg : ∀ s ∈ Ioi (0 : ℝ), 0 ≤ w s) (hw_le : ∀ s ∈ Ioi (0 : ℝ), w s ≤ M) :
    0 ≤ neumannHelmholtzOp lam w x ∧ neumannHelmholtzOp lam w x ≤ M / lam := by
  have hnn := neumannHelmholtzOp_nonneg hlam hw_nonneg x
  refine ⟨hnn, ?_⟩
  have habs := abs_neumannHelmholtzOp_le hlam hx hw_meas fun s hs ↦ by
    rw [abs_of_nonneg (hw_nonneg s hs)]; exact hw_le s hs
  rwa [abs_of_nonneg hnn] at habs

/-! ### `L²(0, ∞)` Schur bound and self-adjointness -/

private lemma integrable_kernel_mul_sq_prod {lam : ℝ} {w : ℝ → ℝ} (hlam : 0 < lam)
    (hw : MemLp w 2 (volume.restrict (Ioi 0))) :
    Integrable (fun p : ℝ × ℝ ↦ neumannHelmholtzKernel lam p.1 p.2 * w p.2 ^ 2)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  set μ := volume.restrict (Ioi (0 : ℝ))
  have hmeas : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ neumannHelmholtzKernel lam p.1 p.2 * w p.2 ^ 2) (μ.prod μ) :=
    (continuous_neumannHelmholtzKernel_uncurry lam).aestronglyMeasurable.mul
      ((hw.aestronglyMeasurable.pow 2).comp_snd)
  refine ⟨hmeas, (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun p : ℝ × ℝ ↦
    mul_nonneg (neumannHelmholtzKernel_nonneg hlam.le p.1 p.2) (sq_nonneg _))).mpr ?_⟩
  rw [lintegral_prod_symm _ hmeas.aemeasurable.ennreal_ofReal, lintegral_congr_ae (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [show (fun x ↦ ENNReal.ofReal (neumannHelmholtzKernel lam x s * w s ^ 2)) =
        fun x ↦ ENNReal.ofReal (neumannHelmholtzKernel lam s x) * ENNReal.ofReal (w s ^ 2) from
      funext fun x ↦ by
        rw [neumannHelmholtzKernel_symm lam x s,
          ENNReal.ofReal_mul (neumannHelmholtzKernel_nonneg hlam.le s x)],
      lintegral_mul_const _
        (continuous_neumannHelmholtzKernel_right lam s).measurable.ennreal_ofReal,
      ← ofReal_integral_eq_lintegral_ofReal (integrableOn_neumannHelmholtzKernel hlam s)
        (ae_of_all _ fun x ↦ neumannHelmholtzKernel_nonneg hlam.le s x),
      integral_neumannHelmholtzKernel hlam hs.le]),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hw2 := (memLp_two_iff_integrable_sq hw.aestronglyMeasurable).mp hw
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    ((hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ sq_nonneg _)).mp hw2.hasFiniteIntegral)

private lemma sq_neumannHelmholtzOp_le_mul_integral {lam x : ℝ} {w : ℝ → ℝ} (hlam : 0 < lam)
    (hx : 0 ≤ x) (hw : MemLp w 2 (volume.restrict (Ioi 0)))
    (hint2 : IntegrableOn (fun s ↦ neumannHelmholtzKernel lam x s * w s ^ 2) (Ioi 0)) :
    neumannHelmholtzOp lam w x ^ 2 ≤
      lam⁻¹ * ∫ s in Ioi (0 : ℝ), neumannHelmholtzKernel lam x s * w s ^ 2 := by
  have h1 : (fun s ↦ sqrt (neumannHelmholtzKernel lam x s) ^ 2) = neumannHelmholtzKernel lam x :=
    funext fun s ↦ sq_sqrt (neumannHelmholtzKernel_nonneg hlam.le x s)
  have h2 : (fun s ↦ (sqrt (neumannHelmholtzKernel lam x s) * w s) ^ 2) =
      fun s ↦ neumannHelmholtzKernel lam x s * w s ^ 2 :=
    funext fun s ↦ by rw [mul_pow, sq_sqrt (neumannHelmholtzKernel_nonneg hlam.le x s)]
  have h3 : (fun s ↦ sqrt (neumannHelmholtzKernel lam x s) *
        (sqrt (neumannHelmholtzKernel lam x s) * w s)) =
      fun s ↦ neumannHelmholtzKernel lam x s * w s :=
    funext fun s ↦ by rw [← mul_assoc, mul_self_sqrt (neumannHelmholtzKernel_nonneg hlam.le x s)]
  have hcs := sq_integral_le_mul_integral_sq
    (h1.symm ▸ integrableOn_neumannHelmholtzKernel hlam x) (h2.symm ▸ hint2)
    (h3.symm ▸ integrableOn_neumannHelmholtzKernel_mul_of_memLp hlam hw x)
  rwa [h1, h2, h3, integral_neumannHelmholtzKernel hlam hx] at hcs

/-- Square-integrability of `neumannHelmholtzOp lam w` on `(0, ∞)` for `w ∈ L²(0, ∞)`. -/
theorem integrableOn_sq_neumannHelmholtzOp_of_memLp {lam : ℝ} {w : ℝ → ℝ} (hlam : 0 < lam)
    (hw : MemLp w 2 (volume.restrict (Ioi 0))) :
    IntegrableOn (fun x ↦ neumannHelmholtzOp lam w x ^ 2) (Ioi 0) := by
  have hprod := integrable_kernel_mul_sq_prod hlam hw
  refine (hprod.integral_prod_left.const_mul lam⁻¹).mono'
    ((((continuousOn_neumannHelmholtzOp_of_memLp hlam hw).mono Ioi_subset_Ici_self).pow 2
      ).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi, hprod.prod_right_ae] with x hx hint2
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact sq_neumannHelmholtzOp_le_mul_integral hlam hx.le hw hint2

/-- `L²(0, ∞)` Schur bound:
`∫ x in Ioi 0, (neumannHelmholtzOp lam w x) ^ 2 ≤ lam⁻¹ ^ 2 * ∫ x in Ioi 0, (w x) ^ 2`. -/
theorem integral_sq_neumannHelmholtzOp_le {lam : ℝ} {w : ℝ → ℝ} (hlam : 0 < lam)
    (hw : MemLp w 2 (volume.restrict (Ioi 0))) :
    ∫ x in Ioi (0 : ℝ), neumannHelmholtzOp lam w x ^ 2 ≤
      lam⁻¹ ^ 2 * ∫ x in Ioi (0 : ℝ), w x ^ 2 := by
  set μ := volume.restrict (Ioi (0 : ℝ))
  have hprod := integrable_kernel_mul_sq_prod hlam hw
  have hswap : ∫ p, neumannHelmholtzKernel lam p.1 p.2 * w p.2 ^ 2 ∂(μ.prod μ) =
      lam⁻¹ * ∫ s in Ioi (0 : ℝ), w s ^ 2 := by
    rw [integral_prod_symm _ hprod, integral_congr_ae (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      rw [show (fun x ↦ neumannHelmholtzKernel lam x s * w s ^ 2) =
          fun x ↦ neumannHelmholtzKernel lam s x * w s ^ 2 from
        funext fun x ↦ by rw [neumannHelmholtzKernel_symm],
        integral_mul_const, integral_neumannHelmholtzKernel hlam hs.le]), integral_const_mul]
  calc ∫ x, neumannHelmholtzOp lam w x ^ 2 ∂μ
      ≤ ∫ x, lam⁻¹ * (∫ s, neumannHelmholtzKernel lam x s * w s ^ 2 ∂μ) ∂μ := by
        refine integral_mono_ae (integrableOn_sq_neumannHelmholtzOp_of_memLp hlam hw)
          (hprod.integral_prod_left.const_mul lam⁻¹) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi, hprod.prod_right_ae] with x hx hint2
        exact sq_neumannHelmholtzOp_le_mul_integral hlam hx.le hw hint2
    _ = lam⁻¹ ^ 2 * ∫ s in Ioi (0 : ℝ), w s ^ 2 := by
        rw [integral_const_mul, ← integral_prod _ hprod, hswap]; ring

/-- Self-adjointness of `neumannHelmholtzOp lam` on `L²(0, ∞)`. -/
theorem integral_mul_neumannHelmholtzOp_eq {lam : ℝ} {w₁ w₂ : ℝ → ℝ} (hlam : 0 < lam)
    (hw₁ : MemLp w₁ 2 (volume.restrict (Ioi 0)))
    (hw₂ : MemLp w₂ 2 (volume.restrict (Ioi 0))) :
    ∫ x in Ioi (0 : ℝ), w₁ x * neumannHelmholtzOp lam w₂ x =
      ∫ x in Ioi (0 : ℝ), neumannHelmholtzOp lam w₁ x * w₂ x := by
  set μ := volume.restrict (Ioi (0 : ℝ))
  have hprod1 : Integrable (fun p : ℝ × ℝ ↦ neumannHelmholtzKernel lam p.1 p.2 * w₁ p.1 ^ 2)
      (μ.prod μ) :=
    (((Measure.measurePreserving_swap (μ := μ) (ν := μ)).integrable_comp_emb
      MeasurableEquiv.prodComm.measurableEmbedding).mpr
      (integrable_kernel_mul_sq_prod hlam hw₁)).congr
      (ae_of_all _ fun p ↦ by simp [neumannHelmholtzKernel_symm])
  have hjoint : Integrable (fun p : ℝ × ℝ ↦ w₁ p.1 * (neumannHelmholtzKernel lam p.1 p.2 * w₂ p.2))
      (μ.prod μ) := by
    refine ((hprod1.add (integrable_kernel_mul_sq_prod hlam hw₂)).div_const 2).mono'
      (hw₁.aestronglyMeasurable.comp_fst.mul
        ((continuous_neumannHelmholtzKernel_uncurry lam).aestronglyMeasurable.mul
          hw₂.aestronglyMeasurable.comp_snd)) ?_
    filter_upwards with p
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (neumannHelmholtzKernel_nonneg hlam.le p.1 p.2)]
    have hsq : 0 ≤ (|w₁ p.1| - |w₂ p.2|) ^ 2 := sq_nonneg _; rw [sub_sq, sq_abs, sq_abs] at hsq
    nlinarith [neumannHelmholtzKernel_nonneg hlam.le p.1 p.2]
  have h1 : ∫ x, w₁ x * neumannHelmholtzOp lam w₂ x ∂μ =
      ∫ x, ∫ s, w₁ x * (neumannHelmholtzKernel lam x s * w₂ s) ∂μ ∂μ :=
    integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only; rw [neumannHelmholtzOp_def, ← integral_const_mul])
  have h2 : ∫ s, neumannHelmholtzOp lam w₁ s * w₂ s ∂μ =
      ∫ s, ∫ x, w₁ x * (neumannHelmholtzKernel lam x s * w₂ s) ∂μ ∂μ :=
    integral_congr_ae (ae_of_all _ fun s ↦ by
      dsimp only; rw [neumannHelmholtzOp_def, ← integral_mul_const]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by
        dsimp only; rw [neumannHelmholtzKernel_symm lam s x]; ring))
  rw [h1, h2]; exact integral_integral_swap hjoint

/-! ### Classical ODE solution, Neumann boundary condition, and decay at infinity -/

private lemma hasDerivAt_split_combo {a b f₁ f₂ : ℝ → ℝ} {a' b' I₀ x : ℝ}
    (ha : HasDerivAt a a' x) (hb : HasDerivAt b b' x)
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) :
    HasDerivAt
      (fun y ↦ a y * (∫ s in (0 : ℝ)..y, f₁ s) + b y * (I₀ - ∫ s in (0 : ℝ)..y, f₂ s))
      (a' * (∫ s in (0 : ℝ)..x, f₁ s) + a x * f₁ x +
        (b' * (I₀ - ∫ s in (0 : ℝ)..x, f₂ s) + b x * (-f₂ x))) x :=
  (ha.mul (intervalIntegral.integral_hasDerivAt_right (hf₁.intervalIntegrable 0 x)
    (hf₁.stronglyMeasurableAtFilter volume (𝓝 x)) hf₁.continuousAt)).add
  (hb.mul ((intervalIntegral.integral_hasDerivAt_right (hf₂.intervalIntegrable 0 x)
    (hf₂.stronglyMeasurableAtFilter volume (𝓝 x)) hf₂.continuousAt).const_sub I₀))

private lemma hasDerivAt_neumannHelmholtzSplit {lam : ℝ} {w : ℝ → ℝ} (hlam : 0 < lam)
    (hw_cont : Continuous w) (I₀ x : ℝ) :
    HasDerivAt
      (fun y ↦ (sqrt lam)⁻¹ * exp (-sqrt lam * y) * (∫ s in (0 : ℝ)..y, cosh (sqrt lam * s) * w s) +
        (sqrt lam)⁻¹ * cosh (sqrt lam * y) * (I₀ - ∫ s in (0 : ℝ)..y, exp (-sqrt lam * s) * w s))
      (-exp (-sqrt lam * x) * (∫ s in (0 : ℝ)..x, cosh (sqrt lam * s) * w s) +
        sinh (sqrt lam * x) * (I₀ - ∫ s in (0 : ℝ)..x, exp (-sqrt lam * s) * w s)) x := by
  have hsq : 0 < sqrt lam := sqrt_pos.mpr hlam
  have hE : HasDerivAt (fun y ↦ (sqrt lam)⁻¹ * exp (-sqrt lam * y)) (-exp (-sqrt lam * x)) x := by
    convert (hasDerivAt_exp_const_mul (-sqrt lam) x).const_mul (sqrt lam)⁻¹ using 1
    rw [← mul_assoc, mul_neg, inv_mul_cancel₀ hsq.ne', neg_one_mul]
  have hC : HasDerivAt (fun y ↦ (sqrt lam)⁻¹ * cosh (sqrt lam * y)) (sinh (sqrt lam * x)) x := by
    convert (hasDerivAt_cosh_const_mul (sqrt lam) x).const_mul (sqrt lam)⁻¹ using 1
    rw [← mul_assoc, inv_mul_cancel₀ hsq.ne', one_mul]
  convert hasDerivAt_split_combo (I₀ := I₀) hE hC
    (by fun_prop : Continuous fun s ↦ cosh (sqrt lam * s) * w s)
    (by fun_prop : Continuous fun s ↦ exp (-sqrt lam * s) * w s) using 1; ring

/-- Classical first derivative of `neumannHelmholtzOp lam w` at `x > 0` for continuous
`w ∈ L²(0, ∞)`. -/
theorem hasDerivAt_neumannHelmholtzOp {lam x : ℝ} {w : ℝ → ℝ} (hlam : 0 < lam)
    (hw_cont : Continuous w) (hw : MemLp w 2 (volume.restrict (Ioi 0))) (hx : 0 < x) :
    HasDerivAt (neumannHelmholtzOp lam w) (neumannHelmholtzDeriv lam w x) x := by
  have hexp := integrableOn_exp_neg_mul_mul_of_memLp (sqrt_pos.mpr hlam) hw
  have hF := hasDerivAt_neumannHelmholtzSplit hlam hw_cont
    (∫ s in Ioi (0 : ℝ), exp (-sqrt lam * s) * w s) x
  rw [← integral_Ioi_eq_sub_intervalIntegral hx.le hexp, ← neumannHelmholtzDeriv_def] at hF
  refine hF.congr_of_eventuallyEq <| Filter.Eventually.mono (Ioi_mem_nhds hx) fun y hy ↦ by
    rw [neumannHelmholtzOp_eq_split hy.le
        (integrableOn_neumannHelmholtzKernel_mul_of_memLp hlam hw y),
      integral_Ioi_eq_sub_intervalIntegral hy.le hexp]

/-- Homogeneous Neumann boundary condition at `0`:
`HasDerivWithinAt (neumannHelmholtzOp lam w) 0 (Ici 0) 0` for continuous `w ∈ L²(0, ∞)`. -/
theorem hasDerivWithinAt_neumannHelmholtzOp_zero {lam : ℝ} {w : ℝ → ℝ} (hlam : 0 < lam)
    (hw_cont : Continuous w) (hw : MemLp w 2 (volume.restrict (Ioi 0))) :
    HasDerivWithinAt (neumannHelmholtzOp lam w) 0 (Ici 0) 0 := by
  have hexp := integrableOn_exp_neg_mul_mul_of_memLp (sqrt_pos.mpr hlam) hw
  have hF := hasDerivAt_neumannHelmholtzSplit hlam hw_cont
    (∫ s in Ioi (0 : ℝ), exp (-sqrt lam * s) * w s) 0
  rw [show -exp (-sqrt lam * 0) * (∫ s in (0 : ℝ)..0, cosh (sqrt lam * s) * w s) +
      sinh (sqrt lam * 0) * ((∫ s in Ioi (0 : ℝ), exp (-sqrt lam * s) * w s) -
        ∫ s in (0 : ℝ)..0, exp (-sqrt lam * s) * w s) = 0 by simp] at hF
  refine hF.hasDerivWithinAt.congr (fun y hy ↦ ?_) ?_
  · rw [neumannHelmholtzOp_eq_split hy (integrableOn_neumannHelmholtzKernel_mul_of_memLp hlam hw y),
      integral_Ioi_eq_sub_intervalIntegral hy hexp]
  · rw [neumannHelmholtzOp_eq_split le_rfl
      (integrableOn_neumannHelmholtzKernel_mul_of_memLp hlam hw 0)]; simp

/-- Classical Helmholtz ODE identity `-V'' + lam * V = w` at `x > 0` for continuous
`w ∈ L²(0, ∞)`. -/
theorem hasDerivAt_neumannHelmholtzDeriv {lam x : ℝ} {w : ℝ → ℝ} (hlam : 0 < lam)
    (hw_cont : Continuous w) (hw : MemLp w 2 (volume.restrict (Ioi 0))) (hx : 0 < x) :
    HasDerivAt (neumannHelmholtzDeriv lam w) (lam * neumannHelmholtzOp lam w x - w x) x := by
  set k := sqrt lam; have hk : 0 < k := sqrt_pos.mpr hlam
  have hexp := integrableOn_exp_neg_mul_mul_of_memLp hk hw
  have hE : HasDerivAt (fun y ↦ -exp (-k * y)) (k * exp (-k * x)) x := by
    convert (hasDerivAt_exp_const_mul (-k) x).const_mul (-1) using 1
    · ext y; simp
    · ring
  set I₀ := ∫ s in Ioi (0 : ℝ), exp (-k * s) * w s
  have hG : HasDerivAt
      (fun y ↦ -exp (-k * y) * (∫ s in (0 : ℝ)..y, cosh (k * s) * w s) +
        sinh (k * y) * (I₀ - ∫ s in (0 : ℝ)..y, exp (-k * s) * w s))
      (lam * neumannHelmholtzOp lam w x - w x) x := by
    convert hasDerivAt_split_combo (I₀ := I₀) hE (hasDerivAt_sinh_const_mul k x)
      (by fun_prop : Continuous fun s ↦ cosh (k * s) * w s)
      (by fun_prop : Continuous fun s ↦ exp (-k * s) * w s) using 1
    rw [neumannHelmholtzOp_eq_split hx.le
        (integrableOn_neumannHelmholtzKernel_mul_of_memLp hlam hw x),
      integral_Ioi_eq_sub_intervalIntegral hx.le hexp]
    have hlm : lam * k⁻¹ = k := by
      calc lam * k⁻¹ = k * k * k⁻¹ := by rw [mul_self_sqrt hlam.le]
        _ = k := by rw [mul_assoc, mul_inv_cancel₀ hk.ne', mul_one]
    have hid := exp_neg_mul_add_sinh_cosh (k * x); rw [← neg_mul] at hid
    set A := ∫ s in (0 : ℝ)..x, cosh (k * s) * w s
    set B := I₀ - ∫ s in (0 : ℝ)..x, exp (-k * s) * w s
    calc lam * (k⁻¹ * exp (-k * x) * A + k⁻¹ * cosh (k * x) * B) - w x
        = (lam * k⁻¹) * exp (-k * x) * A + (lam * k⁻¹) * cosh (k * x) * B -
          (exp (-k * x) * (sinh (k * x) + cosh (k * x))) * w x := by rw [hid, one_mul]; ring
      _ = _ := by rw [hlm]; ring
  refine hG.congr_of_eventuallyEq <| Filter.Eventually.mono (Ioi_mem_nhds hx) fun y hy ↦ by
    rw [neumannHelmholtzDeriv_def, integral_Ioi_eq_sub_intervalIntegral hy.le hexp]

private lemma tendsto_zero_of_sq_tendsto_zero {f : ℝ → ℝ}
    (hf : Tendsto (fun x ↦ f x ^ 2) atTop (𝓝 0)) : Tendsto f atTop (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  have h := (continuous_sqrt.tendsto 0).comp hf; rw [sqrt_zero] at h
  exact h.congr fun x ↦ by simp only [Function.comp_apply, sqrt_sq_eq_abs, Real.norm_eq_abs]

private lemma tendsto_integral_Ioi_atTop_zero {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0)) :
    Tendsto (fun x ↦ ∫ s in Ioi x, f s) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x ↦ (∫ s in Ioi (0 : ℝ), f s) - ∫ s in (0 : ℝ)..x, f s) atTop (𝓝 0) := by
    have ht := intervalIntegral_tendsto_integral_Ioi (0 : ℝ) hf tendsto_id
    simpa only [id_eq, sub_self] using (tendsto_const_nhds (x := ∫ s in Ioi (0 : ℝ), f s)).sub ht
  exact h1.congr' <| (eventually_ge_atTop (0 : ℝ)).mono fun _ hx ↦
    (integral_Ioi_eq_sub_intervalIntegral hx hf).symm

private lemma tendsto_exp_mul_integral_Ioi_exp_neg_mul {k : ℝ} {w : ℝ → ℝ} (hk : 0 < k)
    (hw : MemLp w 2 (volume.restrict (Ioi 0))) :
    Tendsto (fun x ↦ exp (k * x) * ∫ s in Ioi x, exp (-k * s) * w s) atTop (𝓝 0) := by
  have hw2 : IntegrableOn (fun s ↦ w s ^ 2) (Ioi 0) :=
    (memLp_two_iff_integrable_sq hw.aestronglyMeasurable).mp hw
  refine tendsto_zero_of_sq_tendsto_zero <| squeeze_zero' (Eventually.of_forall fun _ ↦ sq_nonneg _)
    ?_ (by simpa only [mul_zero] using (tendsto_integral_Ioi_atTop_zero hw2).const_mul (2 * k)⁻¹)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  have heq : (fun s : ℝ ↦ exp (-k * s) ^ 2) = fun s ↦ exp (-(2 * k) * s) :=
    funext fun s ↦ by rw [← exp_natCast_mul]; congr 1; ring
  have hcs := sq_integral_le_mul_integral_sq
    (heq.symm ▸ integrableOn_exp_mul_Ioi (a := -(2 * k)) (by linarith) x)
    (hw2.mono_set (Ioi_subset_Ioi hx))
    ((integrableOn_exp_neg_mul_mul_of_memLp hk hw).mono_set (Ioi_subset_Ioi hx))
  rw [heq, integral_exp_neg_mul_Ioi_eq (by linarith : 0 < 2 * k)] at hcs
  have hexp_c : exp (k * x) ^ 2 * exp (-(2 * k) * x) = 1 := by
    rw [← exp_natCast_mul, ← exp_add, show (2 : ℕ) * (k * x) + -(2 * k) * x = 0 by push_cast; ring,
      exp_zero]
  calc (exp (k * x) * ∫ s in Ioi x, exp (-k * s) * w s) ^ 2
      ≤ exp (k * x) ^ 2 * (exp (-(2 * k) * x) / (2 * k) * ∫ s in Ioi x, w s ^ 2) := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
    _ = (2 * k)⁻¹ * ∫ s in Ioi x, w s ^ 2 := by
        rw [show exp (k * x) ^ 2 * (exp (-(2 * k) * x) / (2 * k) * ∫ s in Ioi x, w s ^ 2) =
          (exp (k * x) ^ 2 * exp (-(2 * k) * x)) * ((2 * k)⁻¹ * ∫ s in Ioi x, w s ^ 2) by ring,
          hexp_c, one_mul]

private lemma tendsto_mul_integral_Ioi_exp_neg_mul {k : ℝ} {g w : ℝ → ℝ} (hk : 0 < k)
    (hw : MemLp w 2 (volume.restrict (Ioi 0))) (hg : ∀ x ≥ 0, |g x| ≤ exp (k * x)) :
    Tendsto (fun x ↦ g x * ∫ s in Ioi x, exp (-k * s) * w s) atTop (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_exp_mul_integral_Ioi_exp_neg_mul hk hw)))
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
  exact mul_le_mul_of_nonneg_right (hg x hx) (abs_nonneg _)

private lemma sq_integral_cosh_mul_le {k a b : ℝ} {w : ℝ → ℝ} (hk : 0 < k) (ha : 0 ≤ a)
    (hab : a ≤ b) (hw : MemLp w 2 (volume.restrict (Ioi 0))) :
    (∫ s in a..b, cosh (k * s) * w s) ^ 2 ≤
      (exp (2 * k * b) / (2 * k)) * ∫ s in Ioi a, w s ^ 2 := by
  have hw2 : IntegrableOn (fun s ↦ w s ^ 2) (Ioi 0) :=
    (memLp_two_iff_integrable_sq hw.aestronglyMeasurable).mp hw
  rw [intervalIntegral.integral_of_le hab]
  have hf2 : IntegrableOn (fun s ↦ cosh (k * s) ^ 2) (Ioc a b) :=
    ((continuous_cosh.comp (continuous_const_mul k)).pow 2).integrableOn_Ioc
  have hfg : IntegrableOn (fun s ↦ cosh (k * s) * w s) (Ioc a b) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (ha.trans hab)).mp
      (intervalIntegrable_cosh_mul_of_memLp (k := k) (ha.trans hab) hw)).mono_set
      (Ioc_subset_Ioc_left ha)
  have hcs := sq_integral_le_mul_integral_sq hf2
    (hw2.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi ha))) hfg
  have hcosh_int : ∫ s in Ioc a b, cosh (k * s) ^ 2 ≤ exp (2 * k * b) / (2 * k) := by
    have hle1 : ∫ s in Ioc a b, cosh (k * s) ^ 2 ≤ ∫ s in Ioc a b, exp (2 * k * s) :=
      setIntegral_mono_on hf2 (continuous_exp.comp (continuous_const_mul (2 * k))).integrableOn_Ioc
        measurableSet_Ioc fun s hs ↦ by
          have hc := cosh_le_exp_of_nonneg (mul_nonneg hk.le (ha.trans hs.1.le))
          have hcn := (cosh_pos (k * s)).le
          calc cosh (k * s) ^ 2 ≤ exp (k * s) ^ 2 := by gcongr
            _ = exp (2 * k * s) := by rw [← exp_natCast_mul]; congr 1; ring
    have heval : ∫ s in Ioc a b, exp (2 * k * s) =
        exp (2 * k * b) / (2 * k) - exp (2 * k * a) / (2 * k) := by
      rw [← intervalIntegral.integral_of_le hab,
        integral_exp_const_mul_interval (by linarith : 2 * k ≠ 0), sub_div]
    linarith [show 0 ≤ exp (2 * k * a) / (2 * k) by positivity]
  have hw_int : ∫ s in Ioc a b, w s ^ 2 ≤ ∫ s in Ioi a, w s ^ 2 :=
    setIntegral_mono_set (hw2.mono_set (Ioi_subset_Ioi ha))
      (ae_of_all _ fun _ ↦ sq_nonneg _) Ioc_subset_Ioi_self.eventuallySubset
  exact hcs.trans (mul_le_mul hcosh_int hw_int
    (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _) (by positivity))

private lemma tendsto_exp_neg_mul_integral_cosh_mul {k : ℝ} {w : ℝ → ℝ} (hk : 0 < k)
    (hw : MemLp w 2 (volume.restrict (Ioi 0))) :
    Tendsto (fun x ↦ exp (-k * x) * ∫ s in (0 : ℝ)..x, cosh (k * s) * w s) atTop (𝓝 0) := by
  have hw2 : IntegrableOn (fun s ↦ w s ^ 2) (Ioi 0) :=
    (memLp_two_iff_integrable_sq hw.aestronglyMeasurable).mp hw
  set W := ∫ s in Ioi (0 : ℝ), w s ^ 2
  have ht1 : Tendsto (fun x ↦ exp (-k * x) * (2 * k)⁻¹ * W) atTop (𝓝 0) := by
    have he : Tendsto (fun x ↦ exp (-k * x)) atTop (𝓝 0) :=
      tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hk))
    simpa only [zero_mul] using (he.mul_const (2 * k)⁻¹).mul_const W
  have ht2 : Tendsto (fun x ↦ (2 * k)⁻¹ * ∫ s in Ioi (x / 2), w s ^ 2) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, id_eq, mul_zero] using ((tendsto_integral_Ioi_atTop_zero hw2
      ).comp (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))).const_mul (2 * k)⁻¹
  refine tendsto_zero_of_sq_tendsto_zero <| squeeze_zero' (Eventually.of_forall fun _ ↦ sq_nonneg _)
    ?_ (by simpa only [add_zero, mul_zero] using (ht1.add ht2).const_mul 2)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  set u := exp (-k * x) * ∫ s in (0 : ℝ)..(x / 2), cosh (k * s) * w s
  set v := exp (-k * x) * ∫ s in (x / 2)..x, cosh (k * s) * w s
  have huv : exp (-k * x) * ∫ s in (0 : ℝ)..x, cosh (k * s) * w s = u + v := by
    rw [← mul_add, intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_cosh_mul_of_memLp (by linarith : (0 : ℝ) ≤ x / 2) hw)
      ((intervalIntegrable_cosh_mul_of_memLp hx hw).mono_set (by
        rw [uIcc_of_le hx, uIcc_of_le (by linarith : x / 2 ≤ x)]
        exact Icc_subset_Icc_left (by linarith)))]
  have he1 : exp (-k * x) ^ 2 * exp (2 * k * (x / 2)) = exp (-k * x) := by
    rw [← exp_natCast_mul, ← exp_add]; congr 1; push_cast; ring
  have he2 : exp (-k * x) ^ 2 * exp (2 * k * x) = 1 := by
    rw [← exp_natCast_mul, ← exp_add, show (2 : ℕ) * (-k * x) + 2 * k * x = 0 by push_cast; ring,
      exp_zero]
  have hu : u ^ 2 ≤ exp (-k * x) * (2 * k)⁻¹ * W := by
    have h := mul_le_mul_of_nonneg_left
      (sq_integral_cosh_mul_le hk le_rfl (by linarith : (0 : ℝ) ≤ x / 2) hw)
      (sq_nonneg (exp (-k * x)))
    rw [← mul_pow] at h
    rwa [show exp (-k * x) ^ 2 * (exp (2 * k * (x / 2)) / (2 * k) * W) =
      (exp (-k * x) ^ 2 * exp (2 * k * (x / 2))) * (2 * k)⁻¹ * W by ring, he1] at h
  have hv : v ^ 2 ≤ (2 * k)⁻¹ * ∫ s in Ioi (x / 2), w s ^ 2 := by
    have h := mul_le_mul_of_nonneg_left
      (sq_integral_cosh_mul_le hk (by linarith : (0 : ℝ) ≤ x / 2) (by linarith : x / 2 ≤ x) hw)
      (sq_nonneg (exp (-k * x)))
    rw [← mul_pow] at h
    rwa [show exp (-k * x) ^ 2 * (exp (2 * k * x) / (2 * k) * ∫ s in Ioi (x / 2), w s ^ 2) =
      (exp (-k * x) ^ 2 * exp (2 * k * x)) * ((2 * k)⁻¹ * ∫ s in Ioi (x / 2), w s ^ 2) by ring,
      he2, one_mul] at h
  rw [huv]; nlinarith [sq_nonneg (u - v)]

/-- Decay at infinity of `neumannHelmholtzOp lam w` for `w ∈ L²(0, ∞)`. -/
theorem tendsto_neumannHelmholtzOp_atTop {lam : ℝ} {w : ℝ → ℝ} (hlam : 0 < lam)
    (hw : MemLp w 2 (volume.restrict (Ioi 0))) :
    Tendsto (neumannHelmholtzOp lam w) atTop (𝓝 0) := by
  have hsq : 0 < sqrt lam := sqrt_pos.mpr hlam
  have ht1 : Tendsto (fun x ↦ (sqrt lam)⁻¹ * exp (-sqrt lam * x) *
      ∫ s in (0 : ℝ)..x, cosh (sqrt lam * s) * w s) atTop (𝓝 0) := by
    simpa only [mul_assoc, mul_zero] using
      (tendsto_exp_neg_mul_integral_cosh_mul hsq hw).const_mul (sqrt lam)⁻¹
  have ht2 : Tendsto (fun x ↦ (sqrt lam)⁻¹ * cosh (sqrt lam * x) *
      ∫ s in Ioi x, exp (-sqrt lam * s) * w s) atTop (𝓝 0) := by
    have h := tendsto_mul_integral_Ioi_exp_neg_mul (g := fun x ↦ cosh (sqrt lam * x)) hsq hw
      fun x hx ↦ by
        rw [abs_of_pos (cosh_pos _)]; exact cosh_le_exp_of_nonneg (mul_nonneg hsq.le hx)
    simpa only [mul_assoc, mul_zero] using h.const_mul (sqrt lam)⁻¹
  have hsum := ht1.add ht2; rw [add_zero] at hsum
  exact hsum.congr' <| (eventually_ge_atTop (0 : ℝ)).mono fun x hx ↦
    (neumannHelmholtzOp_eq_split hx
      (integrableOn_neumannHelmholtzKernel_mul_of_memLp hlam hw x)).symm

/-- Decay at infinity of `neumannHelmholtzDeriv lam w` for `w ∈ L²(0, ∞)`. -/
theorem tendsto_neumannHelmholtzDeriv_atTop {lam : ℝ} {w : ℝ → ℝ} (hlam : 0 < lam)
    (hw : MemLp w 2 (volume.restrict (Ioi 0))) :
    Tendsto (neumannHelmholtzDeriv lam w) atTop (𝓝 0) := by
  have hsq : 0 < sqrt lam := sqrt_pos.mpr hlam
  have ht1 : Tendsto (fun x ↦ -exp (-sqrt lam * x) *
      ∫ s in (0 : ℝ)..x, cosh (sqrt lam * s) * w s) atTop (𝓝 0) := by
    simpa only [neg_mul, neg_zero] using (tendsto_exp_neg_mul_integral_cosh_mul hsq hw).neg
  have ht2 := tendsto_mul_integral_Ioi_exp_neg_mul (g := fun x ↦ sinh (sqrt lam * x)) hsq hw
    fun x hx ↦ by
      rw [abs_of_nonneg (sinh_nonneg_iff.mpr (mul_nonneg hsq.le hx)), sinh_eq]
      linarith [exp_pos (-(sqrt lam * x)), exp_pos (sqrt lam * x)]
  have hsum := ht1.add ht2; rw [add_zero] at hsum
  exact hsum.congr fun x ↦ (neumannHelmholtzDeriv_def lam w x).symm

/-! ### Explicit integral estimates for the half-line kernel -/

/-- Pointwise lower bound on `[0, x₁]` for nonnegative `w ∈ L²(0, ∞)` with `w ≥ c` on `(0, x₁]`. -/
theorem neumannHelmholtzOp_ge_of_ge_on_Ioc {lam x x₁ c : ℝ} {w : ℝ → ℝ} (hlam : 0 < lam)
    (hx : 0 ≤ x) (hxx₁ : x ≤ x₁) (hw : MemLp w 2 (volume.restrict (Ioi 0)))
    (hw_nonneg : ∀ s ∈ Ioi (0 : ℝ), 0 ≤ w s) (hw_ge : ∀ s ∈ Ioc (0 : ℝ) x₁, c ≤ w s) :
    (c / lam) * (1 - exp (-sqrt lam * x₁) * cosh (sqrt lam * x)) ≤
      neumannHelmholtzOp lam w x := by
  have hint := integrableOn_neumannHelmholtzKernel_mul_of_memLp hlam hw x
  have hge1 : ∫ s in Ioc (0 : ℝ) x₁, neumannHelmholtzKernel lam x s * w s ≤
      neumannHelmholtzOp lam w x :=
    setIntegral_mono_set hint (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦
      mul_nonneg (neumannHelmholtzKernel_nonneg hlam.le x s) (hw_nonneg s hs))
      Ioc_subset_Ioi_self.eventuallySubset
  have hge2 : ∫ s in Ioc (0 : ℝ) x₁, c * neumannHelmholtzKernel lam x s ≤
      ∫ s in Ioc (0 : ℝ) x₁, neumannHelmholtzKernel lam x s * w s :=
    setIntegral_mono_on
      (((integrableOn_neumannHelmholtzKernel hlam x).mono_set Ioc_subset_Ioi_self).const_mul c)
      (hint.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc fun s hs ↦ by
        rw [mul_comm c]
        exact mul_le_mul_of_nonneg_left (hw_ge s hs) (neumannHelmholtzKernel_nonneg hlam.le x s)
  rw [integral_const_mul, ← intervalIntegral.integral_of_le (hx.trans hxx₁),
    intervalIntegral_neumannHelmholtzKernel hlam hx hxx₁] at hge2
  linarith [show (c / lam) * (1 - exp (-sqrt lam * x₁) * cosh (sqrt lam * x)) =
    c * (lam⁻¹ * (1 - exp (-sqrt lam * x₁) * cosh (sqrt lam * x))) by ring]

/-- Integrated lower bound on `[0, x₁]` retaining the exact boundary correction. -/
theorem intervalIntegral_neumannHelmholtzOp_ge {lam x₁ c : ℝ} {w : ℝ → ℝ} (hlam : 0 < lam)
    (hx₁ : 0 ≤ x₁) (hw : MemLp w 2 (volume.restrict (Ioi 0)))
    (hw_nonneg : ∀ s ∈ Ioi (0 : ℝ), 0 ≤ w s) (hw_ge : ∀ s ∈ Ioc (0 : ℝ) x₁, c ≤ w s) :
    (c / lam) * (x₁ - (1 / (2 * sqrt lam)) * (1 - exp (-2 * sqrt lam * x₁))) ≤
      ∫ x in (0 : ℝ)..x₁, neumannHelmholtzOp lam w x := by
  set k := sqrt lam; have hk : 0 < k := sqrt_pos.mpr hlam
  have hterm : IntervalIntegrable (fun x ↦ exp (-k * x₁) * cosh (k * x)) volume 0 x₁ :=
    (by fun_prop : Continuous fun x ↦ exp (-k * x₁) * cosh (k * x)).intervalIntegrable _ _
  have hint_rhs : IntervalIntegrable (neumannHelmholtzOp lam w) volume 0 x₁ :=
    ((continuousOn_neumannHelmholtzOp_of_memLp hlam hw).mono
      (by rw [uIcc_of_le hx₁]; exact Icc_subset_Ici_self)).intervalIntegrable
  have hmono := intervalIntegral.integral_mono_on hx₁
    ((intervalIntegrable_const.sub hterm).const_mul (c / lam)) hint_rhs fun x hx ↦
    neumannHelmholtzOp_ge_of_ge_on_Ioc hlam hx.1 hx.2 hw hw_nonneg hw_ge
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub intervalIntegrable_const hterm,
    intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero,
    intervalIntegral.integral_const_mul, integral_cosh_mul_interval hk.ne'] at hmono
  simp only [mul_zero, sinh_zero, sub_zero] at hmono
  have hsh := exp_neg_mul_sinh_eq (k * x₁); rw [← neg_mul] at hsh
  have hmul : exp (-k * x₁) * (sinh (k * x₁) / k) = (1 / (2 * k)) * (1 - exp (-2 * k * x₁)) := by
    rw [← mul_div_assoc, hsh, show -2 * (k * x₁) = -2 * k * x₁ by ring]; field_simp
  rwa [hmul] at hmono

/-- Simplified integrated lower bound on `[0, x₁]` for `c ≥ 0`:
`∫ x in 0..x₁, neumannHelmholtzOp lam w x ≥ (c / lam) * (x₁ - 1 / (2 * √lam))`. -/
theorem intervalIntegral_neumannHelmholtzOp_ge_sub {lam x₁ c : ℝ} {w : ℝ → ℝ} (hlam : 0 < lam)
    (hx₁ : 0 ≤ x₁) (hc : 0 ≤ c) (hw : MemLp w 2 (volume.restrict (Ioi 0)))
    (hw_nonneg : ∀ s ∈ Ioi (0 : ℝ), 0 ≤ w s) (hw_ge : ∀ s ∈ Ioc (0 : ℝ) x₁, c ≤ w s) :
    (c / lam) * (x₁ - 1 / (2 * sqrt lam)) ≤ ∫ x in (0 : ℝ)..x₁, neumannHelmholtzOp lam w x := by
  have hsq : 0 < sqrt lam := sqrt_pos.mpr hlam
  have hinner : x₁ - 1 / (2 * sqrt lam) ≤
      x₁ - (1 / (2 * sqrt lam)) * (1 - exp (-2 * sqrt lam * x₁)) := by
    linarith [show 0 < (1 / (2 * sqrt lam)) * exp (-2 * sqrt lam * x₁) by positivity]
  exact (mul_le_mul_of_nonneg_left hinner (div_nonneg hc hlam.le)).trans
    (intervalIntegral_neumannHelmholtzOp_ge hlam hx₁ hw hw_nonneg hw_ge)

/-- Pointwise upper bound on `[0, x₂]` when `0 ≤ w ≤ B` on `(0, ∞)` and `w = 0` on `(0, x₂)`. -/
theorem neumannHelmholtzOp_le_of_eq_zero_on_Ioo {lam x x₂ B : ℝ} {w : ℝ → ℝ} (hlam : 0 < lam)
    (hx : 0 ≤ x) (hxx₂ : x ≤ x₂) (hw_meas : AEStronglyMeasurable w (volume.restrict (Ioi 0)))
    (hw_nonneg : ∀ s ∈ Ioi (0 : ℝ), 0 ≤ w s) (hw_le : ∀ s ∈ Ioi (0 : ℝ), w s ≤ B)
    (hw_zero : ∀ s ∈ Ioo (0 : ℝ) x₂, w s = 0) :
    neumannHelmholtzOp lam w x ≤ (B / lam) * exp (-sqrt lam * x₂) * cosh (sqrt lam * x) := by
  set k := sqrt lam; have hk : 0 < k := sqrt_pos.mpr hlam
  have hint := integrableOn_neumannHelmholtzKernel_mul_of_bdd hlam hw_meas
    (fun s hs ↦ by rw [abs_of_nonneg (hw_nonneg s hs)]; exact hw_le s hs) x
  have hzero : ∫ s in Ioc (0 : ℝ) x₂, neumannHelmholtzKernel lam x s * w s = 0 := by
    rw [integral_Ioc_eq_integral_Ioo]
    exact setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by rw [hw_zero s hs, mul_zero]
  rw [neumannHelmholtzOp_def, ← Set.Ioc_union_Ioi_eq_Ioi (hx.trans hxx₂),
    setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint.mono_set Set.Ioc_subset_Ioi_self) (hint.mono_set (Set.Ioi_subset_Ioi (hx.trans hxx₂))),
    hzero, zero_add]
  have hdom : IntegrableOn (fun s ↦ (B * k⁻¹ * cosh (k * x)) * exp (-k * s)) (Ioi x₂) :=
    (integrableOn_exp_mul_Ioi (a := -k) (neg_lt_zero.mpr hk) x₂).const_mul _
  calc ∫ s in Ioi x₂, neumannHelmholtzKernel lam x s * w s
      ≤ ∫ s in Ioi x₂, (B * k⁻¹ * cosh (k * x)) * exp (-k * s) :=
        setIntegral_mono_on (hint.mono_set (Ioi_subset_Ioi (hx.trans hxx₂))) hdom
          measurableSet_Ioi fun s hs ↦ by
            rw [neumannHelmholtzKernel_of_le (hxx₂.trans (le_of_lt hs))]
            have hpos : 0 ≤ k⁻¹ * exp (-k * s) * cosh (k * x) := by positivity
            nlinarith [hw_le s (lt_of_le_of_lt (hx.trans hxx₂) hs)]
    _ = (B / lam) * exp (-k * x₂) * cosh (k * x) := by
        rw [integral_const_mul, integral_exp_neg_mul_Ioi_eq hk, div_eq_mul_inv, div_eq_mul_inv,
          show B * k⁻¹ * cosh (k * x) * (exp (-k * x₂) * k⁻¹) =
            B * (k⁻¹ * k⁻¹) * exp (-k * x₂) * cosh (k * x) by ring, inv_sqrt_mul_inv_sqrt hlam.le]

/-- Integrated upper bound on `[0, x₂]` when `0 ≤ w ≤ B` on `(0, ∞)` and `w = 0` on `(0, x₂)`. -/
theorem intervalIntegral_neumannHelmholtzOp_le_of_eq_zero_on_Ioo {lam x₂ B : ℝ} {w : ℝ → ℝ}
    (hlam : 0 < lam) (hx₂ : 0 ≤ x₂) (hw_meas : AEStronglyMeasurable w (volume.restrict (Ioi 0)))
    (hw_nonneg : ∀ s ∈ Ioi (0 : ℝ), 0 ≤ w s) (hw_le : ∀ s ∈ Ioi (0 : ℝ), w s ≤ B)
    (hw_zero : ∀ s ∈ Ioo (0 : ℝ) x₂, w s = 0) :
    ∫ x in (0 : ℝ)..x₂, neumannHelmholtzOp lam w x ≤ B / (2 * lam * sqrt lam) := by
  have hsq : 0 < sqrt lam := sqrt_pos.mpr hlam
  have hB : 0 ≤ B := (hw_nonneg 1 zero_lt_one).trans (hw_le 1 zero_lt_one)
  have hint_lhs : IntervalIntegrable (neumannHelmholtzOp lam w) volume 0 x₂ :=
    ((continuousOn_neumannHelmholtzOp_of_bdd hlam hw_meas
      (fun s hs ↦ by rw [abs_of_nonneg (hw_nonneg s hs)]; exact hw_le s hs)).mono
      (by rw [uIcc_of_le hx₂]; exact Icc_subset_Ici_self)).intervalIntegrable
  have hint_rhs : IntervalIntegrable
      (fun x ↦ ((B / lam) * exp (-sqrt lam * x₂)) * cosh (sqrt lam * x)) volume 0 x₂ :=
    (by fun_prop : Continuous fun x ↦
      ((B / lam) * exp (-sqrt lam * x₂)) * cosh (sqrt lam * x)).intervalIntegrable 0 x₂
  have hmono := intervalIntegral.integral_mono_on hx₂ hint_lhs hint_rhs fun x hx ↦
    neumannHelmholtzOp_le_of_eq_zero_on_Ioo hlam hx.1 hx.2 hw_meas hw_nonneg hw_le hw_zero
  rw [intervalIntegral.integral_const_mul, integral_cosh_mul_interval hsq.ne'] at hmono
  simp only [mul_zero, sinh_zero, sub_zero] at hmono
  exact hmono.trans (exp_neg_mul_sinh_div_le hlam hB)

/-- Pointwise upper bound on `[x₂, ∞)` when `0 ≤ w ≤ A` on `(0, ∞)` and `w = 0` on `(x₂, ∞)`. -/
theorem neumannHelmholtzOp_le_of_eq_zero_on_Ioi {lam x x₂ A : ℝ} {w : ℝ → ℝ} (hlam : 0 < lam)
    (hx₂ : 0 ≤ x₂) (hx₂x : x₂ ≤ x) (hw_meas : AEStronglyMeasurable w (volume.restrict (Ioi 0)))
    (hw_nonneg : ∀ s ∈ Ioi (0 : ℝ), 0 ≤ w s) (hw_le : ∀ s ∈ Ioi (0 : ℝ), w s ≤ A)
    (hw_zero : ∀ s ∈ Ioi x₂, w s = 0) :
    neumannHelmholtzOp lam w x ≤ (A / lam) * exp (-sqrt lam * x) * sinh (sqrt lam * x₂) := by
  set k := sqrt lam; have hk : 0 < k := sqrt_pos.mpr hlam
  have hint := integrableOn_neumannHelmholtzKernel_mul_of_bdd hlam hw_meas
    (fun s hs ↦ by rw [abs_of_nonneg (hw_nonneg s hs)]; exact hw_le s hs) x
  have hzero : ∫ s in Ioi x₂, neumannHelmholtzKernel lam x s * w s = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by rw [hw_zero s hs, mul_zero]
  rw [neumannHelmholtzOp_def, ← Set.Ioc_union_Ioi_eq_Ioi hx₂,
    setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint.mono_set Set.Ioc_subset_Ioi_self) (hint.mono_set (Set.Ioi_subset_Ioi hx₂)),
    hzero, add_zero]
  have hdom : IntegrableOn (fun s ↦ (A * k⁻¹ * exp (-k * x)) * cosh (k * s)) (Ioc 0 x₂) :=
    (by fun_prop : Continuous fun s ↦ cosh (k * s)).integrableOn_Ioc.const_mul _
  calc ∫ s in Ioc (0 : ℝ) x₂, neumannHelmholtzKernel lam x s * w s
      ≤ ∫ s in Ioc (0 : ℝ) x₂, (A * k⁻¹ * exp (-k * x)) * cosh (k * s) :=
        setIntegral_mono_on (hint.mono_set Ioc_subset_Ioi_self) hdom measurableSet_Ioc fun s hs ↦ by
          rw [neumannHelmholtzKernel_of_ge (hs.2.trans hx₂x)]
          have hpos : 0 ≤ k⁻¹ * exp (-k * x) * cosh (k * s) := by positivity
          nlinarith [hw_le s hs.1]
    _ = (A / lam) * exp (-k * x) * sinh (k * x₂) := by
        rw [integral_const_mul, ← intervalIntegral.integral_of_le hx₂,
          integral_cosh_mul_interval hk.ne']
        simp only [mul_zero, sinh_zero, sub_zero, div_eq_mul_inv]
        rw [show A * k⁻¹ * exp (-k * x) * (sinh (k * x₂) * k⁻¹) =
          A * (k⁻¹ * k⁻¹) * exp (-k * x) * sinh (k * x₂) by ring, inv_sqrt_mul_inv_sqrt hlam.le]

/-- Integrated tail upper bound on `(x₂, ∞)` when `0 ≤ w ≤ A` on `(0, ∞)` and `w = 0` on
`(x₂, ∞)`. -/
theorem integral_Ioi_neumannHelmholtzOp_le_of_eq_zero_on_Ioi {lam x₂ A : ℝ} {w : ℝ → ℝ}
    (hlam : 0 < lam) (hx₂ : 0 ≤ x₂) (hw_meas : AEStronglyMeasurable w (volume.restrict (Ioi 0)))
    (hw_nonneg : ∀ s ∈ Ioi (0 : ℝ), 0 ≤ w s) (hw_le : ∀ s ∈ Ioi (0 : ℝ), w s ≤ A)
    (hw_zero : ∀ s ∈ Ioi x₂, w s = 0) :
    ∫ x in Ioi x₂, neumannHelmholtzOp lam w x ≤ A / (2 * lam * sqrt lam) := by
  set k := sqrt lam; have hk : 0 < k := sqrt_pos.mpr hlam
  have hA : 0 ≤ A := (hw_nonneg 1 zero_lt_one).trans (hw_le 1 zero_lt_one)
  have hdom : IntegrableOn (fun x ↦ ((A / lam) * sinh (k * x₂)) * exp (-k * x)) (Ioi x₂) :=
    (integrableOn_exp_mul_Ioi (a := -k) (neg_lt_zero.mpr hk) x₂).const_mul _
  have hint_op : IntegrableOn (neumannHelmholtzOp lam w) (Ioi x₂) := by
    refine hdom.mono' (((continuousOn_neumannHelmholtzOp_of_bdd hlam hw_meas
      (fun s hs ↦ by rw [abs_of_nonneg (hw_nonneg s hs)]; exact hw_le s hs)).mono
      (Ioi_subset_Ici_self.trans (Ici_subset_Ici.mpr hx₂))).aestronglyMeasurable
      measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_of_nonneg (neumannHelmholtzOp_nonneg hlam hw_nonneg x)]
    linarith [neumannHelmholtzOp_le_of_eq_zero_on_Ioi hlam hx₂ (le_of_lt hx) hw_meas hw_nonneg
      hw_le hw_zero]
  have hmono : ∫ x in Ioi x₂, neumannHelmholtzOp lam w x ≤
      ((A / lam) * sinh (k * x₂)) * (exp (-k * x₂) / k) := by
    rw [← integral_exp_neg_mul_Ioi_eq hk, ← integral_const_mul]
    exact setIntegral_mono_on hint_op hdom measurableSet_Ioi fun x hx ↦ by
      linarith [neumannHelmholtzOp_le_of_eq_zero_on_Ioi hlam hx₂ (le_of_lt hx) hw_meas hw_nonneg
        hw_le hw_zero]
  rw [show ((A / lam) * sinh (k * x₂)) * (exp (-k * x₂) / k) =
    (A / lam) * exp (-k * x₂) * (sinh (k * x₂) / k) by ring] at hmono
  exact hmono.trans (exp_neg_mul_sinh_div_le hlam hA)

/-! ### 1D Elliptic Maximum Principle and Hopf Boundary-Point Lemma -/

private lemma second_deriv_nonneg_of_isLocalMin {f : ℝ → ℝ} {x₀ : ℝ}
    (hmin : IsLocalMin f x₀) (hdiff : ∀ᶠ x in 𝓝 x₀, DifferentiableAt ℝ f x)
    (hdiff2 : DifferentiableAt ℝ (deriv f) x₀) : 0 ≤ deriv (deriv f) x₀ := by
  by_contra hlt; push Not at hlt
  have hd0 : deriv f x₀ = 0 := hmin.deriv_eq_zero
  have hneg : ∀ᶠ t in 𝓝[>] (0 : ℝ), deriv f (x₀ + t) < 0 := by
    filter_upwards [hdiff2.hasDerivAt.tendsto_slope_zero_right.eventually (gt_mem_nhds hlt),
      self_mem_nhdsWithin] with t ht ht0
    simp only [smul_eq_mul, hd0, sub_zero] at ht; nlinarith [inv_pos.mpr ht0]
  have hshift : Tendsto (fun t : ℝ ↦ x₀ + t) (𝓝[>] 0) (𝓝 x₀) := by
    have h : Tendsto (fun t : ℝ ↦ x₀ + t) (𝓝 0) (𝓝 (x₀ + 0)) := tendsto_const_nhds.add tendsto_id
    rw [add_zero] at h; exact h.mono_left nhdsWithin_le_nhds
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp
    ((hshift.eventually hdiff).and ((hshift.eventually hmin).and hneg))
  have hmem : ∀ t, 0 < t → t < δ →
      DifferentiableAt ℝ f (x₀ + t) ∧ f x₀ ≤ f (x₀ + t) ∧ deriv f (x₀ + t) < 0 := fun t ht1 ht2 ↦
    hball ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht1]; exact ht2, ht1⟩
  have hcont : ContinuousOn f (Icc x₀ (x₀ + δ / 2)) := fun y hy ↦ by
    rcases hy.1.eq_or_lt with rfl | hlt_y
    · exact hdiff.self_of_nhds.continuousAt.continuousWithinAt
    · simpa [add_sub_cancel] using
        (hmem (y - x₀) (sub_pos.mpr hlt_y) (by linarith [hy.2])).1.continuousAt.continuousWithinAt
  have hdiff_Ioo : DifferentiableOn ℝ f (Ioo x₀ (x₀ + δ / 2)) := fun y hy ↦ by
    simpa [add_sub_cancel] using
      (hmem (y - x₀) (sub_pos.mpr hy.1) (by linarith [hy.2])).1.differentiableWithinAt
  obtain ⟨c, hc, hslope_c⟩ := exists_deriv_eq_slope f (by linarith) hcont hdiff_Ioo
  have hc_lt : deriv f c < 0 := by
    simpa [add_sub_cancel] using (hmem (c - x₀) (sub_pos.mpr hc.1) (by linarith [hc.2])).2.2
  linarith [div_nonneg (sub_nonneg.mpr (hmem (δ / 2) (by linarith) (by linarith)).2.1)
    (show (0 : ℝ) ≤ x₀ + δ / 2 - x₀ by linarith)]

private lemma nonneg_of_hasDerivWithinAt_Ici_of_ge {f : ℝ → ℝ} {a d : ℝ}
    (hf : HasDerivWithinAt f d (Ici a) a) (hge : ∀ᶠ x in 𝓝[>] a, f a ≤ f x) : 0 ≤ d := by
  have hslope : Tendsto (slope f a) (𝓝[>] a) (𝓝 d) := by
    have hset : Ici a \ {a} = Ioi a := by ext x; simp [lt_iff_le_and_ne]
    simpa only [hset] using hasDerivWithinAt_iff_tendsto_slope.mp hf
  refine ge_of_tendsto hslope ?_
  filter_upwards [hge, self_mem_nhdsWithin] with x hfx hxa
  rw [slope_def_field]; exact div_nonneg (sub_nonneg.mpr hfx) (sub_pos.mpr hxa).le

private lemma not_isMinOn_Icc_of_sub_exp_neg {z c : ℝ → ℝ} {a b δ x₀ : ℝ}
    (hz_diff : ∀ x ∈ Ioo a b, DifferentiableAt ℝ z x)
    (hz_diff2 : ∀ x ∈ Ioo a b, DifferentiableAt ℝ (deriv z) x)
    (hc : ∀ x ∈ Ioo a b, 0 ≤ c x)
    (hL : ∀ x ∈ Ioo a b, deriv (deriv z) x - c x * z x ≤ 0)
    (hδ : 0 < δ) (hx₀ : x₀ ∈ Ioo a b) (hzx₀ : z x₀ < 0)
    (hmin : IsMinOn (fun x ↦ z x - δ * exp (x - a)) (Icc a b) x₀) : False := by
  let v : ℝ → ℝ := fun x ↦ z x - δ * exp (x - a)
  have hφ_d : ∀ y, HasDerivAt (fun x ↦ exp (x - a)) (exp (y - a)) y := fun y ↦ by
    simpa [one_mul] using hasDerivAt_exp_mul_sub 1 a y
  have hdv_has : HasDerivAt (deriv v) (deriv (deriv z) x₀ - δ * exp (x₀ - a)) x₀ :=
    ((hz_diff2 x₀ hx₀).hasDerivAt.sub ((hφ_d x₀).const_mul δ)).congr_of_eventuallyEq <|
      Filter.Eventually.mono (isOpen_Ioo.mem_nhds hx₀) fun y hy ↦
        ((hz_diff y hy).hasDerivAt.sub ((hφ_d y).const_mul δ)).deriv
  have hv_diff : ∀ᶠ y in 𝓝 x₀, DifferentiableAt ℝ v y :=
    Filter.Eventually.mono (isOpen_Ioo.mem_nhds hx₀) fun y hy ↦
      (hz_diff y hy).sub ((hφ_d y).differentiableAt.const_mul δ)
  have hdd_nn : 0 ≤ deriv (deriv z) x₀ - δ * exp (x₀ - a) := by
    rw [← hdv_has.deriv]
    exact second_deriv_nonneg_of_isLocalMin
      (hmin.isLocalMin (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hx₀) Ioo_subset_Icc_self))
      hv_diff hdv_has.differentiableAt
  nlinarith [hL x₀ hx₀, exp_pos (x₀ - a), mul_nonpos_of_nonneg_of_nonpos (hc x₀ hx₀) hzx₀.le]

/-- Bounded-interval weak elliptic maximum principle in 1D: if `z` is continuous on `[a, b]`,
twice differentiable on `(a, b)`, satisfies `z'' - c * z ≤ 0` with `c ≥ 0`, and `z a, z b ≥ 0`,
then `z ≥ 0` on `[a, b]`. -/
theorem nonneg_on_Icc_of_deriv_deriv_sub_mul_nonpos {z c : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hz_cont : ContinuousOn z (Icc a b))
    (hz_diff : ∀ x ∈ Ioo a b, DifferentiableAt ℝ z x)
    (hz_diff2 : ∀ x ∈ Ioo a b, DifferentiableAt ℝ (deriv z) x)
    (hc : ∀ x ∈ Ioo a b, 0 ≤ c x)
    (hL : ∀ x ∈ Ioo a b, deriv (deriv z) x - c x * z x ≤ 0)
    (ha : 0 ≤ z a) (hb : 0 ≤ z b) : ∀ x ∈ Icc a b, 0 ≤ z x := by
  rcases hab.eq_or_lt with rfl | hab_lt
  · intro x hx; rwa [le_antisymm hx.2 hx.1]
  suffices hε : ∀ ε > 0, ∀ x ∈ Icc a b, -ε * exp (b - a) ≤ z x by
    intro x hx; by_contra hlt; push Not at hlt
    have h := hε ((-z x) / (2 * exp (b - a))) (div_pos (neg_pos.mpr hlt) (by positivity)) x hx
    have hne : exp (b - a) ≠ 0 := (exp_pos _).ne'
    have hsimp : -(-z x / (2 * exp (b - a))) * exp (b - a) = z x / 2 := by field_simp
    linarith
  intro ε hε
  let v : ℝ → ℝ := fun x ↦ z x - ε * exp (x - a)
  obtain ⟨x₀, hx₀, hx₀_min⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab)
    (hz_cont.sub (by fun_prop : Continuous fun x ↦ ε * exp (x - a)).continuousOn)
  have hv_bound : -ε * exp (b - a) ≤ v x₀ := by
    by_contra hlt; push Not at hlt
    have hxa : x₀ ≠ a := fun h ↦ by
      rw [h] at hlt; have : v a = z a - ε * exp 0 := by simp [v]
      nlinarith [exp_le_exp.mpr (show (0 : ℝ) ≤ b - a by linarith)]
    have hxb : x₀ ≠ b := fun h ↦ by
      rw [h] at hlt; have : v b = z b - ε * exp (b - a) := rfl; linarith
    have hx₀_Ioo : x₀ ∈ Ioo a b := ⟨lt_of_le_of_ne hx₀.1 hxa.symm, lt_of_le_of_ne hx₀.2 hxb⟩
    have hzx₀ : z x₀ < 0 := by
      have : v x₀ = z x₀ - ε * exp (x₀ - a) := rfl
      nlinarith [exp_lt_exp.mpr (show x₀ - a < b - a by linarith [hx₀_Ioo.2])]
    exact not_isMinOn_Icc_of_sub_exp_neg hz_diff hz_diff2 hc hL hε hx₀_Ioo hzx₀ hx₀_min
  intro x hx
  have hle : v x₀ ≤ v x := hx₀_min hx; have : v x = z x - ε * exp (x - a) := rfl
  linarith [mul_pos hε (exp_pos (x - a))]

/-- 1D Hopf boundary-point lemma at the left endpoint `a`: if `z` satisfies `z'' - c * z ≤ 0` on
`(a, b)` with `0 ≤ c ≤ M`, `z a = 0`, `∃ x₀ ∈ [a, b], 0 < z x₀`, and
`HasDerivWithinAt z d (Ici a) a`, then `0 < d`. -/
theorem pos_of_hasDerivWithinAt_Ici_of_deriv_deriv_sub_mul_nonpos {z c : ℝ → ℝ} {a b d M : ℝ}
    (hz_cont : ContinuousOn z (Icc a b))
    (hz_diff : ∀ x ∈ Ioo a b, DifferentiableAt ℝ z x)
    (hz_diff2 : ∀ x ∈ Ioo a b, DifferentiableAt ℝ (deriv z) x)
    (hc_nonneg : ∀ x ∈ Ioo a b, 0 ≤ c x) (hc_le : ∀ x ∈ Ioo a b, c x ≤ M)
    (hL : ∀ x ∈ Ioo a b, deriv (deriv z) x - c x * z x ≤ 0)
    (ha : z a = 0) (hpos : ∃ x₀ ∈ Icc a b, 0 < z x₀)
    (hd : HasDerivWithinAt z d (Ici a) a) : 0 < d := by
  obtain ⟨x₀, hx₀, hzx₀⟩ := hpos
  have hax₀ : a < x₀ := lt_of_le_of_ne hx₀.1 (fun h ↦ by rw [← h] at hzx₀; linarith)
  set α : ℝ := sqrt (max M 0) + 1
  have hα_pos : 0 < α := by positivity
  have hα_sq : M < α ^ 2 := by
    nlinarith [sq_sqrt (le_max_right M 0), sqrt_nonneg (max M 0), le_max_left M 0]
  let ψ : ℝ → ℝ := fun x ↦ exp (α * (x - a)) - 1
  have hψ_x₀_pos : 0 < ψ x₀ :=
    sub_pos.mpr (one_lt_exp_iff.mpr (mul_pos hα_pos (sub_pos.mpr hax₀)))
  set ε : ℝ := z x₀ / ψ x₀
  have hε_pos : 0 < ε := div_pos hzx₀ hψ_x₀_pos
  let w : ℝ → ℝ := fun x ↦ z x - ε * ψ x
  have hψ_d1 : ∀ y, HasDerivAt ψ (α * exp (α * (y - a))) y := fun y ↦
    (hasDerivAt_exp_mul_sub α a y).sub_const 1
  have hψ_d2 : ∀ y, HasDerivAt (fun x ↦ α * exp (α * (x - a))) (α ^ 2 * exp (α * (y - a))) y :=
    fun y ↦ by convert (hasDerivAt_exp_mul_sub α a y).const_mul α using 1; ring
  have hsub : Ioo a x₀ ⊆ Ioo a b := Ioo_subset_Ioo_right hx₀.2
  have hddw : ∀ x ∈ Ioo a x₀,
      HasDerivAt (deriv w) (deriv (deriv z) x - ε * (α ^ 2 * exp (α * (x - a)))) x := fun x hx ↦
    ((hz_diff2 x (hsub hx)).hasDerivAt.sub ((hψ_d2 x).const_mul ε)).congr_of_eventuallyEq <|
      Filter.Eventually.mono (isOpen_Ioo.mem_nhds hx) fun y hy ↦
        ((hz_diff y (hsub hy)).hasDerivAt.sub ((hψ_d1 y).const_mul ε)).deriv
  have hw_nn : ∀ x ∈ Icc a x₀, 0 ≤ w x :=
    nonneg_on_Icc_of_deriv_deriv_sub_mul_nonpos hax₀.le
      ((hz_cont.mono (Icc_subset_Icc_right hx₀.2)).sub
        (by fun_prop : Continuous fun x ↦ ε * ψ x).continuousOn)
      (fun x hx ↦ (hz_diff x (hsub hx)).sub ((hψ_d1 x).differentiableAt.const_mul ε))
      (fun x hx ↦ (hddw x hx).differentiableAt) (fun x hx ↦ hc_nonneg x (hsub hx))
      (fun x hx ↦ by
        rw [(hddw x hx).deriv]
        have hψ_ell : 0 ≤ α ^ 2 * exp (α * (x - a)) - c x * ψ x := by
          rw [show α ^ 2 * exp (α * (x - a)) - c x * ψ x =
            (α ^ 2 - c x) * exp (α * (x - a)) + c x by dsimp only [ψ]; ring]
          nlinarith [hc_le x (hsub hx), hc_nonneg x (hsub hx), exp_pos (α * (x - a))]
        rw [show deriv (deriv z) x - ε * (α ^ 2 * exp (α * (x - a))) - c x * w x =
          (deriv (deriv z) x - c x * z x) - ε * (α ^ 2 * exp (α * (x - a)) - c x * ψ x) by
            dsimp only [w]; ring]
        nlinarith [hL x (hsub hx)])
      (by simp [w, ψ, ha]) (by dsimp only [w, ε]; rw [div_mul_cancel₀ _ hψ_x₀_pos.ne', sub_self])
  have hw_deriv : HasDerivWithinAt w (d - ε * α) (Ici a) a := by
    have h1 := ((hψ_d1 a).const_mul ε).hasDerivWithinAt (s := Ici a)
    rw [show ε * (α * exp (α * (a - a))) = ε * α by simp] at h1; exact hd.sub h1
  have hwa : w a = 0 := by simp [w, ψ, ha]
  have hw_ge : ∀ᶠ x in 𝓝[>] a, w a ≤ w x :=
    Filter.Eventually.mono (Ioo_mem_nhdsGT hax₀) fun x hx ↦ hwa ▸ hw_nn x ⟨hx.1.le, hx.2.le⟩
  nlinarith [nonneg_of_hasDerivWithinAt_Ici_of_ge hw_deriv hw_ge, mul_pos hε_pos hα_pos]

/-- 1D Hopf boundary-point lemma at the right endpoint `b`: if `z` satisfies `z'' - c * z ≤ 0` on
`(a, b)` with `0 ≤ c ≤ M`, `z b = 0`, `∃ x₀ ∈ [a, b], 0 < z x₀`, and
`HasDerivWithinAt z d (Iic b) b`, then `d < 0`. -/
theorem neg_of_hasDerivWithinAt_Iic_of_deriv_deriv_sub_mul_nonpos {z c : ℝ → ℝ} {a b d M : ℝ}
    (hz_cont : ContinuousOn z (Icc a b))
    (hz_diff : ∀ x ∈ Ioo a b, DifferentiableAt ℝ z x)
    (hz_diff2 : ∀ x ∈ Ioo a b, DifferentiableAt ℝ (deriv z) x)
    (hc_nonneg : ∀ x ∈ Ioo a b, 0 ≤ c x) (hc_le : ∀ x ∈ Ioo a b, c x ≤ M)
    (hL : ∀ x ∈ Ioo a b, deriv (deriv z) x - c x * z x ≤ 0)
    (hb : z b = 0) (hpos : ∃ x₀ ∈ Icc a b, 0 < z x₀)
    (hd : HasDerivWithinAt z d (Iic b) b) : d < 0 := by
  let zr : ℝ → ℝ := fun t ↦ z (-t); let cr : ℝ → ℝ := fun t ↦ c (-t)
  have hneg : ∀ t ∈ Ioo (-b) (-a), -t ∈ Ioo a b := fun t ht ↦
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hdzr : ∀ t ∈ Ioo (-b) (-a), HasDerivAt zr (-deriv z (-t)) t := fun t ht ↦ by
    simpa [zr, Function.comp_def] using
      (hz_diff (-t) (hneg t ht)).hasDerivAt.comp t (hasDerivAt_neg t)
  have hddzr : ∀ t ∈ Ioo (-b) (-a), HasDerivAt (deriv zr) (deriv (deriv z) (-t)) t := fun t ht ↦ by
    have h1 : HasDerivAt (fun s ↦ -deriv z (-s)) (deriv (deriv z) (-t)) t := by
      convert ((hz_diff2 (-t) (hneg t ht)).hasDerivAt.comp t (hasDerivAt_neg t)).const_mul (-1)
        using 1
      · ext s; simp
      · ring
    exact h1.congr_of_eventuallyEq <|
      Filter.Eventually.mono (isOpen_Ioo.mem_nhds ht) fun s hs ↦ (hdzr s hs).deriv
  have hd_rev : HasDerivWithinAt zr (-d) (Ici (-b)) (-b) := by
    have hd' : HasDerivWithinAt z d (Iic b) (-(-b)) := by simpa only [neg_neg] using hd
    simpa [zr, Function.comp_def] using hd'.comp (-b) (hasDerivAt_neg (-b)).hasDerivWithinAt
      (fun t ht ↦ by change -t ≤ b; linarith [mem_Ici.mp ht])
  obtain ⟨x₀, hx₀, hzx₀⟩ := hpos
  linarith [pos_of_hasDerivWithinAt_Ici_of_deriv_deriv_sub_mul_nonpos (z := zr) (c := cr)
    (hz_cont.comp continuous_neg.continuousOn fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    (fun t ht ↦ (hdzr t ht).differentiableAt) (fun t ht ↦ (hddzr t ht).differentiableAt)
    (fun t ht ↦ hc_nonneg (-t) (hneg t ht)) (fun t ht ↦ hc_le (-t) (hneg t ht))
    (fun t ht ↦ by rw [(hddzr t ht).deriv]; exact hL (-t) (hneg t ht))
    (by simp [zr, hb]) ⟨-x₀, ⟨by linarith [hx₀.2], by linarith [hx₀.1]⟩, by simpa [zr] using hzx₀⟩
    hd_rev]

/-- Bounded-interval strong elliptic maximum principle in 1D: if `z` satisfies `z'' - c * z ≤ 0`
on `(a, b)` with `0 ≤ c ≤ M`, `z a, z b ≥ 0`, and `z x₀ = 0` for some `x₀ ∈ (a, b)`, then
`z = 0` on `[a, b]`. -/
theorem eq_zero_on_Icc_of_deriv_deriv_sub_mul_nonpos_of_exists_Ioo_eq_zero {z c : ℝ → ℝ}
    {a b M : ℝ} (hab : a < b) (hz_cont : ContinuousOn z (Icc a b))
    (hz_diff : ∀ x ∈ Ioo a b, DifferentiableAt ℝ z x)
    (hz_diff2 : ∀ x ∈ Ioo a b, DifferentiableAt ℝ (deriv z) x)
    (hc_nonneg : ∀ x ∈ Ioo a b, 0 ≤ c x) (hc_le : ∀ x ∈ Ioo a b, c x ≤ M)
    (hL : ∀ x ∈ Ioo a b, deriv (deriv z) x - c x * z x ≤ 0)
    (ha : 0 ≤ z a) (hb : 0 ≤ z b) (hzero : ∃ x₀ ∈ Ioo a b, z x₀ = 0) :
    ∀ x ∈ Icc a b, z x = 0 := by
  have hnn := nonneg_on_Icc_of_deriv_deriv_sub_mul_nonpos hab.le hz_cont hz_diff hz_diff2
    hc_nonneg hL ha hb
  obtain ⟨x₀, hx₀, hzx₀⟩ := hzero
  have hmin : IsLocalMin z x₀ := Filter.Eventually.mono (isOpen_Ioo.mem_nhds hx₀) fun y hy ↦ by
    rw [hzx₀]; exact hnn y (Ioo_subset_Icc_self hy)
  have hd0 : HasDerivAt z 0 x₀ := by rw [← hmin.deriv_eq_zero]; exact (hz_diff x₀ hx₀).hasDerivAt
  intro y hy; by_contra hne
  have hzy_pos : 0 < z y := lt_of_le_of_ne (hnn y hy) (Ne.symm hne)
  rcases lt_trichotomy y x₀ with hlt | rfl | hgt
  · have hsub : Ioo y x₀ ⊆ Ioo a b := Ioo_subset_Ioo hy.1 hx₀.2.le
    linarith [neg_of_hasDerivWithinAt_Iic_of_deriv_deriv_sub_mul_nonpos
      (hz_cont.mono (Icc_subset_Icc hy.1 hx₀.2.le)) (fun x hx ↦ hz_diff x (hsub hx))
      (fun x hx ↦ hz_diff2 x (hsub hx)) (fun x hx ↦ hc_nonneg x (hsub hx))
      (fun x hx ↦ hc_le x (hsub hx)) (fun x hx ↦ hL x (hsub hx))
      hzx₀ ⟨y, left_mem_Icc.mpr hlt.le, hzy_pos⟩ hd0.hasDerivWithinAt]
  · linarith
  · have hsub : Ioo x₀ y ⊆ Ioo a b := Ioo_subset_Ioo hx₀.1.le hy.2
    linarith [pos_of_hasDerivWithinAt_Ici_of_deriv_deriv_sub_mul_nonpos
      (hz_cont.mono (Icc_subset_Icc hx₀.1.le hy.2)) (fun x hx ↦ hz_diff x (hsub hx))
      (fun x hx ↦ hz_diff2 x (hsub hx)) (fun x hx ↦ hc_nonneg x (hsub hx))
      (fun x hx ↦ hc_le x (hsub hx)) (fun x hx ↦ hL x (hsub hx))
      hzx₀ ⟨y, right_mem_Icc.mpr hgt.le, hzy_pos⟩ hd0.hasDerivWithinAt]

/-- Half-line Neumann weak elliptic maximum principle in 1D: if `z` is continuous on `[a, ∞)`,
`HasDerivWithinAt z d (Ici a) a` with `d ≤ 0`, `z'' - c * z ≤ 0` with `c ≥ 0` on `(a, ∞)`, and
`∀ ε > 0, ∀ᶠ x in atTop, -ε ≤ z x`, then `z ≥ 0` on `[a, ∞)`. -/
theorem nonneg_on_Ici_of_deriv_deriv_sub_mul_nonpos {z c : ℝ → ℝ} {a d : ℝ}
    (hz_cont : ContinuousOn z (Ici a))
    (hz_deriv_a : HasDerivWithinAt z d (Ici a) a) (hd : d ≤ 0)
    (hz_diff : ∀ x ∈ Ioi a, DifferentiableAt ℝ z x)
    (hz_diff2 : ∀ x ∈ Ioi a, DifferentiableAt ℝ (deriv z) x)
    (hc_nonneg : ∀ x ∈ Ioi a, 0 ≤ c x)
    (hL : ∀ x ∈ Ioi a, deriv (deriv z) x - c x * z x ≤ 0)
    (hlim : ∀ ε > 0, ∀ᶠ x in atTop, -ε ≤ z x) : ∀ x ∈ Ici a, 0 ≤ z x := by
  intro x₁ hx₁; by_contra hlt; push Not at hlt
  set ε : ℝ := (-z x₁) / 2
  have hε_pos : 0 < ε := by dsimp only [ε]; linarith
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp (hlim ε hε_pos)
  set R : ℝ := max R₀ (x₁ + 1)
  have hRa : a < R := lt_of_le_of_lt hx₁ (lt_of_lt_of_le (by linarith) (le_max_right _ _))
  have hx₁R : x₁ ≤ R := (le_of_lt (by linarith : x₁ < x₁ + 1)).trans (le_max_right _ _)
  have hzR : -ε ≤ z R := hR₀ R (le_max_left _ _)
  set δ : ℝ := ε / (2 * exp (R - a))
  have hδ_pos : 0 < δ := by positivity
  let w : ℝ → ℝ := fun x ↦ z x - δ * exp (x - a)
  obtain ⟨x₀, hx₀, hx₀_min⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hRa.le)
    ((hz_cont.mono Icc_subset_Ici_self).sub
      (by fun_prop : Continuous fun x ↦ δ * exp (x - a)).continuousOn)
  have hφ_le_R : ∀ x ∈ Icc a R, δ * exp (x - a) ≤ ε / 2 := fun x hx ↦ by
    have hne : exp (R - a) ≠ 0 := (exp_pos _).ne'
    have h2 : δ * exp (R - a) = ε / 2 := by dsimp only [δ]; field_simp
    nlinarith [exp_le_exp.mpr (show x - a ≤ R - a by linarith [hx.2])]
  have hw_x₀_lt : w x₀ < -2 * ε := by
    have hle : w x₀ ≤ w x₁ := hx₀_min ⟨hx₁, hx₁R⟩
    have : w x₁ = z x₁ - δ * exp (x₁ - a) := rfl
    have : z x₁ = -2 * ε := by dsimp only [ε]; ring
    linarith [mul_pos hδ_pos (exp_pos (x₁ - a))]
  have hx₀_ne_R : x₀ ≠ R := fun h ↦ by
    rw [h] at hw_x₀_lt; have : w R = z R - δ * exp (R - a) := rfl
    linarith [hφ_le_R R (right_mem_Icc.mpr hRa.le)]
  have hx₀_ne_a : x₀ ≠ a := fun h ↦ by
    have hφ_a : HasDerivAt (fun x ↦ exp (x - a)) (exp (a - a)) a := by
      simpa [one_mul] using hasDerivAt_exp_mul_sub 1 a a
    have hw_da : HasDerivWithinAt w (d - δ) (Ici a) a := by
      have h1 := (hφ_a.const_mul δ).hasDerivWithinAt (s := Ici a)
      rw [show δ * exp (a - a) = δ by simp] at h1; exact hz_deriv_a.sub h1
    have hge : ∀ᶠ x in 𝓝[>] a, w a ≤ w x :=
      Filter.Eventually.mono (Ioo_mem_nhdsGT hRa) fun x hx ↦ by
        rw [← h]; exact hx₀_min ⟨hx.1.le, hx.2.le⟩
    linarith [nonneg_of_hasDerivWithinAt_Ici_of_ge hw_da hge]
  have hx₀_Ioo : x₀ ∈ Ioo a R := ⟨lt_of_le_of_ne hx₀.1 hx₀_ne_a.symm, lt_of_le_of_ne hx₀.2 hx₀_ne_R⟩
  have hzx₀ : z x₀ < 0 := by
    have : w x₀ = z x₀ - δ * exp (x₀ - a) := rfl; linarith [hφ_le_R x₀ hx₀]
  exact not_isMinOn_Icc_of_sub_exp_neg (fun x hx ↦ hz_diff x hx.1) (fun x hx ↦ hz_diff2 x hx.1)
    (fun x hx ↦ hc_nonneg x hx.1) (fun x hx ↦ hL x hx.1) hδ_pos hx₀_Ioo hzx₀ hx₀_min

/-- Specialization of `nonneg_on_Ici_of_deriv_deriv_sub_mul_nonpos` to `Tendsto z atTop (𝓝 0)`. -/
theorem nonneg_on_Ici_of_tendsto_zero {z c : ℝ → ℝ} {a d : ℝ}
    (hz_cont : ContinuousOn z (Ici a))
    (hz_deriv_a : HasDerivWithinAt z d (Ici a) a) (hd : d ≤ 0)
    (hz_diff : ∀ x ∈ Ioi a, DifferentiableAt ℝ z x)
    (hz_diff2 : ∀ x ∈ Ioi a, DifferentiableAt ℝ (deriv z) x)
    (hc_nonneg : ∀ x ∈ Ioi a, 0 ≤ c x)
    (hL : ∀ x ∈ Ioi a, deriv (deriv z) x - c x * z x ≤ 0)
    (htend : Tendsto z atTop (𝓝 0)) : ∀ x ∈ Ici a, 0 ≤ z x :=
  nonneg_on_Ici_of_deriv_deriv_sub_mul_nonpos hz_cont hz_deriv_a hd hz_diff hz_diff2 hc_nonneg hL
    fun _ hε ↦ (htend.eventually (Ioi_mem_nhds (neg_lt_zero.mpr hε))).mono fun _ hx ↦ hx.le

/-- Half-line Neumann strong elliptic maximum principle in 1D: if `z` satisfies the half-line
Neumann weak maximum principle hypotheses with `c` locally bounded above on `(a, ∞)` and
`z x₀ = 0` for some `x₀ ≥ a` (including `x₀ = a`), then `z = 0` on `[a, ∞)`. -/
theorem eq_zero_on_Ici_of_deriv_deriv_sub_mul_nonpos_of_exists_eq_zero {z c : ℝ → ℝ} {a d : ℝ}
    (hz_cont : ContinuousOn z (Ici a))
    (hz_deriv_a : HasDerivWithinAt z d (Ici a) a) (hd : d ≤ 0)
    (hz_diff : ∀ x ∈ Ioi a, DifferentiableAt ℝ z x)
    (hz_diff2 : ∀ x ∈ Ioi a, DifferentiableAt ℝ (deriv z) x)
    (hc_nonneg : ∀ x ∈ Ioi a, 0 ≤ c x)
    (hc_locbdd : ∀ b > a, ∃ M, ∀ x ∈ Ioo a b, c x ≤ M)
    (hL : ∀ x ∈ Ioi a, deriv (deriv z) x - c x * z x ≤ 0)
    (hlim : ∀ ε > 0, ∀ᶠ x in atTop, -ε ≤ z x)
    (hzero : ∃ x₀ ∈ Ici a, z x₀ = 0) : ∀ x ∈ Ici a, z x = 0 := by
  have hnn := nonneg_on_Ici_of_deriv_deriv_sub_mul_nonpos hz_cont hz_deriv_a hd hz_diff hz_diff2
    hc_nonneg hL hlim
  obtain ⟨x₀, hx₀, hzx₀⟩ := hzero
  intro y hy; by_contra hne
  have hzy_pos : 0 < z y := lt_of_le_of_ne (hnn y hy) (Ne.symm hne)
  set b : ℝ := max x₀ y + 1
  have hab : a < b := lt_of_le_of_lt (hx₀.trans (le_max_left x₀ y)) (by linarith)
  obtain ⟨M, hM⟩ := hc_locbdd b hab
  have hy_Icc : y ∈ Icc a b := ⟨hy, (le_max_right x₀ y).trans (by linarith)⟩
  rcases hx₀.eq_or_lt with rfl | hx₀_gt
  · linarith [pos_of_hasDerivWithinAt_Ici_of_deriv_deriv_sub_mul_nonpos
      (hz_cont.mono Icc_subset_Ici_self) (fun x hx ↦ hz_diff x hx.1)
      (fun x hx ↦ hz_diff2 x hx.1) (fun x hx ↦ hc_nonneg x hx.1) hM
      (fun x hx ↦ hL x hx.1) hzx₀ ⟨y, hy_Icc, hzy_pos⟩ hz_deriv_a]
  · have hx₀_Ioo : x₀ ∈ Ioo a b := ⟨hx₀_gt, lt_of_le_of_lt (le_max_left x₀ y) (by linarith)⟩
    linarith [eq_zero_on_Icc_of_deriv_deriv_sub_mul_nonpos_of_exists_Ioo_eq_zero hab
      (hz_cont.mono Icc_subset_Ici_self) (fun x hx ↦ hz_diff x hx.1)
      (fun x hx ↦ hz_diff2 x hx.1) (fun x hx ↦ hc_nonneg x hx.1) hM
      (fun x hx ↦ hL x hx.1) (hnn a le_rfl) (hnn b hab.le) ⟨x₀, hx₀_Ioo, hzx₀⟩ y hy_Icc]

/-! ### Concrete non-vacuity witnesses -/

/-- Concrete evaluation witness for `lam = 1` and `w(s) = exp(-s)`:
`neumannHelmholtzOp 1 (fun s ↦ exp (-s)) 0 = 1 / 2`. -/
theorem neumannHelmholtzOp_one_exp_neg_zero :
    neumannHelmholtzOp 1 (fun s ↦ exp (-s)) 0 = 1 / 2 := by
  rw [neumannHelmholtzOp_def]
  have hcongr : ∫ s in Ioi (0 : ℝ), neumannHelmholtzKernel 1 0 s * exp (-s) =
      ∫ s in Ioi (0 : ℝ), exp (-(2 : ℝ) * s) :=
    setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ by
      rw [neumannHelmholtzKernel_of_le hs.le]
      simp only [sqrt_one, inv_one, one_mul, mul_zero, cosh_zero, mul_one, ← exp_add]
      congr 1; ring
  rw [hcongr, integral_exp_neg_mul_Ioi_eq (by norm_num : (0 : ℝ) < 2)]; norm_num

/-- Non-vacuity witness showing `exp(-s)` lies in `L²(0, ∞)` and produces a strictly positive
Helmholtz resolvent value at `0`. -/
theorem exists_memLp_neumannHelmholtzOp_pos :
    ∃ w : ℝ → ℝ, Continuous w ∧ MemLp w 2 (volume.restrict (Ioi 0)) ∧
      0 < neumannHelmholtzOp 1 w 0 :=
  ⟨fun s ↦ exp (-s), by fun_prop, by simpa using memLp_exp_neg_mul_Ioi (k := 1) zero_lt_one,
    by rw [neumannHelmholtzOp_one_exp_neg_zero]; norm_num⟩

/-- Concrete non-vacuity witness for the 1D Hopf boundary-point lemma on `[0, 1]` using
`z(x) = sinh x` (`z'' - z = 0`, `z(0) = 0`, `z(1) > 0`, `z'(0) = 1 > 0`). -/
theorem hasDerivWithinAt_sinh_zero_pos_witness :
    HasDerivWithinAt Real.sinh 1 (Ici 0) 0 ∧ (0 : ℝ) < 1 :=
  ⟨by simpa [cosh_zero] using (hasDerivAt_sinh 0).hasDerivWithinAt (s := Ici 0), zero_lt_one⟩

end TauCeti.PDE
