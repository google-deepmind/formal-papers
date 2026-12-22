module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Probability.Moments.SubGaussian
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Conditional.Basic
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.LowDimension

/-!
# Gaussian Unimodality, Prékopa--Leindler, Anderson's Inequality, and Šidák's Inequality

This module establishes foundational geometric and Gaussian concentration inequalities:

1. **One-dimensional Gaussian unimodality**: symmetric intervals around the origin maximize
   Gaussian probability mass among all translates
   (`ProbabilityTheory.measureReal_abs_le_gaussianReal_le_zero`,
   `ProbabilityTheory.measureReal_abs_lt_gaussianReal_le`,
   `ProbabilityTheory.measureReal_abs_sub_le_gaussianReal_le`,
   `ProbabilityTheory.measureReal_abs_sub_lt_gaussianReal_le`).
2. **Brunn--Minkowski and Prékopa--Leindler inequalities**: one-dimensional Brunn--Minkowski on
   compact sets (`MeasureTheory.volume_add_ge_of_isCompact`), one-dimensional Prékopa--Leindler
   (`MeasureTheory.prekopaLeindler_one_dim`), and finite-dimensional Prékopa--Leindler on
   `Fin d → ℝ` (`MeasureTheory.prekopaLeindler_fin`).
3. **Anderson's inequality**: for symmetric convex measurable `K`, centered Gaussians satisfy
   `γ(K + y) ≤ γ(K + θ • y) ≤ γ(K)` for `θ ∈ [-1, 1]`
   (`ProbabilityTheory.anderson_stdGaussian_smul_le`, `ProbabilityTheory.anderson_stdGaussian`,
   `ProbabilityTheory.anderson_multivariateGaussian_smul_le`,
   `ProbabilityTheory.anderson_multivariateGaussian`), and countable sup-norm comparison for
   independent centered Gaussian processes (`ProbabilityTheory.anderson_gaussian_process_sup_le`).
4. **Šidák's inequality**: via Gaussian conditioning and unimodal Anderson comparison, rectangular
   probability mass under any centered multivariate Gaussian dominates the product of coordinate
   marginal probabilities (`ProbabilityTheory.sidak_multivariateGaussian`).

## Main declarations

- `ProbabilityTheory.measureReal_abs_le_gaussianReal_le_zero`,
  `ProbabilityTheory.measureReal_abs_lt_gaussianReal_le`,
  `ProbabilityTheory.measureReal_abs_sub_le_gaussianReal_le`,
  `ProbabilityTheory.measureReal_abs_sub_lt_gaussianReal_le`: one-dimensional Gaussian unimodality
  for closed and open symmetric intervals.
- `MeasureTheory.volume_add_ge_of_isCompact`, `MeasureTheory.prekopaLeindler_one_dim`,
  `MeasureTheory.prekopaLeindler_fin`: one-dimensional Brunn--Minkowski and finite-dimensional
  Prékopa--Leindler inequalities.
- `ProbabilityTheory.anderson_stdGaussian_smul_le`, `ProbabilityTheory.anderson_stdGaussian`,
  `ProbabilityTheory.anderson_multivariateGaussian_smul_le`,
  `ProbabilityTheory.anderson_multivariateGaussian`,
  `ProbabilityTheory.anderson_gaussian_process_sup_le`: Anderson's inequality for standard,
  multivariate, and countable Gaussian processes.
- `ProbabilityTheory.sidak_multivariateGaussian`: Šidák's rectangular correlation inequality for
  centered multivariate Gaussians.

## References

* Marco Carfagnini, *A note on small probabilities for spherical random fields at a critical
  regime*, arXiv:2508.08562 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Set Filter Real
open scoped BigOperators ENNReal NNReal Pointwise ProbabilityTheory RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 1. One-Dimensional Gaussian Unimodality -/

section GaussianUnimodality

private lemma gaussianReal_Icc_real_eq_integral {μ a b : ℝ} {v : ℝ≥0} (hv : v ≠ 0) (hab : a ≤ b) :
    (gaussianReal μ v).real (Set.Icc a b) = ∫ x in a..b, gaussianPDFReal μ v x := by
  rw [Measure.real, gaussianReal_apply_eq_integral μ hv, ENNReal.toReal_ofReal (setIntegral_nonneg
    measurableSet_Icc fun x _ ↦ gaussianPDFReal_nonneg μ v x),
    ← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le hab]

private lemma intervalIntegral_exp_neg_sq_shift_le {c r μ : ℝ} (hc : 0 < c) (hr : 0 ≤ r)
    (hμ : 0 ≤ μ) :
    ∫ y in (-r - μ)..(r - μ), Real.exp (-c * y ^ 2) ≤ ∫ y in (-r)..r, Real.exp (-c * y ^ 2) := by
  let g : ℝ → ℝ := fun y ↦ Real.exp (-c * y ^ 2); have hg : Continuous g := by fun_prop
  have hle_c {a b : ℝ} (hab : a ≤ b) (hsq : ∀ y ∈ Icc a b, r ^ 2 ≤ y ^ 2) :
      ∫ y in a..b, g y ≤ (b - a) * g r := by
    dsimp only [g]
    exact (intervalIntegral.integral_mono_on (g := fun _ ↦ Real.exp (-c * r ^ 2)) hab
      (hg.intervalIntegrable _ _) intervalIntegrable_const
      fun y hy ↦ Real.exp_le_exp.mpr (by nlinarith [hsq y hy])).trans_eq
      (by rw [intervalIntegral.integral_const, smul_eq_mul])
  have hge_c {a b : ℝ} (hab : a ≤ b) (hsq : ∀ y ∈ Icc a b, y ^ 2 ≤ r ^ 2) :
      (b - a) * g r ≤ ∫ y in a..b, g y := by
    dsimp only [g]; rw [← smul_eq_mul, ← intervalIntegral.integral_const]
    exact intervalIntegral.integral_mono_on hab intervalIntegrable_const (hg.intervalIntegrable _ _)
      fun y hy ↦ Real.exp_le_exp.mpr (by nlinarith [hsq y hy])
  rcases le_or_gt (2 * r) μ with hfar | hnear
  · exact (hle_c (by linarith) fun y hy ↦ by nlinarith [hy.2, hfar, hr]).trans
      ((by ring : (r - μ - (-r - μ)) * g r = (r - -r) * g r).le.trans
        (hge_c (by linarith) fun y hy ↦ by nlinarith [hy.1, hy.2]))
  · rw [← intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable (-r - μ) (-r))
        (hg.intervalIntegrable (-r) (r - μ)), ← intervalIntegral.integral_add_adjacent_intervals
        (hg.intervalIntegrable (-r) (r - μ)) (hg.intervalIntegrable (r - μ) r)]
    have h1 := hle_c (a := -r - μ) (b := -r) (by linarith) fun y hy ↦ by nlinarith [hy.1, hy.2, hr]
    have h2 := hge_c (a := r - μ) (b := r) (by linarith) fun y hy ↦ by nlinarith [hy.1, hy.2, hnear]
    linarith [show (-r - (-r - μ)) * g r = (r - (r - μ)) * g r by ring]

private lemma intervalIntegral_gaussianPDFReal_Icc_le {μ r : ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    (hr : 0 ≤ r) :
    ∫ x in (-r)..r, gaussianPDFReal μ v x ≤ ∫ x in (-r)..r, gaussianPDFReal 0 v x := by
  have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hcomp (m : ℝ) : ∫ x in (-r)..r, gaussianPDFReal m v x =
      (√(2 * π * v))⁻¹ * ∫ y in (-r - m)..(r - m), Real.exp (-(2 * (v : ℝ))⁻¹ * y ^ 2) := by
    rw [show (fun x ↦ gaussianPDFReal m v x) = fun x ↦ (√(2 * π * v))⁻¹ *
        Real.exp (-(2 * (v : ℝ))⁻¹ * (x - m) ^ 2) by
      ext x; simp only [gaussianPDFReal_def]; congr 2; ring, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_right (fun y ↦ Real.exp (-(2 * (v : ℝ))⁻¹ * y ^ 2)) m]
  rw [hcomp μ, hcomp 0, sub_zero, sub_zero]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rcases le_total 0 μ with hμ | hμ
  · exact intervalIntegral_exp_neg_sq_shift_le (by positivity) hr hμ
  · have h1 := intervalIntegral.integral_comp_neg (a := -r - μ) (b := r - μ)
      (f := fun y : ℝ ↦ Real.exp (-(2 * (v : ℝ))⁻¹ * y ^ 2)); simp only [neg_sq] at h1
    rw [show ∫ y in (-r - μ)..(r - μ), Real.exp (-(2 * (v : ℝ))⁻¹ * y ^ 2) =
        ∫ y in (-r - (-μ))..(r - (-μ)), Real.exp (-(2 * (v : ℝ))⁻¹ * y ^ 2) by
      convert h1 using 2 <;> ring]
    exact intervalIntegral_exp_neg_sq_shift_le (by positivity) hr (neg_nonneg.mpr hμ)

private lemma gaussianReal_zero_var_symm_le {P : ℝ → Prop} (h0 : P 0)
    (hm : MeasurableSet {x : ℝ | P x}) (μ : ℝ) :
    (gaussianReal μ 0).real {x | P x} ≤ (gaussianReal 0 0).real {x | P x} := by
  rw [gaussianReal_zero_var, gaussianReal_zero_var, Measure.real, Measure.real,
    Measure.dirac_apply' _ hm, Measure.dirac_apply' _ hm]; by_cases hμ : P μ <;> simp [hμ, h0]

/-- **One-dimensional Gaussian unimodality (closed symmetric intervals)**: for any mean `μ : ℝ`,
variance `v : ℝ≥0`, and radius `r : ℝ`, `(gaussianReal μ v).real {x | |x| ≤ r}` is maximized at
`μ = 0`. -/
theorem measureReal_abs_le_gaussianReal_le_zero (μ : ℝ) (v : ℝ≥0) (r : ℝ) :
    (gaussianReal μ v).real {x : ℝ | |x| ≤ r} ≤ (gaussianReal 0 v).real {x : ℝ | |x| ≤ r} := by
  rcases lt_or_ge r 0 with hr | hr
  · simp [show {x : ℝ | |x| ≤ r} = ∅ by ext x; simp [not_le.mpr (hr.trans_le (abs_nonneg x))]]
  by_cases hv : v = 0
  · subst hv; exact gaussianReal_zero_var_symm_le (by simp [hr])
      (measurableSet_le measurable_norm measurable_const) μ
  · rw [show {x : ℝ | |x| ≤ r} = Set.Icc (-r) r by ext x; simp [abs_le],
      gaussianReal_Icc_real_eq_integral hv (by linarith),
      gaussianReal_Icc_real_eq_integral hv (by linarith)]
    exact intervalIntegral_gaussianPDFReal_Icc_le hv hr

/-- **One-dimensional Gaussian unimodality (open symmetric intervals)**: for any mean `μ : ℝ`,
variance `v : ℝ≥0`, and radius `r : ℝ`, `(gaussianReal μ v).real {x | |x| < r}` is maximized at
`μ = 0`. -/
theorem measureReal_abs_lt_gaussianReal_le (μ : ℝ) (v : ℝ≥0) (r : ℝ) :
    (gaussianReal μ v).real {x : ℝ | |x| < r} ≤ (gaussianReal 0 v).real {x : ℝ | |x| < r} := by
  rcases le_or_gt r 0 with hr | hr
  · simp [show {x : ℝ | |x| < r} = ∅ by ext x; simp [not_lt.mpr (hr.trans (abs_nonneg x))]]
  by_cases hv : v = 0
  · subst hv; exact gaussianReal_zero_var_symm_le (by simp [hr])
      (measurableSet_lt measurable_norm measurable_const) μ
  · have hopen (m : ℝ) : (gaussianReal m v).real {x : ℝ | |x| < r} =
        (gaussianReal m v).real {x : ℝ | |x| ≤ r} := by
      have : NullSingletonClass (gaussianReal m v) := nullSingletonClass_gaussianReal hv
      rw [show {x : ℝ | |x| < r} = Set.Ioo (-r) r by ext x; simp [abs_lt],
        show {x : ℝ | |x| ≤ r} = Set.Icc (-r) r by ext x; simp [abs_le],
        Measure.real, Measure.real, measure_congr Ioo_ae_eq_Icc]
    rw [hopen μ, hopen 0]; exact measureReal_abs_le_gaussianReal_le_zero μ v r

private lemma measureReal_sub_shift_gaussianReal_eq (μ : ℝ) (v : ℝ≥0) {S : Set ℝ}
    (hS : MeasurableSet S) :
    (gaussianReal 0 v).real {x : ℝ | x - μ ∈ S} = (gaussianReal (-μ) v).real S := by
  have hmap : (gaussianReal 0 v).map (fun x ↦ x - μ) = gaussianReal (-μ) v := by
    simpa using gaussianReal_map_sub_const μ (μ := 0) (v := v)
  rw [show {x : ℝ | x - μ ∈ S} = (fun x ↦ x - μ) ⁻¹' S from rfl, Measure.real,
    ← Measure.map_apply (by fun_prop) hS, hmap]; rfl

/-- **Shift-form one-dimensional Gaussian unimodality (closed balls)**: centering a symmetric
closed interval at `0` rather than `μ` increases its probability under `gaussianReal 0 v`. -/
theorem measureReal_abs_sub_le_gaussianReal_le (μ : ℝ) (v : ℝ≥0) (r : ℝ) :
    (gaussianReal 0 v).real {x : ℝ | |x - μ| ≤ r} ≤ (gaussianReal 0 v).real {x : ℝ | |x| ≤ r} := by
  simp only [← Real.norm_eq_abs]
  rw [show {x : ℝ | ‖x - μ‖ ≤ r} = {x : ℝ | x - μ ∈ {a : ℝ | ‖a‖ ≤ r}} from rfl,
    measureReal_sub_shift_gaussianReal_eq μ v (measurableSet_le measurable_norm measurable_const)]
  simp only [Real.norm_eq_abs]; exact measureReal_abs_le_gaussianReal_le_zero (-μ) v r

/-- **Shift-form one-dimensional Gaussian unimodality (open balls)**: centering a symmetric
open interval at `0` rather than `μ` increases its probability under `gaussianReal 0 v`. -/
theorem measureReal_abs_sub_lt_gaussianReal_le (μ : ℝ) (v : ℝ≥0) (r : ℝ) :
    (gaussianReal 0 v).real {x : ℝ | |x - μ| < r} ≤ (gaussianReal 0 v).real {x : ℝ | |x| < r} := by
  simp only [← Real.norm_eq_abs]
  rw [show {x : ℝ | ‖x - μ‖ < r} = {x : ℝ | x - μ ∈ {a : ℝ | ‖a‖ < r}} from rfl,
    measureReal_sub_shift_gaussianReal_eq μ v (measurableSet_lt measurable_norm measurable_const)]
  simp only [Real.norm_eq_abs]; exact measureReal_abs_lt_gaussianReal_le (-μ) v r

end GaussianUnimodality

end ProbabilityTheory

/-! ### 2. One-Dimensional Brunn--Minkowski and Finite-Dimensional Prékopa--Leindler -/

namespace MeasureTheory

section PrekopaLeindler

/-- **One-dimensional Brunn--Minkowski inequality for compact sets**: for any nonempty compact
sets `A, B ⊆ ℝ`, `volume A + volume B ≤ volume (A + B)`. -/
theorem volume_add_ge_of_isCompact {A B : Set ℝ} (hA : IsCompact A) (hAne : A.Nonempty)
    (hB : IsCompact B) (hBne : B.Nonempty) : volume A + volume B ≤ volume (A + B) := by
  let a := sSup A; let b := sInf B
  let A' := (fun x ↦ x + (-a)) '' A; let B' := (fun x ↦ x + (-b)) '' B
  have hshift (S : Set ℝ) (c : ℝ) : volume ((fun x ↦ x + (-c)) '' S) = volume S := by
    rw [show (fun x ↦ x + (-c)) '' S = (fun x ↦ x + c) ⁻¹' S by
      ext x; exact ⟨by rintro ⟨u, hu, rfl⟩; simpa using hu, fun hx ↦ ⟨x + c, hx, by ring⟩⟩,
      measure_preimage_add_right]
  have hAB'pre : A' + B' = (fun x ↦ x + (a + b)) ⁻¹' (A + B) := by
    ext z; simp only [Set.mem_add, A', B', mem_image, mem_preimage]
    exact ⟨by rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨u, hu, v, hv, by ring⟩,
      by rintro ⟨u, hu, v, hv, hzv⟩; exact ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, by linarith⟩⟩
  have hunion : A' ∪ B' ⊆ A' + B' := by
    rintro x (hx | hx)
    · exact ⟨x, hx, 0, ⟨b, hB.sInf_mem hBne, by ring⟩, add_zero x⟩
    · exact ⟨0, ⟨a, hA.sSup_mem hAne, by ring⟩, x, hx, zero_add x⟩
  have hinter : volume (A' ∩ B') = 0 := le_antisymm ((measure_mono (t := ({0} : Set ℝ))
    (by rintro x ⟨⟨u, hu, rfl⟩, ⟨v, hv, hvu⟩⟩; rw [mem_singleton_iff]
        linarith [le_csSup hA.bddAbove hu, csInf_le hB.bddBelow hv])).trans (by simp)) bot_le
  have hadd := measure_union_add_inter (μ := volume) A'
    (hB.image (continuous_id'.add (continuous_const (y := -b)))).measurableSet
  change volume (A' ∪ B') + volume (A' ∩ B') = volume A' + volume B' at hadd
  rw [hinter, add_zero, hshift A a, hshift B b] at hadd
  rw [← measure_preimage_add_right volume (a + b) (A + B), ← hAB'pre]
  exact hadd ▸ measure_mono hunion

private lemma volume_smul_pos_real {c : ℝ} (hc : 0 < c) (S : Set ℝ) :
    volume ((fun x ↦ c * x) '' S) = ENNReal.ofReal c * volume S := by
  have himg : (fun x ↦ c * x) '' S = (fun x ↦ c⁻¹ * x) ⁻¹' S := by
    ext x; simp only [mem_image, mem_preimage]
    exact ⟨by rintro ⟨u, hu, rfl⟩; rwa [show c⁻¹ * (c * u) = u by field_simp [hc.ne']],
      fun hx ↦ ⟨c⁻¹ * x, hx, by field_simp [hc.ne']⟩⟩
  rw [himg, Real.volume_preimage_mul_left (inv_ne_zero hc.ne')]; simp [abs_of_pos hc]

private lemma prekopaLeindler_one_dim_of_bdd {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    {f g h : ℝ → ℝ} (hf_meas : Measurable f) (hg_meas : Measurable g) (hh_meas : Measurable h)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x) (hh0 : ∀ x, 0 ≤ h x)
    (hf_int : Integrable f) (hg_int : Integrable g) (hh_int : Integrable h)
    {M : ℝ} (hfM : ∀ x, f x ≤ M) (hgM : ∀ x, g x ≤ M)
    (hf_pos : 0 < ∫ x, f x) (hg_pos : 0 < ∫ x, g x)
    (hpt : ∀ x y : ℝ, f x ^ lam * g y ^ (1 - lam) ≤ h (lam * x + (1 - lam) * y)) :
    (∫ x, f x) ^ lam * (∫ y, g y) ^ (1 - lam) ≤ ∫ z, h z := by
  have h1lam : 0 < 1 - lam := sub_pos.mpr hlam1; let A₀ := sSup (range f); let B₀ := sSup (range g)
  have hFbdd : BddAbove (range f) := ⟨M, by rintro _ ⟨x, rfl⟩; exact hfM x⟩
  have hGbdd : BddAbove (range g) := ⟨M, by rintro _ ⟨x, rfl⟩; exact hgM x⟩
  have hsup_pos {φ : ℝ → ℝ} (hφb : BddAbove (range φ)) (hφp : 0 < ∫ x, φ x) :
      0 < sSup (range φ) := by
    by_contra! hle; linarith [integral_nonpos_of_ae (μ := volume)
      (.of_forall fun x ↦ (le_csSup hφb (mem_range_self x)).trans hle)]
  have hA0_pos := hsup_pos hFbdd hf_pos; have hB0_pos := hsup_pos hGbdd hg_pos
  let C₀ := A₀ ^ lam * B₀ ^ (1 - lam)
  have hC0_pos : 0 < C₀ := mul_pos (Real.rpow_pos_of_pos hA0_pos _) (Real.rpow_pos_of_pos hB0_pos _)
  let f₁ := fun x ↦ f x / A₀; let g₁ := fun x ↦ g x / B₀; let h₁ := fun x ↦ h x / C₀
  have hf₁0 (x : ℝ) : 0 ≤ f₁ x := div_nonneg (hf0 x) hA0_pos.le
  have hg₁0 (x : ℝ) : 0 ≤ g₁ x := div_nonneg (hg0 x) hB0_pos.le
  have hh₁0 (x : ℝ) : 0 ≤ h₁ x := div_nonneg (hh0 x) hC0_pos.le
  have hpt₁ (x y : ℝ) : f₁ x ^ lam * g₁ y ^ (1 - lam) ≤ h₁ (lam * x + (1 - lam) * y) := by
    dsimp [f₁, g₁, h₁, C₀]; rw [Real.div_rpow (hf0 x) hA0_pos.le, Real.div_rpow (hg0 y) hB0_pos.le,
      div_mul_div_comm]; exact div_le_div_of_nonneg_right (hpt x y) hC0_pos.le
  have hlevel : ∀ t ∈ Ioo (0 : ℝ) 1, ENNReal.ofReal lam * volume {x | t < f₁ x} +
      ENNReal.ofReal (1 - lam) * volume {y | t < g₁ y} ≤ volume {z | t < h₁ z} := fun t ht ↦ by
    have ht_pos : 0 < t := ht.1
    have hex_gt {φ : ℝ → ℝ} {S₀ : ℝ} (hS0 : 0 < S₀) (hS_eq : S₀ = sSup (range φ)) :
        {x | t < φ x / S₀}.Nonempty := by
      obtain ⟨_, ⟨x₀, rfl⟩, hx₀⟩ := exists_lt_of_lt_csSup (range_nonempty φ)
        (by rw [← hS_eq]; nlinarith [ht.2] : t * S₀ < sSup (range φ))
      exact ⟨x₀, (lt_div_iff₀ hS0).mpr hx₀⟩
    obtain ⟨x₀, hx₀⟩ := hex_gt hA0_pos rfl; obtain ⟨y₀, hy₀⟩ := hex_gt hB0_pos rfl
    have hlevel_fin {φ : ℝ → ℝ} (hφm : Measurable φ) (hφ0 : ∀ x, 0 ≤ φ x) (hφi : Integrable φ) :
        volume {x | t < φ x} ≠ ⊤ := fun htop ↦ by
      have hmk := mul_meas_ge_le_lintegral₀ (μ := volume) hφm.ennreal_ofReal.aemeasurable
        (ENNReal.ofReal t)
      have hle : volume {x | t < φ x} ≤ volume {x | ENNReal.ofReal t ≤ ENNReal.ofReal (φ x)} :=
        measure_mono fun _ (hx : t < φ _) ↦ ENNReal.ofReal_le_ofReal hx.le
      rw [htop, top_le_iff] at hle
      rw [hle, ENNReal.mul_top (ENNReal.ofReal_pos.mpr ht_pos).ne'] at hmk
      exact ((hasFiniteIntegral_iff_ofReal (.of_forall hφ0)).mp hφi.hasFiniteIntegral).ne
        (top_le_iff.mp hmk)
    have hpair_compact {K₁ K₂ : Set ℝ} (hK₁U : K₁ ⊆ {x | t < f₁ x}) (hK₁c : IsCompact K₁)
        (hK₂V : K₂ ⊆ {y | t < g₁ y}) (hK₂c : IsCompact K₂) :
        ENNReal.ofReal lam * volume K₁ + ENNReal.ofReal (1 - lam) * volume K₂ ≤
          volume {z | t < h₁ z} := by
      have hsum_sub : (fun x ↦ lam * x) '' insert x₀ K₁ +
          (fun y ↦ (1 - lam) * y) '' insert y₀ K₂ ⊆ {z | t < h₁ z} := by
        rintro z ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
        refine (lt_of_eq_of_lt ?_ (mul_lt_mul''
          (Real.rpow_lt_rpow ht_pos.le ((insert_subset hx₀ hK₁U) hx) hlam0)
          (Real.rpow_lt_rpow ht_pos.le ((insert_subset hy₀ hK₂V) hy) h1lam)
          (Real.rpow_nonneg ht_pos.le _) (Real.rpow_nonneg ht_pos.le _))).trans_le (hpt₁ x y)
        rw [← Real.rpow_add ht_pos, add_sub_cancel, Real.rpow_one]
      have hbm := volume_add_ge_of_isCompact
        ((hK₁c.insert x₀).image (continuous_id'.const_mul lam)) ((insert_nonempty x₀ K₁).image _)
        ((hK₂c.insert y₀).image (continuous_id'.const_mul (1 - lam)))
        ((insert_nonempty y₀ K₂).image _)
      rw [volume_smul_pos_real hlam0, volume_smul_pos_real h1lam] at hbm
      exact (add_le_add (mul_le_mul_of_nonneg_left (measure_mono (subset_insert x₀ K₁)) zero_le)
        (mul_le_mul_of_nonneg_left (measure_mono (subset_insert y₀ K₂)) zero_le)).trans
        (hbm.trans (measure_mono hsum_sub))
    have hadd_iSup {a : ℝ≥0∞} {P : Prop} {f : P → ℝ≥0∞} {b : ℝ≥0∞}
        (ha : a ≤ b) (hf : ∀ h : P, a + f h ≤ b) : a + ⨆ h : P, f h ≤ b := by
      by_cases h : P <;> simp [h, ha, hf]
    have hstep1 {K₁ : Set ℝ} (hK₁U : K₁ ⊆ {x | t < f₁ x}) (hK₁c : IsCompact K₁) :
        ENNReal.ofReal lam * volume K₁ + ENNReal.ofReal (1 - lam) * volume {y | t < g₁ y} ≤
          volume {z | t < h₁ z} := by
      have ha0 := (le_add_right le_rfl).trans
        (hpair_compact hK₁U hK₁c (Set.singleton_subset_iff.mpr hy₀) isCompact_singleton)
      rw [(measurableSet_lt measurable_const
        (hg_meas.div_const _)).measure_eq_iSup_isCompact_of_ne_top
        (hlevel_fin (hg_meas.div_const B₀) hg₁0 (hg_int.div_const B₀))]
      simp_rw [ENNReal.mul_iSup, ENNReal.add_iSup]
      exact iSup_le fun _ ↦ hadd_iSup ha0 fun hK₂U ↦ hadd_iSup ha0 fun hK₂c ↦
        hpair_compact hK₁U hK₁c hK₂U hK₂c
    have hb0 := (le_add_left le_rfl).trans
      (hstep1 (Set.singleton_subset_iff.mpr hx₀) isCompact_singleton)
    rw [(measurableSet_lt measurable_const
      (hf_meas.div_const _)).measure_eq_iSup_isCompact_of_ne_top
      (hlevel_fin (hf_meas.div_const A₀) hf₁0 (hf_int.div_const A₀))]
    simp_rw [ENNReal.mul_iSup, ENNReal.iSup_add]; refine iSup_le fun _ ↦ ?_
    rw [add_comm]; refine hadd_iSup hb0 fun hK₁U ↦ hadd_iSup hb0 fun hK₁c ↦ ?_
    rw [add_comm]; exact hstep1 hK₁U hK₁c
  have hlc_bdd {φ : ℝ → ℝ} (hφm : Measurable φ) (hφ0 : ∀ x, 0 ≤ φ x) (hφ1 : ∀ x, φ x ≤ 1) :
      ∫⁻ x, ENNReal.ofReal (φ x) = ∫⁻ t in Ioo (0 : ℝ) 1, volume {x | t < φ x} := by
    rw [lintegral_eq_lintegral_meas_lt volume (.of_forall hφ0) hφm.aemeasurable,
      show Ioi (0 : ℝ) = Ioo (0 : ℝ) 1 ∪ Ici (1 : ℝ) by
        ext t; exact ⟨fun ht ↦ (lt_or_ge t 1).imp (fun h1 ↦ ⟨ht, h1⟩) id,
          fun h ↦ h.elim (fun h1 ↦ h1.1) (fun h2 ↦ zero_lt_one.trans_le h2)⟩,
      lintegral_union measurableSet_Ici (disjoint_left.mpr fun _ (h1 : _ ∈ Ioo 0 1)
        (h2 : _ ∈ Ici 1) ↦ not_lt.mpr h2 h1.2), setLIntegral_eq_zero measurableSet_Ici fun t ht ↦ by
        simp [show {x | t < φ x} = ∅ by ext x; simp [not_lt.mpr ((hφ1 x).trans ht)]], add_zero]
  have hmeas_lt (φ : ℝ → ℝ) : Measurable (fun t : ℝ ↦ volume {x | t < φ x}) :=
    Antitone.measurable fun _ _ hle ↦ measure_mono fun _ (hx : _ < φ _) ↦ lt_of_le_of_lt hle hx
  have hlint_ineq : ENNReal.ofReal lam * (∫⁻ x, ENNReal.ofReal (f₁ x)) +
      ENNReal.ofReal (1 - lam) * (∫⁻ y, ENNReal.ofReal (g₁ y)) ≤ ∫⁻ z, ENNReal.ofReal (h₁ z) := by
    rw [hlc_bdd (hf_meas.div_const A₀) hf₁0
        (fun x ↦ (div_le_one hA0_pos).mpr (le_csSup hFbdd ⟨x, rfl⟩)),
      hlc_bdd (hg_meas.div_const B₀) hg₁0
        (fun y ↦ (div_le_one hB0_pos).mpr (le_csSup hGbdd ⟨y, rfl⟩)),
      ← lintegral_const_mul _ (hmeas_lt f₁), ← lintegral_const_mul _ (hmeas_lt g₁),
      ← lintegral_add_left ((hmeas_lt f₁).const_mul _)]
    refine (setLIntegral_mono' measurableSet_Ioo fun t ht ↦ hlevel t ht).trans ?_
    rw [lintegral_eq_lintegral_meas_lt volume (.of_forall hh₁0)
      (hh_meas.div_const C₀).aemeasurable]; exact lintegral_mono_set Ioo_subset_Ioi_self
  rw [← ofReal_integral_eq_lintegral_ofReal (hf_int.div_const A₀) (.of_forall hf₁0),
    ← ofReal_integral_eq_lintegral_ofReal (hg_int.div_const B₀) (.of_forall hg₁0),
    ← ofReal_integral_eq_lintegral_ofReal (hh_int.div_const C₀) (.of_forall hh₁0),
    ← ENNReal.ofReal_mul hlam0.le, ← ENNReal.ofReal_mul h1lam.le,
    ← ENNReal.ofReal_add (mul_nonneg hlam0.le (integral_nonneg (f := f₁) hf₁0))
      (mul_nonneg h1lam.le (integral_nonneg (f := g₁) hg₁0)),
    ENNReal.ofReal_le_ofReal_iff (integral_nonneg (f := h₁) hh₁0)] at hlint_ineq
  have hamgm := (Real.geom_mean_le_arith_mean2_weighted hlam0.le h1lam.le
    (integral_nonneg (f := f₁) hf₁0) (integral_nonneg (f := g₁) hg₁0) (by ring)).trans hlint_ineq
  simp only [f₁, g₁, h₁, integral_div] at hamgm
  rwa [Real.div_rpow (integral_nonneg (f := f) hf0) hA0_pos.le,
    Real.div_rpow (integral_nonneg (f := g) hg0) hB0_pos.le, div_mul_div_comm,
    div_le_div_iff_of_pos_right hC0_pos] at hamgm

private lemma prekopaLeindler_of_trunc {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    {f g h : α → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x) (hh0 : ∀ x, 0 ≤ h x)
    (hf_int : Integrable f μ) (hg_int : Integrable g μ) (f_n g_n : ℕ → α → ℝ)
    (hf_m : ∀ n, AEStronglyMeasurable (f_n n) μ) (hg_m : ∀ n, AEStronglyMeasurable (g_n n) μ)
    (hf_nn : ∀ n x, 0 ≤ f_n n x) (hg_nn : ∀ n x, 0 ≤ g_n n x)
    (hf_le : ∀ n x, f_n n x ≤ f x) (hg_le : ∀ n x, g_n n x ≤ g x)
    (hf_lim : ∀ x, Tendsto (fun n ↦ f_n n x) atTop (𝓝 (f x)))
    (hg_lim : ∀ x, Tendsto (fun n ↦ g_n n x) atTop (𝓝 (g x)))
    (hstep : ∀ n, 0 < ∫ x, f_n n x ∂μ → 0 < ∫ x, g_n n x ∂μ →
      (∫ x, f_n n x ∂μ) ^ lam * (∫ y, g_n n y ∂μ) ^ (1 - lam) ≤ ∫ z, h z ∂μ) :
    (∫ x, f x ∂μ) ^ lam * (∫ y, g y ∂μ) ^ (1 - lam) ≤ ∫ z, h z ∂μ := by
  have h1lam : 0 < 1 - lam := sub_pos.mpr hlam1
  rcases eq_or_lt_of_le (integral_nonneg (f := f) hf0) with hf_zero | hf_pos
  · rw [← hf_zero, Real.zero_rpow hlam0.ne', zero_mul]; exact integral_nonneg (f := h) hh0
  rcases eq_or_lt_of_le (integral_nonneg (f := g) hg0) with hg_zero | hg_pos
  · rw [← hg_zero, Real.zero_rpow h1lam.ne', mul_zero]; exact integral_nonneg (f := h) hh0
  have hfn_tend := tendsto_integral_of_dominated_convergence f hf_m hf_int
    (fun n ↦ .of_forall fun x ↦ by rw [Real.norm_of_nonneg (hf_nn n x)]; exact hf_le n x)
    (.of_forall hf_lim)
  have hgn_tend := tendsto_integral_of_dominated_convergence g hg_m hg_int
    (fun n ↦ .of_forall fun x ↦ by rw [Real.norm_of_nonneg (hg_nn n x)]; exact hg_le n x)
    (.of_forall hg_lim)
  refine le_of_tendsto ((hfn_tend.rpow_const (Or.inl hf_pos.ne')).mul
    (hgn_tend.rpow_const (Or.inl hg_pos.ne'))) ?_
  filter_upwards [hfn_tend.eventually (Ioi_mem_nhds hf_pos),
    hgn_tend.eventually (Ioi_mem_nhds hg_pos)] with n hfn_pos hgn_pos
  exact hstep n hfn_pos hgn_pos

/-- **One-dimensional Prékopa--Leindler inequality**: for `0 < lam < 1` and measurable
nonnegative integrable functions `f, g, h : ℝ → ℝ` satisfying
`f x ^ lam * g y ^ (1 - lam) ≤ h (lam * x + (1 - lam) * y)` everywhere,
`(∫ x, f x) ^ lam * (∫ y, g y) ^ (1 - lam) ≤ ∫ z, h z`. -/
theorem prekopaLeindler_one_dim {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    {f g h : ℝ → ℝ} (hf_meas : Measurable f) (hg_meas : Measurable g) (hh_meas : Measurable h)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x) (hh0 : ∀ x, 0 ≤ h x)
    (hf_int : Integrable f) (hg_int : Integrable g) (hh_int : Integrable h)
    (hpt : ∀ x y : ℝ, f x ^ lam * g y ^ (1 - lam) ≤ h (lam * x + (1 - lam) * y)) :
    (∫ x, f x) ^ lam * (∫ y, g y) ^ (1 - lam) ≤ ∫ z, h z := by
  have h1lam : 0 < 1 - lam := sub_pos.mpr hlam1
  let trunc (n : ℕ) (φ : ℝ → ℝ) (x : ℝ) : ℝ := min (φ x) ((n : ℝ) + 1)
  have hlim {φ : ℝ → ℝ} (x : ℝ) : Tendsto (fun n ↦ trunc n φ x) atTop (𝓝 (φ x)) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop ⌈φ x⌉₊] with n hn
      simpa [trunc] using min_eq_left ((Nat.le_ceil (φ x)).trans
        (by exact_mod_cast Nat.le_succ_of_le hn : (⌈φ x⌉₊ : ℝ) ≤ (n : ℝ) + 1)))
  have hint_min {φ : ℝ → ℝ} (hφm : Measurable φ) (hφ0 : ∀ x, 0 ≤ φ x) (hφi : Integrable φ) (n : ℕ) :
      Integrable (trunc n φ) :=
    hφi.mono' (hφm.min (measurable_const : Measurable fun _ : ℝ ↦ (n : ℝ) + 1)).aestronglyMeasurable
      (.of_forall fun x ↦ by
        dsimp [trunc]
        rw [abs_of_nonneg (a := min (φ x) ((n : ℝ) + 1)) (le_min (hφ0 x) (by positivity))]
        exact min_le_left _ _)
  exact prekopaLeindler_of_trunc hlam0 hlam1 hf0 hg0 hh0 hf_int hg_int
    (fun n ↦ trunc n f) (fun n ↦ trunc n g)
    (fun _ ↦ (hf_meas.min measurable_const).aestronglyMeasurable)
    (fun _ ↦ (hg_meas.min measurable_const).aestronglyMeasurable)
    (fun _ x ↦ le_min (hf0 x) (by positivity)) (fun _ y ↦ le_min (hg0 y) (by positivity))
    (fun _ _ ↦ min_le_left _ _) (fun _ _ ↦ min_le_left _ _) hlim hlim fun n hfn hgn ↦
    prekopaLeindler_one_dim_of_bdd hlam0 hlam1 (hf_meas.min measurable_const)
      (hg_meas.min measurable_const) hh_meas (fun x ↦ le_min (hf0 x) (by positivity))
      (fun y ↦ le_min (hg0 y) (by positivity)) hh0 (hint_min hf_meas hf0 hf_int n)
      (hint_min hg_meas hg0 hg_int n) hh_int (M := (n : ℝ) + 1)
      (fun _ ↦ min_le_right _ _) (fun _ ↦ min_le_right _ _) hfn hgn fun x y ↦
      (mul_le_mul (Real.rpow_le_rpow (le_min (hf0 x) (by positivity)) (min_le_left _ _) hlam0.le)
        (Real.rpow_le_rpow (le_min (hg0 y) (by positivity)) (min_le_left _ _) h1lam.le)
        (Real.rpow_nonneg (le_min (hg0 y) (by positivity)) _)
        (Real.rpow_nonneg (hf0 x) _)).trans (hpt x y)

private lemma integral_fin_zero (φ : (Fin 0 → ℝ) → ℝ) : ∫ x, φ x = φ 0 := by
  have hv : (volume : Measure (Fin 0 → ℝ)) = Measure.dirac 0 := by
    rw [volume_pi, Measure.pi_of_empty]; congr 1; ext i; exact Fin.elim0 i
  rw [hv, integral_dirac]

private lemma prekopaLeindler_fin_of_bdd : ∀ {d : ℕ} {lam R M : ℝ}
    (_ : 0 < lam) (_ : lam < 1) (_ : 0 ≤ R) (_ : 0 ≤ M)
    {f g h : (Fin d → ℝ) → ℝ} (_ : Measurable f) (_ : Measurable g) (_ : Measurable h)
    (_ : ∀ x, 0 ≤ f x) (_ : ∀ x, 0 ≤ g x) (_ : ∀ x, 0 ≤ h x)
    (_ : ∀ x, f x ≤ (Set.univ.pi fun _ : Fin d ↦ Icc (-R) R).indicator (fun _ ↦ M) x)
    (_ : ∀ x, g x ≤ (Set.univ.pi fun _ : Fin d ↦ Icc (-R) R).indicator (fun _ ↦ M) x)
    (_ : Integrable f) (_ : Integrable g) (_ : Integrable h)
    (_ : ∀ x y : Fin d → ℝ, f x ^ lam * g y ^ (1 - lam) ≤ h (lam • x + (1 - lam) • y)),
    (∫ x, f x) ^ lam * (∫ y, g y) ^ (1 - lam) ≤ ∫ z, h z
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpt => by
    rw [integral_fin_zero, integral_fin_zero, integral_fin_zero]; simpa using hpt 0 0
  | d + 1, lam, R, M, hlam0, hlam1, hR0, hM0, f, g, h, hf_meas, hg_meas, hh_meas,
      hf0, hg0, hh0, hf_supp, hg_supp, hf_int, hg_int, hh_int, hpt => by
    classical
    have h1lam : 0 < 1 - lam := sub_pos.mpr hlam1
    let Q_d : Set (Fin d → ℝ) := Set.univ.pi fun _ : Fin d ↦ Icc (-R) R
    have hQd_meas : MeasurableSet Q_d := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
    have hQd_vol : volume Q_d = ENNReal.ofReal ((2 * R) ^ d) := by
      rw [volume_pi, Measure.pi_pi]
      simp only [Real.volume_Icc, sub_neg_eq_add, ← two_mul, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, ← ENNReal.ofReal_pow (mul_nonneg zero_le_two hR0)]
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0
    have hemp : MeasurePreserving e volume volume :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0
    have he_symm (t : ℝ) (u : Fin d → ℝ) :
        e.symm (t, u) = Fin.cons (α := fun _ : Fin (d + 1) ↦ ℝ) t u := by
      ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [e]
    have hcons_meas : Measurable (fun p : ℝ × (Fin d → ℝ) ↦
        Fin.cons (α := fun _ : Fin (d + 1) ↦ ℝ) p.1 p.2) :=
      measurable_pi_iff.mpr fun i ↦ Fin.cases (by simpa using measurable_fst)
        (fun j ↦ (measurable_pi_apply j).comp measurable_snd) i
    have hprod_int {φ : (Fin (d + 1) → ℝ) → ℝ} (hφi : Integrable φ) :
        Integrable (fun p : ℝ × (Fin d → ℝ) ↦ φ (Fin.cons p.1 p.2)) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact ((hemp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hφi).congr
        (.of_forall fun p ↦ by simp [he_symm])
    have hf_prod := hprod_int hf_int; have hg_prod := hprod_int hg_int
    have hh_prod := hprod_int hh_int
    have hslice_le {φ : (Fin (d + 1) → ℝ) → ℝ} (t : ℝ)
        (hφs : ∀ x, φ x ≤ (Set.univ.pi fun _ : Fin (d + 1) ↦ Icc (-R) R).indicator (fun _ ↦ M) x)
        (u : Fin d → ℝ) : φ (Fin.cons t u) ≤ Q_d.indicator (fun _ ↦ M) u := by
      refine (hφs (Fin.cons t u)).trans ?_; by_cases hu : u ∈ Q_d
      · rw [indicator_of_mem hu]; by_cases hc : Fin.cons t u ∈ Set.univ.pi fun _ ↦ Icc (-R) R
        · rw [indicator_of_mem hc]
        · rw [indicator_of_notMem hc]; exact hM0
      · rw [indicator_of_notMem hu, indicator_of_notMem]
        exact fun hc ↦ hu fun j _ ↦ by simpa using hc j.succ (mem_univ _)
    have hbdd_slice {φ : (Fin (d + 1) → ℝ) → ℝ}
        (hφs : ∀ x, φ x ≤ (Set.univ.pi fun _ : Fin (d + 1) ↦ Icc (-R) R).indicator (fun _ ↦ M) x)
        (t : ℝ) : (∫ u : Fin d → ℝ, φ (Fin.cons t u)) ≤ M * (2 * R) ^ d := by
      by_cases hsl : Integrable (fun u : Fin d → ℝ ↦ φ (Fin.cons t u))
      · refine (integral_mono hsl ((integrableOn_const (hs := by
            rw [hQd_vol]; exact ENNReal.ofReal_ne_top)).integrable_indicator hQd_meas)
            (hslice_le t hφs)).trans_eq ?_
        rw [integral_indicator_const M hQd_meas, Measure.real, hQd_vol,
          ENNReal.toReal_ofReal (pow_nonneg (mul_nonneg zero_le_two hR0) d), smul_eq_mul, mul_comm]
      · rw [integral_undef hsl]; positivity
    let N : Set ℝ := {t | ¬ Integrable (fun u : Fin d → ℝ ↦ h (Fin.cons t u))}
    have hN_meas : MeasurableSet N := by
      have heq : {t : ℝ | Integrable (fun u : Fin d → ℝ ↦ h (Fin.cons t u))} =
          {t : ℝ | (∫⁻ u : Fin d → ℝ, ENNReal.ofReal (h (Fin.cons t u))) < ⊤} := by
        ext t; rw [mem_ofPred_eq, mem_ofPred_eq]
        have hfi := hasFiniteIntegral_iff_ofReal (μ := volume)
          (.of_forall fun u ↦ hh0 (Fin.cons t u))
        exact ⟨fun hi ↦ hfi.mp hi.2, fun h' ↦ ⟨((hh_meas.comp hcons_meas).comp
          measurable_prodMk_left).aestronglyMeasurable, hfi.mpr h'⟩⟩
      exact (heq ▸ measurableSet_lt
        ((hh_meas.comp hcons_meas).ennreal_ofReal.lintegral_prod_right') measurable_const).compl
    let H' : ℝ → ℝ := fun t ↦ if t ∈ N then M * (2 * R) ^ d + 1 else ∫ u, h (Fin.cons t u)
    have hH'_ae : H' =ᵐ[volume] fun t ↦ ∫ u : Fin d → ℝ, h (Fin.cons t u) := by
      filter_upwards [hh_prod.prod_right_ae] with t ht; simp [H', N, ht]
    have h1d := prekopaLeindler_one_dim (f := fun t ↦ ∫ u : Fin d → ℝ, f (Fin.cons t u))
      (g := fun t ↦ ∫ u : Fin d → ℝ, g (Fin.cons t u)) (h := H') hlam0 hlam1
      (hf_meas.comp hcons_meas).stronglyMeasurable.integral_prod_right'.measurable
      (hg_meas.comp hcons_meas).stronglyMeasurable.integral_prod_right'.measurable
      (Measurable.ite hN_meas measurable_const
        (hh_meas.comp hcons_meas).stronglyMeasurable.integral_prod_right'.measurable)
      (fun t ↦ integral_nonneg (f := fun u ↦ f (Fin.cons t u)) fun u ↦ hf0 _)
      (fun t ↦ integral_nonneg (f := fun u ↦ g (Fin.cons t u)) fun u ↦ hg0 _)
      (fun t ↦ by
        dsimp only [H']; split_ifs; · positivity
        · exact integral_nonneg (f := fun u ↦ h (Fin.cons t u)) fun u ↦ hh0 _)
      hf_prod.integral_prod_left hg_prod.integral_prod_left
      (hh_prod.integral_prod_left.congr hH'_ae.symm) fun t₁ t₂ ↦ ?_
    · have hfubini {φ : (Fin (d + 1) → ℝ) → ℝ} (hφp : Integrable
          (fun p : ℝ × (Fin d → ℝ) ↦ φ (Fin.cons p.1 p.2)) (volume.prod volume)) :
          ∫ t, (∫ u, φ (Fin.cons t u)) = ∫ x, φ x := by
        rw [← hemp.symm.integral_comp' _, Measure.volume_eq_prod, ← integral_prod _ hφp]
        exact integral_congr_ae (.of_forall fun p ↦ by simp [he_symm p.1 p.2])
      rwa [hfubini hf_prod, hfubini hg_prod, integral_congr_ae hH'_ae, hfubini hh_prod] at h1d
    · by_cases h3 : lam * t₁ + (1 - lam) * t₂ ∈ N
      · dsimp only [H']; rw [ite_eq_left_iff.mpr fun h ↦ absurd h3 h]
        have hB0 : 0 ≤ M * (2 * R) ^ d := by positivity
        refine (mul_le_mul (Real.rpow_le_rpow
            (integral_nonneg (f := fun u ↦ f (Fin.cons t₁ u)) fun u ↦ hf0 _)
            (hbdd_slice hf_supp t₁) hlam0.le)
          (Real.rpow_le_rpow (integral_nonneg (f := fun u ↦ g (Fin.cons t₂ u)) fun u ↦ hg0 _)
            (hbdd_slice hg_supp t₂) h1lam.le)
          (Real.rpow_nonneg (integral_nonneg (f := fun u ↦ g (Fin.cons t₂ u)) fun u ↦ hg0 _) _)
          (Real.rpow_nonneg hB0 _)).trans ?_
        rw [← Real.rpow_add' hB0 (by linarith), add_sub_cancel, Real.rpow_one]
        exact le_add_of_nonneg_right zero_le_one
      · have hH'_nn : 0 ≤ H' (lam * t₁ + (1 - lam) * t₂) := by
          dsimp only [H']; split_ifs
          exact integral_nonneg (f := fun u ↦ h (Fin.cons (lam * t₁ + (1 - lam) * t₂) u))
            fun u ↦ hh0 _
        by_cases h1 : Integrable (fun u : Fin d → ℝ ↦ f (Fin.cons t₁ u)); swap
        · rw [integral_undef h1, Real.zero_rpow hlam0.ne', zero_mul]; exact hH'_nn
        by_cases h2 : Integrable (fun u : Fin d → ℝ ↦ g (Fin.cons t₂ u)); swap
        · rw [integral_undef h2, Real.zero_rpow h1lam.ne', mul_zero]; exact hH'_nn
        simpa [H', h3] using prekopaLeindler_fin_of_bdd hlam0 hlam1 hR0 hM0
          (hf_meas.comp (hcons_meas.comp measurable_prodMk_left))
          (hg_meas.comp (hcons_meas.comp measurable_prodMk_left))
          (hh_meas.comp (hcons_meas.comp measurable_prodMk_left))
          (fun u ↦ hf0 _) (fun u ↦ hg0 _) (fun u ↦ hh0 _)
          (hslice_le t₁ hf_supp) (hslice_le t₂ hg_supp) h1 h2 (not_not.mp h3) fun u₁ u₂ ↦ by
            have hcons : Fin.cons (lam * t₁ + (1 - lam) * t₂) (lam • u₁ + (1 - lam) • u₂) =
                lam • Fin.cons t₁ u₁ + (1 - lam) • Fin.cons t₂ u₂ := by
              ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
            dsimp only [Function.comp_def]; rw [hcons]; exact hpt (Fin.cons t₁ u₁) (Fin.cons t₂ u₂)

/-- **Finite-dimensional Prékopa--Leindler inequality on `Fin d → ℝ`**: for `0 < lam < 1` and
measurable nonnegative integrable functions `f, g, h : (Fin d → ℝ) → ℝ` satisfying
`f x ^ lam * g y ^ (1 - lam) ≤ h (lam • x + (1 - lam) • y)` everywhere,
`(∫ x, f x) ^ lam * (∫ y, g y) ^ (1 - lam) ≤ ∫ z, h z`. -/
theorem prekopaLeindler_fin {d : ℕ} {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    {f g h : (Fin d → ℝ) → ℝ} (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hh_meas : Measurable h) (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x) (hh0 : ∀ x, 0 ≤ h x)
    (hf_int : Integrable f) (hg_int : Integrable g) (hh_int : Integrable h)
    (hpt : ∀ x y : Fin d → ℝ, f x ^ lam * g y ^ (1 - lam) ≤ h (lam • x + (1 - lam) • y)) :
    (∫ x, f x) ^ lam * (∫ y, g y) ^ (1 - lam) ≤ ∫ z, h z := by
  have h1lam : 0 < 1 - lam := sub_pos.mpr hlam1
  let Q (n : ℕ) : Set (Fin d → ℝ) := Set.univ.pi fun _ ↦ Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1)
  have hQ_meas (n : ℕ) : MeasurableSet (Q n) := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  let trunc (n : ℕ) (φ : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
    (Q n).indicator (fun y ↦ min (φ y) ((n : ℝ) + 1)) x
  have htrunc0 (n : ℕ) {φ : (Fin d → ℝ) → ℝ} (hφ0 : ∀ x, 0 ≤ φ x) (x : Fin d → ℝ) :
      0 ≤ trunc n φ x := indicator_nonneg (fun y _ ↦ le_min (hφ0 y) (by positivity)) x
  have htrunc_le (n : ℕ) {φ : (Fin d → ℝ) → ℝ} (hφ0 : ∀ x, 0 ≤ φ x) (x : Fin d → ℝ) :
      trunc n φ x ≤ φ x :=
    (indicator_le_self' (fun y _ ↦ le_min (hφ0 y) (by positivity)) x).trans (min_le_left _ _)
  have hlim {φ : (Fin d → ℝ) → ℝ} (x : Fin d → ℝ) :
      Tendsto (fun n ↦ trunc n φ x) atTop (𝓝 (φ x)) :=
    tendsto_const_nhds.congr' (by
      let N₀ : ℕ := max ⌈φ x⌉₊ (Finset.univ.sup fun i : Fin d ↦ ⌈|x i|⌉₊)
      filter_upwards [eventually_ge_atTop N₀] with n hn
      have hxQ : x ∈ Q n := fun i _ ↦ abs_le.mp ((Nat.le_ceil |x i|).trans (by
        exact_mod_cast Nat.le_succ_of_le
          (((Finset.le_sup (Finset.mem_univ i)).trans (le_max_right _ _)).trans hn)))
      simp [trunc, indicator_of_mem hxQ, min_eq_left ((Nat.le_ceil (φ x)).trans
        (by exact_mod_cast Nat.le_succ_of_le ((le_max_left _ _).trans hn) :
            (⌈φ x⌉₊ : ℝ) ≤ (n : ℝ) + 1))])
  have htrunc_int {φ : (Fin d → ℝ) → ℝ} (hφm : Measurable φ) (hφ0 : ∀ x, 0 ≤ φ x)
      (hφi : Integrable φ) (n : ℕ) : Integrable (trunc n φ) :=
    hφi.mono' ((hφm.min measurable_const).indicator (hQ_meas n)).aestronglyMeasurable
      (.of_forall fun x ↦ by rw [Real.norm_of_nonneg (htrunc0 n hφ0 x)]; exact htrunc_le n hφ0 x)
  have htrunc_supp (n : ℕ) (φ : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
      trunc n φ x ≤ (Q n).indicator (fun _ ↦ (n : ℝ) + 1) x := by
    dsimp [trunc]; by_cases hx : x ∈ Q n
    · rw [indicator_of_mem hx, indicator_of_mem hx]; exact min_le_right _ _
    · rw [indicator_of_notMem hx, indicator_of_notMem hx]
  exact prekopaLeindler_of_trunc hlam0 hlam1 hf0 hg0 hh0 hf_int hg_int
    (fun n ↦ trunc n f) (fun n ↦ trunc n g)
    (fun n ↦ ((hf_meas.min measurable_const).indicator (hQ_meas n)).aestronglyMeasurable)
    (fun n ↦ ((hg_meas.min measurable_const).indicator (hQ_meas n)).aestronglyMeasurable)
    (fun n ↦ htrunc0 n hf0) (fun n ↦ htrunc0 n hg0) (fun n ↦ htrunc_le n hf0)
    (fun n ↦ htrunc_le n hg0) hlim hlim fun n _ _ ↦
    prekopaLeindler_fin_of_bdd hlam0 hlam1 (R := (n : ℝ) + 1) (M := (n : ℝ) + 1)
      (by positivity) (by positivity) ((hf_meas.min measurable_const).indicator (hQ_meas n))
      ((hg_meas.min measurable_const).indicator (hQ_meas n)) hh_meas
      (htrunc0 n hf0) (htrunc0 n hg0) hh0 (htrunc_supp n f) (htrunc_supp n g)
      (htrunc_int hf_meas hf0 hf_int n) (htrunc_int hg_meas hg0 hg_int n) hh_int fun x y ↦
      (mul_le_mul (Real.rpow_le_rpow (htrunc0 n hf0 x) (htrunc_le n hf0 x) hlam0.le)
        (Real.rpow_le_rpow (htrunc0 n hg0 y) (htrunc_le n hg0 y) h1lam.le)
        (Real.rpow_nonneg (htrunc0 n hg0 y) _) (Real.rpow_nonneg (hf0 x) _)).trans (hpt x y)

end PrekopaLeindler

end MeasureTheory

namespace ProbabilityTheory

/-! ### 3. Anderson's Inequality -/

section AndersonInequality

open scoped MatrixOrder

private lemma pi_gaussianReal_neg_measurePreserving (d : ℕ) :
    MeasurePreserving (fun u : Fin d → ℝ ↦ -u) (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1)
      (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) :=
  MeasureTheory.measurePreserving_pi (fun _ : Fin d ↦ gaussianReal 0 1)
    (fun _ : Fin d ↦ gaussianReal 0 1) fun _ ↦ ⟨measurable_neg, by
    change Measure.map (fun x : ℝ ↦ -x) (gaussianReal 0 1) = gaussianReal 0 1
    rw [gaussianReal_map_neg (μ := 0) (v := 1), neg_zero]⟩

private lemma map_linear_add_mem_real {d : ℕ}
    {F : Type*} [AddCommGroup F] [Module ℝ F] [MeasurableSpace F] [MeasurableAdd F]
    {μ : Measure (Fin d → ℝ)} {L : (Fin d → ℝ) →ₗ[ℝ] F} (hL_meas : Measurable L)
    {K : Set F} (hK_meas : MeasurableSet K) (z : F) :
    (μ.map L).real {x | x + z ∈ K} = μ.real {u | L u + z ∈ K} := by
  rw [Measure.real]; change ((μ.map L) ((fun x ↦ x + z) ⁻¹' K)).toReal = _
  rw [Measure.map_apply hL_meas (hK_meas.preimage (measurable_add_const z))]; rfl

private lemma anderson_pi_gaussianReal_linear_smul_le {d : ℕ}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    (L : (Fin d → ℝ) →ₗ[ℝ] F) (hL_meas : Measurable L)
    {K : Set F} (hK_meas : MeasurableSet K) (hK_conv : Convex ℝ K) (hK_symm : ∀ x ∈ K, -x ∈ K)
    (y : F) {θ : ℝ} (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) :
    (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).real {u | L u + y ∈ K} ≤
      (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).real {u | L u + θ • y ∈ K} := by
  let μ := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1
  have hsymm_eq : μ.real {u | L u + (-1 : ℝ) • y ∈ K} = μ.real {u | L u + y ∈ K} := by
    have hpre : (fun u : Fin d → ℝ ↦ -u) ⁻¹' {u | L u + (-1 : ℝ) • y ∈ K} =
        {u | L u + y ∈ K} := by
      refine Set.ext fun u ↦ ?_
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, map_neg, neg_one_smul]
      exact ⟨fun h ↦ by have h' := hK_symm _ h; rwa [neg_add', neg_neg, sub_neg_eq_add] at h',
        fun h ↦ by have h' := hK_symm _ h; rwa [neg_add', sub_eq_add_neg] at h'⟩
    rw [← hpre]; exact ((pi_gaussianReal_neg_measurePreserving d).measureReal_preimage
    (hK_meas.preimage (hL_meas.add_const ((-1 : ℝ) • y))).nullMeasurableSet).symm
  rcases eq_or_lt_of_le hθ.1 with rfl | _; · exact hsymm_eq.symm.le
  rcases eq_or_lt_of_le hθ.2 with rfl | _
  · simp
  let lam := (1 + θ) / 2
  have hlam0 : 0 < lam := by dsimp [lam]; linarith
  have hlam1 : lam < 1 := by dsimp [lam]; linarith
  have h1lam : 0 < 1 - lam := sub_pos.mpr hlam1
  let φ : (Fin d → ℝ) → ℝ := fun u ↦ ∏ i : Fin d, gaussianPDFReal 0 1 (u i)
  have hφ_meas := TauCeti.Probability.measurable_prod_gaussianPDFReal (Fin d)
  have hφ_pos := TauCeti.Probability.prod_gaussianPDFReal_pos (Fin d)
  have hφ_int : Integrable φ := by
    have h1 : (∫⁻ u, ENNReal.ofReal (φ u)) = 1 := by
      have huniv : μ Set.univ = 1 := measure_univ; dsimp only [μ] at huniv
      rwa [TauCeti.Probability.pi_gaussianReal_eq_withDensity (Fin d),
        withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at huniv
    exact ⟨hφ_meas.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
    (.of_forall fun u ↦ (hφ_pos u).le)).mpr (h1 ▸ ENNReal.one_lt_top)⟩
  let A := {u : Fin d → ℝ | L u + y ∈ K}; let B := {u : Fin d → ℝ | L u + (-1 : ℝ) • y ∈ K}
  let C := {u : Fin d → ℝ | L u + θ • y ∈ K}
  have hA_meas := hK_meas.preimage (hL_meas.add_const y)
  have hB_meas := hK_meas.preimage (hL_meas.add_const ((-1 : ℝ) • y))
  have hC_meas := hK_meas.preimage (hL_meas.add_const (θ • y))
  have hint_eq {S : Set (Fin d → ℝ)} (hS : MeasurableSet S) : ∫ u, S.indicator φ u = μ.real S := by
    rw [integral_indicator hS, integral_eq_lintegral_of_nonneg_ae (.of_forall fun u ↦
    (hφ_pos u).le) hφ_meas.aestronglyMeasurable, Measure.real]
    dsimp only [μ]; rw [TauCeti.Probability.pi_gaussianReal_eq_withDensity (Fin d),
    withDensity_apply _ hS]; rfl
  have hpl := MeasureTheory.prekopaLeindler_fin hlam0 hlam1
    (hφ_meas.indicator hA_meas) (hφ_meas.indicator hB_meas) (hφ_meas.indicator hC_meas)
    (fun _ ↦ Set.indicator_nonneg (fun z _ ↦ (hφ_pos z).le) _)
    (fun _ ↦ Set.indicator_nonneg (fun z _ ↦ (hφ_pos z).le) _)
    (fun _ ↦ Set.indicator_nonneg (fun z _ ↦ (hφ_pos z).le) _)
    (hφ_int.indicator hA_meas) (hφ_int.indicator hB_meas) (hφ_int.indicator hC_meas) fun u v ↦ ?_
  · rw [hint_eq hA_meas, hint_eq hB_meas, hint_eq hC_meas] at hpl
    change μ.real A ^ lam * μ.real B ^ (1 - lam) ≤ μ.real C at hpl
    rw [show B = {u : Fin d → ℝ | L u + (-1 : ℝ) • y ∈ K} from rfl, hsymm_eq] at hpl
    rcases eq_or_lt_of_le (measureReal_nonneg (μ := μ) (s := A)) with hp0 | hp_pos
    · rw [← hp0]; exact measureReal_nonneg
    · rwa [← Real.rpow_add hp_pos, add_sub_cancel, Real.rpow_one] at hpl
  · by_cases hu : u ∈ A; swap
    · change A.indicator φ u ^ lam * B.indicator φ v ^ (1 - lam) ≤ C.indicator φ _
      rw [Set.indicator_of_notMem hu, Real.zero_rpow hlam0.ne', zero_mul]
      exact Set.indicator_nonneg (fun z _ ↦ (hφ_pos z).le) _
    by_cases hv : v ∈ B; swap
    · change A.indicator φ u ^ lam * B.indicator φ v ^ (1 - lam) ≤ C.indicator φ _
      rw [Set.indicator_of_notMem hv, Real.zero_rpow h1lam.ne', mul_zero]
      exact Set.indicator_nonneg (fun z _ ↦ (hφ_pos z).le) _
    have hmemC : lam • u + (1 - lam) • v ∈ C := by
      rw [Set.mem_ofPred_eq, show L (lam • u + (1 - lam) • v) + θ • y =
      lam • (L u + y) + (1 - lam) • (L v + (-1 : ℝ) • y) by
      rw [map_add, map_smul, map_smul, smul_add, smul_add, smul_smul,
      show θ • y = lam • y + ((1 - lam) * -1) • y by
      rw [← add_smul]; congr 1; dsimp [lam]; ring]; abel]
      exact hK_conv hu hv hlam0.le h1lam.le (by ring)
    change A.indicator φ u ^ lam * B.indicator φ v ^ (1 - lam) ≤ C.indicator φ _
    rw [Set.indicator_of_mem hu, Set.indicator_of_mem hv, Set.indicator_of_mem hmemC]
    simp only [φ, TauCeti.Probability.prod_gaussianPDFReal_zero_one]
    have hc_pos : (0 : ℝ) < (2 * Real.pi) ^ (-(Fintype.card (Fin d) : ℝ) / 2) := by positivity
    rw [Real.mul_rpow hc_pos.le (Real.exp_nonneg _), Real.mul_rpow hc_pos.le (Real.exp_nonneg _),
      ← Real.exp_mul, ← Real.exp_mul, mul_mul_mul_comm, ← Real.rpow_add hc_pos, add_sub_cancel,
      Real.rpow_one, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hc_pos.le
    have hsq : ∑ i : Fin d, (lam • u + (1 - lam) • v) i ^ 2 ≤
      ∑ i : Fin d, (lam * u i ^ 2 + (1 - lam) * v i ^ 2) := Finset.sum_le_sum fun i _ ↦ by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith [show 0 ≤ lam * (1 - lam) * (u i - v i) ^ 2 by positivity]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsq; linarith

/-- **Anderson's inequality (shift-scaling form) for `stdGaussian E`**: if `K : Set E` is
measurable, convex, and centrally symmetric (`∀ x ∈ K, -x ∈ K`), then for every `y : E` and
`θ ∈ Set.Icc (-1 : ℝ) 1`,
`(stdGaussian E).real {x | x + y ∈ K} ≤ (stdGaussian E).real {x | x + θ • y ∈ K}`. -/
theorem anderson_stdGaussian_smul_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {K : Set E} (hK_meas : MeasurableSet K) (hK_conv : Convex ℝ K) (hK_symm : ∀ x ∈ K, -x ∈ K)
    (y : E) {θ : ℝ} (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) :
    (stdGaussian E).real {x | x + y ∈ K} ≤ (stdGaussian E).real {x | x + θ • y ∈ K} := by
  let b := stdOrthonormalBasis ℝ E; let L : (Fin (Module.finrank ℝ E) → ℝ) →ₗ[ℝ] E :=
    { toFun := fun u ↦ ∑ i, u i • b i
      map_add' := fun u v ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c u ↦ by simp [Finset.smul_sum, mul_smul] }
  have hL_meas : Measurable L := by
    change Measurable fun u : Fin (Module.finrank ℝ E) → ℝ ↦ ∑ i, u i • b i; fun_prop
  rw [stdGaussian_eq_map_pi_orthonormalBasis b]
  change ((Measure.pi fun _ ↦ gaussianReal 0 1).map L).real {x | x + y ∈ K} ≤
    ((Measure.pi fun _ ↦ gaussianReal 0 1).map L).real {x | x + θ • y ∈ K}
  rw [map_linear_add_mem_real hL_meas hK_meas y, map_linear_add_mem_real hL_meas hK_meas (θ • y)]
  exact anderson_pi_gaussianReal_linear_smul_le L hL_meas hK_meas hK_conv hK_symm y hθ

/-- **Anderson's inequality for `stdGaussian E`**: if `K : Set E` is measurable, convex, and
centrally symmetric (`∀ x ∈ K, -x ∈ K`), then for every `y : E`,
`(stdGaussian E).real {x | x + y ∈ K} ≤ (stdGaussian E).real K`. -/
theorem anderson_stdGaussian
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {K : Set E} (hK_meas : MeasurableSet K) (hK_conv : Convex ℝ K) (hK_symm : ∀ x ∈ K, -x ∈ K)
    (y : E) :
    (stdGaussian E).real {x | x + y ∈ K} ≤ (stdGaussian E).real K := by
  simpa using anderson_stdGaussian_smul_le hK_meas hK_conv hK_symm y
    (θ := 0) ⟨by norm_num, by norm_num⟩

/-- **Anderson's inequality (shift-scaling form) for `multivariateGaussian 0 S`**: if `K` is
measurable, convex, and centrally symmetric (`∀ x ∈ K, -x ∈ K`), then for every
`y : EuclideanSpace ℝ ι` and `θ ∈ Set.Icc (-1 : ℝ) 1`,
`(multivariateGaussian 0 S).real {x | x + y ∈ K} ≤
  (multivariateGaussian 0 S).real {x | x + θ • y ∈ K}`. -/
theorem anderson_multivariateGaussian_smul_le
    {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Matrix ι ι ℝ)
    {K : Set (EuclideanSpace ℝ ι)} (hK_meas : MeasurableSet K) (hK_conv : Convex ℝ K)
    (hK_symm : ∀ x ∈ K, -x ∈ K) (y : EuclideanSpace ℝ ι) {θ : ℝ} (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) :
    (multivariateGaussian 0 S).real {x | x + y ∈ K} ≤
      (multivariateGaussian 0 S).real {x | x + θ • y ∈ K} := by
  by_cases hS : S.PosSemidef; swap
  · rw [multivariateGaussian_of_not_posSemidef 0 hS]
    change ((Measure.dirac (0 : EuclideanSpace ℝ ι)) ((fun x ↦ x + y) ⁻¹' K)).toReal ≤
      ((Measure.dirac (0 : EuclideanSpace ℝ ι)) ((fun x ↦ x + θ • y) ⁻¹' K)).toReal
    rw [Measure.dirac_apply' _ (hK_meas.preimage (measurable_add_const y)),
      Measure.dirac_apply' _ (hK_meas.preimage (measurable_add_const (θ • y)))]
    by_cases hy : y ∈ K
    · have hθy : θ • y ∈ K := by
        simpa [smul_neg, ← sub_eq_add_neg, ← sub_smul, show (1 + θ) / 2 - (1 - θ) / 2 = θ by ring]
          using hK_conv hy (hK_symm y hy) (a := (1 + θ) / 2) (b := (1 - θ) / 2)
          (by linarith [hθ.1]) (by linarith [hθ.2]) (by ring)
      rw [Set.indicator_of_mem (by simpa using hy), Set.indicator_of_mem (by simpa using hθy)]
    · rw [Set.indicator_of_notMem (by simpa using hy)]; simp
  let A := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)
  let b := stdOrthonormalBasis ℝ (EuclideanSpace ℝ ι)
  let L : (Fin (Module.finrank ℝ (EuclideanSpace ℝ ι)) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ ι :=
    { toFun := fun u ↦ A (∑ i, u i • b i)
      map_add' := fun u v ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c u ↦ by simp [Finset.smul_sum, mul_smul] }
  have hL_meas : Measurable L := (LinearMap.continuous_of_finiteDimensional L).measurable
  have hmap : multivariateGaussian (0 : EuclideanSpace ℝ ι) S =
    (Measure.pi fun _ ↦ gaussianReal 0 1).map L := by
    rw [multivariateGaussian, stdGaussian_eq_map_pi_orthonormalBasis b,
    Measure.map_map (by fun_prop) (by fun_prop)]; congr 1; funext u
    simp [L, A, Matrix.toEuclideanCLM_apply]
  rw [hmap, map_linear_add_mem_real hL_meas hK_meas y,
    map_linear_add_mem_real hL_meas hK_meas (θ • y)]
  exact anderson_pi_gaussianReal_linear_smul_le L hL_meas hK_meas hK_conv hK_symm y hθ

/-- **Anderson's inequality for `multivariateGaussian 0 S`**: if `K` is measurable, convex, and
centrally symmetric (`∀ x ∈ K, -x ∈ K`), then for every `y : EuclideanSpace ℝ ι`,
`(multivariateGaussian 0 S).real {x | x + y ∈ K} ≤ (multivariateGaussian 0 S).real K`. -/
theorem anderson_multivariateGaussian
    {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Matrix ι ι ℝ)
    {K : Set (EuclideanSpace ℝ ι)} (hK_meas : MeasurableSet K) (hK_conv : Convex ℝ K)
    (hK_symm : ∀ x ∈ K, -x ∈ K) (y : EuclideanSpace ℝ ι) :
    (multivariateGaussian 0 S).real {x | x + y ∈ K} ≤ (multivariateGaussian 0 S).real K := by
  simpa using anderson_multivariateGaussian_smul_le S hK_meas hK_conv hK_symm y
    (θ := 0) ⟨by norm_num, by norm_num⟩

private lemma forall_finset_le_of_countable
    {T Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : T → Ω → ℝ} (hZ_meas : ∀ t, Measurable (Z t))
    {D₀ : Set T} (hD₀ : D₀.Countable) (u : ℝ) {c : ℝ}
    (hfin : ∀ F : Finset T, (F : Set T) ⊆ D₀ →
      c ≤ P.real {ω | ∀ s ∈ F, ∀ t ∈ F, |Z t ω - Z s ω| ≤ u}) :
    c ≤ P.real {ω | ∀ s ∈ D₀, ∀ t ∈ D₀, |Z t ω - Z s ω| ≤ u} := by
  classical
  rcases D₀.eq_empty_or_nonempty with rfl | hD₀_ne
  · simpa using hfin ∅ (by simp)
  obtain ⟨f, hf_eq⟩ := hD₀.exists_eq_range hD₀_ne
  let F : ℕ → Finset T := fun n ↦ (Finset.range (n + 1)).image f
  let A : ℕ → Set Ω := fun n ↦ {ω | ∀ s ∈ F n, ∀ t ∈ F n, |Z t ω - Z s ω| ≤ u}
  have hA_meas (n : ℕ) : MeasurableSet (A n) := by
    rw [show A n = ⋂ s ∈ F n, ⋂ t ∈ F n, {ω | |Z t ω - Z s ω| ≤ u} by ext ω; simp [A]]
    exact MeasurableSet.biInter (F n).countable_toSet fun s _ ↦
    MeasurableSet.biInter (F n).countable_toSet fun t _ ↦
    measurableSet_le ((hZ_meas t).sub (hZ_meas s)).norm measurable_const
  have hA_iInter : ⋂ n, A n = {ω | ∀ s ∈ D₀, ∀ t ∈ D₀, |Z t ω - Z s ω| ≤ u} := by
    ext ω; simp only [Set.mem_iInter, Set.mem_ofPred_eq, hf_eq, Set.mem_range,
    forall_exists_index, forall_apply_eq_imp_iff, A, F]
    exact ⟨fun h i j ↦ h (max i j) _ (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr
    (Nat.lt_succ_of_le (le_max_left i j)), rfl⟩) _ (Finset.mem_image.mpr
    ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le (le_max_right i j)), rfl⟩),
    fun h n s hs t ht ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ht
    exact h i j⟩
  have htend : Tendsto (fun n ↦ P.real (A n)) atTop (𝓝 (P.real (⋂ n, A n))) :=
    (ENNReal.continuousAt_toReal (measure_ne_top P _)).tendsto.comp
    (MeasureTheory.tendsto_measure_iInter_atTop (μ := P) (fun n ↦ (hA_meas n).nullMeasurableSet)
    (fun m n hmn ω hω s hs t ht ↦ hω s
    (Finset.image_mono (f := f) (Finset.range_mono (Nat.add_le_add_right hmn 1)) hs) t
    (Finset.image_mono (f := f) (Finset.range_mono (Nat.add_le_add_right hmn 1)) ht))
    ⟨0, measure_ne_top P _⟩)
  rw [hA_iInter] at htend; exact ge_of_tendsto htend (.of_forall fun n ↦ hfin (F n) fun x hx ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; rw [hf_eq]; exact Set.mem_range_self i)

/-- **Anderson's inequality for independent centered Gaussian processes**: if `X, Y : T → Ω → ℝ`
are independent centered Gaussian processes and `D₀ : Set T` is countable, then adding the
independent perturbation `Y` cannot increase the small-ball probability of `X` on `D₀`:
`P.real {ω | ∀ s ∈ D₀, ∀ t ∈ D₀, |(X t ω + Y t ω) - (X s ω + Y s ω)| ≤ u} ≤
  P.real {ω | ∀ s ∈ D₀, ∀ t ∈ D₀, |X t ω - X s ω| ≤ u}`. -/
theorem anderson_gaussian_process_sup_le
    {T Ω : Type*} [DecidableEq T] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : T → Ω → ℝ}
    (hX_meas : ∀ t, Measurable (X t)) (hY_meas : ∀ t, Measurable (Y t))
    (hX_gauss : ∀ F : Finset T, ∃ S : Matrix F F ℝ,
      P.map (fun ω ↦ WithLp.toLp 2 (fun i : F ↦ X i.val ω)) = multivariateGaussian 0 S)
    (hY_gauss : ∀ F : Finset T, ∃ S : Matrix F F ℝ,
      P.map (fun ω ↦ WithLp.toLp 2 (fun i : F ↦ Y i.val ω)) = multivariateGaussian 0 S)
    (hindep : IndepFun (fun ω t ↦ X t ω) (fun ω t ↦ Y t ω) P)
    {D₀ : Set T} (hD₀ : D₀.Countable) (u : ℝ) :
    P.real {ω | ∀ s ∈ D₀, ∀ t ∈ D₀, |(X t ω + Y t ω) - (X s ω + Y s ω)| ≤ u} ≤
      P.real {ω | ∀ s ∈ D₀, ∀ t ∈ D₀, |X t ω - X s ω| ≤ u} := by
  refine forall_finset_le_of_countable hX_meas hD₀ u fun F hFD₀ ↦ ?_
  have hsub : {ω | ∀ s ∈ D₀, ∀ t ∈ D₀, |(X t ω + Y t ω) - (X s ω + Y s ω)| ≤ u} ⊆
    {ω | ∀ s ∈ F, ∀ t ∈ F, |(X t ω + Y t ω) - (X s ω + Y s ω)| ≤ u} :=
    fun _ hω s hs t ht ↦ hω s (hFD₀ hs) t (hFD₀ ht); refine (measureReal_mono hsub).trans ?_
  obtain ⟨SX, hSX⟩ := hX_gauss F; obtain ⟨SY, hSY⟩ := hY_gauss F
  let U : Ω → EuclideanSpace ℝ F := fun ω ↦ WithLp.toLp 2 (fun i : F ↦ X i.val ω)
  let V : Ω → EuclideanSpace ℝ F := fun ω ↦ WithLp.toLp 2 (fun i : F ↦ Y i.val ω)
  have hU_meas : Measurable U :=
    (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun i ↦ hX_meas i.val)
  have hV_meas : Measurable V :=
    (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun i ↦ hY_meas i.val)
  have hUV_map : P.map (fun ω ↦ (U ω, V ω)) =
    (multivariateGaussian 0 SX).prod (multivariateGaussian 0 SY) := by
    let proj : (T → ℝ) → EuclideanSpace ℝ F := fun f ↦ WithLp.toLp 2 (fun i : F ↦ f i.val)
    have hproj_meas : Measurable proj :=
    (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val)
    rw [← hSX, ← hSY]; exact ((hindep.comp hproj_meas hproj_meas).hasLaw_prod
    ⟨hU_meas.aemeasurable, rfl⟩ ⟨hV_meas.aemeasurable, rfl⟩).map_eq
  let K : Set (EuclideanSpace ℝ F) := {z | ∀ i j : F, |z j - z i| ≤ u}
  have hK_meas : MeasurableSet K := by
    rw [show K = ⋂ i : F, ⋂ j : F, {z : EuclideanSpace ℝ F | |z j - z i| ≤ u} by ext z; simp [K]]
    exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
    measurableSet_le (((PiLp.continuous_apply 2 (fun _ : F ↦ ℝ) j).measurable.sub
    (PiLp.continuous_apply 2 (fun _ : F ↦ ℝ) i).measurable).norm) measurable_const
  have hK_conv : Convex ℝ K := fun x hx y hy a b ha hb hab i j ↦ by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have h1 := abs_add_le (a * (x j - x i)) (b * (y j - y i))
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb,
    show (a * x j + b * y j) - (a * x i + b * y i) =
    a * (x j - x i) + b * (y j - y i) by ring] at *
    nlinarith [hx i j, hy i j, abs_nonneg (x j - x i), abs_nonneg (y j - y i)]
  have hK_symm : ∀ z ∈ K, -z ∈ K := fun z hz i j ↦ by
    simp only [PiLp.neg_apply]; rw [show -z j - -z i = -(z j - z i) by ring, abs_neg]; exact hz i j
  let E_sum : Set (EuclideanSpace ℝ F × EuclideanSpace ℝ F) := (Prod.fst + Prod.snd) ⁻¹' K
  have hE_meas : MeasurableSet E_sum :=
    hK_meas.preimage (continuous_fst.add continuous_snd).measurable
  have hLHS : P.real {ω | ∀ s ∈ F, ∀ t ∈ F, |(X t ω + Y t ω) - (X s ω + Y s ω)| ≤ u} =
    ∫ y, (multivariateGaussian 0 SX).real {x | x + y ∈ K} ∂multivariateGaussian 0 SY := by
    rw [show {ω | ∀ s ∈ F, ∀ t ∈ F, |(X t ω + Y t ω) - (X s ω + Y s ω)| ≤ u} =
    (fun ω ↦ (U ω, V ω)) ⁻¹' E_sum by ext ω; simp [E_sum, K, U, V, Subtype.forall]]
    change (P ((fun ω ↦ (U ω, V ω)) ⁻¹' E_sum)).toReal =
    ∫ y, ((multivariateGaussian 0 SX) ((fun x ↦ (x, y)) ⁻¹' E_sum)).toReal
    ∂multivariateGaussian 0 SY
    rw [← Measure.map_apply (hU_meas.prodMk hV_meas) hE_meas, hUV_map,
    Measure.prod_apply_symm hE_meas, integral_eq_lintegral_of_nonneg_ae
    (.of_forall fun _ ↦ ENNReal.toReal_nonneg)
    (measurable_measure_prodMk_right hE_meas).ennreal_toReal.aestronglyMeasurable]
    congr 1; exact lintegral_congr_ae (.of_forall fun y ↦
    (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm)
  rw [hLHS, show P.real {ω | ∀ s ∈ F, ∀ t ∈ F, |X t ω - X s ω| ≤ u} =
    (multivariateGaussian 0 SX).real K by
    rw [show {ω | ∀ s ∈ F, ∀ t ∈ F, |X t ω - X s ω| ≤ u} = U ⁻¹' K by
    ext ω; simp [K, U, Subtype.forall], Measure.real, ← Measure.map_apply hU_meas hK_meas, hSX]
    rfl]
  exact (integral_mono_of_nonneg (.of_forall fun _ ↦ measureReal_nonneg) (integrable_const _)
    (.of_forall fun y ↦ anderson_multivariateGaussian SX hK_meas hK_conv hK_symm y)).trans_eq
    (by simp)

end AndersonInequality

/-! ### 4. Šidák's Inequality -/

section SidakInequality

open scoped MatrixOrder

private lemma multivariateGaussian_eq_map_add_const
    {ι : Type*} [Fintype ι] [DecidableEq ι] (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    multivariateGaussian m S = (multivariateGaussian 0 S).map (fun u ↦ u + m) := by
  simp only [multivariateGaussian]; rw [Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1; funext x; simp [add_comm]

private lemma chebyshev_antitone_abs_indicator_le
    {γ : Measure ℝ} [IsProbabilityMeasure γ] {f : ℝ → ℝ}
    (hf_meas : Measurable f) (hf0 : ∀ t, 0 ≤ f t) (hf1 : ∀ t, f t ≤ 1)
    (hf_anti : ∀ s t, |s| ≤ |t| → f t ≤ f s) {c : ℝ} (_hc : 0 ≤ c) :
    γ.real {t : ℝ | |t| ≤ c} * (∫ t, f t ∂γ) ≤
      ∫ t, {t : ℝ | |t| ≤ c}.indicator 1 t * f t ∂γ := by
  let B := {t : ℝ | |t| ≤ c}; have hB_meas : MeasurableSet B :=
    measurableSet_le measurable_norm measurable_const; let g := B.indicator (1 : ℝ → ℝ)
  have hnonneg : 0 ≤ ∫ p : ℝ × ℝ, (g p.1 - g p.2) * (f p.1 - f p.2) ∂(γ.prod γ) :=
    integral_nonneg fun p : ℝ × ℝ ↦ by
      dsimp [g, B]; by_cases h1 : |p.1| ≤ c <;> by_cases h2 : |p.2| ≤ c
      · simp [h1, h2]
      · simp only [Set.mem_ofPred_eq, h1, Set.indicator_of_mem, Pi.one_apply, h2, not_false_eq_true,
          Set.indicator_of_notMem, sub_zero, one_mul]
        exact sub_nonneg.mpr (hf_anti p.1 p.2 (h1.trans (not_le.mp h2).le))
      · simp only [Set.mem_ofPred_eq, h1, not_false_eq_true, Set.indicator_of_notMem, h2,
          Set.indicator_of_mem, Pi.one_apply, zero_sub]
        have hle := hf_anti p.2 p.1 (h2.trans (not_le.mp h1).le); nlinarith
      · simp [h1, h2]
  have hf_int : Integrable f γ := Integrable.of_bound hf_meas.aestronglyMeasurable 1
    (.of_forall fun t ↦ by rw [Real.norm_of_nonneg (hf0 t)]; exact hf1 t)
  have hg_int : Integrable g γ := (integrable_const (1 : ℝ)).indicator hB_meas
  have hgf_int : Integrable (fun t ↦ g t * f t) γ :=
    Integrable.of_bound ((measurable_const.indicator hB_meas).mul hf_meas).aestronglyMeasurable 1
    (.of_forall fun t ↦ by
    dsimp [g]; by_cases ht : t ∈ B <;> simp [ht, abs_of_nonneg (hf0 t), hf1 t])
  have hfg_prod : Integrable (fun p : ℝ × ℝ ↦ g p.2 * f p.1) (γ.prod γ) := by
    simpa [mul_comm] using hf_int.mul_prod hg_int
  have hexpand : ∫ p : ℝ × ℝ, (g p.1 - g p.2) * (f p.1 - f p.2) ∂(γ.prod γ) =
    2 * (∫ t, g t * f t ∂γ) - 2 * ((∫ t, g t ∂γ) * (∫ s, f s ∂γ)) := by
    have h_eq : (fun p : ℝ × ℝ ↦ (g p.1 - g p.2) * (f p.1 - f p.2)) =
        fun p ↦ (((fun q : ℝ × ℝ ↦ g q.1 * f q.1) - (fun q : ℝ × ℝ ↦ g q.1 * f q.2)) -
        (fun q : ℝ × ℝ ↦ g q.2 * f q.1)) p + (fun q : ℝ × ℝ ↦ g q.2 * f q.2) p := by
      funext p; simp; ring
    rw [h_eq, integral_add
      ((hgf_int.comp_fst (ν := γ)).sub (hg_int.mul_prod hf_int) |>.sub hfg_prod)
    (hgf_int.comp_snd (μ := γ))]; simp only [Pi.sub_apply]
    rw [integral_sub (f := fun a : ℝ × ℝ ↦ g a.1 * f a.1 - g a.1 * f a.2)
    (g := fun a : ℝ × ℝ ↦ g a.2 * f a.1)
    ((hgf_int.comp_fst (ν := γ)).sub (hg_int.mul_prod hf_int)) hfg_prod,
    integral_sub (f := fun a : ℝ × ℝ ↦ g a.1 * f a.1) (g := fun a : ℝ × ℝ ↦ g a.1 * f a.2)
    (hgf_int.comp_fst (ν := γ)) (hg_int.mul_prod hf_int),
    integral_fun_fst (fun t ↦ g t * f t), integral_fun_snd (fun t ↦ g t * f t),
    integral_prod_mul g f, show (∫ p : ℝ × ℝ, g p.2 * f p.1 ∂γ.prod γ) =
    ∫ p : ℝ × ℝ, f p.1 * g p.2 ∂γ.prod γ from
    integral_congr_ae (.of_forall fun _ ↦ mul_comm _ _), integral_prod_mul f g]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]; ring
  rw [hexpand, integral_indicator_one hB_meas] at hnonneg
  dsimp only [g, B] at hnonneg ⊢; linarith

/-- **Šidák's inequality**: for any centered multivariate Gaussian vector `(X_1, ..., X_m)` with
positive semidefinite covariance matrix `S` and any nonnegative thresholds `c_1, ..., c_m ≥ 0`,
the joint rectangle probability `P(∀ i, |X_i| ≤ c_i)` is at least the product of the marginal
probabilities `∏ i, P(|X_i| ≤ c_i)`. -/
theorem sidak_multivariateGaussian : ∀ {m : ℕ} (S : Matrix (Fin m) (Fin m) ℝ),
    S.PosSemidef → ∀ (c : Fin m → ℝ), (∀ i, 0 ≤ c i) →
    ∏ i : Fin m, (gaussianReal 0 (S i i).toNNReal).real {x : ℝ | |x| ≤ c i} ≤
      (multivariateGaussian 0 S).real {x : EuclideanSpace ℝ (Fin m) | ∀ i, |x i| ≤ c i}
  | 0, _, _, _, _ => by simp
  | d + 1, S, hS, c, hc => by
    classical
    let e : Fin d ⊕ Unit ≃ Fin (d + 1) :=
      { toFun := Sum.elim Fin.castSucc (fun _ ↦ Fin.last d)
        invFun := Fin.lastCases (Sum.inr ()) Sum.inl
        left_inv := fun k ↦ by rcases k with i | ⟨⟩ <;> simp
        right_inv := fun i ↦ Fin.lastCases (by simp) (fun j ↦ by simp) i }
    let S' := S.submatrix e e; have hS' := hS.submatrix e; have hS'₂₂ := hS'.submatrix Sum.inr
    let φ : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin d ⊕ Unit) :=
      fun x ↦ WithLp.toLp 2 (fun k ↦ x (e k))
    have hmap_S' : (multivariateGaussian 0 S).map φ = multivariateGaussian 0 S' := by
      have hm := TauCeti.Probability.map_comp_multivariateGaussian 0 hS e
      rwa [show (WithLp.toLp 2 fun k ↦ WithLp.ofLp (0 : EuclideanSpace ℝ (Fin (d + 1))) (e k)) = 0
      by ext; rfl] at hm
    let B₁ : Set (EuclideanSpace ℝ (Fin d)) := {u | ∀ i : Fin d, |u i| ≤ c (Fin.castSucc i)}
    let B₂ := {t : ℝ | |t| ≤ c (Fin.last d)}; have hB₁_meas : MeasurableSet B₁ := by
      rw [show B₁ = ⋂ i : Fin d, {u : EuclideanSpace ℝ (Fin d) | |u i| ≤ c (Fin.castSucc i)} by
      ext u; simp [B₁]]; exact MeasurableSet.iInter fun i ↦ measurableSet_le
        (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.norm measurable_const
    have hB₂_meas : MeasurableSet B₂ := measurableSet_le measurable_norm measurable_const
    have hB₁_conv : Convex ℝ B₁ := fun x hx y hy a b ha hb hab i ↦ by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have h1 := abs_add_le (a * x i) (b * y i)
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] at h1
      nlinarith [hx i, hy i, abs_nonneg (x i), abs_nonneg (y i)]
    have hB₁_symm : ∀ u ∈ B₁, -u ∈ B₁ := fun u hu i ↦ by
      simp only [PiLp.neg_apply, abs_neg]; exact hu i
    let γ_last := gaussianReal 0 (S (Fin.last d) (Fin.last d)).toNNReal
    let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2
      (fun i : Fin d ↦ S' (Sum.inl i) (Sum.inr ()) / S' (Sum.inr ()) (Sum.inr ()))
    let f : ℝ → ℝ := fun t ↦ (multivariateGaussian 0 S'.gaussianCondCov).real {u | u + t • v ∈ B₁}
    have hf0 : ∀ t, 0 ≤ f t := fun _ ↦ measureReal_nonneg
    have hf1 : ∀ t, f t ≤ 1 := fun _ ↦ (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    have hf_anti (s t : ℝ) (hst : |s| ≤ |t|) : f t ≤ f s := by
      rcases eq_or_ne t 0 with rfl | ht0
      · have hs0 : s = 0 := abs_nonpos_iff.mp (by simpa using hst); subst hs0; exact le_rfl
      · dsimp only [f]; rw [show s • v = (s / t) • (t • v) by rw [smul_smul, div_mul_cancel₀ s ht0]]
        exact anderson_multivariateGaussian_smul_le S'.gaussianCondCov hB₁_meas hB₁_conv hB₁_symm
          (t • v) (abs_le.mp (by rw [abs_div]; exact (div_le_one (abs_pos.mpr ht0)).mpr hst))
    let π_split : EuclideanSpace ℝ (Fin d ⊕ Unit) →
      EuclideanSpace ℝ Unit × EuclideanSpace ℝ (Fin d) :=
      fun y ↦ ((EuclideanSpace.sumEquivProd y).2, (EuclideanSpace.sumEquivProd y).1)
    let sng : ℝ → EuclideanSpace ℝ Unit := fun t ↦ WithLp.toLp 2 (fun _ : Unit ↦ t)
    let eval₀ : EuclideanSpace ℝ Unit → ℝ := fun x ↦ x ()
    have hπ_meas : Measurable π_split := by fun_prop
    have hsng_meas : Measurable sng := by fun_prop
    have heval_meas : Measurable eval₀ := by fun_prop
    have hsng_eq (t : ℝ) : EuclideanSpace.single (𝕜 := ℝ) () t = sng t := by
      ext ⟨⟩; simp [sng, EuclideanSpace.single]
    have hmarg : multivariateGaussian
        (EuclideanSpace.sumEquivProd (0 : EuclideanSpace ℝ (Fin d ⊕ Unit))).2
        (S'.submatrix Sum.inr Sum.inr) = γ_last.map sng := by
      have hm0 := EuclideanSpace.multivariateGaussian_eq_map_single (0 : EuclideanSpace ℝ Unit)
        (S'.submatrix Sum.inr Sum.inr)
      rw [show EuclideanSpace.single (𝕜 := ℝ) (ι := Unit) () = sng from funext hsng_eq] at hm0
      simpa [γ_last, S', e] using hm0
    have hkern_apply (t : ℝ) : (0 : EuclideanSpace ℝ (Fin d ⊕ Unit)).gaussianCondKernel S' (sng t) =
      (multivariateGaussian 0 S'.gaussianCondCov).map (fun u ↦ u + t • v) := by
      rw [← hsng_eq t, EuclideanSpace.gaussianCondKernel_apply,
      multivariateGaussian_eq_map_add_const]
      congr 1; ext u k; rw [PiLp.add_apply, PiLp.add_apply,
      EuclideanSpace.gaussianCondMean_apply_of_unique 0 hS'₂₂ (EuclideanSpace.single () t) k]
      simp only [PiLp.zero_apply, PUnit.default_eq_unit, Matrix.submatrix_apply,
      PiLp.single_eq_same, sub_zero, zero_add, PiLp.smul_apply, smul_eq_mul, add_right_inj, v]
      rw [mul_comm]; rfl
    have hf_meas : Measurable f := by
      rw [show f = fun t ↦ (((0 : EuclideanSpace ℝ (Fin d ⊕ Unit)).gaussianCondKernel S')
      (sng t) B₁).toReal from funext fun t ↦ by
      rw [hkern_apply t, Measure.map_apply (by fun_prop) hB₁_meas]; rfl]
      exact ((Kernel.measurable_coe _ hB₁_meas).comp hsng_meas).ennreal_toReal
    have hdisint {C : Set ℝ} (hC : MeasurableSet C) :
      (multivariateGaussian 0 S').real (π_split ⁻¹' ((eval₀ ⁻¹' C) ×ˢ B₁)) =
      ∫ t, C.indicator 1 t * f t ∂γ_last := by
      have hprod_meas := (hC.preimage heval_meas).prod hB₁_meas
      have h1 : (multivariateGaussian 0 S') (π_split ⁻¹' ((eval₀ ⁻¹' C) ×ˢ B₁)) =
          ∫⁻ t, C.indicator 1 t *
          ((0 : EuclideanSpace ℝ (Fin d ⊕ Unit)).gaussianCondKernel S') (sng t) B₁ ∂γ_last := by
        rw [← Measure.map_apply hπ_meas hprod_meas,
          EuclideanSpace.map_snd_fst_multivariateGaussian 0 hS',
          Measure.compProd_apply hprod_meas, hmarg,
          MeasureTheory.lintegral_map (Kernel.measurable_kernel_prodMk_left hprod_meas) hsng_meas]
        refine lintegral_congr_ae (.of_forall fun t ↦ ?_); dsimp only
        rw [show Prod.mk (sng t) ⁻¹' ((eval₀ ⁻¹' C) ×ˢ B₁) = if t ∈ C then B₁ else ∅ by
          refine Set.ext fun u ↦ ?_; by_cases ht : t ∈ C <;> simp [eval₀, sng, ht]]
        by_cases ht : t ∈ C <;> simp [ht, S']
      have hm_rhs : Measurable fun t : ℝ ↦ C.indicator (1 : ℝ → ℝ≥0∞) t *
          ((0 : EuclideanSpace ℝ (Fin d ⊕ Unit)).gaussianCondKernel S') (sng t) B₁ :=
        (measurable_const.indicator hC).mul ((Kernel.measurable_coe _ hB₁_meas).comp hsng_meas)
      have h_eq_fn : (fun t ↦ C.indicator 1 t * f t) = fun t ↦
          (C.indicator (1 : ℝ → ℝ≥0∞) t *
          ((0 : EuclideanSpace ℝ (Fin d ⊕ Unit)).gaussianCondKernel S') (sng t) B₁).toReal := by
        funext t; rw [ENNReal.toReal_mul]; by_cases ht : t ∈ C
        · simp only [ht, Set.indicator_of_mem, Pi.one_apply, ENNReal.toReal_one, one_mul, f]
          rw [hkern_apply t, Measure.map_apply (by fun_prop) hB₁_meas, Measure.real]; rfl
        · simp [ht]
      rw [Measure.real, h1, h_eq_fn,
        integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ ENNReal.toReal_nonneg)
          hm_rhs.ennreal_toReal.aestronglyMeasurable]
      congr 1; exact lintegral_congr_ae (.of_forall fun t ↦ (ENNReal.ofReal_toReal
        (ENNReal.mul_ne_top (by by_cases ht : t ∈ C <;> simp [ht]) (measure_ne_top _ _))).symm)
    have hrect_eq : (multivariateGaussian 0 S).real
      {x : EuclideanSpace ℝ (Fin (d + 1)) | ∀ i, |x i| ≤ c i} =
      ∫ t, B₂.indicator 1 t * f t ∂γ_last := by
      have hpre : φ ⁻¹' (π_split ⁻¹' ((eval₀ ⁻¹' B₂) ×ˢ B₁)) =
          {x : EuclideanSpace ℝ (Fin (d + 1)) | ∀ i, |x i| ≤ c i} := by
        refine Set.ext fun x ↦ ?_
        simp only [Set.mem_preimage, Set.mem_prod, Set.mem_ofPred_eq, φ, π_split, eval₀,
          B₁, B₂, e, EuclideanSpace.sumEquivProd]
        exact ⟨fun h i ↦ Fin.lastCases h.1 (fun j ↦ h.2 j) i,
          fun h ↦ ⟨h (Fin.last d), fun j ↦ h (Fin.castSucc j)⟩⟩
      rw [← hpre, Measure.real, ← Measure.map_apply (by fun_prop : Measurable φ)
        (hπ_meas ((hB₂_meas.preimage heval_meas).prod hB₁_meas)),
        hmap_S', ← Measure.real, hdisint hB₂_meas]
    have hmarg_eq : ∫ t, f t ∂γ_last =
      (multivariateGaussian 0 (S.submatrix Fin.castSucc Fin.castSucc)).real B₁ := by
      have hm := TauCeti.Probability.map_comp_multivariateGaussian 0 hS' Sum.inl
      rw [show (WithLp.toLp 2 fun k ↦
      WithLp.ofLp (0 : EuclideanSpace ℝ (Fin d ⊕ Unit)) (Sum.inl k)) = 0 by ext; rfl] at hm
      rw [← (by simp : ∫ t, (Set.univ : Set ℝ).indicator 1 t * f t ∂γ_last = ∫ t, f t ∂γ_last),
      ← hdisint MeasurableSet.univ,
      show S.submatrix Fin.castSucc Fin.castSucc = S'.submatrix Sum.inl Sum.inl from rfl,
      ← hm, Measure.real, Measure.real, Measure.map_apply (by fun_prop) hB₁_meas]
      congr 2; ext y; simp [π_split, eval₀, B₁, EuclideanSpace.sumEquivProd]
    rw [Fin.prod_univ_castSucc, mul_comm, hrect_eq]; refine (mul_le_mul_of_nonneg_left
      (sidak_multivariateGaussian (S.submatrix Fin.castSucc Fin.castSucc)
      (hS.submatrix Fin.castSucc) (fun i ↦ c (Fin.castSucc i)) fun i ↦ hc _)
      measureReal_nonneg).trans ?_
    change γ_last.real B₂ *
      (multivariateGaussian 0 (S.submatrix Fin.castSucc Fin.castSucc)).real B₁ ≤ _
    rw [← hmarg_eq]
    exact chebyshev_antitone_abs_indicator_le hf_meas hf0 hf1 hf_anti (hc (Fin.last d))

end SidakInequality

end ProbabilityTheory

