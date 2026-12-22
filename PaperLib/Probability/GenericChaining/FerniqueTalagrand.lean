/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.GenericChaining.Defs
public import PaperLib.Probability.GenericChaining.DualSudakov
public import PaperLib.Probability.GenericChaining.GrowthFunctional
public import PaperLib.Probability.GenericChaining.Supremum
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Moments.SubGaussian

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.Probability.Distributions.Gaussian.Concentration
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Basic
import TauCeti.Probability.Distributions.Gaussian.Maximum
import TauCeti.Probability.Distributions.Gaussian.MixedMoments
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Topology.MetricSpace.Lipschitz.Basic

/-!
# Fernique–Talagrand Majorizing Measure Theorem

Proves the dimension-free, universal-constant Fernique–Talagrand majorizing measure theorem for
canonical Gaussian processes on any finite-dimensional real inner product space `E` under
`stdGaussian E`, together with dimension-free convex-hull invariance of `γ₂` on arbitrary subsets.

## Main declarations

* **Gaussian width & Borell–TIS concentration**: `gaussianWidthFinset`,
  `hasSubgaussianMGF_sup'_inner_sub_integral`, `integral_sup'_gaussianWidthFinset_sub_le`.
* **Sudakov–Fernique & Sudakov minoration**: `sudakov_fernique_le`,
  `sudakov_minoration_inner`.
* **Fernique–Talagrand & convex-hull invariance**: `ferniqueTalagrandUpperConst`,
  `ferniqueTalagrandLowerConst`, `gamma2_le_const_mul_gaussianWidthFinset`,
  `gaussianWidthFinset_le_six_mul_gamma2`, `fernique_talagrand_two_sided`,
  `ennrealGamma2_convexHull_le_const_mul_ennrealGamma2`,
  `gamma2_convexHull_set_le_const_mul_gamma2`, `gamma2_convexHull_le_const_mul_gamma2`,
  `gamma2_le_const_mul_gamma2_of_subset_convexHull`, `exists_fernique_talagrand_witness_fin_two`.

## References

* Shih-Yu Chang, *Geometric Approach For Majorizing Measures on Hadamard Manifolds*,
  arXiv:2208.03400 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set Filter
open scoped BigOperators ENNReal NNReal Topology RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Canonical Gaussian Width and Borell–TIS Concentration -/

section GaussianWidth

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E]

/-- Canonical Gaussian width `𝔼[max_{t ∈ A} ⟪t, g⟫]` under `stdGaussian E` (`0` if `A = ∅`). -/
def gaussianWidthFinset (A : Finset E) : ℝ :=
  if hA : A.Nonempty then ∫ g, A.sup' hA (fun t ↦ ⟪t, g⟫) ∂stdGaussian E else 0

lemma gaussianWidthFinset_def (A : Finset E) : gaussianWidthFinset A =
    if hA : A.Nonempty then ∫ g, A.sup' hA (fun t ↦ ⟪t, g⟫) ∂stdGaussian E else 0 := rfl

@[simp, grind =] theorem gaussianWidthFinset_empty :
    gaussianWidthFinset (∅ : Finset E) = 0 := by simp [gaussianWidthFinset]

theorem gaussianWidthFinset_of_nonempty {A : Finset E} (hA : A.Nonempty) :
    gaussianWidthFinset A = ∫ g, A.sup' hA (fun t ↦ ⟪t, g⟫) ∂stdGaussian E := dite_eq_left hA

variable [BorelSpace E]

private lemma integrable_inner_stdGaussian (x : E) :
    Integrable (fun g ↦ ⟪x, g⟫) (stdGaussian E) :=
  (TauCeti.Probability.memLp_inner_stdGaussian x 1 (by simp)).integrable le_rfl

private lemma integrable_sup'_inner_stdGaussian {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (a : ι → E) : Integrable (fun g ↦ s.sup' hs (fun i ↦ ⟪a i, g⟫)) (stdGaussian E) :=
  integrable_finset_sup' hs fun i _ ↦ integrable_inner_stdGaussian (a i)

private lemma integral_add_const_prob {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Integrable f μ) (c : ℝ) :
    ∫ x, (f x + c) ∂μ = (∫ x, f x ∂μ) + c := by
  rw [integral_add hf (integrable_const c), integral_const, probReal_univ, one_smul]

@[simp, grind =] theorem gaussianWidthFinset_singleton (x : E) :
    gaussianWidthFinset ({x} : Finset E) = 0 := by
  rw [gaussianWidthFinset_of_nonempty (Finset.singleton_nonempty x)]
  simp [TauCeti.Probability.integral_inner_stdGaussian]

/-- Translation invariance of `gaussianWidthFinset`. -/
theorem gaussianWidthFinset_shift (A : Finset E) (x₀ : E) (hA : A.Nonempty) :
    ∫ g, A.sup' hA (fun t ↦ ⟪t - x₀, g⟫) ∂stdGaussian E = gaussianWidthFinset A := by
  rw [gaussianWidthFinset_of_nonempty hA]
  have hfun : (fun g ↦ A.sup' hA (fun t ↦ ⟪t - x₀, g⟫)) =
      fun g ↦ A.sup' hA (fun t ↦ ⟪t, g⟫) - ⟪x₀, g⟫ := funext fun g ↦ by
    rw [Finset.sup'_congr hA rfl fun t _ ↦ inner_sub_left t x₀ g]
    exact le_antisymm (Finset.sup'_le _ _ fun t ht ↦ sub_le_sub_right
      (Finset.le_sup' (fun s ↦ ⟪s, g⟫) ht) _) (sub_le_iff_le_add.mpr <| Finset.sup'_le _ _
        fun t ht ↦ sub_le_iff_le_add.mp (Finset.le_sup' (fun s ↦ ⟪s, g⟫ - ⟪x₀, g⟫) ht))
  have hsup : Integrable (fun g ↦ A.sup' hA (fun t ↦ ⟪t, g⟫)) (stdGaussian E) :=
    integrable_sup'_inner_stdGaussian hA id
  rw [hfun, integral_sub hsup (integrable_inner_stdGaussian x₀),
    TauCeti.Probability.integral_inner_stdGaussian, sub_zero]

/-- Nonnegativity of `gaussianWidthFinset`. -/
theorem gaussianWidthFinset_nonneg (A : Finset E) : 0 ≤ gaussianWidthFinset A := by
  by_cases hA : A.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hA; rw [← gaussianWidthFinset_shift A x₀ ⟨x₀, hx₀⟩]
    exact integral_nonneg fun g ↦ by
      simpa [sub_self, inner_zero_left] using Finset.le_sup' (f := fun t ↦ ⟪t - x₀, g⟫) hx₀
  · rw [gaussianWidthFinset_def, dite_eq_right hA]

/-- Subset monotonicity of `gaussianWidthFinset`. -/
theorem gaussianWidthFinset_mono {A B : Finset E} (hAB : A ⊆ B) :
    gaussianWidthFinset A ≤ gaussianWidthFinset B := by
  by_cases hA : A.Nonempty
  · rw [gaussianWidthFinset_of_nonempty hA, gaussianWidthFinset_of_nonempty (hA.mono hAB)]
    exact integral_mono (integrable_sup'_inner_stdGaussian hA id)
      (integrable_sup'_inner_stdGaussian (hA.mono hAB) id)
      fun g ↦ Finset.sup'_le _ _ fun t ht ↦ Finset.le_sup' (fun s ↦ ⟪s, g⟫) (hAB ht)
  · rw [gaussianWidthFinset_def, dite_eq_right hA]; exact gaussianWidthFinset_nonneg B

/-- Every finite subset of the convex hull of `A` has Gaussian width at most that of `A`. -/
theorem gaussianWidthFinset_le_of_subset_convexHull {A B : Finset E}
    (hB : (B : Set E) ⊆ convexHull ℝ (A : Set E)) :
    gaussianWidthFinset B ≤ gaussianWidthFinset A := by
  by_cases hBne : B.Nonempty
  · have hAne : A.Nonempty := by
      obtain ⟨y, hy⟩ := hBne; by_contra hAe
      rw [Finset.not_nonempty_iff_eq_empty] at hAe; have hyc := hB hy; simp [hAe] at hyc
    rw [gaussianWidthFinset_of_nonempty hBne, gaussianWidthFinset_of_nonempty hAne]
    refine integral_mono (integrable_sup'_inner_stdGaussian hBne id)
      (integrable_sup'_inner_stdGaussian hAne id) fun g ↦ Finset.sup'_le _ _ fun y hy ↦ ?_
    obtain ⟨ι, _, w, z, hw0, hw1, hzA, rfl⟩ := mem_convexHull_iff_exists_fintype.mp (hB hy)
    calc ⟪∑ i : ι, w i • z i, g⟫ = ∑ i : ι, w i * ⟪z i, g⟫ := by
          rw [sum_inner]; exact Finset.sum_congr rfl fun i _ ↦ real_inner_smul_left _ _ _
      _ ≤ ∑ i : ι, w i * A.sup' hAne (fun t ↦ ⟪t, g⟫) := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (Finset.le_sup' (fun t ↦ ⟪t, g⟫) (hzA i)) (hw0 i)
      _ = A.sup' hAne (fun t ↦ ⟪t, g⟫) := by rw [← Finset.sum_mul, hw1, one_mul]
  · rw [gaussianWidthFinset_def, dite_eq_right hBne]; exact gaussianWidthFinset_nonneg A

end GaussianWidth

section BorellTIS

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Borell–TIS sub-Gaussian concentration for finite Gaussian suprema.** -/
theorem hasSubgaussianMGF_sup'_inner_sub_integral {A : Finset E} (hA : A.Nonempty) (x₀ : E)
    {σ : ℝ≥0} (hσ : ∀ t ∈ A, ‖t - x₀‖ ≤ σ) :
    HasSubgaussianMGF (fun g ↦ A.sup' hA (fun t ↦ ⟪t - x₀, g⟫) - gaussianWidthFinset A)
      (NNReal.pi ^ 2 / 4 * σ ^ 2) (stdGaussian E) := by
  have hlip : LipschitzWith σ (fun g : E ↦ A.sup' hA (fun t ↦ ⟪t - x₀, g⟫)) :=
    (TauCeti.lipschitzWith_finset_sup'_apply (K := fun _ ↦ σ) hA fun t ht ↦
      (innerSL ℝ (t - x₀)).lipschitzWith.weaken <| by
        rw [← NNReal.coe_le_coe, coe_nnNorm, innerSL_apply_norm]
        exact hσ t ht).weaken (Finset.sup_le fun _ _ ↦ le_rfl)
  simpa [gaussianWidthFinset_shift A x₀ hA] using
    hlip.hasSubgaussianMGF_stdGaussian_sub_integral

/-- Uniform expected lower-tail deviation bound across `m` subsets of radius `σ`. -/
theorem integral_sup'_gaussianWidthFinset_sub_le {m : ℕ} [NeZero m]
    (H : Fin m → Finset E) (hH : ∀ i, (H i).Nonempty) (x : Fin m → E)
    {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ : ∀ i, ∀ t ∈ H i, ‖t - x i‖ ≤ σ) :
    ∫ g, Finset.univ.sup' Finset.univ_nonempty
        (fun i ↦ gaussianWidthFinset (H i) - (H i).sup' (hH i) (fun t ↦ ⟪t - x i, g⟫))
        ∂stdGaussian E ≤
      (Real.pi / Real.sqrt 2) * σ * Real.sqrt (Real.log (2 * m)) := by
  let Y : Fin m → E → ℝ := fun i g ↦
    gaussianWidthFinset (H i) - (H i).sup' (hH i) (fun t ↦ ⟪t - x i, g⟫)
  let Z : E → ℝ := fun g ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ Y i g)
  have hsub : ∀ i : Fin m,
      HasSubgaussianMGF (Y i) (NNReal.pi ^ 2 / 4 * σ.toNNReal ^ 2) (stdGaussian E) := fun i ↦
    (hasSubgaussianMGF_sup'_inner_sub_integral (hH i) (x i) (σ := σ.toNNReal)
      (fun t ht ↦ by simpa [Real.coe_toNNReal σ hσ0] using hσ i t ht)).neg.congr
      (ae_of_all _ fun g ↦ by simp [Y])
  rcases eq_or_lt_of_le hσ0 with rfl | hσpos
  · have hZ0 : Z =ᵐ[stdGaussian E] 0 := by
      filter_upwards [ae_all_iff.mpr fun i ↦ (by simpa using hsub i :
        HasSubgaussianMGF (Y i) 0 (stdGaussian E)).ae_eq_zero_of_hasSubgaussianMGF_zero] with g hg
      simp [Z, hg]
    change ∫ g, Z g ∂stdGaussian E ≤ _; rw [integral_congr_ae hZ0]; simp
  have hm_pos : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
  have hlog_pos : 0 < Real.log (2 * m) := Real.log_pos (by linarith)
  set c : ℝ := Real.pi ^ 2 / 4 * σ ^ 2
  have hc_coe : ((NNReal.pi ^ 2 / 4 * σ.toNNReal ^ 2 : ℝ≥0) : ℝ) = c := by
    simp [c, NNReal.coe_real_pi, Real.coe_toNNReal σ hσ0]
  set t : ℝ := 2 * Real.sqrt 2 * Real.sqrt (Real.log (2 * m)) / (Real.pi * σ)
  have ht : 0 < t := by positivity
  have hexp_pt : ∀ g, Real.exp (t * Z g) ≤ ∑ i : Fin m, Real.exp (t * Y i g) := fun g ↦ by
    obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j ↦ Y j g)
    change Real.exp (t * Finset.univ.sup' Finset.univ_nonempty (fun j ↦ Y j g)) ≤ _; rw [heq]
    exact Finset.single_le_sum (f := fun j ↦ Real.exp (t * Y j g))
      (fun _ _ ↦ (Real.exp_pos _).le) hi
  have hexp_Z_int : Integrable (fun g ↦ Real.exp (t * Z g)) (stdGaussian E) :=
    (integrable_finsetSum Finset.univ fun i _ ↦ (hsub i).integrable_exp_mul t).mono'
      (Real.continuous_exp.comp (continuous_const.mul <| Continuous.finset_sup'_apply
        Finset.univ_nonempty (f := fun i g ↦ Y i g) fun i _ ↦ continuous_const.sub
          (Continuous.finset_sup'_apply (hH i) (f := fun t g ↦ ⟪t - x i, g⟫)
            fun _ _ ↦ by fun_prop))).aestronglyMeasurable
      (ae_of_all _ fun g ↦ by rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hexp_pt g)
  have hsum_bound : Real.exp (t * ∫ g, Z g ∂stdGaussian E) ≤
      (2 * m : ℝ) * Real.exp (c * t ^ 2 / 2) :=
    (integral_const_mul t Z ▸ convexOn_exp.map_integral_le continuous_exp.continuousOn isClosed_univ
      (ae_of_all _ fun _ ↦ mem_univ _) ((integrable_finset_sup' _ fun i _ ↦
        (hsub i).integrable).const_mul t) hexp_Z_int).trans <|
    calc ∫ g, Real.exp (t * Z g) ∂stdGaussian E
        ≤ ∑ i : Fin m, ∫ g, Real.exp (t * Y i g) ∂stdGaussian E :=
          (integral_mono hexp_Z_int (integrable_finsetSum _ fun i _ ↦
            (hsub i).integrable_exp_mul t) hexp_pt).trans_eq
            (integral_finsetSum _ fun i _ ↦ (hsub i).integrable_exp_mul t)
      _ ≤ ∑ _i : Fin m, Real.exp (c * t ^ 2 / 2) :=
          Finset.sum_le_sum fun i _ ↦ by simpa [mgf, hc_coe] using (hsub i).mgf_le t
      _ ≤ (2 * m : ℝ) * Real.exp (c * t ^ 2 / 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; gcongr; linarith
  have hlin : t * ∫ g, Z g ∂stdGaussian E ≤ Real.log (2 * m) + c * t ^ 2 / 2 :=
    Real.exp_le_exp.mp <| by rwa [Real.exp_add, Real.exp_log (by linarith)]
  have hct : c * t ^ 2 / 2 = Real.log (2 * m) := by
    simp only [c, t]; field_simp [Real.pi_pos.ne', hσpos.ne']
    rw [Real.sq_sqrt zero_le_two, Real.sq_sqrt hlog_pos.le]; ring
  have hprod : t * ((Real.pi / Real.sqrt 2) * σ * Real.sqrt (Real.log (2 * m))) =
      2 * Real.log (2 * m) := by
    simp only [t]; field_simp [Real.pi_pos.ne', hσpos.ne', (Real.sqrt_pos.mpr zero_lt_two).ne']
    nlinarith [Real.mul_self_sqrt hlog_pos.le]
  change ∫ g, Z g ∂stdGaussian E ≤ _
  exact le_of_mul_le_mul_left (by linarith : t * ∫ g, Z g ∂stdGaussian E ≤ _) ht

end BorellTIS

/-! ### 2. Sudakov–Fernique Gaussian Comparison and Sudakov Minoration -/

section SudakovFernique

private lemma lse_bounds_finset {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {β : ℝ} (hβ : 0 < β) (f : ι → ℝ) :
    s.sup' hs f ≤ β⁻¹ * Real.log (∑ i ∈ s, Real.exp (β * f i)) ∧
    β⁻¹ * Real.log (∑ i ∈ s, Real.exp (β * f i)) ≤ s.sup' hs f + β⁻¹ * Real.log s.card := by
  have hcard : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  have hSpos : 0 < ∑ i ∈ s, Real.exp (β * f i) := Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hs
  refine ⟨?_, ?_⟩
  · obtain ⟨i₀, hi₀, heq⟩ := Finset.exists_mem_eq_sup' hs f
    rw [heq, ← mul_le_mul_iff_right₀ hβ, mul_inv_cancel_left₀ hβ.ne']
    exact Real.log_exp (β * f i₀) ▸ Real.log_le_log (Real.exp_pos _)
      (Finset.single_le_sum (f := fun i ↦ Real.exp (β * f i)) (fun _ _ ↦ (Real.exp_pos _).le) hi₀)
  · have h1 : ∑ i ∈ s, Real.exp (β * f i) ≤ ∑ _i ∈ s, Real.exp (β * s.sup' hs f) :=
      Finset.sum_le_sum fun i hi ↦ Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (Finset.le_sup' (f := f) hi) hβ.le)
    exact (mul_le_mul_of_nonneg_left ((Real.log_le_log hSpos (by simpa using h1)).trans_eq
      (by rw [Real.log_mul hcard.ne' (Real.exp_pos _).ne', Real.log_exp]))
        (inv_pos.mpr hβ).le).trans_eq (by field_simp [hβ.ne']; ring)

private lemma integrable_lse_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {β : ℝ} (hβ : 0 < β) (a : ι → E) :
    Integrable (fun g ↦ β⁻¹ * Real.log (∑ i ∈ s, Real.exp (β * ⟪a i, g⟫))) (stdGaussian E) := by
  have herr : 0 ≤ β⁻¹ * Real.log s.card :=
    mul_nonneg (inv_pos.mpr hβ).le (Real.log_nonneg (by exact_mod_cast hs.card_pos))
  refine ((integrable_sup'_inner_stdGaussian hs a).abs.add
    (integrable_const (β⁻¹ * Real.log s.card))).mono'
    (continuous_const.mul ((continuous_finsetSum _ fun i _ ↦ by fun_prop).log
      fun _ ↦ (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hs).ne')).aestronglyMeasurable
    (ae_of_all _ fun g ↦ ?_)
  have ⟨hlo, hhi⟩ := lse_bounds_finset hs hβ (fun i ↦ ⟪a i, g⟫)
  rw [Real.norm_eq_abs, abs_le]; simp only [Pi.add_apply]
  constructor <;> linarith [neg_abs_le (s.sup' hs (fun i ↦ ⟪a i, g⟫)),
    le_abs_self (s.sup' hs (fun i ↦ ⟪a i, g⟫))]

private lemma integral_inner_mul_eq_integral_fderiv_stdGaussian
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {f : E → ℝ} {M D : ℝ}
    (hf : Differentiable ℝ f) (hM : ∀ g, |f g| ≤ M) (hD : ∀ g, ‖fderiv ℝ f g‖ ≤ D) (v : E) :
    ∫ g, ⟪v, g⟫ * f g ∂stdGaussian E = ∫ g, fderiv ℝ f g v ∂stdGaussian E := by
  by_cases hv : v = 0; · subst hv; simp
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let u : E := (‖v‖)⁻¹ • v; have hu_norm : ‖u‖ = 1 := by simp [u, norm_smul, hv_pos.ne']
  have hv_eq : v = ‖v‖ • u := by simp [u, smul_smul, hv_pos.ne']
  have h1d : ∫ g, ⟪u, g⟫ * f g ∂stdGaussian E = ∫ g, fderiv ℝ f g u ∂stdGaussian E := by
    let i0 : Fin (Module.finrank ℝ E) := ⟨0, Module.finrank_pos_iff.mpr ⟨⟨u, 0, fun h0 ↦ by
      rw [h0, norm_zero] at hu_norm; norm_num at hu_norm⟩⟩⟩
    obtain ⟨b, hb0⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
      (𝕜 := ℝ) (E := E) (ι := Fin (Module.finrank ℝ E)) (by simp) (v := fun _ ↦ u) (s := {i0})
      (orthonormal_iff_ite.mpr fun x y ↦ by
        have hxy : x = y := Subtype.ext ((Set.mem_singleton_iff.mp x.property).trans
          (Set.mem_singleton_iff.mp y.property).symm)
        subst hxy; simp [hu_norm])
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt i0.isLt)
    let b' : OrthonormalBasis (Fin (d + 1)) ℝ E := b.reindex (finCongr hd)
    have hb0' : b' 0 = u := by
      simp only [b', OrthonormalBasis.reindex_apply]
      convert hb0 i0 (Set.mem_singleton i0) using 2
      ext; simp [i0]
    let Φ : (Fin (d + 1) → ℝ) → E := fun x ↦ ∑ i, x i • b' i
    have hΦ_cont : Continuous Φ := continuous_finsetSum _ fun _ _ ↦ by fun_prop
    let μpi : Measure (Fin (d + 1) → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
    have hstd : stdGaussian E = μpi.map Φ := stdGaussian_eq_map_pi_orthonormalBasis b'
    have hinner_Φ : ∀ x : Fin (d + 1) → ℝ, ⟪u, Φ x⟫ = x 0 := fun x ↦ by
      rw [← hb0']; simp only [Φ, inner_sum, real_inner_smul_right]
      rw [Finset.sum_eq_single 0 (fun _ _ hi ↦ by simp [b'.orthonormal.2 hi.symm])
        (fun h0 ↦ (h0 (Finset.mem_univ 0)).elim)]; simp [b'.orthonormal.1 0]
    rw [hstd, integral_map hΦ_cont.measurable.aemeasurable
        (hstd ▸ ((innerSL ℝ u).continuous.mul hf.continuous).aestronglyMeasurable),
      integral_map hΦ_cont.measurable.aemeasurable (hstd ▸ ((ContinuousLinearMap.apply ℝ ℝ u
        ).measurable.comp (measurable_fderiv ℝ f)).aestronglyMeasurable)]
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0).symm
    let ν : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1
    have hmp : MeasurePreserving e ((gaussianReal 0 1).prod ν) μpi :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ gaussianReal 0 1) 0).symm
    have hL_p : Integrable (fun p : ℝ × (Fin d → ℝ) ↦ ⟪u, Φ (e p)⟫ * f (Φ (e p)))
        ((gaussianReal 0 1).prod ν) := (hmp.integrable_comp_emb e.measurableEmbedding).mpr
      ((((MeasureTheory.measurePreserving_eval (fun _ : Fin (d + 1) ↦ gaussianReal 0 1)
          0).integrable_comp_of_integrable
            (TauCeti.Probability.integrable_abs_gaussianReal 0 1)).const_mul M).mono'
        (((innerSL ℝ u).continuous.comp hΦ_cont).mul
          (hf.continuous.comp hΦ_cont)).aestronglyMeasurable (ae_of_all _ fun x ↦ by
            rw [hinner_Φ x, Real.norm_eq_abs, abs_mul, mul_comm M]
            exact mul_le_mul_of_nonneg_left (hM (Φ x)) (abs_nonneg _)) :
          Integrable (fun x : Fin (d + 1) → ℝ ↦ ⟪u, Φ x⟫ * f (Φ x)) μpi)
    have hR_p : Integrable (fun p : ℝ × (Fin d → ℝ) ↦ fderiv ℝ f (Φ (e p)) u)
        ((gaussianReal 0 1).prod ν) := (hmp.integrable_comp_emb e.measurableEmbedding).mpr
      (Integrable.of_bound (((ContinuousLinearMap.apply ℝ ℝ u).measurable.comp
        ((measurable_fderiv ℝ f).comp hΦ_cont.measurable)).aestronglyMeasurable) D
        (ae_of_all _ fun x ↦ (ContinuousLinearMap.le_opNorm _ _).trans
          (by rw [hu_norm, mul_one]; exact hD (Φ x))) :
          Integrable (fun x : Fin (d + 1) → ℝ ↦ fderiv ℝ f (Φ x) u) μpi)
    rw [← hmp.integral_comp' (g := fun x ↦ ⟪u, Φ x⟫ * f (Φ x)),
      ← hmp.integral_comp' (g := fun x ↦ fderiv ℝ f (Φ x) u),
      integral_prod_symm _ hL_p, integral_prod_symm _ hR_p]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    let γ : ℝ → E := fun t ↦ Φ (e (t, y))
    have hγ_d : ∀ t : ℝ, HasDerivAt γ u t := fun t ↦ by
      rw [show γ = fun s ↦ s • u + ∑ j : Fin d, y j • b' j.succ from
        funext fun s ↦ by simp [γ, Φ, Fin.sum_univ_succ, hb0', e]]
      simpa using ((hasDerivAt_id t).smul_const u).add_const (∑ j : Fin d, y j • b' j.succ)
    have hγ_c : Continuous γ := continuous_iff_continuousAt.mpr fun t ↦ (hγ_d t).continuousAt
    have hfγ : ∀ t, HasDerivAt (fun s ↦ f (γ s)) (fderiv ℝ f (γ t) u) t :=
      fun t ↦ (hf (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ_d t)
    have hd_eq : deriv (fun s ↦ f (γ s)) = fun t ↦ fderiv ℝ f (γ t) u :=
      funext fun t ↦ (hfγ t).deriv
    have hinner_e : ∀ t : ℝ, ⟪u, γ t⟫ = t := fun t ↦ by simpa [γ, e] using hinner_Φ (e (t, y))
    simpa only [hinner_e, hd_eq, γ] using
      TauCeti.Probability.integral_mul_eq_integral_deriv_gaussianReal
        (fun s ↦ f (γ s)) (fun t ↦ (hfγ t).differentiableAt)
        (((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul M).mono'
          (continuous_id.mul (hf.continuous.comp hγ_c)).aestronglyMeasurable
          (ae_of_all _ fun t ↦ by rw [Real.norm_eq_abs, abs_mul, mul_comm M]
                                  exact mul_le_mul_of_nonneg_left (hM (γ t)) (abs_nonneg t)))
        (hd_eq ▸ Integrable.of_bound (((ContinuousLinearMap.apply ℝ ℝ u).measurable.comp
          ((measurable_fderiv ℝ f).comp hγ_c.measurable)).aestronglyMeasurable) D
          (ae_of_all _ fun t ↦ (ContinuousLinearMap.le_opNorm _ _).trans
            (by rw [hu_norm, mul_one]; exact hD (γ t))))
  calc ∫ g, ⟪v, g⟫ * f g ∂stdGaussian E
      = ‖v‖ * ∫ g, ⟪u, g⟫ * f g ∂stdGaussian E := by
        rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun g ↦ by
          dsimp only; conv_lhs => rw [hv_eq]; rw [real_inner_smul_left, mul_assoc])
    _ = ∫ g, fderiv ℝ f g v ∂stdGaussian E := by
        rw [h1d, ← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun g ↦ by
          dsimp only; conv_rhs => rw [hv_eq, map_smul, smul_eq_mul])

private lemma sum_weights_gram_eq_half_sum_sq_norm
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}
    (w : Fin m → ℝ) (hw : ∑ i : Fin m, w i = 1) (z : Fin m → E) :
    ∑ i : Fin m, w i * (⟪z i, z i⟫ - ∑ j : Fin m, w j * ⟪z j, z i⟫) =
      (1 / 2 : ℝ) * ∑ i : Fin m, ∑ j : Fin m, w i * w j * ‖z i - z j‖ ^ 2 := by
  have hnorm : ∀ i j : Fin m, ‖z i - z j‖ ^ 2 = ⟪z i, z i⟫ + ⟪z j, z j⟫ - 2 * ⟪z j, z i⟫ :=
    fun i j ↦ by
      rw [norm_sub_sq_real, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
        real_inner_comm (z i) (z j)]; ring
  simp_rw [hnorm, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h1 : ∀ a : Fin m → ℝ, ∑ i : Fin m, ∑ j : Fin m, w i * w j * a i = ∑ i : Fin m, w i * a i :=
    fun a ↦ Finset.sum_congr rfl fun i _ ↦ by
      rw [show ∑ j : Fin m, w i * w j * a i = (∑ j : Fin m, w j) * (w i * a i) by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, hw, one_mul]
  have h2 : ∑ i : Fin m, ∑ j : Fin m, w i * w j * ⟪z j, z j⟫ = ∑ i : Fin m, w i * ⟪z i, z i⟫ := by
    rw [Finset.sum_comm]; refine (Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦
      by ring).trans (h1 fun j ↦ ⟪z j, z j⟫)
  have h3 : ∑ i : Fin m, ∑ j : Fin m, w i * w j * (2 * ⟪z j, z i⟫) =
      2 * ∑ i : Fin m, w i * ∑ j : Fin m, w j * ⟪z j, z i⟫ := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1 (fun i ↦ ⟪z i, z i⟫), h2, h3]; ring

private lemma integral_inner_mul_softmax_stdGaussian
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {m : ℕ} [NeZero m]
    (s : ℝ) (z : Fin m → E) (c : Fin m → ℝ) (i : Fin m) :
    let S : E → ℝ := fun g ↦ ∑ j : Fin m, Real.exp (s * ⟪z j, g⟫ + c j)
    let w : Fin m → E → ℝ := fun j g ↦ Real.exp (s * ⟪z j, g⟫ + c j) / S g
    ∫ g, ⟪z i, g⟫ * w i g ∂stdGaussian E =
      ∫ g, s * w i g * (⟪z i, z i⟫ - ∑ j : Fin m, w j g * ⟪z j, z i⟫) ∂stdGaussian E := by
  intro S w
  have hSpos : ∀ g, 0 < S g := fun _ ↦
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hw_nn : ∀ j g, 0 ≤ w j g := fun j g ↦ div_nonneg (Real.exp_pos _).le (hSpos g).le
  have hw_le : ∀ j g, w j g ≤ 1 := fun j g ↦
    (div_self (hSpos g).ne' ▸ (Finset.sum_div ..).symm : ∑ k : Fin m, w k g = 1) ▸
      Finset.single_le_sum (f := fun k ↦ w k g) (fun k _ ↦ hw_nn k g) (Finset.mem_univ j)
  have hfd : ∀ g, HasFDerivAt (w i)
      ((s * w i g) • (innerSL ℝ (z i) - ∑ j : Fin m, w j g • innerSL ℝ (z j))) g := fun g ↦ by
    have hE : ∀ j, HasFDerivAt (fun x ↦ Real.exp (s * ⟪z j, x⟫ + c j))
        ((Real.exp (s * ⟪z j, g⟫ + c j) * s) • innerSL ℝ (z j)) g := fun j ↦ by
      have h1 : HasFDerivAt (fun x ↦ s * ⟪z j, x⟫ + c j) (s • innerSL ℝ (z j)) g :=
        ((innerSL ℝ (z j)).hasFDerivAt.const_mul s).add_const (c j)
      convert h1.exp using 1; ext v; simp [innerSL_apply_apply]; ring
    have hSinv : HasFDerivAt (fun x ↦ (S x)⁻¹)
        ((-(S g ^ 2)⁻¹) • ∑ j : Fin m, (Real.exp (s * ⟪z j, g⟫ + c j) * s) • innerSL ℝ (z j)) g :=
      by convert (hasDerivAt_inv (hSpos g).ne').comp_hasFDerivAt g
          (HasFDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦ hE j) using 1; ext v; simp
    convert (hE i).mul hSinv using 1
    · ext x; simp [w, div_eq_mul_inv]
    · ext v; simp only [w, add_apply, sub_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply,
        innerSL_apply_apply, smul_eq_mul]
      rw [mul_sub, Finset.mul_sum, sub_eq_add_neg, add_comm, ← Finset.sum_neg_distrib,
        Finset.mul_sum, Finset.mul_sum]
      exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ ↦ by field_simp [(hSpos g).ne'])
        (by field_simp [(hSpos g).ne'])
  have hD : ∀ g, ‖fderiv ℝ (w i) g‖ ≤ |s| * (‖z i‖ + ∑ j : Fin m, ‖z j‖) := fun g ↦ by
    rw [(hfd g).fderiv, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn i g)]
    have hs : ‖∑ j : Fin m, w j g • innerSL ℝ (z j)‖ ≤ ∑ j : Fin m, ‖z j‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by
        rw [norm_smul, Real.norm_of_nonneg (hw_nn j g), innerSL_apply_norm]
        exact mul_le_of_le_one_left (norm_nonneg _) (hw_le j g))
    exact mul_le_mul (mul_le_of_le_one_right (abs_nonneg s) (hw_le i g))
      ((norm_sub_le _ _).trans (by rw [innerSL_apply_norm]; linarith)) (norm_nonneg _)
      (abs_nonneg s)
  rw [integral_inner_mul_eq_integral_fderiv_stdGaussian (fun g ↦ (hfd g).differentiableAt)
    (fun g ↦ abs_of_nonneg (hw_nn i g) ▸ hw_le i g) hD (z i)]
  exact integral_congr_ae (ae_of_all _ fun g ↦ by
    dsimp only; rw [(hfd g).fderiv]; simp [smul_eq_mul, innerSL_apply_apply])

private lemma integral_sum_softmax_dZ_nonneg {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [MeasurableSpace E₁] [BorelSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    [MeasurableSpace E₂] [BorelSpace E₂]
    {m : ℕ} [NeZero m] (x : Fin m → E₁) (y : Fin m → E₂)
    (hsq : ∀ i j : Fin m, ‖x i - x j‖ ^ 2 ≤ ‖y i - y j‖ ^ 2)
    {β : ℝ} (hβ : 0 < β) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) (Real.pi / 2)) :
    let Z : Fin m → E₁ × E₂ → ℝ := fun i p ↦ Real.cos θ * ⟪x i, p.1⟫ + Real.sin θ * ⟪y i, p.2⟫
    let dZ : Fin m → E₁ × E₂ → ℝ := fun i p ↦ -Real.sin θ * ⟪x i, p.1⟫ + Real.cos θ * ⟪y i, p.2⟫
    let w : Fin m → E₁ × E₂ → ℝ := fun i p ↦
      Real.exp (β * Z i p) / ∑ j : Fin m, Real.exp (β * Z j p)
    0 ≤ ∫ p, (∑ i : Fin m, w i p * dZ i p) ∂(stdGaussian E₁).prod (stdGaussian E₂) := by
  intro Z dZ w
  let μ : Measure (E₁ × E₂) := (stdGaussian E₁).prod (stdGaussian E₂)
  let S : E₁ × E₂ → ℝ := fun p ↦ ∑ j : Fin m, Real.exp (β * Z j p)
  have hSpos : ∀ p, 0 < S p := fun _ ↦
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hw_nn : ∀ i p, 0 ≤ w i p := fun i p ↦ div_nonneg (Real.exp_pos _).le (hSpos p).le
  have hw_sum : ∀ p, ∑ i : Fin m, w i p = 1 := fun p ↦ by
    simp only [w, ← Finset.sum_div]; exact div_self (hSpos p).ne'
  have hw_le : ∀ i p, w i p ≤ 1 := fun i p ↦ hw_sum p ▸
    Finset.single_le_sum (f := fun j ↦ w j p) (fun j _ ↦ hw_nn j p) (Finset.mem_univ i)
  have hZc : ∀ i, Continuous (Z i) := fun i ↦
    (continuous_const.mul ((innerSL ℝ (x i)).continuous.comp continuous_fst)).add
      (continuous_const.mul ((innerSL ℝ (y i)).continuous.comp continuous_snd))
  have hw_cont : ∀ i, Continuous (w i) := fun i ↦
    (Real.continuous_exp.comp (continuous_const.mul (hZc i))).div
      (continuous_finsetSum _ fun j _ ↦ Real.continuous_exp.comp (continuous_const.mul (hZc j)))
      (fun p ↦ (hSpos p).ne')
  have hsin : 0 ≤ Real.sin θ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
  have hcos : 0 ≤ Real.cos θ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  have hgram_int : ∀ (a : Fin m → ℝ) (b : Fin m → Fin m → ℝ) (c₀ : ℝ) (i : Fin m),
      Integrable (fun p : E₁ × E₂ ↦ c₀ * w i p * (a i - ∑ j : Fin m, w j p * b j i)) μ :=
    fun a b c₀ i ↦ Integrable.of_bound (((continuous_const.mul (hw_cont i)).mul
      (continuous_const.sub (continuous_finsetSum _ fun j _ ↦
        (hw_cont j).mul continuous_const))).aestronglyMeasurable)
      (|c₀| * (|a i| + ∑ j : Fin m, |b j i|)) (ae_of_all _ fun p ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hw_nn i p)]
        have hs : |∑ j : Fin m, w j p * b j i| ≤ ∑ j : Fin m, |b j i| :=
          (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun j _ ↦ by
            rw [abs_mul, abs_of_nonneg (hw_nn j p)]
            exact mul_le_of_le_one_left (abs_nonneg _) (hw_le j p)
        exact mul_le_mul (mul_le_of_le_one_right (abs_nonneg c₀) (hw_le i p))
          ((abs_sub _ _).trans (by linarith)) (abs_nonneg _) (abs_nonneg c₀))
  have hint_mul : ∀ {f : E₁ × E₂ → ℝ}, Continuous f → Integrable (fun p ↦ |f p|) μ →
      ∀ i : Fin m, Integrable (fun p ↦ f p * w i p) μ := fun hf hint i ↦
    hint.mono' (hf.mul (hw_cont i)).aestronglyMeasurable (ae_of_all _ fun p ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn i p)]
      exact mul_le_of_le_one_right (abs_nonneg _) (hw_le i p))
  have hint1 : ∀ i, Integrable (fun p : E₁ × E₂ ↦ ⟪x i, p.1⟫ * w i p) μ := fun i ↦
    hint_mul ((innerSL ℝ (x i)).continuous.comp continuous_fst)
      ((integrable_inner_stdGaussian (x i)).abs.comp_fst _) i
  have hint2 : ∀ i, Integrable (fun p : E₁ × E₂ ↦ ⟪y i, p.2⟫ * w i p) μ := fun i ↦
    hint_mul ((innerSL ℝ (y i)).continuous.comp continuous_snd)
      ((integrable_inner_stdGaussian (y i)).abs.comp_snd _) i
  have hsplit : ∀ i : Fin m, (fun p : E₁ × E₂ ↦ w i p * dZ i p) =
      fun p ↦ (-Real.sin θ) * (⟪x i, p.1⟫ * w i p) + Real.cos θ * (⟪y i, p.2⟫ * w i p) :=
    fun i ↦ funext fun p ↦ by simp only [dZ]; ring
  have hterm_eq : ∀ i : Fin m, ∫ p, w i p * dZ i p ∂μ =
        ∫ p, (β * Real.sin θ * Real.cos θ) * w i p *
          ((⟪y i, y i⟫ - ∑ j : Fin m, w j p * ⟪y j, y i⟫) -
           (⟪x i, x i⟫ - ∑ j : Fin m, w j p * ⟪x j, x i⟫)) ∂μ := fun i ↦ by
    have hrhs1 := hgram_int (fun k ↦ ⟪x k, x k⟫) (fun j k ↦ ⟪x j, x k⟫) (β * Real.cos θ) i
    have hrhs2 := hgram_int (fun k ↦ ⟪y k, y k⟫) (fun j k ↦ ⟪y j, y k⟫) (β * Real.sin θ) i
    have hI1 : ∫ p, ⟪x i, p.1⟫ * w i p ∂μ = ∫ p, (β * Real.cos θ) * w i p *
          (⟪x i, x i⟫ - ∑ j : Fin m, w j p * ⟪x j, x i⟫) ∂μ := by
      rw [integral_prod_symm _ (hint1 i), integral_prod_symm _ hrhs1]
      exact integral_congr_ae (ae_of_all _ fun g₂ ↦ by
        simpa only [w, Z, mul_add, ← mul_assoc] using integral_inner_mul_softmax_stdGaussian
          (β * Real.cos θ) x (fun j ↦ β * Real.sin θ * ⟪y j, g₂⟫) i)
    have hI2 : ∫ p, ⟪y i, p.2⟫ * w i p ∂μ = ∫ p, (β * Real.sin θ) * w i p *
          (⟪y i, y i⟫ - ∑ j : Fin m, w j p * ⟪y j, y i⟫) ∂μ := by
      rw [integral_prod _ (hint2 i), integral_prod _ hrhs2]
      exact integral_congr_ae (ae_of_all _ fun g₁ ↦ by
        simpa only [w, Z, mul_add, ← mul_assoc, add_comm] using
          integral_inner_mul_softmax_stdGaussian (β * Real.sin θ) y
            (fun j ↦ β * Real.cos θ * ⟪x j, g₁⟫) i)
    rw [hsplit i, integral_add ((hint1 i).const_mul _) ((hint2 i).const_mul _),
      integral_const_mul, integral_const_mul, hI1, hI2, ← integral_const_mul,
      ← integral_const_mul, ← integral_add (hrhs1.const_mul _) (hrhs2.const_mul _)]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only; ring)
  rw [show ∫ p, (∑ i : Fin m, w i p * dZ i p) ∂μ = ∫ p, (β * Real.sin θ * Real.cos θ / 2) *
      ∑ i : Fin m, ∑ j : Fin m, w i p * w j p * (‖y i - y j‖ ^ 2 - ‖x i - x j‖ ^ 2) ∂μ by
    rw [integral_finsetSum Finset.univ fun i _ ↦ hsplit i ▸
        ((hint1 i).const_mul _).add ((hint2 i).const_mul _),
      Finset.sum_congr rfl fun i _ ↦ hterm_eq i, ← integral_finsetSum Finset.univ fun i _ ↦
        ((hgram_int (fun k ↦ ⟪y k, y k⟫) (fun j k ↦ ⟪y j, y k⟫)
          (β * Real.sin θ * Real.cos θ) i).sub (hgram_int (fun k ↦ ⟪x k, x k⟫)
          (fun j k ↦ ⟪x j, x k⟫) (β * Real.sin θ * Real.cos θ) i)).congr
          (ae_of_all _ fun _ ↦ by simp only [Pi.sub_apply]; ring)]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_); dsimp only
    rw [show ∑ i : Fin m, (β * Real.sin θ * Real.cos θ) * w i p *
        ((⟪y i, y i⟫ - ∑ j : Fin m, w j p * ⟪y j, y i⟫) -
         (⟪x i, x i⟫ - ∑ j : Fin m, w j p * ⟪x j, x i⟫)) = (β * Real.sin θ * Real.cos θ) *
          ((∑ i : Fin m, w i p * (⟪y i, y i⟫ - ∑ j : Fin m, w j p * ⟪y j, y i⟫)) -
           (∑ i : Fin m, w i p * (⟪x i, x i⟫ - ∑ j : Fin m, w j p * ⟪x j, x i⟫))) by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      sum_weights_gram_eq_half_sum_sq_norm (fun i ↦ w i p) (hw_sum p) y,
      sum_weights_gram_eq_half_sum_sq_norm (fun i ↦ w i p) (hw_sum p) x]
    simp only [mul_sub, Finset.sum_sub_distrib]; ring]
  exact integral_nonneg fun p ↦ mul_nonneg (by positivity) <|
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (mul_nonneg (hw_nn i p) (hw_nn j p)) (sub_nonneg.mpr (hsq i j))

private lemma integral_lse_stdGaussian_le_of_norm_sub_le {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [MeasurableSpace E₁] [BorelSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    [MeasurableSpace E₂] [BorelSpace E₂]
    {m : ℕ} [NeZero m] (x : Fin m → E₁) (y : Fin m → E₂)
    (hcomp : ∀ i j : Fin m, ‖x i - x j‖ ≤ ‖y i - y j‖) {β : ℝ} (hβ : 0 < β) :
    ∫ g, β⁻¹ * Real.log (∑ i : Fin m, Real.exp (β * ⟪x i, g⟫)) ∂stdGaussian E₁ ≤
      ∫ g, β⁻¹ * Real.log (∑ i : Fin m, Real.exp (β * ⟪y i, g⟫)) ∂stdGaussian E₂ := by
  let μ : Measure (E₁ × E₂) := (stdGaussian E₁).prod (stdGaussian E₂)
  have hsq : ∀ i j : Fin m, ‖x i - x j‖ ^ 2 ≤ ‖y i - y j‖ ^ 2 := fun i j ↦
    pow_le_pow_left₀ (norm_nonneg _) (hcomp i j) 2
  let Z : ℝ → Fin m → E₁ × E₂ → ℝ := fun θ i p ↦
    Real.cos θ * ⟪x i, p.1⟫ + Real.sin θ * ⟪y i, p.2⟫
  let dZ : ℝ → Fin m → E₁ × E₂ → ℝ := fun θ i p ↦
    -Real.sin θ * ⟪x i, p.1⟫ + Real.cos θ * ⟪y i, p.2⟫
  let S : ℝ → E₁ × E₂ → ℝ := fun θ p ↦ ∑ i : Fin m, Real.exp (β * Z θ i p)
  let w : ℝ → Fin m → E₁ × E₂ → ℝ := fun θ i p ↦ Real.exp (β * Z θ i p) / S θ p
  let L : ℝ → E₁ × E₂ → ℝ := fun θ p ↦ β⁻¹ * Real.log (S θ p)
  let L' : ℝ → E₁ × E₂ → ℝ := fun θ p ↦ ∑ i : Fin m, w θ i p * dZ θ i p
  let Φ : ℝ → ℝ := fun θ ↦ ∫ p, L θ p ∂μ
  have hSpos : ∀ θ p, 0 < S θ p := fun _ _ ↦
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hw_nn : ∀ θ i p, 0 ≤ w θ i p := fun θ i p ↦ div_nonneg (Real.exp_pos _).le (hSpos θ p).le
  have hw_sum : ∀ θ p, ∑ i : Fin m, w θ i p = 1 := fun θ p ↦ by
    simp only [w, ← Finset.sum_div]; exact div_self (hSpos θ p).ne'
  have hw_le : ∀ θ i p, w θ i p ≤ 1 := fun θ i p ↦ hw_sum θ p ▸
    Finset.single_le_sum (f := fun j ↦ w θ j p) (fun j _ ↦ hw_nn θ j p) (Finset.mem_univ i)
  have hlin_c : ∀ a b : ℝ, ∀ i, Continuous (fun p : E₁ × E₂ ↦ a * ⟪x i, p.1⟫ + b * ⟪y i, p.2⟫) :=
    fun _ _ i ↦ (continuous_const.mul ((innerSL ℝ (x i)).continuous.comp continuous_fst)).add
      (continuous_const.mul ((innerSL ℝ (y i)).continuous.comp continuous_snd))
  have hw_cont : ∀ θ i, Continuous (w θ i) := fun θ i ↦
    (Real.continuous_exp.comp (continuous_const.mul (hlin_c _ _ i))).div
      (continuous_finsetSum _ fun j _ ↦ Real.continuous_exp.comp
        (continuous_const.mul (hlin_c _ _ j))) (fun p ↦ (hSpos θ p).ne')
  have htrig_bd : ∀ a b u v : ℝ, |a| ≤ 1 → |b| ≤ 1 → |a * u + b * v| ≤ |u| + |v| :=
    fun _ _ _ _ ha hb ↦ (abs_add_le _ _).trans <| by
      rw [abs_mul, abs_mul]; exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) ha)
        (mul_le_of_le_one_left (abs_nonneg _) hb)
  have hbound_int : Integrable (fun p : E₁ × E₂ ↦ ∑ i : Fin m, (|⟪x i, p.1⟫| + |⟪y i, p.2⟫|)) μ :=
    integrable_finsetSum Finset.univ fun i _ ↦
      ((integrable_inner_stdGaussian (x i)).abs.comp_fst _).add
        ((integrable_inner_stdGaussian (y i)).abs.comp_snd _)
  have hL_int : ∀ θ : ℝ, Integrable (L θ) μ := fun θ ↦ by
    have hm_ge : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
    refine (hbound_int.add (integrable_const (β⁻¹ * Real.log m))).mono'
      (continuous_const.mul ((continuous_finsetSum _ fun i _ ↦ Real.continuous_exp.comp
        (continuous_const.mul (hlin_c _ _ i))).log fun p ↦ (hSpos θ p).ne')).aestronglyMeasurable
      (ae_of_all _ fun p ↦ ?_)
    obtain ⟨i₀, hi₀, heq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j ↦ Z θ j p)
    set M := Finset.univ.sup' Finset.univ_nonempty (fun j ↦ Z θ j p)
    have hM_le : |M| ≤ ∑ i : Fin m, (|⟪x i, p.1⟫| + |⟪y i, p.2⟫|) :=
      (show M = Z θ i₀ p from heq) ▸ (htrig_bd _ _ _ _ (Real.abs_cos_le_one θ)
        (Real.abs_sin_le_one θ)).trans (Finset.single_le_sum
          (f := fun j ↦ |⟪x j, p.1⟫| + |⟪y j, p.2⟫|)
          (fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)) hi₀)
    have ⟨hlo, hhi⟩ := lse_bounds_finset Finset.univ_nonempty hβ (fun j ↦ Z θ j p)
    simp only [Finset.card_univ, Fintype.card_fin] at hhi
    have herr_nn : 0 ≤ β⁻¹ * Real.log m := mul_nonneg (inv_pos.mpr hβ).le (Real.log_nonneg hm_ge)
    rw [Real.norm_eq_abs, abs_le]; simp only [Pi.add_apply]
    constructor <;> linarith [neg_abs_le M, le_abs_self M]
  have hΦ_deriv : ∀ θ : ℝ, HasDerivAt Φ (∫ p, L' θ p ∂μ) θ := fun θ ↦
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le Filter.univ_mem
      (Filter.Eventually.of_forall fun t ↦ (hL_int t).aestronglyMeasurable) (hL_int θ)
      (continuous_finsetSum _ fun i _ ↦ (hw_cont θ i).mul (hlin_c _ _ i)).aestronglyMeasurable
      (ae_of_all _ fun p t _ ↦ by
        rw [Real.norm_eq_abs]
        exact (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun i _ ↦ by
          rw [abs_mul, abs_of_nonneg (hw_nn t i p)]
          exact (mul_le_of_le_one_left (abs_nonneg _) (hw_le t i p)).trans
            (htrig_bd _ _ _ _ (by rw [abs_neg]; exact Real.abs_sin_le_one t)
              (Real.abs_cos_le_one t)))
      hbound_int (ae_of_all _ fun p t _ ↦ by
        have hSd : HasDerivAt (fun s ↦ S s p)
            (∑ i : Fin m, Real.exp (β * Z t i p) * (β * dZ t i p)) t :=
          HasDerivAt.fun_sum fun i _ ↦ ((((Real.hasDerivAt_cos t).mul_const _).add
            ((Real.hasDerivAt_sin t).mul_const _)).const_mul β).exp
        convert (hSd.log (hSpos t p).ne').const_mul β⁻¹ using 1
        simp only [L', w, Finset.sum_div, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by field_simp [hβ.ne', (hSpos t p).ne'])).2
  have hle : Φ 0 ≤ Φ (Real.pi / 2) := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
    (fun θ _ ↦ (hΦ_deriv θ).continuousAt.continuousWithinAt)
    (fun θ _ ↦ (hΦ_deriv θ).hasDerivWithinAt)
    (fun θ hθ ↦ integral_sum_softmax_dZ_nonneg x y hsq hβ (interior_subset hθ))
    (left_mem_Icc.mpr (by positivity)) (right_mem_Icc.mpr (by positivity)) (by positivity)
  have hΦ0 : Φ 0 =
      ∫ g, β⁻¹ * Real.log (∑ i : Fin m, Real.exp (β * ⟪x i, g⟫)) ∂stdGaussian E₁ := by
    simp only [Φ, L, S, Z, Real.cos_zero, Real.sin_zero, one_mul, zero_mul, add_zero, μ]
    simpa using integral_fun_fst (μ := stdGaussian E₁) (ν := stdGaussian E₂)
      (fun g₁ ↦ β⁻¹ * Real.log (∑ i : Fin m, Real.exp (β * ⟪x i, g₁⟫)))
  have hΦpi : Φ (Real.pi / 2) =
      ∫ g, β⁻¹ * Real.log (∑ i : Fin m, Real.exp (β * ⟪y i, g⟫)) ∂stdGaussian E₂ := by
    simp only [Φ, L, S, Z, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_mul, one_mul,
      zero_add, μ]
    simpa using integral_fun_snd (μ := stdGaussian E₁) (ν := stdGaussian E₂)
      (fun g₂ ↦ β⁻¹ * Real.log (∑ i : Fin m, Real.exp (β * ⟪y i, g₂⟫)))
  linarith

/-- **Sudakov–Fernique Gaussian comparison inequality.** -/
theorem sudakov_fernique_le {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [MeasurableSpace E₁] [BorelSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    [MeasurableSpace E₂] [BorelSpace E₂]
    {m : ℕ} [NeZero m] (x : Fin m → E₁) (y : Fin m → E₂)
    (hcomp : ∀ i j : Fin m, ‖x i - x j‖ ≤ ‖y i - y j‖) :
    ∫ g, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ⟪x i, g⟫) ∂stdGaussian E₁ ≤
      ∫ g, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ⟪y i, g⟫) ∂stdGaussian E₂ := by
  refine ge_of_tendsto' (by simpa using tendsto_const_nhds.add ((tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).mul_const (Real.log m)) :
    Tendsto (fun n : ℕ ↦ ∫ g, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ⟪y i, g⟫)
        ∂stdGaussian E₂ + ((n + 1 : ℝ)⁻¹) * Real.log m) atTop
      (𝓝 (∫ g, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ⟪y i, g⟫) ∂stdGaussian E₂)))
    fun n ↦ ?_
  have hβ : (0 : ℝ) < n + 1 := by positivity
  have hy_int := integrable_sup'_inner_stdGaussian Finset.univ_nonempty y
  exact ((integral_mono (integrable_sup'_inner_stdGaussian Finset.univ_nonempty x)
      (integrable_lse_inner Finset.univ_nonempty hβ x)
      fun g ↦ (lse_bounds_finset Finset.univ_nonempty hβ (fun i ↦ ⟪x i, g⟫)).1).trans
    (integral_lse_stdGaussian_le_of_norm_sub_le x y hcomp hβ)).trans <|
      integral_add_const_prob hy_int ((n + 1 : ℝ)⁻¹ * Real.log m) ▸
        integral_mono (integrable_lse_inner Finset.univ_nonempty hβ y)
          (hy_int.add (integrable_const _))
          fun g ↦ by simpa using (lse_bounds_finset Finset.univ_nonempty hβ (fun i ↦ ⟪y i, g⟫)).2

/-- Exact two-point Gaussian width: `gaussianWidthFinset {x, y} = dist x y / √(2 π)`. -/
private lemma gaussianWidthFinset_pair {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [DecidableEq E] (x y : E) :
    gaussianWidthFinset ({x, y} : Finset E) = dist x y / Real.sqrt (2 * Real.pi) := by
  have hne : ({x, y} : Finset E).Nonempty := ⟨x, by simp⟩
  rw [gaussianWidthFinset_of_nonempty hne]
  have hfun : (fun g : E ↦ ({x, y} : Finset E).sup' hne (fun t ↦ ⟪t, g⟫)) =
      fun g ↦ (⟪x, g⟫ + ⟪y, g⟫ + |⟪x - y, g⟫|) / 2 := funext fun g ↦ by
    rw [show ({x, y} : Finset E).sup' hne (fun t ↦ ⟪t, g⟫) = max ⟪x, g⟫ ⟪y, g⟫ by
      simp [Finset.sup'_insert], inner_sub_left]
    rcases le_total ⟪x, g⟫ ⟪y, g⟫ with h | h
    · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
  have hsum : Integrable (fun g ↦ ⟪x, g⟫ + ⟪y, g⟫) (stdGaussian E) :=
    (integrable_inner_stdGaussian x).add (integrable_inner_stdGaussian y)
  rw [hfun, integral_div, integral_add hsum (integrable_inner_stdGaussian (x - y)).abs,
    integral_add (integrable_inner_stdGaussian x) (integrable_inner_stdGaussian y),
    TauCeti.Probability.integral_inner_stdGaussian, TauCeti.Probability.integral_inner_stdGaussian,
    zero_add, zero_add, TauCeti.Probability.integral_abs_inner_stdGaussian, dist_eq_norm,
    Real.sqrt_div zero_le_two, Real.sqrt_mul zero_le_two]
  field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']
  rw [Real.sq_sqrt zero_le_two, mul_comm]

/-- **Sudakov minoration** on finite-dimensional real inner product spaces. -/
theorem sudakov_minoration_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {m : ℕ} (hm : 2 ≤ m) {a : ℝ} (ha : 0 ≤ a) (x : Fin m → E)
    (hsep : ∀ i j : Fin m, i ≠ j → a ≤ ‖x i - x j‖) :
    (1 / (256 * Real.sqrt 2)) * a * Real.sqrt (Real.log m) ≤
      ∫ g, Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) (fun i ↦ ⟪x i, g⟫)
        ∂stdGaussian E := by
  let _ : NeZero m := ⟨by omega⟩
  let e : Fin m → EuclideanSpace ℝ (Fin m) := fun i ↦ EuclideanSpace.single i (1 : ℝ)
  let y : Fin m → EuclideanSpace ℝ (Fin m) := fun i ↦ (a / Real.sqrt 2) • e i
  have hcomp : ∀ i j : Fin m, ‖y i - y j‖ ≤ ‖x i - x j‖ := fun i j ↦ by
    by_cases hij : i = j; · subst hij; simp
    have hnorm_e : ‖e i - e j‖ = Real.sqrt 2 := by
      rw [← Real.sqrt_sq (norm_nonneg _), norm_sub_sq_real]
      simp [e, EuclideanSpace.inner_single_left, hij]; norm_num
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity), hnorm_e,
      div_mul_cancel₀ a (Real.sqrt_pos.mpr zero_lt_two).ne']
    exact hsep i j hij
  have hy_eval : ∫ g, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ⟪y i, g⟫)
        ∂stdGaussian (EuclideanSpace ℝ (Fin m)) = (a / Real.sqrt 2) *
      ∫ g : EuclideanSpace ℝ (Fin m), Finset.univ.sup' Finset.univ_nonempty (fun i ↦ g i)
        ∂stdGaussian (EuclideanSpace ℝ (Fin m)) := by
    rw [← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun g ↦ ?_); dsimp only
    rw [Finset.sup'_congr Finset.univ_nonempty rfl fun i _ ↦ show ⟪y i, g⟫ = (a / Real.sqrt 2) * g i
      by simp [y, e, real_inner_smul_left, EuclideanSpace.inner_single_left]]
    refine le_antisymm (Finset.sup'_le _ _ fun i hi ↦ mul_le_mul_of_nonneg_left
      (Finset.le_sup' (fun j ↦ g j) hi) (by positivity)) ?_
    obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j ↦ g j)
    exact heq ▸ Finset.le_sup' (fun j ↦ (a / Real.sqrt 2) * g j) hi
  have hpi : (1 / 256 : ℝ) * Real.sqrt (Real.log m) ≤
      ∫ g : EuclideanSpace ℝ (Fin m), Finset.univ.sup' Finset.univ_nonempty (fun i ↦ g i)
        ∂stdGaussian (EuclideanSpace ℝ (Fin m)) :=
    (by
      have hnn : 0 ≤ Real.sqrt (Real.log m) := Real.sqrt_nonneg _
      linarith : (1 / 256 : ℝ) * Real.sqrt (Real.log m) ≤ Real.sqrt (Real.log m) / 110).trans
      (by simpa [Fintype.card_fin] using
        TauCeti.Probability.sqrt_log_card_div_le_integral_sup'_stdGaussian (ι := Fin m))
  calc (1 / (256 * Real.sqrt 2)) * a * Real.sqrt (Real.log m)
      = (a / Real.sqrt 2) * ((1 / 256 : ℝ) * Real.sqrt (Real.log m)) := by ring
    _ ≤ ∫ g, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ⟪y i, g⟫)
          ∂stdGaussian (EuclideanSpace ℝ (Fin m)) :=
        hy_eval ▸ mul_le_mul_of_nonneg_left hpi (by positivity)
    _ ≤ ∫ g, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ⟪x i, g⟫) ∂stdGaussian E :=
        sudakov_fernique_le y x hcomp

end SudakovFernique

/-! ### 3. Fernique–Talagrand Majorizing Measure Theorem and Convex-Hull Invariance -/

section MajorizingMeasure

/-- Explicit universal upper constant in the Fernique–Talagrand Majorizing Measure Theorem. -/
def ferniqueTalagrandUpperConst : ℝ := 200 * (8192 / (1 / 1024)) + 50 * 3

lemma ferniqueTalagrandUpperConst_def :
    ferniqueTalagrandUpperConst = 200 * (8192 / (1 / 1024)) + 50 * 3 := rfl

/-- Explicit universal lower constant in the Fernique–Talagrand Majorizing Measure Theorem. -/
def ferniqueTalagrandLowerConst : ℝ := ferniqueTalagrandUpperConst⁻¹

lemma ferniqueTalagrandLowerConst_def :
    ferniqueTalagrandLowerConst = ferniqueTalagrandUpperConst⁻¹ := rfl

lemma ferniqueTalagrandUpperConst_pos : 0 < ferniqueTalagrandUpperConst := by
  unfold ferniqueTalagrandUpperConst; norm_num

lemma ferniqueTalagrandLowerConst_pos : 0 < ferniqueTalagrandLowerConst :=
  inv_pos.mpr ferniqueTalagrandUpperConst_pos

private lemma convexHull_bdd_of_bdd {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {T : Set E} (hT : ∃ R : ℝ, ∀ x ∈ T, ‖x‖ ≤ R) :
    ∃ R : ℝ, ∀ x ∈ convexHull ℝ T, ‖x‖ ≤ R := by
  obtain ⟨R, hR⟩ := hT
  refine ⟨max R 0, fun x hx ↦ ?_⟩
  obtain ⟨ι, _, w, z, hw0, hw1, hzT, rfl⟩ := mem_convexHull_iff_exists_fintype.mp hx
  calc ‖∑ i : ι, w i • z i‖ ≤ ∑ i : ι, w i * max R 0 :=
        (norm_sum_le _ _).trans <| Finset.sum_le_sum fun i _ ↦ by
          rw [norm_smul, Real.norm_of_nonneg (hw0 i)]
          exact mul_le_mul_of_nonneg_left ((hR (z i) (hzT i)).trans (le_max_left R 0)) (hw0 i)
    _ = max R 0 := by rw [← Finset.sum_mul, hw1, one_mul]

private lemma convexHull_finset_bdd {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (T : Finset E) : ∃ R : ℝ, ∀ x ∈ convexHull ℝ (T : Set E), ‖x‖ ≤ R := by
  by_cases hT : T.Nonempty
  · exact convexHull_bdd_of_bdd ⟨T.sup' hT (fun x ↦ ‖x‖),
      fun x hx ↦ Finset.le_sup' (fun y ↦ ‖y‖) (Finset.mem_coe.mp hx)⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hT; exact ⟨0, by simp [hT]⟩

private def gaussianWidthSup {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] (S : Set E) : ℝ :=
  sSup ((fun A : Finset E ↦ gaussianWidthFinset A) '' {A : Finset E | (A : Set E) ⊆ S})

private lemma gaussianWidthSup_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] (S : Set E) : 0 ≤ gaussianWidthSup S := by
  by_cases hbdd : BddAbove
      ((fun A : Finset E ↦ gaussianWidthFinset A) '' {A : Finset E | (A : Set E) ⊆ S})
  · exact le_csSup_of_le hbdd ⟨∅, by simp, rfl⟩ (by simp)
  · rw [gaussianWidthSup, Real.sSup_of_not_bddAbove hbdd]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma exists_gaussianWidthFinset_growth_step [DecidableEq E] {h : ℕ} {a : ℝ} (ha : 0 < a)
    (x : Fin (admissibleCard (h + 1)) → E) (hsep : ∀ i j, i ≠ j → a ≤ ‖x i - x j‖)
    (A : Fin (admissibleCard (h + 1)) → Finset E) (hAne : ∀ i, (A i).Nonempty)
    (hAball : ∀ i, ∀ t ∈ A i, ‖t - x i‖ ≤ a / 8192) :
    ∃ i, gaussianWidthFinset (A i) + (1 / 1024 : ℝ) * a * (2 : ℝ) ^ ((h : ℝ) / 2) ≤
      gaussianWidthFinset (Finset.univ.biUnion A) := by
  let m := admissibleCard (h + 1); have hm_eq : m = 2 ^ (2 ^ (h + 1)) := admissibleCard_succ h
  have hm2 : 2 ≤ m := hm_eq ▸ (by norm_num : 2 = 2 ^ 1) ▸
    Nat.pow_le_pow_right (by norm_num) Nat.one_le_two_pow
  let _ : NeZero m := ⟨by omega⟩; let U : Finset E := Finset.univ.biUnion A
  have hUne : U.Nonempty := (hAne ⟨0, by omega⟩).mono
    (Finset.subset_biUnion_of_mem A (Finset.mem_univ _))
  obtain ⟨i_min, _, hi_min⟩ :=
    Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i : Fin m ↦ gaussianWidthFinset (A i))
  have hmin_le : ∀ i : Fin m, gaussianWidthFinset (A i_min) ≤ gaussianWidthFinset (A i) := fun i ↦
    hi_min ▸ Finset.inf'_le (fun j ↦ gaussianWidthFinset (A j)) (Finset.mem_univ i)
  let Z_dev : E → ℝ := fun g ↦ Finset.univ.sup' Finset.univ_nonempty
    (fun i ↦ gaussianWidthFinset (A i) - (A i).sup' (hAne i) (fun t ↦ ⟪t - x i, g⟫))
  have hZ_int : Integrable Z_dev (stdGaussian E) := integrable_finset_sup' _ fun i _ ↦
    (integrable_const _).sub (integrable_sup'_inner_stdGaussian (hAne i) (fun t ↦ t - x i))
  have hint_le : ∫ g, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ⟪x i, g⟫) ∂stdGaussian E +
      gaussianWidthFinset (A i_min) - ∫ g, Z_dev g ∂stdGaussian E ≤ gaussianWidthFinset U := by
    rw [gaussianWidthFinset_of_nonempty hUne]
    have hx_int := integrable_sup'_inner_stdGaussian Finset.univ_nonempty x
    have hadd_int : Integrable (fun g ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ⟪x i, g⟫) +
        gaussianWidthFinset (A i_min)) (stdGaussian E) := hx_int.add (integrable_const _)
    refine (by rw [integral_sub hadd_int hZ_int, integral_add_const_prob hx_int] :
      ∫ g, (Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ⟪x i, g⟫) +
        gaussianWidthFinset (A i_min) - Z_dev g) ∂stdGaussian E = _) ▸
      integral_mono (hadd_int.sub hZ_int) (integrable_sup'_inner_stdGaussian hUne id) fun g ↦ ?_
    obtain ⟨i₀, hi₀, heq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ ⟪x i, g⟫)
    have hdev := Finset.le_sup' (f := fun i ↦ gaussianWidthFinset (A i) -
      (A i).sup' (hAne i) (fun t ↦ ⟪t - x i, g⟫)) hi₀
    obtain ⟨t₀, ht₀, ht_eq⟩ := Finset.exists_mem_eq_sup' (hAne i₀) (fun t ↦ ⟪t - x i₀, g⟫)
    have hUmem : t₀ ∈ U := Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_univ _, ht₀⟩
    have hshift : ⟪x i₀, g⟫ + (A i₀).sup' (hAne i₀) (fun t ↦ ⟪t - x i₀, g⟫) ≤
        U.sup' hUne (fun t ↦ ⟪t, g⟫) := by
      rw [ht_eq, inner_sub_left]; linarith [Finset.le_sup' (fun t ↦ ⟪t, g⟫) hUmem]
    linarith [hmin_le i₀]
  have hsud := sudakov_minoration_inner hm2 ha.le x hsep
  have hconc := integral_sup'_gaussianWidthFinset_sub_le A hAne x (by positivity : 0 ≤ a / 8192)
    hAball
  set p2 : ℝ := (2 : ℝ) ^ ((h : ℝ) / 2); have hp2_pos : 0 < p2 := Real.rpow_pos_of_pos zero_lt_two _
  have hp2_sq : p2 ^ 2 = (2 : ℝ) ^ h := by
    rw [← Real.rpow_natCast (2 : ℝ) h, ← Real.rpow_natCast p2 2, ← Real.rpow_mul zero_le_two]
    congr 1; ring
  have hlogm : Real.log m = 2 * Real.log 2 * p2 ^ 2 := by
    rw [hm_eq, hp2_sq]; push_cast; rw [Real.log_pow, pow_succ]; push_cast; ring
  have hsqrt_m : p2 ≤ Real.sqrt (Real.log m) := by
    rw [Real.le_sqrt hp2_pos.le (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))), hlogm]
    nlinarith [Real.log_two_gt_d9, sq_nonneg p2]
  have hsqrt_2m : Real.sqrt (Real.log (2 * m)) ≤ 2 * p2 := by
    rw [Real.sqrt_le_left (by positivity),
      Real.log_mul two_ne_zero (by exact_mod_cast (by omega : m ≠ 0)), hlogm]
    have : (1 : ℝ) ≤ p2 ^ 2 := hp2_sq ▸ one_le_pow₀ one_le_two; nlinarith [Real.log_two_lt_d9]
  have hsqrt2_le : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_sqrt (by norm_num : (2 : ℝ) ≤ 4)).trans_eq
    (by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two])
  have hsud_num : (1 / 512 : ℝ) * a * p2 ≤ (1 / (256 * Real.sqrt 2)) * a * Real.sqrt (Real.log m) :=
    mul_le_mul (mul_le_mul_of_nonneg_right ((one_div_le_one_div (by positivity)
      (by positivity)).mpr (by nlinarith [hsqrt2_le])) ha.le) hsqrt_m hp2_pos.le (by positivity)
  have hconc_num : (Real.pi / Real.sqrt 2) * (a / 8192) * Real.sqrt (Real.log (2 * m)) ≤
      (1 / 1024 : ℝ) * a * p2 := by
    have h2 : (Real.pi / Real.sqrt 2) * (a / 8192) * (2 * p2) =
        (Real.pi * Real.sqrt 2 / 8192) * a * p2 := by
      field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne']; nlinarith [Real.mul_self_sqrt zero_le_two]
    have h3 : Real.pi * Real.sqrt 2 / 8192 ≤ 1 / 1024 := by
      linarith [mul_le_mul Real.pi_lt_four.le hsqrt2_le (Real.sqrt_nonneg _) (by norm_num)]
    exact (mul_le_mul_of_nonneg_left hsqrt_2m (by positivity)).trans
      (h2 ▸ mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 ha.le) hp2_pos.le)
  exact ⟨i_min, by linarith⟩

private lemma gaussianWidthSup_bddAbove_of_bounded {S : Set E} (hS : ∃ R : ℝ, ∀ x ∈ S, ‖x‖ ≤ R) :
    BddAbove ((fun A : Finset E ↦ gaussianWidthFinset A) '' {A : Finset E | (A : Set E) ⊆ S}) := by
  obtain ⟨R, hR⟩ := hS; refine ⟨max R 0 * ∫ g, ‖g‖ ∂stdGaussian E, ?_⟩
  rintro _ ⟨A, hAS, rfl⟩; dsimp only
  by_cases hAne : A.Nonempty
  · rw [gaussianWidthFinset_of_nonempty hAne, ← integral_const_mul]
    exact integral_mono (integrable_sup'_inner_stdGaussian hAne id)
      (((IsGaussian.memLp_id (stdGaussian E) 1 (by simp)).integrable le_rfl).norm.const_mul _)
      fun g ↦ Finset.sup'_le _ _ fun t ht ↦ (real_inner_le_norm t g).trans <|
        mul_le_mul_of_nonneg_right ((hR t (hAS ht)).trans (le_max_left R 0)) (norm_nonneg g)
  · rw [gaussianWidthFinset_def, dite_eq_right hAne]
    exact mul_nonneg (le_max_right R 0) (integral_nonneg fun _ ↦ norm_nonneg _)

private lemma satisfiesGrowthCondition_gaussianWidthSup {T : Set E}
    (hT : ∃ R : ℝ, ∀ x ∈ T, ‖x‖ ≤ R) :
    SatisfiesGrowthCondition (dist : E → E → ℝ) T 8192 (1 / 1024)
      (fun _ S ↦ gaussianWidthSup S) := by
  classical
  refine ⟨by norm_num, by norm_num, fun _ S _ _ ↦ gaussianWidthSup_nonneg S,
    fun _ _ S₂ _ h12 hS₂ ↦ csSup_le_csSup
      (gaussianWidthSup_bddAbove_of_bounded (let ⟨R, hR⟩ := hT; ⟨R, fun x hx ↦ hR x (hS₂ hx)⟩))
      ⟨0, ∅, by simp, rfl⟩ (by rintro _ ⟨A, hA, rfl⟩; exact ⟨A, hA.trans h12, rfl⟩),
    fun _ _ _ _ ↦ le_rfl, fun h a ha H hHne hsep ↦ ?_⟩
  obtain ⟨x, _, hdist, hball⟩ := hsep
  let m := admissibleCard (h + 1); let _ : NeZero m := ⟨(admissibleCard_pos (h + 1)).ne'⟩
  have hU_bdd : ∃ R : ℝ, ∀ y ∈ ⋃ j, H j, ‖y‖ ≤ R := let ⟨R, hR⟩ := hT; ⟨R, fun y hy ↦
    let ⟨j, hj⟩ := mem_iUnion.mp hy; hR y (hball j hj).1⟩
  obtain ⟨i_min, _, hi_min⟩ :=
    Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i : Fin m ↦ gaussianWidthSup (H i))
  have hmin_le : ∀ i : Fin m, gaussianWidthSup (H i_min) ≤ gaussianWidthSup (H i) := fun i ↦
    hi_min ▸ Finset.inf'_le (fun j ↦ gaussianWidthSup (H j)) (Finset.mem_univ i)
  refine ⟨i_min, le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
  have hex : ∀ i : Fin m, ∃ A : Finset E, A.Nonempty ∧ (A : Set E) ⊆ H i ∧
      gaussianWidthSup (H i) - ε < gaussianWidthFinset A := fun i ↦ by
    obtain ⟨_, ⟨A, hAsub, rfl⟩, hgt⟩ := exists_lt_of_lt_csSup
      (⟨0, ∅, by simp, rfl⟩ : ((fun A : Finset E ↦ gaussianWidthFinset A) ''
        {A : Finset E | (A : Set E) ⊆ H i}).Nonempty) (sub_lt_self _ hε)
    by_cases hAne : A.Nonempty
    · exact ⟨A, hAne, hAsub, hgt⟩
    · obtain ⟨y, hy⟩ := hHne i; rw [Finset.not_nonempty_iff_eq_empty] at hAne; subst hAne
      dsimp only at hgt; rw [gaussianWidthFinset_empty] at hgt
      exact ⟨{y}, Finset.singleton_nonempty y, by simpa using hy, by
        rw [gaussianWidthFinset_singleton]; exact hgt⟩
  choose A hAne hAsub hAapprox using hex
  obtain ⟨j, hj⟩ := exists_gaussianWidthFinset_growth_step ha x
    (fun i k hik ↦ by simpa [dist_eq_norm] using hdist i k hik) A hAne
    (fun i t ht ↦ by have h1 := (hball i (hAsub i ht)).2; rwa [dist_eq_norm, norm_sub_rev] at h1)
  have hU_le : gaussianWidthFinset (Finset.univ.biUnion A) ≤ gaussianWidthSup (⋃ k, H k) :=
    le_csSup (gaussianWidthSup_bddAbove_of_bounded hU_bdd) ⟨Finset.univ.biUnion A, fun y hy ↦ by
      obtain ⟨k, _, hky⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hy)
      exact mem_iUnion.mpr ⟨k, hAsub k hky⟩, rfl⟩
  linarith [hmin_le j, hAapprox j]

private lemma quasiEDiam_le_three_mul_of_forall_pair {S : Set E} {w : ℝ} (hw : 0 ≤ w)
    (hpair : ∀ B : Finset E, (B : Set E) ⊆ S → gaussianWidthFinset B ≤ w) :
    quasiEDiam (dist : E → E → ℝ) S ≤ ENNReal.ofReal (3 * w) := by
  classical
  refine quasiEDiam_le_iff.mpr fun x hx y hy ↦ ENNReal.ofReal_le_ofReal ?_
  have hle : dist x y / Real.sqrt (2 * Real.pi) ≤ w :=
    gaussianWidthFinset_pair x y ▸ hpair {x, y} fun z hz ↦ by
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hz) with rfl | hz
      · exact hx
      · rwa [Finset.mem_singleton.mp hz]
  have hsqrt_le : Real.sqrt (2 * Real.pi) ≤ 3 :=
    (Real.sqrt_le_sqrt (by linarith [Real.pi_lt_four] : 2 * Real.pi ≤ 9)).trans_eq
      (by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
  rw [div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))] at hle
  nlinarith

private lemma quasiEDiam_convexHull_le (T : Finset E) :
    quasiEDiam (dist : E → E → ℝ) (convexHull ℝ (T : Set E)) ≤
      ENNReal.ofReal (3 * gaussianWidthFinset T) :=
  quasiEDiam_le_three_mul_of_forall_pair (gaussianWidthFinset_nonneg T)
    fun _ hB ↦ gaussianWidthFinset_le_of_subset_convexHull hB

private lemma ennrealGamma2_le_const_mul_of_forall_finset {S : Set E}
    (hS : ∃ R : ℝ, ∀ x ∈ S, ‖x‖ ≤ R) {w : ℝ} (hw : 0 ≤ w)
    (hB : ∀ B : Finset E, (B : Set E) ⊆ S → gaussianWidthFinset B ≤ w) :
    ennrealGamma2 S (dist : E → E → ℝ) ≤
      ENNReal.ofReal (ferniqueTalagrandUpperConst * w) := by
  have hsup_le : gaussianWidthSup S ≤ w :=
    csSup_le ⟨0, ∅, by simp, rfl⟩ fun _ ⟨A, hAS, h⟩ ↦ h ▸ hB A hAS
  have hdiam_le : quasiEDiam (dist : E → E → ℝ) S ≤ ENNReal.ofReal (3 * w) :=
    quasiEDiam_le_three_mul_of_forall_pair hw hB
  calc ennrealGamma2 S (dist : E → E → ℝ)
      ≤ ENNReal.ofReal (200 * (1 ^ 2 * 8192 / (1 / 1024)) * gaussianWidthSup S) +
          ENNReal.ofReal (50 * 1) * quasiEDiam (dist : E → E → ℝ) S :=
        isPseudoQuasiMetric_dist.ennrealGamma2_le_of_growth
          (satisfiesGrowthCondition_gaussianWidthSup hS)
    _ ≤ ENNReal.ofReal (200 * (8192 / (1 / 1024)) * w) +
          ENNReal.ofReal (50 * 1) * ENNReal.ofReal (3 * w) :=
        add_le_add (ENNReal.ofReal_le_ofReal (by nlinarith [gaussianWidthSup_nonneg S]))
          (mul_le_mul_right hdiam_le _)
    _ = ENNReal.ofReal (ferniqueTalagrandUpperConst * w) := by
        rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity)
          (by positivity)]
        unfold ferniqueTalagrandUpperConst; congr 1; ring

private lemma gamma2_convexHull_le_const_mul_gaussianWidthFinset (T : Finset E) :
    gamma2 (convexHull ℝ (T : Set E)) (dist : E → E → ℝ) ≤
      ferniqueTalagrandUpperConst * gaussianWidthFinset T :=
  ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg ferniqueTalagrandUpperConst_pos.le (gaussianWidthFinset_nonneg T))
    (ennrealGamma2_le_const_mul_of_forall_finset (convexHull_finset_bdd T)
      (gaussianWidthFinset_nonneg T) fun _ ↦ gaussianWidthFinset_le_of_subset_convexHull)

/-- **Fernique–Talagrand Majorizing Measure Theorem (upper bound on `γ₂`).** -/
theorem gamma2_le_const_mul_gaussianWidthFinset (T : Finset E) :
    gamma2 (T : Set E) (dist : E → E → ℝ) ≤
      ferniqueTalagrandUpperConst * gaussianWidthFinset T := by
  have hfin : ennrealGamma2 (convexHull ℝ (T : Set E)) (dist : E → E → ℝ) ≠ ⊤ :=
    ((ennrealGamma2_le_const_mul_of_forall_finset (convexHull_finset_bdd T)
      (gaussianWidthFinset_nonneg T)
      fun _ ↦ gaussianWidthFinset_le_of_subset_convexHull).trans_lt ENNReal.ofReal_lt_top).ne
  exact (gamma2_mono (subset_convexHull ℝ (T : Set E)) hfin).trans
    (gamma2_convexHull_le_const_mul_gaussianWidthFinset T)

/-- Generic chaining upper bound: `gaussianWidthFinset T ≤ 6 * gamma2 (T : Set E) dist`. -/
theorem gaussianWidthFinset_le_six_mul_gamma2 (T : Finset E) :
    gaussianWidthFinset T ≤ 6 * gamma2 (T : Set E) (dist : E → E → ℝ) := by
  by_cases hT : T.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hT; rw [gaussianWidthFinset_of_nonempty ⟨x₀, hx₀⟩]
    have htail : HasSubgaussianTailOn (stdGaussian E) (fun t g ↦ ⟪t, g⟫) (T : Set E) dist 2 :=
      hasSubgaussianTailOn_of_hasSubgaussianMGF (fun _ _ _ _ ↦ dist_nonneg) fun x _ y _ ↦ by
        have hsub := (hasSubgaussianMGF_inner_stdGaussian (x - y)).congr
          (ae_of_all _ fun g ↦ inner_sub_left x y g)
        rwa [show ‖x - y‖₊ ^ 2 = (dist x y).toNNReal ^ 2 by ext; simp [dist_eq_norm]] at hsub
    exact integral_sup'_le_six_mul_gamma2_of_centered ⟨x₀, hx₀⟩ hx₀
      (fun t _ ↦ (innerSL ℝ t).continuous.measurable.aemeasurable)
      (integrable_inner_stdGaussian x₀) (TauCeti.Probability.integral_inner_stdGaussian x₀) htail
      (isPseudoQuasiMetric_dist.ennrealGamma2_lt_top_of_finite T.finite_toSet).ne
  · rw [gaussianWidthFinset_def, dite_eq_right hT]
    exact mul_nonneg (by norm_num) (gamma2_nonneg _ _)

/-- **Two-sided Fernique–Talagrand Majorizing Measure Theorem.** -/
theorem fernique_talagrand_two_sided (T : Finset E) :
    ferniqueTalagrandLowerConst * gamma2 (T : Set E) (dist : E → E → ℝ) ≤ gaussianWidthFinset T ∧
      gaussianWidthFinset T ≤ 6 * gamma2 (T : Set E) (dist : E → E → ℝ) :=
  ⟨by rw [ferniqueTalagrandLowerConst, inv_mul_le_iff₀ ferniqueTalagrandUpperConst_pos]
      exact gamma2_le_const_mul_gaussianWidthFinset T,
   gaussianWidthFinset_le_six_mul_gamma2 T⟩

/-- **Extended-real convex-hull invariance of `γ₂` (arbitrary subsets).** -/
theorem ennrealGamma2_convexHull_le_const_mul_ennrealGamma2 (T : Set E) :
    ennrealGamma2 (convexHull ℝ T) (dist : E → E → ℝ) ≤
      ENNReal.ofReal (6 * ferniqueTalagrandUpperConst) *
        ennrealGamma2 T (dist : E → E → ℝ) := by
  classical
  have hCpos : 0 < 6 * ferniqueTalagrandUpperConst :=
    mul_pos (by norm_num) ferniqueTalagrandUpperConst_pos
  by_cases hT : ennrealGamma2 T (dist : E → E → ℝ) = ⊤
  · rw [hT, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hCpos).ne']; exact le_top
  have hTbdd : ∃ R : ℝ, ∀ x ∈ T, ‖x‖ ≤ R := by
    rcases T.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · exact ⟨0, by simp⟩
    · refine ⟨‖x₀‖ + quasiDiam (dist : E → E → ℝ) T, fun x hx ↦ ?_⟩
      have hd : dist x x₀ ≤ quasiDiam (dist : E → E → ℝ) T :=
        ENNReal.ofReal_le_iff_le_toReal
          ((quasiEDiam_le_ennrealGamma2 T dist).trans_lt (lt_top_iff_ne_top.mpr hT)).ne |>.mp
          (ofReal_le_quasiEDiam (d := dist) hx hx₀)
      linarith [norm_sub_norm_le x x₀, dist_eq_norm x x₀]
  have hfin_sub : ∀ B : Finset E, (B : Set E) ⊆ convexHull ℝ T →
      gaussianWidthFinset B ≤ 6 * gamma2 T (dist : E → E → ℝ) := fun B hB ↦ by
    have hex : ∀ b : B, ∃ F : Finset E, (F : Set E) ⊆ T ∧ b.val ∈ convexHull ℝ (F : Set E) :=
      fun b ↦ by
        have hb := convexHull_eq_union_convexHull_finite_subsets (R := ℝ) T ▸ hB b.property
        obtain ⟨F, hFT, hmem⟩ := mem_iUnion₂.mp hb
        exact ⟨F, hFT, hmem⟩
    choose F hFT hbF using hex
    let U : Finset E := B.attach.biUnion F
    have hUT : (U : Set E) ⊆ T := fun y hy ↦ by
      obtain ⟨b, _, hyF⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hy)
      exact hFT b hyF
    have hBU : (B : Set E) ⊆ convexHull ℝ (U : Set E) := fun b hb ↦
      convexHull_mono (Finset.coe_subset.mpr
        (Finset.subset_biUnion_of_mem F (Finset.mem_attach B ⟨b, hb⟩))) (hbF ⟨b, hb⟩)
    exact (gaussianWidthFinset_le_of_subset_convexHull hBU).trans <|
      (gaussianWidthFinset_le_six_mul_gamma2 U).trans <|
        mul_le_mul_of_nonneg_left (gamma2_mono hUT hT) (by norm_num)
  calc ennrealGamma2 (convexHull ℝ T) (dist : E → E → ℝ)
      ≤ ENNReal.ofReal (ferniqueTalagrandUpperConst * (6 * gamma2 T (dist : E → E → ℝ))) :=
        ennrealGamma2_le_const_mul_of_forall_finset (convexHull_bdd_of_bdd hTbdd)
          (mul_nonneg (by norm_num) (gamma2_nonneg _ _)) hfin_sub
    _ = ENNReal.ofReal (6 * ferniqueTalagrandUpperConst) *
          ennrealGamma2 T (dist : E → E → ℝ) := by
        rw [show ferniqueTalagrandUpperConst * (6 * gamma2 T dist) =
            (6 * ferniqueTalagrandUpperConst) * gamma2 T dist by ring,
          ENNReal.ofReal_mul hCpos.le, gamma2_def, ENNReal.ofReal_toReal hT]

/-- **Real-valued convex-hull invariance of `γ₂` (arbitrary subsets with finite `γ₂`).** -/
theorem gamma2_convexHull_set_le_const_mul_gamma2 {T : Set E}
    (hT : ennrealGamma2 T (dist : E → E → ℝ) ≠ ⊤) :
    gamma2 (convexHull ℝ T) (dist : E → E → ℝ) ≤
      (6 * ferniqueTalagrandUpperConst) * gamma2 T (dist : E → E → ℝ) := by
  have hCnn : 0 ≤ 6 * ferniqueTalagrandUpperConst :=
    mul_nonneg (by norm_num) ferniqueTalagrandUpperConst_pos.le
  refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg hCnn (gamma2_nonneg _ _)) ?_
  rw [ENNReal.ofReal_mul hCnn, gamma2_def, ENNReal.ofReal_toReal hT]
  exact ennrealGamma2_convexHull_le_const_mul_ennrealGamma2 T

/-- **Convex-hull invariance of `γ₂` (full convex hull of a finite set).** -/
theorem gamma2_convexHull_le_const_mul_gamma2 (T : Finset E) :
    gamma2 (convexHull ℝ (T : Set E)) (dist : E → E → ℝ) ≤
      (6 * ferniqueTalagrandUpperConst) * gamma2 (T : Set E) (dist : E → E → ℝ) :=
  gamma2_convexHull_set_le_const_mul_gamma2
    (isPseudoQuasiMetric_dist.ennrealGamma2_lt_top_of_finite T.finite_toSet).ne

/-- **Convex-hull invariance of `γ₂` (finite subsets).** -/
theorem gamma2_le_const_mul_gamma2_of_subset_convexHull {T S : Finset E}
    (hST : (S : Set E) ⊆ convexHull ℝ (T : Set E)) :
    gamma2 (S : Set E) (dist : E → E → ℝ) ≤
      (6 * ferniqueTalagrandUpperConst) * gamma2 (T : Set E) (dist : E → E → ℝ) :=
  ((gamma2_le_const_mul_gaussianWidthFinset S).trans <| mul_le_mul_of_nonneg_left
    ((gaussianWidthFinset_le_of_subset_convexHull hST).trans
      (gaussianWidthFinset_le_six_mul_gamma2 T)) ferniqueTalagrandUpperConst_pos.le).trans_eq
    (by ring)

/-- Concrete non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_fernique_talagrand_witness_fin_two :
    ∃ T : Finset (EuclideanSpace ℝ (Fin 2)),
      0 < gaussianWidthFinset T ∧ 0 < gamma2 (T : Set (EuclideanSpace ℝ (Fin 2))) dist ∧
      ferniqueTalagrandLowerConst * gamma2 (T : Set (EuclideanSpace ℝ (Fin 2))) dist ≤
        gaussianWidthFinset T ∧
      gaussianWidthFinset T ≤ 6 * gamma2 (T : Set (EuclideanSpace ℝ (Fin 2))) dist := by
  classical
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let T : Finset (EuclideanSpace ℝ (Fin 2)) := {0, e₀, EuclideanSpace.single 1 (1 : ℝ)}
  have hpos_w : 0 < gaussianWidthFinset T := by
    have hpair : gaussianWidthFinset ({0, e₀} : Finset (EuclideanSpace ℝ (Fin 2))) ≤
        gaussianWidthFinset T :=
      gaussianWidthFinset_mono (by intro z hz; simp only [T, Finset.mem_insert,
        Finset.mem_singleton] at hz ⊢; rcases hz with rfl | rfl <;> simp)
    rw [gaussianWidthFinset_pair, show dist (0 : EuclideanSpace ℝ (Fin 2)) e₀ = 1 by simp [e₀]]
      at hpair
    exact lt_of_lt_of_le (by positivity) hpair
  have ⟨hlo, hhi⟩ := fernique_talagrand_two_sided T
  exact ⟨T, hpos_w, by linarith, hlo, hhi⟩

end MajorizingMeasure

end ProbabilityTheory
