/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.SpectralMeasure.FugledeExtension
public import TauCeti.Analysis.Bochner.BochnerTheorem

import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Fourier.Inversion

/-!
# Local Bochner Spectral Measures for Momentum Representations

Local Bochner-measure machinery for strongly continuous Euclidean unitary representations $U$ on
Hilbert spaces and momentum unitary groups `unitaryRepOfMomentumExtension hH` on open subsets
$\Omega \subseteq \mathbb{R}^d$:

1. **Representation Bochner measures (`momentumRepBochnerMeasure`)**: Bochner representation of
   $t \mapsto \langle u, U(t) u \rangle$ and unitary group convolution `unitaryConv`.
2. **Local translation & convolution**: local translation identity on balls inside $\Omega$
   (`unitaryRep_ae_eq_indicator_translate`) and symmetry of Bochner measures under convolution
   (`local_repBochnerMeasure_withDensity_eq`).
3. **Local spectral measure construction (`local_repBochnerMeasure_construct`)**: gluing a
   countable family of modulated bump test functions whose Fourier transforms never vanish
   simultaneously (`exists_bump_ball_strict_pos_fourier`) to build a locally finite Borel measure
   $\nu_0$ on $\mathbb{R}^d$ satisfying $\mu_{U, \varphi} = |\widehat{\varphi}|^2 \nu_0$ for all
   real $\varphi \in C_c(B(x_0, r))$.

## Main declarations

* `MeasureTheory.momentumRepBochnerMeasure`
* `MeasureTheory.integral_expChar_momentumRepBochnerMeasure`
* `MeasureTheory.inner_unitary_eq_integral_momentumRepBochnerMeasure`
* `MeasureTheory.unitaryRep_ae_eq_indicator_translate`
* `MeasureTheory.local_repBochnerMeasure_withDensity_eq_complex`
* `MeasureTheory.local_repBochnerMeasure_withDensity_eq`
* `MeasureTheory.exists_bump_ball_strict_pos_fourier`
* `MeasureTheory.local_repBochnerMeasure_construct_complex`
* `MeasureTheory.local_repBochnerMeasure_construct`

## References

* Piyali Chakraborty, Dorin Ervin Dutkay, *Some Plancherel identities for unbounded subsets of
  $\mathbb R$ in duality*, arXiv:2510.23754 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function Metric Set TopologicalSpace
open scoped ComplexConjugate Distributions ENNReal FourierTransform InnerProductSpace LinearPMap
  Pointwise RealInnerProductSpace Topology

namespace MeasureTheory

section MomentumBochner

variable {d : ℕ}

private lemma isPositiveDefiniteSub_repFun {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {U : EuclideanSpace ℝ (Fin d) → (E →L[ℂ] E)}
    (hU : IsEuclideanUnitaryRep U) (u : E) :
    TauCeti.IsPositiveDefiniteSub (fun t ↦ ⟪u, U t u⟫_ℂ) := by
  rw [TauCeti.isPositiveDefiniteSub_iff_forall_sum_nonneg]
  intro n c v
  have hterm (i j : Fin n) :
      c i * star (c j) * ⟪u, U (v i - v j) u⟫_ℂ = ⟪c j • U (v j) u, c i • U (v i) u⟫_ℂ := by
    rw [inner_smul_left, inner_smul_right,
      ← hU.inner_map_map (v j) u (U (v i - v j) u), ← mul_apply_eq_comp, ← hU.map_add,
      add_sub_cancel, Complex.star_def]
    ring
  simp_rw [← Complex.star_def, hterm]
  have hsum : (∑ i : Fin n, ∑ j : Fin n, ⟪c j • U (v j) u, c i • U (v i) u⟫_ℂ) =
      ⟪∑ j : Fin n, c j • U (v j) u, ∑ i : Fin n, c i • U (v i) u⟫_ℂ := by
    rw [Finset.sum_comm, sum_inner]
    exact Finset.sum_congr rfl fun j _ ↦
      (inner_sum Finset.univ (fun i ↦ c i • U (v i) u) (c j • U (v j) u)).symm
  rw [hsum, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow]
  exact RCLike.ofReal_nonneg.mpr (sq_nonneg _)

/-- The finite Borel Bochner spectral measure of a Euclidean unitary representation `U` at vector
`u`, satisfying `∫ ξ, expChar t ξ ∂(momentumRepBochnerMeasure U u) = ⟪u, U t u⟫_ℂ`. -/
@[expose] def momentumRepBochnerMeasure {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (U : EuclideanSpace ℝ (Fin d) → (E →L[ℂ] E)) (u : E) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  TauCeti.bochnerMeasure fun t ↦ ⟪u, U t u⟫_ℂ

theorem momentumRepBochnerMeasure_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (U : EuclideanSpace ℝ (Fin d) → (E →L[ℂ] E)) (u : E) :
    momentumRepBochnerMeasure U u = TauCeti.bochnerMeasure fun t ↦ ⟪u, U t u⟫_ℂ := rfl

instance isFiniteMeasure_momentumRepBochnerMeasure {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (U : EuclideanSpace ℝ (Fin d) → (E →L[ℂ] E)) (u : E) :
    IsFiniteMeasure (momentumRepBochnerMeasure U u) :=
  TauCeti.isFiniteMeasure_bochnerMeasure _

private lemma fourierAtom_eq_expChar (t ξ : EuclideanSpace ℝ (Fin d)) :
    TauCeti.fourierAtom t ξ = expChar t ξ := by
  rw [TauCeti.fourierAtom_apply, expChar_def, real_inner_comm]
  congr 1; ring

private lemma fourier_eq_integral_expChar (f : EuclideanSpace ℝ (Fin d) → ℂ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    𝓕 f ξ = ∫ x, expChar ξ x * f x ∂volume := by
  rw [Real.fourier_eq']
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [smul_eq_mul, expChar_def]
  congr 2
  rw [real_inner_comm]
  push_cast
  ring

theorem integral_expChar_momentumRepBochnerMeasure {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {U : EuclideanSpace ℝ (Fin d) → (E →L[ℂ] E)}
    (hU : IsEuclideanUnitaryRep U) (u : E) (t : EuclideanSpace ℝ (Fin d)) :
    ∫ ξ, expChar t ξ ∂(momentumRepBochnerMeasure U u) = ⟪u, U t u⟫_ℂ := by
  simp_rw [← fourierAtom_eq_expChar]
  exact TauCeti.integral_fourierAtom_bochnerMeasure
    (continuous_const.inner (hU.continuous_apply u)) (isPositiveDefiniteSub_repFun hU u) t

theorem inner_unitary_eq_integral_momentumRepBochnerMeasure {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {U : EuclideanSpace ℝ (Fin d) → (E →L[ℂ] E)}
    (hU : IsEuclideanUnitaryRep U) (u : E) (s t : EuclideanSpace ℝ (Fin d)) :
    ⟪U s u, U t u⟫_ℂ =
      ∫ ξ, expChar ξ t * star (expChar ξ s) ∂(momentumRepBochnerMeasure U u) := by
  have heq : ⟪U s u, U t u⟫_ℂ = ⟪u, U (t - s) u⟫_ℂ := by
    rw [← hU.inner_map_map s u (U (t - s) u), ← mul_apply_eq_comp, ← hU.map_add, add_sub_cancel]
  rw [heq, ← integral_expChar_momentumRepBochnerMeasure hU u (t - s)]
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [expChar_sub_left, expChar_comm t ξ, expChar_comm s ξ]

theorem momentumRepBochnerMeasure_univ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {U : EuclideanSpace ℝ (Fin d) → (E →L[ℂ] E)} (hU : IsEuclideanUnitaryRep U) (u : E) :
    momentumRepBochnerMeasure U u Set.univ = ENNReal.ofReal (‖u‖ ^ 2) := by
  refine (TauCeti.bochnerMeasure_univ (continuous_const.inner (hU.continuous_apply u))
    (isPositiveDefiniteSub_repFun hU u)).trans ?_
  rw [hU.map_zero, one_apply_eq_self]
  change ENNReal.ofReal (RCLike.re ⟪u, u⟫_ℂ) = ENNReal.ofReal (‖u‖ ^ 2)
  rw [inner_self_eq_norm_sq (𝕜 := ℂ) u]

private def unitaryConv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (U : EuclideanSpace ℝ (Fin d) → (E →L[ℂ] E))
    (φ : EuclideanSpace ℝ (Fin d) → ℂ) (u : E) : E :=
  ∫ t, φ t • U t u ∂volume

private lemma integrable_smul_unitary {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {U : EuclideanSpace ℝ (Fin d) → (E →L[ℂ] E)} (hU : IsEuclideanUnitaryRep U)
    {φ : EuclideanSpace ℝ (Fin d) → ℂ} (hφ_cont : Continuous φ) (hφ_comp : HasCompactSupport φ)
    (u : E) : Integrable (fun t ↦ φ t • U t u) volume :=
  (hφ_cont.smul (hU.continuous_apply u)).integrable_of_hasCompactSupport hφ_comp.smul_right

private lemma inner_unitaryConv_unitaryConv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {U : EuclideanSpace ℝ (Fin d) → (E →L[ℂ] E)}
    (hU : IsEuclideanUnitaryRep U) {φ₁ φ₂ : EuclideanSpace ℝ (Fin d) → ℂ}
    (hφ₁_cont : Continuous φ₁) (hφ₁_comp : HasCompactSupport φ₁)
    (hφ₂_cont : Continuous φ₂) (hφ₂_comp : HasCompactSupport φ₂) (u : E) :
    ⟪unitaryConv U φ₁ u, unitaryConv U φ₂ u⟫_ℂ =
      ∫ ξ, star (𝓕 φ₁ ξ) * 𝓕 φ₂ ξ ∂(momentumRepBochnerMeasure U u) := by
  let K : Set (EuclideanSpace ℝ (Fin d)) := tsupport φ₁ ∪ tsupport φ₂
  have hK_comp : IsCompact K := hφ₁_comp.isCompact.union hφ₂_comp.isCompact
  have : IsFiniteMeasure (volume.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK_comp.measure_lt_top⟩
  let ν := momentumRepBochnerMeasure U u
  have hL (w : E) : ⟪unitaryConv U φ₁ u, w⟫_ℂ =
      ∫ s in K, star (φ₁ s) * ⟪U s u, w⟫_ℂ ∂volume := by
    rw [← inner_conj_symm]
    change (starRingEnd ℂ) ((innerSL ℂ w) (∫ t, φ₁ t • U t u)) = _
    rw [← (innerSL ℂ w).integral_comp_comm (integrable_smul_unitary hU hφ₁_cont hφ₁_comp u)]
    change Complex.conjCLE.toContinuousLinearMap (∫ t, (innerSL ℂ w) (φ₁ t • U t u)) = _
    rw [← ContinuousLinearMap.integral_comp_comm Complex.conjCLE.toContinuousLinearMap
        ((innerSL ℂ w).integrable_comp (integrable_smul_unitary hU hφ₁_cont hφ₁_comp u)),
      setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs ↦ by
        rw [image_eq_zero_of_notMem_tsupport fun hc ↦ hs (Or.inl hc), star_zero, zero_mul]]
    refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
    change star (⟪w, φ₁ s • U s u⟫_ℂ) = _
    rw [inner_smul_right, star_mul, Complex.star_def, inner_conj_symm, ← Complex.star_def,
      mul_comm]
  have hR (s : EuclideanSpace ℝ (Fin d)) : ⟪U s u, unitaryConv U φ₂ u⟫_ℂ =
      ∫ t in K, φ₂ t * ⟪U s u, U t u⟫_ℂ ∂volume := by
    change (innerSL ℂ (U s u)) (∫ t, φ₂ t • U t u) = _
    rw [← (innerSL ℂ (U s u)).integral_comp_comm (integrable_smul_unitary hU hφ₂_cont hφ₂_comp u),
      setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
        rw [image_eq_zero_of_notMem_tsupport fun hc ↦ ht (Or.inr hc), zero_mul]]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    change ⟪U s u, φ₂ t • U t u⟫_ℂ = _
    rw [inner_smul_right]
  rw [hL (unitaryConv U φ₂ u)]
  simp_rw [hR, inner_unitary_eq_integral_momentumRepBochnerMeasure hU u]
  obtain ⟨M₁, hM₁⟩ := hφ₁_comp.exists_bound_of_continuous hφ₁_cont
  obtain ⟨M₂, hM₂⟩ := hφ₂_comp.exists_bound_of_continuous hφ₂_cont
  have hM₁_nn : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ 0)
  have hM₂_nn : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ 0)
  let g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ :=
    fun s t ξ ↦ star (φ₁ s) * (φ₂ t * (expChar ξ t * star (expChar ξ s)))
  have hg_cont : Continuous (fun p : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d) ↦ g p.1.1 p.1.2 p.2) := by
    dsimp only [g]
    have hexp2 : Continuous (fun p : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) ↦ expChar p.2 p.1.2) := by
      have : (fun p : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
          EuclideanSpace ℝ (Fin d) ↦ expChar p.2 p.1.2) =
          fun p ↦ Complex.exp (-(2 * Real.pi * Complex.I) * (⟪p.2, p.1.2⟫_ℝ : ℂ)) :=
        funext fun p ↦ expChar_def _ _
      rw [this]; fun_prop
    have hexp1 : Continuous (fun p : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) ↦ expChar p.2 p.1.1) := by
      have : (fun p : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
          EuclideanSpace ℝ (Fin d) ↦ expChar p.2 p.1.1) =
          fun p ↦ Complex.exp (-(2 * Real.pi * Complex.I) * (⟪p.2, p.1.1⟫_ℝ : ℂ)) :=
        funext fun p ↦ expChar_def _ _
      rw [this]; fun_prop
    fun_prop
  have hg_bd (s t ξ : EuclideanSpace ℝ (Fin d)) : ‖g s t ξ‖ ≤ M₁ * M₂ := by
    dsimp only [g]
    rw [norm_mul, norm_mul, norm_mul, norm_star, norm_star, norm_expChar, norm_expChar, mul_one,
      mul_one]
    exact mul_le_mul (hM₁ s) (hM₂ t) (norm_nonneg _) hM₁_nn
  have hint_tξ (s : EuclideanSpace ℝ (Fin d)) :
      Integrable (Function.uncurry fun t ξ ↦ g s t ξ) ((volume.restrict K).prod ν) :=
    Integrable.of_bound
      ((hg_cont.comp (Continuous.prodMk
        (continuous_const.prodMk continuous_fst) continuous_snd)).aestronglyMeasurable)
      (M₁ * M₂) (Eventually.of_forall fun ⟨t, ξ⟩ ↦ hg_bd s t ξ)
  have h1 : (∫ s in K, star (φ₁ s) * ∫ t in K, φ₂ t *
      ∫ ξ, expChar ξ t * star (expChar ξ s) ∂ν ∂volume ∂volume) =
      ∫ s in K, ∫ ξ, ∫ t in K, g s t ξ ∂volume ∂ν ∂volume := by
    refine setIntegral_congr_fun hK_comp.measurableSet fun s _ ↦ ?_
    rw [← integral_const_mul]
    have hinner : (fun t ↦ star (φ₁ s) * (φ₂ t *
        ∫ ξ, expChar ξ t * star (expChar ξ s) ∂ν)) = fun t ↦ ∫ ξ, g s t ξ ∂ν := funext fun t ↦ by
      rw [← integral_const_mul, ← integral_const_mul]
    rw [hinner, integral_integral_swap (hint_tξ s)]
  rw [h1]
  have hint_sξ' : Integrable (Function.uncurry fun s ξ ↦ ∫ t in K, g s t ξ ∂volume)
      ((volume.restrict K).prod ν) := by
    refine Integrable.of_bound ?_ (M₁ * M₂ * (volume.real K)) ?_
    · have hm : StronglyMeasurable (fun p : (EuclideanSpace ℝ (Fin d) ×
          EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦ g p.1.1 p.2 p.1.2) :=
        (hg_cont.comp (Continuous.prodMk
          (continuous_fst.comp continuous_fst |>.prodMk continuous_snd)
          (continuous_snd.comp continuous_fst))).stronglyMeasurable
      exact hm.integral_prod_right'.aestronglyMeasurable
    · refine Eventually.of_forall fun ⟨s, ξ⟩ ↦ ?_
      refine (norm_integral_le_integral_norm _).trans ?_
      refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (integrable_const (M₁ * M₂)) (Eventually.of_forall fun t ↦ hg_bd s t ξ)).trans_eq ?_
      simp [Measure.real_def, mul_comm]
  rw [integral_integral_swap hint_sξ']
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  dsimp only
  have hfact : (∫ s in K, ∫ t in K, g s t ξ ∂volume ∂volume) =
      (∫ s in K, star (φ₁ s) * star (expChar ξ s) ∂volume) *
        (∫ t in K, φ₂ t * expChar ξ t ∂volume) := by
    have hinner (s : EuclideanSpace ℝ (Fin d)) : (∫ t in K, g s t ξ ∂volume) =
        (star (φ₁ s) * star (expChar ξ s)) * ∫ t in K, φ₂ t * expChar ξ t ∂volume := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun hK_comp.measurableSet fun t _ ↦ ?_
      dsimp only [g]; ring
    simp_rw [hinner, integral_mul_const]
  rw [hfact, fourier_eq_integral_expChar, fourier_eq_integral_expChar]
  congr 1
  · have hfull1 : (∫ s in K, star (φ₁ s) * star (expChar ξ s) ∂volume) =
        Complex.conjCLE.toContinuousLinearMap (∫ s, (expChar ξ * φ₁) s ∂volume) := by
      rw [← ContinuousLinearMap.integral_comp_comm Complex.conjCLE.toContinuousLinearMap
          ((continuous_expChar ξ |>.mul hφ₁_cont).integrable_of_hasCompactSupport
            hφ₁_comp.mul_left),
        setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs ↦ by
          rw [image_eq_zero_of_notMem_tsupport fun hc ↦ hs (Or.inl hc), star_zero, zero_mul]]
      refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
      change star (φ₁ s) * star (expChar ξ s) = star (expChar ξ s * φ₁ s)
      rw [star_mul, mul_comm]
    exact hfull1
  · rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
      rw [image_eq_zero_of_notMem_tsupport fun hc ↦ ht (Or.inr hc), zero_mul]]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ by ring)

private lemma exists_fourier_norm_bound {φ : EuclideanSpace ℝ (Fin d) → ℂ}
    (hφ_cont : Continuous φ) (hφ_comp : HasCompactSupport φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ, ‖𝓕 φ ξ‖ ≤ C := by
  obtain ⟨M, hM⟩ := hφ_comp.exists_bound_of_continuous hφ_cont
  have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine ⟨M * volume.real (tsupport φ), by positivity, fun ξ ↦ ?_⟩
  rw [fourier_eq_integral_expChar,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := tsupport φ) fun x hx ↦ by
      rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]]
  have : IsFiniteMeasure (volume.restrict (tsupport φ)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hφ_comp.isCompact.measure_lt_top⟩
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (integrable_const M) (Eventually.of_forall fun x ↦ ?_)).trans_eq ?_
  · dsimp only; rw [norm_mul, norm_expChar, one_mul]; exact hM x
  · simp [Measure.real_def, mul_comm]

private lemma repBochnerMeasure_unitaryConv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {U : EuclideanSpace ℝ (Fin d) → (E →L[ℂ] E)}
    (hU : IsEuclideanUnitaryRep U) {φ : EuclideanSpace ℝ (Fin d) → ℂ}
    (hφ_cont : Continuous φ) (hφ_comp : HasCompactSupport φ) (u : E) :
    momentumRepBochnerMeasure U (unitaryConv U φ u) =
      (momentumRepBochnerMeasure U u).withDensity (fun ξ ↦ ENNReal.ofReal (‖𝓕 φ ξ‖ ^ 2)) := by
  let ν := momentumRepBochnerMeasure U u
  have hf_cont : Continuous (𝓕 φ) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ (hφ_cont.integrable_of_hasCompactSupport hφ_comp)
  obtain ⟨C, _, hbd⟩ := exists_fourier_norm_bound hφ_cont hφ_comp
  have hint_sq : Integrable (fun ξ ↦ ‖𝓕 φ ξ‖ ^ 2) ν :=
    Integrable.of_bound (hf_cont.norm.pow 2).aestronglyMeasurable (C ^ 2)
      (Eventually.of_forall fun ξ ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hbd ξ) 2)
  have : IsFiniteMeasure (ν.withDensity fun ξ ↦ ENNReal.ofReal (‖𝓕 φ ξ‖ ^ 2)) :=
    isFiniteMeasure_withDensity_ofReal hint_sq.2
  refine (TauCeti.eq_bochnerMeasure _ fun r ↦ ?_).symm
  have hUr : U r (unitaryConv U φ u) = unitaryConv U (fun t ↦ φ (t - r)) u := by
    rw [unitaryConv, unitaryConv,
      ← (U r).integral_comp_comm (integrable_smul_unitary hU hφ_cont hφ_comp u),
      ← integral_add_right_eq_self (fun t ↦ φ (t - r) • U t u) r]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [add_sub_cancel_right, ContinuousLinearMap.map_smul, ← mul_apply_eq_comp, ← hU.map_add,
      add_comm r t]
  have hφr_cont : Continuous (fun t ↦ φ (t - r)) :=
    hφ_cont.comp (continuous_id.sub continuous_const)
  have hφr_comp : HasCompactSupport (fun t ↦ φ (t - r)) := by
    simpa [sub_eq_add_neg, Function.comp_def, Homeomorph.addRight] using
      hφ_comp.comp_homeomorph (Homeomorph.addRight (-r))
  have hfour_r (ξ : EuclideanSpace ℝ (Fin d)) :
      𝓕 (fun t ↦ φ (t - r)) ξ = expChar ξ r * 𝓕 φ ξ := by
    rw [fourier_eq_integral_expChar, fourier_eq_integral_expChar,
      ← integral_add_right_eq_self (fun t ↦ expChar ξ t * φ (t - r)) r, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [add_sub_cancel_right, expChar_add_right]
    ring
  have hwd : (momentumRepBochnerMeasure U u).withDensity (fun ξ ↦ ENNReal.ofReal (‖𝓕 φ ξ‖ ^ 2)) =
      (momentumRepBochnerMeasure U u).withDensity (ENNReal.ofReal ∘ ((fun ξ ↦ ‖𝓕 φ ξ‖) ^ 2)) :=
    rfl
  rw [hUr, inner_unitaryConv_unitaryConv hU hφ_cont hφ_comp hφr_cont hφr_comp u, hwd,
    integral_withDensity_eq_integral_toReal_smul
      (ENNReal.measurable_ofReal.comp (hf_cont.norm.pow 2).measurable)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  dsimp only [Function.comp_apply, Pi.pow_apply]
  rw [fourierAtom_eq_expChar, ENNReal.toReal_ofReal (sq_nonneg _), Complex.real_smul, hfour_r ξ,
    Complex.star_def, expChar_comm ξ r, mul_comm (expChar r ξ), ← mul_assoc, Complex.conj_mul']
  push_cast; ring

private lemma l2_norm_sq_eq_integral {α : Type*} [MeasurableSpace α] {ν : Measure α}
    (f : Lp ℂ 2 ν) : ‖f‖ ^ 2 = ∫ x, ‖(f : _ → ℂ) x‖ ^ 2 ∂ν := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ) f, L2.inner_def]
  change Complex.reCLM (∫ x, ⟪(f : _ → ℂ) x, (f : _ → ℂ) x⟫_ℂ ∂ν) = _
  rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner f f)]
  exact integral_congr_ae <| Eventually.of_forall fun x ↦
    inner_self_eq_norm_sq (𝕜 := ℂ) ((f : _ → ℂ) x)

theorem unitaryRep_ae_eq_indicator_translate {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hopen : IsOpen Ω)
    {H : Fin d → Lp ℂ 2 (volume.restrict Ω) →ₗ.[ℂ] Lp ℂ 2 (volume.restrict Ω)}
    (hH : IsCommutingMomentumExtension Ω H) {x₀ : EuclideanSpace ℝ (Fin d)} {r : ℝ} (_hr : 0 < r)
    (hball3 : closedBall x₀ (3 * r) ⊆ Ω) (u : Lp ℂ 2 (volume.restrict Ω))
    (hu_supp : ∀ᵐ x ∂volume.restrict Ω, x ∉ ball x₀ r → (u : _ → ℂ) x = 0)
    {t : EuclideanSpace ℝ (Fin d)} (ht : t ∈ ball (0 : EuclideanSpace ℝ (Fin d)) r) :
    (unitaryRepOfMomentumExtension hH t u : _ → ℂ) =ᵐ[volume.restrict Ω]
      fun x ↦ Ω.indicator (u : _ → ℂ) (x + t) := by
  let U := unitaryRepOfMomentumExtension hH
  let hU := isEuclideanUnitaryRep_unitaryRepOfMomentumExtension hH
  let V := ball x₀ (2 * r)
  have ht_norm : ‖t‖ < r := by simpa [dist_eq_norm] using mem_ball.mp ht
  have hseg : ∀ x ∈ V, ∀ θ ∈ Icc (0 : ℝ) 1, x + θ • t ∈ Ω := fun x hx θ hθ ↦ by
    refine hball3 (mem_closedBall.mpr ((dist_triangle _ x x₀).trans ?_))
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hθ.1]
    linarith [mul_le_mul hθ.2 ht_norm.le (norm_nonneg t) zero_le_one, mem_ball.mp hx]
  have hV_sub : V ⊆ Ω := fun x hx ↦ by simpa using hseg x hx 0 ⟨le_rfl, zero_le_one⟩
  have hae_V : ∀ᵐ x ∂volume, x ∈ V → (U t u : _ → ℂ) x = Ω.indicator (u : _ → ℂ) (x + t) := by
    rw [← ae_restrict_iff' isOpen_ball.measurableSet]
    filter_upwards [unitaryRepOfMomentumExtension_ae_eq_translate hopen hH t isOpen_ball hseg u,
      ae_restrict_mem isOpen_ball.measurableSet] with x hx1 hxV
    rw [hx1, indicator_of_mem (by simpa using hseg x hxV 1 ⟨zero_le_one, le_rfl⟩)]
  have hint_U : Integrable (fun x ↦ ‖(U t u : _ → ℂ) x‖ ^ 2) (volume.restrict Ω) :=
    (Lp.memLp (U t u)).integrable_norm_pow two_ne_zero
  have hint_u : Integrable (fun x ↦ ‖(u : _ → ℂ) x‖ ^ 2) (volume.restrict Ω) :=
    (Lp.memLp u).integrable_norm_pow two_ne_zero
  let W := (· + t) '' V
  have hW_open : IsOpen W := (Homeomorph.addRight t).isOpenMap V isOpen_ball
  have hW_sub : W ⊆ Ω := by rintro _ ⟨x, hx, rfl⟩; simpa using hseg x hx 1 ⟨zero_le_one, le_rfl⟩
  have hball_W : ball x₀ r ⊆ W := fun y hy ↦ ⟨y - t, mem_ball.mpr <| by
    have hy' : ‖y - x₀‖ < r := by simpa [dist_eq_norm] using mem_ball.mp hy
    rw [dist_eq_norm, show y - t - x₀ = (y - x₀) - t by abel]
    exact (norm_sub_le _ _).trans_lt (by linarith), sub_add_cancel y t⟩
  have hV_eq_W : ∫ x in V, ‖(U t u : _ → ℂ) x‖ ^ 2 ∂volume =
      ∫ y in W, ‖(u : _ → ℂ) y‖ ^ 2 ∂volume := by
    calc ∫ x in V, ‖(U t u : _ → ℂ) x‖ ^ 2 ∂volume
        = ∫ x in V, ‖Ω.indicator (u : _ → ℂ) (x + t)‖ ^ 2 ∂volume :=
          integral_congr_ae ((ae_restrict_iff' isOpen_ball.measurableSet).mpr
            (hae_V.mono fun x hx hxV ↦ by dsimp only; rw [hx hxV]))
      _ = ∫ y in W, ‖Ω.indicator (u : _ → ℂ) y‖ ^ 2 ∂volume := by
          simpa only [W, Set.preimage_image_eq V (add_left_injective t)] using
            (measurePreserving_add_right volume t).setIntegral_preimage_emb
              (Homeomorph.addRight t).measurableEmbedding
              (fun y ↦ ‖Ω.indicator (u : _ → ℂ) y‖ ^ 2) ((· + t) '' V)
      _ = ∫ y in W, ‖(u : _ → ℂ) y‖ ^ 2 ∂volume :=
          setIntegral_congr_fun hW_open.measurableSet fun y hy ↦ by
            rw [indicator_of_mem (hW_sub hy)]
  have hW_eq_Ω : ∫ y in W, ‖(u : _ → ℂ) y‖ ^ 2 ∂volume =
      ∫ y in Ω, ‖(u : _ → ℂ) y‖ ^ 2 ∂volume := by
    have hsp := integral_add_compl hW_open.measurableSet hint_u
    have hrest : ∫ y in Wᶜ, ‖(u : _ → ℂ) y‖ ^ 2 ∂(volume.restrict Ω) = 0 := by
      refine (integral_congr_ae ?_).trans (integral_zero _ _)
      have hu_univ : ∀ᵐ y ∂(volume.restrict Ω).restrict univ,
          y ∉ ball x₀ r → (u : _ → ℂ) y = 0 := by rwa [Measure.restrict_univ]
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Set.subset_univ Wᶜ) hu_univ,
        ae_restrict_mem hW_open.measurableSet.compl] with y hy hyW
      rw [hy fun hyB ↦ hyW (hball_W hyB), norm_zero, zero_pow two_ne_zero]
    rw [hrest, add_zero] at hsp
    simpa [Measure.restrict_restrict hW_open.measurableSet, inter_eq_self_of_subset_left hW_sub]
      using hsp
  have hV_meas : MeasurableSet V := isOpen_ball.measurableSet
  have hcompl_zero : ∀ᵐ x ∂volume, x ∈ Vᶜ ∩ Ω → (U t u : _ → ℂ) x = 0 := by
    rw [← ae_restrict_iff' (hV_meas.compl.inter hopen.measurableSet),
      ← Measure.restrict_restrict hV_meas.compl]
    have hsp := integral_add_compl hV_meas hint_U
    have hV_eq_Ω : ∫ x in V, ‖(U t u : _ → ℂ) x‖ ^ 2 ∂(volume.restrict Ω) =
        ∫ x in Ω, ‖(U t u : _ → ℂ) x‖ ^ 2 ∂volume := by
      rw [Measure.restrict_restrict hV_meas, inter_eq_self_of_subset_left hV_sub,
        hV_eq_W, hW_eq_Ω, ← l2_norm_sq_eq_integral, ← hU.norm_map t u, l2_norm_sq_eq_integral]
    have h0 : ∫ x in Vᶜ, ‖(U t u : _ → ℂ) x‖ ^ 2 ∂(volume.restrict Ω) = 0 := by linarith
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
      hint_U.restrict).mp h0] with x hx
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hx)
  have hshift_ae : ∀ᵐ x ∂volume, x + t ∈ Ω → x + t ∉ ball x₀ r → (u : _ → ℂ) (x + t) = 0 :=
    (measurePreserving_add_right volume t).quasiMeasurePreserving.ae
      ((ae_restrict_iff' hopen.measurableSet).mp hu_supp)
  rw [EventuallyEq, ae_restrict_iff' hopen.measurableSet]
  filter_upwards [hae_V, hcompl_zero, hshift_ae] with x hV hc hs hxΩ
  by_cases hxV : x ∈ V
  · exact hV hxV
  · rw [hc ⟨hxV, hxΩ⟩]
    by_cases hxtΩ : x + t ∈ Ω
    · have hxB : x + t ∉ ball x₀ r := fun hmem ↦ hxV (mem_ball.mpr <| by
        have hm : ‖(x + t) - x₀‖ < r := by simpa [dist_eq_norm] using mem_ball.mp hmem
        rw [dist_eq_norm, show x - x₀ = (x + t - x₀) - t by abel]
        exact (norm_sub_le _ _).trans_lt (by linarith))
      rw [indicator_of_mem hxtΩ, hs hxtΩ hxB]
    · rw [indicator_of_notMem hxtΩ]

private lemma unitaryConv_ae_eq_conv {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hopen : IsOpen Ω)
    {H : Fin d → Lp ℂ 2 (volume.restrict Ω) →ₗ.[ℂ] Lp ℂ 2 (volume.restrict Ω)}
    (hH : IsCommutingMomentumExtension Ω H) {x₀ : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : 0 < r)
    (hball3 : closedBall x₀ (3 * r) ⊆ Ω) {φ : EuclideanSpace ℝ (Fin d) → ℂ}
    (hφ_cont : Continuous φ) (hφ_supp : tsupport φ ⊆ ball (0 : EuclideanSpace ℝ (Fin d)) r)
    (u : Lp ℂ 2 (volume.restrict Ω))
    (hu_supp : ∀ᵐ x ∂volume.restrict Ω, x ∉ ball x₀ r → (u : _ → ℂ) x = 0) :
    ((unitaryConv (unitaryRepOfMomentumExtension hH) φ u : Lp ℂ 2 (volume.restrict Ω)) :
      _ → ℂ) =ᵐ[volume.restrict Ω]
      fun x ↦ ∫ y, φ (y - x) * Ω.indicator (u : _ → ℂ) y ∂volume := by
  let U := unitaryRepOfMomentumExtension hH
  let hU := isEuclideanUnitaryRep_unitaryRepOfMomentumExtension hH
  let S : Lp ℂ 2 (volume.restrict Ω) := unitaryConv U φ u
  have hφ_comp : HasCompactSupport φ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) r).of_isClosed_subset
      (isClosed_tsupport φ) (hφ_supp.trans ball_subset_closedBall)
  let u0 : EuclideanSpace ℝ (Fin d) → ℂ := Ω.indicator (u : _ → ℂ)
  have hu0_mem : MemLp u0 2 volume :=
    (memLp_indicator_iff_restrict hopen.measurableSet.nullMeasurableSet).mpr (Lp.memLp u)
  have hu0_int : Integrable u0 volume := by
    have hK : u0 =ᵐ[volume] (closedBall x₀ r).indicator u0 := by
      filter_upwards [(ae_restrict_iff' hopen.measurableSet).mp hu_supp] with x hx
      by_cases hxΩ : x ∈ Ω
      · by_cases hxB : x ∈ ball x₀ r
        · simp [u0, indicator_of_mem hxΩ, indicator_of_mem (ball_subset_closedBall hxB)]
        · have h0 : u0 x = 0 := by simp [u0, indicator_of_mem hxΩ, hx hxΩ hxB]
          rw [h0]; symm; rw [indicator_apply_eq_zero]; intro _; exact h0
      · have h0 : u0 x = 0 := by simp [u0, indicator_of_notMem hxΩ]
        rw [h0]; symm; rw [indicator_apply_eq_zero]; intro _; exact h0
    refine Integrable.congr ?_ hK.symm
    rw [integrable_indicator_iff measurableSet_closedBall]
    have : IsFiniteMeasure (volume.restrict (closedBall x₀ r)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_closedBall x₀ r).measure_lt_top⟩
    exact (hu0_mem.restrict _).integrable one_le_two
  let convFn : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦ ∫ y, φ (y - x) * u0 y ∂volume
  have hconv_cont : Continuous convFn := by
    obtain ⟨Mφ, hMφ⟩ := hφ_comp.exists_bound_of_continuous hφ_cont
    refine continuous_of_dominated (bound := fun y ↦ Mφ * ‖u0 y‖)
      (fun x ↦ (hφ_cont.comp (continuous_id.sub continuous_const)).aestronglyMeasurable.mul
        hu0_mem.aestronglyMeasurable)
      (fun x ↦ Eventually.of_forall fun y ↦ by
        change ‖φ (y - x) * u0 y‖ ≤ Mφ * ‖u0 y‖
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hMφ (y - x)) (norm_nonneg _))
      (hu0_int.norm.const_mul Mφ)
      (Eventually.of_forall fun y ↦
        (hφ_cont.comp (continuous_const.sub continuous_id)).mul continuous_const)
  have hloc_S : LocallyIntegrableOn (S : _ → ℂ) Ω volume := by
    intro x hx
    obtain ⟨U, hUx, hint⟩ := ((Lp.memLp S).locallyIntegrable one_le_two) x
    obtain ⟨V, hVU, hVopen, hxV⟩ := _root_.mem_nhds_iff.mp hUx
    refine ⟨V ∩ Ω, nhdsWithin_le_nhds ((hVopen.inter hopen).mem_nhds ⟨hxV, hx⟩), ?_⟩
    rw [IntegrableOn, ← Measure.restrict_restrict hVopen.measurableSet]
    exact hint.mono_set hVU
  have hloc_C : LocallyIntegrableOn convFn Ω volume :=
    hconv_cont.locallyIntegrable.locallyIntegrableOn Ω
  have hae : ∀ᵐ x ∂volume, x ∈ Ω → (S : _ → ℂ) x - convFn x = 0 := by
    refine hopen.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hloc_S.sub hloc_C)
      fun g hg_diff hg_comp hg_supp ↦ ?_
    have hg_mem : MemLp (fun x ↦ (g x : ℂ)) 2 (volume.restrict Ω) :=
      ((Complex.ofRealCLM.contDiff.comp hg_diff).continuous.memLp_of_hasCompactSupport
        (hg_comp.comp_left Complex.ofReal_zero)).mono_measure Measure.restrict_le_self
    let ψ : Lp ℂ 2 (volume.restrict Ω) := hg_mem.toLp (fun x ↦ (g x : ℂ))
    have hLHS : ⟪ψ, S⟫_ℂ = ∫ x, g x • (S : _ → ℂ) x ∂volume := by
      rw [L2.inner_def]
      trans ∫ x in Ω, g x • (S : _ → ℂ) x ∂volume
      · refine integral_congr_ae ?_
        filter_upwards [hg_mem.coeFn_toLp] with x hx
        rw [hx, RCLike.inner_apply, mul_comm, Complex.conj_ofReal, Complex.real_smul]
      · exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxΩ ↦ by
          rw [image_eq_zero_of_notMem_tsupport fun hc ↦ hxΩ (hg_supp hc), zero_smul]
    have hinner_S : ⟪ψ, S⟫_ℂ = ∫ t in ball (0 : EuclideanSpace ℝ (Fin d)) r,
        φ t * ∫ x, g x • u0 (x + t) ∂volume ∂volume := by
      change (innerSL ℂ ψ) (∫ t, φ t • U t u) = _
      rw [← (innerSL ℂ ψ).integral_comp_comm (integrable_smul_unitary hU hφ_cont hφ_comp u),
        ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ball 0 r) fun t ht ↦ by
          rw [image_eq_zero_of_notMem_tsupport fun hc ↦ ht (hφ_supp hc), zero_smul, map_zero]]
      refine setIntegral_congr_fun isOpen_ball.measurableSet fun t ht ↦ ?_
      change ⟪ψ, φ t • U t u⟫_ℂ = _
      rw [inner_smul_right, L2.inner_def]
      congr 1
      trans ∫ x in Ω, g x • u0 (x + t) ∂volume
      · refine integral_congr_ae ?_
        filter_upwards [hg_mem.coeFn_toLp,
          unitaryRep_ae_eq_indicator_translate hopen hH hr hball3 u hu_supp ht] with x hx1 hx2
        rw [hx1, hx2, RCLike.inner_apply, mul_comm, Complex.conj_ofReal, Complex.real_smul]
      · exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxΩ ↦ by
          rw [image_eq_zero_of_notMem_tsupport fun hc ↦ hxΩ (hg_supp hc), zero_smul]
    have hRHS : ∫ x, g x • convFn x ∂volume =
        ∫ x in tsupport g, ∫ y, g x • (φ (y - x) * u0 y) ∂volume ∂volume := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := tsupport g) fun x hx ↦ by
        rw [image_eq_zero_of_notMem_tsupport hx, zero_smul]]
      refine setIntegral_congr_fun (isClosed_tsupport g).measurableSet fun x _ ↦ ?_
      dsimp only [convFn]; rw [← integral_smul]
    have hRHS' : ∫ x in tsupport g, ∫ y, g x • (φ (y - x) * u0 y) ∂volume ∂volume =
        ∫ t in ball (0 : EuclideanSpace ℝ (Fin d)) r,
          φ t * ∫ x, g x • u0 (x + t) ∂volume ∂volume := by
      have hswap_xy (x : EuclideanSpace ℝ (Fin d)) : ∫ y, g x • (φ (y - x) * u0 y) ∂volume =
          ∫ t in ball (0 : EuclideanSpace ℝ (Fin d)) r, φ t * (g x • u0 (x + t)) ∂volume := by
        rw [← integral_add_left_eq_self (fun y ↦ g x • (φ (y - x) * u0 y)) x,
          ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ball 0 r) fun t ht ↦ by
            rw [add_sub_cancel_left,
              image_eq_zero_of_notMem_tsupport fun hc ↦ ht (hφ_supp hc), zero_mul, smul_zero]]
        refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
        dsimp only; rw [add_sub_cancel_left, Complex.real_smul, Complex.real_smul]; ring
      simp_rw [hswap_xy]
      obtain ⟨Mφ, hMφ⟩ := hφ_comp.exists_bound_of_continuous hφ_cont
      obtain ⟨Mg, hMg⟩ := hg_comp.exists_bound_of_continuous hg_diff.continuous
      have hMφ_nn : 0 ≤ Mφ := (norm_nonneg _).trans (hMφ 0)
      have hMg_nn : 0 ≤ Mg := (norm_nonneg _).trans (hMg 0)
      have : IsFiniteMeasure (volume.restrict (tsupport g)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact hg_comp.isCompact.measure_lt_top⟩
      have : IsFiniteMeasure (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin d)) r)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
      have hint_prod : Integrable (Function.uncurry fun x t ↦ φ t * (g x • u0 (x + t)))
          ((volume.restrict (tsupport g)).prod
            (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin d)) r))) := by
        let μ1 := volume.restrict (tsupport g)
        let μ2 := volume.restrict (ball (0 : EuclideanSpace ℝ (Fin d)) r)
        have hadd_m : Measurable
            (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ p.1 + p.2) :=
          measurable_fst.add measurable_snd
        have hqmp : QuasiMeasurePreserving
            (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ p.1 + p.2)
            (μ1.prod μ2) volume := by
          refine ⟨hadd_m.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hν0 ↦ ?_⟩
          rw [Measure.map_apply hadd_m hs]
          have hle : (μ1.prod μ2)
              ((fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ p.1 + p.2) ⁻¹' s) ≤
              (volume.prod volume)
              ((fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ p.1 + p.2) ⁻¹' s) :=
            Measure.prod_mono (Measure.restrict_le_self (s := tsupport g))
              (Measure.restrict_le_self (s := ball (0 : EuclideanSpace ℝ (Fin d)) r)) _
          have hzero : (volume.prod volume)
              ((fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ p.1 + p.2) ⁻¹' s) =
              0 := by
            rw [Measure.prod_apply (hs.preimage hadd_m)]
            have hslice (x : EuclideanSpace ℝ (Fin d)) :
                volume (Prod.mk x ⁻¹'
                  ((fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ p.1 + p.2) ⁻¹'
                    s)) = 0 := by
              change volume ((fun t ↦ x + t) ⁻¹' s) = 0
              rw [measure_preimage_add, hν0]
            simp_rw [hslice, lintegral_zero]
          exact le_antisymm (hle.trans hzero.le) zero_le
        have hsm : AEStronglyMeasurable (Function.uncurry fun x t ↦ φ t * (g x • u0 (x + t)))
            (μ1.prod μ2) :=
          (hφ_cont.comp continuous_snd).aestronglyMeasurable.mul
            ((hg_diff.continuous.comp continuous_fst).aestronglyMeasurable.smul
              (hu0_mem.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp))
        rw [integrable_prod_iff hsm]
        refine ⟨Eventually.of_forall fun x ↦ ?_,
          Integrable.mono' (g := fun _ ↦ Mφ * (Mg * ∫ y, ‖u0 y‖ ∂volume))
            (integrable_const _)
            hsm.norm.integral_prod_right' (Eventually.of_forall fun x ↦ ?_)⟩
        · have hshift : Integrable (fun t ↦ u0 (x + t))
              (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin d)) r)) :=
            (((measurePreserving_add_left volume x).integrable_comp_emb
              (Homeomorph.addLeft x).measurableEmbedding).mpr hu0_int).restrict
          exact (hshift.smul (g x)).bdd_mul (c := Mφ)
            hφ_cont.aestronglyMeasurable (Eventually.of_forall hMφ)
        · rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
          have hbound_int : Integrable (fun t ↦ Mφ * (Mg * ‖u0 (x + t)‖)) volume :=
            ((((measurePreserving_add_left volume x).integrable_comp_emb
              (Homeomorph.addLeft x).measurableEmbedding).mpr hu0_int).norm.const_mul Mg).const_mul
              Mφ
          refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
            hbound_int.restrict (Eventually.of_forall fun t ↦ ?_)).trans ?_
          · dsimp only [Function.uncurry]
            rw [norm_mul, norm_smul, Real.norm_eq_abs]
            exact mul_le_mul (hMφ t) (mul_le_mul_of_nonneg_right (hMg x) (norm_nonneg _))
              (by positivity) hMφ_nn
          · refine (setIntegral_le_integral hbound_int
              (Eventually.of_forall fun _ ↦ by positivity)).trans_eq ?_
            rw [integral_const_mul, integral_const_mul,
              integral_add_left_eq_self (fun t ↦ ‖u0 t‖) x]
      rw [integral_integral_swap hint_prod]
      refine setIntegral_congr_fun isOpen_ball.measurableSet fun t _ ↦ ?_
      rw [← integral_const_mul,
        setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
          rw [image_eq_zero_of_notMem_tsupport hx, zero_smul, mul_zero]]
    let ψR : 𝓓(⟨Ω, hopen⟩, ℝ) := TestFunction.mk g hg_diff hg_comp hg_supp
    change ∫ x, ψR x • ((S : _ → ℂ) x - convFn x) ∂volume = 0
    simp_rw [smul_sub]
    rw [integral_sub (ψR.integrable_smul hloc_S) (ψR.integrable_smul hloc_C)]
    change (∫ x, g x • (S : _ → ℂ) x ∂volume) - (∫ x, g x • convFn x ∂volume) = 0
    rw [← hLHS, hinner_S, hRHS, hRHS', sub_self]
  filter_upwards [(ae_restrict_iff' hopen.measurableSet).mpr hae] with x hx
  exact sub_eq_zero.mp hx

private lemma norm_fourier_ofReal_neg {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ_cont : Continuous φ) (hφ_comp : HasCompactSupport φ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    ‖𝓕 (fun x ↦ (φ x : ℂ)) (-ξ)‖ = ‖𝓕 (fun x ↦ (φ x : ℂ)) ξ‖ := by
  let φC : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦ (φ x : ℂ)
  have hsub : 𝓕 φC (-ξ) = star (𝓕 φC ξ) := by
    rw [fourier_eq_integral_expChar, fourier_eq_integral_expChar]
    have hint_c : Integrable (fun x ↦ expChar ξ x * φC x) volume :=
      ((continuous_expChar ξ).mul
        (Complex.ofRealCLM.continuous.comp hφ_cont)).integrable_of_hasCompactSupport
        (hφ_comp.comp_left Complex.ofReal_zero).mul_left
    change ∫ x, expChar (-ξ) x * φC x ∂volume =
      Complex.conjCLE.toContinuousLinearMap (∫ x, (fun y ↦ expChar ξ y * φC y) x ∂volume)
    rw [← ContinuousLinearMap.integral_comp_comm Complex.conjCLE.toContinuousLinearMap hint_c]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    change expChar (-ξ) x * (φ x : ℂ) = star (expChar ξ x * (φ x : ℂ))
    rw [star_mul, expChar_neg_left, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def,
      mul_comm]
  rw [hsub, norm_star]

theorem local_repBochnerMeasure_withDensity_eq_complex
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hopen : IsOpen Ω)
    {H : Fin d → Lp ℂ 2 (volume.restrict Ω) →ₗ.[ℂ] Lp ℂ 2 (volume.restrict Ω)}
    (hH : IsCommutingMomentumExtension Ω H) {x₀ : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : 0 < r)
    (hball3 : closedBall x₀ (3 * r) ⊆ Ω) {φ ψ : EuclideanSpace ℝ (Fin d) → ℂ}
    (hφ_cont : Continuous φ) (hφ_supp : tsupport φ ⊆ ball x₀ r)
    (hψ_cont : Continuous ψ) (hψ_supp : tsupport ψ ⊆ ball x₀ r)
    (hφ_mem : MemLp φ 2 (volume.restrict Ω))
    (hψ_mem : MemLp ψ 2 (volume.restrict Ω)) :
    (momentumRepBochnerMeasure (unitaryRepOfMomentumExtension hH) (hφ_mem.toLp φ)).withDensity
      (fun ξ ↦ ENNReal.ofReal (‖𝓕 ψ (-ξ)‖ ^ 2)) =
    (momentumRepBochnerMeasure (unitaryRepOfMomentumExtension hH) (hψ_mem.toLp ψ)).withDensity
      (fun ξ ↦ ENNReal.ofReal (‖𝓕 φ (-ξ)‖ ^ 2)) := by
  let U := unitaryRepOfMomentumExtension hH
  have hφ_comp : HasCompactSupport φ :=
    (isCompact_closedBall x₀ r).of_isClosed_subset (isClosed_tsupport φ)
      (hφ_supp.trans ball_subset_closedBall)
  have hψ_comp : HasCompactSupport ψ :=
    (isCompact_closedBall x₀ r).of_isClosed_subset (isClosed_tsupport ψ)
      (hψ_supp.trans ball_subset_closedBall)
  have hball_sub_Ω : ball x₀ r ⊆ Ω := fun x hx ↦ hball3 (mem_closedBall.mpr
    ((mem_ball.mp hx).le.trans (by linarith)))
  let φ₀ : EuclideanSpace ℝ (Fin d) → ℂ := fun t ↦ φ (x₀ - t)
  let ψ₀ : EuclideanSpace ℝ (Fin d) → ℂ := fun t ↦ ψ (x₀ - t)
  have hφ₀_cont : Continuous φ₀ := hφ_cont.comp (continuous_const.sub continuous_id)
  have hψ₀_cont : Continuous ψ₀ := hψ_cont.comp (continuous_const.sub continuous_id)
  have hφ₀_supp : tsupport φ₀ ⊆ ball (0 : EuclideanSpace ℝ (Fin d)) r := by
    have hsub : tsupport φ₀ ⊆ {t | x₀ - t ∈ tsupport φ} :=
      closure_minimal (fun t ht ↦ subset_tsupport φ fun h0 ↦ ht (by simp [φ₀, h0]))
        ((isClosed_tsupport φ).preimage (continuous_const.sub continuous_id))
    intro t ht
    have hmem := hφ_supp (hsub ht)
    rw [mem_ball, dist_eq_norm, show x₀ - t - x₀ = -t by abel, norm_neg] at hmem
    simpa [mem_ball_zero_iff] using hmem
  have hψ₀_supp : tsupport ψ₀ ⊆ ball (0 : EuclideanSpace ℝ (Fin d)) r := by
    have hsub : tsupport ψ₀ ⊆ {t | x₀ - t ∈ tsupport ψ} :=
      closure_minimal (fun t ht ↦ subset_tsupport ψ fun h0 ↦ ht (by simp [ψ₀, h0]))
        ((isClosed_tsupport ψ).preimage (continuous_const.sub continuous_id))
    intro t ht
    have hmem := hψ_supp (hsub ht)
    rw [mem_ball, dist_eq_norm, show x₀ - t - x₀ = -t by abel, norm_neg] at hmem
    simpa [mem_ball_zero_iff] using hmem
  have hφ₀_comp : HasCompactSupport φ₀ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) r).of_isClosed_subset
      (isClosed_tsupport φ₀) (hφ₀_supp.trans ball_subset_closedBall)
  have hψ₀_comp : HasCompactSupport ψ₀ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) r).of_isClosed_subset
      (isClosed_tsupport ψ₀) (hψ₀_supp.trans ball_subset_closedBall)
  have huφ_supp : ∀ᵐ x ∂volume.restrict Ω, x ∉ ball x₀ r → (hφ_mem.toLp φ : _ → ℂ) x = 0 := by
    filter_upwards [hφ_mem.coeFn_toLp] with x hx hxB
    rw [hx, image_eq_zero_of_notMem_tsupport fun hc ↦ hxB (hφ_supp hc)]
  have huψ_supp : ∀ᵐ x ∂volume.restrict Ω, x ∉ ball x₀ r → (hψ_mem.toLp ψ : _ → ℂ) x = 0 := by
    filter_upwards [hψ_mem.coeFn_toLp] with x hx hxB
    rw [hx, image_eq_zero_of_notMem_tsupport fun hc ↦ hxB (hψ_supp hc)]
  have hconv_eq : unitaryConv U φ₀ (hψ_mem.toLp ψ) = unitaryConv U ψ₀ (hφ_mem.toLp φ) := by
    apply Lp.ext
    filter_upwards [unitaryConv_ae_eq_conv hopen hH hr hball3 hφ₀_cont hφ₀_supp _ huψ_supp,
      unitaryConv_ae_eq_conv hopen hH hr hball3 hψ₀_cont hψ₀_supp _ huφ_supp] with x h1 h2
    rw [h1, h2]
    have hL : ∫ y, φ₀ (y - x) * Ω.indicator (hψ_mem.toLp ψ : _ → ℂ) y ∂volume =
        ∫ y, φ (x₀ - y + x) * ψ y ∂volume := by
      refine integral_congr_ae ?_
      filter_upwards [(ae_restrict_iff' hopen.measurableSet).mp hψ_mem.coeFn_toLp] with y hy
      by_cases hyΩ : y ∈ Ω
      · rw [indicator_of_mem hyΩ, hy hyΩ]; dsimp only [φ₀]; congr 2; abel
      · have h0 : ψ y = 0 :=
          image_eq_zero_of_notMem_tsupport fun hc ↦ hyΩ (hball_sub_Ω (hψ_supp hc))
        rw [indicator_of_notMem hyΩ, mul_zero, h0, mul_zero]
    have hR : ∫ z, ψ₀ (z - x) * Ω.indicator (hφ_mem.toLp φ : _ → ℂ) z ∂volume =
        ∫ z, ψ (x₀ - z + x) * φ z ∂volume := by
      refine integral_congr_ae ?_
      filter_upwards [(ae_restrict_iff' hopen.measurableSet).mp hφ_mem.coeFn_toLp] with z hz
      by_cases hzΩ : z ∈ Ω
      · rw [indicator_of_mem hzΩ, hz hzΩ]; dsimp only [ψ₀]; congr 2; abel
      · have h0 : φ z = 0 :=
          image_eq_zero_of_notMem_tsupport fun hc ↦ hzΩ (hball_sub_Ω (hφ_supp hc))
        rw [indicator_of_notMem hzΩ, mul_zero, h0, mul_zero]
    rw [hL, hR, ← (Measure.measurePreserving_sub_left volume (x₀ + x)).integral_comp
      (Homeomorph.subLeft (x₀ + x)).measurableEmbedding (fun z ↦ ψ (x₀ - z + x) * φ z)]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only [Homeomorph.coe_subLeft]
    rw [show x₀ - (x₀ + x - y) + x = y by abel, show x₀ + x - y = x₀ - y + x by abel, mul_comm]
  have hfour0 (χ : EuclideanSpace ℝ (Fin d) → ℂ) (ξ : EuclideanSpace ℝ (Fin d)) :
      ‖𝓕 (fun t ↦ χ (x₀ - t)) ξ‖ ^ 2 = ‖𝓕 χ (-ξ)‖ ^ 2 := by
    have hsub : 𝓕 (fun t ↦ χ (x₀ - t)) ξ = expChar ξ x₀ * 𝓕 χ (-ξ) := by
      rw [fourier_eq_integral_expChar, fourier_eq_integral_expChar, ← integral_const_mul,
        ← (Measure.measurePreserving_sub_left volume x₀).integral_comp
          (Homeomorph.subLeft x₀).measurableEmbedding (fun t ↦ expChar ξ t * χ (x₀ - t))]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      change expChar ξ (x₀ - y) * χ (x₀ - (x₀ - y)) = expChar ξ x₀ * (expChar (-ξ) y * χ y)
      rw [sub_sub_cancel, sub_eq_add_neg, expChar_add_right, expChar_neg_right,
        ← expChar_neg_left, mul_assoc]
    rw [hsub, norm_mul, norm_expChar, one_mul]
  have hm := congrArg (momentumRepBochnerMeasure U) hconv_eq
  rw [repBochnerMeasure_unitaryConv (isEuclideanUnitaryRep_unitaryRepOfMomentumExtension hH)
      hφ₀_cont hφ₀_comp,
    repBochnerMeasure_unitaryConv (isEuclideanUnitaryRep_unitaryRepOfMomentumExtension hH)
      hψ₀_cont hψ₀_comp] at hm
  have hfn1 : (fun ξ ↦ ENNReal.ofReal (‖𝓕 φ₀ ξ‖ ^ 2)) =
      fun ξ ↦ ENNReal.ofReal (‖𝓕 φ (-ξ)‖ ^ 2) := funext fun ξ ↦ by
    dsimp only [φ₀]; rw [hfour0 φ ξ]
  have hfn2 : (fun ξ ↦ ENNReal.ofReal (‖𝓕 ψ₀ ξ‖ ^ 2)) =
      fun ξ ↦ ENNReal.ofReal (‖𝓕 ψ (-ξ)‖ ^ 2) := funext fun ξ ↦ by
    dsimp only [ψ₀]; rw [hfour0 ψ ξ]
  rw [hfn1, hfn2] at hm
  exact hm.symm

theorem local_repBochnerMeasure_withDensity_eq {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hopen : IsOpen Ω)
    {H : Fin d → Lp ℂ 2 (volume.restrict Ω) →ₗ.[ℂ] Lp ℂ 2 (volume.restrict Ω)}
    (hH : IsCommutingMomentumExtension Ω H) {x₀ : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : 0 < r)
    (hball3 : closedBall x₀ (3 * r) ⊆ Ω) {φ ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ_cont : Continuous φ) (hφ_supp : tsupport φ ⊆ ball x₀ r)
    (hψ_cont : Continuous ψ) (hψ_supp : tsupport ψ ⊆ ball x₀ r)
    (hφ_mem : MemLp (fun x ↦ (φ x : ℂ)) 2 (volume.restrict Ω))
    (hψ_mem : MemLp (fun x ↦ (ψ x : ℂ)) 2 (volume.restrict Ω)) :
    (momentumRepBochnerMeasure (unitaryRepOfMomentumExtension hH)
      (hφ_mem.toLp fun x ↦ (φ x : ℂ))).withDensity
      (fun ξ ↦ ENNReal.ofReal (‖𝓕 (fun x ↦ (ψ x : ℂ)) ξ‖ ^ 2)) =
    (momentumRepBochnerMeasure (unitaryRepOfMomentumExtension hH)
      (hψ_mem.toLp fun x ↦ (ψ x : ℂ))).withDensity
      (fun ξ ↦ ENNReal.ofReal (‖𝓕 (fun x ↦ (φ x : ℂ)) ξ‖ ^ 2)) := by
  have hφ_comp : HasCompactSupport φ :=
    (isCompact_closedBall x₀ r).of_isClosed_subset (isClosed_tsupport φ)
      (hφ_supp.trans ball_subset_closedBall)
  have hψ_comp : HasCompactSupport ψ :=
    (isCompact_closedBall x₀ r).of_isClosed_subset (isClosed_tsupport ψ)
      (hψ_supp.trans ball_subset_closedBall)
  have h := local_repBochnerMeasure_withDensity_eq_complex hopen hH hr hball3
    (φ := fun x ↦ (φ x : ℂ)) (ψ := fun x ↦ (ψ x : ℂ))
    (Complex.continuous_ofReal.comp hφ_cont)
    ((tsupport_comp_subset Complex.ofReal_zero φ).trans hφ_supp)
    (Complex.continuous_ofReal.comp hψ_cont)
    ((tsupport_comp_subset Complex.ofReal_zero ψ).trans hψ_supp)
    hφ_mem hψ_mem
  have hneg1 : (fun ξ ↦ ENNReal.ofReal (‖𝓕 (fun x ↦ (φ x : ℂ)) (-ξ)‖ ^ 2)) =
      fun ξ ↦ ENNReal.ofReal (‖𝓕 (fun x ↦ (φ x : ℂ)) ξ‖ ^ 2) :=
    funext fun ξ ↦ by rw [norm_fourier_ofReal_neg hφ_cont hφ_comp]
  have hneg2 : (fun ξ ↦ ENNReal.ofReal (‖𝓕 (fun x ↦ (ψ x : ℂ)) (-ξ)‖ ^ 2)) =
      fun ξ ↦ ENNReal.ofReal (‖𝓕 (fun x ↦ (ψ x : ℂ)) ξ‖ ^ 2) :=
    funext fun ξ ↦ by rw [norm_fourier_ofReal_neg hψ_cont hψ_comp]
  rwa [hneg1, hneg2] at h

private lemma memLp_toLp_norm_sq_eq_integral {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f : α → ℂ} (hf : MemLp f 2 ν) : ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂ν := by
  rw [l2_norm_sq_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx]

private lemma fourier_const_mul_fn (c : ℂ) (f : EuclideanSpace ℝ (Fin d) → ℂ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    𝓕 (fun x ↦ c * f x) ξ = c * 𝓕 f ξ := by
  rw [fourier_eq_integral_expChar, fourier_eq_integral_expChar, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only; ring

private lemma fourier_add_fn {f g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : Integrable f volume) (hg : Integrable g volume) (ξ : EuclideanSpace ℝ (Fin d)) :
    𝓕 (fun x ↦ f x + g x) ξ = 𝓕 f ξ + 𝓕 g ξ := by
  rw [fourier_eq_integral_expChar, fourier_eq_integral_expChar, fourier_eq_integral_expChar]
  have hint1 : Integrable (fun x ↦ expChar ξ x * f x) volume :=
    hf.bdd_mul (continuous_expChar ξ).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ (norm_expChar (ξ := ξ) (x := x)).le)
  have hint2 : Integrable (fun x ↦ expChar ξ x * g x) volume :=
    hg.bdd_mul (continuous_expChar ξ).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ (norm_expChar (ξ := ξ) (x := x)).le)
  rw [← integral_add hint1 hint2]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only; ring

theorem exists_bump_ball_strict_pos_fourier (x₀ : EuclideanSpace ℝ (Fin d)) {r : ℝ}
    (hr : 0 < r) :
    ∃ (φ₀ : EuclideanSpace ℝ (Fin d) → ℝ),
      Continuous φ₀ ∧ (∀ x, 0 ≤ φ₀ x) ∧ tsupport φ₀ ⊆ ball x₀ r ∧
      HasCompactSupport φ₀ ∧ ∃ δ > 0, ∃ c₀ > 0,
        ∀ ξ ∈ ball (0 : EuclideanSpace ℝ (Fin d)) δ,
          c₀ ≤ ‖𝓕 (fun x ↦ (φ₀ x : ℂ)) ξ‖ := by
  let B : ContDiffBump x₀ := ⟨r / 4, r / 2, by linarith, by linarith⟩
  have hB_cont : Continuous (B : EuclideanSpace ℝ (Fin d) → ℝ) := B.continuous
  have hB_comp : HasCompactSupport (B : EuclideanSpace ℝ (Fin d) → ℝ) := B.hasCompactSupport
  have hB_supp : tsupport (B : EuclideanSpace ℝ (Fin d) → ℝ) ⊆ ball x₀ r := by
    rw [B.tsupport_eq]
    change closedBall x₀ (r / 2) ⊆ ball x₀ r
    exact closedBall_subset_ball (by linarith)
  have hB_int : Integrable (B : EuclideanSpace ℝ (Fin d) → ℝ) volume :=
    hB_cont.integrable_of_hasCompactSupport hB_comp
  have hB_pos : 0 < ∫ x, B x ∂volume :=
    integral_pos_of_integrable_nonneg_ne_zero (x := x₀) hB_cont hB_int
      (fun x ↦ B.nonneg' x)
      (by rw [B.one_of_mem_closedBall (mem_closedBall_self B.rIn_pos.le)]; exact one_ne_zero)
  let BC : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦ (B x : ℂ)
  have hBC_cont : Continuous BC := Complex.ofRealCLM.continuous.comp hB_cont
  have hBC_comp : HasCompactSupport BC := hB_comp.comp_left Complex.ofReal_zero
  have hBC_int : Integrable BC volume := hBC_cont.integrable_of_hasCompactSupport hBC_comp
  have hF_cont : Continuous (𝓕 BC) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hBC_int
  have hF0 : 0 < ‖𝓕 BC 0‖ := by
    rw [fourier_eq_integral_expChar]
    simp_rw [expChar_zero_left, one_mul]
    have heq : ∫ x, BC x ∂volume = ((∫ x, B x ∂volume : ℝ) : ℂ) := integral_ofReal
    rw [heq, Complex.norm_real, Real.norm_of_nonneg hB_pos.le]
    exact hB_pos
  have hcont_norm : ContinuousAt (fun ξ ↦ ‖𝓕 BC ξ‖) 0 := hF_cont.norm.continuousAt
  obtain ⟨δ, hδ, hδ_lt⟩ := Metric.continuousAt_iff.mp hcont_norm (‖𝓕 BC 0‖ / 2) (half_pos hF0)
  refine ⟨B, hB_cont, fun x ↦ B.nonneg' x, hB_supp, hB_comp, δ, hδ, ‖𝓕 BC 0‖ / 2, half_pos hF0,
    fun ξ hξ ↦ ?_⟩
  have hdist : dist ‖𝓕 BC ξ‖ ‖𝓕 BC 0‖ < ‖𝓕 BC 0‖ / 2 :=
    hδ_lt (by simpa [dist_zero_right] using mem_ball_zero_iff.mp hξ)
  rw [Real.dist_eq] at hdist
  linarith [(abs_lt.mp hdist).1]

private def modCos (φ : EuclideanSpace ℝ (Fin d) → ℝ) (ξ : EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  φ x * Real.cos (2 * Real.pi * ⟪ξ, x⟫_ℝ)

private def modSin (φ : EuclideanSpace ℝ (Fin d) → ℝ) (ξ : EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  φ x * Real.sin (2 * Real.pi * ⟪ξ, x⟫_ℝ)

private lemma continuous_modCos {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : Continuous φ)
    (ξ : EuclideanSpace ℝ (Fin d)) : Continuous (modCos φ ξ) :=
  hφ.mul (Real.continuous_cos.comp (continuous_const.mul (continuous_const.inner continuous_id)))

private lemma continuous_modSin {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : Continuous φ)
    (ξ : EuclideanSpace ℝ (Fin d)) : Continuous (modSin φ ξ) :=
  hφ.mul (Real.continuous_sin.comp (continuous_const.mul (continuous_const.inner continuous_id)))

private lemma tsupport_modCos_subset {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (ξ : EuclideanSpace ℝ (Fin d)) : tsupport (modCos φ ξ) ⊆ tsupport φ :=
  tsupport_mul_subset_left

private lemma tsupport_modSin_subset {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (ξ : EuclideanSpace ℝ (Fin d)) : tsupport (modSin φ ξ) ⊆ tsupport φ :=
  tsupport_mul_subset_left

private lemma norm_modCos_le {φ : EuclideanSpace ℝ (Fin d) → ℝ} (ξ x : EuclideanSpace ℝ (Fin d)) :
    ‖modCos φ ξ x‖ ≤ ‖φ x‖ := by
  dsimp only [modCos]
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

private lemma norm_modSin_le {φ : EuclideanSpace ℝ (Fin d) → ℝ} (ξ x : EuclideanSpace ℝ (Fin d)) :
    ‖modSin φ ξ x‖ ≤ ‖φ x‖ := by
  dsimp only [modSin]
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)

private lemma norm_fourier_modCos_sq_add_modSin_sq (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hφ_cont : Continuous φ) (hφ_comp : HasCompactSupport φ)
    (ξ₀ η : EuclideanSpace ℝ (Fin d)) :
    ‖𝓕 (fun x ↦ (modCos φ ξ₀ x : ℂ)) η‖ ^ 2 +
        ‖𝓕 (fun x ↦ (modSin φ ξ₀ x : ℂ)) η‖ ^ 2 =
      (1 / 2 : ℝ) * (‖𝓕 (fun x ↦ (φ x : ℂ)) (η - ξ₀)‖ ^ 2 +
        ‖𝓕 (fun x ↦ (φ x : ℂ)) (η + ξ₀)‖ ^ 2) := by
  let φC : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦ (φ x : ℂ)
  let cC : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦ (modCos φ ξ₀ x : ℂ)
  let sC : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦ (modSin φ ξ₀ x : ℂ)
  have hcC_int : Integrable cC volume :=
    (Complex.ofRealCLM.continuous.comp
      (continuous_modCos hφ_cont ξ₀)).integrable_of_hasCompactSupport
      (hφ_comp.mul_right.comp_left Complex.ofReal_zero)
  have hsC_int : Integrable sC volume :=
    (Complex.ofRealCLM.continuous.comp
      (continuous_modSin hφ_cont ξ₀)).integrable_of_hasCompactSupport
      (hφ_comp.mul_right.comp_left Complex.ofReal_zero)
  have hplus_fn : (fun x ↦ cC x + Complex.I * sC x) =
      fun x ↦ posExpChar ξ₀ x * φC x := funext fun x ↦ by
    dsimp only [cC, sC, modCos, modSin, φC]
    rw [posExpChar_eq_exp,
      show (2 * Real.pi * Complex.I) * (⟪ξ₀, x⟫_ℝ : ℂ) =
        ((2 * Real.pi * ⟪ξ₀, x⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, Complex.ofReal_mul, Complex.ofReal_mul,
      Complex.ofReal_cos, Complex.ofReal_sin]
    push_cast; ring
  have hminus_fn : (fun x ↦ cC x - Complex.I * sC x) =
      fun x ↦ expChar ξ₀ x * φC x := funext fun x ↦ by
    dsimp only [cC, sC, modCos, modSin, φC]
    rw [expChar_def,
      show -(2 * Real.pi * Complex.I) * (⟪ξ₀, x⟫_ℝ : ℂ) =
        ((-(2 * Real.pi * ⟪ξ₀, x⟫_ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
      Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_cos, Complex.ofReal_sin]
    push_cast; ring
  have hF_plus : 𝓕 cC η + Complex.I * 𝓕 sC η = 𝓕 φC (η - ξ₀) := by
    have h1 : 𝓕 (fun x ↦ cC x + Complex.I * sC x) η = 𝓕 cC η + Complex.I * 𝓕 sC η := by
      rw [fourier_add_fn hcC_int (hsC_int.const_mul Complex.I),
        fourier_const_mul_fn Complex.I sC]
    rw [← h1, hplus_fn, fourier_eq_integral_expChar, fourier_eq_integral_expChar]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [expChar_def, posExpChar_eq_exp, expChar_def, ← mul_assoc, ← Complex.exp_add]
    congr 2; simp only [inner_sub_left]; push_cast; ring
  have hF_minus : 𝓕 cC η - Complex.I * 𝓕 sC η = 𝓕 φC (η + ξ₀) := by
    have h1 : 𝓕 (fun x ↦ cC x - Complex.I * sC x) η = 𝓕 cC η - Complex.I * 𝓕 sC η := by
      have hfn : (fun x ↦ cC x - Complex.I * sC x) = fun x ↦ cC x + (-Complex.I) * sC x :=
        funext fun x ↦ by ring
      rw [hfn, fourier_add_fn hcC_int (hsC_int.const_mul (-Complex.I)),
        fourier_const_mul_fn (-Complex.I) sC]
      ring
    rw [← h1, hminus_fn, fourier_eq_integral_expChar, fourier_eq_integral_expChar]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [expChar_def, expChar_def, expChar_def, ← mul_assoc, ← Complex.exp_add]
    congr 2; simp only [inner_add_left]; push_cast; ring
  have hpar := parallelogram_law_with_norm ℂ (𝓕 cC η) (Complex.I * 𝓕 sC η)
  rw [hF_plus, hF_minus, norm_mul, Complex.norm_I, one_mul] at hpar
  linarith

/-- **Local Bochner spectral measure construction (complex test functions)**: given an open set
$\Omega \subseteq \mathbb{R}^d$, a commuting momentum extension `H`, and a ball $B(x_0, r)$ with
$\overline{B}(x_0, 3r) \subseteq \Omega$, there exists a locally finite Borel measure $\nu_0$ on
$\mathbb{R}^d$ such that for every continuous $\varphi : \mathbb{R}^d \to \mathbb{C}$ supported
in $B(x_0, r)$, `momentumRepBochnerMeasure (unitaryRepOfMomentumExtension hH) φ =
ν₀.withDensity (fun ξ ↦ ENNReal.ofReal (‖𝓕 φ (-ξ)‖ ^ 2))`. -/
theorem local_repBochnerMeasure_construct_complex {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hopen : IsOpen Ω)
    {H : Fin d → Lp ℂ 2 (volume.restrict Ω) →ₗ.[ℂ] Lp ℂ 2 (volume.restrict Ω)}
    (hH : IsCommutingMomentumExtension Ω H) {x₀ : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : 0 < r)
    (hball3 : closedBall x₀ (3 * r) ⊆ Ω) :
    ∃ ν₀ : Measure (EuclideanSpace ℝ (Fin d)),
      IsLocallyFiniteMeasure ν₀ ∧
      ∀ φ : EuclideanSpace ℝ (Fin d) → ℂ, Continuous φ → tsupport φ ⊆ ball x₀ r →
        ∀ hφ_mem : MemLp φ 2 (volume.restrict Ω),
        momentumRepBochnerMeasure (unitaryRepOfMomentumExtension hH) (hφ_mem.toLp φ) =
          ν₀.withDensity (fun ξ ↦ ENNReal.ofReal (‖𝓕 φ (-ξ)‖ ^ 2)) := by
  let U := unitaryRepOfMomentumExtension hH
  let hU := isEuclideanUnitaryRep_unitaryRepOfMomentumExtension hH
  obtain ⟨φ₀, hφ₀_cont, _, hφ₀_supp, hφ₀_comp, δ, hδ, c₀, hc₀, hφ₀_low⟩ :=
    exists_bump_ball_strict_pos_fourier x₀ hr
  let φ₀C : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦ (φ₀ x : ℂ)
  have hφ₀C_cont : Continuous φ₀C := Complex.ofRealCLM.continuous.comp hφ₀_cont
  have hφ₀C_comp : HasCompactSupport φ₀C := hφ₀_comp.comp_left Complex.ofReal_zero
  have hφ₀_mem : MemLp φ₀C 2 (volume.restrict Ω) :=
    (hφ₀C_cont.memLp_of_hasCompactSupport hφ₀C_comp).mono_measure Measure.restrict_le_self
  obtain ⟨C₀, _, hC₀_bd⟩ := exists_fourier_norm_bound hφ₀C_cont hφ₀C_comp
  let ξSeq : ℕ → EuclideanSpace ℝ (Fin d) := TopologicalSpace.denseSeq (EuclideanSpace ℝ (Fin d))
  have hξ_dense : DenseRange ξSeq := TopologicalSpace.denseRange_denseSeq (EuclideanSpace ℝ (Fin d))
  let scale : ℕ → ℝ := fun n ↦ (2 : ℝ)⁻¹ ^ n
  let ψ₁ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n x ↦ scale n * modCos φ₀ (ξSeq n) x
  let ψ₂ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n x ↦ scale n * modSin φ₀ (ξSeq n) x
  have hψ₁_cont (n : ℕ) : Continuous (ψ₁ n) :=
    continuous_const.mul (continuous_modCos hφ₀_cont (ξSeq n))
  have hψ₂_cont (n : ℕ) : Continuous (ψ₂ n) :=
    continuous_const.mul (continuous_modSin hφ₀_cont (ξSeq n))
  have hψ₁_supp (n : ℕ) : tsupport (ψ₁ n) ⊆ ball x₀ r :=
    tsupport_mul_subset_right.trans ((tsupport_modCos_subset (ξSeq n)).trans hφ₀_supp)
  have hψ₂_supp (n : ℕ) : tsupport (ψ₂ n) ⊆ ball x₀ r :=
    tsupport_mul_subset_right.trans ((tsupport_modSin_subset (ξSeq n)).trans hφ₀_supp)
  have hψ₁_comp (n : ℕ) : HasCompactSupport (ψ₁ n) :=
    (isCompact_closedBall x₀ r).of_isClosed_subset (isClosed_tsupport _)
      ((hψ₁_supp n).trans ball_subset_closedBall)
  have hψ₂_comp (n : ℕ) : HasCompactSupport (ψ₂ n) :=
    (isCompact_closedBall x₀ r).of_isClosed_subset (isClosed_tsupport _)
      ((hψ₂_supp n).trans ball_subset_closedBall)
  have hψ₁_mem (n : ℕ) : MemLp (fun x ↦ (ψ₁ n x : ℂ)) 2 (volume.restrict Ω) :=
    ((Complex.ofRealCLM.continuous.comp (hψ₁_cont n)).memLp_of_hasCompactSupport
      ((hψ₁_comp n).comp_left Complex.ofReal_zero)).mono_measure Measure.restrict_le_self
  have hψ₂_mem (n : ℕ) : MemLp (fun x ↦ (ψ₂ n x : ℂ)) 2 (volume.restrict Ω) :=
    ((Complex.ofRealCLM.continuous.comp (hψ₂_cont n)).memLp_of_hasCompactSupport
      ((hψ₂_comp n).comp_left Complex.ofReal_zero)).mono_measure Measure.restrict_le_self
  let σ₁ : ℕ → Measure (EuclideanSpace ℝ (Fin d)) := fun n ↦
    momentumRepBochnerMeasure U ((hψ₁_mem n).toLp fun x ↦ (ψ₁ n x : ℂ))
  let σ₂ : ℕ → Measure (EuclideanSpace ℝ (Fin d)) := fun n ↦
    momentumRepBochnerMeasure U ((hψ₂_mem n).toLp fun x ↦ (ψ₂ n x : ℂ))
  let σn : ℕ → Measure (EuclideanSpace ℝ (Fin d)) := fun n ↦ σ₁ n + σ₂ n
  let σ : Measure (EuclideanSpace ℝ (Fin d)) := Measure.sum σn
  let gn : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n η ↦
    ‖𝓕 (fun x ↦ (ψ₁ n x : ℂ)) η‖ ^ 2 + ‖𝓕 (fun x ↦ (ψ₂ n x : ℂ)) η‖ ^ 2
  have hgn_nn (n : ℕ) (η : EuclideanSpace ℝ (Fin d)) : 0 ≤ gn n η := by positivity
  have hgn_eq (n : ℕ) (η : EuclideanSpace ℝ (Fin d)) :
      gn n η = scale n ^ 2 *
        (‖𝓕 (fun x ↦ (modCos φ₀ (ξSeq n) x : ℂ)) η‖ ^ 2 +
          ‖𝓕 (fun x ↦ (modSin φ₀ (ξSeq n) x : ℂ)) η‖ ^ 2) := by
    have hsc1 : (fun x ↦ (ψ₁ n x : ℂ)) = fun x ↦ (scale n : ℂ) * (modCos φ₀ (ξSeq n) x : ℂ) :=
      funext fun x ↦ by simp [ψ₁]
    have hsc2 : (fun x ↦ (ψ₂ n x : ℂ)) = fun x ↦ (scale n : ℂ) * (modSin φ₀ (ξSeq n) x : ℂ) :=
      funext fun x ↦ by simp [ψ₂]
    dsimp only [gn]
    rw [hsc1, hsc2, fourier_const_mul_fn (scale n : ℂ), fourier_const_mul_fn (scale n : ℂ),
      norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by dsimp only [scale]; positivity)]
    ring
  have hscale_sq (n : ℕ) : scale n ^ 2 = (1 / 4 : ℝ) ^ n := by
    dsimp only [scale]
    rw [← pow_mul, mul_comm n 2, pow_mul]
    norm_num
  have hgn_bd (n : ℕ) (η : EuclideanSpace ℝ (Fin d)) :
      ‖gn n η‖ ≤ ((1 / 4 : ℝ) ^ n * C₀ ^ 2) := by
    rw [Real.norm_of_nonneg (hgn_nn n η), hgn_eq n η,
      norm_fourier_modCos_sq_add_modSin_sq φ₀ hφ₀_cont hφ₀_comp (ξSeq n) η, hscale_sq n]
    have hsum_le : (1 / 2 : ℝ) * (‖𝓕 φ₀C (η - ξSeq n)‖ ^ 2 + ‖𝓕 φ₀C (η + ξSeq n)‖ ^ 2) ≤
        C₀ ^ 2 := by
      have h1 : ‖𝓕 φ₀C (η - ξSeq n)‖ ^ 2 ≤ C₀ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hC₀_bd _) 2
      have h2 : ‖𝓕 φ₀C (η + ξSeq n)‖ ^ 2 ≤ C₀ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hC₀_bd _) 2
      linarith
    exact mul_le_mul_of_nonneg_left hsum_le (by positivity)
  have hsum_u : Summable (fun n : ℕ ↦ (1 / 4 : ℝ) ^ n * C₀ ^ 2) :=
    (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_right _
  have hgn_cont (n : ℕ) : Continuous (gn n) := by
    have hF1 : Continuous (𝓕 fun x ↦ (ψ₁ n x : ℂ)) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (innerSL ℝ).continuous₂
        ((Complex.ofRealCLM.continuous.comp (hψ₁_cont n)).integrable_of_hasCompactSupport
          ((hψ₁_comp n).comp_left Complex.ofReal_zero))
    have hF2 : Continuous (𝓕 fun x ↦ (ψ₂ n x : ℂ)) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (innerSL ℝ).continuous₂
        ((Complex.ofRealCLM.continuous.comp (hψ₂_cont n)).integrable_of_hasCompactSupport
          ((hψ₂_comp n).comp_left Complex.ofReal_zero))
    exact (hF1.norm.pow 2).add (hF2.norm.pow 2)
  let w : EuclideanSpace ℝ (Fin d) → ℝ := fun η ↦ ∑' n, gn n η
  have hw_cont : Continuous w := continuous_tsum hgn_cont hsum_u hgn_bd
  have hgn_summable (η : EuclideanSpace ℝ (Fin d)) : Summable (fun n ↦ gn n η) :=
    Summable.of_norm_bounded hsum_u (fun n ↦ hgn_bd n η)
  have hw_pos (η : EuclideanSpace ℝ (Fin d)) : 0 < w η := by
    obtain ⟨n, hn⟩ := hξ_dense.exists_dist_lt η hδ
    have hdiff_ball : η - ξSeq n ∈ ball (0 : EuclideanSpace ℝ (Fin d)) δ := by
      rw [mem_ball_zero_iff, ← dist_eq_norm]
      exact hn
    have hlow : c₀ ≤ ‖𝓕 φ₀C (η - ξSeq n)‖ := hφ₀_low (η - ξSeq n) hdiff_ball
    have hgn_pos : 0 < gn n η := by
      rw [hgn_eq n η, norm_fourier_modCos_sq_add_modSin_sq φ₀ hφ₀_cont hφ₀_comp (ξSeq n) η]
      have hsc_pos : 0 < scale n ^ 2 := by dsimp only [scale]; positivity
      have hc₀_sq : 0 < c₀ ^ 2 := sq_pos_of_pos hc₀
      have h1 : c₀ ^ 2 ≤ ‖𝓕 φ₀C (η - ξSeq n)‖ ^ 2 := pow_le_pow_left₀ hc₀.le hlow 2
      have h2 : 0 ≤ ‖𝓕 φ₀C (η + ξSeq n)‖ ^ 2 := sq_nonneg _
      nlinarith
    exact hgn_pos.trans_le ((hgn_summable η).le_tsum n fun k _ ↦ hgn_nn k η)
  let M₀ : ℝ := ∫ x in Ω, ‖φ₀ x‖ ^ 2 ∂volume
  have hint_φ₀ : Integrable (fun x ↦ ‖φ₀ x‖ ^ 2) (volume.restrict Ω) :=
    (hφ₀_mem.integrable_norm_pow two_ne_zero).congr (ae_of_all _ fun x ↦ by simp [φ₀C])
  have hnorm1 (n : ℕ) :
      ‖(hψ₁_mem n).toLp fun x ↦ (ψ₁ n x : ℂ)‖ ^ 2 ≤ (1 / 4 : ℝ) ^ n * M₀ := by
    rw [memLp_toLp_norm_sq_eq_integral]
    refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (hint_φ₀.const_mul _) (Eventually.of_forall fun x ↦ ?_)).trans_eq (integral_const_mul _ _)
    dsimp only [ψ₁]
    rw [Complex.norm_real, norm_mul, Real.norm_of_nonneg (by dsimp only [scale]; positivity),
      mul_pow, hscale_sq n]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_modCos_le _ _) 2)
      (by positivity)
  have hnorm2 (n : ℕ) :
      ‖(hψ₂_mem n).toLp fun x ↦ (ψ₂ n x : ℂ)‖ ^ 2 ≤ (1 / 4 : ℝ) ^ n * M₀ := by
    rw [memLp_toLp_norm_sq_eq_integral]
    refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (hint_φ₀.const_mul _) (Eventually.of_forall fun x ↦ ?_)).trans_eq (integral_const_mul _ _)
    dsimp only [ψ₂]
    rw [Complex.norm_real, norm_mul, Real.norm_of_nonneg (by dsimp only [scale]; positivity),
      mul_pow, hscale_sq n]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_modSin_le _ _) 2)
      (by positivity)
  have hσ_fin : IsFiniteMeasure σ := by
    refine ⟨?_⟩
    rw [Measure.sum_apply _ MeasurableSet.univ]
    have hbd_mass (n : ℕ) : σn n Set.univ ≤ ENNReal.ofReal ((1 / 4 : ℝ) ^ n * (2 * M₀)) := by
      dsimp only [σn, σ₁, σ₂]
      rw [add_apply, momentumRepBochnerMeasure_univ hU, momentumRepBochnerMeasure_univ hU,
        ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (by linarith [hnorm1 n, hnorm2 n])
    have hsum_mass : Summable (fun n : ℕ ↦ (1 / 4 : ℝ) ^ n * (2 * M₀)) :=
      (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_right _
    exact (tsum_le_tsum hbd_mass).trans_lt hsum_mass.tsum_ofReal_lt_top
  let ν₀ : Measure (EuclideanSpace ℝ (Fin d)) :=
    σ.withDensity (fun η ↦ ENNReal.ofReal (w η)⁻¹)
  have hν₀_loc : IsLocallyFiniteMeasure ν₀ :=
    IsLocallyFiniteMeasure.withDensity_ofReal
      (hw_cont.inv₀ fun η ↦ (hw_pos η).ne')
  refine ⟨ν₀, hν₀_loc, fun φ hφ_cont hφ_supp hφ_mem ↦ ?_⟩
  have hφ_comp : HasCompactSupport φ :=
    (isCompact_closedBall x₀ r).of_isClosed_subset (isClosed_tsupport φ)
      (hφ_supp.trans ball_subset_closedBall)
  have hFφ_cont : Continuous (𝓕 φ) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ (hφ_cont.integrable_of_hasCompactSupport hφ_comp)
  let μφ : Measure (EuclideanSpace ℝ (Fin d)) :=
    momentumRepBochnerMeasure U (hφ_mem.toLp φ)
  have hw_meas : Measurable (fun η ↦ ENNReal.ofReal (w η)) :=
    ENNReal.measurable_ofReal.comp hw_cont.measurable
  have hwinv_meas : Measurable (fun η ↦ ENNReal.ofReal (w η)⁻¹) :=
    ENNReal.measurable_ofReal.comp (hw_cont.inv₀ fun η ↦ (hw_pos η).ne').measurable
  have hfφ_meas : Measurable (fun η ↦ ENNReal.ofReal (‖𝓕 φ (-η)‖ ^ 2)) :=
    ENNReal.measurable_ofReal.comp ((hFφ_cont.comp continuous_neg).norm.pow 2).measurable
  have hprod_w : (fun η ↦ ENNReal.ofReal (w η)) * (fun η ↦ ENNReal.ofReal (w η)⁻¹) = 1 :=
    funext fun η ↦ by
      dsimp only [Pi.mul_apply, Pi.one_apply]
      rw [← ENNReal.ofReal_mul (hw_pos η).le, mul_inv_cancel₀ (hw_pos η).ne',
        ENNReal.ofReal_one]
  have hcomm_f : (fun η ↦ ENNReal.ofReal (‖𝓕 φ (-η)‖ ^ 2)) * (fun η ↦ ENNReal.ofReal (w η)⁻¹) =
      (fun η ↦ ENNReal.ofReal (w η)⁻¹) * (fun η ↦ ENNReal.ofReal (‖𝓕 φ (-η)‖ ^ 2)) :=
    funext fun η ↦ by dsimp only [Pi.mul_apply]; exact mul_comm _ _
  have hgn_meas (n : ℕ) : Measurable (fun η ↦ ENNReal.ofReal (gn n η)) :=
    ENNReal.measurable_ofReal.comp (hgn_cont n).measurable
  have hw_eq_tsum : (fun η ↦ ENNReal.ofReal (w η)) = ∑' n, fun η ↦ ENNReal.ofReal (gn n η) :=
    funext fun η ↦ by
      rw [ENNReal.tsum_apply]
      exact ENNReal.ofReal_tsum_of_nonneg (fun n ↦ hgn_nn n η) (hgn_summable η)
  have hμ_wd : μφ.withDensity (fun η ↦ ENNReal.ofReal (w η)) =
      σ.withDensity (fun η ↦ ENNReal.ofReal (‖𝓕 φ (-η)‖ ^ 2)) := by
    rw [hw_eq_tsum, withDensity_tsum hgn_meas]
    have hsum_eq : (fun n : ℕ ↦ μφ.withDensity fun η ↦ ENNReal.ofReal (gn n η)) =
        fun n : ℕ ↦ (σn n).withDensity fun η ↦ ENNReal.ofReal (‖𝓕 φ (-η)‖ ^ 2) := funext fun n ↦ by
      have h1 : (fun η ↦ ENNReal.ofReal (gn n η)) =
          (fun η ↦ ENNReal.ofReal (‖𝓕 (fun x ↦ (ψ₁ n x : ℂ)) η‖ ^ 2)) +
          (fun η ↦ ENNReal.ofReal (‖𝓕 (fun x ↦ (ψ₂ n x : ℂ)) η‖ ^ 2)) := funext fun η ↦ by
        dsimp only [gn, Pi.add_apply]
        exact ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)
      have hF1_meas : Measurable (fun η ↦ ENNReal.ofReal (‖𝓕 (fun x ↦ (ψ₁ n x : ℂ)) η‖ ^ 2)) :=
        ENNReal.measurable_ofReal.comp ((VectorFourier.fourierIntegral_continuous
          Real.continuous_fourierChar (innerSL ℝ).continuous₂
          ((Complex.ofRealCLM.continuous.comp (hψ₁_cont n)).integrable_of_hasCompactSupport
            ((hψ₁_comp n).comp_left Complex.ofReal_zero))).norm.pow 2).measurable
      rw [h1, withDensity_add_left hF1_meas]
      have hsw1 := local_repBochnerMeasure_withDensity_eq_complex hopen hH hr hball3 hφ_cont hφ_supp
        (ψ := fun x ↦ (ψ₁ n x : ℂ)) (Complex.continuous_ofReal.comp (hψ₁_cont n))
        ((tsupport_comp_subset Complex.ofReal_zero _).trans (hψ₁_supp n)) hφ_mem (hψ₁_mem n)
      have hsw2 := local_repBochnerMeasure_withDensity_eq_complex hopen hH hr hball3 hφ_cont hφ_supp
        (ψ := fun x ↦ (ψ₂ n x : ℂ)) (Complex.continuous_ofReal.comp (hψ₂_cont n))
        ((tsupport_comp_subset Complex.ofReal_zero _).trans (hψ₂_supp n)) hφ_mem (hψ₂_mem n)
      have hneg1 : (fun ξ ↦ ENNReal.ofReal (‖𝓕 (fun x ↦ (ψ₁ n x : ℂ)) (-ξ)‖ ^ 2)) =
          fun ξ ↦ ENNReal.ofReal (‖𝓕 (fun x ↦ (ψ₁ n x : ℂ)) ξ‖ ^ 2) :=
        funext fun ξ ↦ by rw [norm_fourier_ofReal_neg (hψ₁_cont n) (hψ₁_comp n)]
      have hneg2 : (fun ξ ↦ ENNReal.ofReal (‖𝓕 (fun x ↦ (ψ₂ n x : ℂ)) (-ξ)‖ ^ 2)) =
          fun ξ ↦ ENNReal.ofReal (‖𝓕 (fun x ↦ (ψ₂ n x : ℂ)) ξ‖ ^ 2) :=
        funext fun ξ ↦ by rw [norm_fourier_ofReal_neg (hψ₂_cont n) (hψ₂_comp n)]
      rw [hneg1] at hsw1
      rw [hneg2] at hsw2
      change μφ.withDensity _ + μφ.withDensity _ = (σ₁ n + σ₂ n).withDensity _
      rw [hsw1, hsw2, withDensity_add_measure]
    rw [hsum_eq, ← withDensity_sum]
  calc μφ = μφ.withDensity 1 := withDensity_one.symm
    _ = μφ.withDensity ((fun η ↦ ENNReal.ofReal (w η)) * (fun η ↦ ENNReal.ofReal (w η)⁻¹)) := by
        rw [hprod_w]
    _ = (μφ.withDensity (fun η ↦ ENNReal.ofReal (w η))).withDensity
          (fun η ↦ ENNReal.ofReal (w η)⁻¹) :=
        withDensity_mul μφ hw_meas hwinv_meas
    _ = (σ.withDensity (fun η ↦ ENNReal.ofReal (‖𝓕 φ (-η)‖ ^ 2))).withDensity
          (fun η ↦ ENNReal.ofReal (w η)⁻¹) := by rw [hμ_wd]
    _ = σ.withDensity ((fun η ↦ ENNReal.ofReal (‖𝓕 φ (-η)‖ ^ 2)) *
          (fun η ↦ ENNReal.ofReal (w η)⁻¹)) :=
        (withDensity_mul σ hfφ_meas hwinv_meas).symm
    _ = σ.withDensity ((fun η ↦ ENNReal.ofReal (w η)⁻¹) *
          (fun η ↦ ENNReal.ofReal (‖𝓕 φ (-η)‖ ^ 2))) := by rw [hcomm_f]
    _ = ν₀.withDensity (fun η ↦ ENNReal.ofReal (‖𝓕 φ (-η)‖ ^ 2)) :=
        withDensity_mul σ hwinv_meas hfφ_meas

/-- **Local Bochner spectral measure construction**: given an open set
$\Omega \subseteq \mathbb{R}^d$, a commuting momentum extension `H`, and a ball $B(x_0, r)$ with
$\overline{B}(x_0, 3r) \subseteq \Omega$, there exists a locally finite Borel measure $\nu_0$ on
$\mathbb{R}^d$ such that for every continuous real-valued $\varphi$ supported in $B(x_0, r)$,
`momentumRepBochnerMeasure (unitaryRepOfMomentumExtension hH) φ = ν₀.withDensity (‖𝓕 φ‖²)`. -/
theorem local_repBochnerMeasure_construct {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hopen : IsOpen Ω)
    {H : Fin d → Lp ℂ 2 (volume.restrict Ω) →ₗ.[ℂ] Lp ℂ 2 (volume.restrict Ω)}
    (hH : IsCommutingMomentumExtension Ω H) {x₀ : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : 0 < r)
    (hball3 : closedBall x₀ (3 * r) ⊆ Ω) :
    ∃ ν₀ : Measure (EuclideanSpace ℝ (Fin d)),
      IsLocallyFiniteMeasure ν₀ ∧
      ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, Continuous φ → tsupport φ ⊆ ball x₀ r →
        ∀ hφ_mem : MemLp (fun x ↦ (φ x : ℂ)) 2 (volume.restrict Ω),
        momentumRepBochnerMeasure (unitaryRepOfMomentumExtension hH)
          (hφ_mem.toLp fun x ↦ (φ x : ℂ)) =
          ν₀.withDensity (fun ξ ↦ ENNReal.ofReal (‖𝓕 (fun x ↦ (φ x : ℂ)) ξ‖ ^ 2)) := by
  obtain ⟨ν₀, hloc, hmain⟩ := local_repBochnerMeasure_construct_complex hopen hH hr hball3
  refine ⟨ν₀, hloc, fun φ hφ_cont hφ_supp hφ_mem ↦ ?_⟩
  have hφ_comp : HasCompactSupport φ :=
    (isCompact_closedBall x₀ r).of_isClosed_subset (isClosed_tsupport φ)
      (hφ_supp.trans ball_subset_closedBall)
  have h := hmain (fun x ↦ (φ x : ℂ)) (Complex.continuous_ofReal.comp hφ_cont)
    ((tsupport_comp_subset Complex.ofReal_zero φ).trans hφ_supp) hφ_mem
  have hneg : (fun ξ ↦ ENNReal.ofReal (‖𝓕 (fun x ↦ (φ x : ℂ)) (-ξ)‖ ^ 2)) =
      fun ξ ↦ ENNReal.ofReal (‖𝓕 (fun x ↦ (φ x : ℂ)) ξ‖ ^ 2) :=
    funext fun ξ ↦ by rw [norm_fourier_ofReal_neg hφ_cont hφ_comp]
  rwa [hneg] at h

end MomentumBochner

end MeasureTheory
