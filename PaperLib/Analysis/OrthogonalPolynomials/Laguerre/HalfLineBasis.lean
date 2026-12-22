/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.OrthogonalPolynomials.LaguerreBounds.Defs
public import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.HilbertBasis
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Map
import TauCeti.Analysis.InnerProductSpace.Parseval
import TauCeti.MeasureTheory.Function.Lp.CastMeasure
import TauCeti.MeasureTheory.Function.WeightL2Isometry
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# Orthonormal Laguerre Functions as a Hilbert Basis of `L²((0, ∞))`

Packages the normalized generalized Laguerre functions
`Real.laguerreFun α k t = √(k! / Γ(k + α + 1)) * L_k^{(α)}(t) * t^(α/2) * exp(-t/2)`
(for `-1 < α`) as a complete orthonormal `HilbertBasis` of `Lp 𝕜 2 (volume.restrict (Set.Ioi 0))`
over any `[RCLike 𝕜]` scalar field (`ℝ` and `ℂ`), via the unitary weight-stripping isometry
between `Lp 𝕜 2 (laguerreMeasure α)` and `Lp 𝕜 2 (volume.restrict (Set.Ioi 0))`.

## Main declarations

* `Real.laguerreToHalfLineL2Equiv`: unitary equivalence
  `Lp 𝕜 2 (MeasureTheory.laguerreMeasure α) ≃ₗᵢ[𝕜] Lp 𝕜 2 (volume.restrict (Set.Ioi 0))`.
* `Real.coeFn_laguerreToHalfLineL2Equiv`, `Real.coeFn_laguerreToHalfLineL2Equiv_symm`.
* `Real.memLp_laguerreFun_Ioi`, `Real.laguerreFunLp`, `Real.coeFn_laguerreFunLp`.
* `Real.integral_Ioi_laguerreFun_mul`, `Real.inner_laguerreFunLp`,
  `Real.orthonormal_laguerreFunLp`.
* `Real.laguerreFunHilbertBasis`, `Real.laguerreFunHilbertBasis_apply`,
  `Real.coeFn_laguerreFunHilbertBasis`.
* `Real.laguerreFunHilbertBasis_repr_apply`, `Real.hasSum_laguerreFunLp_expansion`,
  `Real.tsum_inner_mul_inner_laguerreFunLp`, `Real.tsum_norm_sq_inner_laguerreFunLp`.

## References

* Kevin Hernández, *Completeness of the Klein-Gordon oscillator eigenfunctions via Hermite and
  Laguerre polynomials*, arXiv:2605.21791 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Polynomial ProbabilityTheory Set
open scoped ENNReal InnerProductSpace Real

namespace Real

private lemma ae_pos_laguerreWeight_Ioi {α : ℝ} :
    ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), 0 < MeasureTheory.laguerreWeight α t :=
  (ae_restrict_mem measurableSet_Ioi).mono fun _ ht ↦
    MeasureTheory.laguerreWeight_pos α (mem_Ioi.mp ht)

private lemma ae_pos_gammaPDFReal_one_Ioi {α : ℝ} (hα : -1 < α) :
    ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), 0 < gammaPDFReal (α + 1) 1 t :=
  (ae_restrict_mem measurableSet_Ioi).mono fun _ ht ↦
    gammaPDFReal_pos (by linarith) one_pos ht

private lemma gammaMeasure_one_eq_withDensity (α : ℝ) :
    gammaMeasure (α + 1) 1 =
      (volume.restrict (Ioi (0 : ℝ))).withDensity
        fun t ↦ ENNReal.ofReal (gammaPDFReal (α + 1) 1 t) :=
  TauCeti.Probability.gammaMeasure_eq_withDensity_restrict_Ioi (α + 1) 1

private lemma restrict_Ioi_ac_gammaMeasure_one {α : ℝ} (hα : -1 < α) :
    volume.restrict (Ioi (0 : ℝ)) ≪ gammaMeasure (α + 1) 1 := by
  rw [gammaMeasure_one_eq_withDensity α]
  exact absolutelyContinuous_withDensity_ofReal
    (measurable_gammaPDFReal (α + 1) 1).aemeasurable (ae_pos_gammaPDFReal_one_Ioi hα)

/-- **Unitary weight-stripping equivalence** between the weighted Laguerre space
`Lp 𝕜 2 (laguerreMeasure α)` and the unweighted half-line space
`Lp 𝕜 2 (volume.restrict (Ioi 0))`, given by multiplication by `√(laguerreWeight α)`. -/
def laguerreToHalfLineL2Equiv (𝕜 : Type*) [RCLike 𝕜] (α : ℝ) :
    Lp 𝕜 2 (MeasureTheory.laguerreMeasure α) ≃ₗᵢ[𝕜]
      Lp 𝕜 2 (volume.restrict (Ioi (0 : ℝ))) :=
  (TauCeti.castLpₗᵢ (𝕜 := 𝕜) (MeasureTheory.laguerreMeasure_def α)).trans
    (TauCeti.weightL2Isometry 𝕜 (volume.restrict (Ioi (0 : ℝ)))
      (MeasureTheory.laguerreWeight α) ae_pos_laguerreWeight_Ioi
      (MeasureTheory.measurable_laguerreWeight α).aemeasurable)

/-- Almost-everywhere evaluation of `laguerreToHalfLineL2Equiv` on `(0, ∞)`. -/
theorem coeFn_laguerreToHalfLineL2Equiv (𝕜 : Type*) [RCLike 𝕜] (α : ℝ)
    (f : Lp 𝕜 2 (MeasureTheory.laguerreMeasure α)) :
    ⇑(laguerreToHalfLineL2Equiv 𝕜 α f) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun t ↦ Real.sqrt (MeasureTheory.laguerreWeight α t) • (f : ℝ → 𝕜) t := by
  rw [laguerreToHalfLineL2Equiv, LinearIsometryEquiv.trans_apply]
  filter_upwards [TauCeti.coeFn_weightL2Isometry 𝕜 (volume.restrict (Ioi (0 : ℝ)))
    (MeasureTheory.laguerreWeight α) ae_pos_laguerreWeight_Ioi
    (MeasureTheory.measurable_laguerreWeight α).aemeasurable
    (TauCeti.castLpₗᵢ (𝕜 := 𝕜) (MeasureTheory.laguerreMeasure_def α) f)] with t ht
  rw [ht, TauCeti.coeFn_castLpₗᵢ]

/-- Almost-everywhere evaluation of `(laguerreToHalfLineL2Equiv 𝕜 α).symm` under
`laguerreMeasure α`. -/
theorem coeFn_laguerreToHalfLineL2Equiv_symm (𝕜 : Type*) [RCLike 𝕜] (α : ℝ)
    (g : Lp 𝕜 2 (volume.restrict (Ioi (0 : ℝ)))) :
    ⇑((laguerreToHalfLineL2Equiv 𝕜 α).symm g) =ᵐ[MeasureTheory.laguerreMeasure α]
      fun t ↦ (Real.sqrt (MeasureTheory.laguerreWeight α t))⁻¹ • (g : ℝ → 𝕜) t := by
  rw [laguerreToHalfLineL2Equiv, LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.trans_apply]
  have hac : MeasureTheory.laguerreMeasure α ≪ volume.restrict (Ioi (0 : ℝ)) := by
    rw [MeasureTheory.laguerreMeasure_def]
    exact withDensity_absolutelyContinuous _ _
  filter_upwards [(TauCeti.coeFn_weightL2Isometry_symm 𝕜 (volume.restrict (Ioi (0 : ℝ)))
    (MeasureTheory.laguerreWeight α) ae_pos_laguerreWeight_Ioi
    (MeasureTheory.measurable_laguerreWeight α).aemeasurable g).filter_mono hac.ae_le] with t ht
  rw [TauCeti.castLpₗᵢ_symm, TauCeti.coeFn_castLpₗᵢ, ht]

private def gammaOneToHalfLineL2Equiv (𝕜 : Type*) [RCLike 𝕜] {α : ℝ} (hα : -1 < α) :
    Lp 𝕜 2 (gammaMeasure (α + 1) 1) ≃ₗᵢ[𝕜] Lp 𝕜 2 (volume.restrict (Ioi (0 : ℝ))) :=
  (TauCeti.castLpₗᵢ (𝕜 := 𝕜) (gammaMeasure_one_eq_withDensity α)).trans
    (TauCeti.weightL2Isometry 𝕜 (volume.restrict (Ioi (0 : ℝ)))
      (gammaPDFReal (α + 1) 1) (ae_pos_gammaPDFReal_one_Ioi hα)
      (measurable_gammaPDFReal (α + 1) 1).aemeasurable)

private lemma coeFn_gammaOneToHalfLineL2Equiv (𝕜 : Type*) [RCLike 𝕜] {α : ℝ} (hα : -1 < α)
    (f : Lp 𝕜 2 (gammaMeasure (α + 1) 1)) :
    ⇑(gammaOneToHalfLineL2Equiv 𝕜 hα f) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun t ↦ Real.sqrt (gammaPDFReal (α + 1) 1 t) • (f : ℝ → 𝕜) t := by
  rw [gammaOneToHalfLineL2Equiv, LinearIsometryEquiv.trans_apply]
  filter_upwards [TauCeti.coeFn_weightL2Isometry 𝕜 (volume.restrict (Ioi (0 : ℝ)))
    (gammaPDFReal (α + 1) 1) (ae_pos_gammaPDFReal_one_Ioi hα)
    (measurable_gammaPDFReal (α + 1) 1).aemeasurable
    (TauCeti.castLpₗᵢ (𝕜 := 𝕜) (gammaMeasure_one_eq_withDensity α) f)] with t ht
  rw [ht, TauCeti.coeFn_castLpₗᵢ]

private lemma sqrt_gammaPDFReal_mul_orthonormalLaguerrePoly {α : ℝ} (hα : -1 < α) (k : ℕ)
    {t : ℝ} (ht : 0 < t) :
    Real.sqrt (gammaPDFReal (α + 1) 1 t) * (orthonormalLaguerrePoly (α + 1) 1 k).eval t =
      (-1 : ℝ) ^ k * laguerreFun α k t := by
  have hΓ : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  rw [TauCeti.Probability.gammaPDFReal_of_nonneg ht.le, Real.one_rpow, one_mul,
    add_sub_cancel_right, show (1 : ℝ) / Real.Gamma (α + 1) * t ^ α * Real.exp (-t) =
      (Real.Gamma (α + 1))⁻¹ * MeasureTheory.laguerreWeight α t by
      rw [MeasureTheory.laguerreWeight_def]; ring,
    Real.sqrt_mul (inv_nonneg.mpr hΓ.le), Real.sqrt_inv,
    laguerreFun_eq_eval_mul_sqrt_laguerreWeight α k ht,
    unitLaguerrePoly_eq_smul_orthonormalLaguerrePoly hα k, eval_mul, eval_C]
  have hsq : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  calc
    ((Real.Gamma (α + 1)).sqrt)⁻¹ * (MeasureTheory.laguerreWeight α t).sqrt *
        (orthonormalLaguerrePoly (α + 1) 1 k).eval t
      = (((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) / (Real.Gamma (α + 1)).sqrt) *
          (orthonormalLaguerrePoly (α + 1) 1 k).eval t *
          (MeasureTheory.laguerreWeight α t).sqrt := by
            rw [hsq]; ring
    _ = _ := by ring

private lemma gammaOneToHalfLine_laguerre_ae_eq (𝕜 : Type*) [RCLike 𝕜] {α : ℝ} (hα : -1 < α)
    (k : ℕ) :
    ⇑(gammaOneToHalfLineL2Equiv 𝕜 hα
        (laguerreHilbertBasis 𝕜 (by linarith : 0 < α + 1) one_pos k))
      =ᵐ[volume.restrict (Ioi (0 : ℝ))]
        fun t ↦ (-1 : 𝕜) ^ k * algebraMap ℝ 𝕜 (laguerreFun α k t) := by
  have hlag := (coeFn_laguerreHilbertBasis 𝕜 (by linarith : 0 < α + 1) one_pos k).filter_mono
    (restrict_Ioi_ac_gammaMeasure_one hα).ae_le
  filter_upwards [coeFn_gammaOneToHalfLineL2Equiv 𝕜 hα _,
    ae_restrict_mem measurableSet_Ioi, hlag] with t ht hpt hgam
  rw [ht, hgam, Algebra.smul_def, ← map_mul,
    sqrt_gammaPDFReal_mul_orthonormalLaguerrePoly hα k (mem_Ioi.mp hpt)]
  simp only [map_mul, map_pow, map_neg, map_one]

/-- Every generalized Laguerre function `t ↦ algebraMap ℝ 𝕜 (laguerreFun α k t)` is
square-integrable on `(0, ∞)` whenever `-1 < α`. -/
theorem memLp_laguerreFun_Ioi (𝕜 : Type*) [RCLike 𝕜] {α : ℝ} (hα : -1 < α) (k : ℕ) :
    MemLp (fun t ↦ algebraMap ℝ 𝕜 (laguerreFun α k t)) 2 (volume.restrict (Ioi (0 : ℝ))) := by
  have h := (Lp.memLp (gammaOneToHalfLineL2Equiv 𝕜 hα
    (laguerreHilbertBasis 𝕜 (by linarith : 0 < α + 1) one_pos k))).const_smul ((-1 : 𝕜) ^ k)
  refine h.ae_eq ?_
  filter_upwards [gammaOneToHalfLine_laguerre_ae_eq 𝕜 hα k] with t ht
  simp only [Pi.smul_apply, smul_eq_mul, ht, ← mul_assoc, ← pow_add, ← two_mul, pow_mul,
    neg_one_sq, one_pow, one_mul]

/-- The `k`-th orthonormal Laguerre function of order `α > -1` as an element of
`Lp 𝕜 2 (volume.restrict (Ioi 0))`. -/
def laguerreFunLp (𝕜 : Type*) [RCLike 𝕜] {α : ℝ} (hα : -1 < α) (k : ℕ) :
    Lp 𝕜 2 (volume.restrict (Ioi (0 : ℝ))) :=
  (memLp_laguerreFun_Ioi 𝕜 hα k).toLp _

/-- Almost-everywhere evaluation of `Real.laguerreFunLp` on `(0, ∞)`. -/
theorem coeFn_laguerreFunLp (𝕜 : Type*) [RCLike 𝕜] {α : ℝ} (hα : -1 < α) (k : ℕ) :
    ⇑(laguerreFunLp 𝕜 hα k) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun t ↦ algebraMap ℝ 𝕜 (laguerreFun α k t) :=
  (memLp_laguerreFun_Ioi 𝕜 hα k).coeFn_toLp

private lemma laguerreFunLp_eq_sign_smul (𝕜 : Type*) [RCLike 𝕜] {α : ℝ} (hα : -1 < α) (k : ℕ) :
    laguerreFunLp 𝕜 hα k = (-1 : 𝕜) ^ k • gammaOneToHalfLineL2Equiv 𝕜 hα
      (laguerreHilbertBasis 𝕜 (by linarith : 0 < α + 1) one_pos k) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_laguerreFunLp 𝕜 hα k,
    Lp.coeFn_smul ((-1 : 𝕜) ^ k) (gammaOneToHalfLineL2Equiv 𝕜 hα
      (laguerreHilbertBasis 𝕜 (by linarith : 0 < α + 1) one_pos k)),
    gammaOneToHalfLine_laguerre_ae_eq 𝕜 hα k] with t h1 h2 h3
  rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, ← mul_assoc, ← pow_add, ← two_mul, pow_mul,
    neg_one_sq, one_pow, one_mul]

/-- Exact `L²((0, ∞))` inner product of `Real.laguerreFunLp` elements. -/
theorem inner_laguerreFunLp (𝕜 : Type*) [RCLike 𝕜] {α : ℝ} (hα : -1 < α) (j k : ℕ) :
    inner 𝕜 (laguerreFunLp 𝕜 hα j) (laguerreFunLp 𝕜 hα k) = if j = k then 1 else 0 := by
  rw [laguerreFunLp_eq_sign_smul 𝕜 hα j, laguerreFunLp_eq_sign_smul 𝕜 hα k,
    inner_smul_left, inner_smul_right, LinearIsometryEquiv.inner_map_map]
  have horth : inner 𝕜 (laguerreHilbertBasis 𝕜 (by linarith : 0 < α + 1) one_pos j)
      (laguerreHilbertBasis 𝕜 (by linarith : 0 < α + 1) one_pos k) =
      if j = k then 1 else 0 :=
    (orthonormal_iff_ite.mp
      (laguerreHilbertBasis 𝕜 (by linarith : 0 < α + 1) one_pos).orthonormal) j k
  rw [horth]
  by_cases hjk : j = k
  · subst hjk
    simp [← pow_add, ← two_mul, pow_mul]
  · simp [hjk]

/-- Half-line `L²` orthonormality integral of `Real.laguerreFun`:
`∫ t in Ioi 0, laguerreFun α j t * laguerreFun α k t = if j = k then 1 else 0`. -/
theorem integral_Ioi_laguerreFun_mul {α : ℝ} (hα : -1 < α) (j k : ℕ) :
    ∫ t in Ioi (0 : ℝ), laguerreFun α j t * laguerreFun α k t = if j = k then 1 else 0 := by
  have h := inner_laguerreFunLp ℝ hα j k
  rw [L2.inner_def] at h
  have hae : (fun t ↦ inner ℝ (laguerreFunLp ℝ hα j t) (laguerreFunLp ℝ hα k t))
      =ᵐ[volume.restrict (Ioi (0 : ℝ))] fun t ↦ laguerreFun α j t * laguerreFun α k t := by
    filter_upwards [coeFn_laguerreFunLp ℝ hα j, coeFn_laguerreFunLp ℝ hα k] with t hj hk
    simp only [hj, hk, Algebra.algebraMap_self, RingHom.id_apply, Real.inner_apply]
  rwa [integral_congr_ae hae] at h

/-- Orthonormality of the Laguerre function family in `Lp 𝕜 2 (volume.restrict (Ioi 0))`. -/
theorem orthonormal_laguerreFunLp (𝕜 : Type*) [RCLike 𝕜] {α : ℝ} (hα : -1 < α) :
    Orthonormal 𝕜 (laguerreFunLp 𝕜 hα) :=
  orthonormal_iff_ite.mpr (inner_laguerreFunLp 𝕜 hα)

private lemma orthogonal_span_range_laguerreFunLp_eq_bot (𝕜 : Type*) [RCLike 𝕜]
    {α : ℝ} (hα : -1 < α) :
    (Submodule.span 𝕜 (Set.range (laguerreFunLp 𝕜 hα)))ᗮ = ⊥ := by
  let b := (laguerreHilbertBasis 𝕜 (by linarith : 0 < α + 1) one_pos).mapₗᵢ
    (gammaOneToHalfLineL2Equiv 𝕜 hα)
  rw [Submodule.eq_bot_iff]
  intro f hf
  have hbf : ∀ k : ℕ, inner 𝕜 (b k) f = 0 := by
    intro k
    have hk : inner 𝕜 (laguerreFunLp 𝕜 hα k) f = 0 :=
      Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (Set.mem_range_self k)) hf
    rw [laguerreFunLp_eq_sign_smul 𝕜 hα k, inner_smul_left] at hk
    have hb_eq : b k = gammaOneToHalfLineL2Equiv 𝕜 hα
        (laguerreHilbertBasis 𝕜 (by linarith : 0 < α + 1) one_pos k) :=
      HilbertBasis.mapₗᵢ_apply _ _ k
    rw [← hb_eq] at hk
    have hsign : (starRingEnd 𝕜) ((-1 : 𝕜) ^ k) ≠ 0 := by
      simp
    exact (mul_eq_zero.mp hk).resolve_left hsign
  exact b.repr.injective (by
    ext k
    rw [HilbertBasis.repr_apply_apply, hbf k, map_zero, FunLike.coe_zero, Pi.zero_apply])

/-- **Complete orthonormal Laguerre function Hilbert basis** of
`Lp 𝕜 2 (volume.restrict (Set.Ioi 0))` for any `-1 < α` and `[RCLike 𝕜]`. -/
def laguerreFunHilbertBasis (𝕜 : Type*) [RCLike 𝕜] {α : ℝ} (hα : -1 < α) :
    HilbertBasis ℕ 𝕜 (Lp 𝕜 2 (volume.restrict (Ioi (0 : ℝ)))) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_laguerreFunLp 𝕜 hα)
    (orthogonal_span_range_laguerreFunLp_eq_bot 𝕜 hα)

/-- The `k`-th vector of `Real.laguerreFunHilbertBasis` is `Real.laguerreFunLp`. -/
@[simp]
theorem laguerreFunHilbertBasis_apply (𝕜 : Type*) [RCLike 𝕜] {α : ℝ} (hα : -1 < α) (k : ℕ) :
    laguerreFunHilbertBasis 𝕜 hα k = laguerreFunLp 𝕜 hα k := by
  rw [laguerreFunHilbertBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]

/-- Almost-everywhere representative of `Real.laguerreFunHilbertBasis` on `(0, ∞)`. -/
theorem coeFn_laguerreFunHilbertBasis (𝕜 : Type*) [RCLike 𝕜] {α : ℝ} (hα : -1 < α) (k : ℕ) :
    ⇑(laguerreFunHilbertBasis 𝕜 hα k) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun t ↦ algebraMap ℝ 𝕜 (laguerreFun α k t) := by
  rw [laguerreFunHilbertBasis_apply]
  exact coeFn_laguerreFunLp 𝕜 hα k

/-- Representation coordinates in `Real.laguerreFunHilbertBasis`. -/
@[simp]
theorem laguerreFunHilbertBasis_repr_apply (𝕜 : Type*) [RCLike 𝕜] {α : ℝ} (hα : -1 < α)
    (f : Lp 𝕜 2 (volume.restrict (Ioi (0 : ℝ)))) (k : ℕ) :
    (laguerreFunHilbertBasis 𝕜 hα).repr f k = inner 𝕜 (laguerreFunLp 𝕜 hα k) f := by
  simpa using (laguerreFunHilbertBasis 𝕜 hα).repr_apply_apply f k

/-- **Laguerre function `L²((0, ∞))` expansion**: every `f ∈ Lp 𝕜 2 (volume.restrict (Ioi 0))`
equals its unconditionally convergent Laguerre series. -/
theorem hasSum_laguerreFunLp_expansion (𝕜 : Type*) [RCLike 𝕜] {α : ℝ} (hα : -1 < α)
    (f : Lp 𝕜 2 (volume.restrict (Ioi (0 : ℝ)))) :
    HasSum (fun k : ℕ ↦ inner 𝕜 (laguerreFunLp 𝕜 hα k) f • laguerreFunLp 𝕜 hα k) f := by
  simpa using (laguerreFunHilbertBasis 𝕜 hα).hasSum_repr f

/-- **Polarized Parseval identity** for `Real.laguerreFunHilbertBasis` on `(0, ∞)`. -/
theorem tsum_inner_mul_inner_laguerreFunLp (𝕜 : Type*) [RCLike 𝕜] {α : ℝ} (hα : -1 < α)
    (f g : Lp 𝕜 2 (volume.restrict (Ioi (0 : ℝ)))) :
    ∑' k : ℕ, inner 𝕜 f (laguerreFunLp 𝕜 hα k) * inner 𝕜 (laguerreFunLp 𝕜 hα k) g =
      inner 𝕜 f g := by
  simpa using (laguerreFunHilbertBasis 𝕜 hα).tsum_inner_mul_inner f g

/-- **Norm-squared Parseval identity** for `Real.laguerreFunHilbertBasis` on `(0, ∞)`. -/
theorem tsum_norm_sq_inner_laguerreFunLp (𝕜 : Type*) [RCLike 𝕜] {α : ℝ} (hα : -1 < α)
    (f : Lp 𝕜 2 (volume.restrict (Ioi (0 : ℝ)))) :
    ∑' k : ℕ, ‖inner 𝕜 (laguerreFunLp 𝕜 hα k) f‖ ^ 2 = ‖f‖ ^ 2 := by
  simpa using (laguerreFunHilbertBasis 𝕜 hα).tsum_norm_inner_sq f

end Real
