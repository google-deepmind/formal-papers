/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HigherOrderElliptic.BallInteriorChart
public import PaperLib.Analysis.HigherOrderElliptic.HalfSpaceHardy

import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.MeasureTheory.Function.Lp.ExtendByZero

/-!
# Local Boundary Parametrix Chart on the Unit Ball

This module flattens a neighborhood of any boundary point `p₀` (`‖p₀‖ = 1`) of the unit ball
`Metric.ball 0 1 ⊆ ℝ^{d+1}` onto the upper half-space `halfSpaceOpen d`, perturbs a supplied
constant-coefficient half-space Dirichlet resolvent to the pushed-forward variable-coefficient
operator on a small oscillation ball, and pulls the resulting resolvent back to the unit ball:

1. `upperHalfSpace_eq_halfSpaceOpen`: identification of the two upper half-space `Opens`
   carriers.
2. `exists_boundaryChart_parametrix_and_apriori`: around every boundary point `p₀` with
   `‖p₀‖ = 1`, produces an open neighborhood `W ∋ p₀` on which any smooth cutoff pair `(η, χ)`
   yields a local right parametrix into `dirichletDomainSubmodule` with `O(μ⁻¹)` remainder and a
   chart-wise `μ`-weighted a priori Sobolev estimate.

All results are proved unconditionally under standard Lean axioms.

## References

* Jakub Siemianowski, *Brezis--Kato Type Regularity Results for Higher Order Elliptic
  Operators*, arXiv:2202.11408 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace HigherOrderElliptic

open Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal Topology

private abbrev Euc (N : ℕ) := EuclideanSpace ℝ (Fin N)

/-! ### 1. Generic Half-Space-to-Domain Localization and Pullback Helpers -/

section GenericChartTransfer

private def restrictLpL {N : ℕ} {U V : Opens (Euc N)} (hUV : U ≤ V) {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    Lp ℂ p (volume.restrict (V : Set (Euc N))) →L[ℂ]
      Lp ℂ p (volume.restrict (U : Set (Euc N))) :=
  Lp.compOfMapLeSmul ℂ (C := 1) aemeasurable_id ENNReal.one_ne_top
    (by
      rw [Measure.map_id, one_smul]
      exact Measure.restrict_mono (hUV : (U : Set (Euc N)) ⊆ V) le_rfl)

private lemma restrictLpL_ae {N : ℕ} {U V : Opens (Euc N)} (hUV : U ≤ V) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : Lp ℂ p (volume.restrict (V : Set (Euc N)))) :
    (restrictLpL hUV f : Euc N → ℂ) =ᵐ[volume.restrict (U : Set (Euc N))] f :=
  Lp.coeFn_compOfMapLeSmul (𝕜 := ℂ) (C := 1) aemeasurable_id ENNReal.one_ne_top _ f

private lemma norm_restrictLpL_le {N : ℕ} {U V : Opens (Euc N)} (hUV : U ≤ V) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (f : Lp ℂ p (volume.restrict (V : Set (Euc N)))) :
    ‖restrictLpL hUV f‖ ≤ ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) ?_
  rw [eLpNorm_congr_ae (restrictLpL_ae hUV f)]
  exact eLpNorm_mono_measure _ (Measure.restrict_mono (hUV : (U : Set (Euc N)) ⊆ V) le_rfl)

private lemma exists_pushed_cutoff {N : ℕ} {U V : Opens (Euc N)} {Φ Ψ : Euc N → Euc N}
    (hΦ_cont : ContinuousOn Φ U) (hΨ_cd : ContDiffOn ℝ ∞ Ψ V)
    (hΦ_maps : MapsTo Φ U V)
    (hΦΨ : RightInvOn Ψ Φ V) (hΨΦ : LeftInvOn Ψ Φ U)
    {χ : Euc N → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχ_cpt : HasCompactSupport χ)
    {W : Set (Euc N)} (hWU : W ⊆ (U : Set (Euc N))) (hχW : tsupport χ ⊆ W) :
    ∃ χV : Euc N → ℝ,
      ContDiff ℝ ∞ χV ∧ HasCompactSupport χV ∧
      tsupport χV ⊆ Φ '' tsupport χ ∧
      (∀ y ∈ (V : Set (Euc N)), χV y = χ (Ψ y)) ∧
      (∀ x ∈ (U : Set (Euc N)), χV (Φ x) = χ x) := by
  classical
  let K : Set (Euc N) := Φ '' tsupport χ
  have hχU : tsupport χ ⊆ (U : Set (Euc N)) := hχW.trans hWU
  have hK_cpt : IsCompact K := hχ_cpt.isCompact.image_of_continuousOn (hΦ_cont.mono hχU)
  have hK_sub_V : K ⊆ (V : Set (Euc N)) := by
    rintro _ ⟨x, hx, rfl⟩
    exact hΦ_maps (hχU hx)
  let χV : Euc N → ℝ := fun y ↦ if y ∈ (V : Set (Euc N)) then χ (Ψ y) else 0
  have hsupp_sub : Function.support χV ⊆ K := by
    intro y hy
    by_cases hyV : y ∈ (V : Set (Euc N))
    · have hne : χ (Ψ y) ≠ 0 := by simpa only [Function.mem_support, χV, hyV, ↓reduceIte] using hy
      exact ⟨Ψ y, subset_tsupport χ hne, hΦΨ hyV⟩
    · simp only [Function.mem_support, χV, hyV, ↓reduceIte, ne_eq, not_true_eq_false] at hy
  have htsupp_sub : tsupport χV ⊆ K := closure_minimal hsupp_sub hK_cpt.isClosed
  have hχV_cpt : HasCompactSupport χV :=
    HasCompactSupport.of_support_subset_isCompact hK_cpt hsupp_sub
  have hχV_cd : ContDiff ℝ ∞ χV := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hyV : y ∈ (V : Set (Euc N))
    · have hcd_at : ContDiffAt ℝ ∞ (fun z ↦ χ (Ψ z)) y :=
        (hχ.contDiffAt).comp y (hΨ_cd.contDiffAt (V.isOpen.mem_nhds hyV))
      refine hcd_at.congr_of_eventuallyEq ?_
      filter_upwards [V.isOpen.mem_nhds hyV] with z hz
      simp only [χV, hz, ↓reduceIte]
    · have hyKc : y ∈ Kᶜ := fun hmem ↦ hyV (hK_sub_V hmem)
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hK_cpt.isClosed.isOpen_compl.mem_nhds hyKc] with z hz
      exact image_eq_zero_of_notMem_tsupport fun hmem ↦ hz (htsupp_sub hmem)
  refine ⟨χV, hχV_cd, hχV_cpt, htsupp_sub, fun y hyV ↦ by simp only [χV, hyV, ↓reduceIte],
    fun x hxU ↦ ?_⟩
  simp only [χV, hΦ_maps hxU, ↓reduceIte, hΨΦ hxU]

private lemma exists_complexWkpCompL_dirichletL {N m : ℕ} {U V : Opens (Euc N)} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : p ≠ ⊤) {Φ Ψ : Euc N → Euc N} {L c : ℝ}
    (hΦ : Wkp.IsChangeOfVariables (2 * m) U V Φ L c) (hΦ_diff : ContDiffOn ℝ ∞ Φ U)
    (hΨ_cont : ContinuousOn Ψ V) (hΨ_maps : MapsTo Ψ V U) (hΨΦ : LeftInvOn Ψ Φ U) :
    ∃ P : dirichletDomainSubmodule volume V p m →L[ℂ] dirichletDomainSubmodule volume U p m,
      ∀ u, (P u).val = complexWkpCompL hp hΦ u.val := by
  let Pₗ : dirichletDomainSubmodule volume V p m →ₗ[ℂ] dirichletDomainSubmodule volume U p m :=
    { toFun := fun u ↦
        ⟨complexWkpCompL hp hΦ u.val,
          complexWkpCompL_mem_dirichletDomainSubmodule hp hΦ hΦ_diff hΨ_cont hΨ_maps hΨΦ u.property⟩
      map_add' := fun u₁ u₂ ↦ Subtype.ext (map_add (complexWkpCompL hp hΦ) u₁.val u₂.val)
      map_smul' := fun r u ↦ Subtype.ext (map_smul (complexWkpCompL hp hΦ) r u.val) }
  have hcont : Continuous Pₗ :=
    continuous_induced_rng.2 ((complexWkpCompL hp hΦ).continuous.comp continuous_subtypeVal)
  exact ⟨⟨Pₗ, hcont⟩, fun _ ↦ rfl⟩

private lemma ellipticOp_shifted_cutoff_on_halfSpace {N m : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (H : Opens (Euc N)) (b : MultiIndex N → Euc N → ℂ)
    (hb_bdd : ∀ α, MultiIndex.degree α ≤ 2 * m →
      MemLp (b α) ⊤ (volume.restrict (H : Set (Euc N))))
    {χV : Euc N → ℝ} (hχV : ContDiff ℝ ∞ χV) (hχV_cpt : HasCompactSupport χV)
    (μ : ℝ) (gH : Lp ℂ p (volume.restrict (H : Set (Euc N))))
    (hχVg : mulCutoffLpL H p hχV hχV_cpt gH = gH)
    (w vH : ComplexWkp volume H p (2 * m))
    (hsolve : ellipticOpLpL H p m b hb_bdd w + ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp w = gH)
    (hvH : (ComplexWkp.toLp vH : Euc N → ℂ) =ᵐ[volume.restrict (H : Set (Euc N))]
      fun y ↦ (χV y : ℂ) * ComplexWkp.toLp w y) :
    ellipticOpLpL H p m b hb_bdd vH + ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp vH =
      gH + ellipticCommutatorL H p b hb_bdd hχV hχV_cpt w := by
  have hcomm := ellipticOpLpL_cutoff_eq_add_commutator H p b hb_bdd hχV hχV_cpt hvH
  have hsmul : ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp vH =
      mulCutoffLpL H p hχV hχV_cpt (((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp w) := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_smul ((μ : ℂ) ^ (2 * m)) (ComplexWkp.toLp vH), hvH,
      coeFn_mulCutoffLpL_ae H p hχV hχV_cpt (((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp w),
      Lp.coeFn_smul ((μ : ℂ) ^ (2 * m)) (ComplexWkp.toLp w)] with y h1 h2 h3 h4
    rw [h1, Pi.smul_apply, smul_eq_mul, h2, h3, h4, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hcomm, add_right_comm, hsmul, ← map_add, hsolve, hχVg]

private lemma ellipticOp_shifted_restrict_eq_of_eq_on {N m : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {VH H : Opens (Euc N)} (hVHH : VH ≤ H)
    (a_push b : MultiIndex N → Euc N → ℂ)
    (ha_push : ∀ α, MultiIndex.degree α ≤ 2 * m →
      MemLp (a_push α) ⊤ (volume.restrict (VH : Set (Euc N))))
    (hb : ∀ α, MultiIndex.degree α ≤ 2 * m →
      MemLp (b α) ⊤ (volume.restrict (H : Set (Euc N))))
    {K : Set (Euc N)} (hK : IsClosed K) (hKH : (H : Set (Euc N)) ∩ K ⊆ VH)
    (hab : ∀ α, MultiIndex.degree α ≤ 2 * m → ∀ y ∈ (VH : Set (Euc N)) ∩ K, a_push α y = b α y)
    (μ : ℝ) (vH : ComplexWkp volume H p (2 * m))
    (hvH_supp : ∀ᵐ y ∂volume.restrict (H : Set (Euc N)), y ∉ K → ComplexWkp.toLp vH y = 0) :
    ellipticOpLpL VH p m a_push ha_push (ComplexWkp.restrictL hVHH (2 * m) vH) +
        ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp (ComplexWkp.restrictL hVHH (2 * m) vH) =
      restrictLpL hVHH (ellipticOpLpL H p m b hb vH +
        ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp vH) := by
  let vVH := ComplexWkp.restrictL hVHH (2 * m) vH
  have hvVH_supp : ∀ᵐ y ∂volume.restrict (VH : Set (Euc N)),
      y ∉ K → ComplexWkp.toLp vVH y = 0 := by
    filter_upwards [ComplexWkp.toLp_restrictL_ae hVHH (2 * m) vH,
      ae_restrict_of_ae_restrict_of_subset (hVHH : (VH : Set (Euc N)) ⊆ H) hvH_supp]
      with y h1 h2 hnot
    rw [h1, h2 hnot]
  have hv_ind : (ComplexWkp.toLp vH : Euc N → ℂ) =ᵐ[volume.restrict (H : Set (Euc N))]
      (VH : Set (Euc N)).indicator (ComplexWkp.toLp vVH) := by
    have hVH_ae : ∀ᵐ y ∂volume.restrict (H : Set (Euc N)),
        y ∈ (VH : Set (Euc N)) → ComplexWkp.toLp vVH y = ComplexWkp.toLp vH y :=
      ae_restrict_of_ae ((ae_restrict_iff' VH.isOpen.measurableSet).1
        (ComplexWkp.toLp_restrictL_ae hVHH (2 * m) vH))
    filter_upwards [hvH_supp, hVH_ae, ae_restrict_mem H.isOpen.measurableSet] with y h1 h2 hyH
    by_cases hyVH : y ∈ (VH : Set (Euc N))
    · rw [Set.indicator_of_mem hyVH, h2 hyVH]
    · rw [Set.indicator_of_notMem hyVH]
      exact h1 fun hyK ↦ hyVH (hKH ⟨hyH, hyK⟩)
  have hVH_deriv_zero : ∀ α (hα : MultiIndex.degree α ≤ 2 * m),
      ∀ᵐ y ∂volume.restrict (VH : Set (Euc N)), y ∉ K → weakMultiDeriv α hα vVH y = 0 := by
    intro α hα
    let VHKc : Opens (Euc N) := ⟨(VH : Set (Euc N)) \ K, VH.isOpen.sdiff hK⟩
    have hsub : VHKc ≤ VH := Set.sdiff_subset
    have hzero : ComplexWkp.restrictL hsub (2 * m) vVH = 0 := by
      refine ComplexWkp.toLp_injective (Lp.ext ?_)
      filter_upwards [ComplexWkp.toLp_restrictL_ae hsub (2 * m) vVH,
        ae_restrict_of_ae_restrict_of_subset (hsub : (VHKc : Set (Euc N)) ⊆ VH) hvVH_supp,
        ae_restrict_mem VHKc.isOpen.measurableSet,
        Lp.coeFn_zero ℂ p (volume.restrict (VHKc : Set (Euc N)))] with y h1 h2 hy h0
      rw [h1, h2 hy.2, map_zero, h0, Pi.zero_apply]
    have hd0 : (weakMultiDeriv α hα vVH : Euc N →
      ℂ) =ᵐ[volume.restrict (VHKc : Set (Euc N))] 0 := by
      filter_upwards [weakMultiDeriv_restrictL hsub α hα vVH,
        Lp.coeFn_zero ℂ p (volume.restrict (VHKc : Set (Euc N)))] with y h1 h0
      rw [← h1, hzero, map_zero, h0]
    have hd_ae : ∀ᵐ y ∂volume.restrict (VH : Set (Euc N)),
        y ∈ (VHKc : Set (Euc N)) → weakMultiDeriv α hα vVH y = 0 :=
      ae_restrict_of_ae ((ae_restrict_iff' VHKc.isOpen.measurableSet).1 hd0)
    filter_upwards [hd_ae, ae_restrict_mem VH.isOpen.measurableSet] with y hy hyVH hnot
    exact hy ⟨hyVH, hnot⟩
  have hderiv_eq : ∀ᵐ y ∂volume.restrict (VH : Set (Euc N)),
      ∀ α : {α // α ∈ multiIndicesLe N (2 * m)},
        weakMultiDeriv α.val (mem_multiIndicesLe.1 α.property) vVH y =
          weakMultiDeriv α.val (mem_multiIndicesLe.1 α.property) vH y :=
    ae_all_iff.2 fun α ↦ weakMultiDeriv_restrictL hVHH α.val (mem_multiIndicesLe.1 α.property) vH
  have hderiv_zero_all : ∀ᵐ y ∂volume.restrict (VH : Set (Euc N)),
      ∀ α : {α // α ∈ multiIndicesLe N (2 * m)},
        y ∉ K → weakMultiDeriv α.val (mem_multiIndicesLe.1 α.property) vVH y = 0 :=
    ae_all_iff.2 fun α ↦ hVH_deriv_zero α.val (mem_multiIndicesLe.1 α.property)
  refine Lp.ext ?_
  have haddH := ae_restrict_of_ae_restrict_of_subset (hVHH : (VH : Set (Euc N)) ⊆ H)
    (Lp.coeFn_add (ellipticOpLpL H p m b hb vH) (((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp vH))
  have hLbH := ae_restrict_of_ae_restrict_of_subset (hVHH : (VH : Set (Euc N)) ⊆ H)
    (coeFn_ellipticOpLpL_ae H p m b hb vH)
  have hsmulH := ae_restrict_of_ae_restrict_of_subset (hVHH : (VH : Set (Euc N)) ⊆ H)
    (Lp.coeFn_smul ((μ : ℂ) ^ (2 * m)) (ComplexWkp.toLp vH))
  filter_upwards [Lp.coeFn_add (ellipticOpLpL VH p m a_push ha_push vVH)
      (((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp vVH),
    coeFn_ellipticOpLpL_ae VH p m a_push ha_push vVH,
    Lp.coeFn_smul ((μ : ℂ) ^ (2 * m)) (ComplexWkp.toLp vVH),
    ComplexWkp.toLp_restrictL_ae hVHH (2 * m) vH,
    restrictLpL_ae hVHH (ellipticOpLpL H p m b hb vH + ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp vH),
    haddH, hLbH, hsmulH, hderiv_eq, hderiv_zero_all,
    ae_restrict_mem VH.isOpen.measurableSet]
    with y haddL hLa hsmulL htoL hres haddR hLbR hsmulR hdeq hd0 hyVH
  rw [haddL, Pi.add_apply, hLa, hsmulL, Pi.smul_apply, smul_eq_mul, htoL,
    hres, haddR, Pi.add_apply, hLbR, hsmulR, Pi.smul_apply, smul_eq_mul]
  congr 2
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  by_cases hyK : y ∈ K
  · rw [hab α.val (mem_multiIndicesLe.1 α.property) y ⟨hyVH, hyK⟩, hdeq α]
  · have h0 := hd0 α hyK
    rw [h0, ← hdeq α, h0, mul_zero, mul_zero]

private lemma ellipticOp_shifted_pullback_extend {N m : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {UB B VH : Opens (Euc N)} (hUBB : UB ≤ B)
    {Φ Ψ : Euc N → Euc N} {L₁ L₂ : ℝ}
    (hΦ : Wkp.IsChangeOfVariables (2 * m) UB VH Φ L₁ 1)
    (hΨ : Wkp.IsChangeOfVariables (2 * m) VH UB Ψ L₂ 1)
    (hΨΦ : LeftInvOn Ψ Φ UB)
    (a : MultiIndex N → Euc N → ℂ)
    (ha_B : ∀ α, MultiIndex.degree α ≤ 2 * m →
      MemLp (a α) ⊤ (volume.restrict (B : Set (Euc N))))
    {K : Set (Euc N)} (hK : IsClosed K) (hKB : (B : Set (Euc N)) ∩ K ⊆ UB)
    (μ : ℝ) (vVH : ComplexWkp volume VH p (2 * m))
    (qB : ComplexWkp volume B p (2 * m))
    (hqUB_supp : ∀ᵐ x ∂volume.restrict (UB : Set (Euc N)),
      x ∉ K → ComplexWkp.toLp (complexWkpCompL hp hΦ vVH) x = 0)
    (hqB_ind : (ComplexWkp.toLp qB : Euc N → ℂ) =ᵐ[volume.restrict (B : Set (Euc N))]
      (UB : Set (Euc N)).indicator (ComplexWkp.toLp (complexWkpCompL hp hΦ vVH))) :
    ellipticOpLpL B p m a ha_B qB + ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp qB =
      extendByZeroLpₗᵢ ℂ volume UB.isOpen.measurableSet.nullMeasurableSet
        (hUBB : (UB : Set (Euc N)) ⊆ B)
        (compLpComplex hΦ
          (ellipticOpLpL VH p m (pushedEllipticCoeffs Φ Ψ m a)
            (memLp_top_pushedEllipticCoeffs hΦ hΨ fun α hα ↦
              (ha_B α hα).mono_measure
                (Measure.restrict_mono (hUBB : (UB : Set (Euc N)) ⊆ B) le_rfl))
            vVH + ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp vVH)) := by
  let ha_UB : ∀ α, MultiIndex.degree α ≤ 2 * m →
      MemLp (a α) ⊤ (volume.restrict (UB : Set (Euc N))) :=
    fun α hα ↦ (ha_B α hα).mono_measure
      (Measure.restrict_mono (hUBB : (UB : Set (Euc N)) ⊆ B) le_rfl)
  let qUB := complexWkpCompL hp hΦ vVH
  let aPush := pushedEllipticCoeffs Φ Ψ m a
  let haPush := memLp_top_pushedEllipticCoeffs hΦ hΨ ha_UB
  have hcomp_eq : ellipticOpLpL UB p m a ha_UB qUB + ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp qUB =
      compLpComplex hΦ (ellipticOpLpL VH p m aPush haPush vVH +
        ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp vVH) := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_add (ellipticOpLpL UB p m a ha_UB qUB)
        (((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp qUB),
      ellipticOpLpL_complexWkpCompL_ae hp hΦ hΨ hΨΦ ha_UB vVH,
      Lp.coeFn_smul ((μ : ℂ) ^ (2 * m)) (ComplexWkp.toLp qUB),
      toLp_complexWkpCompL_ae hp hΦ vVH,
      compLpComplex_ae hΦ (ellipticOpLpL VH p m aPush haPush vVH +
        ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp vVH),
      hΦ.ae_comp (Lp.coeFn_add (ellipticOpLpL VH p m aPush haPush vVH)
        (((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp vVH)),
      hΦ.ae_comp (Lp.coeFn_smul ((μ : ℂ) ^ (2 * m)) (ComplexWkp.toLp vVH))]
      with x h1 h2 h3 h4 h5 h6 h7
    rw [h1, Pi.add_apply, h2, h3, Pi.smul_apply, smul_eq_mul, h4,
      h5, h6, Pi.add_apply, h7, Pi.smul_apply, smul_eq_mul]
  rw [← hcomp_eq]
  refine Lp.ext ?_
  have hd_ind : ∀ᵐ x ∂volume.restrict (B : Set (Euc N)),
      ∀ α : {α // α ∈ multiIndicesLe N (2 * m)},
        weakMultiDeriv α.val (mem_multiIndicesLe.1 α.property) qB x =
          (UB : Set (Euc N)).indicator
            (weakMultiDeriv α.val (mem_multiIndicesLe.1 α.property) qUB : Euc N → ℂ) x :=
    ae_all_iff.2 fun α ↦ weakMultiDeriv_ae_eq_indicator_of_isClosed hK hKB hqUB_supp hqB_ind
      α.val (mem_multiIndicesLe.1 α.property)
  have hUB_ae : ∀ᵐ x ∂volume.restrict (B : Set (Euc N)), x ∈ (UB : Set (Euc N)) →
      (ellipticOpLpL UB p m a ha_UB qUB + ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp qUB :
        Lp ℂ p (volume.restrict (UB : Set (Euc N)))) x =
        (-1 : ℂ) ^ m * ∑ α ∈ (multiIndicesLe N (2 * m)).attach,
          a α.val x * weakMultiDeriv α.val (mem_multiIndicesLe.1 α.property) qUB x +
        (μ : ℂ) ^ (2 * m) * ComplexWkp.toLp qUB x := by
    refine ae_restrict_of_ae ((ae_restrict_iff' UB.isOpen.measurableSet).1 ?_)
    filter_upwards [Lp.coeFn_add (ellipticOpLpL UB p m a ha_UB qUB)
        (((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp qUB),
      coeFn_ellipticOpLpL_ae UB p m a ha_UB qUB,
      Lp.coeFn_smul ((μ : ℂ) ^ (2 * m)) (ComplexWkp.toLp qUB)] with x h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3, Pi.smul_apply, smul_eq_mul]
  filter_upwards [Lp.coeFn_add (ellipticOpLpL B p m a ha_B qB)
      (((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp qB),
    coeFn_ellipticOpLpL_ae B p m a ha_B qB,
    Lp.coeFn_smul ((μ : ℂ) ^ (2 * m)) (ComplexWkp.toLp qB),
    hqB_ind, hd_ind, hUB_ae,
    coeFn_extendByZeroLpₗᵢ (𝕜 := ℂ) (μ := volume) UB.isOpen.measurableSet.nullMeasurableSet
      (hUBB : (UB : Set (Euc N)) ⊆ B)
      (ellipticOpLpL UB p m a ha_UB qUB + ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp qUB)]
    with x h1 h2 h3 h4 h5 h6 h7
  rw [h1, Pi.add_apply, h2, h3, Pi.smul_apply, smul_eq_mul, h4, h7]
  by_cases hxUB : x ∈ (UB : Set (Euc N))
  · rw [Set.indicator_of_mem hxUB, Set.indicator_of_mem hxUB, h6 hxUB]
    congr 2
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [h5 α, Set.indicator_of_mem hxUB]
  · rw [Set.indicator_of_notMem hxUB, Set.indicator_of_notMem hxUB, mul_zero, add_zero]
    have hsum0 : ∑ α ∈ (multiIndicesLe N (2 * m)).attach,
        a α.val x * weakMultiDeriv α.val (mem_multiIndicesLe.1 α.property) qB x = 0 :=
      Finset.sum_eq_zero fun α _ ↦ by rw [h5 α, Set.indicator_of_notMem hxUB, mul_zero]
    rw [hsum0, mul_zero]

private lemma boundaryChart_push_pull_aux {N m : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {U V B H : Opens (Euc N)} {Φ Ψ : Euc N → Euc N} {L₁ L₂ : ℝ}
    (hΨΦ : LeftInvOn Ψ Φ U)
    (hΦ : Wkp.IsChangeOfVariables (2 * m) (U ⊓ B) (V ⊓ H) Φ L₁ 1)
    (hΨ : Wkp.IsChangeOfVariables (2 * m) (V ⊓ H) (U ⊓ B) Ψ L₂ 1)
    {V₀ : Set (Euc N)}
    {η χ χV : Euc N → ℝ} (hη : ContDiff ℝ ∞ η) (hη_cpt : HasCompactSupport η)
    (hχV : ContDiff ℝ ∞ χV) (hχV_cpt : HasCompactSupport χV)
    (hηχ : tsupport η ⊆ interior (χ ⁻¹' {1}))
    (hηW : tsupport η ⊆ (U : Set (Euc N)) ∩ Φ ⁻¹' V₀)
    (hχV_V : ∀ y ∈ (V : Set (Euc N)), χV y = χ (Ψ y))
    (f : Lp ℂ p (volume.restrict (B : Set (Euc N)))) :
    let UB : Opens (Euc N) := U ⊓ B
    let VH : Opens (Euc N) := V ⊓ H
    let extVH : Lp ℂ p (volume.restrict (VH : Set (Euc N))) →L[ℂ]
        Lp ℂ p (volume.restrict (H : Set (Euc N))) :=
      (extendByZeroLpₗᵢ ℂ volume VH.isOpen.measurableSet.nullMeasurableSet
        (inf_le_right : (VH : Set (Euc N)) ⊆ H)).toContinuousLinearMap
    let extUB : Lp ℂ p (volume.restrict (UB : Set (Euc N))) →L[ℂ]
        Lp ℂ p (volume.restrict (B : Set (Euc N))) :=
      (extendByZeroLpₗᵢ ℂ volume UB.isOpen.measurableSet.nullMeasurableSet
        (inf_le_right : (UB : Set (Euc N)) ⊆ B)).toContinuousLinearMap
    let gH := extVH (compLpComplex hΨ (restrictLpL (inf_le_right : UB ≤ B)
      (mulCutoffLpL B p hη hη_cpt f)))
    mulCutoffLpL H p hχV hχV_cpt gH = gH ∧
      extUB (compLpComplex hΦ (restrictLpL (inf_le_right : VH ≤ H) gH)) =
        mulCutoffLpL B p hη hη_cpt f := by
  intro UB VH extVH extUB gH
  have hE_BH_ae : (gH : Euc N → ℂ) =ᵐ[volume.restrict (H : Set (Euc N))]
      (VH : Set (Euc N)).indicator (fun y ↦ (η (Ψ y) : ℂ) * f (Ψ y)) := by
    have hsub : (compLpComplex hΨ (restrictLpL (inf_le_right : UB ≤ B)
          (mulCutoffLpL B p hη hη_cpt f)) : Euc N → ℂ)
        =ᵐ[volume.restrict (VH : Set (Euc N))] fun y ↦ (η (Ψ y) : ℂ) * f (Ψ y) := by
      filter_upwards [compLpComplex_ae (p := p) hΨ _,
        hΨ.ae_comp (restrictLpL_ae (inf_le_right : UB ≤ B) (mulCutoffLpL B p hη hη_cpt f)),
        hΨ.ae_comp (ae_restrict_of_ae_restrict_of_subset (inf_le_right : (UB : Set (Euc N)) ⊆ B)
          (coeFn_mulCutoffLpL_ae B p hη hη_cpt f))] with y h1 h2 h3
      rw [h1, h2, h3]
    filter_upwards [coeFn_extendByZeroLpₗᵢ (𝕜 := ℂ) (μ := volume)
      VH.isOpen.measurableSet.nullMeasurableSet
        (inf_le_right : (VH : Set (Euc N)) ⊆ H)
        (compLpComplex hΨ (restrictLpL (inf_le_right : UB ≤ B)
          (mulCutoffLpL B p hη hη_cpt f))),
      ae_restrict_of_ae ((ae_restrict_iff' VH.isOpen.measurableSet).1 hsub)] with y h1 h2
    rw [show (gH : Euc N → ℂ) y = _ from h1]
    by_cases hyVH : y ∈ (VH : Set (Euc N))
    · rw [Set.indicator_of_mem hyVH, Set.indicator_of_mem hyVH, h2 hyVH]
    · rw [Set.indicator_of_notMem hyVH, Set.indicator_of_notMem hyVH]
  refine ⟨Lp.ext ?_, Lp.ext ?_⟩
  · filter_upwards [coeFn_mulCutoffLpL_ae H p hχV hχV_cpt gH, hE_BH_ae] with y h1 h2
    rw [h1, h2]
    by_cases hyVH : y ∈ (VH : Set (Euc N))
    · rw [Set.indicator_of_mem hyVH, hχV_V y hyVH.1]
      by_cases hη0 : η (Ψ y) = 0
      · simp only [hη0, Complex.ofReal_zero, zero_mul, mul_zero]
      · have hχ1 : χ (Ψ y) = 1 := interior_subset (hηχ (subset_tsupport η hη0))
        simp only [hχ1, Complex.ofReal_one, one_mul]
    · rw [Set.indicator_of_notMem hyVH, mul_zero]
  · have hUB_eval : (compLpComplex hΦ (restrictLpL (inf_le_right : VH ≤ H) gH) :
          Euc N → ℂ) =ᵐ[volume.restrict (UB : Set (Euc N))] fun x ↦ (η x : ℂ) * f x := by
      filter_upwards [compLpComplex_ae (p := p) hΦ (restrictLpL (inf_le_right : VH ≤ H) gH),
        hΦ.ae_comp (restrictLpL_ae (inf_le_right : VH ≤ H) gH),
        hΦ.ae_comp (ae_restrict_of_ae_restrict_of_subset
          (inf_le_right : (VH : Set (Euc N)) ⊆ H) hE_BH_ae),
        ae_restrict_mem UB.isOpen.measurableSet] with x h1 h2 h3 hxUB
      rw [h1, h2, h3, Set.indicator_of_mem (hΦ.mapsTo hxUB), hΨΦ hxUB.1]
    filter_upwards [coeFn_extendByZeroLpₗᵢ (𝕜 := ℂ) (μ := volume)
      UB.isOpen.measurableSet.nullMeasurableSet
        (inf_le_right : (UB : Set (Euc N)) ⊆ B)
        (compLpComplex hΦ (restrictLpL (inf_le_right : VH ≤ H) gH)),
      ae_restrict_of_ae ((ae_restrict_iff' UB.isOpen.measurableSet).1 hUB_eval),
      coeFn_mulCutoffLpL_ae B p hη hη_cpt f, ae_restrict_mem B.isOpen.measurableSet]
      with x h1 h2 h3 hxB
    rw [show (extUB _ : Euc N → ℂ) x = _ from h1, h3]
    by_cases hxUB : x ∈ (UB : Set (Euc N))
    · rw [Set.indicator_of_mem hxUB, h2 hxUB]
    · have hnot : x ∉ tsupport η := fun hmem ↦ hxUB ⟨(hηW hmem).1, hxB⟩
      rw [Set.indicator_of_notMem hxUB, image_eq_zero_of_notMem_tsupport hnot,
        Complex.ofReal_zero, zero_mul]

private lemma boundaryChart_parametrix_norm_le {N m : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {U V B H : Opens (Euc N)} {Φ : Euc N → Euc N} {L₁ : ℝ}
    (hΦ : Wkp.IsChangeOfVariables (2 * m) (U ⊓ B) (V ⊓ H) Φ L₁ 1)
    (b : MultiIndex N → Euc N → ℂ)
    (hb_H : ∀ α, MultiIndex.degree α ≤ 2 * m →
      MemLp (b α) ⊤ (volume.restrict (H : Set (Euc N))))
    {χV : Euc N → ℝ} (hχV : ContDiff ℝ ∞ χV) (hχV_cpt : HasCompactSupport χV)
    {C₀ KχV μ : ℝ} (hC₀ : 0 ≤ C₀) (hKχV_nn : 0 ≤ KχV) (hμ1 : 1 ≤ μ)
    (hKχV_le : ∀ u : ComplexWkp volume H p (2 * m),
      ‖ellipticCommutatorL H p b hb_H hχV hχV_cpt u‖ ≤
        (KχV / μ) * ∑ γ ∈ (multiIndicesLe N (2 * m)).attach,
          μ ^ (2 * m - MultiIndex.degree γ.val) *
            ‖weakMultiDeriv γ.val (mem_multiIndicesLe.1 γ.property) u‖)
    (E_BH : Lp ℂ p (volume.restrict (B : Set (Euc N))) →L[ℂ]
      Lp ℂ p (volume.restrict (H : Set (Euc N))))
    (R : Lp ℂ p (volume.restrict (H : Set (Euc N))) →L[ℂ] dirichletDomainSubmodule volume H p m)
    (hR_est : ∀ (α : MultiIndex N) (hα : MultiIndex.degree α ≤ 2 * m) (f),
      μ ^ (2 * m - MultiIndex.degree α) * ‖weakMultiDeriv α hα (R f).val‖ ≤ (2 * C₀) * ‖f‖) :
    let UB : Opens (Euc N) := U ⊓ B
    let VH : Opens (Euc N) := V ⊓ H
    let extUB : Lp ℂ p (volume.restrict (UB : Set (Euc N))) →L[ℂ]
        Lp ℂ p (volume.restrict (B : Set (Euc N))) :=
      (extendByZeroLpₗᵢ ℂ volume UB.isOpen.measurableSet.nullMeasurableSet
        (inf_le_right : (UB : Set (Euc N)) ⊆ B)).toContinuousLinearMap
    ‖extUB.comp ((compLpComplex hΦ).comp ((restrictLpL (inf_le_right : VH ≤ H)).comp
      ((ellipticCommutatorL H p b hb_H hχV hχV_cpt).comp
        ((dirichletDomainSubmodule volume H p m).toSubmodule.subtypeL.comp (R.comp E_BH)))))‖ ≤
      (‖compLpComplex (p := p) hΦ‖ * KχV *
        ((multiIndicesLe N (2 * m)).card : ℝ) * (2 * C₀) * ‖E_BH‖) / μ := by
  intro UB VH extUB
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦ ?_
  have hnorm1 : ‖extUB (compLpComplex hΦ (restrictLpL (inf_le_right : VH ≤ H)
        (ellipticCommutatorL H p b hb_H hχV hχV_cpt (R (E_BH f)).val)))‖ ≤
      ‖compLpComplex (p := p) hΦ‖ *
        ‖ellipticCommutatorL H p b hb_H hχV hχV_cpt (R (E_BH f)).val‖ := by
    change ‖extendByZeroLpₗᵢ ℂ volume UB.isOpen.measurableSet.nullMeasurableSet
      (inf_le_right : (UB : Set (Euc N)) ⊆ B) _‖ ≤ _
    rw [LinearIsometry.norm_map]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_left (norm_restrictLpL_le (inf_le_right : VH ≤ H) _) (norm_nonneg _))
  have hsum : ∑ γ ∈ (multiIndicesLe N (2 * m)).attach,
      μ ^ (2 * m - MultiIndex.degree γ.val) *
        ‖weakMultiDeriv γ.val (mem_multiIndicesLe.1 γ.property) (R (E_BH f)).val‖ ≤
      ((multiIndicesLe N (2 * m)).card : ℝ) * ((2 * C₀) * (‖E_BH‖ * ‖f‖)) := by
    have hcard := Finset.sum_le_card_nsmul (multiIndicesLe N (2 * m)).attach
      (fun γ ↦ μ ^ (2 * m - MultiIndex.degree γ.val) *
        ‖weakMultiDeriv γ.val (mem_multiIndicesLe.1 γ.property) (R (E_BH f)).val‖)
      ((2 * C₀) * (‖E_BH‖ * ‖f‖)) fun γ _ ↦
      (hR_est γ.val (mem_multiIndicesLe.1 γ.property) (E_BH f)).trans
        (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm E_BH f) (by positivity))
    simpa only [Finset.card_attach, nsmul_eq_mul] using hcard
  calc _ ≤ ‖compLpComplex (p := p) hΦ‖ *
          ‖ellipticCommutatorL H p b hb_H hχV hχV_cpt (R (E_BH f)).val‖ := hnorm1
    _ ≤ ‖compLpComplex (p := p) hΦ‖ *
          ((KχV / μ) * ∑ γ ∈ (multiIndicesLe N (2 * m)).attach,
            μ ^ (2 * m - MultiIndex.degree γ.val) *
              ‖weakMultiDeriv γ.val (mem_multiIndicesLe.1 γ.property) (R (E_BH f)).val‖) :=
        mul_le_mul_of_nonneg_left (hKχV_le _) (norm_nonneg _)
    _ ≤ ‖compLpComplex (p := p) hΦ‖ *
          ((KχV / μ) * (((multiIndicesLe N (2 * m)).card : ℝ) * ((2 * C₀) * (‖E_BH‖ * ‖f‖)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (by positivity)) (norm_nonneg _)
    _ = ((‖compLpComplex (p := p) hΦ‖ * KχV *
          ((multiIndicesLe N (2 * m)).card : ℝ) * (2 * C₀) * ‖E_BH‖) / μ) * ‖f‖ := by ring

private lemma boundaryChart_parametrix_eq_aux {N m : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {U V B H : Opens (Euc N)} {Φ Ψ : Euc N → Euc N} {L₁ L₂ : ℝ}
    (hΦ : Wkp.IsChangeOfVariables (2 * m) (U ⊓ B) (V ⊓ H) Φ L₁ 1)
    (hΨ : Wkp.IsChangeOfVariables (2 * m) (V ⊓ H) (U ⊓ B) Ψ L₂ 1)
    (hΨΦ : LeftInvOn Ψ Φ U)
    {V₀ : Set (Euc N)} (hV₀_sub : V₀ ⊆ (V : Set (Euc N)))
    (a b : MultiIndex N → Euc N → ℂ)
    (ha_B : ∀ α, MultiIndex.degree α ≤ 2 * m →
      MemLp (a α) ⊤ (volume.restrict (B : Set (Euc N))))
    (hb_H : ∀ α, MultiIndex.degree α ≤ 2 * m →
      MemLp (b α) ⊤ (volume.restrict (H : Set (Euc N))))
    (hab : ∀ α, MultiIndex.degree α ≤ 2 * m → ∀ y ∈ V₀ ∩ (H : Set (Euc N)),
      pushedEllipticCoeffs Φ Ψ m a α y = b α y)
    {η χ χV χ₁ : Euc N → ℝ} (hη : ContDiff ℝ ∞ η) (hη_cpt : HasCompactSupport η)
    (hχV_cd : ContDiff ℝ ∞ χV) (hχV_cpt : HasCompactSupport χV)
    (hχW : tsupport χ ⊆ (U : Set (Euc N)) ∩ Φ ⁻¹' V₀)
    (hχV_V₀ : tsupport χV ⊆ V₀) (hχV_U : ∀ x ∈ (U : Set (Euc N)), χV (Φ x) = χ x)
    (hχ₁_one : tsupport χ ⊆ interior (χ₁ ⁻¹' {1}))
    (μ : ℝ) (f : Lp ℂ p (volume.restrict (B : Set (Euc N))))
    (gH : Lp ℂ p (volume.restrict (H : Set (Euc N))))
    (hχVg : mulCutoffLpL H p hχV_cd hχV_cpt gH = gH)
    (hmain_id : extendByZeroLpₗᵢ ℂ volume (U ⊓ B).isOpen.measurableSet.nullMeasurableSet
        (inf_le_right : ((U ⊓ B : Opens (Euc N)) : Set (Euc N)) ⊆ B)
        (compLpComplex hΦ (restrictLpL (inf_le_right : V ⊓ H ≤ H) gH)) =
      mulCutoffLpL B p hη hη_cpt f)
    (w vH : ComplexWkp volume H p (2 * m))
    (vVH : ComplexWkp volume (V ⊓ H) p (2 * m))
    (qB : ComplexWkp volume B p (2 * m))
    (hvH_ind : (ComplexWkp.toLp vH : Euc N → ℂ) =ᵐ[volume.restrict (H : Set (Euc N))]
      (H : Set (Euc N)).indicator (fun y ↦ (χV y : ℂ) * ComplexWkp.toLp w y))
    (hvVH_ind : (ComplexWkp.toLp vVH : Euc N → ℂ)
        =ᵐ[volume.restrict ((V ⊓ H : Opens (Euc N)) : Set (Euc N))]
      (H : Set (Euc N)).indicator (fun y ↦ (χV y : ℂ) * ComplexWkp.toLp w y))
    (hqB_ae : (ComplexWkp.toLp qB : Euc N → ℂ) =ᵐ[volume.restrict (B : Set (Euc N))]
      ((U ⊓ B : Opens (Euc N)) : Set (Euc N)).indicator
        (fun x ↦ (χ₁ x : ℂ) * ComplexWkp.toLp (complexWkpCompL hp hΦ vVH) x))
    (hsolve : ellipticOpLpL H p m b hb_H w + ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp w = gH) :
    ellipticOpLpL B p m a ha_B qB + ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp qB =
      mulCutoffLpL B p hη hη_cpt f +
        extendByZeroLpₗᵢ ℂ volume (U ⊓ B).isOpen.measurableSet.nullMeasurableSet
          (inf_le_right : ((U ⊓ B : Opens (Euc N)) : Set (Euc N)) ⊆ B)
          (compLpComplex hΦ (restrictLpL (inf_le_right : V ⊓ H ≤ H)
            (ellipticCommutatorL H p b hb_H hχV_cd hχV_cpt w))) := by
  have hχV_Vsub : tsupport χV ⊆ (V : Set (Euc N)) := hχV_V₀.trans hV₀_sub
  have hvH_ae : (ComplexWkp.toLp vH : Euc N → ℂ) =ᵐ[volume.restrict (H : Set (Euc N))]
      fun y ↦ (χV y : ℂ) * ComplexWkp.toLp w y := by
    filter_upwards [hvH_ind, ae_restrict_mem H.isOpen.measurableSet] with y h1 hyH
    rw [h1, Set.indicator_of_mem hyH]
  have hT_eq : vVH = ComplexWkp.restrictL (inf_le_right : V ⊓ H ≤ H) (2 * m) vH := by
    refine ComplexWkp.toLp_injective (Lp.ext ?_)
    filter_upwards [hvVH_ind,
      ComplexWkp.toLp_restrictL_ae (inf_le_right : V ⊓ H ≤ H) (2 * m) vH,
      ae_restrict_of_ae_restrict_of_subset
        (inf_le_right : ((V ⊓ H : Opens (Euc N)) : Set (Euc N)) ⊆ H) hvH_ae,
      ae_restrict_mem (V ⊓ H).isOpen.measurableSet] with y h1 h2 h3 hyVH
    rw [h1, Set.indicator_of_mem hyVH.2, h2, h3]
  have hstep1 := ellipticOp_shifted_cutoff_on_halfSpace H b hb_H hχV_cd hχV_cpt μ gH
    hχVg w vH hsolve hvH_ae
  have hvH_supp : ∀ᵐ y ∂volume.restrict (H : Set (Euc N)),
      y ∉ tsupport χV → ComplexWkp.toLp vH y = 0 :=
    hvH_ae.mono fun y hy hnot ↦ by
      rw [hy]
      dsimp only
      rw [image_eq_zero_of_notMem_tsupport hnot, Complex.ofReal_zero, zero_mul]
  have hstep2 := ellipticOp_shifted_restrict_eq_of_eq_on (inf_le_right : V ⊓ H ≤ H)
    (pushedEllipticCoeffs Φ Ψ m a) b
    (memLp_top_pushedEllipticCoeffs hΦ hΨ fun α hα ↦
      (ha_B α hα).mono_measure
        (Measure.restrict_mono (inf_le_right : ((U ⊓ B : Opens (Euc N)) : Set (Euc N)) ⊆ B)
          le_rfl))
    hb_H (isClosed_tsupport χV) (fun y ⟨hyH, hyK⟩ ↦ ⟨hχV_Vsub hyK, hyH⟩)
    (fun α hα y ⟨hyVH, hyK⟩ ↦ hab α hα y ⟨hχV_V₀ hyK, hyVH.2⟩) μ vH hvH_supp
  have hqUB_ae : (ComplexWkp.toLp (complexWkpCompL hp hΦ vVH) : Euc N → ℂ)
      =ᵐ[volume.restrict ((U ⊓ B : Opens (Euc N)) : Set (Euc N))]
      fun x ↦ (χ x : ℂ) * ComplexWkp.toLp w (Φ x) := by
    filter_upwards [toLp_complexWkpCompL_ae hp hΦ vVH,
      hΦ.ae_comp hvVH_ind, ae_restrict_mem (U ⊓ B).isOpen.measurableSet] with x h1 h2 hxUB
    rw [h1, h2, Set.indicator_of_mem (hΦ.mapsTo hxUB).2, hχV_U x hxUB.1]
  have hqUB_supp : ∀ᵐ x ∂volume.restrict ((U ⊓ B : Opens (Euc N)) : Set (Euc N)),
      x ∉ tsupport χ → ComplexWkp.toLp (complexWkpCompL hp hΦ vVH) x = 0 :=
    hqUB_ae.mono fun x hx hnot ↦ by
      rw [hx]
      dsimp only
      rw [image_eq_zero_of_notMem_tsupport hnot, Complex.ofReal_zero, zero_mul]
  have hqB_ind : (ComplexWkp.toLp qB : Euc N → ℂ) =ᵐ[volume.restrict (B : Set (Euc N))]
      ((U ⊓ B : Opens (Euc N)) : Set (Euc N)).indicator
        (ComplexWkp.toLp (complexWkpCompL hp hΦ vVH)) := by
    have hUB_ae : ∀ᵐ x ∂volume.restrict (B : Set (Euc N)),
        x ∈ ((U ⊓ B : Opens (Euc N)) : Set (Euc N)) →
        (χ₁ x : ℂ) * ComplexWkp.toLp (complexWkpCompL hp hΦ vVH) x =
          ComplexWkp.toLp (complexWkpCompL hp hΦ vVH) x := by
      refine ae_restrict_of_ae ((ae_restrict_iff' (U ⊓ B).isOpen.measurableSet).1 ?_)
      filter_upwards [hqUB_ae] with x hx
      rw [hx]
      by_cases hχ0 : χ x = 0
      · simp only [hχ0, Complex.ofReal_zero, zero_mul, mul_zero]
      · have h1 : χ₁ x = 1 := interior_subset (hχ₁_one (subset_tsupport χ hχ0))
        simp only [h1, Complex.ofReal_one, one_mul]
    filter_upwards [hqB_ae, hUB_ae] with x h1 h2
    rw [h1]
    by_cases hxUB : x ∈ ((U ⊓ B : Opens (Euc N)) : Set (Euc N))
    · rw [Set.indicator_of_mem hxUB, Set.indicator_of_mem hxUB, h2 hxUB]
    · rw [Set.indicator_of_notMem hxUB, Set.indicator_of_notMem hxUB]
  have hstep3 := ellipticOp_shifted_pullback_extend hp (inf_le_right : U ⊓ B ≤ B) hΦ hΨ
    (hΨΦ.mono Set.inter_subset_left) a ha_B (isClosed_tsupport χ)
    (fun x ⟨hxB, hxK⟩ ↦ ⟨(hχW hxK).1, hxB⟩) μ vVH qB hqUB_supp hqB_ind
  rw [hstep3, hT_eq, hstep2, hstep1, map_add, map_add, map_add, hmain_id]

private def boundaryChartPushLpL {N m : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {U V B H : Opens (Euc N)} {Ψ : Euc N → Euc N} {L₂ : ℝ}
    (hΨ : Wkp.IsChangeOfVariables (2 * m) (V ⊓ H) (U ⊓ B) Ψ L₂ 1)
    {η : Euc N → ℝ} (hη : ContDiff ℝ ∞ η) (hη_cpt : HasCompactSupport η) :
    Lp ℂ p (volume.restrict (B : Set (Euc N))) →L[ℂ]
      Lp ℂ p (volume.restrict (H : Set (Euc N))) :=
  (extendByZeroLpₗᵢ ℂ volume (V ⊓ H).isOpen.measurableSet.nullMeasurableSet
    (inf_le_right : ((V ⊓ H : Opens (Euc N)) : Set (Euc N)) ⊆ H)).toContinuousLinearMap.comp
      ((compLpComplex hΨ).comp ((restrictLpL (inf_le_right : U ⊓ B ≤ B)).comp
        (mulCutoffLpL B p hη hη_cpt)))

private lemma boundaryChart_right_parametrix_at_mu {N m : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) {U V B H : Opens (Euc N)} {Φ Ψ : Euc N → Euc N} {L₁ L₂ : ℝ}
    (hΨΦ : LeftInvOn Ψ Φ U)
    (hΦ : Wkp.IsChangeOfVariables (2 * m) (U ⊓ B) (V ⊓ H) Φ L₁ 1)
    (hΨ : Wkp.IsChangeOfVariables (2 * m) (V ⊓ H) (U ⊓ B) Ψ L₂ 1)
    {V₀ : Set (Euc N)} (hV₀_sub : V₀ ⊆ (V : Set (Euc N)))
    (a b : MultiIndex N → Euc N → ℂ)
    (ha_B : ∀ α, MultiIndex.degree α ≤ 2 * m →
      MemLp (a α) ⊤ (volume.restrict (B : Set (Euc N))))
    (hb_H : ∀ α, MultiIndex.degree α ≤ 2 * m →
      MemLp (b α) ⊤ (volume.restrict (H : Set (Euc N))))
    (hab : ∀ α, MultiIndex.degree α ≤ 2 * m → ∀ y ∈ V₀ ∩ (H : Set (Euc N)),
      pushedEllipticCoeffs Φ Ψ m a α y = b α y)
    {η χ χV χ₁ : Euc N → ℝ} (hη : ContDiff ℝ ∞ η) (hη_cpt : HasCompactSupport η)
    (hχV_cd : ContDiff ℝ ∞ χV) (hχV_cpt : HasCompactSupport χV)
    (hηχ : tsupport η ⊆ interior (χ ⁻¹' {1}))
    (hχW : tsupport χ ⊆ (U : Set (Euc N)) ∩ Φ ⁻¹' V₀)
    (hηW : tsupport η ⊆ (U : Set (Euc N)) ∩ Φ ⁻¹' V₀)
    (hχV_V₀ : tsupport χV ⊆ V₀) (hχV_V : ∀ y ∈ (V : Set (Euc N)), χV y = χ (Ψ y))
    (hχV_U : ∀ x ∈ (U : Set (Euc N)), χV (Φ x) = χ x)
    (hχ₁_one : tsupport χ ⊆ interior (χ₁ ⁻¹' {1}))
    (T_HH : dirichletDomainSubmodule volume H p m →L[ℂ] dirichletDomainSubmodule volume H p m)
    (hT_HH : ∀ u, (ComplexWkp.toLp (T_HH u).val : Euc N → ℂ) =ᵐ[volume.restrict (H : Set (Euc N))]
      (H : Set (Euc N)).indicator (fun y ↦ (χV y : ℂ) * ComplexWkp.toLp u.val y))
    (T_HVH : dirichletDomainSubmodule volume H p m →L[ℂ]
      dirichletDomainSubmodule volume (V ⊓ H) p m)
    (hT_HVH : ∀ u, (ComplexWkp.toLp (T_HVH u).val : Euc N → ℂ)
        =ᵐ[volume.restrict ((V ⊓ H : Opens (Euc N)) : Set (Euc N))]
      (H : Set (Euc N)).indicator (fun y ↦ (χV y : ℂ) * ComplexWkp.toLp u.val y))
    (P_Φ : dirichletDomainSubmodule volume (V ⊓ H) p m →L[ℂ]
      dirichletDomainSubmodule volume (U ⊓ B) p m)
    (hP_Φ : ∀ u, (P_Φ u).val = complexWkpCompL hp hΦ u.val)
    (T_UBB : dirichletDomainSubmodule volume (U ⊓ B) p m →L[ℂ]
      dirichletDomainSubmodule volume B p m)
    (hT_UBB : ∀ u, (ComplexWkp.toLp (T_UBB u).val : Euc N → ℂ) =ᵐ[volume.restrict (B : Set (Euc N))]
      ((U ⊓ B : Opens (Euc N)) : Set (Euc N)).indicator
        (fun x ↦ (χ₁ x : ℂ) * ComplexWkp.toLp u.val x))
    {C₀ KχV μ : ℝ} (hC₀ : 0 ≤ C₀) (hKχV_nn : 0 ≤ KχV) (hμ1 : 1 ≤ μ)
    (hKχV_le : ∀ u : ComplexWkp volume H p (2 * m),
      ‖ellipticCommutatorL H p b hb_H hχV_cd hχV_cpt u‖ ≤
        (KχV / μ) * ∑ γ ∈ (multiIndicesLe N (2 * m)).attach,
          μ ^ (2 * m - MultiIndex.degree γ.val) *
            ‖weakMultiDeriv γ.val (mem_multiIndicesLe.1 γ.property) u‖)
    (R : Lp ℂ p (volume.restrict (H : Set (Euc N))) →L[ℂ] dirichletDomainSubmodule volume H p m)
    (hR_right : ∀ f, ellipticOpLpL H p m b hb_H (R f).val +
      ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp (R f).val = f)
    (hR_est : ∀ (α : MultiIndex N) (hα : MultiIndex.degree α ≤ 2 * m) (f),
      μ ^ (2 * m - MultiIndex.degree α) * ‖weakMultiDeriv α hα (R f).val‖ ≤ (2 * C₀) * ‖f‖) :
    ∃ (Q : Lp ℂ p (volume.restrict (B : Set (Euc N))) →L[ℂ]
        dirichletDomainSubmodule volume B p m)
      (K : Lp ℂ p (volume.restrict (B : Set (Euc N))) →L[ℂ]
        Lp ℂ p (volume.restrict (B : Set (Euc N)))),
      (∀ f, ellipticOpLpL B p m a ha_B (Q f).val + ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp (Q f).val =
        mulCutoffLpL B p hη hη_cpt f + K f) ∧
      ‖K‖ ≤ (‖compLpComplex (p := p) hΦ‖ * KχV *
        ((multiIndicesLe N (2 * m)).card : ℝ) * (2 * C₀) *
          ‖boundaryChartPushLpL (p := p) hΨ hη hη_cpt‖) / μ := by
  let E_BH := boundaryChartPushLpL (p := p) hΨ hη hη_cpt
  let extUB : Lp ℂ p (volume.restrict ((U ⊓ B : Opens (Euc N)) : Set (Euc N))) →L[ℂ]
      Lp ℂ p (volume.restrict (B : Set (Euc N))) :=
    (extendByZeroLpₗᵢ ℂ volume (U ⊓ B).isOpen.measurableSet.nullMeasurableSet
      (inf_le_right : ((U ⊓ B : Opens (Euc N)) : Set (Euc N)) ⊆ B)).toContinuousLinearMap
  let Q : Lp ℂ p (volume.restrict (B : Set (Euc N))) →L[ℂ] dirichletDomainSubmodule volume B p m :=
    T_UBB.comp (P_Φ.comp (T_HVH.comp (R.comp E_BH)))
  let K : Lp ℂ p (volume.restrict (B : Set (Euc N))) →L[ℂ]
      Lp ℂ p (volume.restrict (B : Set (Euc N))) :=
    extUB.comp ((compLpComplex hΦ).comp ((restrictLpL (inf_le_right : V ⊓ H ≤ H)).comp
      ((ellipticCommutatorL H p b hb_H hχV_cd hχV_cpt).comp
        ((dirichletDomainSubmodule volume H p m).toSubmodule.subtypeL.comp (R.comp E_BH)))))
  refine ⟨Q, K, fun f ↦ ?_,
    boundaryChart_parametrix_norm_le hΦ b hb_H hχV_cd hχV_cpt hC₀ hKχV_nn hμ1 hKχV_le
      E_BH R hR_est⟩
  obtain ⟨hχVg, hmain_id⟩ := boundaryChart_push_pull_aux hΨΦ hΦ hΨ hη hη_cpt hχV_cd hχV_cpt
    hηχ hηW hχV_V f
  have hqB_ae : (ComplexWkp.toLp (Q f).val : Euc N → ℂ) =ᵐ[volume.restrict (B : Set (Euc N))]
      ((U ⊓ B : Opens (Euc N)) : Set (Euc N)).indicator
        (fun x ↦ (χ₁ x : ℂ) *
          ComplexWkp.toLp (complexWkpCompL hp hΦ (T_HVH (R (E_BH f))).val) x) := by
    simpa only [Q, ContinuousLinearMap.comp_apply, hP_Φ] using hT_UBB (P_Φ (T_HVH (R (E_BH f))))
  exact boundaryChart_parametrix_eq_aux hp hΦ hΨ hΨΦ hV₀_sub a b ha_B hb_H hab hη hη_cpt
    hχV_cd hχV_cpt hχW hχV_V₀ hχV_U hχ₁_one μ f (E_BH f) hχVg hmain_id
    (R (E_BH f)).val (T_HH (R (E_BH f))).val (T_HVH (R (E_BH f))).val (Q f).val
    (hT_HH (R (E_BH f))) (hT_HVH (R (E_BH f))) hqB_ae (hR_right (E_BH f))

private lemma boundaryChart_right_parametrix_generic {N m : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (U V B H : Opens (Euc N)) {Φ Ψ : Euc N → Euc N} {L₁ L₂ : ℝ}
    (hΦ_cd : ContDiffOn ℝ ∞ Φ U) (hΨ_cd : ContDiffOn ℝ ∞ Ψ V)
    (hΦ_maps : MapsTo Φ U V)
    (hΦΨ : RightInvOn Ψ Φ V) (hΨΦ : LeftInvOn Ψ Φ U)
    (hΦ : Wkp.IsChangeOfVariables (2 * m) (U ⊓ B) (V ⊓ H) Φ L₁ 1)
    (hΨ : Wkp.IsChangeOfVariables (2 * m) (V ⊓ H) (U ⊓ B) Ψ L₂ 1)
    {V₀ : Set (Euc N)} (hV₀_open : IsOpen V₀) (hV₀_sub : V₀ ⊆ (V : Set (Euc N)))
    (a b : MultiIndex N → Euc N → ℂ)
    (ha_B : ∀ α, MultiIndex.degree α ≤ 2 * m →
      MemLp (a α) ⊤ (volume.restrict (B : Set (Euc N))))
    (hb_H : ∀ α, MultiIndex.degree α ≤ 2 * m →
      MemLp (b α) ⊤ (volume.restrict (H : Set (Euc N))))
    (hab : ∀ α, MultiIndex.degree α ≤ 2 * m → ∀ y ∈ V₀ ∩ (H : Set (Euc N)),
      pushedEllipticCoeffs Φ Ψ m a α y = b α y)
    {η χ : Euc N → ℝ} (hη : ContDiff ℝ ∞ η) (hη_cpt : HasCompactSupport η)
    (hχ : ContDiff ℝ ∞ χ) (hχ_cpt : HasCompactSupport χ)
    (hηχ : tsupport η ⊆ interior (χ ⁻¹' {1}))
    (hχW : tsupport χ ⊆ (U : Set (Euc N)) ∩ Φ ⁻¹' V₀)
    {C₀ μ₁ : ℝ} (hC₀ : 0 ≤ C₀) (hμ₁ : 1 ≤ μ₁)
    (hR : ∀ {μ : ℝ}, μ₁ ≤ μ →
      ∃ R : Lp ℂ p (volume.restrict (H : Set (Euc N))) →L[ℂ] dirichletDomainSubmodule volume H p m,
        (∀ f, ellipticOpLpL H p m b hb_H (R f).val +
            ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp (R f).val =
          f) ∧
        (∀ (α : MultiIndex N) (hα : MultiIndex.degree α ≤ 2 * m) (f),
          μ ^ (2 * m - MultiIndex.degree α) * ‖weakMultiDeriv α hα (R f).val‖ ≤ (2 * C₀) * ‖f‖)) :
    ∃ C_K : ℝ, 0 ≤ C_K ∧ ∀ {μ : ℝ}, μ₁ ≤ μ →
      ∃ (Q : Lp ℂ p (volume.restrict (B : Set (Euc N))) →L[ℂ]
          dirichletDomainSubmodule volume B p m)
        (K : Lp ℂ p (volume.restrict (B : Set (Euc N))) →L[ℂ]
          Lp ℂ p (volume.restrict (B : Set (Euc N)))),
        (∀ f, ellipticOpLpL B p m a ha_B (Q f).val +
            ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp (Q f).val =
          mulCutoffLpL B p hη hη_cpt f + K f) ∧
        ‖K‖ ≤ C_K / μ := by
  have hW_open : IsOpen ((U : Set (Euc N)) ∩ Φ ⁻¹' V₀) :=
    hΦ_cd.continuousOn.isOpen_inter_preimage U.isOpen hV₀_open
  have hηW : tsupport η ⊆ (U : Set (Euc N)) ∩ Φ ⁻¹' V₀ :=
    hηχ.trans ((interior_subset.trans fun x hx ↦ subset_tsupport χ (by
      rw [Set.mem_preimage, Set.mem_singleton_iff] at hx; simp [hx])).trans hχW)
  have hχV_ex := exists_pushed_cutoff hΦ_cd.continuousOn hΨ_cd hΦ_maps hΦΨ hΨΦ hχ hχ_cpt
    Set.inter_subset_left hχW
  have hχV_sp := Classical.choose_spec hχV_ex
  have hχV_V₀ : tsupport (Classical.choose hχV_ex) ⊆ V₀ :=
    hχV_sp.2.2.1.trans (by rintro _ ⟨x, hx, rfl⟩; exact (hχW hx).2)
  have hχV_Vsub : tsupport (Classical.choose hχV_ex) ⊆ (V : Set (Euc N)) :=
    hχV_V₀.trans hV₀_sub
  have hχ₁_ex := hχ_cpt.isCompact.exists_contDiff_cutoff hW_open hχW
  have hχ₁_sp := Classical.choose_spec hχ₁_ex
  have hTHH_ex := exists_mulCutoffDirichletL (U := H) (V := H) (p := p) (m := m)
    hχV_sp.1 hχV_sp.2.1 Set.inter_subset_left Set.inter_subset_left
  have hTHVH_ex := exists_mulCutoffDirichletL (U := H) (V := V ⊓ H) (p := p) (m := m)
    hχV_sp.1 hχV_sp.2.1 (fun y ⟨hyH, hyK⟩ ↦ ⟨hχV_Vsub hyK, hyH⟩) (fun y ⟨hyVH, _⟩ ↦ hyVH.2)
  have hPΦ_ex := exists_complexWkpCompL_dirichletL (m := m) (p := p) hp hΦ
    (hΦ_cd.mono Set.inter_subset_left) (hΨ_cd.continuousOn.mono Set.inter_subset_left)
    hΨ.mapsTo (hΨΦ.mono Set.inter_subset_left)
  have hTUBB_ex := exists_mulCutoffDirichletL (U := U ⊓ B) (V := B) (p := p) (m := m)
    hχ₁_sp.1 hχ₁_sp.2.2.2.1 (fun x ⟨hxUB, _⟩ ↦ hxUB.2)
    (fun x ⟨hxB, hxK⟩ ↦ ⟨(hχ₁_sp.2.2.2.2 hxK).1, hxB⟩)
  have hKχV_ex := norm_ellipticCommutatorL_le H p b hb_H hχV_sp.1 hχV_sp.2.1
  have hKχV_sp := Classical.choose_spec hKχV_ex
  refine ⟨‖compLpComplex (p := p) hΦ‖ * Classical.choose hKχV_ex *
      ((multiIndicesLe N (2 * m)).card : ℝ) * (2 * C₀) *
      ‖boundaryChartPushLpL (p := p) hΨ hη hη_cpt‖,
    by have := hKχV_sp.1; positivity, fun {μ} hμ ↦ ?_⟩
  have hμ1 : 1 ≤ μ := hμ₁.trans hμ
  have hR_ex := hR hμ
  have hR_sp := Classical.choose_spec hR_ex
  exact boundaryChart_right_parametrix_at_mu hp hΨΦ hΦ hΨ hV₀_sub a b ha_B hb_H hab hη hη_cpt
    hχV_sp.1 hχV_sp.2.1 hηχ hχW hηW hχV_V₀ hχV_sp.2.2.2.1 hχV_sp.2.2.2.2 hχ₁_sp.2.2.1
    (Classical.choose hTHH_ex) (Classical.choose_spec hTHH_ex)
    (Classical.choose hTHVH_ex) (Classical.choose_spec hTHVH_ex)
    (Classical.choose hPΦ_ex) (Classical.choose_spec hPΦ_ex)
    (Classical.choose hTUBB_ex) (Classical.choose_spec hTUBB_ex)
    hC₀ hKχV_sp.1 hμ1 (hKχV_sp.2 hμ1) (Classical.choose hR_ex) hR_sp.1 hR_sp.2

private lemma boundaryChart_restrict_uUB_aux {N m : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {U B : Opens (Euc N)}
    (a : MultiIndex N → Euc N → ℂ)
    (ha_B : ∀ α, MultiIndex.degree α ≤ 2 * m →
      MemLp (a α) ⊤ (volume.restrict (B : Set (Euc N))))
    {η χ : Euc N → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχ_cpt : HasCompactSupport χ)
    (hηχ : tsupport η ⊆ interior (χ ⁻¹' {1}))
    (hχU : tsupport χ ⊆ (U : Set (Euc N)))
    (μ : ℝ) (u u_η : dirichletDomainSubmodule volume B p m)
    (hu_η : (ComplexWkp.toLp u_η.val : Euc N → ℂ) =ᵐ[volume.restrict (B : Set (Euc N))]
      (fun x ↦ (η x : ℂ) * ComplexWkp.toLp u.val x)) :
    let UB : Opens (Euc N) := U ⊓ B
    let uUB : ComplexWkp volume UB p (2 * m) :=
      ComplexWkp.restrictL (inf_le_right : UB ≤ B) (2 * m) u_η.val
    let ha_UB : ∀ α, MultiIndex.degree α ≤ 2 * m →
        MemLp (a α) ⊤ (volume.restrict (UB : Set (Euc N))) :=
      fun α hα ↦ (ha_B α hα).mono_measure
        (Measure.restrict_mono (inf_le_right : (UB : Set (Euc N)) ⊆ B) le_rfl)
    uUB ∈ dirichletDomainSubmodule volume UB p m ∧
    (∀ᵐ x ∂volume.restrict (UB : Set (Euc N)), x ∉ tsupport η → ComplexWkp.toLp uUB x = 0) ∧
    (∀ α (hα : MultiIndex.degree α ≤ 2 * m),
      ‖weakMultiDeriv α hα uUB‖ = ‖weakMultiDeriv α hα u_η.val‖) ∧
    ‖ellipticOpLpL B p m a ha_B u_η.val + ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp u_η.val‖ =
      ‖ellipticOpLpL UB p m a ha_UB uUB + ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp uUB‖ := by
  intro UB uUB ha_UB
  have hηU : tsupport η ⊆ (U : Set (Euc N)) :=
    hηχ.trans ((interior_subset.trans fun x hx ↦ subset_tsupport χ (by
      rw [Set.mem_preimage, Set.mem_singleton_iff] at hx; simp [hx])).trans hχU)
  have huη_supp : ∀ᵐ x ∂volume.restrict (B : Set (Euc N)),
      x ∉ tsupport η → ComplexWkp.toLp u_η.val x = 0 :=
    hu_η.mono fun x hx hnot ↦ by
      rw [hx]
      dsimp only
      rw [image_eq_zero_of_notMem_tsupport hnot, Complex.ofReal_zero, zero_mul]
  have huUB_dir : uUB ∈ dirichletDomainSubmodule volume UB p m := by
    obtain ⟨w, hw_dir, hw_ae⟩ := exists_mem_dirichletDomainSubmodule_toLp_ae_eq_indicator_mul
      (μ := volume) (U := B) (V := UB) (p := p) hχ hχ_cpt
      (fun x ⟨hxB, hxK⟩ ↦ ⟨hχU hxK, hxB⟩) (fun x ⟨hxUB, _⟩ ↦ hxUB.2) u_η.property
    have hEq : uUB = w := ComplexWkp.toLp_injective (Lp.ext (by
      filter_upwards [ComplexWkp.toLp_restrictL_ae (inf_le_right : UB ≤ B) (2 * m) u_η.val,
        hw_ae, ae_restrict_of_ae_restrict_of_subset (inf_le_right : (UB : Set (Euc N)) ⊆ B) hu_η,
        ae_restrict_mem UB.isOpen.measurableSet] with x h1 h2 h3 hxUB
      rw [h1, h2, Set.indicator_of_mem hxUB.2, h3]
      by_cases hη0 : η x = 0
      · simp only [hη0, Complex.ofReal_zero, zero_mul, mul_zero]
      · have hχ1 : χ x = 1 := interior_subset (hηχ (subset_tsupport η hη0))
        simp only [hχ1, Complex.ofReal_one, one_mul]))
    rwa [hEq]
  have huUB_supp : ∀ᵐ x ∂volume.restrict (UB : Set (Euc N)),
      x ∉ tsupport η → ComplexWkp.toLp uUB x = 0 := by
    filter_upwards [ComplexWkp.toLp_restrictL_ae (inf_le_right : UB ≤ B) (2 * m) u_η.val,
      ae_restrict_of_ae_restrict_of_subset (inf_le_right : (UB : Set (Euc N)) ⊆ B) huη_supp]
      with x h1 h2 hnot
    rw [h1, h2 hnot]
  have huη_ind : (ComplexWkp.toLp u_η.val : Euc N → ℂ) =ᵐ[volume.restrict (B : Set (Euc N))]
      (UB : Set (Euc N)).indicator (ComplexWkp.toLp uUB) := by
    have hUB_ae : ∀ᵐ x ∂volume.restrict (B : Set (Euc N)),
        x ∈ (UB : Set (Euc N)) → ComplexWkp.toLp uUB x = ComplexWkp.toLp u_η.val x :=
      ae_restrict_of_ae ((ae_restrict_iff' UB.isOpen.measurableSet).1
        (ComplexWkp.toLp_restrictL_ae (inf_le_right : UB ≤ B) (2 * m) u_η.val))
    filter_upwards [huη_supp, hUB_ae, ae_restrict_mem B.isOpen.measurableSet] with x h1 h2 hxB
    by_cases hxUB : x ∈ (UB : Set (Euc N))
    · rw [Set.indicator_of_mem hxUB, h2 hxUB]
    · rw [Set.indicator_of_notMem hxUB]
      exact h1 fun hmem ↦ hxUB ⟨hηU hmem, hxB⟩
  obtain ⟨hderiv, hshift⟩ := norm_shifted_ellipticOpLpL_eq_of_support_subset
    (W := UB) (U := UB) (V := B) le_rfl (inf_le_right : UB ≤ B) (inf_le_right : UB ≤ B)
    a a ha_UB ha_B (fun _ _ _ _ ↦ rfl) (isClosed_tsupport η)
    Set.inter_subset_left (fun x ⟨hxB, hxK⟩ ↦ ⟨hηU hxK, hxB⟩) μ huUB_supp huη_ind
  exact ⟨huUB_dir, huUB_supp, hderiv, hshift⟩

private lemma boundaryChart_push_shifted_norm_le {N m : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {U V B H : Opens (Euc N)} {Φ Ψ : Euc N → Euc N} {L₁ L₂ : ℝ}
    (hΦΨ : RightInvOn Ψ Φ V) (hΨΦ : LeftInvOn Ψ Φ U)
    (hΦ : Wkp.IsChangeOfVariables (2 * m) (U ⊓ B) (V ⊓ H) Φ L₁ 1)
    (hΨ : Wkp.IsChangeOfVariables (2 * m) (V ⊓ H) (U ⊓ B) Ψ L₂ 1)
    (a : MultiIndex N → Euc N → ℂ)
    (ha_UB : ∀ α, MultiIndex.degree α ≤ 2 * m →
      MemLp (a α) ⊤ (volume.restrict ((U ⊓ B : Opens (Euc N)) : Set (Euc N))))
    (μ : ℝ) (uUB : ComplexWkp volume (U ⊓ B) p (2 * m)) :
    let vVH : ComplexWkp volume (V ⊓ H) p (2 * m) := complexWkpCompL hp hΨ uUB
    ‖ellipticOpLpL (V ⊓ H) p m (pushedEllipticCoeffs Φ Ψ m a)
        (memLp_top_pushedEllipticCoeffs hΦ hΨ ha_UB) vVH +
        ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp vVH‖ ≤
      ‖compLpComplex (p := p) hΨ‖ *
        ‖ellipticOpLpL (U ⊓ B) p m a ha_UB uUB + ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp uUB‖ := by
  intro vVH
  let aPush := pushedEllipticCoeffs Φ Ψ m a
  let haPush := memLp_top_pushedEllipticCoeffs hΦ hΨ ha_UB
  have huUB_eq_comp : complexWkpCompL hp hΦ vVH = uUB := by
    rw [complexWkpCompL_eq_iff]
    filter_upwards [hΦ.ae_comp (toLp_complexWkpCompL_ae hp hΨ uUB),
      ae_restrict_mem (U ⊓ B).isOpen.measurableSet] with x h1 hxUB
    rw [h1, hΨΦ hxUB.1]
  have hpush_ae := ellipticOpLpL_complexWkpCompL_ae hp hΦ hΨ
    (hΨΦ.mono Set.inter_subset_left) ha_UB vVH
  rw [huUB_eq_comp] at hpush_ae
  have heq : ellipticOpLpL (V ⊓ H) p m aPush haPush vVH +
        ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp vVH =
      compLpComplex hΨ
        (ellipticOpLpL (U ⊓ B) p m a ha_UB uUB + ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp uUB) := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_add (ellipticOpLpL (V ⊓ H) p m aPush haPush vVH)
        (((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp vVH),
      Lp.coeFn_smul ((μ : ℂ) ^ (2 * m)) (ComplexWkp.toLp vVH),
      compLpComplex_ae hΨ (ellipticOpLpL (U ⊓ B) p m a ha_UB uUB +
        ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp uUB),
      hΨ.ae_comp (Lp.coeFn_add (ellipticOpLpL (U ⊓ B) p m a ha_UB uUB)
        (((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp uUB)),
      hΨ.ae_comp hpush_ae,
      hΨ.ae_comp (Lp.coeFn_smul ((μ : ℂ) ^ (2 * m)) (ComplexWkp.toLp uUB)),
      toLp_complexWkpCompL_ae hp hΨ uUB,
      ae_restrict_mem (V ⊓ H).isOpen.measurableSet]
      with y h1 h2 h3 h4 h5 h6 h7 hyVH
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, h3, h4, Pi.add_apply,
      h5, hΦΨ hyVH.1, h6, Pi.smul_apply, smul_eq_mul, h7]
  rw [heq]
  exact ContinuousLinearMap.le_opNorm _ _

private lemma boundaryChart_apriori_generic {N m : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (U V B H : Opens (Euc N)) {Φ Ψ : Euc N → Euc N} {L₁ L₂ : ℝ}
    (hΦ_cd : ContDiffOn ℝ ∞ Φ U) (hΨ_cd : ContDiffOn ℝ ∞ Ψ V)
    (hΦΨ : RightInvOn Ψ Φ V) (hΨΦ : LeftInvOn Ψ Φ U)
    (hΦ : Wkp.IsChangeOfVariables (2 * m) (U ⊓ B) (V ⊓ H) Φ L₁ 1)
    (hΨ : Wkp.IsChangeOfVariables (2 * m) (V ⊓ H) (U ⊓ B) Ψ L₂ 1)
    {V₀ : Set (Euc N)} (hV₀_open : IsOpen V₀) (hV₀_sub : V₀ ⊆ (V : Set (Euc N)))
    (a b : MultiIndex N → Euc N → ℂ)
    (ha_B : ∀ α, MultiIndex.degree α ≤ 2 * m →
      MemLp (a α) ⊤ (volume.restrict (B : Set (Euc N))))
    (hb_H : ∀ α, MultiIndex.degree α ≤ 2 * m →
      MemLp (b α) ⊤ (volume.restrict (H : Set (Euc N))))
    (hab : ∀ α, MultiIndex.degree α ≤ 2 * m → ∀ y ∈ V₀ ∩ (H : Set (Euc N)),
      pushedEllipticCoeffs Φ Ψ m a α y = b α y)
    {η χ : Euc N → ℝ} (hη_cpt : HasCompactSupport η)
    (hη : ContDiff ℝ ∞ η)
    (hχ : ContDiff ℝ ∞ χ) (hχ_cpt : HasCompactSupport χ)
    (hηχ : tsupport η ⊆ interior (χ ⁻¹' {1}))
    (hχW : tsupport χ ⊆ (U : Set (Euc N)) ∩ Φ ⁻¹' V₀)
    {C₀ μ : ℝ} (hC₀ : 0 ≤ C₀)
    {C_Φ Kη : ℝ} (hCΦ_nn : 0 ≤ C_Φ)
    (hchain : ∀ v : ComplexWkp volume (V ⊓ H) p (2 * m),
      ∑ β ∈ (multiIndicesLe N (2 * m)).attach,
        μ ^ (2 * m - MultiIndex.degree β.val) *
          ‖weakMultiDeriv β.val (mem_multiIndicesLe.1 β.property) (complexWkpCompL hp hΦ v)‖ ≤
      C_Φ * ∑ γ ∈ (multiIndicesLe N (2 * m)).attach,
        μ ^ (2 * m - MultiIndex.degree γ.val) *
          ‖weakMultiDeriv γ.val (mem_multiIndicesLe.1 γ.property) v‖)
    (hKη : ∀ u u_η : ComplexWkp volume B p (2 * m),
      (ComplexWkp.toLp u_η : Euc N → ℂ) =ᵐ[volume.restrict (B : Set (Euc N))]
        (fun x ↦ (η x : ℂ) * ComplexWkp.toLp u x) →
      ‖ellipticOpLpL B p m a ha_B u_η + ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp u_η‖ ≤
        ‖mulCutoffLpL B p hη hη_cpt‖ *
            ‖ellipticOpLpL B p m a ha_B u + ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp u‖ +
          (Kη / μ) * ∑ γ ∈ (multiIndicesLe N (2 * m)).attach,
            μ ^ (2 * m - MultiIndex.degree γ.val) *
              ‖weakMultiDeriv γ.val (mem_multiIndicesLe.1 γ.property) u‖)
    (R : Lp ℂ p (volume.restrict (H : Set (Euc N))) →L[ℂ] dirichletDomainSubmodule volume H p m)
    (hR_left : ∀ v : dirichletDomainSubmodule volume H p m,
      R (ellipticOpLpL H p m b hb_H v.val + ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp v.val) = v)
    (hR_est : ∀ (α : MultiIndex N) (hα : MultiIndex.degree α ≤ 2 * m) (f),
      μ ^ (2 * m - MultiIndex.degree α) * ‖weakMultiDeriv α hα (R f).val‖ ≤ (2 * C₀) * ‖f‖)
    (u u_η : dirichletDomainSubmodule volume B p m)
    (hu_η : (ComplexWkp.toLp u_η.val : Euc N → ℂ) =ᵐ[volume.restrict (B : Set (Euc N))]
      (fun x ↦ (η x : ℂ) * ComplexWkp.toLp u.val x)) :
    ∑ γ ∈ (multiIndicesLe N (2 * m)).attach,
      μ ^ (2 * m - MultiIndex.degree γ.val) *
        ‖weakMultiDeriv γ.val (mem_multiIndicesLe.1 γ.property) u_η.val‖ ≤
    (C_Φ * ((multiIndicesLe N (2 * m)).card : ℝ) * (2 * C₀) *
      ‖compLpComplex (p := p) hΨ‖ * ‖mulCutoffLpL B p hη hη_cpt‖) *
        ‖ellipticOpLpL B p m a ha_B u.val + ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp u.val‖ +
    ((C_Φ * ((multiIndicesLe N (2 * m)).card : ℝ) * (2 * C₀) *
      ‖compLpComplex (p := p) hΨ‖ * Kη) / μ) *
      ∑ γ ∈ (multiIndicesLe N (2 * m)).attach,
        μ ^ (2 * m - MultiIndex.degree γ.val) *
          ‖weakMultiDeriv γ.val (mem_multiIndicesLe.1 γ.property) u.val‖ := by
  let UB : Opens (Euc N) := U ⊓ B
  let VH : Opens (Euc N) := V ⊓ H
  let V₀H : Opens (Euc N) := ⟨V₀ ∩ (H : Set (Euc N)), hV₀_open.inter H.isOpen⟩
  have hηW : tsupport η ⊆ (U : Set (Euc N)) ∩ Φ ⁻¹' V₀ :=
    hηχ.trans ((interior_subset.trans fun x hx ↦ subset_tsupport χ (by
      rw [Set.mem_preimage, Set.mem_singleton_iff] at hx; simp [hx])).trans hχW)
  obtain ⟨huUB_dir, huUB_supp, hderiv_B_UB, hshift_B_UB⟩ :=
    boundaryChart_restrict_uUB_aux a ha_B hχ hχ_cpt hηχ (hχW.trans Set.inter_subset_left) μ
      u u_η hu_η
  let uUB : ComplexWkp volume UB p (2 * m) :=
    ComplexWkp.restrictL (inf_le_right : UB ≤ B) (2 * m) u_η.val
  let ha_UB : ∀ α, MultiIndex.degree α ≤ 2 * m →
      MemLp (a α) ⊤ (volume.restrict (UB : Set (Euc N))) :=
    fun α hα ↦ (ha_B α hα).mono_measure
      (Measure.restrict_mono (inf_le_right : (UB : Set (Euc N)) ⊆ B) le_rfl)
  let vVH : ComplexWkp volume VH p (2 * m) := complexWkpCompL hp hΨ uUB
  have hvVH_dir : vVH ∈ dirichletDomainSubmodule volume VH p m :=
    complexWkpCompL_mem_dirichletDomainSubmodule hp hΨ (hΨ_cd.mono Set.inter_subset_left)
      (hΦ_cd.continuousOn.mono Set.inter_subset_left) hΦ.mapsTo
      (hΦΨ.mono Set.inter_subset_left) huUB_dir
  have huUB_eq_comp : complexWkpCompL hp hΦ vVH = uUB := by
    rw [complexWkpCompL_eq_iff]
    filter_upwards [hΦ.ae_comp (toLp_complexWkpCompL_ae hp hΨ uUB),
      ae_restrict_mem UB.isOpen.measurableSet] with x h1 hxUB
    rw [h1, hΨΦ hxUB.1]
  let KV : Set (Euc N) := Φ '' tsupport η
  have hKV_cpt : IsCompact KV :=
    hη_cpt.isCompact.image_of_continuousOn
      (hΦ_cd.continuousOn.mono (hηW.trans Set.inter_subset_left))
  have hKV_V₀ : KV ⊆ V₀ := by rintro _ ⟨x, hx, rfl⟩; exact (hηW hx).2
  have hvVH_supp : ∀ᵐ y ∂volume.restrict (VH : Set (Euc N)),
      y ∉ KV → ComplexWkp.toLp vVH y = 0 := by
    filter_upwards [toLp_complexWkpCompL_ae hp hΨ uUB, hΨ.ae_comp huUB_supp,
      ae_restrict_mem VH.isOpen.measurableSet] with y h1 h2 hyVH hnot
    rw [h1]
    exact h2 fun hmem ↦ hnot ⟨Ψ y, hmem, hΦΨ hyVH.1⟩
  obtain ⟨vH_raw, hvH_ind⟩ := exists_complexWkp_toLp_ae_eq_indicator_of_isClosed
    (U := VH) (V := H) hKV_cpt.isClosed (fun y ⟨hyH, hyK⟩ ↦ ⟨hV₀_sub (hKV_V₀ hyK), hyH⟩)
    (2 * m) vVH hvVH_supp
  let vH : dirichletDomainSubmodule volume H p m :=
    ⟨vH_raw, mem_dirichletDomainSubmodule_of_toLp_ae_eq_indicator_le (inf_le_right : VH ≤ H)
      hvVH_dir hvH_ind⟩
  let aPush := pushedEllipticCoeffs Φ Ψ m a
  let haPush := memLp_top_pushedEllipticCoeffs hΦ hΨ ha_UB
  obtain ⟨hderiv_VH_H, hshift_VH_H⟩ := norm_shifted_ellipticOpLpL_eq_of_support_subset
    (W := V₀H) (U := VH) (V := H) (fun y ⟨hyV₀, hyH⟩ ↦ ⟨hV₀_sub hyV₀, hyH⟩)
    Set.inter_subset_right (inf_le_right : VH ≤ H) aPush b haPush hb_H hab
    hKV_cpt.isClosed (fun y ⟨hyVH, hyK⟩ ↦ ⟨hKV_V₀ hyK, hyVH.2⟩)
    (fun y ⟨hyH, hyK⟩ ↦ ⟨hKV_V₀ hyK, hyH⟩) μ hvVH_supp hvH_ind
  have hnorm_push_le := boundaryChart_push_shifted_norm_le hp hΦΨ hΨΦ hΦ hΨ a ha_UB μ uUB
  have hsum_H : ∑ γ ∈ (multiIndicesLe N (2 * m)).attach,
      μ ^ (2 * m - MultiIndex.degree γ.val) *
        ‖weakMultiDeriv γ.val (mem_multiIndicesLe.1 γ.property) vH.val‖ ≤
      ((multiIndicesLe N (2 * m)).card : ℝ) *
        ((2 * C₀) * ‖ellipticOpLpL H p m b hb_H vH.val +
          ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp vH.val‖) := by
    have hcard := Finset.sum_le_card_nsmul (multiIndicesLe N (2 * m)).attach
      (fun γ ↦ μ ^ (2 * m - MultiIndex.degree γ.val) *
        ‖weakMultiDeriv γ.val (mem_multiIndicesLe.1 γ.property) vH.val‖)
      ((2 * C₀) * ‖ellipticOpLpL H p m b hb_H vH.val +
          ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp vH.val‖)
      fun γ _ ↦ by
        have h1 := hR_est γ.val (mem_multiIndicesLe.1 γ.property)
          (ellipticOpLpL H p m b hb_H vH.val + ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp vH.val)
        rwa [hR_left vH] at h1
    simpa only [Finset.card_attach, nsmul_eq_mul] using hcard
  have hsum_B_eq : ∑ γ ∈ (multiIndicesLe N (2 * m)).attach,
      μ ^ (2 * m - MultiIndex.degree γ.val) *
        ‖weakMultiDeriv γ.val (mem_multiIndicesLe.1 γ.property) u_η.val‖ =
      ∑ γ ∈ (multiIndicesLe N (2 * m)).attach,
        μ ^ (2 * m - MultiIndex.degree γ.val) *
          ‖weakMultiDeriv γ.val (mem_multiIndicesLe.1 γ.property) (complexWkpCompL hp hΦ vVH)‖ :=
    Finset.sum_congr rfl fun γ _ ↦ by rw [huUB_eq_comp, hderiv_B_UB γ.val
        (mem_multiIndicesLe.1 γ.property)]
  have hsum_VH_eq : ∑ γ ∈ (multiIndicesLe N (2 * m)).attach,
      μ ^ (2 * m - MultiIndex.degree γ.val) *
        ‖weakMultiDeriv γ.val (mem_multiIndicesLe.1 γ.property) vVH‖ =
      ∑ γ ∈ (multiIndicesLe N (2 * m)).attach,
        μ ^ (2 * m - MultiIndex.degree γ.val) *
          ‖weakMultiDeriv γ.val (mem_multiIndicesLe.1 γ.property) vH.val‖ :=
    Finset.sum_congr rfl fun γ _ ↦ by rw [hderiv_VH_H γ.val (mem_multiIndicesLe.1 γ.property)]
  calc ∑ γ ∈ (multiIndicesLe N (2 * m)).attach,
        μ ^ (2 * m - MultiIndex.degree γ.val) *
          ‖weakMultiDeriv γ.val (mem_multiIndicesLe.1 γ.property) u_η.val‖
      = ∑ γ ∈ (multiIndicesLe N (2 * m)).attach,
          μ ^ (2 * m - MultiIndex.degree γ.val) *
            ‖weakMultiDeriv γ.val (mem_multiIndicesLe.1 γ.property)
                (complexWkpCompL hp hΦ vVH)‖ := hsum_B_eq
    _ ≤ C_Φ * ∑ γ ∈ (multiIndicesLe N (2 * m)).attach,
          μ ^ (2 * m - MultiIndex.degree γ.val) *
            ‖weakMultiDeriv γ.val (mem_multiIndicesLe.1 γ.property) vVH‖ := hchain vVH
    _ = C_Φ * ∑ γ ∈ (multiIndicesLe N (2 * m)).attach,
          μ ^ (2 * m - MultiIndex.degree γ.val) *
            ‖weakMultiDeriv γ.val (mem_multiIndicesLe.1 γ.property) vH.val‖ := by rw [hsum_VH_eq]
    _ ≤ C_Φ * (((multiIndicesLe N (2 * m)).card : ℝ) *
          ((2 * C₀) * ‖ellipticOpLpL H p m b hb_H vH.val +
            ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp vH.val‖)) :=
        mul_le_mul_of_nonneg_left hsum_H hCΦ_nn
    _ = C_Φ * (((multiIndicesLe N (2 * m)).card : ℝ) *
          ((2 * C₀) * ‖ellipticOpLpL VH p m aPush haPush vVH +
            ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp vVH‖)) := by rw [hshift_VH_H]
    _ ≤ C_Φ * (((multiIndicesLe N (2 * m)).card : ℝ) *
          ((2 * C₀) * (‖compLpComplex (p := p) hΨ‖ *
            ‖ellipticOpLpL UB p m a ha_UB uUB + ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp uUB‖))) := by
        gcongr
    _ = C_Φ * (((multiIndicesLe N (2 * m)).card : ℝ) *
          ((2 * C₀) * (‖compLpComplex (p := p) hΨ‖ *
            ‖ellipticOpLpL B p m a ha_B u_η.val +
              ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp u_η.val‖))) := by
        rw [hshift_B_UB]
    _ ≤ C_Φ * (((multiIndicesLe N (2 * m)).card : ℝ) *
          ((2 * C₀) * (‖compLpComplex (p := p) hΨ‖ *
            (‖mulCutoffLpL B p hη hη_cpt‖ *
                ‖ellipticOpLpL B p m a ha_B u.val + ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp u.val‖ +
              (Kη / μ) * ∑ γ ∈ (multiIndicesLe N (2 * m)).attach,
                μ ^ (2 * m - MultiIndex.degree γ.val) *
                  ‖weakMultiDeriv γ.val (mem_multiIndicesLe.1 γ.property) u.val‖)))) := by
        have h := hKη u.val u_η.val hu_η
        gcongr
    _ = (C_Φ * ((multiIndicesLe N (2 * m)).card : ℝ) * (2 * C₀) *
          ‖compLpComplex (p := p) hΨ‖ * ‖mulCutoffLpL B p hη hη_cpt‖) *
          ‖ellipticOpLpL B p m a ha_B u.val + ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp u.val‖ +
        ((C_Φ * ((multiIndicesLe N (2 * m)).card : ℝ) * (2 * C₀) *
          ‖compLpComplex (p := p) hΨ‖ * Kη) / μ) *
          ∑ γ ∈ (multiIndicesLe N (2 * m)).attach,
            μ ^ (2 * m - MultiIndex.degree γ.val) *
              ‖weakMultiDeriv γ.val (mem_multiIndicesLe.1 γ.property) u.val‖ := by ring

end GenericChartTransfer

/-! ### 2. Boundary Flattening Chart Parametrix and A Priori Estimate on the Unit Ball -/

section BoundaryChart

/-- The upper half-space open sets `upperHalfSpace d` and `halfSpaceOpen d` coincide. -/
theorem upperHalfSpace_eq_halfSpaceOpen (d : ℕ) : upperHalfSpace d = halfSpaceOpen d :=
  Opens.ext (Set.ext fun _ ↦ mem_upperHalfSpace_iff.trans mem_halfSpaceOpen_iff.symm)

private lemma mapsTo_boundaryChart_closedHalf {d : ℕ} {p₀ : Euc (d + 1)}
    (ch : BallBoundaryChart d p₀) :
    MapsTo ch.Ψ {y ∈ (ch.V : Set (Euc (d + 1))) | 0 ≤ y (Fin.last d)}
      ((ch.U : Set (Euc (d + 1))) ∩ Metric.closedBall (0 : Euc (d + 1)) 1) := by
  intro y ⟨hyV, hy_nn⟩
  refine ⟨ch.mapsTo_Ψ hyV, ?_⟩
  let eL : Euc (d + 1) := EuclideanSpace.single (Fin.last d) 1
  let yn : ℕ → Euc (d + 1) := fun n ↦ y + (((n : ℝ) + 1)⁻¹) • eL
  have hyn_tend : Tendsto yn atTop (𝓝 y) := by
    have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) := by
      simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa [yn] using tendsto_const_nhds.add (h0.smul_const eL)
  have hyn_V : ∀ᶠ n in atTop, yn n ∈ (ch.V : Set (Euc (d + 1))) :=
    hyn_tend.eventually (ch.V.isOpen.mem_nhds hyV)
  have hyn_ball : ∀ᶠ n in atTop, ch.Ψ (yn n) ∈ Metric.closedBall (0 : Euc (d + 1)) 1 := by
    filter_upwards [hyn_V] with n hnV
    have hpos : 0 < yn n (Fin.last d) := by
      have hval : yn n (Fin.last d) = y (Fin.last d) + ((n : ℝ) + 1)⁻¹ := by
        simp [yn, eL, PiLp.add_apply, PiLp.smul_apply]
      rw [hval]
      positivity
    have hΦ_mem : ch.Φ (ch.Ψ (yn n)) ∈ (upperHalfSpace d : Set (Euc (d + 1))) := by
      rw [ch.rightInvOn hnV, mem_upperHalfSpace_iff]
      exact hpos
    exact Metric.ball_subset_closedBall
      ((ch.maps_ball_iff (ch.Ψ (yn n)) (ch.mapsTo_Ψ hnV)).2 hΦ_mem)
  have hΨ_tend : Tendsto (fun n ↦ ch.Ψ (yn n)) atTop (𝓝 (ch.Ψ y)) :=
    ((ch.contDiffOn_Ψ.continuousOn).continuousAt (ch.V.isOpen.mem_nhds hyV)).tendsto.comp hyn_tend
  exact Metric.isClosed_closedBall.mem_of_tendsto hΨ_tend hyn_ball

private lemma isStronglyEllipticConst_pushed_at_zero {d m : ℕ} {p₀ : Euc (d + 1)} (hp₀ : ‖p₀‖ = 1)
    (ch : BallBoundaryChart d p₀)
    (a : MultiIndex (d + 1) → Euc (d + 1) → ℂ)
    (ha_cont : ∀ α : MultiIndex (d + 1), MultiIndex.degree α = 2 * m →
      ContinuousOn (a α) (Metric.closedBall (0 : Euc (d + 1)) 1))
    (hell : IsStronglyEllipticOn (Metric.ball (0 : Euc (d + 1)) 1) m a) :
    IsStronglyEllipticConst m (fun α ↦ pushedEllipticCoeffs ch.Φ ch.Ψ m a α 0) := by
  have hell_cl := isStronglyEllipticOn_closedBall_of_ball ha_cont hell
  have hΨ0 : ch.Ψ 0 = p₀ := by rw [← ch.Φ_p₀, ch.leftInvOn ch.p₀_mem_U]
  have hp₀_cl : p₀ ∈ Metric.closedBall (0 : Euc (d + 1)) 1 := by
    simp [Metric.mem_closedBall, dist_zero_right, hp₀]
  obtain ⟨LΨ, hΨ_cov⟩ := ch.isChangeOfVariables_Ψ 1
  have hMpos : 0 < max 1 LΨ := zero_lt_one.trans_le (le_max_left 1 LΨ)
  have hcomp_id : (fderiv ℝ ch.Φ (ch.Ψ 0)).comp (fderiv ℝ ch.Ψ 0) =
      ContinuousLinearMap.id ℝ (Euc (d + 1)) := by
    have hΦ_diff : DifferentiableAt ℝ ch.Φ (ch.Ψ 0) :=
      (ch.contDiffOn_Φ.differentiableOn (by simp)).differentiableAt
        (ch.U.isOpen.mem_nhds (ch.mapsTo_Ψ ch.zero_mem_V))
    have hΨ_diff : DifferentiableAt ℝ ch.Ψ 0 :=
      (ch.contDiffOn_Ψ.differentiableOn (by simp)).differentiableAt
        (ch.V.isOpen.mem_nhds ch.zero_mem_V)
    exact ((hΦ_diff.hasFDerivAt.comp 0 hΨ_diff.hasFDerivAt).congr_of_eventuallyEq
      (by
        filter_upwards [ch.V.isOpen.mem_nhds ch.zero_mem_V] with z hz
        exact (ch.rightInvOn hz).symm)).unique (hasFDerivAt_id 0)
  have hadj : (fderiv ℝ ch.Ψ 0).adjoint.comp (fderiv ℝ ch.Φ (ch.Ψ 0)).adjoint =
      ContinuousLinearMap.id ℝ (Euc (d + 1)) := by
    rw [← ContinuousLinearMap.adjoint_comp, hcomp_id, ContinuousLinearMap.adjoint_id]
  have hΨn : ‖fderiv ℝ ch.Ψ 0‖ ≤ max 1 LΨ := by
    have hle := hΨ_cov.norm_iteratedFDeriv_le 1 le_rfl le_rfl 0 ch.zero_mem_V
    rw [norm_iteratedFDeriv_one] at hle
    exact hle.trans (le_max_right 1 LΨ)
  have hell0 : IsStronglyEllipticOn {(0 : Euc (d + 1))} m (pushedEllipticCoeffs ch.Φ ch.Ψ m a) := by
    refine isStronglyEllipticOn_pushedEllipticCoeffs
      (S := {(0 : Euc (d + 1))}) (T := Metric.closedBall 0 1)
      (fun y hy ↦ by rw [Set.mem_singleton_iff.1 hy, hΨ0]; exact hp₀_cl)
      hell_cl (inv_pos.2 hMpos) fun y hy ξ ↦ ?_
    rw [Set.mem_singleton_iff.1 hy, inv_mul_le_iff₀ hMpos]
    calc ‖ξ‖ = ‖((fderiv ℝ ch.Ψ 0).adjoint.comp (fderiv ℝ ch.Φ (ch.Ψ 0)).adjoint) ξ‖ := by
          rw [hadj]; rfl
      _ = ‖(fderiv ℝ ch.Ψ 0).adjoint ((fderiv ℝ ch.Φ (ch.Ψ 0)).adjoint ξ)‖ := rfl
      _ ≤ ‖(fderiv ℝ ch.Ψ 0).adjoint‖ * ‖(fderiv ℝ ch.Φ (ch.Ψ 0)).adjoint ξ‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ max 1 LΨ * ‖(fderiv ℝ ch.Φ (ch.Ψ 0)).adjoint ξ‖ := by
          rw [ContinuousLinearMap.adjoint.norm_map]
          exact mul_le_mul_of_nonneg_right hΨn (norm_nonneg _)
  rw [isStronglyEllipticOn_def] at hell0
  rw [isStronglyEllipticConst_iff]
  obtain ⟨lam, hlam, hb⟩ := hell0
  refine ⟨lam, hlam, fun ξ ↦ ?_⟩
  rw [constPrincipalSymbol_def, ← principalSymbol_def]
  exact hb 0 (Set.mem_singleton 0) ξ

private lemma exists_boundary_small_osc_ball {d m : ℕ} {p₀ : Euc (d + 1)}
    (ch : BallBoundaryChart d p₀)
    (a : MultiIndex (d + 1) → Euc (d + 1) → ℂ)
    (ha_cont : ∀ α : MultiIndex (d + 1), MultiIndex.degree α = 2 * m →
      ContinuousOn (a α) (Metric.closedBall (0 : Euc (d + 1)) 1))
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball (0 : Euc (d + 1)) r ⊆ (ch.V : Set (Euc (d + 1))) ∧
      ∀ α : MultiIndex (d + 1), MultiIndex.degree α = 2 * m →
        ∀ y ∈ Metric.ball (0 : Euc (d + 1)) r ∩ (halfSpaceOpen d : Set (Euc (d + 1))),
          ‖pushedEllipticCoeffs ch.Φ ch.Ψ m a α y - pushedEllipticCoeffs ch.Φ ch.Ψ m a α 0‖ ≤
            ε₀ := by
  classical
  let S : Set (Euc (d + 1)) := (ch.V : Set (Euc (d + 1))) ∩ {y | 0 ≤ y (Fin.last d)}
  have h0S : (0 : Euc (d + 1)) ∈ S := ⟨ch.zero_mem_V, by simp⟩
  have hcontS : ∀ α : MultiIndex (d + 1), MultiIndex.degree α = 2 * m →
      ContinuousOn (pushedEllipticCoeffs ch.Φ ch.Ψ m a α) S :=
    continuousOn_pushedEllipticCoeffs_top ch.U.isOpen Set.inter_subset_left
      (ch.contDiffOn_Φ.of_le (WithTop.coe_le_coe.2 le_top))
      (ch.contDiffOn_Ψ.continuousOn.mono Set.inter_subset_left)
      (mapsTo_boundaryChart_closedHalf ch)
      fun β hβ ↦ (ha_cont β hβ).mono Set.inter_subset_right
  have hex_r : ∀ α : {α // α ∈ multiIndicesEq (d + 1) (2 * m)},
      ∃ r : ℝ, 0 < r ∧ ∀ y ∈ S, dist y 0 < r →
        ‖pushedEllipticCoeffs ch.Φ ch.Ψ m a α.val y -
          pushedEllipticCoeffs ch.Φ ch.Ψ m a α.val 0‖ ≤ ε₀ := fun α ↦ by
    obtain ⟨δ, hδ, hδb⟩ :=
      Metric.continuousWithinAt_iff.1 (hcontS α.val (mem_multiIndicesEq.1 α.property) 0 h0S) ε₀ hε₀
    exact ⟨δ, hδ, fun y hyS hyδ ↦ by
      have hdist := hδb hyS hyδ
      rw [dist_eq_norm] at hdist
      exact hdist.le⟩
  choose rα hrα_pos hrα_le using hex_r
  obtain ⟨rV, hrV_pos, hrV_sub⟩ := Metric.isOpen_iff.1 ch.V.isOpen 0 ch.zero_mem_V
  let α₀ : MultiIndex (d + 1) := Pi.single 0 (2 * m)
  have hα₀_mem : α₀ ∈ multiIndicesEq (d + 1) (2 * m) :=
    mem_multiIndicesEq.2 (by simp [α₀, MultiIndex.degree_def])
  let r : ℝ := (multiIndicesEq (d + 1) (2 * m)).attach.inf'
    (Finset.attach_nonempty_iff.2 ⟨α₀, hα₀_mem⟩) (fun α ↦ min rV (rα α))
  have hr_pos : 0 < r := (Finset.lt_inf'_iff _).2 fun α _ ↦ lt_min hrV_pos (hrα_pos α)
  have hr_le_V : r ≤ rV :=
    (Finset.inf'_le _ (Finset.mem_attach _ ⟨α₀, hα₀_mem⟩)).trans (min_le_left _ _)
  refine ⟨r, hr_pos, (Metric.ball_subset_ball hr_le_V).trans hrV_sub, fun α hα y ⟨hyB, hyH⟩ ↦ ?_⟩
  have hα_mem : α ∈ multiIndicesEq (d + 1) (2 * m) := mem_multiIndicesEq.2 hα
  have hr_le : r ≤ rα ⟨α, hα_mem⟩ :=
    (Finset.inf'_le _ (Finset.mem_attach _ ⟨α, hα_mem⟩)).trans (min_le_right _ _)
  have hyS : y ∈ S :=
    ⟨((Metric.ball_subset_ball hr_le_V).trans hrV_sub) hyB, (mem_halfSpaceOpen_iff.1 hyH).le⟩
  exact hrα_le ⟨α, hα_mem⟩ y hyS ((Metric.mem_ball.1 hyB).trans_le hr_le)

private lemma changeOfVariables_ball_halfSpace {d k : ℕ} {p₀ : Euc (d + 1)}
    (ch : BallBoundaryChart d p₀) :
    (∃ L₁, Wkp.IsChangeOfVariables k
        (ch.U ⊓ ⟨Metric.ball 0 1, Metric.isOpen_ball⟩) (ch.V ⊓ halfSpaceOpen d) ch.Φ L₁ 1) ∧
    (∃ L₂, Wkp.IsChangeOfVariables k
        (ch.V ⊓ halfSpaceOpen d) (ch.U ⊓ ⟨Metric.ball 0 1, Metric.isOpen_ball⟩) ch.Ψ L₂ 1) := by
  rw [← upperHalfSpace_eq_halfSpaceOpen d]
  exact ⟨ch.isChangeOfVariables_Φ_inter k, ch.isChangeOfVariables_Ψ_inter k⟩

private lemma exists_boundary_small_osc_coeffs {d m : ℕ} {p₀ : Euc (d + 1)}
    (ch : BallBoundaryChart d p₀)
    {L₁ L₂ : ℝ}
    (hΦ : Wkp.IsChangeOfVariables (2 * m)
      (ch.U ⊓ ⟨Metric.ball 0 1, Metric.isOpen_ball⟩) (ch.V ⊓ halfSpaceOpen d) ch.Φ L₁ 1)
    (hΨ : Wkp.IsChangeOfVariables (2 * m)
      (ch.V ⊓ halfSpaceOpen d) (ch.U ⊓ ⟨Metric.ball 0 1, Metric.isOpen_ball⟩) ch.Ψ L₂ 1)
    (a : MultiIndex (d + 1) → Euc (d + 1) → ℂ)
    (ha_bdd : ∀ α : MultiIndex (d + 1), MultiIndex.degree α ≤ 2 * m →
      MemLp (a α) ⊤ (volume.restrict (Metric.ball (0 : Euc (d + 1)) 1)))
    (ha_cont : ∀ α : MultiIndex (d + 1), MultiIndex.degree α = 2 * m →
      ContinuousOn (a α) (Metric.closedBall (0 : Euc (d + 1)) 1))
    {C₀ : ℝ} (hC₀_pos : 0 < C₀) :
    ∃ (V₀ : Set (Euc (d + 1))) (b : MultiIndex (d + 1) → Euc (d + 1) → ℂ),
      IsOpen V₀ ∧ (0 : Euc (d + 1)) ∈ V₀ ∧ V₀ ⊆ (ch.V : Set (Euc (d + 1))) ∧
      (∀ α, MultiIndex.degree α ≤ 2 * m → ∀ y ∈ V₀ ∩ (halfSpaceOpen d : Set (Euc (d + 1))),
        pushedEllipticCoeffs ch.Φ ch.Ψ m a α y = b α y) ∧
      (∀ α, MultiIndex.degree α ≤ 2 * m →
        MemLp (b α) ⊤ (volume.restrict (halfSpaceOpen d : Set (Euc (d + 1))))) ∧
      (∀ α, MultiIndex.degree α = 2 * m →
        ∀ᵐ y ∂volume.restrict (halfSpaceOpen d : Set (Euc (d + 1))),
          ‖b α y - pushedEllipticCoeffs ch.Φ ch.Ψ m a α 0‖ ≤
            1 / (4 * (((multiIndicesLe (d + 1) (2 * m)).card : ℝ) + 1) * C₀)) := by
  classical
  let aPush := pushedEllipticCoeffs ch.Φ ch.Ψ m a
  let c : MultiIndex (d + 1) → ℂ := fun α ↦ aPush α 0
  let ε₀ : ℝ := 1 / (4 * (((multiIndicesLe (d + 1) (2 * m)).card : ℝ) + 1) * C₀)
  have hε₀_pos : 0 < ε₀ := by positivity
  obtain ⟨r, hr_pos, hr_sub, hr_osc⟩ :=
    exists_boundary_small_osc_ball ch a ha_cont hε₀_pos
  let V₀ : Set (Euc (d + 1)) := Metric.ball 0 r
  let V₀H : Set (Euc (d + 1)) := V₀ ∩ (halfSpaceOpen d : Set (Euc (d + 1)))
  have hV₀H_open : IsOpen V₀H := Metric.isOpen_ball.inter (halfSpaceOpen d).isOpen
  have ha_UB : ∀ α : MultiIndex (d + 1), MultiIndex.degree α ≤ 2 * m →
      MemLp (a α) ⊤ (volume.restrict
        ((ch.U ⊓ ⟨Metric.ball 0 1, Metric.isOpen_ball⟩ : Opens (Euc (d + 1))) :
          Set (Euc (d + 1)))) :=
    fun α hα ↦ (ha_bdd α hα).mono_measure (Measure.restrict_mono Set.inter_subset_right le_rfl)
  have haPush_VH := memLp_top_pushedEllipticCoeffs hΦ hΨ ha_UB
  let b : MultiIndex (d + 1) → Euc (d + 1) → ℂ :=
    fun α y ↦ if y ∈ V₀H then aPush α y else if MultiIndex.degree α = 2 * m then c α else 0
  have hV₀H_sub_VH : V₀H ⊆ ((ch.V ⊓ halfSpaceOpen d : Opens (Euc (d + 1))) : Set (Euc (d + 1))) :=
    fun y ⟨hyV₀, hyH⟩ ↦ ⟨hr_sub hyV₀, hyH⟩
  have hb_bdd : ∀ α : MultiIndex (d + 1), MultiIndex.degree α ≤ 2 * m →
      MemLp (b α) ⊤ (volume.restrict (halfSpaceOpen d : Set (Euc (d + 1)))) :=
    fun α hα ↦ memLp_top_piecewise_const hV₀H_open
      ((haPush_VH α hα).mono_measure (Measure.restrict_mono hV₀H_sub_VH le_rfl)) _
  have hb_osc : ∀ α : MultiIndex (d + 1), MultiIndex.degree α = 2 * m →
      ∀ᵐ y ∂volume.restrict (halfSpaceOpen d : Set (Euc (d + 1))),
        ‖b α y - c α‖ ≤ ε₀ := fun α hα ↦ Eventually.of_forall fun y ↦ by
    by_cases hy : y ∈ V₀H
    · simp only [b, hy, ↓reduceIte]
      exact hr_osc α hα y hy
    · simp only [b, hy, hα, ↓reduceIte, sub_self, norm_zero, hε₀_pos.le]
  exact ⟨V₀, b, Metric.isOpen_ball, Metric.mem_ball_self hr_pos, hr_sub,
    fun α _ y hy ↦ by simp only [b, V₀H, hy, ↓reduceIte]; rfl, hb_bdd, hb_osc⟩

private lemma boundaryChart_combine_aux {d m : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    {p₀ : Euc (d + 1)} (ch : BallBoundaryChart d p₀)
    {L₁ L₂ : ℝ}
    (hΦ : Wkp.IsChangeOfVariables (2 * m)
      (ch.U ⊓ ⟨Metric.ball 0 1, Metric.isOpen_ball⟩) (ch.V ⊓ halfSpaceOpen d) ch.Φ L₁ 1)
    (hΨ : Wkp.IsChangeOfVariables (2 * m)
      (ch.V ⊓ halfSpaceOpen d) (ch.U ⊓ ⟨Metric.ball 0 1, Metric.isOpen_ball⟩) ch.Ψ L₂ 1)
    {V₀ : Set (Euc (d + 1))} (hV₀_open : IsOpen V₀) (h0V₀ : (0 : Euc (d + 1)) ∈ V₀)
    (hV₀_sub : V₀ ⊆ (ch.V : Set (Euc (d + 1))))
    (a b : MultiIndex (d + 1) → Euc (d + 1) → ℂ)
    (ha_bdd : ∀ α : MultiIndex (d + 1), MultiIndex.degree α ≤ 2 * m →
      MemLp (a α) ⊤ (volume.restrict (Metric.ball (0 : Euc (d + 1)) 1)))
    (hb_bdd : ∀ α : MultiIndex (d + 1), MultiIndex.degree α ≤ 2 * m →
      MemLp (b α) ⊤ (volume.restrict (halfSpaceOpen d : Set (Euc (d + 1)))))
    (hab : ∀ α, MultiIndex.degree α ≤ 2 * m → ∀ y ∈ V₀ ∩ (halfSpaceOpen d : Set (Euc (d + 1))),
      pushedEllipticCoeffs ch.Φ ch.Ψ m a α y = b α y)
    {C₀ μ₁ : ℝ} (hC₀_pos : 0 < C₀) (hμ₁_ge : 1 ≤ μ₁)
    (hR_var : ∀ {μ : ℝ}, μ₁ ≤ μ →
      ∃ R : Lp ℂ p (volume.restrict (halfSpaceOpen d : Set (Euc (d + 1)))) →L[ℂ]
          dirichletDomainSubmodule volume (halfSpaceOpen d) p m,
        (∀ f, ellipticOpLpL (halfSpaceOpen d) p m b hb_bdd (R f).val +
          ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp (R f).val = f) ∧
        (∀ u : dirichletDomainSubmodule volume (halfSpaceOpen d) p m,
          R (ellipticOpLpL (halfSpaceOpen d) p m b hb_bdd u.val +
            ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp u.val) = u) ∧
        (∀ (α : MultiIndex (d + 1)) (hα : MultiIndex.degree α ≤ 2 * m) (f),
          μ ^ (2 * m - MultiIndex.degree α) * ‖weakMultiDeriv α hα (R f).val‖ ≤ (2 * C₀) * ‖f‖)) :
    ∃ W : Set (Euc (d + 1)),
      IsOpen W ∧ p₀ ∈ W ∧
      ∀ {η χ : Euc (d + 1) → ℝ}
        (hη : ContDiff ℝ ∞ η) (hη_cpt : HasCompactSupport η),
        ContDiff ℝ ∞ χ → HasCompactSupport χ →
        tsupport η ⊆ interior (χ ⁻¹' {1}) → tsupport χ ⊆ W →
        ∃ (μ₁ C_K C₁ C₂ : ℝ), 1 ≤ μ₁ ∧ 0 ≤ C_K ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
          ∀ {μ : ℝ}, μ₁ ≤ μ →
            (∃ (Q : Lp ℂ p (volume.restrict (Metric.ball (0 : Euc (d + 1)) 1)) →L[ℂ]
                dirichletDomainSubmodule volume
                  ⟨Metric.ball (0 : Euc (d + 1)) 1, Metric.isOpen_ball⟩ p m)
              (K : Lp ℂ p (volume.restrict (Metric.ball (0 : Euc (d + 1)) 1)) →L[ℂ]
                Lp ℂ p (volume.restrict (Metric.ball (0 : Euc (d + 1)) 1))),
              (∀ f,
                ellipticOpLpL ⟨Metric.ball 0 1, Metric.isOpen_ball⟩ p m a ha_bdd (Q f).val +
                  ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp (Q f).val =
                  mulCutoffLpL ⟨Metric.ball 0 1, Metric.isOpen_ball⟩ p hη hη_cpt f + K f) ∧
              ‖K‖ ≤ C_K / μ) ∧
            (∀ u u_η : dirichletDomainSubmodule volume
                ⟨Metric.ball (0 : Euc (d + 1)) 1, Metric.isOpen_ball⟩ p m,
              (ComplexWkp.toLp u_η.val : Euc (d + 1) → ℂ)
                =ᵐ[volume.restrict (Metric.ball (0 : Euc (d + 1)) 1)]
                (fun x ↦ (η x : ℂ) * ComplexWkp.toLp u.val x) →
              ∑ γ ∈ (multiIndicesLe (d + 1) (2 * m)).attach,
                μ ^ (2 * m - MultiIndex.degree γ.val) *
                  ‖weakMultiDeriv γ.val (mem_multiIndicesLe.1 γ.property) u_η.val‖ ≤
              C₁ * ‖ellipticOpLpL ⟨Metric.ball 0 1, Metric.isOpen_ball⟩ p m a ha_bdd u.val +
                  ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp u.val‖ +
              (C₂ / μ) * ∑ γ ∈ (multiIndicesLe (d + 1) (2 * m)).attach,
                μ ^ (2 * m - MultiIndex.degree γ.val) *
                  ‖weakMultiDeriv γ.val (mem_multiIndicesLe.1 γ.property) u.val‖) := by
  have hW_open : IsOpen ((ch.U : Set (Euc (d + 1))) ∩ ch.Φ ⁻¹' V₀) :=
    ch.contDiffOn_Φ.continuousOn.isOpen_inter_preimage ch.U.isOpen hV₀_open
  have hp₀W : p₀ ∈ (ch.U : Set (Euc (d + 1))) ∩ ch.Φ ⁻¹' V₀ :=
    ⟨ch.p₀_mem_U, by simp [ch.Φ_p₀, h0V₀]⟩
  have hchain_ex := weighted_sum_complexWkpCompL_le (m := m) hp_top hΦ
  have hchain_sp := Classical.choose_spec hchain_ex
  refine ⟨(ch.U : Set (Euc (d + 1))) ∩ ch.Φ ⁻¹' V₀, hW_open, hp₀W,
    fun {η χ} hη hη_cpt hχ hχ_cpt hηχ hχW ↦ ?_⟩
  let B : Opens (Euc (d + 1)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
  have hparam_ex := boundaryChart_right_parametrix_generic hp_top ch.U ch.V B
    (halfSpaceOpen d) ch.contDiffOn_Φ ch.contDiffOn_Ψ ch.mapsTo_Φ ch.rightInvOn
    ch.leftInvOn hΦ hΨ hV₀_open hV₀_sub a b ha_bdd hb_bdd hab hη hη_cpt hχ hχ_cpt hηχ hχW
    hC₀_pos.le hμ₁_ge (fun {μ} hμ ↦
      let hR_ex := hR_var hμ
      ⟨Classical.choose hR_ex, (Classical.choose_spec hR_ex).1, (Classical.choose_spec hR_ex).2.2⟩)
  have hparam_sp := Classical.choose_spec hparam_ex
  have hKη_ex := norm_shifted_ellipticOpLpL_cutoff_le B p a ha_bdd hη hη_cpt
  have hKη_sp := Classical.choose_spec hKη_ex
  refine ⟨μ₁, Classical.choose hparam_ex,
    Classical.choose hchain_ex * ((multiIndicesLe (d + 1) (2 * m)).card : ℝ) * (2 * C₀) *
      ‖compLpComplex (p := p) hΨ‖ * ‖mulCutoffLpL B p hη hη_cpt‖,
    Classical.choose hchain_ex * ((multiIndicesLe (d + 1) (2 * m)).card : ℝ) * (2 * C₀) *
      ‖compLpComplex (p := p) hΨ‖ * Classical.choose hKη_ex,
    hμ₁_ge, hparam_sp.1,
    by have := hchain_sp.1; positivity,
    by have := hchain_sp.1; have := hKη_sp.1; positivity,
    fun {μ} hμ ↦ ?_⟩
  have hμ1 : 1 ≤ μ := hμ₁_ge.trans hμ
  have hR_ex := hR_var hμ
  have hR_sp := Classical.choose_spec hR_ex
  exact ⟨hparam_sp.2 hμ, fun u u_η hu_η ↦
    boundaryChart_apriori_generic hp_top ch.U ch.V B (halfSpaceOpen d) ch.contDiffOn_Φ
      ch.contDiffOn_Ψ ch.rightInvOn ch.leftInvOn hΦ hΨ hV₀_open hV₀_sub a b ha_bdd
      hb_bdd hab hη_cpt hη hχ hχ_cpt hηχ hχW hC₀_pos.le hchain_sp.1 (hchain_sp.2 hμ1)
      (hKη_sp.2 hμ1) (Classical.choose hR_ex) hR_sp.2.1 hR_sp.2.2 u u_η hu_η⟩

/-- Around every boundary point `p₀` (`‖p₀‖ = 1`) of the unit ball, given constant-coefficient
half-space Dirichlet resolvents with scale-invariant derivative bounds, there exists an open
neighborhood `W ∋ p₀` on which any smooth cutoff pair `(η, χ)` with
`tsupport η ⊆ interior (χ ⁻¹' {1})` and `tsupport χ ⊆ W` admits both a local right parametrix
with `O(μ⁻¹)` remainder and a chart-wise `μ`-weighted Sobolev a priori estimate. -/
theorem exists_boundaryChart_parametrix_and_apriori {d m : ℕ} (hm : 1 ≤ m)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    (hHS : ∀ (c : MultiIndex (d + 1) → ℂ) (_hc : IsStronglyEllipticConst m c),
      ∃ C : ℝ, 0 < C ∧ ∀ {μ : ℝ}, 0 < μ →
        ∃ R : Lp ℂ p (volume.restrict (halfSpaceOpen d : Set (EuclideanSpace ℝ (Fin (d +
          1))))) →L[ℂ]
            dirichletDomainSubmodule volume (halfSpaceOpen d) p m,
          (∀ f,
            ellipticOpLpL (halfSpaceOpen d) p m
              (fun α _ ↦ if MultiIndex.degree α = 2 * m then c α else 0)
              (fun α _ ↦ by
                split_ifs
                · exact memLp_top_const (c α)
                · exact memLp_top_const (0 : ℂ)) (R f).val +
              ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp (R f).val = f) ∧
          (∀ u : dirichletDomainSubmodule volume (halfSpaceOpen d) p m,
            R (ellipticOpLpL (halfSpaceOpen d) p m
                (fun α _ ↦ if MultiIndex.degree α = 2 * m then c α else 0)
                (fun α _ ↦ by
                  split_ifs
                  · exact memLp_top_const (c α)
                  · exact memLp_top_const (0 : ℂ)) u.val +
                ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp u.val) = u) ∧
          (∀ (α : MultiIndex (d + 1)) (hα : MultiIndex.degree α ≤ 2 * m) (f),
            μ ^ (2 * m - MultiIndex.degree α) * ‖weakMultiDeriv α hα (R f).val‖ ≤ C * ‖f‖))
    (a : MultiIndex (d + 1) → EuclideanSpace ℝ (Fin (d + 1)) → ℂ)
    (ha_bdd : ∀ α : MultiIndex (d + 1), MultiIndex.degree α ≤ 2 * m →
      MemLp (a α) ⊤ (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)))
    (ha_cont : ∀ α : MultiIndex (d + 1), MultiIndex.degree α = 2 * m →
      ContinuousOn (a α) (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1))
    (hell : IsStronglyEllipticOn (Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) m a)
    {p₀ : EuclideanSpace ℝ (Fin (d + 1))} (hp₀ : ‖p₀‖ = 1) :
    ∃ W : Set (EuclideanSpace ℝ (Fin (d + 1))),
      IsOpen W ∧ p₀ ∈ W ∧
      ∀ {η χ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
        (hη : ContDiff ℝ ∞ η) (hη_cpt : HasCompactSupport η),
        ContDiff ℝ ∞ χ → HasCompactSupport χ →
        tsupport η ⊆ interior (χ ⁻¹' {1}) → tsupport χ ⊆ W →
        ∃ (μ₁ C_K C₁ C₂ : ℝ), 1 ≤ μ₁ ∧ 0 ≤ C_K ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
          ∀ {μ : ℝ}, μ₁ ≤ μ →
            (∃ (Q : Lp ℂ p (volume.restrict
                  (Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)) →L[ℂ]
                dirichletDomainSubmodule volume
                  ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, Metric.isOpen_ball⟩ p m)
              (K : Lp ℂ p (volume.restrict
                  (Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)) →L[ℂ]
                Lp ℂ p (volume.restrict
                  (Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1))),
              (∀ f,
                ellipticOpLpL ⟨Metric.ball 0 1, Metric.isOpen_ball⟩ p m a ha_bdd (Q f).val +
                  ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp (Q f).val =
                  mulCutoffLpL ⟨Metric.ball 0 1, Metric.isOpen_ball⟩ p hη hη_cpt f + K f) ∧
              ‖K‖ ≤ C_K / μ) ∧
            (∀ u u_η : dirichletDomainSubmodule volume
                ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, Metric.isOpen_ball⟩ p m,
              (ComplexWkp.toLp u_η.val : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)
                =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)]
                (fun x ↦ (η x : ℂ) * ComplexWkp.toLp u.val x) →
              ∑ γ ∈ (multiIndicesLe (d + 1) (2 * m)).attach,
                μ ^ (2 * m - MultiIndex.degree γ.val) *
                  ‖weakMultiDeriv γ.val (mem_multiIndicesLe.1 γ.property) u_η.val‖ ≤
              C₁ * ‖ellipticOpLpL ⟨Metric.ball 0 1, Metric.isOpen_ball⟩ p m a ha_bdd u.val +
                  ((μ : ℂ) ^ (2 * m)) • ComplexWkp.toLp u.val‖ +
              (C₂ / μ) * ∑ γ ∈ (multiIndicesLe (d + 1) (2 * m)).attach,
                μ ^ (2 * m - MultiIndex.degree γ.val) *
                  ‖weakMultiDeriv γ.val (mem_multiIndicesLe.1 γ.property) u.val‖) := by
  let ch := Classical.choice (exists_ballBoundaryChart hp₀)
  have hcov := changeOfVariables_ball_halfSpace (k := 2 * m) ch
  have hΦ := Classical.choose_spec hcov.1
  have hΨ := Classical.choose_spec hcov.2
  have hc := isStronglyEllipticConst_pushed_at_zero hp₀ ch a ha_cont hell
  have hHS' := hHS (fun α ↦ pushedEllipticCoeffs ch.Φ ch.Ψ m a α 0) hc
  have hC₀_spec := Classical.choose_spec hHS'
  have hosc_ex := exists_boundary_small_osc_coeffs ch hΦ hΨ a ha_bdd ha_cont hC₀_spec.1
  have hosc_spec := Classical.choose_spec hosc_ex
  have hb_spec := Classical.choose_spec hosc_spec
  have hvar_ex := variable_coeff_resolvent_of_const_resolvent (p := p) hm (halfSpaceOpen d)
    (dirichletDomainSubmodule volume (halfSpaceOpen d) p m)
    (fun α ↦ pushedEllipticCoeffs ch.Φ ch.Ψ m a α 0) hC₀_spec.1 hC₀_spec.2
    (Classical.choose hosc_spec) hb_spec.2.2.2.2.1 hb_spec.2.2.2.2.2
  have hvar_spec := Classical.choose_spec hvar_ex
  exact boundaryChart_combine_aux hp_top ch hΦ hΨ hb_spec.1 hb_spec.2.1 hb_spec.2.2.1 a
    (Classical.choose hosc_spec) ha_bdd hb_spec.2.2.2.2.1 hb_spec.2.2.2.1
    hC₀_spec.1 hvar_spec.1 hvar_spec.2

end BoundaryChart

end HigherOrderElliptic
