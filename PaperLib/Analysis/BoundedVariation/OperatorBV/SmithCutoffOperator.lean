/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.BoundedVariation.OperatorBV.SmithKernel
public import PaperLib.Analysis.OperatorBV.Basic
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

import PaperLib.Analysis.BoundedVariation.OperatorBV.AveragedTaylor
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Adjoint Smooth Truncated Smith Operator, Compactness, and Uniform Remainder Bounds

This module develops the formal adjoint kernel `PaperLib.OperatorBV.smithAdjKernelCutoff`
associated with the smoothly truncated Smith kernel `PaperLib.OperatorBV.smithKernelCutoff`, proves
integration by parts on `C¹` maps on star-shaped open sets, constructs the compact integral
operators `PaperLib.OperatorBV.smithAdjOpBCF` (into bounded continuous functions on `closure U`) and
`PaperLib.OperatorBV.smithAdjOpL1` (on `L¹(U)` via Arzelà–Ascoli), and establishes the uniform `L¹`
Riesz-potential remainder estimate
`PaperLib.OperatorBV.setLIntegral_smithKernel_sub_smithKernelCutoff_le`.

All results use standard Lean axioms.

## Main definitions

* `PaperLib.OperatorBV.smithAdjKernelCutoff`
* `PaperLib.OperatorBV.smithAdjOpBCF`
* `PaperLib.OperatorBV.smithAdjOpL1`

## Main results

* `PaperLib.OperatorBV.smithAdjKernelCutoff_contDiff`
* `PaperLib.OperatorBV.setIntegral_smithKernelCutoff_firstOrderApply`
* `PaperLib.OperatorBV.isCompactOperator_smithAdjOpBCF`
* `PaperLib.OperatorBV.isCompactOperator_smithAdjOpL1`
* `PaperLib.OperatorBV.setLIntegral_smithKernel_sub_smithKernelCutoff_le`

## References

* K. T. Smith, *Formulas to represent functions by their derivatives*, Math. Ann. 188 (1970),
  53–77.
* F. Gmeineder and B. Raiță, *Embeddings for $\mathbb{A}$-weakly differentiable functions on
  domains*, J. Funct. Anal. 277 (2019), no. 12, 108278.
* Pascal Steinke, *Inequalities for $\mathrm{BV}^{\mathbb{A}} $-Functions*, arXiv:2112.06019
  (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace TauCeti OperatorBV
open scoped BoundedContinuousFunction ContDiff ENNReal InnerProductSpace NNReal Topology

namespace PaperLib.OperatorBV

/-! ### Section 1: Adjoint-Differentiated Smooth Truncated Smith Kernel -/

section SmithAdjKernelCutoff

variable {E V W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Formal adjoint kernel `K^*_{η,δ}(x, z) : V →L[ℝ] V` obtained by differentiating
`z ↦ smithKernelCutoff δ η coeff x z` against `A`. -/
def smithAdjKernelCutoff (δ : ℝ) (A : E →L[ℝ] (V →L[ℝ] W)) (η : E → ℝ) {l : ℕ}
    (coeff : (Fin (l + 1) → Fin (Module.finrank ℝ E)) →
      (Fin l → Fin (Module.finrank ℝ E)) → (W →L[ℝ] V)) (x z : E) : V →L[ℝ] V :=
  -∑ i : Fin (Module.finrank ℝ E),
    (fderiv ℝ (smithKernelCutoff δ η coeff x) z (stdOrthonormalBasis ℝ E i)).comp
      (A (stdOrthonormalBasis ℝ E i))

/-- Definitional expansion of `smithAdjKernelCutoff`. -/
theorem smithAdjKernelCutoff_def (δ : ℝ) (A : E →L[ℝ] (V →L[ℝ] W)) (η : E → ℝ) {l : ℕ}
    (coeff : (Fin (l + 1) → Fin (Module.finrank ℝ E)) →
      (Fin l → Fin (Module.finrank ℝ E)) → (W →L[ℝ] V)) (x z : E) :
    smithAdjKernelCutoff δ A η coeff x z = -∑ i : Fin (Module.finrank ℝ E),
      (fderiv ℝ (smithKernelCutoff δ η coeff x) z (stdOrthonormalBasis ℝ E i)).comp
        (A (stdOrthonormalBasis ℝ E i)) := by
  unfold smithAdjKernelCutoff; rfl

/-- `smithAdjKernelCutoff` vanishes on the diagonal `z = x`. -/
@[simp]
theorem smithAdjKernelCutoff_self (δ : ℝ) (A : E →L[ℝ] (V →L[ℝ] W)) (η : E → ℝ) {l : ℕ}
    (coeff : (Fin (l + 1) → Fin (Module.finrank ℝ E)) →
      (Fin l → Fin (Module.finrank ℝ E)) → (W →L[ℝ] V)) (x : E) :
    smithAdjKernelCutoff δ A η coeff x x = 0 := by
  rw [smithAdjKernelCutoff_def]
  have hfd : fderiv ℝ (smithKernelCutoff δ η coeff x) x = 0 := by
    by_cases hδ : δ = 0
    · have hzero : smithKernelCutoff δ η coeff x = 0 := by
        ext z v
        simp [smithKernelCutoff_def, radialCutoff_def, hδ]
      rw [hzero]
      exact fderiv_const_apply (0 : W →L[ℝ] V)
    · have hev : smithKernelCutoff δ η coeff x =ᶠ[𝓝 x] 0 := by
        refine Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds x (abs_pos.mpr hδ)) fun z hz ↦ ?_
        have hle : ‖δ⁻¹ • (z - x)‖ ≤ 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_inv]
          have hlt : ‖z - x‖ < |δ| := by simpa [mem_ball, dist_eq_norm] using hz
          exact (inv_mul_le_one₀ (abs_pos.mpr hδ)).mpr hlt.le
        simp [smithKernelCutoff_def, radialCutoff_eq_unitAnnulusCutoff,
          unitAnnulusCutoff_zero_of_le hle]
      rw [hev.fderiv_eq]
      exact fderiv_const_apply (0 : W →L[ℝ] V)
  simp [hfd]

/-- Joint `C^∞` smoothness of `(x, z) ↦ smithAdjKernelCutoff δ A η coeff x z` on `E × E` when
`δ ≠ 0` and `η ∈ C_c^∞(E)`. -/
theorem smithAdjKernelCutoff_contDiff {δ : ℝ} (hδ : δ ≠ 0) (A : E →L[ℝ] (V →L[ℝ] W))
    {η : E → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) {l : ℕ}
    (coeff : (Fin (l + 1) → Fin (Module.finrank ℝ E)) →
      (Fin l → Fin (Module.finrank ℝ E)) → (W →L[ℝ] V)) :
    ContDiff ℝ ∞ (fun p : E × E ↦ smithAdjKernelCutoff δ A η coeff p.1 p.2) := by
  let F : E × E → (W →L[ℝ] V) := fun p ↦ smithKernelCutoff δ η coeff p.1 p.2
  have hF : ContDiff ℝ ∞ F := smithKernelCutoff_contDiff hδ hη hηc coeff
  have hcomp (p : E × E) : HasFDerivAt (F ∘ Prod.mk p.1)
      ((fderiv ℝ F p).comp (ContinuousLinearMap.inr ℝ E E)) p.2 :=
    (hF.differentiable (by simp) p).hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_right p.1 p.2)
  have hfd (p : E × E) : fderiv ℝ (smithKernelCutoff δ η coeff p.1) p.2 =
      (fderiv ℝ F p).comp (ContinuousLinearMap.inr ℝ E E) := by
    simpa [F, Function.comp_def] using (hcomp p).fderiv
  have heq : (fun p : E × E ↦ smithAdjKernelCutoff δ A η coeff p.1 p.2) = fun p ↦
      -∑ i : Fin (Module.finrank ℝ E),
        ((ContinuousLinearMap.compL ℝ V W V).flip (A (stdOrthonormalBasis ℝ E i)))
          (fderiv ℝ F p ((0 : E), stdOrthonormalBasis ℝ E i)) := by
    ext p v; simp [smithAdjKernelCutoff_def, hfd]
  rw [heq]
  refine (ContDiff.sum fun i _ ↦ ?_).neg
  exact ((ContinuousLinearMap.compL ℝ V W V).flip (A (stdOrthonormalBasis ℝ E i))).contDiff.comp
    (contDiffOn_univ.mp ((hF.contDiffOn.fderiv_of_isOpen isOpen_univ (by simp)).clm_apply
      contDiffOn_const))

end SmithAdjKernelCutoff

/-! ### Section 2: Integration by Parts on Star-Shaped Open Sets -/

section SmithKernelCutoffIBP

private abbrev starJoin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (η : E → ℝ) (x : E) : Set E :=
  (fun p : E × ℝ ↦ (1 - p.2) • p.1 + p.2 • x) '' (tsupport η ×ˢ Set.Icc (0 : ℝ) 1)

private theorem isCompact_starJoin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {η : E → ℝ} (hηc : HasCompactSupport η) (x : E) : IsCompact (starJoin η x) :=
  (hηc.isCompact.prod isCompact_Icc).image (by fun_prop)

private theorem starJoin_subset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {η : E → ℝ} {x : E}
    (hstar : ∀ y ∈ tsupport η, ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • y + t • x ∈ U) :
    starJoin η x ⊆ U := by
  rintro _ ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩; exact hstar y hy t ht

variable {E V W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

private theorem tsupport_smithKernelCutoff_subset {δ : ℝ} {η : E → ℝ} (hηc : HasCompactSupport η)
    {l : ℕ} (coeff : (Fin (l + 1) → Fin (Module.finrank ℝ E)) →
      (Fin l → Fin (Module.finrank ℝ E)) → (W →L[ℝ] V)) (x : E) :
    tsupport (smithKernelCutoff δ η coeff x) ⊆ starJoin η x :=
  closure_minimal (fun _ hz ↦ smithKernel_tsupport_subset hηc coeff x
    (smithKernelCutoff_support_subset hz).2) (isCompact_starJoin hηc x).isClosed

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem continuous_apply_of_contDiffOn_open {U : Set E} (hU : IsOpen U) {K : Set E}
    (hK : IsClosed K) (hKU : K ⊆ U) {P : E → (V →L[ℝ] V)} (hP : Continuous P)
    (hPK : ∀ z ∉ K, P z = 0) {Q : E → V} (hQ : ContinuousOn Q U) :
    Continuous (fun z ↦ P z (Q z)) := by
  refine continuous_iff_continuousAt.mpr fun z ↦ ?_
  by_cases hz : z ∈ K
  · exact (hP.continuousOn.clm_apply hQ).continuousAt (hU.mem_nhds (hKU hz))
  · exact (continuousAt_const : ContinuousAt (fun _ : E ↦ (0 : V)) z).congr
      (Filter.eventuallyEq_of_mem (hK.isOpen_compl.mem_nhds hz) fun w hw ↦ by simp [hPK w hw])

/-- **Integration by parts for `smithKernelCutoff`** against `firstOrderApply A v` on any open set
`U` containing the convex join of `tsupport η` and `{x}`. -/
theorem setIntegral_smithKernelCutoff_firstOrderApply
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {U : Set E} (hU : IsOpen U) {δ : ℝ} (hδ : δ ≠ 0) (A : E →L[ℝ] (V →L[ℝ] W))
    {η : E → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) {l : ℕ}
    (coeff : (Fin (l + 1) → Fin (Module.finrank ℝ E)) →
      (Fin l → Fin (Module.finrank ℝ E)) → (W →L[ℝ] V))
    {x : E} (hstar : ∀ y ∈ tsupport η, ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • y + t • x ∈ U)
    {v : E → V} (hv : ContDiffOn ℝ 1 v U) :
    ∫ z in U, smithKernelCutoff δ η coeff x z (firstOrderApply A v z) ∂μ =
      ∫ z in U, smithAdjKernelCutoff δ A η coeff x z (v z) ∂μ := by
  let b := stdOrthonormalBasis ℝ E
  let M : E → (W →L[ℝ] V) := smithKernelCutoff δ η coeff x
  have hM_cd : ContDiff ℝ ∞ M :=
    (smithKernelCutoff_contDiff hδ hη hηc coeff).comp (contDiff_const.prodMk contDiff_id)
  have hM_supp : tsupport M ⊆ starJoin η x := tsupport_smithKernelCutoff_subset hηc coeff x
  have hM_sub_U : tsupport M ⊆ U := hM_supp.trans (starJoin_subset hstar)
  have hM_cs : HasCompactSupport M :=
    (isCompact_starJoin hηc x).of_isClosed_subset isClosed_closure hM_supp
  let g (i : Fin (Module.finrank ℝ E)) : E → (V →L[ℝ] V) := fun z ↦ (M z).comp (A (b i))
  have hg_cd (i) : ContDiff ℝ ∞ (g i) :=
    ((ContinuousLinearMap.compL ℝ V W V).flip (A (b i))).contDiff.comp hM_cd
  have hg_sub_M (i) : tsupport (g i) ⊆ tsupport M :=
    closure_minimal (fun z hz ↦ subset_tsupport M fun hMz ↦ hz (by simp [g, hMz])) isClosed_closure
  have hg_cs (i) : HasCompactSupport (g i) := hM_cs.of_isClosed_subset isClosed_closure (hg_sub_M i)
  have hfd_g (i) (z : E) : fderiv ℝ (g i) z (b i) = (fderiv ℝ M z (b i)).comp (A (b i)) := by
    let Φ := (ContinuousLinearMap.compL ℝ V W V).flip (A (b i))
    have hcomp : HasFDerivAt (fun w ↦ Φ (M w)) (Φ.comp (fderiv ℝ M z)) z :=
      Φ.hasFDerivAt.comp z (hM_cd.differentiable (by simp) z).hasFDerivAt
    change fderiv ℝ (fun w ↦ Φ (M w)) z (b i) = Φ (fderiv ℝ M z (b i))
    rw [hcomp.fderiv]; rfl
  have hibp (i) : ∫ z, M z (A (b i) (fderiv ℝ v z (b i))) ∂μ =
      ∫ z, (-(fderiv ℝ (g i) z (b i))) (v z) ∂μ := by
    have h := TauCeti.integral_bilinear_fderiv_right_eq_neg_left_of_hasCompactSupport (μ := μ)
      (ContinuousLinearMap.apply ℝ V)
      (fun z hz ↦ hv.contDiffAt (hU.mem_nhds (hM_sub_U (hg_sub_M i hz))))
      ((hg_cd i).of_le (by simp)) (hg_cs i) (b i)
    simp only [ContinuousLinearMap.apply_apply] at h
    have hneg := congrArg Neg.neg h
    rw [neg_neg, ← integral_neg] at hneg
    simpa [g, neg_apply] using hneg.symm
  have hintL (i) : Integrable (fun z ↦ M z (A (b i) (fderiv ℝ v z (b i)))) μ := by
    refine Continuous.integrable_of_hasCompactSupport ?_
      (hM_cs.mono fun z hz hMz ↦ hz (by simp [hMz]))
    let P : E → (V →L[ℝ] V) := fun z ↦ (M z).comp (A (b i))
    have hP : Continuous P := (hg_cd i).continuous
    have hPK : ∀ z ∉ tsupport M, P z = 0 := fun z hz ↦ by
      simp [P, image_eq_zero_of_notMem_tsupport hz]
    simpa [P] using continuous_apply_of_contDiffOn_open hU isClosed_closure hM_sub_U hP hPK
      ((hv.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const)
  have hintR (i) : Integrable (fun z ↦ (-(fderiv ℝ (g i) z (b i))) (v z)) μ := by
    refine Continuous.integrable_of_hasCompactSupport ?_
      (HasCompactSupport.of_support_subset_isCompact (hg_cs i).isCompact fun z hz ↦ ?_)
    · have hP : Continuous (fun z ↦ -(fderiv ℝ (g i) z (b i))) :=
        (((hg_cd i).continuous_fderiv (by simp)).clm_apply continuous_const).neg
      have hPK : ∀ z ∉ tsupport (g i), -(fderiv ℝ (g i) z (b i)) = 0 := fun z hz ↦ by
        simp [fderiv_of_notMem_tsupport ℝ hz]
      exact continuous_apply_of_contDiffOn_open hU isClosed_closure (hg_sub_M i |>.trans hM_sub_U)
        hP hPK hv.continuousOn
    · by_contra hm
      exact hz (by simp [fderiv_of_notMem_tsupport ℝ hm])
  have hfull : ∫ z, M z (firstOrderApply A v z) ∂μ =
      ∫ z, smithAdjKernelCutoff δ A η coeff x z (v z) ∂μ := by
    have hL : (fun z ↦ M z (firstOrderApply A v z)) =
        fun z ↦ ∑ i, M z (A (b i) (fderiv ℝ v z (b i))) := by
      ext z; simp [firstOrderApply_def, map_sum, b]
    have hR : (fun z ↦ smithAdjKernelCutoff δ A η coeff x z (v z)) =
        fun z ↦ ∑ i, (-(fderiv ℝ (g i) z (b i))) (v z) := by
      ext z
      simp [smithAdjKernelCutoff_def, hfd_g, neg_apply, sum_apply, Finset.sum_neg_distrib, b, M]
    rw [hL, hR, integral_finsetSum Finset.univ fun i _ ↦ hintL i,
      integral_finsetSum Finset.univ fun i _ ↦ hintR i]
    exact Finset.sum_congr rfl fun i _ ↦ hibp i
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun z hzU ↦ by
      have hzM : z ∉ tsupport M := fun hm ↦ hzU (hM_sub_U hm)
      simp [M, image_eq_zero_of_notMem_tsupport hzM],
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hzU ↦ by
      have hzM : z ∉ tsupport M := fun hm ↦ hzU (hM_sub_U hm)
      simp [smithAdjKernelCutoff_def, M, fderiv_of_notMem_tsupport ℝ hzM],
    hfull]

end SmithKernelCutoffIBP

/-! ### Section 3: Compactness of `smithAdjOpBCF` and `smithAdjOpL1` via Arzelà–Ascoli -/

section SmithAdjOperator

variable {E V W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [MeasurableSpace E] [BorelSpace E]

private theorem integrableOn_smithAdjKernelCutoff_apply (μ : Measure E)
    {δ : ℝ} (hδ : δ ≠ 0) (A : E →L[ℝ] (V →L[ℝ] W)) {η : E → ℝ} (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η) {l : ℕ}
    (coeff : (Fin (l + 1) → Fin (Module.finrank ℝ E)) →
      (Fin l → Fin (Module.finrank ℝ E)) → (W →L[ℝ] V))
    (U : TopologicalSpace.Opens E) (hU : Bornology.IsBounded (U : Set E)) :
    ∃ M : ℝ, 0 ≤ M ∧
      (∀ x ∈ closure (U : Set E), ∀ z ∈ closure (U : Set E),
        ‖smithAdjKernelCutoff δ A η coeff x z‖ ≤ M) ∧
      (∀ (u : E →₁[μ.restrict (U : Set E)] V) (x : closure (U : Set E)),
        IntegrableOn (fun z ↦ smithAdjKernelCutoff δ A η coeff x.val z (u z)) (U : Set E) μ ∧
        ‖∫ z in (U : Set E), smithAdjKernelCutoff δ A η coeff x.val z (u z) ∂μ‖ ≤ M * ‖u‖) := by
  let G := smithAdjKernelCutoff δ A η coeff
  have hG_cont : Continuous (fun p : E × E ↦ G p.1 p.2) :=
    (smithAdjKernelCutoff_contDiff hδ A hη hηc coeff).continuous
  obtain ⟨M₀, hM₀⟩ := (hU.isCompact_closure.prod hU.isCompact_closure).exists_bound_of_continuousOn
    hG_cont.continuousOn
  let M : ℝ := max M₀ 0
  have hM : 0 ≤ M := le_max_right M₀ 0
  have hG_bd : ∀ x ∈ closure (U : Set E), ∀ z ∈ closure (U : Set E), ‖G x z‖ ≤ M :=
    fun x hx z hz ↦ (hM₀ (x, z) ⟨hx, hz⟩).trans (le_max_left M₀ 0)
  refine ⟨M, hM, hG_bd, fun u x ↦ ?_⟩
  have haesm : AEStronglyMeasurable (fun z ↦ G x.val z (u z)) (μ.restrict (U : Set E)) :=
    (ContinuousLinearMap.apply ℝ V).flip.isBoundedBilinearMap.continuous.comp_aestronglyMeasurable₂
      (hG_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (L1.integrable_coeFn u).aestronglyMeasurable
  have hbd_ae : ∀ᵐ z ∂(μ.restrict (U : Set E)), ‖G x.val z (u z)‖ ≤ M * ‖u z‖ :=
    (ae_restrict_mem U.isOpen.measurableSet).mono fun z hzU ↦
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hG_bd x.val x.property z (subset_closure hzU)) (norm_nonneg _))
  have hint : IntegrableOn (fun z ↦ G x.val z (u z)) (U : Set E) μ :=
    Integrable.mono' ((L1.integrable_coeFn u).norm.const_mul M) haesm hbd_ae
  refine ⟨hint, ?_⟩
  rw [L1.norm_eq_integral_norm u]
  exact (norm_integral_le_of_norm_le ((L1.integrable_coeFn u).norm.const_mul M) hbd_ae).trans_eq
    (integral_const_mul M _)

private theorem smithAdjKernelCutoff_equicontinuous_bound (μ : Measure E)
    {δ : ℝ} (hδ : δ ≠ 0) (A : E →L[ℝ] (V →L[ℝ] W)) {η : E → ℝ} (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η) {l : ℕ}
    (coeff : (Fin (l + 1) → Fin (Module.finrank ℝ E)) →
      (Fin l → Fin (Module.finrank ℝ E)) → (W →L[ℝ] V))
    (U : TopologicalSpace.Opens E) (hU : Bornology.IsBounded (U : Set E))
    (hint : ∀ (u : E →₁[μ.restrict (U : Set E)] V) (x : closure (U : Set E)),
      IntegrableOn (fun z ↦ smithAdjKernelCutoff δ A η coeff x.val z (u z)) (U : Set E) μ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ (u : E →₁[μ.restrict (U : Set E)] V) (x₁ x₂ : closure (U : Set E)),
      dist x₁ x₂ < r →
      ‖∫ z in (U : Set E), smithAdjKernelCutoff δ A η coeff x₁.val z (u z) ∂μ -
        ∫ z in (U : Set E), smithAdjKernelCutoff δ A η coeff x₂.val z (u z) ∂μ‖ ≤ ε * ‖u‖ := by
  let G := smithAdjKernelCutoff δ A η coeff
  have hG_uc : UniformContinuousOn (fun p : E × E ↦ G p.1 p.2)
      (closure (U : Set E) ×ˢ closure (U : Set E)) :=
    (hU.isCompact_closure.prod hU.isCompact_closure).uniformContinuousOn_of_continuous
      (smithAdjKernelCutoff_contDiff hδ A hη hηc coeff).continuous.continuousOn
  obtain ⟨r, hr, hdist⟩ := Metric.uniformContinuousOn_iff.mp hG_uc ε hε
  refine ⟨r, hr, fun u x₁ x₂ hx₁₂ ↦ ?_⟩
  rw [← integral_sub (hint u x₁) (hint u x₂), L1.norm_eq_integral_norm u]
  refine (norm_integral_le_of_norm_le ((L1.integrable_coeFn u).norm.const_mul ε)
    ((ae_restrict_mem U.isOpen.measurableSet).mono fun z hzU ↦ ?_)).trans_eq
    (integral_const_mul ε _)
  have hxz : dist (G x₁.val z) (G x₂.val z) < ε :=
    hdist (x₁.val, z) ⟨x₁.property, subset_closure hzU⟩
        (x₂.val, z) ⟨x₂.property, subset_closure hzU⟩
      (by simpa [Prod.dist_eq, Subtype.dist_eq] using hx₁₂)
  rw [← sub_apply]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (dist_eq_norm (G x₁.val z) (G x₂.val z) ▸ hxz.le) (norm_nonneg _))

/-- Integral operator with kernel `smithAdjKernelCutoff`, mapping `L¹(U; V)` continuously into
bounded continuous functions `closure U →ᵇ V`. -/
def smithAdjOpBCF (μ : Measure E) (δ : ℝ) (hδ : δ ≠ 0) (A : E →L[ℝ] (V →L[ℝ] W))
    (η : E → ℝ) (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) {l : ℕ}
    (coeff : (Fin (l + 1) → Fin (Module.finrank ℝ E)) →
      (Fin l → Fin (Module.finrank ℝ E)) → (W →L[ℝ] V))
    (U : TopologicalSpace.Opens E) (hU : Bornology.IsBounded (U : Set E)) :
    (E →₁[μ.restrict (U : Set E)] V) →L[ℝ] (closure (U : Set E) →ᵇ V) :=
  let hdata := integrableOn_smithAdjKernelCutoff_apply (V := V) μ hδ A hη hηc coeff U hU
  let M := Classical.choose hdata
  have hM0 : 0 ≤ M := (Classical.choose_spec hdata).1
  have hres := (Classical.choose_spec hdata).2.2
  have hcont (u : E →₁[μ.restrict (U : Set E)] V) :
      Continuous (fun x : closure (U : Set E) ↦
        ∫ z in (U : Set E), smithAdjKernelCutoff δ A η coeff x.val z (u z) ∂μ) := by
    rw [Metric.continuous_iff]
    intro x₀ ε hε
    have hε' : 0 < ε / (2 * (‖u‖ + 1)) := by positivity
    obtain ⟨r, hr, hbd⟩ := smithAdjKernelCutoff_equicontinuous_bound μ hδ A hη hηc coeff U hU
      (fun w y ↦ (hres w y).1) hε'
    refine ⟨r, hr, fun x hx ↦ ?_⟩
    have hle := hbd u x x₀ hx
    rw [← dist_eq_norm] at hle
    calc dist (∫ z in (U : Set E), smithAdjKernelCutoff δ A η coeff x.val z (u z) ∂μ)
          (∫ z in (U : Set E), smithAdjKernelCutoff δ A η coeff x₀.val z (u z) ∂μ)
        ≤ ε / (2 * (‖u‖ + 1)) * ‖u‖ := hle
      _ ≤ ε / 2 := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith [norm_nonneg u]
      _ < ε := half_lt_self hε
  let F (u : E →₁[μ.restrict (U : Set E)] V) : closure (U : Set E) →ᵇ V :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun x ↦ ∫ z in (U : Set E), smithAdjKernelCutoff δ A η coeff x.val z (u z) ∂μ)
      (hcont u) (M * ‖u‖) fun x ↦ (hres u x).2
  ({ toFun := F
     map_add' := fun u₁ u₂ ↦ by
       ext x; simp only [F, BoundedContinuousFunction.coe_ofNormedAddCommGroup, add_apply]
       have hcongr : (fun z ↦ smithAdjKernelCutoff δ A η coeff x.val z ((u₁ + u₂ : _) z))
           =ᵐ[μ.restrict (U : Set E)] fun z ↦
             smithAdjKernelCutoff δ A η coeff x.val z (u₁ z) +
               smithAdjKernelCutoff δ A η coeff x.val z (u₂ z) := by
         filter_upwards [Lp.coeFn_add u₁ u₂] with z hz
         rw [hz, Pi.add_apply, map_add]
       exact (integral_congr_ae hcongr).trans (integral_add (hres u₁ x).1 (hres u₂ x).1)
     map_smul' := fun c u ↦ by
       ext x; simp only [F, BoundedContinuousFunction.coe_ofNormedAddCommGroup, smul_apply,
         RingHom.id_apply]
       have hcongr : (fun z ↦ smithAdjKernelCutoff δ A η coeff x.val z ((c • u : _) z))
           =ᵐ[μ.restrict (U : Set E)] fun z ↦
             c • smithAdjKernelCutoff δ A η coeff x.val z (u z) := by
         filter_upwards [Lp.coeFn_smul c u] with z hz
         rw [hz, Pi.smul_apply, map_smul]
       exact (integral_congr_ae hcongr).trans (integral_smul c _) } :
      (E →₁[μ.restrict (U : Set E)] V) →ₗ[ℝ] (closure (U : Set E) →ᵇ V)).mkContinuous M
    fun u ↦ BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _
      (mul_nonneg hM0 (norm_nonneg u)) fun x ↦ (hres u x).2

/-- Pointwise evaluation formula for `smithAdjOpBCF`. -/
theorem smithAdjOpBCF_apply (μ : Measure E) (δ : ℝ) (hδ : δ ≠ 0)
    (A : E →L[ℝ] (V →L[ℝ] W)) (η : E → ℝ) (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    {l : ℕ} (coeff : (Fin (l + 1) → Fin (Module.finrank ℝ E)) →
      (Fin l → Fin (Module.finrank ℝ E)) → (W →L[ℝ] V))
    (U : TopologicalSpace.Opens E) (hU : Bornology.IsBounded (U : Set E))
    (u : E →₁[μ.restrict (U : Set E)] V) (x : closure (U : Set E)) :
    smithAdjOpBCF μ δ hδ A η hη hηc coeff U hU u x =
      ∫ z in (U : Set E), smithAdjKernelCutoff δ A η coeff x.val z (u z) ∂μ := by
  unfold smithAdjOpBCF; rfl

/-- `smithAdjOpBCF` is a compact linear operator whenever `V` is finite-dimensional. -/
theorem isCompactOperator_smithAdjOpBCF [FiniteDimensional ℝ V] (μ : Measure E)
    (δ : ℝ) (hδ : δ ≠ 0) (A : E →L[ℝ] (V →L[ℝ] W)) (η : E → ℝ) (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η) {l : ℕ}
    (coeff : (Fin (l + 1) → Fin (Module.finrank ℝ E)) →
      (Fin l → Fin (Module.finrank ℝ E)) → (W →L[ℝ] V))
    (U : TopologicalSpace.Opens E) (hU : Bornology.IsBounded (U : Set E)) :
    IsCompactOperator (smithAdjOpBCF (V := V) μ δ hδ A η hη hηc coeff U hU) := by
  let T := smithAdjOpBCF (V := V) μ δ hδ A η hη hηc coeff U hU
  have _ : CompactSpace (closure (U : Set E)) :=
    isCompact_iff_compactSpace.mp hU.isCompact_closure
  change IsCompactOperator (T : _ →L[ℝ] _).toLinearMap
  rw [isCompactOperator_iff_isCompact_closure_image_closedBall _ one_pos]
  have hint : ∀ (u : E →₁[μ.restrict (U : Set E)] V) (x : closure (U : Set E)),
      IntegrableOn (fun z ↦ smithAdjKernelCutoff δ A η coeff x.val z (u z)) (U : Set E) μ :=
    fun u x ↦ ((Classical.choose_spec (integrableOn_smithAdjKernelCutoff_apply (V := V)
      μ hδ A hη hηc coeff U hU)).2.2 u x).1
  refine BoundedContinuousFunction.arzela_ascoli (Metric.closedBall (0 : V) ‖T‖)
    (isCompact_closedBall (0 : V) ‖T‖) ((T : _ →L[ℝ] _).toLinearMap '' Metric.closedBall 0 1)
    ?_ ?_
  · rintro _ x ⟨u, hu, rfl⟩
    rw [mem_closedBall_zero_iff]
    exact ((T u).norm_coe_le_norm x).trans ((T.le_opNorm u).trans
      (mul_le_of_le_one_right (norm_nonneg T) (by simpa [mem_closedBall_zero_iff] using hu)))
  · intro x₀
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    obtain ⟨r, hr, hbd⟩ := smithAdjKernelCutoff_equicontinuous_bound μ hδ A hη hηc coeff U hU
      hint (half_pos hε)
    refine ⟨r, hr, fun x hx ⟨_, ⟨u, hu, rfl⟩⟩ ↦ ?_⟩
    have hu1 : ‖u‖ ≤ 1 := by simpa [mem_closedBall_zero_iff] using hu
    calc dist (T u x₀) (T u x)
        = ‖T u x₀ - T u x‖ := dist_eq_norm _ _
      _ ≤ (ε / 2) * ‖u‖ := by
          simpa [T, smithAdjOpBCF_apply] using hbd u x₀ x (by simpa [dist_comm] using hx)
      _ ≤ ε / 2 := mul_le_of_le_one_right (half_pos hε).le hu1
      _ < ε := half_lt_self hε

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private def closureExt (U : TopologicalSpace.Opens E) (g : closure (U : Set E) →ᵇ V) :
    E → V :=
  Function.extend Subtype.val (g : closure (U : Set E) → V) 0

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedSpace ℝ V] [MeasurableSpace E]
  [BorelSpace E] in
private theorem closureExt_of_mem (U : TopologicalSpace.Opens E) (g : closure (U : Set E) →ᵇ V)
    {x : E} (hx : x ∈ closure (U : Set E)) : closureExt U g x = g ⟨x, hx⟩ :=
  Subtype.val_injective.extend_apply g 0 ⟨x, hx⟩

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedSpace ℝ V] [MeasurableSpace E]
  [BorelSpace E] in
private theorem closureExt_of_notMem (U : TopologicalSpace.Opens E) (g : closure (U : Set E) →ᵇ V)
    {x : E} (hx : x ∉ closure (U : Set E)) : closureExt U g x = 0 :=
  Function.extend_apply' (g : closure (U : Set E) → V) (0 : E → V) x
    fun ⟨⟨_, hy⟩, h⟩ ↦ hx (h ▸ hy)

omit [NormedSpace ℝ V] in
private theorem closureExt_memLp (μ : Measure E) [μ.IsAddHaarMeasure]
    (U : TopologicalSpace.Opens E) (hU : Bornology.IsBounded (U : Set E))
    (g : closure (U : Set E) →ᵇ V) :
    MemLp (closureExt U g) 1 (μ.restrict (U : Set E)) := by
  classical
  have _ : IsFiniteMeasure (μ.restrict (U : Set E)) := ⟨by simpa using hU.measure_lt_top⟩
  have hcontOn : ContinuousOn (closureExt U g) (closure (U : Set E)) := by
    refine continuousOn_iff_continuous_domRestrict.mpr ?_
    have hsub : (closure (U : Set E)).domRestrict (closureExt U g) = g := by
      ext ⟨x, hx⟩; exact closureExt_of_mem U g hx
    rw [hsub]; exact g.continuous
  have heq : (closure (U : Set E)).indicator (closureExt U g) = closureExt U g := by
    ext x
    by_cases hx : x ∈ closure (U : Set E)
    · simp [hx]
    · simp [hx, closureExt_of_notMem U g hx]
  have haesm : AEStronglyMeasurable (closureExt U g) (μ.restrict (U : Set E)) :=
    (heq ▸ (aestronglyMeasurable_indicator_iff isClosed_closure.measurableSet).mpr
      (hcontOn.aestronglyMeasurable isClosed_closure.measurableSet)).restrict
  exact MemLp.of_bound haesm ‖g‖ (.of_forall fun x ↦ by
    by_cases hx : x ∈ closure (U : Set E)
    · rw [closureExt_of_mem U g hx]; exact g.norm_coe_le_norm ⟨x, hx⟩
    · rw [closureExt_of_notMem U g hx, norm_zero]; exact norm_nonneg g)

private def bcfClosureToL1CLM (μ : Measure E) [μ.IsAddHaarMeasure]
    (U : TopologicalSpace.Opens E) (hU : Bornology.IsBounded (U : Set E)) :
    (closure (U : Set E) →ᵇ V) →L[ℝ] (E →₁[μ.restrict (U : Set E)] V) :=
  ({ toFun := fun g ↦ (closureExt_memLp μ U hU g).toLp (closureExt U g)
     map_add' := fun g₁ g₂ ↦ Lp.ext <| by
       classical
       filter_upwards [(closureExt_memLp μ U hU (g₁ + g₂)).coeFn_toLp,
         Lp.coeFn_add ((closureExt_memLp μ U hU g₁).toLp (closureExt U g₁))
           ((closureExt_memLp μ U hU g₂).toLp (closureExt U g₂)),
         (closureExt_memLp μ U hU g₁).coeFn_toLp,
         (closureExt_memLp μ U hU g₂).coeFn_toLp] with x h12 hadd h1 h2
       rw [h12, hadd, Pi.add_apply, h1, h2]
       by_cases hx : x ∈ closure (U : Set E)
       · simp [closureExt_of_mem U _ hx]
       · simp [closureExt_of_notMem U _ hx]
     map_smul' := fun c g ↦ Lp.ext <| by
       classical
       filter_upwards [(closureExt_memLp μ U hU (c • g)).coeFn_toLp,
         Lp.coeFn_smul c ((closureExt_memLp μ U hU g).toLp (closureExt U g)),
         (closureExt_memLp μ U hU g).coeFn_toLp] with x hcg hsm hg
       rw [hcg, RingHom.id_apply, hsm, Pi.smul_apply, hg]
       by_cases hx : x ∈ closure (U : Set E)
       · simp [closureExt_of_mem U _ hx]
       · simp [closureExt_of_notMem U _ hx] } :
      (closure (U : Set E) →ᵇ V) →ₗ[ℝ] (E →₁[μ.restrict (U : Set E)] V)).mkContinuous
    ((μ.restrict (U : Set E)).real Set.univ) fun g ↦ by
      classical
      have _ : IsFiniteMeasure (μ.restrict (U : Set E)) := ⟨by simpa using hU.measure_lt_top⟩
      rw [LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp]
      have h0 : eLpNorm (closureExt U g) 1 (μ.restrict (U : Set E)) ≤
          (μ.restrict (U : Set E)) Set.univ * ENNReal.ofReal ‖g‖ := by
        simpa only [ENNReal.toReal_one, inv_one, ENNReal.rpow_one] using
          eLpNorm_le_of_ae_bound (p := 1) (closureExt_memLp μ U hU g).aestronglyMeasurable
            (.of_forall fun x ↦ by
              by_cases hx : x ∈ closure (U : Set E)
              · rw [closureExt_of_mem U g hx]; exact g.norm_coe_le_norm ⟨x, hx⟩
              · rw [closureExt_of_notMem U g hx, norm_zero]; exact norm_nonneg g)
      exact (ENNReal.toReal_mono
        (ENNReal.mul_ne_top (measure_lt_top _ _).ne ENNReal.ofReal_ne_top) h0).trans_eq <| by
        rw [ENNReal.toReal_mul, measureReal_def, ENNReal.toReal_ofReal (norm_nonneg g)]

private theorem bcfClosureToL1CLM_ae (μ : Measure E) [μ.IsAddHaarMeasure]
    (U : TopologicalSpace.Opens E) (hU : Bornology.IsBounded (U : Set E))
    (g : closure (U : Set E) →ᵇ V) :
    (bcfClosureToL1CLM μ U hU g : E → V) =ᵐ[μ.restrict (U : Set E)] closureExt U g := by
  unfold bcfClosureToL1CLM
  exact (closureExt_memLp μ U hU g).coeFn_toLp

/-- The adjoint smooth truncated Smith integral operator acting on `L¹(U; V)`. -/
def smithAdjOpL1 (μ : Measure E) [μ.IsAddHaarMeasure] (δ : ℝ) (hδ : δ ≠ 0)
    (A : E →L[ℝ] (V →L[ℝ] W)) (η : E → ℝ) (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    {l : ℕ} (coeff : (Fin (l + 1) → Fin (Module.finrank ℝ E)) →
      (Fin l → Fin (Module.finrank ℝ E)) → (W →L[ℝ] V))
    (U : TopologicalSpace.Opens E) (hU : Bornology.IsBounded (U : Set E)) :
    (E →₁[μ.restrict (U : Set E)] V) →L[ℝ] (E →₁[μ.restrict (U : Set E)] V) :=
  (bcfClosureToL1CLM μ U hU).comp (smithAdjOpBCF μ δ hδ A η hη hηc coeff U hU)

/-- Almost-everywhere evaluation formula for `smithAdjOpL1` on `U`. -/
theorem smithAdjOpL1_ae (μ : Measure E) [μ.IsAddHaarMeasure] (δ : ℝ) (hδ : δ ≠ 0)
    (A : E →L[ℝ] (V →L[ℝ] W)) (η : E → ℝ) (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    {l : ℕ} (coeff : (Fin (l + 1) → Fin (Module.finrank ℝ E)) →
      (Fin l → Fin (Module.finrank ℝ E)) → (W →L[ℝ] V))
    (U : TopologicalSpace.Opens E) (hU : Bornology.IsBounded (U : Set E))
    (u : E →₁[μ.restrict (U : Set E)] V) :
    (smithAdjOpL1 μ δ hδ A η hη hηc coeff U hU u : E → V) =ᵐ[μ.restrict (U : Set E)]
      fun x ↦ ∫ z in (U : Set E), smithAdjKernelCutoff δ A η coeff x z (u z) ∂μ := by
  unfold smithAdjOpL1
  dsimp only [ContinuousLinearMap.comp_apply]
  filter_upwards [bcfClosureToL1CLM_ae μ U hU (smithAdjOpBCF μ δ hδ A η hη hηc coeff U hU u),
    ae_restrict_mem U.isOpen.measurableSet] with x hx1 hxU
  rw [hx1, closureExt_of_mem U _ (subset_closure hxU)]
  exact smithAdjOpBCF_apply μ δ hδ A η hη hηc coeff U hU u ⟨x, subset_closure hxU⟩

/-- `smithAdjOpL1` is a compact linear operator on `L¹(U; V)` whenever `V` is
finite-dimensional. -/
theorem isCompactOperator_smithAdjOpL1 [FiniteDimensional ℝ V] (μ : Measure E)
    [μ.IsAddHaarMeasure] (δ : ℝ) (hδ : δ ≠ 0) (A : E →L[ℝ] (V →L[ℝ] W))
    (η : E → ℝ) (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) {l : ℕ}
    (coeff : (Fin (l + 1) → Fin (Module.finrank ℝ E)) →
      (Fin l → Fin (Module.finrank ℝ E)) → (W →L[ℝ] V))
    (U : TopologicalSpace.Opens E) (hU : Bornology.IsBounded (U : Set E)) :
    IsCompactOperator (smithAdjOpL1 (V := V) μ δ hδ A η hη hηc coeff U hU) :=
  (isCompactOperator_smithAdjOpBCF μ δ hδ A η hη hηc coeff U hU).clm_comp
    (bcfClosureToL1CLM μ U hU)

end SmithAdjOperator

/-! ### Section 4: Uniform Riesz-Potential Remainder Estimate -/

section RemainderEstimate

variable {E V W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Uniform `L¹` Riesz-potential remainder estimate for `smithKernel - smithKernelCutoff` on any
bounded open set `U` with a constant independent of `δ > 0`. -/
theorem setLIntegral_smithKernel_sub_smithKernelCutoff_le
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    (hd : 1 ≤ Module.finrank ℝ E) (U : TopologicalSpace.Opens E)
    (hU : Bornology.IsBounded (U : Set E)) {η : E → ℝ} (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η) {l : ℕ}
    (coeff : (Fin (l + 1) → Fin (Module.finrank ℝ E)) →
      (Fin l → Fin (Module.finrank ℝ E)) → (W →L[ℝ] V)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {δ : ℝ}, 0 < δ → ∀ {g : E → W},
      ContinuousOn g (U : Set E) → IntegrableOn g (U : Set E) μ →
        ∫⁻ x in (U : Set E),
          ‖∫ z in (U : Set E),
            (smithKernel η coeff x z - smithKernelCutoff δ η coeff x z) (g z) ∂μ‖ₑ ∂μ ≤
          ENNReal.ofReal (C * δ) * ∫⁻ z in (U : Set E), ‖g z‖ₑ ∂μ := by
  have _ : Nontrivial E := Module.finrank_pos_iff.mp hd
  obtain ⟨C₁, hC₁, hbd⟩ := smithKernel_norm_bound (U : Set E) hU hη hηc coeff
  let d : ℕ := Module.finrank ℝ E
  let C : ℝ := C₁ * ((d : ℝ) * μ.real (Metric.ball (0 : E) 1) * Real.sqrt 2)
  refine ⟨C, by positivity, fun {δ} hδ {g} hg_cont hg_int ↦ ?_⟩
  let Φ : E → E → ℝ≥0∞ := fun x z ↦
    if ‖z - x‖ < Real.sqrt 2 * δ then ENNReal.ofReal C₁ * ‖z - x‖ₑ ^ (1 - (d : ℝ)) else 0
  have hΦ_meas : Measurable (Function.uncurry Φ) := by
    have hopen : IsOpen {p : E × E | ‖p.2 - p.1‖ < Real.sqrt 2 * δ} :=
      isOpen_Iio.preimage (continuous_snd.sub continuous_fst).norm
    refine Measurable.ite hopen.measurableSet ?_ measurable_const
    exact measurable_const.mul
      ((continuous_snd.sub continuous_fst).eNorm.measurable.pow_const (1 - (d : ℝ)))
  have hΦ_x_meas (z : E) : Measurable (fun x ↦ Φ x z) :=
    hΦ_meas.comp (measurable_id.prodMk measurable_const)
  have _ : IsFiniteMeasure (μ.restrict (U : Set E)) := ⟨by simpa using hU.measure_lt_top⟩
  have hg_aem : AEStronglyMeasurable g (μ.restrict (U : Set E)) :=
    hg_cont.aestronglyMeasurable U.isOpen.measurableSet
  have hg_norm_aem : AEMeasurable (fun z ↦ ‖g z‖ₑ) (μ.restrict (U : Set E)) :=
    hg_aem.eNorm
  have h_pt (x : E) (hx : x ∈ (U : Set E)) (z : E) :
      ‖(smithKernel η coeff x z - smithKernelCutoff δ η coeff x z) (g z)‖ₑ ≤
        Φ x z * ‖g z‖ₑ := by
    by_cases hzx : z = x
    · subst hzx
      simp [smithKernelCutoff_def]
    · by_cases hlt : ‖z - x‖ < Real.sqrt 2 * δ
      · have hpos : 0 < ‖x - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hzx))
        have hker : ‖smithKernel η coeff x z - smithKernelCutoff δ η coeff x z‖ ≤
            C₁ * ‖x - z‖ ^ (1 - (d : ℝ)) := by
          rw [smithKernelCutoff_def,
            show smithKernel η coeff x z - radialCutoff δ x z • smithKernel η coeff x z =
              (1 - radialCutoff δ x z) • smithKernel η coeff x z from by rw [sub_smul, one_smul],
            norm_smul, Real.norm_eq_abs]
          exact (mul_le_mul (abs_le.mpr ⟨by linarith [radialCutoff_le_one δ x z],
            by linarith [radialCutoff_nonneg δ x z]⟩) (hbd x hx z) (norm_nonneg _)
            zero_le_one).trans_eq (one_mul _)
        have hle_real : ‖(smithKernel η coeff x z - smithKernelCutoff δ η coeff x z) (g z)‖ ≤
            C₁ * ‖x - z‖ ^ (1 - (d : ℝ)) * ‖g z‖ :=
          (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right hker (norm_nonneg _))
        rw [← ofReal_norm]
        refine (ENNReal.ofReal_le_ofReal hle_real).trans_eq ?_
        rw [ENNReal.ofReal_mul (mul_nonneg hC₁ (Real.rpow_nonneg hpos.le _)),
          ENNReal.ofReal_mul hC₁, ← ENNReal.ofReal_rpow_of_pos hpos, ofReal_norm, ofReal_norm,
          eNorm_sub_rev]
        simp [Φ, hlt]
      · rw [smithKernelCutoff_eq_of_le hδ coeff (not_lt.mp hlt), sub_self, zero_apply, eNorm_zero]
        exact zero_le
  have h1 : ∫⁻ x in (U : Set E),
      ‖∫ z in (U : Set E),
        (smithKernel η coeff x z - smithKernelCutoff δ η coeff x z) (g z) ∂μ‖ₑ ∂μ ≤
      ∫⁻ x in (U : Set E), ∫⁻ z in (U : Set E), Φ x z * ‖g z‖ₑ ∂μ ∂μ := by
    refine setLIntegral_mono_ae' U.isOpen.measurableSet (.of_forall fun x hx ↦ ?_)
    exact (eNorm_integral_le_lintegral_eNorm _).trans
      (lintegral_mono fun z ↦ h_pt x hx z)
  have hswap : ∫⁻ x in (U : Set E), ∫⁻ z in (U : Set E), Φ x z * ‖g z‖ₑ ∂μ ∂μ =
      ∫⁻ z in (U : Set E), ∫⁻ x in (U : Set E), Φ x z * ‖g z‖ₑ ∂μ ∂μ :=
    lintegral_lintegral_swap
      ((hΦ_meas.aemeasurable).mul (hg_norm_aem.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd))
  have hinner (z : E) : ∫⁻ x in (U : Set E), Φ x z ∂μ ≤ ENNReal.ofReal (C * δ) := by
    have hle_ball : ∫⁻ x in (U : Set E), Φ x z ∂μ ≤
        ∫⁻ x in Metric.closedBall z (Real.sqrt 2 * δ),
          ENNReal.ofReal C₁ * ‖z - x‖ₑ ^ (1 - (d : ℝ)) ∂μ := by
      rw [← lintegral_indicator measurableSet_closedBall]
      refine setLIntegral_le_lintegral _ _ |>.trans' (lintegral_mono fun x ↦ ?_)
      by_cases hlt : ‖z - x‖ < Real.sqrt 2 * δ
      · have hxmem : x ∈ Metric.closedBall z (Real.sqrt 2 * δ) := by
          simpa [mem_closedBall, dist_eq_norm, norm_sub_rev] using hlt.le
        simp [Φ, hlt, Set.indicator_of_mem hxmem]
      · simp [Φ, hlt]
    refine hle_ball.trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      TauCeti.setLIntegral_closedBall_enorm_sub_rpow (by linarith : -(d : ℝ) < 1 - (d : ℝ))
        (by positivity) z,
      ← ENNReal.ofReal_mul hC₁]
    refine ENNReal.ofReal_le_ofReal ?_
    have hadd : (d : ℝ) + (1 - (d : ℝ)) = 1 := by ring
    rw [hadd, Real.rpow_one, div_one]
    exact le_of_eq (by dsimp only [C]; ring)
  calc ∫⁻ x in (U : Set E),
        ‖∫ z in (U : Set E),
          (smithKernel η coeff x z - smithKernelCutoff δ η coeff x z) (g z) ∂μ‖ₑ ∂μ
      ≤ ∫⁻ x in (U : Set E), ∫⁻ z in (U : Set E), Φ x z * ‖g z‖ₑ ∂μ ∂μ := h1
    _ = ∫⁻ z in (U : Set E), ∫⁻ x in (U : Set E), Φ x z * ‖g z‖ₑ ∂μ ∂μ := hswap
    _ = ∫⁻ z in (U : Set E), (∫⁻ x in (U : Set E), Φ x z ∂μ) * ‖g z‖ₑ ∂μ := by
        refine lintegral_congr fun z ↦ lintegral_mul_const _ (hΦ_x_meas z)
    _ ≤ ∫⁻ z in (U : Set E), ENNReal.ofReal (C * δ) * ‖g z‖ₑ ∂μ :=
        lintegral_mono fun z ↦ by gcongr; exact hinner z
    _ = ENNReal.ofReal (C * δ) * ∫⁻ z in (U : Set E), ‖g z‖ₑ ∂μ :=
        lintegral_const_mul'' _ hg_norm_aem

end RemainderEstimate

/-! ### Section 5: Non-Vacuity Witness on the Planar Unit Ball -/

section Witnesses

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` with `fullGradSymbol`, `Metric.ball 0 1`,
and `δ = 1`: verifies joint smoothness of `smithAdjKernelCutoff`, integration by parts on `id`,
compactness of `smithAdjOpBCF` and `smithAdjOpL1`, and the uniform remainder bound. -/
private theorem smithCutoffOperator_unitBall2D_witness :
    let E := EuclideanSpace ℝ (Fin 2)
    let U : TopologicalSpace.Opens E := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    let η := ballMollifier (volume : Measure E) (0 : E) one_pos
    let hη := ballMollifier_contDiff (volume : Measure E) 0 one_pos
    let hηc := ballMollifier_hasCompactSupport (volume : Measure E) 0 one_pos
    let A := fullGradSymbol E E
    let coeff : (Fin 1 → Fin (Module.finrank ℝ E)) → (Fin 0 → Fin (Module.finrank ℝ E)) →
        ((E →L[ℝ] E) →L[ℝ] E) :=
      fun f _ ↦ ContinuousLinearMap.apply ℝ E (stdOrthonormalBasis ℝ E (f 0))
    ContDiff ℝ ∞ (fun p : E × E ↦ smithAdjKernelCutoff (1 : ℝ) A η coeff p.1 p.2) ∧
    (∀ x ∈ (U : Set E),
      ∫ z in (U : Set E), smithKernelCutoff 1 η coeff x z (firstOrderApply A id z) ∂volume =
        ∫ z in (U : Set E), smithAdjKernelCutoff 1 A η coeff x z (id z) ∂volume) ∧
    IsCompactOperator (smithAdjOpBCF volume 1 one_ne_zero A η hη hηc coeff U isBounded_ball) ∧
    IsCompactOperator (smithAdjOpL1 volume 1 one_ne_zero A η hη hηc coeff U isBounded_ball) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ {δ : ℝ}, 0 < δ → ∀ {g : E → (E →L[ℝ] E)},
      ContinuousOn g (U : Set E) → IntegrableOn g (U : Set E) volume →
        ∫⁻ x in (U : Set E),
          ‖∫ z in (U : Set E),
            (smithKernel η coeff x z - smithKernelCutoff δ η coeff x z) (g z) ∂volume‖ₑ ∂volume ≤
          ENNReal.ofReal (C * δ) * ∫⁻ z in (U : Set E), ‖g z‖ₑ ∂volume) := by
  intro E U η hη hηc A coeff
  have hηU : tsupport η ⊆ (U : Set E) :=
    ballMollifier_tsupport_subset_ball (volume : Measure E) 0 one_pos
  have hd : 1 ≤ Module.finrank ℝ E := by
    simp [E]
  refine ⟨smithAdjKernelCutoff_contDiff one_ne_zero A hη hηc coeff,
    fun x hx ↦ setIntegral_smithKernelCutoff_firstOrderApply U.isOpen one_ne_zero A hη hηc coeff
      (fun y hy t ht ↦ (convex_ball (0 : E) 1) (hηU hy) hx
        (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)) contDiff_id.contDiffOn,
    isCompactOperator_smithAdjOpBCF volume 1 one_ne_zero A η hη hηc coeff U isBounded_ball,
    isCompactOperator_smithAdjOpL1 volume 1 one_ne_zero A η hη hηc coeff U isBounded_ball,
    setLIntegral_smithKernel_sub_smithKernelCutoff_le hd U isBounded_ball hη hηc coeff⟩

end Witnesses

end PaperLib.OperatorBV

end
