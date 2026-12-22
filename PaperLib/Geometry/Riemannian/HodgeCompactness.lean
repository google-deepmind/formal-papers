/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.HodgeSobolev
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

import Mathlib.Algebra.Order.Chebyshev
import PaperLib.Analysis.Pseudodifferential.SobolevCalculus.Elliptic
import TauCeti.Analysis.Sobolev.BesselPotential.MatrixMultiplier
import TauCeti.Analysis.Sobolev.BesselPotential.Rellich.Basic

/-!
# Compactness of the Hodge Inclusion `HodgeH1 → HodgeL2`

This module establishes the first elliptic-PDE pillar for the Hodge theorem on a compact oriented
boundaryless Riemannian manifold `(M, g, o)` of positive dimension `m = k + l`:

1. Real-to-complex Schwartz cutoffs (`realToComplexSchwartz`, `bumpToComplexSchwartz`) and the
   compatibility of `Op_s(c.localSymbol hkl)` with `SmoothForm.hodgeLaplacian` on Schwartz charts.
2. Chart `H¹` energy bounds for `d` and `d*` on localized test forms, yielding the `H⁻¹` duality
   bound `‖Op_1(c.localSymbol hkl) (u_φ)‖_{H⁻¹} ≤ C ‖toV φ‖_{H¹}`.
3. Local elliptic `H¹` localization `localizeH1 : HodgeH1 o hkl →L[ℝ] H^{1}(CoordinateSpace m,
   FormFiber m k)` via `ClassicalSymbol.exists_norm_smulLeftCLM_le_quantizeSobolev`.
4. Rellich compactness of the global inclusion `isCompactOperator_hodgeInc : IsCompactOperator
   (hodgeInc o hkl)` via a finite `HodgeCover` factorization and
   `BesselPotentialSpace.isCompactOperator_inclusion_comp_smulLeftCLM`.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Module PaperLib Set
open scoped ContDiff Manifold InnerProductSpace Topology ENNReal SchwartzMap
  BesselPotentialSpace Real

namespace TauCeti

/-! ### Section 1: Real-to-complex Schwartz cutoffs and Bessel-potential multiplication -/

section SchwartzCutoffs

variable {m k : ℕ}

/-- Lift a smooth compactly supported real function on `CoordinateSpace m` to a complex scalar
Schwartz function. -/
def realToComplexSchwartz (f : CoordinateSpace m → ℝ) (hf : ContDiff ℝ ∞ f)
    (hsupp : HasCompactSupport f) : 𝓢(CoordinateSpace m, ℂ) :=
  HasCompactSupport.toSchwartzMap (f := fun y ↦ (f y : ℂ))
    (hsupp.comp_left Complex.ofReal_zero)
    (Complex.ofRealCLM.contDiff.comp hf)

@[simp]
theorem realToComplexSchwartz_apply (f : CoordinateSpace m → ℝ) (hf : ContDiff ℝ ∞ f)
    (hsupp : HasCompactSupport f) (y : CoordinateSpace m) :
    realToComplexSchwartz f hf hsupp y = (f y : ℂ) :=
  HasCompactSupport.toSchwartzMap_toFun _ _ y

theorem hasCompactSupport_realToComplexSchwartz (f : CoordinateSpace m → ℝ) (hf : ContDiff ℝ ∞ f)
    (hsupp : HasCompactSupport f) :
    HasCompactSupport (realToComplexSchwartz f hf hsupp : CoordinateSpace m → ℂ) := by
  have hEq : (realToComplexSchwartz f hf hsupp : CoordinateSpace m → ℂ) = fun y ↦ (f y : ℂ) :=
    funext (realToComplexSchwartz_apply f hf hsupp)
  rw [hEq]
  exact hsupp.comp_left Complex.ofReal_zero

theorem tsupport_realToComplexSchwartz_subset (f : CoordinateSpace m → ℝ) (hf : ContDiff ℝ ∞ f)
    (hsupp : HasCompactSupport f) :
    tsupport (realToComplexSchwartz f hf hsupp : CoordinateSpace m → ℂ) ⊆ tsupport f := by
  refine closure_minimal (fun y hy ↦ subset_tsupport _ fun h0 ↦ hy ?_) (isClosed_tsupport f)
  simp [h0]

/-- View a `ContDiffBump` on `CoordinateSpace m` as a complex scalar Schwartz function. -/
def bumpToComplexSchwartz {x₀ : CoordinateSpace m} (b : ContDiffBump x₀) :
    𝓢(CoordinateSpace m, ℂ) :=
  realToComplexSchwartz b b.contDiff b.hasCompactSupport

@[simp]
theorem bumpToComplexSchwartz_apply {x₀ : CoordinateSpace m} (b : ContDiffBump x₀)
    (y : CoordinateSpace m) :
    bumpToComplexSchwartz b y = (b y : ℂ) :=
  realToComplexSchwartz_apply b b.contDiff b.hasCompactSupport y

theorem hasCompactSupport_bumpToComplexSchwartz {x₀ : CoordinateSpace m} (b : ContDiffBump x₀) :
    HasCompactSupport (bumpToComplexSchwartz b : CoordinateSpace m → ℂ) :=
  hasCompactSupport_realToComplexSchwartz b b.contDiff b.hasCompactSupport

theorem tsupport_bumpToComplexSchwartz_subset {x₀ : CoordinateSpace m} (b : ContDiffBump x₀) :
    tsupport (bumpToComplexSchwartz b : CoordinateSpace m → ℂ) ⊆ Metric.closedBall x₀ b.rOut := by
  refine (tsupport_realToComplexSchwartz_subset b b.contDiff b.hasCompactSupport).trans ?_
  rw [b.tsupport_eq]

/-- Multiplication by a Schwartz function `φ` on `H^s` agrees with pointwise multiplication on
Schwartz functions. -/
theorem smulLeftCLM_toBesselPotentialSpaceCLM (s : ℝ) (φ : 𝓢(CoordinateSpace m, ℂ))
    (u : 𝓢(CoordinateSpace m, FormFiber m k)) :
    BesselPotentialSpace.smulLeftCLM s φ (SchwartzMap.toBesselPotentialSpaceCLM s 2 u) =
      SchwartzMap.toBesselPotentialSpaceCLM s 2
        (SchwartzMap.smulLeftCLM (FormFiber m k) (φ : CoordinateSpace m → ℂ) u) :=
  BesselPotentialSpace.smulLeftCLM_toBesselPotentialSpaceCLM φ u

theorem norm_fiberRe_le (z : FormFiber m k) : ‖fiberRe m k z‖ ≤ ‖z‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg z)]
  intro s
  rw [fiberRe_apply, Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm (z s)).trans (PiLp.norm_apply_le z s)

theorem norm_fiberIm_le (z : FormFiber m k) : ‖fiberIm m k z‖ ≤ ‖z‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg z)]
  intro s
  rw [fiberIm_apply, Real.norm_eq_abs]
  exact (Complex.abs_im_le_norm (z s)).trans (PiLp.norm_apply_le z s)

end SchwartzCutoffs

/-! ### Section 2: Chart `H¹` energy bounds and `H⁻¹` duality estimate for `Op(localSymbol)` -/

section ChartH1Bounds

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {m k l : ℕ} {o : Manifold.Orientation I M (Fin m)}

/-- Compactly supported Schwartz function `y ↦ bumpLoc c y • realToFiber (W (formInBall φ y))`. -/
def weightSchwartz (c : HodgeChart I o) (hkl : k + l = m) (φ : SmoothForm I M ℝ k) :
    𝓢(CoordinateSpace m, FormFiber m k) :=
  HasCompactSupport.toSchwartzMap
    (f := fun y ↦ bumpLoc c y • realToFiber m k (c.weightMat k y (c.formInBall φ.val y)))
    ((bumpLoc c).hasCompactSupport.smul_right)
    (by
      refine contDiff_bump_smul (bumpLoc c) (R := c.R)
        (by rw [bumpLoc_rOut]; linarith [c.hR_pos]) ?_
      exact (realToFiber m k).contDiff.comp_contDiffOn
        ((c.contDiffOn_weightMat hkl).clm_apply (c.contDiffOn_formInBall φ)))

@[simp]
theorem weightSchwartz_apply (c : HodgeChart I o) (hkl : k + l = m) (φ : SmoothForm I M ℝ k)
    (y : CoordinateSpace m) :
    weightSchwartz c hkl φ y =
      bumpLoc c y • realToFiber m k (c.weightMat k y (c.formInBall φ.val y)) :=
  HasCompactSupport.toSchwartzMap_toFun _ _ y

/-- On `coordSchwartz c (bumpBlend c)`, the Sobolev quantization `Op_s(c.localSymbol hkl)` equals
`weightSchwartz c hkl (Δ φ)` for every Sobolev order `s : ℝ`. -/
theorem quantizeSobolev_localSymbol_coordSchwartz (c : HodgeChart I o) (hkl : k + l = m)
    (s : ℝ) (φ : SmoothForm I M ℝ k) :
    (c.localSymbol hkl).toSymbol.quantizeSobolev (c.hasCompactSpatialSupport_localSymbol hkl) s
        (SchwartzMap.toBesselPotentialSpaceCLM s 2
          (coordSchwartz c (bumpBlend c) (bumpBlend c).contDiff (r := 5 * c.R / 8)
            (by linarith [c.hR_pos]) (by rw [(bumpBlend c).tsupport_eq, bumpBlend_rOut]) φ)) =
      SchwartzMap.toBesselPotentialSpaceCLM (s - 2) 2
        (weightSchwartz c hkl (SmoothForm.hodgeLaplacian o hkl φ)) := by
  apply BesselPotentialSpace.ext
  refine DFunLike.ext _ _ fun ψ ↦ ?_
  rw [Symbol.toDistr_quantizeSobolev_toBesselPotentialSpaceCLM_apply,
    SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
    SchwartzMap.toTemperedDistributionCLM_apply_apply volume]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  congr 1
  rw [c.quantizeSchwartzValue_localSymbol hkl φ _ (fun z hz ↦ ?_) y, weightSchwartz_apply]
  have h1 : bumpBlend c z = 1 :=
    (bumpBlend c).one_of_mem_closedBall
      (by rw [bumpBlend_rIn]; exact Metric.ball_subset_closedBall hz)
  simp [h1]

/-- Smooth test `k`-form supported in `c.toManifold '' closedBall c.center (7*c.R/16)` built from
a Schwartz function `v` and a real fiber projection `T` (such as `fiberRe` or `fiberIm`). -/
def testForm (c : HodgeChart I o) (T : FormFiber m k →L[ℝ] (FormIdx m k → ℝ))
    (v : 𝓢(CoordinateSpace m, FormFiber m k)) : SmoothForm I M ℝ k :=
  c.coordToForm (bumpBlend c) (by rw [bumpBlend_rOut]; linarith [c.hR_pos])
    (fun y ↦ bumpLoc c y • T (v y))
    ((bumpLoc c).contDiff.fun_smul (T.contDiff.comp v.smooth'))

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
theorem formInBall_testForm (c : HodgeChart I o) (T : FormFiber m k →L[ℝ] (FormIdx m k → ℝ))
    (v : 𝓢(CoordinateSpace m, FormFiber m k)) {y : CoordinateSpace m}
    (hy : y ∈ Metric.closedBall c.center (c.R / 2)) :
    c.formInBall (testForm c T v).val y = bumpLoc c y • T (v y) :=
  c.formInBall_coordToForm (bumpBlend c) _ _ _ (by rw [bumpBlend_rIn]; exact hy)

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
theorem tsupport_testForm_subset (c : HodgeChart I o) (T : FormFiber m k →L[ℝ] (FormIdx m k → ℝ))
    (v : 𝓢(CoordinateSpace m, FormFiber m k)) :
    _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) (testForm c T v).val ⊆
      c.toManifold '' Metric.closedBall c.center (7 * c.R / 16) := by
  refine c.tsupport_coordToForm_subset (bumpBlend c) _ _ _ (by linarith [c.hR_pos]) ?_
  refine (tsupport_smul_subset_left (bumpLoc c) _).trans ?_
  rw [(bumpLoc c).tsupport_eq, bumpLoc_rOut]

/-- Shared `L²`-from-`H¹` energy bound: any smooth `p`-form `α` supported in
`c.toManifold '' closedBall c.center r` (`r < c.R`) whose coordinate norm squared is dominated
pointwise by `C₀ (‖v y‖² + ∑ j, ‖∂_{e_j} v y‖²)` has `L²` norm squared controlled by `‖v‖_{H¹}²`. -/
private theorem hodgeInner_le_of_pointwise_h1_bound [MeasurableSpace E] [BorelSpace E]
    (c : HodgeChart I o) {p q : ℕ} (hpq : p + q = m) {r c_hi C₀ : ℝ}
    (hr : r < c.R) (hc_hi_nonneg : 0 ≤ c_hi) (hC₀_nonneg : 0 ≤ C₀)
    (hc_hi : ∀ y ∈ Metric.closedBall c.center r, ∀ w : FormIdx m p → ℝ,
      ∑ s : FormIdx m p, w s * c.weightMat p y w s ≤ c_hi * ∑ s : FormIdx m p, w s ^ 2)
    (α : SmoothForm I M ℝ p) (v : 𝓢(CoordinateSpace m, FormFiber m k))
    (hsupp : _root_.tsupport (α := E [⋀^Fin p]→L[ℝ] ℝ) α.val ⊆
      c.toManifold '' Metric.closedBall c.center r)
    (hpt : ∀ y ∈ Metric.closedBall c.center r,
      ∑ s : FormIdx m p, c.formInBall α.val y s ^ 2 ≤
        C₀ * (‖v y‖ ^ 2 +
          ∑ j : Fin m, ‖fderiv ℝ (v : CoordinateSpace m → FormFiber m k) y
            (EuclideanSpace.single j 1)‖ ^ 2)) :
    hodgeInner o α α ≤
      c_hi * C₀ * (1 + m * (2 * π) ^ 2) * ‖SchwartzMap.toBesselPotentialSpaceCLM 1 2 v‖ ^ 2 := by
  have hsupp_top : _root_.tsupport (α := E [⋀^Fin m]→L[ℝ] ℝ)
      (fun x ↦ alternatingFormInner (TangentSpace I x) p (α.val x) (α.val x) •
        riemannianVolumeForm o x) ⊆ c.toManifold '' Metric.closedBall c.center r := by
    refine (_root_.tsupport_smul_subset_left _ _).trans ?_
    refine (closure_mono fun x hx ↦ ?_).trans hsupp
    intro h0
    apply hx
    change alternatingFormInner (TangentSpace I x) p (α.val x) (α.val x) = 0
    rw [show α.val x = 0 from h0]
    exact LinearMap.map_zero _
  have hzero_out : ∀ y, y ∉ Metric.closedBall c.center r →
      ∑ s : FormIdx m p, c.formInBall α.val y s * c.weightMat p y (c.formInBall α.val y) s = 0 := by
    intro y hy
    by_cases hy2 : y ∈ Metric.closedBall c.center c.R
    · have hα0 : α.val (c.toManifold y) = 0 := by
        by_contra hne
        obtain ⟨y', hy', heq⟩ := hsupp (_root_.subset_tsupport (α := E [⋀^Fin p]→L[ℝ] ℝ) _ hne)
        have hy'2 : y' ∈ Metric.closedBall c.center c.R :=
          Metric.closedBall_subset_closedBall hr.le hy'
        exact hy ((c.toManifold_injOn hy'2 hy2 heq) ▸ hy')
      rw [c.formInBall_eq_fiberEquiv α.val hy2, hα0, map_zero]
      simp
    · rw [c.weightMat_of_notMem p hy2]
      simp
  have hint_lhs : Integrable (fun y ↦ ∑ s : FormIdx m p,
      c.formInBall α.val y s * c.weightMat p y (c.formInBall α.val y) s) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · rw [continuous_iff_continuousAt]
      intro y
      by_cases hy : y ∈ Metric.ball c.center c.R
      · have hαc : ContinuousAt (c.formInBall α.val) y :=
          (c.contDiffOn_formInBall α).continuousOn.continuousAt
            (Metric.isOpen_ball.mem_nhds hy)
        have hterm : ∀ s : FormIdx m p, ContinuousAt (fun z ↦
            c.formInBall α.val z s * c.weightMat p z (c.formInBall α.val z) s) y := fun s ↦
          ContinuousAt.fun_mul (((continuous_apply s).continuousAt).comp hαc)
            (((continuous_apply s).continuousAt).comp
              (((c.contDiffOn_weightMat hpq).continuousOn.continuousAt
                (Metric.isOpen_ball.mem_nhds hy)).clm_apply hαc))
        change ContinuousAt (fun z ↦ ∑ s ∈ (Finset.univ : Finset (FormIdx m p)),
          c.formInBall α.val z s * c.weightMat p z (c.formInBall α.val z) s) y
        refine Finset.induction_on (Finset.univ : Finset (FormIdx m p)) ?_ ?_
        · simpa using (continuousAt_const (y := (0 : ℝ)))
        · intro s t hst ih
          simpa only [Finset.sum_insert hst] using (hterm s).fun_add ih
      · have hnot : y ∈ (Metric.closedBall c.center r)ᶜ := by
          simp only [Set.mem_compl_iff, Metric.mem_closedBall, Metric.mem_ball, not_lt,
            not_le] at hy ⊢
          linarith
        refine (continuousAt_const (y := (0 : ℝ))).congr ?_
        filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hnot] with z hz
        exact (hzero_out z hz).symm
    · refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall c.center r)
        fun y hy ↦ by
          by_contra hnot
          exact hy (hzero_out y hnot)
  have hint_v : Integrable (fun y ↦ ‖v y‖ ^ 2) :=
    (v.memLp 2 two_ne_zero).integrable_norm_pow two_ne_zero
  have hint_dv : ∀ j : Fin m, Integrable (fun y ↦
      ‖fderiv ℝ (v : CoordinateSpace m → FormFiber m k) y (EuclideanSpace.single j 1)‖ ^ 2) := by
    intro j
    have hEq : (fun y ↦ ‖fderiv ℝ (v : CoordinateSpace m → FormFiber m k) y
        (EuclideanSpace.single j 1)‖ ^ 2) =
        fun y ↦ ‖(LineDeriv.lineDerivOp (EuclideanSpace.single j (1 : ℝ)) v) y‖ ^ 2 := by
      funext y
      rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
    rw [hEq]
    exact ((LineDeriv.lineDerivOp (EuclideanSpace.single j (1 : ℝ)) v).memLp 2
      two_ne_zero).integrable_norm_pow two_ne_zero
  have hint_rhs : Integrable (fun y ↦ c_hi * C₀ * (‖v y‖ ^ 2 +
      ∑ j : Fin m, ‖fderiv ℝ (v : CoordinateSpace m → FormFiber m k) y
        (EuclideanSpace.single j 1)‖ ^ 2)) :=
    (hint_v.add (integrable_finsetSum _ fun j _ ↦ hint_dv j)).const_mul _
  rw [hodgeInner_def,
    c.integralTopForm_inner_eq_integral hpq α α (by linarith [c.hR_pos]) hsupp_top]
  have hle_int : ∫ y, (∑ s : FormIdx m p,
        c.formInBall α.val y s * c.weightMat p y (c.formInBall α.val y) s) ≤
      ∫ y, c_hi * C₀ * (‖v y‖ ^ 2 +
        ∑ j : Fin m, ‖fderiv ℝ (v : CoordinateSpace m → FormFiber m k) y
          (EuclideanSpace.single j 1)‖ ^ 2) := by
    refine integral_mono hint_lhs hint_rhs fun y ↦ ?_
    by_cases hy : y ∈ Metric.closedBall c.center r
    · calc ∑ s : FormIdx m p, c.formInBall α.val y s * c.weightMat p y (c.formInBall α.val y) s
          ≤ c_hi * ∑ s : FormIdx m p, c.formInBall α.val y s ^ 2 := hc_hi y hy _
        _ ≤ c_hi * (C₀ * (‖v y‖ ^ 2 +
              ∑ j : Fin m, ‖fderiv ℝ (v : CoordinateSpace m → FormFiber m k) y
                (EuclideanSpace.single j 1)‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left (hpt y hy) hc_hi_nonneg
        _ = _ := by ring
    · rw [hzero_out y hy]
      exact mul_nonneg (mul_nonneg hc_hi_nonneg hC₀_nonneg)
        (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  refine hle_int.trans ?_
  rw [integral_const_mul, integral_add hint_v (integrable_finsetSum _ fun j _ ↦ hint_dv j),
    integral_finsetSum _ fun j _ ↦ hint_dv j]
  have hsum_le : (∫ y, ‖v y‖ ^ 2) +
      ∑ j : Fin m, ∫ y, ‖fderiv ℝ (v : CoordinateSpace m → FormFiber m k) y
        (EuclideanSpace.single j 1)‖ ^ 2 ≤
      (1 + m * (2 * π) ^ 2) * ‖SchwartzMap.toBesselPotentialSpaceCLM 1 2 v‖ ^ 2 := by
    have h1 := integral_norm_sq_le_h1_sq v
    have h2 : ∑ j : Fin m, ∫ y, ‖fderiv ℝ (v : CoordinateSpace m → FormFiber m k) y
          (EuclideanSpace.single j 1)‖ ^ 2 ≤
        ∑ _j : Fin m, (2 * π) ^ 2 * ‖SchwartzMap.toBesselPotentialSpaceCLM 1 2 v‖ ^ 2 :=
      Finset.sum_le_sum fun j _ ↦ integral_norm_fderiv_single_sq_le_h1_sq v j
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    linarith
  calc c_hi * C₀ * ((∫ y, ‖v y‖ ^ 2) +
        ∑ j : Fin m, ∫ y, ‖fderiv ℝ (v : CoordinateSpace m → FormFiber m k) y
          (EuclideanSpace.single j 1)‖ ^ 2)
      ≤ c_hi * C₀ * ((1 + m * (2 * π) ^ 2) *
          ‖SchwartzMap.toBesselPotentialSpaceCLM 1 2 v‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsum_le (mul_nonneg hc_hi_nonneg hC₀_nonneg)
    _ = _ := by ring

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- Pointwise first-derivative bound for `testForm c T v` on `closedBall c.center (7*c.R/16)`. -/
private theorem exists_norm_fderiv_testForm_le (c : HodgeChart I o) :
    ∃ Mb : ℝ, 0 ≤ Mb ∧
      ∀ (T : FormFiber m k →L[ℝ] (FormIdx m k → ℝ)), (∀ z, ‖T z‖ ≤ ‖z‖) →
      ∀ (v : 𝓢(CoordinateSpace m, FormFiber m k)) (y : CoordinateSpace m),
        y ∈ Metric.closedBall c.center (7 * c.R / 16) →
        ‖c.formInBall (testForm c T v).val y‖ ≤ ‖v y‖ ∧
        ∀ j : Fin m,
          ‖fderiv ℝ (c.formInBall (testForm c T v).val) y (EuclideanSpace.single j 1)‖ ≤
            Mb * ‖v y‖ +
              ‖fderiv ℝ (v : CoordinateSpace m → FormFiber m k) y
                (EuclideanSpace.single j 1)‖ := by
  have hfderiv_cont : Continuous (fderiv ℝ (bumpLoc c : CoordinateSpace m → ℝ)) :=
    ((bumpLoc c).contDiff (n := 1)).continuous_fderiv one_ne_zero
  obtain ⟨M0, hM0⟩ := (isCompact_closedBall c.center (7 * c.R / 16)).exists_bound_of_continuousOn
    hfderiv_cont.continuousOn
  refine ⟨max M0 0, le_max_right _ _, fun T hT v y hy ↦ ?_⟩
  have hy3 : y ∈ Metric.closedBall c.center (c.R / 2) :=
    Metric.closedBall_subset_closedBall (by linarith [c.hR_pos]) hy
  refine ⟨?_, fun j ↦ ?_⟩
  · rw [formInBall_testForm c T v hy3, norm_smul, Real.norm_of_nonneg (bumpLoc c).nonneg]
    calc bumpLoc c y * ‖T (v y)‖ ≤ 1 * ‖v y‖ :=
          mul_le_mul (bumpLoc c).le_one (hT (v y)) (norm_nonneg _) zero_le_one
      _ = ‖v y‖ := one_mul _
  · have hy_open : y ∈ Metric.ball c.center (c.R / 2) :=
      Metric.closedBall_subset_ball (by linarith [c.hR_pos]) hy
    have hev : c.formInBall (testForm c T v).val =ᶠ[𝓝 y] fun z ↦ bumpLoc c z • T (v z) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hy_open] with z hz
      exact formInBall_testForm c T v (Metric.ball_subset_closedBall hz)
    have hdb : DifferentiableAt ℝ (bumpLoc c : CoordinateSpace m → ℝ) y :=
      ((bumpLoc c).contDiff (n := 1)).differentiable one_ne_zero y
    have hdv : DifferentiableAt ℝ (v : CoordinateSpace m → FormFiber m k) y :=
      v.smooth'.differentiable (by simp) y
    have hTdv : HasFDerivAt (fun z ↦ T (v z)) (T.comp (fderiv ℝ (v : CoordinateSpace m → _) y)) y :=
      T.hasFDerivAt.comp y hdv.hasFDerivAt
    rw [hev.fderiv_eq, fderiv_fun_smul hdb hTdv.differentiableAt, hTdv.fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply]
    rw [add_comm]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs]
      have h1 : |fderiv ℝ (bumpLoc c : CoordinateSpace m → ℝ) y (EuclideanSpace.single j 1)| ≤
          max M0 0 := by
        rw [← Real.norm_eq_abs]
        calc ‖fderiv ℝ (bumpLoc c : CoordinateSpace m → ℝ) y (EuclideanSpace.single j 1)‖
            ≤ ‖fderiv ℝ (bumpLoc c : CoordinateSpace m → ℝ) y‖ *
                ‖EuclideanSpace.single j (1 : ℝ)‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ M0 * 1 := by
              rw [PiLp.norm_single, norm_one]
              exact mul_le_mul_of_nonneg_right (hM0 y hy) zero_le_one
          _ ≤ max M0 0 := by rw [mul_one]; exact le_max_left _ _
      exact mul_le_mul h1 (hT (v y)) (norm_nonneg _) (le_max_right _ _)
    · rw [norm_smul, Real.norm_of_nonneg (bumpLoc c).nonneg]
      calc bumpLoc c y * ‖T (fderiv ℝ (v : CoordinateSpace m → FormFiber m k) y
              (EuclideanSpace.single j 1))‖
          ≤ 1 * ‖fderiv ℝ (v : CoordinateSpace m → FormFiber m k) y
              (EuclideanSpace.single j 1)‖ :=
            mul_le_mul (bumpLoc c).le_one (hT _) (norm_nonneg _) zero_le_one
        _ = _ := one_mul _

/-- `H¹` energy bound for `d (testForm c T v)`. -/
private theorem exists_hodgeInner_mextDeriv_testForm_le [MeasurableSpace E] [BorelSpace E]
    (c : HodgeChart I o) (hkl : k + 1 + l = m) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (T : FormFiber m k →L[ℝ] (FormIdx m k → ℝ)), (∀ z, ‖T z‖ ≤ ‖z‖) →
      ∀ (v : 𝓢(CoordinateSpace m, FormFiber m k)),
        hodgeInner o (mextDerivₗ I k (testForm c T v)) (mextDerivₗ I k (testForm c T v)) ≤
          C ^ 2 * ‖SchwartzMap.toBesselPotentialSpaceCLM 1 2 v‖ ^ 2 := by
  have hr : 7 * c.R / 16 < c.R := by linarith [c.hR_pos]
  obtain ⟨_, c_hi, _, hc_hi_pos, hc_bounds⟩ := exists_weightMat_bounds c hkl hr
  obtain ⟨Mb, hMb_nonneg, hMb⟩ := exists_norm_fderiv_testForm_le (k := k) c
  let Md : ℝ := ∑ j : Fin m, ‖HodgeChart.diffMat c.bE k j‖
  have hMd_nonneg : 0 ≤ Md := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  let C₀ : ℝ := (Fintype.card (FormIdx m (k + 1)) : ℝ) *
    (Md ^ 2 * m * max (2 * m * Mb ^ 2) 2)
  have hC₀_nonneg : 0 ≤ C₀ := by positivity
  let C : ℝ := Real.sqrt (c_hi * C₀ * (1 + m * (2 * π) ^ 2))
  refine ⟨C, Real.sqrt_nonneg _, fun T hT v ↦ ?_⟩
  have hC_sq : C ^ 2 = c_hi * C₀ * (1 + m * (2 * π) ^ 2) :=
    Real.sq_sqrt (by positivity)
  rw [hC_sq]
  refine hodgeInner_le_of_pointwise_h1_bound c hkl hr hc_hi_pos.le hC₀_nonneg
    (fun y hy w ↦ (hc_bounds y hy w).2) (mextDerivₗ I k (testForm c T v)) v ?_ fun y hy ↦ ?_
  · rw [mextDerivₗ_apply]
    exact (RoughForm.tsupport_mextDeriv_subset _).trans (tsupport_testForm_subset c T v)
  · have hy2 : y ∈ Metric.ball c.center c.R :=
      Metric.closedBall_subset_ball (by linarith [c.hR_pos]) hy
    have hsum_le : ∑ s : FormIdx m (k + 1),
          c.formInBall (mextDerivₗ I k (testForm c T v)).val y s ^ 2 ≤
        (Fintype.card (FormIdx m (k + 1)) : ℝ) *
          ‖c.formInBall (mextDerivₗ I k (testForm c T v)).val y‖ ^ 2 := by
      calc ∑ s : FormIdx m (k + 1),
            c.formInBall (mextDerivₗ I k (testForm c T v)).val y s ^ 2
          ≤ ∑ _s : FormIdx m (k + 1),
              ‖c.formInBall (mextDerivₗ I k (testForm c T v)).val y‖ ^ 2 :=
            Finset.sum_le_sum fun s _ ↦ by
              rw [← sq_abs, ← Real.norm_eq_abs]
              exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm _ s) 2
        _ = _ := by simp
    have hnorm_le : ‖c.formInBall (mextDerivₗ I k (testForm c T v)).val y‖ ≤
        Md * ∑ j : Fin m, (Mb * ‖v y‖ +
          ‖fderiv ℝ (v : CoordinateSpace m → FormFiber m k) y (EuclideanSpace.single j 1)‖) := by
      rw [c.formInBall_mextDeriv _ hy2, Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      have hjd : ‖HodgeChart.diffMat c.bE k j‖ ≤ Md :=
        Finset.single_le_sum (fun i _ ↦ norm_nonneg (HodgeChart.diffMat c.bE k i))
          (Finset.mem_univ j)
      calc ‖HodgeChart.diffMat c.bE k j
              (fderiv ℝ (c.formInBall (testForm c T v).val) y (EuclideanSpace.single j 1))‖
          ≤ ‖HodgeChart.diffMat c.bE k j‖ *
              ‖fderiv ℝ (c.formInBall (testForm c T v).val) y (EuclideanSpace.single j 1)‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ Md * (Mb * ‖v y‖ +
              ‖fderiv ℝ (v : CoordinateSpace m → FormFiber m k) y (EuclideanSpace.single j 1)‖) :=
            mul_le_mul hjd ((hMb T hT v y hy).2 j) (norm_nonneg _) hMd_nonneg
    have hsq : ‖c.formInBall (mextDerivₗ I k (testForm c T v)).val y‖ ^ 2 ≤
        Md ^ 2 * m * max (2 * m * Mb ^ 2) 2 * (‖v y‖ ^ 2 +
          ∑ j : Fin m, ‖fderiv ℝ (v : CoordinateSpace m → FormFiber m k) y
            (EuclideanSpace.single j 1)‖ ^ 2) := by
      have h1 : ‖c.formInBall (mextDerivₗ I k (testForm c T v)).val y‖ ^ 2 ≤
          Md ^ 2 * (∑ j : Fin m, (Mb * ‖v y‖ +
            ‖fderiv ℝ (v : CoordinateSpace m → FormFiber m k) y
              (EuclideanSpace.single j 1)‖)) ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
      have h2 : (∑ j : Fin m, (Mb * ‖v y‖ +
            ‖fderiv ℝ (v : CoordinateSpace m → FormFiber m k) y (EuclideanSpace.single j 1)‖)) ^ 2 ≤
          (m : ℝ) * ∑ j : Fin m, (Mb * ‖v y‖ +
            ‖fderiv ℝ (v : CoordinateSpace m → FormFiber m k) y
              (EuclideanSpace.single j 1)‖) ^ 2 := by
        simpa [Fintype.card_fin] using
          sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin m)))
            (f := fun j ↦ Mb * ‖v y‖ +
              ‖fderiv ℝ (v : CoordinateSpace m → FormFiber m k) y (EuclideanSpace.single j 1)‖)
      have h3 : ∑ j : Fin m, (Mb * ‖v y‖ +
            ‖fderiv ℝ (v : CoordinateSpace m → FormFiber m k) y (EuclideanSpace.single j 1)‖) ^ 2 ≤
          2 * m * Mb ^ 2 * ‖v y‖ ^ 2 +
            2 * ∑ j : Fin m, ‖fderiv ℝ (v : CoordinateSpace m → FormFiber m k) y
              (EuclideanSpace.single j 1)‖ ^ 2 := by
        calc ∑ j : Fin m, (Mb * ‖v y‖ +
              ‖fderiv ℝ (v : CoordinateSpace m → FormFiber m k) y (EuclideanSpace.single j 1)‖) ^ 2
            ≤ ∑ j : Fin m, (2 * Mb ^ 2 * ‖v y‖ ^ 2 +
                2 * ‖fderiv ℝ (v : CoordinateSpace m → FormFiber m k) y
                  (EuclideanSpace.single j 1)‖ ^ 2) :=
              Finset.sum_le_sum fun j _ ↦ by
                nlinarith [sq_nonneg (Mb * ‖v y‖ -
                  ‖fderiv ℝ (v : CoordinateSpace m → FormFiber m k) y (EuclideanSpace.single j 1)‖)]
          _ = 2 * m * Mb ^ 2 * ‖v y‖ ^ 2 +
              2 * ∑ j : Fin m, ‖fderiv ℝ (v : CoordinateSpace m → FormFiber m k) y
                (EuclideanSpace.single j 1)‖ ^ 2 := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul, ← Finset.mul_sum]
              ring
      have h4 : 2 * m * Mb ^ 2 * ‖v y‖ ^ 2 +
            2 * ∑ j : Fin m, ‖fderiv ℝ (v : CoordinateSpace m → FormFiber m k) y
              (EuclideanSpace.single j 1)‖ ^ 2 ≤
          max (2 * m * Mb ^ 2) 2 * (‖v y‖ ^ 2 +
            ∑ j : Fin m, ‖fderiv ℝ (v : CoordinateSpace m → FormFiber m k) y
              (EuclideanSpace.single j 1)‖ ^ 2) := by
        rw [mul_add]
        exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
          (mul_le_mul_of_nonneg_right (le_max_right _ _)
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      calc ‖c.formInBall (mextDerivₗ I k (testForm c T v)).val y‖ ^ 2
          ≤ Md ^ 2 * ((m : ℝ) * (max (2 * m * Mb ^ 2) 2 * (‖v y‖ ^ 2 +
              ∑ j : Fin m, ‖fderiv ℝ (v : CoordinateSpace m → FormFiber m k) y
                (EuclideanSpace.single j 1)‖ ^ 2))) :=
            h1.trans (mul_le_mul_of_nonneg_left
              (h2.trans (mul_le_mul_of_nonneg_left (h3.trans h4) (Nat.cast_nonneg m)))
              (sq_nonneg Md))
        _ = _ := by ring
    calc ∑ s : FormIdx m (k + 1), c.formInBall (mextDerivₗ I k (testForm c T v)).val y s ^ 2
        ≤ (Fintype.card (FormIdx m (k + 1)) : ℝ) *
            (Md ^ 2 * m * max (2 * m * Mb ^ 2) 2 * (‖v y‖ ^ 2 +
              ∑ j : Fin m, ‖fderiv ℝ (v : CoordinateSpace m → FormFiber m k) y
                (EuclideanSpace.single j 1)‖ ^ 2)) :=
          hsum_le.trans (mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _))
      _ = _ := by ring

/-- `H¹` energy bound for `d* (testForm c T v)`. -/
private theorem exists_hodgeInner_codifferential_testForm_le [MeasurableSpace E] [BorelSpace E]
    (c : HodgeChart I o) (hkl : k + 1 + l = m) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (T : FormFiber m (k + 1) →L[ℝ] (FormIdx m (k + 1) → ℝ)), (∀ z, ‖T z‖ ≤ ‖z‖) →
      ∀ (v : 𝓢(CoordinateSpace m, FormFiber m (k + 1))),
        hodgeInner o (SmoothForm.codifferential o hkl (testForm c T v))
            (SmoothForm.codifferential o hkl (testForm c T v)) ≤
          C ^ 2 * ‖SchwartzMap.toBesselPotentialSpaceCLM 1 2 v‖ ^ 2 := by
  have hr : 7 * c.R / 16 < c.R := by linarith [c.hR_pos]
  have hkl' : k + (l + 1) = m := by omega
  obtain ⟨_, c_hi, _, hc_hi_pos, hc_bounds⟩ := exists_weightMat_bounds c hkl' hr
  obtain ⟨Mb, hMb_nonneg, hMb⟩ := exists_norm_fderiv_testForm_le (k := k + 1) c
  have hA_cont : ContinuousOn (fun y ↦ ∑ j : Fin m, ‖c.codiffA hkl j y‖)
      (Metric.closedBall c.center (7 * c.R / 16)) := by
    have hterm : ∀ j : Fin m, ContinuousOn (fun y ↦ ‖c.codiffA hkl j y‖)
        (Metric.closedBall c.center (7 * c.R / 16)) := fun j ↦
      ((c.contDiffOn_codiffA hkl j).continuousOn.mono (Metric.closedBall_subset_ball hr)).norm
    change ContinuousOn (fun y ↦ ∑ j ∈ (Finset.univ : Finset (Fin m)), ‖c.codiffA hkl j y‖) _
    refine Finset.induction_on (Finset.univ : Finset (Fin m)) ?_ ?_
    · simpa using (continuousOn_const (c := (0 : ℝ)))
    · intro j s hjs ih
      simpa only [Finset.sum_insert hjs] using (hterm j).fun_add ih
  obtain ⟨MA0, hMA0⟩ := (isCompact_closedBall c.center (7 * c.R / 16)).exists_bound_of_continuousOn
    hA_cont
  obtain ⟨MB0, hMB0⟩ := (isCompact_closedBall c.center (7 * c.R / 16)).exists_bound_of_continuousOn
    ((c.contDiffOn_codiffB hkl).continuousOn.mono (Metric.closedBall_subset_ball hr))
  let MA : ℝ := max MA0 0
  let MB : ℝ := max MB0 0
  have hMA_nonneg : 0 ≤ MA := le_max_right _ _
  have hMB_nonneg : 0 ≤ MB := le_max_right _ _
  let K1 : ℝ := 2 * MA ^ 2 * m * (2 * m * Mb ^ 2) + 2 * MB ^ 2
  let K2 : ℝ := 2 * MA ^ 2 * m * 2
  let C₀ : ℝ := (Fintype.card (FormIdx m k) : ℝ) * max K1 K2
  have hC₀_nonneg : 0 ≤ C₀ := by positivity
  let C : ℝ := Real.sqrt (c_hi * C₀ * (1 + m * (2 * π) ^ 2))
  refine ⟨C, Real.sqrt_nonneg _, fun T hT v ↦ ?_⟩
  have hC_sq : C ^ 2 = c_hi * C₀ * (1 + m * (2 * π) ^ 2) := Real.sq_sqrt (by positivity)
  rw [hC_sq]
  refine hodgeInner_le_of_pointwise_h1_bound c hkl' hr hc_hi_pos.le hC₀_nonneg
    (fun y hy w ↦ (hc_bounds y hy w).2) (SmoothForm.codifferential o hkl (testForm c T v)) v ?_
    fun y hy ↦ ?_
  · exact (SmoothForm.tsupport_codifferential_subset o hkl _).trans (tsupport_testForm_subset c T v)
  · have hyR : y ∈ Metric.ball c.center c.R := Metric.closedBall_subset_ball hr hy
    have hsum_le : ∑ s : FormIdx m k,
          c.formInBall (SmoothForm.codifferential o hkl (testForm c T v)).val y s ^ 2 ≤
        (Fintype.card (FormIdx m k) : ℝ) *
          ‖c.formInBall (SmoothForm.codifferential o hkl (testForm c T v)).val y‖ ^ 2 := by
      calc ∑ s : FormIdx m k,
            c.formInBall (SmoothForm.codifferential o hkl (testForm c T v)).val y s ^ 2
          ≤ ∑ _s : FormIdx m k,
              ‖c.formInBall (SmoothForm.codifferential o hkl (testForm c T v)).val y‖ ^ 2 :=
            Finset.sum_le_sum fun s _ ↦ by
              rw [← sq_abs, ← Real.norm_eq_abs]
              exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm _ s) 2
        _ = _ := by simp
    have hA_le : ∀ j : Fin m, ‖c.codiffA hkl j y‖ ≤ MA := fun j ↦ by
      have hs : ‖c.codiffA hkl j y‖ ≤ ∑ i : Fin m, ‖c.codiffA hkl i y‖ :=
        Finset.single_le_sum (fun i _ ↦ norm_nonneg (c.codiffA hkl i y)) (Finset.mem_univ j)
      have hb : ∑ i : Fin m, ‖c.codiffA hkl i y‖ ≤ MA0 := by
        simpa [Real.norm_of_nonneg (Finset.sum_nonneg fun i _ ↦ norm_nonneg (c.codiffA hkl i y))]
          using hMA0 y hy
      exact hs.trans (hb.trans (le_max_left _ _))
    have hB_le : ‖c.codiffB hkl y‖ ≤ MB := (hMB0 y hy).trans (le_max_left _ _)
    have hnorm_le : ‖c.formInBall (SmoothForm.codifferential o hkl (testForm c T v)).val y‖ ≤
        MA * (∑ j : Fin m, (Mb * ‖v y‖ +
          ‖fderiv ℝ (v : CoordinateSpace m → FormFiber m (k + 1)) y (EuclideanSpace.single j 1)‖)) +
        MB * ‖v y‖ := by
      rw [c.formInBall_codifferential hkl _ hyR]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [Finset.mul_sum]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        calc ‖c.codiffA hkl j y (fderiv ℝ (c.formInBall (testForm c T v).val) y
                (EuclideanSpace.single j 1))‖
            ≤ ‖c.codiffA hkl j y‖ *
                ‖fderiv ℝ (c.formInBall (testForm c T v).val) y (EuclideanSpace.single j 1)‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ MA * (Mb * ‖v y‖ +
                ‖fderiv ℝ (v : CoordinateSpace m → FormFiber m (k + 1)) y
                  (EuclideanSpace.single j 1)‖) :=
              mul_le_mul (hA_le j) ((hMb T hT v y hy).2 j) (norm_nonneg _) hMA_nonneg
      · calc ‖c.codiffB hkl y (c.formInBall (testForm c T v).val y)‖
            ≤ ‖c.codiffB hkl y‖ * ‖c.formInBall (testForm c T v).val y‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ MB * ‖v y‖ := mul_le_mul hB_le (hMb T hT v y hy).1 (norm_nonneg _) hMB_nonneg
    have hS : (∑ j : Fin m, (Mb * ‖v y‖ +
          ‖fderiv ℝ (v : CoordinateSpace m → FormFiber m (k + 1)) y
            (EuclideanSpace.single j 1)‖)) ^ 2 ≤
        (m : ℝ) * (2 * m * Mb ^ 2 * ‖v y‖ ^ 2 +
          2 * ∑ j : Fin m, ‖fderiv ℝ (v : CoordinateSpace m → FormFiber m (k + 1)) y
            (EuclideanSpace.single j 1)‖ ^ 2) := by
      have h2 : (∑ j : Fin m, (Mb * ‖v y‖ +
            ‖fderiv ℝ (v : CoordinateSpace m → FormFiber m (k + 1)) y
              (EuclideanSpace.single j 1)‖)) ^ 2 ≤
          (m : ℝ) * ∑ j : Fin m, (Mb * ‖v y‖ +
            ‖fderiv ℝ (v : CoordinateSpace m → FormFiber m (k + 1)) y
              (EuclideanSpace.single j 1)‖) ^ 2 := by
        simpa [Fintype.card_fin] using
          sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin m)))
            (f := fun j ↦ Mb * ‖v y‖ +
              ‖fderiv ℝ (v : CoordinateSpace m → FormFiber m (k + 1)) y
                (EuclideanSpace.single j 1)‖)
      refine h2.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg m))
      calc ∑ j : Fin m, (Mb * ‖v y‖ +
            ‖fderiv ℝ (v : CoordinateSpace m → FormFiber m (k + 1)) y
              (EuclideanSpace.single j 1)‖) ^ 2
          ≤ ∑ j : Fin m, (2 * Mb ^ 2 * ‖v y‖ ^ 2 +
              2 * ‖fderiv ℝ (v : CoordinateSpace m → FormFiber m (k + 1)) y
                (EuclideanSpace.single j 1)‖ ^ 2) :=
            Finset.sum_le_sum fun j _ ↦ by
              nlinarith [sq_nonneg (Mb * ‖v y‖ -
                ‖fderiv ℝ (v : CoordinateSpace m → FormFiber m (k + 1)) y
                  (EuclideanSpace.single j 1)‖)]
        _ = _ := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, ← Finset.mul_sum]
            ring
    have hsq : ‖c.formInBall (SmoothForm.codifferential o hkl (testForm c T v)).val y‖ ^ 2 ≤
        max K1 K2 * (‖v y‖ ^ 2 +
          ∑ j : Fin m, ‖fderiv ℝ (v : CoordinateSpace m → FormFiber m (k + 1)) y
            (EuclideanSpace.single j 1)‖ ^ 2) := by
      have h1 : ‖c.formInBall (SmoothForm.codifferential o hkl (testForm c T v)).val y‖ ^ 2 ≤
          (MA * (∑ j : Fin m, (Mb * ‖v y‖ +
            ‖fderiv ℝ (v : CoordinateSpace m → FormFiber m (k + 1)) y
              (EuclideanSpace.single j 1)‖)) + MB * ‖v y‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
      have h2 : (MA * (∑ j : Fin m, (Mb * ‖v y‖ +
            ‖fderiv ℝ (v : CoordinateSpace m → FormFiber m (k + 1)) y
              (EuclideanSpace.single j 1)‖)) + MB * ‖v y‖) ^ 2 ≤
          2 * MA ^ 2 * (∑ j : Fin m, (Mb * ‖v y‖ +
            ‖fderiv ℝ (v : CoordinateSpace m → FormFiber m (k + 1)) y
              (EuclideanSpace.single j 1)‖)) ^ 2 + 2 * MB ^ 2 * ‖v y‖ ^ 2 := by
        nlinarith [sq_nonneg (MA * (∑ j : Fin m, (Mb * ‖v y‖ +
          ‖fderiv ℝ (v : CoordinateSpace m → FormFiber m (k + 1)) y
            (EuclideanSpace.single j 1)‖)) - MB * ‖v y‖)]
      have h3 : 2 * MA ^ 2 * (∑ j : Fin m, (Mb * ‖v y‖ +
            ‖fderiv ℝ (v : CoordinateSpace m → FormFiber m (k + 1)) y
              (EuclideanSpace.single j 1)‖)) ^ 2 + 2 * MB ^ 2 * ‖v y‖ ^ 2 ≤
          K1 * ‖v y‖ ^ 2 + K2 * ∑ j : Fin m,
            ‖fderiv ℝ (v : CoordinateSpace m → FormFiber m (k + 1)) y
              (EuclideanSpace.single j 1)‖ ^ 2 := by
        have := mul_le_mul_of_nonneg_left hS (by positivity : (0 : ℝ) ≤ 2 * MA ^ 2)
        dsimp only [K1, K2]
        linarith
      have h4 : K1 * ‖v y‖ ^ 2 + K2 * ∑ j : Fin m,
            ‖fderiv ℝ (v : CoordinateSpace m → FormFiber m (k + 1)) y
              (EuclideanSpace.single j 1)‖ ^ 2 ≤
          max K1 K2 * (‖v y‖ ^ 2 + ∑ j : Fin m,
            ‖fderiv ℝ (v : CoordinateSpace m → FormFiber m (k + 1)) y
              (EuclideanSpace.single j 1)‖ ^ 2) := by
        rw [mul_add]
        exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
          (mul_le_mul_of_nonneg_right (le_max_right _ _)
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      exact h1.trans (h2.trans (h3.trans h4))
    calc ∑ s : FormIdx m k,
          c.formInBall (SmoothForm.codifferential o hkl (testForm c T v)).val y s ^ 2
        ≤ (Fintype.card (FormIdx m k) : ℝ) * (max K1 K2 * (‖v y‖ ^ 2 +
            ∑ j : Fin m, ‖fderiv ℝ (v : CoordinateSpace m → FormFiber m (k + 1)) y
              (EuclideanSpace.single j 1)‖ ^ 2)) :=
          hsum_le.trans (mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _))
      _ = _ := by ring

/-- Pairing `weightSchwartz c hkl ψ` against `T (v y)` integrates to
`hodgeInner o ψ (testForm c T v)`. -/
theorem integral_weightSchwartz_dot_eq_hodgeInner [MeasurableSpace E] [BorelSpace E]
    (c : HodgeChart I o) (hkl : k + l = m) (ψ : SmoothForm I M ℝ k)
    (T : FormFiber m k →L[ℝ] (FormIdx m k → ℝ)) (v : 𝓢(CoordinateSpace m, FormFiber m k)) :
    (∫ y, ∑ s : FormIdx m k,
        (weightSchwartz c hkl ψ y s).re * T (v y) s) =
      hodgeInner o ψ (testForm c T v) := by
  have hsupp_top : _root_.tsupport (α := E [⋀^Fin m]→L[ℝ] ℝ)
      (fun x ↦ alternatingFormInner (TangentSpace I x) k (ψ.val x) ((testForm c T v).val x) •
        riemannianVolumeForm o x) ⊆ c.toManifold '' Metric.closedBall c.center (7 * c.R / 16) := by
    refine (_root_.tsupport_smul_subset_left _ _).trans ?_
    refine (closure_mono fun x hx ↦ ?_).trans (tsupport_testForm_subset c T v)
    intro h0
    apply hx
    change alternatingFormInner (TangentSpace I x) k (ψ.val x) ((testForm c T v).val x) = 0
    rw [show (testForm c T v).val x = 0 from h0]
    exact LinearMap.map_zero _
  rw [hodgeInner_def, c.integralTopForm_inner_eq_integral hkl ψ (testForm c T v)
    (by linarith [c.hR_pos]) hsupp_top]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  by_cases hy : y ∈ Metric.closedBall c.center (7 * c.R / 16)
  · have hy3 : y ∈ Metric.closedBall c.center (c.R / 2) :=
      Metric.closedBall_subset_closedBall (by linarith [c.hR_pos]) hy
    rw [formInBall_testForm c T v hy3, c.weightMat_symm k y]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [weightSchwartz_apply, PiLp.smul_apply, realToFiber_apply, Complex.real_smul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Pi.smul_apply,
      smul_eq_mul]
    ring
  · have hb0 : bumpLoc c y = 0 := by
      by_contra hne
      have : y ∈ tsupport (bumpLoc c) := subset_tsupport _ hne
      rw [(bumpLoc c).tsupport_eq, bumpLoc_rOut] at this
      exact hy this
    by_cases hy2 : y ∈ Metric.closedBall c.center c.R
    · have htest0 : c.formInBall (testForm c T v).val y = 0 := by
        rw [testForm, c.formInBall_coordToForm_eq_bump_smul (bumpBlend c) _ _ _ hy2, hb0,
          zero_smul, smul_zero]
      simp [weightSchwartz_apply, hb0, htest0]
    · rw [c.weightMat_of_notMem k hy2]
      simp [weightSchwartz_apply, hb0]

/-- `H⁻¹` duality estimate for `Op_1(c.localSymbol hkl)` applied to
`coordSchwartz c (bumpBlend c) φ`. -/
private theorem exists_norm_quantizeSobolev_localSymbol_one_le
    [BoundarylessManifold I M] [CompactSpace M] [NeZero m] [MeasurableSpace E] [BorelSpace E]
    (c : HodgeChart I o) (hkl : k + l = m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ φ : SmoothForm I M ℝ k,
      ‖(c.localSymbol hkl).toSymbol.quantizeSobolev (c.hasCompactSpatialSupport_localSymbol hkl) 1
          (SchwartzMap.toBesselPotentialSpaceCLM 1 2
            (coordSchwartz c (bumpBlend c) (bumpBlend c).contDiff (r := 5 * c.R / 8)
              (by linarith [c.hR_pos]) (by rw [(bumpBlend c).tsupport_eq, bumpBlend_rOut]) φ))‖ ≤
        C * ‖toV o hkl φ‖ := by
  have hpair : ∃ C : ℝ, 0 ≤ C ∧
      ∀ (T : FormFiber m k →L[ℝ] (FormIdx m k → ℝ)), (∀ z, ‖T z‖ ≤ ‖z‖) →
      ∀ (φ : SmoothForm I M ℝ k) (v : 𝓢(CoordinateSpace m, FormFiber m k)),
        |hodgeInner o (SmoothForm.hodgeLaplacian o hkl φ) (testForm c T v)| ≤
          C * ‖toV o hkl φ‖ * ‖SchwartzMap.toBesselPotentialSpaceCLM 1 2 v‖ := by
    rcases k with _ | k' <;> rcases l with _ | l'
    · exfalso
      exact NeZero.ne m (by omega)
    · have hkl' : 0 + 1 + l' = m := by omega
      obtain ⟨Cd, hCd0, hCd⟩ := exists_hodgeInner_mextDeriv_testForm_le c hkl'
      refine ⟨Cd, hCd0, fun T hT φ v ↦ ?_⟩
      have hgreen : hodgeInner o (SmoothForm.hodgeLaplacian o hkl φ) (testForm c T v) =
          ⟪toH o hkl' (mextDerivₗ I 0 φ), toH o hkl' (mextDerivₗ I 0 (testForm c T v))⟫_ℝ := by
        rw [inner_toH, hodgeInner_def, hodgeInner_def,
          SmoothForm.hodgeLaplacian_zero_add_one o hkl hkl']
        exact SmoothForm.integralTopForm_inner_codifferential_mextDeriv o hkl' φ (testForm c T v)
          (.inl ((mem_compactlySupportedForms I).mpr (isClosed_tsupport _).isCompact))
      have hφ_le : ‖toH o hkl' (mextDerivₗ I 0 φ)‖ ≤ ‖toV o hkl φ‖ := by
        rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_toH_sq, norm_toV_sq]
        have hself : hodgeInner o (SmoothForm.hodgeLaplacian o hkl φ) φ =
            hodgeInner o (mextDerivₗ I 0 φ) (mextDerivₗ I 0 φ) := by
          rw [hodgeInner_def, hodgeInner_def, SmoothForm.hodgeLaplacian_zero_add_one o hkl hkl']
          exact SmoothForm.integralTopForm_inner_codifferential_mextDeriv o hkl' φ φ
            (.inl ((mem_compactlySupportedForms I).mpr (isClosed_tsupport _).isCompact))
        linarith [hodgeInner_self_nonneg o φ]
      have hv_le : ‖toH o hkl' (mextDerivₗ I 0 (testForm c T v))‖ ≤
          Cd * ‖SchwartzMap.toBesselPotentialSpaceCLM 1 2 v‖ := by
        rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hCd0 (norm_nonneg _)), norm_toH_sq, mul_pow]
        exact hCd T hT v
      rw [hgreen]
      calc |⟪toH o hkl' (mextDerivₗ I 0 φ), toH o hkl' (mextDerivₗ I 0 (testForm c T v))⟫_ℝ|
          ≤ ‖toH o hkl' (mextDerivₗ I 0 φ)‖ * ‖toH o hkl' (mextDerivₗ I 0 (testForm c T v))‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ ‖toV o hkl φ‖ * (Cd * ‖SchwartzMap.toBesselPotentialSpaceCLM 1 2 v‖) :=
            mul_le_mul hφ_le hv_le (norm_nonneg _) (norm_nonneg _)
        _ = _ := by ring
    · have hkl' : k' + (0 + 1) = m := by omega
      obtain ⟨Cds, hCds0, hCds⟩ := exists_hodgeInner_codifferential_testForm_le c hkl
      refine ⟨Cds, hCds0, fun T hT φ v ↦ ?_⟩
      have hgreen : hodgeInner o (SmoothForm.hodgeLaplacian o hkl φ) (testForm c T v) =
          ⟪toH o hkl' (SmoothForm.codifferential o hkl φ),
            toH o hkl' (SmoothForm.codifferential o hkl (testForm c T v))⟫_ℝ := by
        rw [inner_toH, hodgeInner_def, hodgeInner_def, SmoothForm.hodgeLaplacian_add_one_zero]
        exact SmoothForm.integralTopForm_inner_mextDeriv_codifferential o hkl φ (testForm c T v)
          (.inl ((mem_compactlySupportedForms I).mpr (isClosed_tsupport _).isCompact))
      have hφ_le : ‖toH o hkl' (SmoothForm.codifferential o hkl φ)‖ ≤ ‖toV o hkl φ‖ := by
        rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_toH_sq, norm_toV_sq]
        have hself : hodgeInner o (SmoothForm.hodgeLaplacian o hkl φ) φ =
            hodgeInner o (SmoothForm.codifferential o hkl φ)
              (SmoothForm.codifferential o hkl φ) := by
          rw [hodgeInner_def, hodgeInner_def, SmoothForm.hodgeLaplacian_add_one_zero]
          exact SmoothForm.integralTopForm_inner_mextDeriv_codifferential o hkl φ φ
            (.inl ((mem_compactlySupportedForms I).mpr (isClosed_tsupport _).isCompact))
        linarith [hodgeInner_self_nonneg o φ]
      have hv_le : ‖toH o hkl' (SmoothForm.codifferential o hkl (testForm c T v))‖ ≤
          Cds * ‖SchwartzMap.toBesselPotentialSpaceCLM 1 2 v‖ := by
        rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hCds0 (norm_nonneg _)), norm_toH_sq, mul_pow]
        exact hCds T hT v
      rw [hgreen]
      calc |⟪toH o hkl' (SmoothForm.codifferential o hkl φ),
              toH o hkl' (SmoothForm.codifferential o hkl (testForm c T v))⟫_ℝ|
          ≤ ‖toH o hkl' (SmoothForm.codifferential o hkl φ)‖ *
              ‖toH o hkl' (SmoothForm.codifferential o hkl (testForm c T v))‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ ‖toV o hkl φ‖ * (Cds * ‖SchwartzMap.toBesselPotentialSpaceCLM 1 2 v‖) :=
            mul_le_mul hφ_le hv_le (norm_nonneg _) (norm_nonneg _)
        _ = _ := by ring
    · have hd_hkl : k' + 1 + 1 + l' = m := by omega
      have hds_hkl : k' + (l' + 1 + 1) = m := by omega
      obtain ⟨Cd, hCd0, hCd⟩ := exists_hodgeInner_mextDeriv_testForm_le c hd_hkl
      obtain ⟨Cds, hCds0, hCds⟩ := exists_hodgeInner_codifferential_testForm_le c hkl
      refine ⟨Cd + Cds, add_nonneg hCd0 hCds0, fun T hT φ v ↦ ?_⟩
      have hgreen : hodgeInner o (SmoothForm.hodgeLaplacian o hkl φ) (testForm c T v) =
          ⟪toH o hd_hkl (mextDerivₗ I (k' + 1) φ),
            toH o hd_hkl (mextDerivₗ I (k' + 1) (testForm c T v))⟫_ℝ +
          ⟪toH o hds_hkl (SmoothForm.codifferential o hkl φ),
            toH o hds_hkl (SmoothForm.codifferential o hkl (testForm c T v))⟫_ℝ := by
        rw [inner_toH, inner_toH, hodgeInner_def, hodgeInner_def, hodgeInner_def]
        exact SmoothForm.integralTopForm_inner_hodgeLaplacian_add_one_add_one o hkl φ
          (testForm c T v)
          (.inl ((mem_compactlySupportedForms I).mpr (isClosed_tsupport _).isCompact))
      have hself : hodgeInner o (SmoothForm.hodgeLaplacian o hkl φ) φ =
          hodgeInner o (mextDerivₗ I (k' + 1) φ) (mextDerivₗ I (k' + 1) φ) +
          hodgeInner o (SmoothForm.codifferential o hkl φ) (SmoothForm.codifferential o hkl φ) := by
        rw [hodgeInner_def, hodgeInner_def, hodgeInner_def]
        exact SmoothForm.integralTopForm_inner_hodgeLaplacian_add_one_add_one o hkl φ φ
          (.inl ((mem_compactlySupportedForms I).mpr (isClosed_tsupport _).isCompact))
      have hφ_d : ‖toH o hd_hkl (mextDerivₗ I (k' + 1) φ)‖ ≤ ‖toV o hkl φ‖ := by
        rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_toH_sq, norm_toV_sq]
        linarith [hodgeInner_self_nonneg o φ,
          hodgeInner_self_nonneg o (SmoothForm.codifferential o hkl φ)]
      have hφ_ds : ‖toH o hds_hkl (SmoothForm.codifferential o hkl φ)‖ ≤ ‖toV o hkl φ‖ := by
        rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_toH_sq, norm_toV_sq]
        linarith [hodgeInner_self_nonneg o φ,
          hodgeInner_self_nonneg o (mextDerivₗ I (k' + 1) φ)]
      have hv_d : ‖toH o hd_hkl (mextDerivₗ I (k' + 1) (testForm c T v))‖ ≤
          Cd * ‖SchwartzMap.toBesselPotentialSpaceCLM 1 2 v‖ := by
        rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hCd0 (norm_nonneg _)), norm_toH_sq, mul_pow]
        exact hCd T hT v
      have hv_ds : ‖toH o hds_hkl (SmoothForm.codifferential o hkl (testForm c T v))‖ ≤
          Cds * ‖SchwartzMap.toBesselPotentialSpaceCLM 1 2 v‖ := by
        rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hCds0 (norm_nonneg _)), norm_toH_sq, mul_pow]
        exact hCds T hT v
      rw [hgreen]
      calc |⟪toH o hd_hkl (mextDerivₗ I (k' + 1) φ),
              toH o hd_hkl (mextDerivₗ I (k' + 1) (testForm c T v))⟫_ℝ +
            ⟪toH o hds_hkl (SmoothForm.codifferential o hkl φ),
              toH o hds_hkl (SmoothForm.codifferential o hkl (testForm c T v))⟫_ℝ|
          ≤ |⟪toH o hd_hkl (mextDerivₗ I (k' + 1) φ),
              toH o hd_hkl (mextDerivₗ I (k' + 1) (testForm c T v))⟫_ℝ| +
            |⟪toH o hds_hkl (SmoothForm.codifferential o hkl φ),
              toH o hds_hkl (SmoothForm.codifferential o hkl (testForm c T v))⟫_ℝ| :=
            abs_add_le _ _
        _ ≤ ‖toH o hd_hkl (mextDerivₗ I (k' + 1) φ)‖ *
              ‖toH o hd_hkl (mextDerivₗ I (k' + 1) (testForm c T v))‖ +
            ‖toH o hds_hkl (SmoothForm.codifferential o hkl φ)‖ *
              ‖toH o hds_hkl (SmoothForm.codifferential o hkl (testForm c T v))‖ :=
            add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
        _ ≤ ‖toV o hkl φ‖ * (Cd * ‖SchwartzMap.toBesselPotentialSpaceCLM 1 2 v‖) +
            ‖toV o hkl φ‖ * (Cds * ‖SchwartzMap.toBesselPotentialSpaceCLM 1 2 v‖) :=
            add_le_add (mul_le_mul hφ_d hv_d (norm_nonneg _) (norm_nonneg _))
              (mul_le_mul hφ_ds hv_ds (norm_nonneg _) (norm_nonneg _))
        _ = _ := by ring
  obtain ⟨Cp, hCp0, hCp⟩ := hpair
  refine ⟨2 * Cp, by positivity, fun φ ↦ ?_⟩
  rw [quantizeSobolev_localSymbol_coordSchwartz c hkl 1 φ]
  have hneg : (1 - 2 : ℝ) = -(1 : ℝ) := by norm_num
  rw [hneg]
  refine norm_toBesselPotentialSpaceCLM_neg_le 1 (by positivity) _ fun v ↦ ?_
  let w := weightSchwartz c hkl (SmoothForm.hodgeLaplacian o hkl φ)
  have hre_int : Integrable (fun y ↦ ∑ s : FormIdx m k, (w y s).re * fiberRe m k (v y) s) := by
    have hcont : Continuous (fun y ↦ ∑ s : FormIdx m k, (w y s).re * fiberRe m k (v y) s) := by
      fun_prop
    refine hcont.integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall c.center (7 * c.R / 16)) fun y hy ↦ ?_
    by_contra hnot
    apply hy
    have hb0 : bumpLoc c y = 0 := by
      by_contra hne
      have : y ∈ tsupport (bumpLoc c) := subset_tsupport _ hne
      rw [(bumpLoc c).tsupport_eq, bumpLoc_rOut] at this
      exact hnot this
    simp [w, weightSchwartz_apply, hb0]
  have him_int : Integrable (fun y ↦ ∑ s : FormIdx m k, (w y s).re * fiberIm m k (v y) s) := by
    have hcont : Continuous (fun y ↦ ∑ s : FormIdx m k, (w y s).re * fiberIm m k (v y) s) := by
      fun_prop
    refine hcont.integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall c.center (7 * c.R / 16)) fun y hy ↦ ?_
    by_contra hnot
    apply hy
    have hb0 : bumpLoc c y = 0 := by
      by_contra hne
      have : y ∈ tsupport (bumpLoc c) := subset_tsupport _ hne
      rw [(bumpLoc c).tsupport_eq, bumpLoc_rOut] at this
      exact hnot this
    simp [w, weightSchwartz_apply, hb0]
  have hsplit : (fun y ↦ ∑ s : FormIdx m k, w y s * v y s) =
      fun y ↦ Complex.ofRealCLM (∑ s : FormIdx m k, (w y s).re * fiberRe m k (v y) s) +
        Complex.I * Complex.ofRealCLM (∑ s : FormIdx m k, (w y s).re * fiberIm m k (v y) s) := by
    funext y
    simp only [Complex.ofRealCLM_apply]
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hw_im : (w y s).im = 0 := by
      simp [w, weightSchwartz_apply, realToFiber_apply]
    apply Complex.ext <;> simp [hw_im, fiberRe_apply, fiberIm_apply]
  rw [hsplit, integral_add (Complex.ofRealCLM.integrable_comp hre_int)
      ((Complex.ofRealCLM.integrable_comp him_int).const_mul Complex.I),
    integral_const_mul, Complex.ofRealCLM.integral_comp_comm hre_int,
    Complex.ofRealCLM.integral_comp_comm him_int]
  simp only [Complex.ofRealCLM_apply]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs,
    integral_weightSchwartz_dot_eq_hodgeInner c hkl _ (fiberRe m k) v,
    integral_weightSchwartz_dot_eq_hodgeInner c hkl _ (fiberIm m k) v]
  have h1 := hCp (fiberRe m k) norm_fiberRe_le φ v
  have h2 := hCp (fiberIm m k) norm_fiberIm_le φ v
  linarith

end ChartH1Bounds

/-! ### Section 3: Elliptic `H¹` localization and Rellich compactness of `hodgeInc` -/

section Compactness

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {m k l : ℕ} {o : Manifold.Orientation I M (Fin m)}

/-- Inner `H¹`-localization bump equal to `1` on `closedBall c.center (c.R / 4)` and supported in
`ball c.center (5 * c.R / 16)`. -/
def bumpH1 (c : HodgeChart I o) : ContDiffBump c.center where
  rIn := c.R / 4
  rOut := 5 * c.R / 16
  rIn_pos := by linarith [c.hR_pos]
  rIn_lt_rOut := by linarith [c.hR_pos]

omit [IsManifold I ∞ M] [T2Space M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
theorem bumpH1_rIn (c : HodgeChart I o) : (bumpH1 c).rIn = c.R / 4 := (rfl)

omit [IsManifold I ∞ M] [T2Space M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
theorem bumpH1_rOut (c : HodgeChart I o) : (bumpH1 c).rOut = 5 * c.R / 16 := (rfl)

/-- Smooth `H¹` coordinate localization `SmoothForm I M ℝ k →ₗ[ℝ] H^{1}(CoordinateSpace m,
FormFiber m k)` using `bumpH1 c`. -/
private def coordSchwartzH1 (c : HodgeChart I o) :
    SmoothForm I M ℝ k →ₗ[ℝ] H^{1}(CoordinateSpace m, FormFiber m k) where
  toFun φ := SchwartzMap.toBesselPotentialSpaceCLM 1 2
    (coordSchwartz c (bumpH1 c) (bumpH1 c).contDiff (r := 5 * c.R / 16)
      (by linarith [c.hR_pos]) (by rw [(bumpH1 c).tsupport_eq, bumpH1_rOut]) φ)
  map_add' φ₁ φ₂ := by
    rw [← map_add]
    congr 1
    ext y
    simp [smul_add]
  map_smul' a φ := by
    rw [RingHom.id_apply, ← ContinuousLinearMap.map_smul_of_tower]
    congr 1
    apply SchwartzMap.ext
    intro y
    simp only [coordSchwartz_apply, SetLike.val_smul, HodgeChart.formInBall_smul, map_smul,
      smul_apply, smul_comm a]

private theorem exists_norm_coordSchwartzH1_le
    [BoundarylessManifold I M] [CompactSpace M] [NeZero m] [MeasurableSpace E] [BorelSpace E]
    (c : HodgeChart I o) (hkl : k + l = m) :
    ∃ C : ℝ, ∀ φ : SmoothForm I M ℝ k, ‖coordSchwartzH1 c φ‖ ≤ C * ‖toV o hkl φ‖ := by
  have hχ_supp : tsupport (bumpToComplexSchwartz (bumpH1 c) : CoordinateSpace m → ℂ) ⊆
      Metric.ball c.center (3 * c.R / 8) :=
    (tsupport_bumpToComplexSchwartz_subset (bumpH1 c)).trans
      (Metric.closedBall_subset_ball (by rw [bumpH1_rOut]; linarith [c.hR_pos]))
  obtain ⟨Cell, hCell0, hCell⟩ := ClassicalSymbol.exists_norm_smulLeftCLM_le_quantizeSobolev
    (c.isElliptic_ellipticSymbol hkl (NeZero.ne m))
    (c.hasCompactSpatialSupport_localSymbol hkl)
    (hasCompactSupport_bumpToComplexSchwartz (bumpH1 c))
    (c.localSymbol_eventuallyEq_ellipticSymbol hkl hχ_supp)
    (zero_le_one : (0 : ℝ) ≤ 1)
  obtain ⟨C1, hC10, hC1⟩ := exists_norm_quantizeSobolev_localSymbol_one_le c hkl
  let L0 := localizeH c hkl (bumpBlend c) (bumpBlend c).contDiff (r := 5 * c.R / 8)
    (by linarith [c.hR_pos]) (by rw [(bumpBlend c).tsupport_eq, bumpBlend_rOut])
  let C0' : ℝ := ‖L0‖
  refine ⟨Cell * (C1 + C0'), fun φ ↦ ?_⟩
  let u_φ := coordSchwartz c (bumpBlend c) (bumpBlend c).contDiff (r := 5 * c.R / 8)
    (by linarith [c.hR_pos]) (by rw [(bumpBlend c).tsupport_eq, bumpBlend_rOut]) φ
  have hmul : BesselPotentialSpace.smulLeftCLM 1 (bumpToComplexSchwartz (bumpH1 c))
      (SchwartzMap.toBesselPotentialSpaceCLM 1 2 u_φ) = coordSchwartzH1 c φ := by
    rw [BesselPotentialSpace.smulLeftCLM_toBesselPotentialSpaceCLM]
    change SchwartzMap.toBesselPotentialSpaceCLM 1 2 _ = SchwartzMap.toBesselPotentialSpaceCLM 1 2 _
    congr 1
    ext y
    rw [SchwartzMap.smulLeftCLM_apply_apply (bumpToComplexSchwartz (bumpH1 c)).hasTemperateGrowth,
      bumpToComplexSchwartz_apply, coordSchwartz_apply, coordSchwartz_apply]
    by_cases hy : y ∈ Metric.closedBall c.center (5 * c.R / 16)
    · have hb1 : bumpBlend c y = 1 := (bumpBlend c).one_of_mem_closedBall
        (by
          rw [bumpBlend_rIn]
          exact Metric.closedBall_subset_closedBall (by linarith [c.hR_pos]) hy)
      simp [hb1, Complex.real_smul]
    · have h0 : bumpH1 c y = 0 := by
        by_contra hne
        have : y ∈ tsupport (bumpH1 c) := subset_tsupport _ hne
        rw [(bumpH1 c).tsupport_eq, bumpH1_rOut] at this
        exact hy this
      simp [h0]
  have hinc0 : ‖BesselPotentialSpace.inclusion (zero_le_one : (0 : ℝ) ≤ 1)
      (SchwartzMap.toBesselPotentialSpaceCLM 1 2 u_φ)‖ ≤ C0' * ‖toV o hkl φ‖ := by
    rw [BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM]
    calc ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2 u_φ‖
        = ‖L0 (toH o hkl φ)‖ := by rw [localizeH_toH]
      _ ≤ C0' * ‖toH o hkl φ‖ := L0.le_opNorm (toH o hkl φ)
      _ ≤ C0' * ‖toV o hkl φ‖ :=
          mul_le_mul_of_nonneg_left (by simpa using norm_toH_le_norm_toV o hkl φ) (norm_nonneg L0)
  rw [← hmul]
  calc ‖BesselPotentialSpace.smulLeftCLM 1 (bumpToComplexSchwartz (bumpH1 c))
          (SchwartzMap.toBesselPotentialSpaceCLM 1 2 u_φ)‖
      ≤ Cell * (‖(c.localSymbol hkl).toSymbol.quantizeSobolev
            (c.hasCompactSpatialSupport_localSymbol hkl) 1
            (SchwartzMap.toBesselPotentialSpaceCLM 1 2 u_φ)‖ +
          ‖BesselPotentialSpace.inclusion (zero_le_one : (0 : ℝ) ≤ 1)
            (SchwartzMap.toBesselPotentialSpaceCLM 1 2 u_φ)‖) := hCell _
    _ ≤ Cell * (C1 * ‖toV o hkl φ‖ + C0' * ‖toV o hkl φ‖) :=
        mul_le_mul_of_nonneg_left (add_le_add (hC1 φ) hinc0) hCell0
    _ = Cell * (C1 + C0') * ‖toV o hkl φ‖ := by ring

/-- Continuous `H¹` chart localization `HodgeH1 o hkl →L[ℝ] H^{1}(CoordinateSpace m,
FormFiber m k)` built from the localized elliptic a priori estimate. -/
def localizeH1 [BoundarylessManifold I M] [CompactSpace M] [NeZero m]
    (c : HodgeChart I o) (hkl : k + l = m) :
    HodgeH1 o hkl →L[ℝ] H^{1}(CoordinateSpace m, FormFiber m k) :=
  (coordSchwartzH1 c).extendOfNorm (toV o hkl)

@[simp]
theorem localizeH1_toV [BoundarylessManifold I M] [CompactSpace M] [NeZero m]
    [MeasurableSpace E] [BorelSpace E] (c : HodgeChart I o) (hkl : k + l = m)
    (φ : SmoothForm I M ℝ k) :
    localizeH1 c hkl (toV o hkl φ) =
      SchwartzMap.toBesselPotentialSpaceCLM 1 2
        (coordSchwartz c (bumpH1 c) (bumpH1 c).contDiff (r := 5 * c.R / 16)
          (by linarith [c.hR_pos]) (by rw [(bumpH1 c).tsupport_eq, bumpH1_rOut]) φ) :=
  LinearMap.extendOfNorm_eq (denseRange_toV o hkl) (exists_norm_coordSchwartzH1_le c hkl) φ

/-- **Pillar 1 (Rellich compactness on forms)**: on a compact Hausdorff boundaryless oriented smooth
Riemannian manifold of positive dimension `m = k + l`, the canonical inclusion
`hodgeInc o hkl : HodgeH1 o hkl →L[ℝ] HodgeL2 o hkl` is a compact operator. -/
theorem isCompactOperator_hodgeInc [BoundarylessManifold I M] [CompactSpace M] [NeZero m]
    [MeasurableSpace E] [BorelSpace E]
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) :
    IsCompactOperator (hodgeInc o hkl) := by
  obtain ⟨cov⟩ := exists_hodgeCover o
  let θ : ∀ i : Fin cov.N, ContDiffBump (cov.chart i).center := fun i ↦
    { rIn := (cov.chart i).R / 8
      rOut := 3 * (cov.chart i).R / 16
      rIn_pos := by linarith [(cov.chart i).hR_pos]
      rIn_lt_rOut := by linarith [(cov.chart i).hR_pos] }
  let T : Fin cov.N → (HodgeH1 o hkl →L[ℝ] HodgeL2 o hkl) := fun i ↦
    (reconstructH (cov.chart i) hkl (cov.weight i) (cov.hweight_smooth i)
      (by linarith [(cov.chart i).hR_pos]) (cov.hweight_supp i)).comp
      (((BesselPotentialSpace.inclusion (zero_le_one : (0 : ℝ) ≤ 1) ∘L
          BesselPotentialSpace.smulLeftCLM 1 (bumpToComplexSchwartz (θ i))).restrictScalars ℝ).comp
        (localizeH1 (cov.chart i) hkl))
  have hT_comp : ∀ i : Fin cov.N, IsCompactOperator (T i) := fun i ↦ by
    have hrell : IsCompactOperator
        ((BesselPotentialSpace.inclusion (zero_le_one : (0 : ℝ) ≤ 1) ∘L
          BesselPotentialSpace.smulLeftCLM (F := FormFiber m k) 1
            (bumpToComplexSchwartz (θ i))).restrictScalars ℝ) :=
      BesselPotentialSpace.isCompactOperator_inclusion_comp_smulLeftCLM
        (F := FormFiber m k) (bumpToComplexSchwartz (θ i)) zero_lt_one
    exact (hrell.comp_clm (localizeH1 (cov.chart i) hkl)).clm_comp _
  have hsum_eq : (∑ i : Fin cov.N, T i) = hodgeInc o hkl := by
    ext w
    rw [sum_apply]
    refine (denseRange_toV o hkl).induction_on w
      (isClosed_eq (by fun_prop) (by fun_prop)) fun φ ↦ ?_
    have hterm : ∀ i : Fin cov.N, T i (toV o hkl φ) =
        reconstructH (cov.chart i) hkl (cov.weight i) (cov.hweight_smooth i)
          (by linarith [(cov.chart i).hR_pos]) (cov.hweight_supp i)
          (localizeH (cov.chart i) hkl (θ i) (θ i).contDiff (r := 3 * (cov.chart i).R / 16)
            (by linarith [(cov.chart i).hR_pos]) (by rw [(θ i).tsupport_eq]) (toH o hkl φ)) := by
      intro i
      simp only [T, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
        localizeH1_toV, localizeH_toH]
      congr 1
      rw [BesselPotentialSpace.smulLeftCLM_toBesselPotentialSpaceCLM,
        BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM]
      congr 1
      ext y
      rw [SchwartzMap.smulLeftCLM_apply_apply (bumpToComplexSchwartz (θ i)).hasTemperateGrowth,
        bumpToComplexSchwartz_apply, coordSchwartz_apply, coordSchwartz_apply]
      by_cases hy : y ∈ Metric.closedBall (cov.chart i).center (3 * (cov.chart i).R / 16)
      · have h1 : bumpH1 (cov.chart i) y = 1 := (bumpH1 (cov.chart i)).one_of_mem_closedBall
          (by rw [bumpH1_rIn]
              exact Metric.closedBall_subset_closedBall (by linarith [(cov.chart i).hR_pos]) hy)
        simp [h1, Complex.real_smul]
      · have h0 : θ i y = 0 := by
          by_contra hne
          have : y ∈ tsupport (θ i) := subset_tsupport _ hne
          rw [(θ i).tsupport_eq] at this
          exact hy this
        simp [h0]
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i, hodgeInc_toV]
    exact sum_reconstructH_localizeH cov hkl (fun i ↦ θ i) (fun i ↦ (θ i).contDiff)
      (fun i ↦ 3 * (cov.chart i).R / 16) (fun i ↦ by linarith [(cov.chart i).hR_pos])
      (fun i ↦ by rw [(θ i).tsupport_eq])
      (fun i y hy ↦ (θ i).one_of_mem_closedBall hy) (toH o hkl φ)
  rw [← hsum_eq]
  exact Submodule.sum_mem
    (compactOperator (RingHom.id ℝ) (HodgeH1 o hkl) (HodgeL2 o hkl)) fun i _ ↦ hT_comp i

end Compactness

end TauCeti
