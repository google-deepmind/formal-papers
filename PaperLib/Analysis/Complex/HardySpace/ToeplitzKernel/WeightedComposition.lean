/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.HardySpace.ToeplitzKernel.Basic
public import PaperLib.Analysis.Complex.HardySpace.ToeplitzKernel.Multiplier
public import PaperLib.Analysis.Complex.HardySpace.ToeplitzKernel.Automorphism
public import PaperLib.Analysis.Fourier.HardyComposition

import TauCeti.MeasureTheory.Function.Lp.Precomposition

/-!
# Toeplitz Kernels, Shift Intertwining, and Unitary Weighted Composition on Model Spaces

This module re-exports the Smirnov outer-division, minimal Toeplitz kernel, Carleson multiplier,
Câmara–Partington, Crofoot, and disc-automorphism pullback theory from
`PaperLib.Analysis.Complex.HardySpace.ToeplitzKernel.Basic`,
`PaperLib.Analysis.Complex.HardySpace.ToeplitzKernel.Multiplier`, and
`PaperLib.Analysis.Complex.HardySpace.ToeplitzKernel.Automorphism`, and proves analytic
invariance of the boundary pullback, shift intertwining $C_\psi S C_\psi^{-1} = T_\psi$, and
unitary equivalence of model spaces under weighted composition operators (GMR Theorem 6.8),
together with positive and negative witnesses,

## Main declarations

- **Boundary pullback analyticity & inner preservation**:
  `Hardy.compDiskAutomorphismLinf_mem_hardyMultiplierAlgebra`,
  `Hardy.diskFunction_toeplitz_compDiskAutomorphismLinf`,
  `Hardy.isInnerMultiplier_compDiskAutomorphismLinf`.
- **Intertwining and GMR Theorem 6.8**:
  `Hardy.compositionOpDiskAutomorphism`,
  `Hardy.compositionOp_comp_hardyShift_comp_symm`,
  `Hardy.weightedCompositionOp`, `Hardy.diskFunction_weightedCompositionOp`,
  `Hardy.weightedCompositionOp_toeplitz`,
  `Hardy.weightedCompositionModelSpaceEquiv`,
  `Hardy.coe_weightedCompositionModelSpaceEquiv_apply`.
- **Positive and negative witnesses**:
  `Hardy.exists_ne_zero_mem_minToeplitzKernel`,
  `Hardy.not_hardyBasis_one_mem_minToeplitzKernel_hardyBasis_zero`,
  `Hardy.isOuterSmirnovRatio_one`,
  `Hardy.not_isOuterSmirnovRatio_zero`,
  `Hardy.not_isCarlesonMultiplierFor_top_of_not_memLp`,
  `Hardy.exists_diskAutomorphism_ne_id`.

## References

* Yuxia Liang, Jonathan R. Partington, *Cyclic nearly invariant subspaces for semigroups of
  isometries*, arXiv:2309.08306 (2023) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Complex Filter MeasureTheory Metric Set Submodule Topology
open scoped ENNReal InnerProductSpace NNReal

open TauCeti

namespace Hardy

private abbrev μT : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)

private abbrev L2T := Lp ℂ 2 μT

private abbrev LinfT := Lp ℂ ∞ μT

private abbrev toC (t : UnitAddCircle) : ℂ := (AddCircle.toCircle t : ℂ)

private lemma ext_diskFunction {x y : HardySpace}
    (h : ∀ z ∈ Metric.ball (0 : ℂ) 1, x.diskFunction z = y.diskFunction z) : x = y := by
  rw [← sub_eq_zero, ← HardySpace.eqOn_diskFunction_zero_iff]
  intro z hz
  rw [Pi.zero_apply, HardySpace.diskFunction_sub _ _ (mem_ball_zero_iff.mp hz), h z hz, sub_self]

private lemma coe_toeplitz_hardyBasis_zero_ae {a : LinfT} (ha : a ∈ hardyMultiplierAlgebra) :
    ((toeplitz a (hardyBasis 0) : HardySpace) : L2T) =ᵐ[μT] (a : UnitAddCircle → ℂ) := by
  rw [coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra ha]
  filter_upwards [Lp.multiplicationOperator_ae a ((hardyBasis 0 : HardySpace) : L2T),
    AddCircle.coeFn_fourierLp (T := 1) 2 0] with t ht h0
  rw [ht, coe_hardyBasis, AddCircle.coe_fourierBasis, Nat.cast_zero, h0, AddCircle.fourier_zero,
      smul_eq_mul, mul_one]

private lemma qmp_diskAutomorphismBoundary (u : Circle) (a : Metric.ball (0 : ℂ) 1) :
    QuasiMeasurePreserving (diskAutomorphismBoundary u a) μT μT :=
  QuasiMeasurePreserving.of_map_le_smul
    (continuous_diskAutomorphismBoundary u a).aemeasurable
    (map_haar_diskAutomorphismBoundary_le u a)

private lemma one_sub_conj_a_mul_ne_zero (a : Metric.ball (0 : ℂ) 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    1 - starRingEnd ℂ a.val * z ≠ 0 :=
  one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hz (mem_ball_zero_iff.mp a.property)

private lemma one_sub_norm_a_sq_pos (a : Metric.ball (0 : ℂ) 1) :
    0 < 1 - ‖a.val‖ ^ 2 := by
  have ha : ‖a.val‖ < 1 := mem_ball_zero_iff.mp a.property
  nlinarith [norm_nonneg a.val]

/-! ### Analyticity of the boundary pullback and shift intertwining -/

section AnalyticPullbackAndIntertwining

private lemma diskFunction_toeplitz_diskAutomorphismMultiplier_pow
    (u : Circle) (a : Metric.ball (0 : ℂ) 1) (n : ℕ) {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    (toeplitz ((diskAutomorphismMultiplier u a) ^ n) (hardyBasis 0)).diskFunction w =
      diskAutomorphism u a w ^ n := by
  induction n with
  | zero =>
    simp only [pow_zero]
    rw [show (1 : LinfT) = algebraMap ℂ LinfT 1 from (map_one _).symm, toeplitz_algebraMap]
    simp
  | succ m ih =>
    have hm_alg : (diskAutomorphismMultiplier u a) ^ m ∈ hardyMultiplierAlgebra :=
      pow_mem (isInnerMultiplier_diskAutomorphismMultiplier u a).mem_hardyMultiplierAlgebra m
    rw [pow_succ']
    have hcomp : toeplitz (diskAutomorphismMultiplier u a * (diskAutomorphismMultiplier u a) ^ m) =
        toeplitz (diskAutomorphismMultiplier u a) ∘L
          toeplitz ((diskAutomorphismMultiplier u a) ^ m) :=
      (toeplitz_comp_of_analytic (diskAutomorphismMultiplier u a)
        ((diskAutomorphismMultiplier u a) ^ m) ((mem_hardyMultiplierAlgebra_iff _).mp hm_alg)).symm
    rw [hcomp, ContinuousLinearMap.comp_apply,
      diskFunction_toeplitz_apply
        (isInnerMultiplier_diskAutomorphismMultiplier u a).mem_hardyMultiplierAlgebra _
        (mem_ball_zero_iff.mp hw),
      diskFunction_toeplitz_diskAutomorphismMultiplier u a hw, ih, pow_succ']

private lemma compL2_hardyBasis_eq
    (u : Circle) (a : Metric.ball (0 : ℂ) 1) (n : ℕ) :
    Lp.compOfMapLeSmul ℂ
        (continuous_diskAutomorphismBoundary u a).aemeasurable ENNReal.ofReal_ne_top
        (map_haar_diskAutomorphismBoundary_le u a) (hardyBasis n : L2T) =
      ((toeplitz ((diskAutomorphismMultiplier u a) ^ n) (hardyBasis 0) : HardySpace) : L2T) := by
  have hpow : (diskAutomorphismMultiplier u a) ^ n ∈ hardyMultiplierAlgebra :=
    pow_mem (isInnerMultiplier_diskAutomorphismMultiplier u a).mem_hardyMultiplierAlgebra n
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_compOfMapLeSmul (𝕜 := ℂ)
      (continuous_diskAutomorphismBoundary u a).aemeasurable ENNReal.ofReal_ne_top
      (map_haar_diskAutomorphismBoundary_le u a) (hardyBasis n : L2T),
    (qmp_diskAutomorphismBoundary u a).ae_eq_comp (AddCircle.coeFn_fourierLp (T := 1) 2 (n : ℤ)),
    coe_toeplitz_hardyBasis_zero_ae hpow,
    Lp.coeFn_pow (diskAutomorphismMultiplier u a) n,
    coeFn_diskAutomorphismMultiplier_ae u a] with t h1 h2 h3 h4 h5
  rw [h1, h3, h4, Pi.pow_apply, h5]
  change ((hardyBasis n : L2T) (diskAutomorphismBoundary u a t)) = _
  have hfn : ((hardyBasis n : L2T) (diskAutomorphismBoundary u a t)) =
      AddCircle.fourier (T := 1) (n : ℤ) (diskAutomorphismBoundary u a t) := by
    rw [coe_hardyBasis, AddCircle.coe_fourierBasis]
    exact h2
  rw [hfn, AddCircle.fourier_apply, natCast_zsmul, AddCircle.toCircle_nsmul, Circle.coe_pow,
    toCircle_diskAutomorphismBoundary]

private lemma compDiskAutomorphismLinf_spec (u : Circle) (a : Metric.ball (0 : ℂ) 1)
    {θ : LinfT} (hθ : θ ∈ hardyMultiplierAlgebra) :
    compDiskAutomorphismLinf u a θ ∈ hardyMultiplierAlgebra ∧
      ∀ w ∈ Metric.ball (0 : ℂ) 1,
        (toeplitz (compDiskAutomorphismLinf u a θ) (hardyBasis 0)).diskFunction w =
          (toeplitz θ (hardyBasis 0)).diskFunction (diskAutomorphism u a w) := by
  let θ₀ : HardySpace := toeplitz θ (hardyBasis 0)
  let e2 : L2T →L[ℂ] L2T :=
    Lp.compOfMapLeSmul ℂ
      (continuous_diskAutomorphismBoundary u a).aemeasurable ENNReal.ofReal_ne_top
      (map_haar_diskAutomorphismBoundary_le u a)
  have hU_mem : ∀ f : HardySpace, e2 (f : L2T) ∈ hardySubmodule := by
    refine (Submodule.dense_iff_topologicalClosure_eq_top.mpr hardyBasis.dense_span).induction
      (fun x hx ↦ ?_) (isClosed_hardySubmodule.preimage (e2.continuous.comp continuous_subtypeVal))
    induction hx using Submodule.span_induction with
    | mem _ hy =>
      obtain ⟨n, rfl⟩ := hy
      rw [show e2 (hardyBasis n : L2T) =
          ((toeplitz ((diskAutomorphismMultiplier u a) ^ n) (hardyBasis 0) : HardySpace) : L2T)
        from compL2_hardyBasis_eq u a n]
      exact (toeplitz _ (hardyBasis 0)).property
    | zero => simp
    | add _ _ _ _ hx hy => rw [Submodule.coe_add, map_add]; exact hardySubmodule.add_mem hx hy
    | smul c _ _ hx => rw [Submodule.coe_smul, map_smul]; exact hardySubmodule.smul_mem c hx
  have hU_eq (f : HardySpace) :
      (⟨e2 (f : L2T), hU_mem f⟩ : HardySpace) =
        HardySpace.compositionOp (diskAutomorphism u a)
          (differentiableOn_diskAutomorphism u a) (mapsTo_ball_diskAutomorphism u a) f := by
    let T : HardySpace →L[ℂ] HardySpace :=
      hardySubmodule.orthogonalProjectionOnto ∘L e2 ∘L hardySubmodule.subtypeL
    have hT_apply (x : HardySpace) : T x = ⟨e2 (x : L2T), hU_mem x⟩ := by
      apply Subtype.ext
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        Submodule.coe_orthogonalProjectionOnto_apply, Submodule.subtypeL_apply]
      exact Submodule.starProjection_eq_self_iff.mpr (hU_mem x)
    rw [← hT_apply f]
    have hEq : T = HardySpace.compositionOp (diskAutomorphism u a)
        (differentiableOn_diskAutomorphism u a) (mapsTo_ball_diskAutomorphism u a) := by
      refine ContinuousLinearMap.ext fun x ↦ ?_
      refine (Submodule.dense_iff_topologicalClosure_eq_top.mpr hardyBasis.dense_span).induction
        (fun y hy ↦ ?_) (isClosed_eq T.continuous (HardySpace.compositionOp _ _ _).continuous) x
      induction hy using Submodule.span_induction with
      | mem _ hz =>
        obtain ⟨n, rfl⟩ := hz
        refine ext_diskFunction fun w hw ↦ ?_
        rw [HardySpace.diskFunction_compositionOp_hardyBasis _ _ n hw, hT_apply]
        have hbn : (⟨e2 (hardyBasis n : L2T), hU_mem (hardyBasis n)⟩ : HardySpace) =
            toeplitz ((diskAutomorphismMultiplier u a) ^ n) (hardyBasis 0) :=
          Subtype.ext (compL2_hardyBasis_eq u a n)
        rw [hbn]
        exact diskFunction_toeplitz_diskAutomorphismMultiplier_pow u a n hw
      | zero => simp
      | add _ _ _ _ hx hy => rw [map_add, map_add, hx, hy]
      | smul c _ _ hx => rw [map_smul, map_smul, hx]
    exact DFunLike.congr_fun hEq f
  have hθ_ae : (compDiskAutomorphismLinf u a θ : UnitAddCircle → ℂ) =ᵐ[μT]
      ((⟨e2 (θ₀ : L2T), hU_mem θ₀⟩ : HardySpace) : L2T) := by
    change _ =ᵐ[μT] (e2 (θ₀ : L2T) : UnitAddCircle → ℂ)
    filter_upwards [coeFn_compDiskAutomorphismLinf_ae u a θ,
      Lp.coeFn_compOfMapLeSmul (𝕜 := ℂ)
        (continuous_diskAutomorphismBoundary u a).aemeasurable ENNReal.ofReal_ne_top
        (map_haar_diskAutomorphismBoundary_le u a) (θ₀ : L2T),
      (qmp_diskAutomorphismBoundary u a).ae_eq_comp (coe_toeplitz_hardyBasis_zero_ae hθ)]
      with t h1 h2 h3
    rw [h1]
    change θ (diskAutomorphismBoundary u a t) = _
    rw [h2]
    exact h3.symm
  have hmem_alg : compDiskAutomorphismLinf u a θ ∈ hardyMultiplierAlgebra := by
    rw [mem_hardyMultiplierAlgebra_iff]
    intro n hn
    rw [AddCircle.fourierCoeff_congr_ae hθ_ae]
    exact HardySpace.fourierCoeff_eq_zero _ hn
  refine ⟨hmem_alg, fun w hw ↦ ?_⟩
  have heq_hardy : toeplitz (compDiskAutomorphismLinf u a θ) (hardyBasis 0) =
      ⟨e2 (θ₀ : L2T), hU_mem θ₀⟩ := Subtype.ext <| Lp.ext <|
    (coe_toeplitz_hardyBasis_zero_ae hmem_alg).trans hθ_ae
  rw [heq_hardy, hU_eq θ₀, HardySpace.diskFunction_compositionOp _ _ θ₀ hw]

/-- `Hardy.compDiskAutomorphismLinf u a` preserves the analytic multiplier algebra
$H^\infty(\mathbb{T})$. -/
theorem compDiskAutomorphismLinf_mem_hardyMultiplierAlgebra
    (u : Circle) (a : Metric.ball (0 : ℂ) 1)
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : θ ∈ hardyMultiplierAlgebra) :
    compDiskAutomorphismLinf u a θ ∈ hardyMultiplierAlgebra :=
  (compDiskAutomorphismLinf_spec u a hθ).1

/-- Disk function of the boundary pullback $\theta \circ \psi_{u, a}$:
$F_{T_{\theta \circ \psi} e_0}(w) = F_{T_\theta e_0}(\psi(w))$ for all $w \in B(0, 1)$. -/
theorem diskFunction_toeplitz_compDiskAutomorphismLinf
    (u : Circle) (a : Metric.ball (0 : ℂ) 1)
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : θ ∈ hardyMultiplierAlgebra)
    {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    (toeplitz (compDiskAutomorphismLinf u a θ) (hardyBasis 0)).diskFunction w =
      (toeplitz θ (hardyBasis 0)).diskFunction (diskAutomorphism u a w) :=
  (compDiskAutomorphismLinf_spec u a hθ).2 w hw

/-- `Hardy.compDiskAutomorphismLinf u a` preserves inner multipliers. -/
theorem isInnerMultiplier_compDiskAutomorphismLinf
    (u : Circle) (a : Metric.ball (0 : ℂ) 1)
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : IsInnerMultiplier θ) :
    IsInnerMultiplier (compDiskAutomorphismLinf u a θ) := by
  refine isInnerMultiplier_iff.mpr
    ⟨compDiskAutomorphismLinf_mem_hardyMultiplierAlgebra u a hθ.mem_hardyMultiplierAlgebra, ?_⟩
  filter_upwards [coeFn_compDiskAutomorphismLinf_ae u a θ,
    (qmp_diskAutomorphismBoundary u a).ae hθ.ae_norm_eq_one] with t ht h1
  rwa [ht]

/-- The invertible composition operator $C_{\psi_{u, a}}$ on `TauCeti.HardySpace` induced by a
disc automorphism $\psi_{u, a}$, with inverse $C_{\psi_{u, a}^{-1}}$. -/
def compositionOpDiskAutomorphism (u : Circle) (a : Metric.ball (0 : ℂ) 1) :
    HardySpace ≃L[ℂ] HardySpace :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    (HardySpace.compositionOp (diskAutomorphism u a)
      (differentiableOn_diskAutomorphism u a) (mapsTo_ball_diskAutomorphism u a))
    (HardySpace.compositionOp (diskAutomorphismInv u a)
      (differentiableOn_diskAutomorphismInv u a) (mapsTo_ball_diskAutomorphismInv u a))
    (ContinuousLinearMap.ext fun x ↦ ext_diskFunction fun z hz ↦ by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        HardySpace.diskFunction_compositionOp _ _ _ hz,
        HardySpace.diskFunction_compositionOp _ _ _ (mapsTo_ball_diskAutomorphism u a hz),
        diskAutomorphismInv_comp u a (mem_ball_zero_iff.mp hz).le])
    (ContinuousLinearMap.ext fun x ↦ ext_diskFunction fun z hz ↦ by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        HardySpace.diskFunction_compositionOp _ _ _ hz,
        HardySpace.diskFunction_compositionOp _ _ _ (mapsTo_ball_diskAutomorphismInv u a hz),
        diskAutomorphism_comp_inv u a (mem_ball_zero_iff.mp hz).le])

/-- **Shift intertwining for disc automorphisms:**
$C_\psi \circ S \circ C_\psi^{-1} = T_\psi$ on `TauCeti.HardySpace`. -/
theorem compositionOp_comp_hardyShift_comp_symm
    (u : Circle) (a : Metric.ball (0 : ℂ) 1) :
    (compositionOpDiskAutomorphism u a : HardySpace →L[ℂ] HardySpace) ∘L hardyShift ∘L
        ((compositionOpDiskAutomorphism u a).symm : HardySpace →L[ℂ] HardySpace) =
      toeplitz (diskAutomorphismMultiplier u a) := by
  ext1 f
  refine ext_diskFunction fun z hz ↦ ?_
  have hψz : diskAutomorphism u a z ∈ Metric.ball (0 : ℂ) 1 := mapsTo_ball_diskAutomorphism u a hz
  change (HardySpace.compositionOp (diskAutomorphism u a) _ _
    (hardyShift (HardySpace.compositionOp (diskAutomorphismInv u a) _ _ f))).diskFunction z = _
  rw [HardySpace.diskFunction_compositionOp _ _ _ hz,
    diskFunction_hardyShift _ (mem_ball_zero_iff.mp hψz),
    HardySpace.diskFunction_compositionOp _ _ _ hψz,
    diskAutomorphismInv_comp u a (mem_ball_zero_iff.mp hz).le,
    diskFunction_toeplitz_apply
      (isInnerMultiplier_diskAutomorphismMultiplier u a).mem_hardyMultiplierAlgebra f
      (mem_ball_zero_iff.mp hz),
    diskFunction_toeplitz_diskAutomorphismMultiplier u a hz]

end AnalyticPullbackAndIntertwining

/-! ### Unitary weighted composition operators and GMR Theorem 6.8 -/

section WeightedCompositionModelSpace

private def weightedCompCLM (u : Circle) (a : Metric.ball (0 : ℂ) 1) :
    HardySpace →L[ℂ] HardySpace :=
  toeplitz (weightMultiplier a) ∘L
    HardySpace.compositionOp (diskAutomorphism u a)
      (differentiableOn_diskAutomorphism u a) (mapsTo_ball_diskAutomorphism u a)

private lemma diskFunction_weightedCompCLM (u : Circle) (a : Metric.ball (0 : ℂ) 1)
    (f : HardySpace) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (weightedCompCLM u a f).diskFunction z =
      ((Real.sqrt (1 - ‖a.val‖ ^ 2) : ℂ) / (1 - starRingEnd ℂ a.val * z)) *
        f.diskFunction (diskAutomorphism u a z) := by
  rw [weightedCompCLM, ContinuousLinearMap.comp_apply,
    diskFunction_toeplitz_apply (weightMultiplier_mem_hardyMultiplierAlgebra a) _
      (mem_ball_zero_iff.mp hz),
    diskFunction_toeplitz_weightMultiplier a hz, HardySpace.diskFunction_compositionOp _ _ f hz]

private lemma norm_weightedCompCLM_apply (u : Circle) (a : Metric.ball (0 : ℂ) 1)
    (f : HardySpace) :
    ‖weightedCompCLM u a f‖ = ‖f‖ := by
  have hinner_basis (m n : ℕ) :
      ⟪weightedCompCLM u a (hardyBasis m), weightedCompCLM u a (hardyBasis n)⟫_ℂ =
        ⟪hardyBasis m, hardyBasis n⟫_ℂ := by
    have hpow_ae (k : ℕ) :
        ((weightedCompCLM u a (hardyBasis k) : HardySpace) : L2T) =ᵐ[μT]
          fun t ↦ weightMultiplierFn a t * (diskAutomorphism u a (toC t)) ^ k := by
      have hpow : (diskAutomorphismMultiplier u a) ^ k ∈ hardyMultiplierAlgebra :=
        pow_mem (isInnerMultiplier_diskAutomorphismMultiplier u a).mem_hardyMultiplierAlgebra k
      have hcomp_eq : HardySpace.compositionOp (diskAutomorphism u a)
            (differentiableOn_diskAutomorphism u a) (mapsTo_ball_diskAutomorphism u a)
            (hardyBasis k) =
          toeplitz ((diskAutomorphismMultiplier u a) ^ k) (hardyBasis 0) :=
        ext_diskFunction fun w hw ↦ by
          rw [HardySpace.diskFunction_compositionOp_hardyBasis _ _ k hw]
          exact (diskFunction_toeplitz_diskAutomorphismMultiplier_pow u a k hw).symm
      rw [weightedCompCLM, ContinuousLinearMap.comp_apply, hcomp_eq,
        coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra
          (weightMultiplier_mem_hardyMultiplierAlgebra a)]
      filter_upwards [Lp.multiplicationOperator_ae (weightMultiplier a)
          (toeplitz ((diskAutomorphismMultiplier u a) ^ k) (hardyBasis 0) : L2T),
        coeFn_weightMultiplier_ae a, coe_toeplitz_hardyBasis_zero_ae hpow,
        Lp.coeFn_pow (diskAutomorphismMultiplier u a) k,
        coeFn_diskAutomorphismMultiplier_ae u a] with t h1 h2 h3 h4 h5
      rw [h1, smul_eq_mul, h2, h3, h4, Pi.pow_apply, h5]
    change ⟪((weightedCompCLM u a (hardyBasis m) : HardySpace) : L2T),
        ((weightedCompCLM u a (hardyBasis n) : HardySpace) : L2T)⟫_ℂ =
      ⟪(hardyBasis m : L2T), (hardyBasis n : L2T)⟫_ℂ
    rw [L2.inner_def, L2.inner_def]
    have hL : (∫ t : UnitAddCircle,
          ⟪((weightedCompCLM u a (hardyBasis m) : HardySpace) : L2T) t,
            ((weightedCompCLM u a (hardyBasis n) : HardySpace) : L2T) t⟫_ℂ ∂μT) =
        ∫ t : UnitAddCircle, poissonWeight a t •
          AddCircle.fourier (T := 1) ((n : ℤ) - (m : ℤ)) (diskAutomorphismBoundary u a t) ∂μT := by
      refine integral_congr_ae ?_
      filter_upwards [hpow_ae m, hpow_ae n] with t hm hn
      rw [hm, hn, RCLike.inner_apply, map_mul, Complex.real_smul]
      have hwsq : weightMultiplierFn a t * starRingEnd ℂ (weightMultiplierFn a t) =
          (poissonWeight a t : ℂ) := by
        rw [weightMultiplierFn_def, poissonWeight_def, map_div₀, Complex.conj_ofReal,
          div_mul_div_comm, ← Complex.ofReal_mul, Real.mul_self_sqrt (one_sub_norm_a_sq_pos a).le,
          Complex.mul_conj', Complex.ofReal_div, Complex.ofReal_pow]
      have hfour : AddCircle.fourier (T := 1) ((n : ℤ) - (m : ℤ)) (diskAutomorphismBoundary u a t) =
          (diskAutomorphism u a (toC t)) ^ n *
            starRingEnd ℂ ((diskAutomorphism u a (toC t)) ^ m) := by
        rw [AddCircle.fourier_apply, sub_eq_add_neg, add_zsmul, AddCircle.toCircle_add, neg_zsmul,
          AddCircle.toCircle_neg, natCast_zsmul, natCast_zsmul, AddCircle.toCircle_nsmul,
          AddCircle.toCircle_nsmul, Circle.coe_mul, Circle.coe_inv_eq_conj, Circle.coe_pow,
          Circle.coe_pow, toCircle_diskAutomorphismBoundary]
      rw [hfour, ← hwsq]
      ring
    have hR : (∫ t : UnitAddCircle, ⟪(hardyBasis m : L2T) t, (hardyBasis n : L2T) t⟫_ℂ ∂μT) =
        ∫ t : UnitAddCircle, AddCircle.fourier (T := 1) ((n : ℤ) - (m : ℤ)) t ∂μT := by
      refine integral_congr_ae ?_
      filter_upwards [AddCircle.coeFn_fourierLp (T :=
          1) 2 (m : ℤ), AddCircle.coeFn_fourierLp (T := 1) 2 (n : ℤ)]
        with t hm hn
      rw [coe_hardyBasis, AddCircle.coe_fourierBasis, coe_hardyBasis, AddCircle.coe_fourierBasis,
          hm, hn,
        RCLike.inner_apply, ← AddCircle.fourier_neg, ← AddCircle.fourier_add,
        show (n : ℤ) + -(m : ℤ) = (n : ℤ) - (m : ℤ) by ring]
    rw [hL, hR]
    exact integral_poissonWeight_mul_fourier_comp u a ((n : ℤ) - (m : ℤ))
  have hspan_norm : ∀ x ∈ Submodule.span ℂ (Set.range hardyBasis),
      ‖weightedCompCLM u a x‖ = ‖x‖ := by
    intro x hx
    suffices hsq : ⟪weightedCompCLM u a x, weightedCompCLM u a x⟫_ℂ = ⟪x, x⟫_ℂ by
      have hre := congrArg RCLike.re hsq
      rw [inner_self_eq_norm_sq, inner_self_eq_norm_sq] at hre
      nlinarith [norm_nonneg (weightedCompCLM u a x), norm_nonneg x]
    have hbilin : ∀ y ∈ Submodule.span ℂ (Set.range hardyBasis),
        ∀ z ∈ Submodule.span ℂ (Set.range hardyBasis),
        ⟪weightedCompCLM u a y, weightedCompCLM u a z⟫_ℂ = ⟪y, z⟫_ℂ := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem _ hy =>
        obtain ⟨m, rfl⟩ := hy
        intro z hz
        induction hz using Submodule.span_induction with
        | mem _ hz => obtain ⟨n, rfl⟩ := hz; exact hinner_basis m n
        | zero => simp
        | add _ _ _ _ hz1 hz2 => rw [map_add, inner_add_right, inner_add_right, hz1, hz2]
        | smul c _ _ hz1 => rw [map_smul, inner_smul_right, inner_smul_right, hz1]
      | zero => intro _ _; simp
      | add _ _ _ _ hy1 hy2 =>
        intro z hz; rw [map_add, inner_add_left, inner_add_left, hy1 z hz, hy2 z hz]
      | smul c _ _ hy1 =>
        intro z hz; rw [map_smul, inner_smul_left, inner_smul_left, hy1 z hz]
    exact hbilin x hx x hx
  exact (Submodule.dense_iff_topologicalClosure_eq_top.mpr hardyBasis.dense_span).induction
    hspan_norm (isClosed_eq (weightedCompCLM u a).continuous.norm continuous_norm) f

/-- **Unitary weighted composition operator on `TauCeti.HardySpace`:** for $u \in S^1$ and
$a \in B(0, 1)$,
$(U_{\psi} f)(z) = \frac{\sqrt{1 - |a|^2}}{1 - \bar{a} z} (C_{\psi} f)(z)$
is a unitary operator `HardySpace ≃ₗᵢ[ℂ] HardySpace`. -/
def weightedCompositionOp (u : Circle) (a : Metric.ball (0 : ℂ) 1) :
    HardySpace ≃ₗᵢ[ℂ] HardySpace :=
  let u' : Circle := u⁻¹
  let a' : Metric.ball (0 : ℂ) 1 := ⟨(u : ℂ) * a.val, by
    rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, one_mul]
    exact mem_ball_zero_iff.mp a.property⟩
  have hpsi : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      diskAutomorphism u' a' z = diskAutomorphismInv u a z := fun z _ ↦ by
    rw [diskAutomorphism_def, diskAutomorphismInv_def]
    have hu : (u' : ℂ) = starRingEnd ℂ (u : ℂ) := by
      dsimp only [u']; rw [Circle.coe_inv_eq_conj]
    have ha' : a'.val = (u : ℂ) * a.val := rfl
    have hu1 : starRingEnd ℂ (u : ℂ) * (u : ℂ) = 1 := by
      rw [Complex.conj_mul', Circle.norm_coe]; norm_num
    rw [hu, ha', map_mul]
    calc starRingEnd ℂ (u : ℂ) * (((u : ℂ) * a.val - z) /
            (1 - starRingEnd ℂ (u : ℂ) * starRingEnd ℂ a.val * z))
        = (starRingEnd ℂ (u : ℂ) * ((u : ℂ) * a.val - z)) /
            (1 - starRingEnd ℂ (u : ℂ) * starRingEnd ℂ a.val * z) := by ring
      _ = (a.val - starRingEnd ℂ (u : ℂ) * z) /
            (1 - starRingEnd ℂ a.val * (starRingEnd ℂ (u : ℂ) * z)) := by
            congr 1
            · linear_combination a.val * hu1
            · ring
  have hnorm_a' : ‖a'.val‖ = ‖a.val‖ := by
    change ‖(u : ℂ) * a.val‖ = ‖a.val‖; rw [norm_mul, Circle.norm_coe, one_mul]
  have hleft (f : HardySpace) : weightedCompCLM u' a' (weightedCompCLM u a f) = f :=
    ext_diskFunction fun z hz ↦ by
      have hψz : diskAutomorphism u' a' z ∈ Metric.ball (0 : ℂ) 1 :=
        mapsTo_ball_diskAutomorphism u' a' hz
      rw [diskFunction_weightedCompCLM u' a' _ hz, diskFunction_weightedCompCLM u a _ hψz,
        hpsi z hz, diskAutomorphism_comp_inv u a (mem_ball_zero_iff.mp hz).le, hnorm_a']
      have hden1 : 1 - starRingEnd ℂ a'.val * z ≠ 0 :=
        one_sub_conj_a_mul_ne_zero a' (mem_ball_zero_iff.mp hz).le
      have hprod : ((Real.sqrt (1 - ‖a.val‖ ^ 2) : ℂ) / (1 - starRingEnd ℂ a'.val * z)) *
          ((Real.sqrt (1 - ‖a.val‖ ^ 2) : ℂ) /
            (1 - starRingEnd ℂ a.val * diskAutomorphismInv u a z)) = 1 := by
        have hden_eq : (1 - starRingEnd ℂ a'.val * z) *
            (1 - starRingEnd ℂ a.val * diskAutomorphismInv u a z) =
            ((1 - ‖a.val‖ ^ 2 : ℝ) : ℂ) := by
          have ha'z : starRingEnd ℂ a'.val * z =
              starRingEnd ℂ a.val * (starRingEnd ℂ (u : ℂ) * z) := by
            change starRingEnd ℂ ((u : ℂ) * a.val) * z = _
            rw [map_mul]; ring
          have hden1' : 1 - starRingEnd ℂ a.val * (starRingEnd ℂ (u : ℂ) * z) ≠ 0 := by
            rwa [← ha'z]
          rw [ha'z, diskAutomorphismInv_def]
          have hsq : starRingEnd ℂ a.val * a.val = ((‖a.val‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.conj_mul', Complex.ofReal_pow]
          have hnum_eq : 1 - starRingEnd ℂ a.val *
              ((a.val - starRingEnd ℂ (u : ℂ) * z) /
                (1 - starRingEnd ℂ a.val * (starRingEnd ℂ (u : ℂ) * z))) =
              (1 - starRingEnd ℂ a.val * a.val) /
                (1 - starRingEnd ℂ a.val * (starRingEnd ℂ (u : ℂ) * z)) := by
            refine eq_div_of_mul_eq hden1' ?_
            rw [sub_mul, one_mul, mul_assoc, div_mul_cancel₀ _ hden1']
            ring
          rw [hnum_eq, mul_div_cancel₀ _ hden1', hsq]
          push_cast; ring
        rw [div_mul_div_comm, ← Complex.ofReal_mul,
          Real.mul_self_sqrt (one_sub_norm_a_sq_pos a).le, hden_eq,
          div_self (Complex.ofReal_ne_zero.mpr (one_sub_norm_a_sq_pos a).ne')]
      rw [← mul_assoc, hprod, one_mul]
  have hright (f : HardySpace) : weightedCompCLM u a (weightedCompCLM u' a' f) = f :=
    ext_diskFunction fun z hz ↦ by
      have hψz : diskAutomorphism u a z ∈ Metric.ball (0 : ℂ) 1 :=
        mapsTo_ball_diskAutomorphism u a hz
      rw [diskFunction_weightedCompCLM u a _ hz, diskFunction_weightedCompCLM u' a' _ hψz,
        hpsi _ hψz, diskAutomorphismInv_comp u a (mem_ball_zero_iff.mp hz).le, hnorm_a']
      have hprod : ((Real.sqrt (1 - ‖a.val‖ ^ 2) : ℂ) / (1 - starRingEnd ℂ a.val * z)) *
          ((Real.sqrt (1 - ‖a.val‖ ^ 2) : ℂ) /
            (1 - starRingEnd ℂ a'.val * diskAutomorphism u a z)) = 1 := by
        have hden_eq : (1 - starRingEnd ℂ a.val * z) *
            (1 - starRingEnd ℂ a'.val * diskAutomorphism u a z) =
            ((1 - ‖a.val‖ ^ 2 : ℝ) : ℂ) := by
          have hden1 : 1 - starRingEnd ℂ a.val * z ≠ 0 :=
            one_sub_conj_a_mul_ne_zero a (mem_ball_zero_iff.mp hz).le
          have hu1 : starRingEnd ℂ (u : ℂ) * (u : ℂ) = 1 := by
            rw [Complex.conj_mul', Circle.norm_coe]; norm_num
          have ha'w : starRingEnd ℂ a'.val * diskAutomorphism u a z =
              starRingEnd ℂ a.val * ((a.val - z) / (1 - starRingEnd ℂ a.val * z)) := by
            change starRingEnd ℂ ((u : ℂ) * a.val) * _ = _
            rw [map_mul, diskAutomorphism_def]
            calc starRingEnd ℂ (u : ℂ) * starRingEnd ℂ a.val *
                  ((u : ℂ) * ((a.val - z) / (1 - starRingEnd ℂ a.val * z)))
                = (starRingEnd ℂ (u : ℂ) * (u : ℂ)) *
                    (starRingEnd ℂ a.val * ((a.val - z) / (1 - starRingEnd ℂ a.val * z))) := by ring
              _ = _ := by rw [hu1, one_mul]
          rw [ha'w]
          have hsq : starRingEnd ℂ a.val * a.val = ((‖a.val‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.conj_mul', Complex.ofReal_pow]
          have hnum_eq : 1 - starRingEnd ℂ a.val * ((a.val - z) / (1 - starRingEnd ℂ a.val * z)) =
              (1 - starRingEnd ℂ a.val * a.val) / (1 - starRingEnd ℂ a.val * z) := by
            field_simp [hden1]; ring
          rw [hnum_eq, mul_div_cancel₀ _ hden1, hsq]
          push_cast; ring
        rw [div_mul_div_comm, ← Complex.ofReal_mul,
          Real.mul_self_sqrt (one_sub_norm_a_sq_pos a).le, hden_eq,
          div_self (Complex.ofReal_ne_zero.mpr (one_sub_norm_a_sq_pos a).ne')]
      rw [← mul_assoc, hprod, one_mul]
  { toLinearEquiv :=
      { toFun := weightedCompCLM u a
        invFun := weightedCompCLM u' a'
        map_add' := map_add _
        map_smul' := map_smul _
        left_inv := hleft
        right_inv := hright }
    norm_map' := norm_weightedCompCLM_apply u a }

/-- Disk-function formula for `Hardy.weightedCompositionOp u a`:
$(U_\psi f)(z) = \frac{\sqrt{1 - |a|^2}}{1 - \bar{a} z}\,F_f(\psi(z))$ on $B(0, 1)$. -/
theorem diskFunction_weightedCompositionOp (u : Circle) (a : Metric.ball (0 : ℂ) 1)
    (f : HardySpace) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (weightedCompositionOp u a f).diskFunction z =
      ((Real.sqrt (1 - ‖a.val‖ ^ 2) : ℂ) / (1 - starRingEnd ℂ a.val * z)) *
        f.diskFunction (diskAutomorphism u a z) :=
  diskFunction_weightedCompCLM u a f hz

/-- `Hardy.weightedCompositionOp u a` intertwines analytic Toeplitz operators with their
disc-automorphism pullbacks: $U_\psi (T_\theta f) = T_{\theta \circ \psi} (U_\psi f)$. -/
theorem weightedCompositionOp_toeplitz (u : Circle) (a : Metric.ball (0 : ℂ) 1)
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : θ ∈ hardyMultiplierAlgebra)
    (f : HardySpace) :
    weightedCompositionOp u a (toeplitz θ f) =
      toeplitz (compDiskAutomorphismLinf u a θ) (weightedCompositionOp u a f) := by
  refine ext_diskFunction fun z hz ↦ ?_
  have hψz : diskAutomorphism u a z ∈ Metric.ball (0 : ℂ) 1 := mapsTo_ball_diskAutomorphism u a hz
  rw [diskFunction_weightedCompositionOp u a _ hz,
    diskFunction_toeplitz_apply hθ f (mem_ball_zero_iff.mp hψz),
    diskFunction_toeplitz_apply (compDiskAutomorphismLinf_mem_hardyMultiplierAlgebra u a hθ)
      _ (mem_ball_zero_iff.mp hz),
    diskFunction_toeplitz_compDiskAutomorphismLinf u a hθ hz,
    diskFunction_weightedCompositionOp u a f hz]
  ring

/-- **GMR Theorem 6.8 (Unitary equivalence of model spaces under disc automorphisms):** for any
disc automorphism $\psi_{u, a}$ and any inner multiplier $\theta$, the unitary weighted
composition operator `Hardy.weightedCompositionOp u a` restricts to a unitary linear isometry
equivalence from `Hardy.modelSpace θ` onto `Hardy.modelSpace (compDiskAutomorphismLinf u a θ)`.
-/
def weightedCompositionModelSpaceEquiv (u : Circle) (a : Metric.ball (0 : ℂ) 1)
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : IsInnerMultiplier θ) :
    modelSpace θ ≃ₗᵢ[ℂ] modelSpace (compDiskAutomorphismLinf u a θ) :=
  have hmem_fwd : ∀ f ∈ modelSpace θ,
      weightedCompositionOp u a f ∈ modelSpace (compDiskAutomorphismLinf u a θ) := by
    intro f hf
    rw [mem_modelSpace_iff] at hf ⊢
    intro g
    have hfg : toeplitz (compDiskAutomorphismLinf u a θ) g =
        weightedCompositionOp u a (toeplitz θ ((weightedCompositionOp u a).symm g)) := by
      rw [weightedCompositionOp_toeplitz u a hθ.mem_hardyMultiplierAlgebra,
        LinearIsometryEquiv.apply_symm_apply]
    rw [hfg, (weightedCompositionOp u a).inner_map_map]
    exact hf ((weightedCompositionOp u a).symm g)
  have hmem_bwd : ∀ g ∈ modelSpace (compDiskAutomorphismLinf u a θ),
      (weightedCompositionOp u a).symm g ∈ modelSpace θ := by
    intro g hg
    rw [mem_modelSpace_iff] at hg ⊢
    intro f
    rw [← (weightedCompositionOp u a).inner_map_map, LinearIsometryEquiv.apply_symm_apply,
      weightedCompositionOp_toeplitz u a hθ.mem_hardyMultiplierAlgebra]
    exact hg (weightedCompositionOp u a f)
  { toLinearEquiv :=
      { toFun := fun f ↦ ⟨weightedCompositionOp u a f.val, hmem_fwd f.val f.property⟩
        invFun := fun g ↦ ⟨(weightedCompositionOp u a).symm g.val, hmem_bwd g.val g.property⟩
        map_add' := fun f₁ f₂ ↦ Subtype.ext (map_add (weightedCompositionOp u a) f₁.val f₂.val)
        map_smul' := fun c f ↦ Subtype.ext (map_smul (weightedCompositionOp u a) c f.val)
        left_inv := fun f ↦ Subtype.ext ((weightedCompositionOp u a).symm_apply_apply f.val)
        right_inv := fun g ↦ Subtype.ext ((weightedCompositionOp u a).apply_symm_apply g.val) }
    norm_map' := fun f ↦ (weightedCompositionOp u a).norm_map f.val }

/-- Coercing `Hardy.weightedCompositionModelSpaceEquiv u a hθ f` to `TauCeti.HardySpace`
equals `Hardy.weightedCompositionOp u a f`. -/
@[simp]
theorem coe_weightedCompositionModelSpaceEquiv_apply (u : Circle) (a : Metric.ball (0 : ℂ) 1)
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : IsInnerMultiplier θ)
    (f : modelSpace θ) :
    ((weightedCompositionModelSpaceEquiv u a hθ f :
        modelSpace (compDiskAutomorphismLinf u a θ)) : HardySpace) =
      weightedCompositionOp u a (f : HardySpace) :=
  (rfl)

end WeightedCompositionModelSpace

/-! ### Positive and negative witnesses -/

section Witnesses

/-- Positive witness: `hardyBasis 0` is a nonzero element of its minimal Toeplitz kernel. -/
theorem exists_ne_zero_mem_minToeplitzKernel :
    ∃ f : HardySpace, f ≠ 0 ∧ f ∈ minToeplitzKernel f := by
  refine ⟨hardyBasis 0, ?_, mem_minToeplitzKernel_self _⟩
  intro h0
  have h1 := hardyBasis.orthonormal.1 0
  rw [h0, norm_zero] at h1
  exact zero_ne_one h1

/-- Negative witness: `hardyBasis 1` does not belong to `Hardy.minToeplitzKernel (hardyBasis 0)`.
-/
theorem not_hardyBasis_one_mem_minToeplitzKernel_hardyBasis_zero :
    hardyBasis 1 ∉ minToeplitzKernel (hardyBasis 0) := by
  rw [minToeplitzKernel_hardyBasis_zero]
  exact not_hardyBasis_mem_modelSpace_fourierLp_natCast 1

/-- Positive witness: the constant function `1` on $\mathbb{T}$ is an outer Smirnov ratio. -/
theorem isOuterSmirnovRatio_one : IsOuterSmirnovRatio (fun _ : UnitAddCircle ↦ (1 : ℂ)) :=
  isOuterSmirnovRatio_const one_ne_zero

/-- Negative witness: the zero function on $\mathbb{T}$ is not an outer Smirnov ratio. -/
theorem not_isOuterSmirnovRatio_zero : ¬ IsOuterSmirnovRatio (fun _ : UnitAddCircle ↦ (0 : ℂ)) := by
  intro h
  obtain ⟨t, ht⟩ := h.ae_ne_zero.exists
  exact ht rfl

/-- Negative witness: if $k \colon \mathbb{T} \to \mathbb{C}$ is not in $L^2(\mathbb{T})$, then
$k$ is not a Carleson multiplier for the full Hardy space $\top$. -/
theorem not_isCarlesonMultiplierFor_top_of_not_memLp
    {k : UnitAddCircle → ℂ} (hk : ¬ MemLp k 2 (AddCircle.haarAddCircle (T := 1))) :
    ¬ IsCarlesonMultiplierFor k (⊤ : Submodule ℂ HardySpace) := by
  intro hcarl
  have hmem := (isCarlesonMultiplierFor_iff.mp hcarl).2.1 (hardyBasis 0) Submodule.mem_top
  refine hk (hmem.ae_eq ?_)
  filter_upwards [AddCircle.coeFn_fourierLp (T := 1) 2 0] with t h0
  rw [coe_hardyBasis, AddCircle.coe_fourierBasis, Nat.cast_zero, h0, AddCircle.fourier_zero,
      mul_one]

/-- Positive witness: nontrivial disc automorphisms exist (e.g., $\psi_{1, 1/2} \ne \mathrm{id}$).
-/
theorem exists_diskAutomorphism_ne_id :
    ∃ (u : Circle) (a : Metric.ball (0 : ℂ) 1), diskAutomorphism u a 0 ≠ 0 := by
  refine ⟨1, ⟨(1 / 2 : ℂ), by rw [mem_ball_zero_iff]; norm_num⟩, ?_⟩
  simp

end Witnesses

end Hardy
