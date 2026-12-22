/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Calculus.FDeriv.WithLp

/-!
# Nitsche Regularized Distance Below a Lipschitz Graph

Construction (under standard Lean axioms) of a `C²` regularized vertical distance function `ψ` below
the graph of an
`L`-Lipschitz function `φ : E → ℝ` on a finite-dimensional real inner product space `E`, following
Nitsche (1981).

## Main declarations

* `TauCeti.PDE.exists_nitscheRegularizedDistance`: constructs `ψ : WithLp 2 (ℝ × E) → ℝ` which is
  `C²` on `{z | z.fst < φ z.snd}` and satisfies
  `(2 / 3) (φ z.snd - z.fst) ≤ ψ z ≤ 2 (φ z.snd - z.fst)`,
  `-2 ≤ ∂_t ψ(z) ≤ -2 / 3`, `‖Dψ(z)‖ ≤ C₁`, and `‖D²ψ(z)‖ ≤ C₂ / ψ(z)`.

## References

* J. A. Nitsche, *On Korn's second inequality*, RAIRO Anal. Numér. 15 (1981), 237–248.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter MeasureTheory Metric Module Set Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal

/-! ### Section 1: Linear Primitives and Shear Invertibility -/

section LinearPrimitives

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private abbrev ProdH (E : Type*) := WithLp 2 (ℝ × E)

private def fstL : ProdH E →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ E).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).toContinuousLinearMap

private def sndL : ProdH E →L[ℝ] E :=
  (ContinuousLinearMap.snd ℝ ℝ E).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).toContinuousLinearMap

private def verticalUnit (E : Type*) [Zero E] : ProdH E :=
  WithLp.toLp 2 ((1 : ℝ), (0 : E))

private lemma fstL_apply (p : ProdH E) : fstL p = p.fst := rfl

private lemma sndL_apply (p : ProdH E) : sndL p = p.snd := rfl

private lemma norm_fstL_le : ‖(fstL (E := E))‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p ↦ by
    simpa [fstL_apply, one_mul] using WithLp.norm_fst_le (x := p)

omit [NormedSpace ℝ E] in
private lemma norm_verticalUnit : ‖verticalUnit E‖ = 1 := by
  simp [verticalUnit, WithLp.norm_toLp_fst]

private def scaleFstL (ε : ℝ) : ProdH E →L[ℝ] ProdH E :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.toContinuousLinearMap.comp
    ((ε • fstL (E := E)).prod (sndL (E := E)))

private lemma scaleFstL_apply (ε : ℝ) (p : ProdH E) :
    scaleFstL ε p = WithLp.toLp 2 (ε * p.fst, p.snd) := rfl

private lemma norm_scaleFstL_le {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ‖scaleFstL (E := E) ε‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p ↦ ?_
  rw [one_mul]
  refine le_of_sq_le_sq ?_ (norm_nonneg p)
  rw [scaleFstL_apply, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
  change ‖ε * p.fst‖ ^ 2 + ‖p.snd‖ ^ 2 ≤ ‖p.fst‖ ^ 2 + ‖p.snd‖ ^ 2
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hε0, mul_pow]
  have hsq : ε ^ 2 ≤ 1 := by nlinarith
  nlinarith [sq_nonneg ‖p.fst‖]

private def shearDerivEquiv (A : ProdH E →L[ℝ] ℝ) (hα : A (verticalUnit E) ≠ 0) :
    ProdH E ≃L[ℝ] ProdH E :=
  let α : ℝ := A (verticalUnit E)
  let fwd : ProdH E →L[ℝ] ProdH E :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.toContinuousLinearMap.comp (A.prod sndL)
  let zeroSnd : ProdH E →L[ℝ] ProdH E :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.toContinuousLinearMap.comp
      ((0 : ProdH E →L[ℝ] ℝ).prod sndL)
  let invFst : ProdH E →L[ℝ] ℝ := α⁻¹ • (fstL - A.comp zeroSnd)
  let bwd : ProdH E →L[ℝ] ProdH E :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.toContinuousLinearMap.comp (invFst.prod sndL)
  have hα' : α ≠ 0 := hα
  have hdecomp : ∀ h : ProdH E, h = h.fst • verticalUnit E + zeroSnd h := fun h ↦ by
    apply (WithLp.ext_iff 2).2; ext1 <;> simp [verticalUnit, zeroSnd, sndL_apply]
  have hA_decomp : ∀ h : ProdH E, A h = α * h.fst + A (zeroSnd h) := fun h ↦ by
    conv_lhs => rw [hdecomp h]
    rw [map_add, map_smul, smul_eq_mul, mul_comm]
  { toLinearMap := fwd.toLinearMap
    invFun := bwd
    left_inv := fun h ↦ by
      have hzero : zeroSnd (fwd h) = zeroSnd h := by
        apply (WithLp.ext_iff 2).2; ext1 <;> simp [zeroSnd, fwd, sndL_apply]
      apply (WithLp.ext_iff 2).2; ext1
      · change α⁻¹ * (A h - A (zeroSnd (fwd h))) = h.fst
        rw [hzero, hA_decomp h, add_sub_cancel_right, inv_mul_cancel_left₀ hα']
      · rfl
    right_inv := fun v ↦ by
      have hzero : zeroSnd (bwd v) = zeroSnd v := by
        apply (WithLp.ext_iff 2).2; ext1 <;> simp [zeroSnd, bwd, sndL_apply]
      apply (WithLp.ext_iff 2).2; ext1
      · change A (bwd v) = v.fst
        rw [hA_decomp (bwd v), hzero]
        change α * (α⁻¹ * (v.fst - A (zeroSnd v))) + A (zeroSnd v) = v.fst
        rw [mul_inv_cancel_left₀ hα', sub_add_cancel]
      · rfl
    continuous_toFun := fwd.continuous
    continuous_invFun := bwd.continuous }

omit [NormedSpace ℝ E] in
private lemma smoothed_ball_geometry {p₀ p : ProdH E} (hp₀ : 0 < p₀.fst)
    (hp : p ∈ closedBall p₀ (p₀.fst / 4)) :
    0 < p.fst ∧ p.fst < 3 * p₀.fst / 2 ∧
      ∀ w : E, w ∉ closedBall p₀.snd (2 * p₀.fst) →
        p.fst < ‖(p - WithLp.toLp 2 ((0 : ℝ), w)).snd‖ := by
  have hdist : ‖p - p₀‖ ≤ p₀.fst / 4 := by simpa [dist_eq_norm] using mem_closedBall.1 hp
  have hfst_diff : |p.fst - p₀.fst| ≤ p₀.fst / 4 := by
    have := WithLp.norm_fst_le (x := p - p₀)
    simpa [Real.norm_eq_abs] using this.trans hdist
  have hsnd_diff : ‖p.snd - p₀.snd‖ ≤ p₀.fst / 4 := by
    have := WithLp.norm_snd_le (x := p - p₀)
    simpa using this.trans hdist
  have hfst_gt : p₀.fst / 2 < p.fst := by linarith [(abs_le.1 hfst_diff).1]
  have hfst_lt : p.fst < 3 * p₀.fst / 2 := by linarith [(abs_le.1 hfst_diff).2]
  refine ⟨by linarith, hfst_lt, fun w hw ↦ ?_⟩
  have hw_gt : 2 * p₀.fst < ‖p₀.snd - w‖ := by
    rw [mem_closedBall, not_le, dist_eq_norm, norm_sub_rev] at hw
    exact hw
  have htri : ‖p₀.snd - w‖ ≤ ‖p.snd - w‖ + ‖p.snd - p₀.snd‖ := by
    calc ‖p₀.snd - w‖ = ‖(p.snd - w) - (p.snd - p₀.snd)‖ := by congr 1; abel
      _ ≤ ‖p.snd - w‖ + ‖p.snd - p₀.snd‖ := norm_sub_le _ _
  have hsub : (p - WithLp.toLp 2 ((0 : ℝ), w)).snd = p.snd - w := by simp
  rw [hsub]
  linarith

/-- Second-derivative norm bound for the first coordinate of a local `C²` inverse `Θinv` of `Θ`. -/
private lemma fderiv2_fst_inverse_norm_le {Θ Θinv : ProdH E → ProdH E} {z : ProdH E}
    {C₁ M₂ : ℝ} (hC₁ : 0 ≤ C₁) (hM₂ : 0 ≤ M₂)
    (hΘ_c2 : ContDiffAt ℝ 2 Θ (Θinv z)) (hΘinv_c2 : ContDiffAt ℝ 2 Θinv z)
    (hB_norm : ‖fderiv ℝ Θinv z‖ ≤ C₁)
    (hD2Θ_norm : ‖fderiv ℝ (fderiv ℝ Θ) (Θinv z)‖ ≤ M₂)
    (hAB_id : (fun q ↦ (fderiv ℝ Θ (Θinv q)).comp (fderiv ℝ Θinv q)) =ᶠ[𝓝 z]
      fun _ ↦ ContinuousLinearMap.id ℝ (ProdH E))
    (hBA_id : (fderiv ℝ Θinv z).comp (fderiv ℝ Θ (Θinv z)) =
      ContinuousLinearMap.id ℝ (ProdH E)) :
    ‖fderiv ℝ (fderiv ℝ (fun q ↦ (Θinv q).fst)) z‖ ≤ C₁ ^ 3 * M₂ := by
  let A : ProdH E → ProdH E →L[ℝ] ProdH E := fun q ↦ fderiv ℝ Θ (Θinv q)
  let B : ProdH E → ProdH E →L[ℝ] ProdH E := fun q ↦ fderiv ℝ Θinv q
  have hA_diff : DifferentiableAt ℝ A z :=
    ((hΘ_c2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).comp z
      (hΘinv_c2.differentiableAt (by norm_num))
  have hB_diff : DifferentiableAt ℝ B z :=
    (hΘinv_c2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hprod := hA_diff.hasFDerivAt.clm_comp hB_diff.hasFDerivAt
  have hprod0 : fderiv ℝ (fun q ↦ (A q).comp (B q)) z = 0 := by
    rw [hAB_id.fderiv_eq]
    exact fderiv_const_apply (ContinuousLinearMap.id ℝ (ProdH E))
  have hderiv_zero : ∀ h : ProdH E,
      (fderiv ℝ A z h).comp (B z) + (A z).comp (fderiv ℝ B z h) = 0 := fun h ↦ by
    have h1 := congrArg (fun L ↦ L h) (hprod.fderiv.symm.trans hprod0)
    change (A z).comp (fderiv ℝ B z h) + (fderiv ℝ A z h).comp (B z) = 0 at h1
    rwa [add_comm] at h1
  have hDA_norm : ‖fderiv ℝ A z‖ ≤ M₂ * C₁ := by
    have h1 : HasFDerivAt (fderiv ℝ Θ) (fderiv ℝ (fderiv ℝ Θ) (Θinv z)) (Θinv z) :=
      ((hΘ_c2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
    have h2 : HasFDerivAt Θinv (B z) z := (hΘinv_c2.differentiableAt (by norm_num)).hasFDerivAt
    have hA_fd : fderiv ℝ A z = (fderiv ℝ (fderiv ℝ Θ) (Θinv z)).comp (B z) := (h1.comp z h2).fderiv
    rw [hA_fd]
    calc ‖(fderiv ℝ (fderiv ℝ Θ) (Θinv z)).comp (B z)‖
        ≤ ‖fderiv ℝ (fderiv ℝ Θ) (Θinv z)‖ * ‖B z‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ M₂ * C₁ := mul_le_mul hD2Θ_norm hB_norm (norm_nonneg _) hM₂
  have hDB_norm : ‖fderiv ℝ B z‖ ≤ C₁ ^ 3 * M₂ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦ ?_
    have hrel : fderiv ℝ B z h = -((B z).comp ((fderiv ℝ A z h).comp (B z))) := by
      have h0 := congrArg (fun L : ProdH E →L[ℝ] ProdH E ↦ (B z).comp L) (hderiv_zero h)
      rw [ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_zero,
        ← ContinuousLinearMap.comp_assoc (B z) (A z), hBA_id, ContinuousLinearMap.id_comp] at h0
      exact eq_neg_of_add_eq_zero_right h0
    rw [hrel, norm_neg]
    calc ‖(B z).comp ((fderiv ℝ A z h).comp (B z))‖
        ≤ ‖B z‖ * ‖(fderiv ℝ A z h).comp (B z)‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖B z‖ * (‖fderiv ℝ A z h‖ * ‖B z‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
      _ ≤ ‖B z‖ * ((‖fderiv ℝ A z‖ * ‖h‖) * ‖B z‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
            (norm_nonneg _)
      _ ≤ C₁ * (((M₂ * C₁) * ‖h‖) * C₁) := by gcongr
      _ = (C₁ ^ 3 * M₂) * ‖h‖ := by ring
  have hev_ψ : fderiv ℝ (fun q ↦ (Θinv q).fst) =ᶠ[𝓝 z] fun q ↦ fstL.comp (B q) := by
    filter_upwards [(hΘinv_c2.eventually (by norm_num : (2 : ℕ∞ω) ≠ (∞ : ℕ∞ω)))] with q hq
    exact ((fstL (E := E)).hasFDerivAt.comp q
      ((hq.differentiableAt (by norm_num)).hasFDerivAt)).fderiv
  have hD2ψ : fderiv ℝ (fderiv ℝ (fun q ↦ (Θinv q).fst)) z =
      ((ContinuousLinearMap.compL ℝ (ProdH E) (ProdH E) ℝ) fstL).comp (fderiv ℝ B z) := by
    rw [hev_ψ.fderiv_eq]
    exact (((ContinuousLinearMap.compL ℝ (ProdH E) (ProdH E) ℝ) fstL).hasFDerivAt.comp z
      hB_diff.hasFDerivAt).fderiv
  rw [hD2ψ]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply]
  calc ‖fstL.comp (fderiv ℝ B z h)‖
      ≤ ‖(fstL (E := E))‖ * ‖fderiv ℝ B z h‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * (‖fderiv ℝ B z‖ * ‖h‖) :=
        mul_le_mul norm_fstL_le (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _) zero_le_one
    _ ≤ (C₁ ^ 3 * M₂) * ‖h‖ := by
        rw [one_mul]
        exact mul_le_mul_of_nonneg_right hDB_norm (norm_nonneg _)

end LinearPrimitives

/-! ### Section 2: Mollified Graph Kernel and Regularized Distance -/

section RegularizedDistance

private def nitscheBump (E : Type*) [NormedAddCommGroup E] :
    ContDiffBump (0 : E) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

private def nitscheEta (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : E → ℝ :=
  (nitscheBump E).normed (volume : Measure E)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private def nitscheKernel (p : ProdH E) : ℝ :=
  (p.fst ^ finrank ℝ E)⁻¹ * nitscheEta E (p.fst⁻¹ • p.snd)

private lemma nitscheKernel_nonneg {p : ProdH E} (hp : 0 < p.fst) : 0 ≤ nitscheKernel p :=
  mul_nonneg (inv_nonneg.2 (pow_nonneg hp.le _)) ((nitscheBump E).nonneg_normed _)

private lemma nitscheKernel_smul {r : ℝ} (hr : 0 < r) (p : ProdH E) :
    nitscheKernel (r • p) = (r ^ finrank ℝ E)⁻¹ * nitscheKernel p := by
  have hr0 : r ≠ 0 := hr.ne'
  simp only [nitscheKernel, WithLp.smul_fst, WithLp.smul_snd, smul_eq_mul, mul_pow, mul_inv,
    smul_smul]
  have h1 : r⁻¹ * (p.fst)⁻¹ * r = (p.fst)⁻¹ := by field_simp [hr0]
  rw [h1]
  ring

private lemma nitscheKernel_contDiffAt {p : ProdH E} (hp : 0 < p.fst) :
    ContDiffAt ℝ ∞ (nitscheKernel (E := E)) p := by
  have hfst : ContDiffAt ℝ ∞ (fstL (E := E)) p := (fstL (E := E)).contDiff.contDiffAt
  have hsnd : ContDiffAt ℝ ∞ (sndL (E := E)) p := (sndL (E := E)).contDiff.contDiffAt
  have hpne : fstL p ≠ 0 := hp.ne'
  have hpow : ContDiffAt ℝ ∞ (fun q : ProdH E ↦ (fstL q ^ finrank ℝ E)⁻¹) p :=
    (hfst.pow _).inv (pow_ne_zero _ hpne)
  have harg : ContDiffAt ℝ ∞ (fun q : ProdH E ↦ (fstL q)⁻¹ • sndL q) p :=
    (hfst.inv hpne).smul hsnd
  have heta : ContDiffAt ℝ ∞ (nitscheEta E) ((fstL p)⁻¹ • sndL p) :=
    (nitscheBump E).contDiff_normed.contDiffAt
  exact hpow.mul (heta.comp p harg)

private lemma fderiv_nitscheKernel_contDiffAt {p : ProdH E} (hp : 0 < p.fst) :
    ContDiffAt ℝ ∞ (fderiv ℝ (nitscheKernel (E := E))) p :=
  (nitscheKernel_contDiffAt hp).fderiv_right (m := (⊤ : ℕ∞)) (by simp)

private lemma fderiv2_nitscheKernel_contDiffAt {p : ProdH E} (hp : 0 < p.fst) :
    ContDiffAt ℝ ∞ (fderiv ℝ (fderiv ℝ (nitscheKernel (E := E)))) p :=
  (fderiv_nitscheKernel_contDiffAt hp).fderiv_right (m := (⊤ : ℕ∞)) (by simp)

private lemma nitscheKernel_eq_zero_of_lt {p : ProdH E} (hp : 0 < p.fst) (hlt : p.fst < ‖p.snd‖) :
    nitscheKernel p = 0 := by
  have hnorm : 1 < ‖p.fst⁻¹ • p.snd‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hp)]
    calc (1 : ℝ) = p.fst⁻¹ * p.fst := (inv_mul_cancel₀ hp.ne').symm
      _ < p.fst⁻¹ * ‖p.snd‖ := mul_lt_mul_of_pos_left hlt (inv_pos.2 hp)
  have hnot : p.fst⁻¹ • p.snd ∉ Function.support (nitscheEta E) := by
    rw [nitscheEta, (nitscheBump E).support_normed_eq (μ := (volume : Measure E)), nitscheBump,
      Metric.mem_ball, dist_zero_right]
    exact not_lt.2 hnorm.le
  simp only [nitscheKernel, Function.notMem_support.1 hnot, mul_zero]

private lemma nitscheKernel_eventuallyEq_zero {p : ProdH E} (hp : 0 < p.fst)
    (hlt : p.fst < ‖p.snd‖) : nitscheKernel (E := E) =ᶠ[𝓝 p] 0 := by
  have hopen : IsOpen {q : ProdH E | 0 < q.fst ∧ q.fst < ‖q.snd‖} :=
    (isOpen_lt continuous_const fstL.continuous).inter
      (isOpen_lt fstL.continuous sndL.continuous.norm)
  filter_upwards [hopen.mem_nhds ⟨hp, hlt⟩] with q hq
  exact nitscheKernel_eq_zero_of_lt hq.1 hq.2

private lemma fderiv_nitscheKernel_eq_zero_of_lt {p : ProdH E} (hp : 0 < p.fst)
    (hlt : p.fst < ‖p.snd‖) : fderiv ℝ (nitscheKernel (E := E)) p = 0 := by
  rw [(nitscheKernel_eventuallyEq_zero hp hlt).fderiv_eq]
  exact fderiv_const_apply (0 : ℝ)

private lemma fderiv2_nitscheKernel_eq_zero_of_lt {p : ProdH E} (hp : 0 < p.fst)
    (hlt : p.fst < ‖p.snd‖) :
    fderiv ℝ (fderiv ℝ (nitscheKernel (E := E))) p = 0 := by
  have hopen : IsOpen {q : ProdH E | 0 < q.fst ∧ q.fst < ‖q.snd‖} :=
    (isOpen_lt continuous_const fstL.continuous).inter
      (isOpen_lt fstL.continuous sndL.continuous.norm)
  have hev : fderiv ℝ (nitscheKernel (E := E)) =ᶠ[𝓝 p] 0 := by
    filter_upwards [hopen.mem_nhds ⟨hp, hlt⟩] with q hq
    exact fderiv_nitscheKernel_eq_zero_of_lt hq.1 hq.2
  rw [hev.fderiv_eq]
  exact fderiv_const_apply (0 : ProdH E →L[ℝ] ℝ)

private lemma fderiv_nitscheKernel_smul {r : ℝ} (hr : 0 < r) {p : ProdH E} (hp : 0 < p.fst) :
    fderiv ℝ (nitscheKernel (E := E)) (r • p) =
      (r ^ (finrank ℝ E + 1))⁻¹ • fderiv ℝ (nitscheKernel (E := E)) p := by
  have hdiff_rp : DifferentiableAt ℝ (nitscheKernel (E := E)) (r • p) :=
    (nitscheKernel_contDiffAt (by simpa [WithLp.smul_fst] using mul_pos hr hp)).differentiableAt
      (by simp)
  have hdiff_p : DifferentiableAt ℝ (nitscheKernel (E := E)) p :=
    (nitscheKernel_contDiffAt hp).differentiableAt (by simp)
  have hL : HasFDerivAt (fun q : ProdH E ↦ nitscheKernel (r • q))
      ((fderiv ℝ (nitscheKernel (E := E)) (r • p)).comp
        (r • ContinuousLinearMap.id ℝ (ProdH E))) p :=
    hdiff_rp.hasFDerivAt.comp p ((r • ContinuousLinearMap.id ℝ (ProdH E)).hasFDerivAt)
  have hR : HasFDerivAt (fun q : ProdH E ↦ (r ^ finrank ℝ E)⁻¹ * nitscheKernel q)
      ((r ^ finrank ℝ E)⁻¹ • fderiv ℝ (nitscheKernel (E := E)) p) p :=
    hdiff_p.hasFDerivAt.const_smul (r ^ finrank ℝ E)⁻¹
  have heq : (fun q : ProdH E ↦ nitscheKernel (r • q)) =
      (fun q : ProdH E ↦ (r ^ finrank ℝ E)⁻¹ * nitscheKernel q) :=
    funext (nitscheKernel_smul hr)
  rw [heq] at hL
  have huniq := hL.unique hR
  have hcomp : (fderiv ℝ (nitscheKernel (E := E)) (r • p)).comp
      (r • ContinuousLinearMap.id ℝ (ProdH E)) =
      r • fderiv ℝ (nitscheKernel (E := E)) (r • p) := by
    ext v; simp
  rw [hcomp] at huniq
  calc fderiv ℝ (nitscheKernel (E := E)) (r • p)
      = r⁻¹ • (r • fderiv ℝ (nitscheKernel (E := E)) (r • p)) := by
          rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
    _ = r⁻¹ • ((r ^ finrank ℝ E)⁻¹ • fderiv ℝ (nitscheKernel (E := E)) p) := by rw [huniq]
    _ = (r ^ (finrank ℝ E + 1))⁻¹ • fderiv ℝ (nitscheKernel (E := E)) p := by
          rw [smul_smul, pow_succ, mul_inv, mul_comm]

private lemma fderiv2_nitscheKernel_smul {r : ℝ} (hr : 0 < r) {p : ProdH E} (hp : 0 < p.fst) :
    fderiv ℝ (fderiv ℝ (nitscheKernel (E := E))) (r • p) =
      (r ^ (finrank ℝ E + 2))⁻¹ • fderiv ℝ (fderiv ℝ (nitscheKernel (E := E))) p := by
  have hdiff_rp : DifferentiableAt ℝ (fderiv ℝ (nitscheKernel (E := E))) (r • p) :=
    (fderiv_nitscheKernel_contDiffAt
      (by simpa [WithLp.smul_fst] using mul_pos hr hp)).differentiableAt (by simp)
  have hdiff_p : DifferentiableAt ℝ (fderiv ℝ (nitscheKernel (E := E))) p :=
    (fderiv_nitscheKernel_contDiffAt hp).differentiableAt (by simp)
  have hL : HasFDerivAt (fun q : ProdH E ↦ fderiv ℝ (nitscheKernel (E := E)) (r • q))
      ((fderiv ℝ (fderiv ℝ (nitscheKernel (E := E))) (r • p)).comp
        (r • ContinuousLinearMap.id ℝ (ProdH E))) p :=
    hdiff_rp.hasFDerivAt.comp p ((r • ContinuousLinearMap.id ℝ (ProdH E)).hasFDerivAt)
  have hR : HasFDerivAt
      (fun q : ProdH E ↦ (r ^ (finrank ℝ E + 1))⁻¹ • fderiv ℝ (nitscheKernel (E := E)) q)
      ((r ^ (finrank ℝ E + 1))⁻¹ • fderiv ℝ (fderiv ℝ (nitscheKernel (E := E))) p) p :=
    hdiff_p.hasFDerivAt.const_smul (r ^ (finrank ℝ E + 1))⁻¹
  have hev : (fun q : ProdH E ↦ fderiv ℝ (nitscheKernel (E := E)) (r • q)) =ᶠ[𝓝 p]
      (fun q : ProdH E ↦ (r ^ (finrank ℝ E + 1))⁻¹ • fderiv ℝ (nitscheKernel (E := E)) q) := by
    filter_upwards [(isOpen_lt continuous_const fstL.continuous).mem_nhds hp] with q hq
    exact fderiv_nitscheKernel_smul hr hq
  have huniq := (hL.congr_of_eventuallyEq hev.symm).unique hR
  have hcomp : (fderiv ℝ (fderiv ℝ (nitscheKernel (E := E))) (r • p)).comp
      (r • ContinuousLinearMap.id ℝ (ProdH E)) =
      r • fderiv ℝ (fderiv ℝ (nitscheKernel (E := E))) (r • p) := by
    ext v; simp
  rw [hcomp] at huniq
  have hsc : r⁻¹ * (r ^ (finrank ℝ E + 1))⁻¹ = (r ^ (finrank ℝ E + 2))⁻¹ := by
    field_simp [hr.ne']
    ring
  calc fderiv ℝ (fderiv ℝ (nitscheKernel (E := E))) (r • p)
      = r⁻¹ • (r • fderiv ℝ (fderiv ℝ (nitscheKernel (E := E))) (r • p)) := by
          rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
    _ = r⁻¹ • ((r ^ (finrank ℝ E + 1))⁻¹ • fderiv ℝ (fderiv ℝ (nitscheKernel (E := E))) p) := by
          rw [huniq]
    _ = (r ^ (finrank ℝ E + 2))⁻¹ • fderiv ℝ (fderiv ℝ (nitscheKernel (E := E))) p := by
          rw [smul_smul, hsc]

private lemma integral_nitscheKernel_sub {p : ProdH E} (hp : 0 < p.fst) :
    ∫ w : E, nitscheKernel (p - WithLp.toLp 2 ((0 : ℝ), w)) = 1 := by
  have h1 : ∀ w : E, nitscheKernel (p - WithLp.toLp 2 ((0 : ℝ), w)) =
      (p.fst ^ finrank ℝ E)⁻¹ * nitscheEta E (p.fst⁻¹ • (p.snd - w)) := fun w ↦ by
    simp [nitscheKernel]
  simp_rw [h1, integral_const_mul]
  rw [integral_sub_left_eq_self (fun u : E ↦ nitscheEta E (p.fst⁻¹ • u)) volume p.snd]
  rw [Measure.integral_comp_inv_smul_of_nonneg volume (nitscheEta E) hp.le]
  rw [smul_eq_mul, nitscheEta, (nitscheBump E).integral_normed, mul_one,
    inv_mul_cancel₀ (pow_ne_zero _ hp.ne')]

private lemma integral_norm_fderiv_nitscheKernel_sub {p : ProdH E} (hp : 0 < p.fst) :
    ∫ w : E, ‖fderiv ℝ (nitscheKernel (E := E)) (p - WithLp.toLp 2 ((0 : ℝ), w))‖ =
      p.fst⁻¹ * ∫ z : E, ‖fderiv ℝ (nitscheKernel (E := E)) (WithLp.toLp 2 ((1 : ℝ), z))‖ := by
  have h1 : ∀ w : E, p - WithLp.toLp 2 ((0 : ℝ), w) =
      p.fst • WithLp.toLp 2 ((1 : ℝ), p.fst⁻¹ • (p.snd - w)) := fun w ↦ by
    apply (WithLp.ext_iff 2).2; ext1
    · simp
    · simp [smul_smul, mul_inv_cancel₀ hp.ne']
  have h2 : ∀ w : E,
      ‖fderiv ℝ (nitscheKernel (E := E)) (p - WithLp.toLp 2 ((0 : ℝ), w))‖ =
        (p.fst ^ (finrank ℝ E + 1))⁻¹ *
          ‖fderiv ℝ (nitscheKernel (E := E)) (WithLp.toLp 2 ((1 : ℝ), p.fst⁻¹ • (p.snd - w)))‖ := by
    intro w
    rw [h1 w, fderiv_nitscheKernel_smul hp (by simp), norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.2 (pow_nonneg hp.le _))]
  simp_rw [h2, integral_const_mul]
  rw [integral_sub_left_eq_self
    (fun u : E ↦ ‖fderiv ℝ (nitscheKernel (E := E)) (WithLp.toLp 2 ((1 : ℝ), p.fst⁻¹ • u))‖)
    volume p.snd]
  rw [Measure.integral_comp_inv_smul_of_nonneg volume
    (fun z : E ↦ ‖fderiv ℝ (nitscheKernel (E := E)) (WithLp.toLp 2 ((1 : ℝ), z))‖) hp.le]
  rw [smul_eq_mul]
  field_simp [hp.ne']
  ring

private lemma integral_norm_fderiv2_nitscheKernel_sub {p : ProdH E} (hp : 0 < p.fst) :
    ∫ w : E, ‖fderiv ℝ (fderiv ℝ (nitscheKernel (E := E))) (p - WithLp.toLp 2 ((0 : ℝ), w))‖ =
      (p.fst ^ 2)⁻¹ * ∫ z : E,
        ‖fderiv ℝ (fderiv ℝ (nitscheKernel (E := E))) (WithLp.toLp 2 ((1 : ℝ), z))‖ := by
  have h1 : ∀ w : E, p - WithLp.toLp 2 ((0 : ℝ), w) =
      p.fst • WithLp.toLp 2 ((1 : ℝ), p.fst⁻¹ • (p.snd - w)) := fun w ↦ by
    apply (WithLp.ext_iff 2).2; ext1
    · simp
    · simp [smul_smul, mul_inv_cancel₀ hp.ne']
  have h2 : ∀ w : E,
      ‖fderiv ℝ (fderiv ℝ (nitscheKernel (E := E))) (p - WithLp.toLp 2 ((0 : ℝ), w))‖ =
        (p.fst ^ (finrank ℝ E + 2))⁻¹ *
          ‖fderiv ℝ (fderiv ℝ (nitscheKernel (E := E)))
            (WithLp.toLp 2 ((1 : ℝ), p.fst⁻¹ • (p.snd - w)))‖ := by
    intro w
    rw [h1 w, fderiv2_nitscheKernel_smul hp (by simp), norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.2 (pow_nonneg hp.le _))]
  simp_rw [h2, integral_const_mul]
  rw [integral_sub_left_eq_self
    (fun u : E ↦ ‖fderiv ℝ (fderiv ℝ (nitscheKernel (E := E)))
      (WithLp.toLp 2 ((1 : ℝ), p.fst⁻¹ • u))‖) volume p.snd]
  rw [Measure.integral_comp_inv_smul_of_nonneg volume
    (fun z : E ↦ ‖fderiv ℝ (fderiv ℝ (nitscheKernel (E := E)))
      (WithLp.toLp 2 ((1 : ℝ), z))‖) hp.le]
  rw [smul_eq_mul]
  field_simp [hp.ne']
  ring

/-- Generic integrability of a translated cone-supported kernel `w ↦ K (p - (0, w))`. -/
private lemma integrable_kernel_sub_of_cont {F : Type*} [NormedAddCommGroup F]
    {K : ProdH E → F}
    (hK_cont : ∀ q : ProdH E, 0 < q.fst → ContinuousAt K q)
    (hK_zero : ∀ q : ProdH E, 0 < q.fst → q.fst < ‖q.snd‖ → K q = 0)
    {p : ProdH E} (hp : 0 < p.fst) :
    Integrable (fun w : E ↦ K (p - WithLp.toLp 2 ((0 : ℝ), w))) volume := by
  let subW : E → ProdH E := fun w ↦ p - WithLp.toLp 2 ((0 : ℝ), w)
  have hsubW_cont : Continuous subW :=
    continuous_const.sub ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.continuous.comp
      (continuous_const.prodMk continuous_id))
  have hcont : Continuous (fun w : E ↦ K (subW w)) :=
    continuous_iff_continuousAt.2 fun w ↦
      (hK_cont (subW w) (by simpa [subW] using hp)).comp (f := subW) hsubW_cont.continuousAt
  have hsupp : HasCompactSupport (fun w : E ↦ K (subW w)) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall p.snd p.fst)
      fun w hw ↦ ?_
    rw [mem_closedBall, dist_eq_norm, norm_sub_rev]
    by_contra hlt
    push Not at hlt
    exact hw (hK_zero (subW w) (by simpa [subW] using hp) (by simpa [subW] using hlt))
  exact hcont.integrable_of_hasCompactSupport hsupp

/-- Generic differentiation and continuity under the integral for a cone-supported kernel. -/
private lemma hasFDerivAt_and_continuousAt_smoothed_kernel
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : ProdH E → F} {DK : ProdH E → ProdH E →L[ℝ] F}
    (hK_cont : ∀ q : ProdH E, 0 < q.fst → ContinuousAt K q)
    (hDK_cont : ∀ q : ProdH E, 0 < q.fst → ContinuousAt DK q)
    (hK_zero : ∀ q : ProdH E, 0 < q.fst → q.fst < ‖q.snd‖ → K q = 0)
    (hDK_zero : ∀ q : ProdH E, 0 < q.fst → q.fst < ‖q.snd‖ → DK q = 0)
    (hK_deriv : ∀ q : ProdH E, 0 < q.fst → HasFDerivAt K (DK q) q)
    {φ : E → ℝ} (hφ : Continuous φ) {p₀ : ProdH E} (hp₀ : 0 < p₀.fst) :
    HasFDerivAt (fun p : ProdH E ↦ ∫ w : E, φ w • K (p - WithLp.toLp 2 ((0 : ℝ), w)))
      (∫ w : E, φ w • DK (p₀ - WithLp.toLp 2 ((0 : ℝ), w))) p₀ ∧
    ContinuousAt (fun p : ProdH E ↦ ∫ w : E, φ w • DK (p - WithLp.toLp 2 ((0 : ℝ), w))) p₀ := by
  let s : Set (ProdH E) := ball p₀ (p₀.fst / 4)
  let K_p : Set (ProdH E) := closedBall p₀ (p₀.fst / 4)
  let K_w : Set E := closedBall p₀.snd (2 * p₀.fst)
  have hs_nhds : s ∈ 𝓝 p₀ := ball_mem_nhds p₀ (by positivity)
  have hs_sub : s ⊆ K_p := ball_subset_closedBall
  have hcomp : IsCompact (K_p ×ˢ K_w) := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  let diffMap : ProdH E × E → ProdH E := fun z ↦ z.1 - WithLp.toLp 2 ((0 : ℝ), z.2)
  have hdiffMap_cont : Continuous diffMap :=
    continuous_fst.sub ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.continuous.comp
      (continuous_const.prodMk continuous_snd))
  have hsub_pos : ∀ x ∈ K_p ×ˢ K_w, 0 < (diffMap x).fst := fun x hx ↦ by
    simpa [diffMap] using (smoothed_ball_geometry hp₀ hx.1).1
  have hcont_K : ContinuousOn (fun x : ProdH E × E ↦ φ x.2 • K (diffMap x)) (K_p ×ˢ K_w) :=
    (hφ.comp continuous_snd).continuousOn.smul fun x hx ↦
      ((hK_cont (diffMap x) (hsub_pos x hx)).comp (f := diffMap)
        hdiffMap_cont.continuousAt).continuousWithinAt
  have hcont_DK : ContinuousOn (fun x : ProdH E × E ↦ φ x.2 • DK (diffMap x)) (K_p ×ˢ K_w) :=
    (hφ.comp continuous_snd).continuousOn.smul fun x hx ↦
      ((hDK_cont (diffMap x) (hsub_pos x hx)).comp (f := diffMap)
        hdiffMap_cont.continuousAt).continuousWithinAt
  obtain ⟨M₀, hM₀⟩ := hcomp.exists_bound_of_continuousOn hcont_K
  obtain ⟨M₁, hM₁⟩ := hcomp.exists_bound_of_continuousOn hcont_DK
  have hbd_int : ∀ M : ℝ, Integrable (K_w.indicator (fun _ : E ↦ max M 0)) volume := fun M ↦
    (integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator
      measurableSet_closedBall
  have hK_bound : ∀ p ∈ K_p, ∀ w : E,
      ‖φ w • K (p - WithLp.toLp 2 ((0 : ℝ), w))‖ ≤ K_w.indicator (fun _ : E ↦ max M₀ 0) w := by
    intro p hp w
    by_cases hw : w ∈ K_w
    · simp only [Set.indicator_of_mem hw]
      exact (hM₀ (p, w) ⟨hp, hw⟩).trans (le_max_left _ _)
    · simp only [Set.indicator_of_notMem hw]
      have hg := smoothed_ball_geometry hp₀ hp
      have hz := hK_zero (p - WithLp.toLp 2 ((0 : ℝ), w)) (by simpa using hg.1)
        (by simpa using hg.2.2 w hw)
      simp [hz]
  have hDK_bound : ∀ p ∈ K_p, ∀ w : E,
      ‖φ w • DK (p - WithLp.toLp 2 ((0 : ℝ), w))‖ ≤ K_w.indicator (fun _ : E ↦ max M₁ 0) w := by
    intro p hp w
    by_cases hw : w ∈ K_w
    · simp only [Set.indicator_of_mem hw]
      exact (hM₁ (p, w) ⟨hp, hw⟩).trans (le_max_left _ _)
    · simp only [Set.indicator_of_notMem hw]
      have hg := smoothed_ball_geometry hp₀ hp
      have hz := hDK_zero (p - WithLp.toLp 2 ((0 : ℝ), w)) (by simpa using hg.1)
        (by simpa using hg.2.2 w hw)
      simp [hz]
  have hK_cont_w : ∀ p ∈ K_p,
      Continuous (fun w : E ↦ φ w • K (p - WithLp.toLp 2 ((0 : ℝ), w))) := fun p hp ↦ by
    have hg := smoothed_ball_geometry hp₀ hp
    let subW : E → ProdH E := fun w ↦ p - WithLp.toLp 2 ((0 : ℝ), w)
    have hsubW_cont : Continuous subW :=
      continuous_const.sub ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.continuous.comp
        (continuous_const.prodMk continuous_id))
    exact hφ.smul (continuous_iff_continuousAt.2 fun w ↦
      (hK_cont (subW w) (by simpa [subW] using hg.1)).comp (f := subW) hsubW_cont.continuousAt)
  have hDK_cont_w : ∀ p ∈ K_p,
      Continuous (fun w : E ↦ φ w • DK (p - WithLp.toLp 2 ((0 : ℝ), w))) := fun p hp ↦ by
    have hg := smoothed_ball_geometry hp₀ hp
    let subW : E → ProdH E := fun w ↦ p - WithLp.toLp 2 ((0 : ℝ), w)
    have hsubW_cont : Continuous subW :=
      continuous_const.sub ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.continuous.comp
        (continuous_const.prodMk continuous_id))
    exact hφ.smul (continuous_iff_continuousAt.2 fun w ↦
      (hDK_cont (subW w) (by simpa [subW] using hg.1)).comp (f := subW) hsubW_cont.continuousAt)
  have hp₀_mem : p₀ ∈ K_p := mem_closedBall_self (by positivity)
  constructor
  · refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun p w ↦ φ w • K (p - WithLp.toLp 2 ((0 : ℝ), w)))
      (F' := fun p w ↦ φ w • DK (p - WithLp.toLp 2 ((0 : ℝ), w)))
      hs_nhds ?_ ?_ ?_ ?_ (hbd_int M₁) ?_
    · filter_upwards [hs_nhds] with p hp
      exact (hK_cont_w p (hs_sub hp)).aestronglyMeasurable
    · exact (hbd_int M₀).mono' (hK_cont_w p₀ hp₀_mem).aestronglyMeasurable
        (Eventually.of_forall (hK_bound p₀ hp₀_mem))
    · exact (hDK_cont_w p₀ hp₀_mem).aestronglyMeasurable
    · exact Eventually.of_forall fun w p hp ↦ hDK_bound p (hs_sub hp) w
    · refine Eventually.of_forall fun w p hp ↦ ?_
      have hg := smoothed_ball_geometry hp₀ (hs_sub hp)
      have hsub : HasFDerivAt (fun q : ProdH E ↦ q - WithLp.toLp 2 ((0 : ℝ), w))
          (ContinuousLinearMap.id ℝ (ProdH E)) p := (hasFDerivAt_id p).sub_const _
      have hcomp := (hK_deriv (p - WithLp.toLp 2 ((0 : ℝ), w)) (by simpa using hg.1)).comp p hsub
      have hcomp' : HasFDerivAt (fun q : ProdH E ↦ K (q - WithLp.toLp 2 ((0 : ℝ), w)))
          (DK (p - WithLp.toLp 2 ((0 : ℝ), w))) p := by
        simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using hcomp
      exact hcomp'.const_smul (φ w)
  · refine continuousAt_of_dominated
      (F := fun p w ↦ φ w • DK (p - WithLp.toLp 2 ((0 : ℝ), w))) ?_ ?_ (hbd_int M₁) ?_
    · filter_upwards [hs_nhds] with p hp
      exact (hDK_cont_w p (hs_sub hp)).aestronglyMeasurable
    · filter_upwards [hs_nhds] with p hp
      exact Eventually.of_forall (hDK_bound p (hs_sub hp))
    · refine Eventually.of_forall fun w ↦ ?_
      let subP : ProdH E → ProdH E := fun q ↦ q - WithLp.toLp 2 ((0 : ℝ), w)
      have hsubP_cont : Continuous subP := continuous_id.sub continuous_const
      exact (continuousAt_const (y := φ w)).smul
        ((hDK_cont (subP p₀) (by simpa [subP] using hp₀)).comp (f := subP) hsubP_cont.continuousAt)

/-- Generic Lipschitz-difference bound for a zero-mean cone-supported kernel integral. -/
private lemma norm_smoothed_le_of_zero_mean {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : ProdH E → F}
    (hK_cont : ∀ q : ProdH E, 0 < q.fst → ContinuousAt K q)
    (hK_zero : ∀ q : ProdH E, 0 < q.fst → q.fst < ‖q.snd‖ → K q = 0)
    {φ : E → ℝ} {L : ℝ≥0} (hφ : LipschitzWith L φ)
    {p : ProdH E} (hp : 0 < p.fst)
    (hmean : ∫ w : E, K (p - WithLp.toLp 2 ((0 : ℝ), w)) = 0) :
    ‖∫ w : E, φ w • K (p - WithLp.toLp 2 ((0 : ℝ), w))‖ ≤
      (L : ℝ) * p.fst * ∫ w : E, ‖K (p - WithLp.toLp 2 ((0 : ℝ), w))‖ := by
  have hraw : Integrable (fun w : E ↦ K (p - WithLp.toLp 2 ((0 : ℝ), w))) volume :=
    integrable_kernel_sub_of_cont hK_cont hK_zero hp
  have hlip_pt : ∀ w : E, ‖p.snd - w‖ ≤ p.fst → |φ w - φ p.snd| ≤ (L : ℝ) * p.fst := fun w hw ↦ by
    have h1 := hφ.dist_le_mul w p.snd
    rw [Real.dist_eq, dist_eq_norm, norm_sub_rev] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hw L.coe_nonneg)
  have hpt : ∀ w : E,
      ‖(φ w - φ p.snd) • K (p - WithLp.toLp 2 ((0 : ℝ), w))‖ ≤
        ((L : ℝ) * p.fst) * ‖K (p - WithLp.toLp 2 ((0 : ℝ), w))‖ := fun w ↦ by
    rw [norm_smul, Real.norm_eq_abs]
    by_cases hw : ‖p.snd - w‖ ≤ p.fst
    · exact mul_le_mul_of_nonneg_right (hlip_pt w hw) (norm_nonneg _)
    · rw [not_le] at hw
      rw [hK_zero (p - WithLp.toLp 2 ((0 : ℝ), w)) (by simpa using hp) (by simpa using hw)]
      simp
  have hsub_int : Integrable
      (fun w : E ↦ (φ w - φ p.snd) • K (p - WithLp.toLp 2 ((0 : ℝ), w))) volume :=
    (hraw.norm.const_mul ((L : ℝ) * p.fst)).mono'
      ((hφ.continuous.sub continuous_const).aestronglyMeasurable.smul hraw.aestronglyMeasurable)
      (Eventually.of_forall hpt)
  have hconst_int : Integrable
      (fun w : E ↦ φ p.snd • K (p - WithLp.toLp 2 ((0 : ℝ), w))) volume :=
    hraw.smul (φ p.snd)
  have hphi_int : Integrable
      (fun w : E ↦ φ w • K (p - WithLp.toLp 2 ((0 : ℝ), w))) volume := by
    have heq : (fun w : E ↦ φ w • K (p - WithLp.toLp 2 ((0 : ℝ), w))) =
        fun w : E ↦ (φ w - φ p.snd) • K (p - WithLp.toLp 2 ((0 : ℝ), w)) +
          φ p.snd • K (p - WithLp.toLp 2 ((0 : ℝ), w)) := by
      ext w; rw [← add_smul, sub_add_cancel]
    rw [heq]
    exact hsub_int.add hconst_int
  have hrew : ∫ w : E, φ w • K (p - WithLp.toLp 2 ((0 : ℝ), w)) =
      ∫ w : E, (φ w - φ p.snd) • K (p - WithLp.toLp 2 ((0 : ℝ), w)) := by
    calc ∫ w : E, φ w • K (p - WithLp.toLp 2 ((0 : ℝ), w))
        = (∫ w : E, φ w • K (p - WithLp.toLp 2 ((0 : ℝ), w))) -
            φ p.snd • ∫ w : E, K (p - WithLp.toLp 2 ((0 : ℝ), w)) := by
            rw [hmean, smul_zero, sub_zero]
      _ = (∫ w : E, φ w • K (p - WithLp.toLp 2 ((0 : ℝ), w))) -
            ∫ w : E, φ p.snd • K (p - WithLp.toLp 2 ((0 : ℝ), w)) := by rw [integral_smul]
      _ = ∫ w : E, (φ w - φ p.snd) • K (p - WithLp.toLp 2 ((0 : ℝ), w)) := by
            rw [← integral_sub hphi_int hconst_int]
            congr 1; ext w; rw [← sub_smul]
  rw [hrew]
  calc ‖∫ w : E, (φ w - φ p.snd) • K (p - WithLp.toLp 2 ((0 : ℝ), w))‖
      ≤ ∫ w : E, ‖(φ w - φ p.snd) • K (p - WithLp.toLp 2 ((0 : ℝ), w))‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ w : E, ((L : ℝ) * p.fst) * ‖K (p - WithLp.toLp 2 ((0 : ℝ), w))‖ :=
        integral_mono hsub_int.norm (hraw.norm.const_mul _) hpt
    _ = (L : ℝ) * p.fst * ∫ w : E, ‖K (p - WithLp.toLp 2 ((0 : ℝ), w))‖ := integral_const_mul _ _

private lemma smoothed_fderiv_and_contDiffAt {φ : E → ℝ} (hφ : Continuous φ)
    {p₀ : ProdH E} (hp₀ : 0 < p₀.fst) :
    let Hfn : ProdH E → ℝ := fun p ↦ ∫ w : E, φ w * nitscheKernel (p - WithLp.toLp 2 ((0 : ℝ), w))
    HasFDerivAt Hfn (∫ w : E, φ w • fderiv ℝ (nitscheKernel (E := E))
        (p₀ - WithLp.toLp 2 ((0 : ℝ), w))) p₀ ∧
      HasFDerivAt (fun p ↦ ∫ w : E, φ w • fderiv ℝ (nitscheKernel (E := E))
        (p - WithLp.toLp 2 ((0 : ℝ), w)))
        (∫ w : E, φ w • fderiv ℝ (fderiv ℝ (nitscheKernel (E := E)))
          (p₀ - WithLp.toLp 2 ((0 : ℝ), w))) p₀ ∧
      ContinuousAt (fun p ↦ ∫ w : E, φ w • fderiv ℝ (fderiv ℝ (nitscheKernel (E := E)))
        (p - WithLp.toLp 2 ((0 : ℝ), w))) p₀ := by
  have h1 := hasFDerivAt_and_continuousAt_smoothed_kernel
    (K := nitscheKernel (E := E)) (DK := fderiv ℝ (nitscheKernel (E := E)))
    (fun _ hq ↦ (nitscheKernel_contDiffAt hq).continuousAt)
    (fun _ hq ↦ (fderiv_nitscheKernel_contDiffAt hq).continuousAt)
    (fun _ hq hlt ↦ nitscheKernel_eq_zero_of_lt hq hlt)
    (fun _ hq hlt ↦ fderiv_nitscheKernel_eq_zero_of_lt hq hlt)
    (fun _ hq ↦ ((nitscheKernel_contDiffAt hq).differentiableAt (by simp)).hasFDerivAt)
    hφ hp₀
  have h2 := hasFDerivAt_and_continuousAt_smoothed_kernel
    (K := fderiv ℝ (nitscheKernel (E := E)))
    (DK := fderiv ℝ (fderiv ℝ (nitscheKernel (E := E))))
    (fun _ hq ↦ (fderiv_nitscheKernel_contDiffAt hq).continuousAt)
    (fun _ hq ↦ (fderiv2_nitscheKernel_contDiffAt hq).continuousAt)
    (fun _ hq hlt ↦ fderiv_nitscheKernel_eq_zero_of_lt hq hlt)
    (fun _ hq hlt ↦ fderiv2_nitscheKernel_eq_zero_of_lt hq hlt)
    (fun _ hq ↦ ((fderiv_nitscheKernel_contDiffAt hq).differentiableAt (by simp)).hasFDerivAt)
    hφ hp₀
  exact ⟨by simpa only [smul_eq_mul] using h1.1, h2.1, h2.2⟩

private lemma smoothed_contDiffAt_two {φ : E → ℝ} (hφ : Continuous φ)
    {p₀ : ProdH E} (hp₀ : 0 < p₀.fst) :
    ContDiffAt ℝ 2
      (fun p : ProdH E ↦ ∫ w : E, φ w * nitscheKernel (p - WithLp.toLp 2 ((0 : ℝ), w))) p₀ := by
  let D1 : ProdH E → ProdH E →L[ℝ] ℝ :=
    fun p ↦ ∫ w : E, φ w • fderiv ℝ (nitscheKernel (E := E)) (p - WithLp.toLp 2 ((0 : ℝ), w))
  let D2 : ProdH E → ProdH E →L[ℝ] ProdH E →L[ℝ] ℝ :=
    fun p ↦ ∫ w : E, φ w • fderiv ℝ (fderiv ℝ (nitscheKernel (E := E)))
      (p - WithLp.toLp 2 ((0 : ℝ), w))
  have hU_open : IsOpen {p : ProdH E | 0 < p.fst} := isOpen_lt continuous_const fstL.continuous
  have hD2_c0 : ContDiffAt ℝ (0 : ℕ) D2 p₀ :=
    contDiffAt_zero.2 ⟨{p | 0 < p.fst}, hU_open.mem_nhds hp₀,
      continuousOn_iff_continuous_domRestrict.2 (continuous_iff_continuousAt.2 fun q ↦
        ((smoothed_fderiv_and_contDiffAt hφ q.property).2.2).comp
          continuous_subtypeVal.continuousAt)⟩
  have hD1_c1 : ContDiffAt ℝ (1 : ℕ) D1 p₀ :=
    contDiffAt_succ_iff_hasFDerivAt.2
      ⟨D2, ⟨{p | 0 < p.fst}, hU_open.mem_nhds hp₀,
        fun q hq ↦ (smoothed_fderiv_and_contDiffAt hφ hq).2.1⟩, hD2_c0⟩
  exact contDiffAt_succ_iff_hasFDerivAt.2
    ⟨D1, ⟨{p | 0 < p.fst}, hU_open.mem_nhds hp₀,
      fun q hq ↦ (smoothed_fderiv_and_contDiffAt hφ hq).1⟩, hD1_c1⟩

private lemma integral_fderiv_nitscheKernel_eq_zero {p : ProdH E} (hp : 0 < p.fst) :
    ∫ w : E, fderiv ℝ (nitscheKernel (E := E)) (p - WithLp.toLp 2 ((0 : ℝ), w)) = 0 := by
  have h1 := (smoothed_fderiv_and_contDiffAt (φ := fun _ : E ↦ (1 : ℝ)) continuous_const hp).1
  have hconst : (fun q : ProdH E ↦
      ∫ w : E, (1 : ℝ) * nitscheKernel (q - WithLp.toLp 2 ((0 : ℝ), w))) =ᶠ[𝓝 p]
      fun _ ↦ (1 : ℝ) := by
    filter_upwards [(isOpen_lt continuous_const fstL.continuous).mem_nhds hp] with q hq
    simpa only [one_mul] using integral_nitscheKernel_sub hq
  have huniq := (h1.congr_of_eventuallyEq hconst.symm).unique (hasFDerivAt_const (1 : ℝ) p)
  simpa only [one_smul] using huniq

private lemma integral_fderiv2_nitscheKernel_eq_zero {p : ProdH E} (hp : 0 < p.fst) :
    ∫ w : E, fderiv ℝ (fderiv ℝ (nitscheKernel (E := E))) (p - WithLp.toLp 2 ((0 : ℝ), w)) = 0 := by
  have h2 := (smoothed_fderiv_and_contDiffAt (φ := fun _ : E ↦ (1 : ℝ)) continuous_const hp).2.1
  have hconst : (fun q : ProdH E ↦
      ∫ w : E, (1 : ℝ) • fderiv ℝ (nitscheKernel (E := E))
        (q - WithLp.toLp 2 ((0 : ℝ), w))) =ᶠ[𝓝 p] fun _ ↦ (0 : ProdH E →L[ℝ] ℝ) := by
    filter_upwards [(isOpen_lt continuous_const fstL.continuous).mem_nhds hp] with q hq
    simpa only [one_smul] using integral_fderiv_nitscheKernel_eq_zero hq
  have huniq := (h2.congr_of_eventuallyEq hconst.symm).unique
    (hasFDerivAt_const (0 : ProdH E →L[ℝ] ℝ) p)
  simpa only [one_smul] using huniq

private lemma smoothed_bounds {φ : E → ℝ} {L : ℝ≥0} (hφ : LipschitzWith L φ)
    {p : ProdH E} (hp : 0 < p.fst) :
    let Hfn : ProdH E → ℝ := fun q ↦ ∫ w : E, φ w * nitscheKernel (q - WithLp.toLp 2 ((0 : ℝ), w))
    let C₁η : ℝ := ∫ z : E, ‖fderiv ℝ (nitscheKernel (E := E)) (WithLp.toLp 2 ((1 : ℝ), z))‖
    let C₂η : ℝ := ∫ z : E,
      ‖fderiv ℝ (fderiv ℝ (nitscheKernel (E := E))) (WithLp.toLp 2 ((1 : ℝ), z))‖
    |Hfn p - φ p.snd| ≤ (L : ℝ) * p.fst ∧
      ‖fderiv ℝ Hfn p‖ ≤ (L : ℝ) * C₁η ∧
      ‖fderiv ℝ (fderiv ℝ Hfn) p‖ ≤ (L : ℝ) * C₂η / p.fst := by
  intro Hfn C₁η C₂η
  have h_val : |Hfn p - φ p.snd| ≤ (L : ℝ) * p.fst := by
    have hraw : Integrable (fun w : E ↦ nitscheKernel (p - WithLp.toLp 2 ((0 : ℝ), w))) volume :=
      integrable_kernel_sub_of_cont (fun _ hq ↦ (nitscheKernel_contDiffAt hq).continuousAt)
        (fun _ hq hlt ↦ nitscheKernel_eq_zero_of_lt hq hlt) hp
    have hpt : ∀ w : E,
        ‖(φ w - φ p.snd) * nitscheKernel (p - WithLp.toLp 2 ((0 : ℝ), w))‖ ≤
          ((L : ℝ) * p.fst) * nitscheKernel (p - WithLp.toLp 2 ((0 : ℝ), w)) := fun w ↦ by
      have hnn := nitscheKernel_nonneg (p := p - WithLp.toLp 2 ((0 : ℝ), w)) (by simpa using hp)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
      by_cases hw : ‖p.snd - w‖ ≤ p.fst
      · have h1 := hφ.dist_le_mul w p.snd
        rw [Real.dist_eq, dist_eq_norm, norm_sub_rev] at h1
        exact mul_le_mul_of_nonneg_right
          (h1.trans (mul_le_mul_of_nonneg_left hw L.coe_nonneg)) hnn
      · rw [not_le] at hw
        rw [nitscheKernel_eq_zero_of_lt (p := p - WithLp.toLp 2 ((0 : ℝ), w))
          (by simpa using hp) (by simpa using hw)]
        simp
    have hsub_int : Integrable (fun w : E ↦
        (φ w - φ p.snd) * nitscheKernel (p - WithLp.toLp 2 ((0 : ℝ), w))) volume :=
      (hraw.const_mul ((L : ℝ) * p.fst)).mono'
        ((hφ.continuous.sub continuous_const).aestronglyMeasurable.mul hraw.aestronglyMeasurable)
        (Eventually.of_forall hpt)
    have hphi_int : Integrable (fun w : E ↦
        φ w * nitscheKernel (p - WithLp.toLp 2 ((0 : ℝ), w))) volume := by
      have heq : (fun w : E ↦ φ w * nitscheKernel (p - WithLp.toLp 2 ((0 : ℝ), w))) =
          fun w : E ↦ (φ w - φ p.snd) * nitscheKernel (p - WithLp.toLp 2 ((0 : ℝ), w)) +
            φ p.snd * nitscheKernel (p - WithLp.toLp 2 ((0 : ℝ), w)) := by ext w; ring
      rw [heq]; exact hsub_int.add (hraw.const_mul _)
    have hdiff : Hfn p - φ p.snd =
        ∫ w : E, (φ w - φ p.snd) * nitscheKernel (p - WithLp.toLp 2 ((0 : ℝ), w)) := by
      calc Hfn p - φ p.snd
          = (∫ w : E, φ w * nitscheKernel (p - WithLp.toLp 2 ((0 : ℝ), w))) -
              φ p.snd * ∫ w : E, nitscheKernel (p - WithLp.toLp 2 ((0 : ℝ), w)) := by
                rw [integral_nitscheKernel_sub hp, mul_one]
        _ = (∫ w : E, φ w * nitscheKernel (p - WithLp.toLp 2 ((0 : ℝ), w))) -
              ∫ w : E, φ p.snd * nitscheKernel (p - WithLp.toLp 2 ((0 : ℝ), w)) := by
                rw [integral_const_mul]
        _ = ∫ w : E, (φ w - φ p.snd) * nitscheKernel (p - WithLp.toLp 2 ((0 : ℝ), w)) := by
                rw [← integral_sub hphi_int (hraw.const_mul _)]
                congr 1; ext w; ring
    rw [hdiff, ← Real.norm_eq_abs]
    calc ‖∫ w : E, (φ w - φ p.snd) * nitscheKernel (p - WithLp.toLp 2 ((0 : ℝ), w))‖
        ≤ ∫ w : E, ‖(φ w - φ p.snd) * nitscheKernel (p - WithLp.toLp 2 ((0 : ℝ), w))‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ w : E, ((L : ℝ) * p.fst) * nitscheKernel (p - WithLp.toLp 2 ((0 : ℝ), w)) :=
          integral_mono hsub_int.norm (hraw.const_mul _) hpt
      _ = (L : ℝ) * p.fst := by rw [integral_const_mul, integral_nitscheKernel_sub hp, mul_one]
  have h_d1 : ‖fderiv ℝ Hfn p‖ ≤ (L : ℝ) * C₁η := by
    rw [(smoothed_fderiv_and_contDiffAt hφ.continuous hp).1.fderiv]
    calc ‖∫ w : E, φ w • fderiv ℝ (nitscheKernel (E := E)) (p - WithLp.toLp 2 ((0 : ℝ), w))‖
        ≤ (L : ℝ) * p.fst * ∫ w : E,
            ‖fderiv ℝ (nitscheKernel (E := E)) (p - WithLp.toLp 2 ((0 : ℝ), w))‖ :=
          norm_smoothed_le_of_zero_mean (K := fderiv ℝ (nitscheKernel (E := E)))
            (fun _ hq ↦ (fderiv_nitscheKernel_contDiffAt hq).continuousAt)
            (fun _ hq hlt ↦ fderiv_nitscheKernel_eq_zero_of_lt hq hlt) hφ hp
            (integral_fderiv_nitscheKernel_eq_zero hp)
      _ = (L : ℝ) * C₁η := by
          rw [integral_norm_fderiv_nitscheKernel_sub hp]
          dsimp only [C₁η]; field_simp [hp.ne']
  have h_d2 : ‖fderiv ℝ (fderiv ℝ Hfn) p‖ ≤ (L : ℝ) * C₂η / p.fst := by
    have hev : fderiv ℝ Hfn =ᶠ[𝓝 p] fun q ↦
        ∫ w : E, φ w • fderiv ℝ (nitscheKernel (E := E)) (q - WithLp.toLp 2 ((0 : ℝ), w)) := by
      filter_upwards [(isOpen_lt continuous_const fstL.continuous).mem_nhds hp] with q hq
      exact (smoothed_fderiv_and_contDiffAt hφ.continuous hq).1.fderiv
    rw [hev.fderiv_eq, (smoothed_fderiv_and_contDiffAt hφ.continuous hp).2.1.fderiv]
    calc ‖∫ w : E, φ w • fderiv ℝ (fderiv ℝ (nitscheKernel (E := E)))
            (p - WithLp.toLp 2 ((0 : ℝ), w))‖
        ≤ (L : ℝ) * p.fst * ∫ w : E,
            ‖fderiv ℝ (fderiv ℝ (nitscheKernel (E := E))) (p - WithLp.toLp 2 ((0 : ℝ), w))‖ :=
          norm_smoothed_le_of_zero_mean (K := fderiv ℝ (fderiv ℝ (nitscheKernel (E := E))))
            (fun _ hq ↦ (fderiv2_nitscheKernel_contDiffAt hq).continuousAt)
            (fun _ hq hlt ↦ fderiv2_nitscheKernel_eq_zero_of_lt hq hlt) hφ hp
            (integral_fderiv2_nitscheKernel_eq_zero hp)
      _ = (L : ℝ) * C₂η / p.fst := by
          rw [integral_norm_fderiv2_nitscheKernel_sub hp]
          dsimp only [C₂η]; field_simp [hp.ne']
  exact ⟨h_val, h_d1, h_d2⟩

/-- **Nitsche Regularized Distance Below a Lipschitz Graph**: for any `L`-Lipschitz function
`φ : E → ℝ` on a finite-dimensional real inner product space `E`, there exist constants `C₁, C₂ ≥ 0`
and a function `ψ : WithLp 2 (ℝ × E) → ℝ` which is `C²` on `{z | z.fst < φ z.snd}` and satisfies:
- `(2 / 3) (φ z.snd - z.fst) ≤ ψ z ≤ 2 (φ z.snd - z.fst)`,
- `-2 ≤ ∂_t ψ(z) ≤ -2 / 3`,
- `‖Dψ(z)‖ ≤ C₁`,
- `‖D²ψ(z)‖ ≤ C₂ / ψ(z)`. -/
theorem exists_nitscheRegularizedDistance {φ : E → ℝ} {L : ℝ≥0} (hφ : LipschitzWith L φ) :
    ∃ (ψ : WithLp 2 (ℝ × E) → ℝ) (C₁ C₂ : ℝ),
      0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      (∀ z : WithLp 2 (ℝ × E), z.fst < φ z.snd →
        (2 / 3 : ℝ) * (φ z.snd - z.fst) ≤ ψ z ∧ ψ z ≤ 2 * (φ z.snd - z.fst)) ∧
      (∀ z : WithLp 2 (ℝ × E), z.fst < φ z.snd → ContDiffAt ℝ 2 ψ z) ∧
      (∀ z : WithLp 2 (ℝ × E), z.fst < φ z.snd →
        (-2 : ℝ) ≤ fderiv ℝ ψ z (WithLp.toLp 2 ((1 : ℝ), (0 : E))) ∧
          fderiv ℝ ψ z (WithLp.toLp 2 ((1 : ℝ), (0 : E))) ≤ -(2 / 3 : ℝ)) ∧
      (∀ z : WithLp 2 (ℝ × E), z.fst < φ z.snd → ‖fderiv ℝ ψ z‖ ≤ C₁) ∧
      (∀ z : WithLp 2 (ℝ × E), z.fst < φ z.snd → ‖fderiv ℝ (fderiv ℝ ψ) z‖ ≤ C₂ / ψ z) := by
  let C₁η : ℝ := ∫ z : E, ‖fderiv ℝ (nitscheKernel (E := E)) (WithLp.toLp 2 ((1 : ℝ), z))‖
  let C₂η : ℝ := ∫ z : E,
    ‖fderiv ℝ (fderiv ℝ (nitscheKernel (E := E))) (WithLp.toLp 2 ((1 : ℝ), z))‖
  have hC₁η_nonneg : 0 ≤ C₁η := integral_nonneg fun _ ↦ norm_nonneg _
  have hC₂η_nonneg : 0 ≤ C₂η := integral_nonneg fun _ ↦ norm_nonneg _
  let ε : ℝ := 1 / (2 * ((L : ℝ) * max C₁η 1 + 1))
  have hdenom_pos : 0 < (L : ℝ) * max C₁η 1 + 1 := by positivity
  have hε_pos : 0 < ε := by positivity
  have hε_le_half : ε ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_nonneg L.coe_nonneg (le_trans zero_le_one (le_max_right C₁η 1))]
  have hLε : (L : ℝ) * ε ≤ 1 / 2 := by
    have h1 : (L : ℝ) ≤ (L : ℝ) * max C₁η 1 + 1 := by nlinarith [le_max_right C₁η 1, L.coe_nonneg]
    calc (L : ℝ) * ε = (L : ℝ) / (2 * ((L : ℝ) * max C₁η 1 + 1)) := by ring
      _ ≤ ((L : ℝ) * max C₁η 1 + 1) / (2 * ((L : ℝ) * max C₁η 1 + 1)) := by gcongr
      _ = 1 / 2 := by field_simp [hdenom_pos.ne']
  have hLC₁ε : (L : ℝ) * C₁η * ε ≤ 1 / 2 := by
    have h1 : (L : ℝ) * C₁η ≤ (L : ℝ) * max C₁η 1 + 1 := by
      nlinarith [le_max_left C₁η 1, L.coe_nonneg]
    calc (L : ℝ) * C₁η * ε = ((L : ℝ) * C₁η) / (2 * ((L : ℝ) * max C₁η 1 + 1)) := by ring
      _ ≤ ((L : ℝ) * max C₁η 1 + 1) / (2 * ((L : ℝ) * max C₁η 1 + 1)) := by gcongr
      _ = 1 / 2 := by field_simp [hdenom_pos.ne']
  let Hfn : ProdH E → ℝ := fun p ↦ ∫ w : E, φ w * nitscheKernel (p - WithLp.toLp 2 ((0 : ℝ), w))
  let F : ProdH E → ℝ := fun p ↦ Hfn (scaleFstL ε p) - fstL p
  let Θ : ProdH E → ProdH E := fun p ↦ WithLp.toLp 2 (F p, p.snd)
  have hS_norm : ‖scaleFstL (E := E) ε‖ ≤ 1 := norm_scaleFstL_le hε_pos.le (by linarith)
  have hS_pos : ∀ {p : ProdH E}, 0 < p.fst → 0 < (scaleFstL ε p).fst := fun hp ↦
    mul_pos hε_pos hp
  have hF_c2 : ∀ {p : ProdH E}, 0 < p.fst → ContDiffAt ℝ 2 F p := fun {p} hp ↦
    ((smoothed_contDiffAt_two hφ.continuous (hS_pos hp)).comp p
      (scaleFstL (E := E) ε).contDiff.contDiffAt).sub (fstL (E := E)).contDiff.contDiffAt
  have hΘ_c2 : ∀ {p : ProdH E}, 0 < p.fst → ContDiffAt ℝ 2 Θ p := fun {p} hp ↦ by
    have heq : Θ = (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm ∘ fun q ↦ (F q, sndL q) := rfl
    rw [heq]
    exact (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.contDiff.contDiffAt.comp p
      ((hF_c2 hp).prodMk (sndL (E := E)).contDiff.contDiffAt)
  have hF_fderiv : ∀ {p : ProdH E}, 0 < p.fst →
      fderiv ℝ F p = (fderiv ℝ Hfn (scaleFstL ε p)).comp (scaleFstL ε) - fstL := fun {p} hp ↦ by
    have hH : HasFDerivAt Hfn (fderiv ℝ Hfn (scaleFstL ε p)) (scaleFstL ε p) :=
      ((smoothed_contDiffAt_two hφ.continuous (hS_pos hp)).differentiableAt
        (by norm_num)).hasFDerivAt
    exact ((hH.comp p (scaleFstL ε).hasFDerivAt).sub fstL.hasFDerivAt).fderiv
  have hF_d1_e0 : ∀ {p : ProdH E}, 0 < p.fst →
      (-3 / 2 : ℝ) ≤ fderiv ℝ F p (verticalUnit E) ∧
        fderiv ℝ F p (verticalUnit E) ≤ -(1 / 2 : ℝ) := fun {p} hp ↦ by
    rw [hF_fderiv hp]
    have hSe0 : scaleFstL ε (verticalUnit E) = ε • verticalUnit E := by
      apply (WithLp.ext_iff 2).2; ext1 <;> simp [scaleFstL_apply, verticalUnit]
    have hfe0 : fstL (verticalUnit E) = 1 := rfl
    simp only [sub_apply, ContinuousLinearMap.comp_apply, hSe0, map_smul, smul_eq_mul, hfe0]
    have hbd : |fderiv ℝ Hfn (scaleFstL ε p) (verticalUnit E)| ≤ (L : ℝ) * C₁η := by
      calc |fderiv ℝ Hfn (scaleFstL ε p) (verticalUnit E)|
          = ‖fderiv ℝ Hfn (scaleFstL ε p) (verticalUnit E)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖fderiv ℝ Hfn (scaleFstL ε p)‖ * ‖verticalUnit E‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ ((L : ℝ) * C₁η) * 1 := by
            rw [norm_verticalUnit]
            exact mul_le_mul_of_nonneg_right (smoothed_bounds hφ (hS_pos hp)).2.1 zero_le_one
        _ = (L : ℝ) * C₁η := mul_one _
    have habs : |ε * fderiv ℝ Hfn (scaleFstL ε p) (verticalUnit E)| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_pos hε_pos]
      calc ε * |fderiv ℝ Hfn (scaleFstL ε p) (verticalUnit E)|
          ≤ ε * ((L : ℝ) * C₁η) := mul_le_mul_of_nonneg_left hbd hε_pos.le
        _ = (L : ℝ) * C₁η * ε := by ring
        _ ≤ 1 / 2 := hLC₁ε
    constructor <;> linarith [(abs_le.1 habs).1, (abs_le.1 habs).2]
  have hF_d1_norm : ∀ {p : ProdH E}, 0 < p.fst →
      ‖fderiv ℝ F p‖ ≤ (L : ℝ) * C₁η + 1 := fun {p} hp ↦ by
    rw [hF_fderiv hp]
    calc ‖(fderiv ℝ Hfn (scaleFstL ε p)).comp (scaleFstL ε) - fstL‖
        ≤ ‖(fderiv ℝ Hfn (scaleFstL ε p)).comp (scaleFstL ε)‖ + ‖(fstL (E := E))‖ :=
          norm_sub_le _ _
      _ ≤ ‖fderiv ℝ Hfn (scaleFstL ε p)‖ * ‖scaleFstL (E := E) ε‖ + 1 := by
          gcongr
          · exact ContinuousLinearMap.opNorm_comp_le _ _
          · exact norm_fstL_le
      _ ≤ ((L : ℝ) * C₁η) * 1 + 1 := by
          gcongr
          exact (smoothed_bounds hφ (hS_pos hp)).2.1
      _ = (L : ℝ) * C₁η + 1 := by ring
  have hF_d2_norm : ∀ {p : ProdH E}, 0 < p.fst →
      ‖fderiv ℝ (fderiv ℝ F) p‖ ≤ ((L : ℝ) * C₂η / ε) / p.fst := fun {p} hp ↦ by
    have hev : fderiv ℝ F =ᶠ[𝓝 p] fun q ↦
        (fderiv ℝ Hfn (scaleFstL ε q)).comp (scaleFstL ε) - fstL := by
      filter_upwards [(isOpen_lt continuous_const fstL.continuous).mem_nhds hp] with q hq
      exact hF_fderiv hq
    have hcompL : (fun q ↦ (fderiv ℝ Hfn (scaleFstL ε q)).comp (scaleFstL ε) - fstL) =
        fun q ↦ ((ContinuousLinearMap.compL ℝ (ProdH E) (ProdH E) ℝ).flip (scaleFstL ε))
          (fderiv ℝ Hfn (scaleFstL ε q)) - fstL := rfl
    have hD2H : HasFDerivAt (fderiv ℝ Hfn)
        (fderiv ℝ (fderiv ℝ Hfn) (scaleFstL ε p)) (scaleFstL ε p) :=
      (((smoothed_contDiffAt_two hφ.continuous (hS_pos hp)).fderiv_right (m := 1)
        (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
    have hcomp_deriv : HasFDerivAt
        (fun q ↦ (fderiv ℝ Hfn (scaleFstL ε q)).comp (scaleFstL ε) - fstL)
        ((((ContinuousLinearMap.compL ℝ (ProdH E) (ProdH E) ℝ).flip (scaleFstL ε)).comp
          (fderiv ℝ (fderiv ℝ Hfn) (scaleFstL ε p))).comp (scaleFstL ε)) p := by
      rw [hcompL]
      have h1 := ((ContinuousLinearMap.compL ℝ (ProdH E) (ProdH E) ℝ).flip
        (scaleFstL ε)).hasFDerivAt.comp p (hD2H.comp p (scaleFstL ε).hasFDerivAt)
      have h2 := h1.sub_const fstL
      rwa [← ContinuousLinearMap.comp_assoc] at h2
    rw [hev.fderiv_eq, hcomp_deriv.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h₁ ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h₂ ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.compL_apply]
    have h1 := ContinuousLinearMap.le_opNorm
      (fderiv ℝ (fderiv ℝ Hfn) (scaleFstL ε p) (scaleFstL ε h₁)) (scaleFstL ε h₂)
    have h2 := ContinuousLinearMap.le_opNorm
      (fderiv ℝ (fderiv ℝ Hfn) (scaleFstL ε p)) (scaleFstL ε h₁)
    have h3 : ‖scaleFstL ε h₁‖ ≤ ‖h₁‖ := by
      calc ‖scaleFstL ε h₁‖ ≤ ‖scaleFstL (E := E) ε‖ * ‖h₁‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ 1 * ‖h₁‖ := mul_le_mul_of_nonneg_right hS_norm (norm_nonneg _)
        _ = ‖h₁‖ := one_mul _
    have h4 : ‖scaleFstL ε h₂‖ ≤ ‖h₂‖ := by
      calc ‖scaleFstL ε h₂‖ ≤ ‖scaleFstL (E := E) ε‖ * ‖h₂‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ 1 * ‖h₂‖ := mul_le_mul_of_nonneg_right hS_norm (norm_nonneg _)
        _ = ‖h₂‖ := one_mul _
    have hbd2 : ‖fderiv ℝ (fderiv ℝ Hfn) (scaleFstL ε p)‖ ≤ (L : ℝ) * C₂η / (ε * p.fst) :=
      (smoothed_bounds hφ (hS_pos hp)).2.2
    calc ‖fderiv ℝ (fderiv ℝ Hfn) (scaleFstL ε p) (scaleFstL ε h₁) (scaleFstL ε h₂)‖
        ≤ ‖fderiv ℝ (fderiv ℝ Hfn) (scaleFstL ε p) (scaleFstL ε h₁)‖ * ‖scaleFstL ε h₂‖ := h1
      _ ≤ (‖fderiv ℝ (fderiv ℝ Hfn) (scaleFstL ε p)‖ * ‖scaleFstL ε h₁‖) * ‖scaleFstL ε h₂‖ :=
          mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
      _ ≤ (((L : ℝ) * C₂η / (ε * p.fst)) * ‖h₁‖) * ‖h₂‖ := by gcongr
      _ = ((L : ℝ) * C₂η / ε) / p.fst * ‖h₁‖ * ‖h₂‖ := by ring
  have hΘ_fderiv : ∀ {p : ProdH E}, 0 < p.fst →
      HasFDerivAt Θ ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.toContinuousLinearMap.comp
        ((fderiv ℝ F p).prod sndL)) p := fun {p} hp ↦ by
    have hF' : HasFDerivAt F (fderiv ℝ F p) p :=
      ((hF_c2 hp).differentiableAt (by norm_num)).hasFDerivAt
    exact (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.toContinuousLinearMap.hasFDerivAt.comp p
      (hF'.prodMk sndL.hasFDerivAt)
  have hF_sand : ∀ {p : ProdH E}, 0 < p.fst →
      φ p.snd - (3 / 2 : ℝ) * p.fst ≤ F p ∧ F p ≤ φ p.snd - (1 / 2 : ℝ) * p.fst := fun {p} hp ↦ by
    have hval : |Hfn (scaleFstL ε p) - φ p.snd| ≤ (L : ℝ) * (ε * p.fst) :=
      (smoothed_bounds hφ (hS_pos hp)).1
    have hle : (L : ℝ) * (ε * p.fst) ≤ (1 / 2 : ℝ) * p.fst := by
      calc (L : ℝ) * (ε * p.fst) = ((L : ℝ) * ε) * p.fst := by ring
        _ ≤ (1 / 2 : ℝ) * p.fst := mul_le_mul_of_nonneg_right hLε hp.le
    have h1 := abs_le.1 (hval.trans hle)
    change φ p.snd - (3 / 2 : ℝ) * p.fst ≤ Hfn (scaleFstL ε p) - p.fst ∧
      Hfn (scaleFstL ε p) - p.fst ≤ φ p.snd - (1 / 2 : ℝ) * p.fst
    constructor <;> linarith [h1.1, h1.2]
  have hslice_strictAnti : ∀ y : E,
      StrictAntiOn (fun s : ℝ ↦ F (WithLp.toLp 2 (s, y))) (Ioi 0) := by
    intro y
    refine strictAntiOn_of_deriv_neg (convex_Ioi 0) ?_ ?_
    · refine continuousOn_iff_continuous_domRestrict.2 (continuous_iff_continuousAt.2 fun s ↦ ?_)
      let lineY : ℝ → ProdH E := fun r ↦ WithLp.toLp 2 (r, y)
      have hmap : Continuous lineY :=
        (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.continuous.comp
          (continuous_id.prodMk continuous_const)
      exact ((hF_c2 (p := lineY s.val) s.property).continuousAt.comp (f := lineY)
        hmap.continuousAt).comp continuous_subtypeVal.continuousAt
    · intro s hs
      rw [interior_Ioi] at hs
      have hd := hasDerivAt_comp_toLp_fst (g := F) (t := s) (y := y)
        ((hF_c2 (p := WithLp.toLp 2 (s, y)) hs).differentiableAt (by norm_num))
      rw [hd.deriv]
      change fderiv ℝ F (WithLp.toLp 2 (s, y)) (verticalUnit E) < 0
      linarith [(hF_d1_e0 (p := WithLp.toLp 2 (s, y)) hs).2]
  have hexists : ∀ z : ProdH E, z.fst < φ z.snd →
      ∃ s : ℝ, (2 / 3 : ℝ) * (φ z.snd - z.fst) ≤ s ∧ s ≤ 2 * (φ z.snd - z.fst) ∧
        F (WithLp.toLp 2 (s, z.snd)) = z.fst := by
    intro z hz
    set δ : ℝ := φ z.snd - z.fst
    have hδ : 0 < δ := sub_pos.2 hz
    let s₁ : ℝ := (2 / 3 : ℝ) * δ
    let s₂ : ℝ := 2 * δ
    have hs₁_pos : 0 < s₁ := by dsimp only [s₁]; positivity
    have hs₂_pos : 0 < s₂ := by dsimp only [s₂]; positivity
    have hs₁_le_s₂ : s₁ ≤ s₂ := by dsimp only [s₁, s₂]; linarith
    have hcont : ContinuousOn (fun s : ℝ ↦ F (WithLp.toLp 2 (s, z.snd))) (Icc s₁ s₂) := by
      refine continuousOn_iff_continuous_domRestrict.2 (continuous_iff_continuousAt.2 fun s ↦ ?_)
      have hs_pos : 0 < s.val := lt_of_lt_of_le hs₁_pos s.property.1
      let lineZ : ℝ → ProdH E := fun r ↦ WithLp.toLp 2 (r, z.snd)
      have hmap : Continuous lineZ :=
        (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.continuous.comp
          (continuous_id.prodMk continuous_const)
      exact ((hF_c2 (p := lineZ s.val) hs_pos).continuousAt.comp (f := lineZ)
        hmap.continuousAt).comp continuous_subtypeVal.continuousAt
    have hgs₁ : z.fst ≤ F (WithLp.toLp 2 (s₁, z.snd)) := by
      have h1 : φ z.snd - (3 / 2 : ℝ) * s₁ ≤ F (WithLp.toLp 2 (s₁, z.snd)) :=
        (hF_sand (p := WithLp.toLp 2 (s₁, z.snd)) hs₁_pos).1
      dsimp only [s₁, δ] at h1; linarith
    have hgs₂ : F (WithLp.toLp 2 (s₂, z.snd)) ≤ z.fst := by
      have h2 : F (WithLp.toLp 2 (s₂, z.snd)) ≤ φ z.snd - (1 / 2 : ℝ) * s₂ :=
        (hF_sand (p := WithLp.toLp 2 (s₂, z.snd)) hs₂_pos).2
      dsimp only [s₂, δ] at h2; linarith
    obtain ⟨s, hs_mem, hgs⟩ :=
      intermediate_value_Icc' hs₁_le_s₂ hcont ⟨hgs₂, hgs₁⟩
    exact ⟨s, hs_mem.1, hs_mem.2, hgs⟩
  classical
  let ψ : ProdH E → ℝ := fun z ↦
    if h : z.fst < φ z.snd then Classical.choose (hexists z h) else 0
  let Θinv : ProdH E → ProdH E := fun z ↦ WithLp.toLp 2 (ψ z, z.snd)
  have hψ_spec : ∀ {z : ProdH E} (hz : z.fst < φ z.snd),
      (2 / 3 : ℝ) * (φ z.snd - z.fst) ≤ ψ z ∧ ψ z ≤ 2 * (φ z.snd - z.fst) ∧
        F (Θinv z) = z.fst := fun {z} hz ↦ by
    simpa only [ψ, Θinv, dite_eq_left, hz] using Classical.choose_spec (hexists z hz)
  have hψ_pos : ∀ {z : ProdH E}, z.fst < φ z.snd → 0 < ψ z := fun {z} hz ↦ by
    linarith [(hψ_spec hz).1, sub_pos.2 hz]
  have hΘinv_pos : ∀ {z : ProdH E}, z.fst < φ z.snd → 0 < (Θinv z).fst := fun hz ↦ hψ_pos hz
  have hΘ_right : ∀ {z : ProdH E}, z.fst < φ z.snd → Θ (Θinv z) = z := fun {z} hz ↦ by
    apply (WithLp.ext_iff 2).2; ext1
    · exact (hψ_spec hz).2.2
    · rfl
  have hΘ_uniq : ∀ {z p : ProdH E}, z.fst < φ z.snd → 0 < p.fst → Θ p = z → p = Θinv z := by
    intro z p hz hp hΘp
    have hsnd : p.snd = z.snd := by
      have h := congrArg (fun q : ProdH E ↦ q.snd) hΘp
      exact h
    have hF_eq : F (WithLp.toLp 2 (p.fst, z.snd)) = F (WithLp.toLp 2 (ψ z, z.snd)) := by
      have h1 : F p = z.fst := by
        have h := congrArg (fun q : ProdH E ↦ q.fst) hΘp
        exact h
      have hp_eq : p = WithLp.toLp 2 (p.fst, z.snd) := by
        apply (WithLp.ext_iff 2).2; ext1 <;> simp [hsnd]
      rw [← hp_eq, h1, (hψ_spec hz).2.2]
    have hfst : p.fst = ψ z := (hslice_strictAnti z.snd).injOn hp (hψ_pos hz) hF_eq
    apply (WithLp.ext_iff 2).2; ext1
    · exact hfst
    · exact hsnd
  have hΘinv_c2 : ∀ {z₀ : ProdH E}, z₀.fst < φ z₀.snd → ContDiffAt ℝ 2 Θinv z₀ := by
    intro z₀ hz₀
    let p₀ : ProdH E := Θinv z₀
    have hp₀ : 0 < p₀.fst := hΘinv_pos hz₀
    have hα : fderiv ℝ F p₀ (verticalUnit E) ≠ 0 := by linarith [(hF_d1_e0 hp₀).2]
    let e₀ := shearDerivEquiv (fderiv ℝ F p₀) hα
    have hderiv : HasFDerivAt Θ (e₀ : ProdH E →L[ℝ] ProdH E) p₀ := hΘ_fderiv hp₀
    have hc2 : ContDiffAt ℝ 2 Θ p₀ := hΘ_c2 hp₀
    let locInv := hc2.localInverse hderiv (by norm_num)
    have hloc_c2 : ContDiffAt ℝ 2 locInv z₀ := by
      simpa [p₀, hΘ_right hz₀] using hc2.to_localInverse hderiv (by norm_num)
    have hloc_at : locInv z₀ = p₀ := by
      simpa [p₀, hΘ_right hz₀] using hc2.localInverse_apply_image hderiv (by norm_num)
    have hG_open : IsOpen {z : ProdH E | z.fst < φ z.snd} :=
      isOpen_lt fstL.continuous (hφ.continuous.comp sndL.continuous)
    have hU_open : IsOpen {p : ProdH E | 0 < p.fst} :=
      isOpen_lt continuous_const fstL.continuous
    have hloc_mem : ∀ᶠ z in 𝓝 z₀, 0 < (locInv z).fst :=
      hloc_c2.continuousAt.preimage_mem_nhds (t := {p : ProdH E | 0 < p.fst})
        (by rw [hloc_at]; exact hU_open.mem_nhds hp₀)
    have hloc_right : ∀ᶠ z in 𝓝 z₀, Θ (locInv z) = z := by
      dsimp only [locInv, ContDiffAt.localInverse]
      simpa [p₀, hΘ_right hz₀] using
        (hc2.hasStrictFDerivAt hderiv (by norm_num)).eventually_right_inverse
    have hev : Θinv =ᶠ[𝓝 z₀] locInv := by
      filter_upwards [hG_open.mem_nhds hz₀, hloc_mem, hloc_right] with z hz hpos hrinv
      exact (hΘ_uniq hz hpos hrinv).symm
    exact hloc_c2.congr_of_eventuallyEq hev
  have hψ_c2 : ∀ z : ProdH E, z.fst < φ z.snd → ContDiffAt ℝ 2 ψ z := fun z hz ↦
    (fstL (E := E)).contDiff.contDiffAt.comp z (hΘinv_c2 hz)
  have hDΘinv_eq : ∀ {z : ProdH E} (hz : z.fst < φ z.snd),
      fderiv ℝ Θinv z =
        (shearDerivEquiv (fderiv ℝ F (Θinv z))
          (by linarith [(hF_d1_e0 (hΘinv_pos hz)).2])).symm.toContinuousLinearMap := by
    intro z hz
    let p := Θinv z
    have hp : 0 < p.fst := hΘinv_pos hz
    have hα : fderiv ℝ F p (verticalUnit E) ≠ 0 := by linarith [(hF_d1_e0 hp).2]
    let e := shearDerivEquiv (fderiv ℝ F p) hα
    have h1 : HasFDerivAt Θ (e : ProdH E →L[ℝ] ProdH E) p := hΘ_fderiv hp
    have h2 : HasFDerivAt Θinv (fderiv ℝ Θinv z) z :=
      ((hΘinv_c2 hz).differentiableAt (by norm_num)).hasFDerivAt
    have hcomp := h1.comp z h2
    have hG_open : IsOpen {q : ProdH E | q.fst < φ q.snd} :=
      isOpen_lt fstL.continuous (hφ.continuous.comp sndL.continuous)
    have hev : (Θ ∘ Θinv) =ᶠ[𝓝 z] id := by
      filter_upwards [hG_open.mem_nhds hz] with q hq
      exact hΘ_right hq
    have hid : (e : ProdH E →L[ℝ] ProdH E).comp (fderiv ℝ Θinv z) =
        ContinuousLinearMap.id ℝ (ProdH E) :=
      (hcomp.congr_of_eventuallyEq hev.symm).unique (hasFDerivAt_id z)
    ext v
    have hv := congrArg (fun L : ProdH E →L[ℝ] ProdH E ↦ e.symm (L v)) hid
    simpa using hv
  have hM_inv_bound : ∀ {p : ProdH E} (hp : 0 < p.fst),
      ‖(shearDerivEquiv (fderiv ℝ F p)
        (by linarith [(hF_d1_e0 hp).2])).symm.toContinuousLinearMap‖ ≤
        2 * ((L : ℝ) * C₁η + 1) + 3 := by
    intro p hp
    have hα_bd := hF_d1_e0 hp
    have hα_ne : fderiv ℝ F p (verticalUnit E) ≠ 0 := by linarith [hα_bd.2]
    have hα_inv : |(fderiv ℝ F p (verticalUnit E))⁻¹| ≤ 2 := by
      rw [abs_inv, abs_of_neg (by linarith [hα_bd.2])]
      have hpos : (1 / 2 : ℝ) ≤ -fderiv ℝ F p (verticalUnit E) := by linarith [hα_bd.2]
      calc (-fderiv ℝ F p (verticalUnit E))⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hpos
        _ = 2 := by norm_num
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    let w := (shearDerivEquiv (fderiv ℝ F p) hα_ne).symm v
    have hw_snd : w.snd = v.snd := rfl
    have hw_fst : w.fst = (fderiv ℝ F p (verticalUnit E))⁻¹ *
        (v.fst - fderiv ℝ F p (WithLp.toLp 2 ((0 : ℝ), v.snd))) := rfl
    have hv_fst : |v.fst| ≤ ‖v‖ := by
      simpa [Real.norm_eq_abs] using WithLp.norm_fst_le (x := v)
    have hv_snd : ‖v.snd‖ ≤ ‖v‖ := WithLp.norm_snd_le (x := v)
    have hzero_norm : ‖WithLp.toLp 2 ((0 : ℝ), v.snd)‖ = ‖v.snd‖ := by
      simp [WithLp.norm_toLp_snd]
    have hA_term : |fderiv ℝ F p (WithLp.toLp 2 ((0 : ℝ), v.snd))| ≤
        ((L : ℝ) * C₁η + 1) * ‖v‖ := by
      calc |fderiv ℝ F p (WithLp.toLp 2 ((0 : ℝ), v.snd))|
          = ‖fderiv ℝ F p (WithLp.toLp 2 ((0 : ℝ), v.snd))‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖fderiv ℝ F p‖ * ‖WithLp.toLp 2 ((0 : ℝ), v.snd)‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ ((L : ℝ) * C₁η + 1) * ‖v‖ := by
            rw [hzero_norm]
            exact mul_le_mul (hF_d1_norm hp) hv_snd (norm_nonneg _) (by positivity)
    have hfst_bd : |w.fst| ≤ 2 * (1 + ((L : ℝ) * C₁η + 1)) * ‖v‖ := by
      rw [hw_fst, abs_mul]
      calc |(fderiv ℝ F p (verticalUnit E))⁻¹| *
              |v.fst - fderiv ℝ F p (WithLp.toLp 2 ((0 : ℝ), v.snd))|
          ≤ 2 * (|v.fst| + |fderiv ℝ F p (WithLp.toLp 2 ((0 : ℝ), v.snd))|) :=
            mul_le_mul hα_inv (abs_sub _ _) (abs_nonneg _) zero_le_two
        _ ≤ 2 * (‖v‖ + ((L : ℝ) * C₁η + 1) * ‖v‖) := by gcongr
        _ = 2 * (1 + ((L : ℝ) * C₁η + 1)) * ‖v‖ := by ring
    have hw_tri : ‖w‖ ≤ |w.fst| + ‖w.snd‖ := by
      have hdecomp : w = WithLp.toLp 2 (w.fst, (0 : E)) + WithLp.toLp 2 ((0 : ℝ), w.snd) := by
        apply (WithLp.ext_iff 2).2; ext1 <;> simp
      calc ‖w‖ ≤ ‖WithLp.toLp 2 (w.fst, (0 : E))‖ + ‖WithLp.toLp 2 ((0 : ℝ), w.snd)‖ := by
            conv_lhs => rw [hdecomp]
            exact norm_add_le _ _
        _ = |w.fst| + ‖w.snd‖ := by
            rw [WithLp.norm_toLp_fst, WithLp.norm_toLp_snd, Real.norm_eq_abs]
    calc ‖w‖ ≤ |w.fst| + ‖w.snd‖ := hw_tri
      _ ≤ 2 * (1 + ((L : ℝ) * C₁η + 1)) * ‖v‖ + ‖v‖ := by rw [hw_snd]; linarith
      _ = (2 * ((L : ℝ) * C₁η + 1) + 3) * ‖v‖ := by ring
  let C₁ : ℝ := 2 * ((L : ℝ) * C₁η + 1) + 3
  let C₂ : ℝ := C₁ ^ 3 * ((L : ℝ) * C₂η / ε)
  refine ⟨ψ, C₁, C₂, by positivity, by positivity,
    fun z hz ↦ ⟨(hψ_spec hz).1, (hψ_spec hz).2.1⟩, hψ_c2, ?_, ?_, ?_⟩
  · intro z hz
    have hfd_ψ : fderiv ℝ ψ z = (fstL (E := E)).comp (fderiv ℝ Θinv z) :=
      ((fstL (E := E)).hasFDerivAt.comp z
        (((hΘinv_c2 hz).differentiableAt (by norm_num)).hasFDerivAt)).fderiv
    rw [hfd_ψ, hDΘinv_eq hz]
    have hα_bd := hF_d1_e0 (hΘinv_pos hz)
    have hval : fstL ((shearDerivEquiv (fderiv ℝ F (Θinv z))
        (by linarith [hα_bd.2])).symm (verticalUnit E)) =
        (fderiv ℝ F (Θinv z) (verticalUnit E))⁻¹ := by
      change (fderiv ℝ F (Θinv z) (verticalUnit E))⁻¹ *
        ((1 : ℝ) - fderiv ℝ F (Θinv z) (WithLp.toLp 2 ((0 : ℝ), (0 : E)))) = _
      have hz0 : WithLp.toLp 2 ((0 : ℝ), (0 : E)) = 0 := rfl
      rw [hz0, map_zero, sub_zero, mul_one]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      verticalUnit] at hval ⊢
    rw [hval]
    set α : ℝ := fderiv ℝ F (Θinv z) (verticalUnit E)
    have hα_pos : 0 < -α := by linarith [hα_bd.2]
    have h1 : (-α)⁻¹ ≤ 2 := by
      calc (-α)⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith [hα_bd.2])
        _ = 2 := by norm_num
    have h2 : (2 / 3 : ℝ) ≤ (-α)⁻¹ := by
      calc (2 / 3 : ℝ) = (3 / 2 : ℝ)⁻¹ := by norm_num
        _ ≤ (-α)⁻¹ := inv_anti₀ hα_pos (by linarith [hα_bd.1])
    have hinv_neg : α⁻¹ = -(-α)⁻¹ := by rw [inv_neg, neg_neg]
    change (-2 : ℝ) ≤ α⁻¹ ∧ α⁻¹ ≤ -(2 / 3 : ℝ)
    rw [hinv_neg]
    constructor <;> linarith
  · intro z hz
    have hfd_ψ : fderiv ℝ ψ z = (fstL (E := E)).comp (fderiv ℝ Θinv z) :=
      ((fstL (E := E)).hasFDerivAt.comp z
        (((hΘinv_c2 hz).differentiableAt (by norm_num)).hasFDerivAt)).fderiv
    rw [hfd_ψ, hDΘinv_eq hz]
    calc ‖fstL.comp (shearDerivEquiv (fderiv ℝ F (Θinv z))
            (by linarith [(hF_d1_e0 (hΘinv_pos hz)).2])).symm.toContinuousLinearMap‖
        ≤ ‖(fstL (E := E))‖ * ‖(shearDerivEquiv (fderiv ℝ F (Θinv z))
            (by linarith [(hF_d1_e0 (hΘinv_pos hz)).2])).symm.toContinuousLinearMap‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * C₁ :=
          mul_le_mul norm_fstL_le (hM_inv_bound (hΘinv_pos hz)) (norm_nonneg _) zero_le_one
      _ = C₁ := one_mul _
  · intro z hz
    have hG_open : IsOpen {q : ProdH E | q.fst < φ q.snd} :=
      isOpen_lt fstL.continuous (hφ.continuous.comp sndL.continuous)
    have hU_open : IsOpen {p : ProdH E | 0 < p.fst} :=
      isOpen_lt continuous_const fstL.continuous
    have hB_norm : ‖fderiv ℝ Θinv z‖ ≤ C₁ := by
      rw [hDΘinv_eq hz]; exact hM_inv_bound (hΘinv_pos hz)
    have hAB_id : (fun q ↦ (fderiv ℝ Θ (Θinv q)).comp (fderiv ℝ Θinv q)) =ᶠ[𝓝 z]
        fun _ ↦ ContinuousLinearMap.id ℝ (ProdH E) := by
      filter_upwards [hG_open.mem_nhds hz] with q hq
      rw [(hΘ_fderiv (hΘinv_pos hq)).fderiv, hDΘinv_eq hq]
      ext v
      exact (shearDerivEquiv (fderiv ℝ F (Θinv q))
        (by linarith [(hF_d1_e0 (hΘinv_pos hq)).2])).apply_symm_apply v
    have hBA_id : (fderiv ℝ Θinv z).comp (fderiv ℝ Θ (Θinv z)) =
        ContinuousLinearMap.id ℝ (ProdH E) := by
      rw [(hΘ_fderiv (hΘinv_pos hz)).fderiv, hDΘinv_eq hz]
      ext v
      exact (shearDerivEquiv (fderiv ℝ F (Θinv z))
        (by linarith [(hF_d1_e0 (hΘinv_pos hz)).2])).symm_apply_apply v
    have hD2Θ_norm : ‖fderiv ℝ (fderiv ℝ Θ) (Θinv z)‖ ≤ ((L : ℝ) * C₂η / ε) / ψ z := by
      have hp : 0 < (Θinv z).fst := hΘinv_pos hz
      have hev : fderiv ℝ Θ =ᶠ[𝓝 (Θinv z)] fun q ↦
          (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.toContinuousLinearMap.comp
            ((fderiv ℝ F q).prod sndL) := by
        filter_upwards [hU_open.mem_nhds hp] with q hq
        exact (hΘ_fderiv hq).fderiv
      let embedFst : (ProdH E →L[ℝ] ℝ) →L[ℝ] (ProdH E →L[ℝ] ProdH E) :=
        ((ContinuousLinearMap.compL ℝ (ProdH E) (ℝ × E) (ProdH E))
          (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.toContinuousLinearMap).comp
          ((ContinuousLinearMap.compL ℝ (ProdH E) ℝ (ℝ × E)) (ContinuousLinearMap.inl ℝ ℝ E))
      have hemb_norm : ∀ T : ProdH E →L[ℝ] ℝ, ‖embedFst T‖ ≤ ‖T‖ := fun T ↦ by
        refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun v ↦ ?_
        have heq : embedFst T v = WithLp.toLp 2 (T v, (0 : E)) := rfl
        rw [heq, WithLp.norm_toLp_fst]
        exact ContinuousLinearMap.le_opNorm T v
      let sndConst : ProdH E →L[ℝ] ProdH E :=
        (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.toContinuousLinearMap.comp
          ((0 : ProdH E →L[ℝ] ℝ).prod sndL)
      have hev2 : fderiv ℝ Θ =ᶠ[𝓝 (Θinv z)] fun q ↦ embedFst (fderiv ℝ F q) + sndConst := by
        filter_upwards [hev] with q hq
        rw [hq]
        apply ContinuousLinearMap.ext; intro v
        apply (WithLp.ext_iff 2).2; ext1 <;> simp [embedFst, sndConst, sndL_apply]
      have hDF_diff : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) (Θinv z)) (Θinv z) :=
        (((hF_c2 hp).fderiv_right (m := 1) (by norm_num)).differentiableAt
          (by norm_num)).hasFDerivAt
      have hfd2 : HasFDerivAt (fun q ↦ embedFst (fderiv ℝ F q) + sndConst)
          (embedFst.comp (fderiv ℝ (fderiv ℝ F) (Θinv z))) (Θinv z) := by
        simpa using (embedFst.hasFDerivAt.comp (Θinv z) hDF_diff).add_const sndConst
      rw [hev2.fderiv_eq, hfd2.fderiv]
      have hψz : 0 < ψ z := hψ_pos hz
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      simp only [ContinuousLinearMap.comp_apply]
      calc ‖embedFst (fderiv ℝ (fderiv ℝ F) (Θinv z) v)‖
          ≤ ‖fderiv ℝ (fderiv ℝ F) (Θinv z) v‖ := hemb_norm _
        _ ≤ ‖fderiv ℝ (fderiv ℝ F) (Θinv z)‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (((L : ℝ) * C₂η / ε) / ψ z) * ‖v‖ :=
            mul_le_mul_of_nonneg_right (hF_d2_norm hp) (norm_nonneg _)
    have hψz : 0 < ψ z := hψ_pos hz
    have hres := fderiv2_fst_inverse_norm_le (C₁ := C₁) (M₂ := ((L : ℝ) * C₂η / ε) / ψ z)
      (by positivity) (by positivity) (hΘ_c2 (hΘinv_pos hz)) (hΘinv_c2 hz)
      hB_norm hD2Θ_norm hAB_id hBA_id
    calc ‖fderiv ℝ (fderiv ℝ ψ) z‖
        ≤ C₁ ^ 3 * (((L : ℝ) * C₂η / ε) / ψ z) := hres
      _ = C₂ / ψ z := by dsimp only [C₂]; ring

end RegularizedDistance

end TauCeti.PDE
