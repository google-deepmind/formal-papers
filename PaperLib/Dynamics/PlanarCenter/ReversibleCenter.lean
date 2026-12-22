module

public import PaperLib.Dynamics.PlanarCenter.Basic

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity
import TauCeti.Analysis.Normed.Module.Ball.Retraction
import TauCeti.Analysis.ODE.GlobalSolution

/-!
# Teixeira–Yang Reversible Center Theorem and Witnesses

This file proves the Teixeira–Yang reversible center theorem for `C¹` planar vector fields
`X : ℝ × ℝ → ℝ × ℝ` with positive Jacobian determinant at the origin and linear involutive
reversibility, together with positive non-Hamiltonian and hypothesis-sharpness witnesses.

## Main declarations

- `Dynamics.fderiv_comp_involution_of_isReversibleOn`,
  `Dynamics.planarTrace_eq_zero_of_isReversibleOn`: derivative anticommutation and trace vanishing
  at an involution-fixed differentiable point.
- `Dynamics.exists_linearEquiv_conj_planarFlipY`: diagonalization of a linear involution and
  skew-symmetric normalization `(u, v) ↦ (ω * v, -ω * u)` when `0 < planarJacobianDet X (0, 0)`.
- `Dynamics.isNonDegeneratePlanarCenter_skew_planarFlipY`: center existence for skew-symmetric
  `planarFlipY`-reversible `C¹` fields via radial retraction, polar-angle integration, reflection
  symmetry, and `TauCeti.filledHull` enclosure.
- `Dynamics.isNonDegeneratePlanarCenter_of_isReversibleOn`,
  `Dynamics.isNonDegeneratePlanarCenter_of_isReversibleOn_nhds`,
  `Dynamics.isNonDegeneratePlanarCenter_of_isReversibleOn_planarFlipY`,
  `Dynamics.isNonDegeneratePlanarCenter_of_analyticOnNhd_isReversibleOn`: the Teixeira–Yang
  reversible center theorem.
- `Dynamics.nonHamiltonianReversibleField`,
  `Dynamics.isNonDegeneratePlanarCenter_nonHamiltonianReversible`,
  `Dynamics.saddleReversibleField`, `Dynamics.not_isPlanarCenter_of_det_neg`,
  `Dynamics.weakFocusField`, `Dynamics.not_isPlanarCenter_weakFocus`: non-Hamiltonian reversible
  center and sharpness counterexamples.

## References

* F. J. S. Nascimento, *Analytic conjugation between planar differential systems and potential
  systems*, arXiv:2404.02036 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Bornology Filter Function Metric Set
open scoped Real Topology

namespace Dynamics

/-! ### 1. Trace Vanishing and Involution Diagonalization -/

section InvolutionDiagonalization

/-- Derivative anticommutation `DX(p) ∘ R = -(R ∘ DX(p))` at an `R`-fixed differentiable point
where `X` is `R`-reversible on an open neighborhood `Ω ∋ p`. -/
theorem fderiv_comp_involution_of_isReversibleOn {R : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)}
    {X : ℝ × ℝ → ℝ × ℝ} {Ω : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (hΩ : IsOpen Ω) (hpΩ : p ∈ Ω) (hRp : R p = p)
    (hX : DifferentiableAt ℝ X p) (hrev : IsReversibleOn R X Ω) :
    (fderiv ℝ X p).comp R.toContinuousLinearMap =
      -(R.toContinuousLinearMap.comp (fderiv ℝ X p)) := by
  let Rclm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := R.toContinuousLinearMap
  have h1 := Rclm.hasFDerivAt.comp p hX.hasFDerivAt
  have h2 : HasFDerivAt (fun q ↦ -X (Rclm q)) (-((fderiv ℝ X p).comp Rclm)) p :=
    ((show HasFDerivAt X (fderiv ℝ X p) (Rclm p) by
      change HasFDerivAt X (fderiv ℝ X p) (R p); rw [hRp]; exact hX.hasFDerivAt).comp p
      Rclm.hasFDerivAt).neg
  have heq : (fun q ↦ Rclm (X q)) =ᶠ[𝓝 p] (fun q ↦ -X (Rclm q)) :=
    eventually_of_mem (hΩ.mem_nhds hpΩ) fun q hq ↦ by
      simpa [Rclm] using isReversibleOn_iff.mp hrev q hq
  simpa [neg_neg] using (congrArg Neg.neg ((h1.congr_of_eventuallyEq heq.symm).unique h2)).symm

/-- Trace vanishing `planarTrace X p = 0` at an `R`-fixed differentiable point for a linear
involution `R` when `X` is `R`-reversible on an open neighborhood `Ω ∋ p`. -/
theorem planarTrace_eq_zero_of_isReversibleOn {R : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)}
    {X : ℝ × ℝ → ℝ × ℝ} {Ω : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (hR : IsLinearInvolution R) (hΩ : IsOpen Ω) (hpΩ : p ∈ Ω) (hRp : R p = p)
    (hX : DifferentiableAt ℝ X p) (hrev : IsReversibleOn R X Ω) :
    planarTrace X p = 0 := by
  have hcomm := fderiv_comp_involution_of_isReversibleOn hΩ hpΩ hRp hX hrev
  have hlin : (fderiv ℝ X p).toLinearMap * R = -(R * (fderiv ℝ X p).toLinearMap) :=
    LinearMap.ext fun v ↦ by simpa [mul_apply_eq_comp] using DFunLike.congr_fun hcomm v
  have hR2 : R * R = 1 := hR.2
  have hconj : (fderiv ℝ X p).toLinearMap = -(R * (fderiv ℝ X p).toLinearMap * R) := by
    apply LinearMap.ext; intro v
    have hv1 := congrArg (fun f : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) ↦ f (R v)) hlin
    have hv2 : R (R v) = v := hR.apply_apply v
    simp only [mul_apply_eq_comp, LinearMap.neg_apply] at hv1 ⊢
    rw [hv2] at hv1
    exact hv1
  have htr : LinearMap.trace ℝ (ℝ × ℝ) (fderiv ℝ X p).toLinearMap =
      -LinearMap.trace ℝ (ℝ × ℝ) (fderiv ℝ X p).toLinearMap := by
    nth_rw 1 [hconj]; rw [map_neg, LinearMap.trace_mul_cycle, hR2, one_mul]
  rw [planarTrace_def]; linarith

private noncomputable def scaleYCLE (c : ℝ) (hc : c ≠ 0) : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) where
  toFun q := (q.1, c * q.2)
  invFun q := (q.1, c⁻¹ * q.2)
  left_inv q := Prod.ext rfl (by simp [← mul_assoc, inv_mul_cancel₀ hc])
  right_inv q := Prod.ext rfl (by simp [← mul_assoc, mul_inv_cancel₀ hc])
  map_add' _ _ := Prod.ext rfl (by simp only [Prod.snd_add]; ring)
  map_smul' _ _ := Prod.ext rfl (by simp only [Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private lemma scaleYCLE_apply (c : ℝ) (hc : c ≠ 0) (q : ℝ × ℝ) :
    scaleYCLE c hc q = (q.1, c * q.2) := rfl

private lemma scaleYCLE_symm_apply (c : ℝ) (hc : c ≠ 0) (q : ℝ × ℝ) :
    (scaleYCLE c hc).symm q = (q.1, c⁻¹ * q.2) := rfl

private lemma exists_involution_basis_cle {R : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)}
    (hR : IsLinearInvolution R) (hR_ne_neg : R ≠ -LinearMap.id) :
    ∃ L₀ : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ), ∀ q, L₀.symm (R (L₀ q)) = planarFlipY q := by
  obtain ⟨v, hv⟩ : ∃ v : ℝ × ℝ, v + R v ≠ 0 := by
    by_contra h; push Not at h; apply hR_ne_neg; apply LinearMap.ext; intro x
    exact eq_neg_iff_add_eq_zero.mpr (add_comm (R x) x ▸ h x)
  obtain ⟨w, hw⟩ : ∃ w : ℝ × ℝ, w - R w ≠ 0 := by
    by_contra h; push Not at h; apply hR.1; apply LinearMap.ext; intro x
    exact (sub_eq_zero.mp (h x)).symm
  let e₁ := v + R v; let e₂ := w - R w
  have he₁ : R e₁ = e₁ := by simp [e₁, map_add, hR.apply_apply, add_comm]
  have he₂ : R e₂ = -e₂ := by simp [e₂, map_sub, hR.apply_apply]
  let L₀Lin : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun q ↦ q.1 • e₁ + q.2 • e₂
      map_add' := fun _ _ ↦ by simp [add_smul]; abel
      map_smul' := fun _ _ ↦ by simp [smul_add, smul_smul] }
  have hL₀_inj : Function.Injective L₀Lin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']; intro q hq
    have hRq := congrArg R hq
    simp only [L₀Lin, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul, he₁, he₂, smul_neg,
      map_zero] at hq hRq
    have h1 : (2 * q.1) • e₁ = 0 := by
      have hadd := congrArg₂ (· + ·) hq hRq; simp only [add_zero] at hadd
      convert hadd using 1; rw [two_mul, add_smul]; abel
    have h2 : (2 * q.2) • e₂ = 0 := by
      have hsub := congrArg₂ (· - ·) hq hRq; simp only [sub_zero] at hsub
      convert hsub using 1; rw [two_mul, add_smul]; abel
    have hq1 : q.1 = 0 := by
      rcases smul_eq_zero.mp h1 with h | h
      · linarith
      · exact False.elim (hv h)
    have hq2 : q.2 = 0 := by
      rcases smul_eq_zero.mp h2 with h | h
      · linarith
      · exact False.elim (hw h)
    exact Prod.ext hq1 hq2
  let L₀ := (LinearEquiv.ofBijective L₀Lin
    ⟨hL₀_inj, LinearMap.injective_iff_surjective.mp hL₀_inj⟩).toContinuousLinearEquiv
  refine ⟨L₀, fun q ↦ ?_⟩
  rw [L₀.symm_apply_eq]; have hL₀q : ∀ p : ℝ × ℝ, L₀ p = p.1 • e₁ + p.2 • e₂ := fun _ ↦ rfl
  rw [hL₀q q, hL₀q (planarFlipY q)]; simp [map_add, map_smul, he₁, he₂]

private lemma fderiv_conj_cle_zero (L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)) {X : ℝ × ℝ → ℝ × ℝ}
    (hX : DifferentiableAt ℝ X (0, 0)) :
    fderiv ℝ (fun q ↦ L.symm (X (L q))) (0, 0) =
      (L.symm.toContinuousLinearMap.comp (fderiv ℝ X (0, 0))).comp L.toContinuousLinearMap := by
  have hL0 : L (0, 0) = (0, 0) := map_zero L
  have h1 : HasFDerivAt X (fderiv ℝ X (0, 0)) (L (0, 0)) := by rw [hL0]; exact hX.hasFDerivAt
  have h2 := (L.symm.toContinuousLinearMap.hasFDerivAt.comp (0, 0)
    (h1.comp (0, 0) L.toContinuousLinearMap.hasFDerivAt)).fderiv
  change fderiv ℝ (fun q ↦ L.symm (X (L q))) (0, 0) = _ at h2; exact h2

private lemma planarJacobianDet_conj_cle_zero (L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)) {X : ℝ × ℝ → ℝ × ℝ}
    (hX : DifferentiableAt ℝ X (0, 0)) :
    planarJacobianDet (fun q ↦ L.symm (X (L q))) (0, 0) = planarJacobianDet X (0, 0) := by
  have hfd := fderiv_conj_cle_zero L hX
  have hmul : (fderiv ℝ (fun q ↦ L.symm (X (L q))) (0, 0)).toLinearMap =
      L.symm.toLinearEquiv.toLinearMap * (fderiv ℝ X (0, 0)).toLinearMap *
        L.toLinearEquiv.toLinearMap := LinearMap.ext fun x ↦ by simp [hfd]
  have hinv : L.symm.toLinearEquiv.toLinearMap * L.toLinearEquiv.toLinearMap = 1 :=
    LinearMap.ext fun x ↦ by simp
  have hdet_inv : LinearMap.det L.symm.toLinearEquiv.toLinearMap *
      LinearMap.det L.toLinearEquiv.toLinearMap = 1 := by rw [← map_mul, hinv, map_one]
  rw [planarJacobianDet_def, planarJacobianDet_def, hmul, map_mul, map_mul]
  calc LinearMap.det L.symm.toLinearEquiv.toLinearMap *
        LinearMap.det (fderiv ℝ X (0, 0)).toLinearMap * LinearMap.det L.toLinearEquiv.toLinearMap
      = (LinearMap.det L.symm.toLinearEquiv.toLinearMap *
          LinearMap.det L.toLinearEquiv.toLinearMap) *
          LinearMap.det (fderiv ℝ X (0, 0)).toLinearMap := by ring
    _ = LinearMap.det (fderiv ℝ X (0, 0)).toLinearMap := by rw [hdet_inv, one_mul]

/-- Linear equivalence conjugating any linear involution `R` to `planarFlipY` and putting `DX(0)`
with `0 < planarJacobianDet X (0, 0)` into skew-symmetric normal form `(u, v) ↦ (ω * v, -ω * u)`
with `ω = Real.sqrt (planarJacobianDet X (0, 0))`. -/
theorem exists_linearEquiv_conj_planarFlipY {R : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)}
    {X : ℝ × ℝ → ℝ × ℝ} {Ω : Set (ℝ × ℝ)}
    (hR : IsLinearInvolution R) (hΩ : IsOpen Ω) (h0Ω : (0, 0) ∈ Ω)
    (hX : DifferentiableAt ℝ X (0, 0)) (hdet : 0 < planarJacobianDet X (0, 0))
    (hrev : IsReversibleOn R X Ω) :
    ∃ L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ),
      (∀ q, L.symm (R (L q)) = planarFlipY q) ∧
      IsReversibleOn planarFlipY (fun q ↦ L.symm (X (L q))) (L ⁻¹' Ω) ∧
      ∀ q, fderiv ℝ (fun r ↦ L.symm (X (L r))) (0, 0) q =
        (Real.sqrt (planarJacobianDet X (0, 0)) * q.2,
          -Real.sqrt (planarJacobianDet X (0, 0)) * q.1) := by
  have hR_ne_neg : R ≠ -LinearMap.id := by
    intro hneg
    have hcomm := fderiv_comp_involution_of_isReversibleOn hΩ h0Ω (map_zero R) hX hrev
    have hRclm : R.toContinuousLinearMap = -ContinuousLinearMap.id ℝ (ℝ × ℝ) :=
      ContinuousLinearMap.ext fun v ↦ by simpa using DFunLike.congr_fun hneg v
    rw [hRclm] at hcomm
    have hzero : fderiv ℝ X (0, 0) = 0 := ContinuousLinearMap.ext fun v ↦ by
      have hv := DFunLike.congr_fun hcomm v
      simp only [ContinuousLinearMap.comp_neg, ContinuousLinearMap.comp_id,
        ContinuousLinearMap.neg_comp, ContinuousLinearMap.id_comp, neg_neg, neg_apply] at hv
      have h1 := congrArg Prod.fst hv; simp only [Prod.fst_neg] at h1
      have h2 := congrArg Prod.snd hv; simp only [Prod.snd_neg] at h2
      change fderiv ℝ X (0, 0) v = (0, 0); exact Prod.ext (by linarith) (by linarith)
    have hdet0 : planarJacobianDet X (0, 0) = 0 := by simp [planarJacobianDet_eq_fderiv, hzero]
    linarith
  obtain ⟨L₀, hL₀_flip⟩ := exists_involution_basis_cle hR hR_ne_neg
  have hL₀_zero : L₀ (0, 0) = (0, 0) := map_zero L₀
  let X₀ : ℝ × ℝ → ℝ × ℝ := fun q ↦ L₀.symm (X (L₀ q))
  have hX₀_diff : DifferentiableAt ℝ X₀ (0, 0) :=
    L₀.symm.differentiableAt.comp (0, 0)
      ((hL₀_zero.symm ▸ hX).comp (0, 0) L₀.differentiableAt)
  have hX₀_rev : IsReversibleOn planarFlipY X₀ (L₀ ⁻¹' Ω) := fun q hq ↦ by
    have hR_L₀ : R (L₀ q) = L₀ (planarFlipY q) := by rw [← hL₀_flip q, L₀.apply_symm_apply]
    calc planarFlipY (X₀ q) = L₀.symm (R (L₀ (L₀.symm (X (L₀ q))))) := (hL₀_flip _).symm
      _ = L₀.symm (R (X (L₀ q))) := by rw [L₀.apply_symm_apply]
      _ = L₀.symm (-X (R (L₀ q))) := by rw [isReversibleOn_iff.mp hrev (L₀ q) hq]
      _ = -L₀.symm (X (L₀ (planarFlipY q))) := by rw [map_neg, hR_L₀]
  have hX₀_tr := planarTrace_eq_zero_of_isReversibleOn isLinearInvolution_planarFlipY
    (hΩ.preimage L₀.continuous) (show L₀ (0, 0) ∈ Ω from hL₀_zero.symm ▸ h0Ω)
    (by simp) hX₀_diff hX₀_rev
  have hX₀_det := planarJacobianDet_conj_cle_zero L₀ hX
  let a := (fderiv ℝ X₀ (0, 0) (1, 0)).1; let b := (fderiv ℝ X₀ (0, 0) (0, 1)).1
  let c := (fderiv ℝ X₀ (0, 0) (1, 0)).2; let d := (fderiv ℝ X₀ (0, 0) (0, 1)).2
  have hX₀_comm := fderiv_comp_involution_of_isReversibleOn (hΩ.preimage L₀.continuous)
    (show L₀ (0, 0) ∈ Ω from hL₀_zero.symm ▸ h0Ω) (by simp) hX₀_diff hX₀_rev
  have ha0 : a = 0 := by
    have h10 := congrArg Prod.fst (DFunLike.congr_fun hX₀_comm (1, 0))
    have hflip10 : planarFlipY.toContinuousLinearMap (1, 0) = (1, 0) := by
      ext <;> simp [LinearMap.toContinuousLinearMap]
    simp only [ContinuousLinearMap.comp_apply, neg_apply, Prod.fst_neg] at h10
    rw [hflip10] at h10
    change a = -(planarFlipY (fderiv ℝ X₀ (0, 0) (1, 0))).1 at h10
    simp only [planarFlipY_apply] at h10; linarith
  have hd0 : d = 0 := by rw [planarTrace_eq_fderiv] at hX₀_tr; change a + d = 0 at hX₀_tr; linarith
  let ω₀ := Real.sqrt (planarJacobianDet X (0, 0))
  have hω₀_pos : 0 < ω₀ := Real.sqrt_pos.mpr hdet
  have hbc : -b * c = ω₀ ^ 2 := by
    rw [show ω₀ ^ 2 = planarJacobianDet X (0, 0) from Real.sq_sqrt hdet.le, ← hX₀_det,
      planarJacobianDet_eq_fderiv]
    change -b * c = a * d - b * c; rw [ha0, hd0]; ring
  have hb_ne : b ≠ 0 := fun hb0 ↦ by
    rw [hb0, neg_zero, zero_mul] at hbc; nlinarith [sq_pos_of_pos hω₀_pos]
  let S := scaleYCLE (ω₀ / b) (div_ne_zero hω₀_pos.ne' hb_ne)
  let L := S.trans L₀
  refine ⟨L, fun q ↦ ?_, fun q hq ↦ ?_, fun q ↦ ?_⟩
  · have hS_flip : S.symm (planarFlipY (S q)) = planarFlipY q := by
      simp only [S, scaleYCLE_apply, scaleYCLE_symm_apply, planarFlipY_apply]
      exact Prod.ext rfl (by dsimp; field_simp)
    simpa [L, hL₀_flip] using hS_flip
  · have hS_flip : ∀ w, planarFlipY (S.symm w) = S.symm (planarFlipY w) := fun w ↦ by
      simp only [S, scaleYCLE_symm_apply, planarFlipY_apply]; exact Prod.ext rfl (by ring)
    have hS_flip' : S (planarFlipY q) = planarFlipY (S q) := by
      simp only [S, scaleYCLE_apply, planarFlipY_apply]; exact Prod.ext rfl (by ring)
    calc planarFlipY (L.symm (X (L q))) = planarFlipY (S.symm (X₀ (S q))) := rfl
      _ = S.symm (planarFlipY (X₀ (S q))) := hS_flip _
      _ = S.symm (-X₀ (planarFlipY (S q))) := by rw [isReversibleOn_iff.mp hX₀_rev (S q) hq]
      _ = -S.symm (X₀ (S (planarFlipY q))) := by rw [map_neg, hS_flip']
  · have hX₀_eval : ∀ w : ℝ × ℝ, fderiv ℝ X₀ (0, 0) w = (b * w.2, c * w.1) := fun w ↦ by
      have hw : w = w.1 • (1, 0) + w.2 • (0, 1) := by ext <;> simp
      nth_rw 1 [hw]; rw [map_add, map_smul, map_smul]
      change (w.1 * a + w.2 * b, w.1 * c + w.2 * d) = (b * w.2, c * w.1)
      rw [ha0, hd0]; ext <;> ring
    have hfL := fderiv_conj_cle_zero S hX₀_diff
    change fderiv ℝ (fun r ↦ L.symm (X (L r))) (0, 0) = _ at hfL
    rw [hfL]; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hX₀_eval,
      S, scaleYCLE_apply, scaleYCLE_symm_apply]
    have hc : c = -ω₀ ^ 2 / b := by field_simp; linarith
    have hsqrt_ne : Real.sqrt (planarJacobianDet X (0, 0)) ≠ 0 := hω₀_pos.ne'
    rw [hc]; dsimp [ω₀]; ext <;> [field_simp [hb_ne]; field_simp [hb_ne, hsqrt_ne]]

end InvolutionDiagonalization

/-! ### 2. Skew-Symmetric `planarFlipY`-Reversible Center Theorem -/

section SkewReversibleCenter

private def sqSum (q : ℝ × ℝ) : ℝ := q.1 ^ 2 + q.2 ^ 2

private lemma sqSum_nonneg (q : ℝ × ℝ) : 0 ≤ sqSum q := by unfold sqSum; positivity

private lemma sqSum_planarFlipY (q : ℝ × ℝ) : sqSum (planarFlipY q) = sqSum q := by
  simp [sqSum, planarFlipY_apply]

private lemma sqSum_pos_of_ne {q : ℝ × ℝ} (hq : q ≠ (0, 0)) : 0 < sqSum q := by
  unfold sqSum; by_contra hle; push Not at hle
  exact hq (Prod.ext (by nlinarith [sq_nonneg q.1, sq_nonneg q.2])
    (by nlinarith [sq_nonneg q.1, sq_nonneg q.2]))

private lemma norm_le_sqrt_sqSum (q : ℝ × ℝ) : ‖q‖ ≤ Real.sqrt (sqSum q) := by
  rw [Prod.norm_def]
  exact max_le
    ((Real.norm_eq_abs q.1).symm.trans_le ((Real.sqrt_sq_eq_abs q.1).symm.trans_le
      (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg q.2)))))
    ((Real.norm_eq_abs q.2).symm.trans_le ((Real.sqrt_sq_eq_abs q.2).symm.trans_le
      (Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg q.1)))))

private lemma sqSum_le_two_mul_norm_sq (q : ℝ × ℝ) : sqSum q ≤ 2 * ‖q‖ ^ 2 := by
  have h1 : |q.1| ≤ ‖q‖ := (Real.norm_eq_abs q.1).symm.trans_le (norm_fst_le q)
  have h2 : |q.2| ≤ ‖q‖ := (Real.norm_eq_abs q.2).symm.trans_le (norm_snd_le q)
  unfold sqSum; nlinarith [abs_nonneg q.1, sq_abs q.1, abs_nonneg q.2, sq_abs q.2]

private lemma polar_coords_arg (w : ℝ × ℝ) :
    w = (Real.sqrt (sqSum w) * Real.cos (Complex.arg ((w.1 : ℂ) + (w.2 : ℂ) * Complex.I)),
      Real.sqrt (sqSum w) * Real.sin (Complex.arg ((w.1 : ℂ) + (w.2 : ℂ) * Complex.I))) := by
  have hC_norm : ‖(w.1 : ℂ) + (w.2 : ℂ) * Complex.I‖ = Real.sqrt (sqSum w) := by
    rw [Complex.norm_add_mul_I]; rfl
  have hre := Complex.norm_mul_cos_arg ((w.1 : ℂ) + (w.2 : ℂ) * Complex.I)
  have him := Complex.norm_mul_sin_arg ((w.1 : ℂ) + (w.2 : ℂ) * Complex.I)
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
    Complex.mul_im, zero_add] at hre him
  rw [← hC_norm]; exact Prod.ext hre.symm him.symm

private lemma abs_mul_add_abs_mul_le {q : ℝ × ℝ} {u v ω : ℝ}
    (hu : |u| ≤ (ω / 8) * Real.sqrt (sqSum q))
    (hv : |v| ≤ (ω / 8) * Real.sqrt (sqSum q)) :
    |q.1 * u| + |q.2 * v| ≤ (ω / 4) * sqSum q := by
  have hq1 : |q.1| ≤ Real.sqrt (sqSum q) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg q.2))
  have hq2 : |q.2| ≤ Real.sqrt (sqSum q) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg q.1))
  rw [abs_mul, abs_mul]
  have ha1 := mul_le_mul hq1 hu (abs_nonneg _) (Real.sqrt_nonneg _)
  have ha2 := mul_le_mul hq2 hv (abs_nonneg _) (Real.sqrt_nonneg _)
  calc |q.1| * |u| + |q.2| * |v|
      ≤ Real.sqrt (sqSum q) * ((ω / 8) * Real.sqrt (sqSum q)) +
          Real.sqrt (sqSum q) * ((ω / 8) * Real.sqrt (sqSum q)) := add_le_add ha1 ha2
    _ = (ω / 4) * (Real.sqrt (sqSum q) * Real.sqrt (sqSum q)) := by ring
    _ = (ω / 4) * sqSum q := by rw [Real.mul_self_sqrt (sqSum_nonneg q)]

private lemma exists_skew_sector_radius {X : ℝ × ℝ → ℝ × ℝ} {Ω : Set (ℝ × ℝ)} {ω : ℝ}
    (hΩ : IsOpen Ω) (h0Ω : (0, 0) ∈ Ω) (hX : ContDiffOn ℝ 1 X Ω)
    (hX0 : X (0, 0) = 0) (hω : 0 < ω)
    (hfderiv : ∀ q, fderiv ℝ X (0, 0) q = (ω * q.2, -ω * q.1)) :
    ∃ r₀ > 0, closedBall (0 : ℝ × ℝ) r₀ ⊆ Ω ∧
      ∀ q ∈ closedBall (0 : ℝ × ℝ) r₀,
        |q.1 * (X q).1 + q.2 * (X q).2| ≤ (ω / 4) * sqSum q ∧
          q.1 * (X q).2 - q.2 * (X q).1 ≤ -(3 * ω / 4) * sqSum q := by
  have hdiff0 := (hX.contDiffAt (hΩ.mem_nhds h0Ω)).differentiableAt one_ne_zero
  have ho := Asymptotics.isLittleO_iff.mp
    (hasFDerivAt_iff_isLittleO_nhds_zero.mp hdiff0.hasFDerivAt)
    (div_pos hω (by norm_num : (0 : ℝ) < 8))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp ho
  obtain ⟨ε, hε_pos, hε⟩ := Metric.isOpen_iff.mp hΩ (0, 0) h0Ω
  let r₀ := min ε δ / 2
  have hr₀_lt_ε : r₀ < ε := by dsimp [r₀]; linarith [min_le_left ε δ, hε_pos, hδ_pos]
  have hr₀_lt_δ : r₀ < δ := by dsimp [r₀]; linarith [min_le_right ε δ, hε_pos, hδ_pos]
  refine ⟨r₀, by positivity, fun q hq ↦ hε (mem_ball_zero_iff.mpr
    ((mem_closedBall_zero_iff.mp hq).trans_lt hr₀_lt_ε)), fun q hq ↦ ?_⟩
  have hrem := hδ (show dist q 0 < δ from by
    rw [dist_zero_right]; exact (mem_closedBall_zero_iff.mp hq).trans_lt hr₀_lt_δ)
  have hrem' : ‖X q - (ω * q.2, -ω * q.1)‖ ≤ (ω / 8) * ‖q‖ := by
    simpa [hX0, hfderiv, show (0, 0) + q = q from Prod.ext (zero_add q.1) (zero_add q.2)] using
      hrem
  have he1 : |(X q).1 - ω * q.2| ≤ (ω / 8) * Real.sqrt (sqSum q) :=
    ((Real.norm_eq_abs _).symm.trans_le (norm_fst_le (X q - (ω * q.2, -ω * q.1)))).trans
      (hrem'.trans (mul_le_mul_of_nonneg_left (norm_le_sqrt_sqSum q) (by positivity)))
  have he2 : |(X q).2 + ω * q.1| ≤ (ω / 8) * Real.sqrt (sqSum q) := by
    have h2 := (Real.norm_eq_abs _).symm.trans_le (norm_snd_le (X q - (ω * q.2, -ω * q.1)))
    rw [show (X q).2 + ω * q.1 = (X q - (ω * q.2, -ω * q.1)).2 by simp]
    exact h2.trans (hrem'.trans (mul_le_mul_of_nonneg_left (norm_le_sqrt_sqSum q) (by positivity)))
  refine ⟨?_, ?_⟩
  · rw [show q.1 * (X q).1 + q.2 * (X q).2 =
      q.1 * ((X q).1 - ω * q.2) + q.2 * ((X q).2 + ω * q.1) by ring]
    exact (abs_add_le _ _).trans (abs_mul_add_abs_mul_le he1 he2)
  · rw [show q.1 * (X q).2 - q.2 * (X q).1 =
      -ω * sqSum q + (q.1 * ((X q).2 + ω * q.1) - q.2 * ((X q).1 - ω * q.2)) by unfold sqSum; ring]
    have hsub : q.1 * ((X q).2 + ω * q.1) - q.2 * ((X q).1 - ω * q.2) ≤ (ω / 4) * sqSum q :=
      (le_abs_self _).trans ((abs_sub _ _).trans (abs_mul_add_abs_mul_le he2 he1))
    linarith

private lemma hasDerivAt_sqSum {γ : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {t : ℝ} (hγ : HasDerivAt γ v t) :
    HasDerivAt (fun s ↦ sqSum (γ s)) (2 * ((γ t).1 * v.1 + (γ t).2 * v.2)) t := by
  have h1 := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hγ).pow 2
  have h2 := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hγ).pow 2
  exact (h1.add h2).congr_deriv (by simp; ring)

private lemma sqSum_exp_upper_on {X : ℝ × ℝ → ℝ × ℝ} {γ : ℝ → ℝ × ℝ} {ω r₀ b : ℝ}
    (hγ_cont : Continuous γ) (hX_rad : ∀ q ∈ closedBall (0 : ℝ × ℝ) r₀,
      |q.1 * (X q).1 + q.2 * (X q).2| ≤ (ω / 4) * sqSum q) (_hb : 0 ≤ b)
    (hsub : ∀ t ∈ Ioo 0 b, ‖γ t‖ ≤ r₀ ∧ HasDerivAt γ (X (γ t)) t) :
    AntitoneOn (fun t ↦ sqSum (γ t) * Real.exp (-(ω / 2) * t)) (Icc 0 b) := by
  have hsq_cont : Continuous (fun t ↦ sqSum (γ t)) :=
    ((continuous_fst.comp hγ_cont).pow 2).add ((continuous_snd.comp hγ_cont).pow 2)
  let f' : ℝ → ℝ := fun t ↦
    (2 * ((γ t).1 * (X (γ t)).1 + (γ t).2 * (X (γ t)).2) - (ω / 2) * sqSum (γ t)) *
      Real.exp (-(ω / 2) * t)
  refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := f') (convex_Icc 0 b)
    (hsq_cont.mul (by fun_prop)).continuousOn (fun t ht ↦ ?_) (fun t ht ↦ ?_)
  · rw [interior_Icc] at ht
    have hsqt := hasDerivAt_sqSum (hsub t ht).2
    have hexpt : HasDerivAt (fun s ↦ Real.exp (-(ω / 2) * s))
        ((-(ω / 2)) * Real.exp (-(ω / 2) * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id' t).const_mul (-(ω / 2))).exp
    exact (by convert hsqt.mul hexpt using 1; ring :
      HasDerivAt (fun t ↦ sqSum (γ t) * Real.exp (-(ω / 2) * t)) (f' t) t).hasDerivWithinAt
  · rw [interior_Icc] at ht
    have hrad := hX_rad (γ t) (mem_closedBall_zero_iff.mpr (hsub t ht).1)
    have h1 : 2 * ((γ t).1 * (X (γ t)).1 + (γ t).2 * (X (γ t)).2) ≤ (ω / 2) * sqSum (γ t) := by
      have := (le_abs_self _).trans hrad; linarith
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le

private lemma sqSum_trajectory_bounds {X : ℝ × ℝ → ℝ × ℝ} {ω r₀ T : ℝ} {K : NNReal}
    (hr₀ : 0 < r₀) (hω : 0 < ω)
    (hX_rad : ∀ q ∈ closedBall (0 : ℝ × ℝ) r₀,
      |q.1 * (X q).1 + q.2 * (X q).2| ≤ (ω / 4) * sqSum q)
    (hLip : LipschitzWith K (X ∘ TauCeti.radialRetraction r₀))
    {q₀ : ℝ × ℝ} (hq₀_pos : 0 < sqSum q₀) (hT : 0 ≤ T)
    (hbound : sqSum q₀ * Real.exp ((ω / 2) * T) < r₀ ^ 2) :
    let γ := ODE.globalSolution (X ∘ TauCeti.radialRetraction r₀) hLip q₀
    ∀ t ∈ Icc 0 T,
      sqSum q₀ * Real.exp (-(ω / 2) * t) ≤ sqSum (γ t) ∧
      sqSum (γ t) ≤ sqSum q₀ * Real.exp ((ω / 2) * t) ∧
      sqSum (γ t) < r₀ ^ 2 ∧ 0 < sqSum (γ t) ∧ ‖γ t‖ < r₀ ∧ HasDerivAt γ (X (γ t)) t := by
  intro γ
  have hγ0 : γ 0 = q₀ := ODE.globalSolution_zero _ hLip q₀
  have hγ_cont : Continuous γ := ODE.continuous_globalSolution_apply _ hLip q₀
  have hγ_deriv : ∀ t, HasDerivAt γ (X (TauCeti.radialRetraction r₀ (γ t))) t :=
    ODE.hasDerivAt_globalSolution _ hLip q₀
  have hq₀_lt : sqSum q₀ < r₀ ^ 2 := by
    have h1 : (1 : ℝ) ≤ Real.exp ((ω / 2) * T) := Real.one_le_exp (by positivity)
    nlinarith
  have hstay : ∀ t ∈ Icc 0 T, sqSum (γ t) < r₀ ^ 2 := by
    by_contra hnot; push Not at hnot
    let S : Set ℝ := {t ∈ Icc 0 T | r₀ ^ 2 ≤ sqSum (γ t)}
    have hsq_cont : Continuous (fun t ↦ sqSum (γ t)) :=
      ((continuous_fst.comp hγ_cont).pow 2).add ((continuous_snd.comp hγ_cont).pow 2)
    have hS_closed : IsClosed S := isClosed_Icc.inter (isClosed_le continuous_const hsq_cont)
    have hS_bdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1.1⟩
    let tstar := sInf S
    have htstar_mem : tstar ∈ S := hS_closed.csInf_mem hnot hS_bdd
    have htstar_pos : 0 < tstar := htstar_mem.1.1.lt_of_ne' fun h0 ↦ by
      have hmem0 := htstar_mem.2; rw [h0, hγ0] at hmem0; linarith
    have hanti := sqSum_exp_upper_on hγ_cont hX_rad htstar_pos.le fun t ht ↦ by
      have ht_lt : sqSum (γ t) < r₀ ^ 2 := by
        by_contra hge
        exact (csInf_le hS_bdd ⟨⟨ht.1.le, ht.2.le.trans htstar_mem.1.2⟩, not_lt.mp hge⟩).not_gt ht.2
      have hnorm := (norm_le_sqrt_sqSum (γ t)).trans_lt ((Real.sqrt_lt' hr₀).mpr ht_lt)
      exact ⟨hnorm.le, by simpa [TauCeti.radialRetraction_of_norm_le hnorm.le] using hγ_deriv t⟩
    have hft := hanti ⟨le_rfl, htstar_pos.le⟩ ⟨htstar_pos.le, le_rfl⟩ htstar_pos.le
    simp only [mul_zero, Real.exp_zero, mul_one, hγ0] at hft
    have hexp := mul_le_mul_of_nonneg_right hft (Real.exp_pos ((ω / 2) * tstar)).le
    rw [mul_assoc, ← Real.exp_add, show -(ω / 2) * tstar + (ω / 2) * tstar = 0 by ring,
      Real.exp_zero, mul_one] at hexp
    have hexp_T : sqSum q₀ * Real.exp ((ω / 2) * tstar) ≤ sqSum q₀ * Real.exp ((ω / 2) * T) := by
      gcongr; exact htstar_mem.1.2
    linarith [htstar_mem.2]
  have hnorm_all : ∀ t ∈ Icc 0 T, ‖γ t‖ < r₀ := fun t ht ↦
    (norm_le_sqrt_sqSum (γ t)).trans_lt ((Real.sqrt_lt' hr₀).mpr (hstay t ht))
  have hderiv_all : ∀ t ∈ Icc 0 T, HasDerivAt γ (X (γ t)) t := fun t ht ↦ by
    simpa [TauCeti.radialRetraction_of_norm_le (hnorm_all t ht).le] using hγ_deriv t
  have hf_anti := sqSum_exp_upper_on hγ_cont hX_rad hT fun t ht ↦
    ⟨(hnorm_all t (Ioo_subset_Icc_self ht)).le, hderiv_all t (Ioo_subset_Icc_self ht)⟩
  have hsq_cont : Continuous (fun t ↦ sqSum (γ t)) :=
    ((continuous_fst.comp hγ_cont).pow 2).add ((continuous_snd.comp hγ_cont).pow 2)
  have hg_mono : MonotoneOn (fun t ↦ sqSum (γ t) * Real.exp ((ω / 2) * t)) (Icc 0 T) := by
    let g' : ℝ → ℝ := fun t ↦
      (2 * ((γ t).1 * (X (γ t)).1 + (γ t).2 * (X (γ t)).2) + (ω / 2) * sqSum (γ t)) *
        Real.exp ((ω / 2) * t)
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := g') (convex_Icc 0 T)
      (hsq_cont.mul (by fun_prop)).continuousOn (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · rw [interior_Icc] at ht
      have hsqt := hasDerivAt_sqSum (hderiv_all t (Ioo_subset_Icc_self ht))
      have hexpt : HasDerivAt (fun s ↦ Real.exp ((ω / 2) * s))
          ((ω / 2) * Real.exp ((ω / 2) * t)) t := by
        simpa [mul_comm] using ((hasDerivAt_id' t).const_mul (ω / 2)).exp
      exact (by convert hsqt.mul hexpt using 1; ring :
        HasDerivAt (fun t ↦ sqSum (γ t) * Real.exp ((ω / 2) * t)) (g' t) t).hasDerivWithinAt
    · rw [interior_Icc] at ht
      have hrad := hX_rad (γ t)
        (mem_closedBall_zero_iff.mpr (hnorm_all t (Ioo_subset_Icc_self ht)).le)
      have h1 : -(ω / 2) * sqSum (γ t) ≤
          2 * ((γ t).1 * (X (γ t)).1 + (γ t).2 * (X (γ t)).2) := by
        have := neg_abs_le ((γ t).1 * (X (γ t)).1 + (γ t).2 * (X (γ t)).2); linarith
      exact mul_nonneg (by linarith) (Real.exp_pos _).le
  intro t ht
  have hfg_ub : sqSum (γ t) ≤ sqSum q₀ * Real.exp ((ω / 2) * t) := by
    have hle := hf_anti ⟨le_rfl, hT⟩ ht ht.1
    simp only [mul_zero, Real.exp_zero, mul_one, hγ0] at hle
    have hexp := mul_le_mul_of_nonneg_right hle (Real.exp_pos ((ω / 2) * t)).le
    rwa [mul_assoc, ← Real.exp_add, show -(ω / 2) * t + (ω / 2) * t = 0 by ring,
      Real.exp_zero, mul_one] at hexp
  have hfg_lb : sqSum q₀ * Real.exp (-(ω / 2) * t) ≤ sqSum (γ t) := by
    have hle := hg_mono ⟨le_rfl, hT⟩ ht ht.1
    simp only [mul_zero, Real.exp_zero, mul_one, hγ0] at hle
    have hexp := mul_le_mul_of_nonneg_right hle (Real.exp_pos (-(ω / 2) * t)).le
    rwa [mul_assoc, ← Real.exp_add, show (ω / 2) * t + -(ω / 2) * t = 0 by ring,
      Real.exp_zero, mul_one] at hexp
  exact ⟨hfg_lb, hfg_ub, hstay t ht, (mul_pos hq₀_pos (Real.exp_pos _)).trans_le hfg_lb,
    hnorm_all t ht, hderiv_all t ht⟩

private noncomputable def angVel (X : ℝ × ℝ → ℝ × ℝ) (γ : ℝ → ℝ × ℝ) (t : ℝ) : ℝ :=
  ((γ t).1 * (X (γ t)).2 - (γ t).2 * (X (γ t)).1) / sqSum (γ t)

private lemma continuous_angVel {X : ℝ × ℝ → ℝ × ℝ} {γ : ℝ → ℝ × ℝ} {r₀ : ℝ}
    (hX_cont : ContinuousOn X (closedBall (0 : ℝ × ℝ) r₀)) (hγ_cont : Continuous γ)
    (hmem : ∀ t, ‖γ t‖ ≤ r₀ ∧ 0 < sqSum (γ t)) : Continuous (angVel X γ) := by
  have hXγ := hX_cont.comp_continuous hγ_cont fun t ↦ mem_closedBall_zero_iff.mpr (hmem t).1
  have h1 := ((continuous_fst.comp hγ_cont).mul (continuous_snd.comp hXγ)).sub
    ((continuous_snd.comp hγ_cont).mul (continuous_fst.comp hXγ))
  have h2 : Continuous (fun t ↦ sqSum (γ t)) :=
    ((continuous_fst.comp hγ_cont).pow 2).add ((continuous_snd.comp hγ_cont).pow 2)
  exact h1.div h2 fun t ↦ (hmem t).2.ne'

private lemma periodic_exists_mem_Icc {α : Type*} {γ : ℝ → α} {T : ℝ} (hT : 0 < T)
    (hper : Function.Periodic γ T) (t : ℝ) : ∃ s ∈ Icc 0 T, γ t = γ s := by
  let k := ⌊t / T⌋; let s := t - k * T
  have hs0 : 0 ≤ s := sub_nonneg.mpr ((le_div_iff₀ hT).mp (Int.floor_le (t / T)))
  have hsT : s ≤ T := by linarith [(div_lt_iff₀ hT).mp (Int.lt_floor_add_one (t / T))]
  exact ⟨s, ⟨hs0, hsT⟩, by rw [show t = s + k * T by dsimp [s]; ring]; exact hper.int_mul k s⟩

private noncomputable def polarAngle (X : ℝ × ℝ → ℝ × ℝ) (γ : ℝ → ℝ × ℝ)
    (a b θ₀ : ℝ) (hab : a ≤ b) (t : ℝ) : ℝ :=
  θ₀ + ∫ s in a..t, angVel X γ (Set.projIcc a b hab s : ℝ)

private lemma polarAngle_integral_eq {X : ℝ × ℝ → ℝ × ℝ} {γ : ℝ → ℝ × ℝ}
    {a b θ₀ : ℝ} (hab : a ≤ b)
    (hγ_cont : ContinuousOn γ (Icc a b)) (hX_cont : ContinuousOn X (γ '' Icc a b))
    (hpos : ∀ t ∈ Icc a b, 0 < sqSum (γ t)) (hγ_deriv : ∀ t ∈ Icc a b, HasDerivAt γ (X (γ t)) t)
    (hinit : γ a = (Real.sqrt (sqSum (γ a)) * Real.cos θ₀,
      Real.sqrt (sqSum (γ a)) * Real.sin θ₀)) :
    Continuous (polarAngle X γ a b θ₀ hab) ∧
      (∀ t, HasDerivAt (polarAngle X γ a b θ₀ hab)
        (angVel X γ (Set.projIcc a b hab t : ℝ)) t) ∧
      ∀ t ∈ Icc a b, γ t = (Real.sqrt (sqSum (γ t)) * Real.cos (polarAngle X γ a b θ₀ hab t),
        Real.sqrt (sqSum (γ t)) * Real.sin (polarAngle X γ a b θ₀ hab t)) := by
  let g : ℝ → ℝ := fun s ↦ angVel X γ (Set.projIcc a b hab s : ℝ)
  let θ : ℝ → ℝ := polarAngle X γ a b θ₀ hab
  have hg_cont : Continuous g := by
    have hγp : Continuous (fun s ↦ γ (Set.projIcc a b hab s)) :=
      hγ_cont.comp_continuous (continuous_subtypeVal.comp continuous_projIcc)
        fun s ↦ (Set.projIcc a b hab s).property
    have hXp : Continuous (fun s ↦ X (γ (Set.projIcc a b hab s))) :=
      hX_cont.comp_continuous hγp fun s ↦ ⟨_, (Set.projIcc a b hab s).property, rfl⟩
    have h1 := ((continuous_fst.comp hγp).mul (continuous_snd.comp hXp)).sub
      ((continuous_snd.comp hγp).mul (continuous_fst.comp hXp))
    have h2 : Continuous (fun s ↦ sqSum (γ (Set.projIcc a b hab s))) :=
      ((continuous_fst.comp hγp).pow 2).add ((continuous_snd.comp hγp).pow 2)
    exact h1.div h2 fun s ↦ (hpos _ (Set.projIcc a b hab s).property).ne'
  have hθ_deriv : ∀ t, HasDerivAt θ (g t) t := fun t ↦
    (intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable _ _)
      (hg_cont.stronglyMeasurableAtFilter _ _) hg_cont.continuousAt).const_add θ₀
  have hθ_cont : Continuous θ := continuous_iff_continuousAt.mpr fun t ↦ (hθ_deriv t).continuousAt
  refine ⟨hθ_cont, hθ_deriv, fun t ht ↦ ?_⟩
  let D : ℝ → ℝ := fun s ↦ (γ s).1 * Real.sin (θ s) - (γ s).2 * Real.cos (θ s)
  let Q : ℝ → ℝ := fun s ↦ D s ^ 2 / sqSum (γ s)
  have hQ_cont : ContinuousOn Q (Icc a b) := by
    refine ContinuousOn.div ?_ ?_ (fun s hs ↦ (hpos s hs).ne')
    · exact (((continuous_fst.comp_continuousOn hγ_cont).mul
        (Real.continuous_sin.comp_continuousOn hθ_cont.continuousOn)).sub
        ((continuous_snd.comp_continuousOn hγ_cont).mul
        (Real.continuous_cos.comp_continuousOn hθ_cont.continuousOn))).pow 2
    · exact ((continuous_fst.comp_continuousOn hγ_cont).pow 2).add
        ((continuous_snd.comp_continuousOn hγ_cont).pow 2)
  have hQ_deriv : ∀ s ∈ interior (Icc a b), HasDerivWithinAt Q 0 (interior (Icc a b)) s := by
    intro s hs; rw [interior_Icc] at hs
    have hsIcc := Ioo_subset_Icc_self hs; have hγs := hγ_deriv s hsIcc
    have h1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hγs
    have h2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hγs
    have hD : HasDerivAt D
        (((X (γ s)).1 * Real.sin (θ s) + (γ s).1 * (Real.cos (θ s) * g s)) -
          ((X (γ s)).2 * Real.cos (θ s) + (γ s).2 * (-Real.sin (θ s) * g s))) s :=
      (h1.mul ((Real.hasDerivAt_sin (θ s)).comp s (hθ_deriv s))).sub
        (h2.mul ((Real.hasDerivAt_cos (θ s)).comp s (hθ_deriv s)))
    have hQ := (hD.pow 2).div (hasDerivAt_sqSum hγs) (hpos s hsIcc).ne'
    have hgs : g s = ((γ s).1 * (X (γ s)).2 - (γ s).2 * (X (γ s)).1) / sqSum (γ s) := by
      simp only [g, angVel, Set.projIcc_of_mem hab hsIcc]
    have hne : sqSum (γ s) ≠ 0 := (hpos s hsIcc).ne'
    have hzero : (↑2 * D s ^ (2 - 1) *
          (((X (γ s)).1 * Real.sin (θ s) + (γ s).1 * (Real.cos (θ s) * g s)) -
            ((X (γ s)).2 * Real.cos (θ s) + (γ s).2 * (-Real.sin (θ s) * g s))) * sqSum (γ s) -
          D s ^ 2 * (2 * ((γ s).1 * (X (γ s)).1 + (γ s).2 * (X (γ s)).2))) /
          sqSum (γ s) ^ 2 = 0 := by
      rw [hgs]; field_simp [hne]; dsimp [D, sqSum]; ring
    exact (hQ.congr_deriv hzero).hasDerivWithinAt
  have hQ_mono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) hQ_cont hQ_deriv
    (fun _ _ ↦ le_rfl)
  have hQ_anti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) hQ_cont hQ_deriv
    (fun _ _ ↦ le_rfl)
  have hQa : Q a = 0 := by
    have hDa : D a = 0 := by
      simp only [D, θ, polarAngle, intervalIntegral.integral_same, add_zero]; rw [hinit]; ring
    simp [Q, hDa]
  have hDt : D t = 0 := by
    have hQ_eq : Q t = Q a :=
      le_antisymm (hQ_anti ⟨le_rfl, hab⟩ ht ht.1) (hQ_mono ⟨le_rfl, hab⟩ ht ht.1)
    rw [hQa, div_eq_zero_iff] at hQ_eq
    exact sq_eq_zero_iff.mp (hQ_eq.resolve_right (hpos t ht).ne')
  let C : ℝ → ℝ := fun s ↦ (γ s).1 * Real.cos (θ s) + (γ s).2 * Real.sin (θ s)
  have hC_cont : ContinuousOn C (Icc a b) :=
    ((continuous_fst.comp_continuousOn hγ_cont).mul
      (Real.continuous_cos.comp_continuousOn hθ_cont.continuousOn)).add
      ((continuous_snd.comp_continuousOn hγ_cont).mul
      (Real.continuous_sin.comp_continuousOn hθ_cont.continuousOn))
  have hCa : 0 < C a := by
    simp only [C, θ, polarAngle, intervalIntegral.integral_same, add_zero]; rw [hinit]
    have hid : Real.sqrt (sqSum (γ a)) * Real.cos θ₀ * Real.cos θ₀ +
        Real.sqrt (sqSum (γ a)) * Real.sin θ₀ * Real.sin θ₀ =
        Real.sqrt (sqSum (γ a)) * (Real.cos θ₀ ^ 2 + Real.sin θ₀ ^ 2) := by ring
    rw [hid, Real.cos_sq_add_sin_sq, mul_one]; exact Real.sqrt_pos.mpr (hpos a ⟨le_rfl, hab⟩)
  have hC_pos : 0 < C t := by
    by_contra hle; push Not at hle
    obtain ⟨s, hs, hCs⟩ := intermediate_value_Icc' ht.1
      (hC_cont.mono (Icc_subset_Icc_right ht.2)) ⟨hle, hCa.le⟩
    have hQ_eq_s : Q s = Q a :=
      le_antisymm (hQ_anti ⟨le_rfl, hab⟩ ⟨hs.1, hs.2.trans ht.2⟩ hs.1)
        (hQ_mono ⟨le_rfl, hab⟩ ⟨hs.1, hs.2.trans ht.2⟩ hs.1)
    have hDs : D s = 0 := by
      rw [hQa, div_eq_zero_iff] at hQ_eq_s
      exact sq_eq_zero_iff.mp (hQ_eq_s.resolve_right (hpos s ⟨hs.1, hs.2.trans ht.2⟩).ne')
    have hCD : C s ^ 2 + D s ^ 2 = sqSum (γ s) := by
      dsimp [C, D, sqSum]; nlinarith [Real.cos_sq_add_sin_sq (θ s)]
    rw [hCs, hDs] at hCD; linarith [hpos s ⟨hs.1, hs.2.trans ht.2⟩]
  have hCDt : C t ^ 2 = sqSum (γ t) := by
    have hCD : C t ^ 2 + D t ^ 2 = sqSum (γ t) := by
      dsimp [C, D, sqSum]; nlinarith [Real.cos_sq_add_sin_sq (θ t)]
    rw [hDt] at hCD; linarith
  have hCt_eq : C t = Real.sqrt (sqSum (γ t)) := by rw [← hCDt, Real.sqrt_sq hC_pos.le]
  have hcs := Real.cos_sq_add_sin_sq (polarAngle X γ a b θ₀ hab t)
  dsimp [C, D, θ] at hCt_eq hDt
  refine Prod.ext ?_ ?_
  · linear_combination Real.cos (polarAngle X γ a b θ₀ hab t) * hCt_eq +
      Real.sin (polarAngle X γ a b θ₀ hab t) * hDt - (γ t).1 * hcs
  · linear_combination Real.sin (polarAngle X γ a b θ₀ hab t) * hCt_eq -
      Real.cos (polarAngle X γ a b θ₀ hab t) * hDt - (γ t).2 * hcs

private lemma polarAngle_le_sub {X : ℝ × ℝ → ℝ × ℝ} {γ : ℝ → ℝ × ℝ} {ω r₀ T θ₀ : ℝ}
    (hT : 0 ≤ T)
    (hθ_deriv : ∀ t, HasDerivAt (polarAngle X γ 0 T θ₀ hT)
      (angVel X γ (Set.projIcc 0 T hT t : ℝ)) t)
    (hX_ang : ∀ q ∈ closedBall (0 : ℝ × ℝ) r₀,
      q.1 * (X q).2 - q.2 * (X q).1 ≤ -(3 * ω / 4) * sqSum q)
    (htraj : ∀ t ∈ Icc 0 T, 0 < sqSum (γ t) ∧ ‖γ t‖ < r₀) :
    polarAngle X γ 0 T θ₀ hT T ≤ θ₀ - (3 * ω / 4) * T := by
  have hslope : AntitoneOn (fun t ↦ polarAngle X γ 0 T θ₀ hT t + (3 * ω / 4) * t) (Icc 0 T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) (by
      have hc : Continuous (polarAngle X γ 0 T θ₀ hT) :=
        continuous_iff_continuousAt.mpr fun t ↦ (hθ_deriv t).continuousAt
      fun_prop)
      (fun t _ ↦ ((hθ_deriv t).add ((hasDerivAt_id' t).const_mul (3 * ω / 4))).hasDerivWithinAt)
      fun t ht ↦ by
        rw [interior_Icc] at ht
        have htIcc := Ioo_subset_Icc_self ht
        simp only [Set.projIcc_of_mem hT htIcc, angVel]
        have hub : ((γ t).1 * (X (γ t)).2 - (γ t).2 * (X (γ t)).1) / sqSum (γ t) ≤
            -(3 * ω / 4) := by
          rw [div_le_iff₀ (htraj t htIcc).1]
          exact hX_ang (γ t) (mem_closedBall_zero_iff.mpr (htraj t htIcc).2.le)
        linarith
  have hle := hslope ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT
  simp only [polarAngle, intervalIntegral.integral_same, add_zero, mul_zero] at hle
  dsimp [polarAngle]; linarith

private lemma periodic_reflection_of_tau {X : ℝ × ℝ → ℝ × ℝ} {Ω : Set (ℝ × ℝ)} {r₀ T₀ τ₁ u₀ : ℝ}
    {K : NNReal} (hrev : IsReversibleOn planarFlipY X Ω) (hcbΩ : closedBall (0 : ℝ × ℝ) r₀ ⊆ Ω)
    (hLip : LipschitzWith K (X ∘ TauCeti.radialRetraction r₀))
    (hτ₁_pos : 0 < τ₁) (hτ₁_lt : τ₁ < T₀)
    (htraj : ∀ t ∈ Icc 0 T₀,
      ‖ODE.globalSolution (X ∘ TauCeti.radialRetraction r₀) hLip (u₀, 0) t‖ < r₀ ∧
      HasDerivAt (ODE.globalSolution (X ∘ TauCeti.radialRetraction r₀) hLip (u₀, 0))
        (X (ODE.globalSolution (X ∘ TauCeti.radialRetraction r₀) hLip (u₀, 0) t)) t)
    (hflip_τ₁ : planarFlipY (ODE.globalSolution (X ∘ TauCeti.radialRetraction r₀) hLip (u₀, 0) τ₁) =
      ODE.globalSolution (X ∘ TauCeti.radialRetraction r₀) hLip (u₀, 0) τ₁) :
    let γ := ODE.globalSolution (X ∘ TauCeti.radialRetraction r₀) hLip (u₀, 0)
    (∀ s ∈ Icc 0 τ₁, γ (τ₁ + s) = planarFlipY (γ (τ₁ - s))) ∧
      Function.Periodic γ (2 * τ₁) := by
  intro γ
  have hγ0 : γ 0 = (u₀, 0) := ODE.globalSolution_zero _ hLip (u₀, 0)
  have hγ_deriv_all : ∀ t, HasDerivAt γ (X (TauCeti.radialRetraction r₀ (γ t))) t :=
    ODE.hasDerivAt_globalSolution _ hLip (u₀, 0)
  have hrefl_half : ∀ s ∈ Icc 0 τ₁, γ (τ₁ + s) = planarFlipY (γ (τ₁ - s)) := by
    let φ₁ : ℝ → ℝ × ℝ := fun s ↦ γ (τ₁ + s)
    let φ₂ : ℝ → ℝ × ℝ := fun s ↦ planarFlipY (γ (τ₁ - s))
    have hφ₁ : ∀ s ∈ Ico 0 τ₁,
        HasDerivWithinAt φ₁ (X (TauCeti.radialRetraction r₀ (φ₁ s))) (Ici s) s := fun s _ ↦ by
      have h := (hγ_deriv_all (τ₁ + s)).scomp s ((hasDerivAt_id' s).const_add τ₁)
      simpa [φ₁, Function.comp_def] using h.hasDerivWithinAt
    have hφ₂ : ∀ s ∈ Ico 0 τ₁,
        HasDerivWithinAt φ₂ (X (TauCeti.radialRetraction r₀ (φ₂ s))) (Ici s) s := by
      intro s hs
      have hts : τ₁ - s ∈ Icc 0 T₀ := ⟨by linarith [hs.2], by linarith [hs.1, hτ₁_lt]⟩
      have hnorm := (htraj _ hts).1
      have hnorm_flip : ‖planarFlipY (γ (τ₁ - s))‖ < r₀ := by
        simpa [Prod.norm_def, planarFlipY_apply] using hnorm
      have hX_flip : -planarFlipY (X (γ (τ₁ - s))) =
          X (TauCeti.radialRetraction r₀ (planarFlipY (γ (τ₁ - s)))) := by
        rw [TauCeti.radialRetraction_of_norm_le hnorm_flip.le]
        exact (congrArg Neg.neg (isReversibleOn_iff.mp hrev (γ (τ₁ - s))
          (hcbΩ (mem_closedBall_zero_iff.mpr hnorm.le)))).trans (neg_neg _)
      have hγ_ts : HasDerivAt γ (X (γ (τ₁ - s))) (τ₁ - s) := (htraj _ hts).2
      have hsub : HasDerivAt (fun r ↦ γ (τ₁ - r)) (-X (γ (τ₁ - s))) s := by
        have h := hγ_ts.scomp s ((hasDerivAt_const s τ₁).sub (hasDerivAt_id' s))
        simpa [Function.comp_def] using h
      have hlin := planarFlipY.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s hsub
      change HasDerivAt φ₂ (planarFlipY (-X (γ (τ₁ - s)))) s at hlin
      rw [map_neg, hX_flip] at hlin; exact hlin.hasDerivWithinAt
    have hγ_cont := ODE.continuous_globalSolution_apply
      (X ∘ TauCeti.radialRetraction r₀) hLip (u₀, 0)
    have hφ₁_cont : ContinuousOn φ₁ (Icc 0 τ₁) :=
      (hγ_cont.comp (continuous_const.add continuous_id)).continuousOn
    have hφ₂_cont : ContinuousOn φ₂ (Icc 0 τ₁) :=
      (planarFlipY.toContinuousLinearMap.continuous.comp
        (hγ_cont.comp (continuous_const.sub continuous_id))).continuousOn
    exact ODE_solution_unique (fun _ ↦ hLip) hφ₁_cont hφ₁ hφ₂_cont hφ₂ (by
      dsimp [φ₁, φ₂]; rw [add_zero, sub_zero]; exact hflip_τ₁.symm)
  have h2τ₁ : γ (2 * τ₁) = (u₀, 0) := by
    have h := hrefl_half τ₁ ⟨hτ₁_pos.le, le_rfl⟩
    rw [show τ₁ + τ₁ = 2 * τ₁ by ring, sub_self, hγ0] at h
    rw [h]; simp [planarFlipY_apply]
  have hper : Function.Periodic γ (2 * τ₁) := by
    have hshift_deriv : ∀ t, HasDerivAt (fun s ↦ γ (s + 2 * τ₁))
        (X (TauCeti.radialRetraction r₀ (γ (t + 2 * τ₁)))) t := fun t ↦ by
      have h := (hγ_deriv_all (t + 2 * τ₁)).scomp t ((hasDerivAt_id' t).add_const (2 * τ₁))
      simpa [Function.comp_def] using h
    have heq := ODE.eq_globalSolution (X ∘ TauCeti.radialRetraction r₀) hLip hshift_deriv
    change (fun s ↦ γ (s + 2 * τ₁)) = ODE.globalSolution (X ∘ TauCeti.radialRetraction r₀) hLip
      (γ (0 + 2 * τ₁)) at heq
    rw [zero_add, h2τ₁] at heq; exact fun t ↦ congrFun heq t
  exact ⟨hrefl_half, hper⟩

private lemma periodic_orbit_of_pos_axis {X : ℝ × ℝ → ℝ × ℝ} {Ω : Set (ℝ × ℝ)} {ω r₀ : ℝ}
    {K : NNReal} (hr₀ : 0 < r₀) (hω : 0 < ω)
    (hX_cont : ContinuousOn X (closedBall (0 : ℝ × ℝ) r₀))
    (hX_rad : ∀ q ∈ closedBall (0 : ℝ × ℝ) r₀,
      |q.1 * (X q).1 + q.2 * (X q).2| ≤ (ω / 4) * sqSum q ∧
        q.1 * (X q).2 - q.2 * (X q).1 ≤ -(3 * ω / 4) * sqSum q)
    (hrev : IsReversibleOn planarFlipY X Ω) (hcbΩ : closedBall (0 : ℝ × ℝ) r₀ ⊆ Ω)
    (hLip : LipschitzWith K (X ∘ TauCeti.radialRetraction r₀))
    {u₀ : ℝ} (hu₀_pos : 0 < u₀) (hu₀_lt : u₀ < r₀ * Real.exp (-Real.pi)) :
    let γ := ODE.globalSolution (X ∘ TauCeti.radialRetraction r₀) hLip (u₀, 0)
    ∃ τ₁ > 0, Function.Periodic γ (2 * τ₁) ∧
      (∀ t, sqSum (γ t) < r₀ ^ 2 ∧ ‖γ t‖ < r₀ ∧ 0 < sqSum (γ t) ∧ HasDerivAt γ (X (γ t)) t) ∧
      ∫ s in (0 : ℝ)..(2 * τ₁), angVel X γ s = -2 * Real.pi := by
  intro γ
  let T₀ := 3 * Real.pi / (2 * ω)
  have hT₀_pos : 0 < T₀ := by positivity
  have hbound : sqSum (u₀, (0 : ℝ)) * Real.exp ((ω / 2) * T₀) < r₀ ^ 2 := by
    rw [show sqSum (u₀, (0 : ℝ)) = u₀ ^ 2 by simp [sqSum]]
    have hu2 : u₀ ^ 2 < r₀ ^ 2 * Real.exp (-2 * Real.pi) := by
      rw [show r₀ ^ 2 * Real.exp (-2 * Real.pi) = (r₀ * Real.exp (-Real.pi)) ^ 2 by
        rw [mul_pow, ← Real.exp_natCast_mul]; ring_nf]
      nlinarith [hu₀_pos, hu₀_lt, mul_pos hr₀ (Real.exp_pos (-Real.pi))]
    have hexp_eq : Real.exp (-2 * Real.pi) * Real.exp ((ω / 2) * T₀) =
        Real.exp (-(5 * Real.pi / 4)) := by
      rw [← Real.exp_add]; congr 1; dsimp [T₀]; field_simp; ring
    have hlt1 : Real.exp (-(5 * Real.pi / 4)) < 1 :=
      Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos])
    have hmul : (r₀ ^ 2 * Real.exp (-2 * Real.pi)) * Real.exp ((ω / 2) * T₀) < r₀ ^ 2 := by
      rw [mul_assoc, hexp_eq]; nlinarith [sq_pos_of_pos hr₀]
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hu2 (Real.exp_pos _)) hmul.le
  have htraj := sqSum_trajectory_bounds hr₀ hω (fun q hq ↦ (hX_rad q hq).1) hLip
    (by simp [sqSum, sq_pos_of_pos hu₀_pos]) hT₀_pos.le hbound
  have hγ0 : γ 0 = (u₀, 0) := ODE.globalSolution_zero _ hLip (u₀, 0)
  have hγ_cont : Continuous γ := ODE.continuous_globalSolution_apply _ hLip (u₀, 0)
  have hinit : γ 0 = (Real.sqrt (sqSum (γ 0)) * Real.cos 0,
      Real.sqrt (sqSum (γ 0)) * Real.sin 0) := by
    rw [hγ0]; simp [sqSum, Real.sqrt_sq hu₀_pos.le]
  obtain ⟨hθ_cont, hθ_deriv, hγ_pol⟩ := polarAngle_integral_eq (X := X) (γ := γ) hT₀_pos.le
    hγ_cont.continuousOn (hX_cont.mono (image_subset_iff.mpr fun t ht ↦
      mem_closedBall_zero_iff.mpr (htraj t ht).2.2.2.2.1.le))
    (fun t ht ↦ (htraj t ht).2.2.2.1) (fun t ht ↦ (htraj t ht).2.2.2.2.2) hinit
  have hθT₀ : polarAngle X γ 0 T₀ 0 hT₀_pos.le T₀ < -Real.pi := by
    have hle := polarAngle_le_sub hT₀_pos.le hθ_deriv (fun q hq ↦ (hX_rad q hq).2)
      fun t ht ↦ ⟨(htraj t ht).2.2.2.1, (htraj t ht).2.2.2.2.1⟩
    have hval : (3 * ω / 4) * T₀ = 9 * Real.pi / 8 := by dsimp [T₀]; field_simp; ring
    linarith [Real.pi_pos]
  have hθ0 : polarAngle X γ 0 T₀ 0 hT₀_pos.le 0 = 0 := by simp [polarAngle]
  obtain ⟨τ₁, hτ₁_Icc, hτ₁_eq⟩ := intermediate_value_Icc' hT₀_pos.le hθ_cont.continuousOn
    ⟨hθT₀.le, by linarith [Real.pi_pos, hθ0]⟩
  have hτ₁_pos : 0 < τ₁ := hτ₁_Icc.1.lt_of_ne' fun h0 ↦ by
    rw [h0, hθ0] at hτ₁_eq; linarith [Real.pi_pos]
  have hτ₁_lt : τ₁ < T₀ := hτ₁_Icc.2.lt_of_ne fun hT ↦ by rw [hT] at hτ₁_eq; linarith
  have hflip_τ₁ : planarFlipY (γ τ₁) = γ τ₁ := by
    rw [hγ_pol τ₁ hτ₁_Icc, hτ₁_eq]; simp [Real.cos_neg, Real.sin_neg]
  obtain ⟨hrefl_half, hper⟩ := periodic_reflection_of_tau hrev hcbΩ hLip hτ₁_pos hτ₁_lt
    (fun t ht ↦ ⟨(htraj t ht).2.2.2.2.1, (htraj t ht).2.2.2.2.2⟩) hflip_τ₁
  change ∀ s ∈ Icc 0 τ₁, γ (τ₁ + s) = planarFlipY (γ (τ₁ - s)) at hrefl_half
  change Function.Periodic γ (2 * τ₁) at hper
  have hγ_deriv_all : ∀ t, HasDerivAt γ (X (TauCeti.radialRetraction r₀ (γ t))) t :=
    ODE.hasDerivAt_globalSolution _ hLip (u₀, 0)
  have hperiod_bounds : ∀ t ∈ Icc 0 (2 * τ₁),
      sqSum (γ t) < r₀ ^ 2 ∧ ‖γ t‖ < r₀ ∧ 0 < sqSum (γ t) := fun t ht ↦ by
    rcases le_total t τ₁ with hle | _
    · have ht0 : t ∈ Icc 0 T₀ := ⟨ht.1, hle.trans hτ₁_lt.le⟩
      exact ⟨(htraj t ht0).2.2.1, (htraj t ht0).2.2.2.2.1, (htraj t ht0).2.2.2.1⟩
    · have hts : 2 * τ₁ - t ∈ Icc 0 T₀ := ⟨by linarith [ht.2], by linarith [hτ₁_lt]⟩
      have hfl := hrefl_half (t - τ₁) ⟨by linarith, by linarith [ht.2]⟩
      rw [show τ₁ + (t - τ₁) = t by ring, show τ₁ - (t - τ₁) = 2 * τ₁ - t by ring] at hfl
      rw [hfl, show ‖planarFlipY (γ (2 * τ₁ - t))‖ = ‖γ (2 * τ₁ - t)‖ by
        simp [Prod.norm_def, planarFlipY_apply], sqSum_planarFlipY]
      exact ⟨(htraj _ hts).2.2.1, (htraj _ hts).2.2.2.2.1, (htraj _ hts).2.2.2.1⟩
  have h2τ₁_pos : 0 < 2 * τ₁ := by positivity
  have hall_bounds : ∀ t,
      sqSum (γ t) < r₀ ^ 2 ∧ ‖γ t‖ < r₀ ∧ 0 < sqSum (γ t) ∧ HasDerivAt γ (X (γ t)) t := fun t ↦ by
    obtain ⟨s, hs, hγeq⟩ := periodic_exists_mem_Icc h2τ₁_pos hper t
    have hsb := hperiod_bounds s hs
    have hret : TauCeti.radialRetraction r₀ (γ t) = γ t :=
      TauCeti.radialRetraction_of_norm_le (hγeq ▸ hsb.2.1).le
    refine ⟨hγeq ▸ hsb.1, hγeq ▸ hsb.2.1, hγeq ▸ hsb.2.2, ?_⟩
    have h := hγ_deriv_all t; rwa [hret] at h
  have hang_cont := continuous_angVel hX_cont hγ_cont fun t ↦
    ⟨(hall_bounds t).2.1.le, (hall_bounds t).2.2.1⟩
  have hint_half1 : ∫ s in (0 : ℝ)..τ₁, angVel X γ s = -Real.pi := by
    have heq : ∫ s in (0 : ℝ)..τ₁, angVel X γ s =
        ∫ s in (0 : ℝ)..τ₁, angVel X γ (Set.projIcc 0 T₀ hT₀_pos.le s : ℝ) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le hτ₁_pos.le] at hs
        simp [Set.projIcc_of_mem hT₀_pos.le ⟨hs.1, hs.2.trans hτ₁_lt.le⟩]
    rw [heq]; simpa [polarAngle] using hτ₁_eq
  have hint_half2 : ∫ s in τ₁..(2 * τ₁), angVel X γ s = -Real.pi := by
    have h1 : ∫ s in τ₁..(2 * τ₁), angVel X γ s = ∫ s in (0 : ℝ)..τ₁, angVel X γ (τ₁ + s) := by
      rw [show 2 * τ₁ = τ₁ + τ₁ by ring,
        intervalIntegral.integral_comp_add_left (fun s ↦ angVel X γ s) τ₁]; simp
    have h2 : ∫ s in (0 : ℝ)..τ₁, angVel X γ (τ₁ + s) =
        ∫ s in (0 : ℝ)..τ₁, angVel X γ (τ₁ - s) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hτ₁_pos.le] at hs
      have hnorm := (htraj (τ₁ - s) ⟨by linarith [hs.2], by linarith [hs.1, hτ₁_lt]⟩).2.2.2.2.1
      have hrev_pt := isReversibleOn_iff.mp hrev (γ (τ₁ - s))
        (hcbΩ (mem_closedBall_zero_iff.mpr hnorm.le))
      have hXfl : X (planarFlipY (γ (τ₁ - s))) = -planarFlipY (X (γ (τ₁ - s))) :=
        (neg_neg _).symm.trans (congrArg Neg.neg hrev_pt).symm
      rw [angVel, angVel, hrefl_half s hs, hXfl, sqSum_planarFlipY]
      simp only [planarFlipY_apply, Prod.fst_neg, Prod.snd_neg]; ring
    have h3 : ∫ s in (0 : ℝ)..τ₁, angVel X γ (τ₁ - s) = ∫ s in (0 : ℝ)..τ₁, angVel X γ s := by
      rw [intervalIntegral.integral_comp_sub_left (fun s ↦ angVel X γ s) τ₁]; simp
    rw [h1, h2, h3, hint_half1]
  have hint_full : ∫ s in (0 : ℝ)..(2 * τ₁), angVel X γ s = -2 * Real.pi := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hang_cont.intervalIntegrable 0 τ₁) (hang_cont.intervalIntegrable τ₁ (2 * τ₁)),
      hint_half1, hint_half2]; ring
  exact ⟨τ₁, hτ₁_pos, hper, hall_bounds, hint_full⟩

private lemma filledHull_of_polar_graph {γ : ℝ → ℝ × ℝ} {r₀ r_min : ℝ}
    (hr₀ : 0 < r₀) (hr_min : 0 < r_min)
    (tOfAngle : ℝ → ℝ) (ρ : ℝ → ℝ)
    (hρ_cont : Continuous ρ) (hρ_per : Function.Periodic ρ (2 * Real.pi))
    (hr_min_le : ∀ α, r_min ≤ ρ α) (hρ_lt : ∀ α, ρ α < r₀)
    (hγ_eq : ∀ α, γ (tOfAngle α) = (ρ α * Real.cos α, ρ α * Real.sin α)) :
    (0, 0) ∈ TauCeti.filledHull (Set.range γ) := by
  let ρLift : Real.Angle → ℝ := hρ_per.lift
  have hρLift_cont : Continuous ρLift := by
    dsimp [ρLift, Function.Periodic.lift]; exact hρ_cont.quotient_liftOn' _
  let polarNorm : ℝ × ℝ → ℝ := fun w ↦ Real.sqrt (sqSum w)
  let polarBound : ℝ × ℝ → ℝ := fun w ↦ ρLift (Complex.arg (w.1 + w.2 * Complex.I))
  have hpolarBound_contAt : ∀ {w : ℝ × ℝ}, w ≠ (0, 0) → ContinuousAt polarBound w := fun {w} hw ↦ by
    have hwC : (w.1 : ℂ) + (w.2 : ℂ) * Complex.I ≠ 0 := fun h0 ↦
      hw (Prod.ext (by simpa using congrArg Complex.re h0) (by simpa using congrArg Complex.im h0))
    have harg := (Complex.continuousAt_arg_coe_angle hwC).comp
      (f := fun z : ℝ × ℝ ↦ (z.1 : ℂ) + (z.2 : ℂ) * Complex.I)
      (Continuous.continuousAt (by fun_prop))
    exact hρLift_cont.continuousAt.comp harg
  have hpolarBound_ge : ∀ w, r_min ≤ polarBound w := fun w ↦ by
    dsimp [polarBound, ρLift]
    induction h : (Complex.arg (w.1 + w.2 * Complex.I) : Real.Angle) using Real.Angle.induction_on
    case _ α => exact hr_min_le α
  let D : Set (ℝ × ℝ) := {w : ℝ × ℝ | w = (0, 0) ∨ polarNorm w < polarBound w}
  have hD_zero : (0, 0) ∈ D := Or.inl rfl
  have hD_sub : D ⊆ closedBall (0 : ℝ × ℝ) r₀ := fun w hw ↦ by
    rw [mem_closedBall_zero_iff]
    rcases hw with rfl | hlt
    · simp [hr₀.le]
    · have hbd : polarBound w < r₀ := by
        dsimp [polarBound, ρLift]
        induction h : (Complex.arg (w.1 + w.2 * Complex.I) : Real.Angle)
          using Real.Angle.induction_on
        case _ α => exact hρ_lt α
      exact (norm_le_sqrt_sqSum w).trans (hlt.trans hbd).le
  have hD_open : IsOpen D := by
    rw [isOpen_iff_mem_nhds]; intro w hw
    rcases eq_or_ne w (0, 0) with rfl | hw0
    · refine Filter.mem_of_superset (Metric.ball_mem_nhds (0, 0) (by positivity : 0 < r_min / 2))
        fun z hz ↦ Or.inr ?_
      rw [← Prod.zero_eq_mk, mem_ball_zero_iff] at hz
      have hsq : sqSum z < r_min ^ 2 := by
        have hle := sqSum_le_two_mul_norm_sq z; have := norm_nonneg z; nlinarith [sq_nonneg r_min]
      exact ((Real.sqrt_lt' hr_min).mpr hsq).trans_le (hpolarBound_ge z)
    · have hlt := hw.resolve_left hw0
      have hcont : ContinuousAt (fun z ↦ polarBound z - polarNorm z) w :=
        (hpolarBound_contAt hw0).sub (by unfold polarNorm sqSum; fun_prop)
      exact (hcont.eventually (lt_mem_nhds (sub_pos.mpr hlt))).mono fun z hz ↦
        Or.inr (sub_pos.mp hz)
  have hD_fr : frontier D ⊆ Set.range γ := fun w hw ↦ by
    rw [frontier, hD_open.interior_eq] at hw
    have hw0 : w ≠ (0, 0) := fun h0 ↦ hw.2 (h0 ▸ hD_zero)
    have hle_D : ∀ z ∈ D, polarNorm z ≤ polarBound z := fun z hz ↦ by
      rcases hz with rfl | hlt
      · simpa [polarNorm, sqSum] using hr_min.le.trans (hpolarBound_ge (0, 0))
      · exact hlt.le
    have hle_w : polarNorm w ≤ polarBound w := by
      have : NeBot (𝓝[D] w) := mem_closure_iff_nhdsWithin_neBot.mp hw.1
      exact le_of_tendsto_of_tendsto
        ((by unfold polarNorm sqSum; fun_prop : Continuous polarNorm).continuousAt.mono_left
          nhdsWithin_le_nhds)
        ((hpolarBound_contAt hw0).mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall hle_D)
    have hge_w : polarBound w ≤ polarNorm w := by
      by_contra hlt; push Not at hlt; exact hw.2 (Or.inr hlt)
    let α := Complex.arg (w.1 + w.2 * Complex.I)
    have heq_bd : ρ α = polarNorm w := (le_antisymm hle_w hge_w).symm
    exact ⟨tOfAngle α, by rw [hγ_eq α, heq_bd]; exact (polar_coords_arg w).symm⟩
  exact TauCeti.subset_filledHull_of_frontier_subset (isBounded_closedBall.subset hD_sub)
    hD_fr hD_zero

private lemma isPeriodicOrbitSurrounding_of_periodic_skew {X : ℝ × ℝ → ℝ × ℝ} {γ : ℝ → ℝ × ℝ}
    {ω r₀ T u₀ : ℝ} (hr₀ : 0 < r₀) (hω : 0 < ω) (hT : 0 < T) (hu₀ : 0 < u₀)
    (hX_cont : ContinuousOn X (closedBall (0 : ℝ × ℝ) r₀))
    (hX_ang : ∀ q ∈ closedBall (0 : ℝ × ℝ) r₀,
      q.1 * (X q).2 - q.2 * (X q).1 ≤ -(3 * ω / 4) * sqSum q)
    (hγ0 : γ 0 = (u₀, 0)) (hper : Function.Periodic γ T)
    (hall : ∀ t, sqSum (γ t) < r₀ ^ 2 ∧ ‖γ t‖ < r₀ ∧ 0 < sqSum (γ t) ∧ HasDerivAt γ (X (γ t)) t)
    (hint_full : ∫ s in (0 : ℝ)..T, angVel X γ s = -2 * Real.pi) :
    IsPeriodicOrbitSurrounding (0, 0) γ := by
  refine ⟨⟨T, hT, hper⟩, ?_, fun ⟨t, ht⟩ ↦ ?_⟩
  swap
  · have hpos := (hall t).2.2.1; rw [ht] at hpos; simp [sqSum] at hpos
  have hγ_cont := continuous_iff_continuousAt.mpr fun t ↦ (hall t).2.2.2.continuousAt
  have hg_cont := continuous_angVel hX_cont hγ_cont fun t ↦ ⟨(hall t).2.1.le, (hall t).2.2.1⟩
  let θ : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, angVel X γ s
  have hθ_deriv : ∀ t, HasDerivAt θ (angVel X γ t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable _ _)
      (hg_cont.stronglyMeasurableAtFilter _ _) hg_cont.continuousAt
  have hθ_cont := continuous_iff_continuousAt.mpr fun t ↦ (hθ_deriv t).continuousAt
  have hθ_anti : StrictAnti θ := strictAnti_of_hasDerivAt_neg hθ_deriv fun t ↦ by
    have hle : angVel X γ t ≤ -(3 * ω / 4) := by
      dsimp [angVel]; rw [div_le_iff₀ (hall t).2.2.1]
      exact hX_ang (γ t) (mem_closedBall_zero_iff.mpr (hall t).2.1.le)
    linarith
  have hθ_add_T : ∀ t, θ (t + T) = θ t - 2 * Real.pi := fun t ↦ by
    let F : ℝ → ℝ := fun u ↦ θ (u + T) - θ u
    have hd : ∀ s, HasDerivAt F 0 s := fun s ↦ by
      have hs := ((hθ_deriv (s + T)).scomp s ((hasDerivAt_id' s).add_const T)).sub (hθ_deriv s)
      have hang_per : angVel X γ (s + T) = angVel X γ s := by simp [angVel, hper s]
      convert hs using 1
      · funext u; simp [F]
      · simp [hang_per]
    have hmono := monotone_of_hasDerivAt_nonneg hd (fun _ ↦ le_rfl)
    have hanti := antitone_of_hasDerivAt_nonpos hd (fun _ ↦ le_rfl)
    have hconst : F t = F 0 := by
      rcases le_total 0 t with ht | ht
      · exact le_antisymm (hanti ht) (hmono ht)
      · exact le_antisymm (hmono ht) (hanti ht)
    have h0 : F 0 = -2 * Real.pi := by simp [F, θ, hint_full]
    dsimp [F] at hconst; linarith
  have hθ_add_int : ∀ (t : ℝ) (k : ℤ), θ (t + k * T) = θ t - k * (2 * Real.pi) := fun t k ↦ by
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih =>
      have h := hθ_add_T (t + (n : ℝ) * T)
      have h1 : t + ((n + 1 : ℤ) : ℝ) * T = t + (n : ℝ) * T + T := by push_cast; ring
      have h2 : θ (t + (n : ℝ) * T) = θ t - (n : ℝ) * (2 * Real.pi) := by simpa using ih
      rw [h1, h, h2]; push_cast; ring
    | pred n ih =>
      have h := hθ_add_T (t + ((-(n : ℤ) - 1 : ℤ) : ℝ) * T)
      rw [show t + ((-(n : ℤ) - 1 : ℤ) : ℝ) * T + T = t + (-(n : ℤ) : ℝ) * T by
        push_cast; ring] at h
      push_cast at h ih ⊢; linarith
  have hθ_surj : Function.Surjective θ := fun α ↦ by
    obtain ⟨k, hk⟩ := exists_int_gt (|α| / (2 * Real.pi))
    have hmul : |α| < k * (2 * Real.pi) := (div_lt_iff₀ Real.two_pi_pos).mp hk
    have h0 : θ 0 = 0 := by simp [θ]
    have hlo : θ (k * T) ≤ α := by
      have h := hθ_add_int 0 k; rw [zero_add, h0] at h; rw [h]; linarith [neg_abs_le α]
    have hhi : α ≤ θ ((-k : ℤ) * T) := by
      have h := hθ_add_int 0 (-k); rw [zero_add, h0] at h
      have h' : α ≤ 0 - ((-k : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; linarith [le_abs_self α]
      exact h'.trans_eq h.symm
    have hkle : ((-k : ℤ) : ℝ) * T ≤ (k : ℝ) * T :=
      mul_le_mul_of_nonneg_right
        (by push_cast; linarith [div_nonneg (abs_nonneg α) Real.two_pi_pos.le]) hT.le
    obtain ⟨t, _, ht⟩ := intermediate_value_Icc' hkle hθ_cont.continuousOn ⟨hlo, hhi⟩
    exact ⟨t, ht⟩
  have hθ_pol_nonneg : ∀ t, 0 ≤ t →
      γ t = (Real.sqrt (sqSum (γ t)) * Real.cos (θ t),
        Real.sqrt (sqSum (γ t)) * Real.sin (θ t)) := fun t ht ↦ by
    have hinit : γ 0 = (Real.sqrt (sqSum (γ 0)) * Real.cos 0,
        Real.sqrt (sqSum (γ 0)) * Real.sin 0) := by
      rw [hγ0]; simp [sqSum, Real.sqrt_sq hu₀.le]
    have hpol := polarAngle_integral_eq (X := X) (γ := γ) ht hγ_cont.continuousOn
      (hX_cont.mono (image_subset_iff.mpr fun s _ ↦ mem_closedBall_zero_iff.mpr (hall s).2.1.le))
      (fun s _ ↦ (hall s).2.2.1) (fun s _ ↦ (hall s).2.2.2) hinit
    have heq : polarAngle X γ 0 t 0 ht t = θ t := by
      simp only [polarAngle, zero_add]
      exact intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le ht] at hs; simp [Set.projIcc_of_mem ht hs]
    rw [← heq]; exact hpol.2.2 t ⟨ht, le_rfl⟩
  let e : ℝ ≃ ℝ := Equiv.ofBijective θ ⟨hθ_anti.injective, hθ_surj⟩
  let tOfAngle := e.symm
  have htOfAngle_eq : ∀ α, θ (tOfAngle α) = α := fun α ↦ e.apply_symm_apply α
  have htOfAngle_anti : StrictAnti tOfAngle := fun _ _ hlt ↦ by
    by_contra hle; push Not at hle
    exact hlt.not_ge (by simpa [htOfAngle_eq] using hθ_anti.antitone hle)
  have htOfAngle_cont : Continuous tOfAngle := by
    have hmono : Monotone (fun α ↦ -tOfAngle α) :=
      fun _ _ h ↦ neg_le_neg (htOfAngle_anti.antitone h)
    have hsurj : Function.Surjective (fun α ↦ -tOfAngle α) := fun y ↦ ⟨θ (-y), by
      have h : tOfAngle (θ (-y)) = -y := e.symm_apply_apply (-y); linarith⟩
    simpa using (hmono.continuous_of_surjective hsurj).neg
  let ρ : ℝ → ℝ := fun α ↦ Real.sqrt (sqSum (γ (tOfAngle α)))
  have hρ_cont : Continuous ρ := Continuous.sqrt
    (((continuous_fst.comp (hγ_cont.comp htOfAngle_cont)).pow 2).add
      ((continuous_snd.comp (hγ_cont.comp htOfAngle_cont)).pow 2))
  have hρ_per : Function.Periodic ρ (2 * Real.pi) := fun α ↦ by
    have hθ_eq : θ (tOfAngle (α + 2 * Real.pi) + T) = θ (tOfAngle α) := by
      rw [hθ_add_T, htOfAngle_eq, htOfAngle_eq]; ring
    have ht_eq : tOfAngle (α + 2 * Real.pi) = tOfAngle α - T :=
      by linarith [hθ_anti.injective hθ_eq]
    have hγ_eq : γ (tOfAngle (α + 2 * Real.pi)) = γ (tOfAngle α) := by
      have h := hper (tOfAngle α - T); rw [sub_add_cancel] at h; rw [ht_eq]; exact h.symm
    simp [ρ, hγ_eq]
  obtain ⟨s_min, _, hs_min⟩ := isCompact_Icc.exists_isMinOn ⟨(0 : ℝ), le_rfl, hT.le⟩
    (show ContinuousOn (fun s ↦ Real.sqrt (sqSum (γ s))) (Icc 0 T) from
      (Continuous.sqrt (((continuous_fst.comp hγ_cont).pow 2).add
        ((continuous_snd.comp hγ_cont).pow 2))).continuousOn)
  let r_min := Real.sqrt (sqSum (γ s_min))
  have hr_min_le : ∀ α, r_min ≤ ρ α := fun α ↦ by
    obtain ⟨s, hs, hγeq⟩ := periodic_exists_mem_Icc hT hper (tOfAngle α)
    change r_min ≤ Real.sqrt (sqSum (γ (tOfAngle α))); rw [hγeq]; exact hs_min hs
  have hγ_polar : ∀ α, γ (tOfAngle α) = (ρ α * Real.cos α, ρ α * Real.sin α) := fun α ↦ by
    let t := tOfAngle α; let k := ⌊t / T⌋; let s := t - k * T
    have hs0 : 0 ≤ s := sub_nonneg.mpr ((le_div_iff₀ hT).mp (Int.floor_le (t / T)))
    have hteq : t = s + k * T := by dsimp [s]; ring
    have hγeq : γ t = γ s := by rw [hteq]; exact hper.int_mul k s
    have hsq_eq : sqSum (γ t) = sqSum (γ s) := congrArg sqSum hγeq
    have hθeq : θ s = α + k * (2 * Real.pi) := by
      have h := hθ_add_int s k; rw [← hteq, show t = tOfAngle α from rfl, htOfAngle_eq] at h
      linarith
    calc γ (tOfAngle α) = γ s := hγeq
      _ = (Real.sqrt (sqSum (γ s)) * Real.cos (θ s),
            Real.sqrt (sqSum (γ s)) * Real.sin (θ s)) := hθ_pol_nonneg s hs0
      _ = (ρ α * Real.cos α, ρ α * Real.sin α) := by
          rw [← hsq_eq, hθeq, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
  exact filledHull_of_polar_graph hr₀ (Real.sqrt_pos.mpr (hall s_min).2.2.1) tOfAngle ρ
    hρ_cont hρ_per hr_min_le (fun α ↦ (Real.sqrt_lt' hr₀).mpr (hall (tOfAngle α)).1) hγ_polar

/-- Center theorem for `C¹` `planarFlipY`-reversible planar vector fields in skew-symmetric
normal form `DX(0, 0)(u, v) = (ω * v, -ω * u)` with `0 < ω`. -/
theorem isNonDegeneratePlanarCenter_skew_planarFlipY {X : ℝ × ℝ → ℝ × ℝ} {Ω : Set (ℝ × ℝ)}
    {ω : ℝ} (hΩ : IsOpen Ω) (h0Ω : (0, 0) ∈ Ω) (hX : ContDiffOn ℝ 1 X Ω)
    (hX0 : X (0, 0) = 0) (hω : 0 < ω)
    (hfderiv : ∀ q, fderiv ℝ X (0, 0) q = (ω * q.2, -ω * q.1))
    (hrev : IsReversibleOn planarFlipY X Ω) :
    IsNonDegeneratePlanarCenter X Ω (0, 0) := by
  obtain ⟨r₀, hr₀, hcbΩ, hX_rad⟩ := exists_skew_sector_radius hΩ h0Ω hX hX0 hω hfderiv
  obtain ⟨K, hLip_on⟩ := (hX.mono hcbΩ).exists_lipschitzOnWith one_ne_zero
    (convex_closedBall _ _) (isCompact_closedBall _ _)
  have hLip := hLip_on.comp_radialRetraction hr₀.le
  have hX_cont := (hX.mono hcbΩ).continuousOn
  let r₂ := r₀ * Real.exp (-2 * Real.pi)
  have hr₂_pos : 0 < r₂ := by positivity
  let V : Set (ℝ × ℝ) := Metric.ball (0, 0) (r₂ / 2)
  have hV_sub : V ⊆ Ω := fun q hq ↦ hcbΩ <| mem_closedBall_zero_iff.mpr <| by
    have hq_norm : ‖q‖ < r₂ / 2 := by simpa [V, ← Prod.zero_eq_mk, mem_ball_zero_iff] using hq
    have hexp1 : Real.exp (-2 * Real.pi) < 1 := Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos])
    nlinarith [norm_nonneg q]
  refine ⟨⟨h0Ω, hX0, V, hV_sub, isOpen_ball, mem_ball_self (by positivity), fun q hq ↦ ?_⟩,
    hX0, ?_⟩
  · have hq_ball : ‖q‖ < r₂ / 2 := by simpa [V, ← Prod.zero_eq_mk, mem_ball_zero_iff] using hq.1
    have hq_pos := sqSum_pos_of_ne hq.2
    have hq_lt : sqSum q < r₂ ^ 2 := by
      have := sqSum_le_two_mul_norm_sq q; nlinarith [norm_nonneg q]
    let T₁ := 3 * Real.pi / ω; have hT₁_pos : 0 < T₁ := by positivity
    let r₁ := r₀ * Real.exp (-Real.pi)
    have hbound1 : sqSum q * Real.exp ((ω / 2) * T₁) < r₁ ^ 2 := by
      have hr2_sq : r₂ ^ 2 = r₀ ^ 2 * Real.exp (-4 * Real.pi) := by
        dsimp [r₂]; rw [mul_pow, ← Real.exp_natCast_mul]; ring_nf
      have hr1_sq : r₁ ^ 2 = r₀ ^ 2 * Real.exp (-2 * Real.pi) := by
        dsimp [r₁]; rw [mul_pow, ← Real.exp_natCast_mul]; ring_nf
      have hexp_eq : Real.exp (-4 * Real.pi) * Real.exp ((ω / 2) * T₁) =
          Real.exp (-(5 * Real.pi / 2)) := by
        rw [← Real.exp_add]; congr 1; dsimp [T₁]; field_simp; ring
      have hlt_exp := Real.exp_lt_exp.mpr
        (by linarith [Real.pi_pos] : -(5 * Real.pi / 2) < -2 * Real.pi)
      have h1 : sqSum q * Real.exp ((ω / 2) * T₁) <
          (r₀ ^ 2 * Real.exp (-4 * Real.pi)) * Real.exp ((ω / 2) * T₁) := by
        rw [← hr2_sq]; exact mul_lt_mul_of_pos_right hq_lt (Real.exp_pos _)
      rw [mul_assoc, hexp_eq] at h1; rw [hr1_sq]
      exact h1.trans (mul_lt_mul_of_pos_left hlt_exp (sq_pos_of_pos hr₀))
    have hbound0 : sqSum q * Real.exp ((ω / 2) * T₁) < r₀ ^ 2 := by
      have hexp1 := Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos] : -Real.pi < 0)
      have hexp2 : Real.exp (-Real.pi) ^ 2 < 1 := by nlinarith [Real.exp_pos (-Real.pi)]
      exact hbound1.trans (by dsimp [r₁]; rw [mul_pow]; nlinarith [sq_pos_of_pos hr₀])
    have htraj := sqSum_trajectory_bounds hr₀ hω (fun z hz ↦ (hX_rad z hz).1) hLip
      hq_pos hT₁_pos.le hbound0
    let γq := ODE.globalSolution (X ∘ TauCeti.radialRetraction r₀) hLip q
    have hγq0 : γq 0 = q := ODE.globalSolution_zero _ hLip q
    have hγq_cont : Continuous γq := ODE.continuous_globalSolution_apply _ hLip q
    have hγq_deriv : ∀ t, HasDerivAt γq (X (TauCeti.radialRetraction r₀ (γq t))) t :=
      ODE.hasDerivAt_globalSolution _ hLip q
    let α₀ := Complex.arg ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I)
    have hinit_q : γq 0 = (Real.sqrt (sqSum (γq 0)) * Real.cos α₀,
        Real.sqrt (sqSum (γq 0)) * Real.sin α₀) := by rw [hγq0]; exact polar_coords_arg q
    obtain ⟨hθq_cont, hθq_deriv, hγq_pol⟩ := polarAngle_integral_eq (X := X) (γ := γq)
      hT₁_pos.le hγq_cont.continuousOn (hX_cont.mono (image_subset_iff.mpr fun t ht ↦
        mem_closedBall_zero_iff.mpr (htraj t ht).2.2.2.2.1.le))
      (fun t ht ↦ (htraj t ht).2.2.2.1) (fun t ht ↦ (htraj t ht).2.2.2.2.2) hinit_q
    have hθqT₁ : polarAngle X γq 0 T₁ α₀ hT₁_pos.le T₁ ≤ α₀ - 9 * Real.pi / 4 := by
      have hle := polarAngle_le_sub hT₁_pos.le hθq_deriv (fun z hz ↦ (hX_rad z hz).2)
        fun t ht ↦ ⟨(htraj t ht).2.2.2.1, (htraj t ht).2.2.2.2.1⟩
      have hval : (3 * ω / 4) * T₁ = 9 * Real.pi / 4 := by dsimp [T₁]; field_simp; ring
      linarith
    have hθq0 : polarAngle X γq 0 T₁ α₀ hT₁_pos.le 0 = α₀ := by simp [polarAngle]
    have htarget : ∃ tstar ∈ Icc 0 T₁,
        Real.cos (polarAngle X γq 0 T₁ α₀ hT₁_pos.le tstar) = 1 ∧
        Real.sin (polarAngle X γq 0 T₁ α₀ hT₁_pos.le tstar) = 0 := by
      have hα_mem := Complex.arg_mem_Ioc ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I)
      rcases le_or_gt 0 α₀ with hnonneg | hneg
      · obtain ⟨tstar, htstar, heq0⟩ := intermediate_value_Icc' hT₁_pos.le hθq_cont.continuousOn
          (show (0 : ℝ) ∈ Icc _ _ from ⟨by linarith [hα_mem.2, Real.pi_pos], by linarith⟩)
        exact ⟨tstar, htstar, by simp [heq0]⟩
      · obtain ⟨tstar, htstar, heq2⟩ := intermediate_value_Icc' hT₁_pos.le hθq_cont.continuousOn
          (show -2 * Real.pi ∈ Icc _ _ from
            ⟨by linarith [Real.pi_pos], by linarith [hα_mem.1, hθq0]⟩)
        exact ⟨tstar, htstar, by simp [heq2, Real.cos_neg, Real.sin_neg]⟩
    obtain ⟨tstar, htstar, hcos_t, hsin_t⟩ := htarget
    let u₀ := Real.sqrt (sqSum (γq tstar))
    have hu₀_pos : 0 < u₀ := Real.sqrt_pos.mpr (htraj tstar htstar).2.2.2.1
    have hu₀_lt : u₀ < r₁ := (Real.sqrt_lt' (by positivity)).mpr <| lt_of_le_of_lt
      ((htraj tstar htstar).2.1.trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htstar.2 (by positivity))) hq_pos.le))
      hbound1
    have hγq_tstar : γq tstar = (u₀, 0) := by
      rw [hγq_pol tstar htstar, hcos_t, hsin_t]; simp [u₀]
    obtain ⟨τ₁, hτ₁_pos, hper, hall, hint_full⟩ :=
      periodic_orbit_of_pos_axis hr₀ hω hX_cont hX_rad hrev hcbΩ hLip hu₀_pos hu₀_lt
    let γ₀ := ODE.globalSolution (X ∘ TauCeti.radialRetraction r₀) hLip (u₀, 0)
    have hper_surr := isPeriodicOrbitSurrounding_of_periodic_skew hr₀ hω (by positivity) hu₀_pos
      hX_cont (fun z hz ↦ (hX_rad z hz).2) (ODE.globalSolution_zero _ hLip (u₀, 0)) hper hall
      hint_full
    have hshift_deriv : ∀ t, HasDerivAt (fun s ↦ γq (s + tstar))
        (X (TauCeti.radialRetraction r₀ (γq (t + tstar)))) t := fun t ↦ by
      have h := (hγq_deriv (t + tstar)).scomp t ((hasDerivAt_id' t).add_const tstar)
      simpa [Function.comp_def] using h
    have hshift_eq := ODE.eq_globalSolution (X ∘ TauCeti.radialRetraction r₀) hLip hshift_deriv
    change (fun s ↦ γq (s + tstar)) = ODE.globalSolution (X ∘ TauCeti.radialRetraction r₀) hLip
      (γq (0 + tstar)) at hshift_eq
    rw [zero_add, hγq_tstar] at hshift_eq
    have hγq_eq : ∀ t, γq t = γ₀ (t - tstar) := fun t ↦ by
      have h := congrFun hshift_eq (t - tstar); rwa [sub_add_cancel] at h
    have hγq_curve : IsPlanarIntegralCurveIn X Ω q γq :=
      ⟨hγq0, fun t ↦ hcbΩ (mem_closedBall_zero_iff.mpr
        (by rw [hγq_eq t]; exact (hall (t - tstar)).2.1.le)),
        fun t ↦ by
          have hmem : ‖γq t‖ < r₀ := by rw [hγq_eq t]; exact (hall (t - tstar)).2.1
          have h := hγq_deriv t; rwa [TauCeti.radialRetraction_of_norm_le hmem.le] at h⟩
    have hγq_surr : IsPeriodicOrbitSurrounding (0, 0) γq := by
      have heq_fun : γq = fun t ↦ γ₀ (t + (-tstar)) := funext fun t ↦ by
        rw [← sub_eq_add_neg]; exact hγq_eq t
      rw [heq_fun]; exact hper_surr.shift (-tstar)
    exact ⟨γq, hγq_curve, hγq_surr⟩
  · rw [planarJacobianDet_eq_fderiv, hfderiv (1, 0), hfderiv (0, 1)]
    simp only [mul_zero, mul_one, zero_sub]; nlinarith [sq_pos_of_pos hω]

end SkewReversibleCenter

/-! ### 3. Teixeira–Yang Reversible Center Theorems -/

section TeixeiraYangTheorems

private lemma isNonDegeneratePlanarCenter_of_conj_cle {X : ℝ × ℝ → ℝ × ℝ} {Ω : Set (ℝ × ℝ)}
    (L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ))
    (hc : IsNonDegeneratePlanarCenter (fun q ↦ L.symm (X (L q))) (L ⁻¹' Ω) (0, 0)) :
    IsNonDegeneratePlanarCenter X Ω (0, 0) := by
  rcases hc with ⟨⟨h0Ω', hsing', V', hV'sub, hV'open, h0V', hper'⟩, _, hdet'⟩
  have hL0 : L (0, 0) = (0, 0) := map_zero L
  let Xtilde : ℝ × ℝ → ℝ × ℝ := fun q ↦ L.symm (X (L q))
  have h0Ω : (0, 0) ∈ Ω := hL0 ▸ h0Ω'
  have hsing : X (0, 0) = 0 := by simpa [hL0] using congrArg L hsing'
  let h : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ) := L.toHomeomorph.toOpenPartialHomeomorph
  have hh := isAnalyticDiffeomorph_continuousLinearEquiv L
  have hconj : ∀ r ∈ h.source, fderiv ℝ h r (Xtilde r) = X (h r) := fun r _ ↦ by
    have hfun : (h : ℝ × ℝ → ℝ × ℝ) = L := rfl
    change fderiv ℝ h r (L.symm (X (L r))) = X (L r)
    rw [hfun, L.hasFDerivAt.fderiv]; simp
  refine ⟨⟨h0Ω, hsing, L '' V', fun w ⟨q, hq, hqw⟩ ↦ hqw ▸ hV'sub hq,
    L.toHomeomorph.isOpenMap V' hV'open, ⟨(0, 0), h0V', hL0⟩, fun w hw ↦ ?_⟩, hsing, ?_⟩
  · obtain ⟨q, hqV, rfl⟩ := hw.1
    obtain ⟨δ, hδ_curve, hδ_surr⟩ := hper' q ⟨hqV, fun h0 ↦ hw.2 (h0 ▸ hL0)⟩
    have hcurve : IsPlanarIntegralCurveIn X Ω (L q) (L ∘ δ) :=
      ⟨by simpa using hδ_curve.1, fun t ↦ hδ_curve.2.1 t, fun t ↦ by
        simpa [Function.comp_def] using L.hasFDerivAt.comp_hasDerivAt t (hδ_curve.2.2 t)⟩
    exact ⟨L ∘ δ, hcurve, by
      have hcomp := h.isPeriodicOrbitSurrounding_comp hδ_curve.continuous hδ_surr (subset_univ _)
      have hh0 : h (0, 0) = (0, 0) := hL0; rwa [hh0] at hcomp⟩
  · have hnd :=
      (hh.isNonDegenerateSingularPt_iff_of_conj hconj (mem_univ (0, 0))).mp ⟨hsing', hdet'⟩
    have hh0 : h (0, 0) = (0, 0) := hL0; rw [hh0] at hnd; exact hnd.2

/-- **Teixeira–Yang Reversible Center Theorem** (global reversibility on open `Ω`):
if `Ω ∋ (0, 0)` is open, `X` is `C¹` on `Ω` with `X (0, 0) = 0`, `0 < planarJacobianDet X (0, 0)`,
and `X` is `R`-reversible on `Ω` for a linear involution `R`, then `(0, 0)` is a non-degenerate
planar center of `X` in `Ω`. -/
theorem isNonDegeneratePlanarCenter_of_isReversibleOn {R : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)}
    {X : ℝ × ℝ → ℝ × ℝ} {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) (h0Ω : (0, 0) ∈ Ω) (hX : ContDiffOn ℝ 1 X Ω)
    (hX0 : X (0, 0) = 0) (hdet : 0 < planarJacobianDet X (0, 0))
    (hR : IsLinearInvolution R) (hrev : IsReversibleOn R X Ω) :
    IsNonDegeneratePlanarCenter X Ω (0, 0) := by
  have hdiff0 := (hX.contDiffAt (hΩ.mem_nhds h0Ω)).differentiableAt one_ne_zero
  obtain ⟨L, _, hXtilde_rev, hXtilde_fd⟩ :=
    exists_linearEquiv_conj_planarFlipY hR hΩ h0Ω hdiff0 hdet hrev
  have hL0 : L (0, 0) = (0, 0) := map_zero L
  have h0' : (0, 0) ∈ L ⁻¹' Ω := by change L (0, 0) ∈ Ω; rw [hL0]; exact h0Ω
  exact isNonDegeneratePlanarCenter_of_conj_cle L <|
    isNonDegeneratePlanarCenter_skew_planarFlipY (hΩ.preimage L.continuous) h0'
      (L.symm.contDiff.comp_contDiffOn (hX.comp L.contDiff.contDiffOn (fun _ h ↦ h)))
      (by rw [hL0, hX0, map_zero]) (Real.sqrt_pos.mpr hdet) hXtilde_fd hXtilde_rev

/-- **Teixeira–Yang Reversible Center Theorem** (local reversibility on a neighborhood `W ⊆ Ω`):
if `Ω ∋ (0, 0)` is open, `X` is `C¹` on `Ω` with `X (0, 0) = 0`, `0 < planarJacobianDet X (0, 0)`,
and `X` is `R`-reversible on a neighborhood `W ⊆ Ω` of `(0, 0)` for a linear involution `R`,
then `planarTrace X (0, 0) = 0` and `(0, 0)` is a non-degenerate planar center of `X` in `Ω`. -/
theorem isNonDegeneratePlanarCenter_of_isReversibleOn_nhds {R : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)}
    {X : ℝ × ℝ → ℝ × ℝ} {Ω W : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) (h0Ω : (0, 0) ∈ Ω) (hX : ContDiffOn ℝ 1 X Ω)
    (hX0 : X (0, 0) = 0) (hdet : 0 < planarJacobianDet X (0, 0))
    (hR : IsLinearInvolution R) (hW : W ∈ 𝓝 (0, 0)) (hWΩ : W ⊆ Ω)
    (hrev : IsReversibleOn R X W) :
    planarTrace X (0, 0) = 0 ∧ IsNonDegeneratePlanarCenter X Ω (0, 0) := by
  have h0W₀ : (0, 0) ∈ interior W := mem_interior_iff_mem_nhds.mpr hW
  have hW₀Ω : interior W ⊆ Ω := interior_subset.trans hWΩ
  have hdiff0 := (hX.contDiffAt (hΩ.mem_nhds h0Ω)).differentiableAt one_ne_zero
  have hrev₀ := hrev.mono interior_subset
  exact ⟨planarTrace_eq_zero_of_isReversibleOn hR isOpen_interior h0W₀ (map_zero R) hdiff0 hrev₀,
    (isNonDegeneratePlanarCenter_of_isReversibleOn isOpen_interior h0W₀ (hX.mono hW₀Ω)
      hX0 hdet hR hrev₀).mono_domain hW₀Ω⟩

/-- Specialization of the Teixeira–Yang reversible center theorem to `planarFlipY`. -/
theorem isNonDegeneratePlanarCenter_of_isReversibleOn_planarFlipY
    {X : ℝ × ℝ → ℝ × ℝ} {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) (h0Ω : (0, 0) ∈ Ω) (hX : ContDiffOn ℝ 1 X Ω)
    (hX0 : X (0, 0) = 0) (hdet : 0 < planarJacobianDet X (0, 0))
    (hrev : IsReversibleOn planarFlipY X Ω) :
    IsNonDegeneratePlanarCenter X Ω (0, 0) :=
  isNonDegeneratePlanarCenter_of_isReversibleOn hΩ h0Ω hX hX0 hdet
    isLinearInvolution_planarFlipY hrev

/-- Real-analytic specialization of the Teixeira–Yang reversible center theorem. -/
theorem isNonDegeneratePlanarCenter_of_analyticOnNhd_isReversibleOn
    {R : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)} {X : ℝ × ℝ → ℝ × ℝ} {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) (h0Ω : (0, 0) ∈ Ω) (hX : AnalyticOnNhd ℝ X Ω)
    (hX0 : X (0, 0) = 0) (hdet : 0 < planarJacobianDet X (0, 0))
    (hR : IsLinearInvolution R) (hrev : IsReversibleOn R X Ω) :
    IsNonDegeneratePlanarCenter X Ω (0, 0) :=
  isNonDegeneratePlanarCenter_of_isReversibleOn hΩ h0Ω
    (fun z hz ↦ (hX z hz).contDiffAt.contDiffWithinAt) hX0 hdet hR hrev

end TeixeiraYangTheorems

/-! ### 4. Non-Hamiltonian Reversible and Sharpness Witnesses -/

section Witnesses

/-- Non-Hamiltonian `planarFlipY`-reversible planar vector field `(x, y) ↦ (y * (1 + x), -x)`. -/
def nonHamiltonianReversibleField (q : ℝ × ℝ) : ℝ × ℝ := (q.2 * (1 + q.1), -q.1)

/-- Definition unfolding lemma for `nonHamiltonianReversibleField`. -/
theorem nonHamiltonianReversibleField_def (q : ℝ × ℝ) :
    nonHamiltonianReversibleField q = (q.2 * (1 + q.1), -q.1) := rfl

/-- Evaluation lemma for `nonHamiltonianReversibleField`. -/
@[simp, grind =] theorem nonHamiltonianReversibleField_apply (q : ℝ × ℝ) :
    nonHamiltonianReversibleField q = (q.2 * (1 + q.1), -q.1) := rfl

/-- `nonHamiltonianReversibleField` is `planarFlipY`-reversible on `univ`. -/
theorem isReversibleOn_nonHamiltonianReversibleField :
    IsReversibleOn planarFlipY nonHamiltonianReversibleField Set.univ := fun _ _ ↦ by
  ext <;> simp

private lemma hasFDerivAt_nonHamiltonianReversibleField (q : ℝ × ℝ) :
    HasFDerivAt nonHamiltonianReversibleField
      ((q.2 • ContinuousLinearMap.fst ℝ ℝ ℝ + (1 + q.1) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (-ContinuousLinearMap.fst ℝ ℝ ℝ)) q := by
  have h1 := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := q)).mul
    ((hasFDerivAt_const (1 : ℝ) q).add ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := q)))
  have h2 := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := q)).neg
  convert h1.prodMk h2 using 1
  · funext x; ext <;> simp [nonHamiltonianReversibleField]
  · apply ContinuousLinearMap.ext; intro v; ext <;> simp [add_comm]

/-- `nonHamiltonianReversibleField` has unit Jacobian determinant at `(0, 0)`. -/
theorem planarJacobianDet_nonHamiltonianReversibleField_zero :
    planarJacobianDet nonHamiltonianReversibleField (0, 0) = 1 := by
  rw [planarJacobianDet_eq_fderiv, (hasFDerivAt_nonHamiltonianReversibleField (0, 0)).fderiv]; simp

/-- The divergence (planar trace) of `nonHamiltonianReversibleField` at `q` equals `q.2`. -/
theorem planarTrace_nonHamiltonianReversibleField (q : ℝ × ℝ) :
    planarTrace nonHamiltonianReversibleField q = q.2 := by
  rw [planarTrace_eq_fderiv, (hasFDerivAt_nonHamiltonianReversibleField q).fderiv]; simp

/-- Positive witness: `nonHamiltonianReversibleField` has a non-degenerate center at `(0, 0)`. -/
theorem isNonDegeneratePlanarCenter_nonHamiltonianReversible :
    IsNonDegeneratePlanarCenter nonHamiltonianReversibleField Set.univ (0, 0) := by
  have hcont : ContDiff ℝ 1 nonHamiltonianReversibleField := by
    unfold nonHamiltonianReversibleField; fun_prop
  exact isNonDegeneratePlanarCenter_of_isReversibleOn_planarFlipY isOpen_univ (mem_univ _)
    hcont.contDiffOn (by simp)
    (by rw [planarJacobianDet_nonHamiltonianReversibleField_zero]; norm_num)
    isReversibleOn_nonHamiltonianReversibleField

/-- Non-Hamiltonian witness: `nonHamiltonianReversibleField` cannot coincide near `(0, 0)` with
any `C²` Hamiltonian vector field `(-∂_y H, ∂_x H)`. -/
theorem not_exists_hamiltonian_nonHamiltonianReversibleField :
    ¬ ∃ H : ℝ × ℝ → ℝ, ContDiffAt ℝ 2 H (0, 0) ∧
      ∀ᶠ q in 𝓝 (0, 0), nonHamiltonianReversibleField q =
        (-deriv (fun y ↦ H (q.1, y)) q.2, deriv (fun x ↦ H (x, q.2)) q.1) := by
  rintro ⟨H, hH, hev⟩
  obtain ⟨U₁, hU₁_nhds, hU₁⟩ := hH.contDiffOn (m := 2) le_rfl (by simp)
  obtain ⟨U, hU_sub, hU_open, h0U⟩ := _root_.eventually_nhds_iff.mp (hev.and hU₁_nhds)
  obtain ⟨ε, hε_pos, hε⟩ := Metric.isOpen_iff.mp hU_open (0, 0) h0U
  let q : ℝ × ℝ := (0, ε / 2)
  have hqU : q ∈ U := hε (mem_ball.mpr (by
    rw [dist_eq_norm, show q - (0, 0) = q from sub_zero q]
    dsimp [q]; simp only [abs_zero, abs_of_pos (by positivity : 0 < ε / 2)]
    exact max_lt hε_pos (by linarith)))
  have hU_nhds := hU_open.mem_nhds hqU
  have hH_at := hU₁.contDiffAt (mem_of_superset hU_nhds fun _ hp ↦ (hU_sub _ hp).2)
  have hdfH : ContDiffAt ℝ 1 (fderiv ℝ H) q := hH_at.fderiv_right (by norm_num)
  have hsymm := hH_at.isSymmSndFDerivAt (n := 2) (by simp)
  have htr_zero : planarTrace nonHamiltonianReversibleField q = 0 := by
    have hev_q : nonHamiltonianReversibleField =ᶠ[𝓝 q]
        fun p ↦ (-fderiv ℝ H p (0, 1), fderiv ℝ H p (1, 0)) := by
      filter_upwards [hU_nhds] with p hp
      have hp_diff := (hU₁.contDiffAt (mem_of_superset (hU_open.mem_nhds hp) fun _ h ↦
        (hU_sub _ h).2)).differentiableAt two_ne_zero
      have hdx : HasDerivAt (fun x ↦ H (x, p.2)) (fderiv ℝ H p (1, 0)) p.1 := by
        simpa [Function.comp_def] using hp_diff.hasFDerivAt.comp_hasDerivAt p.1
          ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2))
      have hdy : HasDerivAt (fun y ↦ H (p.1, y)) (fderiv ℝ H p (0, 1)) p.2 := by
        simpa [Function.comp_def] using hp_diff.hasFDerivAt.comp_hasDerivAt p.2
          ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2))
      rw [(hU_sub p hp).1, hdy.deriv, hdx.deriv]
    have h1 : HasFDerivAt (fun p ↦ -fderiv ℝ H p (0, 1))
        (-(fderiv ℝ (fderiv ℝ H) q).flip (0, 1)) q := by
      convert ((hdfH.differentiableAt one_ne_zero).hasFDerivAt.clm_apply
        (hasFDerivAt_const (0, 1) q)).neg using 1; simp
    have h2 : HasFDerivAt (fun p ↦ fderiv ℝ H p (1, 0))
        ((fderiv ℝ (fderiv ℝ H) q).flip (1, 0)) q := by
      simpa using (hdfH.differentiableAt one_ne_zero).hasFDerivAt.clm_apply
        (hasFDerivAt_const (1, 0) q)
    rw [planarTrace_eq_fderiv, hev_q.fderiv_eq, (h1.prodMk h2).fderiv]
    simp only [ContinuousLinearMap.prod_apply, neg_apply, ContinuousLinearMap.flip_apply]
    have hsym := hsymm.eq (1, 0) (0, 1); linarith
  rw [planarTrace_nonHamiltonianReversibleField] at htr_zero; dsimp [q] at htr_zero; linarith

/-- Symmetric saddle `planarFlipY`-reversible vector field `(x, y) ↦ (y, x)`. -/
def saddleReversibleField (q : ℝ × ℝ) : ℝ × ℝ := (q.2, q.1)

/-- Definition unfolding lemma for `saddleReversibleField`. -/
theorem saddleReversibleField_def (q : ℝ × ℝ) : saddleReversibleField q = (q.2, q.1) := rfl

/-- Evaluation lemma for `saddleReversibleField`. -/
@[simp, grind =] theorem saddleReversibleField_apply (q : ℝ × ℝ) :
    saddleReversibleField q = (q.2, q.1) := rfl

/-- `saddleReversibleField` is `planarFlipY`-reversible on `univ` with Jacobian `-1 < 0`. -/
theorem isReversibleOn_saddleReversibleField :
    IsReversibleOn planarFlipY saddleReversibleField Set.univ := fun _ _ ↦ by ext <;> simp

/-- `saddleReversibleField` has Jacobian determinant `-1 < 0` at `(0, 0)`. -/
theorem planarJacobianDet_saddleReversibleField_zero :
    planarJacobianDet saddleReversibleField (0, 0) = -1 := by
  have hf : HasFDerivAt saddleReversibleField
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)) (0, 0) :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)).hasFDerivAt
  rw [planarJacobianDet_eq_fderiv, hf.fderiv]; simp

/-- Sharpness witness: despite `planarFlipY`-reversibility and `planarTrace = 0`, `(0, 0)` is
not a planar center of `saddleReversibleField` (which has `det DX(0, 0) = -1 < 0`) in any `Ω`. -/
theorem not_isPlanarCenter_of_det_neg (Ω : Set (ℝ × ℝ)) :
    ¬ IsPlanarCenter saddleReversibleField Ω (0, 0) := by
  rintro ⟨_, _, V, _, hVopen, h0V, hper⟩
  obtain ⟨ε, hε_pos, hε⟩ := Metric.isOpen_iff.mp hVopen (0, 0) h0V
  let c := ε / 2; have hc_pos : 0 < c := by positivity
  have hcV : (c, c) ∈ V \ {(0, 0)} := ⟨hε (mem_ball_zero_iff.mpr (by
    rw [Prod.norm_def, Real.norm_eq_abs, max_self, abs_of_pos hc_pos]; dsimp [c]; linarith)),
    fun h ↦ hc_pos.ne' (congrArg Prod.fst h)⟩
  obtain ⟨δ, hδ_curve, ⟨⟨T, hT_pos, hT_per⟩, _⟩⟩ := hper (c, c) hcV
  let γ : ℝ → ℝ × ℝ := fun t ↦ (c * Real.exp t, c * Real.exp t)
  have hγ_curve : IsPlanarIntegralCurveIn saddleReversibleField Set.univ (c, c) γ :=
    ⟨by simp [γ], fun _ ↦ mem_univ _, fun t ↦
      ((Real.hasDerivAt_exp t).const_mul c).prodMk ((Real.hasDerivAt_exp t).const_mul c)⟩
  have hcont : ContDiff ℝ 1 saddleReversibleField := by unfold saddleReversibleField; fun_prop
  have heq := (hδ_curve.mono_domain (subset_univ _)).eq_of_contDiffOn isOpen_univ
    hcont.contDiffOn hγ_curve
  have hT0 : δ T = δ 0 := by simpa using hT_per 0
  rw [heq] at hT0; have h0T := congrArg Prod.fst hT0; simp only [γ, Real.exp_zero, mul_one] at h0T
  exact (Real.one_lt_exp_iff.mpr hT_pos).ne' (mul_left_cancel₀ hc_pos.ne' (by simpa using h0T))

/-- Weak cubic focus `(x, y) ↦ (y - x(x² + y²), -x - y(x² + y²))`. -/
def weakFocusField (q : ℝ × ℝ) : ℝ × ℝ :=
  (q.2 - q.1 * (q.1 ^ 2 + q.2 ^ 2), -q.1 - q.2 * (q.1 ^ 2 + q.2 ^ 2))

/-- Definition unfolding lemma for `weakFocusField`. -/
theorem weakFocusField_def (q : ℝ × ℝ) : weakFocusField q =
    (q.2 - q.1 * (q.1 ^ 2 + q.2 ^ 2), -q.1 - q.2 * (q.1 ^ 2 + q.2 ^ 2)) := rfl

/-- Evaluation lemma for `weakFocusField`. -/
@[simp, grind =] theorem weakFocusField_apply (q : ℝ × ℝ) : weakFocusField q =
    (q.2 - q.1 * (q.1 ^ 2 + q.2 ^ 2), -q.1 - q.2 * (q.1 ^ 2 + q.2 ^ 2)) := rfl

/-- Sharpness witness: `weakFocusField` satisfies `planarTrace = 0` and `planarJacobianDet = 1`
at `(0, 0)` without being a planar center in any domain `Ω`. -/
theorem not_isPlanarCenter_weakFocus (Ω : Set (ℝ × ℝ)) :
    planarTrace weakFocusField (0, 0) = 0 ∧
      planarJacobianDet weakFocusField (0, 0) = 1 ∧
      ¬ IsPlanarCenter weakFocusField Ω (0, 0) := by
  let J := (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (-ContinuousLinearMap.fst ℝ ℝ ℝ)
  let zCLM : (ℝ × ℝ) →L[ℝ] ℝ := 0
  have hsq : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 ^ 2 + q.2 ^ 2) zCLM (0, 0) := by
    have hf := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := (0, 0))
    have hs := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := (0, 0))
    convert (hf.mul hf).add (hs.mul hs) using 1
    · funext q; simp [sq]
    · exact ContinuousLinearMap.ext fun v ↦ by simp [zCLM]
  have hdiff : HasFDerivAt weakFocusField J (0, 0) := by
    have hf := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := (0, 0))
    have hs := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := (0, 0))
    convert (hs.sub (hf.mul hsq)).prodMk (hf.neg.sub (hs.mul hsq)) using 1
    · funext q; rfl
    · exact ContinuousLinearMap.ext fun v ↦ by simp [J, zCLM]
  refine ⟨by rw [planarTrace_eq_fderiv, hdiff.fderiv]; simp [J],
    by rw [planarJacobianDet_eq_fderiv, hdiff.fderiv]; simp [J], ?_⟩
  rintro ⟨_, _, V, _, hVopen, h0V, hper⟩
  obtain ⟨ε, hε_pos, hε⟩ := Metric.isOpen_iff.mp hVopen (0, 0) h0V
  let q : ℝ × ℝ := (ε / 2, 0)
  have hqV : q ∈ V \ {(0, 0)} := ⟨hε (mem_ball.mpr (by
    rw [dist_eq_norm, show q - (0, 0) = q from sub_zero q]
    dsimp [q]; simp only [abs_zero, abs_of_pos (by positivity : 0 < ε / 2)]
    exact max_lt (by linarith) hε_pos)),
    fun h ↦ by have h1 := congrArg Prod.fst h; simp [q] at h1; linarith⟩
  obtain ⟨δ, hδ_curve, hδ_surr⟩ := hper q hqV; obtain ⟨T, hT_pos, hT_per⟩ := hδ_surr.1
  let R : ℝ → ℝ := fun t ↦ sqSum (δ t)
  have hR_deriv : ∀ t, HasDerivAt R (-2 * R t ^ 2) t := fun t ↦ by
    convert hasDerivAt_sqSum (hδ_curve.2.2 t) using 1
    simp only [weakFocusField_apply, R, sqSum]; ring
  have hR_anti : StrictAnti R := strictAnti_of_hasDerivAt_neg hR_deriv fun t ↦ by
    have hpos := sqSum_pos_of_ne (hδ_surr.ne_center t); nlinarith [sq_pos_of_pos hpos]
  have h0T : R T = R 0 := by
    change sqSum (δ T) = sqSum (δ 0); rw [show δ T = δ 0 by simpa using hT_per 0]
  exact (hR_anti hT_pos).ne h0T
end Witnesses
end Dynamics
