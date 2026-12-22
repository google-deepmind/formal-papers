/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.HyperbolicLinear
public import PaperLib.Analysis.ODE.PlanarEquilibrium

import PaperLib.Analysis.ODE.LocalStability
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import TauCeti.Analysis.Normed.Module.Complexification
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Analysis.ODE.ExponentialDichotomy.Hyperbolic
import TauCeti.Analysis.ODE.Gronwall

/-!
# Lyapunov's First Instability Theorem (Spectral Instability)

This module proves the general finite-dimensional nonlinear spectral instability theorem
(Lyapunov's First Instability Theorem) on arbitrary finite-dimensional real normed spaces `E` via
Chetaev energy functionals constructed from a shifted exponential dichotomy and the continuous-time
Lyapunov quadratic forms of `PaperLib.Analysis.ODE.LocalStability`:

1. **Exponential-decay Hurwitz criterion (`ContinuousLinearMap.isHurwitzStable_of_exp_decay`)**:
   if a bounded linear operator `T : E →L[ℝ] E` on a finite-dimensional real normed space obeys
   `‖exp (t • T)‖ ≤ K * Real.exp (-α * t)` for all `t ≥ 0` with `α > 0`, then `T.IsHurwitzStable`,
   providing the converse to `ContinuousLinearMap.IsHurwitzStable.exists_exp_decay`.
2. **Nonlinear exit-ball and Lyapunov instability theorems (`ODE`)**:
   if `f : E → E` is locally Lipschitz near an equilibrium `x₀` (`f x₀ = 0`), has Fréchet
   derivative `A` at `x₀`, and `(A : E →ₗ[ℝ] E).charpoly` admits a complex root `μ` with
   `0 < μ.re`, then there exists a uniform exit radius `ε > 0` such that arbitrarily small
   perturbations escape to distance `≥ ε` in finite positive time
   (`ODE.exists_exit_ball_of_hasFDerivAt_exists_charpoly_re_pos`), whence
   `¬ ODE.IsLyapunovStable f x₀` (`ODE.not_isLyapunovStable_of_hasFDerivAt_exists_charpoly_re_pos`
   and its `ContDiffAt ℝ 1` form `ODE.not_isLyapunovStable_of_contDiffAt_exists_charpoly_re_pos`).
3. **Matrix-Jacobian specializations on `ι → ℝ`**:
   `ODE.not_isLyapunovStable_of_hasFDerivAt_matrix_exists_charpoly_re_pos`,
   `ODE.not_isLyapunovStable_of_contDiffAt_matrix_exists_charpoly_re_pos`,
   `ODE.not_isLyapunovStable_of_contDiffAt_matrix_exists_pos_eigenvalue`, and
   `ODE.not_isLyapunovStable_of_contDiffAt_matrix_mulVec_pos`.
4. **Positive and sharpness witnesses**:
   a `Fin 3 → ℝ` nonlinear coupled instability witness with strictly negative Jacobian trace
   (`ODE.not_isLyapunovStable_coupledNegTrace_finThree_witness`) and a planar center sharpness
   witness on `ℝ × ℝ` with purely imaginary eigenvalues `±i` that is Lyapunov stable via
   energy conservation (`ODE.isLyapunovStable_planarCenter_witness`).

## Main declarations

* `ContinuousLinearMap.isHurwitzStable_of_exp_decay`,
  `ContinuousLinearMap.isHurwitzStable_iff_exists_exp_decay`.
* `ODE.exists_exit_ball_of_hasFDerivAt_exists_charpoly_re_pos`,
  `ODE.not_isLyapunovStable_of_hasFDerivAt_exists_charpoly_re_pos`,
  `ODE.not_isLyapunovStable_of_contDiffAt_exists_charpoly_re_pos`.
* `ODE.not_isLyapunovStable_of_hasFDerivAt_matrix_exists_charpoly_re_pos`,
  `ODE.not_isLyapunovStable_of_contDiffAt_matrix_exists_charpoly_re_pos`,
  `ODE.not_isLyapunovStable_of_contDiffAt_matrix_exists_pos_eigenvalue`,
  `ODE.not_isLyapunovStable_of_contDiffAt_matrix_mulVec_pos`.
* `ODE.not_isLyapunovStable_coupledNegTrace_finThree_witness`,
  `ODE.isLyapunovStable_planarCenter_witness`.

## References

* Absos Ali Shaikh, Harekrishna Das, Nijamuddin Ali, *Study of LG-Holling type III predator-prey
  model with disease in predator*, arXiv:1706.09144 (2017) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Metric NormedSpace Polynomial Set Topology
open scoped Matrix NNReal

/-! ### 1. Exponential-Decay Hurwitz Criterion -/

namespace ContinuousLinearMap

section ExpDecayHurwitz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Converse exponential-decay Hurwitz criterion**: if `T : E →L[ℝ] E` on a finite-dimensional
real normed space satisfies `‖exp (t • T)‖ ≤ K * Real.exp (-α * t)` for all `t ≥ 0` with `α > 0`,
then every complex root of `(T : E →ₗ[ℝ] E).charpoly` has strictly negative real part. -/
theorem isHurwitzStable_of_exp_decay {T : E →L[ℝ] E} {K α : ℝ} (hα : 0 < α)
    (hdecay : ∀ t : ℝ, 0 ≤ t → ‖exp (t • T)‖ ≤ K * Real.exp (-α * t)) :
    T.IsHurwitzStable := by
  have := FiniteDimensional.completeSpace ℝ E
  rw [isHurwitzStable_iff]
  intro z hz
  let e := (TauCeti.tensorEquivComplexification E).symm
  let Tc : Module.End ℂ (TauCeti.Complexification E) := T.complexify.toLinearMap
  have hconj : e.conj Tc = (T : E →ₗ[ℝ] E).baseChange ℂ := by
    ext u
    apply (TauCeti.tensorEquivComplexification E).injective
    simp [e, Tc, LinearEquiv.conj_apply]
  have hchar : aeval z (T : E →ₗ[ℝ] E).charpoly = 0 ↔ Tc.HasEigenvalue z := by
    have : FiniteDimensional ℝ (TauCeti.Complexification E) :=
      (TauCeti.Complexification.equivProd E).symm.toLinearEquiv.finiteDimensional
    have : FiniteDimensional ℂ (TauCeti.Complexification E) :=
      Module.Finite.of_restrictScalars_finite ℝ ℂ _
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, ← LinearEquiv.charpoly_conj e, hconj,
      LinearMap.charpoly_baseChange, Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap]
  obtain ⟨w, hw⟩ := (hchar.mp hz).exists_hasEigenvector
  have hw0 : w ≠ 0 := hw.2
  have hTw : T.complexify w = z • w := Module.End.mem_eigenspace_iff.mp hw.1
  have hnorm_w : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have hexp_le : ∀ t : ℝ, 0 ≤ t → Real.exp ((z.re + α) * t) ≤ K := fun t ht ↦ by
    let +nondep : NormedAlgebra ℚ (E →L[ℝ] E) := .restrictScalars ℚ ℝ _
    let +nondep : NormedAlgebra ℚ (TauCeti.Complexification E →L[ℂ] TauCeti.Complexification E) :=
      .restrictScalars ℚ ℂ _
    have hexp : (exp (t • T)).complexify = exp ((t : ℂ) • T.complexify) := by
      rw [← complexifyAlgHom_apply,
        map_exp (complexifyAlgHom E) continuous_complexifyAlgHom, complexifyAlgHom_apply]
      congr 1
      ext u <;> simp
    have heig_t : ((t : ℂ) • T.complexify) w = ((t : ℂ) * z) • w := by
      rw [smul_apply, hTw, smul_smul]
    have hact : exp ((t : ℂ) • T.complexify) w = exp ((t : ℂ) * z) • w :=
      exp_apply_of_apply_eq_smul ((t : ℂ) • T.complexify) heig_t
    have hnorm_lhs : ‖exp ((t : ℂ) • T.complexify) w‖ = Real.exp (t * z.re) * ‖w‖ := by
      rw [hact, norm_smul, ← Complex.exp_eq_exp_ℂ, Complex.norm_exp]
      simp [Complex.mul_re]
    have hnorm_rhs : ‖exp ((t : ℂ) • T.complexify) w‖ ≤ K * Real.exp (-α * t) * ‖w‖ := by
      rw [← hexp]
      calc ‖(exp (t • T)).complexify w‖
          ≤ ‖(exp (t • T)).complexify‖ * ‖w‖ := le_opNorm _ _
        _ = ‖exp (t • T)‖ * ‖w‖ := by rw [norm_complexify]
        _ ≤ (K * Real.exp (-α * t)) * ‖w‖ := mul_le_mul_of_nonneg_right (hdecay t ht) hnorm_w.le
    have hexp_t : Real.exp (t * z.re) ≤ K * Real.exp (-α * t) :=
      le_of_mul_le_mul_right (hnorm_lhs.symm.trans_le hnorm_rhs) hnorm_w
    have hmul := mul_le_mul_of_nonneg_right hexp_t (Real.exp_pos (α * t)).le
    rw [← Real.exp_add, mul_assoc, ← Real.exp_add,
      show -α * t + α * t = 0 by ring, Real.exp_zero, mul_one] at hmul
    simpa only [show t * z.re + α * t = (z.re + α) * t by ring] using hmul
  by_contra hnot
  have hzre : 0 ≤ z.re := not_lt.mp hnot
  have hrate : 0 < z.re + α := by linarith
  let t : ℝ := max 0 K / (z.re + α)
  have ht : 0 ≤ t := div_nonneg (le_max_left _ _) hrate.le
  have h1 := Real.add_one_le_exp ((z.re + α) * t)
  have h2 := hexp_le t ht
  have hrt : (z.re + α) * t = max 0 K := mul_div_cancel₀ _ hrate.ne'
  linarith [le_max_right (0 : ℝ) K]

/-- **Spectral characterization of exponential decay**: a bounded operator `T` on a
finite-dimensional real normed space is Hurwitz stable if and only if `‖exp (t • T)‖` decays
exponentially as `t → +∞`. -/
theorem isHurwitzStable_iff_exists_exp_decay {T : E →L[ℝ] E} :
    T.IsHurwitzStable ↔
      ∃ K α : ℝ, 0 < K ∧ 0 < α ∧ ∀ t : ℝ, 0 ≤ t → ‖exp (t • T)‖ ≤ K * Real.exp (-α * t) :=
  ⟨IsHurwitzStable.exists_exp_decay,
    fun ⟨_, _, _, hα, hdecay⟩ ↦ isHurwitzStable_of_exp_decay hα hdecay⟩

end ExpDecayHurwitz

end ContinuousLinearMap

/-! ### 2. General Nonlinear Spectral Instability (Chetaev via Dichotomy) -/

namespace ODE

section SpectralInstabilityHelpers

private lemma isHurwitzStable_cut_of_dichotomy {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {T R : H →L[ℝ] H}
    (hR : IsIdempotentElem R) (hTR : Commute T R) {C α : ℝ} (hC : 0 < C) (hα : 0 < α)
    (hbound : ∀ t : ℝ, 0 ≤ t → ∀ v : H, ‖exp (t • T) (R v)‖ ≤ C * Real.exp (-α * t) * ‖v‖) :
    (T * R - (1 - R)).IsHurwitzStable := by
  have := FiniteDimensional.completeSpace ℝ H
  let Tcut : H →L[ℝ] H := T * R - (1 - R)
  have hRR (u : H) : R (R u) = R u := by
    simpa only [mul_apply_eq_comp] using DFunLike.congr_fun hR.eq u
  have hTcut_R (u : H) : Tcut (R u) = T (R u) := by
    simp only [Tcut, sub_apply, mul_apply_eq_comp, one_apply_eq_self, hRR, sub_self, sub_zero]
  have hTcut_ker (u : H) : Tcut (u - R u) = -(u - R u) := by
    have hker : R (u - R u) = 0 := by rw [map_sub, hRR, sub_self]
    simp only [Tcut, sub_apply, mul_apply_eq_comp, hker, map_zero, one_apply_eq_self,
      sub_zero, zero_sub]
  have hexp_eq (t : ℝ) (v : H) :
      exp (t • Tcut) v = exp (t • T) (R v) + Real.exp (-t) • (v - R v) := by
    let z : ℝ → H := fun s ↦ exp (s • T) (R v) + Real.exp (-s) • (v - R v)
    have hz_sol : IsLinearSol Tcut 0 z := by
      rw [isLinearSol_iff]
      intro s
      have hcomm (u : H) : R (exp (s • T) u) = exp (s • T) (R u) := by
        let +nondep : NormedAlgebra ℚ (H →L[ℝ] H) := .restrictScalars ℚ ℝ _
        simpa only [mul_apply_eq_comp] using
          (DFunLike.congr_fun ((hTR.smul_left s).exp_left.eq) u).symm
      have hd1 : HasDerivAt (fun τ : ℝ ↦ exp (τ • T) (R v)) (T (exp (s • T) (R v))) s := by
        simpa only [mul_apply_eq_comp, map_zero, add_zero] using
          (hasDerivAt_exp_smul_const' T s).clm_apply (hasDerivAt_const s (R v))
      have hd2 : HasDerivAt (fun τ : ℝ ↦ Real.exp (-τ) • (v - R v))
          (-(Real.exp (-s) • (v - R v))) s :=
        ((hasDerivAt_neg s).exp.smul_const (v - R v)).congr_deriv (by simp [neg_smul])
      refine (hd1.add hd2).congr_deriv ?_
      have h1 : Tcut (exp (s • T) (R v)) = T (exp (s • T) (R v)) := by
        have hfix : R (exp (s • T) (R v)) = exp (s • T) (R v) := by rw [hcomm, hRR]
        nth_rw 1 [← hfix]
        rw [hTcut_R, hfix]
      have h2 : Tcut (Real.exp (-s) • (v - R v)) = -(Real.exp (-s) • (v - R v)) := by
        rw [map_smul, hTcut_ker, smul_neg]
      simp only [z, Pi.zero_apply, add_zero, map_add, h1, h2]
    simpa only [sub_zero, z, zero_smul, exp_zero, one_apply_eq_self, neg_zero,
      Real.exp_zero, one_smul, add_sub_cancel] using
      (eq_exp_smul_of_isLinearSol_zero hz_sol t 0).symm
  let K' : ℝ := C + ‖(1 - R : H →L[ℝ] H)‖
  let α' : ℝ := min α 1
  have hK' : 0 ≤ K' := by positivity
  have hα' : 0 < α' := lt_min hα one_pos
  refine ContinuousLinearMap.isHurwitzStable_of_exp_decay (K := K') (α := α') hα' fun t ht ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hK' (Real.exp_pos _).le) fun v ↦ ?_
  rw [hexp_eq t v]
  have h1 : ‖exp (t • T) (R v)‖ ≤ C * Real.exp (-α' * t) * ‖v‖ :=
    (hbound t ht v).trans <| mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left α 1)) ht))
        hC.le)
      (norm_nonneg v)
  have h2 : ‖Real.exp (-t) • (v - R v)‖ ≤ ‖(1 - R : H →L[ℝ] H)‖ * Real.exp (-α' * t) * ‖v‖ := by
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hvR : ‖v - R v‖ ≤ ‖(1 - R : H →L[ℝ] H)‖ * ‖v‖ := by
      simpa [sub_apply] using (1 - R : H →L[ℝ] H).le_opNorm v
    have hexp_le : Real.exp (-t) ≤ Real.exp (-α' * t) :=
      Real.exp_le_exp.mpr (by nlinarith [min_le_right α 1])
    calc Real.exp (-t) * ‖v - R v‖
        ≤ Real.exp (-α' * t) * (‖(1 - R : H →L[ℝ] H)‖ * ‖v‖) :=
          mul_le_mul hexp_le hvR (norm_nonneg _) (Real.exp_pos _).le
      _ = ‖(1 - R : H →L[ℝ] H)‖ * Real.exp (-α' * t) * ‖v‖ := by ring
  calc ‖exp (t • T) (R v) + Real.exp (-t) • (v - R v)‖
      ≤ ‖exp (t • T) (R v)‖ + ‖Real.exp (-t) • (v - R v)‖ := norm_add_le _ _
    _ ≤ C * Real.exp (-α' * t) * ‖v‖ + ‖(1 - R : H →L[ℝ] H)‖ * Real.exp (-α' * t) * ‖v‖ :=
        add_le_add h1 h2
    _ = K' * Real.exp (-α' * t) * ‖v‖ := by dsimp [K']; ring

private lemma exists_shifted_dichotomy_of_charpoly_re_pos {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {A : H →L[ℝ] H} {μ : ℂ}
    (hμ_root : aeval μ (A : H →ₗ[ℝ] H).charpoly = 0) (hμ_pos : 0 < μ.re) :
    ∃ (σ : ℝ) (P : H →L[ℝ] H) (v₀ : H) (K α : ℝ),
      0 < σ ∧ σ < μ.re ∧ IsIdempotentElem P ∧ Commute (A - σ • ContinuousLinearMap.id ℝ H) P ∧
      0 < K ∧ 0 < α ∧ v₀ ≠ 0 ∧ P v₀ = 0 ∧
      (∀ t : ℝ, 0 ≤ t → ∀ v : H,
        ‖exp (t • (A - σ • ContinuousLinearMap.id ℝ H)) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖) ∧
      (∀ t : ℝ, t ≤ 0 → ∀ v : H,
        ‖exp (t • (A - σ • ContinuousLinearMap.id ℝ H)) (v - P v)‖ ≤
          K * Real.exp (α * t) * ‖v‖) := by
  let pA : ℝ[X] := (A : H →ₗ[ℝ] H).charpoly
  let pC : ℂ[X] := pA.map (algebraMap ℝ ℂ)
  let S : Finset ℝ := pC.roots.toFinset.image Complex.re
  obtain ⟨σ, hσ_Ioo, hσ_not⟩ := (Set.Ioo_infinite hμ_pos).exists_notMem_finset S
  let B : H →L[ℝ] H := A - σ • ContinuousLinearMap.id ℝ H
  have hB_lin : (B : H →ₗ[ℝ] H) = (A : H →ₗ[ℝ] H) - σ • (1 : Module.End ℝ H) := rfl
  have hB_char (w : ℂ) : aeval w (B : H →ₗ[ℝ] H).charpoly = 0 ↔ aeval (w + (σ : ℂ)) pA = 0 := by
    rw [hB_lin, LinearMap.charpoly_sub_smul, Polynomial.aeval_comp, map_add, aeval_X,
      aeval_C, Complex.coe_algebraMap]
  have hpC_ne : pC ≠ 0 := ((LinearMap.charpoly_monic _).map (algebraMap ℝ ℂ)).ne_zero
  have hB_hyp : B.IsSpectrallyHyperbolic := fun w hw hre ↦ by
    have hroot : pC.IsRoot (w + (σ : ℂ)) := by
      rw [Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap]
      exact (hB_char w).mp hw
    have hmem : (w + (σ : ℂ)).re ∈ S :=
      Finset.mem_image_of_mem Complex.re
        (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hpC_ne).mpr hroot))
    rw [Complex.add_re, Complex.ofReal_re, hre, zero_add] at hmem
    exact hσ_not hmem
  have hB_notHurwitz : ¬ B.IsHurwitzStable := fun hH ↦ by
    have hroot : aeval (μ - (σ : ℂ)) (B : H →ₗ[ℝ] H).charpoly = 0 := by
      rw [hB_char, sub_add_cancel]
      exact hμ_root
    have hlt := ContinuousLinearMap.isHurwitzStable_iff.mp hH (μ - (σ : ℂ)) hroot
    rw [Complex.sub_re, Complex.ofReal_re] at hlt
    linarith [hσ_Ioo.2]
  obtain ⟨P, hP, hBP, K, α, hK, hα, hs, hu⟩ := hB_hyp.exists_dichotomy
  have hnot_id : ¬ ∀ v : H, P v = v := fun hPall ↦ by
    apply hB_notHurwitz
    refine ContinuousLinearMap.isHurwitzStable_of_exp_decay (K := (K : ℝ)) (α := (α : ℝ))
      (NNReal.coe_pos.mpr hα) fun t ht ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    simpa only [hPall v] using hs t ht v
  push Not at hnot_id
  obtain ⟨u, hu_ne⟩ := hnot_id
  let v₀ : H := u - P u
  have hv₀_ne : v₀ ≠ 0 := sub_ne_zero.mpr hu_ne.symm
  have hPv₀ : P v₀ = 0 := by
    have hPP : P (P u) = P u := by
      simpa only [mul_apply_eq_comp] using DFunLike.congr_fun hP.eq u
    simp only [v₀, map_sub, hPP, sub_self]
  exact ⟨σ, P, v₀, (K : ℝ), (α : ℝ), hσ_Ioo.1, hσ_Ioo.2, hP, hBP, NNReal.coe_pos.mpr hK,
    NNReal.coe_pos.mpr hα, hv₀_ne, hPv₀, hs, hu⟩

private lemma chetaev_deriv_ineq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {B P Q B_S B_U : H →L[ℝ] H} {σ c₂U c₂S c₂ M η : ℝ}
    (hQ : Q = 1 - P) (hBS : B_S.IsHurwitzStable) (hBU : B_U.IsHurwitzStable)
    (hPB : ∀ w : H, P (B w) = B (P w)) (hQB : ∀ w : H, Q (B w) = B (Q w))
    (hBS_P : ∀ w : H, B_S (P w) = B (P w)) (hBU_Q : ∀ w : H, B_U (Q w) = -B (Q w))
    (hc₂U : 0 < c₂U) (hubU : ∀ a b : H, |B_U.lyapunovBilinForm a b| ≤ c₂U * ‖a‖ * ‖b‖)
    (hubS : ∀ a b : H, |B_S.lyapunovBilinForm a b| ≤ c₂S * ‖a‖ * ‖b‖)
    (hc₂_eq : c₂ = max c₂U c₂S) (hM_eq : M = max ‖P‖ ‖Q‖ + 1) (hη_eq : η = 1 / (8 * c₂ * M))
    {u fx : H} (hr_le : ‖fx - (B u + σ • u)‖ ≤ η * ‖u‖) :
    (1 / (2 * c₂)) * (B_U.lyapunovQuadratic (Q u) - B_S.lyapunovQuadratic (P u)) ≤
      (2 * B_U.lyapunovBilinForm (Q u) (Q fx) - 2 * B_S.lyapunovBilinForm (P u) (P fx)) -
        2 * σ * (B_U.lyapunovQuadratic (Q u) - B_S.lyapunovQuadratic (P u)) := by
  have hc₂ : 0 < c₂ := hc₂_eq ▸ lt_max_of_lt_left hc₂U
  have hM : 0 < M := hM_eq ▸ by positivity
  have hη : 0 < η := hη_eq ▸ by positivity
  set r : H := fx - (B u + σ • u)
  have hfx : fx = B u + σ • u + r := by simp [r]
  have hPf : P fx = B_S (P u) + σ • P u + P r := by
    rw [hfx, map_add, map_add, map_smul, hPB, hBS_P]
  have hQf : Q fx = -B_U (Q u) + σ • Q u + Q r := by
    rw [hfx, map_add, map_add, map_smul, hQB, hBU_Q, neg_neg]
  have hVS_eq : 2 * B_S.lyapunovBilinForm (P u) (P fx) =
      -(‖P u‖ ^ 2) + 2 * σ * B_S.lyapunovQuadratic (P u) +
        2 * B_S.lyapunovBilinForm (P u) (P r) := by
    rw [hPf, hBS.lyapunovBilinForm_add_right, hBS.lyapunovBilinForm_add_right,
      ContinuousLinearMap.lyapunovBilinForm_smul_right, mul_add, mul_add,
      hBS.two_mul_lyapunovBilinForm_apply]
    dsimp only [ContinuousLinearMap.lyapunovQuadratic_def]
    ring
  have hVU_eq : 2 * B_U.lyapunovBilinForm (Q u) (Q fx) =
      ‖Q u‖ ^ 2 + 2 * σ * B_U.lyapunovQuadratic (Q u) +
        2 * B_U.lyapunovBilinForm (Q u) (Q r) := by
    have hneg_bilin : B_U.lyapunovBilinForm (Q u) (-B_U (Q u)) =
        -B_U.lyapunovBilinForm (Q u) (B_U (Q u)) := by
      rw [show -B_U (Q u) = (-1 : ℝ) • B_U (Q u) by simp,
        ContinuousLinearMap.lyapunovBilinForm_smul_right]
      ring
    rw [hQf, hBU.lyapunovBilinForm_add_right, hBU.lyapunovBilinForm_add_right,
      ContinuousLinearMap.lyapunovBilinForm_smul_right, hneg_bilin, mul_add, mul_add, mul_neg,
      hBU.two_mul_lyapunovBilinForm_apply]
    dsimp only [ContinuousLinearMap.lyapunovQuadratic_def]
    ring
  have hdiff_eq :
      (2 * B_U.lyapunovBilinForm (Q u) (Q fx) - 2 * B_S.lyapunovBilinForm (P u) (P fx)) -
          2 * σ * (B_U.lyapunovQuadratic (Q u) - B_S.lyapunovQuadratic (P u)) =
        ‖P u‖ ^ 2 + ‖Q u‖ ^ 2 + 2 * B_U.lyapunovBilinForm (Q u) (Q r) -
          2 * B_S.lyapunovBilinForm (P u) (P r) := by
    rw [hVU_eq, hVS_eq]
    ring
  have hu_sum : ‖u‖ ≤ ‖P u‖ + ‖Q u‖ := by
    have hsum : P u + Q u = u := by simp [hQ]
    nth_rw 1 [← hsum]
    exact norm_add_le _ _
  have hQr_le : ‖Q r‖ ≤ M * (η * ‖u‖) :=
    (Q.le_opNorm r).trans (mul_le_mul (by rw [hM_eq]; linarith [le_max_right ‖P‖ ‖Q‖]) hr_le
      (norm_nonneg r) (by positivity))
  have hPr_le : ‖P r‖ ≤ M * (η * ‖u‖) :=
    (P.le_opNorm r).trans (mul_le_mul (by rw [hM_eq]; linarith [le_max_left ‖P‖ ‖Q‖]) hr_le
      (norm_nonneg r) (by positivity))
  have hBU_err : |2 * B_U.lyapunovBilinForm (Q u) (Q r)| ≤
      2 * c₂ * M * η * ‖Q u‖ * (‖P u‖ + ‖Q u‖) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc 2 * |B_U.lyapunovBilinForm (Q u) (Q r)|
        ≤ 2 * (c₂U * ‖Q u‖ * ‖Q r‖) := mul_le_mul_of_nonneg_left (hubU (Q u) (Q r)) (by norm_num)
      _ ≤ 2 * (c₂ * ‖Q u‖ * (M * (η * (‖P u‖ + ‖Q u‖)))) := by
          gcongr
          · exact hc₂_eq ▸ le_max_left _ _
          · exact hQr_le.trans
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu_sum hη.le) hM.le)
      _ = 2 * c₂ * M * η * ‖Q u‖ * (‖P u‖ + ‖Q u‖) := by ring
  have hBS_err : |2 * B_S.lyapunovBilinForm (P u) (P r)| ≤
      2 * c₂ * M * η * ‖P u‖ * (‖P u‖ + ‖Q u‖) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc 2 * |B_S.lyapunovBilinForm (P u) (P r)|
        ≤ 2 * (c₂S * ‖P u‖ * ‖P r‖) := mul_le_mul_of_nonneg_left (hubS (P u) (P r)) (by norm_num)
      _ ≤ 2 * (c₂ * ‖P u‖ * (M * (η * (‖P u‖ + ‖Q u‖)))) := by
          gcongr
          · exact hc₂_eq ▸ le_max_right _ _
          · exact hPr_le.trans
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu_sum hη.le) hM.le)
      _ = 2 * c₂ * M * η * ‖P u‖ * (‖P u‖ + ‖Q u‖) := by ring
  have herr_sum : |2 * B_U.lyapunovBilinForm (Q u) (Q r)| +
      |2 * B_S.lyapunovBilinForm (P u) (P r)| ≤ (1 / 2 : ℝ) * (‖P u‖ ^ 2 + ‖Q u‖ ^ 2) := by
    have hsq_sum : (‖P u‖ + ‖Q u‖) ^ 2 ≤ 2 * (‖P u‖ ^ 2 + ‖Q u‖ ^ 2) := by
      nlinarith [sq_nonneg (‖P u‖ - ‖Q u‖)]
    have hcoef : 4 * c₂ * M * η = 1 / 2 := by
      rw [hη_eq]; field_simp [hc₂.ne', hM.ne']; norm_num
    calc |2 * B_U.lyapunovBilinForm (Q u) (Q r)| + |2 * B_S.lyapunovBilinForm (P u) (P r)|
        ≤ 2 * c₂ * M * η * ‖Q u‖ * (‖P u‖ + ‖Q u‖) +
            2 * c₂ * M * η * ‖P u‖ * (‖P u‖ + ‖Q u‖) := add_le_add hBU_err hBS_err
      _ = 2 * c₂ * M * η * (‖P u‖ + ‖Q u‖) ^ 2 := by ring
      _ ≤ 2 * c₂ * M * η * (2 * (‖P u‖ ^ 2 + ‖Q u‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hsq_sum (by positivity)
      _ = (4 * c₂ * M * η) * (‖P u‖ ^ 2 + ‖Q u‖ ^ 2) := by ring
      _ = (1 / 2 : ℝ) * (‖P u‖ ^ 2 + ‖Q u‖ ^ 2) := by rw [hcoef]
  have hV_up : B_U.lyapunovQuadratic (Q u) - B_S.lyapunovQuadratic (P u) ≤
      c₂ * (‖P u‖ ^ 2 + ‖Q u‖ ^ 2) := by
    have hU : B_U.lyapunovQuadratic (Q u) ≤ c₂ * ‖Q u‖ ^ 2 := by
      calc B_U.lyapunovQuadratic (Q u) ≤ |B_U.lyapunovBilinForm (Q u) (Q u)| := le_abs_self _
        _ ≤ c₂U * ‖Q u‖ * ‖Q u‖ := hubU (Q u) (Q u)
        _ ≤ c₂ * ‖Q u‖ ^ 2 := by
            rw [mul_assoc, ← sq]
            exact mul_le_mul_of_nonneg_right (hc₂_eq ▸ le_max_left _ _) (sq_nonneg _)
    have hS : 0 ≤ B_S.lyapunovQuadratic (P u) := B_S.lyapunovQuadratic_nonneg (P u)
    nlinarith [sq_nonneg ‖P u‖]
  have h1 : (1 / 2 : ℝ) * (‖P u‖ ^ 2 + ‖Q u‖ ^ 2) ≤
      (2 * B_U.lyapunovBilinForm (Q u) (Q fx) - 2 * B_S.lyapunovBilinForm (P u) (P fx)) -
        2 * σ * (B_U.lyapunovQuadratic (Q u) - B_S.lyapunovQuadratic (P u)) := by
    linarith [hdiff_eq, herr_sum,
      neg_le_of_neg_le (neg_le_abs (2 * B_U.lyapunovBilinForm (Q u) (Q r))),
      le_abs_self (2 * B_S.lyapunovBilinForm (P u) (P r))]
  have h2 : (1 / (2 * c₂)) * (B_U.lyapunovQuadratic (Q u) - B_S.lyapunovQuadratic (P u)) ≤
      (1 / 2 : ℝ) * (‖P u‖ ^ 2 + ‖Q u‖ ^ 2) := by
    calc (1 / (2 * c₂)) * (B_U.lyapunovQuadratic (Q u) - B_S.lyapunovQuadratic (P u))
        ≤ (1 / (2 * c₂)) * (c₂ * (‖P u‖ ^ 2 + ‖Q u‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hV_up (by positivity)
      _ = (1 / 2 : ℝ) * (‖P u‖ ^ 2 + ‖Q u‖ ^ 2) := by field_simp [hc₂.ne']
  exact h2.trans h1

private lemma chetaev_global_contradiction {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {f : H → H} {x₀ : H} {B P Q B_S B_U : H →L[ℝ] H} {x : ℝ → H} {v₀ : H}
    {σ c₂U c₂S c₂ M η ε s : ℝ}
    (hσ : 0 < σ) (hQ : Q = 1 - P) (hBS : B_S.IsHurwitzStable) (hBU : B_U.IsHurwitzStable)
    (hPB : ∀ w : H, P (B w) = B (P w)) (hQB : ∀ w : H, Q (B w) = B (Q w))
    (hBS_P : ∀ w : H, B_S (P w) = B (P w)) (hBU_Q : ∀ w : H, B_U (Q w) = -B (Q w))
    (hc₂U : 0 < c₂U) (hubU : ∀ a b : H, |B_U.lyapunovBilinForm a b| ≤ c₂U * ‖a‖ * ‖b‖)
    (hubS : ∀ a b : H, |B_S.lyapunovBilinForm a b| ≤ c₂S * ‖a‖ * ‖b‖)
    (hc₂_eq : c₂ = max c₂U c₂S) (hM_eq : M = max ‖P‖ ‖Q‖ + 1) (hη_eq : η = 1 / (8 * c₂ * M))
    (hs_pos : 0 < s) (hv₀_ne : v₀ ≠ 0) (hPv₀ : P v₀ = 0)
    (hx_cont : ContinuousOn x (Ici 0))
    (hx_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x (f (x t)) (Ici t) t)
    (hx0_eq : x 0 - x₀ = s • v₀)
    (hx_ball : ∀ t ∈ Ici (0 : ℝ), x t ∈ closedBall x₀ ε)
    (hrem : ∀ t ∈ Ici (0 : ℝ), ‖f (x t) - (B (x t - x₀) + σ • (x t - x₀))‖ ≤ η * ‖x t - x₀‖) :
    False := by
  have hc₂ : 0 < c₂ := hc₂_eq ▸ lt_max_of_lt_left hc₂U
  let y : ℝ → H := fun t ↦ x t - x₀
  let V_S : H → ℝ := fun w ↦ B_S.lyapunovQuadratic (P w)
  let V_U : H → ℝ := fun w ↦ B_U.lyapunovQuadratic (Q w)
  let V : H → ℝ := fun w ↦ V_U w - V_S w
  let W : ℝ → ℝ := fun t ↦ Real.exp (-2 * σ * t) * V (y t)
  let V' : ℝ → ℝ := fun t ↦
    2 * B_U.lyapunovBilinForm (Q (y t)) (Q (f (x t))) -
      2 * B_S.lyapunovBilinForm (P (y t)) (P (f (x t)))
  let W' : ℝ → ℝ := fun t ↦ Real.exp (-2 * σ * t) * (V' t - 2 * σ * V (y t))
  have hy_cont : ContinuousOn y (Ici 0) := hx_cont.sub continuousOn_const
  have hW_cont : ContinuousOn (fun t ↦ -W t) (Ici 0) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      ((hBU.continuous_lyapunovQuadratic.comp_continuousOn
          (Q.continuous.comp_continuousOn hy_cont)).sub
        (hBS.continuous_lyapunovQuadratic.comp_continuousOn
          (P.continuous.comp_continuousOn hy_cont)))).neg
  have hW_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (fun τ ↦ -W τ) (-W' t) (Ici t) t := by
    intro t ht
    have hy_d : HasDerivWithinAt y (f (x t)) (Ici t) t := (hx_deriv t ht).sub_const x₀
    have hVU_d : HasDerivWithinAt (fun τ ↦ V_U (y τ))
        (2 * B_U.lyapunovBilinForm (Q (y t)) (Q (f (x t)))) (Ici t) t :=
      hBU.hasDerivWithinAt_lyapunovQuadratic_comp (Q.hasFDerivAt.comp_hasDerivWithinAt t hy_d)
    have hVS_d : HasDerivWithinAt (fun τ ↦ V_S (y τ))
        (2 * B_S.lyapunovBilinForm (P (y t)) (P (f (x t)))) (Ici t) t :=
      hBS.hasDerivWithinAt_lyapunovQuadratic_comp (P.hasFDerivAt.comp_hasDerivWithinAt t hy_d)
    have hV_d : HasDerivWithinAt (fun τ ↦ V (y τ)) (V' t) (Ici t) t := hVU_d.sub hVS_d
    have hexp_d : HasDerivWithinAt (fun τ : ℝ ↦ Real.exp (-2 * σ * τ))
        ((-2 * σ) * Real.exp (-2 * σ * t)) (Ici t) t :=
      (((hasDerivAt_id' t).const_mul (-2 * σ)).exp.congr_deriv (by ring)).hasDerivWithinAt
    exact ((hexp_d.mul hV_d).congr_deriv (by dsimp [W']; ring)).neg
  let μ_rate : ℝ := 1 / (2 * c₂)
  have hμ_rate : 0 < μ_rate := by positivity
  have hW_ineq : ∀ t ∈ Ici (0 : ℝ), -W' t ≤ -(-μ_rate) * (-W t) := fun t ht ↦ by
    have hineq := chetaev_deriv_ineq hQ hBS hBU hPB hQB hBS_P hBU_Q hc₂U hubU hubS hc₂_eq hM_eq
      hη_eq (hrem t ht)
    have hmul := mul_le_mul_of_nonneg_left hineq (Real.exp_pos (-2 * σ * t)).le
    dsimp only [W', W, V', V, V_U, V_S, μ_rate, y]
    linarith [hmul]
  have hW0_pos : 0 < W 0 := by
    have hPy0 : P (y 0) = 0 := by rw [show y 0 = s • v₀ from hx0_eq, map_smul, hPv₀, smul_zero]
    have hQy0 : Q (y 0) = s • v₀ := by
      rw [hQ, sub_apply, one_apply_eq_self, hPy0, sub_zero]
      exact hx0_eq
    have hVS0 : V_S (y 0) = 0 := by simp [V_S, hPy0]
    have hv₀_norm : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀_ne
    have hc₁U : 0 < 1 / (2 * (‖B_U‖ + 1)) := by positivity
    have hVU0 : (1 / (2 * (‖B_U‖ + 1))) * (s * ‖v₀‖) ^ 2 ≤ V_U (y 0) := by
      dsimp only [V_U]
      simpa only [hQy0, norm_smul, Real.norm_of_nonneg hs_pos.le] using
        hBU.le_lyapunovQuadratic (Q (y 0))
    have hV0_pos : 0 < V (y 0) := by
      have : 0 < (1 / (2 * (‖B_U‖ + 1))) * (s * ‖v₀‖) ^ 2 := by positivity
      dsimp only [V]
      linarith
    simpa only [W, mul_zero, Real.exp_zero, one_mul] using hV0_pos
  let Bnd : ℝ := c₂ * (‖Q‖ * ε) ^ 2
  have hBnd_nn : 0 ≤ Bnd := by positivity
  let T : ℝ := (Bnd / W 0) / μ_rate
  have hT : 0 ≤ T := by positivity
  have hgron := TauCeti.le_mul_exp_of_hasDerivWithinAt_le_neg_mul hW_cont hW_deriv hW_ineq hT
  rw [sub_zero, neg_mul μ_rate, neg_neg] at hgron
  have hW_T_low : W 0 * Real.exp (μ_rate * T) ≤ W T := by linarith
  have hW_T_up : W T ≤ Bnd := by
    have hQyT : ‖Q (y T)‖ ≤ ‖Q‖ * ε :=
      (Q.le_opNorm (y T)).trans
        (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.mp (hx_ball T hT)) (norm_nonneg Q))
    have hVT : V (y T) ≤ Bnd := by
      have hU : V_U (y T) ≤ c₂U * ‖Q (y T)‖ ^ 2 := by
        calc V_U (y T) ≤ |B_U.lyapunovBilinForm (Q (y T)) (Q (y T))| := le_abs_self _
          _ ≤ c₂U * ‖Q (y T)‖ * ‖Q (y T)‖ := hubU _ _
          _ = c₂U * ‖Q (y T)‖ ^ 2 := by ring
      have hS : 0 ≤ V_S (y T) := B_S.lyapunovQuadratic_nonneg _
      have hU2 : c₂U * ‖Q (y T)‖ ^ 2 ≤ Bnd := by
        calc c₂U * ‖Q (y T)‖ ^ 2 ≤ c₂ * ‖Q (y T)‖ ^ 2 :=
              mul_le_mul_of_nonneg_right (hc₂_eq ▸ le_max_left _ _) (sq_nonneg _)
          _ ≤ c₂ * (‖Q‖ * ε) ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hQyT 2) hc₂.le
      dsimp only [V]
      linarith
    have hexp_le : Real.exp (-2 * σ * T) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    calc W T = Real.exp (-2 * σ * T) * V (y T) := rfl
      _ ≤ 1 * Bnd := by
          by_cases hVnn : 0 ≤ V (y T)
          · exact mul_le_mul hexp_le hVT hVnn zero_le_one
          · exact (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (le_of_not_ge hVnn)).trans
              (by linarith)
      _ = Bnd := one_mul _
  have hexp_T : W 0 + Bnd ≤ W 0 * Real.exp (μ_rate * T) := by
    have h1 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (μ_rate * T)) hW0_pos.le
    rw [show W 0 * (μ_rate * T + 1) = W 0 + Bnd by
      dsimp [T]; field_simp [hW0_pos.ne', hμ_rate.ne']; ring] at h1
    exact h1
  linarith

private lemma exists_exit_ball_innerProductSpace {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {f : H → H} {x₀ : H} {A : H →L[ℝ] H}
    (hf0 : f x₀ = 0) (hlip : ∃ U ∈ 𝓝 x₀, ∃ K : ℝ≥0, LipschitzOnWith K f U)
    (hf' : HasFDerivAt f A x₀)
    {μ : ℂ} (hμ_root : aeval μ (A : H →ₗ[ℝ] H).charpoly = 0) (hμ_pos : 0 < μ.re) :
    ∃ ε > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ T > (0 : ℝ), ∃ x : ℝ → H,
      IsLocalForwardODESol f univ (x 0) T x ∧ ‖x 0 - x₀‖ < δ ∧ ε ≤ ‖x T - x₀‖ := by
  have := FiniteDimensional.completeSpace ℝ H
  obtain ⟨σ, P, v₀, K, α, hσ_pos, _, hP, hBP, hK, hα, hv₀_ne, hPv₀, hs, hu⟩ :=
    exists_shifted_dichotomy_of_charpoly_re_pos hμ_root hμ_pos
  let B : H →L[ℝ] H := A - σ • ContinuousLinearMap.id ℝ H
  let Q : H →L[ℝ] H := 1 - P
  have hQ : IsIdempotentElem Q := hP.one_sub
  have hBQ : Commute (-B) Q := ((Commute.one_right B).sub_right hBP).neg_left
  let B_S : H →L[ℝ] H := B * P - (1 - P)
  let B_U : H →L[ℝ] H := (-B) * Q - (1 - Q)
  have hBS : B_S.IsHurwitzStable := isHurwitzStable_cut_of_dichotomy hP hBP hK hα hs
  have hBU : B_U.IsHurwitzStable := by
    refine isHurwitzStable_cut_of_dichotomy hQ hBQ hK hα fun t ht v ↦ ?_
    simpa only [B, Q, sub_apply, one_apply_eq_self, smul_neg, ← neg_smul,
      show -α * t = α * (-t) by ring] using hu (-t) (neg_nonpos.mpr ht) v
  have hPP (u : H) : P (P u) = P u := by
    simpa only [mul_apply_eq_comp] using DFunLike.congr_fun hP.eq u
  have hQQ (u : H) : Q (Q u) = Q u := by
    simpa only [mul_apply_eq_comp] using DFunLike.congr_fun hQ.eq u
  have hBS_P (u : H) : B_S (P u) = B (P u) := by
    simp only [B_S, sub_apply, mul_apply_eq_comp, one_apply_eq_self, hPP, sub_self, sub_zero]
  have hBU_Q (u : H) : B_U (Q u) = -B (Q u) := by
    have h1Q : (1 - Q) (Q u) = 0 := by simp [hQQ]
    simp only [B_U, sub_apply, mul_apply_eq_comp, h1Q, sub_zero, neg_apply, hQQ]
  have hPB (u : H) : P (B u) = B (P u) := by
    simpa only [mul_apply_eq_comp] using (DFunLike.congr_fun hBP.eq u).symm
  have hQB (u : H) : Q (B u) = B (Q u) := by
    simp only [Q, sub_apply, one_apply_eq_self, map_sub, hPB]
  obtain ⟨c₂U, hc₂U, hubU⟩ := hBU.exists_abs_lyapunovBilinForm_le
  obtain ⟨c₂S, hc₂S, hubS⟩ := hBS.exists_abs_lyapunovBilinForm_le
  let c₂ : ℝ := max c₂U c₂S
  let M : ℝ := max ‖P‖ ‖Q‖ + 1
  let η : ℝ := 1 / (8 * c₂ * M)
  have hc₂ : 0 < c₂ := lt_max_of_lt_left hc₂U
  have hM : 0 < M := by positivity
  have hη : 0 < η := by positivity
  obtain ⟨U, hU, K_lip, hK_lip⟩ := hlip
  obtain ⟨R, hR, hR_sub⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨ρ, hρ, hρ_ball⟩ := Metric.eventually_nhds_iff.mp
    ((Asymptotics.isLittleO_iff.mp hf'.isLittleO) hη)
  let ε : ℝ := min (R / 3) (ρ / 2)
  have hε : 0 < ε := lt_min (by positivity) (half_pos hρ)
  have h2ε_R : 2 * ε < R := by
    calc 2 * ε ≤ 2 * (R / 3) := mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
      _ < R := by linarith
  have hε_ρ : ε < ρ := (min_le_right _ _).trans_lt (half_lt_self hρ)
  refine ⟨ε, hε, fun δ hδ ↦ ?_⟩
  by_contra hno_exit
  push Not at hno_exit
  let s : ℝ := min (δ / 2) (ε / 2) / ‖v₀‖
  have hv₀_norm : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀_ne
  have hs_pos : 0 < s := div_pos (lt_min (half_pos hδ) (half_pos hε)) hv₀_norm
  let z₀ : H := x₀ + s • v₀
  have hz₀_dist : ‖z₀ - x₀‖ = min (δ / 2) (ε / 2) := by
    simp only [z₀, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs_pos.le, s,
      div_mul_cancel₀ _ hv₀_norm.ne']
  have hz₀_lt_δ : ‖z₀ - x₀‖ < δ := by
    rw [hz₀_dist]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hz₀_mem : z₀ ∈ closedBall x₀ ε := by
    rw [mem_closedBall_iff_norm, hz₀_dist]
    exact (min_le_right _ _).trans (half_le_self hε.le)
  have hv_lip : LocallyLipschitzOn (ball x₀ (2 * ε)) f := fun z hz ↦
    ⟨K_lip, ball x₀ (2 * ε), nhdsWithin_le_nhds (isOpen_ball.mem_nhds hz),
      hK_lip.mono ((ball_subset_ball h2ε_R.le).trans hR_sub)⟩
  have htrap : ∀ T ≥ (0 : ℝ), ∀ x : ℝ → H, IsLocalForwardODESol f (ball x₀ (2 * ε)) z₀ T x →
      ∀ t ∈ Icc 0 T, x t ∈ closedBall x₀ ε := fun T _ x hx t ht ↦ by
    rcases ht.1.eq_or_lt with rfl | ht_pos
    · simpa only [hx.apply_zero] using hz₀_mem
    · have hloc : IsLocalForwardODESol f univ (x 0) t x := by
        rw [hx.apply_zero]
        exact (hx.restrict_Icc ht.1 ht.2).mono_domain (subset_univ _)
      have hx0_lt : ‖x 0 - x₀‖ < δ := by rwa [hx.apply_zero]
      rw [mem_closedBall_iff_norm]
      exact (hno_exit t ht_pos x hloc hx0_lt).le
  obtain ⟨x, hx_sol, hx_ball⟩ := exists_globalForwardODESol_of_compact_trap
    isOpen_ball hv_lip (isCompact_closedBall x₀ ε) (closedBall_subset_ball (by linarith))
    hz₀_mem htrap
  refine chetaev_global_contradiction hσ_pos rfl hBS hBU hPB hQB hBS_P hBU_Q hc₂U hubU hubS
    rfl rfl rfl hs_pos hv₀_ne hPv₀ hx_sol.continuousOn (fun t ht ↦ hx_sol.hasDerivWithinAt_Ici ht)
    (by simp [hx_sol.apply_zero, z₀]) hx_ball fun t ht ↦ ?_
  have hlt : dist (x t) x₀ < ρ := by
    rw [dist_eq_norm]
    exact (mem_closedBall_iff_norm.mp (hx_ball t ht)).trans_lt hε_ρ
  have hsplit : B (x t - x₀) + σ • (x t - x₀) = A (x t - x₀) := by
    simp only [B, sub_apply, smul_apply, ContinuousLinearMap.id_apply]
    abel
  rw [hsplit]
  simpa only [hf0, sub_zero] using hρ_ball hlt

end SpectralInstabilityHelpers

/-! ### 3. Finite-Dimensional Nonlinear Spectral Instability Theorems -/

section SpectralInstability

/-- **Lyapunov's First Instability Theorem (exit-ball form)**: let `f : E → E` on a
finite-dimensional real normed space vanish at `x₀` (`f x₀ = 0`), be Lipschitz on some neighborhood
of `x₀`, and have Fréchet derivative `A` at `x₀`. If `(A : E →ₗ[ℝ] E).charpoly` has a complex
root `μ` with `0 < μ.re`, then there exists `ε > 0` such that for every `δ > 0`, some local
forward ODE solution on `[0, T]` (`T > 0`) starts with `‖x 0 - x₀‖ < δ` and satisfies
`ε ≤ ‖x T - x₀‖`. -/
theorem exists_exit_ball_of_hasFDerivAt_exists_charpoly_re_pos
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → E} {x₀ : E} {A : E →L[ℝ] E}
    (hf0 : f x₀ = 0) (hlip : ∃ U ∈ 𝓝 x₀, ∃ K : ℝ≥0, LipschitzOnWith K f U)
    (hf' : HasFDerivAt f A x₀)
    (heig : ∃ μ : ℂ, aeval μ (A : E →ₗ[ℝ] E).charpoly = 0 ∧ 0 < μ.re) :
    ∃ ε > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ T > (0 : ℝ), ∃ x : ℝ → E,
      IsLocalForwardODESol f univ (x 0) T x ∧ ‖x 0 - x₀‖ < δ ∧ ε ≤ ‖x T - x₀‖ := by
  obtain ⟨μ, hμ_root, hμ_pos⟩ := heig
  rcases subsingleton_or_nontrivial E with hsub | _
  · exfalso
    have hA0 : (A : E →ₗ[ℝ] E) = 0 := LinearMap.ext fun v ↦ Subsingleton.elim _ _
    have hfr : Module.finrank ℝ E = 0 := Module.finrank_zero_of_subsingleton
    rw [hA0, LinearMap.charpoly_zero, hfr, pow_zero, map_one] at hμ_root
    exact one_ne_zero hμ_root
  let H := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let e : E ≃L[ℝ] H := ((Module.finBasis ℝ E).equivFun.trans
    (WithLp.linearEquiv 2 ℝ (Fin (Module.finrank ℝ E) → ℝ)).symm).toContinuousLinearEquiv
  let B : H →L[ℝ] H := (e : E →L[ℝ] H).comp (A.comp (e.symm : H →L[ℝ] E))
  let g : H → H := fun y ↦ e (f (e.symm y))
  let y₀ : H := e x₀
  have hg0 : g y₀ = 0 := by simp [g, y₀, hf0]
  have hg_lip : ∃ V ∈ 𝓝 y₀, ∃ K : ℝ≥0, LipschitzOnWith K g V := by
    obtain ⟨U, hU, K, hK⟩ := hlip
    refine ⟨e.symm ⁻¹' U, e.symm.continuous.continuousAt.preimage_mem_nhds (by simpa [y₀] using hU),
      ‖(e : E →L[ℝ] H)‖₊ * (K * ‖(e.symm : H →L[ℝ] E)‖₊),
      e.lipschitzWith.comp_lipschitzOnWith
        (hK.comp e.symm.lipschitzWith.lipschitzOnWith (Set.mapsTo_preimage _ _))⟩
  have hg' : HasFDerivAt g B y₀ := by
    have hf_at : HasFDerivAt f A (e.symm y₀) := by simpa [y₀] using hf'
    exact (e : E →L[ℝ] H).hasFDerivAt.comp y₀ (hf_at.comp y₀ (e.symm : H →L[ℝ] E).hasFDerivAt)
  have hB_root : aeval μ (B : H →ₗ[ℝ] H).charpoly = 0 := by
    rwa [ContinuousLinearMap.charpoly_conj e A]
  have hC₁ : 0 < ‖(e : E →L[ℝ] H)‖ := norm_pos_iff.mpr fun h ↦ by
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    have hev : e v = 0 := by simpa using DFunLike.congr_fun h v
    exact hv (e.injective (hev.trans (map_zero e).symm))
  let C₁ : ℝ := ‖(e : E →L[ℝ] H)‖
  let C₂ : ℝ := ‖(e.symm : H →L[ℝ] E)‖
  obtain ⟨εH, hεH, hexitH⟩ := exists_exit_ball_innerProductSpace hg0 hg_lip hg' hB_root hμ_pos
  refine ⟨εH / C₁, div_pos hεH hC₁, fun δ hδ ↦ ?_⟩
  obtain ⟨T, hT, y, hy, hy0, hyT⟩ := hexitH (δ / (C₂ + 1)) (div_pos hδ (by positivity))
  let x : ℝ → E := fun t ↦ e.symm (y t)
  have hx : IsLocalForwardODESol f univ (x 0) T x :=
    ⟨hy.nonneg, rfl, fun _ _ ↦ mem_univ _, fun t ht ↦ by
      simpa only [x, g, Function.comp_def, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.symm_apply_apply] using
        (e.symm : H →L[ℝ] E).hasFDerivAt.comp_hasDerivWithinAt t (hy.hasDerivWithinAt ht)⟩
  have hx0 : ‖x 0 - x₀‖ < δ := by
    have hnorm : ‖x 0 - x₀‖ ≤ C₂ * ‖y 0 - y₀‖ := by
      rw [show x 0 - x₀ = (e.symm : H →L[ℝ] E) (y 0 - y₀) by simp [x, y₀]]
      exact ContinuousLinearMap.le_opNorm _ _
    have hC2_pos : 0 < C₂ + 1 := by positivity
    calc ‖x 0 - x₀‖ ≤ C₂ * ‖y 0 - y₀‖ := hnorm
      _ ≤ (C₂ + 1) * ‖y 0 - y₀‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (C₂ + 1) * (δ / (C₂ + 1)) := mul_lt_mul_of_pos_left hy0 hC2_pos
      _ = δ := mul_div_cancel₀ δ hC2_pos.ne'
  have hxT : εH / C₁ ≤ ‖x T - x₀‖ := by
    have hnorm : ‖y T - y₀‖ ≤ C₁ * ‖x T - x₀‖ := by
      rw [show y T - y₀ = (e : E →L[ℝ] H) (x T - x₀) by simp [x, y₀]]
      exact ContinuousLinearMap.le_opNorm _ _
    exact (div_le_iff₀' hC₁).mpr (hyT.trans hnorm)
  exact ⟨T, hT, x, hx, hx0, hxT⟩

/-- **Lyapunov's First Instability Theorem (locally Lipschitz form)**: if `f : E → E` on a
finite-dimensional real normed space vanishes at `x₀` (`f x₀ = 0`), is Lipschitz on some
neighborhood of `x₀`, and has Fréchet derivative `A` at `x₀`. If its characteristic polynomial has
a complex root with strictly positive real part, then `x₀` is not Lyapunov stable. -/
theorem not_isLyapunovStable_of_hasFDerivAt_exists_charpoly_re_pos
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → E} {x₀ : E} {A : E →L[ℝ] E}
    (hf0 : f x₀ = 0) (hlip : ∃ U ∈ 𝓝 x₀, ∃ K : ℝ≥0, LipschitzOnWith K f U)
    (hf' : HasFDerivAt f A x₀)
    (heig : ∃ μ : ℂ, aeval μ (A : E →ₗ[ℝ] E).charpoly = 0 ∧ 0 < μ.re) :
    ¬ IsLyapunovStable f x₀ := by
  intro hstab
  obtain ⟨ε, hε, hexit⟩ := exists_exit_ball_of_hasFDerivAt_exists_charpoly_re_pos hf0 hlip hf' heig
  obtain ⟨δ, hδ, hδ_stab⟩ := hstab.2 ε hε
  obtain ⟨T, hT, x, hx, hx0, hxT⟩ := hexit δ hδ
  have hlt := hδ_stab T hT.le x hx hx0 T ⟨hT.le, le_rfl⟩
  exact not_le_of_gt hlt hxT

/-- **Lyapunov's First Instability Theorem (`C¹` form)**: if `f : E → E` on a finite-dimensional
real normed space satisfies `f x₀ = 0`, `ContDiffAt ℝ 1 f x₀`, `HasFDerivAt f A x₀`, and
`∃ μ : ℂ, aeval μ (A : E →ₗ[ℝ] E).charpoly = 0 ∧ 0 < μ.re`, then `x₀` is not Lyapunov stable. -/
theorem not_isLyapunovStable_of_contDiffAt_exists_charpoly_re_pos
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → E} {x₀ : E} {A : E →L[ℝ] E}
    (hf0 : f x₀ = 0) (hf_c1 : ContDiffAt ℝ 1 f x₀) (hf' : HasFDerivAt f A x₀)
    (heig : ∃ μ : ℂ, aeval μ (A : E →ₗ[ℝ] E).charpoly = 0 ∧ 0 < μ.re) :
    ¬ IsLyapunovStable f x₀ :=
  let ⟨K, U, hU, hK⟩ := hf_c1.exists_lipschitzOnWith
  not_isLyapunovStable_of_hasFDerivAt_exists_charpoly_re_pos hf0 ⟨U, hU, K, hK⟩ hf' heig

/-- **Matrix-Jacobian spectral instability (locally Lipschitz form)**: if `f : (ι → ℝ) → (ι → ℝ)`
vanishes at `x₀`, is Lipschitz on a neighborhood of `x₀`, and has Jacobian matrix `J : Matrix ι ι ℝ`
at `x₀` whose characteristic polynomial has a complex root with strictly positive real part, then
`x₀` is not Lyapunov stable. -/
theorem not_isLyapunovStable_of_hasFDerivAt_matrix_exists_charpoly_re_pos
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → (ι → ℝ)} {x₀ : ι → ℝ} {J : Matrix ι ι ℝ}
    (hf0 : f x₀ = 0) (hlip : ∃ U ∈ 𝓝 x₀, ∃ K : ℝ≥0, LipschitzOnWith K f U)
    (hf' : HasFDerivAt f (LinearMap.toContinuousLinearMap J.mulVecLin) x₀)
    (heig : ∃ μ : ℂ, aeval μ J.charpoly = 0 ∧ 0 < μ.re) :
    ¬ IsLyapunovStable f x₀ := by
  refine not_isLyapunovStable_of_hasFDerivAt_exists_charpoly_re_pos hf0 hlip hf' ?_
  simpa only [Matrix.charpoly_toContinuousLinearMap_mulVecLin] using heig

/-- **Matrix-Jacobian spectral instability (`C¹` form)**: if `f : (ι → ℝ) → (ι → ℝ)` satisfies
`f x₀ = 0`, `ContDiffAt ℝ 1 f x₀`, `HasFDerivAt f (LinearMap.toContinuousLinearMap J.mulVecLin) x₀`,
and `∃ μ : ℂ, aeval μ J.charpoly = 0 ∧ 0 < μ.re`, then `x₀` is not Lyapunov stable. -/
theorem not_isLyapunovStable_of_contDiffAt_matrix_exists_charpoly_re_pos
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → (ι → ℝ)} {x₀ : ι → ℝ} {J : Matrix ι ι ℝ}
    (hf0 : f x₀ = 0) (hf_c1 : ContDiffAt ℝ 1 f x₀)
    (hf' : HasFDerivAt f (LinearMap.toContinuousLinearMap J.mulVecLin) x₀)
    (heig : ∃ μ : ℂ, aeval μ J.charpoly = 0 ∧ 0 < μ.re) :
    ¬ IsLyapunovStable f x₀ :=
  let ⟨K, U, hU, hK⟩ := hf_c1.exists_lipschitzOnWith
  not_isLyapunovStable_of_hasFDerivAt_matrix_exists_charpoly_re_pos hf0 ⟨U, hU, K, hK⟩ hf' heig

/-- **Matrix-Jacobian spectral instability (positive real eigenvalue form)**: if
`f : (ι → ℝ) → (ι → ℝ)` satisfies `f x₀ = 0`, `ContDiffAt ℝ 1 f x₀`,
`HasFDerivAt f (LinearMap.toContinuousLinearMap J.mulVecLin) x₀`, and `J.charpoly` admits a real
root `lam > 0`, then `x₀` is not Lyapunov stable. -/
theorem not_isLyapunovStable_of_contDiffAt_matrix_exists_pos_eigenvalue
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → (ι → ℝ)} {x₀ : ι → ℝ} {J : Matrix ι ι ℝ}
    (hf0 : f x₀ = 0) (hf_c1 : ContDiffAt ℝ 1 f x₀)
    (hf' : HasFDerivAt f (LinearMap.toContinuousLinearMap J.mulVecLin) x₀)
    (heig : ∃ lam : ℝ, 0 < lam ∧ aeval (lam : ℂ) J.charpoly = 0) :
    ¬ IsLyapunovStable f x₀ :=
  let ⟨lam, hlam, hroot⟩ := heig
  not_isLyapunovStable_of_contDiffAt_matrix_exists_charpoly_re_pos hf0 hf_c1 hf'
    ⟨(lam : ℂ), hroot, by simpa only [Complex.ofReal_re] using hlam⟩

/-- **Matrix-Jacobian spectral instability (real eigenvector form)**: if `f : (ι → ℝ) → (ι → ℝ)`
satisfies `f x₀ = 0`, `ContDiffAt ℝ 1 f x₀`,
`HasFDerivAt f (LinearMap.toContinuousLinearMap J.mulVecLin) x₀`, and `J` has a nonzero real
eigenvector `v` with eigenvalue `lam > 0` (`J *ᵥ v = lam • v`), then `x₀` is not Lyapunov
stable. -/
theorem not_isLyapunovStable_of_contDiffAt_matrix_mulVec_pos
    {ι : Type*} [Fintype ι]
    {f : (ι → ℝ) → (ι → ℝ)} {x₀ : ι → ℝ} {J : Matrix ι ι ℝ}
    (hf0 : f x₀ = 0) (hf_c1 : ContDiffAt ℝ 1 f x₀)
    (hf' : HasFDerivAt f (LinearMap.toContinuousLinearMap J.mulVecLin) x₀)
    (heig : ∃ (lam : ℝ) (v : ι → ℝ), 0 < lam ∧ v ≠ 0 ∧ J *ᵥ v = lam • v) :
    ¬ IsLyapunovStable f x₀ := by
  classical
  obtain ⟨lam, v, hlam, hv, hJv⟩ := heig
  have hev : Module.End.HasEigenvalue J.mulVecLin lam :=
    Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr hJv, hv⟩
  have hroot : J.mulVecLin.charpoly.IsRoot lam :=
    (Module.End.hasEigenvalue_iff_isRoot_charpoly J.mulVecLin lam).mp hev
  have hJchar : J.mulVecLin.charpoly = J.charpoly :=
    Matrix.charpoly_toContinuousLinearMap_mulVecLin J
  have hcomplex : aeval (lam : ℂ) J.charpoly = 0 := by
    rw [← hJchar]
    change aeval (algebraMap ℝ ℂ lam) J.mulVecLin.charpoly = 0
    rw [aeval_algebraMap_apply_eq_algebraMap_eval, hroot.eq_zero, map_zero]
  exact not_isLyapunovStable_of_contDiffAt_matrix_exists_pos_eigenvalue hf0 hf_c1 hf'
    ⟨lam, hlam, hcomplex⟩

end SpectralInstability

/-! ### 4. Positive and Sharpness Witnesses -/

section Witnesses

/-- **Positive 3D nonlinear coupled instability witness with negative trace**: the system
`x' = x + y^2`, `y' = -y + z`, `z' = -z - y` on `Fin 3 → ℝ` has equilibrium `0`, Jacobian with
strictly negative trace `-1 < 0` and eigenvalues `1, -1 ± i`, yet `0` is not Lyapunov stable. -/
theorem not_isLyapunovStable_coupledNegTrace_finThree_witness :
    let f : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun x i ↦
      if i = 0 then x 0 + (x 1) ^ 2 else if i = 1 then -x 1 + x 2 else -x 2 - x 1
    let J : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 1 else 0)
      else if i = 1 then (if j = 1 then -1 else if j = 2 then 1 else 0)
      else (if j = 1 then -1 else if j = 2 then -1 else 0)
    f 0 = 0 ∧ HasFDerivAt f (LinearMap.toContinuousLinearMap J.mulVecLin) 0 ∧
      J.trace < 0 ∧ ¬ IsLyapunovStable f 0 := by
  intro f J
  have hf0 : f 0 = 0 := by
    ext i
    fin_cases i <;> simp [f]
  have hf_c1 : ContDiffAt ℝ 1 f 0 := by
    refine (contDiff_pi.mpr fun i ↦ ?_).contDiffAt
    have hcoord (k : Fin 3) : ContDiff ℝ 1 (fun x : Fin 3 → ℝ ↦ x k) :=
      contDiff_apply (𝕜 := ℝ) (F' := fun _ : Fin 3 ↦ ℝ) k
    fin_cases i
    · simpa [f] using (hcoord 0).add ((hcoord 1).pow 2)
    · simpa [f] using (hcoord 1).neg.add (hcoord 2)
    · simpa [f] using (hcoord 2).neg.sub (hcoord 1)
  have hf' : HasFDerivAt f (LinearMap.toContinuousLinearMap J.mulVecLin) 0 := by
    have hpi : LinearMap.toContinuousLinearMap J.mulVecLin =
        ContinuousLinearMap.pi fun i : Fin 3 ↦
          ∑ j : Fin 3, J i j • ContinuousLinearMap.proj (R := ℝ) j := by
      ext v i
      fin_cases i <;> simp [J, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rw [hpi, hasFDerivAt_pi]
    intro i
    have hproj (k : Fin 3) : HasFDerivAt (fun x : Fin 3 → ℝ ↦ x k)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k) 0 :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k).hasFDerivAt
    fin_cases i
    · have hsq : HasFDerivAt (fun x : Fin 3 → ℝ ↦ (x 1) ^ 2) (0 : (Fin 3 → ℝ) →L[ℝ] ℝ) 0 := by
        simpa [sq] using (hproj 1).fun_mul (hproj 1)
      have h0 : HasFDerivAt (fun x : Fin 3 → ℝ ↦ f x 0)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) (0 : Fin 3)) 0 := by
        simpa [f] using (hproj 0).fun_add hsq
      refine h0.congr_fderiv ?_
      ext v
      simp [J]
    · have h1 : HasFDerivAt (fun x : Fin 3 → ℝ ↦ f x 1)
          (-(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) (1 : Fin 3)) +
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) (2 : Fin 3)) 0 := by
        simpa [f] using (hproj 1).fun_neg.fun_add (hproj 2)
      refine h1.congr_fderiv ?_
      ext v
      simp only [Fin.sum_univ_three]
      simp [J]
    · have h2 : HasFDerivAt (fun x : Fin 3 → ℝ ↦ f x 2)
          (-(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) (2 : Fin 3)) -
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) (1 : Fin 3)) 0 := by
        simpa [f] using (hproj 2).fun_neg.fun_sub (hproj 1)
      refine h2.congr_fderiv ?_
      ext v
      simp only [Fin.sum_univ_three]
      simp [J]
      ring
  have htr : J.trace < 0 := by
    rw [Matrix.trace_fin_three]
    simp only [J, Matrix.of_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    norm_num
  have heig : J *ᵥ ![1, 0, 0] = (1 : ℝ) • ![1, 0, 0] := by
    ext i
    fin_cases i <;> simp [J, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hv : (![(1 : ℝ), 0, 0] : Fin 3 → ℝ) ≠ 0 := fun h ↦ by
    simpa using congrFun h 0
  exact ⟨hf0, hf', htr,
    not_isLyapunovStable_of_contDiffAt_matrix_mulVec_pos hf0 hf_c1 hf'
      ⟨1, ![1, 0, 0], one_pos, hv, heig⟩⟩

/-- **Sharpness witness (planar center)**: for `f (u, v) = (-v, u)` on `ℝ × ℝ`, the
linearization has characteristic roots `±i` (all roots have `μ.re = 0`), and the origin `(0, 0)` is
Lyapunov stable via conservation of `u ^ 2 + v ^ 2`. -/
theorem isLyapunovStable_planarCenter_witness :
    let f : ℝ × ℝ → ℝ × ℝ := fun p ↦ (-p.2, p.1)
    let A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
      (-ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)
    f 0 = 0 ∧ HasFDerivAt f A 0 ∧
      aeval Complex.I (A : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)).charpoly = 0 ∧
      (∀ μ : ℂ, aeval μ (A : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)).charpoly = 0 → μ.re = 0) ∧
      IsLyapunovStable f 0 := by
  intro f A
  have hfA : f = A := by ext p <;> rfl
  let b : Module.Basis (Fin 2) ℝ (ℝ × ℝ) := Module.Basis.finTwoProd ℝ
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 then (if j = 1 then -1 else 0) else (if j = 0 then 1 else 0)
  have hchar : (A : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)).charpoly = X ^ 2 + 1 := by
    have hmat : LinearMap.toMatrix b b (A : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) = M := by
      ext i j
      rw [LinearMap.toMatrix_apply]
      fin_cases i <;> fin_cases j <;> simp [b, M, A]
    rw [← LinearMap.charpoly_toMatrix _ b, hmat, Matrix.charpoly_fin_two]
    have htr : M.trace = 0 := by simp [M, Matrix.trace_fin_two]
    have hdet : M.det = 1 := by simp [M, Matrix.det_fin_two]
    rw [htr, hdet]
    simp
  have hI : aeval Complex.I (A : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)).charpoly = 0 := by
    rw [hchar, map_add, map_pow, aeval_X, map_one, Complex.I_sq, neg_add_cancel]
  have hre0 : ∀ μ : ℂ, aeval μ (A : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)).charpoly = 0 → μ.re = 0 := by
    intro μ hμ
    rw [hchar, map_add, map_pow, aeval_X, map_one] at hμ
    have hre : (μ ^ 2 + 1).re = 0 := by rw [hμ]; simp
    have him : (μ ^ 2 + 1).im = 0 := by rw [hμ]; simp
    simp only [Complex.add_re, sq, Complex.mul_re, Complex.one_re, Complex.add_im, Complex.mul_im,
      Complex.one_im, add_zero] at hre him
    nlinarith [sq_nonneg μ.re, sq_nonneg μ.im]
  have hstab : IsLyapunovStable f 0 := by
    refine ⟨by simp [f], fun ε hε ↦ ⟨ε / 2, half_pos hε, fun T hT x hx hx0 t ht ↦ ?_⟩⟩
    rcases ht.1.eq_or_lt with rfl | ht_pos
    · simpa using hx0.trans (half_lt_self hε)
    · let E : ℝ → ℝ := fun s ↦ (x s).1 ^ 2 + (x s).2 ^ 2
      have hE_cont : ContinuousOn E (Icc 0 t) :=
        ((continuous_fst.comp_continuousOn
            (hx.continuousOn.mono (Icc_subset_Icc_right ht.2))).pow 2).add
          ((continuous_snd.comp_continuousOn
            (hx.continuousOn.mono (Icc_subset_Icc_right ht.2))).pow 2)
      have hE_d : ∀ s ∈ Ico 0 t, HasDerivWithinAt E (0 : ℝ) (Ici s) s := fun s hs ↦ by
        have hxs := (hx.restrict_Icc ht.1 ht.2).hasDerivWithinAt_Ici hs
        have h1 : HasDerivWithinAt (fun r ↦ (x r).1) (-(x s).2) (Ici s) s :=
          (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s hxs
        have h2 : HasDerivWithinAt (fun r ↦ (x r).2) (x s).1 (Ici s) s :=
          (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s hxs
        have hd1 : HasDerivWithinAt (fun r ↦ (x r).1 ^ 2) (2 * (x s).1 * (-(x s).2)) (Ici s) s := by
          simpa only [sq] using (h1.fun_mul h1).congr_deriv (by ring)
        have hd2 : HasDerivWithinAt (fun r ↦ (x r).2 ^ 2) (2 * (x s).2 * (x s).1) (Ici s) s := by
          simpa only [sq] using (h2.fun_mul h2).congr_deriv (by ring)
        exact (hd1.add hd2).congr_deriv (by ring)
      have hE_le : E t ≤ E 0 := by
        simpa using le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0) hE_cont hE_d
          (fun _ _ ↦ by simp) ⟨ht.1, le_rfl⟩
      have hx0_sq : E 0 < ε ^ 2 := by
        rw [sub_zero] at hx0
        have h1 : |(x 0).1| ≤ ‖x 0‖ := le_max_left _ _
        have h2 : |(x 0).2| ≤ ‖x 0‖ := le_max_right _ _
        nlinarith [sq_abs (x 0).1, sq_abs (x 0).2, abs_nonneg (x 0).1, abs_nonneg (x 0).2,
          norm_nonneg (x 0)]
      have hxt_sq : ‖x t - 0‖ ^ 2 ≤ E t := by
        rw [sub_zero]
        change (max |(x t).1| |(x t).2|) ^ 2 ≤ (x t).1 ^ 2 + (x t).2 ^ 2
        rcases max_cases |(x t).1| |(x t).2| with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm, sq_abs] <;>
          nlinarith [sq_nonneg (x t).1, sq_nonneg (x t).2]
      exact lt_of_pow_lt_pow_left₀ 2 hε.le (hxt_sq.trans_lt (hE_le.trans_lt hx0_sq))
  exact ⟨by simp [f], hfA ▸ A.hasFDerivAt, hI, hre0, hstab⟩

end Witnesses

end ODE

end
