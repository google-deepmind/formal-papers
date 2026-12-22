/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ODE.DelayDifferential.AnalyticNemytskii
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import PaperLib.Analysis.Matrix.OperatorInterpolation
import PaperLib.LinearAlgebra.Matrix.CorankOne
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Analytic Hopf Bifurcation for Discrete-Delay Differential Equations

This module proves the analytic Hopf bifurcation theorem for autonomous nonlinear discrete-delay
differential equations in $\mathbb{R}^d$:
$$x'(t) = J_0 x(t) + J_1 x(t - \tau) + N\bigl(x(t), x(t - \tau)\bigr),$$
with $J_0, J_1 \in M_d(\mathbb{R})$, $N$ real-analytic at $(0, 0)$ with $N(0, 0) = 0$ and
$\mathrm{D}N(0, 0) = 0$, and characteristic matrix $\Delta(z, \tau) \coloneqq z I_d - J_0 -
e^{-z\tau} J_1$. Under the spectral Hopf hypotheses at $(\tau_0, \omega_0)$ ($\omega_0 > 0$) —
simple purely imaginary root $\det \Delta(i\omega_0, \tau_0) = 0$, $\partial_z \det \Delta \neq 0$,
transversality $\mathrm{Re}(-\partial_\tau \det \Delta / \partial_z \det \Delta) \neq 0$, and
non-resonance $\det \Delta(i n \omega_0, \tau_0) \neq 0$ for $n \neq 1$ — Lyapunov--Schmidt
reduction in `ODE.WienerPeriodic 2` and Banach's contraction theorem produce a branch of genuine
non-constant $(2\pi/\omega(\varepsilon))$-periodic $C^1$ solutions with
$\tau(\varepsilon) = \tau_0 + O(\varepsilon)$, $\omega(\varepsilon) = \omega_0 + O(\varepsilon)$,
and $\sup_t \|x_\varepsilon(t)\| = O(\varepsilon)$.

## Main declarations

* `ODE.discreteDelayCharMat`, `ODE.discreteDelayCharMat_def`, `ODE.discreteDelayCharMat_conj`,
  `ODE.hasDerivAt_det_discreteDelayCharMat_z`, `ODE.hasDerivAt_det_discreteDelayCharMat_tau`:
  characteristic matrix $\Delta(z, \tau)$, conjugate symmetry, and Jacobi determinant derivatives.
* `ODE.exists_mode_inv_bound`: uniform $O((1 + |n|)^{-1})$ resolvent bound for
  $\Delta(i n \omega_0, \tau_0)^{-1}$ on all non-resonant modes $n \neq \pm 1$.
* `ODE.exists_hopf_periodic_branch_discreteDelay`: main analytic Hopf bifurcation theorem.
* `ODE.wright_delayed_cubic_hopf_witness`: positive Hopf witness for
  $x'(t) = -x(t - \tau) - x(t)^3$ at $\tau_0 = \pi / 2$, $\omega_0 = 1$.
* `ODE.sharpness_no_periodic_orbit_when_transversality_fails`: sharpness counterexample via the
  damped planar harmonic oscillator ($\partial_\tau \det \Delta = 0$), admitting no non-constant
  periodic orbits.

## References

* Ruqaya Hussein, Sergey Kryzhevich, Khosro Tajbakhsh, *Residual fertility and delay in sterile
  insect population dynamics*, arXiv:2509.17519 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open DiscreteConvolution DiscreteConvolution.WeightedAddLpOneAlgebra Filter Matrix Set Topology
open scoped NNReal

namespace ODE

/-! ### Discrete-delay characteristic matrix and modewise resolvent bounds -/

section CharMatrix

/-- The characteristic matrix `Δ(z, τ) = z I_d - J₀ - e^{-z τ} J₁` of the linear discrete-delay
differential system `x'(t) = J₀ x(t) + J₁ x(t - τ)`. -/
noncomputable def discreteDelayCharMat {d : ℕ} (J₀ J₁ : Matrix (Fin d) (Fin d) ℝ)
    (τ : ℝ) (z : ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  z • (1 : Matrix (Fin d) (Fin d) ℂ) - J₀.map Complex.ofReal -
    Complex.exp (-z * (τ : ℂ)) • J₁.map Complex.ofReal

/-- Definitional equation for `ODE.discreteDelayCharMat`. -/
@[grind =] theorem discreteDelayCharMat_def {d : ℕ} (J₀ J₁ : Matrix (Fin d) (Fin d) ℝ)
    (τ : ℝ) (z : ℂ) :
    discreteDelayCharMat J₀ J₁ τ z =
      z • (1 : Matrix (Fin d) (Fin d) ℂ) - J₀.map Complex.ofReal -
        Complex.exp (-z * (τ : ℂ)) • J₁.map Complex.ofReal := (rfl)

/-- Entrywise conjugation of `ODE.discreteDelayCharMat` satisfies
`(discreteDelayCharMat J₀ J₁ τ z).map star = discreteDelayCharMat J₀ J₁ τ (star z)`. -/
theorem discreteDelayCharMat_conj {d : ℕ} (J₀ J₁ : Matrix (Fin d) (Fin d) ℝ)
    (τ : ℝ) (z : ℂ) :
    (discreteDelayCharMat J₀ J₁ τ z).map star = discreteDelayCharMat J₀ J₁ τ (star z) := by
  ext i j
  simp only [Matrix.map_apply, discreteDelayCharMat_def, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, Complex.star_def, map_sub, map_mul, ← Complex.exp_conj,
    Complex.conj_ofReal, map_neg]
  split_ifs <;> simp

/-- Jacobi derivative of `z ↦ (discreteDelayCharMat J₀ J₁ τ z).det` in the spectral variable `z`. -/
theorem hasDerivAt_det_discreteDelayCharMat_z {d : ℕ} (J₀ J₁ : Matrix (Fin d) (Fin d) ℝ)
    (τ : ℝ) (z : ℂ) :
    HasDerivAt (fun w ↦ (discreteDelayCharMat J₀ J₁ τ w).det)
      (((discreteDelayCharMat J₀ J₁ τ z).adjugate *
        ((1 : Matrix (Fin d) (Fin d) ℂ) +
          ((τ : ℂ) * Complex.exp (-z * (τ : ℂ))) • J₁.map Complex.ofReal)).trace) z := by
  refine PaperLib.Matrix.hasDerivAt_det_of_entries fun i j ↦ ?_
  have h1 : HasDerivAt (fun w : ℂ ↦ if i = j then w else 0) (if i = j then 1 else 0) z := by
    split_ifs <;> [exact hasDerivAt_id z; exact hasDerivAt_const z 0]
  have hexp : HasDerivAt (fun w : ℂ ↦ Complex.exp (-w * (τ : ℂ)) * (J₁ i j : ℂ))
      (Complex.exp (-z * (τ : ℂ)) * (-(τ : ℂ)) * (J₁ i j : ℂ)) z :=
    ((by simpa using (hasDerivAt_id z).neg.mul_const (τ : ℂ) :
      HasDerivAt (fun w : ℂ ↦ -w * (τ : ℂ)) (-(τ : ℂ)) z).cexp).mul_const _
  refine (((h1.sub_const (J₀ i j : ℂ)).sub hexp).congr_of_eventuallyEq
    (Eventually.of_forall fun w ↦ by
      simp [discreteDelayCharMat_def, Matrix.one_apply])).congr_deriv ?_
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  ring

private theorem hasDerivAt_exp_neg_mul_real (c : ℂ) (τ : ℝ) :
    HasDerivAt (fun τ' : ℝ ↦ Complex.exp (-c * (τ' : ℂ)))
      (Complex.exp (-c * (τ : ℂ)) * (-c)) τ := by
  have harg : HasDerivAt (fun τ' : ℝ ↦ -c * (τ' : ℂ)) (-c) τ :=
    (((Complex.ofRealCLM.hasFDerivAt (x := τ)).hasDerivAt.const_mul (-c)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp)
  simpa [Function.comp_def, smul_eq_mul, mul_comm] using
    ((Complex.hasDerivAt_exp (-c * (τ : ℂ))).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt τ harg

private theorem det_map_star {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    (A.map star).det = star A.det := by
  change (A.map (starRingEnd ℂ)).det = (starRingEnd ℂ) A.det
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]

/-- Jacobi derivative of `τ ↦ (discreteDelayCharMat J₀ J₁ τ z).det` in the delay parameter `τ`. -/
theorem hasDerivAt_det_discreteDelayCharMat_tau {d : ℕ} (J₀ J₁ : Matrix (Fin d) (Fin d) ℝ)
    (τ : ℝ) (z : ℂ) :
    HasDerivAt (fun τ' : ℝ ↦ (discreteDelayCharMat J₀ J₁ τ' z).det)
      (((discreteDelayCharMat J₀ J₁ τ z).adjugate *
        ((z * Complex.exp (-z * (τ : ℂ))) • J₁.map Complex.ofReal)).trace) τ := by
  refine PaperLib.Matrix.hasDerivAt_det_of_entries fun i j ↦ (((hasDerivAt_const τ
    ((if i = j then z else 0) - (J₀ i j : ℂ))).sub
    ((hasDerivAt_exp_neg_mul_real z τ).mul_const (J₁ i j : ℂ))).congr_of_eventuallyEq
    (Eventually.of_forall fun τ' ↦ by
      simp [discreteDelayCharMat_def, Matrix.one_apply])).congr_deriv (by
    simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]; ring)

section ModeBound

open scoped Matrix.Norms.Operator

private theorem norm_exp_neg_I_mul_real {r τ : ℝ} :
    ‖Complex.exp (-(Complex.I * (r : ℂ)) * (τ : ℂ))‖ = 1 := by
  rw [show -(Complex.I * (r : ℂ)) * (τ : ℂ) = ((-(r * τ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

/-- **Uniform high-frequency modewise resolvent bound.** Under the non-resonance hypothesis
`det Δ(i n ω₀, τ₀) ≠ 0` for all `n ∈ ℕ \ {1}` (`ω₀ > 0`), `Δ(i n ω₀, τ₀)` is invertible for every
`n ∈ ℤ \ {1, -1}` and admits a uniform constant `C_inv ≥ 0` with
`‖Δ(i n ω₀, τ₀)⁻¹ *ᵥ y‖ ≤ (C_inv / (1 + |n|)) * ‖y‖`. -/
theorem exists_mode_inv_bound {d : ℕ} (J₀ J₁ : Matrix (Fin d) (Fin d) ℝ)
    {τ₀ ω₀ : ℝ} (hω₀ : 0 < ω₀)
    (hnonres : ∀ n : ℕ, n ≠ 1 →
      (discreteDelayCharMat J₀ J₁ τ₀ (Complex.I * ((n : ℝ) * ω₀ : ℂ))).det ≠ 0) :
    ∃ C_inv : ℝ, 0 ≤ C_inv ∧
      (∀ n : ℤ, n ≠ 1 → n ≠ -1 →
        (discreteDelayCharMat J₀ J₁ τ₀ (Complex.I * ((n : ℝ) * ω₀ : ℂ))).det ≠ 0) ∧
      (∀ n : ℤ, n ≠ 1 → n ≠ -1 → ∀ y : Fin d → ℂ,
        ‖(discreteDelayCharMat J₀ J₁ τ₀ (Complex.I * ((n : ℝ) * ω₀ : ℂ)))⁻¹ *ᵥ y‖ ≤
          (C_inv / (1 + |(n : ℝ)|)) * ‖y‖) := by
  have hdet_ne : ∀ n : ℤ, n ≠ 1 → n ≠ -1 →
      (discreteDelayCharMat J₀ J₁ τ₀ (Complex.I * ((n : ℝ) * ω₀ : ℂ))).det ≠ 0 := by
    intro n hn1 hnm1
    by_cases hn0 : 0 ≤ n
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn0
      exact by simpa using hnonres k (fun hk ↦ hn1 (by subst hk; rfl))
    · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -n by omega)
      rw [show Complex.I * ((n : ℝ) * ω₀ : ℂ) = star (Complex.I * ((k : ℝ) * ω₀ : ℂ)) by
          rw [show n = -(k : ℤ) by omega]; simp, ← discreteDelayCharMat_conj, det_map_star]
      simpa using hnonres k (fun hk' ↦ hnm1 (by omega))
  let M₀ : ℝ := ‖J₀.map Complex.ofReal‖ + ‖J₁.map Complex.ofReal‖
  let N₀ : ℕ := Nat.ceil (2 * M₀ / ω₀) + 1
  let S : Finset ℤ := Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ)
  let C_fin : ℝ := ∑ m ∈ S, (1 + |(m : ℝ)|) *
    ‖(discreteDelayCharMat J₀ J₁ τ₀ (Complex.I * ((m : ℝ) * ω₀ : ℂ)))⁻¹‖
  let C_inv : ℝ := max (4 / ω₀) C_fin
  refine ⟨C_inv, le_trans (by positivity) (le_max_left _ _), hdet_ne, fun n hn1 hnm1 y ↦ ?_⟩
  let z : ℂ := Complex.I * ((n : ℝ) * ω₀ : ℂ)
  let M : Matrix (Fin d) (Fin d) ℂ := discreteDelayCharMat J₀ J₁ τ₀ z
  by_cases hbig : 2 * M₀ ≤ |(n : ℝ)| * ω₀ ∧ n ≠ 0
  · let v : Fin d → ℂ := M⁻¹ *ᵥ y
    have hMv : M *ᵥ v = y := by
      dsimp [v]; rw [Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr (hdet_ne n hn1 hnm1)), Matrix.one_mulVec]
    have hz_eq : z • v =
        y + (J₀.map Complex.ofReal + Complex.exp (-z * (τ₀ : ℂ)) • J₁.map Complex.ofReal) *ᵥ v := by
      have hM_sub : M *ᵥ v = z • v -
          (J₀.map Complex.ofReal + Complex.exp (-z * (τ₀ : ℂ)) • J₁.map Complex.ofReal) *ᵥ v := by
        dsimp [M]; rw [discreteDelayCharMat_def, Matrix.sub_mulVec, Matrix.sub_mulVec,
          Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec]; abel
      rw [hMv] at hM_sub; exact eq_add_of_sub_eq hM_sub.symm
    have hnorm_z : ‖z‖ = |(n : ℝ)| * ω₀ := by
      simp [z, Complex.norm_real, abs_of_pos hω₀]
    have hbound : ‖z‖ * ‖v‖ ≤ ‖y‖ + M₀ * ‖v‖ := by
      have hexp : ‖Complex.exp (-z * (τ₀ : ℂ))‖ = 1 := by
        have hz_rw : z = Complex.I * (((n : ℝ) * ω₀ : ℝ) : ℂ) := by dsimp [z]; push_cast; rfl
        rw [hz_rw]; exact norm_exp_neg_I_mul_real
      have hnorm_A : ‖J₀.map Complex.ofReal +
          Complex.exp (-z * (τ₀ : ℂ)) • J₁.map Complex.ofReal‖ ≤ M₀ :=
        (norm_add_le _ _).trans (by rw [norm_smul, hexp, one_mul])
      rw [← norm_smul, hz_eq]
      exact (norm_add_le _ _).trans
        (by gcongr; exact (Matrix.linfty_opNorm_mulVec _ v).trans (by gcongr))
    have h1_le_abs : (1 : ℝ) ≤ |(n : ℝ)| := by
      have hna : (1 : ℝ) ≤ (n.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hbig.2
      rwa [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have hnω_pos : 0 < |(n : ℝ)| * ω₀ := mul_pos (by linarith) hω₀
    have hv_le : ‖v‖ ≤ (2 / (|(n : ℝ)| * ω₀)) * ‖y‖ := by
      rw [hnorm_z] at hbound; rw [div_mul_eq_mul_div, le_div_iff₀ hnω_pos]
      nlinarith [hbig.1, norm_nonneg v]
    have hfrac_le : 2 / (|(n : ℝ)| * ω₀) ≤ (4 / ω₀) / (1 + |(n : ℝ)|) := by
      rw [div_le_div_iff₀ hnω_pos (by positivity)]
      calc 2 * (1 + |(n : ℝ)|) ≤ 2 * (2 * |(n : ℝ)|) := by linarith
        _ = (4 / ω₀) * (|(n : ℝ)| * ω₀) := by field_simp [hω₀.ne']; ring
    exact hv_le.trans (mul_le_mul_of_nonneg_right
      (hfrac_le.trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)))
      (norm_nonneg _))
  · have hn_mem : n ∈ S := by
      rw [Finset.mem_Icc]
      have hle_N₀ : |(n : ℝ)| ≤ (N₀ : ℝ) := by
        by_cases hn0 : n = 0
        · subst hn0; simpa only [Int.cast_zero, abs_zero] using Nat.cast_nonneg N₀
        · have := (lt_div_iff₀ hω₀).mpr (lt_of_not_ge fun h ↦ hbig ⟨h, hn0⟩)
          have := Nat.le_ceil (2 * M₀ / ω₀); dsimp [N₀]; push_cast; linarith
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] at hle_N₀
      have : n.natAbs ≤ N₀ := by exact_mod_cast hle_N₀
      omega
    have hMinv_le : ‖M⁻¹‖ ≤ C_inv / (1 + |(n : ℝ)|) := by
      rw [le_div_iff₀ (by positivity), mul_comm]
      exact (Finset.single_le_sum (f := fun m : ℤ ↦ (1 + |(m : ℝ)|) *
        ‖(discreteDelayCharMat J₀ J₁ τ₀ (Complex.I * ((m : ℝ) * ω₀ : ℂ)))⁻¹‖)
        (fun _ _ ↦ by positivity) hn_mem).trans (le_max_right _ _)
    exact (Matrix.linfty_opNorm_mulVec M⁻¹ y).trans (by gcongr)

end ModeBound

end CharMatrix

/-! ### Vector-valued Wiener operators and perturbation bounds -/

section VectorWienerOps

private noncomputable def vecEmbed {d k : ℕ} (u : Fin d → WienerPeriodic (k + 1)) :
    Fin d → WienerPeriodic k := fun i ↦ embedWiener k (u i)

private noncomputable def vecDeriv {d k : ℕ} (u : Fin d → WienerPeriodic (k + 1)) :
    Fin d → WienerPeriodic k := fun i ↦ derivWiener k (u i)

private noncomputable def vecShift {d : ℕ} (k : ℕ) (θ : ℝ) (u : Fin d → WienerPeriodic k) :
    Fin d → WienerPeriodic k := fun i ↦ shiftOp k θ (u i)

private noncomputable def vecMulWiener {d k : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (u : Fin d → WienerPeriodic k) : Fin d → WienerPeriodic k :=
  fun i ↦ ∑ j : Fin d, (A i j : ℂ) • u j

private noncomputable def ddeLinOp {d : ℕ} (J₀ J₁ : Matrix (Fin d) (Fin d) ℝ) (τ ω : ℝ)
    (u : Fin d → WienerPeriodic 2) : Fin d → WienerPeriodic 1 :=
  (ω : ℂ) • vecDeriv u - vecMulWiener J₀ (vecEmbed u) -
    vecMulWiener J₁ (vecShift 1 (ω * τ) (vecEmbed u))

private theorem vecDeriv_sub {d k : ℕ} (u₁ u₂ : Fin d → WienerPeriodic (k + 1)) :
    vecDeriv (u₁ - u₂) = vecDeriv u₁ - vecDeriv u₂ := by ext i; simp [vecDeriv]

private theorem vecEmbed_sub {d k : ℕ} (u₁ u₂ : Fin d → WienerPeriodic (k + 1)) :
    vecEmbed (u₁ - u₂) = vecEmbed u₁ - vecEmbed u₂ := by ext i; simp [vecEmbed]

private theorem vecShift_sub {d k : ℕ} (θ : ℝ) (u₁ u₂ : Fin d → WienerPeriodic k) :
    vecShift k θ (u₁ - u₂) = vecShift k θ u₁ - vecShift k θ u₂ := by ext i; simp [vecShift]

private theorem vecMulWiener_sub {d k : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (u₁ u₂ : Fin d → WienerPeriodic k) :
    vecMulWiener A (u₁ - u₂) = vecMulWiener A u₁ - vecMulWiener A u₂ := by
  ext i; simp [vecMulWiener, smul_sub, Finset.sum_sub_distrib]

private theorem ddeLinOp_add {d : ℕ} (J₀ J₁ : Matrix (Fin d) (Fin d) ℝ) (τ ω : ℝ)
    (u₁ u₂ : Fin d → WienerPeriodic 2) :
    ddeLinOp J₀ J₁ τ ω (u₁ + u₂) = ddeLinOp J₀ J₁ τ ω u₁ + ddeLinOp J₀ J₁ τ ω u₂ := by
  funext i; simp only [ddeLinOp, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, vecDeriv, vecEmbed,
    vecShift, vecMulWiener, map_add, smul_add, Finset.sum_add_distrib]; abel

private theorem norm_ofReal_smul {α : Type*} [NormedAddCommGroup α] [NormedSpace ℂ α]
    (r : ℝ) (x : α) : ‖(r : ℂ) • x‖ = |r| * ‖x‖ := by
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]

private theorem norm_ofReal_smul_of_nonneg {α : Type*} [NormedAddCommGroup α] [NormedSpace ℂ α]
    {r : ℝ} (hr : 0 ≤ r) (x : α) : ‖(r : ℂ) • x‖ = r * ‖x‖ := by
  rw [norm_ofReal_smul, abs_of_nonneg hr]

private theorem isRealSymm_vecMulWiener {d k : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    {u : Fin d → WienerPeriodic k} (hu : ∀ i, IsRealSymm (u i)) :
    ∀ i, IsRealSymm (vecMulWiener A u i) := fun i n ↦ by
  simp only [vecMulWiener, coeff_sum, coeff_smul, hu _ n, star_sum, star_mul',
    Complex.star_def, Complex.conj_ofReal]

private theorem isRealSymm_ddeLinOp {d : ℕ} (J₀ J₁ : Matrix (Fin d) (Fin d) ℝ) (τ ω : ℝ)
    {u : Fin d → WienerPeriodic 2} (hu : ∀ i, IsRealSymm (u i)) :
    ∀ i, IsRealSymm (ddeLinOp J₀ J₁ τ ω u i) := fun i ↦
  (((hu i).derivWiener.smul_real ω).sub
    (isRealSymm_vecMulWiener J₀ (fun j ↦ (hu j).embedWiener) i)).sub
    (isRealSymm_vecMulWiener J₁ (fun j ↦ (hu j).embedWiener.shiftOp (ω * τ)) i)

private theorem norm_vecEmbed_le {d k : ℕ} (u : Fin d → WienerPeriodic (k + 1)) :
    ‖vecEmbed u‖ ≤ ‖u‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg u)).mpr fun i ↦
    (norm_embedWiener_le k (u i)).trans (norm_le_pi_norm u i)

private theorem norm_vecDeriv_le {d k : ℕ} (u : Fin d → WienerPeriodic (k + 1)) :
    ‖vecDeriv u‖ ≤ ‖u‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg u)).mpr fun i ↦
    (norm_derivWiener_le k (u i)).trans (norm_le_pi_norm u i)

private theorem norm_vecShift_eq {d k : ℕ} (θ : ℝ) (u : Fin d → WienerPeriodic k) :
    ‖vecShift k θ u‖ = ‖u‖ :=
  le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg u)).mpr fun i ↦ by
      simpa [vecShift, norm_shiftOp] using norm_le_pi_norm u i)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ by
      simpa [vecShift, norm_shiftOp] using norm_le_pi_norm (vecShift k θ u) i)

private theorem norm_vecShift_sub_vecShift_vecEmbed_le {d k : ℕ} (θ₁ θ₂ : ℝ)
    (u : Fin d → WienerPeriodic (k + 1)) :
    ‖vecShift k θ₁ (vecEmbed u) - vecShift k θ₂ (vecEmbed u)‖ ≤ |θ₁ - θ₂| * ‖u‖ :=
  (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦
    (norm_shiftOp_sub_shiftOp_embedWiener_le k θ₁ θ₂ (u i)).trans
      (mul_le_mul_of_nonneg_left (norm_le_pi_norm u i) (abs_nonneg _))

private theorem norm_vecMulWiener_le {d k : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (u : Fin d → WienerPeriodic k) :
    ‖vecMulWiener A u‖ ≤ (∑ i : Fin d, ∑ j : Fin d, |A i j|) * ‖u‖ :=
  (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦
    ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦
      (norm_ofReal_smul (A i j) (u j)).le)).trans (by
      have h1 : ∑ j : Fin d, |A i j| * ‖u j‖ ≤ (∑ j : Fin d, |A i j|) * ‖u‖ := by
        rw [Finset.sum_mul]; exact Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (norm_le_pi_norm u j) (abs_nonneg _)
      exact h1.trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum
        (f := fun i' : Fin d ↦ ∑ j : Fin d, |A i' j|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i))
        (norm_nonneg u)))

private theorem coeff_ddeLinOp {d : ℕ} (J₀ J₁ : Matrix (Fin d) (Fin d) ℝ) (τ ω : ℝ)
    (u : Fin d → WienerPeriodic 2) (i : Fin d) (n : ℤ) :
    (ddeLinOp J₀ J₁ τ ω u i).coeff n =
      (discreteDelayCharMat J₀ J₁ τ (Complex.I * ((n : ℝ) * ω : ℂ)) *ᵥ
        fun j ↦ (u j).coeff n) i := by
  have hcm : ∀ (A : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → WienerPeriodic 1),
      (vecMulWiener A v i).coeff n = (A.map Complex.ofReal *ᵥ fun j ↦ (v j).coeff n) i :=
    fun A v ↦ by simp only [vecMulWiener, coeff_sum, coeff_smul, Matrix.mulVec, dotProduct,
      Matrix.map_apply]
  simp only [ddeLinOp, Pi.sub_apply, Pi.smul_apply, coeff_sub, coeff_smul, vecDeriv,
    coeff_derivWiener, hcm, vecEmbed, vecShift, coeff_shiftOp, coeff_embedWiener,
    discreteDelayCharMat_def, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, smul_eq_mul]
  have h2 : (J₁.map Complex.ofReal *ᵥ
        fun j ↦ Complex.exp (-Complex.I * (n : ℂ) * ((ω * τ : ℝ) : ℂ)) * (u j).coeff n) i =
      Complex.exp (-(Complex.I * ((n : ℝ) * ω : ℂ)) * (τ : ℂ)) *
        (J₁.map Complex.ofReal *ᵥ fun j ↦ (u j).coeff n) i := by
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [show -Complex.I * (n : ℂ) * ((ω * τ : ℝ) : ℂ) =
        -(Complex.I * ((n : ℝ) * ω : ℂ)) * (τ : ℂ) by push_cast; ring]; ring
  rw [show (ω : ℂ) * (Complex.I * (n : ℂ) * (u i).coeff n) =
      Complex.I * ((n : ℝ) * ω : ℂ) * (u i).coeff n by push_cast; ring, h2]

private theorem evalFourierReal_vecMulWiener {d k : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (u : Fin d → WienerPeriodic k) (i : Fin d) (s : ℝ) :
    evalFourierReal (vecMulWiener A u i) s = (A *ᵥ fun j ↦ evalFourierReal (u j) s) i := by
  rw [vecMulWiener, evalFourierReal_def, evalFourier_def]; simp only [coeff_sum, coeff_smul]
  simp_rw [fun n : ℤ ↦ show (∑ j : Fin d, (A i j : ℂ) * (u j).coeff n) *
      Complex.exp (Complex.I * (n : ℂ) * (s : ℂ)) =
      ∑ j : Fin d, (A i j : ℂ) * ((u j).coeff n * Complex.exp (Complex.I * (n : ℂ) * (s : ℂ)))
    by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring]
  rw [Summable.tsum_finsetSum (fun j _ ↦ (summable_evalFourier_term (u j) s).mul_left (A i j : ℂ)),
    Finset.sum_congr rfl fun j _ ↦ (summable_evalFourier_term (u j) s).tsum_mul_left (A i j : ℂ)]
  simp [Matrix.mulVec, dotProduct, evalFourierReal_def, evalFourier_def]

private noncomputable def phaseQuadErr (t : ℝ) : ℂ :=
  Complex.exp (-Complex.I * (t : ℂ)) - 1 + Complex.I * (t : ℂ)

private theorem hasDerivAt_phaseQuadErr (t : ℝ) :
    HasDerivAt phaseQuadErr (-Complex.I * (Complex.exp (-Complex.I * (t : ℂ)) - 1)) t := by
  have h0 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) (1 : ℂ) t := Complex.ofRealCLM.hasFDerivAt.hasDerivAt
  have hlin : HasDerivAt (fun s : ℝ ↦ Complex.I * (s : ℂ)) Complex.I t := by
    simpa only [mul_one] using h0.const_mul Complex.I
  exact (((hasDerivAt_exp_neg_mul_real Complex.I t).sub_const 1).add hlin).congr_deriv (by ring)

private theorem norm_phaseQuadErr_sub_le (t₁ t₂ : ℝ) :
    ‖phaseQuadErr t₁ - phaseQuadErr t₂‖ ≤ max |t₁| |t₂| * |t₁ - t₂| := by
  have hbd : ∀ t ∈ Set.Icc (min t₁ t₂) (max t₁ t₂), ‖deriv phaseQuadErr t‖ ≤ max |t₁| |t₂| :=
    fun t ht ↦ by
      rw [(hasDerivAt_phaseQuadErr t).deriv, norm_mul, norm_neg, Complex.norm_I, one_mul]
      have hle_t : ‖Complex.exp (-Complex.I * (t : ℂ)) - 1‖ ≤ |t| := by
        rw [show Complex.exp (-Complex.I * (t : ℂ)) - 1 =
          Complex.exp (Complex.I * ((-t : ℝ) : ℂ)) - 1 by congr 2; push_cast; ring]
        exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq (by rw [Real.norm_eq_abs, abs_neg])
      exact hle_t.trans (abs_le.mpr ⟨(le_min (by linarith [neg_abs_le t₁, le_max_left |t₁| |t₂|])
        (by linarith [neg_abs_le t₂, le_max_right |t₁| |t₂|])).trans ht.1,
        ht.2.trans (max_le ((le_abs_self t₁).trans (le_max_left _ _))
          ((le_abs_self t₂).trans (le_max_right _ _)))⟩)
  simpa only [Real.norm_eq_abs] using (convex_Icc _ _).norm_image_sub_le_of_norm_deriv_le
    (fun t _ ↦ (hasDerivAt_phaseQuadErr t).differentiableAt) hbd
    ⟨min_le_right _ _, le_max_right _ _⟩ ⟨min_le_left _ _, le_max_left _ _⟩

private noncomputable def phasePerturbScalar (τ₀ ω₀ δτ δω : ℝ) : ℂ :=
  -Complex.exp (-(Complex.I * (ω₀ : ℂ)) * (τ₀ : ℂ)) *
    (phaseQuadErr (ω₀ * δτ + τ₀ * δω + δτ * δω) - Complex.I * ((δτ * δω : ℝ) : ℂ))

private theorem abs_prod_shift_sub_le {τ₀ ω₀ δτ₁ δω₁ δτ₂ δω₂ r : ℝ} (hω₀ : 0 < ω₀) (hr1 : r ≤ 1)
    (h1 : max |δτ₁| |δω₁| ≤ r) (h2 : max |δτ₂| |δω₂| ≤ r) :
    |(ω₀ + δω₁) * (τ₀ + δτ₁) - (ω₀ + δω₂) * (τ₀ + δτ₂)| ≤
      (ω₀ + |τ₀| + 2) * max |δτ₁ - δτ₂| |δω₁ - δω₂| := by
  have hδω₁ : |δω₁| ≤ 1 := ((le_max_right _ _).trans h1).trans hr1
  have hδτ₂ : |δτ₂| ≤ 1 := ((le_max_left _ _).trans h2).trans hr1
  rw [show (ω₀ + δω₁) * (τ₀ + δτ₁) - (ω₀ + δω₂) * (τ₀ + δτ₂) =
      (ω₀ + δω₁) * (δτ₁ - δτ₂) + (τ₀ + δτ₂) * (δω₁ - δω₂) by ring]
  have hω_bd : |ω₀ + δω₁| ≤ ω₀ + 1 := (abs_add_le _ _).trans (by rw [abs_of_pos hω₀]; linarith)
  have hτ_bd : |τ₀ + δτ₂| ≤ |τ₀| + 1 := (abs_add_le _ _).trans (by linarith)
  calc |(ω₀ + δω₁) * (δτ₁ - δτ₂) + (τ₀ + δτ₂) * (δω₁ - δω₂)|
      ≤ |ω₀ + δω₁| * |δτ₁ - δτ₂| + |τ₀ + δτ₂| * |δω₁ - δω₂| :=
        (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
    _ ≤ (ω₀ + 1) * max |δτ₁ - δτ₂| |δω₁ - δω₂| + (|τ₀| + 1) * max |δτ₁ - δτ₂| |δω₁ - δω₂| := by
        gcongr <;> [exact le_max_left _ _; exact le_max_right _ _]
    _ = (ω₀ + |τ₀| + 2) * max |δτ₁ - δτ₂| |δω₁ - δω₂| := by ring

private theorem norm_phasePerturbScalar_sub_le {τ₀ ω₀ : ℝ} (hω₀ : 0 < ω₀) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {δτ₁ δω₁ δτ₂ δω₂ : ℝ}
    (h1 : max |δτ₁| |δω₁| ≤ r) (h2 : max |δτ₂| |δω₂| ≤ r) :
    ‖phasePerturbScalar τ₀ ω₀ δτ₁ δω₁ - phasePerturbScalar τ₀ ω₀ δτ₂ δω₂‖ ≤
      ((ω₀ + |τ₀| + 1) * (ω₀ + |τ₀| + 2) + 2) * r * max |δτ₁ - δτ₂| |δω₁ - δω₂| := by
  let t₁ := ω₀ * δτ₁ + τ₀ * δω₁ + δτ₁ * δω₁; let t₂ := ω₀ * δτ₂ + τ₀ * δω₂ + δτ₂ * δω₂
  let dδ := max |δτ₁ - δτ₂| |δω₁ - δω₂|
  have harg : ∀ {a b : ℝ}, max |a| |b| ≤ r → |ω₀ * a + τ₀ * b + a * b| ≤ (ω₀ + |τ₀| + 1) * r :=
    fun {a b} h ↦ by
      have ha : |a| ≤ r := (le_max_left _ _).trans h
      have hb : |b| ≤ r := (le_max_right _ _).trans h
      have hab : |a * b| ≤ r := by
        rw [abs_mul]; exact (mul_le_mul ha (hb.trans hr1) (abs_nonneg _) hr0).trans_eq (mul_one r)
      have hlin : |ω₀ * a + τ₀ * b| ≤ ω₀ * r + |τ₀| * r := (abs_add_le _ _).trans (by
        rw [abs_mul, abs_mul, abs_of_pos hω₀]
        exact add_le_add (mul_le_mul_of_nonneg_left ha hω₀.le)
          (mul_le_mul_of_nonneg_left hb (abs_nonneg _)))
      exact ((abs_add_le _ _).trans (add_le_add hlin hab)).trans_eq (by ring)
  have hprod_diff : |δτ₁ * δω₁ - δτ₂ * δω₂| ≤ 2 * r * dδ := by
    rw [show δτ₁ * δω₁ - δτ₂ * δω₂ = δτ₁ * (δω₁ - δω₂) + δω₂ * (δτ₁ - δτ₂) by ring]
    refine (abs_add_le _ _).trans (by
      rw [abs_mul, abs_mul]
      calc _ ≤ r * dδ + r * dδ := by gcongr <;>
          [exact (le_max_left _ _).trans h1; exact le_max_right _ _;
           exact (le_max_right _ _).trans h2; exact le_max_left _ _]
        _ = 2 * r * dδ := by ring)
  have ht_diff : |t₁ - t₂| ≤ (ω₀ + |τ₀| + 2) * dδ := by
    rw [show t₁ - t₂ = ω₀ * (δτ₁ - δτ₂) + τ₀ * (δω₁ - δω₂) + (δτ₁ * δω₁ - δτ₂ * δω₂) by
      dsimp [t₁, t₂]; ring]
    have hprod2 : |δτ₁ * δω₁ - δτ₂ * δω₂| ≤ 2 * dδ := hprod_diff.trans
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr1 zero_le_two)
        (by positivity)).trans_eq (by ring))
    have hlin : |ω₀ * (δτ₁ - δτ₂) + τ₀ * (δω₁ - δω₂)| ≤ ω₀ * dδ + |τ₀| * dδ :=
      (abs_add_le _ _).trans (by
        rw [abs_mul, abs_mul, abs_of_pos hω₀]
        exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hω₀.le)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg _)))
    exact ((abs_add_le _ _).trans (add_le_add hlin hprod2)).trans_eq (by ring)
  have hη : ‖phaseQuadErr t₁ - phaseQuadErr t₂‖ ≤ (ω₀ + |τ₀| + 1) * (ω₀ + |τ₀| + 2) * r * dδ :=
    (norm_phaseQuadErr_sub_le t₁ t₂).trans <|
      (mul_le_mul (max_le (harg h1) (harg h2)) ht_diff (abs_nonneg _) (by positivity)).trans_eq
        (by ring)
  rw [show phasePerturbScalar τ₀ ω₀ δτ₁ δω₁ - phasePerturbScalar τ₀ ω₀ δτ₂ δω₂ =
      -Complex.exp (-(Complex.I * (ω₀ : ℂ)) * (τ₀ : ℂ)) *
        ((phaseQuadErr t₁ - phaseQuadErr t₂) - Complex.I * (((δτ₁ * δω₁ - δτ₂ * δω₂ : ℝ) : ℂ)))
      by dsimp [phasePerturbScalar, t₁, t₂]; push_cast; ring,
    norm_mul, norm_neg, norm_exp_neg_I_mul_real, one_mul]
  have hI_prod : ‖Complex.I * (((δτ₁ * δω₁ - δτ₂ * δω₂ : ℝ) : ℂ))‖ ≤ 2 * r * dδ := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]; exact hprod_diff
  exact ((norm_sub_le _ _).trans (add_le_add hη hI_prod)).trans_eq (by ring)

private noncomputable def ddePerturbW {d : ℕ} (J₁ : Matrix (Fin d) (Fin d) ℝ)
    (τ₀ ω₀ : ℝ) (w : Fin d → WienerPeriodic 2) (δτ δω : ℝ) : Fin d → WienerPeriodic 1 :=
  (δω : ℂ) • vecDeriv w -
    vecMulWiener J₁ (vecShift 1 ((ω₀ + δω) * (τ₀ + δτ)) (vecEmbed w) -
      vecShift 1 (ω₀ * τ₀) (vecEmbed w))

private theorem norm_ddePerturbW_sub_le {d : ℕ} (J₁ : Matrix (Fin d) (Fin d) ℝ)
    {τ₀ ω₀ : ℝ} (hω₀ : 0 < ω₀) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    {w₁ w₂ : Fin d → WienerPeriodic 2} {δτ₁ δω₁ δτ₂ δω₂ : ℝ}
    (h1 : max ‖w₁‖ (max |δτ₁| |δω₁|) ≤ r) (h2 : max ‖w₂‖ (max |δτ₂| |δω₂|) ≤ r) :
    ‖ddePerturbW J₁ τ₀ ω₀ w₁ δτ₁ δω₁ - ddePerturbW J₁ τ₀ ω₀ w₂ δτ₂ δω₂‖ ≤
      (2 + 2 * (∑ i : Fin d, ∑ j : Fin d, |J₁ i j|) * (ω₀ + |τ₀| + 2)) * r *
        max ‖w₁ - w₂‖ (max |δτ₁ - δτ₂| |δω₁ - δω₂|) := by
  let δ := max ‖w₁ - w₂‖ (max |δτ₁ - δτ₂| |δω₁ - δω₂|)
  have hw₁ : ‖w₁‖ ≤ r := (le_max_left _ _).trans h1
  have hdw : ‖w₁ - w₂‖ ≤ δ := le_max_left _ _
  have hderiv_diff : ‖(δω₁ : ℂ) • vecDeriv w₁ - (δω₂ : ℂ) • vecDeriv w₂‖ ≤ 2 * r * δ := by
    rw [show (δω₁ : ℂ) • vecDeriv w₁ - (δω₂ : ℂ) • vecDeriv w₂ =
        ((δω₁ - δω₂ : ℝ) : ℂ) • vecDeriv w₁ + (δω₂ : ℂ) • vecDeriv (w₁ - w₂) by
      rw [vecDeriv_sub]; funext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply]
      rw [Complex.ofReal_sub, sub_smul, smul_sub]; abel]
    have h1' : ‖((δω₁ - δω₂ : ℝ) : ℂ) • vecDeriv w₁‖ ≤ r * δ := by
      rw [norm_ofReal_smul]; exact (mul_le_mul ((le_max_right _ _).trans (le_max_right _ _))
        ((norm_vecDeriv_le w₁).trans hw₁) (norm_nonneg _) (by positivity)).trans_eq (mul_comm _ _)
    have h2' : ‖(δω₂ : ℂ) • vecDeriv (w₁ - w₂)‖ ≤ r * δ := by
      rw [norm_ofReal_smul]
      exact mul_le_mul (((le_max_right _ _).trans (le_max_right _ _)).trans h2)
        ((norm_vecDeriv_le _).trans hdw) (norm_nonneg _) hr0
    exact ((norm_add_le _ _).trans (add_le_add h1' h2')).trans_eq (by ring)
  let θ₁ := (ω₀ + δω₁) * (τ₀ + δτ₁); let θ₂ := (ω₀ + δω₂) * (τ₀ + δτ₂); let θ₀ := ω₀ * τ₀
  have hθ₁₂ : |θ₁ - θ₂| ≤ (ω₀ + |τ₀| + 2) * δ :=
    (abs_prod_shift_sub_le hω₀ hr1 ((le_max_right _ _).trans h1)
      ((le_max_right _ _).trans h2)).trans (mul_le_mul_of_nonneg_left (le_max_right _ _)
      (by positivity))
  have hθ₂₀ : |θ₂ - θ₀| ≤ (ω₀ + |τ₀| + 2) * r := by
    simpa [θ₂, θ₀] using (abs_prod_shift_sub_le hω₀ hr1 ((le_max_right _ _).trans h2)
      (by simp [hr0] : max |(0 : ℝ)| |(0 : ℝ)| ≤ r)).trans
      (mul_le_mul_of_nonneg_left (by simpa using (le_max_right _ _).trans h2) (by positivity))
  have hshift_diff : ‖(vecShift 1 θ₁ (vecEmbed w₁) - vecShift 1 θ₀ (vecEmbed w₁)) -
      (vecShift 1 θ₂ (vecEmbed w₂) - vecShift 1 θ₀ (vecEmbed w₂))‖ ≤
      2 * (ω₀ + |τ₀| + 2) * r * δ := by
    rw [show (vecShift 1 θ₁ (vecEmbed w₁) - vecShift 1 θ₀ (vecEmbed w₁)) -
        (vecShift 1 θ₂ (vecEmbed w₂) - vecShift 1 θ₀ (vecEmbed w₂)) =
        (vecShift 1 θ₁ (vecEmbed w₁) - vecShift 1 θ₂ (vecEmbed w₁)) +
        (vecShift 1 θ₂ (vecEmbed (w₁ - w₂)) - vecShift 1 θ₀ (vecEmbed (w₁ - w₂))) by
      rw [vecEmbed_sub, vecShift_sub, vecShift_sub]; abel]
    refine (norm_add_le _ _).trans ((add_le_add (norm_vecShift_sub_vecShift_vecEmbed_le _ _ _)
      (norm_vecShift_sub_vecShift_vecEmbed_le _ _ _)).trans ?_)
    exact (add_le_add (mul_le_mul hθ₁₂ hw₁ (norm_nonneg _) (by positivity))
      (mul_le_mul hθ₂₀ hdw (norm_nonneg _) (by positivity))).trans_eq (by ring)
  rw [show ddePerturbW J₁ τ₀ ω₀ w₁ δτ₁ δω₁ - ddePerturbW J₁ τ₀ ω₀ w₂ δτ₂ δω₂ =
      ((δω₁ : ℂ) • vecDeriv w₁ - (δω₂ : ℂ) • vecDeriv w₂) -
        vecMulWiener J₁ ((vecShift 1 θ₁ (vecEmbed w₁) - vecShift 1 θ₀ (vecEmbed w₁)) -
          (vecShift 1 θ₂ (vecEmbed w₂) - vecShift 1 θ₀ (vecEmbed w₂))) by
    dsimp [ddePerturbW, θ₁, θ₂, θ₀]; simp only [vecMulWiener_sub]; abel]
  have hJ₁ := (norm_vecMulWiener_le J₁ _).trans (mul_le_mul_of_nonneg_left hshift_diff
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
  exact ((norm_sub_le _ _).trans (add_le_add hderiv_diff hJ₁)).trans_eq (by ring)

end VectorWienerOps

/-! ### Main Hopf bifurcation theorem -/

section HopfTheorem

private noncomputable def pairMode {d : ℕ} (k : ℕ) (v : Fin d → ℂ) : Fin d → WienerPeriodic k :=
  fun i ↦ single (ω := polyWeight k) 1 (v i) + single (ω := polyWeight k) (-1) (star (v i))

private theorem isRealSymm_pairMode {d k : ℕ} (v : Fin d → ℂ) (i : Fin d) :
    IsRealSymm (pairMode k v i) := fun n ↦ by
  rw [pairMode, coeff_add, coeff_add]
  by_cases h1 : n = 1
  · subst h1; simp [coeff_single_of_ne]
  · by_cases hm1 : n = -1
    · subst hm1; simp [coeff_single_of_ne]
    · rw [coeff_single_of_ne _ (by omega), coeff_single_of_ne _ (by omega),
        coeff_single_of_ne _ h1, coeff_single_of_ne _ hm1, add_zero, star_zero]

private theorem coeff_pairMode_one {d k : ℕ} (v : Fin d → ℂ) (i : Fin d) :
    (pairMode k v i).coeff 1 = v i := by
  rw [pairMode, coeff_add, coeff_single_self,
    coeff_single_of_ne _ (by decide : (1 : ℤ) ≠ -1), add_zero]

private theorem coeff_pairMode_of_ne {d k : ℕ} (v : Fin d → ℂ) (i : Fin d) {n : ℤ}
    (hn1 : n ≠ 1) (hnm1 : n ≠ -1) : (pairMode k v i).coeff n = 0 := by
  rw [pairMode, coeff_add, coeff_single_of_ne _ hn1, coeff_single_of_ne _ hnm1, add_zero]

private theorem pairMode_sub {d k : ℕ} (v₁ v₂ : Fin d → ℂ) :
    pairMode k v₁ - pairMode k v₂ = pairMode k (v₁ - v₂) :=
  funext fun i ↦ ext_coeff fun n ↦ by simp [pairMode, single_sub, star_sub]; ring

private theorem norm_pairMode_le {d k : ℕ} (v : Fin d → ℂ) :
    ‖pairMode k v‖ ≤ 2 * polyWeight k 1 * ‖v‖ :=
  (pi_norm_le_iff_of_nonneg (by have := (polyWeight_pos k 1).le; positivity)).mpr fun i ↦ by
    rw [pairMode, norm_single_add_single_of_ne (by decide : (1 : ℤ) ≠ -1), norm_star,
      polyWeight_neg]
    nlinarith [norm_le_pi_norm v i, polyWeight_pos k 1]

private theorem norm_coeff_one_le {k : ℕ} (a : WienerPeriodic k) : ‖a.coeff 1‖ ≤ ‖a‖ :=
  (le_mul_of_one_le_right (norm_nonneg _) (one_le_polyWeight k 1)).trans
    (norm_coeff_mul_weight_le a 1)

private theorem mulVec_conj_eq_star {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (v : Fin d → ℂ) :
    A.map star *ᵥ star v = star (A *ᵥ v) := by ext i; simp [Matrix.mulVec, dotProduct]

private theorem nonsing_inv_conj {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.det ≠ 0) :
    (A.map star)⁻¹ = A⁻¹.map star := by
  have hconj_det : (A.map star).det ≠ 0 := by rw [det_map_star]; simpa using hA
  have hprod : A.map star * A⁻¹.map star = 1 := by
    change A.map (starRingEnd ℂ) * A⁻¹.map (starRingEnd ℂ) = 1
    rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← map_mul,
      Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA), map_one]
  rw [← Matrix.mul_one (A.map star)⁻¹, ← hprod, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hconj_det), Matrix.one_mul]

private theorem exists_hopf_linear_rightInv {d : ℕ}
    (J₀ J₁ : Matrix (Fin d) (Fin d) ℝ) {τ₀ ω₀ : ℝ}
    (M Dz Dτ : Matrix (Fin d) (Fin d) ℂ) {v₀ w₀ : Fin d → ℂ}
    (hM_eq : M = discreteDelayCharMat J₀ J₁ τ₀ (Complex.I * (ω₀ : ℂ)))
    (K_pinv : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ))
    (hK_ortho : ∀ b : Fin d → ℂ, star v₀ ⬝ᵥ K_pinv b = 0)
    (hK_right : ∀ b : Fin d → ℂ, w₀ ⬝ᵥ b = 0 → M *ᵥ K_pinv b = b)
    (hαz_ne : (w₀ ⬝ᵥ (Dz *ᵥ v₀)) ≠ 0)
    (htrans_re_ne : ((w₀ ⬝ᵥ (Dτ *ᵥ v₀)) / (w₀ ⬝ᵥ (Dz *ᵥ v₀))).re ≠ 0)
    {C_inv : ℝ} (hC_inv_nn : 0 ≤ C_inv)
    (hdet_modes : ∀ n : ℤ, n ≠ 1 → n ≠ -1 →
      (discreteDelayCharMat J₀ J₁ τ₀ (Complex.I * ((n : ℝ) * ω₀ : ℂ))).det ≠ 0)
    (hmode_inv : ∀ n : ℤ, n ≠ 1 → n ≠ -1 → ∀ y : Fin d → ℂ,
      ‖(discreteDelayCharMat J₀ J₁ τ₀ (Complex.I * ((n : ℝ) * ω₀ : ℂ)))⁻¹ *ᵥ y‖ ≤
        (C_inv / (1 + |(n : ℝ)|)) * ‖y‖) :
    ∃ (invMap : (Fin d → WienerPeriodic 1) → (Fin d → WienerPeriodic 2) × ℝ × ℝ) (K_inv : ℝ),
      0 ≤ K_inv ∧ (∀ g₁ g₂, invMap (g₁ - g₂) = invMap g₁ - invMap g₂) ∧
      (∀ g, ‖invMap g‖ ≤ K_inv * ‖g‖) ∧
      (∀ g, (∀ i, IsRealSymm (g i)) → ∀ i, IsRealSymm ((invMap g).1 i)) ∧
      (∀ g, star v₀ ⬝ᵥ (fun i ↦ ((invMap g).1 i).coeff 1) = 0) ∧
      (∀ g, (∀ i, IsRealSymm (g i)) → ddeLinOp J₀ J₁ τ₀ ω₀ (invMap g).1 +
        ((invMap g).2.1 : ℂ) • pairMode 1 (Dτ *ᵥ v₀) +
        ((invMap g).2.2 : ℂ) • pairMode 1 (Complex.I • (Dz *ᵥ v₀)) = g) := by
  let αz := w₀ ⬝ᵥ (Dz *ᵥ v₀); let ατ := w₀ ⬝ᵥ (Dτ *ᵥ v₀)
  let Av := Dτ *ᵥ v₀; let Bv := Complex.I • (Dz *ᵥ v₀)
  let Alin := pairMode 1 Av; let Blin := pairMode 1 Bv
  let solveδτ : (Fin d → WienerPeriodic 1) → ℝ := fun g ↦
    ((w₀ ⬝ᵥ fun i ↦ (g i).coeff 1) / αz).re / (ατ / αz).re
  let solveδω : (Fin d → WienerPeriodic 1) → ℝ := fun g ↦
    ((w₀ ⬝ᵥ fun i ↦ (g i).coeff 1) / αz - ((solveδτ g : ℂ) * (ατ / αz))).im
  let mode1Res : (Fin d → WienerPeriodic 1) → (Fin d → ℂ) := fun g ↦
    (fun i ↦ (g i).coeff 1) - (solveδτ g : ℂ) • Av - (solveδω g : ℂ) • Bv
  let mode1W : (Fin d → WienerPeriodic 1) → (Fin d → ℂ) := fun g ↦ K_pinv (mode1Res g)
  let wCoeff : (Fin d → WienerPeriodic 1) → Fin d → ℤ → ℂ := fun g i n ↦
    if n = 1 then mode1W g i else if n = -1 then star (mode1W g i)
    else ((discreteDelayCharMat J₀ J₁ τ₀ (Complex.I * ((n : ℝ) * ω₀ : ℂ)))⁻¹ *ᵥ
      fun j ↦ (g j).coeff n) i
  let K_w0 : ℝ := ∑ i : Fin d, ‖w₀ i‖
  let K_δτ : ℝ := K_w0 / (‖αz‖ * |(ατ / αz).re|)
  let K_δω : ℝ := K_w0 / ‖αz‖ + K_δτ * ‖ατ / αz‖
  let K_m1 : ℝ := ‖K_pinv‖ * (1 + K_δτ * ‖Av‖ + K_δω * ‖Bv‖)
  let K_w : ℝ := 2 * polyWeight 2 1 * K_m1 + C_inv * (d : ℝ)
  let K_inv : ℝ := max K_w (max K_δτ K_δω)
  have hdot_le : ∀ g : Fin d → WienerPeriodic 1, ‖w₀ ⬝ᵥ fun i ↦ (g i).coeff 1‖ ≤ K_w0 * ‖g‖ :=
    fun g ↦ (norm_sum_le _ _).trans (by
      dsimp [K_w0]; rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ ↦ by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left ((norm_coeff_one_le (g i)).trans (norm_le_pi_norm g i))
          (norm_nonneg _))
  have hδτ_bound : ∀ g, |solveδτ g| ≤ K_δτ * ‖g‖ := fun g ↦ by
    dsimp [solveδτ, K_δτ]; rw [abs_div]
    exact (div_le_div_of_nonneg_right ((Complex.abs_re_le_norm _).trans ((norm_div _ _).le.trans
      (div_le_div_of_nonneg_right (hdot_le g) (norm_nonneg _)))) (abs_nonneg _)).trans_eq (by ring)
  have hδω_bound : ∀ g, |solveδω g| ≤ K_δω * ‖g‖ := fun g ↦ by
    dsimp [solveδω, K_δω]
    calc |((w₀ ⬝ᵥ fun i ↦ (g i).coeff 1) / αz - ((solveδτ g : ℂ) * (ατ / αz))).im|
        ≤ ‖w₀ ⬝ᵥ fun i ↦ (g i).coeff 1‖ / ‖αz‖ + |solveδτ g| * ‖ατ / αz‖ :=
          (Complex.abs_im_le_norm _).trans ((norm_sub_le _ _).trans_eq
            (by rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs]))
      _ ≤ (K_w0 * ‖g‖) / ‖αz‖ + (K_δτ * ‖g‖) * ‖ατ / αz‖ := by
          gcongr
          · exact hdot_le g
          · exact hδτ_bound g
      _ = (K_w0 / ‖αz‖ + K_δτ * ‖ατ / αz‖) * ‖g‖ := by ring
  have hm1_bound : ∀ g, ‖mode1W g‖ ≤ K_m1 * ‖g‖ := fun g ↦ by
    have hg1 : ‖fun i : Fin d ↦ (g i).coeff 1‖ ≤ ‖g‖ := (pi_norm_le_iff_of_nonneg
      (norm_nonneg g)).mpr fun i ↦ (norm_coeff_one_le (g i)).trans (norm_le_pi_norm g i)
    have hAv : ‖(solveδτ g : ℂ) • Av‖ ≤ K_δτ * ‖g‖ * ‖Av‖ := by
      rw [norm_ofReal_smul]; exact mul_le_mul_of_nonneg_right (hδτ_bound g) (norm_nonneg _)
    have hBv : ‖(solveδω g : ℂ) • Bv‖ ≤ K_δω * ‖g‖ * ‖Bv‖ := by
      rw [norm_ofReal_smul]; exact mul_le_mul_of_nonneg_right (hδω_bound g) (norm_nonneg _)
    have hres : ‖mode1Res g‖ ≤ (1 + K_δτ * ‖Av‖ + K_δω * ‖Bv‖) * ‖g‖ := by
      calc ‖mode1Res g‖
          ≤ ‖fun i ↦ (g i).coeff 1‖ + ‖(solveδτ g : ℂ) • Av‖ + ‖(solveδω g : ℂ) • Bv‖ :=
            (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
        _ ≤ ‖g‖ + K_δτ * ‖g‖ * ‖Av‖ + K_δω * ‖g‖ * ‖Bv‖ := by gcongr
        _ = (1 + K_δτ * ‖Av‖ + K_δω * ‖Bv‖) * ‖g‖ := by ring
    exact (K_pinv.le_opNorm _).trans ((mul_le_mul_of_nonneg_left hres (norm_nonneg K_pinv)).trans_eq
      (by dsimp [K_m1]; ring))
  let f1 : (Fin d → WienerPeriodic 1) → ℤ → ℝ := fun g n ↦
    if n = 1 ∨ n = -1 then ‖mode1W g‖ * polyWeight 2 1 else 0
  let f2 : (Fin d → WienerPeriodic 1) → ℤ → ℝ := fun g n ↦
    C_inv * ∑ j : Fin d, ‖(g j).coeff n‖ * polyWeight 1 n
  have hf1_sum : ∀ g, Summable (f1 g) := fun g ↦
    summable_of_ne_finset_zero (s := ({1, -1} : Finset ℤ)) fun n hn ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn; simp [f1, hn.1, hn.2]
  have hf2_sum : ∀ g, Summable (f2 g) := fun g ↦
    (summable_sum fun j _ ↦ (g j).summable_norm_mul_weight).mul_left C_inv
  have hwCoeff_maj : ∀ g i n, ‖wCoeff g i n‖ * polyWeight 2 n ≤ f1 g n + f2 g n := fun g i n ↦ by
    have hf2_nn : 0 ≤ f2 g n := mul_nonneg hC_inv_nn
      (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (polyWeight_pos 1 n).le)
    by_cases h1 : n = 1
    · subst h1; simpa [wCoeff, f1] using add_le_add (mul_le_mul_of_nonneg_right
        (norm_le_pi_norm (mode1W g) i) (polyWeight_pos 2 1).le) hf2_nn
    · by_cases hm1 : n = -1
      · subst hm1; simpa [wCoeff, f1, h1, norm_star, polyWeight_neg] using add_le_add
          (mul_le_mul_of_nonneg_right (norm_le_pi_norm (mode1W g) i) (polyWeight_pos 2 1).le) hf2_nn
      · have hw_eq : wCoeff g i n =
            ((discreteDelayCharMat J₀ J₁ τ₀ (Complex.I * ((n : ℝ) * ω₀ : ℂ)))⁻¹ *ᵥ
              fun j ↦ (g j).coeff n) i := by simp [wCoeff, h1, hm1]
        have hpw2 : polyWeight 2 n = (1 + |(n : ℝ)|) * polyWeight 1 n := by
          simp [polyWeight_def, pow_succ']
        have hgn_le : ‖fun j : Fin d ↦ (g j).coeff n‖ ≤ ∑ j : Fin d, ‖(g j).coeff n‖ :=
          (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)).mpr fun j ↦
            Finset.single_le_sum (f := fun j ↦ ‖(g j).coeff n‖) (fun _ _ ↦ norm_nonneg _)
              (Finset.mem_univ j)
        have h1n_pos : 0 < 1 + |(n : ℝ)| := by positivity
        rw [hw_eq, show f1 g n = 0 by simp [f1, h1, hm1], zero_add]
        calc _ ≤ ((C_inv / (1 + |(n : ℝ)|)) * ‖fun j ↦ (g j).coeff n‖) *
                ((1 + |(n : ℝ)|) * polyWeight 1 n) := by
              rw [← hpw2]; exact mul_le_mul_of_nonneg_right
                ((norm_le_pi_norm _ i).trans (hmode_inv n h1 hm1 _)) (polyWeight_pos 2 n).le
          _ = C_inv * (‖fun j ↦ (g j).coeff n‖ * polyWeight 1 n) := by field_simp [h1n_pos.ne']
          _ ≤ f2 g n := by dsimp [f2]; rw [← Finset.sum_mul]; gcongr; exact (polyWeight_pos 1 n).le
  have hwCoeff_summable : ∀ g i, Summable fun n : ℤ ↦ ‖wCoeff g i n‖ * polyWeight 2 n :=
    fun g i ↦ Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (norm_nonneg _) (polyWeight_pos 2 n).le)
      (hwCoeff_maj g i) ((hf1_sum g).add (hf2_sum g))
  let invMap : (Fin d → WienerPeriodic 1) → (Fin d → WienerPeriodic 2) × ℝ × ℝ := fun g ↦
    (fun i ↦ ofCoeff (ω := polyWeight 2) (wCoeff g i) (hwCoeff_summable g i), solveδτ g, solveδω g)
  have hsymm_w : ∀ g, (∀ i, IsRealSymm (g i)) → ∀ i, IsRealSymm ((invMap g).1 i) := by
    intro g hg i n; simp only [invMap, coeff_ofCoeff]
    by_cases h1 : n = 1
    · subst h1; simp [wCoeff]
    · by_cases hm1 : n = -1
      · subst hm1; simp [wCoeff]
      · have hn1 : -n ≠ 1 := fun h ↦ hm1 (by omega)
        have hnm1 : -n ≠ -1 := fun h ↦ h1 (by omega)
        rw [show wCoeff g i (-n) =
            ((discreteDelayCharMat J₀ J₁ τ₀ (Complex.I * ((-n : ℝ) * ω₀ : ℂ)))⁻¹ *ᵥ
              fun j ↦ (g j).coeff (-n)) i by simp [wCoeff, hn1, hnm1],
          show wCoeff g i n = ((discreteDelayCharMat J₀ J₁ τ₀ (Complex.I * ((n : ℝ) * ω₀ : ℂ)))⁻¹ *ᵥ
              fun j ↦ (g j).coeff n) i by simp [wCoeff, h1, hm1],
          show discreteDelayCharMat J₀ J₁ τ₀ (Complex.I * ((-n : ℝ) * ω₀ : ℂ)) =
            (discreteDelayCharMat J₀ J₁ τ₀ (Complex.I * ((n : ℝ) * ω₀ : ℂ))).map star by
            rw [show Complex.I * ((-n : ℝ) * ω₀ : ℂ) = star (Complex.I * ((n : ℝ) * ω₀ : ℂ)) by
              simp, ← discreteDelayCharMat_conj],
          show (fun j ↦ (g j).coeff (-n)) = star (fun j ↦ (g j).coeff n) by
            funext j; exact hg j n,
          nonsing_inv_conj _ (hdet_modes n h1 hm1), mulVec_conj_eq_star, Pi.star_apply]
  have hKw_nn : 0 ≤ K_w := by have := (polyWeight_pos 2 1).le; dsimp [K_w]; positivity
  refine ⟨invMap, K_inv, le_trans hKw_nn (le_max_left _ _), ?_, ?_, hsymm_w, ?_, ?_⟩
  · intro g₁ g₂
    have hd_dot : (w₀ ⬝ᵥ fun i ↦ (g₁ i - g₂ i).coeff 1) =
        (w₀ ⬝ᵥ fun i ↦ (g₁ i).coeff 1) - (w₀ ⬝ᵥ fun i ↦ (g₂ i).coeff 1) := by
      simp [dotProduct, mul_sub, Finset.sum_sub_distrib]
    have hδτ : solveδτ (g₁ - g₂) = solveδτ g₁ - solveδτ g₂ := by
      dsimp [solveδτ]; rw [hd_dot, sub_div, Complex.sub_re, sub_div]
    have hδω : solveδω (g₁ - g₂) = solveδω g₁ - solveδω g₂ := by
      dsimp [solveδω]; rw [hd_dot, hδτ, sub_div]; push_cast
      simp only [sub_mul, Complex.sub_im]; ring
    have hm1 : mode1W (g₁ - g₂) = mode1W g₁ - mode1W g₂ := by
      dsimp [mode1W]
      rw [show mode1Res (g₁ - g₂) = mode1Res g₁ - mode1Res g₂ by
        funext i; simp only [mode1Res, Pi.sub_apply, coeff_sub, hδτ, hδω, Pi.smul_apply,
          smul_eq_mul]; push_cast; ring, map_sub]
    refine Prod.ext (funext fun i ↦ ext_coeff fun n ↦ ?_) (Prod.ext hδτ hδω)
    dsimp only [invMap, Prod.fst_sub, Pi.sub_apply, wCoeff]
    rw [coeff_ofCoeff, coeff_sub, coeff_ofCoeff, coeff_ofCoeff]
    split_ifs with h1 hm1'
    · simp [hm1]
    · simp [hm1]
    · rw [show (fun j ↦ (g₁ j - g₂ j).coeff n) =
          (fun j ↦ (g₁ j).coeff n) - (fun j ↦ (g₂ j).coeff n) by funext j; simp,
        Matrix.mulVec_sub, Pi.sub_apply]
  · intro g
    have hw_le : ‖(invMap g).1‖ ≤ K_w * ‖g‖ :=
      (pi_norm_le_iff_of_nonneg (mul_nonneg hKw_nn (norm_nonneg g))).mpr fun i ↦ by
        rw [← tsum_norm_mul_weight]; simp only [invMap, coeff_ofCoeff]
        have hf1_tsum : ∑' n : ℤ, f1 g n = 2 * (‖mode1W g‖ * polyWeight 2 1) := by
          rw [tsum_eq_sum (s := ({1, -1} : Finset ℤ)) fun n hn ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
            simp [f1, hn.1, hn.2], Finset.sum_pair (by decide : (1 : ℤ) ≠ -1)]
          simp only [f1, true_or, or_true, ↓reduceIte]; ring
        have hf2_tsum : ∑' n : ℤ, f2 g n ≤ C_inv * (d : ℝ) * ‖g‖ := by
          dsimp [f2]; rw [tsum_mul_left,
            Summable.tsum_finsetSum fun j _ ↦ (g j).summable_norm_mul_weight]
          calc C_inv * ∑ j : Fin d, ∑' n : ℤ, ‖(g j).coeff n‖ * polyWeight 1 n
              = C_inv * ∑ j : Fin d, ‖g j‖ :=
                congrArg (C_inv * ·) (Finset.sum_congr rfl fun j _ ↦ (g j).tsum_norm_mul_weight)
            _ ≤ C_inv * ∑ _j : Fin d, ‖g‖ := mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum fun j _ ↦ norm_le_pi_norm g j) hC_inv_nn
            _ = C_inv * (d : ℝ) * ‖g‖ := by simp [mul_assoc]
        calc ∑' n : ℤ, ‖wCoeff g i n‖ * polyWeight 2 n
            ≤ ∑' n : ℤ, (f1 g n + f2 g n) :=
              (hwCoeff_summable g i).tsum_le_tsum (hwCoeff_maj g i) ((hf1_sum g).add (hf2_sum g))
          _ = ∑' n : ℤ, f1 g n + ∑' n : ℤ, f2 g n := (hf1_sum g).tsum_add (hf2_sum g)
          _ ≤ 2 * (K_m1 * ‖g‖ * polyWeight 2 1) + C_inv * (d : ℝ) * ‖g‖ :=
              add_le_add (hf1_tsum.le.trans (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (hm1_bound g) (polyWeight_pos 2 1).le) zero_le_two))
                hf2_tsum
          _ = K_w * ‖g‖ := by dsimp [K_w]; ring
    rw [Prod.norm_def, Prod.norm_def]
    exact max_le (hw_le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
      (max_le ((hδτ_bound g).trans (mul_le_mul_of_nonneg_right
          ((le_max_left _ _).trans (le_max_right _ _)) (norm_nonneg _)))
        ((hδω_bound g).trans (mul_le_mul_of_nonneg_right
          ((le_max_right _ _).trans (le_max_right _ _)) (norm_nonneg _))))
  · intro g
    rw [show (fun i ↦ ((invMap g).1 i).coeff 1) = mode1W g by funext i; simp [invMap, wCoeff]]
    exact hK_ortho (mode1Res g)
  · intro g hg
    have hsymm_lhs : ∀ i, IsRealSymm ((ddeLinOp J₀ J₁ τ₀ ω₀ (invMap g).1 +
        ((invMap g).2.1 : ℂ) • Alin + ((invMap g).2.2 : ℂ) • Blin) i) := fun i ↦
      ((isRealSymm_ddeLinOp J₀ J₁ τ₀ ω₀ (hsymm_w g hg) i).add
        ((isRealSymm_pairMode Av i).smul_real _)).add ((isRealSymm_pairMode Bv i).smul_real _)
    have hm1_dot : w₀ ⬝ᵥ mode1Res g = 0 := by
      let c : ℂ := w₀ ⬝ᵥ fun i ↦ (g i).coeff 1
      have hq : (solveδτ g : ℂ) * (ατ / αz) + Complex.I * (solveδω g : ℂ) = c / αz := by
        dsimp [solveδτ, solveδω]; apply Complex.ext
        · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero, Complex.I_re, Complex.I_im, mul_zero, add_zero]
          exact div_mul_cancel₀ _ htrans_re_ne
        · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, add_zero, Complex.I_re, Complex.I_im, zero_add]; ring
      have hcomb := congrArg (· * αz) hq
      rw [show ((solveδτ g : ℂ) * (ατ / αz) + Complex.I * (solveδω g : ℂ)) * αz =
          (solveδτ g : ℂ) * ατ + (solveδω g : ℂ) * (Complex.I * αz) by
        rw [add_mul, mul_assoc, div_mul_cancel₀ _ hαz_ne]; ring, div_mul_cancel₀ _ hαz_ne] at hcomb
      simp only [mode1Res, dotProduct_sub, dotProduct_smul, smul_eq_mul,
        show w₀ ⬝ᵥ Av = ατ from rfl,
        show w₀ ⬝ᵥ Bv = Complex.I * αz by dsimp [Bv, αz]; rw [dotProduct_smul, smul_eq_mul]]
      change c - (solveδτ g : ℂ) * ατ - (solveδω g : ℂ) * (Complex.I * αz) = 0
      rw [← hcomb]; ring
    have hm1_eq : ∀ i, ((ddeLinOp J₀ J₁ τ₀ ω₀ (invMap g).1 + ((invMap g).2.1 : ℂ) • Alin +
        ((invMap g).2.2 : ℂ) • Blin) i).coeff 1 = (g i).coeff 1 := fun i ↦ by
      simp only [Pi.add_apply, Pi.smul_apply, coeff_add, coeff_smul, coeff_ddeLinOp, Alin, Blin,
        coeff_pairMode_one, Int.cast_one, Complex.ofReal_one, one_mul,
        show (fun j ↦ ((invMap g).1 j).coeff 1) = mode1W g by funext j; simp [invMap, wCoeff]]
      have hM : (M *ᵥ mode1W g) i = mode1Res g i := congrFun (hK_right (mode1Res g) hm1_dot) i
      rw [← hM_eq, hM]; dsimp [mode1Res]; ring
    funext i; apply ext_coeff; intro n
    by_cases h1 : n = 1
    · subst h1; exact hm1_eq i
    · by_cases hm1 : n = -1
      · subst hm1; rw [hsymm_lhs i 1, hg i 1, hm1_eq i]
      · simp only [Pi.add_apply, Pi.smul_apply, coeff_add, coeff_smul, coeff_ddeLinOp,
          coeff_pairMode_of_ne _ i h1 hm1, mul_zero, add_zero]
        rw [show (fun j ↦ ((invMap g).1 j).coeff n) =
            (discreteDelayCharMat J₀ J₁ τ₀ (Complex.I * ((n : ℝ) * ω₀ : ℂ)))⁻¹ *ᵥ
              fun j ↦ (g j).coeff n by funext j; simp [invMap, wCoeff, h1, hm1],
          Matrix.mulVec_mulVec,
          Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hdet_modes n h1 hm1)),
          Matrix.one_mulVec]

private theorem hopf_contraction_fixedPoint {d : ℕ}
    (J₀ J₁ : Matrix (Fin d) (Fin d) ℝ) {τ₀ ω₀ : ℝ} (hω₀ : 0 < ω₀)
    (v₀ : Fin d → ℂ) (φ₀ : Fin d → WienerPeriodic 2) (Alin Blin : Fin d → WienerPeriodic 1)
    (hφ₀_symm : ∀ i, IsRealSymm (φ₀ i))
    (hφ₀_shift : ∀ dτ dω : ℝ, ddeLinOp J₀ J₁ (τ₀ + dτ) (ω₀ + dω) φ₀ = (dτ : ℂ) • Alin +
      (dω : ℂ) • Blin + pairMode 1 (phasePerturbScalar τ₀ ω₀ dτ dω • (J₁.map Complex.ofReal *ᵥ v₀)))
    (invMap : (Fin d → WienerPeriodic 1) → (Fin d → WienerPeriodic 2) × ℝ × ℝ)
    (hinv_sub : ∀ g₁ g₂, invMap (g₁ - g₂) = invMap g₁ - invMap g₂)
    {K_inv : ℝ} (hK_inv_nn : 0 ≤ K_inv) (hinv_bound : ∀ g, ‖invMap g‖ ≤ K_inv * ‖g‖)
    (hinv_symm : ∀ g, (∀ i, IsRealSymm (g i)) → ∀ i, IsRealSymm ((invMap g).1 i))
    (hinv_ortho : ∀ g, star v₀ ⬝ᵥ (fun i ↦ ((invMap g).1 i).coeff 1) = 0)
    (hinv_right : ∀ g, (∀ i, IsRealSymm (g i)) →
      ddeLinOp J₀ J₁ τ₀ ω₀ (invMap g).1 + ((invMap g).2.1 : ℂ) • Alin +
        ((invMap g).2.2 : ℂ) • Blin = g)
    (N_W : ∀ k : ℕ, (Fin d → WienerPeriodic k) → (Fin d → WienerPeriodic k) →
      (Fin d → WienerPeriodic k))
    {ρ₀ C_N : ℝ} (hρ₀ : 0 < ρ₀) (hC_N : 0 < C_N)
    (hNW_symm : ∀ k u v, (∀ i, IsRealSymm (u i)) → (∀ i, IsRealSymm (v i)) →
      max ‖u‖ ‖v‖ ≤ ρ₀ → ∀ i, IsRealSymm (N_W k u v i))
    (hNW_quad : ∀ k {ρ : ℝ}, 0 ≤ ρ → ρ ≤ ρ₀ → ∀ u v, max ‖u‖ ‖v‖ ≤ ρ →
      ‖N_W k u v‖ ≤ C_N * ρ ^ 2)
    (hNW_lip : ∀ k {ρ : ℝ}, 0 ≤ ρ → ρ ≤ ρ₀ → ∀ u₁ v₁ u₂ v₂,
      max ‖u₁‖ ‖v₁‖ ≤ ρ → max ‖u₂‖ ‖v₂‖ ≤ ρ →
      ‖N_W k u₁ v₁ - N_W k u₂ v₂‖ ≤ C_N * ρ * max ‖u₁ - u₂‖ ‖v₁ - v₂‖) :
    ∃ ε₀ > 0, ∃ C₁ > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
      ∃ (w : Fin d → WienerPeriodic 2) (δτ δω : ℝ),
        0 < ω₀ + δω ∧ max ‖w‖ (max |δτ| |δω|) ≤ C₁ * ε ∧ ‖w‖ ≤ 1 ∧ ε * (‖φ₀‖ + ‖w‖) ≤ ρ₀ ∧
        (∀ i, IsRealSymm (w i)) ∧ (star v₀ ⬝ᵥ (fun i ↦ (w i).coeff 1) = 0) ∧
        let u := (ε : ℂ) • (φ₀ + w)
        ddeLinOp J₀ J₁ (τ₀ + δτ) (ω₀ + δω) u =
          N_W 1 (vecEmbed u) (vecShift 1 ((ω₀ + δω) * (τ₀ + δτ)) (vecEmbed u)) := by
  let X := (Fin d → WienerPeriodic 2) × ℝ × ℝ
  let M_φ := ‖φ₀‖
  let K_φ := 2 * polyWeight 1 1 * ‖J₁.map Complex.ofReal *ᵥ v₀‖ *
    ((ω₀ + |τ₀| + 1) * (ω₀ + |τ₀| + 2) + 2)
  let K_w := 2 + 2 * (∑ i : Fin d, ∑ j : Fin d, |J₁ i j|) * (ω₀ + |τ₀| + 2)
  let L_q := (ω₀ + |τ₀| + 2) * (M_φ + 1) + 1
  let L_N' := C_N * (M_φ + 1) * L_q
  let C₀ := K_inv * (C_N * M_φ ^ 2)
  let C₁ := 2 * C₀ + 1
  let K_tot := K_inv * ((K_φ + K_w) * C₁ + L_N')
  have hC₁_pos : 0 < C₁ := by dsimp [C₁, C₀]; positivity
  have hK_tot_nn : 0 ≤ K_tot := by
    have := (polyWeight_pos 1 1).le; dsimp [K_tot, K_φ, K_w, L_N', L_q]; positivity
  let ε₀ : ℝ := min (1 / C₁) (min (ω₀ / (2 * C₁)) (min (ρ₀ / (M_φ + 1)) (1 / (2 * (K_tot + 1)))))
  refine ⟨ε₀, by dsimp [ε₀]; positivity, C₁, hC₁_pos, fun ε hε ↦ ?_⟩
  have hε_pos : 0 < ε := hε.1
  let r : ℝ := C₁ * ε
  have hr_pos : 0 < r := mul_pos hC₁_pos hε_pos
  have hr_le_one : r ≤ 1 :=
    (mul_le_mul_of_nonneg_left (hε.2.le.trans (min_le_left _ _)) hC₁_pos.le).trans_eq
      (mul_one_div_cancel hC₁_pos.ne')
  have hr_le_half_ω : r ≤ ω₀ / 2 :=
    (mul_le_mul_of_nonneg_left (hε.2.le.trans ((min_le_right _ _).trans (min_le_left _ _)))
      hC₁_pos.le).trans_eq (by field_simp [hC₁_pos.ne'])
  have hε_ball : ε * (M_φ + 1) ≤ ρ₀ :=
    (mul_le_mul_of_nonneg_right (hε.2.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_left _ _)))) (by positivity)).trans_eq (div_mul_cancel₀ _ (by positivity))
  have hK_lip_half : K_tot * ε ≤ 1 / 2 := by
    have h4 :=
      hε.2.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    calc K_tot * ε ≤ (K_tot + 1) * ε := by gcongr; linarith
      _ ≤ (K_tot + 1) * (1 / (2 * (K_tot + 1))) := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = 1 / 2 := by field_simp [show K_tot + 1 ≠ 0 by positivity]
  let S_ball : Set X :=
    { p : X | (∀ i, IsRealSymm (p.1 i)) ∧ (star v₀ ⬝ᵥ (fun i ↦ (p.1 i).coeff 1) = 0) ∧ ‖p‖ ≤ r }
  have hS_closed : IsClosed S_ball := by
    have h1 : IsClosed { p : X | ∀ i, IsRealSymm (p.1 i) } := by
      rw [show { p : X | ∀ i, IsRealSymm (p.1 i) } =
        ⋂ i : Fin d, (fun p : X ↦ p.1 i) ⁻¹' { a : WienerPeriodic 2 | IsRealSymm a } by ext p; simp]
      exact isClosed_iInter fun i ↦
        (isClosed_isRealSymm 2).preimage ((continuous_apply i).comp continuous_fst)
    have hcont_c1 : Continuous (fun a : WienerPeriodic 2 ↦ a.coeff 1) :=
      (LipschitzWith.of_dist_le_mul (K := 1) fun a b ↦ by
        rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← coeff_sub]
        exact norm_coeff_one_le (a - b)).continuous
    have hdot_cont : Continuous (fun p : X ↦ star v₀ ⬝ᵥ fun i ↦ (p.1 i).coeff 1) :=
      continuous_finsetSum Finset.univ fun i _ ↦
        continuous_const.mul (hcont_c1.comp ((continuous_apply i).comp continuous_fst))
    exact h1.inter ((isClosed_eq hdot_cont continuous_const).inter
      (by simpa only [Metric.closedBall, dist_zero_right] using
        Metric.isClosed_closedBall (x := (0 : X)) (ε := r)))
  let R_φ_fn : ℝ → ℝ → Fin d → WienerPeriodic 1 := fun δτ δω ↦
    pairMode 1 (phasePerturbScalar τ₀ ω₀ δτ δω • (J₁.map Complex.ofReal *ᵥ v₀))
  let q_fn : X → (Fin d → WienerPeriodic 1) × (Fin d → WienerPeriodic 1) := fun p ↦
    (vecEmbed (φ₀ + p.1), vecShift 1 ((ω₀ + p.2.2) * (τ₀ + p.2.1)) (vecEmbed (φ₀ + p.1)))
  let F_rhs : X → Fin d → WienerPeriodic 1 := fun p ↦
    -R_φ_fn p.2.1 p.2.2 - ddePerturbW J₁ τ₀ ω₀ p.1 p.2.1 p.2.2 +
      (ε⁻¹ : ℂ) • N_W 1 ((ε : ℂ) • (q_fn p).1) ((ε : ℂ) • (q_fn p).2)
  let Φ : X → X := fun p ↦ invMap (F_rhs p)
  have hq_norm : ∀ p ∈ S_ball,
      max ‖(ε : ℂ) • (q_fn p).1‖ ‖(ε : ℂ) • (q_fn p).2‖ ≤ ε * (M_φ + 1) := fun p hp ↦ by
    have hy : ‖φ₀ + p.1‖ ≤ M_φ + 1 :=
      (norm_add_le _ _).trans (by linarith [(le_max_left _ _).trans hp.2.2])
    refine max_le ?_ ?_ <;>
    · rw [norm_ofReal_smul_of_nonneg hε_pos.le]
      try rw [show ‖(q_fn p).2‖ = ‖vecEmbed (φ₀ + p.1)‖ from norm_vecShift_eq _ _]
      exact mul_le_mul_of_nonneg_left ((norm_vecEmbed_le _).trans hy) hε_pos.le
  have hq_lip : ∀ p₁ ∈ S_ball, ∀ p₂ ∈ S_ball,
      max ‖(q_fn p₁).1 - (q_fn p₂).1‖ ‖(q_fn p₁).2 - (q_fn p₂).2‖ ≤ L_q * ‖p₁ - p₂‖ := by
    intro p₁ hp₁ p₂ hp₂
    have hy₁ : ‖φ₀ + p₁.1‖ ≤ M_φ + 1 :=
      (norm_add_le _ _).trans (by linarith [(le_max_left _ _).trans hp₁.2.2])
    have hdw : ‖p₁.1 - p₂.1‖ ≤ ‖p₁ - p₂‖ := le_max_left _ _
    refine max_le ?_ ?_
    · dsimp [q_fn]; rw [← vecEmbed_sub, show (φ₀ + p₁.1) - (φ₀ + p₂.1) = p₁.1 - p₂.1 by abel]
      exact (norm_vecEmbed_le _).trans (hdw.trans (le_mul_of_one_le_left (norm_nonneg _)
        (by dsimp [L_q]; linarith [show 0 ≤ (ω₀ + |τ₀| + 2) * (M_φ + 1) by positivity])))
    · let θ₁ := (ω₀ + p₁.2.2) * (τ₀ + p₁.2.1); let θ₂ := (ω₀ + p₂.2.2) * (τ₀ + p₂.2.1)
      have hθ : |θ₁ - θ₂| ≤ (ω₀ + |τ₀| + 2) * ‖p₁ - p₂‖ :=
        (abs_prod_shift_sub_le hω₀ hr_le_one ((le_max_right _ _).trans hp₁.2.2)
          ((le_max_right _ _).trans hp₂.2.2)).trans
          (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
      dsimp [q_fn]
      change ‖vecShift 1 θ₁ (vecEmbed (φ₀ + p₁.1)) - vecShift 1 θ₂ (vecEmbed (φ₀ + p₂.1))‖ ≤ _
      rw [show vecShift 1 θ₁ (vecEmbed (φ₀ + p₁.1)) - vecShift 1 θ₂ (vecEmbed (φ₀ + p₂.1)) =
          (vecShift 1 θ₁ (vecEmbed (φ₀ + p₁.1)) - vecShift 1 θ₂ (vecEmbed (φ₀ + p₁.1))) +
            vecShift 1 θ₂ (vecEmbed (p₁.1 - p₂.1)) by
        rw [show p₁.1 - p₂.1 = (φ₀ + p₁.1) - (φ₀ + p₂.1) by abel, vecEmbed_sub, vecShift_sub]; abel]
      exact ((norm_add_le _ _).trans (add_le_add (norm_vecShift_sub_vecShift_vecEmbed_le _ _ _)
        (by rw [norm_vecShift_eq]; exact norm_vecEmbed_le _))).trans
        ((add_le_add (mul_le_mul hθ hy₁ (norm_nonneg _) (by positivity)) hdw).trans_eq
          (by dsimp [L_q]; ring))
  have hΦ_lip : ∀ p₁ ∈ S_ball, ∀ p₂ ∈ S_ball, ‖Φ p₁ - Φ p₂‖ ≤ (1 / 2 : ℝ) * ‖p₁ - p₂‖ := by
    intro p₁ hp₁ p₂ hp₂
    have hRφ : ‖R_φ_fn p₁.2.1 p₁.2.2 - R_φ_fn p₂.2.1 p₂.2.2‖ ≤ K_φ * r * ‖p₁ - p₂‖ := by
      dsimp [R_φ_fn]; rw [pairMode_sub, ← sub_smul]
      have hpw := (polyWeight_pos 1 1).le
      have hdp : max |p₁.2.1 - p₂.2.1| |p₁.2.2 - p₂.2.2| ≤ ‖p₁ - p₂‖ := le_max_right _ _
      have hsc := (norm_phasePerturbScalar_sub_le (τ₀ := τ₀) hω₀ hr_pos.le hr_le_one
        ((le_max_right _ _).trans hp₁.2.2) ((le_max_right _ _).trans hp₂.2.2)).trans
        (mul_le_mul_of_nonneg_left hdp (by positivity))
      exact (norm_pairMode_le _).trans (by
        rw [norm_smul]
        calc 2 * polyWeight 1 1 *
              (‖phasePerturbScalar τ₀ ω₀ p₁.2.1 p₁.2.2 - phasePerturbScalar τ₀ ω₀ p₂.2.1 p₂.2.2‖ *
                ‖J₁.map Complex.ofReal *ᵥ v₀‖)
            ≤ 2 * polyWeight 1 1 *
                ((((ω₀ + |τ₀| + 1) * (ω₀ + |τ₀| + 2) + 2) * r * ‖p₁ - p₂‖) *
                  ‖J₁.map Complex.ofReal *ᵥ v₀‖) := by gcongr
          _ = K_φ * r * ‖p₁ - p₂‖ := by dsimp [K_φ]; ring)
    have hRw : ‖ddePerturbW J₁ τ₀ ω₀ p₁.1 p₁.2.1 p₁.2.2 - ddePerturbW J₁ τ₀ ω₀ p₂.1 p₂.2.1 p₂.2.2‖ ≤
        K_w * r * ‖p₁ - p₂‖ :=
      (norm_ddePerturbW_sub_le J₁ (τ₀ := τ₀) hω₀ hr_pos.le hr_le_one hp₁.2.2 hp₂.2.2).trans_eq
        rfl
    have hN : ‖(ε⁻¹ : ℂ) • N_W 1 ((ε : ℂ) • (q_fn p₁).1) ((ε : ℂ) • (q_fn p₁).2) -
        (ε⁻¹ : ℂ) • N_W 1 ((ε : ℂ) • (q_fn p₂).1) ((ε : ℂ) • (q_fn p₂).2)‖ ≤
        L_N' * ε * ‖p₁ - p₂‖ := by
      rw [← smul_sub, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hε_pos.le]
      have hq_diff : max ‖(ε : ℂ) • (q_fn p₁).1 - (ε : ℂ) • (q_fn p₂).1‖
          ‖(ε : ℂ) • (q_fn p₁).2 - (ε : ℂ) • (q_fn p₂).2‖ ≤ ε * (L_q * ‖p₁ - p₂‖) := by
        rw [← smul_sub, ← smul_sub, norm_ofReal_smul_of_nonneg hε_pos.le,
          norm_ofReal_smul_of_nonneg hε_pos.le, ← mul_max_of_nonneg _ _ hε_pos.le]
        exact mul_le_mul_of_nonneg_left (hq_lip p₁ hp₁ p₂ hp₂) hε_pos.le
      exact (mul_le_mul_of_nonneg_left ((hNW_lip 1 (by positivity) hε_ball _ _ _ _
        (hq_norm p₁ hp₁) (hq_norm p₂ hp₂)).trans
        (mul_le_mul_of_nonneg_left hq_diff (by positivity)))
        (inv_nonneg.2 hε_pos.le)).trans_eq (by dsimp [L_N']; field_simp [hε_pos.ne'])
    have hF_diff : ‖F_rhs p₁ - F_rhs p₂‖ ≤ ((K_φ + K_w) * r + L_N' * ε) * ‖p₁ - p₂‖ := by
      have h12 : ‖-(R_φ_fn p₁.2.1 p₁.2.2 - R_φ_fn p₂.2.1 p₂.2.2) -
          (ddePerturbW J₁ τ₀ ω₀ p₁.1 p₁.2.1 p₁.2.2 -
            ddePerturbW J₁ τ₀ ω₀ p₂.1 p₂.2.1 p₂.2.2)‖ ≤ (K_φ + K_w) * r * ‖p₁ - p₂‖ :=
        ((norm_sub_le _ _).trans (add_le_add ((norm_neg _).trans_le hRφ) hRw)).trans_eq (by ring)
      rw [show F_rhs p₁ - F_rhs p₂ = (-(R_φ_fn p₁.2.1 p₁.2.2 - R_φ_fn p₂.2.1 p₂.2.2) -
          (ddePerturbW J₁ τ₀ ω₀ p₁.1 p₁.2.1 p₁.2.2 - ddePerturbW J₁ τ₀ ω₀ p₂.1 p₂.2.1 p₂.2.2)) +
          ((ε⁻¹ : ℂ) • N_W 1 ((ε : ℂ) • (q_fn p₁).1) ((ε : ℂ) • (q_fn p₁).2) -
            (ε⁻¹ : ℂ) • N_W 1 ((ε : ℂ) • (q_fn p₂).1) ((ε : ℂ) • (q_fn p₂).2)) by
        dsimp [F_rhs]; abel]
      exact ((norm_add_le _ _).trans (add_le_add h12 hN)).trans_eq (by ring)
    dsimp [Φ]; rw [← hinv_sub]
    exact (hinv_bound _).trans ((mul_le_mul_of_nonneg_left hF_diff hK_inv_nn).trans
      ((by dsimp [K_tot, r]; ring : K_inv * (((K_φ + K_w) * r + L_N' * ε) * ‖p₁ - p₂‖) =
        K_tot * ε * ‖p₁ - p₂‖).trans_le (mul_le_mul_of_nonneg_right hK_lip_half (norm_nonneg _))))
  have h0_mem : (0 : X) ∈ S_ball :=
    ⟨fun _ ↦ isRealSymm_zero, by simp [dotProduct], by simp [hr_pos.le]⟩
  have hΦ0_norm : ‖Φ 0‖ ≤ r / 2 := by
    have hq0_bd : max ‖(ε : ℂ) • (q_fn 0).1‖ ‖(ε : ℂ) • (q_fn 0).2‖ ≤ ε * M_φ := by
      rw [norm_ofReal_smul_of_nonneg hε_pos.le, norm_ofReal_smul_of_nonneg hε_pos.le]
      change max (ε * ‖vecEmbed (φ₀ + 0)‖) (ε * ‖vecShift 1 _ (vecEmbed (φ₀ + 0))‖) ≤ ε * M_φ
      rw [add_zero, norm_vecShift_eq]
      exact max_self _ |>.trans_le (mul_le_mul_of_nonneg_left (norm_vecEmbed_le φ₀) hε_pos.le)
    have hF0_eq : F_rhs 0 = (ε⁻¹ : ℂ) • N_W 1 ((ε : ℂ) • (q_fn 0).1) ((ε : ℂ) • (q_fn 0).2) := by
      dsimp [F_rhs]
      rw [show R_φ_fn 0 0 = 0 by
          dsimp [R_φ_fn]; rw [show phasePerturbScalar τ₀ ω₀ 0 0 = 0 by
            simp [phasePerturbScalar, phaseQuadErr], zero_smul]; funext i; simp [pairMode],
        show ddePerturbW J₁ τ₀ ω₀ 0 0 0 = 0 by funext i; simp [ddePerturbW, vecMulWiener]]; simp
    have hF0_norm : ‖F_rhs 0‖ ≤ C_N * M_φ ^ 2 * ε := by
      rw [hF0_eq, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hε_pos.le]
      exact (mul_le_mul_of_nonneg_left (hNW_quad 1 (by positivity)
        ((mul_le_mul_of_nonneg_left (by linarith : M_φ ≤ M_φ + 1) hε_pos.le).trans hε_ball)
        _ _ hq0_bd) (inv_nonneg.2 hε_pos.le)).trans_eq (by field_simp [hε_pos.ne'])
    exact (hinv_bound _).trans ((mul_le_mul_of_nonneg_left hF0_norm hK_inv_nn).trans
      ((by dsimp [C₀]; ring : K_inv * (C_N * M_φ ^ 2 * ε) = C₀ * ε).trans_le
        (by calc C₀ * ε ≤ (C₁ / 2) * ε := by gcongr; dsimp [C₁]; linarith
          _ = r / 2 := by dsimp [r]; ring)))
  have hF_symm : ∀ p ∈ S_ball, ∀ i, IsRealSymm (F_rhs p i) := fun p hp ↦ by
    have hy : ∀ i, IsRealSymm ((φ₀ + p.1) i) := fun i ↦ (hφ₀_symm i).add (hp.1 i)
    have hNW_s := hNW_symm 1 ((ε : ℂ) • (q_fn p).1) ((ε : ℂ) • (q_fn p).2)
      (fun i ↦ (hy i).embedWiener.smul_real ε)
      (fun i ↦ ((hy i).embedWiener.shiftOp _).smul_real ε) ((hq_norm p hp).trans hε_ball)
    intro i; have hNW_inv := (hNW_s i).smul_real ε⁻¹; rw [Complex.ofReal_inv] at hNW_inv
    exact ((isRealSymm_pairMode _ i).neg.sub (((hp.1 i).derivWiener.smul_real p.2.2).sub
      (isRealSymm_vecMulWiener J₁ (fun j ↦ ((hp.1 j).embedWiener.shiftOp _).sub
        ((hp.1 j).embedWiener.shiftOp _)) i))).add hNW_inv
  have hΦ_maps : MapsTo Φ S_ball S_ball := fun p hp ↦
    ⟨hinv_symm _ (hF_symm p hp), hinv_ortho _, by
      calc ‖Φ p‖ ≤ ‖Φ 0‖ + ‖Φ p - Φ 0‖ := by simpa using norm_add_le (Φ 0) (Φ p - Φ 0)
        _ ≤ r / 2 + (1 / 2 : ℝ) * ‖p - 0‖ := add_le_add hΦ0_norm (hΦ_lip p hp 0 h0_mem)
        _ ≤ r / 2 + (1 / 2 : ℝ) * r := by rw [sub_zero]; gcongr; exact hp.2.2
        _ = r := by ring⟩
  have hΦ_contr : ContractingWith (1 / 2 : ℝ≥0) (hΦ_maps.restrict Φ S_ball S_ball) :=
    ⟨by norm_num, fun x y ↦ by
      rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal]
      have hle : dist (Φ x.val) (Φ y.val) ≤ ((1 / 2 : ℝ≥0) : ℝ) * dist x.val y.val := by
        simpa only [dist_eq_norm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using
          hΦ_lip x.val x.property y.val y.property
      exact (ENNReal.ofReal_le_ofReal hle).trans (by rw [ENNReal.ofReal_mul (by norm_num)]; rfl)⟩
  obtain ⟨p_ε, hp_mem, hp_fix, -⟩ :=
    hΦ_contr.exists_fixedPoint' hS_closed.isComplete hΦ_maps h0_mem (edist_ne_top _ _)
  refine ⟨p_ε.1, p_ε.2.1, p_ε.2.2, ?_, hp_mem.2.2,
    ((le_max_left _ _).trans hp_mem.2.2).trans hr_le_one, ?_, hp_mem.1, hp_mem.2.1, ?_⟩
  · have hδω := (((le_max_right _ _).trans (le_max_right _ _)).trans hp_mem.2.2).trans hr_le_half_ω
    rw [Real.norm_eq_abs] at hδω; linarith [neg_abs_le p_ε.2.2]
  · have hw1 : ‖p_ε.1‖ ≤ 1 := ((le_max_left _ _).trans hp_mem.2.2).trans hr_le_one
    exact (mul_le_mul_of_nonneg_left (by linarith) hε_pos.le).trans hε_ball
  · have hlin_eq := hinv_right (F_rhs p_ε) (hF_symm p_ε hp_mem)
    rw [show invMap (F_rhs p_ε) = p_ε from hp_fix] at hlin_eq
    have hmove : ddeLinOp J₀ J₁ (τ₀ + p_ε.2.1) (ω₀ + p_ε.2.2) (φ₀ + p_ε.1) =
        (ε⁻¹ : ℂ) • N_W 1 ((ε : ℂ) • (q_fn p_ε).1) ((ε : ℂ) • (q_fn p_ε).2) := by
      rw [ddeLinOp_add, hφ₀_shift p_ε.2.1 p_ε.2.2,
        show ddeLinOp J₀ J₁ (τ₀ + p_ε.2.1) (ω₀ + p_ε.2.2) p_ε.1 =
          ddeLinOp J₀ J₁ τ₀ ω₀ p_ε.1 + ddePerturbW J₁ τ₀ ω₀ p_ε.1 p_ε.2.1 p_ε.2.2 by
          funext i; simp only [ddeLinOp, ddePerturbW, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
            vecMulWiener_sub]; rw [Complex.ofReal_add, add_smul]; abel]
      calc (p_ε.2.1 : ℂ) • Alin + (p_ε.2.2 : ℂ) • Blin + R_φ_fn p_ε.2.1 p_ε.2.2 +
              (ddeLinOp J₀ J₁ τ₀ ω₀ p_ε.1 + ddePerturbW J₁ τ₀ ω₀ p_ε.1 p_ε.2.1 p_ε.2.2)
          = (ddeLinOp J₀ J₁ τ₀ ω₀ p_ε.1 + (p_ε.2.1 : ℂ) • Alin + (p_ε.2.2 : ℂ) • Blin) +
              R_φ_fn p_ε.2.1 p_ε.2.2 + ddePerturbW J₁ τ₀ ω₀ p_ε.1 p_ε.2.1 p_ε.2.2 := by abel
        _ = (ε⁻¹ : ℂ) • N_W 1 ((ε : ℂ) • (q_fn p_ε).1) ((ε : ℂ) • (q_fn p_ε).2) := by
            rw [hlin_eq]; dsimp [F_rhs]; abel
    have hmul_ε := congrArg (fun z : Fin d → WienerPeriodic 1 ↦ (ε : ℂ) • z) hmove
    have hsmul_lin : (ε : ℂ) • ddeLinOp J₀ J₁ (τ₀ + p_ε.2.1) (ω₀ + p_ε.2.2) (φ₀ + p_ε.1) =
        ddeLinOp J₀ J₁ (τ₀ + p_ε.2.1) (ω₀ + p_ε.2.2) ((ε : ℂ) • (φ₀ + p_ε.1)) := by
      funext i; simp only [ddeLinOp, Pi.smul_apply, Pi.sub_apply, vecDeriv, vecEmbed, vecShift,
        vecMulWiener, map_smul, Finset.smul_sum, smul_sub, smul_smul, mul_comm (ε : ℂ)]
    rwa [hsmul_lin, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hε_pos.ne'), one_smul,
      show (ε : ℂ) • (q_fn p_ε).1 = vecEmbed ((ε : ℂ) • (φ₀ + p_ε.1)) by
        funext i; simp [q_fn, vecEmbed],
      show (ε : ℂ) • (q_fn p_ε).2 = vecShift 1 ((ω₀ + p_ε.2.2) * (τ₀ + p_ε.2.1))
        (vecEmbed ((ε : ℂ) • (φ₀ + p_ε.1))) by funext i; simp [q_fn, vecShift, vecEmbed]] at hmul_ε

private theorem periodic_solution_of_wiener_eq {d : ℕ}
    (J₀ J₁ : Matrix (Fin d) (Fin d) ℝ) (N : (Fin d → ℝ) × (Fin d → ℝ) → (Fin d → ℝ))
    (N_W : ∀ k : ℕ, (Fin d → WienerPeriodic k) → (Fin d → WienerPeriodic k) →
      (Fin d → WienerPeriodic k))
    (u : Fin d → WienerPeriodic 2) {τ ω : ℝ} (hω : 0 < ω)
    (hu_symm : ∀ i, IsRealSymm (u i)) (hu_mode1 : ∃ i₀ : Fin d, (u i₀).coeff 1 ≠ 0)
    (heq : ddeLinOp J₀ J₁ τ ω u = N_W 1 (vecEmbed u) (vecShift 1 (ω * τ) (vecEmbed u)))
    (heval_N : ∀ i s, evalFourierReal (N_W 1 (vecEmbed u) (vecShift 1 (ω * τ) (vecEmbed u)) i) s =
      N (fun j ↦ evalFourierReal (vecEmbed u j) s,
        fun j ↦ evalFourierReal (vecShift 1 (ω * τ) (vecEmbed u) j) s) i) :
    let x : ℝ → Fin d → ℝ := fun t i ↦ evalFourierReal (u i) (ω * t)
    Function.Periodic x (2 * Real.pi / ω) ∧ (∃ t₁ t₂ : ℝ, x t₁ ≠ x t₂) ∧
    (∀ t : ℝ, ‖x t‖ ≤ ‖u‖) ∧
    (∀ t : ℝ, HasDerivAt x (J₀ *ᵥ x t + J₁ *ᵥ x (t - τ) + N (x t, x (t - τ))) t) := by
  intro x
  refine ⟨fun t ↦ by
    ext i; dsimp [x]
    rw [show ω * (t + 2 * Real.pi / ω) = ω * t + 2 * Real.pi by field_simp [hω.ne'],
      evalFourierReal_periodic (u i)], ?_,
    fun t ↦ (pi_norm_le_iff_of_nonneg (norm_nonneg u)).mpr fun i ↦
      (abs_evalFourierReal_le (u i) (ω * t)).trans (norm_le_pi_norm u i), ?_⟩
  · obtain ⟨i₀, hi₀⟩ := hu_mode1
    obtain ⟨s₁, s₂, hne⟩ := not_const_of_coeff_one_ne_zero (hu_symm i₀) hi₀
    refine ⟨s₁ / ω, s₂ / ω, fun hxx ↦ hne ?_⟩
    have hxxi := congrFun hxx i₀; dsimp [x] at hxxi
    rwa [mul_div_cancel₀ _ hω.ne', mul_div_cancel₀ _ hω.ne'] at hxxi
  · intro t
    have harg0 : (fun j ↦ evalFourierReal (vecEmbed u j) (ω * t)) = x t := by
      ext j; simp [vecEmbed, x]
    have harg1 : (fun j ↦ evalFourierReal (vecShift 1 (ω * τ) (vecEmbed u) j) (ω * t)) =
        x (t - τ) := by
      ext j; simp only [vecShift, vecEmbed, evalFourierReal_shiftOp, evalFourierReal_embedWiener, x]
      congr 1; ring
    have hcoord : ∀ i : Fin d, HasDerivAt (fun s ↦ x s i)
        ((J₀ *ᵥ x t + J₁ *ᵥ x (t - τ) + N (x t, x (t - τ))) i) t := fun i ↦ by
      have h1 := (hasDerivAt_evalFourierReal (u i) (ω * t)).comp t
        (by simpa using (hasDerivAt_id t).const_mul ω)
      have hev_i := congrArg (fun a : WienerPeriodic 1 ↦ evalFourierReal a (ω * t)) (congrFun heq i)
      simp only [ddeLinOp, Pi.sub_apply, Pi.smul_apply, evalFourierReal_sub,
        evalFourierReal_smul_real, vecDeriv, evalFourierReal_vecMulWiener, heval_N i (ω * t),
        harg0, harg1] at hev_i
      exact h1.congr_deriv (by simp only [Pi.add_apply]; linarith)
    exact (hasFDerivAt_pi.mpr fun i ↦ (hcoord i).hasFDerivAt).hasDerivAt.congr_deriv
      (by ext i; simp)

/-- **Analytic Hopf Bifurcation Theorem for Discrete-Delay Differential Equations.**
For $x'(t) = J_0 x(t) + J_1 x(t - \tau) + N(x(t), x(t - \tau))$ with $N$ real-analytic at $(0, 0)$,
$N(0, 0) = 0$, $\mathrm{D}N(0, 0) = 0$, and characteristic matrix $\Delta(z, \tau) \coloneqq
z I_d - J_0 - e^{-z\tau} J_1$, assume at $(\tau_0, \omega_0)$ ($\omega_0 > 0$) that $i\omega_0$ is
a simple zero of $z \mapsto \det \Delta(z, \tau_0)$, transversality
$\mathrm{Re}(-\partial_\tau \det \Delta / \partial_z \det \Delta) \neq 0$ holds, and
$\det \Delta(i n \omega_0, \tau_0) \neq 0$ for all $n \neq 1$. Then there exist
$\varepsilon_0, C > 0$ such that every $\varepsilon \in (0, \varepsilon_0)$ yields a delay $\tau$,
frequency $\omega > 0$, and non-constant $(2\pi/\omega)$-periodic $C^1$ solution $x$ with
$|\tau - \tau_0| \le C\varepsilon$, $|\omega - \omega_0| \le C\varepsilon$, and
$\sup_t \|x(t)\| \le C\varepsilon$. -/
theorem exists_hopf_periodic_branch_discreteDelay {d : ℕ}
    (J₀ J₁ : Matrix (Fin d) (Fin d) ℝ) {τ₀ ω₀ : ℝ} (hω₀ : 0 < ω₀)
    (N : (Fin d → ℝ) × (Fin d → ℝ) → (Fin d → ℝ))
    (hN_an : AnalyticAt ℝ N (0, 0)) (hN_zero : N (0, 0) = 0) (hN_deriv : fderiv ℝ N (0, 0) = 0)
    (hroot : (discreteDelayCharMat J₀ J₁ τ₀ (Complex.I * (ω₀ : ℂ))).det = 0)
    (hsimple :
      deriv (fun z ↦ (discreteDelayCharMat J₀ J₁ τ₀ z).det) (Complex.I * (ω₀ : ℂ)) ≠ 0)
    (htrans :
      (-(deriv (fun τ ↦ (discreteDelayCharMat J₀ J₁ τ (Complex.I * (ω₀ : ℂ))).det) τ₀) /
        deriv (fun z ↦ (discreteDelayCharMat J₀ J₁ τ₀ z).det) (Complex.I * (ω₀ : ℂ))).re ≠ 0)
    (hnonres : ∀ n : ℕ, n ≠ 1 →
      (discreteDelayCharMat J₀ J₁ τ₀ (Complex.I * ((n : ℝ) * ω₀ : ℂ))).det ≠ 0) :
    ∃ ε₀ > 0, ∃ C > 0,
      ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
        ∃ (τ ω : ℝ) (x : ℝ → Fin d → ℝ),
          0 < ω ∧ |τ - τ₀| ≤ C * ε ∧ |ω - ω₀| ≤ C * ε ∧
          Function.Periodic x (2 * Real.pi / ω) ∧
          (∃ t₁ t₂ : ℝ, x t₁ ≠ x t₂) ∧
          (∀ t : ℝ, ‖x t‖ ≤ C * ε) ∧
          (∀ t : ℝ, HasDerivAt x (J₀ *ᵥ x t + J₁ *ᵥ x (t - τ) + N (x t, x (t - τ))) t) := by
  classical
  let z₀ : ℂ := Complex.I * (ω₀ : ℂ)
  let M : Matrix (Fin d) (Fin d) ℂ := discreteDelayCharMat J₀ J₁ τ₀ z₀
  let Dz : Matrix (Fin d) (Fin d) ℂ :=
    (1 : Matrix (Fin d) (Fin d) ℂ) +
      ((τ₀ : ℂ) * Complex.exp (-z₀ * (τ₀ : ℂ))) • J₁.map Complex.ofReal
  let Dτ : Matrix (Fin d) (Fin d) ℂ :=
    (z₀ * Complex.exp (-z₀ * (τ₀ : ℂ))) • J₁.map Complex.ofReal
  have hdz_eq := (hasDerivAt_det_discreteDelayCharMat_z J₀ J₁ τ₀ z₀).deriv
  have hdτ_eq := (hasDerivAt_det_discreteDelayCharMat_tau J₀ J₁ τ₀ z₀).deriv
  obtain ⟨v₀, w₀, hv₀, hw₀, hMv₀, hMw₀, hadj, hrank⟩ :=
    PaperLib.Matrix.exists_corankOne_nullVecs_of_det_eq_zero hroot fun h0 ↦
      (by rwa [← hdz_eq] : (M.adjugate * Dz).trace ≠ 0)
        (by rw [h0, Matrix.zero_mul, Matrix.trace_zero])
  obtain ⟨K_pinv, hK_ortho, hK_right, _⟩ :=
    PaperLib.Matrix.exists_corankOne_pinv M hrank hv₀ hw₀ hMv₀ hMw₀
  have hαz_eq : w₀ ⬝ᵥ (Dz *ᵥ v₀) = deriv (fun z ↦ (discreteDelayCharMat J₀ J₁ τ₀ z).det) z₀ := by
    rw [hdz_eq, hadj, Matrix.trace_vecMulVec_mul]
  have hατ_eq : w₀ ⬝ᵥ (Dτ *ᵥ v₀) = deriv (fun τ ↦ (discreteDelayCharMat J₀ J₁ τ z₀).det) τ₀ := by
    rw [hdτ_eq, hadj, Matrix.trace_vecMulVec_mul]
  have hαz_ne : (w₀ ⬝ᵥ (Dz *ᵥ v₀)) ≠ 0 := by rw [hαz_eq]; exact hsimple
  have htrans_re_ne : ((w₀ ⬝ᵥ (Dτ *ᵥ v₀)) / (w₀ ⬝ᵥ (Dz *ᵥ v₀))).re ≠ 0 := by
    have hneg : (-((w₀ ⬝ᵥ (Dτ *ᵥ v₀)) / (w₀ ⬝ᵥ (Dz *ᵥ v₀)))).re ≠ 0 := by
      simpa only [hαz_eq, hατ_eq, neg_div] using htrans
    simpa only [Complex.neg_re, neg_ne_zero] using hneg
  obtain ⟨C_inv, hC_inv_nn, hdet_modes, hmode_inv⟩ := exists_mode_inv_bound J₀ J₁ hω₀ hnonres
  obtain ⟨invMap, K_inv, hK_inv_nn, hinv_sub, hinv_bound, hinv_symm, hinv_ortho, hinv_right⟩ :=
    exists_hopf_linear_rightInv J₀ J₁ M Dz Dτ rfl K_pinv hK_ortho hK_right
      hαz_ne htrans_re_ne hC_inv_nn hdet_modes hmode_inv
  let φ₀ : Fin d → WienerPeriodic 2 := pairMode 2 v₀
  let Alin : Fin d → WienerPeriodic 1 := pairMode 1 (Dτ *ᵥ v₀)
  let Blin : Fin d → WienerPeriodic 1 := pairMode 1 (Complex.I • (Dz *ᵥ v₀))
  have hφ₀_symm : ∀ i, IsRealSymm (φ₀ i) := isRealSymm_pairMode v₀
  have hφ₀_shift : ∀ dτ dω : ℝ, ddeLinOp J₀ J₁ (τ₀ + dτ) (ω₀ + dω) φ₀ = (dτ : ℂ) • Alin +
      (dω : ℂ) • Blin +
        pairMode 1 (phasePerturbScalar τ₀ ω₀ dτ dω • (J₁.map Complex.ofReal *ᵥ v₀)) := by
    intro dτ dω
    have hmat_id : discreteDelayCharMat J₀ J₁ (τ₀ + dτ) (Complex.I * ((ω₀ + dω : ℝ) : ℂ)) =
        M + (dτ : ℂ) • Dτ + (dω : ℂ) • (Complex.I • Dz) +
          phasePerturbScalar τ₀ ω₀ dτ dω • J₁.map Complex.ofReal := by
      ext r c
      have hexp_split :
          Complex.exp (-(Complex.I * ((ω₀ + dω : ℝ) : ℂ)) * ((τ₀ + dτ : ℝ) : ℂ)) =
            Complex.exp (-z₀ * (τ₀ : ℂ)) *
              Complex.exp (-Complex.I * ((ω₀ * dτ + τ₀ * dω + dτ * dω : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; simp [z₀]; ring
      simp only [discreteDelayCharMat_def, M, Dτ, Dz, z₀, phasePerturbScalar, phaseQuadErr,
        Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      rw [hexp_split]; push_cast; ring
    have h1_eq : ∀ i, (ddeLinOp J₀ J₁ (τ₀ + dτ) (ω₀ + dω) φ₀ i).coeff 1 =
        (((dτ : ℂ) • Alin + (dω : ℂ) • Blin + pairMode 1
          (phasePerturbScalar τ₀ ω₀ dτ dω • (J₁.map Complex.ofReal *ᵥ v₀))) i).coeff 1 := fun i ↦ by
      rw [coeff_ddeLinOp, show (fun j ↦ (φ₀ j).coeff 1) = v₀ from funext (coeff_pairMode_one v₀)]
      simp only [Int.cast_one, Complex.ofReal_one, one_mul, hmat_id, Matrix.add_mulVec,
        Matrix.smul_mulVec, show M *ᵥ v₀ = 0 from hMv₀, zero_add, Pi.add_apply, Pi.smul_apply,
        coeff_add, coeff_smul, Alin, Blin, coeff_pairMode_one, smul_eq_mul]
    have hsymm_rhs : ∀ i, IsRealSymm (((dτ : ℂ) • Alin + (dω : ℂ) • Blin + pairMode 1
        (phasePerturbScalar τ₀ ω₀ dτ dω • (J₁.map Complex.ofReal *ᵥ v₀))) i) := fun i ↦
      (((isRealSymm_pairMode _ i).smul_real dτ).add ((isRealSymm_pairMode _ i).smul_real dω)).add
        (isRealSymm_pairMode _ i)
    funext i; apply ext_coeff; intro n
    by_cases h1 : n = 1
    · subst h1; exact h1_eq i
    · by_cases hm1 : n = -1
      · subst hm1
        rw [isRealSymm_ddeLinOp J₀ J₁ (τ₀ + dτ) (ω₀ + dω) hφ₀_symm i 1, hsymm_rhs i 1, h1_eq i]
      · rw [coeff_ddeLinOp, show (fun j ↦ (φ₀ j).coeff n) = 0 from
            funext fun j ↦ coeff_pairMode_of_ne v₀ j h1 hm1, Matrix.mulVec_zero, Pi.zero_apply]
        simp only [Alin, Blin, Pi.add_apply, Pi.smul_apply, coeff_add, coeff_smul,
          coeff_pairMode_of_ne _ i h1 hm1, mul_zero, add_zero]
  obtain ⟨N_W, ρ₀, C_N, hρ₀, hC_N, hNW_symm, hNW_quad, hNW_lip, heval_N⟩ :=
    PaperLib.Analysis.ODE.DelayDifferential.exists_analyticWienerLift_prod
      N hN_an hN_zero hN_deriv
  obtain ⟨ε₀, hε₀, C₁, hC₁, hfp⟩ :=
    hopf_contraction_fixedPoint J₀ J₁ hω₀ v₀ φ₀ Alin Blin hφ₀_symm hφ₀_shift invMap hinv_sub
      hK_inv_nn hinv_bound hinv_symm hinv_ortho hinv_right N_W hρ₀ hC_N hNW_symm hNW_quad hNW_lip
  let C : ℝ := max C₁ (‖φ₀‖ + 1)
  refine ⟨ε₀, hε₀, C, lt_of_lt_of_le hC₁ (le_max_left _ _), fun ε hε ↦ ?_⟩
  obtain ⟨w, δτ, δω, hω_pos, hbd, hw1, hball, hw_symm, hw_ortho, hsol_eq⟩ := hfp ε hε
  let τ : ℝ := τ₀ + δτ; let ω : ℝ := ω₀ + δω; let u : Fin d → WienerPeriodic 2 := (ε : ℂ) • (φ₀ + w)
  have hu_symm : ∀ i, IsRealSymm (u i) := fun i ↦ ((hφ₀_symm i).add (hw_symm i)).smul_real ε
  have hu_mode1 : ∃ i₀ : Fin d, (u i₀).coeff 1 ≠ 0 := by
    have hdot_pos : star v₀ ⬝ᵥ (fun i ↦ (u i).coeff 1) ≠ 0 := by
      rw [show (fun i : Fin d ↦ (u i).coeff 1) = (ε : ℂ) • (v₀ + fun i ↦ (w i).coeff 1) by
          funext i
          rw [show u i = (ε : ℂ) • (φ₀ i + w i) from rfl, coeff_smul, coeff_add,
            show (φ₀ i).coeff 1 = v₀ i from coeff_pairMode_one v₀ i,
            Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_add],
        dotProduct_smul, dotProduct_add, hw_ortho, add_zero, smul_eq_mul]
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv₀
      have hpos : 0 < ∑ i : Fin d, Complex.normSq (v₀ i) := Finset.sum_pos'
        (fun _ _ ↦ Complex.normSq_nonneg _) ⟨i₀, Finset.mem_univ _, Complex.normSq_pos.mpr hi₀⟩
      have heq : star v₀ ⬝ᵥ v₀ = ((∑ i : Fin d, Complex.normSq (v₀ i) : ℝ) : ℂ) := by
        simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
          Complex.normSq_eq_norm_sq, Complex.ofReal_sum, Complex.ofReal_pow]
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hε.1.ne')
        (by rw [heq]; exact Complex.ofReal_ne_zero.mpr hpos.ne')
    by_contra hzero; push Not at hzero; exact hdot_pos (by simp [dotProduct, hzero])
  have heval_u : ∀ i s, evalFourierReal (N_W 1 (vecEmbed u) (vecShift 1 (ω * τ) (vecEmbed u)) i) s =
      N (fun j ↦ evalFourierReal (vecEmbed u j) s,
        fun j ↦ evalFourierReal (vecShift 1 (ω * τ) (vecEmbed u) j) s) i := by
    have hu_norm : max ‖vecEmbed u‖ ‖vecShift 1 (ω * τ) (vecEmbed u)‖ ≤ ρ₀ := by
      have hu2 : ‖u‖ ≤ ρ₀ := by
        change ‖(ε : ℂ) • (φ₀ + w)‖ ≤ ρ₀; rw [norm_ofReal_smul_of_nonneg hε.1.le]
        exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) hε.1.le).trans hball
      rw [norm_vecShift_eq]
      exact max_le ((norm_vecEmbed_le u).trans hu2) ((norm_vecEmbed_le u).trans hu2)
    exact heval_N 1 _ _ (fun i ↦ (hu_symm i).embedWiener)
      (fun i ↦ (hu_symm i).embedWiener.shiftOp _) hu_norm
  obtain ⟨hper, hnc, hnorm_x, hderiv_x⟩ :=
    periodic_solution_of_wiener_eq J₀ J₁ N N_W u hω_pos hu_symm hu_mode1 hsol_eq heval_u
  refine ⟨τ, ω, fun t i ↦ evalFourierReal (u i) (ω * t), hω_pos, ?_, ?_, hper, hnc, ?_, hderiv_x⟩
  · calc |τ - τ₀| = |δτ| := by simp [τ]
      _ ≤ C₁ * ε := ((le_max_left _ _).trans (le_max_right _ _)).trans hbd
      _ ≤ C * ε := mul_le_mul_of_nonneg_right (le_max_left _ _) hε.1.le
  · calc |ω - ω₀| = |δω| := by simp [ω]
      _ ≤ C₁ * ε := ((le_max_right _ _).trans (le_max_right _ _)).trans hbd
      _ ≤ C * ε := mul_le_mul_of_nonneg_right (le_max_left _ _) hε.1.le
  · intro t
    have hu_norm : ‖u‖ ≤ C * ε := by
      change ‖(ε : ℂ) • (φ₀ + w)‖ ≤ C * ε; rw [norm_ofReal_smul_of_nonneg hε.1.le]
      calc ε * ‖φ₀ + w‖ ≤ ε * (‖φ₀‖ + 1) :=
            mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (by linarith)) hε.1.le
        _ ≤ C * ε := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) hε.1.le
    exact (hnorm_x t).trans hu_norm

end HopfTheorem

/-! ### Positive and sharpness witnesses -/

section Witnesses

private theorem hasFDerivAt_zero_of_norm_le_cubic {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : E → ℝ} (hg0 : g 0 = 0) {C : ℝ} (hC : 0 < C)
    (hbd : ∀ x : E, ‖g x‖ ≤ C * ‖x‖ ^ 3) : HasFDerivAt g (0 : E →L[ℝ] ℝ) 0 := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]; intro c hc
  filter_upwards [Metric.ball_mem_nhds (0 : E) (Real.sqrt_pos.mpr (div_pos hc hC))] with x hx
  rw [Metric.mem_ball, dist_zero_right] at hx; simp only [zero_add, hg0, sub_zero, zero_apply]
  have hsq : ‖x‖ ^ 2 ≤ c / C := by
    simpa [Real.sq_sqrt (div_pos hc hC).le] using pow_le_pow_left₀ (norm_nonneg x) hx.le 2
  calc ‖g x‖ ≤ C * ‖x‖ ^ 2 * ‖x‖ := (hbd x).trans_eq (by ring)
    _ ≤ C * (c / C) * ‖x‖ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsq hC.le) (norm_nonneg _)
    _ = c * ‖x‖ := by field_simp [hC.ne']

/-- **Positive Hopf witness: delayed cubic oscillator `x'(t) = -x(t - τ) - x(t)^3`.**
At `τ₀ = π / 2` and `ω₀ = 1`, all spectral Hopf and analyticity hypotheses hold, yielding a genuine
family of non-constant periodic solutions for small amplitudes. -/
theorem wright_delayed_cubic_hopf_witness :
    let J₀ : Matrix (Fin 1) (Fin 1) ℝ := 0
    let J₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (-1 : ℝ)
    let τ₀ : ℝ := Real.pi / 2
    let ω₀ : ℝ := 1
    let N : (Fin 1 → ℝ) × (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun p _ ↦ -(p.1 0) ^ 3
    ∃ ε₀ > 0, ∃ C > 0,
      ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
        ∃ (τ ω : ℝ) (x : ℝ → Fin 1 → ℝ),
          0 < ω ∧ |τ - τ₀| ≤ C * ε ∧ |ω - ω₀| ≤ C * ε ∧
          Function.Periodic x (2 * Real.pi / ω) ∧
          (∃ t₁ t₂ : ℝ, x t₁ ≠ x t₂) ∧
          (∀ t : ℝ, ‖x t‖ ≤ C * ε) ∧
          (∀ t : ℝ, HasDerivAt x (J₀ *ᵥ x t + J₁ *ᵥ x (t - τ) + N (x t, x (t - τ))) t) := by
  intro J₀ J₁ τ₀ ω₀ N
  have hdet_eq : ∀ τ : ℝ, ∀ z : ℂ,
      (discreteDelayCharMat J₀ J₁ τ z).det = z + Complex.exp (-z * (τ : ℂ)) := fun τ z ↦ by
    rw [Matrix.det_fin_one]; simp [J₀, J₁, discreteDelayCharMat_def, sub_eq_add_neg]
  have hexp_crit : Complex.exp (-(Complex.I * (1 : ℂ)) * (τ₀ : ℂ)) = -Complex.I := by
    rw [show -(Complex.I * (1 : ℂ)) * (τ₀ : ℂ) = -((Real.pi : ℂ) / 2 * Complex.I) by
        dsimp [τ₀]; push_cast; ring,
      Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  let P₁ := ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) (Fin 1 → ℝ)
  let P₀ : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0
  have hN_an : AnalyticAt ℝ N (0, 0) :=
    AnalyticAt.pi fun _ ↦ (((P₀.comp P₁).analyticAt (0, 0)).pow 3).neg
  have hN_zero : N (0, 0) = 0 := by ext i; simp [N]
  have hN_deriv : fderiv ℝ N (0, 0) = 0 := by
    have hd : HasFDerivAt N
        (ContinuousLinearMap.pi fun _ ↦ (0 : (Fin 1 → ℝ) × (Fin 1 → ℝ) →L[ℝ] ℝ)) (0, 0) := by
      rw [hasFDerivAt_pi]; intro _
      refine hasFDerivAt_zero_of_norm_le_cubic (by simp) one_pos fun p ↦ ?_
      simp only [norm_neg, norm_pow, Real.norm_eq_abs, one_mul]
      exact pow_le_pow_left₀ (abs_nonneg _) ((norm_le_pi_norm p.1 0).trans (le_max_left _ _)) 3
    rw [hd.fderiv]; ext p i <;> simp
  have hroot : (discreteDelayCharMat J₀ J₁ τ₀ (Complex.I * (ω₀ : ℂ))).det = 0 := by
    rw [hdet_eq]; dsimp [ω₀]; rw [hexp_crit]; ring
  have hdz_val : deriv (fun z ↦ (discreteDelayCharMat J₀ J₁ τ₀ z).det) (Complex.I * (ω₀ : ℂ)) =
      1 + (τ₀ : ℂ) * Complex.I := by
    rw [show (fun z ↦ (discreteDelayCharMat J₀ J₁ τ₀ z).det) =
      fun z ↦ z + Complex.exp (-z * (τ₀ : ℂ)) from funext (hdet_eq τ₀)]
    have h2 : HasDerivAt (fun z : ℂ ↦ -z * (τ₀ : ℂ)) (-(τ₀ : ℂ)) (Complex.I * (ω₀ : ℂ)) := by
      simpa using (hasDerivAt_id (Complex.I * (ω₀ : ℂ))).neg.mul_const (τ₀ : ℂ)
    exact ((hasDerivAt_id (Complex.I * (ω₀ : ℂ))).add h2.cexp).deriv.trans (by
      dsimp [ω₀]; rw [hexp_crit]; ring)
  have hsimple :
      deriv (fun z ↦ (discreteDelayCharMat J₀ J₁ τ₀ z).det) (Complex.I * (ω₀ : ℂ)) ≠ 0 := by
    rw [hdz_val]; intro h0; have hre := congrArg Complex.re h0; simp at hre
  have hdτ_val :
      deriv (fun τ ↦ (discreteDelayCharMat J₀ J₁ τ (Complex.I * (ω₀ : ℂ))).det) τ₀ = -1 := by
    rw [show (fun τ : ℝ ↦ (discreteDelayCharMat J₀ J₁ τ (Complex.I * (ω₀ : ℂ))).det) =
        fun τ : ℝ ↦ Complex.I * (ω₀ : ℂ) + Complex.exp (-(Complex.I * (ω₀ : ℂ)) * (τ : ℂ)) from
        funext fun τ ↦ hdet_eq τ _,
      ((hasDerivAt_exp_neg_mul_real (Complex.I * (ω₀ : ℂ)) τ₀).const_add _).deriv]
    dsimp [ω₀]; rw [hexp_crit]; ring_nf; rw [Complex.I_sq]
  have htrans : (-(deriv (fun τ ↦ (discreteDelayCharMat J₀ J₁ τ (Complex.I * (ω₀ : ℂ))).det) τ₀) /
      deriv (fun z ↦ (discreteDelayCharMat J₀ J₁ τ₀ z).det) (Complex.I * (ω₀ : ℂ))).re ≠ 0 := by
    rw [hdτ_val, hdz_val, neg_neg, one_div, Complex.inv_re,
      show (1 + (τ₀ : ℂ) * Complex.I).re = 1 by simp]
    exact (div_pos one_pos (Complex.normSq_pos.mpr fun h0 ↦ by
      have hre := congrArg Complex.re h0; simp at hre)).ne'
  have hnonres : ∀ n : ℕ, n ≠ 1 →
      (discreteDelayCharMat J₀ J₁ τ₀ (Complex.I * ((n : ℝ) * ω₀ : ℂ))).det ≠ 0 := fun n hn1 ↦ by
    rw [hdet_eq]
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [ω₀]
    · intro h0
      have hnorm_lhs : 2 ≤ ‖Complex.I * ((n : ℝ) * ω₀ : ℂ)‖ := by
        rw [norm_mul, Complex.norm_I, one_mul, ← Complex.ofReal_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg (by dsimp [ω₀]; positivity)]
        dsimp [ω₀]; rw [mul_one]; exact_mod_cast (by omega : 2 ≤ n)
      rw [eq_neg_of_add_eq_zero_left h0, norm_neg, ← Complex.ofReal_mul,
        norm_exp_neg_I_mul_real] at hnorm_lhs
      norm_num at hnorm_lhs
  exact exists_hopf_periodic_branch_discreteDelay J₀ J₁ (by norm_num) N hN_an hN_zero hN_deriv
    hroot hsimple htrans hnonres

/-- **Sharpness of transversality: damped planar harmonic oscillator.**
For `J₀ = [[0, -1], [1, 0]]`, `J₁ = 0`, `N(u, v) = -(u₀^2 + u₁^2) u`, and `(τ₀, ω₀) = (1, 1)`,
all hypotheses of `ODE.exists_hopf_periodic_branch_discreteDelay` hold except transversality
(`∂_τ det Δ = 0`). Yet the energy `E(t) = x₀(t)^2 + x₁(t)^2` satisfies `E'(t) = -2 E(t)^2 ≤ 0`, so
every periodic solution vanishes identically (`x = 0`) and no non-constant periodic orbit exists. -/
theorem sharpness_no_periodic_orbit_when_transversality_fails :
    let J₀ : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then (-1 : ℝ) else if i = 1 ∧ j = 0 then 1 else 0
    let J₁ : Matrix (Fin 2) (Fin 2) ℝ := 0
    let τ₀ : ℝ := 1; let ω₀ : ℝ := 1
    let N : (Fin 2 → ℝ) × (Fin 2 → ℝ) → (Fin 2 → ℝ) :=
      fun p i ↦ -((p.1 0) ^ 2 + (p.1 1) ^ 2) * p.1 i
    AnalyticAt ℝ N (0, 0) ∧ N (0, 0) = 0 ∧ fderiv ℝ N (0, 0) = 0 ∧
      (discreteDelayCharMat J₀ J₁ τ₀ (Complex.I * (ω₀ : ℂ))).det = 0 ∧
      deriv (fun z ↦ (discreteDelayCharMat J₀ J₁ τ₀ z).det) (Complex.I * (ω₀ : ℂ)) ≠ 0 ∧
      (∀ n : ℕ, n ≠ 1 →
        (discreteDelayCharMat J₀ J₁ τ₀ (Complex.I * ((n : ℝ) * ω₀ : ℂ))).det ≠ 0) ∧
      (-(deriv (fun τ ↦ (discreteDelayCharMat J₀ J₁ τ (Complex.I * (ω₀ : ℂ))).det) τ₀) /
        deriv (fun z ↦ (discreteDelayCharMat J₀ J₁ τ₀ z).det) (Complex.I * (ω₀ : ℂ))).re = 0 ∧
      ∀ (τ ω : ℝ) (x : ℝ → Fin 2 → ℝ), 0 < ω → Function.Periodic x (2 * Real.pi / ω) →
        (∀ t : ℝ, HasDerivAt x (J₀ *ᵥ x t + J₁ *ᵥ x (t - τ) + N (x t, x (t - τ))) t) →
        ∀ t : ℝ, x t = 0 := by
  intro J₀ J₁ τ₀ ω₀ N
  have hdet_eq : ∀ τ : ℝ, ∀ z : ℂ, (discreteDelayCharMat J₀ J₁ τ z).det = z ^ 2 + 1 := fun τ z ↦ by
    rw [Matrix.det_fin_two]; simp [J₀, J₁, discreteDelayCharMat_def]; ring
  let P₁ := ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 2 → ℝ)
  let pi : Fin 2 → ((Fin 2 → ℝ) →L[ℝ] ℝ) := fun i ↦
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i
  have hN_an : AnalyticAt ℝ N (0, 0) := AnalyticAt.pi fun i ↦
    ((((pi 0).comp P₁).analyticAt (0, 0)).pow 2).add
      (((pi 1).comp P₁).analyticAt (0, 0) |>.pow 2) |>.neg.mul (((pi i).comp P₁).analyticAt (0, 0))
  have hN_deriv : fderiv ℝ N (0, 0) = 0 := by
    have hd : HasFDerivAt N
        (ContinuousLinearMap.pi fun _ ↦ (0 : (Fin 2 → ℝ) × (Fin 2 → ℝ) →L[ℝ] ℝ)) (0, 0) := by
      rw [hasFDerivAt_pi]; intro i
      refine hasFDerivAt_zero_of_norm_le_cubic (by simp) two_pos fun q ↦ ?_
      simp only [Real.norm_eq_abs, abs_mul, abs_neg]
      have hc (j : Fin 2) : |q.1 j| ≤ ‖q‖ := (norm_le_pi_norm q.1 j).trans (le_max_left _ _)
      have hsq (j : Fin 2) : (q.1 j) ^ 2 ≤ ‖q‖ ^ 2 := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hc j) 2
      have hrad : |(q.1 0) ^ 2 + (q.1 1) ^ 2| ≤ 2 * ‖q‖ ^ 2 := by
        rw [abs_of_nonneg (by positivity)]; linarith [hsq 0, hsq 1]
      exact (mul_le_mul hrad (hc i) (abs_nonneg _) (by positivity)).trans_eq (by ring)
    rw [hd.fderiv]; ext p i <;> simp
  have hdz_val : deriv (fun z ↦ (discreteDelayCharMat J₀ J₁ τ₀ z).det) (Complex.I * (ω₀ : ℂ)) =
      2 * Complex.I := by
    rw [show (fun z ↦ (discreteDelayCharMat J₀ J₁ τ₀ z).det) = fun z : ℂ ↦ z ^ 2 + 1 from
      funext (hdet_eq τ₀), ((hasDerivAt_pow 2 (Complex.I * (ω₀ : ℂ))).add_const 1).deriv]; simp [ω₀]
  have hnonres : ∀ n : ℕ, n ≠ 1 →
      (discreteDelayCharMat J₀ J₁ τ₀ (Complex.I * ((n : ℝ) * ω₀ : ℂ))).det ≠ 0 := fun n hn1 ↦ by
    rw [hdet_eq, show (Complex.I * ((n : ℝ) * ω₀ : ℂ)) ^ 2 + 1 = ((1 - (n : ℝ) ^ 2 : ℝ) : ℂ) by
      dsimp [ω₀]; push_cast; rw [mul_pow, Complex.I_sq]; ring, Complex.ofReal_ne_zero]
    rcases eq_or_ne n 0 with rfl | hn0
    · norm_num
    · nlinarith [show (2 : ℝ) ≤ (n : ℝ) from by exact_mod_cast (by omega : 2 ≤ n)]
  have hdτ_val :
      deriv (fun τ ↦ (discreteDelayCharMat J₀ J₁ τ (Complex.I * (ω₀ : ℂ))).det) τ₀ = 0 := by
    rw [show (fun τ : ℝ ↦ (discreteDelayCharMat J₀ J₁ τ (Complex.I * (ω₀ : ℂ))).det) =
      fun _ ↦ (Complex.I * (ω₀ : ℂ)) ^ 2 + 1 from funext fun τ ↦ hdet_eq τ _, deriv_const]
  refine ⟨hN_an, by ext i; simp [N], hN_deriv, by rw [hdet_eq]; simp [ω₀],
    by rw [hdz_val]; exact mul_ne_zero two_ne_zero Complex.I_ne_zero, hnonres,
    by rw [hdτ_val, neg_zero, zero_div, Complex.zero_re], ?_⟩
  intro τ ω x hω hper hx_deriv
  let E : ℝ → ℝ := fun t ↦ (x t 0) ^ 2 + (x t 1) ^ 2
  have hE_deriv (t : ℝ) : HasDerivAt E (-2 * (E t) ^ 2) t := by
    have h0 : HasDerivAt (fun s ↦ x s 0) (-(x t 1) - E t * x t 0) t :=
      ((pi 0).hasFDerivAt.comp_hasDerivAt t (hx_deriv t)).congr_deriv
        (by simp [J₀, J₁, N, E, Matrix.mulVec, dotProduct, pi]; ring)
    have h1 : HasDerivAt (fun s ↦ x s 1) (x t 0 - E t * x t 1) t :=
      ((pi 1).hasFDerivAt.comp_hasDerivAt t (hx_deriv t)).congr_deriv
        (by simp [J₀, J₁, N, E, Matrix.mulVec, dotProduct, pi]; ring)
    exact ((h0.pow 2).add (h1.pow 2)).congr_deriv (by dsimp [E]; ring)
  have hE_anti : Antitone E := antitone_of_hasDerivAt_nonpos hE_deriv fun t ↦
    show -2 * E t ^ 2 ≤ 0 by nlinarith [sq_nonneg (E t)]
  have hper_nat (k : ℕ) (a : ℝ) : x (a + (k : ℝ) * (2 * Real.pi / ω)) = x a := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, hper, ih]
  have hE_const : ∀ t₁ t₂ : ℝ, E t₁ = E t₂ := by
    have hle (a b : ℝ) (hab : a ≤ b) : E a = E b := by
      obtain ⟨k, hk⟩ := exists_nat_gt ((b - a) / (2 * Real.pi / ω))
      have hb_le : b ≤ a + (k : ℝ) * (2 * Real.pi / ω) := by
        linarith [(div_lt_iff₀ (div_pos (mul_pos two_pos Real.pi_pos) hω)).mp hk]
      have hper_k : E (a + (k : ℝ) * (2 * Real.pi / ω)) = E a := by dsimp [E]; rw [hper_nat k a]
      linarith [hE_anti hab, hE_anti hb_le, hper_k]
    intro t₁ t₂; rcases le_total t₁ t₂ with h | h <;> [exact hle t₁ t₂ h; exact (hle t₂ t₁ h).symm]
  intro t
  have hderiv_0 : deriv E t = 0 := by
    rw [show E = fun _ ↦ E 0 from funext fun s ↦ hE_const s 0, deriv_const]
  rw [(hE_deriv t).deriv] at hderiv_0
  have hEt0 : E t = 0 := by nlinarith [sq_nonneg (E t)]
  have h01 : x t 0 = 0 ∧ x t 1 = 0 :=
    ⟨by nlinarith [sq_nonneg (x t 1), hEt0], by nlinarith [sq_nonneg (x t 0), hEt0]⟩
  ext i; fin_cases i <;> simp [h01.1, h01.2]

end Witnesses

end ODE
