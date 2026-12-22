module

public import PaperLib.Analysis.ODE.PeriodicStability.PeriodicContinuation

import PaperLib.Analysis.ODE.Wronskian
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Malkin–Lyapunov Theorem for Non-Autonomous Perturbed Planar Lyapunov Systems

This module formalizes the Malkin–Lyapunov theorem on the existence, local uniqueness, and
Schur–Cohn orbital stability of real-analytic `2π`-periodic continuation branches for
non-autonomous `2π`-periodic perturbations of planar Hamiltonian Lyapunov systems:
$$\dot x = -\lambda y + f_x(x, y) + \mu F_x(t, x, y, \mu), \qquad
  \dot y = \lambda x + f_y(x, y) + \mu F_y(t, x, y, \mu),$$
where `(f_x, f_y) = (-∂S/∂y, ∂S/∂x)` is the Hamiltonian skew-gradient of a real-analytic function
`S` vanishing to second order at `(0, 0)`, proved under standard Lean axioms:

1. **Real-analytic `2π`-periodic continuation
   (`ODE.existsUnique_analyticOnNhd_periodic_lyapunovSystem`)**:
   under the first-order nonresonance condition `λ ∉ ℤ`, `ODE.exists_analyticOnNhd_periodic_branch`
   and `ODE.det_monodromyOp_rotation_sub_one_ne_zero_iff` yield a locally unique real-analytic
   initial-value branch `z₀(μ)` with `z₀(0) = (0, 0)` and `2π`-periodic solutions `z(μ)(t)`
   reducing identically to `(0, 0)` at `μ = 0`.
2. **Schur–Cohn monodromy stability
   (`ODE.existsUnique_analyticOnNhd_asymptoticallyStable_lyapunovSystem`)**:
   under the second-order nonresonance condition `2λ ∉ ℤ`, Schwarz symmetry of the Hessian of `S`
   implies `∂_x f_x + ∂_y f_y = 0` on `U₀`. Consequently, along `z(μ)` the trace of the variational
   matrix equals `μ (∂_x F_x + ∂_y F_y)(t, z(μ)(t), μ)`. By Liouville's formula and parameter
   continuity of the Dyson series, whenever `|μ|` is sufficiently small and
   `μ ∫_0^{2π} (∂_x F_x(t, 0, 0, 0) + ∂_y F_y(t, 0, 0, 0)) dt < 0`, the period-`2π` monodromy
   matrix `M(μ)` satisfies the strict Schur–Cohn inequalities `|M(μ).det| < 1` and
   `|M(μ).trace| < 1 + M(μ).det`.
3. **Active and resonant witnesses (`ODE.exists_malkinLyapunov_witnesses`)**: a concrete damped
   quartic Lyapunov oscillator at `λ = 1/3` satisfying the strict Schur–Cohn inequalities for
   small `μ > 0`, paired with the half-integer parametric resonance boundary witness at `λ = 1/2`
   (`2λ = 1 ∈ ℤ`).

## Main declarations

- `ODE.lyapunovSystemField`, `ODE.lyapunovSystemField_def`, `ODE.lyapunovSystemField_apply`:
  vector field of a non-autonomous perturbed planar Lyapunov system.
- `ODE.lyapunovVariationalMatrix`, `ODE.lyapunovVariationalMatrix_def`,
  `ODE.lyapunovVariationalMatrix_apply`: period-`2π` variational Jacobian matrix path.
- `ODE.existsUnique_analyticOnNhd_periodic_lyapunovSystem`: existence and local uniqueness of a
  real-analytic `2π`-periodic continuation branch for `λ ∉ ℤ`.
- `ODE.existsUnique_analyticOnNhd_asymptoticallyStable_lyapunovSystem`: Malkin–Lyapunov theorem
  establishing strict Schur–Cohn stability of the monodromy matrix along the branch for `2λ ∉ ℤ`.
- `ODE.exists_malkinLyapunov_witnesses`: active nonresonant Schur–Cohn witness (`λ = 1/3`) and
  half-integer parametric resonance boundary witness (`λ = 1/2`).

## References

* Ivan Polekhin, *Asymptotically Stable Non-Falling Solutions of the Kapitza-Whitney Pendulum*,
  arXiv:2205.12057 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Function intervalIntegral Matrix Metric Set Topology
open scoped ContDiff ENNReal Matrix.Norms.Operator NNReal

namespace ODE

section MalkinLyapunov

/-- Vector field of a non-autonomous perturbed planar Lyapunov system:
`x' = -lam * y + fx (x, y) + μ * Fx (t, (x, y), μ)`,
`y' = lam * x + fy (x, y) + μ * Fy (t, (x, y), μ)`. -/
@[expose] def lyapunovSystemField (lam : ℝ) (fx fy : ℝ × ℝ → ℝ)
    (Fx Fy : ℝ × (ℝ × ℝ) × ℝ → ℝ) (t μ : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (-lam * z.2 + fx z + μ * Fx (t, z, μ), lam * z.1 + fy z + μ * Fy (t, z, μ))

/-- Unfolded coordinate formula for `ODE.lyapunovSystemField`. -/
theorem lyapunovSystemField_def (lam : ℝ) (fx fy : ℝ × ℝ → ℝ)
    (Fx Fy : ℝ × (ℝ × ℝ) × ℝ → ℝ) (t μ : ℝ) (z : ℝ × ℝ) :
    lyapunovSystemField lam fx fy Fx Fy t μ z =
      (-lam * z.2 + fx z + μ * Fx (t, z, μ), lam * z.1 + fy z + μ * Fy (t, z, μ)) := rfl

/-- Pointwise evaluation of `ODE.lyapunovSystemField`. -/
theorem lyapunovSystemField_apply (lam : ℝ) (fx fy : ℝ × ℝ → ℝ)
    (Fx Fy : ℝ × (ℝ × ℝ) × ℝ → ℝ) (t μ : ℝ) (z : ℝ × ℝ) :
    lyapunovSystemField lam fx fy Fx Fy t μ z =
      (-lam * z.2 + fx z + μ * Fx (t, z, μ), lam * z.1 + fy z + μ * Fy (t, z, μ)) := rfl

/-- Period-`2π` variational Jacobian matrix path along a curve `γ : ℝ → ℝ × ℝ` at parameter `μ`
for `lyapunovSystemField lam fx fy Fx Fy`, restricted to `[0, 2π]` via `Set.projIcc`. -/
@[expose] noncomputable def lyapunovVariationalMatrix (lam : ℝ) (fx fy : ℝ × ℝ → ℝ)
    (Fx Fy : ℝ × (ℝ × ℝ) × ℝ → ℝ) (μ : ℝ) (γ : ℝ → ℝ × ℝ) (t : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    let s := projIcc 0 (2 * Real.pi) Real.two_pi_pos.le t
    let vec := fderiv ℝ (fun w ↦ lyapunovSystemField lam fx fy Fx Fy s μ w) (γ s)
      (if j = 0 then (1, 0) else (0, 1))
    if i = 0 then vec.1 else vec.2

/-- Unfolded entry formula for `ODE.lyapunovVariationalMatrix`. -/
theorem lyapunovVariationalMatrix_def (lam : ℝ) (fx fy : ℝ × ℝ → ℝ)
    (Fx Fy : ℝ × (ℝ × ℝ) × ℝ → ℝ) (μ : ℝ) (γ : ℝ → ℝ × ℝ) (t : ℝ) :
    lyapunovVariationalMatrix lam fx fy Fx Fy μ γ t =
      Matrix.of fun i j : Fin 2 ↦
        let s := projIcc 0 (2 * Real.pi) Real.two_pi_pos.le t
        let vec := fderiv ℝ (fun w ↦ lyapunovSystemField lam fx fy Fx Fy s μ w) (γ s)
          (if j = 0 then (1, 0) else (0, 1))
        if i = 0 then vec.1 else vec.2 := rfl

/-- Entrywise evaluation of `ODE.lyapunovVariationalMatrix`. -/
theorem lyapunovVariationalMatrix_apply (lam : ℝ) (fx fy : ℝ × ℝ → ℝ)
    (Fx Fy : ℝ × (ℝ × ℝ) × ℝ → ℝ) (μ : ℝ) (γ : ℝ → ℝ × ℝ) (t : ℝ) (i j : Fin 2) :
    lyapunovVariationalMatrix lam fx fy Fx Fy μ γ t i j =
      let s := projIcc 0 (2 * Real.pi) Real.two_pi_pos.le t
      let vec := fderiv ℝ (fun w ↦ lyapunovSystemField lam fx fy Fx Fy s μ w) (γ s)
        (if j = 0 then (1, 0) else (0, 1))
      if i = 0 then vec.1 else vec.2 := rfl

private lemma analyticOnNhd_hamiltonianSkewGrad
    {U₀ : Set (ℝ × ℝ)} (hU₀ : IsOpen U₀) {S : ℝ × ℝ → ℝ} (hS_an : AnalyticOnNhd ℝ S U₀)
    {fx fy : ℝ × ℝ → ℝ}
    (hfx_ham : ∀ z ∈ U₀, fx z = -fderiv ℝ (fun y ↦ S (z.1, y)) z.2 1)
    (hfy_ham : ∀ z ∈ U₀, fy z = fderiv ℝ (fun x ↦ S (x, z.2)) z.1 1) :
    AnalyticOnNhd ℝ fx U₀ ∧ AnalyticOnNhd ℝ fy U₀ := by
  have hS_fd : AnalyticOnNhd ℝ (fderiv ℝ S) U₀ := hS_an.fderiv
  have hgx_an : AnalyticOnNhd ℝ (fun z : ℝ × ℝ ↦ -(fderiv ℝ S z (0, 1))) U₀ := by
    intro z hz
    exact (((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).analyticAt _).comp
      (hS_fd z hz)).neg
  have hgy_an : AnalyticOnNhd ℝ (fun z : ℝ × ℝ ↦ fderiv ℝ S z (1, 0)) U₀ := by
    intro z hz
    exact ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).analyticAt _).comp
      (hS_fd z hz)
  have hfx_eq : EqOn fx (fun z : ℝ × ℝ ↦ -(fderiv ℝ S z (0, 1))) U₀ := by
    intro z hz
    rw [hfx_ham z hz]
    have hd : DifferentiableAt ℝ S z := (hS_an z hz).differentiableAt
    have hc : HasFDerivAt (fun y : ℝ ↦ S (z.1, y))
        ((fderiv ℝ S z).comp (ContinuousLinearMap.inr ℝ ℝ ℝ)) z.2 :=
      HasFDerivAt.comp z.2 hd.hasFDerivAt (hasFDerivAt_prodMk_right z.1 z.2)
    rw [hc.fderiv]
    rfl
  have hfy_eq : EqOn fy (fun z : ℝ × ℝ ↦ fderiv ℝ S z (1, 0)) U₀ := by
    intro z hz
    rw [hfy_ham z hz]
    have hd : DifferentiableAt ℝ S z := (hS_an z hz).differentiableAt
    have hc : HasFDerivAt (fun x : ℝ ↦ S (x, z.2))
        ((fderiv ℝ S z).comp (ContinuousLinearMap.inl ℝ ℝ ℝ)) z.1 :=
      HasFDerivAt.comp z.1 hd.hasFDerivAt (hasFDerivAt_prodMk_left z.1 z.2)
    rw [hc.fderiv]
    rfl
  refine ⟨fun z hz ↦ (hgx_an z hz).congr (eventuallyEq_of_mem (hU₀.mem_nhds hz) hfx_eq.symm),
    fun z hz ↦ (hgy_an z hz).congr (eventuallyEq_of_mem (hU₀.mem_nhds hz) hfy_eq.symm)⟩

private lemma divergence_hamiltonianSkewGrad_eq_zero
    {U₀ : Set (ℝ × ℝ)} (hU₀ : IsOpen U₀) {S : ℝ × ℝ → ℝ} (hS_an : AnalyticOnNhd ℝ S U₀)
    {fx fy : ℝ × ℝ → ℝ}
    (hfx_ham : ∀ z ∈ U₀, fx z = -fderiv ℝ (fun y ↦ S (z.1, y)) z.2 1)
    (hfy_ham : ∀ z ∈ U₀, fy z = fderiv ℝ (fun x ↦ S (x, z.2)) z.1 1)
    {z : ℝ × ℝ} (hz : z ∈ U₀) :
    fderiv ℝ (fun x ↦ fx (x, z.2)) z.1 1 + fderiv ℝ (fun y ↦ fy (z.1, y)) z.2 1 = 0 := by
  have ⟨hfx_an, hfy_an⟩ := analyticOnNhd_hamiltonianSkewGrad hU₀ hS_an hfx_ham hfy_ham
  have hS_fd : AnalyticOnNhd ℝ (fderiv ℝ S) U₀ := hS_an.fderiv
  have hfx_x : fderiv ℝ (fun x ↦ fx (x, z.2)) z.1 1 = fderiv ℝ fx z (1, 0) := by
    have hc : HasFDerivAt (fun x ↦ fx (x, z.2))
        ((fderiv ℝ fx z).comp (ContinuousLinearMap.inl ℝ ℝ ℝ)) z.1 :=
      HasFDerivAt.comp z.1 (hfx_an z hz).differentiableAt.hasFDerivAt
        (hasFDerivAt_prodMk_left z.1 z.2)
    rw [hc.fderiv]
    rfl
  have hfy_y : fderiv ℝ (fun y ↦ fy (z.1, y)) z.2 1 = fderiv ℝ fy z (0, 1) := by
    have hc : HasFDerivAt (fun y ↦ fy (z.1, y))
        ((fderiv ℝ fy z).comp (ContinuousLinearMap.inr ℝ ℝ ℝ)) z.2 :=
      HasFDerivAt.comp z.2 (hfy_an z hz).differentiableAt.hasFDerivAt
        (hasFDerivAt_prodMk_right z.1 z.2)
    rw [hc.fderiv]
    rfl
  have hfx_eq : fx =ᶠ[𝓝 z] fun w : ℝ × ℝ ↦ -(fderiv ℝ S w (0, 1)) := by
    refine eventuallyEq_of_mem (hU₀.mem_nhds hz) fun w hw ↦ ?_
    rw [hfx_ham w hw]
    have hc : HasFDerivAt (fun y ↦ S (w.1, y))
        ((fderiv ℝ S w).comp (ContinuousLinearMap.inr ℝ ℝ ℝ)) w.2 :=
      HasFDerivAt.comp w.2 (hS_an w hw).differentiableAt.hasFDerivAt
        (hasFDerivAt_prodMk_right w.1 w.2)
    rw [hc.fderiv]
    rfl
  have hfy_eq : fy =ᶠ[𝓝 z] fun w : ℝ × ℝ ↦ fderiv ℝ S w (1, 0) := by
    refine eventuallyEq_of_mem (hU₀.mem_nhds hz) fun w hw ↦ ?_
    rw [hfy_ham w hw]
    have hc : HasFDerivAt (fun x ↦ S (x, w.2))
        ((fderiv ℝ S w).comp (ContinuousLinearMap.inl ℝ ℝ ℝ)) w.1 :=
      HasFDerivAt.comp w.1 (hS_an w hw).differentiableAt.hasFDerivAt
        (hasFDerivAt_prodMk_left w.1 w.2)
    rw [hc.fderiv]
    rfl
  have hgx_deriv : HasFDerivAt (fun w : ℝ × ℝ ↦ -(fderiv ℝ S w (0, 1)))
      (-((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).comp
        (fderiv ℝ (fderiv ℝ S) z))) z :=
    (((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt).comp z
      (hS_fd z hz).differentiableAt.hasFDerivAt).neg
  have hgy_deriv : HasFDerivAt (fun w : ℝ × ℝ ↦ fderiv ℝ S w (1, 0))
      ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).comp
        (fderiv ℝ (fderiv ℝ S) z)) z :=
    ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt).comp z
      (hS_fd z hz).differentiableAt.hasFDerivAt
  have h1 : fderiv ℝ fx z (1, 0) = -fderiv ℝ (fderiv ℝ S) z (1, 0) (0, 1) := by
    rw [hfx_eq.fderiv_eq, hgx_deriv.fderiv]
    rfl
  have h2 : fderiv ℝ fy z (0, 1) = fderiv ℝ (fderiv ℝ S) z (0, 1) (1, 0) := by
    rw [hfy_eq.fderiv_eq, hgy_deriv.fderiv]
    rfl
  have hsymm : fderiv ℝ (fderiv ℝ S) z (1, 0) (0, 1) = fderiv ℝ (fderiv ℝ S) z (0, 1) (1, 0) :=
    (hS_an z hz).contDiffAt.isSymmSndFDerivAt_of_omega.eq (1, 0) (0, 1)
  rw [hfx_x, hfy_y, h1, h2, hsymm, neg_add_cancel]

private lemma analyticOnNhd_lyapunovSystemField
    {lam : ℝ} {U₀ : Set (ℝ × ℝ)} (hU₀ : IsOpen U₀)
    {I : Set ℝ} (_hI : IsOpen I)
    {S : ℝ × ℝ → ℝ} (hS_an : AnalyticOnNhd ℝ S U₀)
    {fx fy : ℝ × ℝ → ℝ}
    (hfx_ham : ∀ z ∈ U₀, fx z = -fderiv ℝ (fun y ↦ S (z.1, y)) z.2 1)
    (hfy_ham : ∀ z ∈ U₀, fy z = fderiv ℝ (fun x ↦ S (x, z.2)) z.1 1)
    {Fx Fy : ℝ × (ℝ × ℝ) × ℝ → ℝ}
    (hFx_an : AnalyticOnNhd ℝ Fx (univ ×ˢ U₀ ×ˢ I))
    (hFy_an : AnalyticOnNhd ℝ Fy (univ ×ˢ U₀ ×ˢ I)) :
    AnalyticOnNhd ℝ (fun q : ℝ × ℝ × (ℝ × ℝ) ↦
      lyapunovSystemField lam fx fy Fx Fy q.1 q.2.1 q.2.2) (univ ×ˢ I ×ˢ U₀) := by
  have ⟨hfx_an, hfy_an⟩ := analyticOnNhd_hamiltonianSkewGrad hU₀ hS_an hfx_ham hfy_ham
  intro q hq
  rcases hq with ⟨_, hqI, hqU⟩
  let swap : ℝ × ℝ × (ℝ × ℝ) → ℝ × (ℝ × ℝ) × ℝ := fun r ↦ (r.1, r.2.2, r.2.1)
  have hswap_an : AnalyticAt ℝ swap q :=
    analyticAt_fst.prod ((analyticAt_snd.comp analyticAt_snd).prod
      (analyticAt_fst.comp analyticAt_snd))
  have hswap_mem : swap q ∈ univ ×ˢ U₀ ×ˢ I := ⟨trivial, hqU, hqI⟩
  have hFx_q : AnalyticAt ℝ (fun r : ℝ × ℝ × (ℝ × ℝ) ↦ Fx (swap r)) q :=
    (hFx_an (swap q) hswap_mem).comp hswap_an
  have hFy_q : AnalyticAt ℝ (fun r : ℝ × ℝ × (ℝ × ℝ) ↦ Fy (swap r)) q :=
    (hFy_an (swap q) hswap_mem).comp hswap_an
  have hfx_q : AnalyticAt ℝ (fun r : ℝ × ℝ × (ℝ × ℝ) ↦ fx r.2.2) q :=
    AnalyticAt.comp (f := fun r : ℝ × ℝ × (ℝ × ℝ) ↦ r.2.2) (g := fx)
      (hfx_an q.2.2 hqU) (analyticAt_snd.comp analyticAt_snd)
  have hfy_q : AnalyticAt ℝ (fun r : ℝ × ℝ × (ℝ × ℝ) ↦ fy r.2.2) q :=
    AnalyticAt.comp (f := fun r : ℝ × ℝ × (ℝ × ℝ) ↦ r.2.2) (g := fy)
      (hfy_an q.2.2 hqU) (analyticAt_snd.comp analyticAt_snd)
  have hz1 : AnalyticAt ℝ (fun r : ℝ × ℝ × (ℝ × ℝ) ↦ r.2.2.1) q :=
    analyticAt_fst.comp (analyticAt_snd.comp analyticAt_snd)
  have hz2 : AnalyticAt ℝ (fun r : ℝ × ℝ × (ℝ × ℝ) ↦ r.2.2.2) q :=
    analyticAt_snd.comp (analyticAt_snd.comp analyticAt_snd)
  have hμ : AnalyticAt ℝ (fun r : ℝ × ℝ × (ℝ × ℝ) ↦ r.2.1) q :=
    analyticAt_fst.comp analyticAt_snd
  dsimp only [lyapunovSystemField]
  refine AnalyticAt.prod ?_ ?_
  · exact ((analyticAt_const.mul hz2).add hfx_q).add (hμ.mul hFx_q)
  · exact ((analyticAt_const.mul hz1).add hfy_q).add (hμ.mul hFy_q)

private lemma lyapunovVariationalMatrix_zero_eq
    {lam : ℝ} {U₀ : Set (ℝ × ℝ)} (hU₀ : IsOpen U₀) (h0_U₀ : (0, 0) ∈ U₀)
    {S : ℝ × ℝ → ℝ} (hS_an : AnalyticOnNhd ℝ S U₀)
    {fx fy : ℝ × ℝ → ℝ}
    (hfx_ham : ∀ z ∈ U₀, fx z = -fderiv ℝ (fun y ↦ S (z.1, y)) z.2 1)
    (hfy_ham : ∀ z ∈ U₀, fy z = fderiv ℝ (fun x ↦ S (x, z.2)) z.1 1)
    (hdfx0 : fderiv ℝ fx (0, 0) = 0) (hdfy0 : fderiv ℝ fy (0, 0) = 0)
    (Fx Fy : ℝ × (ℝ × ℝ) × ℝ → ℝ) :
    (fun t : ℝ ↦ Matrix.of fun i j : Fin 2 ↦
      let v := fderiv ℝ (fun z ↦ lyapunovSystemField lam fx fy Fx Fy
        (projIcc 0 (2 * Real.pi) Real.two_pi_pos.le t) 0 z) (0, 0)
        (if j = 0 then (1, 0) else (0, 1))
      if i = 0 then v.1 else v.2) =
      fun _ : ℝ ↦ lam • Matrix.of ![![0, -(1 : ℝ)], ![1, 0]] := by
  have ⟨hfx_an, hfy_an⟩ := analyticOnNhd_hamiltonianSkewGrad hU₀ hS_an hfx_ham hfy_ham
  have hdfx : HasFDerivAt fx 0 (0, 0) :=
    hdfx0 ▸ (hfx_an (0, 0) h0_U₀).differentiableAt.hasFDerivAt
  have hdfy : HasFDerivAt fy 0 (0, 0) :=
    hdfy0 ▸ (hfy_an (0, 0) h0_U₀).differentiableAt.hasFDerivAt
  let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    ((-lam) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod (lam • ContinuousLinearMap.fst ℝ ℝ ℝ)
  ext t i j
  have hlin : (fun z : ℝ × ℝ ↦ lyapunovSystemField lam fx fy Fx Fy
      (projIcc 0 (2 * Real.pi) Real.two_pi_pos.le t) 0 z) =
      fun z : ℝ × ℝ ↦ (-lam * z.2 + fx z, lam * z.1 + fy z) := by
    ext z <;> simp [lyapunovSystemField]
  have hd : HasFDerivAt (fun z : ℝ × ℝ ↦ lyapunovSystemField lam fx fy Fx Fy
      (projIcc 0 (2 * Real.pi) Real.two_pi_pos.le t) 0 z) L (0, 0) := by
    rw [hlin]
    refine HasFDerivAt.prodMk ?_ ?_
    · refine (((hasFDerivAt_snd (𝕜 := ℝ) (p := ((0 : ℝ), (0 : ℝ)))).const_mul (-lam)).add
        hdfx).congr_fderiv ?_
      ext <;> simp
    · refine (((hasFDerivAt_fst (𝕜 := ℝ) (p := ((0 : ℝ), (0 : ℝ)))).const_mul lam).add
        hdfy).congr_fderiv ?_
      ext <;> simp
  rw [hd.fderiv]
  fin_cases i <;> fin_cases j <;> simp [L]

/-- **Existence and local uniqueness of real-analytic `2π`-periodic continuation branches for
non-autonomous perturbed planar Lyapunov systems**:
suppose `U₀ ⊆ ℝ × ℝ` is an open neighborhood of `(0, 0)`, `I ⊆ ℝ` is an open neighborhood of `0`,
`S : ℝ × ℝ → ℝ` is real-analytic on `U₀` with Hamiltonian skew-gradient `(fx, fy)` on `U₀`
vanishing to first order at `(0, 0)`, and `Fx, Fy` are real-analytic on `ℝ × U₀ × I` and
`2π`-periodic in `t`. Under the first-order nonresonance condition `lam ∉ ℤ`, there exist open
neighborhoods `V ⊆ I` of `0` and `O ⊆ U₀` of `(0, 0)`, a real-analytic initial-value branch
`z₀ : ℝ → ℝ × ℝ` on `V` with `z₀ 0 = (0, 0)`, and `2π`-periodic solutions `z μ : ℝ → ℝ × ℝ`
(`μ ∈ V`) starting at `z μ 0 = z₀ μ ∈ O`, staying in `U₀`, satisfying `z 0 t = (0, 0)` for all
`t : ℝ`, and locally unique in `O`. -/
theorem existsUnique_analyticOnNhd_periodic_lyapunovSystem
    {lam : ℝ} {U₀ : Set (ℝ × ℝ)} (hU₀ : IsOpen U₀) (h0_U₀ : (0, 0) ∈ U₀)
    {I : Set ℝ} (hI : IsOpen I) (h0_I : (0 : ℝ) ∈ I)
    {S : ℝ × ℝ → ℝ} (hS_an : AnalyticOnNhd ℝ S U₀)
    {fx fy : ℝ × ℝ → ℝ}
    (hfx_ham : ∀ z ∈ U₀, fx z = -fderiv ℝ (fun y ↦ S (z.1, y)) z.2 1)
    (hfy_ham : ∀ z ∈ U₀, fy z = fderiv ℝ (fun x ↦ S (x, z.2)) z.1 1)
    (hfx0 : fx (0, 0) = 0) (hfy0 : fy (0, 0) = 0)
    (hdfx0 : fderiv ℝ fx (0, 0) = 0) (hdfy0 : fderiv ℝ fy (0, 0) = 0)
    {Fx Fy : ℝ × (ℝ × ℝ) × ℝ → ℝ}
    (hFx_an : AnalyticOnNhd ℝ Fx (univ ×ˢ U₀ ×ˢ I))
    (hFy_an : AnalyticOnNhd ℝ Fy (univ ×ˢ U₀ ×ˢ I))
    (hFx_per : ∀ t z μ, Fx (t + 2 * Real.pi, z, μ) = Fx (t, z, μ))
    (hFy_per : ∀ t z μ, Fy (t + 2 * Real.pi, z, μ) = Fy (t, z, μ))
    (hlam : ∀ n : ℤ, lam ≠ (n : ℝ)) :
    ∃ V : Set ℝ, IsOpen V ∧ (0 : ℝ) ∈ V ∧ V ⊆ I ∧
      ∃ O : Set (ℝ × ℝ), IsOpen O ∧ (0, 0) ∈ O ∧ O ⊆ U₀ ∧
        ∃ z₀ : ℝ → ℝ × ℝ, AnalyticOnNhd ℝ z₀ V ∧ z₀ 0 = (0, 0) ∧
          ∃ z : ℝ → ℝ → ℝ × ℝ,
            (∀ μ ∈ V, IsNonautPeriodicODESol (2 * Real.pi)
              (fun t ↦ lyapunovSystemField lam fx fy Fx Fy t μ) (z μ) ∧
              z μ 0 = z₀ μ ∧ z μ 0 ∈ O ∧ ∀ t : ℝ, z μ t ∈ U₀) ∧
            (∀ t : ℝ, z 0 t = (0, 0)) ∧
            (∀ μ ∈ V, ∀ y : ℝ → ℝ × ℝ,
              IsNonautPeriodicODESol (2 * Real.pi)
                (fun t ↦ lyapunovSystemField lam fx fy Fx Fy t μ) y →
              y 0 ∈ O →
              (∀ t ∈ Icc (0 : ℝ) (2 * Real.pi), y t ∈ U₀) →
              ∀ t : ℝ, y t = z μ t) := by
  have hU_open : IsOpen (univ ×ˢ I ×ˢ U₀ : Set (ℝ × ℝ × (ℝ × ℝ))) :=
    isOpen_univ.prod (hI.prod hU₀)
  have hf_an := analyticOnNhd_lyapunovSystemField (lam := lam) hU₀ hI hS_an hfx_ham hfy_ham
    hFx_an hFy_an
  have hf_per : ∀ t μ z, lyapunovSystemField lam fx fy Fx Fy (t + 2 * Real.pi) μ z =
      lyapunovSystemField lam fx fy Fx Fy t μ z := fun t μ z ↦ by
    simp [lyapunovSystemField, hFx_per, hFy_per]
  have h0_eq : ∀ t : ℝ, lyapunovSystemField lam fx fy Fx Fy t 0 (0, 0) = (0, 0) := fun t ↦ by
    simp [lyapunovSystemField, hfx0, hfy0]
  have hdet : (TauCeti.monodromyOp (fun t ↦ Matrix.of fun i j : Fin 2 ↦
      let v := fderiv ℝ (fun z ↦ lyapunovSystemField lam fx fy Fx Fy
        (projIcc 0 (2 * Real.pi) Real.two_pi_pos.le t) 0 z) (0, 0)
        (if j = 0 then (1, 0) else (0, 1))
      if i = 0 then v.1 else v.2) (2 * Real.pi) 0 - 1).det ≠ 0 := by
    rw [lyapunovVariationalMatrix_zero_eq hU₀ h0_U₀ hS_an hfx_ham hfy_ham hdfx0 hdfy0]
    exact (det_monodromyOp_rotation_sub_one_ne_zero_iff lam).mpr hlam
  obtain ⟨V, hV_open, h0_V, O₀, hO₀_open, h0_O₀, z₀, hz₀_an, hz₀_base, z, hz_spec, hz_uniq⟩ :=
    exists_analyticOnNhd_periodic_branch Real.two_pi_pos hU_open hf_an hf_per
      (0 : ℝ) (0, 0) (fun _ _ ↦ ⟨trivial, h0_I, h0_U₀⟩) h0_eq hdet
  let O : Set (ℝ × ℝ) := O₀ ∩ U₀
  have hO_open : IsOpen O := hO₀_open.inter hU₀
  have h0_O : (0, 0) ∈ O := ⟨h0_O₀, h0_U₀⟩
  have hO_sub : O ⊆ U₀ := inter_subset_right
  have hz_zero : ∀ t : ℝ, z 0 t = (0, 0) := by
    have htriv : IsNonautPeriodicODESol (2 * Real.pi)
        (fun t ↦ lyapunovSystemField lam fx fy Fx Fy t 0) (fun _ ↦ (0, 0)) :=
      ⟨fun _ ↦ rfl, fun t ↦ by
        have h0 : HasDerivAt (fun _ : ℝ ↦ ((0 : ℝ), (0 : ℝ))) 0 t := hasDerivAt_const t _
        refine h0.congr_deriv ?_
        exact (h0_eq t).symm⟩
    have heq := hz_uniq 0 h0_V (fun _ ↦ (0, 0)) htriv h0_O₀
      (fun _ _ ↦ ⟨trivial, h0_I, h0_U₀⟩)
    exact fun t ↦ (heq t).symm
  refine ⟨V, hV_open, h0_V, fun μ hμ ↦ (hz_spec μ hμ).2.2.2 0
    (left_mem_Icc.mpr Real.two_pi_pos.le) |>.2.1, O, hO_open, h0_O, hO_sub,
    z₀, hz₀_an, hz₀_base, z, ?_, hz_zero, ?_⟩
  · intro μ hμ
    obtain ⟨hz_per, hz0, hz0_O₀, hz_U⟩ := hz_spec μ hμ
    have hz_U_all : ∀ t : ℝ, z μ t ∈ U₀ := by
      intro t
      let k : ℤ := ⌊t / (2 * Real.pi)⌋
      have hfl : (k : ℝ) ≤ t / (2 * Real.pi) := Int.floor_le _
      have hlt : t / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
      rw [le_div_iff₀ Real.two_pi_pos] at hfl
      rw [div_lt_iff₀ Real.two_pi_pos] at hlt
      have hs : t - (k : ℝ) * (2 * Real.pi) ∈ Icc (0 : ℝ) (2 * Real.pi) :=
        ⟨by linarith, by linarith⟩
      have hshift := Function.Periodic.int_mul hz_per.1 k (t - (k : ℝ) * (2 * Real.pi))
      rw [sub_add_cancel] at hshift
      rw [hshift]
      exact (hz_U _ hs).2.2
    exact ⟨hz_per, hz0, ⟨hz0_O₀, hz0 ▸ hz_U_all 0⟩, hz_U_all⟩
  · intro μ hμ y hy_per hy0 hy_U t
    have hμI : μ ∈ I := (hz_spec μ hμ).2.2.2 0 (left_mem_Icc.mpr Real.two_pi_pos.le) |>.2.1
    exact hz_uniq μ hμ y hy_per hy0.1 (fun s hs ↦ ⟨trivial, hμI, hy_U s hs⟩) t

private lemma trace_lyapunovVariationalMatrix_eq
    {lam : ℝ} {U₀ : Set (ℝ × ℝ)} (hU₀ : IsOpen U₀)
    {I : Set ℝ} (_hI : IsOpen I)
    {S : ℝ × ℝ → ℝ} (hS_an : AnalyticOnNhd ℝ S U₀)
    {fx fy : ℝ × ℝ → ℝ}
    (hfx_ham : ∀ z ∈ U₀, fx z = -fderiv ℝ (fun y ↦ S (z.1, y)) z.2 1)
    (hfy_ham : ∀ z ∈ U₀, fy z = fderiv ℝ (fun x ↦ S (x, z.2)) z.1 1)
    {Fx Fy : ℝ × (ℝ × ℝ) × ℝ → ℝ}
    (hFx_an : AnalyticOnNhd ℝ Fx (univ ×ˢ U₀ ×ˢ I))
    (hFy_an : AnalyticOnNhd ℝ Fy (univ ×ˢ U₀ ×ˢ I))
    {μ : ℝ} (hμ : μ ∈ I) {γ : ℝ → ℝ × ℝ} {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) (2 * Real.pi)) (hγ : γ t ∈ U₀) :
    (lyapunovVariationalMatrix lam fx fy Fx Fy μ γ t).trace =
      μ * (fderiv ℝ (fun x ↦ Fx (t, (x, (γ t).2), μ)) (γ t).1 1 +
        fderiv ℝ (fun y ↦ Fy (t, ((γ t).1, y), μ)) (γ t).2 1) := by
  have ⟨hfx_an, hfy_an⟩ := analyticOnNhd_hamiltonianSkewGrad hU₀ hS_an hfx_ham hfy_ham
  have hdiv0 := divergence_hamiltonianSkewGrad_eq_zero hU₀ hS_an hfx_ham hfy_ham hγ
  have hs : (projIcc 0 (2 * Real.pi) Real.two_pi_pos.le t : ℝ) = t :=
    congrArg Subtype.val (projIcc_of_mem Real.two_pi_pos.le ht)
  set w : ℝ × ℝ := γ t
  have hFx_w : DifferentiableAt ℝ (fun z : ℝ × ℝ ↦ Fx (t, z, μ)) w := by
    have hcomp : AnalyticAt ℝ (fun z : ℝ × ℝ ↦ Fx (t, z, μ)) w :=
      AnalyticAt.comp (f := fun z : ℝ × ℝ ↦ (t, z, μ)) (g := Fx)
        (hFx_an (t, w, μ) ⟨trivial, hγ, hμ⟩)
        (analyticAt_const.prod (analyticAt_id.prod analyticAt_const))
    exact hcomp.differentiableAt
  have hFy_w : DifferentiableAt ℝ (fun z : ℝ × ℝ ↦ Fy (t, z, μ)) w := by
    have hcomp : AnalyticAt ℝ (fun z : ℝ × ℝ ↦ Fy (t, z, μ)) w :=
      AnalyticAt.comp (f := fun z : ℝ × ℝ ↦ (t, z, μ)) (g := Fy)
        (hFy_an (t, w, μ) ⟨trivial, hγ, hμ⟩)
        (analyticAt_const.prod (analyticAt_id.prod analyticAt_const))
    exact hcomp.differentiableAt
  have hfx_w : DifferentiableAt ℝ fx w := (hfx_an w hγ).differentiableAt
  have hfy_w : DifferentiableAt ℝ fy w := (hfy_an w hγ).differentiableAt
  let u₁ : ℝ × ℝ → ℝ := fun z ↦ -lam * z.2 + fx z + μ * Fx (t, z, μ)
  let u₂ : ℝ × ℝ → ℝ := fun z ↦ lam * z.1 + fy z + μ * Fy (t, z, μ)
  have hu₁_d : DifferentiableAt ℝ u₁ w :=
    (((hasFDerivAt_snd (𝕜 := ℝ) (p := w)).const_mul (-lam)).differentiableAt.add hfx_w).add
      (hFx_w.const_mul μ)
  have hu₂_d : DifferentiableAt ℝ u₂ w :=
    (((hasFDerivAt_fst (𝕜 := ℝ) (p := w)).const_mul lam).differentiableAt.add hfy_w).add
      (hFy_w.const_mul μ)
  have hfield_eq : (fun z : ℝ × ℝ ↦ lyapunovSystemField lam fx fy Fx Fy t μ z) =
      fun z : ℝ × ℝ ↦ (u₁ z, u₂ z) := rfl
  have htr_id : (lyapunovVariationalMatrix lam fx fy Fx Fy μ γ t).trace =
      fderiv ℝ u₁ w (1, 0) + fderiv ℝ u₂ w (0, 1) := by
    rw [Matrix.trace_fin_two]
    simp only [lyapunovVariationalMatrix_apply, hs, hfield_eq]
    have hfd : fderiv ℝ (fun z : ℝ × ℝ ↦ (u₁ z, u₂ z)) w =
        (fderiv ℝ u₁ w).prod (fderiv ℝ u₂ w) :=
      (hu₁_d.hasFDerivAt.prodMk hu₂_d.hasFDerivAt).fderiv
    rw [hfd]
    rfl
  have hu₁_x : fderiv ℝ u₁ w (1, 0) =
      fderiv ℝ (fun x ↦ fx (x, w.2)) w.1 1 +
        μ * fderiv ℝ (fun x ↦ Fx (t, (x, w.2), μ)) w.1 1 := by
    have hc : HasFDerivAt (fun x ↦ u₁ (x, w.2))
        ((fderiv ℝ u₁ w).comp (ContinuousLinearMap.inl ℝ ℝ ℝ)) w.1 :=
      HasFDerivAt.comp (f := fun x : ℝ ↦ (x, w.2)) (g := u₁) w.1
        hu₁_d.hasFDerivAt (hasFDerivAt_prodMk_left w.1 w.2)
    have h1 : fderiv ℝ u₁ w (1, 0) = fderiv ℝ (fun x ↦ u₁ (x, w.2)) w.1 1 := by
      rw [hc.fderiv]; rfl
    rw [h1]
    have hfx1 : DifferentiableAt ℝ (fun x ↦ fx (x, w.2)) w.1 :=
      DifferentiableAt.comp (f := fun x : ℝ ↦ (x, w.2)) (g := fx) w.1
        hfx_w (hasFDerivAt_prodMk_left w.1 w.2).differentiableAt
    have hFx1 : DifferentiableAt ℝ (fun x ↦ Fx (t, (x, w.2), μ)) w.1 :=
      DifferentiableAt.comp (f := fun x : ℝ ↦ (x, w.2)) (g := fun z : ℝ × ℝ ↦ Fx (t, z, μ)) w.1
        hFx_w (hasFDerivAt_prodMk_left w.1 w.2).differentiableAt
    have hd : HasFDerivAt (fun x ↦ u₁ (x, w.2))
        ((0 : ℝ →L[ℝ] ℝ) + fderiv ℝ (fun x ↦ fx (x, w.2)) w.1 +
          μ • fderiv ℝ (fun x ↦ Fx (t, (x, w.2), μ)) w.1) w.1 :=
      ((hasFDerivAt_const (-lam * w.2) w.1).add hfx1.hasFDerivAt).add
        (hFx1.hasFDerivAt.const_mul μ)
    rw [hd.fderiv]
    simp
  have hu₂_y : fderiv ℝ u₂ w (0, 1) =
      fderiv ℝ (fun y ↦ fy (w.1, y)) w.2 1 +
        μ * fderiv ℝ (fun y ↦ Fy (t, (w.1, y), μ)) w.2 1 := by
    have hc : HasFDerivAt (fun y ↦ u₂ (w.1, y))
        ((fderiv ℝ u₂ w).comp (ContinuousLinearMap.inr ℝ ℝ ℝ)) w.2 :=
      HasFDerivAt.comp (f := fun y : ℝ ↦ (w.1, y)) (g := u₂) w.2
        hu₂_d.hasFDerivAt (hasFDerivAt_prodMk_right w.1 w.2)
    have h1 : fderiv ℝ u₂ w (0, 1) = fderiv ℝ (fun y ↦ u₂ (w.1, y)) w.2 1 := by
      rw [hc.fderiv]; rfl
    rw [h1]
    have hfy2 : DifferentiableAt ℝ (fun y ↦ fy (w.1, y)) w.2 :=
      DifferentiableAt.comp (f := fun y : ℝ ↦ (w.1, y)) (g := fy) w.2
        hfy_w (hasFDerivAt_prodMk_right w.1 w.2).differentiableAt
    have hFy2 : DifferentiableAt ℝ (fun y ↦ Fy (t, (w.1, y), μ)) w.2 :=
      DifferentiableAt.comp (f := fun y : ℝ ↦ (w.1, y)) (g := fun z : ℝ × ℝ ↦ Fy (t, z, μ)) w.2
        hFy_w (hasFDerivAt_prodMk_right w.1 w.2).differentiableAt
    have hd : HasFDerivAt (fun y ↦ u₂ (w.1, y))
        ((0 : ℝ →L[ℝ] ℝ) + fderiv ℝ (fun y ↦ fy (w.1, y)) w.2 +
          μ • fderiv ℝ (fun y ↦ Fy (t, (w.1, y), μ)) w.2) w.2 :=
      ((hasFDerivAt_const (lam * w.1) w.2).add hfy2.hasFDerivAt).add
        (hFy2.hasFDerivAt.const_mul μ)
    rw [hd.fderiv]
    simp
  rw [htr_id, hu₁_x, hu₂_y]
  linear_combination hdiv0

private lemma abs_cos_two_pi_mul_lt_one {lam : ℝ} (hlam2 : ∀ n : ℤ, 2 * lam ≠ (n : ℝ)) :
    |Real.cos (2 * Real.pi * lam)| < 1 := by
  rcases (Real.abs_cos_le_one (2 * Real.pi * lam)).lt_or_eq with hlt | heq
  · exact hlt
  · exfalso
    have hpi : 2 * Real.pi ≠ 0 := by positivity
    rcases abs_eq (by positivity : (0 : ℝ) ≤ 1) |>.mp heq with h1 | hm1
    · rw [Real.cos_eq_one_iff] at h1
      obtain ⟨k, hk⟩ := h1
      have hlam : 2 * lam = ((2 * k : ℤ) : ℝ) := by
        apply mul_left_cancel₀ hpi
        push_cast
        linarith
      exact hlam2 (2 * k) hlam
    · have hcos_pi : Real.cos (2 * Real.pi * lam + Real.pi) = 1 := by
        rw [Real.cos_add_pi, hm1, neg_neg]
      rw [Real.cos_eq_one_iff] at hcos_pi
      obtain ⟨k, hk⟩ := hcos_pi
      have hlam : 2 * lam = ((2 * k - 1 : ℤ) : ℝ) := by
        apply mul_left_cancel₀ hpi
        push_cast
        linarith
      exact hlam2 (2 * k - 1) hlam

private lemma continuousOn_fderiv_lyapunovSystemField
    {lam : ℝ} {U₀ : Set (ℝ × ℝ)} (hU₀ : IsOpen U₀)
    {I : Set ℝ} (hI : IsOpen I)
    {S : ℝ × ℝ → ℝ} (hS_an : AnalyticOnNhd ℝ S U₀)
    {fx fy : ℝ × ℝ → ℝ}
    (hfx_ham : ∀ z ∈ U₀, fx z = -fderiv ℝ (fun y ↦ S (z.1, y)) z.2 1)
    (hfy_ham : ∀ z ∈ U₀, fy z = fderiv ℝ (fun x ↦ S (x, z.2)) z.1 1)
    {Fx Fy : ℝ × (ℝ × ℝ) × ℝ → ℝ}
    (hFx_an : AnalyticOnNhd ℝ Fx (univ ×ˢ U₀ ×ˢ I))
    (hFy_an : AnalyticOnNhd ℝ Fy (univ ×ˢ U₀ ×ˢ I)) :
    ContinuousOn (fun q : ℝ × ℝ × (ℝ × ℝ) ↦
      fderiv ℝ (fun w ↦ lyapunovSystemField lam fx fy Fx Fy q.1 q.2.1 w) q.2.2)
      (univ ×ˢ I ×ˢ U₀) ∧
    ContinuousOn (fun q : ℝ × ℝ × (ℝ × ℝ) ↦
      fderiv ℝ (fun ν ↦ lyapunovSystemField lam fx fy Fx Fy q.1 ν q.2.2) q.2.1)
      (univ ×ˢ I ×ˢ U₀) := by
  have hU_open : IsOpen (univ ×ˢ I ×ˢ U₀ : Set (ℝ × ℝ × (ℝ × ℝ))) :=
    isOpen_univ.prod (hI.prod hU₀)
  have hf_an := analyticOnNhd_lyapunovSystemField (lam := lam) hU₀ hI hS_an hfx_ham hfy_ham
    hFx_an hFy_an
  have hcd : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × (ℝ × ℝ) ↦
      lyapunovSystemField lam fx fy Fx Fy q.1 q.2.1 q.2.2) (univ ×ˢ I ×ˢ U₀) :=
    hf_an.contDiffOn hU_open.uniqueDiffOn
  have hcont_F : ContinuousOn (fun q : ℝ × ℝ × (ℝ × ℝ) ↦
      fderiv ℝ (fun r : ℝ × ℝ × (ℝ × ℝ) ↦
        lyapunovSystemField lam fx fy Fx Fy r.1 r.2.1 r.2.2) q) (univ ×ˢ I ×ˢ U₀) := by
    have h1 := (hcd.continuousOn_iteratedFDerivWithin (m := 1) (by simp)
      hU_open.uniqueDiffOn).congr fun q hq ↦ (iteratedFDerivWithin_of_isOpen 1 hU_open hq).symm
    have hfun : (fun q : ℝ × ℝ × (ℝ × ℝ) ↦ fderiv ℝ (fun r : ℝ × ℝ × (ℝ × ℝ) ↦
          lyapunovSystemField lam fx fy Fx Fy r.1 r.2.1 r.2.2) q) =
        (continuousMultilinearCurryFin1 ℝ (ℝ × ℝ × (ℝ × ℝ)) (ℝ × ℝ)) ∘
          (fun q ↦ iteratedFDeriv ℝ 1 (fun r : ℝ × ℝ × (ℝ × ℝ) ↦
            lyapunovSystemField lam fx fy Fx Fy r.1 r.2.1 r.2.2) q) := by
      funext q; refine ContinuousLinearMap.ext fun v ↦ ?_
      simp [continuousMultilinearCurryFin1_apply]
    rw [hfun]
    exact (continuousMultilinearCurryFin1 ℝ (ℝ × ℝ × (ℝ × ℝ))
      (ℝ × ℝ)).continuous.comp_continuousOn h1
  let L_w : ((ℝ × ℝ × (ℝ × ℝ)) →L[ℝ] (ℝ × ℝ)) →L[ℝ] ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :=
    (ContinuousLinearMap.compL ℝ (ℝ × ℝ) (ℝ × ℝ × (ℝ × ℝ)) (ℝ × ℝ)).flip
      ((ContinuousLinearMap.inr ℝ ℝ (ℝ × (ℝ × ℝ))).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)))
  let L_μ : ((ℝ × ℝ × (ℝ × ℝ)) →L[ℝ] (ℝ × ℝ)) →L[ℝ] (ℝ →L[ℝ] (ℝ × ℝ)) :=
    (ContinuousLinearMap.compL ℝ ℝ (ℝ × ℝ × (ℝ × ℝ)) (ℝ × ℝ)).flip
      ((ContinuousLinearMap.inr ℝ ℝ (ℝ × (ℝ × ℝ))).comp (ContinuousLinearMap.inl ℝ ℝ (ℝ × ℝ)))
  refine ⟨?_, ?_⟩
  · refine (L_w.continuous.comp_continuousOn hcont_F).congr fun q hq ↦ ?_
    have hd : DifferentiableAt ℝ (fun r : ℝ × ℝ × (ℝ × ℝ) ↦
        lyapunovSystemField lam fx fy Fx Fy r.1 r.2.1 r.2.2) q :=
      (hcd.contDiffAt (hU_open.mem_nhds hq)).differentiableAt (by simp)
    have hsub : HasFDerivAt (fun w : ℝ × ℝ ↦
        lyapunovSystemField lam fx fy Fx Fy q.1 q.2.1 w)
        ((fderiv ℝ (fun r : ℝ × ℝ × (ℝ × ℝ) ↦
          lyapunovSystemField lam fx fy Fx Fy r.1 r.2.1 r.2.2) q).comp
            ((ContinuousLinearMap.inr ℝ ℝ (ℝ × (ℝ × ℝ))).comp
              (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)))) q.2.2 :=
      HasFDerivAt.comp (f := fun w : ℝ × ℝ ↦ (q.1, q.2.1, w))
        (g := fun r : ℝ × ℝ × (ℝ × ℝ) ↦ lyapunovSystemField lam fx fy Fx Fy r.1 r.2.1 r.2.2)
        q.2.2 hd.hasFDerivAt
        (HasFDerivAt.comp (f := fun w : ℝ × ℝ ↦ (q.2.1, w))
          (g := fun p : ℝ × (ℝ × ℝ) ↦ (q.1, p)) q.2.2
          (hasFDerivAt_prodMk_right (𝕜 := ℝ) q.1 (q.2.1, q.2.2))
          (hasFDerivAt_prodMk_right (𝕜 := ℝ) q.2.1 q.2.2))
    exact hsub.fderiv
  · refine (L_μ.continuous.comp_continuousOn hcont_F).congr fun q hq ↦ ?_
    have hd : DifferentiableAt ℝ (fun r : ℝ × ℝ × (ℝ × ℝ) ↦
        lyapunovSystemField lam fx fy Fx Fy r.1 r.2.1 r.2.2) q :=
      (hcd.contDiffAt (hU_open.mem_nhds hq)).differentiableAt (by simp)
    have hsub : HasFDerivAt (fun ν : ℝ ↦
        lyapunovSystemField lam fx fy Fx Fy q.1 ν q.2.2)
        ((fderiv ℝ (fun r : ℝ × ℝ × (ℝ × ℝ) ↦
          lyapunovSystemField lam fx fy Fx Fy r.1 r.2.1 r.2.2) q).comp
            ((ContinuousLinearMap.inr ℝ ℝ (ℝ × (ℝ × ℝ))).comp
              (ContinuousLinearMap.inl ℝ ℝ (ℝ × ℝ)))) q.2.1 :=
      HasFDerivAt.comp (f := fun ν : ℝ ↦ (q.1, ν, q.2.2))
        (g := fun r : ℝ × ℝ × (ℝ × ℝ) ↦ lyapunovSystemField lam fx fy Fx Fy r.1 r.2.1 r.2.2)
        q.2.1 hd.hasFDerivAt
        (HasFDerivAt.comp (f := fun ν : ℝ ↦ (ν, q.2.2))
          (g := fun p : ℝ × (ℝ × ℝ) ↦ (q.1, p)) q.2.1
          (hasFDerivAt_prodMk_right (𝕜 := ℝ) q.1 (q.2.1, q.2.2))
          (hasFDerivAt_prodMk_left (𝕜 := ℝ) q.2.1 q.2.2))
    exact hsub.fderiv

private lemma continuousOn_lyapunovVariationalMatrix_param
    {lam : ℝ} {U₀ : Set (ℝ × ℝ)} (hU₀ : IsOpen U₀)
    {I : Set ℝ} (hI : IsOpen I)
    {S : ℝ × ℝ → ℝ} (hS_an : AnalyticOnNhd ℝ S U₀)
    {fx fy : ℝ × ℝ → ℝ}
    (hfx_ham : ∀ z ∈ U₀, fx z = -fderiv ℝ (fun y ↦ S (z.1, y)) z.2 1)
    (hfy_ham : ∀ z ∈ U₀, fy z = fderiv ℝ (fun x ↦ S (x, z.2)) z.1 1)
    {Fx Fy : ℝ × (ℝ × ℝ) × ℝ → ℝ}
    (hFx_an : AnalyticOnNhd ℝ Fx (univ ×ˢ U₀ ×ˢ I))
    (hFy_an : AnalyticOnNhd ℝ Fy (univ ×ˢ U₀ ×ˢ I))
    {K : Set ℝ} {z : ℝ → ℝ → ℝ × ℝ}
    (hz_cont : ContinuousOn (fun q : ℝ × Icc (0 : ℝ) (2 * Real.pi) ↦ z q.1 q.2)
      (K ×ˢ univ))
    (hK_I : K ⊆ I) (hz_U₀ : ∀ μ ∈ K, ∀ s ∈ Icc (0 : ℝ) (2 * Real.pi), z μ s ∈ U₀) :
    ContinuousOn (fun q : ℝ × ℝ ↦ lyapunovVariationalMatrix lam fx fy Fx Fy q.1 (z q.1) q.2)
      (K ×ˢ univ) := by
  have hcont_dz := (continuousOn_fderiv_lyapunovSystemField (lam := lam) hU₀ hI hS_an
    hfx_ham hfy_ham hFx_an hFy_an).1
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_matrix fun i j ↦ ?_
  let pair : (K ×ˢ univ : Set (ℝ × ℝ)) → ℝ × Icc (0 : ℝ) (2 * Real.pi) := fun q ↦
    (q.val.1, projIcc 0 (2 * Real.pi) Real.two_pi_pos.le q.val.2)
  have hpair : Continuous pair :=
    (continuous_fst.comp continuous_subtypeVal).prodMk
      ((continuous_projIcc (h := Real.two_pi_pos.le)).comp
        (continuous_snd.comp continuous_subtypeVal))
  have hz_comp : Continuous (fun q : (K ×ˢ univ : Set (ℝ × ℝ)) ↦ z (pair q).1 (pair q).2) :=
    (continuousOn_iff_continuous_domRestrict.mp hz_cont).comp
      (hpair.subtype_mk fun q ↦ ⟨q.property.1, trivial⟩)
  let path : (K ×ˢ univ : Set (ℝ × ℝ)) → ℝ × ℝ × (ℝ × ℝ) := fun q ↦
    ((projIcc 0 (2 * Real.pi) Real.two_pi_pos.le q.val.2 : ℝ), q.val.1, z (pair q).1 (pair q).2)
  have hpath : Continuous path :=
    (continuous_subtypeVal.comp ((continuous_projIcc (h := Real.two_pi_pos.le)).comp
      (continuous_snd.comp continuous_subtypeVal))).prodMk
      ((continuous_fst.comp continuous_subtypeVal).prodMk hz_comp)
  have hpath_mem : ∀ q : (K ×ˢ univ : Set (ℝ × ℝ)), path q ∈ univ ×ˢ I ×ˢ U₀ := fun q ↦
    ⟨trivial, hK_I q.property.1, hz_U₀ q.val.1 q.property.1 _
      (projIcc 0 (2 * Real.pi) Real.two_pi_pos.le q.val.2).property⟩
  have hfd_comp : Continuous (fun q : (K ×ˢ univ : Set (ℝ × ℝ)) ↦
      fderiv ℝ (fun w ↦ lyapunovSystemField lam fx fy Fx Fy
        (projIcc 0 (2 * Real.pi) Real.two_pi_pos.le q.val.2) q.val.1 w)
        (z (pair q).1 (pair q).2)) :=
    (continuousOn_iff_continuous_domRestrict.mp hcont_dz).comp (hpath.subtype_mk hpath_mem)
  let ev : ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) → ℝ := fun T ↦
    let vec := T (if j = 0 then ((1 : ℝ), (0 : ℝ)) else (0, 1))
    if i = 0 then vec.1 else vec.2
  have hev : Continuous ev := by
    have h1 := (ContinuousLinearMap.apply ℝ (ℝ × ℝ)
      (if j = 0 then ((1 : ℝ), (0 : ℝ)) else (0, 1))).continuous
    by_cases hi : i = 0
    · simp only [ev, hi, ↓reduceIte]; exact continuous_fst.comp h1
    · simp only [ev, hi, ↓reduceIte]; exact continuous_snd.comp h1
  exact hev.comp hfd_comp

private lemma trace_coe_rotation (θ : ℝ) :
    ((Matrix.SpecialLinearGroup.rotation θ : Matrix (Fin 2) (Fin 2) ℝ)).trace =
      2 * Real.cos θ := by
  rw [Matrix.SpecialLinearGroup.coe_rotation, Matrix.trace_fin_two]
  simp [two_mul]

private lemma tendsto_gronwallBound_zero {z₀ : ℝ → ℝ × ℝ} (hz₀_cont : ContinuousAt z₀ 0)
    (hz₀_base : z₀ 0 = (0, 0)) {L B : ℝ} (hL_pos : 0 < L) :
    Tendsto (fun μ : ℝ ↦ gronwallBound ‖z₀ μ‖ L (B * |μ|) (2 * Real.pi)) (𝓝 0) (𝓝 0) := by
  have h1 : ContinuousAt (fun μ : ℝ ↦
      ‖z₀ μ‖ * Real.exp (L * (2 * Real.pi)) +
        (B * |μ|) / L * (Real.exp (L * (2 * Real.pi)) - 1)) 0 := by
    fun_prop
  have h2 : (fun μ : ℝ ↦ gronwallBound ‖z₀ μ‖ L (B * |μ|) (2 * Real.pi)) =
      fun μ : ℝ ↦ ‖z₀ μ‖ * Real.exp (L * (2 * Real.pi)) +
        (B * |μ|) / L * (Real.exp (L * (2 * Real.pi)) - 1) := by
    funext μ
    rw [gronwallBound_of_K_ne_0 hL_pos.ne']
  rw [h2]
  simpa [hz₀_base] using h1.tendsto

private lemma uniform_gronwall_bound_lyapunov
    {lam : ℝ} {U₀ : Set (ℝ × ℝ)} (hU₀ : IsOpen U₀) (h0_U₀ : (0, 0) ∈ U₀)
    {I : Set ℝ} (hI : IsOpen I) (_h0_I : (0 : ℝ) ∈ I)
    {S : ℝ × ℝ → ℝ} (hS_an : AnalyticOnNhd ℝ S U₀)
    {fx fy : ℝ × ℝ → ℝ}
    (hfx_ham : ∀ z ∈ U₀, fx z = -fderiv ℝ (fun y ↦ S (z.1, y)) z.2 1)
    (hfy_ham : ∀ z ∈ U₀, fy z = fderiv ℝ (fun x ↦ S (x, z.2)) z.1 1)
    (hfx0 : fx (0, 0) = 0) (hfy0 : fy (0, 0) = 0)
    {Fx Fy : ℝ × (ℝ × ℝ) × ℝ → ℝ}
    (hFx_an : AnalyticOnNhd ℝ Fx (univ ×ˢ U₀ ×ˢ I))
    (hFy_an : AnalyticOnNhd ℝ Fy (univ ×ˢ U₀ ×ˢ I))
    {V : Set ℝ} (hV_open : IsOpen V) (h0_V : (0 : ℝ) ∈ V) (hV_I : V ⊆ I)
    {z₀ : ℝ → ℝ × ℝ} (hz₀_an : AnalyticOnNhd ℝ z₀ V) (hz₀_base : z₀ 0 = (0, 0))
    {z : ℝ → ℝ → ℝ × ℝ}
    (hz_spec : ∀ μ ∈ V, IsNonautPeriodicODESol (2 * Real.pi)
      (fun t ↦ lyapunovSystemField lam fx fy Fx Fy t μ) (z μ) ∧ z μ 0 = z₀ μ) :
    ∃ rU > 0, ∃ r_small > 0, ∃ L > 0, ∃ Lμ > 0, ∃ B > 0,
      Metric.closedBall ((0 : ℝ), (0 : ℝ)) rU ⊆ U₀ ∧
      Metric.closedBall (0 : ℝ) r_small ⊆ V ∧
      (∀ s ∈ Icc (0 : ℝ) (2 * Real.pi), ∀ μ ∈ Metric.closedBall (0 : ℝ) r_small,
        ∀ u ∈ Metric.closedBall ((0 : ℝ), (0 : ℝ)) rU,
        ∀ w ∈ Metric.closedBall ((0 : ℝ), (0 : ℝ)) rU,
          ‖lyapunovSystemField lam fx fy Fx Fy s μ u -
            lyapunovSystemField lam fx fy Fx Fy s μ w‖ ≤ L * ‖u - w‖) ∧
      (∀ s ∈ Icc (0 : ℝ) (2 * Real.pi), ∀ w ∈ Metric.closedBall ((0 : ℝ), (0 : ℝ)) rU,
        ∀ μ₁ ∈ Metric.closedBall (0 : ℝ) r_small,
        ∀ μ₂ ∈ Metric.closedBall (0 : ℝ) r_small,
          ‖lyapunovSystemField lam fx fy Fx Fy s μ₁ w -
            lyapunovSystemField lam fx fy Fx Fy s μ₂ w‖ ≤ Lμ * ‖μ₁ - μ₂‖) ∧
      (∀ μ ∈ Metric.closedBall (0 : ℝ) r_small, ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi),
        ‖z μ t‖ ≤ gronwallBound ‖z₀ μ‖ L (B * |μ|) (2 * Real.pi) ∧
          z μ t ∈ Metric.closedBall ((0 : ℝ), (0 : ℝ)) rU) := by
  obtain ⟨rU_open, hrU_open, hballU_open⟩ := Metric.isOpen_iff.mp hU₀ (0, 0) h0_U₀
  let rU : ℝ := rU_open / 2
  have hrU : 0 < rU := half_pos hrU_open
  have hballU : Metric.closedBall ((0 : ℝ), (0 : ℝ)) rU ⊆ U₀ :=
    (Metric.closedBall_subset_ball (half_lt_self hrU_open)).trans hballU_open
  obtain ⟨rV_open, hrV_open, hballV_open⟩ := Metric.isOpen_iff.mp hV_open (0 : ℝ) h0_V
  let rV : ℝ := rV_open / 2
  have hrV : 0 < rV := half_pos hrV_open
  have hballV : Metric.closedBall (0 : ℝ) rV ⊆ V :=
    (Metric.closedBall_subset_ball (half_lt_self hrV_open)).trans hballV_open
  have hf_an := analyticOnNhd_lyapunovSystemField (lam := lam) hU₀ hI hS_an hfx_ham hfy_ham
    hFx_an hFy_an
  have ⟨hcont_dw, hcont_dμ⟩ := continuousOn_fderiv_lyapunovSystemField (lam := lam)
    hU₀ hI hS_an hfx_ham hfy_ham hFx_an hFy_an
  let Box : Set (ℝ × ℝ × (ℝ × ℝ)) :=
    Icc (0 : ℝ) (2 * Real.pi) ×ˢ Metric.closedBall (0 : ℝ) rV ×ˢ
      Metric.closedBall ((0 : ℝ), (0 : ℝ)) rU
  have hBox_cpt : IsCompact Box :=
    isCompact_Icc.prod ((isCompact_closedBall (0 : ℝ) rV).prod
      (isCompact_closedBall ((0 : ℝ), (0 : ℝ)) rU))
  have hBox_sub : Box ⊆ univ ×ˢ I ×ˢ U₀ := fun q hq ↦
    ⟨trivial, hV_I (hballV hq.2.1), hballU hq.2.2⟩
  obtain ⟨K₀, hK₀⟩ := hBox_cpt.exists_bound_of_continuousOn (hcont_dw.mono hBox_sub)
  obtain ⟨Kμ₀, hKμ₀⟩ := hBox_cpt.exists_bound_of_continuousOn (hcont_dμ.mono hBox_sub)
  let L : ℝ := max K₀ 1
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let Lμ : ℝ := max Kμ₀ 1
  have hLμ_pos : 0 < Lμ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hf_lip_w : ∀ s ∈ Icc (0 : ℝ) (2 * Real.pi), ∀ μ ∈ Metric.closedBall (0 : ℝ) rV,
      ∀ u ∈ Metric.closedBall ((0 : ℝ), (0 : ℝ)) rU,
      ∀ w ∈ Metric.closedBall ((0 : ℝ), (0 : ℝ)) rU,
        ‖lyapunovSystemField lam fx fy Fx Fy s μ u -
          lyapunovSystemField lam fx fy Fx Fy s μ w‖ ≤ L * ‖u - w‖ := by
    intro s hs μ hμ u hu w hw
    have hdiff : ∀ q ∈ Metric.closedBall ((0 : ℝ), (0 : ℝ)) rU,
        DifferentiableAt ℝ (fun r ↦ lyapunovSystemField lam fx fy Fx Fy s μ r) q := fun q hq ↦ by
      have ha : AnalyticAt ℝ (fun r ↦ lyapunovSystemField lam fx fy Fx Fy s μ r) q :=
        AnalyticAt.comp (f := fun r : ℝ × ℝ ↦ (s, μ, r))
          (g := fun p : ℝ × ℝ × (ℝ × ℝ) ↦ lyapunovSystemField lam fx fy Fx Fy p.1 p.2.1 p.2.2)
          (hf_an (s, μ, q) ⟨trivial, hV_I (hballV hμ), hballU hq⟩)
          (analyticAt_const.prod (analyticAt_const.prod analyticAt_id))
      exact ha.differentiableAt
    exact (convex_closedBall ((0 : ℝ), (0 : ℝ)) rU).norm_image_sub_le_of_norm_fderiv_le
      hdiff (fun q hq ↦ (hK₀ (s, μ, q) ⟨hs, hμ, hq⟩).trans (le_max_left _ _)) hw hu
  have hf_lip_μ : ∀ s ∈ Icc (0 : ℝ) (2 * Real.pi), ∀ w ∈ Metric.closedBall ((0 : ℝ), (0 : ℝ)) rU,
      ∀ μ₁ ∈ Metric.closedBall (0 : ℝ) rV,
      ∀ μ₂ ∈ Metric.closedBall (0 : ℝ) rV,
        ‖lyapunovSystemField lam fx fy Fx Fy s μ₁ w -
          lyapunovSystemField lam fx fy Fx Fy s μ₂ w‖ ≤ Lμ * ‖μ₁ - μ₂‖ := by
    intro s hs w hw μ₁ hμ₁ μ₂ hμ₂
    have hdiff : ∀ ν ∈ Metric.closedBall (0 : ℝ) rV,
        DifferentiableAt ℝ (fun r ↦ lyapunovSystemField lam fx fy Fx Fy s r w) ν := fun ν hν ↦ by
      have ha : AnalyticAt ℝ (fun r ↦ lyapunovSystemField lam fx fy Fx Fy s r w) ν :=
        AnalyticAt.comp (f := fun r : ℝ ↦ (s, r, w))
          (g := fun p : ℝ × ℝ × (ℝ × ℝ) ↦ lyapunovSystemField lam fx fy Fx Fy p.1 p.2.1 p.2.2)
          (hf_an (s, ν, w) ⟨trivial, hV_I (hballV hν), hballU hw⟩)
          (analyticAt_const.prod (analyticAt_id.prod analyticAt_const))
      exact ha.differentiableAt
    exact (convex_closedBall (0 : ℝ) rV).norm_image_sub_le_of_norm_fderiv_le
      hdiff (fun ν hν ↦ (hKμ₀ (s, ν, w) ⟨hs, hν, hw⟩).trans (le_max_left _ _)) hμ₂ hμ₁
  have hF0_cont : ContinuousOn (fun p : ℝ × ℝ ↦ (Fx (p.1, (0, 0), p.2), Fy (p.1, (0, 0), p.2)))
      (Icc 0 (2 * Real.pi) ×ˢ Metric.closedBall 0 rV) := by
    refine ContinuousOn.prodMk ?_ ?_
    · exact (hFx_an.continuousOn.comp
        (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)).continuousOn)
        fun p hp ↦ ⟨trivial, h0_U₀, hV_I (hballV hp.2)⟩
    · exact (hFy_an.continuousOn.comp
        (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)).continuousOn)
        fun p hp ↦ ⟨trivial, h0_U₀, hV_I (hballV hp.2)⟩
  obtain ⟨B₀, hB₀⟩ :=
    (isCompact_Icc.prod (isCompact_closedBall (0 : ℝ) rV)).exists_bound_of_continuousOn hF0_cont
  let B : ℝ := max B₀ 1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨r₁, hr₁_pos, hr₁_ball⟩ := Metric.mem_nhds_iff.mp
    ((tendsto_gronwallBound_zero (hz₀_an 0 h0_V).continuousAt hz₀_base hL_pos).eventually
      (gt_mem_nhds hrU))
  let r_small : ℝ := min rV (r₁ / 2)
  have hr_small : 0 < r_small := lt_min hrV (half_pos hr₁_pos)
  have hr_small_le : r_small ≤ rV := min_le_left _ _
  refine ⟨rU, hrU, r_small, hr_small, L, hL_pos, Lμ, hLμ_pos, B, hB_pos, hballU,
    (Metric.closedBall_subset_closedBall hr_small_le).trans hballV,
    fun s hs μ hμ u hu w hw ↦
      hf_lip_w s hs μ (Metric.closedBall_subset_closedBall hr_small_le hμ) u hu w hw,
    fun s hs w hw μ₁ hμ₁ μ₂ hμ₂ ↦
      hf_lip_μ s hs w hw μ₁ (Metric.closedBall_subset_closedBall hr_small_le hμ₁)
        μ₂ (Metric.closedBall_subset_closedBall hr_small_le hμ₂),
    ?_⟩
  intro μ hμ
  have hμ_rV : μ ∈ Metric.closedBall (0 : ℝ) rV :=
    Metric.closedBall_subset_closedBall hr_small_le hμ
  have hμ_V : μ ∈ V := hballV hμ_rV
  have hμ_r₁ : μ ∈ Metric.ball (0 : ℝ) r₁ := by
    rw [Metric.mem_ball, dist_zero_right]
    rw [Metric.mem_closedBall, dist_zero_right] at hμ
    exact hμ.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hr₁_pos))
  have hgr_lt : gronwallBound ‖z₀ μ‖ L (B * |μ|) (2 * Real.pi) < rU := hr₁_ball hμ_r₁
  have hz0_lt : ‖z μ 0‖ < rU := by
    rw [(hz_spec μ hμ_V).2]
    have h0_le : ‖z₀ μ‖ ≤ gronwallBound ‖z₀ μ‖ L (B * |μ|) (2 * Real.pi) := by
      conv_lhs => rw [← gronwallBound_x0 ‖z₀ μ‖ L (B * |μ|)]
      exact gronwallBound_mono (norm_nonneg (z₀ μ)) (mul_nonneg hB_pos.le (abs_nonneg μ))
        hL_pos.le Real.two_pi_pos.le
    exact h0_le.trans_lt hgr_lt
  have hpert : ∀ s ∈ Icc (0 : ℝ) (2 * Real.pi),
      ‖lyapunovSystemField lam fx fy Fx Fy s μ (0, 0) -
        lyapunovSystemField lam fx fy Fx Fy s 0 (0, 0)‖ ≤ B * |μ| := by
    intro s hs
    have hdiff : lyapunovSystemField lam fx fy Fx Fy s μ (0, 0) -
        lyapunovSystemField lam fx fy Fx Fy s 0 (0, 0) =
        μ • (Fx (s, (0, 0), μ), Fy (s, (0, 0), μ)) := by
      ext <;> simp [lyapunovSystemField]
    rw [hdiff, norm_smul, Real.norm_eq_abs]
    have hb := hB₀ (s, μ) ⟨hs, hμ_rV⟩
    calc |μ| * ‖(Fx (s, (0, 0), μ), Fy (s, (0, 0), μ))‖
        ≤ |μ| * B₀ := mul_le_mul_of_nonneg_left hb (abs_nonneg _)
      _ ≤ |μ| * B := mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg _)
      _ = B * |μ| := mul_comm _ _
  have hstay : ∀ s ∈ Icc (0 : ℝ) (2 * Real.pi), ‖z μ s‖ < rU := by
    by_contra hnot
    push Not at hnot
    let S_exit : Set ℝ := {s ∈ Icc (0 : ℝ) (2 * Real.pi) | rU ≤ ‖z μ s‖}
    have hS_ne : S_exit.Nonempty := by
      obtain ⟨s₀, hs₀, hge⟩ := hnot
      exact ⟨s₀, hs₀, hge⟩
    have hS_bdd : BddBelow S_exit := ⟨0, fun _ hs ↦ hs.1.1⟩
    let tStar : ℝ := sInf S_exit
    have htStar_mem : tStar ∈ S_exit :=
      (isCompact_Icc.inter_right (isClosed_le continuous_const
        (hz_spec μ hμ_V).1.continuous.norm)).sInf_mem hS_ne
    have htStar_pos : 0 < tStar := by
      rcases htStar_mem.1.1.eq_or_lt with h0 | hpos
      · exfalso; rw [← h0] at htStar_mem; linarith [htStar_mem.2]
      · exact hpos
    have hsub_ball : ∀ s ∈ Ioo 0 tStar, z μ s ∈ Metric.closedBall ((0 : ℝ), (0 : ℝ)) rU := by
      intro s hs
      rw [Metric.mem_closedBall, dist_eq_norm, show ((0 : ℝ), (0 : ℝ)) = 0 from rfl, sub_zero]
      by_contra hge
      push Not at hge
      have hmem_S : s ∈ S_exit :=
        ⟨⟨hs.1.le, hs.2.le.trans htStar_mem.1.2⟩, hge.le⟩
      exact not_le_of_gt hs.2 (csInf_le hS_bdd hmem_S)
    have hgr_tStar := norm_sol_sub_le_of_perturbed
      (v₁ := fun s w ↦ lyapunovSystemField lam fx fy Fx Fy s μ w)
      (v₂ := fun s w ↦ lyapunovSystemField lam fx fy Fx Fy s 0 w)
      (s := fun _ ↦ Metric.closedBall ((0 : ℝ), (0 : ℝ)) rU)
      (a := 0) (b := tStar) (L := L) (δ := B * |μ|)
      (x := z μ) (y := fun _ ↦ (0, 0))
      (hz_spec μ hμ_V).1.continuous.continuousOn
      (fun s _ ↦ (hz_spec μ hμ_V).1.2 s)
      hsub_ball
      continuousOn_const
      (fun s _ ↦ by
        have h0 : HasDerivAt (fun _ : ℝ ↦ ((0 : ℝ), (0 : ℝ))) 0 s := hasDerivAt_const s _
        refine h0.congr_deriv ?_
        simp [lyapunovSystemField, hfx0, hfy0]
        rfl)
      (fun _ _ ↦ Metric.mem_closedBall_self hrU.le)
      (fun s hs ↦ hf_lip_w s ⟨hs.1.le, hs.2.le.trans htStar_mem.1.2⟩ μ hμ_rV)
      (fun s hs ↦ hpert s ⟨hs.1.le, hs.2.le.trans htStar_mem.1.2⟩)
      tStar ⟨htStar_pos.le, le_rfl⟩
    have h0_pair : ((0 : ℝ), (0 : ℝ)) = 0 := rfl
    rw [h0_pair, sub_zero, sub_zero, sub_zero, (hz_spec μ hμ_V).2] at hgr_tStar
    have hmono : gronwallBound ‖z₀ μ‖ L (B * |μ|) tStar ≤
        gronwallBound ‖z₀ μ‖ L (B * |μ|) (2 * Real.pi) :=
      gronwallBound_mono (norm_nonneg _) (by positivity) hL_pos.le htStar_mem.1.2
    linarith [htStar_mem.2]
  have h0_pair : ((0 : ℝ), (0 : ℝ)) = 0 := rfl
  intro t ht
  have hgr_t := norm_sol_sub_le_of_perturbed
    (v₁ := fun s w ↦ lyapunovSystemField lam fx fy Fx Fy s μ w)
    (v₂ := fun s w ↦ lyapunovSystemField lam fx fy Fx Fy s 0 w)
    (s := fun _ ↦ Metric.closedBall ((0 : ℝ), (0 : ℝ)) rU)
    (a := 0) (b := 2 * Real.pi) (L := L) (δ := B * |μ|)
    (x := z μ) (y := fun _ ↦ (0, 0))
    (hz_spec μ hμ_V).1.continuous.continuousOn
    (fun s _ ↦ (hz_spec μ hμ_V).1.2 s)
    (fun s hs ↦ Metric.mem_closedBall.mpr
      (by rw [h0_pair, dist_zero_right]; exact (hstay s (Ioo_subset_Icc_self hs)).le))
    continuousOn_const
    (fun s _ ↦ by
      have h0 : HasDerivAt (fun _ : ℝ ↦ ((0 : ℝ), (0 : ℝ))) 0 s := hasDerivAt_const s _
      refine h0.congr_deriv ?_
      simp [lyapunovSystemField, hfx0, hfy0]
      rfl)
    (fun _ _ ↦ Metric.mem_closedBall_self hrU.le)
    (fun s hs ↦ hf_lip_w s (Ioo_subset_Icc_self hs) μ hμ_rV)
    (fun s hs ↦ hpert s (Ioo_subset_Icc_self hs))
    t ht
  rw [h0_pair, sub_zero, sub_zero, sub_zero, (hz_spec μ hμ_V).2] at hgr_t
  have hmono : gronwallBound ‖z₀ μ‖ L (B * |μ|) t ≤
      gronwallBound ‖z₀ μ‖ L (B * |μ|) (2 * Real.pi) :=
    gronwallBound_mono (norm_nonneg _) (by positivity) hL_pos.le ht.2
  refine ⟨hgr_t.trans hmono, ?_⟩
  rw [Metric.mem_closedBall, h0_pair, dist_zero_right]
  exact (hstay t ht).le

private lemma continuousOn_branch_on_closedBall
    {lam : ℝ} {fx fy : ℝ × ℝ → ℝ} {Fx Fy : ℝ × (ℝ × ℝ) × ℝ → ℝ}
    {V : Set ℝ} {z₀ : ℝ → ℝ × ℝ} (hz₀_an : AnalyticOnNhd ℝ z₀ V)
    {z : ℝ → ℝ → ℝ × ℝ}
    (hz_spec : ∀ μ ∈ V, IsNonautPeriodicODESol (2 * Real.pi)
      (fun t ↦ lyapunovSystemField lam fx fy Fx Fy t μ) (z μ) ∧ z μ 0 = z₀ μ)
    {rU r_small L Lμ : ℝ} (hL_pos : 0 < L) (hLμ_pos : 0 < Lμ)
    (hballV : Metric.closedBall (0 : ℝ) r_small ⊆ V)
    (hf_lip_w : ∀ s ∈ Icc (0 : ℝ) (2 * Real.pi), ∀ μ ∈ Metric.closedBall (0 : ℝ) r_small,
      ∀ u ∈ Metric.closedBall ((0 : ℝ), (0 : ℝ)) rU,
      ∀ w ∈ Metric.closedBall ((0 : ℝ), (0 : ℝ)) rU,
        ‖lyapunovSystemField lam fx fy Fx Fy s μ u -
          lyapunovSystemField lam fx fy Fx Fy s μ w‖ ≤ L * ‖u - w‖)
    (hf_lip_μ : ∀ s ∈ Icc (0 : ℝ) (2 * Real.pi), ∀ w ∈ Metric.closedBall ((0 : ℝ), (0 : ℝ)) rU,
      ∀ μ₁ ∈ Metric.closedBall (0 : ℝ) r_small,
      ∀ μ₂ ∈ Metric.closedBall (0 : ℝ) r_small,
        ‖lyapunovSystemField lam fx fy Fx Fy s μ₁ w -
          lyapunovSystemField lam fx fy Fx Fy s μ₂ w‖ ≤ Lμ * ‖μ₁ - μ₂‖)
    (hz_ball : ∀ μ ∈ Metric.closedBall (0 : ℝ) r_small, ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi),
      z μ t ∈ Metric.closedBall ((0 : ℝ), (0 : ℝ)) rU) :
    ContinuousOn (fun q : ℝ × Icc (0 : ℝ) (2 * Real.pi) ↦ z q.1 q.2)
      (Metric.closedBall (0 : ℝ) r_small ×ˢ univ) := by
  rw [continuousOn_iff_continuous_domRestrict]
  rw [Metric.continuous_iff]
  intro q ε hε
  let μ₁ : ℝ := q.val.1
  have hμ₁ : μ₁ ∈ Metric.closedBall (0 : ℝ) r_small := q.property.1
  let s₁ : Icc (0 : ℝ) (2 * Real.pi) := q.val.2
  have hz₁_cont : Continuous (fun s : Icc (0 : ℝ) (2 * Real.pi) ↦ z μ₁ s) :=
    (hz_spec μ₁ (hballV hμ₁)).1.continuous.comp continuous_subtypeVal
  obtain ⟨δ_s, hδ_s, hball_s⟩ := Metric.continuous_iff.mp hz₁_cont s₁ (ε / 2) (half_pos hε)
  have hz₀_cont : ContinuousAt z₀ μ₁ := (hz₀_an μ₁ (hballV hμ₁)).continuousAt
  have hgr_tend : Tendsto (fun μ : ℝ ↦
      gronwallBound ‖z₀ μ - z₀ μ₁‖ L (Lμ * ‖μ - μ₁‖) (2 * Real.pi)) (𝓝 μ₁) (𝓝 0) := by
    have h1 : ContinuousAt (fun μ : ℝ ↦
        ‖z₀ μ - z₀ μ₁‖ * Real.exp (L * (2 * Real.pi)) +
          (Lμ * ‖μ - μ₁‖) / L * (Real.exp (L * (2 * Real.pi)) - 1)) μ₁ := by
      fun_prop
    have h2 : (fun μ : ℝ ↦ gronwallBound ‖z₀ μ - z₀ μ₁‖ L (Lμ * ‖μ - μ₁‖) (2 * Real.pi)) =
        fun μ : ℝ ↦ ‖z₀ μ - z₀ μ₁‖ * Real.exp (L * (2 * Real.pi)) +
          (Lμ * ‖μ - μ₁‖) / L * (Real.exp (L * (2 * Real.pi)) - 1) := by
      funext μ
      rw [gronwallBound_of_K_ne_0 hL_pos.ne']
    rw [h2]
    simpa using h1.tendsto
  obtain ⟨δ_μ, hδ_μ, hball_μ⟩ := Metric.mem_nhds_iff.mp
    (hgr_tend.eventually (gt_mem_nhds (half_pos hε)))
  refine ⟨min δ_μ δ_s, lt_min hδ_μ hδ_s, fun q' hq' ↦ ?_⟩
  let μ₂ : ℝ := q'.val.1
  have hμ₂ : μ₂ ∈ Metric.closedBall (0 : ℝ) r_small := q'.property.1
  let s₂ : Icc (0 : ℝ) (2 * Real.pi) := q'.val.2
  rw [Subtype.dist_eq, Prod.dist_eq] at hq'
  have hdist_μ : dist μ₂ μ₁ < δ_μ :=
    (le_max_left _ _).trans_lt (hq'.trans_le (min_le_left _ _))
  have hdist_s : dist s₂ s₁ < δ_s :=
    (le_max_right _ _).trans_lt (hq'.trans_le (min_le_right _ _))
  have hgr := norm_sol_sub_le_of_perturbed
    (v₁ := fun t w ↦ lyapunovSystemField lam fx fy Fx Fy t μ₂ w)
    (v₂ := fun t w ↦ lyapunovSystemField lam fx fy Fx Fy t μ₁ w)
    (s := fun _ ↦ Metric.closedBall ((0 : ℝ), (0 : ℝ)) rU)
    (a := 0) (b := 2 * Real.pi) (L := L) (δ := Lμ * ‖μ₂ - μ₁‖)
    (x := z μ₂) (y := z μ₁)
    (hz_spec μ₂ (hballV hμ₂)).1.continuous.continuousOn
    (fun t _ ↦ (hz_spec μ₂ (hballV hμ₂)).1.2 t)
    (fun t ht ↦ hz_ball μ₂ hμ₂ t (Ioo_subset_Icc_self ht))
    (hz_spec μ₁ (hballV hμ₁)).1.continuous.continuousOn
    (fun t _ ↦ (hz_spec μ₁ (hballV hμ₁)).1.2 t)
    (fun t ht ↦ hz_ball μ₁ hμ₁ t (Ioo_subset_Icc_self ht))
    (fun t ht ↦ hf_lip_w t (Ioo_subset_Icc_self ht) μ₂ hμ₂)
    (fun t ht ↦ hf_lip_μ t (Ioo_subset_Icc_self ht) (z μ₁ t)
      (hz_ball μ₁ hμ₁ t (Ioo_subset_Icc_self ht)) μ₂ hμ₂ μ₁ hμ₁)
    (s₂ : ℝ) s₂.property
  rw [(hz_spec μ₂ (hballV hμ₂)).2, (hz_spec μ₁ (hballV hμ₁)).2, sub_zero] at hgr
  have hmono : gronwallBound ‖z₀ μ₂ - z₀ μ₁‖ L (Lμ * ‖μ₂ - μ₁‖) (s₂ : ℝ) ≤
      gronwallBound ‖z₀ μ₂ - z₀ μ₁‖ L (Lμ * ‖μ₂ - μ₁‖) (2 * Real.pi) :=
    gronwallBound_mono (norm_nonneg _) (mul_nonneg hLμ_pos.le (norm_nonneg _))
      hL_pos.le s₂.property.2
  have h1 : dist (z μ₂ s₂) (z μ₁ s₂) < ε / 2 := by
    rw [dist_eq_norm]
    exact (hgr.trans hmono).trans_lt (hball_μ hdist_μ)
  have h2 : dist (z μ₁ s₂) (z μ₁ s₁) < ε / 2 := hball_s s₂ hdist_s
  change dist (z μ₂ s₂) (z μ₁ s₁) < ε
  linarith [dist_triangle (z μ₂ s₂) (z μ₁ s₂) (z μ₁ s₁)]

/-- **Malkin–Lyapunov Theorem (Schur–Cohn monodromy stability along the periodic branch)**:
under the hypotheses of `ODE.existsUnique_analyticOnNhd_periodic_lyapunovSystem` together with
the second-order nonresonance condition `2 * lam ∉ ℤ`, there exist open neighborhoods `V ⊆ I`
of `0` and `O ⊆ U₀` of `(0, 0)`, a real-analytic initial-value branch `z₀ : ℝ → ℝ × ℝ` on `V`
with `z₀ 0 = (0, 0)`, `2π`-periodic solutions `z μ` (`μ ∈ V`) locally unique in `O` with
`z 0 t = (0, 0)`, and a threshold `δ₀ > 0` such that for every `μ ∈ V` satisfying `|μ| < δ₀`
and the negative averaged-divergence condition
`μ * ∫ t in 0..2π, (∂_x F_x(t, (0, 0), 0) + ∂_y F_y(t, (0, 0), 0)) < 0`,
the period-`2π` monodromy matrix `M(μ)` along `z μ` satisfies the strict Schur–Cohn stability
inequalities `|M(μ).det| < 1` and `|M(μ).trace| < 1 + M(μ).det`. -/
theorem existsUnique_analyticOnNhd_asymptoticallyStable_lyapunovSystem
    {lam : ℝ} {U₀ : Set (ℝ × ℝ)} (hU₀ : IsOpen U₀) (h0_U₀ : (0, 0) ∈ U₀)
    {I : Set ℝ} (hI : IsOpen I) (h0_I : (0 : ℝ) ∈ I)
    {S : ℝ × ℝ → ℝ} (hS_an : AnalyticOnNhd ℝ S U₀)
    {fx fy : ℝ × ℝ → ℝ}
    (hfx_ham : ∀ z ∈ U₀, fx z = -fderiv ℝ (fun y ↦ S (z.1, y)) z.2 1)
    (hfy_ham : ∀ z ∈ U₀, fy z = fderiv ℝ (fun x ↦ S (x, z.2)) z.1 1)
    (hfx0 : fx (0, 0) = 0) (hfy0 : fy (0, 0) = 0)
    (hdfx0 : fderiv ℝ fx (0, 0) = 0) (hdfy0 : fderiv ℝ fy (0, 0) = 0)
    {Fx Fy : ℝ × (ℝ × ℝ) × ℝ → ℝ}
    (hFx_an : AnalyticOnNhd ℝ Fx (univ ×ˢ U₀ ×ˢ I))
    (hFy_an : AnalyticOnNhd ℝ Fy (univ ×ˢ U₀ ×ˢ I))
    (hFx_per : ∀ t z μ, Fx (t + 2 * Real.pi, z, μ) = Fx (t, z, μ))
    (hFy_per : ∀ t z μ, Fy (t + 2 * Real.pi, z, μ) = Fy (t, z, μ))
    (hlam2 : ∀ n : ℤ, 2 * lam ≠ (n : ℝ)) :
    ∃ V : Set ℝ, IsOpen V ∧ (0 : ℝ) ∈ V ∧ V ⊆ I ∧
      ∃ O : Set (ℝ × ℝ), IsOpen O ∧ (0, 0) ∈ O ∧ O ⊆ U₀ ∧
        ∃ z₀ : ℝ → ℝ × ℝ, AnalyticOnNhd ℝ z₀ V ∧ z₀ 0 = (0, 0) ∧
          ∃ z : ℝ → ℝ → ℝ × ℝ,
            (∀ μ ∈ V, IsNonautPeriodicODESol (2 * Real.pi)
              (fun t ↦ lyapunovSystemField lam fx fy Fx Fy t μ) (z μ) ∧
              z μ 0 = z₀ μ ∧ z μ 0 ∈ O ∧ ∀ t : ℝ, z μ t ∈ U₀) ∧
            (∀ t : ℝ, z 0 t = (0, 0)) ∧
            (∀ μ ∈ V, ∀ y : ℝ → ℝ × ℝ,
              IsNonautPeriodicODESol (2 * Real.pi)
                (fun t ↦ lyapunovSystemField lam fx fy Fx Fy t μ) y →
              y 0 ∈ O →
              (∀ t ∈ Icc (0 : ℝ) (2 * Real.pi), y t ∈ U₀) →
              ∀ t : ℝ, y t = z μ t) ∧
            ∃ δ₀ > 0, ∀ μ ∈ V, |μ| < δ₀ →
              μ * ∫ t in (0 : ℝ)..(2 * Real.pi),
                (fderiv ℝ (fun x ↦ Fx (t, (x, 0), 0)) 0 1 +
                  fderiv ℝ (fun y ↦ Fy (t, (0, y), 0)) 0 1) < 0 →
              let M := TauCeti.monodromyOp
                (lyapunovVariationalMatrix lam fx fy Fx Fy μ (z μ)) (2 * Real.pi) 0
              |M.det| < 1 ∧ |M.trace| < 1 + M.det := by
  have hlam1 : ∀ n : ℤ, lam ≠ (n : ℝ) := fun n hn ↦ by
    have h2 : 2 * lam = ((2 * n : ℤ) : ℝ) := by push_cast; linarith
    exact hlam2 (2 * n) h2
  obtain ⟨V, hV_open, h0_V, hV_I, O, hO_open, h0_O, hO_U₀, z₀, hz₀_an, hz₀_base,
      z, hz_spec, hz_zero, hz_uniq⟩ :=
    existsUnique_analyticOnNhd_periodic_lyapunovSystem hU₀ h0_U₀ hI h0_I hS_an
      hfx_ham hfy_ham hfx0 hfy0 hdfx0 hdfy0 hFx_an hFy_an hFx_per hFy_per hlam1
  refine ⟨V, hV_open, h0_V, hV_I, O, hO_open, h0_O, hO_U₀, z₀, hz₀_an, hz₀_base,
    z, hz_spec, hz_zero, hz_uniq, ?_⟩
  obtain ⟨rU, hrU, r_small, hr_small, L, hL_pos, Lμ, hLμ_pos, B, hB_pos, hballU, hballV,
      hf_lip_w, hf_lip_μ, hz_gronwall⟩ :=
    uniform_gronwall_bound_lyapunov hU₀ h0_U₀ hI h0_I hS_an hfx_ham hfy_ham hfx0 hfy0
      hFx_an hFy_an hV_open h0_V hV_I hz₀_an hz₀_base
      (fun μ hμ ↦ ⟨(hz_spec μ hμ).1, (hz_spec μ hμ).2.1⟩)
  -- Part 1: Continuity of `μ ↦ M(μ)` at `0` yields `|M(μ).trace| < 1 + M(μ).det` for `|μ| < δ₂`
  have hz_cont := continuousOn_branch_on_closedBall hz₀_an
    (fun μ hμ ↦ ⟨(hz_spec μ hμ).1, (hz_spec μ hμ).2.1⟩) hL_pos hLμ_pos hballV hf_lip_w
    hf_lip_μ (fun μ hμ t ht ↦ (hz_gronwall μ hμ t ht).2)
  have hA_cont := continuousOn_lyapunovVariationalMatrix_param (lam := lam) hU₀ hI hS_an
    hfx_ham hfy_ham hFx_an hFy_an hz_cont (hballV.trans hV_I)
    (fun μ hμ s hs ↦ hballU (hz_gronwall μ hμ s hs).2)
  let muTilde : ℝ → ℝ := fun μ ↦ (projIcc (-r_small) r_small (by linarith) μ : ℝ)
  have hmuTilde_cont : Continuous muTilde :=
    continuous_subtypeVal.comp (continuous_projIcc (h := by linarith))
  have hmuTilde_mem : ∀ μ : ℝ, muTilde μ ∈ Metric.closedBall (0 : ℝ) r_small := fun μ ↦ by
    have hmem := (projIcc (-r_small) r_small (by linarith) μ).property
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le]
    exact ⟨hmem.1, hmem.2⟩
  have hmuTilde_zero : muTilde 0 = 0 :=
    congrArg Subtype.val (projIcc_of_mem (by linarith) ⟨by linarith, by linarith⟩)
  have hmuTilde_eq : ∀ μ : ℝ, |μ| < r_small → muTilde μ = μ := fun μ hμ ↦ by
    have hmem : μ ∈ Icc (-r_small) r_small := ⟨(abs_lt.mp hμ).1.le, (abs_lt.mp hμ).2.le⟩
    exact congrArg Subtype.val (projIcc_of_mem (by linarith) hmem)
  let p : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun μ t ↦
    lyapunovVariationalMatrix lam fx fy Fx Fy (muTilde μ) (z (muTilde μ)) t
  have hp_cont : Continuous (Function.uncurry p) :=
    (continuousOn_iff_continuous_domRestrict.mp hA_cont).comp
      ((hmuTilde_cont.comp continuous_fst).prodMk continuous_snd |>.subtype_mk
        fun q ↦ ⟨hmuTilde_mem q.1, trivial⟩)
  have hM_tilde_cont : Continuous (fun μ : ℝ ↦ TauCeti.dysonSeriesLeft (p μ) (2 * Real.pi)) :=
    (TauCeti.continuous_parametric_dysonSeriesLeft hp_cont).comp
      (continuous_id.prodMk continuous_const)
  have hM0_eq : TauCeti.dysonSeriesLeft (p 0) (2 * Real.pi) =
      (Matrix.SpecialLinearGroup.rotation (-(2 * Real.pi * lam)) : Matrix (Fin 2) (Fin 2) ℝ) := by
    have hp0 : p 0 = fun _ : ℝ ↦ lam • Matrix.of ![![0, -(1 : ℝ)], ![1, 0]] := by
      have hz0_fun : z 0 = fun _ ↦ (0, 0) := funext hz_zero
      funext t
      have h1 : p 0 t = Matrix.of fun i j : Fin 2 ↦
          let v := fderiv ℝ (fun w ↦ lyapunovSystemField lam fx fy Fx Fy
            (projIcc 0 (2 * Real.pi) Real.two_pi_pos.le t) 0 w) (0, 0)
            (if j = 0 then (1, 0) else (0, 1))
          if i = 0 then v.1 else v.2 := by
        simp only [p, hmuTilde_zero, hz0_fun]
        rfl
      rw [h1]
      exact congrFun (lyapunovVariationalMatrix_zero_eq hU₀ h0_U₀ hS_an hfx_ham hfy_ham
        hdfx0 hdfy0 Fx Fy) t
    rw [hp0, ← TauCeti.monodromyOp_zero_right, monodromyOp_rotation]
  have htr_lt0 :
      |((Matrix.SpecialLinearGroup.rotation (-(2 * Real.pi * lam)) :
          Matrix (Fin 2) (Fin 2) ℝ)).trace| <
        1 + ((Matrix.SpecialLinearGroup.rotation (-(2 * Real.pi * lam)) :
          Matrix (Fin 2) (Fin 2) ℝ)).det := by
    rw [trace_coe_rotation, Real.cos_neg, (Matrix.SpecialLinearGroup.rotation _).prop, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 2)]
    linarith [abs_cos_two_pi_mul_lt_one hlam2]
  have hsc_trace_cont : Continuous (fun μ : ℝ ↦
      (1 + (TauCeti.dysonSeriesLeft (p μ) (2 * Real.pi)).det) -
        |(TauCeti.dysonSeriesLeft (p μ) (2 * Real.pi)).trace|) := by
    have hdet_c : Continuous (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M.det) :=
      continuous_id.matrix_det
    have htr_c : Continuous (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M.trace) := by
      have h00 : Continuous (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) :=
        (continuous_pi_iff.mp (continuous_pi_iff.mp continuous_id 0) 0)
      have h11 : Continuous (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 1) :=
        (continuous_pi_iff.mp (continuous_pi_iff.mp continuous_id 1) 1)
      rw [show (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M.trace) = fun M ↦ M 0 0 + M 1 1 from
        funext Matrix.trace_fin_two]
      exact h00.add h11
    exact (continuous_const.add (hdet_c.comp hM_tilde_cont)).sub
      ((htr_c.comp hM_tilde_cont).abs)
  obtain ⟨δ₂, hδ₂_pos, hδ₂_ball⟩ := Metric.mem_nhds_iff.mp
    ((hsc_trace_cont.continuousAt (x := 0)).eventually
      (lt_mem_nhds (a := (0 : ℝ)) (by
        dsimp only
        rw [hM0_eq]
        linarith)))
  -- Part 2: Liouville's formula yields `|M(μ).det| < 1` for `|μ| < δ₁` when `μ * I₀ < 0`
  let divF : ℝ × (ℝ × ℝ) × ℝ → ℝ := fun q ↦
    fderiv ℝ (fun x ↦ Fx (q.1, (x, q.2.1.2), q.2.2)) q.2.1.1 1 +
      fderiv ℝ (fun y ↦ Fy (q.1, (q.2.1.1, y), q.2.2)) q.2.1.2 1
  have hdivF_cont : ContinuousOn divF (univ ×ˢ U₀ ×ˢ I) := by
    have hU_F : IsOpen (univ ×ˢ U₀ ×ˢ I : Set (ℝ × (ℝ × ℝ) × ℝ)) :=
      isOpen_univ.prod (hU₀.prod hI)
    have hcd_Fx : ContDiffOn ℝ ∞ Fx (univ ×ˢ U₀ ×ˢ I) := hFx_an.contDiffOn hU_F.uniqueDiffOn
    have hcd_Fy : ContDiffOn ℝ ∞ Fy (univ ×ˢ U₀ ×ˢ I) := hFy_an.contDiffOn hU_F.uniqueDiffOn
    have hd_an : ∀ {G : ℝ × (ℝ × ℝ) × ℝ → ℝ}, AnalyticOnNhd ℝ G (univ ×ˢ U₀ ×ˢ I) →
        ContinuousOn (fun q : ℝ × (ℝ × ℝ) × ℝ ↦ fderiv ℝ G q) (univ ×ˢ U₀ ×ˢ I) := by
      intro G hG
      have hcd : ContDiffOn ℝ ∞ G (univ ×ˢ U₀ ×ˢ I) := hG.contDiffOn hU_F.uniqueDiffOn
      have h1 := (hcd.continuousOn_iteratedFDerivWithin (m := 1) (by simp)
        hU_F.uniqueDiffOn).congr fun q hq ↦ (iteratedFDerivWithin_of_isOpen 1 hU_F hq).symm
      have hfun : (fun q : ℝ × (ℝ × ℝ) × ℝ ↦ fderiv ℝ G q) =
          (continuousMultilinearCurryFin1 ℝ (ℝ × (ℝ × ℝ) × ℝ) ℝ) ∘
            (fun q ↦ iteratedFDeriv ℝ 1 G q) := by
        funext q; refine ContinuousLinearMap.ext fun v ↦ ?_
        simp [continuousMultilinearCurryFin1_apply]
      rw [hfun]
      exact (continuousMultilinearCurryFin1 ℝ (ℝ × (ℝ × ℝ) × ℝ) ℝ).continuous.comp_continuousOn h1
    let ev_x : ((ℝ × (ℝ × ℝ) × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), ((1 : ℝ), (0 : ℝ)), (0 : ℝ))
    let ev_y : ((ℝ × (ℝ × ℝ) × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), ((0 : ℝ), (1 : ℝ)), (0 : ℝ))
    refine ((ev_x.continuous.comp_continuousOn (hd_an hFx_an)).add
      (ev_y.continuous.comp_continuousOn (hd_an hFy_an))).congr fun q hq ↦ ?_
    have hFx_d : DifferentiableAt ℝ Fx q :=
      (hcd_Fx.contDiffAt (hU_F.mem_nhds hq)).differentiableAt (by simp)
    have hFy_d : DifferentiableAt ℝ Fy q :=
      (hcd_Fy.contDiffAt (hU_F.mem_nhds hq)).differentiableAt (by simp)
    have hx_sub : HasFDerivAt (fun x : ℝ ↦ Fx (q.1, (x, q.2.1.2), q.2.2))
        ((fderiv ℝ Fx q).comp ((ContinuousLinearMap.inr ℝ ℝ ((ℝ × ℝ) × ℝ)).comp
          ((ContinuousLinearMap.inl ℝ (ℝ × ℝ) ℝ).comp (ContinuousLinearMap.inl ℝ ℝ ℝ))))
        q.2.1.1 :=
      HasFDerivAt.comp (f := fun x : ℝ ↦ (q.1, (x, q.2.1.2), q.2.2)) (g := Fx)
        q.2.1.1 hFx_d.hasFDerivAt
        (HasFDerivAt.comp (f := fun x : ℝ ↦ ((x, q.2.1.2), q.2.2))
          (g := fun r : (ℝ × ℝ) × ℝ ↦ (q.1, r)) q.2.1.1
          (hasFDerivAt_prodMk_right (𝕜 := ℝ) q.1 (q.2.1, q.2.2))
          (HasFDerivAt.comp (f := fun x : ℝ ↦ (x, q.2.1.2))
            (g := fun w : ℝ × ℝ ↦ (w, q.2.2)) q.2.1.1
            (hasFDerivAt_prodMk_left (𝕜 := ℝ) q.2.1 q.2.2)
            (hasFDerivAt_prodMk_left (𝕜 := ℝ) q.2.1.1 q.2.1.2)))
    have hy_sub : HasFDerivAt (fun y : ℝ ↦ Fy (q.1, (q.2.1.1, y), q.2.2))
        ((fderiv ℝ Fy q).comp ((ContinuousLinearMap.inr ℝ ℝ ((ℝ × ℝ) × ℝ)).comp
          ((ContinuousLinearMap.inl ℝ (ℝ × ℝ) ℝ).comp (ContinuousLinearMap.inr ℝ ℝ ℝ))))
        q.2.1.2 :=
      HasFDerivAt.comp (f := fun y : ℝ ↦ (q.1, (q.2.1.1, y), q.2.2)) (g := Fy)
        q.2.1.2 hFy_d.hasFDerivAt
        (HasFDerivAt.comp (f := fun y : ℝ ↦ ((q.2.1.1, y), q.2.2))
          (g := fun r : (ℝ × ℝ) × ℝ ↦ (q.1, r)) q.2.1.2
          (hasFDerivAt_prodMk_right (𝕜 := ℝ) q.1 (q.2.1, q.2.2))
          (HasFDerivAt.comp (f := fun y : ℝ ↦ (q.2.1.1, y))
            (g := fun w : ℝ × ℝ ↦ (w, q.2.2)) q.2.1.2
            (hasFDerivAt_prodMk_left (𝕜 := ℝ) q.2.1 q.2.2)
            (hasFDerivAt_prodMk_right (𝕜 := ℝ) q.2.1.1 q.2.1.2)))
    simp only [divF, ev_x, ev_y, hx_sub.fderiv, hy_sub.fderiv,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply]
    rfl
  let I₀ : ℝ := ∫ t in (0 : ℝ)..(2 * Real.pi), divF (t, (0, 0), 0)
  have hdet_thresh : ∃ δ₁ > 0, ∀ μ ∈ V, |μ| < δ₁ → μ * I₀ < 0 →
      |(TauCeti.monodromyOp (lyapunovVariationalMatrix lam fx fy Fx Fy μ (z μ))
        (2 * Real.pi) 0).det| < 1 := by
    by_cases hI₀ : I₀ = 0
    · refine ⟨1, zero_lt_one, fun μ _ _ hneg ↦ ?_⟩
      rw [hI₀, mul_zero] at hneg
      exact absurd hneg (lt_irrefl 0)
    · have hI₀_pos : 0 < |I₀| := abs_pos.mpr hI₀
      let ε_div : ℝ := |I₀| / (4 * Real.pi)
      have hε_div : 0 < ε_div := by positivity
      let K_div : Set (ℝ × (ℝ × ℝ) × ℝ) :=
        Icc (0 : ℝ) (2 * Real.pi) ×ˢ Metric.closedBall ((0 : ℝ), (0 : ℝ)) rU ×ˢ
          Metric.closedBall (0 : ℝ) r_small
      have hK_cpt : IsCompact K_div :=
        isCompact_Icc.prod ((isCompact_closedBall ((0 : ℝ), (0 : ℝ)) rU).prod
          (isCompact_closedBall (0 : ℝ) r_small))
      have hK_sub : K_div ⊆ univ ×ˢ U₀ ×ˢ I := fun q hq ↦
        ⟨trivial, hballU hq.2.1, hV_I (hballV hq.2.2)⟩
      have huc := hK_cpt.uniformContinuousOn_of_continuous (hdivF_cont.mono hK_sub)
      rw [Metric.uniformContinuousOn_iff] at huc
      obtain ⟨η, hη_pos, hη_bound⟩ := huc ε_div hε_div
      obtain ⟨r₂, hr₂_pos, hr₂_ball⟩ := Metric.mem_nhds_iff.mp
        ((tendsto_gronwallBound_zero (hz₀_an 0 h0_V).continuousAt hz₀_base hL_pos).eventually
          (gt_mem_nhds hη_pos))
      let δ₁ : ℝ := min (min r_small (η / 2)) (r₂ / 2)
      have hδ₁_pos : 0 < δ₁ := lt_min (lt_min hr_small (half_pos hη_pos)) (half_pos hr₂_pos)
      refine ⟨δ₁, hδ₁_pos, fun μ hμ_V hμ_lt hneg ↦ ?_⟩
      have hμ_r_small : μ ∈ Metric.closedBall (0 : ℝ) r_small := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (hμ_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _))).le
      have hμ_r₂ : μ ∈ Metric.ball (0 : ℝ) r₂ := by
        rw [Metric.mem_ball, dist_zero_right]
        exact hμ_lt.trans ((min_le_right _ _).trans_lt (half_lt_self hr₂_pos))
      have hgr_η : gronwallBound ‖z₀ μ‖ L (B * |μ|) (2 * Real.pi) < η := hr₂_ball hμ_r₂
      have hdiv_close : ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi),
          |divF (t, z μ t, μ) - divF (t, (0, 0), 0)| ≤ ε_div := by
        intro t ht
        have hp1 : (t, z μ t, μ) ∈ K_div :=
          ⟨ht, (hz_gronwall μ hμ_r_small t ht).2, hμ_r_small⟩
        have hp2 : (t, ((0 : ℝ), (0 : ℝ)), (0 : ℝ)) ∈ K_div :=
          ⟨ht, Metric.mem_closedBall_self hrU.le, Metric.mem_closedBall_self hr_small.le⟩
        have hdist_pt : dist (t, z μ t, μ) (t, ((0 : ℝ), (0 : ℝ)), (0 : ℝ)) < η := by
          rw [Prod.dist_eq, Prod.dist_eq]
          dsimp only
          rw [dist_self, show ((0 : ℝ), (0 : ℝ)) = 0 from rfl, dist_zero_right, dist_zero_right,
            Real.norm_eq_abs]
          refine max_lt hη_pos (max_lt ?_ ?_)
          · exact ((hz_gronwall μ hμ_r_small t ht).1).trans_lt hgr_η
          · exact hμ_lt.trans (((min_le_left _ _).trans (min_le_right _ _)).trans_lt
              (half_lt_self hη_pos))
        exact (hη_bound _ hp1 _ hp2 hdist_pt).le
      have hcont_J : ContinuousOn (fun t : ℝ ↦ divF (t, z μ t, μ)) (Icc 0 (2 * Real.pi)) :=
        hdivF_cont.comp ((continuous_id.prodMk ((hz_spec μ hμ_V).1.continuous.prodMk
          continuous_const)).continuousOn)
          fun t _ ↦ ⟨trivial, (hz_spec μ hμ_V).2.2.2 t, hV_I hμ_V⟩
      have hcont_I₀ : ContinuousOn (fun t : ℝ ↦ divF (t, (0, 0), 0)) (Icc 0 (2 * Real.pi)) :=
        hdivF_cont.comp ((continuous_id.prodMk continuous_const).continuousOn)
          fun t _ ↦ ⟨trivial, h0_U₀, h0_I⟩
      have hint_diff : |(∫ t in (0 : ℝ)..(2 * Real.pi), divF (t, z μ t, μ)) - I₀| ≤
          |I₀| / 2 := by
        have hsub_eq : (∫ t in (0 : ℝ)..(2 * Real.pi), divF (t, z μ t, μ)) - I₀ =
            ∫ t in (0 : ℝ)..(2 * Real.pi), (divF (t, z μ t, μ) - divF (t, (0, 0), 0)) :=
          (intervalIntegral.integral_sub (hcont_J.intervalIntegrable_of_Icc Real.two_pi_pos.le)
            (hcont_I₀.intervalIntegrable_of_Icc Real.two_pi_pos.le)).symm
        rw [hsub_eq]
        have hbound_int := intervalIntegral.norm_integral_le_of_norm_le_const
          (f := fun t ↦ divF (t, z μ t, μ) - divF (t, (0, 0), 0))
          (C := ε_div) (a := 0) (b := 2 * Real.pi)
          (fun t ht ↦ by
            rw [uIoc_of_le Real.two_pi_pos.le] at ht
            rw [Real.norm_eq_abs]
            exact hdiv_close t (Ioc_subset_Icc_self ht))
        rw [Real.norm_eq_abs, sub_zero, abs_of_pos Real.two_pi_pos] at hbound_int
        have hcalc : ε_div * (2 * Real.pi) = |I₀| / 2 := by
          dsimp [ε_div]
          field_simp [Real.pi_ne_zero]
          norm_num
        linarith
      let Jμ : ℝ := ∫ t in (0 : ℝ)..(2 * Real.pi), divF (t, z μ t, μ)
      have hμJ_neg : μ * Jμ < 0 := by
        have habs_J : |μ * (Jμ - I₀)| ≤ |μ| * (|I₀| / 2) := by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left hint_diff (abs_nonneg _)
        have hprod_abs : |μ| * |I₀| = -(μ * I₀) := by
          rw [← abs_mul, abs_of_neg hneg]
        have h1 : μ * (Jμ - I₀) ≤ |μ * (Jμ - I₀)| := le_abs_self _
        linarith [show μ * Jμ = μ * I₀ + μ * (Jμ - I₀) by ring]
      have htr_int : (∫ t in (0 : ℝ)..(2 * Real.pi),
          (lyapunovVariationalMatrix lam fx fy Fx Fy μ (z μ) t).trace) = μ * Jμ := by
        have hcongr : ∫ t in (0 : ℝ)..(2 * Real.pi),
            (lyapunovVariationalMatrix lam fx fy Fx Fy μ (z μ) t).trace =
            ∫ t in (0 : ℝ)..(2 * Real.pi), μ * divF (t, z μ t, μ) := by
          refine intervalIntegral.integral_congr fun t ht ↦ ?_
          rw [uIcc_of_le Real.two_pi_pos.le] at ht
          exact trace_lyapunovVariationalMatrix_eq hU₀ hI hS_an hfx_ham hfy_ham
            hFx_an hFy_an (hV_I hμ_V) ht ((hz_spec μ hμ_V).2.2.2 t)
        rw [hcongr, intervalIntegral.integral_const_mul]
      have hAμ_cont : Continuous (lyapunovVariationalMatrix lam fx fy Fx Fy μ (z μ)) :=
        (continuousOn_iff_continuous_domRestrict.mp hA_cont).comp
          (continuous_const.prodMk continuous_id |>.subtype_mk
            fun t ↦ ⟨hμ_r_small, trivial⟩)
      have hdet_eq : (TauCeti.monodromyOp (lyapunovVariationalMatrix lam fx fy Fx Fy μ (z μ))
          (2 * Real.pi) 0).det = Real.exp (μ * Jμ) := by
        rw [TauCeti.monodromyOp_zero_right, TauCeti.det_dysonSeriesLeft_matrix hAμ_cont, htr_int]
      rw [hdet_eq, abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
      exact hμJ_neg
  obtain ⟨δ₁, hδ₁_pos, hδ₁_det⟩ := hdet_thresh
  let δ₀ : ℝ := min (min r_small δ₁) δ₂
  have hδ₀_pos : 0 < δ₀ := lt_min (lt_min hr_small hδ₁_pos) hδ₂_pos
  refine ⟨δ₀, hδ₀_pos, fun μ hμ_V hμ_lt hneg ↦ ?_⟩
  have hμ_r_small : |μ| < r_small := hμ_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hμ_δ₁ : |μ| < δ₁ := hμ_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hμ_δ₂ : |μ| < δ₂ := hμ_lt.trans_le (min_le_right _ _)
  refine ⟨hδ₁_det μ hμ_V hμ_δ₁ hneg, ?_⟩
  have hp_eq : p μ = lyapunovVariationalMatrix lam fx fy Fx Fy μ (z μ) := by
    funext t
    simp [p, hmuTilde_eq μ hμ_r_small]
  have hM_eq : TauCeti.monodromyOp (lyapunovVariationalMatrix lam fx fy Fx Fy μ (z μ))
      (2 * Real.pi) 0 = TauCeti.dysonSeriesLeft (p μ) (2 * Real.pi) := by
    rw [TauCeti.monodromyOp_zero_right, hp_eq]
  have htr_bound := hδ₂_ball (by simpa [dist_zero_right] using hμ_δ₂)
  rw [mem_ofPred_eq] at htr_bound
  rw [hM_eq]
  linarith

/-- **Active and resonant witnesses for the Malkin–Lyapunov theorem**:
1. *(Active Schur–Cohn stability witness at `λ = 1/3`)*: for the damped perturbed quartic
   Hamiltonian oscillator `S(x, y) = (x² + y²)² / 4`, `f_x(x, y) = -y(x² + y²)`,
   `f_y(x, y) = x(x² + y²)`, `F_x(t, x, y, μ) = -x + cos t`, `F_y(t, x, y, μ) = -y + sin t` with
   `λ = 1/3` (`2λ = 2/3 ∉ ℤ`), `existsUnique_analyticOnNhd_asymptoticallyStable_lyapunovSystem`
   produces a real-analytic `2π`-periodic branch `z(μ)` whose monodromy matrix `M(μ)` satisfies
   the strict Schur–Cohn stability inequalities `|M(μ).det| < 1` and `|M(μ).trace| < 1 + M(μ).det`
   for all sufficiently small `μ > 0`.
2. *(Half-integer parametric resonance boundary witness at `λ = 1/2`)*: when `2λ = 1 ∈ ℤ`, the
   unperturbed monodromy matrix `R(2πλ) = -I₂` lies on the Schur–Cohn stability boundary
   `|(R(2πλ)).trace| = 1 + (R(2πλ)).det = 2`. -/
theorem exists_malkinLyapunov_witnesses :
    ((∃ V : Set ℝ, IsOpen V ∧ (0 : ℝ) ∈ V ∧
      ∃ z₀ : ℝ → ℝ × ℝ, AnalyticOnNhd ℝ z₀ V ∧ z₀ 0 = (0, 0) ∧
        ∃ z : ℝ → ℝ → ℝ × ℝ, ∃ δ₀ > 0,
          ∀ μ ∈ V, 0 < μ → μ < δ₀ →
            let fx := fun w : ℝ × ℝ ↦ -w.2 * (w.1 ^ 2 + w.2 ^ 2)
            let fy := fun w : ℝ × ℝ ↦ w.1 * (w.1 ^ 2 + w.2 ^ 2)
            let Fx := fun q : ℝ × (ℝ × ℝ) × ℝ ↦ -q.2.1.1 + Real.cos q.1
            let Fy := fun q : ℝ × (ℝ × ℝ) × ℝ ↦ -q.2.1.2 + Real.sin q.1
            let M := TauCeti.monodromyOp
              (lyapunovVariationalMatrix (1 / 3) fx fy Fx Fy μ (z μ)) (2 * Real.pi) 0
            IsNonautPeriodicODESol (2 * Real.pi)
              (fun t ↦ lyapunovSystemField (1 / 3) fx fy Fx Fy t μ) (z μ) ∧
              z μ 0 = z₀ μ ∧ |M.det| < 1 ∧ |M.trace| < 1 + M.det) ∧
     (|((Matrix.SpecialLinearGroup.rotation (-(2 * Real.pi * (1 / 2))) :
          Matrix (Fin 2) (Fin 2) ℝ)).trace| =
       1 + ((Matrix.SpecialLinearGroup.rotation (-(2 * Real.pi * (1 / 2))) :
          Matrix (Fin 2) (Fin 2) ℝ)).det)) := by
  refine ⟨?_, ?_⟩
  · let S : ℝ × ℝ → ℝ := fun w ↦ (w.1 ^ 2 + w.2 ^ 2) ^ 2 * (1 / 4)
    let fx : ℝ × ℝ → ℝ := fun w ↦ -w.2 * (w.1 ^ 2 + w.2 ^ 2)
    let fy : ℝ × ℝ → ℝ := fun w ↦ w.1 * (w.1 ^ 2 + w.2 ^ 2)
    let Fx : ℝ × (ℝ × ℝ) × ℝ → ℝ := fun q ↦ -q.2.1.1 + Real.cos q.1
    let Fy : ℝ × (ℝ × ℝ) × ℝ → ℝ := fun q ↦ -q.2.1.2 + Real.sin q.1
    have hS_an : AnalyticOnNhd ℝ S univ := fun w _ ↦
      (((analyticAt_fst.pow 2).add (analyticAt_snd.pow 2)).pow 2).mul analyticAt_const
    have hfx_ham : ∀ w ∈ (univ : Set (ℝ × ℝ)), fx w = -fderiv ℝ (fun y ↦ S (w.1, y)) w.2 1 := by
      intro w _
      have hd : HasDerivAt (fun y : ℝ ↦ S (w.1, y)) (w.2 * (w.1 ^ 2 + w.2 ^ 2)) w.2 := by
        dsimp only [S]
        have hsum : HasDerivAt (fun y : ℝ ↦ w.1 ^ 2 + y ^ 2) (0 + 2 * w.2) w.2 :=
          (hasDerivAt_const w.2 (w.1 ^ 2)).add ((hasDerivAt_pow 2 w.2).congr_deriv (by ring))
        exact ((hsum.pow 2).mul_const (1 / 4)).congr_deriv (by ring)
      rw [hd.hasFDerivAt.fderiv]
      simp [fx]
    have hfy_ham : ∀ w ∈ (univ : Set (ℝ × ℝ)), fy w = fderiv ℝ (fun x ↦ S (x, w.2)) w.1 1 := by
      intro w _
      have hd : HasDerivAt (fun x : ℝ ↦ S (x, w.2)) (w.1 * (w.1 ^ 2 + w.2 ^ 2)) w.1 := by
        dsimp only [S]
        have hsum : HasDerivAt (fun x : ℝ ↦ x ^ 2 + w.2 ^ 2) (2 * w.1 + 0) w.1 :=
          ((hasDerivAt_pow 2 w.1).congr_deriv (by ring)).add (hasDerivAt_const w.1 (w.2 ^ 2))
        exact ((hsum.pow 2).mul_const (1 / 4)).congr_deriv (by ring)
      rw [hd.hasFDerivAt.fderiv]
      simp [fy]
    have hfx0 : fx (0, 0) = 0 := by simp [fx]
    have hfy0 : fy (0, 0) = 0 := by simp [fy]
    have hcubic : ∀ g : ℝ × ℝ → ℝ, (∀ h : ℝ × ℝ, ‖g h‖ ≤ 2 * ‖h‖ ^ 3) →
        fderiv ℝ g (0, 0) = 0 := by
      intro g hg
      have hg0 : g 0 = 0 := norm_le_zero_iff.mp (by simpa using hg 0)
      have hd : HasFDerivAt g (0 : (ℝ × ℝ) →L[ℝ] ℝ) (0, 0) := by
        rw [hasFDerivAt_iff_tendsto]
        refine squeeze_zero (fun _ ↦ by positivity) (fun h ↦ ?_) (by
          simpa using (((continuous_id (X := ℝ × ℝ)).norm.pow 2).continuousAt
            (x := ((0, 0) : ℝ × ℝ))).tendsto.const_mul (2 : ℝ))
        simp only [Prod.mk_zero_zero, hg0, sub_zero, zero_apply]
        by_cases hh : h = 0
        · subst hh; simp
        · have hpos : 0 < ‖h‖ := norm_pos_iff.mpr hh
          calc ‖h‖⁻¹ * ‖g h‖ ≤ ‖h‖⁻¹ * (2 * ‖h‖ ^ 3) := by gcongr; exact hg h
            _ = 2 * ‖h‖ ^ 2 := by field_simp [hpos.ne']
      exact hd.fderiv
    have hrad_le : ∀ h : ℝ × ℝ, |h.1 ^ 2 + h.2 ^ 2| ≤ 2 * ‖h‖ ^ 2 := fun h ↦ by
      calc |h.1 ^ 2 + h.2 ^ 2| ≤ |h.1 ^ 2| + |h.2 ^ 2| := abs_add_le _ _
        _ = |h.1| ^ 2 + |h.2| ^ 2 := by simp [abs_pow]
        _ ≤ ‖h‖ ^ 2 + ‖h‖ ^ 2 := by
            gcongr <;> first | exact le_max_left _ _ | exact le_max_right _ _
        _ = 2 * ‖h‖ ^ 2 := by ring
    have hdfx0 : fderiv ℝ fx (0, 0) = 0 := hcubic fx fun h ↦ by
      rw [Real.norm_eq_abs]; dsimp [fx]; rw [abs_mul, abs_neg]
      calc |h.2| * |h.1 ^ 2 + h.2 ^ 2| ≤ ‖h‖ * (2 * ‖h‖ ^ 2) := by
            gcongr <;> first | exact le_max_right _ _ | exact hrad_le h
        _ = 2 * ‖h‖ ^ 3 := by ring
    have hdfy0 : fderiv ℝ fy (0, 0) = 0 := hcubic fy fun h ↦ by
      rw [Real.norm_eq_abs]; dsimp [fy]; rw [abs_mul]
      calc |h.1| * |h.1 ^ 2 + h.2 ^ 2| ≤ ‖h‖ * (2 * ‖h‖ ^ 2) := by
            gcongr <;> first | exact le_max_left _ _ | exact hrad_le h
        _ = 2 * ‖h‖ ^ 3 := by ring
    have hFx_an : AnalyticOnNhd ℝ Fx (univ ×ˢ univ ×ˢ univ) := fun q _ ↦
      (analyticAt_fst.comp (analyticAt_fst.comp analyticAt_snd)).neg.add
        (Real.analyticAt_cos.comp analyticAt_fst)
    have hFy_an : AnalyticOnNhd ℝ Fy (univ ×ˢ univ ×ˢ univ) := fun q _ ↦
      (analyticAt_snd.comp (analyticAt_fst.comp analyticAt_snd)).neg.add
        (Real.analyticAt_sin.comp analyticAt_fst)
    have hFx_per : ∀ t w μ, Fx (t + 2 * Real.pi, w, μ) = Fx (t, w, μ) := fun _ _ _ ↦ by
      simp [Fx, Real.cos_add_two_pi]
    have hFy_per : ∀ t w μ, Fy (t + 2 * Real.pi, w, μ) = Fy (t, w, μ) := fun _ _ _ ↦ by
      simp [Fy, Real.sin_add_two_pi]
    have hlam2 : ∀ n : ℤ, 2 * (1 / 3 : ℝ) ≠ (n : ℝ) := fun n hn ↦ by
      have h2 : (2 : ℤ) = 3 * n := by exact_mod_cast (by linarith : (2 : ℝ) = 3 * (n : ℝ))
      omega
    obtain ⟨V, hV_open, h0_V, _, _, _, _, _, z₀, hz₀_an, hz₀_base, z, hz_spec, _, _,
        δ₀, hδ₀_pos, hstab⟩ :=
      existsUnique_analyticOnNhd_asymptoticallyStable_lyapunovSystem isOpen_univ (mem_univ _)
        isOpen_univ (mem_univ _) hS_an hfx_ham hfy_ham hfx0 hfy0 hdfx0 hdfy0
        hFx_an hFy_an hFx_per hFy_per hlam2
    refine ⟨V, hV_open, h0_V, z₀, hz₀_an, hz₀_base, z, δ₀, hδ₀_pos, fun μ hμ hμ_pos hμ_lt ↦ ?_⟩
    have hdiv_int : ∫ t in (0 : ℝ)..(2 * Real.pi),
        (fderiv ℝ (fun x ↦ Fx (t, (x, 0), 0)) 0 1 +
          fderiv ℝ (fun y ↦ Fy (t, (0, y), 0)) 0 1) = -(4 * Real.pi) := by
      have hcongr : ∀ t ∈ uIcc (0 : ℝ) (2 * Real.pi),
          fderiv ℝ (fun x ↦ Fx (t, (x, 0), 0)) 0 1 +
            fderiv ℝ (fun y ↦ Fy (t, (0, y), 0)) 0 1 = -2 := fun t _ ↦ by
        have hdx : HasDerivAt (fun x : ℝ ↦ Fx (t, (x, 0), 0)) (-1) 0 :=
          ((hasDerivAt_id (0 : ℝ)).neg.add (hasDerivAt_const 0 (Real.cos t))).congr_deriv
            (by norm_num)
        have hdy : HasDerivAt (fun y : ℝ ↦ Fy (t, (0, y), 0)) (-1) 0 :=
          ((hasDerivAt_id (0 : ℝ)).neg.add (hasDerivAt_const 0 (Real.sin t))).congr_deriv
            (by norm_num)
        rw [hdx.hasFDerivAt.fderiv, hdy.hasFDerivAt.fderiv]; norm_num
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const,
        sub_zero, smul_eq_mul]; ring
    have hneg : μ * ∫ t in (0 : ℝ)..(2 * Real.pi),
        (fderiv ℝ (fun x ↦ Fx (t, (x, 0), 0)) 0 1 +
          fderiv ℝ (fun y ↦ Fy (t, (0, y), 0)) 0 1) < 0 := by
      rw [hdiv_int]; have hpi := Real.pi_pos; nlinarith
    obtain ⟨hdet_lt, htr_lt⟩ := hstab μ hμ (by rwa [abs_of_pos hμ_pos]) hneg
    exact ⟨(hz_spec μ hμ).1, (hz_spec μ hμ).2.1, hdet_lt, htr_lt⟩
  · have hangle : 2 * Real.pi * (1 / 2 : ℝ) = Real.pi := by ring
    rw [(Matrix.SpecialLinearGroup.rotation _).prop, trace_coe_rotation, Real.cos_neg, hangle,
      Real.cos_pi]
    norm_num

end MalkinLyapunov

end ODE
