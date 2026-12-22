/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.Normed.Operator.Basic

/-!
# Quantitative Uniform Implicit Function Theorem on Banach Spaces

This module formalizes quantitative linear-operator inversion bounds and the quantitative uniform
implicit function theorem on Banach spaces over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$:
bounded-below range-inverse characterization ($c \|x\| \le \|A x\| \iff \exists B :
\mathrm{im}(A) \to_L X, \|B\| \le c^{-1}$), Banach Neumann-series perturbation
($\|A^{-1}\| \le M / (1 - M \delta_{\mathrm{op}})$), uniform $C^1$ implicit function existence,
uniqueness, derivative formula $\mathrm{D}\varphi_t(x) =
-(\mathrm{D}_2 F_t(x, \varphi_t(x)))^{-1} \circ \mathrm{D}_1 F_t(x, \varphi_t(x))$, strict
open-ball containment under $L g_2(\delta) < \varepsilon (1 - \alpha)$, quantitative Lipschitz
bounds, a Hahn--Banach nontrivial Banach witness, and boundary/sign sharpness examples.

## Main declarations

* `ContinuousLinearMap.apply_range_leftInverse`,
  `ContinuousLinearMap.exists_range_leftInverse_norm_le_iff`,
  `ContinuousLinearMap.exists_range_inverse_norm_le_iff`: Kreyszig characterization of
  $c \|x\| \le \|A x\|$ via a bounded linear inverse on $\mathrm{im}(A)$ of norm $\le c^{-1}$.
* `ContinuousLinearMap.exists_continuousLinearEquiv_of_norm_sub_le`: Banach Neumann-series
  perturbation isomorphism and inverse norm bound $M / (1 - M \delta_{\mathrm{op}})$.
* `ContDiffOn.exists_uniform_implicit_function`,
  `ContDiffOn.exists_uniform_implicit_function_of_exists_equiv`: quantitative uniform implicit
  function theorem on Banach spaces under standard Lean axioms.
* `ContDiffOn.mem_ball_of_uniform_implicit_lt`,
  `ContDiffOn.exists_uniform_implicit_function_ball`: strict open-ball containment under
  $L g_2(\delta) < \varepsilon (1 - \alpha)$.
* `ContDiffOn.eqOn_of_uniform_implicit`, `ContDiffOn.norm_uniform_implicit_sub_le`,
  `ContDiffOn.norm_uniform_implicit_sub_base_le`: uniqueness on $B(x_{0,t}, \delta)$ and
  quantitative Lipschitz and basepoint error bounds.
* `ContDiffOn.exists_uniform_implicit_nontrivial_witness`,
  `ContDiffOn.exists_uniform_implicit_boundary_attainment`,
  `ContDiffOn.exists_uniform_implicit_minus_sign_witness`: active Banach witness and sharpness
  examples.

## References

* Emilien Flayac, Iman Shames, *Nonuniform Observability for Moving Horizon Estimation and
  Stability with Respect to Additive Perturbation*, arXiv:2104.12328 (2021) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Asymptotics Filter Metric Set Topology
open scoped ContDiff NNReal

/-! ### 1. Bounded-Below Operators and Banach Neumann Perturbation -/

namespace ContinuousLinearMap

section BoundedBelow

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- Any continuous linear left inverse $B : \mathrm{im}(A) \to_L X$ of $A : X \to_L Y$ is
automatically a right inverse on $\mathrm{im}(A)$: $A(B y) = y$ for every $y \in \mathrm{im}(A)$. -/
theorem apply_range_leftInverse (A : X →L[𝕜] Y) (B : LinearMap.range (A : X →ₗ[𝕜] Y) →L[𝕜] X)
    (hBA : ∀ x : X, B ⟨A x, LinearMap.mem_range_self (A : X →ₗ[𝕜] Y) x⟩ = x)
    (y : LinearMap.range (A : X →ₗ[𝕜] Y)) : A (B y) = y.val := by
  obtain ⟨x, hx⟩ := y.property
  have hy : y = ⟨A x, LinearMap.mem_range_self (A : X →ₗ[𝕜] Y) x⟩ := Subtype.ext hx.symm
  rw [hy, hBA x]

/-- Kreyszig bounded-below characterization: for $A : X \to_L Y$ between normed spaces and $c > 0$,
there exists a continuous linear left inverse $B : \mathrm{im}(A) \to_L X$ of operator norm at most
$c^{-1}$ if and only if $c \|x\| \le \|A x\|$ for every $x \in X$. -/
theorem exists_range_leftInverse_norm_le_iff (A : X →L[𝕜] Y) {c : ℝ} (hc : 0 < c) :
    (∃ B : LinearMap.range (A : X →ₗ[𝕜] Y) →L[𝕜] X,
      (∀ x : X, B ⟨A x, LinearMap.mem_range_self (A : X →ₗ[𝕜] Y) x⟩ = x) ∧ ‖B‖ ≤ c⁻¹) ↔
      ∀ x : X, c * ‖x‖ ≤ ‖A x‖ := by
  constructor
  · rintro ⟨B, hBA, hB⟩ x
    refine (le_inv_mul_iff₀ hc).1 ?_
    calc
      ‖x‖ = ‖B ⟨A x, LinearMap.mem_range_self (A : X →ₗ[𝕜] Y) x⟩‖ := by rw [hBA x]
      _ ≤ ‖B‖ * ‖(⟨A x, LinearMap.mem_range_self (A : X →ₗ[𝕜] Y) x⟩ :
          LinearMap.range (A : X →ₗ[𝕜] Y))‖ := B.le_opNorm _
      _ ≤ c⁻¹ * ‖A x‖ := mul_le_mul_of_nonneg_right hB (norm_nonneg (A x))
  · intro hcoerc
    have hsurj : Function.Surjective A.rangeRestrict :=
      LinearMap.surjective_rangeRestrict (A : X →ₗ[𝕜] Y)
    have hC : ∀ x : X, ‖x‖ ≤ c⁻¹ * ‖A.rangeRestrict x‖ :=
      fun x ↦ (le_inv_mul_iff₀ hc).2 (hcoerc x)
    obtain ⟨E, hEA⟩ := A.rangeRestrict.isInvertible_of_surjective_of_forall_norm_le hsurj hC
    refine ⟨(E.symm : LinearMap.range (A : X →ₗ[𝕜] Y) →L[𝕜] X), fun x ↦ ?_, ?_⟩
    · have hEx : E x = ⟨A x, LinearMap.mem_range_self (A : X →ₗ[𝕜] Y) x⟩ :=
        DFunLike.congr_fun hEA x
      simp [← hEx]
    · refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.2 hc.le) fun y ↦ ?_
      have hy := hC (E.symm y)
      rwa [← hEA, ContinuousLinearEquiv.coe_coe, E.apply_symm_apply] at hy

/-- Two-sided range-inverse form of `exists_range_leftInverse_norm_le_iff`, recording both
$B(A x) = x$ and $A(B y) = y$ alongside $\|B\| \le c^{-1}$. -/
theorem exists_range_inverse_norm_le_iff (A : X →L[𝕜] Y) {c : ℝ} (hc : 0 < c) :
    (∃ B : LinearMap.range (A : X →ₗ[𝕜] Y) →L[𝕜] X,
      (∀ x : X, B ⟨A x, LinearMap.mem_range_self (A : X →ₗ[𝕜] Y) x⟩ = x) ∧
      (∀ y : LinearMap.range (A : X →ₗ[𝕜] Y), A (B y) = y.val) ∧ ‖B‖ ≤ c⁻¹) ↔
      ∀ x : X, c * ‖x‖ ≤ ‖A x‖ := by
  rw [← exists_range_leftInverse_norm_le_iff A hc]
  exact ⟨fun ⟨B, hBA, _, hB⟩ ↦ ⟨B, hBA, hB⟩,
    fun ⟨B, hBA, hB⟩ ↦ ⟨B, hBA, apply_range_leftInverse A B hBA, hB⟩⟩

end BoundedBelow

section NeumannPerturbation

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]

/-- Banach Neumann-series perturbation bound: if $Y$ is complete, $L : Y \simeq_L Z$ satisfies
$\|L^{-1}\| \le M$ with $0 < M$, and $A : Y \to_L Z$ satisfies $\|A - L\| \le \delta_{\mathrm{op}}$
with $M \delta_{\mathrm{op}} < 1$, then $A$ is a topological linear isomorphism $E : Y \simeq_L Z$
onto all of $Z$ with $\|E^{-1}\| \le M / (1 - M \delta_{\mathrm{op}})$ and
$(M^{-1} - \delta_{\mathrm{op}}) \|h\| \le \|A h\|$ for every $h \in Y$. -/
theorem exists_continuousLinearEquiv_of_norm_sub_le
    (L : Y ≃L[𝕜] Z) {A : Y →L[𝕜] Z} {M δ_op : ℝ}
    (hM : 0 < M) (hL : ‖(L.symm : Z →L[𝕜] Y)‖ ≤ M)
    (hAL : ‖A - (L : Y →L[𝕜] Z)‖ ≤ δ_op) (hMδ : M * δ_op < 1) :
    ∃ E : Y ≃L[𝕜] Z, (E : Y →L[𝕜] Z) = A ∧
      ‖(E.symm : Z →L[𝕜] Y)‖ ≤ M / (1 - M * δ_op) ∧
      ∀ h : Y, (M⁻¹ - δ_op) * ‖h‖ ≤ ‖A h‖ := by
  have hLinv : (L : Y →L[𝕜] Z).IsInvertible := ContinuousLinearMap.isInvertible_equiv
  have hL_inv_norm : ‖(L : Y →L[𝕜] Z).inverse‖ ≤ M := by
    rwa [ContinuousLinearMap.inverse_equiv]
  have hM_sub_lt : M * ‖A - (L : Y →L[𝕜] Z)‖ < 1 :=
    (mul_le_mul_of_nonneg_left hAL hM.le).trans_lt hMδ
  have hAinv : A.IsInvertible := hLinv.of_mul_norm_sub_lt hL_inv_norm hM_sub_lt
  have hAnorm : ‖A.inverse‖ ≤ M / (1 - M * ‖A - (L : Y →L[𝕜] Z)‖) :=
    hLinv.norm_inverse_le_of_mul_norm_sub_lt hL_inv_norm hM_sub_lt
  obtain ⟨E, hEA⟩ := hAinv
  refine ⟨E, hEA, ?_, fun h ↦ ?_⟩
  · have hE_symm : ‖(E.symm : Z →L[𝕜] Y)‖ = ‖A.inverse‖ := by
      rw [← hEA, ContinuousLinearMap.inverse_equiv]
    have hden_pos : 0 < 1 - M * δ_op := sub_pos.2 hMδ
    have hden_le : 1 - M * δ_op ≤ 1 - M * ‖A - (L : Y →L[𝕜] Z)‖ :=
      sub_le_sub_left (mul_le_mul_of_nonneg_left hAL hM.le) 1
    exact hE_symm.trans_le (hAnorm.trans (div_le_div_of_nonneg_left hM.le hden_pos hden_le))
  · have hLh : M⁻¹ * ‖h‖ ≤ ‖L h‖ := by
      rw [inv_mul_le_iff₀ hM]
      calc
        ‖h‖ = ‖L.symm (L h)‖ := by rw [L.symm_apply_apply]
        _ ≤ ‖(L.symm : Z →L[𝕜] Y)‖ * ‖L h‖ := (L.symm : Z →L[𝕜] Y).le_opNorm (L h)
        _ ≤ M * ‖L h‖ := mul_le_mul_of_nonneg_right hL (norm_nonneg (L h))
    have hdiff : ‖L h‖ ≤ ‖A h‖ + δ_op * ‖h‖ :=
      calc
        ‖L h‖ = ‖A h - (A - (L : Y →L[𝕜] Z)) h‖ := by
          congr 1; simp [sub_apply]
        _ ≤ ‖A h‖ + ‖(A - (L : Y →L[𝕜] Z)) h‖ := norm_sub_le _ _
        _ ≤ ‖A h‖ + ‖A - (L : Y →L[𝕜] Z)‖ * ‖h‖ :=
          add_le_add_right ((A - (L : Y →L[𝕜] Z)).le_opNorm h) _
        _ ≤ ‖A h‖ + δ_op * ‖h‖ :=
          add_le_add_right (mul_le_mul_of_nonneg_right hAL (norm_nonneg h)) _
    linarith

end NeumannPerturbation

end ContinuousLinearMap

/-! ### 2. Quantitative Uniform Implicit Function Theorem on Banach Spaces -/

namespace ContDiffOn

section UniformImplicit

variable {𝕜 : Type*} [RCLike 𝕜] {J : Type*}
  {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]

omit [CompleteSpace Y] in
/-- Partial Fréchet derivatives and joint linear decomposition at an interior point of $\Omega$. -/
private lemma hasFDerivAt_partials_of_contDiffOn
    {Ω : Set (X × Y)} (hΩ : IsOpen Ω) {f : X × Y → Z} (hf : ContDiffOn 𝕜 1 f Ω)
    {x : X} {y : Y} (hp : (x, y) ∈ Ω) :
    HasFDerivAt f (fderiv 𝕜 f (x, y)) (x, y) ∧
      HasFDerivAt (fun u ↦ f (u, y)) (fderiv 𝕜 (fun u ↦ f (u, y)) x) x ∧
      HasFDerivAt (fun v ↦ f (x, v)) (fderiv 𝕜 (fun v ↦ f (x, v)) y) y ∧
      fderiv 𝕜 (fun u ↦ f (u, y)) x = (fderiv 𝕜 f (x, y)).comp (.inl 𝕜 X Y) ∧
      fderiv 𝕜 (fun v ↦ f (x, v)) y = (fderiv 𝕜 f (x, y)).comp (.inr 𝕜 X Y) := by
  have hAt : HasFDerivAt f (fderiv 𝕜 f (x, y)) (x, y) :=
    ((hf.contDiffAt (hΩ.mem_nhds hp)).differentiableAt one_ne_zero).hasFDerivAt
  have h1 := hAt.comp x (hasFDerivAt_prodMk_left (𝕜 := 𝕜) x y)
  have h2 := hAt.comp y (hasFDerivAt_prodMk_right (𝕜 := 𝕜) x y)
  exact ⟨hAt, h1.fderiv ▸ h1, h2.fderiv ▸ h2, h1.fderiv, h2.fderiv⟩

omit [CompleteSpace Y] in
/-- Contraction Lipschitz estimate on $\overline{B}(y_0, \varepsilon)$ for the frozen-derivative
iteration $y \mapsto y - L_0^{-1}(f(x, y))$. -/
private lemma norm_frozenNewton_sub_le
    {Ω : Set (X × Y)} (hΩ : IsOpen Ω) {f : X × Y → Z} (hf : ContDiffOn 𝕜 1 f Ω)
    {x₀ : X} {y₀ : Y} {δ ε L α : ℝ} (hL : 0 < L) (hS : ball x₀ δ ×ˢ closedBall y₀ ε ⊆ Ω)
    (L₀ : Y ≃L[𝕜] Z) (hL₀ : (L₀ : Y →L[𝕜] Z) = fderiv 𝕜 (fun y ↦ f (x₀, y)) y₀)
    (hL₀_norm : ‖(L₀.symm : Z →L[𝕜] Y)‖ ≤ L) {g₁ : ℝ → ℝ → ℝ}
    (hg₁_mono : ∀ ⦃r₁ r₂ s₁ s₂ : ℝ⦄,
      0 ≤ r₁ → r₁ ≤ r₂ → r₂ ≤ δ → 0 ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ ε → g₁ r₁ s₁ ≤ g₁ r₂ s₂)
    (hg₁ : ∀ x ∈ ball x₀ δ, ∀ y ∈ closedBall y₀ ε,
      ‖fderiv 𝕜 (fun y' ↦ f (x, y')) y - fderiv 𝕜 (fun y' ↦ f (x₀, y')) y₀‖ ≤
        g₁ ‖x - x₀‖ ‖y - y₀‖)
    (hLg₁ : L * g₁ δ ε ≤ α) {x : X} (hx : x ∈ ball x₀ δ)
    {y₁ y₂ : Y} (hy₁ : y₁ ∈ closedBall y₀ ε) (hy₂ : y₂ ∈ closedBall y₀ ε) :
    ‖(y₁ - L₀.symm (f (x, y₁))) - (y₂ - L₀.symm (f (x, y₂)))‖ ≤ α * ‖y₁ - y₂‖ := by
  let _ : NormedSpace ℝ Y := NormedSpace.restrictScalars ℝ 𝕜 Y
  let G : Y → Y := fun y ↦ y - L₀.symm (f (x, y))
  have hx_le : ‖x - x₀‖ ≤ δ := by rw [← dist_eq_norm]; exact (mem_ball.1 hx).le
  have hG_deriv : ∀ y ∈ closedBall y₀ ε,
      HasFDerivWithinAt G
        ((ContinuousLinearMap.id 𝕜 Y -
          (L₀.symm : Z →L[𝕜] Y).comp (fderiv 𝕜 (fun y' ↦ f (x, y')) y)).restrictScalars ℝ)
        (closedBall y₀ ε) y := by
    intro y hy
    have hf₂ := (hasFDerivAt_partials_of_contDiffOn hΩ hf (hS ⟨hx, hy⟩)).2.2.1
    exact (((hasFDerivAt_id y).sub
      ((L₀.symm : Z →L[𝕜] Y).hasFDerivAt.comp y hf₂)).restrictScalars ℝ).hasFDerivWithinAt
  have hG_bound : ∀ y ∈ closedBall y₀ ε,
      ‖(ContinuousLinearMap.id 𝕜 Y -
        (L₀.symm : Z →L[𝕜] Y).comp (fderiv 𝕜 (fun y' ↦ f (x, y')) y)).restrictScalars ℝ‖ ≤ α := by
    intro y hy
    rw [ContinuousLinearMap.norm_restrictScalars]
    have hy_le : ‖y - y₀‖ ≤ ε := by rwa [mem_closedBall, dist_eq_norm] at hy
    have hid_eq : ContinuousLinearMap.id 𝕜 Y -
        (L₀.symm : Z →L[𝕜] Y).comp (fderiv 𝕜 (fun y' ↦ f (x, y')) y) =
        (L₀.symm : Z →L[𝕜] Y).comp ((L₀ : Y →L[𝕜] Z) - fderiv 𝕜 (fun y' ↦ f (x, y')) y) := by
      ext v; simp [sub_apply]
    rw [hid_eq]
    calc
      ‖(L₀.symm : Z →L[𝕜] Y).comp ((L₀ : Y →L[𝕜] Z) - fderiv 𝕜 (fun y' ↦ f (x, y')) y)‖
        ≤ ‖(L₀.symm : Z →L[𝕜] Y)‖ * ‖(L₀ : Y →L[𝕜] Z) - fderiv 𝕜 (fun y' ↦ f (x, y')) y‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ = ‖(L₀.symm : Z →L[𝕜] Y)‖ *
          ‖fderiv 𝕜 (fun y' ↦ f (x, y')) y - fderiv 𝕜 (fun y' ↦ f (x₀, y')) y₀‖ := by
          rw [hL₀, norm_sub_rev]
      _ ≤ L * g₁ ‖x - x₀‖ ‖y - y₀‖ :=
          mul_le_mul hL₀_norm (hg₁ x hx y hy) (norm_nonneg _) hL.le
      _ ≤ L * g₁ δ ε :=
          mul_le_mul_of_nonneg_left
            (hg₁_mono (norm_nonneg _) hx_le le_rfl (norm_nonneg _) hy_le le_rfl) hL.le
      _ ≤ α := hLg₁
  exact (convex_closedBall y₀ ε).norm_image_sub_le_of_norm_hasFDerivWithin_le
    hG_deriv hG_bound hy₂ hy₁

/-- Single-slice differentiability and $C^1$ regularity for any map $\psi : X \to Y$ solving
$f(x, \psi(x)) = 0$ inside $\overline{B}(y_0, \varepsilon)$ under the quantitative contraction
hypotheses. -/
private lemma hasFDerivAt_and_contDiffOn_of_uniform_implicit_slice
    {Ω : Set (X × Y)} (hΩ : IsOpen Ω) {f : X × Y → Z} (hf : ContDiffOn 𝕜 1 f Ω)
    {x₀ : X} {y₀ : Y} {δ ε L α : ℝ} (hL : 0 < L) (hα : α < 1)
    (hS : ball x₀ δ ×ˢ closedBall y₀ ε ⊆ Ω)
    (L₀ : Y ≃L[𝕜] Z) (hL₀ : (L₀ : Y →L[𝕜] Z) = fderiv 𝕜 (fun y ↦ f (x₀, y)) y₀)
    (hL₀_norm : ‖(L₀.symm : Z →L[𝕜] Y)‖ ≤ L) {g₁ : ℝ → ℝ → ℝ}
    (hg₁_mono : ∀ ⦃r₁ r₂ s₁ s₂ : ℝ⦄,
      0 ≤ r₁ → r₁ ≤ r₂ → r₂ ≤ δ → 0 ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ ε → g₁ r₁ s₁ ≤ g₁ r₂ s₂)
    (hg₁ : ∀ x ∈ ball x₀ δ, ∀ y ∈ closedBall y₀ ε,
      ‖fderiv 𝕜 (fun y' ↦ f (x, y')) y - fderiv 𝕜 (fun y' ↦ f (x₀, y')) y₀‖ ≤
        g₁ ‖x - x₀‖ ‖y - y₀‖)
    (hLg₁ : L * g₁ δ ε ≤ α) {ψ : X → Y}
    (hψ_mem : ∀ x ∈ ball x₀ δ, ψ x ∈ closedBall y₀ ε)
    (hψ_zero : ∀ x ∈ ball x₀ δ, f (x, ψ x) = 0) :
    (∀ x ∈ ball x₀ δ, ∀ x' ∈ ball x₀ δ,
      (1 - α) * ‖ψ x' - ψ x‖ ≤ L * ‖f (x', ψ x) - f (x, ψ x)‖) ∧
    ContDiffOn 𝕜 1 ψ (ball x₀ δ) ∧
    (∀ x ∈ ball x₀ δ, ∃ E : Y ≃L[𝕜] Z,
      (E : Y →L[𝕜] Z) = fderiv 𝕜 (fun y ↦ f (x, y)) (ψ x) ∧
      ‖(E.symm : Z →L[𝕜] Y)‖ ≤ L / (1 - L * g₁ δ ε) ∧
      HasFDerivAt ψ (-(E.symm : Z →L[𝕜] Y).comp (fderiv 𝕜 (fun x' ↦ f (x', ψ x)) x)) x ∧
      fderiv 𝕜 ψ x = -(E.symm : Z →L[𝕜] Y).comp (fderiv 𝕜 (fun x' ↦ f (x', ψ x)) x)) := by
  let G : X → Y → Y := fun x y ↦ y - L₀.symm (f (x, y))
  have hfix : ∀ x ∈ ball x₀ δ, G x (ψ x) = ψ x := fun x hx ↦ by simp [G, hψ_zero x hx]
  have hstab : ∀ x ∈ ball x₀ δ, ∀ x' ∈ ball x₀ δ,
      (1 - α) * ‖ψ x' - ψ x‖ ≤ L * ‖f (x', ψ x) - f (x, ψ x)‖ := by
    intro x hx x' hx'
    have hlip : ‖G x' (ψ x') - G x' (ψ x)‖ ≤ α * ‖ψ x' - ψ x‖ :=
      norm_frozenNewton_sub_le hΩ hf hL hS L₀ hL₀ hL₀_norm hg₁_mono hg₁ hLg₁ hx'
        (hψ_mem x' hx') (hψ_mem x hx)
    have hres : ‖G x' (ψ x) - ψ x‖ ≤ L * ‖f (x', ψ x) - f (x, ψ x)‖ := by
      have heq : G x' (ψ x) - ψ x = -L₀.symm (f (x', ψ x) - f (x, ψ x)) := by
        simp [G, hψ_zero x hx]
      rw [heq, norm_neg]
      exact ((L₀.symm : Z →L[𝕜] Y).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right hL₀_norm (norm_nonneg _))
    have htri : ‖ψ x' - ψ x‖ ≤ α * ‖ψ x' - ψ x‖ + L * ‖f (x', ψ x) - f (x, ψ x)‖ :=
      calc
        ‖ψ x' - ψ x‖ = ‖(G x' (ψ x') - G x' (ψ x)) + (G x' (ψ x) - ψ x)‖ := by
          rw [hfix x' hx']; congr 1; abel
        _ ≤ ‖G x' (ψ x') - G x' (ψ x)‖ + ‖G x' (ψ x) - ψ x‖ := norm_add_le _ _
        _ ≤ α * ‖ψ x' - ψ x‖ + L * ‖f (x', ψ x) - f (x, ψ x)‖ := add_le_add hlip hres
    linarith
  have h1α_pos : 0 < 1 - α := sub_pos.2 hα
  have hψ_contAt : ∀ x ∈ ball x₀ δ, ContinuousAt ψ x := by
    intro x hx
    have hp : (x, ψ x) ∈ Ω := hS ⟨hx, hψ_mem x hx⟩
    have hf_slice_cont : ContinuousAt (fun x' ↦ f (x', ψ x)) x :=
      ((hf.contDiffAt (hΩ.mem_nhds hp)).continuousAt).tendsto.comp
        (continuousAt_id.prodMk continuousAt_const)
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hf_slice_cont).const_mul (L / (1 - α)))
    filter_upwards [isOpen_ball.mem_nhds hx] with x' hx'
    rw [div_mul_eq_mul_div, le_div_iff₀ h1α_pos, mul_comm]
    exact hstab x hx x' hx'
  have hψ_deriv_all : ∀ x ∈ ball x₀ δ, ∃ E : Y ≃L[𝕜] Z,
      (E : Y →L[𝕜] Z) = fderiv 𝕜 (fun y ↦ f (x, y)) (ψ x) ∧
      ‖(E.symm : Z →L[𝕜] Y)‖ ≤ L / (1 - L * g₁ δ ε) ∧
      HasFDerivAt ψ (-(E.symm : Z →L[𝕜] Y).comp (fderiv 𝕜 (fun x' ↦ f (x', ψ x)) x)) x ∧
      fderiv 𝕜 ψ x = -(E.symm : Z →L[𝕜] Y).comp (fderiv 𝕜 (fun x' ↦ f (x', ψ x)) x) := by
    intro x hx
    have hp : (x, ψ x) ∈ Ω := hS ⟨hx, hψ_mem x hx⟩
    obtain ⟨hf_at, hf₁, -, hD₁_eq, hD₂_eq⟩ := hasFDerivAt_partials_of_contDiffOn hΩ hf hp
    let D₁ : X →L[𝕜] Z := fderiv 𝕜 (fun x' ↦ f (x', ψ x)) x
    let D₂ : Y →L[𝕜] Z := fderiv 𝕜 (fun y ↦ f (x, y)) (ψ x)
    have hx_le : ‖x - x₀‖ ≤ δ := by rw [← dist_eq_norm]; exact (mem_ball.1 hx).le
    have hy_le : ‖ψ x - y₀‖ ≤ ε := by
      have hm := hψ_mem x hx; rwa [mem_closedBall, dist_eq_norm] at hm
    have hD₂_sub : ‖D₂ - (L₀ : Y →L[𝕜] Z)‖ ≤ g₁ δ ε := by
      rw [hL₀]
      exact (hg₁ x hx (ψ x) (hψ_mem x hx)).trans
        (hg₁_mono (norm_nonneg _) hx_le le_rfl (norm_nonneg _) hy_le le_rfl)
    obtain ⟨E, hE, hE_norm, -⟩ :=
      ContinuousLinearMap.exists_continuousLinearEquiv_of_norm_sub_le L₀ hL hL₀_norm
        hD₂_sub (hLg₁.trans_lt hα)
    have hψ_bigO : (fun x' ↦ ψ x' - ψ x) =O[𝓝 x] (fun x' ↦ x' - x) := by
      refine (IsBigO.of_bound (L / (1 - α)) ?_).trans hf₁.isBigO_sub
      filter_upwards [isOpen_ball.mem_nhds hx] with x' hx'
      rw [div_mul_eq_mul_div, le_div_iff₀ h1α_pos, mul_comm]
      exact hstab x hx x' hx'
    have hpair_bigO : (fun x' ↦ (x', ψ x') - (x, ψ x)) =O[𝓝 x] (fun x' ↦ x' - x) :=
      (isBigO_refl (fun x' ↦ x' - x) (𝓝 x)).prod_left hψ_bigO
    have htend : Tendsto (fun x' ↦ (x', ψ x')) (𝓝 x) (𝓝 (x, ψ x)) :=
      (continuousAt_id.prodMk (hψ_contAt x hx)).tendsto
    have hrem_o :
        (fun x' ↦ f (x', ψ x') - f (x, ψ x) - fderiv 𝕜 f (x, ψ x) ((x', ψ x') - (x, ψ x))) =o[𝓝 x]
          (fun x' ↦ x' - x) :=
      (hf_at.isLittleO.comp_tendsto htend).trans_isBigO hpair_bigO
    have hlin_o : (fun x' ↦ D₁ (x' - x) + E (ψ x' - ψ x)) =o[𝓝 x] (fun x' ↦ x' - x) := by
      refine hrem_o.neg_left.congr' ?_ EventuallyEq.rfl
      filter_upwards [isOpen_ball.mem_nhds hx] with x' hx'
      have hsplit : fderiv 𝕜 f (x, ψ x) ((x', ψ x') - (x, ψ x)) =
          D₁ (x' - x) + D₂ (ψ x' - ψ x) := by
        have hp_eq : (x', ψ x') - (x, ψ x) =
            ContinuousLinearMap.inl 𝕜 X Y (x' - x) +
              ContinuousLinearMap.inr 𝕜 X Y (ψ x' - ψ x) := by ext <;> simp
        rw [hp_eq, map_add]; simp [D₁, D₂, hD₁_eq, hD₂_eq]
      rw [hψ_zero x' hx', hψ_zero x hx, sub_self, zero_sub, neg_neg, hsplit, ← hE]; rfl
    have hfinal_o :
        (fun x' ↦ ψ x' - ψ x - (-(E.symm : Z →L[𝕜] Y).comp D₁) (x' - x)) =o[𝓝 x]
          (fun x' ↦ x' - x) := by
      refine ((E.symm : Z →L[𝕜] Y).isBigO_comp _ (𝓝 x)).trans_isLittleO hlin_o |>.congr' ?_
        EventuallyEq.rfl
      refine Eventually.of_forall fun x' ↦ ?_
      simp only [map_add, map_sub, ContinuousLinearEquiv.coe_coe, E.symm_apply_apply,
        neg_apply, ContinuousLinearMap.comp_apply]
      abel
    have hhas : HasFDerivAt ψ (-(E.symm : Z →L[𝕜] Y).comp D₁) x :=
      hasFDerivAt_iff_isLittleO.2 hfinal_o
    exact ⟨E, hE, hE_norm, hhas, hhas.fderiv⟩
  have hψ_c1 : ContDiffOn 𝕜 1 ψ (ball x₀ δ) := by
    rw [show (1 : ℕ∞ω) = 0 + 1 from rfl, contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
    refine ⟨fun x hx ↦ ?_, by simp, contDiffOn_zero.2 ?_⟩
    · obtain ⟨_, _, _, hhas, _⟩ := hψ_deriv_all x hx
      exact hhas.differentiableAt.differentiableWithinAt
    · let dform : X → (X →L[𝕜] Y) := fun x ↦
        -((((fderiv 𝕜 f (x, ψ x)).comp (.inr 𝕜 X Y)).inverse).comp
          ((fderiv 𝕜 f (x, ψ x)).comp (.inl 𝕜 X Y)))
      have hdform_cont : ContinuousOn dform (ball x₀ δ) := by
        intro x hx
        refine ContinuousAt.continuousWithinAt ?_
        have hp : (x, ψ x) ∈ Ω := hS ⟨hx, hψ_mem x hx⟩
        have hdf_cont : ContinuousAt (fderiv 𝕜 f) (x, ψ x) :=
          (hf.continuousOn_fderiv_of_isOpen hΩ le_rfl).continuousAt (hΩ.mem_nhds hp)
        have hgraph : ContinuousAt (fun x' ↦ (x', ψ x')) x :=
          continuousAt_id.prodMk (hψ_contAt x hx)
        have hdf_x : ContinuousAt (fun x' ↦ fderiv 𝕜 f (x', ψ x')) x :=
          hdf_cont.tendsto.comp hgraph
        let compInl := (ContinuousLinearMap.compL 𝕜 X (X × Y) Z).flip (.inl 𝕜 X Y)
        let compInr := (ContinuousLinearMap.compL 𝕜 Y (X × Y) Z).flip (.inr 𝕜 X Y)
        have hD₁_cont : ContinuousAt (fun x' ↦ (fderiv 𝕜 f (x', ψ x')).comp (.inl 𝕜 X Y)) x :=
          compInl.continuous.continuousAt.tendsto.comp hdf_x
        have hD₂_cont : ContinuousAt (fun x' ↦ (fderiv 𝕜 f (x', ψ x')).comp (.inr 𝕜 X Y)) x :=
          compInr.continuous.continuousAt.tendsto.comp hdf_x
        obtain ⟨E, hE, -, -, -⟩ := hψ_deriv_all x hx
        obtain ⟨-, -, -, -, hD₂_eq⟩ := hasFDerivAt_partials_of_contDiffOn hΩ hf hp
        have hE_eq : (E : Y →L[𝕜] Z) = (fderiv 𝕜 f (x, ψ x)).comp (.inr 𝕜 X Y) :=
          hE.trans hD₂_eq
        have hinv_at : ContinuousAt ContinuousLinearMap.inverse
            ((fderiv 𝕜 f (x, ψ x)).comp (.inr 𝕜 X Y)) := by
          rw [← hE_eq]
          exact (contDiffAt_map_inverse (𝕜 := 𝕜) (n := 0) E).continuousAt
        have hD₂_inv_cont : ContinuousAt
            (fun x' ↦ ((fderiv 𝕜 f (x', ψ x')).comp (.inr 𝕜 X Y)).inverse) x :=
          hinv_at.tendsto.comp hD₂_cont
        have hbilin :=
          (isBoundedBilinearMap_comp (𝕜 := 𝕜) (E := X) (F := Z) (G := Y)).continuous
        have hcomp_cont : ContinuousAt
            (fun x' ↦ (((fderiv 𝕜 f (x', ψ x')).comp (.inr 𝕜 X Y)).inverse).comp
              ((fderiv 𝕜 f (x', ψ x')).comp (.inl 𝕜 X Y))) x :=
          hbilin.continuousAt.tendsto.comp (hD₂_inv_cont.prodMk hD₁_cont)
        exact hcomp_cont.neg
      refine hdform_cont.congr fun x hx ↦ ?_
      obtain ⟨E, hE, -, -, hfderiv_eq⟩ := hψ_deriv_all x hx
      obtain ⟨-, -, -, hD₁_eq, hD₂_eq⟩ :=
        hasFDerivAt_partials_of_contDiffOn hΩ hf (hS ⟨hx, hψ_mem x hx⟩)
      have hinv_eq : ((fderiv 𝕜 f (x, ψ x)).comp (.inr 𝕜 X Y)).inverse = (E.symm : Z →L[𝕜] Y) := by
        rw [← hD₂_eq, ← hE, ContinuousLinearMap.inverse_equiv]
      simp only [dform, hfderiv_eq, hinv_eq, hD₁_eq]
  exact ⟨hstab, hψ_c1, hψ_deriv_all⟩

/-- **Quantitative Uniform Implicit Function Theorem on Banach spaces**:
for an index type $J$, normed spaces $X, Z$, and a Banach space $Y$ over $\mathbb{K} \in
\{\mathbb{R}, \mathbb{C}\}$, suppose each $F_t : X \times Y \to Z$ is of class $C^1$ on an open
set $\Omega \supseteq B(x_{0,t}, \delta) \times \overline{B}(y_{0,t}, \varepsilon)$ with
$F_t(x_{0,t}, y_{0,t}) = 0$, invertible partial derivative $L_t = \mathrm{D}_2 F_t(x_{0,t},
y_{0,t})$ satisfying $\|L_t^{-1}\| \le L$, and uniform majorants $g_1, g_2$ satisfying
$L g_1(\delta, \varepsilon) \le \alpha < 1$ and $L g_2(\delta) \le \varepsilon (1 - \alpha)$.
Then there exists $\varphi : J \to X \to Y$ such that on $B(x_{0,t}, \delta)$, $\varphi_t(x)$ is
the unique zero of $y \mapsto F_t(x, y)$ in $\overline{B}(y_{0,t}, \varepsilon)$, satisfies
$\varphi_t(x_{0,t}) = y_{0,t}$ and is of class $C^1$ on $B(x_{0,t}, \delta)$, and has invertible
partial derivative $\mathrm{D}_2 F_t(x, \varphi_t(x))$ onto $Z$ of inverse norm at most
$L / (1 - L g_1(\delta, \varepsilon))$ with
$\mathrm{D}\varphi_t(x) = -(\mathrm{D}_2 F_t(x, \varphi_t(x)))^{-1} \circ
\mathrm{D}_1 F_t(x, \varphi_t(x))$. -/
theorem exists_uniform_implicit_function
    {Ω : Set (X × Y)} (hΩ : IsOpen Ω)
    {F : J → X × Y → Z} {x₀ : J → X} {y₀ : J → Y}
    {δ ε L α : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (hL : 0 < L) (hα : α < 1)
    (hS : ∀ t : J, ball (x₀ t) δ ×ˢ closedBall (y₀ t) ε ⊆ Ω)
    (hF0 : ∀ t : J, F t (x₀ t, y₀ t) = 0)
    (hF_diff : ∀ t : J, ContDiffOn 𝕜 1 (F t) Ω)
    (L₀ : J → Y ≃L[𝕜] Z)
    (hL₀ : ∀ t : J, (L₀ t : Y →L[𝕜] Z) = fderiv 𝕜 (fun y ↦ F t (x₀ t, y)) (y₀ t))
    (hL₀_norm : ∀ t : J, ‖((L₀ t).symm : Z →L[𝕜] Y)‖ ≤ L)
    {g₁ : ℝ → ℝ → ℝ} {g₂ : ℝ → ℝ}
    (hg₁_mono : ∀ ⦃r₁ r₂ s₁ s₂ : ℝ⦄,
      0 ≤ r₁ → r₁ ≤ r₂ → r₂ ≤ δ → 0 ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ ε → g₁ r₁ s₁ ≤ g₁ r₂ s₂)
    (hg₁ : ∀ t : J, ∀ x ∈ ball (x₀ t) δ, ∀ y ∈ closedBall (y₀ t) ε,
      ‖fderiv 𝕜 (fun y' ↦ F t (x, y')) y - fderiv 𝕜 (fun y' ↦ F t (x₀ t, y')) (y₀ t)‖ ≤
        g₁ ‖x - x₀ t‖ ‖y - y₀ t‖)
    (hg₂_mono : ∀ ⦃r₁ r₂ : ℝ⦄, 0 ≤ r₁ → r₁ ≤ r₂ → r₂ ≤ δ → g₂ r₁ ≤ g₂ r₂)
    (hg₂ : ∀ t : J, ∀ x ∈ ball (x₀ t) δ, ‖F t (x, y₀ t)‖ ≤ g₂ ‖x - x₀ t‖)
    (hLg₁ : L * g₁ δ ε ≤ α) (hLg₂ : L * g₂ δ ≤ ε * (1 - α)) :
    ∃ φ : J → X → Y,
      (∀ t : J, ∀ x ∈ ball (x₀ t) δ, φ t x ∈ closedBall (y₀ t) ε) ∧
      (∀ t : J, φ t (x₀ t) = y₀ t) ∧
      (∀ t : J, ∀ x ∈ ball (x₀ t) δ, ∀ y ∈ closedBall (y₀ t) ε, F t (x, y) = 0 ↔ y = φ t x) ∧
      (∀ t : J, ∀ x ∈ ball (x₀ t) δ, ∀ x' ∈ ball (x₀ t) δ,
        (1 - α) * ‖φ t x' - φ t x‖ ≤ L * ‖F t (x', φ t x) - F t (x, φ t x)‖) ∧
      (∀ t : J, ContDiffOn 𝕜 1 (φ t) (ball (x₀ t) δ)) ∧
      (∀ t : J, ∀ x ∈ ball (x₀ t) δ, ∃ E : Y ≃L[𝕜] Z,
        (E : Y →L[𝕜] Z) = fderiv 𝕜 (fun y ↦ F t (x, y)) (φ t x) ∧
        ‖(E.symm : Z →L[𝕜] Y)‖ ≤ L / (1 - L * g₁ δ ε) ∧
        HasFDerivAt (φ t) (-(E.symm : Z →L[𝕜] Y).comp (fderiv 𝕜 (fun x' ↦ F t (x', φ t x)) x)) x ∧
        fderiv 𝕜 (φ t) x =
          -(E.symm : Z →L[𝕜] Y).comp (fderiv 𝕜 (fun x' ↦ F t (x', φ t x)) x)) := by
  let G : J → X → Y → Y := fun t x y ↦ y - (L₀ t).symm (F t (x, y))
  have hα_nonneg : ∀ t : J, 0 ≤ α := by
    intro t
    have hg00 : 0 ≤ g₁ 0 0 := by
      have h0 := hg₁ t (x₀ t) (mem_ball_self hδ) (y₀ t) (mem_closedBall_self hε.le)
      simpa using h0
    have hgδε : 0 ≤ g₁ δ ε :=
      hg00.trans (hg₁_mono le_rfl hδ.le le_rfl le_rfl hε.le le_rfl)
    exact (mul_nonneg hL.le hgδε).trans hLg₁
  have hG_lip : ∀ t : J, ∀ x ∈ ball (x₀ t) δ,
      ∀ y₁ ∈ closedBall (y₀ t) ε, ∀ y₂ ∈ closedBall (y₀ t) ε,
        ‖G t x y₁ - G t x y₂‖ ≤ α * ‖y₁ - y₂‖ :=
    fun t _ hx _ hy₁ _ hy₂ ↦
      norm_frozenNewton_sub_le hΩ (hF_diff t) hL (hS t) (L₀ t) (hL₀ t) (hL₀_norm t)
        hg₁_mono (hg₁ t) hLg₁ hx hy₁ hy₂
  have hG_maps : ∀ t : J, ∀ x ∈ ball (x₀ t) δ,
      MapsTo (G t x) (closedBall (y₀ t) ε) (closedBall (y₀ t) ε) := by
    intro t x hx y hy
    rw [mem_closedBall, dist_eq_norm]
    have hx_le : ‖x - x₀ t‖ ≤ δ := by rw [← dist_eq_norm]; exact (mem_ball.1 hx).le
    have hy_le : ‖y - y₀ t‖ ≤ ε := by rwa [mem_closedBall, dist_eq_norm] at hy
    have hstep1 : ‖G t x y - G t x (y₀ t)‖ ≤ α * ε :=
      (hG_lip t x hx y hy (y₀ t) (mem_closedBall_self hε.le)).trans
        (mul_le_mul_of_nonneg_left hy_le (hα_nonneg t))
    have hstep2 : ‖G t x (y₀ t) - y₀ t‖ ≤ ε * (1 - α) := by
      have heq : G t x (y₀ t) - y₀ t = -(L₀ t).symm (F t (x, y₀ t)) := by simp [G]
      rw [heq, norm_neg]
      calc
        ‖(L₀ t).symm (F t (x, y₀ t))‖
          ≤ ‖((L₀ t).symm : Z →L[𝕜] Y)‖ * ‖F t (x, y₀ t)‖ := ((L₀ t).symm : Z →L[𝕜] Y).le_opNorm _
        _ ≤ L * g₂ ‖x - x₀ t‖ := mul_le_mul (hL₀_norm t) (hg₂ t x hx) (norm_nonneg _) hL.le
        _ ≤ L * g₂ δ :=
          mul_le_mul_of_nonneg_left (hg₂_mono (norm_nonneg _) hx_le le_rfl) hL.le
        _ ≤ ε * (1 - α) := hLg₂
    calc
      ‖G t x y - y₀ t‖ = ‖(G t x y - G t x (y₀ t)) + (G t x (y₀ t) - y₀ t)‖ := by
        congr 1; abel
      _ ≤ ‖G t x y - G t x (y₀ t)‖ + ‖G t x (y₀ t) - y₀ t‖ := norm_add_le _ _
      _ ≤ α * ε + ε * (1 - α) := add_le_add hstep1 hstep2
      _ = ε := by ring
  have hex_fix : ∀ t : J, ∀ x ∈ ball (x₀ t) δ,
      ∃ y ∈ closedBall (y₀ t) ε, Function.IsFixedPt (G t x) y := by
    intro t x hx
    let K : ℝ≥0 := ⟨α, hα_nonneg t⟩
    have hK_lt : K < 1 := by exact_mod_cast hα
    have hlip_on : LipschitzOnWith K (G t x) (closedBall (y₀ t) ε) := by
      refine LipschitzOnWith.of_dist_le_mul fun y₁ hy₁ y₂ hy₂ ↦ ?_
      rw [dist_eq_norm, dist_eq_norm]
      exact hG_lip t x hx y₁ hy₁ y₂ hy₂
    have hcontr : ContractingWith K ((hG_maps t x hx).restrict (G t x) _ _) :=
      ⟨hK_lt, hlip_on.mapsToRestrict (hG_maps t x hx)⟩
    obtain ⟨y, hy, hfix, -, -⟩ := hcontr.exists_fixedPoint'
      isClosed_closedBall.isComplete (hG_maps t x hx) (mem_closedBall_self hε.le)
      (edist_ne_top _ _)
    exact ⟨y, hy, hfix⟩
  classical
  let φ : J → X → Y := fun t x ↦ if hx : x ∈ ball (x₀ t) δ then (hex_fix t x hx).choose else y₀ t
  have hφ_mem : ∀ t : J, ∀ x ∈ ball (x₀ t) δ, φ t x ∈ closedBall (y₀ t) ε := fun t x hx ↦ by
    dsimp only [φ]; split_ifs; exact (hex_fix t x hx).choose_spec.1
  have hφ_fix : ∀ t : J, ∀ x ∈ ball (x₀ t) δ, G t x (φ t x) = φ t x := fun t x hx ↦ by
    dsimp only [φ]; split_ifs; exact (hex_fix t x hx).choose_spec.2
  have hfix_iff : ∀ t : J, ∀ x y, G t x y = y ↔ F t (x, y) = 0 := fun t x y ↦ by
    simp [G, sub_eq_self, map_eq_zero_iff (L₀ t).symm (EquivLike.injective (L₀ t).symm)]
  have hφ_zero : ∀ t : J, ∀ x ∈ ball (x₀ t) δ, F t (x, φ t x) = 0 :=
    fun t x hx ↦ (hfix_iff t x (φ t x)).1 (hφ_fix t x hx)
  have hφ_iff : ∀ t : J, ∀ x ∈ ball (x₀ t) δ, ∀ y ∈ closedBall (y₀ t) ε,
      F t (x, y) = 0 ↔ y = φ t x := by
    intro t x hx y hy
    refine ⟨fun hFy ↦ ?_, fun hy_eq ↦ hy_eq ▸ hφ_zero t x hx⟩
    have hGy : G t x y = y := (hfix_iff t x y).2 hFy
    have hdist : ‖y - φ t x‖ ≤ α * ‖y - φ t x‖ := by
      simpa [hGy, hφ_fix t x hx] using hG_lip t x hx y hy (φ t x) (hφ_mem t x hx)
    by_contra hne
    have hpos : 0 < ‖y - φ t x‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    linarith [mul_lt_of_lt_one_left hpos hα]
  have hφ_base : ∀ t : J, φ t (x₀ t) = y₀ t := fun t ↦
    ((hφ_iff t (x₀ t) (mem_ball_self hδ) (y₀ t) (mem_closedBall_self hε.le)).1 (hF0 t)).symm
  have hslice := fun t : J ↦
    hasFDerivAt_and_contDiffOn_of_uniform_implicit_slice hΩ (hF_diff t) hL hα (hS t)
      (L₀ t) (hL₀ t) (hL₀_norm t) hg₁_mono (hg₁ t) hLg₁ (hφ_mem t) (hφ_zero t)
  exact ⟨φ, hφ_mem, hφ_base, hφ_iff,
    fun t ↦ (hslice t).1, fun t ↦ (hslice t).2.1, fun t ↦ (hslice t).2.2⟩

/-- Existential-isomorphism variant of `exists_uniform_implicit_function`, accepting a pointwise
existence hypothesis for the basepoint linear isomorphism $\mathrm{D}_2 F(t, x_{0,t}, y_{0,t})$. -/
theorem exists_uniform_implicit_function_of_exists_equiv
    {Ω : Set (X × Y)} (hΩ : IsOpen Ω) {F : J → X × Y → Z} {x₀ : J → X} {y₀ : J → Y}
    {δ ε L α : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (hL : 0 < L) (hα : α < 1)
    (hS : ∀ t : J, ball (x₀ t) δ ×ˢ closedBall (y₀ t) ε ⊆ Ω)
    (hF0 : ∀ t : J, F t (x₀ t, y₀ t) = 0) (hF_diff : ∀ t : J, ContDiffOn 𝕜 1 (F t) Ω)
    (hL₀_ex : ∀ t : J, ∃ e : Y ≃L[𝕜] Z,
      (e : Y →L[𝕜] Z) = fderiv 𝕜 (fun y ↦ F t (x₀ t, y)) (y₀ t) ∧ ‖(e.symm : Z →L[𝕜] Y)‖ ≤ L)
    {g₁ : ℝ → ℝ → ℝ} {g₂ : ℝ → ℝ}
    (hg₁_mono : ∀ ⦃r₁ r₂ s₁ s₂ : ℝ⦄,
      0 ≤ r₁ → r₁ ≤ r₂ → r₂ ≤ δ → 0 ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ ε → g₁ r₁ s₁ ≤ g₁ r₂ s₂)
    (hg₁ : ∀ t : J, ∀ x ∈ ball (x₀ t) δ, ∀ y ∈ closedBall (y₀ t) ε,
      ‖fderiv 𝕜 (fun y' ↦ F t (x, y')) y - fderiv 𝕜 (fun y' ↦ F t (x₀ t, y')) (y₀ t)‖ ≤
        g₁ ‖x - x₀ t‖ ‖y - y₀ t‖)
    (hg₂_mono : ∀ ⦃r₁ r₂ : ℝ⦄, 0 ≤ r₁ → r₁ ≤ r₂ → r₂ ≤ δ → g₂ r₁ ≤ g₂ r₂)
    (hg₂ : ∀ t : J, ∀ x ∈ ball (x₀ t) δ, ‖F t (x, y₀ t)‖ ≤ g₂ ‖x - x₀ t‖)
    (hLg₁ : L * g₁ δ ε ≤ α) (hLg₂ : L * g₂ δ ≤ ε * (1 - α)) :
    ∃ φ : J → X → Y,
      (∀ t : J, ∀ x ∈ ball (x₀ t) δ, φ t x ∈ closedBall (y₀ t) ε) ∧
      (∀ t : J, φ t (x₀ t) = y₀ t) ∧
      (∀ t : J, ∀ x ∈ ball (x₀ t) δ, ∀ y ∈ closedBall (y₀ t) ε, F t (x, y) = 0 ↔ y = φ t x) ∧
      (∀ t : J, ∀ x ∈ ball (x₀ t) δ, ∀ x' ∈ ball (x₀ t) δ,
        (1 - α) * ‖φ t x' - φ t x‖ ≤ L * ‖F t (x', φ t x) - F t (x, φ t x)‖) ∧
      (∀ t : J, ContDiffOn 𝕜 1 (φ t) (ball (x₀ t) δ)) ∧
      (∀ t : J, ∀ x ∈ ball (x₀ t) δ, ∃ E : Y ≃L[𝕜] Z,
        (E : Y →L[𝕜] Z) = fderiv 𝕜 (fun y ↦ F t (x, y)) (φ t x) ∧
        ‖(E.symm : Z →L[𝕜] Y)‖ ≤ L / (1 - L * g₁ δ ε) ∧
        HasFDerivAt (φ t) (-(E.symm : Z →L[𝕜] Y).comp (fderiv 𝕜 (fun x' ↦ F t (x', φ t x)) x)) x ∧
        fderiv 𝕜 (φ t) x =
          -(E.symm : Z →L[𝕜] Y).comp (fderiv 𝕜 (fun x' ↦ F t (x', φ t x)) x)) :=
  exists_uniform_implicit_function hΩ hδ hε hL hα hS hF0 hF_diff
    (fun t ↦ (hL₀_ex t).choose) (fun t ↦ (hL₀_ex t).choose_spec.1)
    (fun t ↦ (hL₀_ex t).choose_spec.2) hg₁_mono hg₁ hg₂_mono hg₂ hLg₁ hLg₂

omit [CompleteSpace Y] in
/-- **Strict open-ball containment** under the strict margin $L g_2(\delta) < \varepsilon (1 -
\alpha)$: any zero $y \in \overline{B}(y_0, \varepsilon)$ of $y \mapsto f(x, y)$ at $x \in B(x_0,
\delta)$ lies strictly inside the open ball $B(y_0, \varepsilon)$. -/
theorem mem_ball_of_uniform_implicit_lt
    {Ω : Set (X × Y)} (hΩ : IsOpen Ω) {f : X × Y → Z} (hf : ContDiffOn 𝕜 1 f Ω)
    {x₀ : X} {y₀ : Y} {δ ε L α : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (hL : 0 < L)
    (hS : ball x₀ δ ×ˢ closedBall y₀ ε ⊆ Ω)
    (L₀ : Y ≃L[𝕜] Z) (hL₀ : (L₀ : Y →L[𝕜] Z) = fderiv 𝕜 (fun y ↦ f (x₀, y)) y₀)
    (hL₀_norm : ‖(L₀.symm : Z →L[𝕜] Y)‖ ≤ L) {g₁ : ℝ → ℝ → ℝ} {g₂ : ℝ → ℝ}
    (hg₁_mono : ∀ ⦃r₁ r₂ s₁ s₂ : ℝ⦄,
      0 ≤ r₁ → r₁ ≤ r₂ → r₂ ≤ δ → 0 ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ ε → g₁ r₁ s₁ ≤ g₁ r₂ s₂)
    (hg₁ : ∀ x ∈ ball x₀ δ, ∀ y ∈ closedBall y₀ ε,
      ‖fderiv 𝕜 (fun y' ↦ f (x, y')) y - fderiv 𝕜 (fun y' ↦ f (x₀, y')) y₀‖ ≤
        g₁ ‖x - x₀‖ ‖y - y₀‖)
    (hg₂_mono : ∀ ⦃r₁ r₂ : ℝ⦄, 0 ≤ r₁ → r₁ ≤ r₂ → r₂ ≤ δ → g₂ r₁ ≤ g₂ r₂)
    (hg₂ : ∀ x ∈ ball x₀ δ, ‖f (x, y₀)‖ ≤ g₂ ‖x - x₀‖)
    (hLg₁ : L * g₁ δ ε ≤ α) (hLg₂_lt : L * g₂ δ < ε * (1 - α))
    {x : X} (hx : x ∈ ball x₀ δ) {y : Y} (hy : y ∈ closedBall y₀ ε) (hfy : f (x, y) = 0) :
    y ∈ ball y₀ ε := by
  have hα_nonneg : 0 ≤ α := by
    have hg00 : 0 ≤ g₁ 0 0 := by
      simpa using hg₁ x₀ (mem_ball_self hδ) y₀ (mem_closedBall_self hε.le)
    exact (mul_nonneg hL.le (hg00.trans (hg₁_mono le_rfl hδ.le le_rfl le_rfl hε.le le_rfl))).trans
      hLg₁
  have hx_le : ‖x - x₀‖ ≤ δ := by rw [← dist_eq_norm]; exact (mem_ball.1 hx).le
  have hy_le : ‖y - y₀‖ ≤ ε := by rwa [mem_closedBall, dist_eq_norm] at hy
  have hlip : ‖(y - L₀.symm (f (x, y))) - (y₀ - L₀.symm (f (x, y₀)))‖ ≤ α * ε :=
    (norm_frozenNewton_sub_le hΩ hf hL hS L₀ hL₀ hL₀_norm hg₁_mono hg₁ hLg₁ hx
      hy (mem_closedBall_self hε.le)).trans (mul_le_mul_of_nonneg_left hy_le hα_nonneg)
  have hres : ‖L₀.symm (f (x, y₀))‖ < ε * (1 - α) :=
    calc
      ‖L₀.symm (f (x, y₀))‖ ≤ ‖(L₀.symm : Z →L[𝕜] Y)‖ * ‖f (x, y₀)‖ :=
        (L₀.symm : Z →L[𝕜] Y).le_opNorm _
      _ ≤ L * g₂ ‖x - x₀‖ := mul_le_mul hL₀_norm (hg₂ x hx) (norm_nonneg _) hL.le
      _ ≤ L * g₂ δ := mul_le_mul_of_nonneg_left (hg₂_mono (norm_nonneg _) hx_le le_rfl) hL.le
      _ < ε * (1 - α) := hLg₂_lt
  rw [mem_ball, dist_eq_norm]
  have hdecomp : y - y₀ =
      ((y - L₀.symm (f (x, y))) - (y₀ - L₀.symm (f (x, y₀)))) - L₀.symm (f (x, y₀)) := by
    simp [hfy]; abel
  calc
    ‖y - y₀‖ ≤ ‖(y - L₀.symm (f (x, y))) - (y₀ - L₀.symm (f (x, y₀)))‖ + ‖L₀.symm (f (x, y₀))‖ := by
      conv_lhs => rw [hdecomp]
      exact norm_sub_le _ _
    _ < α * ε + ε * (1 - α) := add_lt_add_of_le_of_lt hlip hres
    _ = ε := by ring

/-- Strict open-ball corollary of `exists_uniform_implicit_function`: under the strict margin
$L g_2(\delta) < \varepsilon (1 - \alpha)$, the implicit solution $\varphi_t$ maps
$B(x_{0,t}, \delta)$ strictly into the open ball $B(y_{0,t}, \varepsilon)$. -/
theorem exists_uniform_implicit_function_ball
    {Ω : Set (X × Y)} (hΩ : IsOpen Ω) {F : J → X × Y → Z} {x₀ : J → X} {y₀ : J → Y}
    {δ ε L α : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (hL : 0 < L) (hα : α < 1)
    (hS : ∀ t : J, ball (x₀ t) δ ×ˢ closedBall (y₀ t) ε ⊆ Ω)
    (hF0 : ∀ t : J, F t (x₀ t, y₀ t) = 0) (hF_diff : ∀ t : J, ContDiffOn 𝕜 1 (F t) Ω)
    (L₀ : J → Y ≃L[𝕜] Z)
    (hL₀ : ∀ t : J, (L₀ t : Y →L[𝕜] Z) = fderiv 𝕜 (fun y ↦ F t (x₀ t, y)) (y₀ t))
    (hL₀_norm : ∀ t : J, ‖((L₀ t).symm : Z →L[𝕜] Y)‖ ≤ L) {g₁ : ℝ → ℝ → ℝ} {g₂ : ℝ → ℝ}
    (hg₁_mono : ∀ ⦃r₁ r₂ s₁ s₂ : ℝ⦄,
      0 ≤ r₁ → r₁ ≤ r₂ → r₂ ≤ δ → 0 ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ ε → g₁ r₁ s₁ ≤ g₁ r₂ s₂)
    (hg₁ : ∀ t : J, ∀ x ∈ ball (x₀ t) δ, ∀ y ∈ closedBall (y₀ t) ε,
      ‖fderiv 𝕜 (fun y' ↦ F t (x, y')) y - fderiv 𝕜 (fun y' ↦ F t (x₀ t, y')) (y₀ t)‖ ≤
        g₁ ‖x - x₀ t‖ ‖y - y₀ t‖)
    (hg₂_mono : ∀ ⦃r₁ r₂ : ℝ⦄, 0 ≤ r₁ → r₁ ≤ r₂ → r₂ ≤ δ → g₂ r₁ ≤ g₂ r₂)
    (hg₂ : ∀ t : J, ∀ x ∈ ball (x₀ t) δ, ‖F t (x, y₀ t)‖ ≤ g₂ ‖x - x₀ t‖)
    (hLg₁ : L * g₁ δ ε ≤ α) (hLg₂_lt : L * g₂ δ < ε * (1 - α)) :
    ∃ φ : J → X → Y,
      (∀ t : J, ∀ x ∈ ball (x₀ t) δ, φ t x ∈ ball (y₀ t) ε) ∧
      (∀ t : J, φ t (x₀ t) = y₀ t) ∧
      (∀ t : J, ∀ x ∈ ball (x₀ t) δ, ∀ y ∈ closedBall (y₀ t) ε, F t (x, y) = 0 ↔ y = φ t x) ∧
      (∀ t : J, ContDiffOn 𝕜 1 (φ t) (ball (x₀ t) δ)) ∧
      (∀ t : J, ∀ x ∈ ball (x₀ t) δ, ∃ E : Y ≃L[𝕜] Z,
        (E : Y →L[𝕜] Z) = fderiv 𝕜 (fun y ↦ F t (x, y)) (φ t x) ∧
        ‖(E.symm : Z →L[𝕜] Y)‖ ≤ L / (1 - L * g₁ δ ε) ∧
        HasFDerivAt (φ t) (-(E.symm : Z →L[𝕜] Y).comp (fderiv 𝕜 (fun x' ↦ F t (x', φ t x)) x)) x ∧
        fderiv 𝕜 (φ t) x =
          -(E.symm : Z →L[𝕜] Y).comp (fderiv 𝕜 (fun x' ↦ F t (x', φ t x)) x)) := by
  obtain ⟨φ, hφ_mem, hφ_base, hφ_iff, -, hφ_c1, hφ_deriv⟩ :=
    exists_uniform_implicit_function hΩ hδ hε hL hα hS hF0 hF_diff L₀ hL₀ hL₀_norm
      hg₁_mono hg₁ hg₂_mono hg₂ hLg₁ hLg₂_lt.le
  refine ⟨φ, fun t x hx ↦ ?_, hφ_base, hφ_iff, hφ_c1, hφ_deriv⟩
  exact mem_ball_of_uniform_implicit_lt hΩ (hF_diff t) hδ hε hL (hS t) (L₀ t) (hL₀ t)
    (hL₀_norm t) hg₁_mono (hg₁ t) hg₂_mono (hg₂ t) hLg₁ hLg₂_lt hx (hφ_mem t x hx)
    ((hφ_iff t x hx (φ t x) (hφ_mem t x hx)).2 rfl)

omit [CompleteSpace Y] in
/-- Uniqueness on $B(x_0, \delta)$: any two functions mapping $B(x_0, \delta)$ into
$\overline{B}(y_0, \varepsilon)$ and solving $f(x, \psi_i(x)) = 0$ coincide on $B(x_0, \delta)$. -/
theorem eqOn_of_uniform_implicit
    {Ω : Set (X × Y)} (hΩ : IsOpen Ω) {f : X × Y → Z} (hf : ContDiffOn 𝕜 1 f Ω)
    {x₀ : X} {y₀ : Y} {δ ε L α : ℝ} (hL : 0 < L) (hα : α < 1)
    (hS : ball x₀ δ ×ˢ closedBall y₀ ε ⊆ Ω)
    (L₀ : Y ≃L[𝕜] Z) (hL₀ : (L₀ : Y →L[𝕜] Z) = fderiv 𝕜 (fun y ↦ f (x₀, y)) y₀)
    (hL₀_norm : ‖(L₀.symm : Z →L[𝕜] Y)‖ ≤ L) {g₁ : ℝ → ℝ → ℝ}
    (hg₁_mono : ∀ ⦃r₁ r₂ s₁ s₂ : ℝ⦄,
      0 ≤ r₁ → r₁ ≤ r₂ → r₂ ≤ δ → 0 ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ ε → g₁ r₁ s₁ ≤ g₁ r₂ s₂)
    (hg₁ : ∀ x ∈ ball x₀ δ, ∀ y ∈ closedBall y₀ ε,
      ‖fderiv 𝕜 (fun y' ↦ f (x, y')) y - fderiv 𝕜 (fun y' ↦ f (x₀, y')) y₀‖ ≤
        g₁ ‖x - x₀‖ ‖y - y₀‖)
    (hLg₁ : L * g₁ δ ε ≤ α) {ψ₁ ψ₂ : X → Y}
    (hψ₁_mem : ∀ x ∈ ball x₀ δ, ψ₁ x ∈ closedBall y₀ ε)
    (hψ₁_zero : ∀ x ∈ ball x₀ δ, f (x, ψ₁ x) = 0)
    (hψ₂_mem : ∀ x ∈ ball x₀ δ, ψ₂ x ∈ closedBall y₀ ε)
    (hψ₂_zero : ∀ x ∈ ball x₀ δ, f (x, ψ₂ x) = 0) : EqOn ψ₁ ψ₂ (ball x₀ δ) := by
  intro x hx
  have hlip := norm_frozenNewton_sub_le hΩ hf hL hS L₀ hL₀ hL₀_norm hg₁_mono hg₁ hLg₁ hx
    (hψ₁_mem x hx) (hψ₂_mem x hx)
  simp only [hψ₁_zero x hx, hψ₂_zero x hx, map_zero, sub_zero] at hlip
  by_contra hne
  have hpos : 0 < ‖ψ₁ x - ψ₂ x‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  linarith [mul_lt_of_lt_one_left hpos hα]

/-- **Quantitative two-point Lipschitz bound** for an implicit solution $\psi$ on
$B(x_0, \delta)$: if $\|\mathrm{D}_1 f(x', \psi(x'))\| \le M_x$ for all $x' \in B(x_0, \delta)$,
then $\|\psi(x_1) - \psi(x_2)\| \le \frac{L M_x}{1 - L g_1(\delta, \varepsilon)} \|x_1 - x_2\|$
for all $x_1, x_2 \in B(x_0, \delta)$. -/
theorem norm_uniform_implicit_sub_le
    {Ω : Set (X × Y)} (hΩ : IsOpen Ω) {f : X × Y → Z} (hf : ContDiffOn 𝕜 1 f Ω)
    {x₀ : X} {y₀ : Y} {δ ε L α M_x : ℝ} (hL : 0 < L) (hα : α < 1)
    (hS : ball x₀ δ ×ˢ closedBall y₀ ε ⊆ Ω)
    (L₀ : Y ≃L[𝕜] Z) (hL₀ : (L₀ : Y →L[𝕜] Z) = fderiv 𝕜 (fun y ↦ f (x₀, y)) y₀)
    (hL₀_norm : ‖(L₀.symm : Z →L[𝕜] Y)‖ ≤ L) {g₁ : ℝ → ℝ → ℝ}
    (hg₁_mono : ∀ ⦃r₁ r₂ s₁ s₂ : ℝ⦄,
      0 ≤ r₁ → r₁ ≤ r₂ → r₂ ≤ δ → 0 ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ ε → g₁ r₁ s₁ ≤ g₁ r₂ s₂)
    (hg₁ : ∀ x ∈ ball x₀ δ, ∀ y ∈ closedBall y₀ ε,
      ‖fderiv 𝕜 (fun y' ↦ f (x, y')) y - fderiv 𝕜 (fun y' ↦ f (x₀, y')) y₀‖ ≤
        g₁ ‖x - x₀‖ ‖y - y₀‖)
    (hLg₁ : L * g₁ δ ε ≤ α) {ψ : X → Y}
    (hψ_mem : ∀ x ∈ ball x₀ δ, ψ x ∈ closedBall y₀ ε)
    (hψ_zero : ∀ x ∈ ball x₀ δ, f (x, ψ x) = 0)
    (hD₁_le : ∀ x' ∈ ball x₀ δ, ‖fderiv 𝕜 (fun u ↦ f (u, ψ x')) x'‖ ≤ M_x)
    {x₁ x₂ : X} (hx₁ : x₁ ∈ ball x₀ δ) (hx₂ : x₂ ∈ ball x₀ δ) :
    ‖ψ x₁ - ψ x₂‖ ≤ (L * M_x / (1 - L * g₁ δ ε)) * ‖x₁ - x₂‖ := by
  let _ : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
  let _ : NormedSpace ℝ Y := NormedSpace.restrictScalars ℝ 𝕜 Y
  obtain ⟨-, -, hψ_deriv⟩ :=
    hasFDerivAt_and_contDiffOn_of_uniform_implicit_slice hΩ hf hL hα hS L₀ hL₀ hL₀_norm
      hg₁_mono hg₁ hLg₁ hψ_mem hψ_zero
  have hden_pos : 0 < 1 - L * g₁ δ ε := sub_pos.2 (hLg₁.trans_lt hα)
  have hfderiv_within : ∀ x' ∈ ball x₀ δ,
      HasFDerivWithinAt ψ ((fderiv 𝕜 ψ x').restrictScalars ℝ) (ball x₀ δ) x' := by
    intro x' hx'
    obtain ⟨_, _, _, hhas, hfderiv_eq⟩ := hψ_deriv x' hx'
    rw [hfderiv_eq]; exact (hhas.restrictScalars ℝ).hasFDerivWithinAt
  have hfderiv_le : ∀ x' ∈ ball x₀ δ,
      ‖(fderiv 𝕜 ψ x').restrictScalars ℝ‖ ≤ L * M_x / (1 - L * g₁ δ ε) := by
    intro x' hx'
    rw [ContinuousLinearMap.norm_restrictScalars]
    obtain ⟨E, -, hE_norm, -, hfderiv_eq⟩ := hψ_deriv x' hx'
    rw [hfderiv_eq, norm_neg]
    calc
      ‖(E.symm : Z →L[𝕜] Y).comp (fderiv 𝕜 (fun u ↦ f (u, ψ x')) x')‖
        ≤ ‖(E.symm : Z →L[𝕜] Y)‖ * ‖fderiv 𝕜 (fun u ↦ f (u, ψ x')) x'‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (L / (1 - L * g₁ δ ε)) * M_x :=
          mul_le_mul hE_norm (hD₁_le x' hx') (norm_nonneg _) (div_nonneg hL.le hden_pos.le)
      _ = L * M_x / (1 - L * g₁ δ ε) := by ring
  exact (convex_ball x₀ δ).norm_image_sub_le_of_norm_hasFDerivWithin_le
    hfderiv_within hfderiv_le hx₂ hx₁

/-- **Quantitative basepoint Lipschitz error bound**: under the hypotheses of
`norm_uniform_implicit_sub_le` together with $f(x_0, y_0) = 0$, every $x \in B(x_0, \delta)$
satisfies $\|\psi(x) - y_0\| \le \frac{L M_x}{1 - L g_1(\delta, \varepsilon)} \|x - x_0\|$. -/
theorem norm_uniform_implicit_sub_base_le
    {Ω : Set (X × Y)} (hΩ : IsOpen Ω) {f : X × Y → Z} (hf : ContDiffOn 𝕜 1 f Ω)
    {x₀ : X} {y₀ : Y} {δ ε L α M_x : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) (hL : 0 < L) (hα : α < 1)
    (hS : ball x₀ δ ×ˢ closedBall y₀ ε ⊆ Ω) (hf0 : f (x₀, y₀) = 0)
    (L₀ : Y ≃L[𝕜] Z) (hL₀ : (L₀ : Y →L[𝕜] Z) = fderiv 𝕜 (fun y ↦ f (x₀, y)) y₀)
    (hL₀_norm : ‖(L₀.symm : Z →L[𝕜] Y)‖ ≤ L) {g₁ : ℝ → ℝ → ℝ}
    (hg₁_mono : ∀ ⦃r₁ r₂ s₁ s₂ : ℝ⦄,
      0 ≤ r₁ → r₁ ≤ r₂ → r₂ ≤ δ → 0 ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ ε → g₁ r₁ s₁ ≤ g₁ r₂ s₂)
    (hg₁ : ∀ x ∈ ball x₀ δ, ∀ y ∈ closedBall y₀ ε,
      ‖fderiv 𝕜 (fun y' ↦ f (x, y')) y - fderiv 𝕜 (fun y' ↦ f (x₀, y')) y₀‖ ≤
        g₁ ‖x - x₀‖ ‖y - y₀‖)
    (hLg₁ : L * g₁ δ ε ≤ α) {ψ : X → Y}
    (hψ_mem : ∀ x ∈ ball x₀ δ, ψ x ∈ closedBall y₀ ε)
    (hψ_zero : ∀ x ∈ ball x₀ δ, f (x, ψ x) = 0)
    (hD₁_le : ∀ x' ∈ ball x₀ δ, ‖fderiv 𝕜 (fun u ↦ f (u, ψ x')) x'‖ ≤ M_x)
    {x : X} (hx : x ∈ ball x₀ δ) :
    ‖ψ x - y₀‖ ≤ (L * M_x / (1 - L * g₁ δ ε)) * ‖x - x₀‖ := by
  have hbase : ψ x₀ = y₀ := by
    classical
    have heq := eqOn_of_uniform_implicit hΩ hf hL hα hS L₀ hL₀ hL₀_norm hg₁_mono hg₁ hLg₁
      hψ_mem hψ_zero
      (ψ₂ := Function.update ψ x₀ y₀)
      (fun w hw ↦ by
        rcases eq_or_ne w x₀ with rfl | hwx
        · rw [Function.update_self]; exact mem_closedBall_self hε.le
        · rw [Function.update_of_ne hwx]; exact hψ_mem w hw)
      (fun w hw ↦ by
        rcases eq_or_ne w x₀ with rfl | hwx
        · rw [Function.update_self]; exact hf0
        · rw [Function.update_of_ne hwx]; exact hψ_zero w hw)
      (mem_ball_self hδ)
    simpa using heq
  rw [← hbase]
  exact norm_uniform_implicit_sub_le hΩ hf hL hα hS L₀ hL₀ hL₀_norm hg₁_mono hg₁ hLg₁
    hψ_mem hψ_zero hD₁_le hx (mem_ball_self hδ)

end UniformImplicit

/-! ### 3. Non-Vacuity Banach Witness and Sharpness Counterexamples -/

section Witnesses

/-- Active non-vacuity witness on an arbitrary nontrivial normed space $X$ and nontrivial Banach
space $Y$ over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$: constructs via Hahn--Banach a $C^1$
map $F : X \times Y \to Y$ satisfying the strict-margin quantitative uniform implicit function
theorem on $B(0, 1) \times \overline{B}(0, 1)$ whose unique $C^1$ implicit solution $\varphi$
maps $B(0, 1)$ into $B(0, 1)$, fixes $0$, and is non-zero inside $B(0, 1)$. -/
theorem exists_uniform_implicit_nontrivial_witness
    {𝕜 : Type*} [RCLike 𝕜]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [Nontrivial X]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y] [Nontrivial Y] :
    ∃ (F : X × Y → Y) (φ : X → Y) (x₁ : X),
      ContDiffOn 𝕜 1 F univ ∧ F (0, 0) = 0 ∧
      φ 0 = 0 ∧ ContDiffOn 𝕜 1 φ (ball (0 : X) 1) ∧
      (∀ x ∈ ball (0 : X) 1, φ x ∈ ball (0 : Y) 1 ∧ F (x, φ x) = 0) ∧
      x₁ ∈ ball (0 : X) 1 ∧ φ x₁ ≠ 0 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : X)
  obtain ⟨w, hw⟩ := exists_ne (0 : Y)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.2 hw
  obtain ⟨ℓ, hℓ_norm, hℓ_apply⟩ := exists_dual_vector 𝕜 v hv_pos.ne'
  let u : Y := ((‖w‖⁻¹ : ℝ) : 𝕜) • w
  have hu_norm : ‖u‖ = 1 := by
    simp [u, norm_smul, inv_mul_cancel₀ hw_pos.ne']
  let T : X →L[𝕜] Y := ((1 / 4 : ℝ) : 𝕜) • ℓ.smulRight u
  have hT_bound : ∀ x : X, ‖T x‖ ≤ (1 / 4 : ℝ) * ‖x‖ := by
    intro x
    calc
      ‖T x‖ = (1 / 4 : ℝ) * (‖ℓ x‖ * ‖u‖) := by
        simp [T, norm_smul]
      _ = (1 / 4 : ℝ) * ‖ℓ x‖ := by rw [hu_norm, mul_one]
      _ ≤ (1 / 4 : ℝ) * (‖ℓ‖ * ‖x‖) :=
        mul_le_mul_of_nonneg_left (ℓ.le_opNorm x) (by norm_num)
      _ = (1 / 4 : ℝ) * ‖x‖ := by rw [hℓ_norm, one_mul]
  let F : Unit → X × Y → Y := fun _ p ↦ p.2 - T p.1
  have hF_diff : ∀ t : Unit, ContDiffOn 𝕜 1 (F t) univ := fun _ ↦
    contDiffOn_snd.sub (T.contDiff.comp contDiff_fst).contDiffOn
  have hD₂F : ∀ (x : X) (y : Y), fderiv 𝕜 (fun y' ↦ F () (x, y')) y = .id 𝕜 Y := fun x y ↦
    ((hasFDerivAt_id y).sub_const (T x)).fderiv
  obtain ⟨φ, hφ_ball, hφ0, hφ_iff, hφ_c1, -⟩ :=
    exists_uniform_implicit_function_ball (J := Unit) (Ω := univ) isOpen_univ
      (x₀ := fun _ ↦ 0) (y₀ := fun _ ↦ 0) (δ := 1) (ε := 1) (L := 1) (α := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun _ ↦ subset_univ _) (fun _ ↦ by simp [F]) hF_diff
      (fun _ ↦ ContinuousLinearEquiv.refl 𝕜 Y) (fun _ ↦ (hD₂F 0 0).symm)
      (fun _ ↦ ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ by simp)
      (g₁ := fun _ _ ↦ 0) (g₂ := fun r ↦ (1 / 4 : ℝ) * r)
      (fun _ _ _ _ _ _ _ _ _ _ ↦ le_rfl) (fun _ x _ y _ ↦ by simp [hD₂F])
      (fun _ _ _ hr _ ↦ mul_le_mul_of_nonneg_left hr (by norm_num))
      (fun _ x _ ↦ by simpa [F] using hT_bound x) (by norm_num) (by norm_num)
  let x₁ : X := (((2 * ‖v‖)⁻¹ : ℝ) : 𝕜) • v
  have hx₁_norm : ‖x₁‖ = 1 / 2 := by simp [x₁, norm_smul]; field_simp [hv_pos.ne']
  have hx₁_mem : x₁ ∈ ball (0 : X) 1 := by rw [mem_ball_zero_iff, hx₁_norm]; norm_num
  have hTx₁_mem : T x₁ ∈ closedBall (0 : Y) 1 := by
    rw [mem_closedBall_zero_iff]; exact (hT_bound x₁).trans (by rw [hx₁_norm]; norm_num)
  have hφ_x₁ : φ () x₁ = T x₁ := ((hφ_iff () x₁ hx₁_mem (T x₁) hTx₁_mem).1 (by simp [F])).symm
  have hTx₁_ne : T x₁ ≠ 0 := by
    intro h0
    have hnorm0 : ‖T x₁‖ = 0 := by rw [h0, norm_zero]
    have hℓx₁ : ℓ x₁ = ((1 / 2 : ℝ) : 𝕜) := by
      simp only [x₁, map_smul, hℓ_apply, smul_eq_mul]; push_cast
      have hv_ne : (‖v‖ : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.2 hv_pos.ne'
      field_simp [hv_ne]
    have hTx₁_norm : ‖T x₁‖ = 1 / 8 := by
      simp only [T, smul_apply, ContinuousLinearMap.smulRight_apply, hℓx₁,
        norm_smul, hu_norm, mul_one]
      norm_num
    linarith
  exact ⟨F (), φ (), x₁, hF_diff (), by simp [F], hφ0 (), hφ_c1 (),
    fun x hx ↦ ⟨hφ_ball () x hx, (hφ_iff () x hx (φ () x)
      (ball_subset_closedBall (hφ_ball () x hx))).2 rfl⟩,
    hx₁_mem, hφ_x₁ ▸ hTx₁_ne⟩

/-- **Sharpness of the strict margin $L g_2(\delta) < \varepsilon (1 - \alpha)$**:
for $F(x, y) = \bigl(1 - \frac{1}{2}\sin^2(\frac{\pi}{2} x)\bigr) y -
\frac{1}{2}\sin^2(\frac{\pi}{2} x)$ on $\mathbb{R} \times \mathbb{R}$ around $(0, 0)$ with
$\delta = 2$, $\varepsilon = 1$, $L = 1$, $\alpha = 1/2$, and constant non-decreasing majorants
$g_1(r, s) = 1/2$ and $g_2(r) = 1/2$, all hypotheses of `exists_uniform_implicit_function` hold
with equality $L g_2(\delta) = \varepsilon (1 - \alpha) = 1/2$, and the unique implicit solution
$\varphi$ on $B(0, 2)$ satisfies $\varphi(1) = 1$ with $\|\varphi(1) - 0\| = 1 = \varepsilon$,
attaining the boundary of $\overline{B}(0, 1)$ and escaping the open ball $B(0, 1)$. -/
theorem exists_uniform_implicit_boundary_attainment :
    let ψ : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * Real.sin (Real.pi / 2 * x) ^ 2
    let F : ℝ × ℝ → ℝ := fun p ↦ (1 - ψ p.1) * p.2 - ψ p.1
    ∃ φ : ℝ → ℝ,
      (∀ x ∈ ball (0 : ℝ) 2, φ x ∈ closedBall (0 : ℝ) 1) ∧ φ 0 = 0 ∧
      (∀ x ∈ ball (0 : ℝ) 2, ∀ y ∈ closedBall (0 : ℝ) 1, F (x, y) = 0 ↔ y = φ x) ∧
      ContDiffOn ℝ 1 φ (ball (0 : ℝ) 2) ∧
      (1 : ℝ) ∈ ball (0 : ℝ) 2 ∧ φ 1 = 1 ∧ ‖φ 1 - 0‖ = 1 ∧ φ 1 ∉ ball (0 : ℝ) 1 := by
  intro ψ F
  have hψ_bounds : ∀ x : ℝ, 0 ≤ ψ x ∧ ψ x ≤ 1 / 2 := fun x ↦ by
    refine ⟨mul_nonneg (by norm_num) (sq_nonneg _), ?_⟩
    have hsin : Real.sin (Real.pi / 2 * x) ^ 2 ≤ 1 := Real.sin_sq_le_one _
    dsimp only [ψ]; linarith
  have hψ_smooth : ContDiff ℝ 1 ψ :=
    contDiff_const.mul ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).pow 2)
  have hF_diff : ContDiffOn ℝ 1 F univ := by
    have hψ1 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ ψ p.1) := hψ_smooth.comp contDiff_fst
    exact (((contDiff_const.sub hψ1).mul contDiff_snd).sub hψ1).contDiffOn
  have hD₂F : ∀ x y : ℝ,
      fderiv ℝ (fun y' ↦ F (x, y')) y = (1 - ψ x) • ContinuousLinearMap.id ℝ ℝ := fun x y ↦ by
    have hhas : HasFDerivAt (fun y' : ℝ ↦ (1 - ψ x) * y' - ψ x)
        ((1 - ψ x) • ContinuousLinearMap.id ℝ ℝ) y := by
      simpa [smul_eq_mul] using ((hasFDerivAt_id y).const_mul (1 - ψ x)).sub_const (ψ x)
    exact hhas.fderiv
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  obtain ⟨φ, hφ_mem, hφ0, hφ_iff, -, hφ_c1, -⟩ :=
    exists_uniform_implicit_function (J := Unit) (Ω := univ) isOpen_univ
      (F := fun _ ↦ F) (x₀ := fun _ ↦ 0) (y₀ := fun _ ↦ 0)
      (δ := 2) (ε := 1) (L := 1) (α := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun _ ↦ subset_univ _) (fun _ ↦ by simp [F, hψ0]) (fun _ ↦ hF_diff)
      (fun _ ↦ ContinuousLinearEquiv.refl ℝ ℝ) (fun _ ↦ by simp [hD₂F, hψ0])
      (fun _ ↦ ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ by simp)
      (g₁ := fun _ _ ↦ 1 / 2) (g₂ := fun _ ↦ 1 / 2)
      (fun _ _ _ _ _ _ _ _ _ _ ↦ le_rfl)
      (fun _ x _ y _ ↦ by
        rw [hD₂F x y, hD₂F 0 0, hψ0, sub_zero, one_smul]
        have heq : (1 - ψ x) • ContinuousLinearMap.id ℝ ℝ - ContinuousLinearMap.id ℝ ℝ =
            (-ψ x) • ContinuousLinearMap.id ℝ ℝ :=
          ContinuousLinearMap.ext fun v ↦ by simp; ring
        rw [heq, norm_smul, norm_neg, ContinuousLinearMap.norm_id, mul_one,
          Real.norm_eq_abs, abs_of_nonneg (hψ_bounds x).1]
        exact (hψ_bounds x).2)
      (fun _ _ _ _ _ ↦ le_rfl)
      (fun _ x _ ↦ by
        simp only [F, mul_zero, zero_sub, norm_neg, Real.norm_eq_abs,
          abs_of_nonneg (hψ_bounds x).1]
        exact (hψ_bounds x).2)
      (by norm_num) (by norm_num)
  have h1_ball : (1 : ℝ) ∈ ball (0 : ℝ) 2 := by rw [mem_ball_zero_iff, Real.norm_eq_abs]; norm_num
  have h1_cball : (1 : ℝ) ∈ closedBall (0 : ℝ) 1 := by
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs]; norm_num
  have hF11 : F (1, 1) = 0 := by simp [F, ψ, Real.sin_pi_div_two]; ring
  have hφ1 : φ () 1 = 1 := ((hφ_iff () 1 h1_ball 1 h1_cball).1 hF11).symm
  refine ⟨φ (), hφ_mem (), hφ0 (), hφ_iff (), hφ_c1 (), h1_ball, hφ1, by simp [hφ1], ?_⟩
  rw [hφ1, mem_ball_zero_iff]; norm_num

/-- **Necessity of the minus sign in the implicit derivative formula**:
for $F(x, y) = x + y$ on $\mathbb{R} \times \mathbb{R}$ around $(0, 0)$, the unique implicit
solution $\varphi$ on $B(0, 1/2)$ satisfies $\varphi(x) = -x$ and $\mathrm{D}\varphi(0)(1) = -1$,
which strictly disagrees with the unsigned composition
$+(\mathrm{D}_2 F(0, 0))^{-1} \circ \mathrm{D}_1 F(0, 0) = +\mathrm{id}_{\mathbb{R}}$. -/
theorem exists_uniform_implicit_minus_sign_witness :
    let F : ℝ × ℝ → ℝ := fun p ↦ p.1 + p.2
    ∃ (φ : ℝ → ℝ) (E : ℝ ≃L[ℝ] ℝ),
      (∀ x ∈ ball (0 : ℝ) (1 / 2), φ x = -x ∧ F (x, φ x) = 0) ∧
      (E : ℝ →L[ℝ] ℝ) = fderiv ℝ (fun y ↦ F (0, y)) (φ 0) ∧
      fderiv ℝ φ 0 = -(E.symm : ℝ →L[ℝ] ℝ).comp (fderiv ℝ (fun x' ↦ F (x', φ 0)) 0) ∧
      fderiv ℝ φ 0 1 = -1 ∧
      fderiv ℝ φ 0 ≠ (E.symm : ℝ →L[ℝ] ℝ).comp (fderiv ℝ (fun x' ↦ F (x', φ 0)) 0) := by
  intro F
  have hF_diff : ContDiffOn ℝ 1 F univ := (contDiff_fst.add contDiff_snd).contDiffOn
  have hD₁F : ∀ y : ℝ, fderiv ℝ (fun x' : ℝ ↦ F (x', y)) 0 = ContinuousLinearMap.id ℝ ℝ :=
    fun y ↦ ((hasFDerivAt_id (0 : ℝ)).add_const y).fderiv
  have hD₂F : ∀ x y : ℝ, fderiv ℝ (fun y' : ℝ ↦ F (x, y')) y = ContinuousLinearMap.id ℝ ℝ :=
    fun x y ↦ ((hasFDerivAt_id y).const_add x).fderiv
  obtain ⟨φ, hφ_mem, -, hφ_iff, -, -, hφ_deriv⟩ :=
    exists_uniform_implicit_function (J := Unit) (Ω := univ) isOpen_univ
      (F := fun _ ↦ F) (x₀ := fun _ ↦ 0) (y₀ := fun _ ↦ 0)
      (δ := 1 / 2) (ε := 1) (L := 1) (α := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun _ ↦ subset_univ _) (fun _ ↦ by simp [F]) (fun _ ↦ hF_diff)
      (fun _ ↦ ContinuousLinearEquiv.refl ℝ ℝ) (fun _ ↦ (hD₂F 0 0).symm)
      (fun _ ↦ ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ by simp)
      (g₁ := fun _ _ ↦ 0) (g₂ := fun r ↦ r)
      (fun _ _ _ _ _ _ _ _ _ _ ↦ le_rfl) (fun _ x _ y _ ↦ by simp [hD₂F])
      (fun _ _ _ hr _ ↦ hr) (fun _ x _ ↦ by simp [F]) (by norm_num) (by norm_num)
  obtain ⟨E, hE, -, -, hfderiv0⟩ := hφ_deriv () 0 (mem_ball_self (by norm_num))
  have hφ_eq : ∀ x ∈ ball (0 : ℝ) (1 / 2), φ () x = -x ∧ F (x, φ () x) = 0 := by
    intro x hx
    have hneg_cball : -x ∈ closedBall (0 : ℝ) 1 := by
      rw [mem_closedBall_zero_iff, norm_neg]; exact (mem_ball_zero_iff.1 hx).le.trans (by norm_num)
    exact ⟨((hφ_iff () x hx (-x) hneg_cball).1 (by simp [F])).symm,
      (hφ_iff () x hx (φ () x) (hφ_mem () x hx)).2 rfl⟩
  have hE_refl : E = ContinuousLinearEquiv.refl ℝ ℝ :=
    ContinuousLinearEquiv.ext (funext fun v ↦ by simpa [hD₂F] using DFunLike.congr_fun hE v)
  have hfderiv_eval : fderiv ℝ (φ ()) 0 1 = -1 := by rw [hfderiv0, hE_refl, hD₁F]; simp
  refine ⟨φ (), E, hφ_eq, hE, hfderiv0, hfderiv_eval, fun hbad ↦ ?_⟩
  have hpos_eval :
      ((E.symm : ℝ →L[ℝ] ℝ).comp (fderiv ℝ (fun x' ↦ F (x', φ () 0)) 0)) 1 = 1 := by
    rw [hE_refl, hD₁F]; simp
  have hcontr := DFunLike.congr_fun hbad 1
  linarith

end Witnesses

end ContDiffOn
