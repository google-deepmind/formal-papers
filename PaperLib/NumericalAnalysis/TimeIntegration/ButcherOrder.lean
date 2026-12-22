/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.TimeIntegration.FaaDiBrunoButcher

import Mathlib.Analysis.ODE.Gronwall

/-!
# Non-Autonomous Banach Flows and Hairer–Nørsett–Wanner Runge–Kutta Local Error

Global Banach-space non-autonomous evolution operators `ODE.nonautoFlow` on `[0, T]` with
Cauchy–Lipschitz uniqueness, two-parameter cocycle law, autonomous reduction to
`TauCeti.flowOfLipschitz`, and forward Grönwall stability; Faà-di-Bruno elementary-differential
jet expansions along ODE orbits and explicit Runge–Kutta stage slopes and increments; Runge–Kutta
stage and step autonomization identities on `ℝ × E`; and the Hairer–Nørsett–Wanner general-order
`O(h^{p+1})` local truncation error theorem for autonomous and non-autonomous explicit
Runge–Kutta schemes of arbitrary Butcher order `p ≥ 1`. All results are proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `ODE.IsBoundedLipschitzNonauto`: standing global spatial Lipschitz, uniform norm bound, and time
  continuity hypotheses on `[0, T]` for a non-autonomous vector field `F : ℝ → E → E`.
- `ODE.nonautoFlow`: global two-parameter non-autonomous Banach evolution operator on `[0, T]`,
  guarded outside `[0, T]`.

## Main results

- `ODE.exists_eq_hasDerivWithinAt_of_isBoundedLipschitzNonauto`, `ODE.nonautoFlow_self`,
  `ODE.hasDerivWithinAt_nonautoFlow`, `ODE.continuousOn_nonautoFlow`,
  `ODE.eq_nonautoFlow_of_hasDerivWithinAt`, `ODE.nonautoFlow_trans`, `ODE.nonautoFlow_const`,
  `ODE.norm_nonautoFlow_sub_le`, `ODE.norm_nonautoFlow_sub_init_le`, `ODE.norm_nonautoFlow_le`:
  Picard–Lindelöf existence, Cauchy–Lipschitz uniqueness, cocycle identity, autonomous
  specialization, and Grönwall stability bounds.
- `ODE.iteratedDerivWithin_comp_eq_sum_elemDiff`,
  `ButcherTableau.iteratedDeriv_explicitStageSlope_zero`,
  `ButcherTableau.iteratedDeriv_explicitIncrement_zero`,
  `ButcherTableau.iteratedDeriv_explicitIncrement_zero_of_hasFaaButcherOrder`: Faà-di-Bruno
  elementary-differential jet expansions along ODE trajectories and explicit Runge–Kutta stages.
- `ButcherTableau.explicitStages_autonomize`, `ButcherTableau.explicitStep_autonomize`:
  Runge–Kutta stage and step autonomization identities on `ℝ × E`.
- `ButcherTableau.norm_explicitStep_local_error_le`,
  `ButcherTableau.exists_explicitStep_sub_flowOfLipschitz_le`,
  `ButcherTableau.exists_explicitStepNonauto_sub_nonautoFlow_le`: trajectory, autonomous, and
  non-autonomous Hairer–Nørsett–Wanner general-order `O(h^{p+1})` local truncation error bounds.

## References

- E. Hairer, S. P. Nørsett, and G. Wanner, *Solving Ordinary Differential Equations I: Nonstiff
  Problems*, 2nd ed., Springer Series in Computational Mathematics **8**, Springer-Verlag, Berlin,
  1993, Chapter II, ISBN 978-3-540-56670-0.
- J. C. Butcher, *Numerical Methods for Ordinary Differential Equations*, 3rd ed., John Wiley &
  Sons, Chichester, 2016, Chapter 3, ISBN 978-1-119-12150-3.
* Fabio Nobile, Sébastien Riffaud, *High-order BUG dynamical low-rank integrators based on
  explicit Runge--Kutta methods*, arXiv:2502.07040 (2025) (source licensed under CC BY 4.0).

## Tags

Runge-Kutta, Butcher tableau, Faà di Bruno, non-autonomous ODE, local truncation error
-/

public section

open scoped ContDiff NNReal Topology

/-! ### Global Non-Autonomous Evolution Operator on `[0, T]` -/
namespace ODE

section NonautoPredicate
variable {E : Type*} [NormedAddCommGroup E]

/-- Standing global Cauchy–Lipschitz and uniform boundedness hypotheses on `[0, T]` for a
non-autonomous vector field `F : ℝ → E → E`: `0 ≤ T`, `0 ≤ L`, `0 ≤ B`, uniform spatial
`L`-Lipschitz continuity, uniform norm bound `B`, and time continuity on `[0, T]`. -/
@[expose] def IsBoundedLipschitzNonauto (F : ℝ → E → E) (T L B : ℝ) : Prop :=
  0 ≤ T ∧ 0 ≤ L ∧ 0 ≤ B ∧ (∀ t ∈ Set.Icc 0 T, ∀ x z : E, ‖F t x - F t z‖ ≤ L * ‖x - z‖) ∧
    (∀ t ∈ Set.Icc 0 T, ∀ x : E, ‖F t x‖ ≤ B) ∧
    (∀ x : E, ContinuousOn (fun t ↦ F t x) (Set.Icc 0 T))

/-- Definitional unfolding of `ODE.IsBoundedLipschitzNonauto`. -/
lemma isBoundedLipschitzNonauto_def (F : ℝ → E → E) (T L B : ℝ) :
    IsBoundedLipschitzNonauto F T L B = (0 ≤ T ∧ 0 ≤ L ∧ 0 ≤ B ∧
      (∀ t ∈ Set.Icc 0 T, ∀ x z : E, ‖F t x - F t z‖ ≤ L * ‖x - z‖) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ x : E, ‖F t x‖ ≤ B) ∧
      (∀ x : E, ContinuousOn (fun t ↦ F t x) (Set.Icc 0 T))) := rfl

/-- Characterization of `ODE.IsBoundedLipschitzNonauto`. -/
@[simp, grind =] lemma isBoundedLipschitzNonauto_iff {F : ℝ → E → E} {T L B : ℝ} :
    IsBoundedLipschitzNonauto F T L B ↔ 0 ≤ T ∧ 0 ≤ L ∧ 0 ≤ B ∧
      (∀ t ∈ Set.Icc 0 T, ∀ x z : E, ‖F t x - F t z‖ ≤ L * ‖x - z‖) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ x : E, ‖F t x‖ ≤ B) ∧
      (∀ x : E, ContinuousOn (fun t ↦ F t x) (Set.Icc 0 T)) := Iff.rfl

private lemma lipschitzOnWith_of_isBoundedLipschitzNonauto {F : ℝ → E → E} {T L B : ℝ}
    (hF : IsBoundedLipschitzNonauto F T L B) {t : ℝ} (ht : t ∈ Set.Icc 0 T) (s : Set E) :
    LipschitzOnWith ⟨L, hF.2.1⟩ (F t) s :=
  (LipschitzWith.of_dist_le_mul (K := ⟨L, hF.2.1⟩) fun x z ↦ by
    rw [dist_eq_norm, dist_eq_norm]; exact hF.2.2.2.1 t ht x z).lipschitzOnWith

private lemma isPicardLindelof_of_isBoundedLipschitzNonauto {F : ℝ → E → E} {T L B : ℝ}
    (hF : IsBoundedLipschitzNonauto F T L B) {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc 0 T) (x₀ : E) :
    IsPicardLindelof F (tmin := 0) (tmax := T) ⟨t₀, ht₀⟩ x₀
      ⟨B * T + 1, by linarith [mul_nonneg hF.2.2.1 hF.1]⟩ 0 ⟨B, hF.2.2.1⟩ ⟨L, hF.2.1⟩ where
  lipschitzOnWith _ ht := lipschitzOnWith_of_isBoundedLipschitzNonauto hF ht _
  continuousOn x _ := hF.2.2.2.2.2 x
  norm_le t ht x _ := hF.2.2.2.2.1 t ht x
  mul_max_le := by
    change B * max (T - t₀) (t₀ - 0) ≤ B * T + 1 - 0
    have hmax : max (T - t₀) (t₀ - 0) ≤ T := max_le (by linarith [ht₀.1]) (by linarith [ht₀.2])
    linarith [mul_le_mul_of_nonneg_left hmax hF.2.2.1]
end NonautoPredicate

section NonautoFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Global Picard–Lindelöf existence on `[0, T]` for `IsBoundedLipschitzNonauto`. -/
theorem exists_eq_hasDerivWithinAt_of_isBoundedLipschitzNonauto {F : ℝ → E → E} {T L B : ℝ}
    (hF : IsBoundedLipschitzNonauto F T L B) {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc 0 T) (x₀ : E) :
    ∃ α : ℝ → E, α t₀ = x₀ ∧ ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt α (F t (α t)) (Set.Icc 0 T) t :=
  (isPicardLindelof_of_isBoundedLipschitzNonauto hF ht₀ x₀
    |>.exists_eq_forall_mem_Icc_hasDerivWithinAt₀)

/-- Global two-parameter non-autonomous evolution operator `Φ_{t₁, t₀}(x₀)` on `[0, T]`, solving
`γ'(t) = F t (γ t)` on `[0, T]` with `γ(t₀) = x₀` when `t₀, t₁ ∈ [0, T]`, and returning `x₀` as a
guarded totalization outside `[0, T]`. -/
@[expose] noncomputable def nonautoFlow (F : ℝ → E → E) {T L B : ℝ}
    (hF : IsBoundedLipschitzNonauto F T L B) (t₀ t₁ : ℝ) (x₀ : E) : E := by
  classical
  exact if ht₀ : t₀ ∈ Set.Icc 0 T then
    if t₁ ∈ Set.Icc 0 T then
      (exists_eq_hasDerivWithinAt_of_isBoundedLipschitzNonauto hF ht₀ x₀).choose t₁
    else x₀
  else x₀

/-- Definitional unfolding of `ODE.nonautoFlow`. -/
lemma nonautoFlow_def (F : ℝ → E → E) {T L B : ℝ}
    (hF : IsBoundedLipschitzNonauto F T L B) (t₀ t₁ : ℝ) (x₀ : E) :
    nonautoFlow F hF t₀ t₁ x₀ = (by
      classical
      exact if ht₀ : t₀ ∈ Set.Icc 0 T then
        if t₁ ∈ Set.Icc 0 T then
          (exists_eq_hasDerivWithinAt_of_isBoundedLipschitzNonauto hF ht₀ x₀).choose t₁
        else x₀
      else x₀) := rfl

/-- Totalized value of `ODE.nonautoFlow` when the initial time `t₀` lies outside `[0, T]`. -/
@[simp, grind =] lemma nonautoFlow_of_not_mem_left {F : ℝ → E → E} {T L B : ℝ}
    (hF : IsBoundedLipschitzNonauto F T L B) {t₀ : ℝ} (ht₀ : t₀ ∉ Set.Icc 0 T) (t₁ : ℝ)
    (x₀ : E) : nonautoFlow F hF t₀ t₁ x₀ = x₀ := by
  classical
  simp [nonautoFlow_def, ht₀]

/-- Totalized value of `ODE.nonautoFlow` when the target time `t₁` lies outside `[0, T]`. -/
@[simp, grind =] lemma nonautoFlow_of_not_mem_right {F : ℝ → E → E} {T L B : ℝ}
    (hF : IsBoundedLipschitzNonauto F T L B) (t₀ : ℝ) {t₁ : ℝ} (ht₁ : t₁ ∉ Set.Icc 0 T)
    (x₀ : E) : nonautoFlow F hF t₀ t₁ x₀ = x₀ := by
  classical
  by_cases ht₀ : t₀ ∈ Set.Icc 0 T <;> simp [nonautoFlow_def, ht₀, ht₁]

/-- Identity law at the initial time: for `t₀ ∈ [0, T]`, `nonautoFlow F hF t₀ t₀ x₀ = x₀`. -/
theorem nonautoFlow_self {F : ℝ → E → E} {T L B : ℝ}
    (hF : IsBoundedLipschitzNonauto F T L B) {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc 0 T) (x₀ : E) :
    nonautoFlow F hF t₀ t₀ x₀ = x₀ := by
  classical simp only [nonautoFlow_def, ht₀, ↓reduceDIte, ↓reduceIte]
  exact (exists_eq_hasDerivWithinAt_of_isBoundedLipschitzNonauto hF ht₀ x₀).choose_spec.1

/-- Differential equation satisfied by `nonautoFlow` on `[0, T]`. -/
theorem hasDerivWithinAt_nonautoFlow {F : ℝ → E → E} {T L B : ℝ}
    (hF : IsBoundedLipschitzNonauto F T L B) {t₀ t : ℝ} (ht₀ : t₀ ∈ Set.Icc 0 T)
    (ht : t ∈ Set.Icc 0 T) (x₀ : E) :
    HasDerivWithinAt (fun τ ↦ nonautoFlow F hF t₀ τ x₀)
      (F t (nonautoFlow F hF t₀ t x₀)) (Set.Icc 0 T) t := by
  classical
  let α := (exists_eq_hasDerivWithinAt_of_isBoundedLipschitzNonauto hF ht₀ x₀).choose
  have hα := (exists_eq_hasDerivWithinAt_of_isBoundedLipschitzNonauto hF ht₀ x₀).choose_spec.2
  have heq : ∀ τ ∈ Set.Icc 0 T, nonautoFlow F hF t₀ τ x₀ = α τ := fun τ hτ ↦ by
    dsimp only [α]; simp [nonautoFlow_def, ht₀, hτ]
  rw [heq t ht]; exact (hα t ht).congr heq (heq t ht)

/-- Time continuity of `τ ↦ nonautoFlow F hF t₀ τ x₀` on `[0, T]`. -/
theorem continuousOn_nonautoFlow {F : ℝ → E → E} {T L B : ℝ}
    (hF : IsBoundedLipschitzNonauto F T L B) {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc 0 T) (x₀ : E) :
    ContinuousOn (fun τ ↦ nonautoFlow F hF t₀ τ x₀) (Set.Icc 0 T) :=
  HasDerivWithinAt.continuousOn fun _ ht ↦ hasDerivWithinAt_nonautoFlow hF ht₀ ht x₀

omit [CompleteSpace E] in
private lemma hasDerivWithinAt_Ici_of_Icc {F : ℝ → E → E} {T L B : ℝ}
    (hF : IsBoundedLipschitzNonauto F T L B) {γ : ℝ → E} {a b : ℝ}
    (hsub : Set.Icc a b ⊆ Set.Icc 0 T)
    (hγ : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt γ (F t (γ t)) (Set.Icc 0 T) t) :
    (∀ τ ∈ Set.Ico a b, HasDerivWithinAt γ (F τ (γ τ)) (Set.Ici τ) τ) ∧
      (∀ τ ∈ Set.Ico a b, LipschitzOnWith ⟨L, hF.2.1⟩ (F τ) Set.univ) :=
  ⟨fun τ hτ ↦ ((hγ τ (hsub ⟨hτ.1, hτ.2.le⟩)).mono hsub).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hτ),
    fun _ hτ ↦ lipschitzOnWith_of_isBoundedLipschitzNonauto hF (hsub ⟨hτ.1, hτ.2.le⟩) Set.univ⟩

omit [CompleteSpace E] in
private lemma hasDerivWithinAt_Iic_of_Icc {F : ℝ → E → E} {T L B : ℝ}
    (hF : IsBoundedLipschitzNonauto F T L B) {γ : ℝ → E} {a b : ℝ}
    (hsub : Set.Icc a b ⊆ Set.Icc 0 T)
    (hγ : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt γ (F t (γ t)) (Set.Icc 0 T) t) :
    (∀ τ ∈ Set.Ioc a b, HasDerivWithinAt γ (F τ (γ τ)) (Set.Iic τ) τ) ∧
      (∀ τ ∈ Set.Ioc a b, LipschitzOnWith ⟨L, hF.2.1⟩ (F τ) Set.univ) :=
  ⟨fun τ hτ ↦ ((hγ τ (hsub ⟨hτ.1.le, hτ.2⟩)).mono hsub).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsLE_of_mem hτ),
    fun _ hτ ↦ lipschitzOnWith_of_isBoundedLipschitzNonauto hF (hsub ⟨hτ.1.le, hτ.2⟩) Set.univ⟩

/-- Global Cauchy–Lipschitz uniqueness on `[0, T]` for `ODE.nonautoFlow`. -/
theorem eq_nonautoFlow_of_hasDerivWithinAt {F : ℝ → E → E} {T L B : ℝ}
    (hF : IsBoundedLipschitzNonauto F T L B) {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc 0 T) {x₀ : E}
    {γ : ℝ → E} (hγ₀ : γ t₀ = x₀)
    (hγ : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt γ (F t (γ t)) (Set.Icc 0 T) t) :
    ∀ t ∈ Set.Icc 0 T, γ t = nonautoFlow F hF t₀ t x₀ := by
  intro t ht
  let φ : ℝ → E := fun τ ↦ nonautoFlow F hF t₀ τ x₀
  have hφ₀ : φ t₀ = x₀ := nonautoFlow_self hF ht₀ x₀
  have hφ : ∀ τ ∈ Set.Icc 0 T, HasDerivWithinAt φ (F τ (φ τ)) (Set.Icc 0 T) τ :=
    fun τ hτ ↦ hasDerivWithinAt_nonautoFlow hF ht₀ hτ x₀
  rcases le_total t₀ t with hle | hle
  · have hsub : Set.Icc t₀ t ⊆ Set.Icc 0 T := Set.Icc_subset_Icc ht₀.1 ht.2
    have hγ' := hasDerivWithinAt_Ici_of_Icc hF hsub hγ
    have hφ' := hasDerivWithinAt_Ici_of_Icc hF hsub hφ
    exact ODE_solution_unique_of_mem_Icc_right hγ'.2
      (HasDerivWithinAt.continuousOn hγ |>.mono hsub) hγ'.1 (fun _ _ ↦ Set.mem_univ _)
      (HasDerivWithinAt.continuousOn hφ |>.mono hsub) hφ'.1 (fun _ _ ↦ Set.mem_univ _)
      (hγ₀.trans hφ₀.symm) ⟨hle, le_rfl⟩
  · have hsub : Set.Icc t t₀ ⊆ Set.Icc 0 T := Set.Icc_subset_Icc ht.1 ht₀.2
    have hγ' := hasDerivWithinAt_Iic_of_Icc hF hsub hγ
    have hφ' := hasDerivWithinAt_Iic_of_Icc hF hsub hφ
    exact ODE_solution_unique_of_mem_Icc_left hγ'.2
      (HasDerivWithinAt.continuousOn hγ |>.mono hsub) hγ'.1 (fun _ _ ↦ Set.mem_univ _)
      (HasDerivWithinAt.continuousOn hφ |>.mono hsub) hφ'.1 (fun _ _ ↦ Set.mem_univ _)
      (hγ₀.trans hφ₀.symm) ⟨le_rfl, hle⟩

/-- Two-parameter cocycle (evolution) property of `ODE.nonautoFlow` on `[0, T]`. -/
theorem nonautoFlow_trans {F : ℝ → E → E} {T L B : ℝ}
    (hF : IsBoundedLipschitzNonauto F T L B) {t₀ t₁ t₂ : ℝ} (ht₀ : t₀ ∈ Set.Icc 0 T)
    (ht₁ : t₁ ∈ Set.Icc 0 T) (ht₂ : t₂ ∈ Set.Icc 0 T) (x₀ : E) :
    nonautoFlow F hF t₁ t₂ (nonautoFlow F hF t₀ t₁ x₀) = nonautoFlow F hF t₀ t₂ x₀ :=
  (eq_nonautoFlow_of_hasDerivWithinAt hF ht₁ rfl
    (fun _ ht ↦ hasDerivWithinAt_nonautoFlow hF ht₀ ht x₀) t₂ ht₂).symm

/-- For an autonomous Lipschitz vector field `v : E → E`, `ODE.nonautoFlow (fun _ ↦ v)` agrees on
`[0, T]` with `TauCeti.flowOfLipschitz v hv (t₁ - t₀)`. -/
theorem nonautoFlow_const {v : E → E} {K : ℝ≥0} (hv : LipschitzWith K v) {T L B : ℝ}
    (hF : IsBoundedLipschitzNonauto (fun _ ↦ v) T L B) {t₀ t₁ : ℝ}
    (ht₀ : t₀ ∈ Set.Icc 0 T) (ht₁ : t₁ ∈ Set.Icc 0 T) (x₀ : E) :
    nonautoFlow (fun _ ↦ v) hF t₀ t₁ x₀ = TauCeti.flowOfLipschitz v hv (t₁ - t₀) x₀ := by
  let γ : ℝ → E := fun τ ↦ TauCeti.flowOfLipschitz v hv (τ - t₀) x₀
  have hγ₀ : γ t₀ = x₀ := by dsimp only [γ]; rw [sub_self]; exact Flow.map_zero_apply _ x₀
  refine (eq_nonautoFlow_of_hasDerivWithinAt (γ := γ) hF ht₀ hγ₀ (fun t _ ↦ ?_) t₁ ht₁).symm
  exact (((TauCeti.hasDerivAt_flowOfLipschitz hv x₀ (t - t₀)).scomp t
    ((hasDerivAt_id t).sub_const t₀)).congr_deriv (one_smul ℝ _)).hasDerivWithinAt

/-- Forward Grönwall Lipschitz stability of `ODE.nonautoFlow` for `0 ≤ t₀ ≤ t₁ ≤ T`. -/
theorem norm_nonautoFlow_sub_le {F : ℝ → E → E} {T L B : ℝ}
    (hF : IsBoundedLipschitzNonauto F T L B) {t₀ t₁ : ℝ}
    (ht₀ : 0 ≤ t₀) (ht₀₁ : t₀ ≤ t₁) (ht₁ : t₁ ≤ T) (x z : E) :
    ‖nonautoFlow F hF t₀ t₁ x - nonautoFlow F hF t₀ t₁ z‖ ≤
      Real.exp (L * (t₁ - t₀)) * ‖x - z‖ := by
  have ht₀_mem : t₀ ∈ Set.Icc 0 T := ⟨ht₀, ht₀₁.trans ht₁⟩
  have hsub : Set.Icc t₀ t₁ ⊆ Set.Icc 0 T := Set.Icc_subset_Icc ht₀ ht₁
  have hx' := hasDerivWithinAt_Ici_of_Icc hF hsub
    (fun τ hτ ↦ hasDerivWithinAt_nonautoFlow hF ht₀_mem hτ x)
  have hz' := hasDerivWithinAt_Ici_of_Icc hF hsub
    (fun τ hτ ↦ hasDerivWithinAt_nonautoFlow hF ht₀_mem hτ z)
  have hdist := dist_le_of_trajectories_ODE_of_mem hx'.2
    ((continuousOn_nonautoFlow hF ht₀_mem x).mono hsub) hx'.1 (fun _ _ ↦ Set.mem_univ _)
    ((continuousOn_nonautoFlow hF ht₀_mem z).mono hsub) hz'.1 (fun _ _ ↦ Set.mem_univ _)
    (by simp [nonautoFlow_self hF ht₀_mem] : dist (nonautoFlow F hF t₀ t₀ x)
      (nonautoFlow F hF t₀ t₀ z) ≤ dist x z) t₁ ⟨ht₀₁, le_rfl⟩
  rw [dist_eq_norm, dist_eq_norm] at hdist; exact hdist.trans_eq (mul_comm _ _)

/-- Displacement bound `‖nonautoFlow F hF t₀ t₁ x - x‖ ≤ B * |t₁ - t₀|` on `[0, T]`. -/
theorem norm_nonautoFlow_sub_init_le {F : ℝ → E → E} {T L B : ℝ}
    (hF : IsBoundedLipschitzNonauto F T L B) {t₀ t₁ : ℝ}
    (ht₀ : t₀ ∈ Set.Icc 0 T) (ht₁ : t₁ ∈ Set.Icc 0 T) (x : E) :
    ‖nonautoFlow F hF t₀ t₁ x - x‖ ≤ B * |t₁ - t₀| := by
  simpa [nonautoFlow_self hF ht₀ x, Real.norm_eq_abs] using
    (convex_Icc 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht ↦ hasDerivWithinAt_nonautoFlow hF ht₀ ht x)
      (fun t ht ↦ hF.2.2.2.2.1 t ht _) ht₀ ht₁

/-- Growth bound `‖nonautoFlow F hF t₀ t₁ x‖ ≤ ‖x‖ + B * |t₁ - t₀|` on `[0, T]`. -/
theorem norm_nonautoFlow_le {F : ℝ → E → E} {T L B : ℝ}
    (hF : IsBoundedLipschitzNonauto F T L B) {t₀ t₁ : ℝ}
    (ht₀ : t₀ ∈ Set.Icc 0 T) (ht₁ : t₁ ∈ Set.Icc 0 T) (x : E) :
    ‖nonautoFlow F hF t₀ t₁ x‖ ≤ ‖x‖ + B * |t₁ - t₀| :=
  (add_sub_cancel x (nonautoFlow F hF t₀ t₁ x) ▸
    norm_add_le x (nonautoFlow F hF t₀ t₁ x - x)).trans
    (add_le_add le_rfl (norm_nonautoFlow_sub_init_le hF ht₀ ht₁ x))
end NonautoFlow

/-! ### Faà-di-Bruno Elementary-Differential Expansion Along ODE Orbits -/
section ExactJet
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Along any `C^p` trajectory `γ` on a set `s` with unique derivatives solving `γ' = G ∘ γ`
for `G` of class `C^p`, `iteratedDerivWithin r (G ∘ γ) s τ` (`r ≤ p`) equals
`∑ t : FaaTree (r + 1), t.elemDiff G (γ τ)`. -/
theorem iteratedDerivWithin_comp_eq_sum_elemDiff {p : ℕ} {G : F → F} {γ : ℝ → F} {s : Set ℝ}
    (hG : ContDiff ℝ p G) (hγ_cd : ContDiffOn ℝ p γ s) (hs : UniqueDiffOn ℝ s)
    (hγ_ode : ∀ τ ∈ s, HasDerivWithinAt γ (G (γ τ)) s τ) :
    ∀ {r : ℕ}, r ≤ p → ∀ τ ∈ s,
      iteratedDerivWithin r (G ∘ γ) s τ =
        ∑ t : ButcherTableau.FaaTree (r + 1), t.elemDiff G (γ τ) := by
  have hderiv_eq : Set.EqOn (derivWithin γ s) (G ∘ γ) s := fun τ hτ ↦
    (hγ_ode τ hτ).derivWithin (hs τ hτ)
  have hγ_succ : ∀ k : ℕ, ∀ τ ∈ s,
      iteratedDerivWithin (k + 1) γ s τ = iteratedDerivWithin k (G ∘ γ) s τ := fun k τ hτ ↦ by
    rw [iteratedDerivWithin_succ']; exact iteratedDerivWithin_congr hderiv_eq hτ
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro hrp τ hτ
    have hfaa := iteratedDerivWithin_vcomp_eq_sum_orderedFinpartition
      (t := Set.univ) (n := p) (i := r)
      hG.contDiffAt.contDiffWithinAt (hγ_cd τ hτ) uniqueDiffOn_univ hs hτ
      (Set.mapsTo_univ _ _) (by exact_mod_cast hrp)
    rw [hfaa, ← (ButcherTableau.FaaTree.equivSigma r).symm.sum_comp, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [iteratedFDerivWithin_univ]
    have harg : (fun j : Fin c.length ↦ iteratedDerivWithin (c.partSize j) γ s τ) =
        fun j : Fin c.length ↦
          ∑ t : ButcherTableau.FaaTree (c.partSize j), t.elemDiff G (γ τ) := by
      ext j
      have hpos := c.partSize_pos j; have hle := c.partSize_le j
      have hsub_add : c.partSize j - 1 + 1 = c.partSize j := Nat.sub_add_cancel hpos
      rw [← hsub_add, hγ_succ (c.partSize j - 1) τ hτ,
        ih (c.partSize j - 1) (by omega) (by omega) τ hτ]
    rw [harg]
    change (iteratedFDeriv ℝ c.length G (γ τ)).toMultilinearMap
      (fun j ↦ ∑ t : ButcherTableau.FaaTree (c.partSize j), t.elemDiff G (γ τ)) = _
    rw [(iteratedFDeriv ℝ c.length G (γ τ)).toMultilinearMap.map_sum]; rfl
end ExactJet
end ODE

/-! ### Autonomization and Hairer–Nørsett–Wanner General-Order Local Error -/
namespace ButcherTableau

section Autonomization
variable {s : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- **Runge–Kutta Stage Autonomization Identity**: on `ℝ × E` with autonomized vector field
`tx ↦ (1, F tx.1 tx.2)`, if `T` is explicit and node-consistent, stage `i` of `T.explicitStages`
equals `(t₀ + h * T.nodes i, T.explicitStagesNonauto F t₀ h y₀ i)`. -/
theorem explicitStages_autonomize {T : ButcherTableau s} (hT : T.IsExplicit)
    (hnode : T.IsNodeConsistent) (F : ℝ → E → E) (t₀ h : ℝ) (y₀ : E) (i : Fin s) :
    T.explicitStages (fun tx : ℝ × E ↦ ((1 : ℝ), F tx.1 tx.2)) h (t₀, y₀) i =
      (t₀ + h * T.nodes i, T.explicitStagesNonauto F t₀ h y₀ i) := by
  let F_aut : ℝ × E → ℝ × E := fun tx ↦ (1, F tx.1 tx.2)
  suffices hrec : ∀ k : ℕ, ∀ m : Fin s, m.val = k → T.explicitStages F_aut h (t₀, y₀) m =
      (t₀ + h * T.nodes m, T.explicitStagesNonauto F t₀ h y₀ m) from hrec i.val i rfl
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro m hm; rw [explicitStages_apply, explicitStagesNonauto_apply]; ext
    · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sum, smul_eq_mul]
      congr 2; rw [hnode m]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : j.val < m.val
      · simp [hj, F_aut]
      · simp [hj, hT m j (Fin.le_def.mpr (Nat.le_of_not_lt hj))]
    · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sum]
      congr 2; refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : j.val < m.val
      · simp [hj, F_aut, ih j.val (hm ▸ hj) j rfl]
      · simp [hj]

/-- **Runge–Kutta Step Autonomization Identity**: when `T` is explicit, node-consistent, and
satisfies `T.IsOrderOne`, `T.explicitStep` on `tx ↦ (1, F tx.1 tx.2)` equals
`(t₀ + h, T.explicitStepNonauto F t₀ h y₀)`. -/
theorem explicitStep_autonomize {T : ButcherTableau s} (hT : T.IsExplicit)
    (hnode : T.IsNodeConsistent) (hord : T.IsOrderOne) (F : ℝ → E → E) (t₀ h : ℝ) (y₀ : E) :
    T.explicitStep (fun tx : ℝ × E ↦ ((1 : ℝ), F tx.1 tx.2)) h (t₀, y₀) =
      (t₀ + h, T.explicitStepNonauto F t₀ h y₀) := by
  rw [explicitStep_eq_add_smul, explicitStepNonauto_eq_add_smul]; ext
  · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sum, smul_eq_mul, mul_one,
      isOrderOne_iff.mp hord]
  · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sum]
    congr 2; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [T.explicitStages_autonomize hT hnode F t₀ h y₀ i]
end Autonomization

section GeneralOrderError
variable {s : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma contDiff_explicitStages_uncurry (T : ButcherTableau s) {p : ℕ} {G : E → E}
    (hG : ContDiff ℝ p G) (i : Fin s) :
    ContDiff ℝ p (fun uy : ℝ × E ↦ T.explicitStages G uy.1 uy.2 i) := by
  suffices hrec : ∀ k : ℕ, ∀ m : Fin s, m.val = k →
      ContDiff ℝ p (fun uy : ℝ × E ↦ T.explicitStages G uy.1 uy.2 m) from hrec i.val i rfl
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro m hm
    have heq : (fun uy : ℝ × E ↦ T.explicitStages G uy.1 uy.2 m) = fun uy : ℝ × E ↦
        uy.2 + uy.1 • ∑ j : Fin s,
          if j.val < m.val then T.matrix m j • G (T.explicitStages G uy.1 uy.2 j) else 0 := by
      ext uy; exact T.explicitStages_apply G uy.1 uy.2 m
    rw [heq]; refine contDiff_snd.add (contDiff_fst.smul (ContDiff.sum fun j _ ↦ ?_))
    by_cases hj : j.val < m.val
    · simp only [hj, ↓reduceIte]; exact contDiff_const.smul (hG.comp (ih j.val (hm ▸ hj) j rfl))
    · simp only [hj, ↓reduceIte]; exact contDiff_const

private lemma contDiff_explicitStages_step (T : ButcherTableau s) {p : ℕ} {G : E → E}
    (hG : ContDiff ℝ p G) (y₀ : E) (i : Fin s) :
    ContDiff ℝ p (fun u : ℝ ↦ T.explicitStages G u y₀ i) :=
  (T.contDiff_explicitStages_uncurry hG i).comp (contDiff_id.prodMk contDiff_const)

private lemma iteratedDeriv_id_smul_zero {m : ℕ} {g : ℝ → E} (hg : ContDiffAt ℝ (m + 1) g 0) :
    iteratedDeriv (m + 1) (fun u : ℝ ↦ u • g u) 0 = ((m + 1 : ℕ) : ℝ) • iteratedDeriv m g 0 := by
  have hsmul := iteratedDerivWithin_smul (𝕜 := ℝ) (𝔸 := ℝ) (F := E) (n := m + 1)
    (f := id) (g := g) (Set.mem_univ (0 : ℝ)) uniqueDiffOn_univ
    contDiff_id.contDiffAt.contDiffWithinAt hg.contDiffWithinAt
  simp only [iteratedDerivWithin_univ] at hsmul
  change iteratedDeriv (m + 1) ((id : ℝ → ℝ) • g) 0 = _
  rw [hsmul, Finset.sum_eq_single 1, Nat.cast_smul_eq_nsmul]
  · simp [iteratedDeriv_id]
  · intro b _ hb1; have hid : iteratedDeriv b (id : ℝ → ℝ) 0 = 0 := by simp [iteratedDeriv_id, hb1]
    simp [hid]
  · intro h1; exact absurd (Finset.mem_range.mpr (by omega)) h1

/-- **Faà-di-Bruno Expansion of Explicit Runge–Kutta Stage Slopes**: for explicit `T` and `C^p`
vector field `G : E → E`, the `r`-th derivative (`r ≤ p`) at `0` of
`u ↦ G (T.explicitStages G u y₀ i)` equals
`∑ τ : FaaTree (r + 1), (τ.slopeCoeff * T.faaStageWeight τ i) • τ.elemDiff G y₀`. -/
theorem iteratedDeriv_explicitStageSlope_zero {T : ButcherTableau s} (hT : T.IsExplicit)
    {p : ℕ} {G : E → E} (hG : ContDiff ℝ p G) (y₀ : E) :
    ∀ {r : ℕ}, r ≤ p → ∀ i : Fin s,
      iteratedDeriv r (fun u : ℝ ↦ G (T.explicitStages G u y₀ i)) 0 =
        ∑ τ : FaaTree (r + 1),
          ((τ.slopeCoeff : ℝ) * T.faaStageWeight τ i) • τ.elemDiff G y₀ := by
  have hstage_eq : ∀ i : Fin s, ∀ u : ℝ, T.explicitStages G u y₀ i =
      y₀ + u • ∑ k : Fin s, T.matrix i k • G (T.explicitStages G u y₀ k) := fun i u ↦
    (isStageSolution_iff_forall.mp (T.isStageSolution_explicitStages hT G u y₀) i).symm
  have hK_cd : ∀ k : Fin s, ContDiff ℝ p (fun u : ℝ ↦ G (T.explicitStages G u y₀ k)) :=
    fun k ↦ hG.comp (T.contDiff_explicitStages_step hG y₀ k)
  have hstage_deriv : ∀ m : ℕ, m + 1 ≤ p → ∀ i : Fin s,
      iteratedDeriv (m + 1) (fun u : ℝ ↦ T.explicitStages G u y₀ i) 0 =
        ((m + 1 : ℕ) : ℝ) • ∑ k : Fin s,
          T.matrix i k • iteratedDeriv m (fun u : ℝ ↦ G (T.explicitStages G u y₀ k)) 0 := by
    intro m hmp i
    let f_k : Fin s → ℝ → E := fun k u ↦ T.matrix i k • G (T.explicitStages G u y₀ k)
    have hfk_cd : ∀ k : Fin s, ContDiff ℝ p (f_k k) := fun k ↦ contDiff_const.smul (hK_cd k)
    have hsum_cd : ContDiff ℝ p (fun u : ℝ ↦ ∑ k : Fin s, f_k k u) :=
      ContDiff.sum fun k _ ↦ hfk_cd k
    rw [funext (hstage_eq i), iteratedDeriv_const_add (Nat.succ_pos m),
      iteratedDeriv_id_smul_zero ((hsum_cd.of_le (by exact_mod_cast hmp)).contDiffAt),
      iteratedDeriv_fun_sum fun k _ ↦
        ((hfk_cd k).of_le (by exact_mod_cast (by omega : m ≤ p))).contDiffAt]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ iteratedDeriv_fun_const_smul_field _ _)
  intro r; induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro hrp i
    have hfaa := iteratedDeriv_vcomp_eq_sum_orderedFinpartition (n := p) (i := r)
      (g := G) (f := fun u : ℝ ↦ T.explicitStages G u y₀ i) (x := 0)
      hG.contDiffAt (T.contDiff_explicitStages_step hG y₀ i).contDiffAt (by exact_mod_cast hrp)
    change iteratedDeriv r (G ∘ fun u : ℝ ↦ T.explicitStages G u y₀ i) 0 = _
    rw [hfaa, T.explicitStages_zero_step G y₀ i,
      ← (FaaTree.equivSigma r).symm.sum_comp, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have harg : (fun j : Fin c.length ↦
          iteratedDeriv (c.partSize j) (fun u : ℝ ↦ T.explicitStages G u y₀ i) 0) =
        fun j : Fin c.length ↦ ∑ τ : FaaTree (c.partSize j),
          (((c.partSize j * τ.slopeCoeff : ℕ) : ℝ) *
            ∑ k : Fin s, T.matrix i k * T.faaStageWeight τ k) • τ.elemDiff G y₀ := by
      ext j; have hpos := c.partSize_pos j; have hle := c.partSize_le j
      have hsub : c.partSize j - 1 + 1 = c.partSize j := Nat.sub_add_cancel hpos
      rw [← hsub, hstage_deriv (c.partSize j - 1) (by omega) i]
      simp_rw [ih (c.partSize j - 1) (by omega) (by omega), hsub, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun τ _ ↦ ?_
      rw [← Finset.sum_smul]; congr 1; rw [Nat.cast_mul]; simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [harg]
    change (iteratedFDeriv ℝ c.length G y₀).toMultilinearMap
        (fun j ↦ ∑ τ : FaaTree (c.partSize j),
          (((c.partSize j * τ.slopeCoeff : ℕ) : ℝ) *
            ∑ k : Fin s, T.matrix i k * T.faaStageWeight τ k) • τ.elemDiff G y₀) = _
    rw [(iteratedFDeriv ℝ c.length G y₀).toMultilinearMap.map_sum]
    refine Finset.sum_congr rfl fun ch _ ↦ ?_
    rw [(iteratedFDeriv ℝ c.length G y₀).toMultilinearMap.map_smul_univ]
    simp only [RingHom.id_apply]
    rw [Finset.prod_mul_distrib, ← Nat.cast_prod]; rfl

/-- **Faà-di-Bruno Expansion of the Explicit Runge–Kutta Increment**: for explicit `T` and `C^p`
vector field `G : E → E`, the `r`-th derivative (`r ≤ p`) at `0` of
`u ↦ ∑_i b_i • G (T.explicitStages G u y₀ i)` equals
`∑ τ : FaaTree (r + 1), (τ.slopeCoeff * T.faaTreeWeight τ) • τ.elemDiff G y₀`. -/
theorem iteratedDeriv_explicitIncrement_zero {T : ButcherTableau s} (hT : T.IsExplicit)
    {p : ℕ} {G : E → E} (hG : ContDiff ℝ p G) (y₀ : E) {r : ℕ} (hrp : r ≤ p) :
    iteratedDeriv r (fun u : ℝ ↦ ∑ i : Fin s, T.weights i • G (T.explicitStages G u y₀ i)) 0 =
      ∑ τ : FaaTree (r + 1), ((τ.slopeCoeff : ℝ) * T.faaTreeWeight τ) • τ.elemDiff G y₀ := by
  have hcd : ∀ i : Fin s, ContDiffAt ℝ r
      (fun u : ℝ ↦ T.weights i • G (T.explicitStages G u y₀ i)) 0 := fun i ↦
    (contDiff_const.smul
      ((hG.comp (T.contDiff_explicitStages_step hG y₀ i)).of_le (by exact_mod_cast hrp))).contDiffAt
  rw [iteratedDeriv_fun_sum fun i _ ↦ hcd i]
  simp_rw [iteratedDeriv_fun_const_smul_field,
    T.iteratedDeriv_explicitStageSlope_zero hT hG y₀ hrp, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [← Finset.sum_smul, faaTreeWeight_def, Finset.mul_sum]
  exact congrArg (· • τ.elemDiff G y₀) (Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- When `T.HasFaaButcherOrder p`, every derivative of order `r < p` at `0` of the explicit
increment matches `(r + 1)⁻¹ • ∑ τ : FaaTree (r + 1), τ.elemDiff G y₀`. -/
theorem iteratedDeriv_explicitIncrement_zero_of_hasFaaButcherOrder {T : ButcherTableau s}
    (hT : T.IsExplicit) {p : ℕ} (hord : T.HasFaaButcherOrder p) {G : E → E} (hG : ContDiff ℝ p G)
    (y₀ : E) {r : ℕ} (hr : r < p) :
    iteratedDeriv r (fun u : ℝ ↦ ∑ i : Fin s, T.weights i • G (T.explicitStages G u y₀ i)) 0 =
      (((r + 1 : ℕ) : ℝ))⁻¹ • ∑ τ : FaaTree (r + 1), τ.elemDiff G y₀ := by
  rw [T.iteratedDeriv_explicitIncrement_zero hT hG y₀ hr.le, Finset.smul_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  have htree := hord.2 (r + 1) (by omega) (by omega) τ
  have hdens : ((r + 1 : ℕ) : ℝ) * (τ.slopeCoeff : ℝ) = (τ.density : ℝ) := by
    exact_mod_cast FaaTree.succ_mul_slopeCoeff_eq_density τ
  have hsc_ne : (τ.slopeCoeff : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (FaaTree.slopeCoeff_pos τ).ne'
  have hr_ne : ((r + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
  congr 1; rw [htree, ← hdens]; field_simp [hsc_ne, hr_ne]

private lemma norm_le_of_hasDerivWithinAt_le {G G' : ℝ → E} {B : ℝ} {k : ℕ} {h : ℝ}
    (hh : 0 < h) (hG0 : G 0 = 0)
    (hG : ∀ u ∈ Set.Icc 0 h, HasDerivWithinAt G (G' u) (Set.Icc 0 h) u)
    (hbound : ∀ u ∈ Set.Icc 0 h, ‖G' u‖ ≤ B * ((h - u) ^ k / (k.factorial : ℝ))) :
    ‖G h‖ ≤ B / ((k + 1).factorial : ℝ) * h ^ (k + 1) := by
  let maj : ℝ → ℝ := fun s ↦ B * (h ^ (k + 1) - (h - s) ^ (k + 1)) / ((k + 1).factorial : ℝ)
  have hmaj : ∀ u, HasDerivAt maj (B * ((h - u) ^ k / (k.factorial : ℝ))) u := fun u ↦ by
    refine ((((hasDerivAt_const u (h ^ (k + 1))).sub
      (((hasDerivAt_id u).const_sub h).pow (k + 1))).const_mul B).div_const
      ((k + 1).factorial : ℝ)).congr_deriv ?_
    dsimp only [id]; rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    field_simp; ring
  have hle := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun u hu ↦ (hG u hu).continuousWithinAt)
    (fun u hu ↦ (hG u (Set.Ico_subset_Icc_self hu)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hu))
    (by simp [hG0, maj]) hmaj (fun u hu ↦ hbound u ⟨hu.1, hu.2.le⟩) ⟨hh.le, le_rfl⟩
  exact hle.trans_eq (by simp [maj, sub_self, zero_pow (Nat.succ_ne_zero k), div_mul_eq_mul_div])

private lemma hasDerivAt_sub_pow_div_factorial (h : ℝ) (k : ℕ) (u : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (h - s) ^ (k + 1) / ((k + 1).factorial : ℝ))
      (-((h - u) ^ k / (k.factorial : ℝ))) u := by
  refine ((((hasDerivAt_id u).const_sub h).pow (k + 1)).div_const
    ((k + 1).factorial : ℝ)).congr_deriv ?_
  dsimp only [id]; rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
  have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  field_simp

private lemma hasDerivAt_taylor_global (Ψ : ℝ → E) (h : ℝ) :
    ∀ (m : ℕ), ContDiff ℝ (m + 1) Ψ → ∀ u : ℝ,
      HasDerivAt (fun s ↦ ∑ r ∈ Finset.range (m + 1),
          ((h - s) ^ r / (r.factorial : ℝ)) • iteratedDeriv r Ψ s)
        (((h - u) ^ m / (m.factorial : ℝ)) • iteratedDeriv (m + 1) Ψ u) u
  | 0, hΨ, u => by
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, one_smul, iteratedDeriv_zero, iteratedDeriv_one]
    exact (hΨ.differentiable (by norm_num)).differentiableAt.hasDerivAt
  | m + 1, hΨ, u => by
    have ih := hasDerivAt_taylor_global Ψ h m (hΨ.of_le (by norm_cast; omega)) u
    have hder : HasDerivAt (iteratedDeriv (m + 1) Ψ) (iteratedDeriv (m + 2) Ψ u) u := by
      rw [iteratedDeriv_succ (n := m + 1)]
      exact (hΨ.differentiable_iteratedDeriv (m + 1) (by norm_cast; omega) u).hasDerivAt
    have hsum_fn : (fun s ↦ ∑ r ∈ Finset.range (m + 2),
          ((h - s) ^ r / (r.factorial : ℝ)) • iteratedDeriv r Ψ s) =
        fun s ↦ (∑ r ∈ Finset.range (m + 1),
          ((h - s) ^ r / (r.factorial : ℝ)) • iteratedDeriv r Ψ s) +
          ((h - s) ^ (m + 1) / ((m + 1).factorial : ℝ)) • iteratedDeriv (m + 1) Ψ s := by
      ext s; exact Finset.sum_range_succ _ (m + 1)
    rw [hsum_fn]
    exact (ih.add ((hasDerivAt_sub_pow_div_factorial h m u).smul hder)).congr_deriv
      (by rw [neg_smul]; abel)

private lemma norm_global_taylor_remainder_le {Ψ : ℝ → E} {h M : ℝ} {p : ℕ}
    (hp : 1 ≤ p) (hh : 0 < h) (hΨ : ContDiff ℝ p Ψ)
    (hM : ∀ u ∈ Set.Icc 0 h, ‖iteratedDeriv p Ψ u‖ ≤ M) :
    ‖h • Ψ h - ∑ r ∈ Finset.range p,
        (h ^ (r + 1) / (r.factorial : ℝ)) • iteratedDeriv r Ψ 0‖ ≤
      M / (p.factorial : ℝ) * h ^ (p + 1) := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0) with ⟨m, rfl⟩
  let Q : ℝ → E := fun s ↦ ∑ r ∈ Finset.range (m + 1),
    ((h - s) ^ r / (r.factorial : ℝ)) • iteratedDeriv r Ψ s
  have hQh : Q h = Ψ h := by
    dsimp only [Q]; rw [Finset.sum_eq_single 0]
    · simp
    · intro r _ hr0; simp [sub_self, zero_pow hr0]
    · simp
  have hQ_bound := norm_le_of_hasDerivWithinAt_le (G := fun s ↦ Q s - Q 0) (B := M) (k := m) hh
    (sub_self _)
    (fun u _ ↦ ((hasDerivAt_taylor_global Ψ h m hΨ u).sub_const (Q 0)).hasDerivWithinAt)
    fun u hu ↦ by
      have hc : 0 ≤ (h - u) ^ m / (m.factorial : ℝ) :=
        div_nonneg (pow_nonneg (sub_nonneg.mpr hu.2) m) (Nat.cast_nonneg _)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc, mul_comm M]
      exact mul_le_mul_of_nonneg_left (hM u hu) hc
  rw [hQh] at hQ_bound
  have hmul : h • (Ψ h - Q 0) = h • Ψ h - ∑ r ∈ Finset.range (m + 1),
      (h ^ (r + 1) / (r.factorial : ℝ)) • iteratedDeriv r Ψ 0 := by
    rw [smul_sub]; congr 1; dsimp only [Q]; rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [sub_zero, smul_smul, ← mul_div_assoc, pow_succ']
  rw [← hmul, norm_smul, Real.norm_eq_abs, abs_of_pos hh]
  exact (mul_le_mul_of_nonneg_left hQ_bound hh.le).trans_eq (by rw [pow_succ _ (m + 1)]; ring)

private lemma hasDerivWithinAt_ode_taylor {γ Ξ : ℝ → E} {h : ℝ} (hh : 0 < h)
    (hγ_ode : ∀ u ∈ Set.Icc 0 h, HasDerivWithinAt γ (Ξ u) (Set.Icc 0 h) u) :
    ∀ (k : ℕ), ContDiffOn ℝ k Ξ (Set.Icc 0 h) → ∀ u ∈ Set.Icc 0 h,
      HasDerivWithinAt
        (fun s ↦ γ s + ∑ r ∈ Finset.range k,
          ((h - s) ^ (r + 1) / ((r + 1).factorial : ℝ)) • iteratedDerivWithin r Ξ (Set.Icc 0 h) s)
        (((h - u) ^ k / (k.factorial : ℝ)) • iteratedDerivWithin k Ξ (Set.Icc 0 h) u)
        (Set.Icc 0 h) u
  | 0, _, u, hu => by simpa using hγ_ode u hu
  | k + 1, hΞ, u, hu => by
    have ih := hasDerivWithinAt_ode_taylor hh hγ_ode k (hΞ.of_le (by norm_cast; omega)) u hu
    have hder : HasDerivWithinAt (iteratedDerivWithin k Ξ (Set.Icc 0 h))
        (iteratedDerivWithin (k + 1) Ξ (Set.Icc 0 h) u) (Set.Icc 0 h) u := by
      rw [iteratedDerivWithin_succ]
      exact (hΞ.differentiableOn_iteratedDerivWithin (by norm_cast; omega)
        (uniqueDiffOn_Icc hh) u hu).hasDerivWithinAt
    have hsum_fn : (fun s ↦ γ s + ∑ r ∈ Finset.range (k + 1),
          ((h - s) ^ (r + 1) / ((r + 1).factorial : ℝ)) • iteratedDerivWithin r Ξ (Set.Icc 0 h) s) =
        fun s ↦ (γ s + ∑ r ∈ Finset.range k,
          ((h - s) ^ (r + 1) / ((r + 1).factorial : ℝ)) • iteratedDerivWithin r Ξ (Set.Icc 0 h) s) +
          ((h - s) ^ (k + 1) / ((k + 1).factorial : ℝ)) •
            iteratedDerivWithin k Ξ (Set.Icc 0 h) s := by
      ext s; rw [Finset.sum_range_succ, add_assoc]
    rw [hsum_fn]
    exact (ih.add ((hasDerivAt_sub_pow_div_factorial h k u).hasDerivWithinAt.smul
      hder)).congr_deriv (by rw [neg_smul]; abel)

private lemma norm_ode_taylor_remainder_le {γ Ξ : ℝ → E} {h M : ℝ} (p : ℕ)
    (hh : 0 < h) (hΞ : ContDiffOn ℝ p Ξ (Set.Icc 0 h))
    (hγ_ode : ∀ u ∈ Set.Icc 0 h, HasDerivWithinAt γ (Ξ u) (Set.Icc 0 h) u)
    (hM : ∀ u ∈ Set.Icc 0 h, ‖iteratedDerivWithin p Ξ (Set.Icc 0 h) u‖ ≤ M) :
    ‖γ h - (γ 0 + ∑ r ∈ Finset.range p,
        (h ^ (r + 1) / ((r + 1).factorial : ℝ)) • iteratedDerivWithin r Ξ (Set.Icc 0 h) 0)‖ ≤
      M / ((p + 1).factorial : ℝ) * h ^ (p + 1) := by
  let P : ℝ → E := fun s ↦ γ s + ∑ r ∈ Finset.range p,
    ((h - s) ^ (r + 1) / ((r + 1).factorial : ℝ)) • iteratedDerivWithin r Ξ (Set.Icc 0 h) s
  have hP_bound := norm_le_of_hasDerivWithinAt_le (G := fun s ↦ P s - P 0) (B := M) (k := p) hh
    (sub_self _) (fun u hu ↦ (hasDerivWithinAt_ode_taylor hh hγ_ode p hΞ u hu).sub_const (P 0))
    fun u hu ↦ by
      have hc : 0 ≤ (h - u) ^ p / (p.factorial : ℝ) :=
        div_nonneg (pow_nonneg (sub_nonneg.mpr hu.2) p) (Nat.cast_nonneg _)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc, mul_comm M]
      exact mul_le_mul_of_nonneg_left (hM u hu) hc
  have hPh : P h = γ h := by simp [P, sub_self]
  have hP0 : P 0 = γ 0 + ∑ r ∈ Finset.range p,
      (h ^ (r + 1) / ((r + 1).factorial : ℝ)) • iteratedDerivWithin r Ξ (Set.Icc 0 h) 0 := by
    simp [P]
  rwa [hPh, hP0] at hP_bound

/-- **Trajectory Hairer–Nørsett–Wanner Local Truncation Error Bound**: if `T` is explicit and
satisfies `T.HasFaaButcherOrder p` (`1 ≤ p`), `G : E → E` is `C^p`, and `γ` is a `C^p` solution of
`γ' = G ∘ γ` on `[0, h]` (`0 < h`), then
`‖T.explicitStep G h (γ 0) - γ h‖ ≤ (M_num / p! + M_exact / (p + 1)!) * h ^ (p + 1)`. -/
theorem norm_explicitStep_local_error_le {T : ButcherTableau s} (hT : T.IsExplicit)
    {p : ℕ} (hord : T.HasFaaButcherOrder p) (hp : 1 ≤ p) {G : E → E} (hG : ContDiff ℝ p G)
    {γ : ℝ → E} {h M_num M_exact : ℝ} (hh : 0 < h)
    (hγ_cd : ContDiffOn ℝ p γ (Set.Icc 0 h))
    (hγ_ode : ∀ τ ∈ Set.Icc 0 h, HasDerivWithinAt γ (G (γ τ)) (Set.Icc 0 h) τ)
    (hM_num : ∀ u ∈ Set.Icc 0 h,
      ‖iteratedDeriv p
        (fun u' ↦ ∑ i : Fin s, T.weights i • G (T.explicitStages G u' (γ 0) i)) u‖ ≤ M_num)
    (hM_exact : ∀ τ ∈ Set.Icc 0 h,
      ‖∑ t : FaaTree (p + 1), t.elemDiff G (γ τ)‖ ≤ M_exact) :
    ‖T.explicitStep G h (γ 0) - γ h‖ ≤
      (M_num / (p.factorial : ℝ) + M_exact / ((p + 1).factorial : ℝ)) * h ^ (p + 1) := by
  -- Step 1: Bound the numerical and exact backward Taylor remainders separately.
  let Ψ : ℝ → E := fun u ↦ ∑ i : Fin s, T.weights i • G (T.explicitStages G u (γ 0) i)
  let Ξ : ℝ → E := G ∘ γ
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 h := ⟨le_rfl, hh.le⟩
  have hΨ_cd : ContDiff ℝ p Ψ := ContDiff.sum fun i _ ↦
    contDiff_const.smul (hG.comp (T.contDiff_explicitStages_step hG (γ 0) i))
  have hΞ_cd : ContDiffOn ℝ p Ξ (Set.Icc 0 h) := hG.comp_contDiffOn hγ_cd
  have hnum := norm_global_taylor_remainder_le (Ψ := Ψ) hp hh hΨ_cd hM_num
  have hexact := norm_ode_taylor_remainder_le (γ := γ) (Ξ := Ξ) p hh hΞ_cd hγ_ode fun τ hτ ↦ by
    rw [ODE.iteratedDerivWithin_comp_eq_sum_elemDiff hG hγ_cd (uniqueDiffOn_Icc hh) hγ_ode
      le_rfl τ hτ]
    exact hM_exact τ hτ
  -- Step 2: Cancel matching Taylor terms up to order p - 1 using Butcher order conditions.
  have hjet : (∑ r ∈ Finset.range p,
        (h ^ (r + 1) / (r.factorial : ℝ)) • iteratedDeriv r Ψ 0) =
      ∑ r ∈ Finset.range p,
        (h ^ (r + 1) / ((r + 1).factorial : ℝ)) • iteratedDerivWithin r Ξ (Set.Icc 0 h) 0 := by
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrp : r < p := Finset.mem_range.mp hr
    rw [T.iteratedDeriv_explicitIncrement_zero_of_hasFaaButcherOrder hT hord hG (γ 0) hrp,
      ODE.iteratedDerivWithin_comp_eq_sum_elemDiff hG hγ_cd (uniqueDiffOn_Icc hh) hγ_ode
        hrp.le 0 h0_mem, smul_smul]
    congr 1; rw [Nat.factorial_succ, Nat.cast_mul]; ring
  have hsplit : T.explicitStep G h (γ 0) - γ h =
      (h • Ψ h - ∑ r ∈ Finset.range p,
        (h ^ (r + 1) / (r.factorial : ℝ)) • iteratedDeriv r Ψ 0) -
      (γ h - (γ 0 + ∑ r ∈ Finset.range p,
        (h ^ (r + 1) / ((r + 1).factorial : ℝ)) • iteratedDerivWithin r Ξ (Set.Icc 0 h) 0)) := by
    rw [T.explicitStep_eq_add_smul, hjet]; abel
  rw [hsplit]
  exact ((norm_sub_le _ _).trans (add_le_add hnum hexact)).trans_eq (by ring)

private noncomputable def elemDiffMajorant {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (G : F → F) : ∀ {q : ℕ}, FaaTree q → F → ℝ
  | _, .mk c ch, y =>
    ‖iteratedFDeriv ℝ c.length G y‖ * ∏ j : Fin c.length, elemDiffMajorant G (ch j) y

private lemma norm_elemDiff_le_majorant {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (G : F → F) : ∀ {q : ℕ} (τ : FaaTree q) (y : F), ‖τ.elemDiff G y‖ ≤ elemDiffMajorant G τ y
  | _, .mk c ch, y => by
    rw [FaaTree.elemDiff_mk, elemDiffMajorant]
    refine (ContinuousMultilinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    gcongr with j; exact norm_elemDiff_le_majorant G (ch j) y

private lemma continuous_elemDiffMajorant {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {p : ℕ} {G : F → F} (hG : ContDiff ℝ p G) :
    ∀ {q : ℕ} (τ : FaaTree q), q ≤ p + 1 → Continuous (elemDiffMajorant G τ)
  | _, .mk c ch, hq => by
    have hcl : c.length ≤ p := c.length_le.trans (Nat.le_of_succ_le_succ hq)
    have h1 : Continuous fun y : F ↦ ‖iteratedFDeriv ℝ c.length G y‖ :=
      (hG.continuous_iteratedFDeriv (by exact_mod_cast hcl)).norm
    have h2 : Continuous fun y : F ↦ ∏ j : Fin c.length, elemDiffMajorant G (ch j) y := by
      have _ : ∀ j : Fin c.length, Continuous (elemDiffMajorant G (ch j)) := fun j ↦
        continuous_elemDiffMajorant hG (ch j) ((c.partSize_le j).trans (by omega))
      fun_prop
    exact h1.mul h2

private lemma norm_iteratedDeriv_fst_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {p : ℕ} {Φ : ℝ × F → F} (hΦ : ContDiff ℝ p Φ) (u : ℝ) (y₀ : F) :
    ‖iteratedDeriv p (fun u' : ℝ ↦ Φ (u', y₀)) u‖ ≤ ‖iteratedFDeriv ℝ p Φ (u, y₀)‖ := by
  let L : ℝ →L[ℝ] ℝ × F := ContinuousLinearMap.inl ℝ ℝ F
  have hcomp : (fun u' : ℝ ↦ Φ (u', y₀)) = (fun w : ℝ × F ↦ Φ ((0, y₀) + w)) ∘ L := by
    ext u'; simp [L]
  have hshift_cd : ContDiff ℝ p (fun w : ℝ × F ↦ Φ ((0, y₀) + w)) :=
    hΦ.comp (contDiff_const.add contDiff_id)
  rw [iteratedDeriv_eq_iteratedFDeriv, hcomp, L.iteratedFDeriv_comp_right hshift_cd u le_rfl,
    ContinuousMultilinearMap.compContinuousLinearMap_apply, iteratedFDeriv_comp_add_left]
  have hpt : ((0 : ℝ), y₀) + L u = (u, y₀) := by simp [L]
  have hnorm1 : ‖L 1‖ = 1 := by simp [L, Prod.norm_def]
  rw [hpt]; exact (ContinuousMultilinearMap.le_opNorm _ _).trans_eq (by simp [hnorm1])

private lemma exists_compact_local_error_bound {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {T : ButcherTableau s} (hT : T.IsExplicit) {p : ℕ}
    (hord : T.HasFaaButcherOrder p) (hp : 1 ≤ p) {G : F → F} (hG : ContDiff ℝ p G)
    {h₀ : ℝ} (hh₀ : 0 < h₀) {K_init K_orb : Set F}
    (hKi_comp : IsCompact K_init) (hKi_ne : K_init.Nonempty)
    (hKo_comp : IsCompact K_orb) (hKo_ne : K_orb.Nonempty) :
    ∃ C_L > 0, ∀ {h : ℝ}, h ∈ Set.Ioc 0 h₀ → ∀ {γ : ℝ → F},
      γ 0 ∈ K_init → Set.MapsTo γ (Set.Icc 0 h) K_orb → ContDiffOn ℝ p γ (Set.Icc 0 h) →
      (∀ τ ∈ Set.Icc 0 h, HasDerivWithinAt γ (G (γ τ)) (Set.Icc 0 h) τ) →
      ‖T.explicitStep G h (γ 0) - γ h‖ ≤ C_L * h ^ (p + 1) := by
  let Φ_inc : ℝ × F → F := fun uy ↦ ∑ i : Fin s, T.weights i • G (T.explicitStages G uy.1 uy.2 i)
  have hΦ_cd : ContDiff ℝ p Φ_inc := ContDiff.sum fun i _ ↦
    contDiff_const.smul (hG.comp (T.contDiff_explicitStages_uncurry hG i))
  have hIcc_ne : (Set.Icc (0 : ℝ) h₀).Nonempty := ⟨0, le_rfl, hh₀.le⟩
  obtain ⟨uy_max, _, hmax_num⟩ := (isCompact_Icc.prod hKi_comp).exists_isMaxOn
    (hIcc_ne.prod hKi_ne) (hΦ_cd.continuous_iteratedFDeriv le_rfl).norm.continuousOn
  let M_num : ℝ := ‖iteratedFDeriv ℝ p Φ_inc uy_max‖
  let maj : F → ℝ := fun y ↦ ∑ τ : FaaTree (p + 1), elemDiffMajorant G τ y
  have hmaj_cont : Continuous maj := by
    have _ : ∀ τ : FaaTree (p + 1), Continuous (elemDiffMajorant G τ) :=
      fun τ ↦ continuous_elemDiffMajorant hG τ le_rfl
    fun_prop
  obtain ⟨y_max, _, hmax_exact⟩ := hKo_comp.exists_isMaxOn hKo_ne hmaj_cont.continuousOn
  let M_exact : ℝ := max 0 (maj y_max)
  let C_L : ℝ := M_num / (p.factorial : ℝ) + M_exact / ((p + 1).factorial : ℝ) + 1
  have hCL_pos : 0 < C_L := by
    dsimp only [C_L, M_num, M_exact]
    positivity
  refine ⟨C_L, hCL_pos, fun {h} hh {γ} hγ0 hγ_orb hγ_cd hγ_ode ↦ ?_⟩
  have herr := T.norm_explicitStep_local_error_le hT hord hp hG hh.1 hγ_cd hγ_ode
    (M_num := M_num) (M_exact := M_exact)
    (fun u hu ↦ (norm_iteratedDeriv_fst_le hΦ_cd u (γ 0)).trans
      (isMaxOn_iff.mp hmax_num (u, γ 0) ⟨⟨hu.1, hu.2.trans hh.2⟩, hγ0⟩))
    (fun τ hτ ↦ (norm_sum_le _ _).trans
      ((Finset.sum_le_sum fun t _ ↦ norm_elemDiff_le_majorant G t (γ τ)).trans
        ((isMaxOn_iff.mp hmax_exact (γ τ) (hγ_orb hτ)).trans (le_max_right _ _))))
  refine herr.trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hh.1.le (p + 1)))
  dsimp only [C_L]; linarith

/-- **Autonomous Hairer–Nørsett–Wanner General-Order Local Truncation Error Theorem**: on a proper
Banach space `E`, if `T` is explicit and satisfies `T.HasFaaButcherOrder p` (`1 ≤ p`),
`v : E → E` is globally Lipschitz and `C^p`, `0 < h₀`, and `0 ≤ R`, then there exists `C_L > 0`
such that `‖T.explicitStep v h z₀ - TauCeti.flowOfLipschitz v hv h z₀‖ ≤ C_L * h ^ (p + 1)`
uniformly for all `h ∈ (0, h₀]` and `z₀ ∈ closedBall 0 R`. -/
theorem exists_explicitStep_sub_flowOfLipschitz_le [CompleteSpace E] [ProperSpace E]
    {T : ButcherTableau s} (hT : T.IsExplicit) {p : ℕ} (hord : T.HasFaaButcherOrder p)
    (hp : 1 ≤ p) {v : E → E} {K : ℝ≥0} (hv : LipschitzWith K v) (hv_cd : ContDiff ℝ p v)
    {h₀ R : ℝ} (hh₀ : 0 < h₀) (hR : 0 ≤ R) :
    ∃ C_L > 0, ∀ h ∈ Set.Ioc 0 h₀, ∀ z₀ ∈ Metric.closedBall (0 : E) R,
      ‖T.explicitStep v h z₀ - TauCeti.flowOfLipschitz v hv h z₀‖ ≤ C_L * h ^ (p + 1) := by
  let K_init : Set E := Metric.closedBall (0 : E) R
  have hKi_comp : IsCompact K_init := isCompact_closedBall 0 R
  have hKi_ne : K_init.Nonempty := ⟨0, Metric.mem_closedBall_self hR⟩
  have hIcc_ne : (Set.Icc (0 : ℝ) h₀).Nonempty := ⟨0, le_rfl, hh₀.le⟩
  let K_orb : Set E :=
    (Function.uncurry (TauCeti.flowOfLipschitz v hv)) '' (Set.Icc 0 h₀ ×ˢ K_init)
  have hKo_comp : IsCompact K_orb := (isCompact_Icc.prod hKi_comp).image
    ((TauCeti.flowOfLipschitz v hv).continuous continuous_fst continuous_snd)
  obtain ⟨C_L, hCL_pos, hbound⟩ := T.exists_compact_local_error_bound hT hord hp hv_cd hh₀
    hKi_comp hKi_ne hKo_comp ((hIcc_ne.prod hKi_ne).image _)
  refine ⟨C_L, hCL_pos, fun h hh z₀ hz₀ ↦ ?_⟩
  let γ : ℝ → E := fun τ ↦ TauCeti.flowOfLipschitz v hv τ z₀
  have hγ0 : γ 0 = z₀ := Flow.map_zero_apply _ z₀
  have hγ_ode : ∀ τ ∈ Set.Icc 0 h, HasDerivWithinAt γ (v (γ τ)) (Set.Icc 0 h) τ :=
    fun τ _ ↦ (TauCeti.hasDerivAt_flowOfLipschitz hv z₀ τ).hasDerivWithinAt
  have huncurry : ContDiffOn ℝ ((p : ℕ∞) : WithTop ℕ∞) (Function.uncurry fun _ : ℝ ↦ v)
      (Set.Icc 0 h ×ˢ (Set.univ : Set E)) := (hv_cd.comp contDiff_snd).contDiffOn
  have hγ_cd : ContDiffOn ℝ p γ (Set.Icc 0 h) :=
    ODE.contDiffOn_enat_Icc_of_hasDerivWithinAt (n := (p : ℕ∞)) huncurry hγ_ode
      (Set.mapsTo_univ _ _)
  have herr := hbound (γ := γ) hh (by rw [hγ0]; exact hz₀)
    (fun τ hτ ↦ ⟨(τ, z₀), ⟨⟨hτ.1, hτ.2.trans hh.2⟩, hz₀⟩, rfl⟩) hγ_cd hγ_ode
  rwa [hγ0] at herr

/-- **Non-Autonomous Hairer–Nørsett–Wanner General-Order Local Truncation Error Theorem**: on a
proper Banach space `E`, if `T` is explicit and satisfies `T.HasFaaButcherOrder p` (`1 ≤ p`),
`hF : ODE.IsBoundedLipschitzNonauto F T_end L B`, `Function.uncurry F` is `C^p`, `0 < h₀`, and
`0 ≤ R`, then there exists `C_L > 0` such that for all `t₀ ∈ [0, T_end]`, `h ∈ (0, h₀]` with
`t₀ + h ≤ T_end`, and `z₀ ∈ closedBall 0 R`,
`‖T.explicitStepNonauto F t₀ h z₀ - ODE.nonautoFlow F hF t₀ (t₀ + h) z₀‖ ≤ C_L * h ^ (p + 1)`. -/
theorem exists_explicitStepNonauto_sub_nonautoFlow_le [CompleteSpace E] [ProperSpace E]
    {T : ButcherTableau s} (hT : T.IsExplicit) {p : ℕ} (hord : T.HasFaaButcherOrder p)
    (hp : 1 ≤ p) {F : ℝ → E → E} {T_end L B h₀ R : ℝ}
    (hF : ODE.IsBoundedLipschitzNonauto F T_end L B)
    (hF_cd : ContDiff ℝ p (Function.uncurry F)) (hh₀ : 0 < h₀) (hR : 0 ≤ R) :
    ∃ C_L > 0, ∀ t₀ ∈ Set.Icc 0 T_end, ∀ h ∈ Set.Ioc 0 h₀, t₀ + h ≤ T_end →
      ∀ z₀ ∈ Metric.closedBall (0 : E) R,
        ‖T.explicitStepNonauto F t₀ h z₀ - ODE.nonautoFlow F hF t₀ (t₀ + h) z₀‖ ≤
          C_L * h ^ (p + 1) := by
  -- Step 1: Autonomize F on ℝ × E and obtain a uniform local error constant on compact balls.
  let F_aut : ℝ × E → ℝ × E := fun tx ↦ (1, F tx.1 tx.2)
  have hF_aut_cd : ContDiff ℝ p F_aut := contDiff_const.prodMk hF_cd
  have hRBT : 0 ≤ R + B * T_end := add_nonneg hR (mul_nonneg hF.2.2.1 hF.1)
  let K_orb : Set (ℝ × E) := Set.Icc 0 T_end ×ˢ Metric.closedBall (0 : E) (R + B * T_end)
  obtain ⟨C_L, hCL_pos, hbound⟩ := T.exists_compact_local_error_bound hT hord hp hF_aut_cd hh₀
    (isCompact_Icc.prod (isCompact_closedBall 0 R))
    ⟨(0, 0), ⟨le_rfl, hF.1⟩, Metric.mem_closedBall_self hR⟩
    (isCompact_Icc.prod (isCompact_closedBall 0 (R + B * T_end)))
    ⟨(0, 0), ⟨le_rfl, hF.1⟩, Metric.mem_closedBall_self hRBT⟩
  -- Step 2: Lift the non-autonomous flow curve and project the autonomized step error.
  refine ⟨C_L, hCL_pos, fun t₀ ht₀ h hh hth z₀ hz₀ ↦ ?_⟩
  let γ : ℝ → ℝ × E := fun τ ↦ (t₀ + τ, ODE.nonautoFlow F hF t₀ (t₀ + τ) z₀)
  have hγ0 : γ 0 = (t₀, z₀) := by simp [γ, ODE.nonautoFlow_self hF ht₀ z₀]
  have hmaps : Set.MapsTo (fun τ : ℝ ↦ t₀ + τ) (Set.Icc 0 h) (Set.Icc 0 T_end) :=
    fun τ hτ ↦ ⟨by linarith [ht₀.1, hτ.1], by linarith [hτ.2, hth]⟩
  have hγ_ode : ∀ τ ∈ Set.Icc 0 h, HasDerivWithinAt γ (F_aut (γ τ)) (Set.Icc 0 h) τ :=
    fun τ hτ ↦ by
      have hshift : HasDerivWithinAt (fun s : ℝ ↦ t₀ + s) 1 (Set.Icc 0 h) τ :=
        (hasDerivWithinAt_id τ (Set.Icc 0 h)).const_add t₀
      exact hshift.prodMk (((ODE.hasDerivWithinAt_nonautoFlow hF ht₀ (hmaps hτ) z₀).scomp τ
        hshift hmaps).congr_deriv (one_smul ℝ _))
  have huncurry : ContDiffOn ℝ ((p : ℕ∞) : WithTop ℕ∞) (Function.uncurry fun _ : ℝ ↦ F_aut)
      (Set.Icc 0 h ×ˢ (Set.univ : Set (ℝ × E))) := (hF_aut_cd.comp contDiff_snd).contDiffOn
  have hγ_cd : ContDiffOn ℝ p γ (Set.Icc 0 h) :=
    ODE.contDiffOn_enat_Icc_of_hasDerivWithinAt (n := (p : ℕ∞)) huncurry hγ_ode
      (Set.mapsTo_univ _ _)
  have hγ_orb : Set.MapsTo γ (Set.Icc 0 h) K_orb := fun τ hτ ↦ by
    have htτ : t₀ + τ ∈ Set.Icc 0 T_end := hmaps hτ
    have hz₀_le : ‖z₀‖ ≤ R := by simpa [dist_zero_right] using hz₀
    have hb := ODE.norm_nonautoFlow_le hF ht₀ htτ z₀
    have habs : |(t₀ + τ) - t₀| = τ := by rw [add_sub_cancel_left, abs_of_nonneg hτ.1]
    rw [habs] at hb
    have hτT : τ ≤ T_end := by linarith [ht₀.1, hτ.2, hth]
    have hBτ : B * τ ≤ B * T_end := mul_le_mul_of_nonneg_left hτT hF.2.2.1
    exact ⟨htτ, by simpa [γ, dist_zero_right] using (by linarith :
      ‖ODE.nonautoFlow F hF t₀ (t₀ + τ) z₀‖ ≤ R + B * T_end)⟩
  have herr := hbound (γ := γ) hh (by rw [hγ0]; exact ⟨ht₀, hz₀⟩) hγ_orb hγ_cd hγ_ode
  rw [hγ0, T.explicitStep_autonomize hT hord.isNodeConsistent (hord.isOrderOne hp) F t₀ h z₀]
    at herr
  exact (norm_snd_le (((t₀ + h, T.explicitStepNonauto F t₀ h z₀) : ℝ × E) - γ h)).trans herr
end GeneralOrderError
end ButcherTableau
