/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.AugmentedLagrangian.ConsensusState

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Diagonal-Metric Consensus ADMM Step and One-Step Variational Inequalities

Weighted augmented Lagrangian decomposition, diagonal-metric consensus ADMM update equations,
first-order subgradient optimality for general (possibly nonsmooth) convex objectives, exact
one-step metric variational inequality, cross-term nonpositivity, and Fejér descent over finite
worker and coordinate index types `(J D : Type*)`, proved under standard Lean axioms.

## Main declarations

- **Weighted augmented Lagrangian and subproblem objectives**:
  `Optimization.ConsensusADMM.weightedAugLag`,
  `Optimization.ConsensusADMM.weightedAugLag_eq_completed_square`,
  `Optimization.ConsensusADMM.uSubproblemObj`,
  `Optimization.ConsensusADMM.vSubproblemObj`,
  `Optimization.ConsensusADMM.IsConsensusADMMStep`,
  `Optimization.ConsensusADMM.hatLam`,
  `Optimization.ConsensusADMM.tildeState`.
- **Subgradient optimality, one-step variational inequality, and Fejér descent**:
  `Optimization.ConsensusADMM.IsConsensusADMMStep.u_subgrad`,
  `Optimization.ConsensusADMM.IsConsensusADMMStep.v_subgrad`,
  `Optimization.ConsensusADMM.IsConsensusADMMStep.one_step_vi`,
  `Optimization.ConsensusADMM.IsConsensusADMMStep.one_step_vi_le`,
  `Optimization.ConsensusADMM.IsConsensusADMMStep.cross_term_nonpos`,
  `Optimization.ConsensusADMM.IsConsensusADMMStep.step_diff_le_metric_sub`.

## References

* Jianping Ye, Caleb Wan, Samy Wu Fung, *Adaptive Uncertainty-Weighted ADMM for Distributed
  Optimization*, arXiv:2109.01089 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset

namespace Optimization.ConsensusADMM

section AuxState

variable {J D : Type*}

/-- Auxiliary dual multiplier `λ̂⁺_j = λ_j + W_j (v - u⁺_j)` associated with a step `yPrev → yCur`
under weights `w`. -/
def hatLam (w : J → D → ℝ) (yPrev yCur : State J D) : J → D → ℝ :=
  fun j d ↦ yPrev.lam j d + w j d * (yPrev.v d - yCur.u j d)

theorem hatLam_def (w : J → D → ℝ) (yPrev yCur : State J D) :
    hatLam w yPrev yCur = fun j d ↦ yPrev.lam j d + w j d * (yPrev.v d - yCur.u j d) := by rfl

@[simp, grind =] theorem hatLam_apply (w : J → D → ℝ) (yPrev yCur : State J D) (j : J) (d : D) :
    hatLam w yPrev yCur j d = yPrev.lam j d + w j d * (yPrev.v d - yCur.u j d) := by rfl

/-- Auxiliary state `ỹ⁺ = (u⁺; v⁺; λ̂⁺)` used in the variational-inequality convergence analysis. -/
def tildeState (w : J → D → ℝ) (yPrev yCur : State J D) : State J D where
  u := yCur.u
  v := yCur.v
  lam := hatLam w yPrev yCur

theorem tildeState_def (w : J → D → ℝ) (yPrev yCur : State J D) :
    tildeState w yPrev yCur = ⟨yCur.u, yCur.v, hatLam w yPrev yCur⟩ := by rfl

@[simp, grind =] theorem tildeState_u (w : J → D → ℝ) (yPrev yCur : State J D) :
    (tildeState w yPrev yCur).u = yCur.u := by rfl

@[simp, grind =] theorem tildeState_v (w : J → D → ℝ) (yPrev yCur : State J D) :
    (tildeState w yPrev yCur).v = yCur.v := by rfl

@[simp, grind =] theorem tildeState_lam (w : J → D → ℝ) (yPrev yCur : State J D) :
    (tildeState w yPrev yCur).lam = hatLam w yPrev yCur := by rfl

end AuxState

section CoordFintype

variable {D : Type*} [Fintype D]

/-- Local augmented-Lagrangian `u_j`-subproblem objective
`f_j(u) + (1/2) ∑_d w_{j,d} (v_d - u_d + λ_{j,d} / w_{j,d})²`. -/
def uSubproblemObj (f_j : (D → ℝ) → ℝ) (w_j v lam_j : D → ℝ) (u : D → ℝ) : ℝ :=
  f_j u + (1 / 2 : ℝ) * ∑ d : D, w_j d * (v d - u d + lam_j d / w_j d) ^ 2

theorem uSubproblemObj_def (f_j : (D → ℝ) → ℝ) (w_j v lam_j u : D → ℝ) :
    uSubproblemObj f_j w_j v lam_j u =
      f_j u + (1 / 2 : ℝ) * ∑ d : D, w_j d * (v d - u d + lam_j d / w_j d) ^ 2 := by rfl

/-- First-order subgradient inequality `h(x₀) - h(x) + ∑_d (x₀ d - x d) (a d * x₀ d + b d) ≤ 0`
for a global minimizer `x₀` of a convex function `h` perturbed by a separable quadratic. -/
private lemma convex_quad_min_subgrad {h : (D → ℝ) → ℝ} (hh : ConvexOn ℝ Set.univ h)
    {a b x₀ : D → ℝ}
    (hmin : IsMinOn (fun x ↦ h x + (1 / 2 : ℝ) * ∑ d : D, a d * (x d) ^ 2 +
      ∑ d : D, b d * x d) Set.univ x₀) (x : D → ℝ) :
    h x₀ - h x + ∑ d : D, (x₀ d - x d) * (a d * x₀ d + b d) ≤ 0 := by
  set Diff : ℝ := h x₀ - h x + ∑ d : D, (x₀ d - x d) * (a d * x₀ d + b d)
  set Quad : ℝ := (1 / 2 : ℝ) * ∑ d : D, a d * (x d - x₀ d) ^ 2
  have hstep : ∀ t : ℝ, 0 < t → t ≤ 1 → Diff ≤ t * Quad := by
    intro t ht0 ht1
    let xt : D → ℝ := (1 - t) • x₀ + t • x
    have hopt : h x₀ + (1 / 2 : ℝ) * ∑ d : D, a d * (x₀ d) ^ 2 + ∑ d : D, b d * x₀ d ≤
        h xt + (1 / 2 : ℝ) * ∑ d : D, a d * (xt d) ^ 2 + ∑ d : D, b d * xt d :=
      hmin (Set.mem_univ xt)
    have hconv : h xt ≤ (1 - t) * h x₀ + t * h x :=
      hh.2 (Set.mem_univ x₀) (Set.mem_univ x) (sub_nonneg.mpr ht1) ht0.le (sub_add_cancel 1 t)
    have hquad :
        ((1 / 2 : ℝ) * ∑ d : D, a d * (xt d) ^ 2 + ∑ d : D, b d * xt d) -
        ((1 / 2 : ℝ) * ∑ d : D, a d * (x₀ d) ^ 2 + ∑ d : D, b d * x₀ d) =
        t * (∑ d : D, (x d - x₀ d) * (a d * x₀ d + b d)) + t ^ 2 * Quad := by
      have hcoord : ∀ d : D,
          (1 / 2 : ℝ) * (a d * (xt d) ^ 2) + b d * xt d -
            ((1 / 2 : ℝ) * (a d * (x₀ d) ^ 2) + b d * x₀ d) =
          t * ((x d - x₀ d) * (a d * x₀ d + b d)) +
            t ^ 2 * ((1 / 2 : ℝ) * (a d * (x d - x₀ d) ^ 2)) := by
        intro d
        have hxt : xt d = x₀ d + t * (x d - x₀ d) := by
          simp only [xt, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [hxt]; ring
      calc ((1 / 2 : ℝ) * ∑ d : D, a d * (xt d) ^ 2 + ∑ d : D, b d * xt d) -
            ((1 / 2 : ℝ) * ∑ d : D, a d * (x₀ d) ^ 2 + ∑ d : D, b d * x₀ d)
          = ∑ d : D, ((1 / 2 : ℝ) * (a d * (xt d) ^ 2) + b d * xt d -
              ((1 / 2 : ℝ) * (a d * (x₀ d) ^ 2) + b d * x₀ d)) := by
            simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        _ = ∑ d : D, (t * ((x d - x₀ d) * (a d * x₀ d + b d)) +
              t ^ 2 * ((1 / 2 : ℝ) * (a d * (x d - x₀ d) ^ 2))) :=
            Finset.sum_congr rfl fun d _ ↦ hcoord d
        _ = t * (∑ d : D, (x d - x₀ d) * (a d * x₀ d + b d)) + t ^ 2 * Quad := by
            simp only [Quad, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hmul : t * Diff ≤ t * (t * Quad) := by
      have hneg : ∑ d : D, (x d - x₀ d) * (a d * x₀ d + b d) =
          -(∑ d : D, (x₀ d - x d) * (a d * x₀ d + b d)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun d _ ↦ by ring
      dsimp only [Diff]
      nlinarith
    exact le_of_mul_le_mul_left hmul ht0
  by_contra hpos
  push Not at hpos
  by_cases hQ : Quad ≤ 0
  · have h1 := hstep 1 zero_lt_one le_rfl
    linarith
  · push Not at hQ
    set t := min 1 (Diff / (2 * Quad))
    have ht0 : 0 < t := lt_min zero_lt_one (div_pos hpos (by linarith))
    have ht1 : t ≤ 1 := min_le_left _ _
    have htQ : t * Quad ≤ Diff / 2 := by
      have hle : t ≤ Diff / (2 * Quad) := min_le_right _ _
      calc t * Quad ≤ (Diff / (2 * Quad)) * Quad := mul_le_mul_of_nonneg_right hle hQ.le
        _ = Diff / 2 := by field_simp
    have hbound := hstep t ht0 ht1
    linarith

end CoordFintype

section StepAndVI

variable {J D : Type*} [Fintype J] [Fintype D]

/-- Unscaled diagonal-weighted consensus augmented Lagrangian
`L_w(u, v, λ) = g(v) + ∑_j (f_j(u_j) + ⟨λ_j, v - u_j⟩ + (1/2) ‖v - u_j‖_{W_j}²)`. -/
def weightedAugLag (f : J → (D → ℝ) → ℝ) (g : (D → ℝ) → ℝ) (w : J → D → ℝ)
    (u : J → D → ℝ) (v : D → ℝ) (lam : J → D → ℝ) : ℝ :=
  g v + ∑ j : J, (f j (u j) + (∑ d : D, lam j d * (v d - u j d)) +
    (1 / 2 : ℝ) * ∑ d : D, w j d * (v d - u j d) ^ 2)

theorem weightedAugLag_def (f : J → (D → ℝ) → ℝ) (g : (D → ℝ) → ℝ) (w : J → D → ℝ)
    (u : J → D → ℝ) (v : D → ℝ) (lam : J → D → ℝ) :
    weightedAugLag f g w u v lam =
      g v + ∑ j : J, (f j (u j) + (∑ d : D, lam j d * (v d - u j d)) +
        (1 / 2 : ℝ) * ∑ d : D, w j d * (v d - u j d) ^ 2) := by rfl

/-- Scaled completed-square identity for the diagonal-weighted augmented Lagrangian whenever
`w_{j,d} > 0`:
`L_w(u, v, λ) = g(v) + ∑_j f_j(u_j) + (1/2) ∑_j ‖v - u_j + W_j⁻¹ λ_j‖_{W_j}² - (1/2) ‖λ‖_{W⁻¹}²`. -/
theorem weightedAugLag_eq_completed_square (f : J → (D → ℝ) → ℝ) (g : (D → ℝ) → ℝ)
    {w : J → D → ℝ} (hw : ∀ j d, 0 < w j d)
    (u : J → D → ℝ) (v : D → ℝ) (lam : J → D → ℝ) :
    weightedAugLag f g w u v lam =
      g v + (∑ j : J, f j (u j)) +
        (1 / 2 : ℝ) * (∑ j : J, ∑ d : D, w j d * (v d - u j d + lam j d / w j d) ^ 2) -
        (1 / 2 : ℝ) * invDiagWeightNormSq w lam := by
  simp only [weightedAugLag, invDiagWeightNormSq_def]
  have hcoord : ∀ j : J,
      (∑ d : D, lam j d * (v d - u j d)) + (1 / 2 : ℝ) * ∑ d : D, w j d * (v d - u j d) ^ 2 =
      (1 / 2 : ℝ) * (∑ d : D, w j d * (v d - u j d + lam j d / w j d) ^ 2) -
        (1 / 2 : ℝ) * ∑ d : D, (lam j d) ^ 2 / w j d := by
    intro j
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    have hwd : w j d ≠ 0 := (hw j d).ne'
    field_simp [hwd]; ring
  have hsum : ∑ j : J, (f j (u j) + (∑ d : D, lam j d * (v d - u j d)) +
        (1 / 2 : ℝ) * ∑ d : D, w j d * (v d - u j d) ^ 2) =
      (∑ j : J, f j (u j)) +
        (1 / 2 : ℝ) * (∑ j : J, ∑ d : D, w j d * (v d - u j d + lam j d / w j d) ^ 2) -
        (1 / 2 : ℝ) * ∑ j : J, ∑ d : D, (lam j d) ^ 2 / w j d := by
    have h1 : ∑ j : J, (f j (u j) + (∑ d : D, lam j d * (v d - u j d)) +
          (1 / 2 : ℝ) * ∑ d : D, w j d * (v d - u j d) ^ 2) =
        ∑ j : J, (f j (u j) +
          ((1 / 2 : ℝ) * (∑ d : D, w j d * (v d - u j d + lam j d / w j d) ^ 2) -
            (1 / 2 : ℝ) * ∑ d : D, (lam j d) ^ 2 / w j d)) :=
      Finset.sum_congr rfl fun j _ ↦ by linarith [hcoord j]
    rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  linarith

/-- Global augmented-Lagrangian `v`-subproblem objective
`g(v) + (1/2) ∑_j ∑_d w_{j,d} (v_d - u_{j,d} + λ_{j,d} / w_{j,d})²`. -/
def vSubproblemObj (g : (D → ℝ) → ℝ) (w u lam : J → D → ℝ) (v : D → ℝ) : ℝ :=
  g v + (1 / 2 : ℝ) * ∑ j : J, ∑ d : D, w j d * (v d - u j d + lam j d / w j d) ^ 2

theorem vSubproblemObj_def (g : (D → ℝ) → ℝ) (w u lam : J → D → ℝ) (v : D → ℝ) :
    vSubproblemObj g w u lam v =
      g v + (1 / 2 : ℝ) * ∑ j : J, ∑ d : D, w j d * (v d - u j d + lam j d / w j d) ^ 2 := by rfl

/-- One diagonal-weighted consensus ADMM update transitioning `yCur` to `yNext` under weights
`w`. -/
structure IsConsensusADMMStep (f : J → (D → ℝ) → ℝ) (g : (D → ℝ) → ℝ)
    (w : J → D → ℝ) (yCur yNext : State J D) : Prop where
  /-- Each local iterate `yNext.u j` globally minimizes the `j`-th local `u`-subproblem. -/
  u_min : ∀ j : J,
    IsMinOn (uSubproblemObj (f j) (w j) yCur.v (yCur.lam j)) Set.univ (yNext.u j)
  /-- The global iterate `yNext.v` globally minimizes the consensus `v`-subproblem. -/
  v_min : IsMinOn (vSubproblemObj g w yNext.u yCur.lam) Set.univ yNext.v
  /-- Dual ascent update `λ⁺_j = λ_j + W_j (v⁺ - u⁺_j)`. -/
  lam_eq : ∀ j d, yNext.lam j d = yCur.lam j d + w j d * (yNext.v d - yNext.u j d)

/-- Logical characterization of `IsConsensusADMMStep`. -/
theorem isConsensusADMMStep_iff (f : J → (D → ℝ) → ℝ) (g : (D → ℝ) → ℝ)
    (w : J → D → ℝ) (yCur yNext : State J D) :
    IsConsensusADMMStep f g w yCur yNext ↔
      (∀ j : J, IsMinOn (uSubproblemObj (f j) (w j) yCur.v (yCur.lam j)) Set.univ (yNext.u j)) ∧
      IsMinOn (vSubproblemObj g w yNext.u yCur.lam) Set.univ yNext.v ∧
      (∀ j d, yNext.lam j d = yCur.lam j d + w j d * (yNext.v d - yNext.u j d)) := by
  exact ⟨fun h ↦ ⟨h.u_min, h.v_min, h.lam_eq⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- First-order subgradient optimality of the local `u_j`-update in a consensus ADMM step:
`f_j(u⁺_j) - f_j(u) + ∑_d (u⁺_{j,d} - u_d) (-λ̂⁺_{j,d}) ≤ 0` for all `u : D → ℝ`. -/
theorem IsConsensusADMMStep.u_subgrad {f : J → (D → ℝ) → ℝ} {g : (D → ℝ) → ℝ}
    {w : J → D → ℝ} {yCur yNext : State J D}
    (hstep : IsConsensusADMMStep f g w yCur yNext) (j : J)
    (hf : ConvexOn ℝ Set.univ (f j)) (hw : ∀ d, 0 < w j d) (u : D → ℝ) :
    f j (yNext.u j) - f j u +
      ∑ d : D, (yNext.u j d - u d) * (-hatLam w yCur yNext j d) ≤ 0 := by
  let a : D → ℝ := fun d ↦ w j d
  let b : D → ℝ := fun d ↦ -(w j d * yCur.v d + yCur.lam j d)
  let c₀ : ℝ := (1 / 2 : ℝ) * ∑ d : D, w j d * (yCur.v d + yCur.lam j d / w j d) ^ 2
  have hmin : IsMinOn (fun x ↦ f j x + (1 / 2 : ℝ) * ∑ d : D, a d * (x d) ^ 2 +
      ∑ d : D, b d * x d) Set.univ (yNext.u j) := by
    intro x _
    have h0 : uSubproblemObj (f j) (w j) yCur.v (yCur.lam j) (yNext.u j) ≤
        uSubproblemObj (f j) (w j) yCur.v (yCur.lam j) x := hstep.u_min j (Set.mem_univ x)
    have hid : ∀ z : D → ℝ, uSubproblemObj (f j) (w j) yCur.v (yCur.lam j) z =
        f j z + (1 / 2 : ℝ) * ∑ d : D, a d * (z d) ^ 2 + ∑ d : D, b d * z d + c₀ := by
      intro z
      simp only [uSubproblemObj, a, b, c₀]
      have hsum : (1 / 2 : ℝ) * ∑ d : D, w j d * (yCur.v d - z d + yCur.lam j d / w j d) ^ 2 =
          (1 / 2 : ℝ) * ∑ d : D, w j d * (z d) ^ 2 +
          ∑ d : D, -(w j d * yCur.v d + yCur.lam j d) * z d +
          (1 / 2 : ℝ) * ∑ d : D, w j d * (yCur.v d + yCur.lam j d / w j d) ^ 2 := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        have hwd : w j d ≠ 0 := (hw d).ne'
        field_simp [hwd]; ring
      linarith
    rw [hid (yNext.u j), hid x] at h0
    change f j (yNext.u j) + (1 / 2 : ℝ) * ∑ d : D, a d * (yNext.u j d) ^ 2 +
        ∑ d : D, b d * yNext.u j d ≤
      f j x + (1 / 2 : ℝ) * ∑ d : D, a d * (x d) ^ 2 + ∑ d : D, b d * x d
    linarith
  have hsub := convex_quad_min_subgrad hf hmin u
  have heq : ∑ d : D, (yNext.u j d - u d) * (a d * yNext.u j d + b d) =
      ∑ d : D, (yNext.u j d - u d) * (-hatLam w yCur yNext j d) := by
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    simp only [a, b, hatLam_apply]; ring
  rwa [← heq]

/-- First-order subgradient optimality of the global `v`-update in a consensus ADMM step:
`g(v⁺) - g(v) + ∑_d (v⁺_d - v_d) (∑_j λ⁺_{j,d}) ≤ 0` for all `v : D → ℝ`. -/
theorem IsConsensusADMMStep.v_subgrad {f : J → (D → ℝ) → ℝ} {g : (D → ℝ) → ℝ}
    {w : J → D → ℝ} {yCur yNext : State J D}
    (hstep : IsConsensusADMMStep f g w yCur yNext)
    (hg : ConvexOn ℝ Set.univ g) (hw : ∀ j d, 0 < w j d) (v : D → ℝ) :
    g yNext.v - g v +
      ∑ d : D, (yNext.v d - v d) * (∑ j : J, yNext.lam j d) ≤ 0 := by
  let a : D → ℝ := fun d ↦ ∑ j : J, w j d
  let b : D → ℝ := fun d ↦ ∑ j : J, (yCur.lam j d - w j d * yNext.u j d)
  let c₀ : ℝ := (1 / 2 : ℝ) * ∑ j : J, ∑ d : D,
    w j d * (-yNext.u j d + yCur.lam j d / w j d) ^ 2
  have hmin : IsMinOn (fun z ↦ g z + (1 / 2 : ℝ) * ∑ d : D, a d * (z d) ^ 2 +
      ∑ d : D, b d * z d) Set.univ yNext.v := by
    intro z _
    have h0 : vSubproblemObj g w yNext.u yCur.lam yNext.v ≤
        vSubproblemObj g w yNext.u yCur.lam z := hstep.v_min (Set.mem_univ z)
    have hid : ∀ z : D → ℝ, vSubproblemObj g w yNext.u yCur.lam z =
        g z + (1 / 2 : ℝ) * ∑ d : D, a d * (z d) ^ 2 + ∑ d : D, b d * z d + c₀ := by
      intro z
      simp only [vSubproblemObj, a, b, c₀]
      have hsum : (1 / 2 : ℝ) * ∑ j : J, ∑ d : D,
            w j d * (z d - yNext.u j d + yCur.lam j d / w j d) ^ 2 =
          (1 / 2 : ℝ) * ∑ d : D, (∑ j : J, w j d) * (z d) ^ 2 +
          ∑ d : D, (∑ j : J, (yCur.lam j d - w j d * yNext.u j d)) * z d +
          (1 / 2 : ℝ) * ∑ j : J, ∑ d : D,
            w j d * (-yNext.u j d + yCur.lam j d / w j d) ^ 2 := by
        have hswap1 : ∑ d : D, (∑ j : J, w j d) * (z d) ^ 2 =
            ∑ j : J, ∑ d : D, w j d * (z d) ^ 2 := by
          simp_rw [Finset.sum_mul]; exact Finset.sum_comm
        have hswap2 : ∑ d : D,
              (∑ j : J, (yCur.lam j d - w j d * yNext.u j d)) * z d =
            ∑ j : J, ∑ d : D, (yCur.lam j d - w j d * yNext.u j d) * z d := by
          simp_rw [Finset.sum_mul]; exact Finset.sum_comm
        rw [hswap1, hswap2]
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
        have hwd : w j d ≠ 0 := (hw j d).ne'
        field_simp [hwd]; ring
      linarith
    rw [hid yNext.v, hid z] at h0
    change g yNext.v + (1 / 2 : ℝ) * ∑ d : D, a d * (yNext.v d) ^ 2 +
        ∑ d : D, b d * yNext.v d ≤
      g z + (1 / 2 : ℝ) * ∑ d : D, a d * (z d) ^ 2 + ∑ d : D, b d * z d
    linarith
  have hsub := convex_quad_min_subgrad hg hmin v
  have heq : ∑ d : D, (yNext.v d - v d) * (a d * yNext.v d + b d) =
      ∑ d : D, (yNext.v d - v d) * (∑ j : J, yNext.lam j d) := by
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    congr 1
    simp only [a, b, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hstep.lam_eq j d]; ring
  rwa [← heq]

/-- One-step variational inequality with explicit primal--dual cross term for a diagonal-weighted
consensus ADMM step. -/
theorem IsConsensusADMMStep.one_step_vi {f : J → (D → ℝ) → ℝ} {g : (D → ℝ) → ℝ}
    {w : J → D → ℝ} {yCur yNext : State J D}
    (hstep : IsConsensusADMMStep f g w yCur yNext)
    (hf : ∀ j, ConvexOn ℝ Set.univ (f j)) (hg : ConvexOn ℝ Set.univ g)
    (hw : ∀ j d, 0 < w j d) (y : State J D) :
    let yTilde := tildeState w yCur yNext
    totalObj f g yNext.u yNext.v - totalObj f g y.u y.v +
        stateInner (yTilde - y) (viOperator yTilde) ≤
      (1 / 2 : ℝ) * (metricSeminormSq w (y - yCur) - metricSeminormSq w (y - yNext) -
        metricSeminormSq w (yNext - yCur)) +
      ∑ j : J, ∑ d : D, (yNext.v d - yCur.v d) * (yNext.lam j d - yCur.lam j d) := by
  intro yTilde
  have hu_sum : ∑ j : J, (f j (yNext.u j) - f j (y.u j) +
      ∑ d : D, (yNext.u j d - y.u j d) * (-hatLam w yCur yNext j d)) ≤ 0 :=
    Finset.sum_nonpos fun j _ ↦ hstep.u_subgrad j (hf j) (hw j) (y.u j)
  have hv := hstep.v_subgrad hg hw y.v
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hu_sum
  have halg :
      stateInner (yTilde - y) (viOperator yTilde) -
        ((∑ j : J, ∑ d : D, (yNext.u j d - y.u j d) * (-hatLam w yCur yNext j d)) +
          ∑ d : D, (yNext.v d - y.v d) * (∑ j : J, yNext.lam j d)) =
      (1 / 2 : ℝ) * (metricSeminormSq w (y - yCur) - metricSeminormSq w (y - yNext) -
        metricSeminormSq w (yNext - yCur)) +
      ∑ j : J, ∑ d : D, (yNext.v d - yCur.v d) * (yNext.lam j d - yCur.lam j d) := by
    simp only [yTilde, stateInner_def, tildeState_u, tildeState_v, tildeState_lam,
      viOperator_u, viOperator_v, viOperator_lam, sub_u, sub_v, sub_lam,
      metricSeminormSq_def, consensusWeightNormSq_def, invDiagWeightNormSq_def]
    have hv_swap : (∑ d : D, (yNext.v d - y.v d) * ∑ j : J, hatLam w yCur yNext j d) -
        (∑ d : D, (yNext.v d - y.v d) * ∑ j : J, yNext.lam j d) =
        ∑ j : J, ∑ d : D,
          (yNext.v d - y.v d) * (hatLam w yCur yNext j d - yNext.lam j d) := by
      rw [← Finset.sum_sub_distrib]
      have h1 : ∑ d : D, ((yNext.v d - y.v d) * ∑ j : J, hatLam w yCur yNext j d -
            (yNext.v d - y.v d) * ∑ j : J, yNext.lam j d) =
          ∑ d : D, ∑ j : J,
            (yNext.v d - y.v d) * (hatLam w yCur yNext j d - yNext.lam j d) := by
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
      rw [h1, Finset.sum_comm]
    have hcoord : ∀ j : J, ∀ d : D,
        (yNext.v d - y.v d) * (hatLam w yCur yNext j d - yNext.lam j d) +
          (hatLam w yCur yNext j d - y.lam j d) * (yNext.u j d - yNext.v d) =
        (1 / 2 : ℝ) * (w j d * (y.v d - yCur.v d) ^ 2 + (y.lam j d - yCur.lam j d) ^ 2 / w j d -
          (w j d * (y.v d - yNext.v d) ^ 2 + (y.lam j d - yNext.lam j d) ^ 2 / w j d) -
          (w j d * (yNext.v d - yCur.v d) ^ 2 +
            (yNext.lam j d - yCur.lam j d) ^ 2 / w j d)) +
        (yNext.v d - yCur.v d) * (yNext.lam j d - yCur.lam j d) := by
      intro j d
      have hlam := hstep.lam_eq j d
      have hhat : hatLam w yCur yNext j d = yCur.lam j d + w j d * (yCur.v d - yNext.u j d) := rfl
      have hwd : w j d ≠ 0 := (hw j d).ne'
      rw [hhat, hlam]
      field_simp [hwd]
      ring
    have hsum_coord :
        (∑ j : J, ∑ d : D,
          (yNext.v d - y.v d) * (hatLam w yCur yNext j d - yNext.lam j d)) +
        (∑ j : J, ∑ d : D,
          (hatLam w yCur yNext j d - y.lam j d) * (yNext.u j d - yNext.v d)) =
        (1 / 2 : ℝ) *
          ((∑ j : J, ∑ d : D, w j d * (y.v d - yCur.v d) ^ 2) +
            (∑ j : J, ∑ d : D, (y.lam j d - yCur.lam j d) ^ 2 / w j d) -
          ((∑ j : J, ∑ d : D, w j d * (y.v d - yNext.v d) ^ 2) +
            (∑ j : J, ∑ d : D, (y.lam j d - yNext.lam j d) ^ 2 / w j d)) -
          ((∑ j : J, ∑ d : D, w j d * (yNext.v d - yCur.v d) ^ 2) +
            (∑ j : J, ∑ d : D, (yNext.lam j d - yCur.lam j d) ^ 2 / w j d))) +
        ∑ j : J, ∑ d : D, (yNext.v d - yCur.v d) * (yNext.lam j d - yCur.lam j d) := by
      rw [← Finset.sum_add_distrib]
      have hL : ∑ j : J, ((∑ d : D,
            (yNext.v d - y.v d) * (hatLam w yCur yNext j d - yNext.lam j d)) +
            ∑ d : D, (hatLam w yCur yNext j d - y.lam j d) * (yNext.u j d - yNext.v d)) =
          ∑ j : J, ∑ d : D,
            ((yNext.v d - y.v d) * (hatLam w yCur yNext j d - yNext.lam j d) +
              (hatLam w yCur yNext j d - y.lam j d) * (yNext.u j d - yNext.v d)) :=
        Finset.sum_congr rfl fun j _ ↦ (Finset.sum_add_distrib).symm
      rw [hL]
      simp only [hcoord, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    linarith
  rw [totalObj_def, totalObj_def]
  linarith

/-- Unconditional one-step metric variational inequality (valid at every iteration including the
initial step `k = 0`):
`φ(u⁺, v⁺) - φ(u, v) + ⟨ỹ⁺ - y, F(ỹ⁺)⟩ ≤ (1/2) (‖y - yCur‖_T² - ‖y - yNext‖_T²)`. -/
theorem IsConsensusADMMStep.one_step_vi_le {f : J → (D → ℝ) → ℝ} {g : (D → ℝ) → ℝ}
    {w : J → D → ℝ} {yCur yNext : State J D}
    (hstep : IsConsensusADMMStep f g w yCur yNext)
    (hf : ∀ j, ConvexOn ℝ Set.univ (f j)) (hg : ConvexOn ℝ Set.univ g)
    (hw : ∀ j d, 0 < w j d) (y : State J D) :
    let yTilde := tildeState w yCur yNext
    totalObj f g yNext.u yNext.v - totalObj f g y.u y.v +
        stateInner (yTilde - y) (viOperator yTilde) ≤
      (1 / 2 : ℝ) * (metricSeminormSq w (y - yCur) - metricSeminormSq w (y - yNext)) := by
  intro yTilde
  have h1 := hstep.one_step_vi hf hg hw y
  have hnonpos : -(1 / 2 : ℝ) * metricSeminormSq w (yNext - yCur) +
      ∑ j : J, ∑ d : D, (yNext.v d - yCur.v d) * (yNext.lam j d - yCur.lam j d) ≤ 0 := by
    simp only [metricSeminormSq_def, consensusWeightNormSq_def, invDiagWeightNormSq_def, sub_v,
      sub_lam]
    have hrewrite :
        -(1 / 2 : ℝ) *
          ((∑ j : J, ∑ d : D, w j d * (yNext.v d - yCur.v d) ^ 2) +
            ∑ j : J, ∑ d : D, (yNext.lam j d - yCur.lam j d) ^ 2 / w j d) +
        ∑ j : J, ∑ d : D, (yNext.v d - yCur.v d) * (yNext.lam j d - yCur.lam j d) =
        -(∑ j : J, ∑ d : D,
          (w j d * (yNext.v d - yCur.v d) - (yNext.lam j d - yCur.lam j d)) ^ 2 /
            (2 * w j d)) := by
      have hpair : ∀ j : J, ∀ d : D,
          -(1 / 2 : ℝ) * (w j d * (yNext.v d - yCur.v d) ^ 2) +
            -(1 / 2 : ℝ) * ((yNext.lam j d - yCur.lam j d) ^ 2 / w j d) +
            (yNext.v d - yCur.v d) * (yNext.lam j d - yCur.lam j d) =
          -((w j d * (yNext.v d - yCur.v d) - (yNext.lam j d - yCur.lam j d)) ^ 2 /
            (2 * w j d)) := by
        intro j d
        have hwd : w j d ≠ 0 := (hw j d).ne'
        field_simp [hwd]; ring
      rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun d _ ↦ hpair j d
    rw [hrewrite, neg_nonpos]
    exact Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun d _ ↦
      div_nonneg (sq_nonneg _) (by linarith [hw j d])
  linarith

/-- Nonpositivity of the primal--dual cross term across two consecutive diagonal-weighted consensus
ADMM steps, proved from subdifferential monotonicity of the convex global regularizer `g`. -/
theorem IsConsensusADMMStep.cross_term_nonpos {f : J → (D → ℝ) → ℝ} {g : (D → ℝ) → ℝ}
    {wPrev wCur : J → D → ℝ} {yPrev yCur yNext : State J D}
    (hprev : IsConsensusADMMStep f g wPrev yPrev yCur)
    (hcur : IsConsensusADMMStep f g wCur yCur yNext)
    (hg : ConvexOn ℝ Set.univ g)
    (hwPrev : ∀ j d, 0 < wPrev j d) (hwCur : ∀ j d, 0 < wCur j d) :
    ∑ j : J, ∑ d : D, (yNext.v d - yCur.v d) * (yNext.lam j d - yCur.lam j d) ≤ 0 := by
  have h1 := hcur.v_subgrad hg hwCur yCur.v
  have h2 := hprev.v_subgrad hg hwPrev yNext.v
  have hsum :
      (∑ d : D, (yNext.v d - yCur.v d) * ∑ j : J, yNext.lam j d) +
      (∑ d : D, (yCur.v d - yNext.v d) * ∑ j : J, yCur.lam j d) =
      ∑ j : J, ∑ d : D, (yNext.v d - yCur.v d) * (yNext.lam j d - yCur.lam j d) := by
    rw [← Finset.sum_add_distrib, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  linarith

/-- Fejér descent bound for consecutive ADMM steps relative to any saddle-optimal state `yStar`:
`‖yNext - yCur‖_{TCur}² ≤ ‖yStar - yCur‖_{TCur}² - ‖yStar - yNext‖_{TCur}²`. -/
theorem IsConsensusADMMStep.step_diff_le_metric_sub {f : J → (D → ℝ) → ℝ}
    {g : (D → ℝ) → ℝ} {wPrev wCur : J → D → ℝ} {yPrev yCur yNext yStar : State J D}
    (hprev : IsConsensusADMMStep f g wPrev yPrev yCur)
    (hcur : IsConsensusADMMStep f g wCur yCur yNext)
    (hf : ∀ j, ConvexOn ℝ Set.univ (f j)) (hg : ConvexOn ℝ Set.univ g)
    (hwPrev : ∀ j d, 0 < wPrev j d) (hwCur : ∀ j d, 0 < wCur j d)
    (hopt : IsSaddleOptimal f g yStar) :
    metricSeminormSq wCur (yNext - yCur) ≤
      metricSeminormSq wCur (yStar - yCur) - metricSeminormSq wCur (yStar - yNext) := by
  have hvi := hcur.one_step_vi hf hg hwCur yStar
  have hnonneg := hopt.vi_nonneg (tildeState wCur yCur yNext)
  have hcross := hprev.cross_term_nonpos hcur hg hwPrev hwCur
  simp only [tildeState_u, tildeState_v] at hnonneg
  linarith

end StepAndVI

end Optimization.ConsensusADMM
