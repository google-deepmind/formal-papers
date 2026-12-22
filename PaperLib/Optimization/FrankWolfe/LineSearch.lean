/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.Smoothness

/-!
# Frank–Wolfe Exact Line Search, Short-Step Rule, Quadratic Coincidence, and Scaling Invariance

Projection-free conditional-gradient (Frank–Wolfe) trajectories on real inner product spaces with
exact segment line search and closed-form `L`-smooth short-step sizes:

1. **Linear-minimization oracle and trajectory predicates**: `Optimization.IsLinearMinOracle`,
   `Optimization.frankWolfeShortStep`, `Optimization.IsFrankWolfeSeq`,
   `Optimization.IsExactLineSearchFW`, and `Optimization.IsShortStepFW`, with complete `_def`,
   `_iff`, and `@[simp]` boundary evaluations.
2. **Feasibility, monotone descent, and compact existence**: convex feasibility of all iterates,
   unit-interval membership of `frankWolfeShortStep`, monotone objective decrease for exact line
   search and for short-step trajectories under `TauCeti.HasLipschitzGrad`, and trajectory existence
   from any initial point in a compact convex domain.
3. **Isotropic quadratic coincidence and affine/scaling invariances**: exact equivalence between
   `IsExactLineSearchFW` and `IsShortStepFW` on any convex set for isotropic quadratics
   `z ↦ μ / 2 * ‖z - q‖ ^ 2 + c₀` (`0 < μ`), preimage invariance under adjoint-paired linear
   equivalences, positive objective rescaling, and closed-ball radius homothety.
4. **Concrete witnesses on `ℝ`**: one-step jump from `-1` to `1` on `Set.Icc (-1) 1` for
   `z ↦ (z - 1) ^ 2`, contrasted with the stationary non-solution `t ↦ -1` and `L = 0` sharpness.

## Main declarations

* `Optimization.IsLinearMinOracle`, `Optimization.isLinearMinOracle_def`,
  `Optimization.isLinearMinOracle_iff`, `Optimization.isLinearMinOracle_zero_iff`,
  `Optimization.IsLinearMinOracle.inner_sub_nonneg`: linear-minimization oracle predicate and basic
  inner-product consequences.
* `Optimization.frankWolfeShortStep`, `Optimization.frankWolfeShortStep_def`,
  `Optimization.frankWolfeShortStep_self`, `Optimization.frankWolfeShortStep_zero_grad`,
  `Optimization.frankWolfeShortStep_mem_Icc`: `L`-smooth Frank–Wolfe short-step rule on `[0, 1]`.
* `Optimization.IsFrankWolfeSeq`, `Optimization.IsExactLineSearchFW`, `Optimization.IsShortStepFW`:
  conditional-gradient trajectory predicates with exact segment line search and short-step rule.
* `Optimization.IsFrankWolfeSeq.mem`, `Optimization.IsExactLineSearchFW.mem`,
  `Optimization.IsShortStepFW.mem`, `Optimization.IsExactLineSearchFW.apply_succ_le`,
  `Optimization.IsExactLineSearchFW.antitone`,
  `Optimization.frankWolfeShortStep_sufficient_decrease`,
  `Optimization.IsShortStepFW.apply_succ_le`, `Optimization.IsShortStepFW.antitone`,
  `Optimization.exists_isExactLineSearchFW_of_isCompact_continuousOn`,
  `Optimization.exists_isExactLineSearchFW_of_isCompact`,
  `Optimization.exists_isShortStepFW_of_isCompact`: feasibility, descent, and compact existence.
* `Optimization.isExactLineSearchFW_iff_isShortStepFW_isotropicQuad`,
  `Optimization.isExactLineSearchFW_iff_isShortStepFW_norm_sub_sq`: coincidence of exact line
  search and short-step Frank–Wolfe on isotropic quadratics over any convex set.
* `Optimization.isLinearMinOracle_preimage_iff`, `Optimization.isFrankWolfeSeq_preimage_iff`,
  `Optimization.isExactLineSearchFW_preimage_iff`,
  `Optimization.isExactLineSearchFW_const_mul_add_iff`,
  `Optimization.isExactLineSearchFW_const_mul_iff`, `Optimization.isShortStepFW_const_mul_iff`,
  `Optimization.isExactLineSearchFW_closedBall_homothety_iff`,
  `Optimization.isShortStepFW_closedBall_homothety_iff`: linear-equivalence, objective-scaling, and
  closed-ball homothety invariances.
* `Optimization.isExactLineSearchFW_icc_sq_sub_one`,
  `Optimization.isShortStepFW_icc_sq_sub_one`,
  `Optimization.not_isExactLineSearchFW_icc_const_neg_one`,
  `Optimization.not_isShortStepFW_icc_const_neg_one`,
  `Optimization.isShortStepFW_zero_icc_const_neg_one`: positive, negative, and `L = 0` sharpness
  witnesses on `Set.Icc (-1 : ℝ) 1`.

## References

* Jannis Halbey, Daniel Deza, Max Zimmer, Christophe Roux, Bartolomeo Stellato, et al., *Lower
  Bounds for Frank-Wolfe on Strongly Convex Sets*, arXiv:2602.04378 (2026) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Metric Set
open scoped InnerProductSpace

namespace Optimization

/-! ### Linear-minimization oracle, short-step formula, and Frank–Wolfe trajectories -/

section Defs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Linear-minimization oracle optimality on `X ⊆ E` in direction `g : E`: `v ∈ X` minimizes the
linear functional `z ↦ ⟪g, z⟫_ℝ` over `X`. -/
def IsLinearMinOracle (X : Set E) (g v : E) : Prop :=
  v ∈ X ∧ ∀ z ∈ X, ⟪g, v⟫_ℝ ≤ ⟪g, z⟫_ℝ

/-- Defining condition for `Optimization.IsLinearMinOracle`. -/
theorem isLinearMinOracle_def (X : Set E) (g v : E) :
    IsLinearMinOracle X g v = (v ∈ X ∧ ∀ z ∈ X, ⟪g, v⟫_ℝ ≤ ⟪g, z⟫_ℝ) := rfl

@[simp, grind =]
theorem isLinearMinOracle_iff {X : Set E} {g v : E} :
    IsLinearMinOracle X g v ↔ v ∈ X ∧ ∀ z ∈ X, ⟪g, v⟫_ℝ ≤ ⟪g, z⟫_ℝ := Iff.rfl

/-- Feasibility `v ∈ X` of a linear-minimization oracle output. -/
theorem IsLinearMinOracle.mem {X : Set E} {g v : E} (hv : IsLinearMinOracle X g v) : v ∈ X :=
  hv.1

/-- Linear optimality `⟪g, v⟫_ℝ ≤ ⟪g, z⟫_ℝ` against any feasible `z ∈ X`. -/
theorem IsLinearMinOracle.inner_le {X : Set E} {g v z : E}
    (hv : IsLinearMinOracle X g v) (hz : z ∈ X) : ⟪g, v⟫_ℝ ≤ ⟪g, z⟫_ℝ :=
  hv.2 z hz

/-- Nonnegativity of the directional Frank–Wolfe gap `⟪g, x - v⟫_ℝ` at any feasible `x ∈ X` and
linear-minimization oracle output `v`. -/
theorem IsLinearMinOracle.inner_sub_nonneg {X : Set E} {g x v : E}
    (hx : x ∈ X) (hv : IsLinearMinOracle X g v) : 0 ≤ ⟪g, x - v⟫_ℝ := by
  rw [inner_sub_right, sub_nonneg]
  exact hv.inner_le hx

@[simp high, grind =]
theorem isLinearMinOracle_zero_iff {X : Set E} {v : E} :
    IsLinearMinOracle X (0 : E) v ↔ v ∈ X := by
  simp [isLinearMinOracle_iff]

/-- Positive scalar rescaling of the direction `g` preserves `IsLinearMinOracle`. -/
theorem isLinearMinOracle_smul_iff {X : Set E} {g v : E} {α : ℝ} (hα : 0 < α) :
    IsLinearMinOracle X (α • g) v ↔ IsLinearMinOracle X g v := by
  simp only [isLinearMinOracle_iff, real_inner_smul_left, mul_le_mul_iff_right₀ hα]

/-- Closed-form `L`-smooth Frank–Wolfe *short-step* size
`min 1 (⟪g, x - v⟫_ℝ / (L * ‖x - v‖ ^ 2))`. -/
noncomputable def frankWolfeShortStep (L : ℝ) (g x v : E) : ℝ :=
  min 1 (⟪g, x - v⟫_ℝ / (L * ‖x - v‖ ^ 2))

/-- Defining formula for `Optimization.frankWolfeShortStep`. -/
theorem frankWolfeShortStep_def (L : ℝ) (g x v : E) :
    frankWolfeShortStep L g x v = min 1 (⟪g, x - v⟫_ℝ / (L * ‖x - v‖ ^ 2)) := rfl

@[simp, grind =]
theorem frankWolfeShortStep_self (L : ℝ) (g x : E) : frankWolfeShortStep L g x x = 0 := by
  simp [frankWolfeShortStep_def]

@[simp, grind =]
theorem frankWolfeShortStep_zero_grad (L : ℝ) (x v : E) :
    frankWolfeShortStep L (0 : E) x v = 0 := by
  simp [frankWolfeShortStep_def]

@[simp, grind =]
theorem frankWolfeShortStep_zero_lip (g x v : E) :
    frankWolfeShortStep 0 g x v = 0 := by
  simp [frankWolfeShortStep_def]

/-- `frankWolfeShortStep` never exceeds `1`. -/
theorem frankWolfeShortStep_le_one (L : ℝ) (g x v : E) :
    frankWolfeShortStep L g x v ≤ 1 :=
  min_le_left _ _

/-- Under `0 ≤ L` and `0 ≤ ⟪g, x - v⟫_ℝ`, `frankWolfeShortStep L g x v` is nonnegative. -/
theorem frankWolfeShortStep_nonneg_of_inner_nonneg {L : ℝ} (hL : 0 ≤ L) {g x v : E}
    (hg : 0 ≤ ⟪g, x - v⟫_ℝ) : 0 ≤ frankWolfeShortStep L g x v :=
  le_min zero_le_one (div_nonneg hg (mul_nonneg hL (sq_nonneg _)))

/-- Under `0 ≤ L`, `x ∈ X`, and `IsLinearMinOracle X g v`, `frankWolfeShortStep L g x v` lies in
`Set.Icc 0 1`. -/
theorem frankWolfeShortStep_mem_Icc {X : Set E} {L : ℝ} (hL : 0 ≤ L) {g x v : E}
    (hx : x ∈ X) (hv : IsLinearMinOracle X g v) :
    frankWolfeShortStep L g x v ∈ Set.Icc 0 1 :=
  ⟨frankWolfeShortStep_nonneg_of_inner_nonneg hL (hv.inner_sub_nonneg hx),
    frankWolfeShortStep_le_one L g x v⟩

/-- Nonzero simultaneous rescaling of `L` and `g` leaves `frankWolfeShortStep` unchanged. -/
theorem frankWolfeShortStep_const_mul {α : ℝ} (hα : α ≠ 0) (L : ℝ) (g x v : E) :
    frankWolfeShortStep (α * L) (α • g) x v = frankWolfeShortStep L g x v := by
  rw [frankWolfeShortStep_def, frankWolfeShortStep_def, real_inner_smul_left, mul_assoc,
    mul_div_mul_left _ _ hα]

/-- Conditional-gradient (Frank–Wolfe) sequence on `X` driven by gradient field `g : E → E` with
oracle vertices `v : ℕ → E` and step sizes `γ : ℕ → ℝ`. -/
def IsFrankWolfeSeq (X : Set E) (g : E → E) (x v : ℕ → E) (γ : ℕ → ℝ) : Prop :=
  x 0 ∈ X ∧ ∀ t : ℕ, IsLinearMinOracle X (g (x t)) (v t) ∧
    γ t ∈ Set.Icc 0 1 ∧ x (t + 1) = (1 - γ t) • x t + γ t • v t

/-- Defining condition for `Optimization.IsFrankWolfeSeq`. -/
theorem isFrankWolfeSeq_def (X : Set E) (g : E → E) (x v : ℕ → E) (γ : ℕ → ℝ) :
    IsFrankWolfeSeq X g x v γ =
      (x 0 ∈ X ∧ ∀ t : ℕ, IsLinearMinOracle X (g (x t)) (v t) ∧
        γ t ∈ Set.Icc 0 1 ∧ x (t + 1) = (1 - γ t) • x t + γ t • v t) := rfl

@[simp, grind =]
theorem isFrankWolfeSeq_iff {X : Set E} {g : E → E} {x v : ℕ → E} {γ : ℕ → ℝ} :
    IsFrankWolfeSeq X g x v γ ↔
      x 0 ∈ X ∧ ∀ t : ℕ, IsLinearMinOracle X (g (x t)) (v t) ∧
        γ t ∈ Set.Icc 0 1 ∧ x (t + 1) = (1 - γ t) • x t + γ t • v t := Iff.rfl

/-- Initial-point feasibility `x 0 ∈ X` for an `IsFrankWolfeSeq`. -/
theorem IsFrankWolfeSeq.init_mem {X : Set E} {g : E → E} {x v : ℕ → E} {γ : ℕ → ℝ}
    (h : IsFrankWolfeSeq X g x v γ) : x 0 ∈ X := h.1

/-- Step-`t` linear-minimization oracle property for an `IsFrankWolfeSeq`. -/
theorem IsFrankWolfeSeq.oracle {X : Set E} {g : E → E} {x v : ℕ → E} {γ : ℕ → ℝ}
    (h : IsFrankWolfeSeq X g x v γ) (t : ℕ) : IsLinearMinOracle X (g (x t)) (v t) :=
  (h.2 t).1

/-- Step-`t` unit-interval step-size bound `γ t ∈ Set.Icc 0 1` for an `IsFrankWolfeSeq`. -/
theorem IsFrankWolfeSeq.step_mem_Icc {X : Set E} {g : E → E} {x v : ℕ → E} {γ : ℕ → ℝ}
    (h : IsFrankWolfeSeq X g x v γ) (t : ℕ) : γ t ∈ Set.Icc 0 1 :=
  (h.2 t).2.1

/-- Step-`t` convex-combination update law for an `IsFrankWolfeSeq`. -/
theorem IsFrankWolfeSeq.step_eq {X : Set E} {g : E → E} {x v : ℕ → E} {γ : ℕ → ℝ}
    (h : IsFrankWolfeSeq X g x v γ) (t : ℕ) :
    x (t + 1) = (1 - γ t) • x t + γ t • v t :=
  (h.2 t).2.2

/-- Exact line-search Frank–Wolfe trajectory on `X` for objective `f` and gradient oracle `g`. -/
def IsExactLineSearchFW (X : Set E) (f : E → ℝ) (g : E → E) (x : ℕ → E) : Prop :=
  ∃ (v : ℕ → E) (γ : ℕ → ℝ), IsFrankWolfeSeq X g x v γ ∧
    ∀ t : ℕ, IsMinOn (fun η : ℝ ↦ f ((1 - η) • x t + η • v t)) (Set.Icc 0 1) (γ t)

/-- Defining condition for `Optimization.IsExactLineSearchFW`. -/
theorem isExactLineSearchFW_def (X : Set E) (f : E → ℝ) (g : E → E) (x : ℕ → E) :
    IsExactLineSearchFW X f g x =
      (∃ (v : ℕ → E) (γ : ℕ → ℝ), IsFrankWolfeSeq X g x v γ ∧
        ∀ t : ℕ, IsMinOn (fun η : ℝ ↦ f ((1 - η) • x t + η • v t)) (Set.Icc 0 1) (γ t)) := rfl

@[simp, grind =]
theorem isExactLineSearchFW_iff {X : Set E} {f : E → ℝ} {g : E → E} {x : ℕ → E} :
    IsExactLineSearchFW X f g x ↔
      ∃ (v : ℕ → E) (γ : ℕ → ℝ), IsFrankWolfeSeq X g x v γ ∧
        ∀ t : ℕ, IsMinOn (fun η : ℝ ↦ f ((1 - η) • x t + η • v t)) (Set.Icc 0 1) (γ t) := Iff.rfl

/-- Short-step Frank–Wolfe trajectory on `X` with smoothness parameter `L` and gradient oracle
`g`. -/
def IsShortStepFW (X : Set E) (L : ℝ) (g : E → E) (x : ℕ → E) : Prop :=
  ∃ (v : ℕ → E) (γ : ℕ → ℝ), IsFrankWolfeSeq X g x v γ ∧
    ∀ t : ℕ, γ t = frankWolfeShortStep L (g (x t)) (x t) (v t)

/-- Defining condition for `Optimization.IsShortStepFW`. -/
theorem isShortStepFW_def (X : Set E) (L : ℝ) (g : E → E) (x : ℕ → E) :
    IsShortStepFW X L g x =
      (∃ (v : ℕ → E) (γ : ℕ → ℝ), IsFrankWolfeSeq X g x v γ ∧
        ∀ t : ℕ, γ t = frankWolfeShortStep L (g (x t)) (x t) (v t)) := rfl

@[simp, grind =]
theorem isShortStepFW_iff {X : Set E} {L : ℝ} {g : E → E} {x : ℕ → E} :
    IsShortStepFW X L g x ↔
      ∃ (v : ℕ → E) (γ : ℕ → ℝ), IsFrankWolfeSeq X g x v γ ∧
        ∀ t : ℕ, γ t = frankWolfeShortStep L (g (x t)) (x t) (v t) := Iff.rfl

end Defs

/-! ### Feasibility, monotone descent, and compact trajectory existence -/

section FeasibilityDescent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Every iterate of an `IsFrankWolfeSeq` on a convex set `X` remains in `X`. -/
theorem IsFrankWolfeSeq.mem {X : Set E} {g : E → E} {x v : ℕ → E} {γ : ℕ → ℝ}
    (h : IsFrankWolfeSeq X g x v γ) (hX : Convex ℝ X) (t : ℕ) : x t ∈ X := by
  induction t with
  | zero => exact h.init_mem
  | succ t ih =>
    rw [h.step_eq t]
    have hγ := h.step_mem_Icc t
    exact hX ih (h.oracle t).mem (sub_nonneg.2 hγ.2) hγ.1 (sub_add_cancel 1 (γ t))

/-- Every iterate of an `IsExactLineSearchFW` trajectory on a convex set `X` lies in `X`. -/
theorem IsExactLineSearchFW.mem {X : Set E} {f : E → ℝ} {g : E → E} {x : ℕ → E}
    (h : IsExactLineSearchFW X f g x) (hX : Convex ℝ X) (t : ℕ) : x t ∈ X := by
  obtain ⟨v, γ, hseq, -⟩ := h
  exact hseq.mem hX t

/-- Every iterate of an `IsShortStepFW` trajectory on a convex set `X` lies in `X`. -/
theorem IsShortStepFW.mem {X : Set E} {L : ℝ} {g : E → E} {x : ℕ → E}
    (h : IsShortStepFW X L g x) (hX : Convex ℝ X) (t : ℕ) : x t ∈ X := by
  obtain ⟨v, γ, hseq, -⟩ := h
  exact hseq.mem hX t

/-- One-step monotone objective descent `f (x (t + 1)) ≤ f (x t)` for `IsExactLineSearchFW`. -/
theorem IsExactLineSearchFW.apply_succ_le {X : Set E} {f : E → ℝ} {g : E → E} {x : ℕ → E}
    (h : IsExactLineSearchFW X f g x) (t : ℕ) : f (x (t + 1)) ≤ f (x t) := by
  obtain ⟨v, γ, hseq, hmin⟩ := h
  have hle := isMinOn_iff.1 (hmin t) 0 ⟨le_rfl, zero_le_one⟩
  simpa [hseq.step_eq t] using hle

/-- Objective values `t ↦ f (x t)` are antitone along any `IsExactLineSearchFW` trajectory. -/
theorem IsExactLineSearchFW.antitone {X : Set E} {f : E → ℝ} {g : E → E} {x : ℕ → E}
    (h : IsExactLineSearchFW X f g x) : Antitone (f ∘ x) :=
  antitone_nat_of_succ_le h.apply_succ_le

/-- Variational-inequality quadratic decomposition on `[0, 1]` around `γ⁎ = min 1 (G / A)`:
for `0 < A` and `η ∈ Set.Icc 0 1`,
`A / 2 * (η - γ⁎) ^ 2 ≤ (c - η * G + A / 2 * η ^ 2) - (c - γ⁎ * G + A / 2 * γ⁎ ^ 2)`. -/
private lemma half_mul_sub_sq_le_quad_sub {c G A η : ℝ} (hA : 0 < A) (hη : η ∈ Set.Icc 0 1) :
    A / 2 * (η - min 1 (G / A)) ^ 2 ≤
      (c - η * G + A / 2 * η ^ 2) -
        (c - min 1 (G / A) * G + A / 2 * min 1 (G / A) ^ 2) := by
  set γ := min 1 (G / A)
  have hident :
      (c - η * G + A / 2 * η ^ 2) - (c - γ * G + A / 2 * γ ^ 2) - A / 2 * (η - γ) ^ 2 =
        (γ - η) * (G - A * γ) := by ring
  have hrem : 0 ≤ (γ - η) * (G - A * γ) := by
    rcases le_total (G / A) 1 with hle | hge
    · have hγ : γ = G / A := min_eq_right hle
      rw [hγ, mul_div_cancel₀ G hA.ne', sub_self, mul_zero]
    · have hγ : γ = 1 := min_eq_left hge
      have hAG : A ≤ G := by linarith [(le_div_iff₀ hA).1 hge]
      rw [hγ, mul_one]
      exact mul_nonneg (sub_nonneg.2 hη.2) (sub_nonneg.2 hAG)
  linarith

/-- Unique minimization of `η ↦ c - η * G + A / 2 * η ^ 2` on `Set.Icc 0 1` at `min 1 (G / A)`
whenever `0 ≤ G` and `0 < A`. -/
private lemma isMinOn_quad_Icc_iff {c G A γ : ℝ} (hG : 0 ≤ G) (hA : 0 < A)
    (hγ : γ ∈ Set.Icc 0 1) :
    IsMinOn (fun η : ℝ ↦ c - η * G + A / 2 * η ^ 2) (Set.Icc 0 1) γ ↔
      γ = min 1 (G / A) := by
  set γStar := min 1 (G / A)
  have hStar_mem : γStar ∈ Set.Icc 0 1 :=
    ⟨le_min zero_le_one (div_nonneg hG hA.le), min_le_left _ _⟩
  constructor
  · intro hmin
    have hle : (c - γ * G + A / 2 * γ ^ 2) ≤ (c - γStar * G + A / 2 * γStar ^ 2) :=
      isMinOn_iff.1 hmin γStar hStar_mem
    have hsq := half_mul_sub_sq_le_quad_sub (c := c) (G := G) hA hγ
    have hsq0 : (γ - γStar) ^ 2 ≤ 0 := by nlinarith
    exact sub_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hsq0 (sq_nonneg _)))
  · rintro rfl
    refine isMinOn_iff.2 fun η hη ↦ ?_
    have hsq := half_mul_sub_sq_le_quad_sub (c := c) (G := G) hA hη
    have hnn : 0 ≤ A / 2 * (η - γStar) ^ 2 := by positivity
    linarith

/-- One-step sufficient decrease for `frankWolfeShortStep` under `TauCeti.HasLipschitzGrad L f g`
and `0 < L`: moving from `x ∈ X` toward an LMO vertex `v` decreases `f` by at least
`frankWolfeShortStep L (g x) x v * ⟪g x, x - v⟫_ℝ / 2`. -/
theorem frankWolfeShortStep_sufficient_decrease {X : Set E} {L : ℝ} {f : E → ℝ} {g : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (hL : 0 < L) {x v : E}
    (hx : x ∈ X) (hv : IsLinearMinOracle X (g x) v) :
    f ((1 - frankWolfeShortStep L (g x) x v) • x + frankWolfeShortStep L (g x) x v • v) ≤
      f x - frankWolfeShortStep L (g x) x v * ⟪g x, x - v⟫_ℝ / 2 := by
  set γ := frankWolfeShortStep L (g x) x v
  set y := (1 - γ) • x + γ • v
  have hsub : y - x = (-γ) • (x - v) := by
    dsimp only [y]
    module
  have hdesc := hsmooth.apply_le_add_inner_add_div_norm_sq x y
  rw [hsub, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hdesc
  have hγ_nn : 0 ≤ γ := (frankWolfeShortStep_mem_Icc hL.le hx hv).1
  have hG_nn : 0 ≤ ⟪g x, x - v⟫_ℝ := hv.inner_sub_nonneg hx
  have hprod_le : γ * (L * ‖x - v‖ ^ 2) ≤ ⟪g x, x - v⟫_ℝ := by
    by_cases hxv : v = x
    · subst hxv
      simp [γ]
    · have hden : 0 < L * ‖x - v‖ ^ 2 :=
        mul_pos hL (sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hxv))))
      have hle_div : γ ≤ ⟪g x, x - v⟫_ℝ / (L * ‖x - v‖ ^ 2) := min_le_right _ _
      exact (le_div_iff₀ hden).1 hle_div
  nlinarith

/-- One-step monotone objective descent `f (x (t + 1)) ≤ f (x t)` for `IsShortStepFW` under
`TauCeti.HasLipschitzGrad L f g`, `0 < L`, and `Convex ℝ X`. -/
theorem IsShortStepFW.apply_succ_le {X : Set E} {L : ℝ} {f : E → ℝ} {g : E → E} {x : ℕ → E}
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (hL : 0 < L) (hX : Convex ℝ X)
    (h : IsShortStepFW X L g x) (t : ℕ) : f (x (t + 1)) ≤ f (x t) := by
  obtain ⟨v, γ, hseq, hγ⟩ := h
  have hxt : x t ∈ X := hseq.mem hX t
  have hvt := hseq.oracle t
  have hdec := frankWolfeShortStep_sufficient_decrease hsmooth hL hxt hvt
  rw [← hγ t, ← hseq.step_eq t] at hdec
  have hγ_nn : 0 ≤ γ t := (hseq.step_mem_Icc t).1
  have hG_nn : 0 ≤ ⟪g (x t), x t - v t⟫_ℝ := hvt.inner_sub_nonneg hxt
  nlinarith

/-- Objective values `t ↦ f (x t)` are antitone along any `IsShortStepFW` trajectory under
`TauCeti.HasLipschitzGrad L f g`, `0 < L`, and `Convex ℝ X`. -/
theorem IsShortStepFW.antitone {X : Set E} {L : ℝ} {f : E → ℝ} {g : E → E} {x : ℕ → E}
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (hL : 0 < L) (hX : Convex ℝ X)
    (h : IsShortStepFW X L g x) : Antitone (f ∘ x) :=
  antitone_nat_of_succ_le (h.apply_succ_le hsmooth hL hX)

/-- Existence of a linear-minimization oracle vertex on any nonempty compact set `X`. -/
theorem exists_isLinearMinOracle_of_isCompact {X : Set E} (hcomp : IsCompact X)
    (hne : X.Nonempty) (g : E) : ∃ v, IsLinearMinOracle X g v := by
  have hcont : ContinuousOn (fun z : E ↦ ⟪g, z⟫_ℝ) X :=
    (innerSL ℝ g).continuous.continuousOn
  obtain ⟨v, hvX, hvmin⟩ := hcomp.exists_isMinOn hne hcont
  exact ⟨v, hvX, isMinOn_iff.1 hvmin⟩

/-- Compact existence of an `IsExactLineSearchFW` trajectory starting at `x₀ ∈ X` when `X` is
convex and compact and `f` is continuous on `X`. -/
theorem exists_isExactLineSearchFW_of_isCompact_continuousOn {X : Set E} (hX : Convex ℝ X)
    (hcomp : IsCompact X) {x₀ : E} (hx₀ : x₀ ∈ X) {f : E → ℝ} (hf : ContinuousOn f X)
    (g : E → E) : ∃ x : ℕ → E, x 0 = x₀ ∧ IsExactLineSearchFW X f g x := by
  classical
  have hne : X.Nonempty := ⟨x₀, hx₀⟩
  choose vFun hvFun using fun y : E ↦ exists_isLinearMinOracle_of_isCompact hcomp hne (g y)
  have hseg_min : ∀ y : X, ∃ γ ∈ Set.Icc (0 : ℝ) 1,
      IsMinOn (fun η : ℝ ↦ f ((1 - η) • y.val + η • vFun y.val)) (Set.Icc 0 1) γ := fun y ↦ by
    have hmaps : MapsTo (fun η : ℝ ↦ (1 - η) • y.val + η • vFun y.val) (Set.Icc 0 1) X :=
      fun η hη ↦ hX y.property (hvFun y.val).mem (sub_nonneg.2 hη.2) hη.1 (sub_add_cancel 1 η)
    have hcont_aff : Continuous (fun η : ℝ ↦ (1 - η) • y.val + η • vFun y.val) := by fun_prop
    have hcont_seg : ContinuousOn (fun η : ℝ ↦ f ((1 - η) • y.val + η • vFun y.val))
        (Set.Icc 0 1) := hf.comp hcont_aff.continuousOn hmaps
    exact isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one) hcont_seg
  choose γFun hγ_mem hγ_min using hseg_min
  let xSub : ℕ → X := fun t ↦ Nat.rec ⟨x₀, hx₀⟩
    (fun _ yt ↦ ⟨(1 - γFun yt) • yt.val + γFun yt • vFun yt.val,
      hX yt.property (hvFun yt.val).mem (sub_nonneg.2 (hγ_mem yt).2) (hγ_mem yt).1
        (sub_add_cancel 1 (γFun yt))⟩) t
  let xSeq : ℕ → E := fun t ↦ (xSub t).val
  let vSeq : ℕ → E := fun t ↦ vFun (xSeq t)
  let γSeq : ℕ → ℝ := fun t ↦ γFun (xSub t)
  refine ⟨xSeq, rfl, vSeq, γSeq,
    ⟨hx₀, fun t ↦ ⟨hvFun (xSeq t), hγ_mem (xSub t), rfl⟩⟩, fun t ↦ hγ_min (xSub t)⟩

/-- Compact existence of an `IsExactLineSearchFW` trajectory starting at `x₀ ∈ X` when `X` is
convex and compact and `f` is globally continuous. -/
theorem exists_isExactLineSearchFW_of_isCompact {X : Set E} (hX : Convex ℝ X)
    (hcomp : IsCompact X) {x₀ : E} (hx₀ : x₀ ∈ X) {f : E → ℝ} (hf : Continuous f) (g : E → E) :
    ∃ x : ℕ → E, x 0 = x₀ ∧ IsExactLineSearchFW X f g x :=
  exists_isExactLineSearchFW_of_isCompact_continuousOn hX hcomp hx₀ hf.continuousOn g

/-- Compact existence of an `IsShortStepFW` trajectory starting at `x₀ ∈ X` when `X` is convex
and compact and `0 ≤ L`. -/
theorem exists_isShortStepFW_of_isCompact {X : Set E} (hX : Convex ℝ X) (hcomp : IsCompact X)
    {x₀ : E} (hx₀ : x₀ ∈ X) {L : ℝ} (hL : 0 ≤ L) (g : E → E) :
    ∃ x : ℕ → E, x 0 = x₀ ∧ IsShortStepFW X L g x := by
  classical
  have hne : X.Nonempty := ⟨x₀, hx₀⟩
  choose vFun hvFun using fun y : E ↦ exists_isLinearMinOracle_of_isCompact hcomp hne (g y)
  let γFun : E → ℝ := fun y ↦ frankWolfeShortStep L (g y) y (vFun y)
  let xSub : ℕ → X := fun t ↦ Nat.rec ⟨x₀, hx₀⟩
    (fun _ yt ↦
      have hγ := frankWolfeShortStep_mem_Icc hL yt.property (hvFun yt.val)
      ⟨(1 - γFun yt.val) • yt.val + γFun yt.val • vFun yt.val,
        hX yt.property (hvFun yt.val).mem (sub_nonneg.2 hγ.2) hγ.1 (sub_add_cancel 1
            (γFun yt.val))⟩) t
  let xSeq : ℕ → E := fun t ↦ (xSub t).val
  let vSeq : ℕ → E := fun t ↦ vFun (xSeq t)
  let γSeq : ℕ → ℝ := fun t ↦ γFun (xSeq t)
  refine ⟨xSeq, rfl, vSeq, γSeq,
    ⟨hx₀, fun t ↦ ⟨hvFun (xSeq t),
      frankWolfeShortStep_mem_Icc hL (xSub t).property (hvFun (xSeq t)), rfl⟩⟩,
    fun _ ↦ rfl⟩

end FeasibilityDescent

/-! ### Isotropic quadratic coincidence and affine / scaling invariances -/

section QuadraticCoincidence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Segment expansion of an isotropic quadratic `z ↦ μ / 2 * ‖z - q‖ ^ 2 + c₀` along
`η ↦ (1 - η) • y + η • v`. -/
private lemma isotropicQuad_segment_eq (μ : ℝ) (q : E) (c₀ : ℝ) (y v : E) (η : ℝ) :
    μ / 2 * ‖(1 - η) • y + η • v - q‖ ^ 2 + c₀ =
      (μ / 2 * ‖y - q‖ ^ 2 + c₀) - η * ⟪μ • (y - q), y - v⟫_ℝ +
        (μ * ‖y - v‖ ^ 2) / 2 * η ^ 2 := by
  have hsub : (1 - η) • y + η • v - q = (y - q) - η • (y - v) := by module
  rw [hsub, norm_sub_sq_real, real_inner_smul_right, real_inner_smul_left, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- **Isotropic quadratic coincidence.** On any convex subset `X` of a real inner product space,
for every `0 < μ`, center `q : E`, and constant shift `c₀ : ℝ`, exact line-search Frank–Wolfe and
`μ`-short-step Frank–Wolfe define the exact same trajectories `x : ℕ → E` on
`f(z) = μ / 2 * ‖z - q‖ ^ 2 + c₀` with gradient `g(z) = μ • (z - q)`. -/
theorem isExactLineSearchFW_iff_isShortStepFW_isotropicQuad {X : Set E} (hX : Convex ℝ X)
    {μ : ℝ} (hμ : 0 < μ) (q : E) (c₀ : ℝ) (x : ℕ → E) :
    IsExactLineSearchFW X (fun z ↦ μ / 2 * ‖z - q‖ ^ 2 + c₀) (fun z ↦ μ • (z - q)) x ↔
      IsShortStepFW X μ (fun z ↦ μ • (z - q)) x := by
  set f : E → ℝ := fun z ↦ μ / 2 * ‖z - q‖ ^ 2 + c₀
  set g : E → E := fun z ↦ μ • (z - q)
  constructor
  · rintro ⟨v, γ, hseq, hmin⟩
    have hxX : ∀ t, x t ∈ X := hseq.mem hX
    let γ' : ℕ → ℝ := fun t ↦ frankWolfeShortStep μ (g (x t)) (x t) (v t)
    refine ⟨v, γ', ⟨hseq.init_mem, fun t ↦ ⟨hseq.oracle t,
      frankWolfeShortStep_mem_Icc hμ.le (hxX t) (hseq.oracle t), ?_⟩⟩, fun _ ↦ rfl⟩
    by_cases hvx : v t = x t
    · rw [hseq.step_eq t, hvx]
      module
    · have hA : 0 < μ * ‖x t - v t‖ ^ 2 :=
        mul_pos hμ (sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hvx))))
      have hG : 0 ≤ ⟪g (x t), x t - v t⟫_ℝ := (hseq.oracle t).inner_sub_nonneg (hxX t)
      have hmin_quad : IsMinOn
          (fun η : ℝ ↦ f (x t) - η * ⟪g (x t), x t - v t⟫_ℝ +
            (μ * ‖x t - v t‖ ^ 2) / 2 * η ^ 2) (Set.Icc 0 1) (γ t) := by
        convert hmin t using 1
        ext η
        exact (isotropicQuad_segment_eq μ q c₀ (x t) (v t) η).symm
      have hγ_eq : γ t = γ' t :=
        (isMinOn_quad_Icc_iff hG hA (hseq.step_mem_Icc t)).1 hmin_quad
      rw [← hγ_eq]
      exact hseq.step_eq t
  · rintro ⟨v, γ, hseq, hγ⟩
    have hxX : ∀ t, x t ∈ X := hseq.mem hX
    refine ⟨v, γ, hseq, fun t ↦ ?_⟩
    by_cases hvx : v t = x t
    · refine isMinOn_iff.2 fun η _ ↦ ?_
      have hconst : ∀ s : ℝ, (1 - s) • x t + s • v t = x t := fun s ↦ by
        rw [hvx]; module
      rw [hconst (γ t), hconst η]
    · have hA : 0 < μ * ‖x t - v t‖ ^ 2 :=
        mul_pos hμ (sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hvx))))
      have hG : 0 ≤ ⟪g (x t), x t - v t⟫_ℝ := (hseq.oracle t).inner_sub_nonneg (hxX t)
      have hmin_quad : IsMinOn
          (fun η : ℝ ↦ f (x t) - η * ⟪g (x t), x t - v t⟫_ℝ +
            (μ * ‖x t - v t‖ ^ 2) / 2 * η ^ 2) (Set.Icc 0 1) (γ t) :=
        (isMinOn_quad_Icc_iff hG hA (hseq.step_mem_Icc t)).2 (hγ t)
      convert hmin_quad using 1
      ext η
      exact isotropicQuad_segment_eq μ q c₀ (x t) (v t) η

/-- Specialization of `isExactLineSearchFW_iff_isShortStepFW_isotropicQuad` to `z ↦ ‖z - q‖ ^ 2`
(`μ = 2`, `c₀ = 0`) with gradient `z ↦ (2 : ℝ) • (z - q)`. -/
theorem isExactLineSearchFW_iff_isShortStepFW_norm_sub_sq {X : Set E} (hX : Convex ℝ X)
    (q : E) (x : ℕ → E) :
    IsExactLineSearchFW X (fun z ↦ ‖z - q‖ ^ 2) (fun z ↦ (2 : ℝ) • (z - q)) x ↔
      IsShortStepFW X 2 (fun z ↦ (2 : ℝ) • (z - q)) x := by
  have hfun : (fun z : E ↦ (2 : ℝ) / 2 * ‖z - q‖ ^ 2 + 0) = fun z ↦ ‖z - q‖ ^ 2 :=
    funext fun z ↦ by ring
  simpa [hfun] using isExactLineSearchFW_iff_isShortStepFW_isotropicQuad hX two_pos q 0 x

end QuadraticCoincidence

section LinearEquivInvariance

variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]

/-- Adjoint-paired linear-equivalence preimage invariance of `IsLinearMinOracle`. -/
theorem isLinearMinOracle_preimage_iff {Φ : E₁ ≃ₗ[ℝ] E₂} {Φ_adj : E₂ →ₗ[ℝ] E₁}
    (hadj : ∀ z u, ⟪Φ z, u⟫_ℝ = ⟪z, Φ_adj u⟫_ℝ) {X₂ : Set E₂} {g₂ : E₂} {v₁ : E₁} :
    IsLinearMinOracle (Φ ⁻¹' X₂) (Φ_adj g₂) v₁ ↔ IsLinearMinOracle X₂ g₂ (Φ v₁) := by
  have hinner : ∀ z : E₁, ⟪Φ_adj g₂, z⟫_ℝ = ⟪g₂, Φ z⟫_ℝ := fun z ↦ by
    rw [real_inner_comm, ← hadj z g₂, real_inner_comm]
  constructor
  · rintro ⟨hv₁, hle⟩
    refine ⟨hv₁, fun z₂ hz₂ ↦ ?_⟩
    have hz₁ : Φ.symm z₂ ∈ Φ ⁻¹' X₂ := by simpa using hz₂
    have h := hle (Φ.symm z₂) hz₁
    rwa [hinner v₁, hinner (Φ.symm z₂), Φ.apply_symm_apply] at h
  · rintro ⟨hv₂, hle⟩
    refine ⟨hv₂, fun z₁ hz₁ ↦ ?_⟩
    rw [hinner v₁, hinner z₁]
    exact hle (Φ z₁) hz₁

/-- Adjoint-paired linear-equivalence preimage invariance of `IsFrankWolfeSeq`. -/
theorem isFrankWolfeSeq_preimage_iff {Φ : E₁ ≃ₗ[ℝ] E₂} {Φ_adj : E₂ →ₗ[ℝ] E₁}
    (hadj : ∀ z u, ⟪Φ z, u⟫_ℝ = ⟪z, Φ_adj u⟫_ℝ) {X₂ : Set E₂} {g₂ : E₂ → E₂}
    {x v : ℕ → E₁} {γ : ℕ → ℝ} :
    IsFrankWolfeSeq (Φ ⁻¹' X₂) (fun z ↦ Φ_adj (g₂ (Φ z))) x v γ ↔
      IsFrankWolfeSeq X₂ g₂ (fun t ↦ Φ (x t)) (fun t ↦ Φ (v t)) γ := by
  simp only [isFrankWolfeSeq_iff, mem_preimage, isLinearMinOracle_preimage_iff hadj]
  refine and_congr_right fun _ ↦ forall_congr' fun t ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ?_
  rw [← Φ.injective.eq_iff, map_add, map_smul, map_smul]

/-- **Linear-equivalence invariance of `IsExactLineSearchFW`.** Under any linear equivalence
`Φ : E₁ ≃ₗ[ℝ] E₂` paired with `Φ_adj : E₂ →ₗ[ℝ] E₁` via `⟪Φ z, u⟫_ℝ = ⟪z, Φ_adj u⟫_ℝ`, pulling
back `(X₂, f₂, g₂)` along `Φ` transforms `IsExactLineSearchFW` trajectories via `t ↦ Φ (x t)`. -/
theorem isExactLineSearchFW_preimage_iff {Φ : E₁ ≃ₗ[ℝ] E₂} {Φ_adj : E₂ →ₗ[ℝ] E₁}
    (hadj : ∀ z u, ⟪Φ z, u⟫_ℝ = ⟪z, Φ_adj u⟫_ℝ) {X₂ : Set E₂} {f₂ : E₂ → ℝ} {g₂ : E₂ → E₂}
    {x : ℕ → E₁} :
    IsExactLineSearchFW (Φ ⁻¹' X₂) (fun z ↦ f₂ (Φ z)) (fun z ↦ Φ_adj (g₂ (Φ z))) x ↔
      IsExactLineSearchFW X₂ f₂ g₂ (fun t ↦ Φ (x t)) := by
  constructor
  · rintro ⟨v, γ, hseq, hmin⟩
    refine ⟨fun t ↦ Φ (v t), γ, (isFrankWolfeSeq_preimage_iff hadj).1 hseq, fun t ↦ ?_⟩
    convert hmin t using 1
    ext η
    simp [map_add, map_smul]
  · rintro ⟨v₂, γ, hseq₂, hmin₂⟩
    refine ⟨fun t ↦ Φ.symm (v₂ t), γ, ?_, fun t ↦ ?_⟩
    · rw [isFrankWolfeSeq_preimage_iff hadj]
      simpa using hseq₂
    · convert hmin₂ t using 1
      ext η
      simp [map_add, map_smul]

end LinearEquivInvariance

section ScalingInvariance

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Positive scalar rescaling of the gradient field preserves `IsFrankWolfeSeq`. -/
theorem isFrankWolfeSeq_smul_grad_iff {X : Set E} {g : E → E} {x v : ℕ → E} {γ : ℕ → ℝ}
    {α : ℝ} (hα : 0 < α) :
    IsFrankWolfeSeq X (fun z ↦ α • g z) x v γ ↔ IsFrankWolfeSeq X g x v γ := by
  simp only [isFrankWolfeSeq_iff, isLinearMinOracle_smul_iff hα]

/-- Positive affine rescaling `z ↦ α * f z + c₀` (`0 < α`) with gradient `z ↦ α • g z` leaves
`IsExactLineSearchFW` invariant. -/
theorem isExactLineSearchFW_const_mul_add_iff {X : Set E} {f : E → ℝ} {g : E → E} {x : ℕ → E}
    {α : ℝ} (hα : 0 < α) (c₀ : ℝ) :
    IsExactLineSearchFW X (fun z ↦ α * f z + c₀) (fun z ↦ α • g z) x ↔
      IsExactLineSearchFW X f g x := by
  simp only [isExactLineSearchFW_iff, isFrankWolfeSeq_smul_grad_iff hα, isMinOn_iff,
    add_le_add_iff_right, mul_le_mul_iff_right₀ hα]

/-- Positive linear rescaling `z ↦ α * f z` (`0 < α`) with gradient `z ↦ α • g z` leaves
`IsExactLineSearchFW` invariant. -/
theorem isExactLineSearchFW_const_mul_iff {X : Set E} {f : E → ℝ} {g : E → E} {x : ℕ → E}
    {α : ℝ} (hα : 0 < α) :
    IsExactLineSearchFW X (fun z ↦ α * f z) (fun z ↦ α • g z) x ↔
      IsExactLineSearchFW X f g x := by
  simpa using isExactLineSearchFW_const_mul_add_iff (X := X) (f := f) (g := g) (x := x) hα 0

/-- Positive simultaneous rescaling `(L, g) ↦ (α * L, α • g)` (`0 < α`) leaves `IsShortStepFW`
invariant. -/
theorem isShortStepFW_const_mul_iff {X : Set E} {L : ℝ} {g : E → E} {x : ℕ → E}
    {α : ℝ} (hα : 0 < α) :
    IsShortStepFW X (α * L) (fun z ↦ α • g z) x ↔ IsShortStepFW X L g x := by
  simp only [isShortStepFW_iff, isFrankWolfeSeq_smul_grad_iff hα,
    frankWolfeShortStep_const_mul hα.ne']

private lemma preimage_inv_smul_closedBall_one {R : ℝ} (hR : 0 < R) :
    (fun z : E ↦ R⁻¹ • z) ⁻¹' closedBall (0 : E) 1 = closedBall (0 : E) R := by
  ext z
  rw [mem_preimage, mem_closedBall_zero_iff, mem_closedBall_zero_iff, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.2 hR.le), inv_mul_le_iff₀ hR, mul_one]

/-- Homothety invariance of `frankWolfeShortStep` under spatial rescaling `z ↦ R⁻¹ • z`. -/
theorem frankWolfeShortStep_homothety (R L : ℝ) (g x v : E) :
    frankWolfeShortStep (R⁻¹ ^ 2 * L) (R⁻¹ • g) x v =
      frankWolfeShortStep L g (R⁻¹ • x) (R⁻¹ • v) := by
  rw [frankWolfeShortStep_def, frankWolfeShortStep_def, ← smul_sub, real_inner_smul_left,
    real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring_nf

/-- Closed-ball radius homothety (`0 < R`) for `IsExactLineSearchFW`: optimizing
`z ↦ f (R⁻¹ • z)` on `Metric.closedBall 0 R` is equivalent to optimizing `f` on
`Metric.closedBall 0 1` along `t ↦ R⁻¹ • x t`. -/
theorem isExactLineSearchFW_closedBall_homothety_iff {f : E → ℝ} {g : E → E} {x : ℕ → E}
    {R : ℝ} (hR : 0 < R) :
    IsExactLineSearchFW (closedBall (0 : E) R) (fun z ↦ f (R⁻¹ • z))
      (fun z ↦ R⁻¹ • g (R⁻¹ • z)) x ↔
      IsExactLineSearchFW (closedBall (0 : E) 1) f g (fun t ↦ R⁻¹ • x t) := by
  let Φ : E ≃ₗ[ℝ] E := DistribMulAction.toLinearEquiv ℝ E (Units.mk0 R⁻¹ (inv_ne_zero hR.ne'))
  let Φ_adj : E →ₗ[ℝ] E := R⁻¹ • LinearMap.id
  have hadj : ∀ z u : E, ⟪Φ z, u⟫_ℝ = ⟪z, Φ_adj u⟫_ℝ := fun z u ↦ by
    simp [Φ, Φ_adj, real_inner_smul_left, real_inner_smul_right]
  have hpre : Φ ⁻¹' closedBall (0 : E) 1 = closedBall (0 : E) R :=
    preimage_inv_smul_closedBall_one hR
  simpa [Φ, Φ_adj, hpre] using
    isExactLineSearchFW_preimage_iff hadj (X₂ := closedBall (0 : E) 1) (f₂ := f) (g₂ := g) (x := x)

/-- Closed-ball radius homothety (`0 < R`) for `IsShortStepFW`: running `(R⁻¹ ^ 2 * L)`-short-step
Frank–Wolfe on `Metric.closedBall 0 R` with gradient `z ↦ R⁻¹ • g (R⁻¹ • z)` is equivalent to
running `L`-short-step Frank–Wolfe on `Metric.closedBall 0 1` along `t ↦ R⁻¹ • x t`. -/
theorem isShortStepFW_closedBall_homothety_iff {L : ℝ} {g : E → E} {x : ℕ → E}
    {R : ℝ} (hR : 0 < R) :
    IsShortStepFW (closedBall (0 : E) R) (R⁻¹ ^ 2 * L) (fun z ↦ R⁻¹ • g (R⁻¹ • z)) x ↔
      IsShortStepFW (closedBall (0 : E) 1) L g (fun t ↦ R⁻¹ • x t) := by
  let Φ : E ≃ₗ[ℝ] E := DistribMulAction.toLinearEquiv ℝ E (Units.mk0 R⁻¹ (inv_ne_zero hR.ne'))
  let Φ_adj : E →ₗ[ℝ] E := R⁻¹ • LinearMap.id
  have hadj : ∀ z u : E, ⟪Φ z, u⟫_ℝ = ⟪z, Φ_adj u⟫_ℝ := fun z u ↦ by
    simp [Φ, Φ_adj, real_inner_smul_left, real_inner_smul_right]
  have hpre : Φ ⁻¹' closedBall (0 : E) 1 = closedBall (0 : E) R :=
    preimage_inv_smul_closedBall_one hR
  constructor
  · rintro ⟨v, γ, hseq, hγ⟩
    have hseq' : IsFrankWolfeSeq (closedBall (0 : E) 1) g (fun t ↦ R⁻¹ • x t)
        (fun t ↦ R⁻¹ • v t) γ := by
      have h1 : IsFrankWolfeSeq (Φ ⁻¹' closedBall (0 : E) 1)
          (fun z ↦ Φ_adj (g (Φ z))) x v γ := by simpa [Φ, Φ_adj, hpre] using hseq
      simpa [Φ] using (isFrankWolfeSeq_preimage_iff hadj).1 h1
    refine ⟨fun t ↦ R⁻¹ • v t, γ, hseq', fun t ↦ ?_⟩
    rw [hγ t, frankWolfeShortStep_homothety]
  · rintro ⟨v₂, γ, hseq₂, hγ₂⟩
    let v : ℕ → E := fun t ↦ R • v₂ t
    have hv : (fun t ↦ R⁻¹ • v t) = v₂ := funext fun t ↦ inv_smul_smul₀ hR.ne' (v₂ t)
    have hseq : IsFrankWolfeSeq (closedBall (0 : E) R) (fun z ↦ R⁻¹ • g (R⁻¹ • z)) x v γ := by
      have h2 : IsFrankWolfeSeq (closedBall (0 : E) 1) g (fun t ↦ Φ (x t))
          (fun t ↦ Φ (v t)) γ := by simpa [Φ, hv] using hseq₂
      simpa [Φ, Φ_adj, hpre] using (isFrankWolfeSeq_preimage_iff hadj).2 h2
    refine ⟨v, γ, hseq, fun t ↦ ?_⟩
    rw [hγ₂ t, frankWolfeShortStep_homothety, inv_smul_smul₀ hR.ne']

end ScalingInvariance

/-! ### Positive, negative, and sharpness witnesses on `ℝ` -/

section Witnesses

private lemma isLinearMinOracle_icc_neg_four_iff {v : ℝ} :
    IsLinearMinOracle (Set.Icc (-1 : ℝ) 1) (-4 : ℝ) v ↔ v = 1 := by
  rw [isLinearMinOracle_iff]
  constructor
  · rintro ⟨⟨_, hv_hi⟩, hle⟩
    have h1 := hle 1 ⟨by norm_num, le_rfl⟩
    simp only [inner, RCLike.re_to_real, star_trivial] at h1
    linarith
  · rintro rfl
    refine ⟨⟨by norm_num, le_rfl⟩, fun z hz ↦ ?_⟩
    simp only [inner, RCLike.re_to_real, star_trivial]
    linarith [hz.2]

private lemma isFrankWolfeSeq_icc_const_neg_one_zero {v γ : ℕ → ℝ}
    (hseq : IsFrankWolfeSeq (Set.Icc (-1 : ℝ) 1) (fun z : ℝ ↦ 2 * (z - 1)) (fun _ ↦ -1) v γ) :
    v 0 = 1 ∧ γ 0 = 0 := by
  have hor0 : IsLinearMinOracle (Set.Icc (-1 : ℝ) 1) (2 * (-1 - 1)) (v 0) := hseq.oracle 0
  have hg0 : (2 : ℝ) * (-1 - 1) = -4 := by norm_num
  rw [hg0, isLinearMinOracle_icc_neg_four_iff] at hor0
  have hstep0 : (-1 : ℝ) = (1 - γ 0) • (-1 : ℝ) + γ 0 • v 0 := hseq.step_eq 0
  rw [hor0] at hstep0
  simp only [smul_eq_mul] at hstep0
  exact ⟨hor0, by linarith⟩

/-- Concrete positive witness for `IsShortStepFW` on `Set.Icc (-1 : ℝ) 1` with `L = 2` and
gradient `z ↦ 2 * (z - 1)` of `z ↦ (z - 1) ^ 2`: starting at `-1`, the trajectory jumps to the
minimizer `1` in a single step and stays at `1`. -/
theorem isShortStepFW_icc_sq_sub_one :
    IsShortStepFW (Set.Icc (-1 : ℝ) 1) 2 (fun z : ℝ ↦ 2 * (z - 1))
      (fun t ↦ if t = 0 then -1 else 1) := by
  refine ⟨fun _ ↦ 1, fun t ↦ if t = 0 then 1 else 0, ⟨by norm_num, fun t ↦ ?_⟩, fun t ↦ ?_⟩
  · cases t with
    | zero =>
      refine ⟨?_, ⟨zero_le_one, le_rfl⟩, by norm_num⟩
      have hg0 : (2 : ℝ) * (-1 - 1) = -4 := by norm_num
      simp only [↓reduceIte, hg0, isLinearMinOracle_icc_neg_four_iff]
    | succ n =>
      exact ⟨by simp, ⟨le_rfl, zero_le_one⟩, by simp⟩
  · cases t with
    | zero =>
      simp only [↓reduceIte, frankWolfeShortStep_def, inner, RCLike.re_to_real, star_trivial,
        Real.norm_eq_abs]
      norm_num
    | succ n =>
      simp

/-- Concrete positive witness for `IsExactLineSearchFW` on `Set.Icc (-1 : ℝ) 1` for
`f(z) = (z - 1) ^ 2` with gradient `g(z) = 2 * (z - 1)`: starting at `-1`, exact line search jumps
to `1` in one step and remains at `1`. -/
theorem isExactLineSearchFW_icc_sq_sub_one :
    IsExactLineSearchFW (Set.Icc (-1 : ℝ) 1) (fun z : ℝ ↦ (z - 1) ^ 2)
      (fun z : ℝ ↦ 2 * (z - 1)) (fun t ↦ if t = 0 then -1 else 1) := by
  have hobj : (fun z : ℝ ↦ (z - 1) ^ 2) = fun z : ℝ ↦ ‖z - 1‖ ^ 2 :=
    funext fun z ↦ (Real.norm_eq_abs (z - 1) ▸ (sq_abs (z - 1)).symm)
  have hgrad : (fun z : ℝ ↦ (2 : ℝ) * (z - 1)) = fun z : ℝ ↦ (2 : ℝ) • (z - 1) :=
    funext fun z ↦ (smul_eq_mul 2 (z - 1)).symm
  rw [hobj, hgrad, isExactLineSearchFW_iff_isShortStepFW_norm_sub_sq (convex_Icc (-1) 1) 1]
  simpa [← hgrad] using isShortStepFW_icc_sq_sub_one

/-- Negative witness: the constant feasible sequence `t ↦ -1` in `Set.Icc (-1 : ℝ) 1` is not an
`IsExactLineSearchFW` trajectory for `f(z) = (z - 1) ^ 2` and `g(z) = 2 * (z - 1)`. -/
theorem not_isExactLineSearchFW_icc_const_neg_one :
    ¬ IsExactLineSearchFW (Set.Icc (-1 : ℝ) 1) (fun z : ℝ ↦ (z - 1) ^ 2)
        (fun z : ℝ ↦ 2 * (z - 1)) (fun _ ↦ -1) := by
  rintro ⟨v, γ, hseq, hmin⟩
  obtain ⟨hor0, hγ0⟩ := isFrankWolfeSeq_icc_const_neg_one_zero hseq
  have hmin0 := isMinOn_iff.1 (hmin 0) 1 ⟨zero_le_one, le_rfl⟩
  rw [hor0, hγ0] at hmin0
  norm_num at hmin0

/-- Negative witness: for every `0 < L`, the constant feasible sequence `t ↦ -1` in
`Set.Icc (-1 : ℝ) 1` is not an `IsShortStepFW` trajectory for `g(z) = 2 * (z - 1)`. -/
theorem not_isShortStepFW_icc_const_neg_one {L : ℝ} (hL : 0 < L) :
    ¬ IsShortStepFW (Set.Icc (-1 : ℝ) 1) L (fun z : ℝ ↦ 2 * (z - 1)) (fun _ ↦ -1) := by
  rintro ⟨v, γ, hseq, hγ⟩
  obtain ⟨hor0, hγ0⟩ := isFrankWolfeSeq_icc_const_neg_one_zero hseq
  have hγ_pos : 0 < γ 0 := by
    have hγ_eq : γ 0 = frankWolfeShortStep L (2 * (-1 - 1)) (-1) (v 0) := hγ 0
    rw [hγ_eq, hor0, frankWolfeShortStep_def]
    simp only [inner, RCLike.re_to_real, star_trivial, Real.norm_eq_abs]
    have hnum : (-1 - (1 : ℝ)) * (2 * (-1 - 1)) = 8 := by norm_num
    have hsq : |-1 - (1 : ℝ)| ^ 2 = 4 := by norm_num
    rw [hnum, hsq]
    exact lt_min zero_lt_one (by positivity)
  linarith

/-- Sharpness witness for `0 < μ` in `isExactLineSearchFW_iff_isShortStepFW_isotropicQuad`: at
`L = 0`, `frankWolfeShortStep` collapses to `0`, so the stationary sequence `t ↦ -1` satisfies
`IsShortStepFW` despite failing `IsExactLineSearchFW` for `f(z) = (z - 1) ^ 2`. -/
theorem isShortStepFW_zero_icc_const_neg_one :
    IsShortStepFW (Set.Icc (-1 : ℝ) 1) 0 (fun z : ℝ ↦ 2 * (z - 1)) (fun _ ↦ -1) := by
  refine ⟨fun _ ↦ 1, fun _ ↦ 0, ⟨by norm_num, fun _ ↦ ⟨?_, ⟨le_rfl, zero_le_one⟩, by simp⟩⟩,
    fun _ ↦ by simp⟩
  change IsLinearMinOracle (Set.Icc (-1 : ℝ) 1) (2 * (-1 - 1)) 1
  have hg0 : (2 : ℝ) * (-1 - 1) = -4 := by norm_num
  rw [hg0, isLinearMinOracle_icc_neg_four_iff]

end Witnesses

end Optimization
