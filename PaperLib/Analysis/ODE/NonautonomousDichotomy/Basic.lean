/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.Wronskian
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Nonautonomous Topological Conjugacy and Exponential Dichotomies

Foundational definitions and structural results for nonautonomous topological conjugacies and
uniform/nonuniform exponential dichotomies on real Banach spaces:

* `ODE.IsNonautonomousTopologicalConjugacy`, `ODE.IsLocalNonautonomousTopologicalConjugacy`:
  global and local nonautonomous topological conjugacies between time-dependent ODEs
  `x'(t) = f(t, x(t))` and `y'(t) = g(t, y(t))`, together with equivalence-relation properties,
  local restriction, and slice homeomorphisms.
* `ODE.HasNonuniformExpDichotomy`, `ODE.HasUniformExpDichotomy`: nonuniform (`0 ≤ ε < α`) and
  uniform (`ε = 0`) exponential dichotomies for a continuous operator family `A : ℝ → E →L[ℝ] E`
  and projection family `P : ℝ → E →L[ℝ] E` via `TauCeti.linearPropagator`.
* `ODE.eq_zero_of_hasNonuniformExpDichotomy_of_bdd`: uniqueness of the trivial globally bounded
  homogeneous solution under a nonuniform exponential dichotomy.
* `ODE.hasUniformExpDichotomy_const_of_bounds`,
  `ODE.hasUniformExpDichotomy_const_of_pointwise_bounds`,
  `ODE.toEuclideanCLM_fundamentalMatrix_mul_inv_eq_linearPropagator`: autonomous constant-operator
  dichotomy specializations and finite-dimensional fundamental-matrix propagator bridge.
* `ODE.diagNegOneOne_hasUniformExpDichotomy`, `ODE.not_hasNonuniformExpDichotomy_zero`,
  `ODE.exists_smooth_scalar_bdd_sol_of_dichotomy_exponent_ge`: concrete diagonal dichotomy
  witness, zero-system refutation, and sharpness witness for `ε < α`.

## References

* Weijie Lu, Manuel Pinto, Y-H Xia, *Higher regularity of homeomorphisms in the Hartman-Grobman
  theorem and a conjecture on its sharpness*, arXiv:2201.12945 (2022) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Matrix.Norms.Operator Topology

namespace ODE

/-! ### 1. Nonautonomous Topological Conjugacy -/

section TopologicalConjugacy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A pair `(H, G)` of time-dependent maps `ℝ → E → E` is a **global nonautonomous topological
conjugacy** from `x'(t) = f(t, x(t))` to `y'(t) = g(t, y(t))` if each slice `H t` and `G t` are
continuous mutual inverses on `E`, both displacements `‖H t x - x‖` and `‖G t y - y‖` are
uniformly bounded on `ℝ × E`, and `(H, G)` maps differentiable solutions on every open set
`I ⊆ ℝ` (including global solutions on `ℝ`) to differentiable solutions of the target system. -/
def IsNonautonomousTopologicalConjugacy (f g H G : ℝ → E → E) : Prop :=
  (∀ t : ℝ, Continuous (H t) ∧ Continuous (G t) ∧
    (∀ x : E, G t (H t x) = x) ∧ (∀ y : E, H t (G t y) = y)) ∧
  (∃ C_H C_G : ℝ, (∀ t : ℝ, ∀ x : E, ‖H t x - x‖ ≤ C_H) ∧
    (∀ t : ℝ, ∀ y : E, ‖G t y - y‖ ≤ C_G)) ∧
  (∀ I : Set ℝ, IsOpen I → ∀ x : ℝ → E,
    (∀ t ∈ I, HasDerivAt x (f t (x t)) t) →
    ∀ t ∈ I, HasDerivAt (fun s ↦ H s (x s)) (g t (H t (x t))) t) ∧
  (∀ I : Set ℝ, IsOpen I → ∀ y : ℝ → E,
    (∀ t ∈ I, HasDerivAt y (g t (y t)) t) →
    ∀ t ∈ I, HasDerivAt (fun s ↦ G s (y s)) (f t (G t (y t))) t)

/-- Definitional unfolding of `ODE.IsNonautonomousTopologicalConjugacy`. -/
theorem isNonautonomousTopologicalConjugacy_def (f g H G : ℝ → E → E) :
    IsNonautonomousTopologicalConjugacy f g H G =
      ((∀ t : ℝ, Continuous (H t) ∧ Continuous (G t) ∧
        (∀ x : E, G t (H t x) = x) ∧ (∀ y : E, H t (G t y) = y)) ∧
      (∃ C_H C_G : ℝ, (∀ t : ℝ, ∀ x : E, ‖H t x - x‖ ≤ C_H) ∧
        (∀ t : ℝ, ∀ y : E, ‖G t y - y‖ ≤ C_G)) ∧
      (∀ I : Set ℝ, IsOpen I → ∀ x : ℝ → E,
        (∀ t ∈ I, HasDerivAt x (f t (x t)) t) →
        ∀ t ∈ I, HasDerivAt (fun s ↦ H s (x s)) (g t (H t (x t))) t) ∧
      (∀ I : Set ℝ, IsOpen I → ∀ y : ℝ → E,
        (∀ t ∈ I, HasDerivAt y (g t (y t)) t) →
        ∀ t ∈ I, HasDerivAt (fun s ↦ G s (y s)) (f t (G t (y t))) t)) := rfl

/-- Characterization of `ODE.IsNonautonomousTopologicalConjugacy`. -/
@[grind =]
theorem isNonautonomousTopologicalConjugacy_iff {f g H G : ℝ → E → E} :
    IsNonautonomousTopologicalConjugacy f g H G ↔
      (∀ t : ℝ, Continuous (H t) ∧ Continuous (G t) ∧
        (∀ x : E, G t (H t x) = x) ∧ (∀ y : E, H t (G t y) = y)) ∧
      (∃ C_H C_G : ℝ, (∀ t : ℝ, ∀ x : E, ‖H t x - x‖ ≤ C_H) ∧
        (∀ t : ℝ, ∀ y : E, ‖G t y - y‖ ≤ C_G)) ∧
      (∀ I : Set ℝ, IsOpen I → ∀ x : ℝ → E,
        (∀ t ∈ I, HasDerivAt x (f t (x t)) t) →
        ∀ t ∈ I, HasDerivAt (fun s ↦ H s (x s)) (g t (H t (x t))) t) ∧
      (∀ I : Set ℝ, IsOpen I → ∀ y : ℝ → E,
        (∀ t ∈ I, HasDerivAt y (g t (y t)) t) →
        ∀ t ∈ I, HasDerivAt (fun s ↦ G s (y s)) (f t (G t (y t))) t) := Iff.rfl

/-- A pair `(H, G)` is a **local nonautonomous topological conjugacy on `S ⊆ E`** from
`x'(t) = f(t, x(t))` to `y'(t) = g(t, y(t))` if `H t` and `G t` are global continuous mutual
inverses with uniformly bounded displacements, and on every open set `I ⊆ ℝ`, solutions `x` of
`x' = f(t, x)` remaining in `S` map via `H` to solutions of `y' = g(t, y)` on `I`, while
solutions `y` of `y' = g(t, y)` with `G(t, y(t)) ∈ S` map via `G` to solutions of `x' = f(t, x)`
on `I`. -/
def IsLocalNonautonomousTopologicalConjugacy (S : Set E) (f g H G : ℝ → E → E) : Prop :=
  (∀ t : ℝ, Continuous (H t) ∧ Continuous (G t) ∧
    (∀ x : E, G t (H t x) = x) ∧ (∀ y : E, H t (G t y) = y)) ∧
  (∃ C_H C_G : ℝ, (∀ t : ℝ, ∀ x : E, ‖H t x - x‖ ≤ C_H) ∧
    (∀ t : ℝ, ∀ y : E, ‖G t y - y‖ ≤ C_G)) ∧
  (∀ I : Set ℝ, IsOpen I → ∀ x : ℝ → E,
    (∀ t ∈ I, x t ∈ S ∧ HasDerivAt x (f t (x t)) t) →
    ∀ t ∈ I, HasDerivAt (fun s ↦ H s (x s)) (g t (H t (x t))) t) ∧
  (∀ I : Set ℝ, IsOpen I → ∀ y : ℝ → E,
    (∀ t ∈ I, G t (y t) ∈ S ∧ HasDerivAt y (g t (y t)) t) →
    ∀ t ∈ I, HasDerivAt (fun s ↦ G s (y s)) (f t (G t (y t))) t)

/-- Definitional unfolding of `ODE.IsLocalNonautonomousTopologicalConjugacy`. -/
theorem isLocalNonautonomousTopologicalConjugacy_def (S : Set E) (f g H G : ℝ → E → E) :
    IsLocalNonautonomousTopologicalConjugacy S f g H G =
      ((∀ t : ℝ, Continuous (H t) ∧ Continuous (G t) ∧
        (∀ x : E, G t (H t x) = x) ∧ (∀ y : E, H t (G t y) = y)) ∧
      (∃ C_H C_G : ℝ, (∀ t : ℝ, ∀ x : E, ‖H t x - x‖ ≤ C_H) ∧
        (∀ t : ℝ, ∀ y : E, ‖G t y - y‖ ≤ C_G)) ∧
      (∀ I : Set ℝ, IsOpen I → ∀ x : ℝ → E,
        (∀ t ∈ I, x t ∈ S ∧ HasDerivAt x (f t (x t)) t) →
        ∀ t ∈ I, HasDerivAt (fun s ↦ H s (x s)) (g t (H t (x t))) t) ∧
      (∀ I : Set ℝ, IsOpen I → ∀ y : ℝ → E,
        (∀ t ∈ I, G t (y t) ∈ S ∧ HasDerivAt y (g t (y t)) t) →
        ∀ t ∈ I, HasDerivAt (fun s ↦ G s (y s)) (f t (G t (y t))) t)) := rfl

/-- Characterization of `ODE.IsLocalNonautonomousTopologicalConjugacy`. -/
@[grind =]
theorem isLocalNonautonomousTopologicalConjugacy_iff {S : Set E} {f g H G : ℝ → E → E} :
    IsLocalNonautonomousTopologicalConjugacy S f g H G ↔
      (∀ t : ℝ, Continuous (H t) ∧ Continuous (G t) ∧
        (∀ x : E, G t (H t x) = x) ∧ (∀ y : E, H t (G t y) = y)) ∧
      (∃ C_H C_G : ℝ, (∀ t : ℝ, ∀ x : E, ‖H t x - x‖ ≤ C_H) ∧
        (∀ t : ℝ, ∀ y : E, ‖G t y - y‖ ≤ C_G)) ∧
      (∀ I : Set ℝ, IsOpen I → ∀ x : ℝ → E,
        (∀ t ∈ I, x t ∈ S ∧ HasDerivAt x (f t (x t)) t) →
        ∀ t ∈ I, HasDerivAt (fun s ↦ H s (x s)) (g t (H t (x t))) t) ∧
      (∀ I : Set ℝ, IsOpen I → ∀ y : ℝ → E,
        (∀ t ∈ I, G t (y t) ∈ S ∧ HasDerivAt y (g t (y t)) t) →
        ∀ t ∈ I, HasDerivAt (fun s ↦ G s (y s)) (f t (G t (y t))) t) := Iff.rfl

/-- Time-slice homeomorphism `E ≃ₜ E` extracted from a global nonautonomous topological
conjugacy at time `t`. -/
def IsNonautonomousTopologicalConjugacy.homeomorphAt {f g H G : ℝ → E → E}
    (h : IsNonautonomousTopologicalConjugacy f g H G) (t : ℝ) : E ≃ₜ E where
  toFun := H t
  invFun := G t
  left_inv := (h.1 t).2.2.1
  right_inv := (h.1 t).2.2.2
  continuous_toFun := (h.1 t).1
  continuous_invFun := (h.1 t).2.1

@[simp]
theorem IsNonautonomousTopologicalConjugacy.homeomorphAt_apply {f g H G : ℝ → E → E}
    (h : IsNonautonomousTopologicalConjugacy f g H G) (t : ℝ) (x : E) :
    h.homeomorphAt t x = H t x := rfl

@[simp]
theorem IsNonautonomousTopologicalConjugacy.homeomorphAt_symm_apply {f g H G : ℝ → E → E}
    (h : IsNonautonomousTopologicalConjugacy f g H G) (t : ℝ) (y : E) :
    (h.homeomorphAt t).symm y = G t y := rfl

/-- Time-slice homeomorphism `E ≃ₜ E` extracted from a local nonautonomous topological
conjugacy at time `t`. -/
def IsLocalNonautonomousTopologicalConjugacy.homeomorphAt {S : Set E} {f g H G : ℝ → E → E}
    (h : IsLocalNonautonomousTopologicalConjugacy S f g H G) (t : ℝ) : E ≃ₜ E where
  toFun := H t
  invFun := G t
  left_inv := (h.1 t).2.2.1
  right_inv := (h.1 t).2.2.2
  continuous_toFun := (h.1 t).1
  continuous_invFun := (h.1 t).2.1

@[simp]
theorem IsLocalNonautonomousTopologicalConjugacy.homeomorphAt_apply {S : Set E}
    {f g H G : ℝ → E → E} (h : IsLocalNonautonomousTopologicalConjugacy S f g H G)
    (t : ℝ) (x : E) :
    h.homeomorphAt t x = H t x := rfl

@[simp]
theorem IsLocalNonautonomousTopologicalConjugacy.homeomorphAt_symm_apply {S : Set E}
    {f g H G : ℝ → E → E} (h : IsLocalNonautonomousTopologicalConjugacy S f g H G)
    (t : ℝ) (y : E) :
    (h.homeomorphAt t).symm y = G t y := rfl

/-- Under a global conjugacy `(H, G)` from `f` to `g`, every global solution `x` of `x' = f(t, x)`
maps via `H` to a global solution of `y' = g(t, y)`. -/
theorem IsNonautonomousTopologicalConjugacy.map_global_sol_forward {f g H G : ℝ → E → E}
    (h : IsNonautonomousTopologicalConjugacy f g H G) {x : ℝ → E}
    (hx : ∀ t : ℝ, HasDerivAt x (f t (x t)) t) :
    ∀ t : ℝ, HasDerivAt (fun s ↦ H s (x s)) (g t (H t (x t))) t := fun t ↦
  h.2.2.1 Set.univ isOpen_univ x (fun s _ ↦ hx s) t (Set.mem_univ t)

/-- Under a global conjugacy `(H, G)` from `f` to `g`, every global solution `y` of `y' = g(t, y)`
maps via `G` to a global solution of `x' = f(t, x)`. -/
theorem IsNonautonomousTopologicalConjugacy.map_global_sol_backward {f g H G : ℝ → E → E}
    (h : IsNonautonomousTopologicalConjugacy f g H G) {y : ℝ → E}
    (hy : ∀ t : ℝ, HasDerivAt y (g t (y t)) t) :
    ∀ t : ℝ, HasDerivAt (fun s ↦ G s (y s)) (f t (G t (y t))) t := fun t ↦
  h.2.2.2 Set.univ isOpen_univ y (fun s _ ↦ hy s) t (Set.mem_univ t)

/-- Reflexivity of global nonautonomous topological conjugacy via the identity map. -/
theorem isNonautonomousTopologicalConjugacy_refl (f : ℝ → E → E) :
    IsNonautonomousTopologicalConjugacy f f (fun _ x ↦ x) (fun _ y ↦ y) :=
  ⟨fun _ ↦ ⟨continuous_id, continuous_id, fun _ ↦ rfl, fun _ ↦ rfl⟩,
    ⟨0, 0, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩,
    fun _ _ _ hx t ht ↦ hx t ht, fun _ _ _ hy t ht ↦ hy t ht⟩

/-- Symmetry of global nonautonomous topological conjugacy by swapping `(H, G)`. -/
theorem IsNonautonomousTopologicalConjugacy.symm {f g H G : ℝ → E → E}
    (h : IsNonautonomousTopologicalConjugacy f g H G) :
    IsNonautonomousTopologicalConjugacy g f G H :=
  ⟨fun t ↦ ⟨(h.1 t).2.1, (h.1 t).1, (h.1 t).2.2.2, (h.1 t).2.2.1⟩,
    ⟨h.2.1.choose_spec.choose, h.2.1.choose, h.2.1.choose_spec.choose_spec.2,
      h.2.1.choose_spec.choose_spec.1⟩,
    h.2.2.2, h.2.2.1⟩

/-- Transitivity of global nonautonomous topological conjugacy by time-slice composition. -/
theorem IsNonautonomousTopologicalConjugacy.trans {f g k H₁ G₁ H₂ G₂ : ℝ → E → E}
    (h₁ : IsNonautonomousTopologicalConjugacy f g H₁ G₁)
    (h₂ : IsNonautonomousTopologicalConjugacy g k H₂ G₂) :
    IsNonautonomousTopologicalConjugacy f k
      (fun t x ↦ H₂ t (H₁ t x)) (fun t z ↦ G₁ t (G₂ t z)) := by
  refine ⟨fun t ↦ ⟨(h₂.1 t).1.comp (h₁.1 t).1, (h₁.1 t).2.1.comp (h₂.1 t).2.1,
    fun x ↦ by dsimp only; rw [(h₂.1 t).2.2.1, (h₁.1 t).2.2.1],
    fun z ↦ by dsimp only; rw [(h₁.1 t).2.2.2, (h₂.1 t).2.2.2]⟩, ?_,
    fun I hI x hx ↦ h₂.2.2.1 I hI _ (h₁.2.2.1 I hI x hx),
    fun I hI z hz ↦ h₁.2.2.2 I hI _ (h₂.2.2.2 I hI z hz)⟩
  obtain ⟨CH₁, CG₁, hH₁, hG₁⟩ := h₁.2.1
  obtain ⟨CH₂, CG₂, hH₂, hG₂⟩ := h₂.2.1
  refine ⟨CH₁ + CH₂, CG₁ + CG₂, fun t x ↦ ?_, fun t z ↦ ?_⟩
  · calc ‖H₂ t (H₁ t x) - x‖
        = ‖(H₂ t (H₁ t x) - H₁ t x) + (H₁ t x - x)‖ := by abel_nf
      _ ≤ ‖H₂ t (H₁ t x) - H₁ t x‖ + ‖H₁ t x - x‖ := norm_add_le _ _
      _ ≤ CH₂ + CH₁ := add_le_add (hH₂ t _) (hH₁ t x)
      _ = CH₁ + CH₂ := add_comm _ _
  · calc ‖G₁ t (G₂ t z) - z‖
        = ‖(G₁ t (G₂ t z) - G₂ t z) + (G₂ t z - z)‖ := by abel_nf
      _ ≤ ‖G₁ t (G₂ t z) - G₂ t z‖ + ‖G₂ t z - z‖ := norm_add_le _ _
      _ ≤ CG₁ + CG₂ := add_le_add (hG₁ t _) (hG₂ t z)

/-- Every global nonautonomous topological conjugacy restricts to a local nonautonomous topological
conjugacy on any subset `S ⊆ E`. -/
theorem IsNonautonomousTopologicalConjugacy.toLocal {f g H G : ℝ → E → E}
    (h : IsNonautonomousTopologicalConjugacy f g H G) (S : Set E) :
    IsLocalNonautonomousTopologicalConjugacy S f g H G :=
  ⟨h.1, h.2.1, fun I hI x hx ↦ h.2.2.1 I hI x fun t ht ↦ (hx t ht).2,
    fun I hI y hy ↦ h.2.2.2 I hI y fun t ht ↦ (hy t ht).2⟩

end TopologicalConjugacy

/-! ### 2. Uniform and Nonuniform Exponential Dichotomies -/

section ExponentialDichotomy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `(A, P)` has a **nonuniform exponential dichotomy** on `ℝ` with constants `K > 0`, `α > 0`,
and nonuniformity exponent `0 ≤ ε < α` if `P(s)` is an idempotent intertwining the linear
propagator `U(t, s) = TauCeti.linearPropagator A t s`, `‖U(t, s) P(s)‖ ≤ K exp (-α(t-s) + ε|s|)`
for `s ≤ t`, and `‖U(t, s) (1 - P(s))‖ ≤ K exp (α(t-s) + ε|s|)` for `t ≤ s`. -/
def HasNonuniformExpDichotomy (A P : ℝ → E →L[ℝ] E) (K α ε : ℝ) : Prop :=
  0 < K ∧ 0 < α ∧ 0 ≤ ε ∧ ε < α ∧
  (∀ s : ℝ, P s * P s = P s) ∧
  (∀ t s : ℝ, TauCeti.linearPropagator A t s * P s = P t * TauCeti.linearPropagator A t s) ∧
  (∀ t s : ℝ, s ≤ t →
    ‖TauCeti.linearPropagator A t s * P s‖ ≤ K * Real.exp (-α * (t - s) + ε * |s|)) ∧
  (∀ t s : ℝ, t ≤ s →
    ‖TauCeti.linearPropagator A t s * (1 - P s)‖ ≤ K * Real.exp (α * (t - s) + ε * |s|))

/-- Definitional unfolding of `ODE.HasNonuniformExpDichotomy`. -/
theorem hasNonuniformExpDichotomy_def (A P : ℝ → E →L[ℝ] E) (K α ε : ℝ) :
    HasNonuniformExpDichotomy A P K α ε =
      (0 < K ∧ 0 < α ∧ 0 ≤ ε ∧ ε < α ∧
      (∀ s : ℝ, P s * P s = P s) ∧
      (∀ t s : ℝ, TauCeti.linearPropagator A t s * P s = P t * TauCeti.linearPropagator A t s) ∧
      (∀ t s : ℝ, s ≤ t →
        ‖TauCeti.linearPropagator A t s * P s‖ ≤ K * Real.exp (-α * (t - s) + ε * |s|)) ∧
      (∀ t s : ℝ, t ≤ s →
        ‖TauCeti.linearPropagator A t s * (1 - P s)‖ ≤
          K * Real.exp (α * (t - s) + ε * |s|))) := rfl

/-- Characterization of `ODE.HasNonuniformExpDichotomy`. -/
@[grind =]
theorem hasNonuniformExpDichotomy_iff {A P : ℝ → E →L[ℝ] E} {K α ε : ℝ} :
    HasNonuniformExpDichotomy A P K α ε ↔
      0 < K ∧ 0 < α ∧ 0 ≤ ε ∧ ε < α ∧
      (∀ s : ℝ, P s * P s = P s) ∧
      (∀ t s : ℝ, TauCeti.linearPropagator A t s * P s = P t * TauCeti.linearPropagator A t s) ∧
      (∀ t s : ℝ, s ≤ t →
        ‖TauCeti.linearPropagator A t s * P s‖ ≤ K * Real.exp (-α * (t - s) + ε * |s|)) ∧
      (∀ t s : ℝ, t ≤ s →
        ‖TauCeti.linearPropagator A t s * (1 - P s)‖ ≤
          K * Real.exp (α * (t - s) + ε * |s|)) := Iff.rfl

/-- `(A, P)` has a **uniform exponential dichotomy** on `ℝ` with constants `K > 0` and `α > 0`
if it has a nonuniform exponential dichotomy with `ε = 0`. -/
def HasUniformExpDichotomy (A P : ℝ → E →L[ℝ] E) (K α : ℝ) : Prop :=
  HasNonuniformExpDichotomy A P K α 0

/-- Definitional unfolding of `ODE.HasUniformExpDichotomy`. -/
theorem hasUniformExpDichotomy_def (A P : ℝ → E →L[ℝ] E) (K α : ℝ) :
    HasUniformExpDichotomy A P K α = HasNonuniformExpDichotomy A P K α 0 := rfl

/-- Characterization of `ODE.HasUniformExpDichotomy` without nonuniformity parameters. -/
@[simp, grind =]
theorem hasUniformExpDichotomy_iff {A P : ℝ → E →L[ℝ] E} {K α : ℝ} :
    HasUniformExpDichotomy A P K α ↔
      0 < K ∧ 0 < α ∧
      (∀ s : ℝ, P s * P s = P s) ∧
      (∀ t s : ℝ, TauCeti.linearPropagator A t s * P s = P t * TauCeti.linearPropagator A t s) ∧
      (∀ t s : ℝ, s ≤ t →
        ‖TauCeti.linearPropagator A t s * P s‖ ≤ K * Real.exp (-α * (t - s))) ∧
      (∀ t s : ℝ, t ≤ s →
        ‖TauCeti.linearPropagator A t s * (1 - P s)‖ ≤ K * Real.exp (α * (t - s))) := by
  simp only [HasUniformExpDichotomy, HasNonuniformExpDichotomy, le_refl, zero_mul, add_zero,
    true_and]
  exact ⟨fun ⟨hK, hα, _, hP, hU, hf, hb⟩ ↦ ⟨hK, hα, hP, hU, hf, hb⟩,
    fun ⟨hK, hα, hP, hU, hf, hb⟩ ↦ ⟨hK, hα, hα, hP, hU, hf, hb⟩⟩

/-- Every uniform exponential dichotomy is a nonuniform exponential dichotomy with `ε = 0`. -/
theorem HasUniformExpDichotomy.toNonuniform {A P : ℝ → E →L[ℝ] E} {K α : ℝ}
    (h : HasUniformExpDichotomy A P K α) : HasNonuniformExpDichotomy A P K α 0 := h

section Accessors

variable {A P : ℝ → E →L[ℝ] E} {K α ε : ℝ}

theorem HasNonuniformExpDichotomy.K_pos (h : HasNonuniformExpDichotomy A P K α ε) : 0 < K := h.1

theorem HasNonuniformExpDichotomy.alpha_pos (h : HasNonuniformExpDichotomy A P K α ε) :
    0 < α := h.2.1

theorem HasNonuniformExpDichotomy.eps_nonneg (h : HasNonuniformExpDichotomy A P K α ε) :
    0 ≤ ε := h.2.2.1

theorem HasNonuniformExpDichotomy.eps_lt (h : HasNonuniformExpDichotomy A P K α ε) :
    ε < α := h.2.2.2.1

theorem HasNonuniformExpDichotomy.idempotent (h : HasNonuniformExpDichotomy A P K α ε) (s : ℝ) :
    P s * P s = P s := h.2.2.2.2.1 s

theorem HasNonuniformExpDichotomy.commute_propagator
    (h : HasNonuniformExpDichotomy A P K α ε) (t s : ℝ) :
    TauCeti.linearPropagator A t s * P s = P t * TauCeti.linearPropagator A t s :=
  h.2.2.2.2.2.1 t s

theorem HasNonuniformExpDichotomy.commute_one_sub_propagator
    (h : HasNonuniformExpDichotomy A P K α ε) (t s : ℝ) :
    TauCeti.linearPropagator A t s * (1 - P s) =
      (1 - P t) * TauCeti.linearPropagator A t s := by
  rw [mul_sub, sub_mul, mul_one, one_mul, h.commute_propagator t s]

theorem HasNonuniformExpDichotomy.bound_forward
    (h : HasNonuniformExpDichotomy A P K α ε) {t s : ℝ} (hst : s ≤ t) :
    ‖TauCeti.linearPropagator A t s * P s‖ ≤ K * Real.exp (-α * (t - s) + ε * |s|) :=
  h.2.2.2.2.2.2.1 t s hst

theorem HasNonuniformExpDichotomy.bound_backward
    (h : HasNonuniformExpDichotomy A P K α ε) {t s : ℝ} (hts : t ≤ s) :
    ‖TauCeti.linearPropagator A t s * (1 - P s)‖ ≤ K * Real.exp (α * (t - s) + ε * |s|) :=
  h.2.2.2.2.2.2.2 t s hts

end Accessors

/-- **Bounded homogeneous uniqueness under a nonuniform exponential dichotomy**: if `(A, P)` has a
nonuniform exponential dichotomy with `0 ≤ ε < α` and `A` is continuous on a Banach space `E`,
then every globally bounded solution `z : ℝ → E` of `z'(t) = A(t) z(t)` vanishes identically on
`ℝ`. -/
theorem eq_zero_of_hasNonuniformExpDichotomy_of_bdd [CompleteSpace E]
    {A P : ℝ → E →L[ℝ] E} {K α ε : ℝ} (hA : Continuous A)
    (hD : HasNonuniformExpDichotomy A P K α ε) {z : ℝ → E}
    (hz : ∀ t : ℝ, HasDerivAt z (A t (z t)) t)
    (hbdd : ∃ M : ℝ, ∀ s : ℝ, ‖z s‖ ≤ M) :
    ∀ t : ℝ, z t = 0 := by
  obtain ⟨M, hM⟩ := hbdd
  have hK0 : 0 ≤ K := hD.K_pos.le
  have hM0 : 0 ≤ M := (norm_nonneg (z 0)).trans (hM 0)
  have hae_pos : 0 < α - ε := sub_pos.mpr hD.eps_lt
  intro t
  have hP0 : P t (z t) = 0 := by
    refine norm_eq_zero.mp (le_antisymm ?_ (norm_nonneg _))
    have htend : Tendsto (fun s : ℝ ↦ K * M * Real.exp (-α * t) * Real.exp ((α - ε) * s))
        atBot (𝓝 0) := by
      simpa only [Function.comp_def, id_eq, mul_zero] using Tendsto.const_mul
        (K * M * Real.exp (-α * t))
        (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hae_pos))
    refine ge_of_tendsto htend (eventually_atBot.mpr ⟨min t 0, fun s hs ↦ ?_⟩)
    have hst : s ≤ t := hs.trans (min_le_left t 0)
    have hs0 : s ≤ 0 := hs.trans (min_le_right t 0)
    have hinv : P t (z t) = (TauCeti.linearPropagator A t s * P s) (z s) := by
      have hz_eq := TauCeti.eq_linearPropagator_apply hA hz t s
      calc P t (z t) = P t (TauCeti.linearPropagator A t s (z s)) := congrArg (P t) hz_eq
        _ = (P t * TauCeti.linearPropagator A t s) (z s) := rfl
        _ = (TauCeti.linearPropagator A t s * P s) (z s) := by rw [← hD.commute_propagator t s]
    rw [hinv]
    calc ‖(TauCeti.linearPropagator A t s * P s) (z s)‖
        ≤ ‖TauCeti.linearPropagator A t s * P s‖ * ‖z s‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (K * Real.exp (-α * (t - s) + ε * |s|)) * M :=
          mul_le_mul (hD.bound_forward hst) (hM s) (norm_nonneg _)
            (mul_nonneg hK0 (Real.exp_nonneg _))
      _ = K * M * Real.exp (-α * t) * Real.exp ((α - ε) * s) := by
          rw [abs_of_nonpos hs0, mul_assoc, mul_comm (Real.exp _), ← mul_assoc,
            mul_assoc (K * M), ← Real.exp_add]
          congr 2; ring
  have hQ0 : (1 - P t) (z t) = 0 := by
    refine norm_eq_zero.mp (le_antisymm ?_ (norm_nonneg _))
    have htend : Tendsto (fun s : ℝ ↦ K * M * Real.exp (α * t) * Real.exp (-(α - ε) * s))
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, id_eq, mul_zero] using Tendsto.const_mul
        (K * M * Real.exp (α * t))
        (Real.tendsto_exp_atBot.comp
          (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hae_pos)))
    refine ge_of_tendsto htend (eventually_atTop.mpr ⟨max t 0, fun s hs ↦ ?_⟩)
    have hts : t ≤ s := (le_max_left t 0).trans hs
    have hs0 : 0 ≤ s := (le_max_right t 0).trans hs
    have hinv : (1 - P t) (z t) = (TauCeti.linearPropagator A t s * (1 - P s)) (z s) := by
      have hz_eq := TauCeti.eq_linearPropagator_apply hA hz t s
      calc (1 - P t) (z t) = (1 - P t) (TauCeti.linearPropagator A t s (z s)) :=
            congrArg (fun x : E ↦ (1 - P t) x) hz_eq
        _ = ((1 - P t) * TauCeti.linearPropagator A t s) (z s) := rfl
        _ = (TauCeti.linearPropagator A t s * (1 - P s)) (z s) := by
            rw [← hD.commute_one_sub_propagator t s]
    rw [hinv]
    calc ‖(TauCeti.linearPropagator A t s * (1 - P s)) (z s)‖
        ≤ ‖TauCeti.linearPropagator A t s * (1 - P s)‖ * ‖z s‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (K * Real.exp (α * (t - s) + ε * |s|)) * M :=
          mul_le_mul (hD.bound_backward hts) (hM s) (norm_nonneg _)
            (mul_nonneg hK0 (Real.exp_nonneg _))
      _ = K * M * Real.exp (α * t) * Real.exp (-(α - ε) * s) := by
          rw [abs_of_nonneg hs0, mul_assoc, mul_comm (Real.exp _), ← mul_assoc,
            mul_assoc (K * M), ← Real.exp_add]
          congr 2; ring
  have hsum : z t = P t (z t) + (1 - P t) (z t) := by
    simp only [sub_apply, one_apply_eq_self]
    abel
  rw [hsum, hP0, hQ0, add_zero]

/-- **Autonomous exponential dichotomy**: a constant operator `A₀ : E →L[ℝ] E` with an idempotent
`P₀` commuting with `A₀` and operator-norm exponential bounds for `exp (t • A₀) * P₀` (`t ≥ 0`)
and `exp (t • A₀) * (1 - P₀)` (`t ≤ 0`) generates a uniform exponential dichotomy. -/
theorem hasUniformExpDichotomy_const_of_bounds [CompleteSpace E] {A₀ P₀ : E →L[ℝ] E}
    {K α : ℝ} (hK : 0 < K) (hα : 0 < α)
    (hP₀ : P₀ * P₀ = P₀) (hAP₀ : Commute A₀ P₀)
    (hf : ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp (t • A₀) * P₀‖ ≤ K * Real.exp (-α * t))
    (hb : ∀ t : ℝ, t ≤ 0 → ‖NormedSpace.exp (t • A₀) * (1 - P₀)‖ ≤ K * Real.exp (α * t)) :
    HasUniformExpDichotomy (fun _ ↦ A₀) (fun _ ↦ P₀) K α := by
  let +nondep : NormedAlgebra ℚ (E →L[ℝ] E) := .restrictScalars ℚ ℝ _
  refine hasUniformExpDichotomy_iff.mpr ⟨hK, hα, fun _ ↦ hP₀, fun t s ↦ ?_, fun t s hst ↦ ?_,
    fun t s hts ↦ ?_⟩
  · rw [TauCeti.linearPropagator_const]
    exact (hAP₀.smul_left (t - s)).exp_left.eq
  · rw [TauCeti.linearPropagator_const]
    exact hf (t - s) (sub_nonneg.mpr hst)
  · rw [TauCeti.linearPropagator_const]
    exact hb (t - s) (sub_nonpos.mpr hts)

/-- **Autonomous exponential dichotomy from pointwise vector bounds**: specialization of
`ODE.hasUniformExpDichotomy_const_of_bounds` when the forward/backward bounds are given in
applied form `‖exp (t • A₀) (P₀ v)‖ ≤ K * exp (-α t) * ‖v‖` and
`‖exp (t • A₀) (v - P₀ v)‖ ≤ K * exp (α t) * ‖v‖`. -/
theorem hasUniformExpDichotomy_const_of_pointwise_bounds [CompleteSpace E] {A₀ P₀ : E →L[ℝ] E}
    {K α : ℝ} (hK : 0 < K) (hα : 0 < α)
    (hP₀ : IsIdempotentElem P₀) (hAP₀ : Commute A₀ P₀)
    (hf : ∀ t : ℝ, 0 ≤ t → ∀ v : E,
      ‖NormedSpace.exp (t • A₀) (P₀ v)‖ ≤ K * Real.exp (-α * t) * ‖v‖)
    (hb : ∀ t : ℝ, t ≤ 0 → ∀ v : E,
      ‖NormedSpace.exp (t • A₀) (v - P₀ v)‖ ≤ K * Real.exp (α * t) * ‖v‖) :
    HasUniformExpDichotomy (fun _ ↦ A₀) (fun _ ↦ P₀) K α :=
  hasUniformExpDichotomy_const_of_bounds hK hα hP₀.eq hAP₀
    (fun t ht ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ by
      simpa only [mul_apply_eq_comp] using hf t ht v)
    (fun t ht ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ by
      simpa only [mul_apply_eq_comp, sub_apply, one_apply_eq_self] using hb t ht v)

/-- **Matrix fundamental-solution bridge**: if `A : ℝ → Matrix (Fin n) (Fin n) ℝ` is continuous
and `U : ℝ → Matrix (Fin n) (Fin n) ℝ` solves `U'(t) = A(t) * U(t)` everywhere with
`(U 0).det ≠ 0`, then `U t` is invertible for every `t : ℝ` and the Euclidean operator of
`U t * (U s)⁻¹` equals `TauCeti.linearPropagator (fun τ ↦ (A τ).toEuclideanCLM) t s`. -/
theorem toEuclideanCLM_fundamentalMatrix_mul_inv_eq_linearPropagator {n : ℕ}
    {A U : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA : Continuous A)
    (hU : ∀ t : ℝ, HasDerivAt U (A t * U t) t) (hU₀ : (U 0).det ≠ 0) (t s : ℝ) :
    IsUnit (U t) ∧
      Matrix.toEuclideanCLM (𝕜 := ℝ) (U t * (U s)⁻¹) =
        TauCeti.linearPropagator (fun τ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (A τ)) t s := by
  have hU0_unit : IsUnit (U 0) :=
    (Matrix.isUnit_iff_isUnit_det (U 0)).mpr (isUnit_iff_ne_zero.mpr hU₀)
  have hunit (r : ℝ) : IsUnit (U r) := by
    rw [TauCeti.eq_linearPropagator_mul hA hU r 0]
    exact (TauCeti.isUnit_linearPropagator hA r 0).mul hU0_unit
  have hdet_unit (r : ℝ) : IsUnit (U r).det := (Matrix.isUnit_iff_isUnit_det (U r)).mp (hunit r)
  refine ⟨hunit t, ?_⟩
  let L : Matrix (Fin n) (Fin n) ℝ →L[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
    { toLinearMap :=
        (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).toAlgEquiv.toLinearEquiv.toLinearMap
      cont := Matrix.continuous_toEuclideanCLM }
  have hL_deriv (r : ℝ) : HasDerivAt (fun τ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (U τ))
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (A r) * Matrix.toEuclideanCLM (𝕜 := ℝ) (U r)) r := by
    have h := L.hasFDerivAt.comp_hasDerivAt r (hU r)
    change HasDerivAt (fun τ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (U τ))
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (A r * U r)) r at h
    simpa only [map_mul] using h
  have hCLM_cont : Continuous (fun τ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (A τ)) :=
    Matrix.continuous_toEuclideanCLM.comp hA
  have h1 := TauCeti.eq_linearPropagator_mul hCLM_cont hL_deriv t s
  have h2 := congrArg (fun M ↦ M * Matrix.toEuclideanCLM (𝕜 := ℝ) (U s)⁻¹) h1
  change Matrix.toEuclideanCLM (𝕜 := ℝ) (U t) * Matrix.toEuclideanCLM (𝕜 := ℝ) (U s)⁻¹ =
      (TauCeti.linearPropagator (fun τ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (A τ)) t s *
        Matrix.toEuclideanCLM (𝕜 := ℝ) (U s)) * Matrix.toEuclideanCLM (𝕜 := ℝ) (U s)⁻¹ at h2
  rw [← map_mul, mul_assoc, ← map_mul,
    Matrix.mul_nonsing_inv _ (hdet_unit s), map_one, mul_one] at h2
  exact h2

end ExponentialDichotomy

/-! ### 3. Concrete Diagonal Dichotomy and Sharpness Witnesses -/

section Witnesses

/-- Diagonal hyperbolic `2 × 2` operator `diag(-1, 1)` on `EuclideanSpace ℝ (Fin 2)`. -/
def diagNegOneOneOp : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Matrix.toEuclideanCLM (𝕜 := ℝ)
    (Matrix.of fun i j : Fin 2 ↦ if i = j then if i = 0 then (-1 : ℝ) else 1 else 0)

/-- Coordinate projection `diag(1, 0)` on `EuclideanSpace ℝ (Fin 2)`. -/
def projStableFinTwoOp : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Matrix.toEuclideanCLM (𝕜 := ℝ)
    (Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then (1 : ℝ) else 0)

private lemma diagNegOneOne_apply (v : EuclideanSpace ℝ (Fin 2)) :
    diagNegOneOneOp v = (EuclideanSpace.equiv (Fin 2) ℝ).symm
      (fun i ↦ if i = 0 then -v 0 else v 1) := by
  ext i
  fin_cases i <;>
    simp [diagNegOneOneOp, Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct]

private lemma projStableFinTwo_apply (v : EuclideanSpace ℝ (Fin 2)) :
    projStableFinTwoOp v = (EuclideanSpace.equiv (Fin 2) ℝ).symm
      (fun i ↦ if i = 0 then v 0 else 0) := by
  ext i
  fin_cases i <;>
    simp [projStableFinTwoOp, Matrix.toEuclideanCLM_apply,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

private lemma diagNegOneOne_idempotent :
    projStableFinTwoOp * projStableFinTwoOp = projStableFinTwoOp := by
  ext1 v; ext i; fin_cases i <;> simp [projStableFinTwo_apply]

private lemma diagNegOneOne_commute : Commute diagNegOneOneOp projStableFinTwoOp := by
  rw [commute_iff_eq]
  ext1 v; ext i; fin_cases i <;> simp [diagNegOneOne_apply, projStableFinTwo_apply]

private lemma exp_diagNegOneOne_apply (t : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    NormedSpace.exp (t • diagNegOneOneOp) v = (EuclideanSpace.equiv (Fin 2) ℝ).symm
      (fun i ↦ if i = 0 then Real.exp (-t) * v 0 else Real.exp t * v 1) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i ↦ if i = 0 then 1 else 0)
  let e₁ : EuclideanSpace ℝ (Fin 2) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i ↦ if i = 0 then 0 else 1)
  let x : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦
    (Real.exp (-s) * v 0) • e₀ + (Real.exp s * v 1) • e₁
  have hx_eq (s : ℝ) : x s = (EuclideanSpace.equiv (Fin 2) ℝ).symm
      (fun i ↦ if i = 0 then Real.exp (-s) * v 0 else Real.exp s * v 1) := by
    ext i; fin_cases i <;> simp [x, e₀, e₁, EuclideanSpace.equiv, PiLp.toLp_apply]
  have hx0 : x 0 = v := by rw [hx_eq]; ext i; fin_cases i <;> simp [EuclideanSpace.equiv]
  have hx_deriv (s : ℝ) : HasDerivAt x (diagNegOneOneOp (x s)) s := by
    have hneg : HasDerivAt (fun τ : ℝ ↦ Real.exp (-τ)) (-Real.exp (-s)) s := by
      have hd := (hasDerivAt_neg s).exp
      change HasDerivAt (fun τ : ℝ ↦ Real.exp (-τ)) (Real.exp (-s) * -1) s at hd
      refine hd.congr_deriv ?_
      ring
    have h0 : HasDerivAt (fun τ ↦ (Real.exp (-τ) * v 0) • e₀)
        ((-Real.exp (-s) * v 0) • e₀) s :=
      (hneg.mul_const (v 0)).smul_const e₀
    have h1 : HasDerivAt (fun τ ↦ (Real.exp τ * v 1) • e₁)
        ((Real.exp s * v 1) • e₁) s :=
      ((Real.hasDerivAt_exp s).mul_const (v 1)).smul_const e₁
    refine (h0.add h1).congr_deriv ?_
    rw [hx_eq, diagNegOneOne_apply]
    ext i; fin_cases i <;> simp [e₀, e₁, EuclideanSpace.equiv, PiLp.toLp_apply]
  have heq := TauCeti.eq_linearPropagator_apply (M := fun _ : ℝ ↦ diagNegOneOneOp)
    continuous_const hx_deriv t 0
  rw [TauCeti.linearPropagator_const, sub_zero, hx0] at heq
  rw [← heq, hx_eq]

/-- **Concrete diagonal exponential dichotomy witness**: the constant system
`x' = diag(-1, 1) x` on `EuclideanSpace ℝ (Fin 2)` with projection `diag(1, 0)` has a uniform
exponential dichotomy with constants `K = 1` and `α = 1`. -/
theorem diagNegOneOne_hasUniformExpDichotomy :
    HasUniformExpDichotomy (fun _ ↦ diagNegOneOneOp) (fun _ ↦ projStableFinTwoOp) 1 1 := by
  refine hasUniformExpDichotomy_const_of_pointwise_bounds one_pos one_pos
    diagNegOneOne_idempotent diagNegOneOne_commute ?_ ?_
  · intro t ht v
    have hnorm : ‖NormedSpace.exp (t • diagNegOneOneOp) (projStableFinTwoOp v)‖ =
        Real.exp (-t) * |v 0| := by
      have hv0 : NormedSpace.exp (t • diagNegOneOneOp) (projStableFinTwoOp v) =
          (EuclideanSpace.equiv (Fin 2) ℝ).symm
            (fun i ↦ if i = 0 then Real.exp (-t) * v 0 else 0) := by
        rw [exp_diagNegOneOne_apply]
        ext i; fin_cases i <;> simp [projStableFinTwo_apply]
      rw [hv0, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      change √(‖Real.exp (-t) * v 0‖ ^ 2 + ‖(0 : ℝ)‖ ^ 2) = _
      rw [norm_zero, zero_pow two_ne_zero, add_zero, Real.norm_eq_abs,
        Real.sqrt_sq (abs_nonneg _), abs_mul, abs_of_pos (Real.exp_pos (-t))]
    have hv0_le : |v 0| ≤ ‖v‖ := by
      have h := PiLp.norm_apply_le v 0
      simpa only [Real.norm_eq_abs] using h
    rw [hnorm, one_mul, neg_one_mul]
    exact mul_le_mul_of_nonneg_left hv0_le (Real.exp_nonneg _)
  · intro t ht v
    have hnorm : ‖NormedSpace.exp (t • diagNegOneOneOp) (v - projStableFinTwoOp v)‖ =
        Real.exp t * |v 1| := by
      have hv1 : NormedSpace.exp (t • diagNegOneOneOp) (v - projStableFinTwoOp v) =
          (EuclideanSpace.equiv (Fin 2) ℝ).symm
            (fun i ↦ if i = 0 then 0 else Real.exp t * v 1) := by
        rw [exp_diagNegOneOne_apply]
        ext i; fin_cases i <;> simp [projStableFinTwo_apply]
      rw [hv1, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      change √(‖(0 : ℝ)‖ ^ 2 + ‖Real.exp t * v 1‖ ^ 2) = _
      rw [norm_zero, zero_pow two_ne_zero, zero_add, Real.norm_eq_abs,
        Real.sqrt_sq (abs_nonneg _), abs_mul, abs_of_pos (Real.exp_pos t)]
    have hv1_le : |v 1| ≤ ‖v‖ := by
      have h := PiLp.norm_apply_le v 1
      simpa only [Real.norm_eq_abs] using h
    rw [hnorm, one_mul, one_mul]
    exact mul_le_mul_of_nonneg_left hv1_le (Real.exp_nonneg _)

/-- **Zero-system dichotomy refutation**: the trivial scalar ODE `z'(t) = 0` on `ℝ` admits the
nonzero globally bounded solution `z ≡ 1` and therefore admits no nonuniform (hence no uniform)
exponential dichotomy for any projection family `P` and constants `K, α, ε`. -/
theorem not_hasNonuniformExpDichotomy_zero (P : ℝ → ℝ →L[ℝ] ℝ) (K α ε : ℝ) :
    ¬ HasNonuniformExpDichotomy (fun _ : ℝ ↦ (0 : ℝ →L[ℝ] ℝ)) P K α ε := fun hD ↦ by
  have hz : ∀ t : ℝ, HasDerivAt (fun _ : ℝ ↦ (1 : ℝ)) ((0 : ℝ →L[ℝ] ℝ) 1) t := fun t ↦ by
    simpa only [zero_apply] using hasDerivAt_const t (1 : ℝ)
  have h0 := eq_zero_of_hasNonuniformExpDichotomy_of_bdd continuous_const hD hz
    ⟨1, fun _ ↦ by norm_num⟩ 0
  norm_num at h0

/-- **Sharpness of `ε < α` in bounded homogeneous uniqueness**: for the scalar linear equation
`z'(t) = -tanh(t) z(t)`, the propagator with `P ≡ id` satisfies
`‖U(t, s)‖ ≤ 2 * exp (-(t - s) + 2 * |s|)` for `s ≤ t` (`K = 2`, `α = 1`, `ε = 2 > α`), while
`z(t) = 1 / cosh t` is a strictly positive globally bounded nonzero solution. -/
theorem exists_smooth_scalar_bdd_sol_of_dichotomy_exponent_ge :
    ∃ (a : ℝ → ℝ) (z : ℝ → ℝ),
      Continuous a ∧
      (∀ t : ℝ, HasDerivAt z (a t * z t) t) ∧
      (∀ t : ℝ, 0 < z t ∧ z t ≤ 1) ∧
      (∀ t s : ℝ, s ≤ t →
        Real.exp (∫ τ in s..t, a τ) ≤ 2 * Real.exp (-(1 : ℝ) * (t - s) + 2 * |s|)) := by
  let a : ℝ → ℝ := fun t ↦ -Real.tanh t
  have ha_cont : Continuous a := by
    simp only [a, Real.tanh_eq_sinh_div_cosh]
    exact (Real.continuous_sinh.div Real.continuous_cosh fun t ↦ (Real.cosh_pos t).ne').neg
  have hcosh_deriv : ∀ τ : ℝ, HasDerivAt Real.cosh (Real.sinh τ) τ := fun τ ↦ by
    have hneg : HasDerivAt (fun r : ℝ ↦ Real.exp (-r)) (-Real.exp (-τ)) τ := by
      have hd := (hasDerivAt_neg τ).exp
      change HasDerivAt (fun r : ℝ ↦ Real.exp (-r)) (Real.exp (-τ) * -1) τ at hd
      refine hd.congr_deriv ?_
      ring
    have h1 : HasDerivAt (fun r : ℝ ↦ (Real.exp r + Real.exp (-r)) / 2)
        ((Real.exp τ + -Real.exp (-τ)) / 2) τ :=
      ((Real.hasDerivAt_exp τ).add hneg).div_const 2
    have h2 : HasDerivAt Real.cosh ((Real.exp τ + -Real.exp (-τ)) / 2) τ :=
      h1.congr_of_eventuallyEq (.of_forall fun r ↦ Real.cosh_eq r)
    refine h2.congr_deriv ?_
    rw [Real.sinh_eq]; ring
  refine ⟨a, fun t ↦ (Real.cosh t)⁻¹, ha_cont, fun t ↦ ?_, fun t ↦ ?_, fun t s hst ↦ ?_⟩
  · refine ((hcosh_deriv t).inv (Real.cosh_pos t).ne').congr_deriv ?_
    simp only [a, Real.tanh_eq_sinh_div_cosh]
    field_simp
  · have hge1 : 1 ≤ Real.cosh t := by
      have hsq : Real.cosh t ^ 2 - Real.sinh t ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq t
      have hpos : 0 < Real.cosh t := Real.cosh_pos t
      nlinarith [sq_nonneg (Real.sinh t)]
    exact ⟨inv_pos.mpr (Real.cosh_pos t), inv_le_one_of_one_le₀ hge1⟩
  · have hlog : ∀ τ : ℝ, HasDerivAt (fun r ↦ -Real.log (Real.cosh r)) (a τ) τ := fun τ ↦ by
      refine (((hcosh_deriv τ).log (Real.cosh_pos τ).ne').neg).congr_deriv ?_
      simp only [a, Real.tanh_eq_sinh_div_cosh]
    have hint : (∫ τ in s..t, a τ) = Real.log (Real.cosh s) - Real.log (Real.cosh t) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hlog τ)
        (ha_cont.intervalIntegrable s t)]
      ring
    rw [hint, Real.exp_sub, Real.exp_log (Real.cosh_pos s), Real.exp_log (Real.cosh_pos t)]
    have hcosh_u : ∀ u : ℝ, Real.exp |u| / 2 ≤ Real.cosh u ∧ Real.cosh u ≤ Real.exp |u| :=
        fun u ↦ by
      rw [Real.cosh_eq]
      rcases le_total 0 u with hu | hu
      · rw [abs_of_nonneg hu]
        have h1 : Real.exp (-u) ≤ Real.exp u := Real.exp_le_exp.mpr (by linarith)
        have h2 : 0 < Real.exp (-u) := Real.exp_pos _
        constructor <;> linarith
      · rw [abs_of_nonpos hu]
        have h1 : Real.exp u ≤ Real.exp (-u) := Real.exp_le_exp.mpr (by linarith)
        have h2 : 0 < Real.exp u := Real.exp_pos _
        constructor <;> linarith
    calc Real.cosh s / Real.cosh t
        ≤ Real.exp |s| / (Real.exp |t| / 2) :=
          div_le_div₀ (Real.exp_pos _).le (hcosh_u s).2 (by positivity) (hcosh_u t).1
      _ = 2 * Real.exp (|s| - |t|) := by rw [Real.exp_sub]; ring
      _ ≤ 2 * Real.exp (-(1 : ℝ) * (t - s) + 2 * |s|) := by
          gcongr
          have htri : t - s ≤ |t| + |s| := by
            calc t - s ≤ |t - s| := le_abs_self _
              _ = |t + -s| := by ring_nf
              _ ≤ |t| + |-s| := abs_add_le t (-s)
              _ = |t| + |s| := by rw [abs_neg]
          linarith

end Witnesses

end ODE
