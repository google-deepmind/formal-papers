/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.IntegerProgramming.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.Constructions.SumProd
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.Order.Basic

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Order.Compact

/-!
# Classical Bilevel Optimization: Formulations, Choice Sets, and Mixed-Integer Relaxations

Reusable foundational structures and choice-mapping theory for classical continuous and
mixed-integer bilevel optimization programs $P = (F, f, G, g)$ over decision spaces $U$ and $L$
with upper and lower constraint index types `ιU` and `ιL`, proved under standard Lean axioms:

1. **Formulations and choice mappings**: `BilevelProgram`, `lowerFeasibleSet`, `constraintSet`,
   `reactionSet`, `inducibleRegion`, `lowerValue`, `lowerValueEReal`, `optimisticChoice`,
   `pessimisticChoice`, `pessimisticSet`, `pessimisticValue`, `IsOptimisticOptimum`,
   `IsPessimisticOptimum`, `IsUncoupled`, and `HasLowerMFCQ`.
2. **Uncoupled characterizations and compactness**: equivalence between optimistic optimality and
   the optimistic-choice formulation, slice compactness of `lowerFeasibleSet` and `reactionSet`,
   nonemptiness of `optimisticChoice` and `pessimisticChoice`, and pessimistic value-function
   reformulation under uncoupled upper constraints.
3. **Mixed-integer bilevel programs and Moore–Bard relaxation asymmetry**:
   `MixedIntBilevelProgram`, `mixedIntReactionSet`, `mixedIntInducibleRegion`,
   `IsMixedIntOptimisticOptimum` (over canonical `mixedIntPoints`), upper-integrality relaxation
   lower-bound validity, and the Moore–Bard counterexample showing that lower-integrality
   relaxation can fail to provide a valid lower bound.

## Main declarations

- `Optimization.Bilevel.BilevelProgram`, `BilevelProgram.lowerFeasibleSet`,
  `BilevelProgram.constraintSet`, `BilevelProgram.reactionSet`,
  `BilevelProgram.inducibleRegion`, `BilevelProgram.lowerValue`,
  `BilevelProgram.lowerValueEReal`, `BilevelProgram.optimisticChoice`,
  `BilevelProgram.pessimisticChoice`, `BilevelProgram.pessimisticSet`,
  `BilevelProgram.pessimisticValue`, `BilevelProgram.IsOptimisticOptimum`,
  `BilevelProgram.IsPessimisticOptimum`, `BilevelProgram.IsUncoupled`,
  `BilevelProgram.HasLowerMFCQ`.
- `Optimization.Bilevel.BilevelProgram.isOptimisticOptimum_iff_optimisticChoice_uncoupled`,
  `BilevelProgram.isCompact_reactionSet_of_uncoupled`,
  `BilevelProgram.upperObj_eq_pessimisticValue_of_mem_pessimisticChoice`,
  `BilevelProgram.isPessimisticOptimum_iff_pessimisticValue_uncoupled`.
- `Optimization.Bilevel.MixedIntBilevelProgram`, `Optimization.Bilevel.mixedIntReactionSet`,
  `Optimization.Bilevel.mixedIntInducibleRegion`,
  `Optimization.Bilevel.IsMixedIntOptimisticOptimum`,
  `Optimization.Bilevel.mixedIntInducibleRegion_subset_upperRelax`,
  `Optimization.Bilevel.sInf_upperRelax_le_sInf_mixedInt`,
  `Optimization.Bilevel.exists_lowerRelax_invalid_lowerBound`.

## References

* Dhaval Pujara, Ankur Sinha, *A Review of Bilevel Optimization: Methods, Emerging Applications,
  and Recent Advancements*, arXiv:2511.03448 (2025) (source licensed under CC BY 4.0).
-/

open Set

namespace Optimization.Bilevel

/-! ### 1. Bilevel Program Structure and Choice Sets -/

public section

/-- A bilevel optimization program `P = (F, f, G, g)` over upper decision space `U`, lower
decision space `L`, upper constraint index type `ιU`, and lower constraint index type `ιL`. -/
@[ext]
structure BilevelProgram (U L ιU ιL : Type*) where
  /-- Upper-level objective function `F(x, y)`. -/
  upperObj : U → L → ℝ
  /-- Lower-level objective function `f(x, y)`. -/
  lowerObj : U → L → ℝ
  /-- Upper-level inequality constraints `G_p(x, y) ≤ 0`. -/
  upperCon : ιU → U → L → ℝ
  /-- Lower-level inequality constraints `g_q(x, y) ≤ 0`. -/
  lowerCon : ιL → U → L → ℝ

namespace BilevelProgram

section Formulations

variable {U L ιU ιL : Type*} (P : BilevelProgram U L ιU ιL)

/-- The lower-level feasible set `Ω(x) = {y ∈ L | ∀ q, g_q(x, y) ≤ 0}` at `x`. -/
def lowerFeasibleSet (x : U) : Set L := {y | ∀ q, P.lowerCon q x y ≤ 0}

theorem lowerFeasibleSet_def (x : U) :
    P.lowerFeasibleSet x = {y | ∀ q, P.lowerCon q x y ≤ 0} := by rfl

@[simp, grind =]
lemma mem_lowerFeasibleSet_iff {x : U} {y : L} :
    y ∈ P.lowerFeasibleSet x ↔ ∀ q, P.lowerCon q x y ≤ 0 := by rfl

/-- The joint constraint region `Φ = {(x, y) | (∀ p, G_p(x, y) ≤ 0) ∧ (∀ q, g_q(x, y) ≤ 0)}`. -/
def constraintSet : Set (U × L) :=
  {z | (∀ p, P.upperCon p z.1 z.2 ≤ 0) ∧ (∀ q, P.lowerCon q z.1 z.2 ≤ 0)}

theorem constraintSet_def :
    P.constraintSet =
      {z | (∀ p, P.upperCon p z.1 z.2 ≤ 0) ∧ (∀ q, P.lowerCon q z.1 z.2 ≤ 0)} := by rfl

@[simp, grind =]
lemma mem_constraintSet_iff {z : U × L} :
    z ∈ P.constraintSet ↔
      (∀ p, P.upperCon p z.1 z.2 ≤ 0) ∧ (∀ q, P.lowerCon q z.1 z.2 ≤ 0) := by rfl

/-- Any pair `(x, y)` in `P.constraintSet` satisfies `y ∈ P.lowerFeasibleSet x`. -/
theorem mem_lowerFeasibleSet_of_mem_constraintSet {x : U} {y : L}
    (h : (x, y) ∈ P.constraintSet) : y ∈ P.lowerFeasibleSet x := h.2

/-- The lower-level reaction mapping `Ψ(x) = argmin {f(x, y) | y ∈ Ω(x)}`. -/
def reactionSet (x : U) : Set L :=
  {y ∈ P.lowerFeasibleSet x | ∀ z ∈ P.lowerFeasibleSet x, P.lowerObj x y ≤ P.lowerObj x z}

theorem reactionSet_def (x : U) :
    P.reactionSet x =
      {y ∈ P.lowerFeasibleSet x | ∀ z ∈ P.lowerFeasibleSet x, P.lowerObj x y ≤ P.lowerObj x z} := by
  rfl

@[simp, grind =]
lemma mem_reactionSet_iff {x : U} {y : L} :
    y ∈ P.reactionSet x ↔
      y ∈ P.lowerFeasibleSet x ∧ ∀ z ∈ P.lowerFeasibleSet x, P.lowerObj x y ≤ P.lowerObj x z := by
  rfl

/-- Reaction-set membership as `IsMinOn` on `P.lowerFeasibleSet x`. -/
theorem mem_reactionSet_iff_isMinOn {x : U} {y : L} :
    y ∈ P.reactionSet x ↔
      y ∈ P.lowerFeasibleSet x ∧ IsMinOn (P.lowerObj x) (P.lowerFeasibleSet x) y := by
  simp [mem_reactionSet_iff, isMinOn_iff]

/-- The inducible region `I = {(x, y) ∈ Φ | y ∈ Ψ(x)}`. -/
def inducibleRegion : Set (U × L) := {z ∈ P.constraintSet | z.2 ∈ P.reactionSet z.1}

theorem inducibleRegion_def :
    P.inducibleRegion = {z ∈ P.constraintSet | z.2 ∈ P.reactionSet z.1} := by rfl

@[simp, grind =]
lemma mem_inducibleRegion_iff {z : U × L} :
    z ∈ P.inducibleRegion ↔ z ∈ P.constraintSet ∧ z.2 ∈ P.reactionSet z.1 := by rfl

/-- Real-valued lower-level optimal value function `φ(x) = sInf (f x '' Ω(x))`. -/
noncomputable def lowerValue (x : U) : ℝ := sInf (P.lowerObj x '' P.lowerFeasibleSet x)

theorem lowerValue_def (x : U) :
    P.lowerValue x = sInf (P.lowerObj x '' P.lowerFeasibleSet x) := by rfl

@[simp, grind =]
lemma lowerValue_apply (x : U) :
    P.lowerValue x = sInf (P.lowerObj x '' P.lowerFeasibleSet x) := by rfl

/-- Extended-real lower-level value function `φ_EReal(x) = ⨅ y ∈ Ω(x), (f(x, y) : EReal)`. -/
noncomputable def lowerValueEReal (x : U) : EReal :=
  ⨅ y ∈ P.lowerFeasibleSet x, (P.lowerObj x y : EReal)

theorem lowerValueEReal_def (x : U) :
    P.lowerValueEReal x = ⨅ y ∈ P.lowerFeasibleSet x, (P.lowerObj x y : EReal) := by rfl

@[simp, grind =]
lemma lowerValueEReal_apply (x : U) :
    P.lowerValueEReal x = ⨅ y ∈ P.lowerFeasibleSet x, (P.lowerObj x y : EReal) := by rfl

/-- Optimistic choice set `ψ^o(x) = {y ∈ Ψ(x) | ∀ z ∈ Ψ(x), F(x, y) ≤ F(x, z)}`. -/
def optimisticChoice (x : U) : Set L :=
  {y ∈ P.reactionSet x | ∀ z ∈ P.reactionSet x, P.upperObj x y ≤ P.upperObj x z}

theorem optimisticChoice_def (x : U) :
    P.optimisticChoice x =
      {y ∈ P.reactionSet x | ∀ z ∈ P.reactionSet x, P.upperObj x y ≤ P.upperObj x z} := by rfl

@[simp, grind =]
lemma mem_optimisticChoice_iff {x : U} {y : L} :
    y ∈ P.optimisticChoice x ↔
      y ∈ P.reactionSet x ∧ ∀ z ∈ P.reactionSet x, P.upperObj x y ≤ P.upperObj x z := by rfl

/-- Pessimistic choice set `ψ^p(x) = {y ∈ Ψ(x) | ∀ z ∈ Ψ(x), F(x, z) ≤ F(x, y)}`. -/
def pessimisticChoice (x : U) : Set L :=
  {y ∈ P.reactionSet x | ∀ z ∈ P.reactionSet x, P.upperObj x z ≤ P.upperObj x y}

theorem pessimisticChoice_def (x : U) :
    P.pessimisticChoice x =
      {y ∈ P.reactionSet x | ∀ z ∈ P.reactionSet x, P.upperObj x z ≤ P.upperObj x y} := by rfl

@[simp, grind =]
lemma mem_pessimisticChoice_iff {x : U} {y : L} :
    y ∈ P.pessimisticChoice x ↔
      y ∈ P.reactionSet x ∧ ∀ z ∈ P.reactionSet x, P.upperObj x z ≤ P.upperObj x y := by rfl

/-- Pessimistic feasible set `I^p = {(x, y) ∈ Φ | y ∈ ψ^p(x)}`. -/
def pessimisticSet : Set (U × L) := {z ∈ P.constraintSet | z.2 ∈ P.pessimisticChoice z.1}

theorem pessimisticSet_def :
    P.pessimisticSet = {z ∈ P.constraintSet | z.2 ∈ P.pessimisticChoice z.1} := by rfl

@[simp, grind =]
lemma mem_pessimisticSet_iff {z : U × L} :
    z ∈ P.pessimisticSet ↔ z ∈ P.constraintSet ∧ z.2 ∈ P.pessimisticChoice z.1 := by rfl

/-- Pessimistic value function `φ^p(x) = sSup (F x '' Ψ(x))`. -/
noncomputable def pessimisticValue (x : U) : ℝ := sSup (P.upperObj x '' P.reactionSet x)

theorem pessimisticValue_def (x : U) :
    P.pessimisticValue x = sSup (P.upperObj x '' P.reactionSet x) := by rfl

@[simp, grind =]
lemma pessimisticValue_apply (x : U) :
    P.pessimisticValue x = sSup (P.upperObj x '' P.reactionSet x) := by rfl

/-- Optimistic bilevel optimality: `(x⋆, y⋆) ∈ I` and `F(x⋆, y⋆) ≤ F(x, y)` on `I`. -/
def IsOptimisticOptimum (z : U × L) : Prop :=
  z ∈ P.inducibleRegion ∧ ∀ w ∈ P.inducibleRegion, P.upperObj z.1 z.2 ≤ P.upperObj w.1 w.2

theorem isOptimisticOptimum_def (z : U × L) :
    P.IsOptimisticOptimum z =
      (z ∈ P.inducibleRegion ∧
        ∀ w ∈ P.inducibleRegion, P.upperObj z.1 z.2 ≤ P.upperObj w.1 w.2) := by
  rfl

@[simp, grind =]
lemma isOptimisticOptimum_iff {z : U × L} :
    P.IsOptimisticOptimum z ↔
      z ∈ P.inducibleRegion ∧ ∀ w ∈ P.inducibleRegion, P.upperObj z.1 z.2 ≤ P.upperObj w.1 w.2 := by
  rfl

/-- Pessimistic bilevel optimality: `(x⋆, y⋆) ∈ I^p` and `F(x⋆, y⋆) ≤ F(x, y)` on `I^p`. -/
def IsPessimisticOptimum (z : U × L) : Prop :=
  z ∈ P.pessimisticSet ∧ ∀ w ∈ P.pessimisticSet, P.upperObj z.1 z.2 ≤ P.upperObj w.1 w.2

theorem isPessimisticOptimum_def (z : U × L) :
    P.IsPessimisticOptimum z =
      (z ∈ P.pessimisticSet ∧ ∀ w ∈ P.pessimisticSet, P.upperObj z.1 z.2 ≤ P.upperObj w.1 w.2) := by
  rfl

@[simp, grind =]
lemma isPessimisticOptimum_iff {z : U × L} :
    P.IsPessimisticOptimum z ↔
      z ∈ P.pessimisticSet ∧ ∀ w ∈ P.pessimisticSet, P.upperObj z.1 z.2 ≤ P.upperObj w.1 w.2 := by
  rfl

/-- Uncoupled upper constraints condition: `G_p(x, y₁) = G_p(x, y₂)` for all `p, x, y₁, y₂`. -/
def IsUncoupled : Prop := ∀ p x y₁ y₂, P.upperCon p x y₁ = P.upperCon p x y₂

theorem isUncoupled_def :
    P.IsUncoupled = (∀ p x y₁ y₂, P.upperCon p x y₁ = P.upperCon p x y₂) := by rfl

@[simp, grind =]
lemma isUncoupled_iff :
    P.IsUncoupled ↔ ∀ p x y₁ y₂, P.upperCon p x y₁ = P.upperCon p x y₂ := by rfl

end Formulations

section LowerMFCQ

variable {U L ιU ιL : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup L] [NormedSpace ℝ L]

/-- Lower-level Mangasarian–Fromovitz Constraint Qualification (MFCQ) at `(x, y)`:
`y ∈ Ω(x)` and there exists `v ∈ L` with `D g_q(x, y)(0, v) < 0` for every active `q`. -/
def HasLowerMFCQ (P : BilevelProgram U L ιU ιL) (x : U) (y : L) : Prop :=
  y ∈ P.lowerFeasibleSet x ∧
    ∃ v : L, ∀ q : ιL, P.lowerCon q x y = 0 →
      fderiv ℝ (Function.uncurry (P.lowerCon q)) (x, y) (0, v) < 0

theorem hasLowerMFCQ_def (P : BilevelProgram U L ιU ιL) (x : U) (y : L) :
    P.HasLowerMFCQ x y = (y ∈ P.lowerFeasibleSet x ∧
      ∃ v : L, ∀ q : ιL, P.lowerCon q x y = 0 →
        fderiv ℝ (Function.uncurry (P.lowerCon q)) (x, y) (0, v) < 0) := by rfl

@[simp, grind =]
lemma hasLowerMFCQ_iff {P : BilevelProgram U L ιU ιL} {x : U} {y : L} :
    P.HasLowerMFCQ x y ↔ y ∈ P.lowerFeasibleSet x ∧
      ∃ v : L, ∀ q : ιL, P.lowerCon q x y = 0 →
        fderiv ℝ (Function.uncurry (P.lowerCon q)) (x, y) (0, v) < 0 := by rfl

end LowerMFCQ

section BasicProps

variable {U L ιU ιL : Type*} (P : BilevelProgram U L ιU ιL)

/-- Under uncoupled upper constraints, every optimistic optimum `(x⋆, y⋆)` satisfies
`(x⋆, y⋆) ∈ Φ`, `y⋆ ∈ ψ^o(x⋆)`, and minimizes `F(x, y)` over `(x, y) ∈ Φ` with `y ∈ ψ^o(x)`. -/
theorem optimisticChoice_cond_of_isOptimisticOptimum_of_uncoupled
    (hunc : P.IsUncoupled) {z : U × L} (hopt : P.IsOptimisticOptimum z) :
    z ∈ P.constraintSet ∧ z.2 ∈ P.optimisticChoice z.1 ∧
      ∀ w ∈ P.constraintSet, w.2 ∈ P.optimisticChoice w.1 →
        P.upperObj z.1 z.2 ≤ P.upperObj w.1 w.2 := by
  refine ⟨hopt.1.1, ⟨hopt.1.2, fun y' hy' ↦ ?_⟩, fun w hwΦ hwψ ↦ hopt.2 w ⟨hwΦ, hwψ.1⟩⟩
  have hPhi : (z.1, y') ∈ P.constraintSet := by
    refine ⟨fun p ↦ ?_, hy'.1⟩
    rw [hunc p z.1 y' z.2]
    exact hopt.1.1.1 p
  exact hopt.2 (z.1, y') ⟨hPhi, hy'⟩

/-- Equivalence between optimistic optimality and the optimistic-choice formulation under uncoupled
upper constraints and nonemptiness of `ψ^o(x)` wherever `x ∈ pr₁(Φ)` and `Ψ(x).Nonempty`. -/
theorem isOptimisticOptimum_iff_optimisticChoice_uncoupled (hunc : P.IsUncoupled)
    (hne : ∀ x, x ∈ Prod.fst '' P.constraintSet → (P.reactionSet x).Nonempty →
      (P.optimisticChoice x).Nonempty) (z : U × L) :
    P.IsOptimisticOptimum z ↔
      z ∈ P.constraintSet ∧ z.2 ∈ P.optimisticChoice z.1 ∧
        ∀ w ∈ P.constraintSet, w.2 ∈ P.optimisticChoice w.1 →
          P.upperObj z.1 z.2 ≤ P.upperObj w.1 w.2 := by
  refine ⟨P.optimisticChoice_cond_of_isOptimisticOptimum_of_uncoupled hunc,
    fun ⟨hzΦ, hzψ, hmin⟩ ↦ ⟨⟨hzΦ, hzψ.1⟩, fun w hwI ↦ ?_⟩⟩
  obtain ⟨y', hy'⟩ := hne w.1 ⟨w, hwI.1, rfl⟩ ⟨w.2, hwI.2⟩
  have hwΦ' : (w.1, y') ∈ P.constraintSet := by
    refine ⟨fun p ↦ ?_, hy'.1.1⟩
    rw [hunc p w.1 y' w.2]
    exact hwI.1.1 p
  exact (hmin (w.1, y') hwΦ' hy').trans (hy'.2 w.2 hwI.2)

/-- Under uncoupled upper constraints, if `x ∈ pr₁(Φ)`, then `(x, y) ∈ Φ ↔ y ∈ Ω(x)`. -/
theorem mem_constraintSet_iff_mem_lowerFeasibleSet_of_uncoupled (hunc : P.IsUncoupled)
    {x : U} (hx : x ∈ Prod.fst '' P.constraintSet) (y : L) :
    (x, y) ∈ P.constraintSet ↔ y ∈ P.lowerFeasibleSet x := by
  rcases hx with ⟨⟨x', y₀⟩, hΦ, rfl⟩
  refine ⟨fun h ↦ h.2, fun hy ↦ ⟨fun p ↦ ?_, hy⟩⟩
  rw [hunc p x' y y₀]
  exact hΦ.1 p

/-- In the uncoupled setting with continuous data and compact `Φ`, for every `x ∈ pr₁(Φ)`,
`Ω(x)` and `Ψ(x)` are nonempty and compact, and `ψ^o(x)` and `ψ^p(x)` are nonempty. -/
theorem isCompact_reactionSet_of_uncoupled [TopologicalSpace U] [TopologicalSpace L]
    (hunc : P.IsUncoupled) (hF : Continuous (Function.uncurry P.upperObj))
    (hf : Continuous (Function.uncurry P.lowerObj))
    (hΦ_comp : IsCompact P.constraintSet) (hΦ_closed : IsClosed P.constraintSet)
    {x : U} (hx : x ∈ Prod.fst '' P.constraintSet) :
    (P.lowerFeasibleSet x).Nonempty ∧ IsCompact (P.lowerFeasibleSet x) ∧
      (P.reactionSet x).Nonempty ∧ IsCompact (P.reactionSet x) ∧
      (P.optimisticChoice x).Nonempty ∧ (P.pessimisticChoice x).Nonempty := by
  have hΩ_eq : P.lowerFeasibleSet x = {y : L | (x, y) ∈ P.constraintSet} := by
    ext y; exact (P.mem_constraintSet_iff_mem_lowerFeasibleSet_of_uncoupled hunc hx y).symm
  have hΩ_ne : (P.lowerFeasibleSet x).Nonempty := by
    rcases hx with ⟨⟨x', y₀⟩, hΦ, rfl⟩
    exact ⟨y₀, hΦ.2⟩
  have hΩ_closed : IsClosed (P.lowerFeasibleSet x) := by
    rw [hΩ_eq]
    exact hΦ_closed.preimage (continuous_const.prodMk continuous_id)
  have hΩ_sub : P.lowerFeasibleSet x ⊆ Prod.snd '' P.constraintSet := fun y hy ↦ by
    have hxy : (x, y) ∈ P.constraintSet := by rw [hΩ_eq] at hy; exact hy
    exact ⟨(x, y), hxy, rfl⟩
  have hΩ_comp : IsCompact (P.lowerFeasibleSet x) :=
    (hΦ_comp.image continuous_snd).of_isClosed_subset hΩ_closed hΩ_sub
  have hf_x : Continuous (P.lowerObj x) := hf.comp (continuous_const.prodMk continuous_id)
  obtain ⟨y_min, hy_minΩ, hy_min⟩ := hΩ_comp.exists_isMinOn hΩ_ne hf_x.continuousOn
  rw [isMinOn_iff] at hy_min
  have hΨ_ne : (P.reactionSet x).Nonempty := ⟨y_min, hy_minΩ, hy_min⟩
  have hΨ_closed : IsClosed (P.reactionSet x) := by
    have h_eq : P.reactionSet x = P.lowerFeasibleSet x ∩
        ⋂ z ∈ P.lowerFeasibleSet x, {y | P.lowerObj x y ≤ P.lowerObj x z} := by
      ext y; simp [mem_reactionSet_iff]
    rw [h_eq]
    exact hΩ_closed.inter (isClosed_biInter fun z _ ↦ isClosed_le hf_x continuous_const)
  have hΨ_comp : IsCompact (P.reactionSet x) :=
    hΩ_comp.of_isClosed_subset hΨ_closed (fun _ hy ↦ hy.1)
  have hF_x : Continuous (P.upperObj x) := hF.comp (continuous_const.prodMk continuous_id)
  obtain ⟨yo, hyoΨ, hyo_min⟩ := hΨ_comp.exists_isMinOn hΨ_ne hF_x.continuousOn
  obtain ⟨yp, hypΨ, hyp_max⟩ := hΨ_comp.exists_isMaxOn hΨ_ne hF_x.continuousOn
  rw [isMinOn_iff] at hyo_min
  rw [isMaxOn_iff] at hyp_max
  exact ⟨hΩ_ne, hΩ_comp, hΨ_ne, hΨ_comp, ⟨yo, hyoΨ, hyo_min⟩, ⟨yp, hypΨ, hyp_max⟩⟩

/-- Every `y ∈ ψ^p(x)` attains the pessimistic value `F(x, y) = φ^p(x)`. -/
theorem upperObj_eq_pessimisticValue_of_mem_pessimisticChoice
    {x : U} {y : L} (hy : y ∈ P.pessimisticChoice x) :
    P.upperObj x y = P.pessimisticValue x := by
  have hgreat : IsGreatest (P.upperObj x '' P.reactionSet x) (P.upperObj x y) :=
    ⟨⟨y, hy.1, rfl⟩, by rintro _ ⟨z, hz, rfl⟩; exact hy.2 z hz⟩
  exact hgreat.csSup_eq.symm

/-- Under uncoupled continuous compact assumptions, pessimistic bilevel optimality coincides with
minimizing `φ^p` over `pr₁(Φ)` paired with `y⋆ ∈ ψ^p(x⋆)`. -/
theorem isPessimisticOptimum_iff_pessimisticValue_uncoupled
    [TopologicalSpace U] [TopologicalSpace L]
    (hunc : P.IsUncoupled) (hF : Continuous (Function.uncurry P.upperObj))
    (hf : Continuous (Function.uncurry P.lowerObj))
    (hΦ_comp : IsCompact P.constraintSet) (hΦ_closed : IsClosed P.constraintSet) (z : U × L) :
    P.IsPessimisticOptimum z ↔
      z.1 ∈ Prod.fst '' P.constraintSet ∧ z.2 ∈ P.pessimisticChoice z.1 ∧
        ∀ x ∈ Prod.fst '' P.constraintSet, P.pessimisticValue z.1 ≤ P.pessimisticValue x := by
  constructor
  · intro hopt
    have hz1 : z.1 ∈ Prod.fst '' P.constraintSet := ⟨z, hopt.1.1, rfl⟩
    have hz_val : P.upperObj z.1 z.2 = P.pessimisticValue z.1 :=
      P.upperObj_eq_pessimisticValue_of_mem_pessimisticChoice hopt.1.2
    refine ⟨hz1, hopt.1.2, fun x hx ↦ ?_⟩
    obtain ⟨-, -, -, -, -, yp, hyp⟩ :=
      P.isCompact_reactionSet_of_uncoupled hunc hF hf hΦ_comp hΦ_closed hx
    have hxΦ : (x, yp) ∈ P.constraintSet :=
      (P.mem_constraintSet_iff_mem_lowerFeasibleSet_of_uncoupled hunc hx yp).2 hyp.1.1
    have hx_val : P.upperObj x yp = P.pessimisticValue x :=
      P.upperObj_eq_pessimisticValue_of_mem_pessimisticChoice hyp
    linarith [hopt.2 (x, yp) ⟨hxΦ, hyp⟩]
  · rintro ⟨hz1, hzψ, hmin⟩
    have hzΦ : z ∈ P.constraintSet :=
      (P.mem_constraintSet_iff_mem_lowerFeasibleSet_of_uncoupled hunc hz1 z.2).2 hzψ.1.1
    have hz_val : P.upperObj z.1 z.2 = P.pessimisticValue z.1 :=
      P.upperObj_eq_pessimisticValue_of_mem_pessimisticChoice hzψ
    refine ⟨⟨hzΦ, hzψ⟩, fun w hwIp ↦ ?_⟩
    have hw_val : P.upperObj w.1 w.2 = P.pessimisticValue w.1 :=
      P.upperObj_eq_pessimisticValue_of_mem_pessimisticChoice hwIp.2
    linarith [hmin w.1 ⟨w, hwIp.1, rfl⟩]

end BasicProps

end BilevelProgram

/-! ### 2. Mixed-Integer Bilevel Programs and Moore–Bard Relaxation -/

/-- A mixed-integer bilevel program on `(ιX → ℝ) × (ιY → ℝ)` specifying integer-constrained
coordinate sets `upperInt : Set ιX` and `lowerInt : Set ιY`. -/
@[ext]
structure MixedIntBilevelProgram (ιX ιY ιU ιL : Type*) where
  /-- Underlying continuous bilevel program. -/
  base : BilevelProgram (ιX → ℝ) (ιY → ℝ) ιU ιL
  /-- Upper-level indices required to take integer values. -/
  upperInt : Set ιX
  /-- Lower-level indices required to take integer values. -/
  lowerInt : Set ιY

section MixedInt

variable {ιX ιY ιU ιL : Type*}

/-- Mixed-integer lower reaction set
`Ψ_int(x) = argmin {f(x, y) | y ∈ Ω(x) ∧ y ∈ mixedIntPoints S_Y}`. -/
def mixedIntReactionSet (P : MixedIntBilevelProgram ιX ιY ιU ιL) (x : ιX → ℝ) : Set (ιY → ℝ) :=
  {y ∈ P.base.lowerFeasibleSet x | y ∈ mixedIntPoints P.lowerInt ∧
    ∀ z ∈ P.base.lowerFeasibleSet x, z ∈ mixedIntPoints P.lowerInt →
      P.base.lowerObj x y ≤ P.base.lowerObj x z}

theorem mixedIntReactionSet_def (P : MixedIntBilevelProgram ιX ιY ιU ιL) (x : ιX → ℝ) :
    mixedIntReactionSet P x =
      {y ∈ P.base.lowerFeasibleSet x | y ∈ mixedIntPoints P.lowerInt ∧
        ∀ z ∈ P.base.lowerFeasibleSet x, z ∈ mixedIntPoints P.lowerInt →
          P.base.lowerObj x y ≤ P.base.lowerObj x z} := by rfl

@[simp, grind =]
lemma mem_mixedIntReactionSet_iff {P : MixedIntBilevelProgram ιX ιY ιU ιL}
    {x : ιX → ℝ} {y : ιY → ℝ} :
    y ∈ mixedIntReactionSet P x ↔
      y ∈ P.base.lowerFeasibleSet x ∧ y ∈ mixedIntPoints P.lowerInt ∧
        ∀ z ∈ P.base.lowerFeasibleSet x, z ∈ mixedIntPoints P.lowerInt →
          P.base.lowerObj x y ≤ P.base.lowerObj x z := by rfl

/-- Mixed-integer inducible region `I_int`. -/
def mixedIntInducibleRegion (P : MixedIntBilevelProgram ιX ιY ιU ιL) :
    Set ((ιX → ℝ) × (ιY → ℝ)) :=
  {z ∈ P.base.constraintSet |
    z.1 ∈ mixedIntPoints P.upperInt ∧ z.2 ∈ mixedIntReactionSet P z.1}

theorem mixedIntInducibleRegion_def (P : MixedIntBilevelProgram ιX ιY ιU ιL) :
    mixedIntInducibleRegion P =
      {z ∈ P.base.constraintSet |
        z.1 ∈ mixedIntPoints P.upperInt ∧ z.2 ∈ mixedIntReactionSet P z.1} := by rfl

@[simp, grind =]
lemma mem_mixedIntInducibleRegion_iff {P : MixedIntBilevelProgram ιX ιY ιU ιL}
    {z : (ιX → ℝ) × (ιY → ℝ)} :
    z ∈ mixedIntInducibleRegion P ↔
      z ∈ P.base.constraintSet ∧
        z.1 ∈ mixedIntPoints P.upperInt ∧ z.2 ∈ mixedIntReactionSet P z.1 := by
  rfl

/-- Optimistic mixed-integer bilevel optimality. -/
def IsMixedIntOptimisticOptimum (P : MixedIntBilevelProgram ιX ιY ιU ιL)
    (z : (ιX → ℝ) × (ιY → ℝ)) : Prop :=
  z ∈ mixedIntInducibleRegion P ∧
    ∀ w ∈ mixedIntInducibleRegion P, P.base.upperObj z.1 z.2 ≤ P.base.upperObj w.1 w.2

theorem isMixedIntOptimisticOptimum_def (P : MixedIntBilevelProgram ιX ιY ιU ιL)
    (z : (ιX → ℝ) × (ιY → ℝ)) :
    IsMixedIntOptimisticOptimum P z =
      (z ∈ mixedIntInducibleRegion P ∧
        ∀ w ∈ mixedIntInducibleRegion P, P.base.upperObj z.1 z.2 ≤ P.base.upperObj w.1 w.2) := by
  rfl

@[simp, grind =]
lemma isMixedIntOptimisticOptimum_iff {P : MixedIntBilevelProgram ιX ιY ιU ιL}
    {z : (ιX → ℝ) × (ιY → ℝ)} :
    IsMixedIntOptimisticOptimum P z ↔
      z ∈ mixedIntInducibleRegion P ∧
        ∀ w ∈ mixedIntInducibleRegion P, P.base.upperObj z.1 z.2 ≤ P.base.upperObj w.1 w.2 := by
  rfl

/-- Relaxing only upper-level integrality (`upperInt := ∅`) enlarges the mixed-integer inducible
region and produces a valid lower bound on the optimistic optimal value when bounded below. -/
theorem mixedIntInducibleRegion_subset_upperRelax (P : MixedIntBilevelProgram ιX ιY ιU ιL) :
    mixedIntInducibleRegion P ⊆
      mixedIntInducibleRegion { base := P.base, upperInt := ∅, lowerInt := P.lowerInt } :=
  fun _ ⟨hΦ, _, hΨ⟩ ↦ ⟨hΦ, by simp, hΨ⟩

/-- Lower-bound validity of upper-integrality relaxation for mixed-integer bilevel programs. -/
theorem sInf_upperRelax_le_sInf_mixedInt (P : MixedIntBilevelProgram ιX ιY ιU ιL)
    (hne : (mixedIntInducibleRegion P).Nonempty)
    (hbdd : BddBelow ((fun z : (ιX → ℝ) × (ιY → ℝ) ↦ P.base.upperObj z.1 z.2) ''
      mixedIntInducibleRegion { base := P.base, upperInt := ∅, lowerInt := P.lowerInt })) :
    sInf ((fun z : (ιX → ℝ) × (ιY → ℝ) ↦ P.base.upperObj z.1 z.2) ''
      mixedIntInducibleRegion { base := P.base, upperInt := ∅, lowerInt := P.lowerInt }) ≤
      sInf ((fun z : (ιX → ℝ) × (ιY → ℝ) ↦ P.base.upperObj z.1 z.2) ''
        mixedIntInducibleRegion P) :=
  csInf_le_csInf hbdd (hne.image _)
    (image_mono (mixedIntInducibleRegion_subset_upperRelax P))

/-- Moore–Bard counterexample showing lower-level integrality relaxation need not yield a lower
bound: `F(x, y) = y`, `f(x, y) = -y` with `0 ≤ y ≤ 1` and `2y ≤ 1` gives integer value `0` and
relaxed value `1/2 > 0`. -/
theorem exists_lowerRelax_invalid_lowerBound :
    ∃ P : MixedIntBilevelProgram (Fin 1) (Fin 1) Empty (Fin 3),
      P.upperInt = ∅ ∧ P.lowerInt = Set.univ ∧
      (∀ x : Fin 1 → ℝ, mixedIntReactionSet P x = {fun _ ↦ (0 : ℝ)}) ∧
      (∀ x : Fin 1 → ℝ, mixedIntReactionSet { base := P.base, upperInt := ∅, lowerInt := ∅ } x =
        {fun _ ↦ (1 / 2 : ℝ)}) ∧
      (∀ z ∈ mixedIntInducibleRegion P, P.base.upperObj z.1 z.2 = 0) ∧
      (∀ z ∈ mixedIntInducibleRegion { base := P.base, upperInt := ∅, lowerInt := ∅ },
        P.base.upperObj z.1 z.2 = 1 / 2) := by
  let B : BilevelProgram (Fin 1 → ℝ) (Fin 1 → ℝ) Empty (Fin 3) :=
    { upperObj := fun _ y ↦ y 0
      lowerObj := fun _ y ↦ -y 0
      upperCon := fun p ↦ Empty.elim p
      lowerCon := fun q _ y ↦ match q with
        | 0 => -y 0
        | 1 => y 0 - 1
        | 2 => 2 * y 0 - 1 }
  let P : MixedIntBilevelProgram (Fin 1) (Fin 1) Empty (Fin 3) :=
    { base := B, upperInt := ∅, lowerInt := Set.univ }
  have hΩ : ∀ x y, y ∈ B.lowerFeasibleSet x ↔ 0 ≤ y 0 ∧ y 0 ≤ 1 / 2 := fun x y ↦ by
    rw [BilevelProgram.mem_lowerFeasibleSet_iff]
    constructor
    · intro h
      have h0 : -y 0 ≤ 0 := h 0
      have h2 : 2 * y 0 - 1 ≤ 0 := h 2
      constructor <;> linarith
    · rintro ⟨h0, h2⟩ q
      fin_cases q <;> dsimp [B] <;> linarith
  have hΨZ : ∀ x, mixedIntReactionSet P x = {fun _ ↦ (0 : ℝ)} := fun x ↦ by
    ext y
    simp only [mem_mixedIntReactionSet_iff, P, hΩ, mem_mixedIntPoints_iff, Set.mem_univ,
      forall_const, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨hy0, hyhalf⟩, hint, _⟩
      obtain ⟨k, hk⟩ := hint 0
      have hk0 : k = 0 := by
        have hle1 : (k : ℝ) ≤ 1 / 2 := hk.symm ▸ hyhalf
        have hge0 : (0 : ℝ) ≤ (k : ℝ) := hk.symm ▸ hy0
        have hk0' : 0 ≤ k := by exact_mod_cast hge0
        have hk1 : k < 1 := by exact_mod_cast (show (k : ℝ) < 1 by linarith)
        omega
      ext i; fin_cases i; simp [← hk, hk0]
    · rintro rfl
      refine ⟨⟨by norm_num, by norm_num⟩, fun _ ↦ ⟨0, by simp⟩,
        fun z ⟨hz0, hzhalf⟩ hz_int ↦ ?_⟩
      obtain ⟨k, hk⟩ := hz_int 0
      have hk0 : k = 0 := by
        have h1 : 0 ≤ k := by exact_mod_cast (hk.symm ▸ hz0 : (0 : ℝ) ≤ k)
        have h2 : k < 1 := by exact_mod_cast (show (k : ℝ) < 1 by linarith [hk.symm ▸ hzhalf])
        omega
      change -(0 : ℝ) ≤ -z 0
      simp [← hk, hk0]
  let PR : MixedIntBilevelProgram (Fin 1) (Fin 1) Empty (Fin 3) :=
    { base := B, upperInt := ∅, lowerInt := ∅ }
  have hΨR : ∀ x, mixedIntReactionSet PR x = {fun _ ↦ (1 / 2 : ℝ)} := fun x ↦ by
    ext y
    simp only [mem_mixedIntReactionSet_iff, PR, hΩ, mixedIntPoints_empty, Set.mem_univ, true_and,
      forall_const, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨_, hyhalf⟩, hmin⟩
      have hmin_half : -y 0 ≤ -(1 / 2 : ℝ) := hmin (fun _ ↦ 1 / 2) ⟨by norm_num, le_rfl⟩
      ext i; fin_cases i
      change y 0 = 1 / 2
      linarith
    · rintro rfl
      refine ⟨⟨by norm_num, le_rfl⟩, fun z ⟨_, hzhalf⟩ ↦ ?_⟩
      change -(1 / 2 : ℝ) ≤ -z 0
      exact neg_le_neg hzhalf
  refine ⟨P, rfl, rfl, hΨZ, hΨR, ?_, ?_⟩
  · intro z hz
    have hy : z.2 ∈ mixedIntReactionSet P z.1 := (mem_mixedIntInducibleRegion_iff.mp hz).2.2
    rw [hΨZ, Set.mem_singleton_iff] at hy
    simp [P, B, hy]
  · intro z hz
    have hy : z.2 ∈ mixedIntReactionSet PR z.1 := (mem_mixedIntInducibleRegion_iff.mp hz).2.2
    rw [hΨR, Set.mem_singleton_iff] at hy
    simp [P, B, hy]

end MixedInt

end

end Optimization.Bilevel
