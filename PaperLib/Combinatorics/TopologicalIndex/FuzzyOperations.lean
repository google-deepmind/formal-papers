/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.TopologicalIndex.FuzzyGraph

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fuzzy Graph Operations, Average Degree, and Fuzzy Regularity

Textbook operations and finite degree/regularity APIs (under standard Lean axioms) for
`SimpleGraph.FuzzyGraph` in the sense of Rosenfeld (1975), Mordeson–Nair (2000), and
Mordeson–Mathew (2024):

1. **Finite degree, average degree, and regularity extensions**: `fuzzyDegree_eq_sum_erase`,
   `fuzzyDegree_le_fuzzySize` ($d_\Gamma(v) \le m_\mu$), `averageFuzzyDegree`
   ($\lambda(\Gamma) = 2 m_\mu / |V|$), `averageFuzzyDegree_le_pred_card`,
   `sum_fuzzyDegree_sub_average`, and `IsFuzzyRegular` with
   `IsFuzzyRegular.fuzzyDegree_eq_average`.
2. **Standard fuzzy graph operations and degree formulas**:
   - Fuzzy complement `SimpleGraph.FuzzyGraph.complement` ($\mu^c(u, v) = \min(\nu(u), \nu(v)) -
     \mu(u, v)$ for $u \neq v$), with `fuzzyDegree_complement` and
     `fuzzyDegree_complement_of_vertexMem_eq_one`.
   - Disjoint union `SimpleGraph.FuzzyGraph.disjointUnion` on $V_1 \oplus V_2$, with vertex
     degree and fuzzy size additivity.
   - Fuzzy join `SimpleGraph.FuzzyGraph.fuzzyJoin` on $V_1 \oplus V_2$, with vertex degree
     formulas `fuzzyDegree_fuzzyJoin_inl` and `fuzzyDegree_fuzzyJoin_inr`.
   - Fuzzy Cartesian product `SimpleGraph.FuzzyGraph.cartesianProduct` on $V_1 \times V_2$, with
     general inequality `fuzzyDegree_cartesianProduct_le`, domination equality
     `fuzzyDegree_cartesianProduct_eq`, unit-weight specialization, and fuzzy size formula
     `fuzzySize_cartesianProduct_eq`.
   - Fuzzy tensor product `SimpleGraph.FuzzyGraph.tensorProduct` on $V_1 \times V_2$, with exact
     degree sum `fuzzyDegree_tensorProduct` and left-crisp factorization
     `fuzzyDegree_tensorProduct_of_left_crisp`.
   - Fuzzy lexicographic composition `SimpleGraph.FuzzyGraph.composition` on $V_1 \times V_2$,
     with domination and unit-weight degree formulas `fuzzyDegree_composition` and
     `fuzzyDegree_composition_of_vertexMem_eq_one`.

## Main declarations

- `SimpleGraph.FuzzyGraph.fuzzyDegree_eq_sum_erase`,
  `SimpleGraph.FuzzyGraph.fuzzyDegree_le_fuzzySize`,
  `SimpleGraph.FuzzyGraph.averageFuzzyDegree`,
  `SimpleGraph.FuzzyGraph.averageFuzzyDegree_def`,
  `SimpleGraph.FuzzyGraph.averageFuzzyDegree_eq_sum_div`,
  `SimpleGraph.FuzzyGraph.averageFuzzyDegree_nonneg`,
  `SimpleGraph.FuzzyGraph.averageFuzzyDegree_le_pred_card`,
  `SimpleGraph.FuzzyGraph.sum_fuzzyDegree_sub_average`,
  `SimpleGraph.FuzzyGraph.IsFuzzyRegular`, `SimpleGraph.FuzzyGraph.isFuzzyRegular_iff`,
  `SimpleGraph.FuzzyGraph.IsFuzzyRegular.fuzzyDegree_eq_average`.
- `SimpleGraph.FuzzyGraph.complement`, `SimpleGraph.FuzzyGraph.complement_vertexMem`,
  `SimpleGraph.FuzzyGraph.complement_edgeMem_of_ne`,
  `SimpleGraph.FuzzyGraph.fuzzyDegree_complement`,
  `SimpleGraph.FuzzyGraph.fuzzyDegree_complement_of_vertexMem_eq_one`.
- `SimpleGraph.FuzzyGraph.disjointUnion`, `SimpleGraph.FuzzyGraph.fuzzyDegree_disjointUnion_inl`,
  `SimpleGraph.FuzzyGraph.fuzzyDegree_disjointUnion_inr`,
  `SimpleGraph.FuzzyGraph.fuzzySize_disjointUnion`.
- `SimpleGraph.FuzzyGraph.fuzzyJoin`, `SimpleGraph.FuzzyGraph.fuzzyDegree_fuzzyJoin_inl`,
  `SimpleGraph.FuzzyGraph.fuzzyDegree_fuzzyJoin_inr`.
- `SimpleGraph.FuzzyGraph.cartesianProduct`,
  `SimpleGraph.FuzzyGraph.fuzzyDegree_cartesianProduct_le`,
  `SimpleGraph.FuzzyGraph.fuzzyDegree_cartesianProduct_eq`,
  `SimpleGraph.FuzzyGraph.fuzzyDegree_cartesianProduct_of_vertexMem_eq_one`,
  `SimpleGraph.FuzzyGraph.fuzzySize_cartesianProduct_eq`.
- `SimpleGraph.FuzzyGraph.tensorProduct`, `SimpleGraph.FuzzyGraph.fuzzyDegree_tensorProduct`,
  `SimpleGraph.FuzzyGraph.fuzzyDegree_tensorProduct_of_left_crisp`.
- `SimpleGraph.FuzzyGraph.composition`, `SimpleGraph.FuzzyGraph.fuzzyDegree_composition`,
  `SimpleGraph.FuzzyGraph.fuzzyDegree_composition_of_vertexMem_eq_one`.

## References

* Duaa Abdullah, *Degree Variance and the Fuzzy Sigma Index in Fuzzy Graphs*, arXiv:2604.13113
  (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset

namespace SimpleGraph

namespace FuzzyGraph

section AverageAndRegular

variable {V : Type*} [Fintype V] (Γ : FuzzyGraph V)

/-- Express vertex fuzzy degree as a sum over all other vertices `u ∈ Finset.univ.erase v`. -/
theorem fuzzyDegree_eq_sum_erase [DecidableEq V] (v : V) :
    Γ.fuzzyDegree v = ∑ u ∈ Finset.univ.erase v, Γ.edgeMem v u := by
  rw [fuzzyDegree_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v),
    Γ.edgeMem_self v, zero_add]

/-- In any loopless fuzzy graph, every vertex fuzzy degree is bounded above by the fuzzy size. -/
theorem fuzzyDegree_le_fuzzySize (v : V) : Γ.fuzzyDegree v ≤ Γ.fuzzySize := by
  classical
  have hsum :
      ∑ u : V, Γ.fuzzyDegree u =
        Γ.fuzzyDegree v + ∑ u ∈ Finset.univ.erase v, Γ.fuzzyDegree u :=
    (Finset.add_sum_erase Finset.univ Γ.fuzzyDegree (Finset.mem_univ v)).symm
  have hother :
      Γ.fuzzyDegree v ≤ ∑ u ∈ Finset.univ.erase v, Γ.fuzzyDegree u := by
    calc
      Γ.fuzzyDegree v = ∑ u ∈ Finset.univ.erase v, Γ.edgeMem v u :=
        Γ.fuzzyDegree_eq_sum_erase v
      _ = ∑ u ∈ Finset.univ.erase v, Γ.edgeMem u v := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Γ.edgeMem_symm]
      _ ≤ ∑ u ∈ Finset.univ.erase v, Γ.fuzzyDegree u := by
        refine Finset.sum_le_sum fun u _ ↦ ?_
        rw [fuzzyDegree_def]
        exact Finset.single_le_sum (fun w _ ↦ Γ.edgeMem_nonneg u w) (Finset.mem_univ v)
  linarith [Γ.sum_fuzzyDegree_eq_two_mul_fuzzySize]

/-- The **average fuzzy degree** $\lambda(\Gamma) = 2 m_\mu / |V|$ of a finite fuzzy graph
(defaulting to `0` when `V` is empty). -/
@[expose] noncomputable def averageFuzzyDegree : ℝ :=
  2 * Γ.fuzzySize / (Fintype.card V : ℝ)

/-- Definitional unfolding of `averageFuzzyDegree`. -/
theorem averageFuzzyDegree_def :
    Γ.averageFuzzyDegree = 2 * Γ.fuzzySize / (Fintype.card V : ℝ) := rfl

/-- Average fuzzy degree expressed as the arithmetic mean of vertex fuzzy degrees. -/
theorem averageFuzzyDegree_eq_sum_div :
    Γ.averageFuzzyDegree = (∑ v : V, Γ.fuzzyDegree v) / (Fintype.card V : ℝ) := by
  rw [averageFuzzyDegree_def, Γ.sum_fuzzyDegree_eq_two_mul_fuzzySize]

/-- Nonnegativity of average fuzzy degree. -/
theorem averageFuzzyDegree_nonneg : 0 ≤ Γ.averageFuzzyDegree := by
  rw [averageFuzzyDegree_def]
  exact div_nonneg (mul_nonneg (by norm_num) Γ.fuzzySize_nonneg) (Nat.cast_nonneg _)

@[simp, grind =]
theorem averageFuzzyDegree_bot : (bot : FuzzyGraph V).averageFuzzyDegree = 0 := by
  simp [averageFuzzyDegree_def]

/-- Average fuzzy degree is bounded above by `|V| - 1`. -/
theorem averageFuzzyDegree_le_pred_card :
    Γ.averageFuzzyDegree ≤ (Fintype.card V - 1 : ℕ) := by
  by_cases hV : Nonempty V
  · rw [averageFuzzyDegree_eq_sum_div]
    have hn : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    rw [div_le_iff₀ hn]
    calc
      ∑ v : V, Γ.fuzzyDegree v ≤ ∑ _v : V, ((Fintype.card V - 1 : ℕ) : ℝ) :=
        Finset.sum_le_sum fun v _ ↦ Γ.fuzzyDegree_le_pred_card v
      _ = ((Fintype.card V - 1 : ℕ) : ℝ) * (Fintype.card V : ℝ) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
  · rw [not_nonempty_iff] at hV
    simp [averageFuzzyDegree_def]

/-- Centered degree deviations sum to zero over all vertices. -/
theorem sum_fuzzyDegree_sub_average :
    ∑ v : V, (Γ.fuzzyDegree v - Γ.averageFuzzyDegree) = 0 := by
  by_cases hV : Nonempty V
  · have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      averageFuzzyDegree_eq_sum_div, mul_div_cancel₀ _ hn, sub_self]
  · rw [not_nonempty_iff] at hV
    simp

/-- A finite fuzzy graph is **fuzzy-regular** if all vertices share a common nonnegative fuzzy
degree. -/
def IsFuzzyRegular : Prop :=
  ∃ r : ℝ, 0 ≤ r ∧ ∀ v : V, Γ.fuzzyDegree v = r

@[simp, grind =]
theorem isFuzzyRegular_iff :
    Γ.IsFuzzyRegular ↔ ∃ r : ℝ, 0 ≤ r ∧ ∀ v : V, Γ.fuzzyDegree v = r := Iff.rfl

theorem isFuzzyRegular_bot : (bot : FuzzyGraph V).IsFuzzyRegular :=
  ⟨0, le_rfl, fun v ↦ by simp⟩

/-- In a nonempty fuzzy-regular graph of degree `r`, the average fuzzy degree equals `r`. -/
theorem IsFuzzyRegular.fuzzyDegree_eq_average {r : ℝ} (h : ∀ v : V, Γ.fuzzyDegree v = r)
    [Nonempty V] : Γ.averageFuzzyDegree = r := by
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [averageFuzzyDegree_eq_sum_div]
  simp [h, mul_div_cancel_left₀ _ hn]

end AverageAndRegular

section Operations

/-- The **fuzzy complement** `Γ.complement` on `V`, with vertex memberships unchanged and edge
memberships `μᶜ(u, v) = min (ν(u)) (ν(v)) - μ(u, v)` for `u ≠ v` and `0` on the diagonal. -/
@[expose] def complement {V : Type*} [DecidableEq V] (Γ : FuzzyGraph V) : FuzzyGraph V where
  vertexMem := Γ.vertexMem
  edgeMem u v := if u = v then 0 else min (Γ.vertexMem u) (Γ.vertexMem v) - Γ.edgeMem u v
  vertexMem_nonneg := Γ.vertexMem_nonneg
  vertexMem_le_one := Γ.vertexMem_le_one
  edgeMem_nonneg u v := by
    by_cases huv : u = v
    · simp [huv]
    · simp only [huv, ite_false, sub_nonneg]
      exact Γ.edgeMem_le_min u v
  edgeMem_symm u v := by
    by_cases huv : u = v
    · subst huv; simp
    · simp only [huv, Ne.symm huv, ite_false, min_comm, Γ.edgeMem_symm u v]
  edgeMem_self v := by simp
  edgeMem_le_min u v := by
    by_cases huv : u = v
    · subst huv; simp [Γ.vertexMem_nonneg]
    · simp only [huv, ite_false]
      linarith [Γ.edgeMem_nonneg u v]

@[simp, grind =]
theorem complement_vertexMem {V : Type*} [DecidableEq V] (Γ : FuzzyGraph V) (v : V) :
    Γ.complement.vertexMem v = Γ.vertexMem v := rfl

@[simp, grind =]
theorem complement_edgeMem_self {V : Type*} [DecidableEq V] (Γ : FuzzyGraph V) (v : V) :
    Γ.complement.edgeMem v v = 0 := by
  simp [complement]

theorem complement_edgeMem_of_ne {V : Type*} [DecidableEq V] (Γ : FuzzyGraph V)
    {u v : V} (huv : u ≠ v) :
    Γ.complement.edgeMem u v = min (Γ.vertexMem u) (Γ.vertexMem v) - Γ.edgeMem u v := by
  simp [complement, huv]

/-- Fuzzy degree formula in the fuzzy complement `Γ.complement`. -/
theorem fuzzyDegree_complement {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : FuzzyGraph V) (v : V) :
    Γ.complement.fuzzyDegree v =
      (∑ u ∈ Finset.univ.erase v, min (Γ.vertexMem v) (Γ.vertexMem u)) - Γ.fuzzyDegree v := by
  rw [Γ.complement.fuzzyDegree_eq_sum_erase v, Γ.fuzzyDegree_eq_sum_erase v,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hvu : v ≠ u := (Finset.ne_of_mem_erase hu).symm
  rw [Γ.complement_edgeMem_of_ne hvu]

/-- Fuzzy degree formula in `Γ.complement` when every vertex membership equals `1`. -/
theorem fuzzyDegree_complement_of_vertexMem_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : FuzzyGraph V) (hν : ∀ v : V, Γ.vertexMem v = 1) (v : V) :
    Γ.complement.fuzzyDegree v = ((Fintype.card V - 1 : ℕ) : ℝ) - Γ.fuzzyDegree v := by
  rw [Γ.fuzzyDegree_complement v]
  have hsum :
      ∑ u ∈ Finset.univ.erase v, min (Γ.vertexMem v) (Γ.vertexMem u) =
        ((Fintype.card V - 1 : ℕ) : ℝ) := by
    simp [hν]
  rw [hsum]

/-- The **disjoint union** `Γ₁.disjointUnion Γ₂` of two fuzzy graphs on `V₁ ⊕ V₂`. -/
@[expose] def disjointUnion {V₁ V₂ : Type*} (Γ₁ : FuzzyGraph V₁) (Γ₂ : FuzzyGraph V₂) :
    FuzzyGraph (V₁ ⊕ V₂) where
  vertexMem := Sum.elim Γ₁.vertexMem Γ₂.vertexMem
  edgeMem
    | .inl u₁, .inl u₂ => Γ₁.edgeMem u₁ u₂
    | .inr v₁, .inr v₂ => Γ₂.edgeMem v₁ v₂
    | .inl _, .inr _ => 0
    | .inr _, .inl _ => 0
  vertexMem_nonneg x := by
    cases x with
    | inl u => exact Γ₁.vertexMem_nonneg u
    | inr v => exact Γ₂.vertexMem_nonneg v
  vertexMem_le_one x := by
    cases x with
    | inl u => exact Γ₁.vertexMem_le_one u
    | inr v => exact Γ₂.vertexMem_le_one v
  edgeMem_nonneg x y := by
    cases x <;> cases y <;> simp [Γ₁.edgeMem_nonneg, Γ₂.edgeMem_nonneg]
  edgeMem_symm x y := by
    cases x <;> cases y <;> simp [Γ₁.edgeMem_symm, Γ₂.edgeMem_symm]
  edgeMem_self x := by
    cases x <;> simp [Γ₁.edgeMem_self, Γ₂.edgeMem_self]
  edgeMem_le_min x y := by
    cases x <;> cases y
    · exact Γ₁.edgeMem_le_min _ _
    · exact le_min (Γ₁.vertexMem_nonneg _) (Γ₂.vertexMem_nonneg _)
    · exact le_min (Γ₂.vertexMem_nonneg _) (Γ₁.vertexMem_nonneg _)
    · exact Γ₂.edgeMem_le_min _ _

@[simp, grind =]
theorem disjointUnion_vertexMem_inl {V₁ V₂ : Type*} (Γ₁ : FuzzyGraph V₁) (Γ₂ : FuzzyGraph V₂)
    (u : V₁) : (Γ₁.disjointUnion Γ₂).vertexMem (.inl u) = Γ₁.vertexMem u := rfl

@[simp, grind =]
theorem disjointUnion_vertexMem_inr {V₁ V₂ : Type*} (Γ₁ : FuzzyGraph V₁) (Γ₂ : FuzzyGraph V₂)
    (v : V₂) : (Γ₁.disjointUnion Γ₂).vertexMem (.inr v) = Γ₂.vertexMem v := rfl

@[simp, grind =]
theorem fuzzyDegree_disjointUnion_inl {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (Γ₁ : FuzzyGraph V₁) (Γ₂ : FuzzyGraph V₂) (u : V₁) :
    (Γ₁.disjointUnion Γ₂).fuzzyDegree (.inl u) = Γ₁.fuzzyDegree u := by
  simp [fuzzyDegree_def, disjointUnion, Fintype.sum_sum_type]

@[simp, grind =]
theorem fuzzyDegree_disjointUnion_inr {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (Γ₁ : FuzzyGraph V₁) (Γ₂ : FuzzyGraph V₂) (v : V₂) :
    (Γ₁.disjointUnion Γ₂).fuzzyDegree (.inr v) = Γ₂.fuzzyDegree v := by
  simp [fuzzyDegree_def, disjointUnion, Fintype.sum_sum_type]

/-- Fuzzy size is additive under disjoint union. -/
theorem fuzzySize_disjointUnion {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (Γ₁ : FuzzyGraph V₁) (Γ₂ : FuzzyGraph V₂) :
    (Γ₁.disjointUnion Γ₂).fuzzySize = Γ₁.fuzzySize + Γ₂.fuzzySize := by
  have hsum :
      (∑ x : V₁ ⊕ V₂, (Γ₁.disjointUnion Γ₂).fuzzyDegree x) =
        2 * (Γ₁.disjointUnion Γ₂).fuzzySize :=
    (Γ₁.disjointUnion Γ₂).sum_fuzzyDegree_eq_two_mul_fuzzySize
  rw [Fintype.sum_sum_type] at hsum
  simp only [fuzzyDegree_disjointUnion_inl, fuzzyDegree_disjointUnion_inr,
    Γ₁.sum_fuzzyDegree_eq_two_mul_fuzzySize, Γ₂.sum_fuzzyDegree_eq_two_mul_fuzzySize] at hsum
  linarith

/-- The **fuzzy join** `Γ₁.fuzzyJoin Γ₂` on `V₁ ⊕ V₂`, connecting every `u : V₁` and `v : V₂`
with edge membership `min (Γ₁.vertexMem u) (Γ₂.vertexMem v)`. -/
@[expose] def fuzzyJoin {V₁ V₂ : Type*} (Γ₁ : FuzzyGraph V₁) (Γ₂ : FuzzyGraph V₂) :
    FuzzyGraph (V₁ ⊕ V₂) where
  vertexMem := Sum.elim Γ₁.vertexMem Γ₂.vertexMem
  edgeMem
    | .inl u₁, .inl u₂ => Γ₁.edgeMem u₁ u₂
    | .inr v₁, .inr v₂ => Γ₂.edgeMem v₁ v₂
    | .inl u, .inr v => min (Γ₁.vertexMem u) (Γ₂.vertexMem v)
    | .inr v, .inl u => min (Γ₂.vertexMem v) (Γ₁.vertexMem u)
  vertexMem_nonneg x := by
    cases x with
    | inl u => exact Γ₁.vertexMem_nonneg u
    | inr v => exact Γ₂.vertexMem_nonneg v
  vertexMem_le_one x := by
    cases x with
    | inl u => exact Γ₁.vertexMem_le_one u
    | inr v => exact Γ₂.vertexMem_le_one v
  edgeMem_nonneg x y := by
    cases x <;> cases y
    · exact Γ₁.edgeMem_nonneg _ _
    · exact le_min (Γ₁.vertexMem_nonneg _) (Γ₂.vertexMem_nonneg _)
    · exact le_min (Γ₂.vertexMem_nonneg _) (Γ₁.vertexMem_nonneg _)
    · exact Γ₂.edgeMem_nonneg _ _
  edgeMem_symm x y := by
    cases x <;> cases y <;> simp [Γ₁.edgeMem_symm, Γ₂.edgeMem_symm, min_comm]
  edgeMem_self x := by
    cases x <;> simp [Γ₁.edgeMem_self, Γ₂.edgeMem_self]
  edgeMem_le_min x y := by
    cases x <;> cases y
    · exact Γ₁.edgeMem_le_min _ _
    · exact le_rfl
    · exact le_rfl
    · exact Γ₂.edgeMem_le_min _ _

@[simp, grind =]
theorem fuzzyJoin_vertexMem_inl {V₁ V₂ : Type*} (Γ₁ : FuzzyGraph V₁) (Γ₂ : FuzzyGraph V₂)
    (u : V₁) : (Γ₁.fuzzyJoin Γ₂).vertexMem (.inl u) = Γ₁.vertexMem u := rfl

@[simp, grind =]
theorem fuzzyJoin_vertexMem_inr {V₁ V₂ : Type*} (Γ₁ : FuzzyGraph V₁) (Γ₂ : FuzzyGraph V₂)
    (v : V₂) : (Γ₁.fuzzyJoin Γ₂).vertexMem (.inr v) = Γ₂.vertexMem v := rfl

/-- Left-summand vertex degree in `Γ₁.fuzzyJoin Γ₂`. -/
theorem fuzzyDegree_fuzzyJoin_inl {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (Γ₁ : FuzzyGraph V₁) (Γ₂ : FuzzyGraph V₂) (u : V₁) :
    (Γ₁.fuzzyJoin Γ₂).fuzzyDegree (.inl u) =
      Γ₁.fuzzyDegree u + ∑ v : V₂, min (Γ₁.vertexMem u) (Γ₂.vertexMem v) := by
  simp [fuzzyDegree_def, fuzzyJoin, Fintype.sum_sum_type]

/-- Right-summand vertex degree in `Γ₁.fuzzyJoin Γ₂`. -/
theorem fuzzyDegree_fuzzyJoin_inr {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (Γ₁ : FuzzyGraph V₁) (Γ₂ : FuzzyGraph V₂) (v : V₂) :
    (Γ₁.fuzzyJoin Γ₂).fuzzyDegree (.inr v) =
      Γ₂.fuzzyDegree v + ∑ u : V₁, min (Γ₁.vertexMem u) (Γ₂.vertexMem v) := by
  simp only [fuzzyDegree_def, fuzzyJoin, Fintype.sum_sum_type, min_comm]
  exact add_comm _ _

/-- The **fuzzy Cartesian product** `Γ₁.cartesianProduct Γ₂` on `V₁ × V₂` (Mordeson–Nair). -/
@[expose] def cartesianProduct {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    (Γ₁ : FuzzyGraph V₁) (Γ₂ : FuzzyGraph V₂) : FuzzyGraph (V₁ × V₂) where
  vertexMem p := min (Γ₁.vertexMem p.1) (Γ₂.vertexMem p.2)
  edgeMem p q :=
    if p.1 = q.1 then
      if p.2 = q.2 then 0 else min (Γ₁.vertexMem p.1) (Γ₂.edgeMem p.2 q.2)
    else if p.2 = q.2 then min (Γ₂.vertexMem p.2) (Γ₁.edgeMem p.1 q.1)
    else 0
  vertexMem_nonneg p := le_min (Γ₁.vertexMem_nonneg p.1) (Γ₂.vertexMem_nonneg p.2)
  vertexMem_le_one p := (min_le_left _ _).trans (Γ₁.vertexMem_le_one p.1)
  edgeMem_nonneg p q := by
    by_cases hu : p.1 = q.1 <;> by_cases hv : p.2 = q.2
    · simp [hu, hv]
    · simp [hu, hv, le_min (Γ₁.vertexMem_nonneg _) (Γ₂.edgeMem_nonneg _ _)]
    · simp [hu, hv, le_min (Γ₂.vertexMem_nonneg _) (Γ₁.edgeMem_nonneg _ _)]
    · simp [hu, hv]
  edgeMem_symm p q := by
    rcases p with ⟨u₁, v₁⟩
    rcases q with ⟨u₂, v₂⟩
    by_cases hu : u₁ = u₂ <;> by_cases hv : v₁ = v₂ <;>
      simp [hu, hv, eq_comm, Γ₁.edgeMem_symm, Γ₂.edgeMem_symm]
  edgeMem_self p := by simp
  edgeMem_le_min p q := by
    rcases p with ⟨u₁, v₁⟩
    rcases q with ⟨u₂, v₂⟩
    by_cases hu : u₁ = u₂
    · subst hu
      by_cases hv : v₁ = v₂
      · simp [hv, le_min (Γ₁.vertexMem_nonneg _) (Γ₂.vertexMem_nonneg _)]
      · simp only [hv, ite_true, ite_false]
        refine le_min ?_ ?_
        · exact le_min (min_le_left _ _)
            ((min_le_right _ _).trans (Γ₂.edgeMem_le_vertexMem_left v₁ v₂))
        · exact le_min (min_le_left _ _)
            ((min_le_right _ _).trans (Γ₂.edgeMem_le_vertexMem_right v₁ v₂))
    · by_cases hv : v₁ = v₂
      · subst hv
        simp only [hu, ite_true, ite_false]
        refine le_min ?_ ?_
        · exact le_min ((min_le_right _ _).trans (Γ₁.edgeMem_le_vertexMem_left u₁ u₂))
            (min_le_left _ _)
        · exact le_min ((min_le_right _ _).trans (Γ₁.edgeMem_le_vertexMem_right u₁ u₂))
            (min_le_left _ _)
      · simp [hu, hv, le_min (Γ₁.vertexMem_nonneg _) (Γ₂.vertexMem_nonneg _)]

@[simp, grind =]
theorem cartesianProduct_vertexMem {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    (Γ₁ : FuzzyGraph V₁) (Γ₂ : FuzzyGraph V₂) (p : V₁ × V₂) :
    (Γ₁.cartesianProduct Γ₂).vertexMem p = min (Γ₁.vertexMem p.1) (Γ₂.vertexMem p.2) := rfl

theorem cartesianProduct_edgeMem {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    (Γ₁ : FuzzyGraph V₁) (Γ₂ : FuzzyGraph V₂) (p q : V₁ × V₂) :
    (Γ₁.cartesianProduct Γ₂).edgeMem p q =
      if p.1 = q.1 then
        if p.2 = q.2 then 0 else min (Γ₁.vertexMem p.1) (Γ₂.edgeMem p.2 q.2)
      else if p.2 = q.2 then min (Γ₂.vertexMem p.2) (Γ₁.edgeMem p.1 q.1)
      else 0 := rfl

private theorem fuzzyDegree_cartesianProduct_sum {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] (Γ₁ : FuzzyGraph V₁) (Γ₂ : FuzzyGraph V₂) (p : V₁ × V₂) :
    (Γ₁.cartesianProduct Γ₂).fuzzyDegree p =
      (∑ u₂ : V₁, min (Γ₂.vertexMem p.2) (Γ₁.edgeMem p.1 u₂)) +
        (∑ v₂ : V₂, min (Γ₁.vertexMem p.1) (Γ₂.edgeMem p.2 v₂)) := by
  rw [fuzzyDegree_def, Fintype.sum_prod_type]
  have hrow (u₂ : V₁) :
      ∑ v₂ : V₂, (Γ₁.cartesianProduct Γ₂).edgeMem p (u₂, v₂) =
        if u₂ = p.1 then ∑ v₂ : V₂, min (Γ₁.vertexMem p.1) (Γ₂.edgeMem p.2 v₂)
        else min (Γ₂.vertexMem p.2) (Γ₁.edgeMem p.1 u₂) := by
    by_cases hu : u₂ = p.1
    · subst hu
      simp only [ite_true, cartesianProduct]
      refine Finset.sum_congr rfl fun v₂ _ ↦ ?_
      by_cases hv : p.2 = v₂
      · subst hv; simp [Γ₂.edgeMem_self, Γ₁.vertexMem_nonneg]
      · simp [hv]
    · simp only [hu, Ne.symm hu, ite_false, cartesianProduct]
      rw [Finset.sum_eq_single p.2]
      · simp
      · intro v₂ _ hv
        simp [Ne.symm hv]
      · intro hp2
        exact False.elim (hp2 (Finset.mem_univ p.2))
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p.1), hrow p.1]
  simp only [ite_true]
  have herase :
      (∑ x ∈ Finset.univ.erase p.1,
        ∑ v₂ : V₂, (Γ₁.cartesianProduct Γ₂).edgeMem p (x, v₂)) =
      ∑ x ∈ Finset.univ.erase p.1, min (Γ₂.vertexMem p.2) (Γ₁.edgeMem p.1 x) := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [hrow x, ite_eq_right (Finset.ne_of_mem_erase hx)]
  have hdiag :
      (∑ u₂ ∈ Finset.univ.erase p.1, min (Γ₂.vertexMem p.2) (Γ₁.edgeMem p.1 u₂)) =
        ∑ u₂ : V₁, min (Γ₂.vertexMem p.2) (Γ₁.edgeMem p.1 u₂) := by
    symm
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p.1), Γ₁.edgeMem_self p.1,
      min_eq_right (Γ₂.vertexMem_nonneg p.2), zero_add]
  rw [herase, hdiag, add_comm]

/-- Vertex fuzzy degree in `Γ₁.cartesianProduct Γ₂` is always at most the sum of factor
fuzzy degrees. -/
theorem fuzzyDegree_cartesianProduct_le {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] (Γ₁ : FuzzyGraph V₁) (Γ₂ : FuzzyGraph V₂) (p : V₁ × V₂) :
    (Γ₁.cartesianProduct Γ₂).fuzzyDegree p ≤ Γ₁.fuzzyDegree p.1 + Γ₂.fuzzyDegree p.2 := by
  rw [fuzzyDegree_cartesianProduct_sum, fuzzyDegree_def, fuzzyDegree_def]
  exact add_le_add
    (Finset.sum_le_sum fun _ _ ↦ min_le_right _ _)
    (Finset.sum_le_sum fun _ _ ↦ min_le_right _ _)

/-- Under vertex-edge weight domination, vertex fuzzy degree in `Γ₁.cartesianProduct Γ₂` equals
the sum of the factor fuzzy degrees. -/
theorem fuzzyDegree_cartesianProduct_eq {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] (Γ₁ : FuzzyGraph V₁) (Γ₂ : FuzzyGraph V₂)
    (h₁ : ∀ u v₁ v₂, Γ₂.edgeMem v₁ v₂ ≤ Γ₁.vertexMem u)
    (h₂ : ∀ v u₁ u₂, Γ₁.edgeMem u₁ u₂ ≤ Γ₂.vertexMem v) (p : V₁ × V₂) :
    (Γ₁.cartesianProduct Γ₂).fuzzyDegree p = Γ₁.fuzzyDegree p.1 + Γ₂.fuzzyDegree p.2 := by
  rw [fuzzyDegree_cartesianProduct_sum, fuzzyDegree_def, fuzzyDegree_def]
  congr 1
  · refine Finset.sum_congr rfl fun u₂ _ ↦ ?_
    rw [min_eq_right (h₂ p.2 p.1 u₂)]
  · refine Finset.sum_congr rfl fun v₂ _ ↦ ?_
    rw [min_eq_right (h₁ p.1 p.2 v₂)]

/-- Specialization of `fuzzyDegree_cartesianProduct_eq` when all vertex memberships equal `1`. -/
theorem fuzzyDegree_cartesianProduct_of_vertexMem_eq_one {V₁ V₂ : Type*} [Fintype V₁]
    [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂] (Γ₁ : FuzzyGraph V₁) (Γ₂ : FuzzyGraph V₂)
    (hν₁ : ∀ u : V₁, Γ₁.vertexMem u = 1) (hν₂ : ∀ v : V₂, Γ₂.vertexMem v = 1)
    (p : V₁ × V₂) :
    (Γ₁.cartesianProduct Γ₂).fuzzyDegree p = Γ₁.fuzzyDegree p.1 + Γ₂.fuzzyDegree p.2 :=
  fuzzyDegree_cartesianProduct_eq Γ₁ Γ₂
    (fun u v₁ v₂ ↦ by rw [hν₁ u]; exact Γ₂.edgeMem_le_one v₁ v₂)
    (fun v u₁ u₂ ↦ by rw [hν₂ v]; exact Γ₁.edgeMem_le_one u₁ u₂) p

/-- Under vertex-edge weight domination, `ew(Γ₁ □ Γ₂) = |V₂| * ew(Γ₁) + |V₁| * ew(Γ₂)`. -/
theorem fuzzySize_cartesianProduct_eq {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] (Γ₁ : FuzzyGraph V₁) (Γ₂ : FuzzyGraph V₂)
    (h₁ : ∀ u v₁ v₂, Γ₂.edgeMem v₁ v₂ ≤ Γ₁.vertexMem u)
    (h₂ : ∀ v u₁ u₂, Γ₁.edgeMem u₁ u₂ ≤ Γ₂.vertexMem v) :
    (Γ₁.cartesianProduct Γ₂).fuzzySize =
      (Fintype.card V₂ : ℝ) * Γ₁.fuzzySize + (Fintype.card V₁ : ℝ) * Γ₂.fuzzySize := by
  have hhand := (Γ₁.cartesianProduct Γ₂).sum_fuzzyDegree_eq_two_mul_fuzzySize
  rw [Fintype.sum_prod_type] at hhand
  simp_rw [fuzzyDegree_cartesianProduct_eq Γ₁ Γ₂ h₁ h₂, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at hhand
  have h1 : (∑ u : V₁, (Fintype.card V₂ : ℝ) * Γ₁.fuzzyDegree u) =
      (Fintype.card V₂ : ℝ) * (2 * Γ₁.fuzzySize) := by
    rw [← Finset.mul_sum, Γ₁.sum_fuzzyDegree_eq_two_mul_fuzzySize]
  rw [h1, Γ₂.sum_fuzzyDegree_eq_two_mul_fuzzySize] at hhand
  linarith

/-- The **fuzzy tensor product** (direct product) `Γ₁.tensorProduct Γ₂` on `V₁ × V₂` with
`μ((u₁, v₁), (u₂, v₂)) = min (μ₁(u₁, u₂)) (μ₂(v₁, v₂))`. -/
@[expose] def tensorProduct {V₁ V₂ : Type*} (Γ₁ : FuzzyGraph V₁) (Γ₂ : FuzzyGraph V₂) :
    FuzzyGraph (V₁ × V₂) where
  vertexMem p := min (Γ₁.vertexMem p.1) (Γ₂.vertexMem p.2)
  edgeMem p q := min (Γ₁.edgeMem p.1 q.1) (Γ₂.edgeMem p.2 q.2)
  vertexMem_nonneg p := le_min (Γ₁.vertexMem_nonneg p.1) (Γ₂.vertexMem_nonneg p.2)
  vertexMem_le_one p := (min_le_left _ _).trans (Γ₁.vertexMem_le_one p.1)
  edgeMem_nonneg p q := le_min (Γ₁.edgeMem_nonneg p.1 q.1) (Γ₂.edgeMem_nonneg p.2 q.2)
  edgeMem_symm p q := by simp [Γ₁.edgeMem_symm, Γ₂.edgeMem_symm]
  edgeMem_self p := by simp [Γ₁.edgeMem_self, Γ₂.edgeMem_nonneg]
  edgeMem_le_min p q :=
    le_min
      (le_min ((min_le_left _ _).trans (Γ₁.edgeMem_le_vertexMem_left p.1 q.1))
        ((min_le_right _ _).trans (Γ₂.edgeMem_le_vertexMem_left p.2 q.2)))
      (le_min ((min_le_left _ _).trans (Γ₁.edgeMem_le_vertexMem_right p.1 q.1))
        ((min_le_right _ _).trans (Γ₂.edgeMem_le_vertexMem_right p.2 q.2)))

@[simp, grind =]
theorem tensorProduct_vertexMem {V₁ V₂ : Type*} (Γ₁ : FuzzyGraph V₁) (Γ₂ : FuzzyGraph V₂)
    (p : V₁ × V₂) :
    (Γ₁.tensorProduct Γ₂).vertexMem p = min (Γ₁.vertexMem p.1) (Γ₂.vertexMem p.2) := rfl

@[simp, grind =]
theorem tensorProduct_edgeMem {V₁ V₂ : Type*} (Γ₁ : FuzzyGraph V₁) (Γ₂ : FuzzyGraph V₂)
    (p q : V₁ × V₂) :
    (Γ₁.tensorProduct Γ₂).edgeMem p q = min (Γ₁.edgeMem p.1 q.1) (Γ₂.edgeMem p.2 q.2) := rfl

/-- Exact fuzzy degree formula in the fuzzy tensor product `Γ₁.tensorProduct Γ₂`. -/
theorem fuzzyDegree_tensorProduct {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (Γ₁ : FuzzyGraph V₁) (Γ₂ : FuzzyGraph V₂) (p : V₁ × V₂) :
    (Γ₁.tensorProduct Γ₂).fuzzyDegree p =
      ∑ u₂ : V₁, ∑ v₂ : V₂, min (Γ₁.edgeMem p.1 u₂) (Γ₂.edgeMem p.2 v₂) := by
  rw [fuzzyDegree_def, Fintype.sum_prod_type]
  rfl

/-- When the left factor `Γ₁` has binary `{0, 1}` edge memberships, fuzzy degrees factor
multiplicatively in `Γ₁.tensorProduct Γ₂`. -/
theorem fuzzyDegree_tensorProduct_of_left_crisp {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (Γ₁ : FuzzyGraph V₁) (Γ₂ : FuzzyGraph V₂)
    (hcrisp : ∀ u₁ u₂ : V₁, Γ₁.edgeMem u₁ u₂ = 0 ∨ Γ₁.edgeMem u₁ u₂ = 1) (p : V₁ × V₂) :
    (Γ₁.tensorProduct Γ₂).fuzzyDegree p = Γ₁.fuzzyDegree p.1 * Γ₂.fuzzyDegree p.2 := by
  rw [fuzzyDegree_tensorProduct]
  have hterm (u₂ : V₁) (v₂ : V₂) :
      min (Γ₁.edgeMem p.1 u₂) (Γ₂.edgeMem p.2 v₂) =
        Γ₁.edgeMem p.1 u₂ * Γ₂.edgeMem p.2 v₂ := by
    rcases hcrisp p.1 u₂ with h0 | h1
    · rw [h0, zero_mul, min_eq_left (Γ₂.edgeMem_nonneg p.2 v₂)]
    · rw [h1, one_mul, min_eq_right (Γ₂.edgeMem_le_one p.2 v₂)]
  simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul, fuzzyDegree_def]

/-- The **fuzzy lexicographic composition** `Γ₁.composition Γ₂` on `V₁ × V₂`. -/
@[expose] def composition {V₁ V₂ : Type*} [DecidableEq V₁]
    (Γ₁ : FuzzyGraph V₁) (Γ₂ : FuzzyGraph V₂) : FuzzyGraph (V₁ × V₂) where
  vertexMem p := min (Γ₁.vertexMem p.1) (Γ₂.vertexMem p.2)
  edgeMem p q :=
    if p.1 = q.1 then min (Γ₁.vertexMem p.1) (Γ₂.edgeMem p.2 q.2)
    else min (Γ₁.edgeMem p.1 q.1) (min (Γ₂.vertexMem p.2) (Γ₂.vertexMem q.2))
  vertexMem_nonneg p := le_min (Γ₁.vertexMem_nonneg p.1) (Γ₂.vertexMem_nonneg p.2)
  vertexMem_le_one p := (min_le_left _ _).trans (Γ₁.vertexMem_le_one p.1)
  edgeMem_nonneg p q := by
    by_cases hu : p.1 = q.1
    · simp only [hu, ite_true]
      exact le_min (Γ₁.vertexMem_nonneg _) (Γ₂.edgeMem_nonneg _ _)
    · simp only [hu, ite_false]
      exact le_min (Γ₁.edgeMem_nonneg _ _)
        (le_min (Γ₂.vertexMem_nonneg _) (Γ₂.vertexMem_nonneg _))
  edgeMem_symm p q := by
    rcases p with ⟨u₁, v₁⟩
    rcases q with ⟨u₂, v₂⟩
    by_cases hu : u₁ = u₂
    · subst hu
      simp [Γ₂.edgeMem_symm]
    · have hu' : u₂ ≠ u₁ := Ne.symm hu
      simp [hu, hu', Γ₁.edgeMem_symm, min_comm]
  edgeMem_self p := by simp [Γ₂.edgeMem_self, Γ₁.vertexMem_nonneg]
  edgeMem_le_min p q := by
    rcases p with ⟨u₁, v₁⟩
    rcases q with ⟨u₂, v₂⟩
    by_cases hu : u₁ = u₂
    · subst hu
      simp only [ite_true]
      refine le_min ?_ ?_
      · exact le_min (min_le_left _ _)
          ((min_le_right _ _).trans (Γ₂.edgeMem_le_vertexMem_left v₁ v₂))
      · exact le_min (min_le_left _ _)
          ((min_le_right _ _).trans (Γ₂.edgeMem_le_vertexMem_right v₁ v₂))
    · simp only [hu, ite_false]
      refine le_min ?_ ?_
      · exact le_min ((min_le_left _ _).trans (Γ₁.edgeMem_le_vertexMem_left u₁ u₂))
          ((min_le_right _ _).trans (min_le_left _ _))
      · exact le_min ((min_le_left _ _).trans (Γ₁.edgeMem_le_vertexMem_right u₁ u₂))
          ((min_le_right _ _).trans (min_le_right _ _))

@[simp, grind =]
theorem composition_vertexMem {V₁ V₂ : Type*} [DecidableEq V₁]
    (Γ₁ : FuzzyGraph V₁) (Γ₂ : FuzzyGraph V₂) (p : V₁ × V₂) :
    (Γ₁.composition Γ₂).vertexMem p = min (Γ₁.vertexMem p.1) (Γ₂.vertexMem p.2) := rfl

theorem composition_edgeMem {V₁ V₂ : Type*} [DecidableEq V₁]
    (Γ₁ : FuzzyGraph V₁) (Γ₂ : FuzzyGraph V₂) (p q : V₁ × V₂) :
    (Γ₁.composition Γ₂).edgeMem p q =
      if p.1 = q.1 then min (Γ₁.vertexMem p.1) (Γ₂.edgeMem p.2 q.2)
      else min (Γ₁.edgeMem p.1 q.1) (min (Γ₂.vertexMem p.2) (Γ₂.vertexMem q.2)) := rfl

/-- Under vertex-edge weight domination, vertex fuzzy degree in the lexicographic composition
`Γ₁.composition Γ₂` equals `|V₂| * d_{Γ₁}(p.1) + d_{Γ₂}(p.2)`. -/
theorem fuzzyDegree_composition {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] (Γ₁ : FuzzyGraph V₁) (Γ₂ : FuzzyGraph V₂)
    (h₁ : ∀ u v₁ v₂, Γ₂.edgeMem v₁ v₂ ≤ Γ₁.vertexMem u)
    (h₂ : ∀ u₁ u₂ v₁ v₂, Γ₁.edgeMem u₁ u₂ ≤ min (Γ₂.vertexMem v₁) (Γ₂.vertexMem v₂))
    (p : V₁ × V₂) :
    (Γ₁.composition Γ₂).fuzzyDegree p =
      (Fintype.card V₂ : ℝ) * Γ₁.fuzzyDegree p.1 + Γ₂.fuzzyDegree p.2 := by
  rw [fuzzyDegree_def, Fintype.sum_prod_type]
  have hrow (u₂ : V₁) :
      ∑ v₂ : V₂, (Γ₁.composition Γ₂).edgeMem p (u₂, v₂) =
        if u₂ = p.1 then Γ₂.fuzzyDegree p.2
        else (Fintype.card V₂ : ℝ) * Γ₁.edgeMem p.1 u₂ := by
    by_cases hu : u₂ = p.1
    · subst hu
      simp only [ite_true, composition, fuzzyDegree_def]
      refine Finset.sum_congr rfl fun v₂ _ ↦ ?_
      exact min_eq_right (h₁ p.1 p.2 v₂)
    · simp only [hu, Ne.symm hu, ite_false, composition]
      have hterm : ∀ v₂ : V₂,
          min (Γ₁.edgeMem p.1 u₂) (min (Γ₂.vertexMem p.2) (Γ₂.vertexMem v₂)) =
            Γ₁.edgeMem p.1 u₂ :=
        fun v₂ ↦ min_eq_left (h₂ p.1 u₂ p.2 v₂)
      simp [hterm]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p.1), hrow p.1]
  simp only [ite_true]
  have herase :
      (∑ x ∈ Finset.univ.erase p.1, ∑ v₂ : V₂, (Γ₁.composition Γ₂).edgeMem p (x, v₂)) =
        ∑ x ∈ Finset.univ.erase p.1, (Fintype.card V₂ : ℝ) * Γ₁.edgeMem p.1 x := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [hrow x, ite_eq_right (Finset.ne_of_mem_erase hx)]
  have hdiag :
      (∑ u₂ ∈ Finset.univ.erase p.1, (Fintype.card V₂ : ℝ) * Γ₁.edgeMem p.1 u₂) =
        ∑ u₂ : V₁, (Fintype.card V₂ : ℝ) * Γ₁.edgeMem p.1 u₂ := by
    symm
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p.1), Γ₁.edgeMem_self p.1,
      mul_zero, zero_add]
  rw [herase, hdiag, ← Finset.mul_sum, ← fuzzyDegree_def, add_comm]

/-- Specialization of `fuzzyDegree_composition` when all vertex memberships equal `1`. -/
theorem fuzzyDegree_composition_of_vertexMem_eq_one {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] (Γ₁ : FuzzyGraph V₁) (Γ₂ : FuzzyGraph V₂)
    (hν₁ : ∀ u : V₁, Γ₁.vertexMem u = 1) (hν₂ : ∀ v : V₂, Γ₂.vertexMem v = 1)
    (p : V₁ × V₂) :
    (Γ₁.composition Γ₂).fuzzyDegree p =
      (Fintype.card V₂ : ℝ) * Γ₁.fuzzyDegree p.1 + Γ₂.fuzzyDegree p.2 :=
  fuzzyDegree_composition Γ₁ Γ₂
    (fun u v₁ v₂ ↦ by rw [hν₁ u]; exact Γ₂.edgeMem_le_one v₁ v₂)
    (fun u₁ u₂ v₁ v₂ ↦ by rw [hν₂ v₁, hν₂ v₂, min_self]; exact Γ₁.edgeMem_le_one u₁ u₂) p

end Operations

end FuzzyGraph

end SimpleGraph
