/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SpectralGraph.NetLaplacian.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases

/-!
# Signed Simple Graph Coalescence, Decomposition, and Complete Half-Negative Joins

Pointed vertex coalescence, separating-vertex decompositions, complete half-negative joins
`K_m ▽⁻ K_m`, and concrete `[Nontrivial]` witnesses for `SignedSimpleGraph`:

1. **Vertex coalescence**: `SignedSimpleGraph.CoalesceVertex`, `SignedSimpleGraph.coalesceInl`,
   `SignedSimpleGraph.coalesceInr`, `SignedSimpleGraph.coalesce`, connectedness and tree
   preservation, and net-degree additivity.
2. **Coalescence decompositions and joins**: `SignedSimpleGraph.IsCoalescenceDecomp`,
   `SignedSimpleGraph.isoCoalesceOfDecomp`, and `SignedSimpleGraph.completeHalfNegJoin`.
3. **Concrete `[Nontrivial]` witnesses**: `Fin 2`, `completeHalfNegJoin 2`, and `P₃`.

## Main declarations

- `SignedSimpleGraph.CoalesceVertex`, `SignedSimpleGraph.coalesceInl`,
  `SignedSimpleGraph.coalesceInr`, `SignedSimpleGraph.coalesce`,
  `SignedSimpleGraph.toSimpleGraph_coalesce_connected`,
  `SignedSimpleGraph.toSimpleGraph_coalesce_isTree`, `SignedSimpleGraph.coalesce_netDegree_none`
- `SignedSimpleGraph.IsCoalescenceDecomp`, `SignedSimpleGraph.isoCoalesceOfDecomp`,
  `SignedSimpleGraph.completeHalfNegJoin`, `SignedSimpleGraph.toSimpleGraph_completeHalfNegJoin`,
  `SignedSimpleGraph.netDegree_completeHalfNegJoin_inl`,
  `SignedSimpleGraph.netDegree_completeHalfNegJoin_inr`

## References

* Zhuang Xiong, *The nullity of the net Laplacian matrix of a signed graph*, arXiv:2310.12784
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped SignedSimpleGraph

namespace SignedSimpleGraph

/-! ### 4. Vertex Coalescence, Coalescence Decomposition, and Signed Complete Join -/

section Coalesce

variable {V₁ V₂ : Type*}

/-- Vertex type for the coalescence of `(V₁, u)` and `(V₂, v)`: `none` is the glued vertex and
`some (.inl x)` / `some (.inr y)` are the remaining vertices of `V₁` and `V₂`. -/
abbrev CoalesceVertex (u : V₁) (v : V₂) := Option ({x : V₁ // x ≠ u} ⊕ {y : V₂ // y ≠ v})

/-- Inclusion `V₁ → CoalesceVertex u v` mapping `u` to `none` and `x ≠ u` to `some (.inl ⟨x, _⟩)`.
-/
noncomputable def coalesceInl (u : V₁) (v : V₂) (x : V₁) : CoalesceVertex u v := by
  classical exact if h : x = u then none else some (.inl ⟨x, h⟩)

theorem coalesceInl_def (u : V₁) (v : V₂) (x : V₁) :
    coalesceInl u v x = by classical exact if h : x = u then none else some (.inl ⟨x, h⟩) := rfl

/-- Inclusion `V₂ → CoalesceVertex u v` mapping `v` to `none` and `y ≠ v` to `some (.inr ⟨y, _⟩)`.
-/
noncomputable def coalesceInr (u : V₁) (v : V₂) (y : V₂) : CoalesceVertex u v := by
  classical exact if h : y = v then none else some (.inr ⟨y, h⟩)

theorem coalesceInr_def (u : V₁) (v : V₂) (y : V₂) :
    coalesceInr u v y = by classical exact if h : y = v then none else some (.inr ⟨y, h⟩) := rfl

@[simp] theorem coalesceInl_self (u : V₁) (v : V₂) : coalesceInl u v u = none := by
  classical simp [coalesceInl_def]

@[simp] theorem coalesceInr_self (u : V₁) (v : V₂) : coalesceInr u v v = none := by
  classical simp [coalesceInr_def]

theorem coalesceInl_of_ne {u : V₁} (v : V₂) {x : V₁} (hx : x ≠ u) :
    coalesceInl u v x = some (.inl ⟨x, hx⟩) := by classical simp [coalesceInl_def, hx]

theorem coalesceInr_of_ne (u : V₁) {v y : V₂} (hy : y ≠ v) :
    coalesceInr u v y = some (.inr ⟨y, hy⟩) := by classical simp [coalesceInr_def, hy]

/-- `coalesceInl u v` is injective. -/
theorem coalesceInl_injective (u : V₁) (v : V₂) : Function.Injective (coalesceInl u v) := by
  classical intro x₁ x₂ h
  by_cases h₁ : x₁ = u <;> by_cases h₂ : x₂ = u <;> simp_all [coalesceInl_def]

/-- `coalesceInr u v` is injective. -/
theorem coalesceInr_injective (u : V₁) (v : V₂) : Function.Injective (coalesceInr u v) := by
  classical intro y₁ y₂ h
  by_cases h₁ : y₁ = v <;> by_cases h₂ : y₂ = v <;> simp_all [coalesceInr_def]

@[simp] theorem coalesceInl_eq_coalesceInl_iff (u : V₁) (v : V₂) (x₁ x₂ : V₁) :
    coalesceInl u v x₁ = coalesceInl u v x₂ ↔ x₁ = x₂ := (coalesceInl_injective u v).eq_iff

@[simp] theorem coalesceInr_eq_coalesceInr_iff (u : V₁) (v : V₂) (y₁ y₂ : V₂) :
    coalesceInr u v y₁ = coalesceInr u v y₂ ↔ y₁ = y₂ := (coalesceInr_injective u v).eq_iff

@[simp] theorem coalesceInl_eq_none_iff (u : V₁) (v : V₂) (x : V₁) :
    coalesceInl u v x = none ↔ x = u := by
  rw [← coalesceInl_self u v, coalesceInl_eq_coalesceInl_iff]

@[simp] theorem coalesceInr_eq_none_iff (u : V₁) (v : V₂) (y : V₂) :
    coalesceInr u v y = none ↔ y = v := by
  rw [← coalesceInr_self u v, coalesceInr_eq_coalesceInr_iff]

theorem coalesceInl_eq_coalesceInr_iff (u : V₁) (v : V₂) (x : V₁) (y : V₂) :
    coalesceInl u v x = coalesceInr u v y ↔ x = u ∧ y = v := by
  classical by_cases hx : x = u <;> by_cases hy : y = v <;>
    simp [coalesceInl_def, coalesceInr_def, hx, hy]

/-- Non-glued vertices from `V₁` and `V₂` map to distinct points of `CoalesceVertex u v`. -/
theorem coalesceInl_ne_coalesceInr {u : V₁} {v : V₂} {x : V₁} {y : V₂}
    (hx : x ≠ u) (hy : y ≠ v) : coalesceInl u v x ≠ coalesceInr u v y := by
  rw [coalesceInl_of_ne v hx, coalesceInr_of_ne u hy]; simp

private noncomputable def optionSubtypeEquiv {α : Type*} (w : α) :
    Option {a : α // a ≠ w} ≃ α where
  toFun | none => w | some a => a.val
  invFun a := by classical exact if h : a = w then none else some ⟨a, h⟩
  left_inv o := by classical rcases o with _ | a <;> [simp; simp [a.property]]
  right_inv a := by classical by_cases h : a = w <;> simp [h]

/-- Vertex count formula for coalescence: `|V(Γ₁ · Γ₂)| + 1 = |V₁| + |V₂|`. -/
theorem card_coalesceVertex [Fintype V₁] [Fintype V₂] (u : V₁) (v : V₂)
    [Fintype (CoalesceVertex u v)] :
    Fintype.card (CoalesceVertex u v) + 1 = Fintype.card V₁ + Fintype.card V₂ := by
  classical
  have hc : Fintype.card (CoalesceVertex u v) =
      Fintype.card {x : V₁ // x ≠ u} + Fintype.card {y : V₂ // y ≠ v} + 1 := by
    convert (Fintype.card_option (α := {x : V₁ // x ≠ u} ⊕ {y : V₂ // y ≠ v})).trans
      (by rw [Fintype.card_sum])
  have hc₁ : Fintype.card {x : V₁ // x ≠ u} + 1 = Fintype.card V₁ := by
    rw [← Fintype.card_option, Fintype.card_congr (optionSubtypeEquiv u)]
  have hc₂ : Fintype.card {y : V₂ // y ≠ v} + 1 = Fintype.card V₂ := by
    rw [← Fintype.card_option, Fintype.card_congr (optionSubtypeEquiv v)]
  omega

/-- The vertex coalescence `Γ₁ · Γ₂` obtained by identifying vertex `u : V₁` of `Γ₁` with vertex
`v : V₂` of `Γ₂` while keeping all remaining vertices disjoint. -/
def coalesce (Γ₁ : SignedSimpleGraph V₁) (Γ₂ : SignedSimpleGraph V₂) (u : V₁) (v : V₂) :
    SignedSimpleGraph (CoalesceVertex u v) where
  pos :=
    { Adj a b :=
        (∃ x₁ x₂, coalesceInl u v x₁ = a ∧ coalesceInl u v x₂ = b ∧ Γ₁.pos.Adj x₁ x₂) ∨
        (∃ y₁ y₂, coalesceInr u v y₁ = a ∧ coalesceInr u v y₂ = b ∧ Γ₂.pos.Adj y₁ y₂)
      symm.symm _ _ h := by
        rcases h with ⟨x₁, x₂, h₁, h₂, hadj⟩ | ⟨y₁, y₂, h₁, h₂, hadj⟩
        · exact Or.inl ⟨x₂, x₁, h₂, h₁, hadj.symm⟩
        · exact Or.inr ⟨y₂, y₁, h₂, h₁, hadj.symm⟩
      loopless.irrefl _ h := by
        rcases h with ⟨x₁, x₂, h₁, h₂, hadj⟩ | ⟨y₁, y₂, h₁, h₂, hadj⟩
        · exact Γ₁.pos.irrefl (coalesceInl_injective u v (h₁.trans h₂.symm) ▸ hadj)
        · exact Γ₂.pos.irrefl (coalesceInr_injective u v (h₁.trans h₂.symm) ▸ hadj) }
  neg :=
    { Adj a b :=
        (∃ x₁ x₂, coalesceInl u v x₁ = a ∧ coalesceInl u v x₂ = b ∧ Γ₁.neg.Adj x₁ x₂) ∨
        (∃ y₁ y₂, coalesceInr u v y₁ = a ∧ coalesceInr u v y₂ = b ∧ Γ₂.neg.Adj y₁ y₂)
      symm.symm _ _ h := by
        rcases h with ⟨x₁, x₂, h₁, h₂, hadj⟩ | ⟨y₁, y₂, h₁, h₂, hadj⟩
        · exact Or.inl ⟨x₂, x₁, h₂, h₁, hadj.symm⟩
        · exact Or.inr ⟨y₂, y₁, h₂, h₁, hadj.symm⟩
      loopless.irrefl _ h := by
        rcases h with ⟨x₁, x₂, h₁, h₂, hadj⟩ | ⟨y₁, y₂, h₁, h₂, hadj⟩
        · exact Γ₁.neg.irrefl (coalesceInl_injective u v (h₁.trans h₂.symm) ▸ hadj)
        · exact Γ₂.neg.irrefl (coalesceInr_injective u v (h₁.trans h₂.symm) ▸ hadj) }
  disjoint := SimpleGraph.disjoint_left.mpr fun _ _ ha hb ↦ by
    rcases ha with ⟨x₁, x₂, hx₁, hx₂, hadj₁⟩ | ⟨y₁, y₂, hy₁, hy₂, hadj₂⟩
    · rcases hb with ⟨x₁', x₂', hx₁', hx₂', hadj₁'⟩ | ⟨y₁', y₂', hy₁', hy₂', _⟩
      · exact SimpleGraph.disjoint_left.mp Γ₁.disjoint _ _ hadj₁
          ((coalesceInl_injective u v (hx₁.trans hx₁'.symm)) ▸
            (coalesceInl_injective u v (hx₂.trans hx₂'.symm)) ▸ hadj₁')
      · exact Γ₁.pos.irrefl
          (((coalesceInl_eq_coalesceInr_iff u v x₁ y₁').mp (hx₁.trans hy₁'.symm)).1 ▸
            ((coalesceInl_eq_coalesceInr_iff u v x₂ y₂').mp (hx₂.trans hy₂'.symm)).1 ▸ hadj₁)
    · rcases hb with ⟨x₁', x₂', hx₁', hx₂', _⟩ | ⟨y₁', y₂', hy₁', hy₂', hadj₂'⟩
      · exact Γ₂.pos.irrefl
          (((coalesceInl_eq_coalesceInr_iff u v x₁' y₁).mp (hx₁'.trans hy₁.symm)).2 ▸
            ((coalesceInl_eq_coalesceInr_iff u v x₂' y₂).mp (hx₂'.trans hy₂.symm)).2 ▸ hadj₂)
      · exact SimpleGraph.disjoint_left.mp Γ₂.disjoint _ _ hadj₂
          ((coalesceInr_injective u v (hy₁.trans hy₁'.symm)) ▸
            (coalesceInr_injective u v (hy₂.trans hy₂'.symm)) ▸ hadj₂')

private lemma coalesce_adj_inl_aux {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {u : V₁} {v : V₂}
    {x₁ x₂ : V₁}
    (h : (∃ a₁ a₂, coalesceInl u v a₁ = coalesceInl u v x₁ ∧
          coalesceInl u v a₂ = coalesceInl u v x₂ ∧ G₁.Adj a₁ a₂) ∨
        (∃ b₁ b₂, coalesceInr u v b₁ = coalesceInl u v x₁ ∧
          coalesceInr u v b₂ = coalesceInl u v x₂ ∧ G₂.Adj b₁ b₂)) :
    G₁.Adj x₁ x₂ := by
  rcases h with ⟨a₁, a₂, ha₁, ha₂, hadj⟩ | ⟨b₁, b₂, hb₁, hb₂, hadj⟩
  · exact (coalesceInl_injective u v ha₁) ▸ (coalesceInl_injective u v ha₂) ▸ hadj
  · exact False.elim (G₂.irrefl
      (((coalesceInl_eq_coalesceInr_iff u v x₁ b₁).mp hb₁.symm).2 ▸
        ((coalesceInl_eq_coalesceInr_iff u v x₂ b₂).mp hb₂.symm).2 ▸ hadj))

private lemma coalesce_adj_inr_aux {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {u : V₁} {v : V₂}
    {y₁ y₂ : V₂}
    (h : (∃ a₁ a₂, coalesceInl u v a₁ = coalesceInr u v y₁ ∧
          coalesceInl u v a₂ = coalesceInr u v y₂ ∧ G₁.Adj a₁ a₂) ∨
        (∃ b₁ b₂, coalesceInr u v b₁ = coalesceInr u v y₁ ∧
          coalesceInr u v b₂ = coalesceInr u v y₂ ∧ G₂.Adj b₁ b₂)) :
    G₂.Adj y₁ y₂ := by
  rcases h with ⟨a₁, a₂, ha₁, ha₂, hadj⟩ | ⟨b₁, b₂, hb₁, hb₂, hadj⟩
  · exact False.elim (G₁.irrefl
      (((coalesceInl_eq_coalesceInr_iff u v a₁ y₁).mp ha₁).1 ▸
        ((coalesceInl_eq_coalesceInr_iff u v a₂ y₂).mp ha₂).1 ▸ hadj))
  · exact (coalesceInr_injective u v hb₁) ▸ (coalesceInr_injective u v hb₂) ▸ hadj

@[simp] theorem coalesce_pos_adj_inl (Γ₁ : SignedSimpleGraph V₁) (Γ₂ : SignedSimpleGraph V₂)
    (u : V₁) (v : V₂) (x₁ x₂ : V₁) :
    (Γ₁.coalesce Γ₂ u v).pos.Adj (coalesceInl u v x₁) (coalesceInl u v x₂) ↔
      Γ₁.pos.Adj x₁ x₂ := ⟨coalesce_adj_inl_aux, fun h ↦ Or.inl ⟨x₁, x₂, rfl, rfl, h⟩⟩

@[simp] theorem coalesce_pos_adj_inr (Γ₁ : SignedSimpleGraph V₁) (Γ₂ : SignedSimpleGraph V₂)
    (u : V₁) (v : V₂) (y₁ y₂ : V₂) :
    (Γ₁.coalesce Γ₂ u v).pos.Adj (coalesceInr u v y₁) (coalesceInr u v y₂) ↔
      Γ₂.pos.Adj y₁ y₂ := ⟨coalesce_adj_inr_aux, fun h ↦ Or.inr ⟨y₁, y₂, rfl, rfl, h⟩⟩

@[simp] theorem coalesce_neg_adj_inl (Γ₁ : SignedSimpleGraph V₁) (Γ₂ : SignedSimpleGraph V₂)
    (u : V₁) (v : V₂) (x₁ x₂ : V₁) :
    (Γ₁.coalesce Γ₂ u v).neg.Adj (coalesceInl u v x₁) (coalesceInl u v x₂) ↔
      Γ₁.neg.Adj x₁ x₂ := ⟨coalesce_adj_inl_aux, fun h ↦ Or.inl ⟨x₁, x₂, rfl, rfl, h⟩⟩

@[simp] theorem coalesce_neg_adj_inr (Γ₁ : SignedSimpleGraph V₁) (Γ₂ : SignedSimpleGraph V₂)
    (u : V₁) (v : V₂) (y₁ y₂ : V₂) :
    (Γ₁.coalesce Γ₂ u v).neg.Adj (coalesceInr u v y₁) (coalesceInr u v y₂) ↔
      Γ₂.neg.Adj y₁ y₂ := ⟨coalesce_adj_inr_aux, fun h ↦ Or.inr ⟨y₁, y₂, rfl, rfl, h⟩⟩

theorem coalesce_toSimpleGraph_adj_inl (Γ₁ : SignedSimpleGraph V₁) (Γ₂ : SignedSimpleGraph V₂)
    (u : V₁) (v : V₂) (x₁ x₂ : V₁) :
    (Γ₁.coalesce Γ₂ u v).toSimpleGraph.Adj (coalesceInl u v x₁) (coalesceInl u v x₂) ↔
      Γ₁.toSimpleGraph.Adj x₁ x₂ := by simp [toSimpleGraph_adj]

theorem coalesce_toSimpleGraph_adj_inr (Γ₁ : SignedSimpleGraph V₁) (Γ₂ : SignedSimpleGraph V₂)
    (u : V₁) (v : V₂) (y₁ y₂ : V₂) :
    (Γ₁.coalesce Γ₂ u v).toSimpleGraph.Adj (coalesceInr u v y₁) (coalesceInr u v y₂) ↔
      Γ₂.toSimpleGraph.Adj y₁ y₂ := by simp [toSimpleGraph_adj]

/-- No edge in `Γ₁.coalesce Γ₂ u v` connects a non-glued vertex of `Γ₁` to a non-glued vertex
of `Γ₂`. -/
theorem not_coalesce_toSimpleGraph_adj_inl_inr (Γ₁ : SignedSimpleGraph V₁)
    (Γ₂ : SignedSimpleGraph V₂) {u : V₁} {v : V₂} {x : V₁} {y : V₂} (hx : x ≠ u) (hy : y ≠ v) :
    ¬(Γ₁.coalesce Γ₂ u v).toSimpleGraph.Adj (coalesceInl u v x) (coalesceInr u v y) := by
  intro h
  rcases h with (⟨_, _, _, hx₂, _⟩ | ⟨_, _, hy₁, _, _⟩) |
      (⟨_, _, _, hx₂, _⟩ | ⟨_, _, hy₁, _, _⟩)
  · exact hy ((coalesceInl_eq_coalesceInr_iff u v _ y).mp hx₂).2
  · exact hx ((coalesceInl_eq_coalesceInr_iff u v x _).mp hy₁.symm).1
  · exact hy ((coalesceInl_eq_coalesceInr_iff u v _ y).mp hx₂).2
  · exact hx ((coalesceInl_eq_coalesceInr_iff u v x _).mp hy₁.symm).1

private lemma optionCongr_sumComm_inl (u : V₁) (v : V₂) (x : V₁) :
    Equiv.optionCongr (Equiv.sumComm {x : V₁ // x ≠ u} {y : V₂ // y ≠ v}) (coalesceInl u v x) =
      coalesceInr v u x := by
  classical
  by_cases hx : x = u
  · subst hx; simp
  · simp [coalesceInl_of_ne v hx, coalesceInr_of_ne v hx]

private lemma optionCongr_sumComm_inr (u : V₁) (v : V₂) (y : V₂) :
    Equiv.optionCongr (Equiv.sumComm {x : V₁ // x ≠ u} {y : V₂ // y ≠ v}) (coalesceInr u v y) =
      coalesceInl v u y := by
  classical
  by_cases hy : y = v
  · subst hy; simp
  · simp [coalesceInr_of_ne u hy, coalesceInl_of_ne u hy]

private lemma coalesceSymm_adj_aux (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (u : V₁) (v : V₂)
    (a b : CoalesceVertex u v) :
    ((∃ y₁ y₂, coalesceInl v u y₁ = Equiv.optionCongr (Equiv.sumComm _ _) a ∧
          coalesceInl v u y₂ = Equiv.optionCongr (Equiv.sumComm _ _) b ∧ G₂.Adj y₁ y₂) ∨
        (∃ x₁ x₂, coalesceInr v u x₁ = Equiv.optionCongr (Equiv.sumComm _ _) a ∧
          coalesceInr v u x₂ = Equiv.optionCongr (Equiv.sumComm _ _) b ∧ G₁.Adj x₁ x₂)) ↔
      ((∃ x₁ x₂, coalesceInl u v x₁ = a ∧ coalesceInl u v x₂ = b ∧ G₁.Adj x₁ x₂) ∨
        (∃ y₁ y₂, coalesceInr u v y₁ = a ∧ coalesceInr u v y₂ = b ∧ G₂.Adj y₁ y₂)) := by
  let e := Equiv.optionCongr (Equiv.sumComm {x : V₁ // x ≠ u} {y : V₂ // y ≠ v})
  have h1 : ∀ y : V₂, e.symm (coalesceInl v u y) = coalesceInr u v y := fun y ↦
    e.symm_apply_eq.mpr (optionCongr_sumComm_inr u v y).symm
  have h2 : ∀ x : V₁, e.symm (coalesceInr v u x) = coalesceInl u v x := fun x ↦
    e.symm_apply_eq.mpr (optionCongr_sumComm_inl u v x).symm
  constructor
  · rintro (⟨y₁, y₂, hy₁, hy₂, hadj⟩ | ⟨x₁, x₂, hx₁, hx₂, hadj⟩)
    · exact Or.inr ⟨y₁, y₂, by rw [← h1, hy₁, e.symm_apply_apply],
        by rw [← h1, hy₂, e.symm_apply_apply], hadj⟩
    · exact Or.inl ⟨x₁, x₂, by rw [← h2, hx₁, e.symm_apply_apply],
        by rw [← h2, hx₂, e.symm_apply_apply], hadj⟩
  · rintro (⟨x₁, x₂, rfl, rfl, hadj⟩ | ⟨y₁, y₂, rfl, rfl, hadj⟩)
    · exact Or.inr ⟨x₁, x₂, (optionCongr_sumComm_inl u v x₁).symm,
        (optionCongr_sumComm_inl u v x₂).symm, hadj⟩
    · exact Or.inl ⟨y₁, y₂, (optionCongr_sumComm_inr u v y₁).symm,
        (optionCongr_sumComm_inr u v y₂).symm, hadj⟩

/-- Symmetry isomorphism `Γ₁.coalesce Γ₂ u v ≃ₛ Γ₂.coalesce Γ₁ v u`. -/
def coalesceSymm (Γ₁ : SignedSimpleGraph V₁) (Γ₂ : SignedSimpleGraph V₂) (u : V₁) (v : V₂) :
    Γ₁.coalesce Γ₂ u v ≃ₛ Γ₂.coalesce Γ₁ v u where
  toEquiv := Equiv.optionCongr (Equiv.sumComm _ _)
  map_pos_iff' {a b} := by exact coalesceSymm_adj_aux Γ₁.pos Γ₂.pos u v a b
  map_neg_iff' {a b} := by exact coalesceSymm_adj_aux Γ₁.neg Γ₂.neg u v a b

private noncomputable def coalesceInlHom (Γ₁ : SignedSimpleGraph V₁) (Γ₂ : SignedSimpleGraph V₂)
    (u : V₁) (v : V₂) : Γ₁.toSimpleGraph →g (Γ₁.coalesce Γ₂ u v).toSimpleGraph where
  toFun := coalesceInl u v; map_rel' h := (coalesce_toSimpleGraph_adj_inl Γ₁ Γ₂ u v _ _).mpr h

private noncomputable def coalesceInrHom (Γ₁ : SignedSimpleGraph V₁) (Γ₂ : SignedSimpleGraph V₂)
    (u : V₁) (v : V₂) : Γ₂.toSimpleGraph →g (Γ₁.coalesce Γ₂ u v).toSimpleGraph where
  toFun := coalesceInr u v; map_rel' h := (coalesce_toSimpleGraph_adj_inr Γ₁ Γ₂ u v _ _).mpr h

/-- Coalescence preserves connectedness of the underlying simple graphs. -/
theorem toSimpleGraph_coalesce_connected {Γ₁ : SignedSimpleGraph V₁} {Γ₂ : SignedSimpleGraph V₂}
    {u : V₁} {v : V₂} (h₁ : Γ₁.toSimpleGraph.Connected) (h₂ : Γ₂.toSimpleGraph.Connected) :
    (Γ₁.coalesce Γ₂ u v).toSimpleGraph.Connected := by
  refine (SimpleGraph.connected_iff_exists_forall_reachable _).mpr ⟨none, fun a ↦ ?_⟩
  rcases a with _ | (x | y)
  · rfl
  · simpa [coalesceInlHom, coalesceInl_of_ne v x.property] using
      (h₁.preconnected u x.val).map (coalesceInlHom Γ₁ Γ₂ u v)
  · simpa [coalesceInrHom, coalesceInr_of_ne u y.property] using
      (h₂.preconnected v y.val).map (coalesceInrHom Γ₁ Γ₂ u v)

private def coalesceProjLeft (u : V₁) (v : V₂) : CoalesceVertex u v → V₁
  | none => u | some (.inl x) => x.val | some (.inr _) => u

@[simp] private lemma coalesceProjLeft_inl (u : V₁) (v : V₂) (x : V₁) :
    coalesceProjLeft u v (coalesceInl u v x) = x := by
  classical by_cases hx : x = u <;> simp [coalesceInl_def, coalesceProjLeft, hx]

@[simp] private lemma coalesceProjLeft_inr (u : V₁) (v : V₂) (y : V₂) :
    coalesceProjLeft u v (coalesceInr u v y) = u := by
  classical by_cases hy : y = v <;> simp [coalesceInr_def, coalesceProjLeft, hy]

private lemma coalesce_isBridge_inl {Γ₁ : SignedSimpleGraph V₁} {Γ₂ : SignedSimpleGraph V₂}
    {u : V₁} {v : V₂} (h₁ : Γ₁.toSimpleGraph.IsAcyclic) {x₁ x₂ : V₁}
    (hx : Γ₁.toSimpleGraph.Adj x₁ x₂) :
    (Γ₁.coalesce Γ₂ u v).toSimpleGraph.IsBridge s(coalesceInl u v x₁, coalesceInl u v x₂) := by
  rw [SimpleGraph.isBridge_iff]; rintro ⟨p⟩
  have hreach : ∀ {c d : CoalesceVertex u v},
      ((Γ₁.coalesce Γ₂ u v).toSimpleGraph.deleteEdges
        {s(coalesceInl u v x₁, coalesceInl u v x₂)}).Walk c d →
      (Γ₁.toSimpleGraph.deleteEdges {s(x₁, x₂)}).Reachable
        (coalesceProjLeft u v c) (coalesceProjLeft u v d) := by
    intro c d q
    induction q with
    | nil => rfl
    | @cons c c' d hstep _ ih =>
      rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at hstep
      have hsub : ∀ {a₁ a₂ : V₁}, coalesceInl u v a₁ = c → coalesceInl u v a₂ = c' →
          Γ₁.toSimpleGraph.Adj a₁ a₂ →
          (Γ₁.toSimpleGraph.deleteEdges {s(x₁, x₂)}).Reachable
            (coalesceProjLeft u v c) (coalesceProjLeft u v d) := by
        rintro a₁ a₂ rfl rfl hadj
        have hne : s(a₁, a₂) ≠ s(x₁, x₂) := fun heq ↦ hstep.2 (by
          simpa [Sym2.map_mk] using congrArg (Sym2.map (coalesceInl u v)) heq)
        simp only [coalesceProjLeft_inl] at ih ⊢
        exact ((SimpleGraph.deleteEdges_adj.mpr ⟨hadj, hne⟩).reachable).trans ih
      rcases hstep.1 with (⟨a₁, a₂, ha₁, ha₂, hadj⟩ | ⟨_, _, hb₁, hb₂, _⟩) |
          (⟨a₁, a₂, ha₁, ha₂, hadj⟩ | ⟨_, _, hb₁, hb₂, _⟩)
      · exact hsub ha₁ ha₂ (Or.inl hadj)
      · subst hb₁ hb₂; simpa using ih
      · exact hsub ha₁ ha₂ (Or.inr hadj)
      · subst hb₁ hb₂; simpa using ih
  have hbr := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp h₁ hx
  rw [SimpleGraph.isBridge_iff] at hbr
  exact hbr (by simpa using hreach p)

private lemma coalesce_isBridge_inr {Γ₁ : SignedSimpleGraph V₁} {Γ₂ : SignedSimpleGraph V₂}
    {u : V₁} {v : V₂} (h₂ : Γ₂.toSimpleGraph.IsAcyclic) {y₁ y₂ : V₂}
    (hy : Γ₂.toSimpleGraph.Adj y₁ y₂) :
    (Γ₁.coalesce Γ₂ u v).toSimpleGraph.IsBridge s(coalesceInr u v y₁, coalesceInr u v y₂) := by
  let e : (Γ₁.coalesce Γ₂ u v).toSimpleGraph ≃g (Γ₂.coalesce Γ₁ v u).toSimpleGraph :=
    (coalesceSymm Γ₁ Γ₂ u v).toSimpleGraphIso
  have heInr : ∀ y : V₂, e (coalesceInr u v y) = coalesceInl v u y := fun y ↦
    optionCongr_sumComm_inr u v y
  let f : (Γ₁.coalesce Γ₂ u v).toSimpleGraph.deleteEdges
        {s(coalesceInr u v y₁, coalesceInr u v y₂)} →g
      (Γ₂.coalesce Γ₁ v u).toSimpleGraph.deleteEdges
        {s(coalesceInl v u y₁, coalesceInl v u y₂)} :=
    { toFun := e
      map_rel' {c d} hcd := by
        rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at hcd ⊢
        refine ⟨e.map_rel_iff.mpr hcd.1, fun heq ↦ hcd.2 ?_⟩
        apply_fun Sym2.map e.symm at heq
        simpa [Sym2.map_map, ← heInr] using heq }
  have hbr := coalesce_isBridge_inl (Γ₁ := Γ₂) (Γ₂ := Γ₁) (u := v) (v := u) h₂ hy
  rw [SimpleGraph.isBridge_iff] at hbr ⊢
  rintro ⟨p⟩
  exact hbr ⟨(p.map f).copy (heInr y₁) (heInr y₂)⟩

/-- Coalescence preserves acyclicity of the underlying simple graphs. -/
theorem toSimpleGraph_coalesce_isAcyclic {Γ₁ : SignedSimpleGraph V₁} {Γ₂ : SignedSimpleGraph V₂}
    {u : V₁} {v : V₂} (h₁ : Γ₁.toSimpleGraph.IsAcyclic) (h₂ : Γ₂.toSimpleGraph.IsAcyclic) :
    (Γ₁.coalesce Γ₂ u v).toSimpleGraph.IsAcyclic := by
  rw [SimpleGraph.isAcyclic_iff_forall_adj_isBridge]
  intro a b hab
  rcases hab with (⟨x₁, x₂, rfl, rfl, hp⟩ | ⟨y₁, y₂, rfl, rfl, hp⟩) |
      (⟨x₁, x₂, rfl, rfl, hn⟩ | ⟨y₁, y₂, rfl, rfl, hn⟩)
  · exact coalesce_isBridge_inl h₁ (Or.inl hp)
  · exact coalesce_isBridge_inr h₂ (Or.inl hp)
  · exact coalesce_isBridge_inl h₁ (Or.inr hn)
  · exact coalesce_isBridge_inr h₂ (Or.inr hn)

/-- Coalescence of two signed graphs whose underlying graphs are trees has a tree as its
underlying simple graph. -/
theorem toSimpleGraph_coalesce_isTree {Γ₁ : SignedSimpleGraph V₁} {Γ₂ : SignedSimpleGraph V₂}
    {u : V₁} {v : V₂} (h₁ : Γ₁.toSimpleGraph.IsTree) (h₂ : Γ₂.toSimpleGraph.IsTree) :
    (Γ₁.coalesce Γ₂ u v).toSimpleGraph.IsTree :=
  ⟨toSimpleGraph_coalesce_connected h₁.connected h₂.connected,
    toSimpleGraph_coalesce_isAcyclic h₁.isAcyclic h₂.isAcyclic⟩

private lemma adjSign_eq_of_iff {α β : Type*} {Γ : SignedSimpleGraph α} {Γ' : SignedSimpleGraph β}
    {a₁ a₂ : α} {b₁ b₂ : β} (hp : Γ'.pos.Adj b₁ b₂ ↔ Γ.pos.Adj a₁ a₂)
    (hn : Γ'.neg.Adj b₁ b₂ ↔ Γ.neg.Adj a₁ a₂) : Γ'.adjSign b₁ b₂ = Γ.adjSign a₁ a₂ := by
  by_cases hpos : Γ.pos.Adj a₁ a₂
  · rw [adjSign_eq_one_iff.mpr (hp.mpr hpos), adjSign_eq_one_iff.mpr hpos]
  · by_cases hneg : Γ.neg.Adj a₁ a₂
    · rw [adjSign_eq_neg_one_iff.mpr (hn.mpr hneg), adjSign_eq_neg_one_iff.mpr hneg]
    · have h0 : ¬Γ.toSimpleGraph.Adj a₁ a₂ := by simp [toSimpleGraph_adj, hpos, hneg]
      have h0' : ¬Γ'.toSimpleGraph.Adj b₁ b₂ := by simp [toSimpleGraph_adj, hp, hn, hpos, hneg]
      rw [adjSign_eq_zero_iff.mpr h0', adjSign_eq_zero_iff.mpr h0]

@[simp] theorem coalesce_adjSign_inl (Γ₁ : SignedSimpleGraph V₁) (Γ₂ : SignedSimpleGraph V₂)
    (u : V₁) (v : V₂) (x₁ x₂ : V₁) :
    (Γ₁.coalesce Γ₂ u v).adjSign (coalesceInl u v x₁) (coalesceInl u v x₂) = Γ₁.adjSign x₁ x₂ :=
  adjSign_eq_of_iff (coalesce_pos_adj_inl Γ₁ Γ₂ u v x₁ x₂) (coalesce_neg_adj_inl Γ₁ Γ₂ u v x₁ x₂)

@[simp] theorem coalesce_adjSign_inr (Γ₁ : SignedSimpleGraph V₁) (Γ₂ : SignedSimpleGraph V₂)
    (u : V₁) (v : V₂) (y₁ y₂ : V₂) :
    (Γ₁.coalesce Γ₂ u v).adjSign (coalesceInr u v y₁) (coalesceInr u v y₂) = Γ₂.adjSign y₁ y₂ :=
  adjSign_eq_of_iff (coalesce_pos_adj_inr Γ₁ Γ₂ u v y₁ y₂) (coalesce_neg_adj_inr Γ₁ Γ₂ u v y₁ y₂)

/-- Adjacency sign between non-glued vertices of `Γ₁` and `Γ₂` is `0`. -/
theorem coalesce_adjSign_inl_inr (Γ₁ : SignedSimpleGraph V₁) (Γ₂ : SignedSimpleGraph V₂)
    {u : V₁} {v : V₂} {x : V₁} {y : V₂} (hx : x ≠ u) (hy : y ≠ v) :
    (Γ₁.coalesce Γ₂ u v).adjSign (coalesceInl u v x) (coalesceInr u v y) = 0 :=
  adjSign_eq_zero_iff.mpr (not_coalesce_toSimpleGraph_adj_inl_inr Γ₁ Γ₂ hx hy)

private lemma sum_option_subtype {α : Type*} [Fintype α] (w : α) (f : α → ℤ)
    [Fintype {a : α // a ≠ w}] :
    f w + ∑ a : {a : α // a ≠ w}, f a.val = ∑ a : α, f a := by
  rw [← Fintype.sum_equiv (optionSubtypeEquiv w) (fun o ↦ f (optionSubtypeEquiv w o)) f
    fun _ ↦ rfl, Fintype.sum_option]
  rfl

private lemma sum_coalesceVertex {u : V₁} {v : V₂} [inst : Fintype (CoalesceVertex u v)]
    [Fintype {x : V₁ // x ≠ u}] [Fintype {y : V₂ // y ≠ v}] (f : CoalesceVertex u v → ℤ) :
    ∑ a : CoalesceVertex u v, f a =
      f none + (∑ x : {x : V₁ // x ≠ u}, f (some (.inl x))) +
        (∑ y : {y : V₂ // y ≠ v}, f (some (.inr y))) := by
  have huniv : @Finset.univ (CoalesceVertex u v) inst =
      Finset.insertNone (@Finset.univ ({x : V₁ // x ≠ u} ⊕ {y : V₂ // y ≠ v}) inferInstance) :=
    Finset.ext fun x ↦ by rcases x with _ | a <;> simp
  rw [huniv, Finset.sum_insertNone, Fintype.sum_sum_type, add_assoc]

/-- Net degree of a non-glued vertex from `Γ₁` in `Γ₁.coalesce Γ₂ u v` equals its net degree in
`Γ₁`. -/
theorem coalesce_netDegree_some_inl (Γ₁ : SignedSimpleGraph V₁) (Γ₂ : SignedSimpleGraph V₂)
    (u : V₁) (v : V₂) [Fintype V₁] [Fintype (CoalesceVertex u v)] (x : {x : V₁ // x ≠ u}) :
    (Γ₁.coalesce Γ₂ u v).netDegree (some (.inl x)) = Γ₁.netDegree x.val := by
  classical
  have _ : Finite (CoalesceVertex u v) := inferInstance
  have _ : Finite {y : V₂ // y ≠ v} := Finite.of_injective
    (fun y : {y : V₂ // y ≠ v} ↦ (some (Sum.inr y) : CoalesceVertex u v))
    (fun _ _ h ↦ Sum.inr.inj (Option.some.inj h))
  let _ := Fintype.ofFinite {x' : V₁ // x' ≠ u}; let _ := Fintype.ofFinite {y : V₂ // y ≠ v}
  rw [netDegree_eq_sum_adjSign, sum_coalesceVertex]
  have hnone : (Γ₁.coalesce Γ₂ u v).adjSign none (some (.inl x)) = Γ₁.adjSign u x.val := by
    simpa [coalesceInl_of_ne v x.property] using coalesce_adjSign_inl Γ₁ Γ₂ u v u x.val
  have hinl : ∑ x' : {x' : V₁ // x' ≠ u},
      (Γ₁.coalesce Γ₂ u v).adjSign (some (.inl x')) (some (.inl x)) =
      ∑ x' : {x' : V₁ // x' ≠ u}, Γ₁.adjSign x'.val x.val := Finset.sum_congr rfl fun x' _ ↦ by
    simpa [coalesceInl_of_ne v x'.property, coalesceInl_of_ne v x.property] using
      coalesce_adjSign_inl Γ₁ Γ₂ u v x'.val x.val
  have hinr : ∑ y : {y : V₂ // y ≠ v},
      (Γ₁.coalesce Γ₂ u v).adjSign (some (.inr y)) (some (.inl x)) = 0 :=
    Finset.sum_eq_zero fun y _ ↦ by
      rw [adjSign_symm]
      simpa [coalesceInl_of_ne v x.property, coalesceInr_of_ne u y.property] using
        coalesce_adjSign_inl_inr Γ₁ Γ₂ x.property y.property
  rw [hnone, hinl, hinr, add_zero, sum_option_subtype u (fun x' ↦ Γ₁.adjSign x' x.val),
    ← netDegree_eq_sum_adjSign]

/-- Net degree of a non-glued vertex from `Γ₂` in `Γ₁.coalesce Γ₂ u v` equals its net degree in
`Γ₂`. -/
theorem coalesce_netDegree_some_inr (Γ₁ : SignedSimpleGraph V₁) (Γ₂ : SignedSimpleGraph V₂)
    (u : V₁) (v : V₂) [Fintype V₂] [Fintype (CoalesceVertex u v)] (y : {y : V₂ // y ≠ v}) :
    (Γ₁.coalesce Γ₂ u v).netDegree (some (.inr y)) = Γ₂.netDegree y.val := by
  classical
  have _ : Finite (CoalesceVertex v u) :=
    Finite.of_equiv (CoalesceVertex u v) (coalesceSymm Γ₁ Γ₂ u v).toEquiv
  let _ := Fintype.ofFinite (CoalesceVertex v u)
  rw [← (coalesceSymm Γ₁ Γ₂ u v).netDegree_map (some (.inr y))]
  exact coalesce_netDegree_some_inl Γ₂ Γ₁ v u y

/-- Net degree at the identified vertex `none` equals `Γ₁.netDegree u + Γ₂.netDegree v`. -/
theorem coalesce_netDegree_none (Γ₁ : SignedSimpleGraph V₁) (Γ₂ : SignedSimpleGraph V₂)
    (u : V₁) (v : V₂) [Fintype V₁] [Fintype V₂] [Fintype (CoalesceVertex u v)] :
    (Γ₁.coalesce Γ₂ u v).netDegree none = Γ₁.netDegree u + Γ₂.netDegree v := by
  classical
  let _ := Fintype.ofFinite {x : V₁ // x ≠ u}; let _ := Fintype.ofFinite {y : V₂ // y ≠ v}
  rw [netDegree_eq_sum_adjSign, sum_coalesceVertex, adjSign_self, zero_add]
  have hinl : ∑ x : {x : V₁ // x ≠ u},
      (Γ₁.coalesce Γ₂ u v).adjSign (some (.inl x)) none =
      ∑ x : {x : V₁ // x ≠ u}, Γ₁.adjSign x.val u := Finset.sum_congr rfl fun x _ ↦ by
    simpa [coalesceInl_of_ne v x.property] using coalesce_adjSign_inl Γ₁ Γ₂ u v x.val u
  have hinr : ∑ y : {y : V₂ // y ≠ v},
      (Γ₁.coalesce Γ₂ u v).adjSign (some (.inr y)) none =
      ∑ y : {y : V₂ // y ≠ v}, Γ₂.adjSign y.val v := Finset.sum_congr rfl fun y _ ↦ by
    simpa [coalesceInr_of_ne u y.property] using coalesce_adjSign_inr Γ₁ Γ₂ u v y.val v
  have hs₁ : ∑ x : {x : V₁ // x ≠ u}, Γ₁.adjSign x.val u = Γ₁.netDegree u := by
    have h := sum_option_subtype u (fun x ↦ Γ₁.adjSign x u)
    rwa [adjSign_self, zero_add, ← netDegree_eq_sum_adjSign] at h
  have hs₂ : ∑ y : {y : V₂ // y ≠ v}, Γ₂.adjSign y.val v = Γ₂.netDegree v := by
    have h := sum_option_subtype v (fun y ↦ Γ₂.adjSign y v)
    rwa [adjSign_self, zero_add, ← netDegree_eq_sum_adjSign] at h
  rw [hinl, hinr, hs₁, hs₂]

end Coalesce

section CoalesceDecomp

variable {V : Type*}

/-- Decomposition of `Γ` as a vertex coalescence across `w` along vertex subsets `V₁` and `V₂`:
`V₁ ∪ V₂ = Set.univ`, `V₁ ∩ V₂ = {w}`, and no edge joins `V₁ \ {w}` to `V₂ \ {w}`. -/
def IsCoalescenceDecomp (Γ : SignedSimpleGraph V) (w : V) (V₁ V₂ : Set V) : Prop :=
  V₁ ∪ V₂ = Set.univ ∧ V₁ ∩ V₂ = {w} ∧
    ∀ x ∈ V₁, ∀ y ∈ V₂, x ≠ w → y ≠ w → ¬Γ.toSimpleGraph.Adj x y

theorem isCoalescenceDecomp_def (Γ : SignedSimpleGraph V) (w : V) (V₁ V₂ : Set V) :
    Γ.IsCoalescenceDecomp w V₁ V₂ = (V₁ ∪ V₂ = Set.univ ∧ V₁ ∩ V₂ = {w} ∧
      ∀ x ∈ V₁, ∀ y ∈ V₂, x ≠ w → y ≠ w → ¬Γ.toSimpleGraph.Adj x y) := rfl

@[simp, grind =] theorem isCoalescenceDecomp_iff {Γ : SignedSimpleGraph V} {w : V} {V₁ V₂ : Set V} :
    Γ.IsCoalescenceDecomp w V₁ V₂ ↔ V₁ ∪ V₂ = Set.univ ∧ V₁ ∩ V₂ = {w} ∧
      ∀ x ∈ V₁, ∀ y ∈ V₂, x ≠ w → y ≠ w → ¬Γ.toSimpleGraph.Adj x y := Iff.rfl

theorem IsCoalescenceDecomp.mem_left {Γ : SignedSimpleGraph V} {w : V} {V₁ V₂ : Set V}
    (h : Γ.IsCoalescenceDecomp w V₁ V₂) : w ∈ V₁ := (h.2.1.symm ▸ Set.mem_singleton w).1

theorem IsCoalescenceDecomp.mem_right {Γ : SignedSimpleGraph V} {w : V} {V₁ V₂ : Set V}
    (h : Γ.IsCoalescenceDecomp w V₁ V₂) : w ∈ V₂ := (h.2.1.symm ▸ Set.mem_singleton w).2

private lemma decomp_val_inl {w : V} {V₁ V₂ : Set V} (hw₁ : w ∈ V₁) (hw₂ : w ∈ V₂)
    (x : V₁) :
    Option.elim (coalesceInl (⟨w, hw₁⟩ : V₁) (⟨w, hw₂⟩ : V₂) x) w
      (Sum.elim (fun z ↦ z.val.val) (fun z ↦ z.val.val)) = x.val := by
  classical by_cases hx : x = ⟨w, hw₁⟩
  · subst hx; simp
  · simp [coalesceInl_of_ne _ hx]

private lemma decomp_val_inr {w : V} {V₁ V₂ : Set V} (hw₁ : w ∈ V₁) (hw₂ : w ∈ V₂)
    (y : V₂) :
    Option.elim (coalesceInr (⟨w, hw₁⟩ : V₁) (⟨w, hw₂⟩ : V₂) y) w
      (Sum.elim (fun z ↦ z.val.val) (fun z ↦ z.val.val)) = y.val := by
  classical by_cases hy : y = ⟨w, hw₂⟩
  · subst hy; simp
  · simp [coalesceInr_of_ne _ hy]

private lemma decomp_adj_iff {Γ : SignedSimpleGraph V} {w : V} {V₁ V₂ : Set V}
    (h : Γ.IsCoalescenceDecomp w V₁ V₂) (G : SimpleGraph V) (hG : G ≤ Γ.toSimpleGraph)
    (a b : CoalesceVertex (⟨w, h.mem_left⟩ : V₁) (⟨w, h.mem_right⟩ : V₂)) :
    ((∃ (x₁ x₂ : V₁), coalesceInl (⟨w, h.mem_left⟩ : V₁) (⟨w, h.mem_right⟩ : V₂) x₁ = a ∧
          coalesceInl (⟨w, h.mem_left⟩ : V₁) (⟨w, h.mem_right⟩ : V₂) x₂ = b ∧ G.Adj x₁.val x₂.val) ∨
        (∃ (y₁ y₂ : V₂), coalesceInr (⟨w, h.mem_left⟩ : V₁) (⟨w, h.mem_right⟩ : V₂) y₁ = a ∧
          coalesceInr (⟨w, h.mem_left⟩ : V₁) (⟨w, h.mem_right⟩ : V₂) y₂ = b ∧
              G.Adj y₁.val y₂.val)) ↔
      G.Adj
        (Option.elim a w (Sum.elim (fun x ↦ x.val.val) (fun y ↦ y.val.val)))
        (Option.elim b w (Sum.elim (fun x ↦ x.val.val) (fun y ↦ y.val.val))) := by
  classical
  let u : V₁ := ⟨w, h.mem_left⟩; let v : V₂ := ⟨w, h.mem_right⟩
  constructor
  · rintro (⟨x₁, x₂, rfl, rfl, hadj⟩ | ⟨y₁, y₂, rfl, rfl, hadj⟩)
    · rw [decomp_val_inl, decomp_val_inl]; exact hadj
    · rw [decomp_val_inr, decomp_val_inr]; exact hadj
  · intro hadj
    rcases a with _ | (x | y) <;> rcases b with _ | (x' | y')
    · exact False.elim (G.irrefl hadj)
    · exact Or.inl ⟨u, x'.val, coalesceInl_self u v, coalesceInl_of_ne v x'.property, hadj⟩
    · exact Or.inr ⟨v, y'.val, coalesceInr_self u v, coalesceInr_of_ne u y'.property, hadj⟩
    · exact Or.inl ⟨x.val, u, coalesceInl_of_ne v x.property, coalesceInl_self u v, hadj⟩
    · exact Or.inl ⟨x.val, x'.val, coalesceInl_of_ne v x.property, coalesceInl_of_ne v
        x'.property, hadj⟩
    · exact False.elim (h.2.2 x.val.val x.val.property y'.val.val y'.val.property
        (fun heq ↦ x.property (Subtype.ext heq)) (fun heq ↦ y'.property (Subtype.ext heq))
            (hG hadj))
    · exact Or.inr ⟨y.val, v, coalesceInr_of_ne u y.property, coalesceInr_self u v, hadj⟩
    · exact False.elim (h.2.2 x'.val.val x'.val.property y.val.val y.val.property
        (fun heq ↦ x'.property (Subtype.ext heq)) (fun heq ↦ y.property (Subtype.ext heq))
            (hG hadj.symm))
    · exact Or.inr ⟨y.val, y'.val, coalesceInr_of_ne u y.property, coalesceInr_of_ne u
        y'.property, hadj⟩

private lemma decomp_match_eq {V : Type*} {w : V} {V₁ V₂ : Set V}
    (h1 : V₁ ∪ V₂ = Set.univ) (hw₁ : w ∈ V₁) (hw₂ : w ∈ V₂) (z : V) :
    Option.elim (by
      classical
      exact (if hz : z = w then none
        else if hz₁ : z ∈ V₁ then
          some (.inl ⟨⟨z, hz₁⟩, fun heq ↦ hz (congrArg Subtype.val heq)⟩)
        else
          some (.inr ⟨⟨z, ((Set.mem_union z V₁ V₂).mp (h1 ▸ Set.mem_univ z)).resolve_left hz₁⟩,
            fun heq ↦ hz (congrArg Subtype.val heq)⟩) :
          CoalesceVertex (⟨w, hw₁⟩ : V₁) (⟨w, hw₂⟩ : V₂)))
      w (Sum.elim (fun x : {x : V₁ // x ≠ ⟨w, hw₁⟩} ↦ x.val.val)
        (fun y : {y : V₂ // y ≠ ⟨w, hw₂⟩} ↦ y.val.val)) = z := by
  classical
  by_cases hz : z = w
  · simp [hz]
  · by_cases hz₁ : z ∈ V₁ <;> simp [hz, hz₁]

/-- Explicit signed graph isomorphism between `Γ` and the coalescence of `Γ.induce V₁` and
`Γ.induce V₂` along `w`, given `Γ.IsCoalescenceDecomp w V₁ V₂`. -/
noncomputable def isoCoalesceOfDecomp {Γ : SignedSimpleGraph V} {w : V} {V₁ V₂ : Set V}
    (h : Γ.IsCoalescenceDecomp w V₁ V₂) :
    Γ ≃ₛ (Γ.induce V₁).coalesce (Γ.induce V₂) ⟨w, h.mem_left⟩ ⟨w, h.mem_right⟩ where
  toFun z := by
    classical
    exact if hz : z = w then none
      else if hz₁ : z ∈ V₁ then some (.inl ⟨⟨z, hz₁⟩, fun heq ↦ hz (congrArg Subtype.val heq)⟩)
      else
        some (.inr ⟨⟨z, ((Set.mem_union z V₁ V₂).mp (h.1 ▸ Set.mem_univ z)).resolve_left hz₁⟩,
          fun heq ↦ hz (congrArg Subtype.val heq)⟩)
  invFun a := Option.elim a w (Sum.elim (fun x ↦ x.val.val) (fun y ↦ y.val.val))
  left_inv z := by exact decomp_match_eq h.1 h.mem_left h.mem_right z
  right_inv a := by
    classical
    rcases a with _ | (⟨⟨z, hz₁⟩, hne⟩ | ⟨⟨z, hz₂⟩, hne⟩)
    · simp
    · simp [show z ≠ w from fun heq ↦ hne (Subtype.ext heq), hz₁]
    · have hzw : z ≠ w := fun heq ↦ hne (Subtype.ext heq)
      have hz₁ : z ∉ V₁ := fun hm ↦ hzw (by
        have hi : z ∈ V₁ ∩ V₂ := ⟨hm, hz₂⟩
        rwa [h.2.1, Set.mem_singleton_iff] at hi)
      simp [hzw, hz₁]
  map_pos_iff' {z₁ z₂} := by
    refine (decomp_adj_iff h Γ.pos Γ.pos_le_toSimpleGraph _ _).trans ?_
    rw [decomp_match_eq h.1 h.mem_left h.mem_right z₁,
      decomp_match_eq h.1 h.mem_left h.mem_right z₂]
  map_neg_iff' {z₁ z₂} := by
    refine (decomp_adj_iff h Γ.neg Γ.neg_le_toSimpleGraph _ _).trans ?_
    rw [decomp_match_eq h.1 h.mem_left h.mem_right z₁,
      decomp_match_eq h.1 h.mem_left h.mem_right z₂]

@[simp] theorem isoCoalesceOfDecomp_symm_none {Γ : SignedSimpleGraph V} {w : V} {V₁ V₂ : Set V}
    (h : Γ.IsCoalescenceDecomp w V₁ V₂) : (isoCoalesceOfDecomp h).symm none = w := rfl

@[simp] theorem isoCoalesceOfDecomp_apply_w {Γ : SignedSimpleGraph V} {w : V} {V₁ V₂ : Set V}
    (h : Γ.IsCoalescenceDecomp w V₁ V₂) : isoCoalesceOfDecomp h w = none :=
  (congrArg (isoCoalesceOfDecomp h) (isoCoalesceOfDecomp_symm_none h).symm).trans
    ((isoCoalesceOfDecomp h).apply_symm_apply none)

end CoalesceDecomp

section HalfNegJoin

/-- The complete half-negative join `K_m ▽⁻ K_m` on `Fin m ⊕ Fin m`: positive edges join
distinct vertices within the same `Sum` summand, and negative edges join every `Sum.inl i` with
every `Sum.inr j`. -/
def completeHalfNegJoin (m : ℕ) : SignedSimpleGraph (Fin m ⊕ Fin m) where
  pos :=
    { Adj
        | .inl i, .inl j => i ≠ j
        | .inr i, .inr j => i ≠ j
        | _, _ => False
      symm.symm
        | .inl _, .inl _, h => h.symm | .inr _, .inr _, h => h.symm
        | .inl _, .inr _, h => h.elim | .inr _, .inl _, h => h.elim
      loopless.irrefl | .inl _ => not_not.mpr rfl | .inr _ => not_not.mpr rfl }
  neg := completeBipartiteGraph (Fin m) (Fin m)
  disjoint := SimpleGraph.disjoint_left.mpr fun a b hp hn ↦ by
    cases a <;> cases b <;> simp_all [completeBipartiteGraph]

@[simp, grind =] theorem completeHalfNegJoin_pos_adj (m : ℕ) (a b : Fin m ⊕ Fin m) :
    (completeHalfNegJoin m).pos.Adj a b ↔
      (∃ i j, a = .inl i ∧ b = .inl j ∧ i ≠ j) ∨
      (∃ i j, a = .inr i ∧ b = .inr j ∧ i ≠ j) := by
  rcases a with i | i <;> rcases b with j | j <;> simp [completeHalfNegJoin]

@[simp, grind =] theorem completeHalfNegJoin_neg_adj (m : ℕ) (a b : Fin m ⊕ Fin m) :
    (completeHalfNegJoin m).neg.Adj a b ↔ (a.isLeft ∧ b.isRight) ∨ (a.isRight ∧ b.isLeft) :=
  Iff.rfl

@[simp] theorem toSimpleGraph_completeHalfNegJoin (m : ℕ) :
    (completeHalfNegJoin m).toSimpleGraph = ⊤ := by
  ext a b; rcases a with i | i <;> rcases b with j | j <;> simp [toSimpleGraph_adj]

private lemma sum_fin_ite_ne (m : ℕ) (i : Fin m) :
    ∑ j : Fin m, (if j = i then (0 : ℤ) else 1) = (m : ℤ) - 1 := by
  have h : ∑ j : Fin m, (if j = i then (0 : ℤ) else 1) =
      ∑ j ∈ Finset.univ.erase i, (1 : ℤ) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [↓reduceIte, zero_add]
    exact Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]
  rw [h, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hm : 1 ≤ m := i.pos
  omega

/-- Every left vertex of `completeHalfNegJoin m` has net degree `(m : ℤ) - 1 - m = -1`. -/
theorem netDegree_completeHalfNegJoin_inl (m : ℕ) (i : Fin m) :
    (completeHalfNegJoin m).netDegree (.inl i) = -1 := by
  rw [netDegree_eq_sum_adjSign, Fintype.sum_sum_type]
  have hinl : ∑ j : Fin m, (completeHalfNegJoin m).adjSign (.inl j) (.inl i) = (m : ℤ) - 1 := by
    have h : ∀ j : Fin m, (completeHalfNegJoin m).adjSign (.inl j) (.inl i) =
        if j = i then 0 else 1 := fun j ↦ by
      by_cases hj : j = i
      · subst hj; simp
      · simp only [hj, ↓reduceIte]
        exact adjSign_eq_one_iff.mpr (by simpa [completeHalfNegJoin] using hj)
    simp_rw [h]; exact sum_fin_ite_ne m i
  have hinr : ∑ j : Fin m, (completeHalfNegJoin m).adjSign (.inr j) (.inl i) = -(m : ℤ) := by
    have h : ∀ j : Fin m, (completeHalfNegJoin m).adjSign (.inr j) (.inl i) = -1 := fun j ↦
      adjSign_eq_neg_one_iff.mpr (by simp)
    simp_rw [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_neg_one]
  rw [hinl, hinr]; omega

private def completeHalfNegJoinSwap (m : ℕ) :
    completeHalfNegJoin m ≃ₛ completeHalfNegJoin m where
  toEquiv := Equiv.sumComm (Fin m) (Fin m)
  map_pos_iff' {a b} := by rcases a with i | i <;> rcases b with j | j <;> simp
  map_neg_iff' {a b} := by rcases a with i | i <;> rcases b with j | j <;> simp

/-- Every right vertex of `completeHalfNegJoin m` has net degree `-1`. -/
theorem netDegree_completeHalfNegJoin_inr (m : ℕ) (j : Fin m) :
    (completeHalfNegJoin m).netDegree (.inr j) = -1 := by
  rw [← (completeHalfNegJoinSwap m).netDegree_map (.inr j)]
  exact netDegree_completeHalfNegJoin_inl m j

end HalfNegJoin

/-! ### 5. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- On `Fin 2`, `allPos ⊤` and `allNeg ⊤` are distinct signed graphs with the same underlying
complete graph `K₂`. -/
theorem allPos_top_fin_two_ne_allNeg_top :
    allPos (⊤ : SimpleGraph (Fin 2)) ≠ allNeg (⊤ : SimpleGraph (Fin 2)) := by
  intro h; have hadj : (allPos (⊤ : SimpleGraph (Fin 2))).pos.Adj 0 1 := by simp
  rw [h] at hadj; simp at hadj

/-- On `Fin 2`, every vertex of `allPos ⊤` has net degree `1`. -/
theorem netDegree_allPos_top_fin_two (v : Fin 2) :
    (allPos (⊤ : SimpleGraph (Fin 2))).netDegree v = 1 := by
  rw [netDegree_eq_sum_adjSign, Fin.sum_univ_two]
  fin_cases v <;> dsimp
  · rw [adjSign_self, adjSign_eq_one_iff.mpr (by decide : (⊤ : SimpleGraph (Fin 2)).Adj 1 0)]; rfl
  · rw [adjSign_self, adjSign_eq_one_iff.mpr (by decide : (⊤ : SimpleGraph (Fin 2)).Adj 0 1)]; rfl

/-- On `Fin 2`, every vertex of `allNeg ⊤` has net degree `-1`. -/
theorem netDegree_allNeg_top_fin_two (v : Fin 2) :
    (allNeg (⊤ : SimpleGraph (Fin 2))).netDegree v = -1 := by
  rw [← neg_allPos, netDegree_neg, netDegree_allPos_top_fin_two]

/-- `completeHalfNegJoin 1` on two vertices is isomorphic to `allNeg (⊤ : SimpleGraph (Fin 2))`. -/
def completeHalfNegJoinOneIso :
    completeHalfNegJoin 1 ≃ₛ allNeg (⊤ : SimpleGraph (Fin 2)) where
  toEquiv :=
    { toFun | .inl _ => 0 | .inr _ => 1
      invFun | 0 => .inl 0 | 1 => .inr 0
      left_inv a := by rcases a with i | i <;> fin_cases i <;> rfl
      right_inv x := by fin_cases x <;> rfl }
  map_pos_iff' {a b} := by
    rcases a with i | i <;> rcases b with j | j <;> fin_cases i <;> fin_cases j <;> simp
  map_neg_iff' {a b} := by
    rcases a with i | i <;> rcases b with j | j <;> fin_cases i <;> fin_cases j <;> simp

/-- Every vertex of `completeHalfNegJoin 1` (on `2` vertices) has net degree `-1`. -/
theorem netDegree_completeHalfNegJoin_one (v : Fin 1 ⊕ Fin 1) :
    (completeHalfNegJoin 1).netDegree v = -1 := by
  rcases v with i | j
  · exact netDegree_completeHalfNegJoin_inl 1 i
  · exact netDegree_completeHalfNegJoin_inr 1 j

/-- Every vertex of `completeHalfNegJoin 2` (on `4` vertices) has net degree `-1`. -/
theorem netDegree_completeHalfNegJoin_two_eq_neg_one (v : Fin 2 ⊕ Fin 2) :
    (completeHalfNegJoin 2).netDegree v = -1 := by
  rcases v with i | j
  · exact netDegree_completeHalfNegJoin_inl 2 i
  · exact netDegree_completeHalfNegJoin_inr 2 j

/-- Every vertex of `-completeHalfNegJoin 2` (on `4` vertices) has net degree `1`. -/
theorem netDegree_neg_completeHalfNegJoin_two_eq_one (v : Fin 2 ⊕ Fin 2) :
    (-completeHalfNegJoin 2).netDegree v = 1 := by
  rw [netDegree_neg, netDegree_completeHalfNegJoin_two_eq_neg_one, Int.neg_neg]

/-- `completeHalfNegJoin 2` is distinct from its sign reversal `-completeHalfNegJoin 2`. -/
theorem completeHalfNegJoin_two_ne_neg : completeHalfNegJoin 2 ≠ -completeHalfNegJoin 2 := by
  intro h; have hdeg := congrArg (fun Γ ↦ Γ.netDegree (.inl 0)) h
  rw [netDegree_completeHalfNegJoin_two_eq_neg_one,
    netDegree_neg_completeHalfNegJoin_two_eq_one] at hdeg
  omega

/-- Coalescing two copies of `allPos (⊤ : SimpleGraph (Fin 2))` yields a signed graph whose
underlying simple graph is a tree. -/
theorem coalesce_allPos_top_fin_two_isTree :
    ((allPos (⊤ : SimpleGraph (Fin 2))).coalesce
      (allPos (⊤ : SimpleGraph (Fin 2))) 0 0).toSimpleGraph.IsTree := by
  apply toSimpleGraph_coalesce_isTree <;>
    simp [← SimpleGraph.pathGraph_two_eq_top, SimpleGraph.isTree_pathGraph_add_one 1]

private lemma coalesce_fin_two_cases (a : CoalesceVertex (0 : Fin 2) (0 : Fin 2)) :
    a = none ∨ a = coalesceInl 0 0 1 ∨ a = coalesceInr 0 0 1 := by
  rcases a with _ | (⟨x, hx⟩ | ⟨y, hy⟩)
  · exact Or.inl rfl
  · fin_cases x <;> [exact False.elim (hx rfl); exact Or.inr (Or.inl (coalesceInl_of_ne 0 hx).symm)]
  · fin_cases y <;> [exact False.elim (hy rfl); exact Or.inr (Or.inr (coalesceInr_of_ne 0 hy).symm)]

/-- The underlying simple graph of coalescing two copies of `allPos (⊤ : SimpleGraph (Fin 2))` is
isomorphic to `SimpleGraph.pathGraph 3`. -/
noncomputable def coalesceAllPosTopFinTwoIsoPathThree :
    ((allPos (⊤ : SimpleGraph (Fin 2))).coalesce
      (allPos (⊤ : SimpleGraph (Fin 2))) 0 0).toSimpleGraph ≃g SimpleGraph.pathGraph 3 where
  toFun | none => 1 | some (.inl _) => 0 | some (.inr _) => 2
  invFun | 0 => some (.inl ⟨1, by decide⟩) | 1 => none | 2 => some (.inr ⟨1, by decide⟩)
  left_inv a := by
    rcases a with _ | (⟨x, hx⟩ | ⟨y, hy⟩)
    · rfl
    · fin_cases x <;> [exact False.elim (hx rfl); rfl]
    · fin_cases y <;> [exact False.elim (hy rfl); rfl]
  right_inv k := by fin_cases k <;> rfl
  map_rel_iff' {a b} := by
    dsimp
    have h1 : coalesceInl (0 : Fin 2) (0 : Fin 2) 1 = some (.inl ⟨1, by decide⟩) :=
      coalesceInl_of_ne 0 (by decide)
    have h2 : coalesceInr (0 : Fin 2) (0 : Fin 2) 1 = some (.inr ⟨1, by decide⟩) :=
      coalesceInr_of_ne 0 (by decide)
    have c0l : (none : CoalesceVertex (0 : Fin 2) (0 : Fin 2)) = coalesceInl 0 0 0 :=
      (coalesceInl_self 0 0).symm
    have c0r : (none : CoalesceVertex (0 : Fin 2) (0 : Fin 2)) = coalesceInr 0 0 0 :=
      (coalesceInr_self 0 0).symm
    have hnot : ¬((allPos (⊤ : SimpleGraph (Fin 2))).coalesce
        (allPos (⊤ : SimpleGraph (Fin 2))) 0 0).toSimpleGraph.Adj
        (coalesceInl 0 0 1) (coalesceInr 0 0 1) :=
      not_coalesce_toSimpleGraph_adj_inl_inr (allPos (⊤ : SimpleGraph (Fin 2)))
        (allPos (⊤ : SimpleGraph (Fin 2))) (by decide) (by decide)
    rcases coalesce_fin_two_cases a with rfl | rfl | rfl <;>
      rcases coalesce_fin_two_cases b with rfl | rfl | rfl
    · simp
    · rw [c0l, coalesce_toSimpleGraph_adj_inl, h1]; simp [SimpleGraph.pathGraph_adj]
    · rw [c0r, coalesce_toSimpleGraph_adj_inr, h2]; simp [SimpleGraph.pathGraph_adj]
    · rw [c0l, coalesce_toSimpleGraph_adj_inl, h1]; simp [SimpleGraph.pathGraph_adj]
    · simp [h1]
    · exact iff_of_false (by rw [h1, h2]; decide) hnot
    · rw [c0r, coalesce_toSimpleGraph_adj_inr, h2]; simp [SimpleGraph.pathGraph_adj]
    · exact iff_of_false (by rw [h1, h2]; decide) fun hadj ↦ hnot hadj.symm
    · simp [h2]

/-- The glued vertex of coalescing two positive `K₂` graphs has net degree `2`. -/
theorem netDegree_coalesce_allPos_top_fin_two_none :
    ((allPos (⊤ : SimpleGraph (Fin 2))).coalesce
      (allPos (⊤ : SimpleGraph (Fin 2))) 0 0).netDegree none = 2 := by
  rw [coalesce_netDegree_none, netDegree_allPos_top_fin_two]; rfl

/-- `allPos (SimpleGraph.pathGraph 3)` admits a nontrivial coalescence decomposition at its center
vertex `1` into `{0, 1}` and `{1, 2}`. -/
theorem isCoalescenceDecomp_allPos_pathGraph_three :
    (allPos (SimpleGraph.pathGraph 3)).IsCoalescenceDecomp 1 ({0, 1} : Set (Fin 3)) {1, 2} := by
  refine ⟨?_, ?_, ?_⟩
  · ext k; fin_cases k <;> simp
  · ext k; fin_cases k <;> simp
  · intro x hx y hy hxw hyw hadj
    fin_cases x <;> fin_cases y <;> simp_all [SimpleGraph.pathGraph_adj]

end Witnesses

end SignedSimpleGraph
