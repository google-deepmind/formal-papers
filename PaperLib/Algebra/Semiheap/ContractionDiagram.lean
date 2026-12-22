module

public import PaperLib.Algebra.Semiheap.Hypermatrix

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Classification of Generalized-Associative Contraction Diagrams on Order-3 Hypermatrices

This module formalizes 9-slot contraction diagrams on three order-3 hypermatrices
(`ContractionDiagram`), admissibility (`ContractionDiagram.IsAdmissible`: 9-slot partition, no
self-contraction, connected contraction graph, and free-index order preservation), generalized
associativity (`IsGenAssoc`), the four canonical admissible diagrams (`diagram₁`–`diagram₄`), and
the classification theorem (`contractionDiagram_classification`) showing that every admissible
generalized-associative contraction evaluates to one of `ternaryProd₁`–`ternaryProd₄`.

## Main declarations

- `Hypermatrix.ContractionDiagram`, `Hypermatrix.ContractionDiagram.IsAdmissible`,
  `Hypermatrix.ContractionDiagram.eval`, `Hypermatrix.ContractionDiagram.IsGenAssoc`: 9-slot
  contraction diagram carrier, admissibility class, evaluation, and generalized associativity.
- `Hypermatrix.ContractionDiagram.diagram₁`, `Hypermatrix.ContractionDiagram.diagram₂`,
  `Hypermatrix.ContractionDiagram.diagram₃`, `Hypermatrix.ContractionDiagram.diagram₄`: the four
  canonical admissible diagrams realizing `ternaryProd₁`–`ternaryProd₄`.
- `Hypermatrix.contractionDiagram_classification`: classification of admissible
  generalized-associative 9-slot contraction diagrams.

## References

* Viktor Abramov, *Biunits of ternary algebra of hypermatrices*, arXiv:2405.17907 (2024) (source
  licensed under CC BY 4.0).
-/

namespace Hypermatrix

@[expose] public section

/-! ### Section 5: Classification of generalized-associative contraction diagrams -/

section ContractionClassification

open scoped Matrix

/-- A 9-slot contraction diagram on three order-3 tensors (`0, 1, 2 : Fin 3`), specifying three
free output slots `out : Fin 3 → Fin 3 × Fin 3` and three contraction wires `wire : Fin 3 → ...`. -/
@[ext] structure ContractionDiagram where
  /-- Free output slot assignments `(tensor, coordinate)` for output positions `0, 1, 2`. -/
  out : Fin 3 → Fin 3 × Fin 3
  /-- Three internal contraction wires joining pairs of tensor slots. -/
  wire : Fin 3 → (Fin 3 × Fin 3) × (Fin 3 × Fin 3)
  deriving DecidableEq

namespace ContractionDiagram

/-- Map the 9 labelled diagram positions (`0,1,2` free outputs, `3..8` wire endpoints) to slots. -/
def slots (d : ContractionDiagram) : Fin 9 → Fin 3 × Fin 3
  | 0 => d.out 0 | 1 => d.out 1 | 2 => d.out 2
  | 3 => (d.wire 0).1 | 4 => (d.wire 0).2 | 5 => (d.wire 1).1
  | 6 => (d.wire 1).2 | 7 => (d.wire 2).1 | 8 => (d.wire 2).2

/-- The three outputs and six wire endpoints form a partition (bijection) of `Fin 3 × Fin 3`. -/
def IsPartition (d : ContractionDiagram) : Prop := Function.Bijective d.slots

/-- No contraction wire joins two slots belonging to the same tensor. -/
def NoSelfContraction (d : ContractionDiagram) : Prop :=
  ∀ e : Fin 3, (d.wire e).1.1 ≠ (d.wire e).2.1

/-- Two tensors are directly joined by a contraction wire. -/
def Adj (d : ContractionDiagram) (t₁ t₂ : Fin 3) : Prop :=
  ∃ e : Fin 3,
    ((d.wire e).1.1 = t₁ ∧ (d.wire e).2.1 = t₂) ∨ ((d.wire e).1.1 = t₂ ∧ (d.wire e).2.1 = t₁)

/-- The contraction graph on the three tensors `Fin 3` is connected. -/
def IsConnected (d : ContractionDiagram) : Prop :=
  ∀ t₁ t₂ : Fin 3, Relation.ReflTransGen d.Adj t₁ t₂

/-- Lexicographic order on tensor slots `(tensor, index)`. -/
def slotLT (p q : Fin 3 × Fin 3) : Prop := p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)

/-- Free output indices preserve the lexicographic `(tensor, slot)` order. -/
def PreservesFreeOrder (d : ContractionDiagram) : Prop :=
  slotLT (d.out 0) (d.out 1) ∧ slotLT (d.out 1) (d.out 2)

/-- Full admissibility predicate for a 9-slot contraction diagram. -/
class IsAdmissible (d : ContractionDiagram) : Prop where
  /-- The three outputs and six wire endpoints form a bijection with `Fin 3 × Fin 3`. -/
  isPartition : d.IsPartition
  /-- No contraction wire joins two slots of the same tensor. -/
  noSelfContraction : d.NoSelfContraction
  /-- The contraction graph on the three tensors is connected. -/
  isConnected : d.IsConnected
  /-- Free output indices preserve lexicographic `(tensor, slot)` order. -/
  preservesFreeOrder : d.PreservesFreeOrder

instance (d : ContractionDiagram) : Decidable d.IsPartition :=
  inferInstanceAs (Decidable (Function.Bijective d.slots))

instance (d : ContractionDiagram) : Decidable d.NoSelfContraction :=
  inferInstanceAs (Decidable (∀ e : Fin 3, (d.wire e).1.1 ≠ (d.wire e).2.1))

instance (d : ContractionDiagram) (t₁ t₂ : Fin 3) : Decidable (d.Adj t₁ t₂) :=
  inferInstanceAs (Decidable (∃ e : Fin 3,
    ((d.wire e).1.1 = t₁ ∧ (d.wire e).2.1 = t₂) ∨ ((d.wire e).1.1 = t₂ ∧ (d.wire e).2.1 = t₁)))

private lemma adj_symm {d : ContractionDiagram} {a b : Fin 3} (h : d.Adj a b) : d.Adj b a :=
  let ⟨e, he⟩ := h; ⟨e, he.symm⟩

instance (d : ContractionDiagram) : Decidable d.IsConnected :=
  decidable_of_iff (∀ t₁ t₂ : Fin 3, t₁ = t₂ ∨ d.Adj t₁ t₂ ∨ ∃ m : Fin 3, d.Adj t₁ m ∧ d.Adj m t₂)
    ⟨fun h t₁ t₂ ↦ by
      rcases h t₁ t₂ with rfl | h1 | ⟨m, h1, h2⟩
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.single h1
      · exact (Relation.ReflTransGen.single h1).trans (Relation.ReflTransGen.single h2),
    fun h t₁ t₂ ↦ by
      have hsub : ∀ {a b : Fin 3}, Relation.ReflTransGen d.Adj a b →
          a = b ∨ d.Adj a b ∨ ∃ m : Fin 3, d.Adj a m ∧ d.Adj m b := by
        intro a b hab; induction hab with
        | refl => exact Or.inl rfl
        | @tail x y _ hbc ih =>
          rcases ih with rfl | hac | ⟨m, ham, hmc⟩
          · exact Or.inr (Or.inl hbc)
          · exact Or.inr (Or.inr ⟨x, hac, hbc⟩)
          · by_cases hya : y = a; · exact Or.inl hya.symm
            by_cases hym : y = m; · exact Or.inr (Or.inl (hym ▸ ham))
            by_cases ham_eq : a = m; · exact Or.inr (Or.inr ⟨x, ham_eq ▸ hmc, hbc⟩)
            by_cases hxa : x = a; · exact Or.inr (Or.inl (hxa ▸ hbc))
            by_cases hxm : x = m; · exact Or.inr (Or.inr ⟨m, ham, hxm ▸ hbc⟩)
            have hyx : y = x := by
              fin_cases a <;> fin_cases m <;> fin_cases x <;> fin_cases y <;> simp_all
            exact Or.inr (Or.inr ⟨m, ham, hyx ▸ hmc⟩)
      exact hsub (h t₁ t₂)⟩

instance (p q : Fin 3 × Fin 3) : Decidable (slotLT p q) :=
  inferInstanceAs (Decidable (p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)))

instance (d : ContractionDiagram) : Decidable d.PreservesFreeOrder :=
  inferInstanceAs (Decidable (slotLT _ _ ∧ slotLT _ _))

instance (d : ContractionDiagram) : Decidable d.IsAdmissible :=
  decidable_of_iff (d.IsPartition ∧ d.NoSelfContraction ∧ d.IsConnected ∧ d.PreservesFreeOrder)
    ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩, fun h ↦ ⟨h.isPartition, h.noSelfContraction,
        h.isConnected, h.preservesFreeOrder⟩⟩

/-- Bounded linear scan finding the unique `Fin n` index mapped to `a` under `f`. -/
def findSlotAux {n : ℕ} {α : Type*} [DecidableEq α] (f : Fin n → α) (a : α) :
    (m : ℕ) → m ≤ n → Option (Fin n)
  | 0, _ => none
  | m + 1, hm =>
    if f ⟨m, by omega⟩ = a then some ⟨m, by omega⟩ else findSlotAux f a m (by omega)

private lemma findSlotAux_eq_some {n : ℕ} {α : Type*} [DecidableEq α] {f : Fin n → α}
    (hf : Function.Injective f) (k : Fin n) :
    ∀ (m : ℕ) (hm : m ≤ n), k.val < m → findSlotAux f (f k) m hm = some k := by
  intro m; induction m with
  | zero => intro _ hk; omega
  | succ m ih =>
    intro hm hk; unfold findSlotAux; split_ifs with h
    · exact congrArg some (hf h)
    · have hne : m ≠ k.val := fun heq ↦ h (congrArg f (Fin.ext heq))
      exact ih (by omega) (by omega)

/-- Coordinate assigned to slot `p` given output multi-index `idx` and wire values `w`. -/
def assign {V : Type*} (d : ContractionDiagram) (idx w : Fin 3 → V) (p : Fin 3 × Fin 3) : V :=
  match findSlotAux d.slots p 9 (le_refl 9) with
  | none => idx 0
  | some k => if hk : k.val < 3 then idx ⟨k.val, hk⟩
      else w ⟨(k.val - 3) / 2, by have := k.isLt; omega⟩

/-- Evaluate a contraction diagram `d` on three order-3 hypermatrices `A B C`. -/
def eval {V R : Type*} [Fintype V] [Mul R] [AddCommMonoid R]
    (d : ContractionDiagram) (A B C : Hypermatrix 3 V R) : Hypermatrix 3 V R := fun idx ↦
  ∑ w : Fin 3 → V,
    A (fun s ↦ d.assign idx w (0, s)) * B (fun s ↦ d.assign idx w (1, s)) *
      C (fun s ↦ d.assign idx w (2, s))

/-- Definitional unfolding of `ContractionDiagram.eval`. -/
theorem eval_def {V R : Type*} [Fintype V] [Mul R] [AddCommMonoid R]
    (d : ContractionDiagram) (A B C : Hypermatrix 3 V R) :
    d.eval A B C = fun idx ↦ ∑ w : Fin 3 → V,
      A (fun s ↦ d.assign idx w (0, s)) * B (fun s ↦ d.assign idx w (1, s)) *
        C (fun s ↦ d.assign idx w (2, s)) := rfl

/-- Entrywise evaluation of `ContractionDiagram.eval`. -/
@[simp, grind =] theorem eval_apply {V R : Type*} [Fintype V] [Mul R] [AddCommMonoid R]
    (d : ContractionDiagram) (A B C : Hypermatrix 3 V R) (idx : Fin 3 → V) :
    d.eval A B C idx = ∑ w : Fin 3 → V,
      A (fun s ↦ d.assign idx w (0, s)) * B (fun s ↦ d.assign idx w (1, s)) *
        C (fun s ↦ d.assign idx w (2, s)) := rfl

/-- A diagram satisfies generalized associativity if `d.eval` satisfies Wagner's left and right
para-associativity laws across all finite `V` and commutative semirings `R`. -/
def IsGenAssoc (d : ContractionDiagram) : Prop :=
  ∀ (V R : Type) [Fintype V] [CommSemiring R] (A B C F G : Hypermatrix 3 V R),
    d.eval (d.eval A B C) F G = d.eval A (d.eval F C B) G ∧
      d.eval A (d.eval F C B) G = d.eval A B (d.eval C F G)

/-- Undirected wire pairing relation on `Fin 3 × Fin 3` induced by `d : ContractionDiagram`. -/
def Paired (d : ContractionDiagram) (p q : Fin 3 × Fin 3) : Prop :=
  ∃ e : Fin 3, d.wire e = (p, q) ∨ d.wire e = (q, p)

theorem assign_slots {V : Type*} {d : ContractionDiagram} (hd : d.IsPartition)
    (idx w : Fin 3 → V) (k : Fin 9) :
    d.assign idx w (d.slots k) =
      if hk : k.val < 3 then idx ⟨k.val, hk⟩
      else w ⟨(k.val - 3) / 2, by have := k.isLt; omega⟩ := by
  unfold assign; rw [findSlotAux_eq_some hd.1 k 9 (le_refl 9) k.isLt]

theorem assign_out {V : Type*} {d : ContractionDiagram} (hd : d.IsPartition)
    (idx w : Fin 3 → V) (a : Fin 3) : d.assign idx w (d.out a) = idx a := by
  have h := assign_slots hd idx w ⟨a.val, by omega⟩
  have hs : d.slots ⟨a.val, by omega⟩ = d.out a := by fin_cases a <;> rfl
  rw [hs] at h; simpa [a.isLt] using h

theorem assign_wire_eq {V : Type*} {d : ContractionDiagram} (hd : d.IsPartition)
    (idx w : Fin 3 → V) (e : Fin 3) :
    d.assign idx w (d.wire e).1 = w e ∧ d.assign idx w (d.wire e).2 = w e := by
  fin_cases e
  · exact ⟨by simpa [slots] using assign_slots hd idx w 3,
      by simpa [slots] using assign_slots hd idx w 4⟩
  · exact ⟨by simpa [slots] using assign_slots hd idx w 5,
      by simpa [slots] using assign_slots hd idx w 6⟩
  · exact ⟨by simpa [slots] using assign_slots hd idx w 7,
      by simpa [slots] using assign_slots hd idx w 8⟩

/-- Contraction diagram for `ternaryProd₁`: `A_{ilm} B_{nlm} C_{njk}`. -/
def diagram₁ : ContractionDiagram where
  out := ![(0, 0), (2, 1), (2, 2)]
  wire := ![((0, 1), (1, 1)), ((0, 2), (1, 2)), ((1, 0), (2, 0))]

/-- Contraction diagram for `ternaryProd₂`: `A_{ilm} B_{nml} C_{njk}`. -/
def diagram₂ : ContractionDiagram where
  out := ![(0, 0), (2, 1), (2, 2)]
  wire := ![((0, 1), (1, 2)), ((0, 2), (1, 1)), ((1, 0), (2, 0))]

/-- Contraction diagram for `ternaryProd₃`: `A_{ijl} B_{nml} C_{mnk}`. -/
def diagram₃ : ContractionDiagram where
  out := ![(0, 0), (0, 1), (2, 2)]
  wire := ![((0, 2), (1, 2)), ((1, 1), (2, 0)), ((1, 0), (2, 1))]

/-- Contraction diagram for `ternaryProd₄`: `A_{ijl} B_{mnl} C_{mnk}`. -/
def diagram₄ : ContractionDiagram where
  out := ![(0, 0), (0, 1), (2, 2)]
  wire := ![((0, 2), (1, 2)), ((1, 0), (2, 0)), ((1, 1), (2, 1))]

/-- `diagram₁` is a valid contraction diagram. -/
theorem diagram₁_isAdmissible : diagram₁.IsAdmissible := by decide

/-- `diagram₂` is a valid contraction diagram. -/
theorem diagram₂_isAdmissible : diagram₂.IsAdmissible := by decide

/-- `diagram₃` is a valid contraction diagram. -/
theorem diagram₃_isAdmissible : diagram₃.IsAdmissible := by decide

/-- `diagram₄` is a valid contraction diagram. -/
theorem diagram₄_isAdmissible : diagram₄.IsAdmissible := by decide

private lemma diagram_eval_congr {V R : Type*} [Mul R] {a₁ a₂ b₁ b₂ c₁ c₂ : Fin 3 → V}
    {A B C : Hypermatrix 3 V R} (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) :
    A a₁ * B b₁ * C c₁ = A a₂ * B b₂ * C c₂ := by rw [ha, hb, hc]

private lemma diagram_eval_of_assign {V R : Type*} [Fintype V] [Mul R] [AddCommMonoid R]
    (d : ContractionDiagram) (f : Hypermatrix 3 V R → Hypermatrix 3 V R → Hypermatrix 3 V R →
      Hypermatrix 3 V R)
    (hf : ∀ (A B C : Hypermatrix 3 V R) (idx : Fin 3 → V), f A B C idx =
      ∑ l : V, ∑ m : V, ∑ n : V,
        A (fun s ↦ d.assign idx (tripleIdx l m n) (0, s)) *
        B (fun s ↦ d.assign idx (tripleIdx l m n) (1, s)) *
        C (fun s ↦ d.assign idx (tripleIdx l m n) (2, s)))
    (A B C : Hypermatrix 3 V R) : d.eval A B C = f A B C := by
  ext idx; simp only [eval_apply, sum_tripleIdx, hf]

/-- `diagram₁.eval` equals `ternaryProd₁`. -/
@[simp] theorem diagram₁_eval {V R : Type*} [Fintype V] [Mul R] [AddCommMonoid R]
    (A B C : Hypermatrix 3 V R) : diagram₁.eval A B C = ternaryProd₁ A B C :=
  diagram_eval_of_assign diagram₁ ternaryProd₁ (fun A B C idx ↦ by
    simp only [ternaryProd₁_apply, tripleEntry_def]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦
      Finset.sum_congr rfl fun n _ ↦ diagram_eval_congr ?_ ?_ ?_ <;> funext s <;> fin_cases s
    · exact assign_out diagram₁_isAdmissible.isPartition idx (tripleIdx l m n) 0
    · exact (assign_wire_eq diagram₁_isAdmissible.isPartition idx (tripleIdx l m n) 0).1
    · exact (assign_wire_eq diagram₁_isAdmissible.isPartition idx (tripleIdx l m n) 1).1
    · exact (assign_wire_eq diagram₁_isAdmissible.isPartition idx (tripleIdx l m n) 2).1
    · exact (assign_wire_eq diagram₁_isAdmissible.isPartition idx (tripleIdx l m n) 0).2
    · exact (assign_wire_eq diagram₁_isAdmissible.isPartition idx (tripleIdx l m n) 1).2
    · exact (assign_wire_eq diagram₁_isAdmissible.isPartition idx (tripleIdx l m n) 2).2
    · exact assign_out diagram₁_isAdmissible.isPartition idx (tripleIdx l m n) 1
    · exact assign_out diagram₁_isAdmissible.isPartition idx (tripleIdx l m n) 2) A B C

/-- `diagram₂.eval` equals `ternaryProd₂`. -/
@[simp] theorem diagram₂_eval {V R : Type*} [Fintype V] [Mul R] [AddCommMonoid R]
    (A B C : Hypermatrix 3 V R) : diagram₂.eval A B C = ternaryProd₂ A B C :=
  diagram_eval_of_assign diagram₂ ternaryProd₂ (fun A B C idx ↦ by
    simp only [ternaryProd₂_apply, tripleEntry_def]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦
      Finset.sum_congr rfl fun n _ ↦ diagram_eval_congr ?_ ?_ ?_ <;> funext s <;> fin_cases s
    · exact assign_out diagram₂_isAdmissible.isPartition idx (tripleIdx l m n) 0
    · exact (assign_wire_eq diagram₂_isAdmissible.isPartition idx (tripleIdx l m n) 0).1
    · exact (assign_wire_eq diagram₂_isAdmissible.isPartition idx (tripleIdx l m n) 1).1
    · exact (assign_wire_eq diagram₂_isAdmissible.isPartition idx (tripleIdx l m n) 2).1
    · exact (assign_wire_eq diagram₂_isAdmissible.isPartition idx (tripleIdx l m n) 1).2
    · exact (assign_wire_eq diagram₂_isAdmissible.isPartition idx (tripleIdx l m n) 0).2
    · exact (assign_wire_eq diagram₂_isAdmissible.isPartition idx (tripleIdx l m n) 2).2
    · exact assign_out diagram₂_isAdmissible.isPartition idx (tripleIdx l m n) 1
    · exact assign_out diagram₂_isAdmissible.isPartition idx (tripleIdx l m n) 2) A B C

/-- `diagram₃.eval` equals `ternaryProd₃`. -/
@[simp] theorem diagram₃_eval {V R : Type*} [Fintype V] [Mul R] [AddCommMonoid R]
    (A B C : Hypermatrix 3 V R) : diagram₃.eval A B C = ternaryProd₃ A B C :=
  diagram_eval_of_assign diagram₃ ternaryProd₃ (fun A B C idx ↦ by
    simp only [ternaryProd₃_apply, tripleEntry_def]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦
      Finset.sum_congr rfl fun n _ ↦ diagram_eval_congr ?_ ?_ ?_ <;> funext s <;> fin_cases s
    · exact assign_out diagram₃_isAdmissible.isPartition idx (tripleIdx l m n) 0
    · exact assign_out diagram₃_isAdmissible.isPartition idx (tripleIdx l m n) 1
    · exact (assign_wire_eq diagram₃_isAdmissible.isPartition idx (tripleIdx l m n) 0).1
    · exact (assign_wire_eq diagram₃_isAdmissible.isPartition idx (tripleIdx l m n) 2).1
    · exact (assign_wire_eq diagram₃_isAdmissible.isPartition idx (tripleIdx l m n) 1).1
    · exact (assign_wire_eq diagram₃_isAdmissible.isPartition idx (tripleIdx l m n) 0).2
    · exact (assign_wire_eq diagram₃_isAdmissible.isPartition idx (tripleIdx l m n) 1).2
    · exact (assign_wire_eq diagram₃_isAdmissible.isPartition idx (tripleIdx l m n) 2).2
    · exact assign_out diagram₃_isAdmissible.isPartition idx (tripleIdx l m n) 2) A B C

/-- `diagram₄.eval` equals `ternaryProd₄`. -/
@[simp] theorem diagram₄_eval {V R : Type*} [Fintype V] [Mul R] [AddCommMonoid R]
    (A B C : Hypermatrix 3 V R) : diagram₄.eval A B C = ternaryProd₄ A B C :=
  diagram_eval_of_assign diagram₄ ternaryProd₄ (fun A B C idx ↦ by
    simp only [ternaryProd₄_apply, tripleEntry_def]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦
      Finset.sum_congr rfl fun n _ ↦ diagram_eval_congr ?_ ?_ ?_ <;> funext s <;> fin_cases s
    · exact assign_out diagram₄_isAdmissible.isPartition idx (tripleIdx l m n) 0
    · exact assign_out diagram₄_isAdmissible.isPartition idx (tripleIdx l m n) 1
    · exact (assign_wire_eq diagram₄_isAdmissible.isPartition idx (tripleIdx l m n) 0).1
    · exact (assign_wire_eq diagram₄_isAdmissible.isPartition idx (tripleIdx l m n) 1).1
    · exact (assign_wire_eq diagram₄_isAdmissible.isPartition idx (tripleIdx l m n) 2).1
    · exact (assign_wire_eq diagram₄_isAdmissible.isPartition idx (tripleIdx l m n) 0).2
    · exact (assign_wire_eq diagram₄_isAdmissible.isPartition idx (tripleIdx l m n) 1).2
    · exact (assign_wire_eq diagram₄_isAdmissible.isPartition idx (tripleIdx l m n) 2).2
    · exact assign_out diagram₄_isAdmissible.isPartition idx (tripleIdx l m n) 2) A B C

/-- `diagram₁` satisfies generalized associativity. -/
theorem diagram₁_isGenAssoc : diagram₁.IsGenAssoc := fun _ _ _ _ _ _ _ _ _ ↦ by
  simp only [diagram₁_eval]
  exact ⟨ternaryProd₁_assoc_left _ _ _ _ _, ternaryProd₁_assoc_right _ _ _ _ _⟩

/-- `diagram₂` satisfies generalized associativity. -/
theorem diagram₂_isGenAssoc : diagram₂.IsGenAssoc := fun _ _ _ _ _ _ _ _ _ ↦ by
  simp only [diagram₂_eval]
  exact ⟨ternaryProd₂_assoc_left _ _ _ _ _, ternaryProd₂_assoc_right _ _ _ _ _⟩

/-- `diagram₃` satisfies generalized associativity. -/
theorem diagram₃_isGenAssoc : diagram₃.IsGenAssoc := fun _ _ _ _ _ _ _ _ _ ↦ by
  simp only [diagram₃_eval]
  exact ⟨ternaryProd₃_assoc_left _ _ _ _ _, ternaryProd₃_assoc_right _ _ _ _ _⟩

/-- `diagram₄` satisfies generalized associativity. -/
theorem diagram₄_isGenAssoc : diagram₄.IsGenAssoc := fun _ _ _ _ _ _ _ _ _ ↦ by
  simp only [diagram₄_eval]
  exact ⟨ternaryProd₄_assoc_left _ _ _ _ _, ternaryProd₄_assoc_right _ _ _ _ _⟩

private lemma slots_wire_left (d : ContractionDiagram) (e : Fin 3) :
    d.slots ⟨3 + 2 * e.val, by have := e.isLt; omega⟩ = (d.wire e).1 := by
  fin_cases e <;> rfl

private lemma slots_wire_right (d : ContractionDiagram) (e : Fin 3) :
    d.slots ⟨4 + 2 * e.val, by have := e.isLt; omega⟩ = (d.wire e).2 := by
  fin_cases e <;> rfl

/-- Diagrams with identical outputs and undirected wire pairings evaluate identically. -/
theorem eval_eq_of_equivalent {d₁ d₂ : ContractionDiagram}
    (h₁ : d₁.IsPartition) (h₂ : d₂.IsPartition)
    (hout : d₁.out = d₂.out) (hp : ∀ p q, d₁.Paired p q ↔ d₂.Paired p q)
    {V R : Type*} [Fintype V] [Mul R] [AddCommMonoid R] (A B C : Hypermatrix 3 V R) :
    d₁.eval A B C = d₂.eval A B C := by
  have hmap : ∀ e₁ : Fin 3, ∃ e₂ : Fin 3,
      d₂.wire e₂ = d₁.wire e₁ ∨ d₂.wire e₂ = ((d₁.wire e₁).2, (d₁.wire e₁).1) := fun e₁ ↦ by
    obtain ⟨e₂, h⟩ := (hp (d₁.wire e₁).1 (d₁.wire e₁).2).mp ⟨e₁, Or.inl rfl⟩
    exact ⟨e₂, h⟩
  choose f hf using hmap
  have hfinj : Function.Injective f := fun e₁ e₂ heq ↦ by
    have h12 : (d₁.wire e₁).1 = (d₁.wire e₂).1 ∨ (d₁.wire e₁).1 = (d₁.wire e₂).2 := by
      rcases hf e₁ with ha | ha <;> rcases hf e₂ with hb | hb <;> rw [heq] at ha
      · exact Or.inl (congrArg Prod.fst (ha.symm.trans hb))
      · exact Or.inr (congrArg Prod.fst (ha.symm.trans hb))
      · exact Or.inr (congrArg Prod.snd (ha.symm.trans hb))
      · exact Or.inl (congrArg Prod.snd (ha.symm.trans hb))
    rcases h12 with h12 | h12
    · rw [← slots_wire_left d₁ e₁, ← slots_wire_left d₁ e₂] at h12
      have hval := congrArg Fin.val (h₁.1 h12); dsimp at hval
      exact Fin.ext (by omega)
    · rw [← slots_wire_left d₁ e₁, ← slots_wire_right d₁ e₂] at h12
      have hval := congrArg Fin.val (h₁.1 h12); dsimp at hval
      omega
  let σ : Equiv.Perm (Fin 3) :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, rfl⟩)
  let eW : (Fin 3 → V) ≃ (Fin 3 → V) :=
    ⟨fun w i ↦ w (σ i), fun w i ↦ w (σ.symm i),
      fun w ↦ funext fun i ↦ by simp, fun w ↦ funext fun i ↦ by simp⟩
  ext idx; simp only [eval_apply]; rw [← Equiv.sum_comp eW]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hass : ∀ p : Fin 3 × Fin 3, d₁.assign idx (eW w) p = d₂.assign idx w p := fun p ↦ by
    obtain ⟨k, rfl⟩ := h₁.2 p
    rcases (by omega : k.val < 3 ∨ 3 ≤ k.val) with hk | hk
    · have ha : d₁.slots k = d₁.out ⟨k.val, hk⟩ := by
        fin_cases k <;> (try exact absurd hk (by decide)) <;> rfl
      rw [ha, assign_out h₁, hout, assign_out h₂]
    · let e₁ : Fin 3 := ⟨(k.val - 3) / 2, by have := k.isLt; omega⟩
      have hslot : d₁.slots k = (d₁.wire e₁).1 ∨ d₁.slots k = (d₁.wire e₁).2 := by
        fin_cases k <;> (try exact absurd hk (by decide)) <;> simp [slots, e₁]
      rcases hslot with hs | hs <;> rw [hs]
      · rw [(assign_wire_eq h₁ idx (eW w) e₁).1]
        rcases hf e₁ with hfe | hfe
        · have := (assign_wire_eq h₂ idx w (σ e₁)).1
          change d₂.assign idx w (d₂.wire (f e₁)).1 = w (σ e₁) at this
          rw [hfe] at this; exact this.symm
        · have := (assign_wire_eq h₂ idx w (σ e₁)).2
          change d₂.assign idx w (d₂.wire (f e₁)).2 = w (σ e₁) at this
          rw [hfe] at this; exact this.symm
      · rw [(assign_wire_eq h₁ idx (eW w) e₁).2]
        rcases hf e₁ with hfe | hfe
        · have := (assign_wire_eq h₂ idx w (σ e₁)).2
          change d₂.assign idx w (d₂.wire (f e₁)).2 = w (σ e₁) at this
          rw [hfe] at this; exact this.symm
        · have := (assign_wire_eq h₂ idx w (σ e₁)).1
          change d₂.assign idx w (d₂.wire (f e₁)).1 = w (σ e₁) at this
          rw [hfe] at this; exact this.symm
  refine diagram_eval_congr ?_ ?_ ?_ <;> funext s <;> exact hass _

private structure Wiring5 where
  out : Fin 3 → Fin 5 × Fin 3
  wire : Fin 6 → (Fin 5 × Fin 3) × (Fin 5 × Fin 3)

private def Wiring5.slots (w : Wiring5) (k : Fin 15) : Fin 5 × Fin 3 :=
  if hk : k.val < 3 then w.out ⟨k.val, hk⟩
  else let e : Fin 6 := ⟨(k.val - 3) / 2, by have := k.isLt; omega⟩
    if (k.val - 3) % 2 = 0 then (w.wire e).1 else (w.wire e).2

private def Wiring5.IsPartition (w : Wiring5) : Prop := Function.Bijective w.slots

private def Wiring5.Paired (w : Wiring5) (p q : Fin 5 × Fin 3) : Prop :=
  ∃ e : Fin 6, w.wire e = (p, q) ∨ w.wire e = (q, p)

private def Wiring5.assign {V : Type*} (w : Wiring5) (idx : Fin 3 → V) (x : Fin 6 → V)
    (p : Fin 5 × Fin 3) : V :=
  match findSlotAux w.slots p 15 (le_refl 15) with
  | none => idx 0
  | some k => if hk : k.val < 3 then idx ⟨k.val, hk⟩
      else x ⟨(k.val - 3) / 2, by have := k.isLt; omega⟩

private def Wiring5.eval (w : Wiring5) (T : Fin 5 → Hypermatrix 3 (Fin 5 × Fin 3) ℕ)
    (idx : Fin 3 → Fin 5 × Fin 3) : ℕ :=
  ∑ x : Fin 6 → Fin 5 × Fin 3, ∏ t : Fin 5, T t (fun s ↦ w.assign idx x (t, s))

private lemma Wiring5.assign_slots {V : Type*} (w : Wiring5) (hw : w.IsPartition)
    (idx : Fin 3 → V) (x : Fin 6 → V) (k : Fin 15) :
    w.assign idx x (w.slots k) =
      if hk : k.val < 3 then idx ⟨k.val, hk⟩
      else x ⟨(k.val - 3) / 2, by have := k.isLt; omega⟩ := by
  unfold Wiring5.assign; rw [findSlotAux_eq_some hw.1 k 15 (le_refl 15) k.isLt]

private lemma Wiring5.assign_out {V : Type*} (w : Wiring5) (hw : w.IsPartition)
    (idx : Fin 3 → V) (x : Fin 6 → V) (a : Fin 3) : w.assign idx x (w.out a) = idx a := by
  have h := w.assign_slots hw idx x ⟨a.val, by have := a.isLt; omega⟩
  have hs : w.slots ⟨a.val, by have := a.isLt; omega⟩ = w.out a := by simp [Wiring5.slots, a.isLt]
  rw [hs] at h; simpa [a.isLt] using h

private lemma Wiring5.assign_wire_left {V : Type*} (w : Wiring5) (hw : w.IsPartition)
    (idx : Fin 3 → V) (x : Fin 6 → V) (e : Fin 6) : w.assign idx x (w.wire e).1 = x e := by
  let k : Fin 15 := ⟨3 + 2 * e.val, by have := e.isLt; omega⟩
  have hs : w.slots k = (w.wire e).1 := by
    simp only [Wiring5.slots, k]; split_ifs with h1 h2
    · omega
    · exact congrArg (fun j ↦ (w.wire j).1) (Fin.ext (by dsimp; omega))
    · omega
  have h := w.assign_slots hw idx x k
  rw [hs] at h
  simp only [k, Nat.not_lt_of_ge (by omega : 3 ≤ 3 + 2 * e.val), ↓reduceDIte] at h
  convert h using 2; ext; dsimp [k]; omega

private lemma Wiring5.assign_wire_right {V : Type*} (w : Wiring5) (hw : w.IsPartition)
    (idx : Fin 3 → V) (x : Fin 6 → V) (e : Fin 6) : w.assign idx x (w.wire e).2 = x e := by
  let k : Fin 15 := ⟨4 + 2 * e.val, by have := e.isLt; omega⟩
  have hs : w.slots k = (w.wire e).2 := by
    simp only [Wiring5.slots, k]; split_ifs with h1 h2
    · omega
    · omega
    · exact congrArg (fun j ↦ (w.wire j).2) (Fin.ext (by dsimp; omega))
  have h := w.assign_slots hw idx x k
  rw [hs] at h
  simp only [k, Nat.not_lt_of_ge (by omega : 3 ≤ 4 + 2 * e.val), ↓reduceDIte] at h
  convert h using 2; ext; dsimp [k]; omega

private lemma Wiring5.paired_unique {w : Wiring5} (hw : w.IsPartition)
    {p q₁ q₂ : Fin 5 × Fin 3} (h₁ : w.Paired p q₁) (h₂ : w.Paired p q₂) : q₁ = q₂ := by
  have hs : ∀ e : Fin 6,
      w.slots ⟨3 + 2 * e.val, by have := e.isLt; omega⟩ = (w.wire e).1 ∧
      w.slots ⟨4 + 2 * e.val, by have := e.isLt; omega⟩ = (w.wire e).2 := fun e ↦ by
    refine ⟨?_, ?_⟩
    · simp only [Wiring5.slots]; split_ifs <;> [omega; exact congrArg (fun j ↦ (w.wire j).1)
        (Fin.ext (by dsimp; omega)); omega]
    · simp only [Wiring5.slots]; split_ifs <;> [omega; omega; exact congrArg (fun j ↦ (w.wire j).2)
        (Fin.ext (by dsimp; omega))]
  obtain ⟨e₁, he₁⟩ := h₁; obtain ⟨e₂, he₂⟩ := h₂
  rcases he₁ with he₁ | he₁ <;> rcases he₂ with he₂ | he₂
  · have h12 := hw.1 ((hs e₁).1.trans ((congrArg Prod.fst he₁).trans
      ((congrArg Prod.fst he₂).symm.trans (hs e₂).1.symm)))
    have heq : e₁ = e₂ := Fin.ext (by have := congrArg Fin.val h12; dsimp at this; omega)
    exact congrArg Prod.snd (he₁.symm.trans ((congrArg w.wire heq).trans he₂))
  · have h12 := hw.1 ((hs e₁).1.trans ((congrArg Prod.fst he₁).trans
      ((congrArg Prod.snd he₂).symm.trans (hs e₂).2.symm)))
    exfalso; have := congrArg Fin.val h12; dsimp at this; omega
  · have h12 := hw.1 ((hs e₁).2.trans ((congrArg Prod.snd he₁).trans
      ((congrArg Prod.fst he₂).symm.trans (hs e₂).1.symm)))
    exfalso; have := congrArg Fin.val h12; dsimp at this; omega
  · have h12 := hw.1 ((hs e₁).2.trans ((congrArg Prod.snd he₁).trans
      ((congrArg Prod.snd he₂).symm.trans (hs e₂).2.symm)))
    have heq : e₁ = e₂ := Fin.ext (by have := congrArg Fin.val h12; dsimp at this; omega)
    exact congrArg Prod.fst (he₁.symm.trans ((congrArg w.wire heq).trans he₂))

private def Wiring5.canonSlot (k : Fin 15) : Fin 15 :=
  if k.val < 3 then k else ⟨3 + 2 * ((k.val - 3) / 2), by have := k.isLt; omega⟩

private lemma Wiring5.assign_canon {w : Wiring5} (hw : w.IsPartition) (k : Fin 15) :
    w.assign w.out (fun e ↦ (w.wire e).1) (w.slots k) = w.slots (Wiring5.canonSlot k) := by
  rw [w.assign_slots hw]; unfold Wiring5.canonSlot
  split_ifs with hk
  · simp [Wiring5.slots, hk]
  · simp only [Wiring5.slots]
    have hge : ¬ 3 + 2 * ((k.val - 3) / 2) < 3 := by omega
    have hev : (3 + 2 * ((k.val - 3) / 2) - 3) % 2 = 0 := by omega
    simp only [hge, ↓reduceDIte, hev, ↓reduceIte]; congr 2; ext; dsimp; omega

private lemma Wiring5.singleEntry_forces_dir {w₁ w₂ : Wiring5}
    (hw₁ : w₁.IsPartition) (hw₂ : w₂.IsPartition)
    (heval : ∀ T idx, w₁.eval T idx = w₂.eval T idx) :
    w₁.out = w₂.out ∧ ∀ p q, w₂.Paired p q → w₁.Paired p q := by
  let x₀ : Fin 6 → Fin 5 × Fin 3 := fun e ↦ (w₁.wire e).1
  let T : Fin 5 → Hypermatrix 3 (Fin 5 × Fin 3) ℕ := fun t q ↦
    if q = (fun s ↦ w₁.assign w₁.out x₀ (t, s)) then 1 else 0
  have hpos1 : 1 ≤ w₁.eval T w₁.out := by
    refine Finset.single_le_sum (f := fun x ↦ ∏ t : Fin 5, T t (fun s ↦ w₁.assign w₁.out x (t, s)))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ x₀) |>.trans' ?_
    simp [T]
  obtain ⟨y, _, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (Nat.ne_of_gt (heval T w₁.out ▸ hpos1))
  have hy_eq : ∀ p : Fin 5 × Fin 3, w₂.assign w₁.out y p = w₁.assign w₁.out x₀ p := fun ⟨t, s⟩ ↦ by
    have ht := Finset.prod_ne_zero_iff.mp hy t (Finset.mem_univ t)
    simp only [T, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, Decidable.not_not] at ht
    exact congrFun ht s
  have hout : w₁.out = w₂.out := funext fun a ↦ by
    obtain ⟨k, hk⟩ := hw₁.2 (w₂.out a)
    have h1 : w₁.assign w₁.out x₀ (w₁.slots k) = w₁.out a := by
      rw [hk, ← hy_eq, w₂.assign_out hw₂]
    rw [w₁.assign_canon hw₁] at h1
    have hs : w₁.slots ⟨a.val, by have := a.isLt; omega⟩ = w₁.out a := by
      simp [Wiring5.slots, a.isLt]
    have hcan : Wiring5.canonSlot k = ⟨a.val, by have := a.isLt; omega⟩ := hw₁.1 (h1.trans hs.symm)
    have hklt : k.val < 3 := by
      by_contra hge; unfold Wiring5.canonSlot at hcan; simp only [hge] at hcan
      have hv := congrArg Fin.val hcan; dsimp at hv; omega
    have hka : k = ⟨a.val, by have := a.isLt; omega⟩ := by
      unfold Wiring5.canonSlot at hcan; simpa [hklt] using hcan
    rw [← hk, hka, hs]
  refine ⟨hout, fun p q ⟨e, he⟩ ↦ ?_⟩
  have hpq : p ≠ q := by
    let k₁ : Fin 15 := ⟨3 + 2 * e.val, by have := e.isLt; omega⟩
    let k₂ : Fin 15 := ⟨4 + 2 * e.val, by have := e.isLt; omega⟩
    have hne : w₂.slots k₁ ≠ w₂.slots k₂ :=
      fun h ↦ absurd (hw₂.1 h) (Fin.ne_of_val_ne (by dsimp [k₁, k₂]; omega))
    have hs1 : w₂.slots k₁ = (w₂.wire e).1 := by
      simp only [Wiring5.slots, k₁]; split_ifs
      · omega
      · exact congrArg (fun j ↦ (w₂.wire j).1) (Fin.ext (by dsimp; omega))
      · omega
    have hs2 : w₂.slots k₂ = (w₂.wire e).2 := by
      simp only [Wiring5.slots, k₂]; split_ifs
      · omega
      · omega
      · exact congrArg (fun j ↦ (w₂.wire j).2) (Fin.ext (by dsimp; omega))
    rw [hs1, hs2] at hne; rcases he with he | he <;> rw [he] at hne <;> [exact hne; exact hne.symm]
  have h2eq : w₂.assign w₁.out y p = w₂.assign w₁.out y q := by
    rcases he with he | he
    · have hp : p = (w₂.wire e).1 := (congrArg Prod.fst he).symm
      have hq : q = (w₂.wire e).2 := (congrArg Prod.snd he).symm
      rw [hp, hq, w₂.assign_wire_left hw₂, w₂.assign_wire_right hw₂]
    · have hp : p = (w₂.wire e).2 := (congrArg Prod.snd he).symm
      have hq : q = (w₂.wire e).1 := (congrArg Prod.fst he).symm
      rw [hp, hq, w₂.assign_wire_right hw₂, w₂.assign_wire_left hw₂]
  obtain ⟨k₁, hk₁⟩ := hw₁.2 p; obtain ⟨k₂, hk₂⟩ := hw₁.2 q
  have h1eq : w₁.slots (Wiring5.canonSlot k₁) = w₁.slots (Wiring5.canonSlot k₂) := by
    rw [← w₁.assign_canon hw₁, ← w₁.assign_canon hw₁, hk₁, hk₂, ← hy_eq, ← hy_eq, h2eq]
  have hcan := hw₁.1 h1eq
  have hk₁ne : k₁ ≠ k₂ := fun h ↦ hpq (by rw [← hk₁, ← hk₂, h])
  unfold Wiring5.canonSlot at hcan
  have hge12 : ¬ k₁.val < 3 ∧ ¬ k₂.val < 3 ∧ (k₁.val - 3) / 2 = (k₂.val - 3) / 2 := by
    split_ifs at hcan with hlt1 hlt2 hlt2'
    · exact absurd hcan hk₁ne
    · have hv := congrArg Fin.val hcan; dsimp at hv; exact absurd hv (by omega)
    · have hv := congrArg Fin.val hcan; dsimp at hv; exact absurd hv (by omega)
    · have hv := congrArg Fin.val hcan; dsimp at hv; exact ⟨hlt1, hlt2', by omega⟩
  let e₁ : Fin 6 := ⟨(k₁.val - 3) / 2, by have := k₁.isLt; omega⟩
  have hp_mem : p = (w₁.wire e₁).1 ∨ p = (w₁.wire e₁).2 := by
    rw [← hk₁]; simp only [Wiring5.slots, hge12.1, ↓reduceDIte]; split_ifs <;> simp [e₁]
  have hq_mem : q = (w₁.wire e₁).1 ∨ q = (w₁.wire e₁).2 := by
    rw [← hk₂]; simp only [Wiring5.slots, hge12.2.1, ↓reduceDIte]
    split_ifs
    · left; exact congrArg (fun j ↦ (w₁.wire j).1) (Fin.ext hge12.2.2.symm)
    · right; exact congrArg (fun j ↦ (w₁.wire j).2) (Fin.ext hge12.2.2.symm)
  rcases hp_mem with rfl | rfl <;> rcases hq_mem with hq | hq
  · exact absurd hq.symm hpq
  · exact ⟨e₁, Or.inl (Prod.ext rfl hq.symm)⟩
  · exact ⟨e₁, Or.inr (Prod.ext hq.symm rfl)⟩
  · exact absurd hq.symm hpq

private lemma Wiring5.singleEntry_forces_matching_wiring {w₁ w₂ : Wiring5}
    (hw₁ : w₁.IsPartition) (hw₂ : w₂.IsPartition)
    (heval : ∀ T idx, w₁.eval T idx = w₂.eval T idx) :
    w₁.out = w₂.out ∧ ∀ p q, w₁.Paired p q ↔ w₂.Paired p q :=
  let h12 := Wiring5.singleEntry_forces_dir hw₁ hw₂ heval
  let h21 := Wiring5.singleEntry_forces_dir hw₂ hw₁ (fun T idx ↦ (heval T idx).symm)
  ⟨h12.1, fun p q ↦ ⟨h21.2 p q, h12.2 p q⟩⟩

private def outerIdx (slot t : Fin 3) : Fin 2 :=
  if h : t.val < slot.val then ⟨t.val, by have := slot.isLt; omega⟩
  else ⟨t.val - 1, by have := slot.isLt; omega⟩

private def nestMapOuter (d : ContractionDiagram) (slot : Fin 3)
    (innerT : Fin 3 → Fin 5) (outerT : Fin 2 → Fin 5) (p : Fin 3 × Fin 3) : Fin 5 × Fin 3 :=
  if p.1 = slot then (innerT (d.out p.2).1, (d.out p.2).2) else (outerT (outerIdx slot p.1), p.2)

private def nestWiring (d : ContractionDiagram) (slot : Fin 3)
    (innerT : Fin 3 → Fin 5) (outerT : Fin 2 → Fin 5) : Wiring5 where
  out a := nestMapOuter d slot innerT outerT (d.out a)
  wire e :=
    if h : e.val < 3 then
      let w := d.wire ⟨e.val, h⟩
      ((innerT w.1.1, w.1.2), (innerT w.2.1, w.2.2))
    else
      let w := d.wire ⟨e.val - 3, by have := e.isLt; omega⟩
      (nestMapOuter d slot innerT outerT w.1, nestMapOuter d slot innerT outerT w.2)

private def nestSlotVal (d : ContractionDiagram) (k : Fin 15) :
    (Fin 3 × Fin 3) ⊕ {j : Fin 9 // 3 ≤ j.val} :=
  if hk : k.val < 3 then Sum.inl (d.slots ⟨k.val, by omega⟩)
  else if hk9 : k.val < 9 then Sum.inr ⟨⟨k.val, hk9⟩, by dsimp; omega⟩
  else Sum.inl (d.slots ⟨k.val - 6, by have := k.isLt; omega⟩)

private lemma nestWiring_slots_eq (d : ContractionDiagram) (slot : Fin 3)
    (innerT : Fin 3 → Fin 5) (outerT : Fin 2 → Fin 5) (k : Fin 15) :
    (nestWiring d slot innerT outerT).slots k =
      Sum.elim (nestMapOuter d slot innerT outerT)
        (fun j ↦ (innerT (d.slots j.val).1, (d.slots j.val).2)) (nestSlotVal d k) := by
  fin_cases k <;> simp [Wiring5.slots, nestWiring, nestSlotVal, ContractionDiagram.slots]

private lemma nestWiring_isPartition (d : ContractionDiagram) (hd : d.IsPartition) (slot : Fin 3)
    (innerT : Fin 3 → Fin 5) (outerT : Fin 2 → Fin 5)
    (hbij : Function.Bijective (Sum.elim innerT outerT)) :
    (nestWiring d slot innerT outerT).IsPartition := by
  have hi : Function.Injective innerT := fun a b h ↦
    Sum.inl.inj (hbij.1 (show Sum.elim innerT outerT (Sum.inl a) =
      Sum.elim innerT outerT (Sum.inl b) from h))
  have ho : Function.Injective outerT := fun a b h ↦
    Sum.inr.inj (hbij.1 (show Sum.elim innerT outerT (Sum.inr a) =
      Sum.elim innerT outerT (Sum.inr b) from h))
  have hdisj : ∀ a b, innerT a ≠ outerT b := fun a b h ↦
    nomatch hbij.1 (show Sum.elim innerT outerT (Sum.inl a) =
      Sum.elim innerT outerT (Sum.inr b) from h)
  have hcardSub : Fintype.card {j : Fin 9 // 3 ≤ j.val} = 6 := by decide
  have hcard : Fintype.card (Fin 15) =
      Fintype.card (Fin 3 × Fin 3 ⊕ {j : Fin 9 // 3 ≤ j.val}) := by
    simp [hcardSub]
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun k₁ k₂ heq ↦ ?_, hcard⟩
  simp only [nestWiring_slots_eq] at heq
  have hmo_inj : Function.Injective (nestMapOuter d slot innerT outerT) := by
    intro p₁ p₂ hp; unfold nestMapOuter at hp; split_ifs at hp with h1 h2
    · have hoeq : d.out p₁.2 = d.out p₂.2 :=
        Prod.ext (hi (congrArg Prod.fst hp)) (congrArg (@Prod.snd (Fin 5) (Fin 3)) hp)
      have hs1 : d.slots ⟨p₁.2.val, by omega⟩ = d.out p₁.2 := by
        obtain ⟨_, b⟩ := p₁; fin_cases b <;> rfl
      have hs2 : d.slots ⟨p₂.2.val, by omega⟩ = d.out p₂.2 := by
        obtain ⟨_, b⟩ := p₂; fin_cases b <;> rfl
      have hp2 : p₁.2 = p₂.2 := Fin.ext <| congrArg (@Fin.val 9) <|
        hd.1 (a₁ := ⟨p₁.2.val, by omega⟩) (a₂ := ⟨p₂.2.val, by omega⟩) (by rw [hs1, hs2, hoeq])
      exact Prod.ext (h1.trans h2.symm) hp2
    · exact absurd (congrArg Prod.fst hp) (hdisj _ _)
    · exact absurd (congrArg Prod.fst hp).symm (hdisj _ _)
    · have hfst : outerIdx slot p₁.1 = outerIdx slot p₂.1 := ho (congrArg Prod.fst hp)
      have hp1 : p₁.1 = p₂.1 := by
        unfold outerIdx at hfst; split_ifs at hfst with a1 a2
        · exact Fin.ext (congrArg (@Fin.val 2) hfst)
        · exfalso; have hv := congrArg (@Fin.val 2) hfst; dsimp at hv; omega
        · exfalso; have hv := congrArg (@Fin.val 2) hfst; dsimp at hv; omega
        · have hv := congrArg (@Fin.val 2) hfst; dsimp at hv; exact Fin.ext (by omega)
      exact Prod.ext hp1 (congrArg (@Prod.snd (Fin 5) (Fin 3)) hp)
  have hdisj_mi_mo : ∀ (p : Fin 3 × Fin 3) (j : {j : Fin 9 // 3 ≤ j.val}),
      nestMapOuter d slot innerT outerT p = (innerT (d.slots j.val).1, (d.slots j.val).2) →
          False := by
    intro p j hp; unfold nestMapOuter at hp; split_ifs at hp with hs
    · have hs1 : d.slots ⟨p.2.val, by omega⟩ = d.out p.2 := by
        obtain ⟨_, b⟩ := p; fin_cases b <;> rfl
      have h3 : d.slots ⟨p.2.val, by omega⟩ = d.slots j.val := by
        rw [hs1]
        exact Prod.ext (hi (congrArg Prod.fst hp)) (congrArg (@Prod.snd (Fin 5) (Fin 3)) hp)
      have hv := congrArg (@Fin.val 9) (hd.1 h3); dsimp at hv; omega
    · exact hdisj _ _ (congrArg Prod.fst hp).symm
  have hsv : nestSlotVal d k₁ = nestSlotVal d k₂ := by
    cases h1 : nestSlotVal d k₁ with
    | inl p₁ => cases h2 : nestSlotVal d k₂ with
      | inl p₂ => rw [h1, h2] at heq; exact congrArg Sum.inl (hmo_inj heq)
      | inr j₂ => rw [h1, h2] at heq; exact absurd heq (hdisj_mi_mo p₁ j₂)
    | inr j₁ => cases h2 : nestSlotVal d k₂ with
      | inl p₂ => rw [h1, h2] at heq; exact absurd heq.symm (hdisj_mi_mo p₂ j₁)
      | inr j₂ =>
        rw [h1, h2] at heq
        have hj : d.slots j₁.val = d.slots j₂.val :=
          Prod.ext (hi (congrArg Prod.fst heq)) (congrArg (@Prod.snd (Fin 5) (Fin 3)) heq)
        exact congrArg Sum.inr (Subtype.ext (hd.1 hj))
  unfold nestSlotVal at hsv
  split_ifs at hsv with a1 a2 b1 b2 b3 b4 <;>
    first
    | (have hv := congrArg Fin.val (hd.1 (Sum.inl.inj hsv)); dsimp at hv; exact Fin.ext (by omega))
    | (have hv := congrArg (fun j : {j : Fin 9 // 3 ≤ j.val} ↦ j.val.val) (Sum.inr.inj hsv)
       dsimp at hv; exact Fin.ext (by omega))

private def split6 {V : Type*} : (Fin 6 → V) ≃ (Fin 3 → V) × (Fin 3 → V) where
  toFun x := (fun e ↦ x ⟨e.val, by have := e.isLt; omega⟩,
    fun e ↦ x ⟨e.val + 3, by have := e.isLt; omega⟩)
  invFun p e := if h : e.val < 3 then p.1 ⟨e.val, h⟩
    else p.2 ⟨e.val - 3, by have := e.isLt; omega⟩
  left_inv x := funext fun e ↦ by
    dsimp; split_ifs with h
    · exact congrArg x (Fin.ext rfl)
    · exact congrArg x (Fin.ext (by dsimp; omega))
  right_inv p := Prod.ext (funext fun e ↦ by simp [e.isLt]) (funext fun e ↦ by simp)

private lemma nestWiring_eval (d : ContractionDiagram) (hd : d.IsPartition) (slot : Fin 3)
    (innerT : Fin 3 → Fin 5) (outerT : Fin 2 → Fin 5)
    (hbij : Function.Bijective (Sum.elim innerT outerT))
    (T : Fin 5 → Hypermatrix 3 (Fin 5 × Fin 3) ℕ) (idx : Fin 3 → Fin 5 × Fin 3) :
    (nestWiring d slot innerT outerT).eval T idx =
      let inner := d.eval (T (innerT 0)) (T (innerT 1)) (T (innerT 2))
      let S : Fin 3 → Hypermatrix 3 (Fin 5 × Fin 3) ℕ :=
        fun t ↦ if t = slot then inner else T (outerT (outerIdx slot t))
      d.eval (S 0) (S 1) (S 2) idx := by
  let w := nestWiring d slot innerT outerT
  have hw := nestWiring_isPartition d hd slot innerT outerT hbij
  have houter : ∀ (x : Fin 6 → Fin 5 × Fin 3) (p : Fin 3 × Fin 3),
      w.assign idx x (nestMapOuter d slot innerT outerT p) = d.assign idx (split6 x).2 p := by
    intro x p; obtain ⟨k, rfl⟩ := hd.2 p
    rcases (by omega : k.val < 3 ∨ 3 ≤ k.val) with hk | hk
    · have hk' : (⟨k.val, by omega⟩ : Fin 15).val < 3 := hk
      have hws : w.slots ⟨k.val, by omega⟩ = nestMapOuter d slot innerT outerT (d.slots k) := by
        fin_cases k <;> (try (dsimp at hk; omega)) <;> simp [w, Wiring5.slots, nestWiring, slots]
      rw [← hws, w.assign_slots hw, assign_slots hd]; simp only [hk', ↓reduceDIte]
    · let k' : Fin 15 := ⟨k.val + 6, by omega⟩
      have hws : w.slots k' = nestMapOuter d slot innerT outerT (d.slots k) := by
        fin_cases k <;> (try (dsimp at hk; omega)) <;>
          simp [w, Wiring5.slots, nestWiring, slots, k']
      rw [← hws, w.assign_slots hw, assign_slots hd]
      have hge : ¬ k'.val < 3 := by dsimp [k']; omega
      have hge' : ¬ k.val < 3 := by omega
      simp only [hge, hge', ↓reduceDIte, split6, Equiv.coe_fn_mk]; congr 1; ext; dsimp [k']; omega
  have hinner : ∀ (x : Fin 6 → Fin 5 × Fin 3) (p : Fin 3 × Fin 3),
      w.assign idx x (innerT p.1, p.2) =
        d.assign (fun a ↦ d.assign idx (split6 x).2 (slot, a)) (split6 x).1 p := by
    intro x p; obtain ⟨k, rfl⟩ := hd.2 p
    rcases (by omega : k.val < 3 ∨ 3 ≤ k.val) with hk | hk
    · have hds : d.slots k = d.out ⟨k.val, hk⟩ := by
        fin_cases k <;> (try (dsimp at hk; omega)) <;> simp [slots]
      have hmo : (innerT (d.slots k).1, (d.slots k).2) =
          nestMapOuter d slot innerT outerT (slot, ⟨k.val, hk⟩) := by simp [nestMapOuter, hds]
      rw [hmo, houter, hds, assign_out hd]
    · let k' : Fin 15 := ⟨k.val, by omega⟩
      have hws : w.slots k' = (innerT (d.slots k).1, (d.slots k).2) := by
        fin_cases k <;> (try (dsimp at hk; omega)) <;>
          simp [w, Wiring5.slots, nestWiring, slots, k']
      rw [← hws, w.assign_slots hw, assign_slots hd]
      have hge : ¬ k'.val < 3 := by dsimp [k']; omega
      have hge' : ¬ k.val < 3 := by omega
      simp only [hge, hge', ↓reduceDIte, split6, Equiv.coe_fn_mk]; rfl
  dsimp only [Wiring5.eval]
  rw [← Equiv.sum_comp split6.symm, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [eval_apply]; refine Finset.sum_congr rfl fun xₒ _ ↦ ?_
  let eT : (Fin 3 ⊕ Fin 2) ≃ Fin 5 := Equiv.ofBijective (Sum.elim innerT outerT) hbij
  have hprod' : ∀ xᵢ : Fin 3 → Fin 5 × Fin 3,
      (∏ t : Fin 5, T t (fun s ↦ (nestWiring d slot innerT outerT).assign idx
        (split6.symm (xᵢ, xₒ)) (t, s))) =
      (T (innerT 0) (fun s ↦ d.assign (fun a ↦ d.assign idx xₒ (slot, a)) xᵢ (0, s)) *
       T (innerT 1) (fun s ↦ d.assign (fun a ↦ d.assign idx xₒ (slot, a)) xᵢ (1, s)) *
       T (innerT 2) (fun s ↦ d.assign (fun a ↦ d.assign idx xₒ (slot, a)) xᵢ (2, s))) *
      (T (outerT 0) (fun s ↦ (nestWiring d slot innerT outerT).assign idx
        (split6.symm (xᵢ, xₒ)) (outerT 0, s)) *
       T (outerT 1) (fun s ↦ (nestWiring d slot innerT outerT).assign idx
        (split6.symm (xᵢ, xₒ)) (outerT 1, s))) := fun xᵢ ↦ by
    rw [← Equiv.prod_comp eT, Fintype.prod_sum_type, Fin.prod_univ_three, Fin.prod_univ_two]
    dsimp [eT]
    have hhi : ∀ t : Fin 3,
        (fun s ↦ (nestWiring d slot innerT outerT).assign idx
          (split6.symm (xᵢ, xₒ)) (innerT t, s)) =
        fun s ↦ d.assign (fun a ↦ d.assign idx xₒ (slot, a)) xᵢ (t, s) := fun t ↦ funext fun s ↦ by
      have h := hinner (split6.symm (xᵢ, xₒ)) (t, s)
      simp only [Equiv.apply_symm_apply] at h; exact h
    simp only [hhi]
  have hho : ∀ (xᵢ : Fin 3 → Fin 5 × Fin 3) (t : Fin 3) (ht : t ≠ slot),
      (fun s ↦ (nestWiring d slot innerT outerT).assign idx (split6.symm (xᵢ, xₒ))
        (outerT (outerIdx slot t), s)) =
        fun s ↦ d.assign idx xₒ (t, s) := fun xᵢ t ht ↦ funext fun s ↦ by
    have hm : (outerT (outerIdx slot t), s) = nestMapOuter d slot innerT outerT (t, s) := by
      simp [nestMapOuter, ht]
    rw [hm, houter, Equiv.apply_symm_apply]
  simp_rw [hprod']
  fin_cases slot <;> dsimp only
  · have hs0 : (⟨0, by omega⟩ : Fin 3) = 0 := rfl
    have h1 : ∀ xᵢ, (fun s ↦ (nestWiring d 0 innerT outerT).assign idx (split6.symm (xᵢ, xₒ))
        (outerT 0, s)) = fun s ↦ d.assign idx xₒ (1, s) := fun xᵢ ↦ by
      simpa [outerIdx] using hho xᵢ 1 (by decide)
    have h2 : ∀ xᵢ, (fun s ↦ (nestWiring d 0 innerT outerT).assign idx (split6.symm (xᵢ, xₒ))
        (outerT 1, s)) = fun s ↦ d.assign idx xₒ (2, s) := fun xᵢ ↦ by
      simpa [outerIdx] using hho xᵢ 2 (by decide)
    have ho1 : outerIdx 0 1 = 0 := by decide
    have ho2 : outerIdx 0 2 = 1 := by decide
    simp only [hs0, ↓reduceIte, Fin.reduceEq, h1, h2, ho1, ho2, eval_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun _ _ ↦ by ring
  · have hs1 : (⟨1, by omega⟩ : Fin 3) = 1 := rfl
    have h0 : ∀ xᵢ, (fun s ↦ (nestWiring d 1 innerT outerT).assign idx (split6.symm (xᵢ, xₒ))
        (outerT 0, s)) = fun s ↦ d.assign idx xₒ (0, s) := fun xᵢ ↦ by
      simpa [outerIdx] using hho xᵢ 0 (by decide)
    have h2 : ∀ xᵢ, (fun s ↦ (nestWiring d 1 innerT outerT).assign idx (split6.symm (xᵢ, xₒ))
        (outerT 1, s)) = fun s ↦ d.assign idx xₒ (2, s) := fun xᵢ ↦ by
      simpa [outerIdx] using hho xᵢ 2 (by decide)
    have ho0 : outerIdx 1 0 = 0 := by decide
    have ho2 : outerIdx 1 2 = 1 := by decide
    simp only [hs1, ↓reduceIte, Fin.reduceEq, h0, h2, ho0, ho2, eval_apply, Finset.mul_sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun _ _ ↦ by ring
  · have hs2 : (⟨2, by omega⟩ : Fin 3) = 2 := rfl
    have h0 : ∀ xᵢ, (fun s ↦ (nestWiring d 2 innerT outerT).assign idx (split6.symm (xᵢ, xₒ))
        (outerT 0, s)) = fun s ↦ d.assign idx xₒ (0, s) := fun xᵢ ↦ by
      simpa [outerIdx] using hho xᵢ 0 (by decide)
    have h1 : ∀ xᵢ, (fun s ↦ (nestWiring d 2 innerT outerT).assign idx (split6.symm (xᵢ, xₒ))
        (outerT 1, s)) = fun s ↦ d.assign idx xₒ (1, s) := fun xᵢ ↦ by
      simpa [outerIdx] using hho xᵢ 1 (by decide)
    have ho0 : outerIdx 2 0 = 0 := by decide
    have ho1 : outerIdx 2 1 = 1 := by decide
    simp only [hs2, ↓reduceIte, Fin.reduceEq, h0, h1, ho0, ho1, eval_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma paired_symm {d : ContractionDiagram} {p q : Fin 3 × Fin 3} (h : d.Paired p q) :
    d.Paired q p :=
  let ⟨e, he⟩ := h; ⟨e, he.symm⟩

private lemma paired_unique {d : ContractionDiagram} (hd : d.IsPartition) {p q₁ q₂ : Fin 3 × Fin 3}
    (h₁ : d.Paired p q₁) (h₂ : d.Paired p q₂) : q₁ = q₂ := by
  obtain ⟨e₁, h1 | h1⟩ := h₁ <;> obtain ⟨e₂, h2 | h2⟩ := h₂
  · have hp : d.slots ⟨3 + 2 * e₁.val, by have := e₁.isLt; omega⟩ =
        d.slots ⟨3 + 2 * e₂.val, by have := e₂.isLt; omega⟩ := by
      rw [slots_wire_left, slots_wire_left, h1, h2]
    have hv := congrArg Fin.val (hd.1 hp); dsimp at hv
    have he : e₁ = e₂ := Fin.ext (by omega)
    subst he; exact congrArg Prod.snd (h1.symm.trans h2)
  · have hp : d.slots ⟨3 + 2 * e₁.val, by have := e₁.isLt; omega⟩ =
        d.slots ⟨4 + 2 * e₂.val, by have := e₂.isLt; omega⟩ := by
      rw [slots_wire_left, slots_wire_right, h1, h2]
    have hv := congrArg Fin.val (hd.1 hp); dsimp at hv; omega
  · have hp : d.slots ⟨4 + 2 * e₁.val, by have := e₁.isLt; omega⟩ =
        d.slots ⟨3 + 2 * e₂.val, by have := e₂.isLt; omega⟩ := by
      rw [slots_wire_right, slots_wire_left, h1, h2]
    have hv := congrArg Fin.val (hd.1 hp); dsimp at hv; omega
  · have hp : d.slots ⟨4 + 2 * e₁.val, by have := e₁.isLt; omega⟩ =
        d.slots ⟨4 + 2 * e₂.val, by have := e₂.isLt; omega⟩ := by
      rw [slots_wire_right, slots_wire_right, h1, h2]
    have hv := congrArg Fin.val (hd.1 hp); dsimp at hv
    have he : e₁ = e₂ := Fin.ext (by omega)
    subst he; exact congrArg Prod.fst (h1.symm.trans h2)

private lemma slot_not_out_paired {d : ContractionDiagram} (hd : d.IsPartition) (p : Fin 3 × Fin 3)
    (hp : ∀ a : Fin 3, d.out a ≠ p) : ∃ q, d.Paired p q := by
  obtain ⟨k, hk⟩ := hd.2 p
  fin_cases k <;> simp only [slots] at hk
  · exact absurd hk (hp 0)
  · exact absurd hk (hp 1)
  · exact absurd hk (hp 2)
  · exact ⟨(d.wire 0).2, ⟨0, Or.inl (Prod.ext hk rfl)⟩⟩
  · exact ⟨(d.wire 0).1, ⟨0, Or.inr (Prod.ext rfl hk)⟩⟩
  · exact ⟨(d.wire 1).2, ⟨1, Or.inl (Prod.ext hk rfl)⟩⟩
  · exact ⟨(d.wire 1).1, ⟨1, Or.inr (Prod.ext rfl hk)⟩⟩
  · exact ⟨(d.wire 2).2, ⟨2, Or.inl (Prod.ext hk rfl)⟩⟩
  · exact ⟨(d.wire 2).1, ⟨2, Or.inr (Prod.ext rfl hk)⟩⟩

private lemma paired_ne {d : ContractionDiagram} (hno : d.NoSelfContraction) {p q : Fin 3 × Fin 3}
    (hpq : d.Paired p q) : p.1 ≠ q.1 := by
  obtain ⟨e, h | h⟩ := hpq
  · have := hno e; rw [h] at this; exact this
  · have := hno e; rw [h] at this; exact this.symm

private lemma paired_not_out {d : ContractionDiagram} (hd : d.IsPartition) {p q : Fin 3 × Fin 3}
    (hpq : d.Paired p q) (a : Fin 3) : q ≠ d.out a := by
  obtain ⟨e, he⟩ := hpq
  have hs : d.slots ⟨a.val, by have := a.isLt; omega⟩ = d.out a := by fin_cases a <;> rfl
  intro heq
  rcases he with he | he
  · have hk : d.slots ⟨4 + 2 * e.val, by have := e.isLt; omega⟩ =
        d.slots ⟨a.val, by have := a.isLt; omega⟩ := by
      rw [slots_wire_right, he, hs, heq]
    have hv := congrArg Fin.val (hd.1 hk); dsimp at hv; have := a.isLt; omega
  · have hk : d.slots ⟨3 + 2 * e.val, by have := e.isLt; omega⟩ =
        d.slots ⟨a.val, by have := a.isLt; omega⟩ := by
      rw [slots_wire_left, he, hs, heq]
    have hv := congrArg Fin.val (hd.1 hk); dsimp at hv; have := a.isLt; omega

private lemma paired_iff_of_three {d d' : ContractionDiagram} (hd : d.IsPartition)
    (hd' : d'.IsPartition) (hout : d.out = d'.out)
    (hw0 : d.Paired (d'.wire 0).1 (d'.wire 0).2)
    (hw1 : d.Paired (d'.wire 1).1 (d'.wire 1).2)
    (hw2 : d.Paired (d'.wire 2).1 (d'.wire 2).2) :
    ∀ p q, d.Paired p q ↔ d'.Paired p q := by
  have hrev : ∀ p q, d'.Paired p q → d.Paired p q := by
    rintro p q ⟨e, he | he⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      fin_cases e <;> [exact hw0; exact hw1; exact hw2]
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      fin_cases e <;> [exact paired_symm hw0; exact paired_symm hw1; exact paired_symm hw2]
  refine fun p q ↦ ⟨fun hpq ↦ ?_, hrev p q⟩
  obtain ⟨k, hk⟩ := hd'.2 p
  have hp' : ∃ q', d'.Paired p q' := by
    fin_cases k <;> simp only [slots] at hk
    · exact absurd (hk.symm.trans (congrFun hout.symm 0)) (paired_not_out hd (paired_symm hpq) 0)
    · exact absurd (hk.symm.trans (congrFun hout.symm 1)) (paired_not_out hd (paired_symm hpq) 1)
    · exact absurd (hk.symm.trans (congrFun hout.symm 2)) (paired_not_out hd (paired_symm hpq) 2)
    · exact ⟨(d'.wire 0).2, ⟨0, Or.inl (Prod.ext hk rfl)⟩⟩
    · exact ⟨(d'.wire 0).1, ⟨0, Or.inr (Prod.ext rfl hk)⟩⟩
    · exact ⟨(d'.wire 1).2, ⟨1, Or.inl (Prod.ext hk rfl)⟩⟩
    · exact ⟨(d'.wire 1).1, ⟨1, Or.inr (Prod.ext rfl hk)⟩⟩
    · exact ⟨(d'.wire 2).2, ⟨2, Or.inl (Prod.ext hk rfl)⟩⟩
    · exact ⟨(d'.wire 2).1, ⟨2, Or.inr (Prod.ext rfl hk)⟩⟩
  obtain ⟨q', hq'⟩ := hp'
  rwa [paired_unique hd hpq (hrev p q' hq')]

/-- Classification of valid generalized-associative contraction diagrams into the four canonical
diagrams `diagram₁`, `diagram₂`, `diagram₃`, `diagram₄` up to wire relabeling/orientation. -/
theorem contractionDiagram_classification_diagrams (d : ContractionDiagram)
    (hd : d.IsAdmissible) (hass : d.IsGenAssoc) :
    (d.out = diagram₁.out ∧ ∀ p q, d.Paired p q ↔ diagram₁.Paired p q) ∨
    (d.out = diagram₂.out ∧ ∀ p q, d.Paired p q ↔ diagram₂.Paired p q) ∨
    (d.out = diagram₃.out ∧ ∀ p q, d.Paired p q ↔ diagram₃.Paired p q) ∨
    (d.out = diagram₄.out ∧ ∀ p q, d.Paired p q ↔ diagram₄.Paired p q) := by
  let L := nestWiring d 0 (![0, 1, 2] : Fin 3 → Fin 5) (![3, 4] : Fin 2 → Fin 5)
  let M := nestWiring d 1 (![3, 2, 1] : Fin 3 → Fin 5) (![0, 4] : Fin 2 → Fin 5)
  let R := nestWiring d 2 (![2, 3, 4] : Fin 3 → Fin 5) (![0, 1] : Fin 2 → Fin 5)
  have hbijL : Function.Bijective
      (Sum.elim (![0, 1, 2] : Fin 3 → Fin 5) (![3, 4] : Fin 2 → Fin 5)) :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun a b h ↦ by rcases a with a | a <;> rcases b with b | b <;>
        fin_cases a <;> fin_cases b <;> simp at h <;> rfl, rfl⟩
  have hbijM : Function.Bijective
      (Sum.elim (![3, 2, 1] : Fin 3 → Fin 5) (![0, 4] : Fin 2 → Fin 5)) :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun a b h ↦ by rcases a with a | a <;> rcases b with b | b <;>
        fin_cases a <;> fin_cases b <;> simp at h <;> rfl, rfl⟩
  have hbijR : Function.Bijective
      (Sum.elim (![2, 3, 4] : Fin 3 → Fin 5) (![0, 1] : Fin 2 → Fin 5)) :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun a b h ↦ by rcases a with a | a <;> rcases b with b | b <;>
        fin_cases a <;> fin_cases b <;> simp at h <;> rfl, rfl⟩
  have hLM_eval : ∀ T idx, L.eval T idx = M.eval T idx := fun T idx ↦ by
    rw [nestWiring_eval d hd.isPartition 0 _ _ hbijL, nestWiring_eval d hd.isPartition 1 _ _ hbijM]
    simpa [outerIdx] using congrFun (hass (Fin 5 × Fin 3) ℕ (T 0) (T 1) (T 2) (T 3) (T 4)).1 idx
  have hMR_eval : ∀ T idx, M.eval T idx = R.eval T idx := fun T idx ↦ by
    rw [nestWiring_eval d hd.isPartition 1 _ _ hbijM, nestWiring_eval d hd.isPartition 2 _ _ hbijR]
    simpa [outerIdx] using congrFun (hass (Fin 5 × Fin 3) ℕ (T 0) (T 1) (T 2) (T 3) (T 4)).2 idx
  have hLM := Wiring5.singleEntry_forces_matching_wiring
    (nestWiring_isPartition d hd.isPartition 0 _ _ hbijL)
        (nestWiring_isPartition d hd.isPartition 1 _ _ hbijM) hLM_eval
  have hMR := Wiring5.singleEntry_forces_matching_wiring
    (nestWiring_isPartition d hd.isPartition 1 _ _ hbijM)
        (nestWiring_isPartition d hd.isPartition 2 _ _ hbijR) hMR_eval
  have hLR_out : L.out = R.out := hLM.1.trans hMR.1
  have hout_prop : ∀ a : Fin 3,
      ((d.out a).1 = 0 ∨ (d.out a).1 = 2) ∧ d.out (d.out a).2 = d.out a := fun a ↦ by
    have h1 := congrFun hLM.1 a; have h2 := congrFun hMR.1 a; have h3 := congrFun hLR_out a
    dsimp [L, M, R, nestWiring, nestMapOuter, outerIdx] at h1 h2 h3
    have hcases : (d.out a).1 = 0 ∨ (d.out a).1 = 1 ∨ (d.out a).1 = 2 := by
      rcases (d.out a).1 with ⟨v, hv⟩; omega
    rcases hcases with h | h | h <;> simp only [h] at h1 h2 h3
    · simp only [↓reduceIte, zero_ne_one] at h1
      dsimp at h1
      have hf : (![0, 1, 2] (d.out (d.out a).2).1 : Fin 5) = 0 := (Prod.mk.inj h1).1
      have hs : (d.out (d.out a).2).2 = (d.out a).2 := (Prod.mk.inj h1).2
      have ht : (d.out (d.out a).2).1 = 0 := by
        clear hLM_eval hMR_eval hLM hMR hLR_out
        cases h_eq : (d.out (d.out a).2).1 with
        | mk v hv => interval_cases v <;> simp_all
      exact ⟨Or.inl h, Prod.ext (ht.trans h.symm) hs⟩
    · simp only [Fin.reduceEq, ↓reduceIte] at h3
      dsimp at h3
      have hf3 : (3 : Fin 5) = 1 := (Prod.mk.inj h3).1
      exact absurd hf3 (by decide)
    · simp only [↓reduceIte, Fin.reduceEq] at h2
      dsimp at h2
      have hf : (4 : Fin 5) = ![2, 3, 4] (d.out (d.out a).2).1 := (Prod.mk.inj h2).1
      have hs : (d.out (d.out a).2).2 = (d.out a).2 := (Prod.mk.inj h2).2.symm
      have ht : (d.out (d.out a).2).1 = 2 := by
        clear hLM_eval hMR_eval hLM hMR hLR_out
        cases h_eq : (d.out (d.out a).2).1 with
        | mk v hv => interval_cases v <;> simp_all [-hf]
      exact ⟨Or.inr h, Prod.ext (ht.trans h.symm) hs⟩
  have hconn_out : ¬ (∀ a : Fin 3, (d.out a).1 = 0) ∧ ¬ (∀ a : Fin 3, (d.out a).1 = 2) := by
    have hex_wire : ∀ t : Fin 3, ∃ s : Fin 3, ∀ a : Fin 3, d.out a ≠ (t, s) := fun t ↦ by
      have hne : t ≠ if t = 0 then 1 else 0 := by fin_cases t <;> decide
      have hadj : ∃ t', d.Adj t t' := by
        cases Relation.ReflTransGen.cases_head (hd.isConnected t (if t = 0 then 1 else 0)) with
        | inl h => exact absurd h hne
        | inr h => obtain ⟨u, hu, _⟩ := h; exact ⟨u, hu⟩
      obtain ⟨t', e, he⟩ := hadj
      rcases he with ⟨ht, _⟩ | ⟨_, ht⟩
      · exact ⟨(d.wire e).1.2, fun a ha ↦ by
          have : (d.wire e).1 = (t, (d.wire e).1.2) := Prod.ext ht rfl
          exact paired_not_out hd.isPartition ⟨e, Or.inr rfl⟩ a (this.trans ha.symm)⟩
      · exact ⟨(d.wire e).2.2, fun a ha ↦ by
          have : (d.wire e).2 = (t, (d.wire e).2.2) := Prod.ext ht rfl
          exact paired_not_out hd.isPartition ⟨e, Or.inl rfl⟩ a (this.trans ha.symm)⟩
    refine ⟨fun hall ↦ ?_, fun hall ↦ ?_⟩
    · obtain ⟨s, hs⟩ := hex_wire 0
      have hinj : Function.Injective (fun a : Fin 3 ↦ (d.out a).2) := fun a₁ a₂ ha ↦ by
        have h12 : d.out a₁ = d.out a₂ := Prod.ext ((hall a₁).trans (hall a₂).symm) ha
        have hs1 : d.slots ⟨a₁.val, by omega⟩ = d.out a₁ := by fin_cases a₁ <;> rfl
        have hs2 : d.slots ⟨a₂.val, by omega⟩ = d.out a₂ := by fin_cases a₂ <;> rfl
        have hv := congrArg Fin.val (hd.isPartition.1 (hs1.trans (h12.trans hs2.symm)))
        dsimp at hv; exact Fin.ext hv
      obtain ⟨a, ha⟩ := (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, rfl⟩ |>.2 s
      exact hs a (Prod.ext (hall a) ha)
    · obtain ⟨s, hs⟩ := hex_wire 2
      have hinj : Function.Injective (fun a : Fin 3 ↦ (d.out a).2) := fun a₁ a₂ ha ↦ by
        have h12 : d.out a₁ = d.out a₂ := Prod.ext ((hall a₁).trans (hall a₂).symm) ha
        have hs1 : d.slots ⟨a₁.val, by omega⟩ = d.out a₁ := by fin_cases a₁ <;> rfl
        have hs2 : d.slots ⟨a₂.val, by omega⟩ = d.out a₂ := by fin_cases a₂ <;> rfl
        have hv := congrArg Fin.val (hd.isPartition.1 (hs1.trans (h12.trans hs2.symm)))
        dsimp at hv; exact Fin.ext hv
      obtain ⟨a, ha⟩ := (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, rfl⟩ |>.2 s
      exact hs a (Prod.ext (hall a) ha)
  have hord := hd.preservesFreeOrder
  have h01 : (d.out 0).1.val ≤ (d.out 1).1.val := by
    rcases hord.1 with h | ⟨h, _⟩ <;> [exact Nat.le_of_lt h; exact le_of_eq (congrArg Fin.val h)]
  have h12 : (d.out 1).1.val ≤ (d.out 2).1.val := by
    rcases hord.2 with h | ⟨h, _⟩ <;> [exact Nat.le_of_lt h; exact le_of_eq (congrArg Fin.val h)]
  have ho0 : (d.out 0).1 = 0 := by
    rcases (hout_prop 0).1 with h | h
    · exact h
    exfalso; apply hconn_out.2; intro a
    have := (d.out 1).1.isLt; have := (d.out 2).1.isLt
    fin_cases a <;> dsimp at h01 h12 ⊢
    · exact h
    · exact Fin.ext (by rw [h] at h01; omega)
    · exact Fin.ext (by rw [h] at h01; omega)
  have ho2 : (d.out 2).1 = 2 := by
    rcases (hout_prop 2).1 with h | h; swap
    · exact h
    exfalso; apply hconn_out.1; intro a
    fin_cases a <;> dsimp at h01 h12 ⊢
    · exact ho0
    · exact Fin.ext (by rw [ho0] at h01; rw [h] at h12; omega)
    · exact h
  have ho1 : (d.out 1).1 = 0 ∨ (d.out 1).1 = 2 := (hout_prop 1).1
  rcases ho1 with ho1 | ho1
  · have hd2 : d.out 2 = (2, 2) := by
      by_contra hne
      have hlt2 : (d.out 2).2 ≠ 2 := fun h ↦ hne (Prod.ext ho2 h)
      have := (hout_prop 2).2
      have hcases : (d.out 2).2 = 0 ∨ (d.out 2).2 = 1 := by
        cases h_eq : (d.out 2).2 with
        | mk v hv =>
          have hv2 : v ≠ 2 := fun h2 ↦ hlt2 (by rw [h_eq]; exact Fin.ext h2)
          interval_cases v
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd rfl hv2
      rcases hcases with hc | hc <;> rw [hc] at this
      · have hf := congrArg Prod.fst this; rw [ho0, ho2] at hf; exact absurd hf (by decide)
      · have hf := congrArg Prod.fst this; rw [ho1, ho2] at hf; exact absurd hf (by decide)
    have hd1 : (d.out 1).2 ≠ 2 := by
      intro hc; have := (hout_prop 1).2; rw [hc, hd2] at this
      have hf := congrArg Prod.fst this; rw [ho1] at hf; exact absurd hf (by decide)
    have hd0 : (d.out 0).2 ≠ 2 := by
      intro hc; have := (hout_prop 0).2; rw [hc, hd2] at this
      have hf := congrArg Prod.fst this; rw [ho0] at hf; exact absurd hf (by decide)
    have hlt01 : (d.out 0).2.val < (d.out 1).2.val := by
      rcases hord.1 with h | ⟨_, h⟩
      · exfalso; simp [ho0, ho1] at h
      · exact h
    have hdout : d.out = diagram₃.out := by
      funext a; have h0_lt := (d.out 0).2.isLt; have h1_lt := (d.out 1).2.isLt
      have h0_ne := Fin.val_ne_of_ne hd0; have h1_ne := Fin.val_ne_of_ne hd1
      fin_cases a
      · exact Prod.ext ho0 (Fin.ext (by dsimp [diagram₃] at h0_lt h1_lt hlt01 ⊢; omega))
      · exact Prod.ext ho1 (Fin.ext (by dsimp [diagram₃] at h0_lt h1_lt hlt01 ⊢; omega))
      · exact hd2
    have hnot : ∀ t s, (t, s) ≠ (0, 0) → (t, s) ≠ (0, 1) → (t, s) ≠ (2, 2) →
        ∀ a : Fin 3, d.out a ≠ (t, s) := fun t s h1 h2 h3 a ha ↦ by
      rw [hdout] at ha; fin_cases a <;> dsimp [diagram₃] at ha <;>
        [exact h1 ha.symm; exact h2 ha.symm; exact h3 ha.symm]
    obtain ⟨q02, hq02⟩ := slot_not_out_paired hd.isPartition (0, 2)
      (hnot 0 2 (by decide) (by decide) (by decide))
    have hq02_1 : q02.1 = 1 := by
      rcases q02 with ⟨qt, qs⟩; fin_cases qt
      · exact absurd (paired_ne hd.noSelfContraction hq02) (by simp)
      · rfl
      · exfalso
        have hq02' : d.Paired (0, 2) (2, qs) := by simpa using hq02
        have hqs2 : qs ≠ 2 := fun h ↦ paired_not_out hd.isPartition hq02' 2 (by rw [hd2, h])
        have hfind : ∀ s : Fin 3, ∃ r : Fin 3 × Fin 3, d.Paired (1, s) r ∧ r = (2, 1 - qs) := by
          intro s
          obtain ⟨r, hr⟩ := slot_not_out_paired hd.isPartition (1, s)
            (hnot 1 s (fun h ↦ by cases h) (fun h ↦ by cases h) (fun h ↦ by cases h))
          refine ⟨r, hr, ?_⟩
          have hr1 := (paired_ne hd.noSelfContraction hr).symm
          have hno0 : r ≠ d.out 0 := paired_not_out hd.isPartition hr 0
          have hno1 : r ≠ d.out 1 := paired_not_out hd.isPartition hr 1
          have hno2 : r ≠ d.out 2 := paired_not_out hd.isPartition hr 2
          have hno02 : r ≠ (0, 2) := fun h ↦ by
            have hr' : d.Paired (0, 2) (1, s) := by rw [← h]; exact paired_symm hr
            have := paired_unique hd.isPartition hq02' hr'; simp at this
          have hno2q : r ≠ (2, qs) := fun h ↦ by
            have hr' : d.Paired (2, qs) (1, s) := by rw [← h]; exact paired_symm hr
            have := paired_unique hd.isPartition (paired_symm hq02') hr'; simp at this
          rw [hdout] at hno0 hno1 hno2
          clear hLM_eval hMR_eval hLM hMR hLR_out hout_prop hconn_out hord hq02 hq02' hdout
          rcases r with ⟨rt, rs⟩
          have hrt : rt = 2 := by
            rcases rt with ⟨v, hv⟩; interval_cases v
            · exfalso; rcases rs with ⟨w, hw⟩; interval_cases w <;> simp_all [diagram₃]
            · exact absurd rfl hr1
            · rfl
          subst hrt
          have hrs : rs = 1 - qs := by
            rcases rs with ⟨w, hw⟩; rcases qs with ⟨u, hu⟩
            interval_cases w <;> interval_cases u <;> simp_all [diagram₃]
          exact Prod.ext rfl hrs
        obtain ⟨r0, hr0, e0⟩ := hfind 0; obtain ⟨r1, hr1, e1⟩ := hfind 1
        have := paired_unique hd.isPartition (e0 ▸ paired_symm hr0)
            (e1 ▸ paired_symm hr1); simp at this
    have hq02_s : d.Paired (0, 2) (1, 2) := by
      have hL : L.Paired (0, 2) (1, q02.2) := by
        obtain ⟨e, he⟩ := hq02; refine ⟨⟨e.val, by have := e.isLt; omega⟩, ?_⟩
        dsimp [L, nestWiring]
        rcases he with he | he <;> [left; right] <;> simp [he, hq02_1]
      have hM : M.Paired (0, 2) (![3, 2, 1] (d.out q02.2).1, (d.out q02.2).2) := by
        obtain ⟨e, he⟩ := hq02; refine ⟨⟨e.val + 3, by have := e.isLt; omega⟩, ?_⟩
        dsimp [M, nestWiring]
        simp only [Nat.add_sub_cancel]
        have hmo1 : nestMapOuter d 1 (![3, 2, 1] : Fin 3 → Fin 5) (![0, 4] : Fin 2 → Fin 5)
            (0, 2) = (0, 2) := by
          simp [nestMapOuter, outerIdx]
        have hmo2 : nestMapOuter d 1 (![3, 2, 1] : Fin 3 → Fin 5) (![0, 4] : Fin 2 → Fin 5)
            q02 = (![3, 2, 1] (d.out q02.2).1, (d.out q02.2).2) := by
          simp [nestMapOuter, hq02_1]
        rcases he with he | he <;> [left; right] <;> simp only [he, hmo1, hmo2]
      have hL2 := (hLM.2 _ _).mpr hM
      have hLp : L.IsPartition := nestWiring_isPartition d hd.isPartition 0
        (![0, 1, 2] : Fin 3 → Fin 5) (![3, 4] : Fin 2 → Fin 5) hbijL
      have heq := Wiring5.paired_unique hLp hL2 hL
      have hf1 : (![3, 2, 1] (d.out q02.2).1 : Fin 5) = 1 := congrArg Prod.fst heq
      have h2 : (d.out q02.2).1 = 2 := by
        clear hLM_eval hMR_eval hLM hMR hLR_out hout_prop hconn_out hord hdout
        cases h_eq : (d.out q02.2).1 with
        | mk v hv => interval_cases v <;> simp_all
      have hq2 : q02.2 = 2 := by
        rw [hdout] at h2
        clear hLM_eval hMR_eval hLM hMR hLR_out hout_prop hconn_out hord hdout
        cases h_eq : q02.2 with
        | mk v hv => interval_cases v <;> simp_all [diagram₃]
      have : q02 = (1, 2) := Prod.ext hq02_1 hq2
      rwa [← this]
    obtain ⟨q11, hq11⟩ := slot_not_out_paired hd.isPartition (1, 1)
      (hnot 1 1 (by decide) (by decide) (by decide))
    have hq11_mem : q11 = (2, 0) ∨ q11 = (2, 1) := by
      have h1 := (paired_ne hd.noSelfContraction hq11).symm
      have hno0 : q11 ≠ d.out 0 := paired_not_out hd.isPartition hq11 0
      have hno1 : q11 ≠ d.out 1 := paired_not_out hd.isPartition hq11 1
      have hno2 : q11 ≠ d.out 2 := paired_not_out hd.isPartition hq11 2
      have hno02 : q11 ≠ (0, 2) := fun h ↦ by
        have := paired_unique hd.isPartition hq02_s (h ▸ paired_symm hq11); simp at this
      have hno12 : q11 ≠ (1, 2) := fun h ↦ by
        have := paired_unique hd.isPartition (paired_symm hq02_s)
            (h ▸ paired_symm hq11); simp at this
      rw [hdout] at hno0 hno1 hno2
      clear hLM_eval hMR_eval hLM hMR hLR_out hout_prop hconn_out hord hdout
      rcases q11 with ⟨⟨qt, hqt⟩, ⟨qs, hqs⟩⟩
      interval_cases qt <;> interval_cases qs <;> simp_all [diagram₃]
    obtain ⟨q10, hq10⟩ := slot_not_out_paired hd.isPartition (1, 0)
      (hnot 1 0 (by decide) (by decide) (by decide))
    have hq10_mem : q10 = (2, 0) ∨ q10 = (2, 1) := by
      have h1 := (paired_ne hd.noSelfContraction hq10).symm
      have hno0 : q10 ≠ d.out 0 := paired_not_out hd.isPartition hq10 0
      have hno1 : q10 ≠ d.out 1 := paired_not_out hd.isPartition hq10 1
      have hno2 : q10 ≠ d.out 2 := paired_not_out hd.isPartition hq10 2
      have hno02 : q10 ≠ (0, 2) := fun h ↦ by
        have := paired_unique hd.isPartition hq02_s (h ▸ paired_symm hq10); simp at this
      have hno12 : q10 ≠ (1, 2) := fun h ↦ by
        have := paired_unique hd.isPartition (paired_symm hq02_s)
            (h ▸ paired_symm hq10); simp at this
      rw [hdout] at hno0 hno1 hno2
      clear hLM_eval hMR_eval hLM hMR hLR_out hout_prop hconn_out hord hdout
      rcases q10 with ⟨⟨qt, hqt⟩, ⟨qs, hqs⟩⟩
      interval_cases qt <;> interval_cases qs <;> simp_all [diagram₃]
    rcases hq11_mem with rfl | rfl
    · have hq10_21 : q10 = (2, 1) := by
        rcases hq10_mem with rfl | rfl
        · exfalso; have :=
            paired_unique hd.isPartition (paired_symm hq11) (paired_symm hq10); simp at this
        · rfl
      have hq10' : d.Paired (1, 0) (2, 1) := hq10_21 ▸ hq10
      exact Or.inr (Or.inr
          (Or.inl ⟨hdout, paired_iff_of_three hd.isPartition diagram₃_isAdmissible.isPartition hdout
        hq02_s hq11 hq10'⟩))
    · have hq10_20 : q10 = (2, 0) := by
        rcases hq10_mem with rfl | rfl
        · rfl
        · exfalso; have :=
            paired_unique hd.isPartition (paired_symm hq11) (paired_symm hq10); simp at this
      have hq10' : d.Paired (1, 0) (2, 0) := hq10_20 ▸ hq10
      exact Or.inr (Or.inr
          (Or.inr ⟨hdout, paired_iff_of_three hd.isPartition diagram₄_isAdmissible.isPartition hdout
        hq02_s hq10' hq11⟩))
  · have hd0 : d.out 0 = (0, 0) := by
      by_contra hne
      have hlt0 : (d.out 0).2 ≠ 0 := fun h ↦ hne (Prod.ext ho0 h)
      have := (hout_prop 0).2
      have hcases : (d.out 0).2 = 1 ∨ (d.out 0).2 = 2 := by
        cases h_eq : (d.out 0).2 with
        | mk v hv =>
          have hv0 : v ≠ 0 := fun h0 ↦ hlt0 (by rw [h_eq]; exact Fin.ext h0)
          interval_cases v
          · exact absurd rfl hv0
          · exact Or.inl rfl
          · exact Or.inr rfl
      rcases hcases with hc | hc <;> rw [hc] at this
      · have hf := congrArg Prod.fst this; rw [ho1, ho0] at hf; exact absurd hf (by decide)
      · have hf := congrArg Prod.fst this; rw [ho2, ho0] at hf; exact absurd hf (by decide)
    have hd1_ne : (d.out 1).2 ≠ 0 := by
      intro hc; have := (hout_prop 1).2; rw [hc, hd0] at this
      have hf := congrArg Prod.fst this; rw [ho1] at hf; exact absurd hf (by decide)
    have hd2_ne : (d.out 2).2 ≠ 0 := by
      intro hc; have := (hout_prop 2).2; rw [hc, hd0] at this
      have hf := congrArg Prod.fst this; rw [ho2] at hf; exact absurd hf (by decide)
    have hlt12 : (d.out 1).2.val < (d.out 2).2.val := by
      rcases hord.2 with h | ⟨_, h⟩
      · exfalso; simp [ho1, ho2] at h
      · exact h
    have hdout : d.out = diagram₁.out := by
      funext a; have h1_lt := (d.out 1).2.isLt; have h2_lt := (d.out 2).2.isLt
      have h1_ne := Fin.val_ne_of_ne hd1_ne; have h2_ne := Fin.val_ne_of_ne hd2_ne
      fin_cases a
      · exact hd0
      · exact Prod.ext ho1 (Fin.ext (by dsimp [diagram₁] at h1_lt h2_lt hlt12 ⊢; omega))
      · exact Prod.ext ho2 (Fin.ext (by dsimp [diagram₁] at h1_lt h2_lt hlt12 ⊢; omega))
    have hnot : ∀ t s, (t, s) ≠ (0, 0) → (t, s) ≠ (2, 1) → (t, s) ≠ (2, 2) →
        ∀ a : Fin 3, d.out a ≠ (t, s) := fun t s h1 h2 h3 a ha ↦ by
      rw [hdout] at ha; fin_cases a <;> dsimp [diagram₁] at ha <;>
        [exact h1 ha.symm; exact h2 ha.symm; exact h3 ha.symm]
    obtain ⟨q20, hq20⟩ := slot_not_out_paired hd.isPartition (2, 0)
      (hnot 2 0 (by decide) (by decide) (by decide))
    have hq20_1 : q20.1 = 1 := by
      rcases q20 with ⟨qt, qs⟩; fin_cases qt
      · exfalso
        have hq20' : d.Paired (2, 0) (0, qs) := by simpa using hq20
        have hqs0 : qs ≠ 0 := fun h ↦ paired_not_out hd.isPartition hq20' 0 (by rw [hd0, h])
        have hfind : ∀ s : Fin 3, ∃ r : Fin 3 × Fin 3, d.Paired (1, s) r ∧ r = (0, 3 - qs) := by
          intro s
          obtain ⟨r, hr⟩ := slot_not_out_paired hd.isPartition (1, s)
            (hnot 1 s (fun h ↦ by cases h) (fun h ↦ by cases h) (fun h ↦ by cases h))
          refine ⟨r, hr, ?_⟩
          have hr1 := (paired_ne hd.noSelfContraction hr).symm
          have hno0 : r ≠ d.out 0 := paired_not_out hd.isPartition hr 0
          have hno1 : r ≠ d.out 1 := paired_not_out hd.isPartition hr 1
          have hno2 : r ≠ d.out 2 := paired_not_out hd.isPartition hr 2
          have hno20 : r ≠ (2, 0) := fun h ↦ by
            have hr' : d.Paired (2, 0) (1, s) := by rw [← h]; exact paired_symm hr
            have := paired_unique hd.isPartition hq20' hr'; simp at this
          have hno0q : r ≠ (0, qs) := fun h ↦ by
            have hr' : d.Paired (0, qs) (1, s) := by rw [← h]; exact paired_symm hr
            have := paired_unique hd.isPartition (paired_symm hq20') hr'; simp at this
          rw [hdout] at hno0 hno1 hno2
          clear hLM_eval hMR_eval hLM hMR hLR_out hout_prop hconn_out hord hq20 hq20' hdout
          rcases r with ⟨rt, rs⟩
          have hrt : rt = 0 := by
            rcases rt with ⟨v, hv⟩; interval_cases v
            · rfl
            · exact absurd rfl hr1
            · exfalso; rcases rs with ⟨w, hw⟩; interval_cases w <;> simp_all [diagram₁]
          subst hrt
          have hrs : rs = 3 - qs := by
            fin_cases rs <;> fin_cases qs
            · rfl
            · exact absurd rfl hno0
            · exact absurd rfl hno0
            · exact absurd rfl hqs0
            · exact absurd rfl hno0q
            · decide
            · exact absurd rfl hqs0
            · decide
            · exact absurd rfl hno0q
          exact Prod.ext rfl hrs
        obtain ⟨r0, hr0, e0⟩ := hfind 0; obtain ⟨r1, hr1, e1⟩ := hfind 1
        have := paired_unique hd.isPartition (e0 ▸ paired_symm hr0)
            (e1 ▸ paired_symm hr1); simp at this
      · rfl
      · exact absurd (paired_ne hd.noSelfContraction hq20) (by simp)
    have hq20_s : d.Paired (1, 0) (2, 0) := by
      have hL : L.Paired (4, 0) (3, q20.2) := by
        obtain ⟨e, he⟩ := hq20; refine ⟨⟨e.val + 3, by have := e.isLt; omega⟩, ?_⟩
        dsimp [L, nestWiring]
        simp only [Nat.add_sub_cancel]
        have hmo1 : nestMapOuter d 0 (![0, 1, 2] : Fin 3 → Fin 5) (![3, 4] : Fin 2 → Fin 5)
            (2, 0) = (4, 0) := by
          simp [nestMapOuter, outerIdx]
        have hmo2 : nestMapOuter d 0 (![0, 1, 2] : Fin 3 → Fin 5) (![3, 4] : Fin 2 → Fin 5)
            q20 = (3, q20.2) := by
          simp [nestMapOuter, outerIdx, hq20_1]
        rcases he with he | he <;> [left; right] <;> simp only [he, hmo1, hmo2]
      have hM : M.Paired (4, 0) (![3, 2, 1] (d.out q20.2).1, (d.out q20.2).2) := by
        obtain ⟨e, he⟩ := hq20; refine ⟨⟨e.val + 3, by have := e.isLt; omega⟩, ?_⟩
        dsimp [M, nestWiring]
        simp only [Nat.add_sub_cancel]
        have hmo1 : nestMapOuter d 1 (![3, 2, 1] : Fin 3 → Fin 5) (![0, 4] : Fin 2 → Fin 5)
            (2, 0) = (4, 0) := by
          simp [nestMapOuter, outerIdx]
        have hmo2 : nestMapOuter d 1 (![3, 2, 1] : Fin 3 → Fin 5) (![0, 4] : Fin 2 → Fin 5)
            q20 = (![3, 2, 1] (d.out q20.2).1, (d.out q20.2).2) := by
          simp [nestMapOuter, hq20_1]
        rcases he with he | he <;> [left; right] <;> simp only [he, hmo1, hmo2]
      have hM2 := (hLM.2 _ _).mp hL
      have hMp : M.IsPartition := nestWiring_isPartition d hd.isPartition 1
        (![3, 2, 1] : Fin 3 → Fin 5) (![0, 4] : Fin 2 → Fin 5) hbijM
      have heq := Wiring5.paired_unique hMp hM2 hM
      have hf1 : (3 : Fin 5) = ![3, 2, 1] (d.out q20.2).1 := congrArg Prod.fst heq
      have h0 : (d.out q20.2).1 = 0 := by
        rcases h_eq : (d.out q20.2).1 with ⟨v, hv⟩
        rw [h_eq] at hf1
        interval_cases v <;> simp at hf1 ⊢
      have hq0 : q20.2 = 0 := by
        rw [hdout] at h0
        rcases h_eq : q20.2 with ⟨v, hv⟩
        rw [h_eq] at h0
        interval_cases v <;> simp [diagram₁] at h0 ⊢
      have : q20 = (1, 0) := Prod.ext hq20_1 hq0
      rw [← this]; exact paired_symm hq20
    obtain ⟨q01, hq01⟩ := slot_not_out_paired hd.isPartition (0, 1)
      (hnot 0 1 (by decide) (by decide) (by decide))
    have hq01_mem : q01 = (1, 1) ∨ q01 = (1, 2) := by
      have h1 := (paired_ne hd.noSelfContraction hq01).symm
      have hno0 : q01 ≠ d.out 0 := paired_not_out hd.isPartition hq01 0
      have hno1 : q01 ≠ d.out 1 := paired_not_out hd.isPartition hq01 1
      have hno2 : q01 ≠ d.out 2 := paired_not_out hd.isPartition hq01 2
      have hno10 : q01 ≠ (1, 0) := fun h ↦ by
        have := paired_unique hd.isPartition hq20_s (h ▸ paired_symm hq01); simp at this
      have hno20 : q01 ≠ (2, 0) := fun h ↦ by
        have := paired_unique hd.isPartition (paired_symm hq20_s)
            (h ▸ paired_symm hq01); simp at this
      rw [hdout] at hno0 hno1 hno2
      clear hLM_eval hMR_eval hLM hMR hLR_out hout_prop hconn_out hord hdout
      rcases q01 with ⟨⟨qt, hqt⟩, ⟨qs, hqs⟩⟩
      interval_cases qt <;> interval_cases qs <;> simp_all [diagram₁]
    obtain ⟨q02, hq02⟩ := slot_not_out_paired hd.isPartition (0, 2)
      (hnot 0 2 (by decide) (by decide) (by decide))
    have hq02_mem : q02 = (1, 1) ∨ q02 = (1, 2) := by
      have h1 := (paired_ne hd.noSelfContraction hq02).symm
      have hno0 : q02 ≠ d.out 0 := paired_not_out hd.isPartition hq02 0
      have hno1 : q02 ≠ d.out 1 := paired_not_out hd.isPartition hq02 1
      have hno2 : q02 ≠ d.out 2 := paired_not_out hd.isPartition hq02 2
      have hno10 : q02 ≠ (1, 0) := fun h ↦ by
        have := paired_unique hd.isPartition hq20_s (h ▸ paired_symm hq02); simp at this
      have hno20 : q02 ≠ (2, 0) := fun h ↦ by
        have := paired_unique hd.isPartition (paired_symm hq20_s)
            (h ▸ paired_symm hq02); simp at this
      rw [hdout] at hno0 hno1 hno2
      clear hLM_eval hMR_eval hLM hMR hLR_out hout_prop hconn_out hord hdout
      rcases q02 with ⟨⟨qt, hqt⟩, ⟨qs, hqs⟩⟩
      interval_cases qt <;> interval_cases qs <;> simp_all [diagram₁]
    rcases hq01_mem with rfl | rfl
    · have hq02_12 : q02 = (1, 2) := by
        rcases hq02_mem with rfl | rfl
        · exfalso; have :=
            paired_unique hd.isPartition (paired_symm hq01) (paired_symm hq02); simp at this
        · rfl
      have hq02' : d.Paired (0, 2) (1, 2) := hq02_12 ▸ hq02
      exact Or.inl ⟨hdout, paired_iff_of_three hd.isPartition diagram₁_isAdmissible.isPartition
          hdout
        hq01 hq02' hq20_s⟩
    · have hq02_11 : q02 = (1, 1) := by
        rcases hq02_mem with rfl | rfl
        · rfl
        · exfalso; have :=
            paired_unique hd.isPartition (paired_symm hq01) (paired_symm hq02); simp at this
      have hq02' : d.Paired (0, 2) (1, 1) := hq02_11 ▸ hq02
      exact Or.inr (Or.inl ⟨hdout, paired_iff_of_three hd.isPartition
          diagram₂_isAdmissible.isPartition hdout
        hq01 hq02' hq20_s⟩)

end ContractionDiagram

/-- Every valid, generalized-associative 9-slot contraction diagram evaluates to one of the four
canonical products `ternaryProd₁`, `ternaryProd₂`, `ternaryProd₃`, or `ternaryProd₄`. -/
theorem contractionDiagram_classification.{u, v} (d : ContractionDiagram)
    (hd : d.IsAdmissible) (hass : d.IsGenAssoc) :
    (∀ (V : Type u) (R : Type v) [Fintype V] [Mul R] [AddCommMonoid R]
      (A B C : Hypermatrix 3 V R), d.eval A B C = ternaryProd₁ A B C) ∨
    (∀ (V : Type u) (R : Type v) [Fintype V] [Mul R] [AddCommMonoid R]
      (A B C : Hypermatrix 3 V R), d.eval A B C = ternaryProd₂ A B C) ∨
    (∀ (V : Type u) (R : Type v) [Fintype V] [Mul R] [AddCommMonoid R]
      (A B C : Hypermatrix 3 V R), d.eval A B C = ternaryProd₃ A B C) ∨
    (∀ (V : Type u) (R : Type v) [Fintype V] [Mul R] [AddCommMonoid R]
      (A B C : Hypermatrix 3 V R), d.eval A B C = ternaryProd₄ A B C) := by
  rcases ContractionDiagram.contractionDiagram_classification_diagrams d hd hass with
    ⟨ho, hp⟩ | ⟨ho, hp⟩ | ⟨ho, hp⟩ | ⟨ho, hp⟩
  · exact Or.inl fun V R _ _ _ A B C ↦ by
      rw [ContractionDiagram.eval_eq_of_equivalent hd.isPartition
        ContractionDiagram.diagram₁_isAdmissible.isPartition ho hp,
            ContractionDiagram.diagram₁_eval]
  · exact Or.inr (Or.inl fun V R _ _ _ A B C ↦ by
      rw [ContractionDiagram.eval_eq_of_equivalent hd.isPartition
        ContractionDiagram.diagram₂_isAdmissible.isPartition ho hp,
            ContractionDiagram.diagram₂_eval])
  · exact Or.inr (Or.inr (Or.inl fun V R _ _ _ A B C ↦ by
      rw [ContractionDiagram.eval_eq_of_equivalent hd.isPartition
        ContractionDiagram.diagram₃_isAdmissible.isPartition ho hp,
            ContractionDiagram.diagram₃_eval]))
  · exact Or.inr (Or.inr (Or.inr fun V R _ _ _ A B C ↦ by
      rw [ContractionDiagram.eval_eq_of_equivalent hd.isPartition
        ContractionDiagram.diagram₄_isAdmissible.isPartition ho hp,
            ContractionDiagram.diagram₄_eval]))

end ContractionClassification

end

end Hypermatrix
