/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Knot.Model.KnotGraph
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Defs
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# The host graph of the model knot

The model knot `knotGraph m n` is the line graph of an explicit graph, the host graph. The host
graph is the four-cycle `c₁c₂c₃c₄` in which `c₁` and `c₃` are also joined by a chain with `m` edges,
and `c₂` and `c₄` by a chain with `n` edges. This file defines the host graph and the map
`knotEdgeOf`, which sends each vertex of the model knot to an edge of the host graph. The `i`-th
vertex of each path goes to the `i`-th edge of its chain, and `x₁, x₂, y₁, y₂` go to `c₁c₂, c₄c₁,
c₃c₄, c₂c₃`. For `m, n ≥ 2` this map is a bijection onto the edges, and two vertices are adjacent
exactly when their edges share an end. The branch-vertices of the host graph are its four corners.

## Main definitions

* `KnotHost`: the vertices of the host graph
* `KnotHostAdj`: adjacency in the host graph
* `knotHost`: the host graph
* `knotC₁`: the first corner
* `knotC₂`: the second corner
* `knotC₃`: the third corner
* `knotC₄`: the fourth corner
* `knotChainA`: the chain carrying the first path
* `knotChainB`: the chain carrying the second path
* `knotEdgeOf`: the edge carrying a vertex of the model knot

## Main results

* `knotEdgeOf_meet_iff`: adjacency is sharing an end
* `branchVertices_knotHost`: the branch-vertices are the corners

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- The vertices of the host graph: `m + 1` vertices on the first chain and `n + 1` vertices on the
second chain. -/
abbrev KnotHost (m n : ℕ) := Fin (m + 1) ⊕ Fin (n + 1)

/-- Adjacency in the host graph: consecutive vertices on each chain, and the four pairs made of an
end of the first chain and an end of the second chain. -/
def KnotHostAdj (m n : ℕ) : KnotHost m n → KnotHost m n → Prop
  | .inl i, .inl j => i.val + 1 = j.val ∨ j.val + 1 = i.val
  | .inr i, .inr j => i.val + 1 = j.val ∨ j.val + 1 = i.val
  | .inl i, .inr j => (i.val = 0 ∨ i.val = m) ∧ (j.val = 0 ∨ j.val = n)
  | .inr j, .inl i => (i.val = 0 ∨ i.val = m) ∧ (j.val = 0 ∨ j.val = n)

/-- The host graph of the model knot. -/
@[expose] def knotHost (m n : ℕ) : SimpleGraph (KnotHost m n) where
  Adj := KnotHostAdj m n
  symm := by refine ⟨?_⟩; rintro (i | i) (j | j) h <;> dsimp [KnotHostAdj] at h ⊢ <;> omega
  loopless := by
    refine ⟨?_⟩
    rintro (i | i) <;> dsimp [KnotHostAdj] <;> omega

/-- Two vertices of the first chain are adjacent exactly when their indices differ by one. -/
@[simp] theorem knotHost_adj_inl_inl {m n : ℕ} (i j : Fin (m + 1)) :
    (knotHost m n).Adj (.inl i) (.inl j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val := Iff.rfl

/-- Two vertices of the second chain are adjacent exactly when their indices differ by one. -/
@[simp] theorem knotHost_adj_inr_inr {m n : ℕ} (i j : Fin (n + 1)) :
    (knotHost m n).Adj (.inr i) (.inr j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val := Iff.rfl

/-- A vertex of the first chain and a vertex of the second chain are adjacent exactly when both are
ends of their chains. -/
@[simp] theorem knotHost_adj_inl_inr {m n : ℕ} (i : Fin (m + 1)) (j : Fin (n + 1)) :
    (knotHost m n).Adj (.inl i) (.inr j) ↔ (i.val = 0 ∨ i.val = m) ∧ (j.val = 0 ∨ j.val = n) :=
  Iff.rfl

/-- A vertex of the second chain and a vertex of the first chain are adjacent exactly when both are
ends of their chains. -/
@[simp] theorem knotHost_adj_inr_inl {m n : ℕ} (i : Fin (m + 1)) (j : Fin (n + 1)) :
    (knotHost m n).Adj (.inr j) (.inl i) ↔ (i.val = 0 ∨ i.val = m) ∧ (j.val = 0 ∨ j.val = n) :=
  Iff.rfl

/-- The first corner `c₁` of the host graph, a branch-vertex. -/
@[expose] def knotC₁ (m n : ℕ) : KnotHost m n := .inl 0
/-- The second corner `c₂` of the host graph, a branch-vertex. -/
@[expose] def knotC₂ (m n : ℕ) : KnotHost m n := .inr 0
/-- The third corner `c₃` of the host graph, a branch-vertex. -/
@[expose] def knotC₃ (m n : ℕ) : KnotHost m n := .inl (Fin.last m)
/-- The fourth corner `c₄` of the host graph, a branch-vertex. -/
@[expose] def knotC₄ (m n : ℕ) : KnotHost m n := .inr (Fin.last n)

/-- The first chain, from `c₁` to `c₃`. It carries the first path of the knot. -/
@[expose] def knotChainA (m n : ℕ) : List (KnotHost m n) :=
    List.ofFn (Sum.inl : Fin (m + 1) → KnotHost m n)
/-- The second chain, from `c₂` to `c₄`. It carries the second path of the knot. -/
@[expose] def knotChainB (m n : ℕ) : List (KnotHost m n) :=
    List.ofFn (Sum.inr : Fin (n + 1) → KnotHost m n)

/-- The edge of the host graph that corresponds to a vertex of `knotGraph m n`. The `i`-th vertex of
each path is the `i`-th edge of its chain, and the antipath vertices `x₁, x₂, y₁, y₂` are the edges
`c₁c₂`, `c₄c₁`, `c₃c₄` and `c₂c₃`. -/
@[expose] def knotEdgeOf (m n : ℕ) : KnotVertex m n → Sym2 (KnotHost m n)
  | .inl i => s(.inl i.castSucc, .inl i.succ)
  | .inr (.inl j) => s(.inr j.castSucc, .inr j.succ)
  | .inr (.inr k) =>
      ![s(knotC₁ m n, knotC₂ m n), s(knotC₁ m n, knotC₄ m n), s(knotC₃ m n, knotC₄ m n), s(knotC₃ m
          n, knotC₂ m n)] k

/-- Two edges of a graph meet exactly when they share an end. -/
private theorem sym2_meet {α : Type*} (x y z t : α) :
    (∃ w, w ∈ s(x, y) ∧ w ∈ s(z, t)) ↔ (x = z ∨ x = t ∨ y = z ∨ y = t) := by
  constructor
  · rintro ⟨w, hw1, hw2⟩
    rw [Sym2.mem_iff] at hw1 hw2
    rcases hw1 with rfl | rfl <;> rcases hw2 with h | h <;> subst h <;> tauto
  · rintro (h | h | h | h)
    exacts [⟨x, by simp, by simp [h]⟩, ⟨x, by simp, by simp [h]⟩,
      ⟨y, by simp, by simp [h]⟩, ⟨y, by simp, by simp [h]⟩]

/-- For `m, n ≥ 1`, the image of every vertex under `knotEdgeOf` is an edge of the host graph. -/
theorem knotEdgeOf_mem_edgeSet {m n : ℕ} (u : KnotVertex m n) :
    knotEdgeOf m n u ∈ (knotHost m n).edgeSet := by
  rcases u with i | j | k
  · simp [knotEdgeOf, SimpleGraph.mem_edgeSet, Fin.val_succ]
  · simp [knotEdgeOf, SimpleGraph.mem_edgeSet, Fin.val_succ]
  · fin_cases k <;>
      simp [knotEdgeOf, SimpleGraph.mem_edgeSet, knotC₁, knotC₂, knotC₃, knotC₄, Fin.val_last]

/-- For `m, n ≥ 2`, the map `knotEdgeOf` is injective. -/
theorem knotEdgeOf_injective {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    Function.Injective (knotEdgeOf m n) := by
  have hm0 : (0 : ℕ) ≠ m := by omega
  have hn0 : (0 : ℕ) ≠ n := by omega
  rintro (i | j | k) (i' | j' | k') h <;>
    simp only [knotEdgeOf, knotC₁, knotC₂, knotC₃, knotC₄, Sym2.eq_iff,
      Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_false, or_false,
      Fin.ext_iff, Fin.val_succ, Fin.val_castSucc] at h ⊢ <;>
    first
      | omega
      | (fin_cases k <;> fin_cases k' <;>
          simp_all [Fin.ext_iff, hm0.symm, hn0.symm])
      | (fin_cases k <;> simp_all [Fin.ext_iff])
      | (fin_cases k' <;> simp_all [Fin.ext_iff])

/-- Every edge of the host graph is the image of some vertex under `knotEdgeOf`. -/
theorem knotEdgeOf_surjective {m n : ℕ} (e : Sym2 (KnotHost m n)) (he : e ∈ (knotHost m
    n).edgeSet) :
    ∃ u, knotEdgeOf m n u = e := by
  induction e using Sym2.ind with
  | _ a b =>
  rw [SimpleGraph.mem_edgeSet] at he
  rcases a with i | i <;> rcases b with j | j
  · rw [knotHost_adj_inl_inl] at he
    have hi := i.isLt
    have hj := j.isLt
    rcases he with h | h
    · exact ⟨Sum.inl ⟨i.val, by omega⟩, by
        simp only [knotEdgeOf, Sym2.eq_iff, Sum.inl.injEq, Fin.ext_iff, Fin.val_castSucc,
          Fin.val_succ, true_and]; omega⟩
    · exact ⟨Sum.inl ⟨j.val, by omega⟩, by
        simp only [knotEdgeOf, Sym2.eq_iff, Sum.inl.injEq, Fin.ext_iff, Fin.val_castSucc,
          Fin.val_succ, true_and]; omega⟩
  · rw [knotHost_adj_inl_inr] at he
    obtain ⟨hi | hi, hj | hj⟩ := he
    · exact ⟨knotCross 0, by
        simp only [knotEdgeOf, knotCross, knotC₁, knotC₂, Matrix.cons_val_zero, Sym2.eq_iff,
            Sum.inl.injEq,
          Sum.inr.injEq, Fin.ext_iff, Fin.val_zero, reduceCtorEq, and_false, or_false]
        omega⟩
    · exact ⟨knotCross 1, by
        simp only [knotEdgeOf, knotCross, knotC₁, knotC₄, Matrix.cons_val_one, Matrix.cons_val_zero,
          Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq, Fin.ext_iff,
          Fin.val_zero, Fin.val_last, reduceCtorEq, and_false, or_false]
        omega⟩
    · exact ⟨knotCross 3, by
        simp only [knotEdgeOf, knotCross, knotC₃, knotC₂, Sym2.eq_iff, Sum.inl.injEq,
          Sum.inr.injEq, Fin.ext_iff, Fin.val_zero, Fin.val_last, reduceCtorEq, and_false,
          or_false, Matrix.cons_val_three, Matrix.head_cons,
          Matrix.tail_cons]
        omega⟩
    · exact ⟨knotCross 2, by
        simp only [knotEdgeOf, knotCross, knotC₃, knotC₄, Sym2.eq_iff, Sum.inl.injEq,
          Sum.inr.injEq, Fin.ext_iff, Fin.val_last, reduceCtorEq, and_false,
          or_false, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        omega⟩
  · rw [knotHost_adj_inr_inl] at he
    obtain ⟨hj | hj, hi | hi⟩ := he
    · refine ⟨knotCross 0, ?_⟩
      rw [Sym2.eq_swap]
      simp only [knotEdgeOf, knotCross, knotC₁, knotC₂, Matrix.cons_val_zero, Sym2.eq_iff,
          Sum.inl.injEq,
        Sum.inr.injEq, Fin.ext_iff, Fin.val_zero, reduceCtorEq, and_false, or_false]
      omega
    · refine ⟨knotCross 1, ?_⟩
      rw [Sym2.eq_swap]
      simp only [knotEdgeOf, knotCross, knotC₁, knotC₄, Matrix.cons_val_one, Matrix.cons_val_zero,
        Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq, Fin.ext_iff,
        Fin.val_zero, Fin.val_last, reduceCtorEq, and_false, or_false]
      omega
    · refine ⟨knotCross 3, ?_⟩
      rw [Sym2.eq_swap]
      simp only [knotEdgeOf, knotCross, knotC₃, knotC₂, Sym2.eq_iff, Sum.inl.injEq,
        Sum.inr.injEq, Fin.ext_iff, Fin.val_zero, Fin.val_last, reduceCtorEq, and_false,
        or_false, Matrix.cons_val_three, Matrix.head_cons,
        Matrix.tail_cons]
      omega
    · refine ⟨knotCross 2, ?_⟩
      rw [Sym2.eq_swap]
      simp only [knotEdgeOf, knotCross, knotC₃, knotC₄, Sym2.eq_iff, Sum.inl.injEq,
        Sum.inr.injEq, Fin.ext_iff, Fin.val_last, reduceCtorEq, and_false,
        or_false, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      omega
  · rw [knotHost_adj_inr_inr] at he
    have hi := i.isLt
    have hj := j.isLt
    rcases he with h | h
    · exact ⟨Sum.inr (Sum.inl ⟨i.val, by omega⟩), by
        simp only [knotEdgeOf, Sym2.eq_iff, Sum.inr.injEq, Fin.ext_iff, Fin.val_castSucc,
          Fin.val_succ, true_and]; omega⟩
    · exact ⟨Sum.inr (Sum.inl ⟨j.val, by omega⟩), by
        simp only [knotEdgeOf, Sym2.eq_iff, Sum.inr.injEq, Fin.ext_iff, Fin.val_castSucc,
          Fin.val_succ, true_and]; omega⟩

/-- Sharing an end between two unordered pairs is symmetric. -/
private theorem meet_comm {α : Type*} (e f : Sym2 α) :
    (∃ w, w ∈ e ∧ w ∈ f) ↔ (∃ w, w ∈ f ∧ w ∈ e) := by
  constructor <;> rintro ⟨w, h1, h2⟩ <;> exact ⟨w, h2, h1⟩

/-- A chain-A edge meets a cross edge exactly at the corresponding end of chain A. -/
private theorem meet_inl_cross {m n : ℕ} (i : Fin m) (k : Fin 4) :
    (∃ w, w ∈ knotEdgeOf m n (Sum.inl i) ∧ w ∈ knotEdgeOf m n (knotCross k)) ↔
      ((i : ℕ) = 0 ∧ (k : ℕ) < 2) ∨ ((i : ℕ) + 1 = m ∧ 2 ≤ (k : ℕ)) := by
  have hi : (i : ℕ) ≠ m := i.isLt.ne
  fin_cases k <;>
    simp [knotEdgeOf, knotCross, knotC₁, knotC₂, knotC₃, knotC₄, Fin.ext_iff, hi]

/-- A chain-B edge meets a cross edge exactly at the corresponding end of chain B. -/
private theorem meet_inr_cross {m n : ℕ} (j : Fin n) (k : Fin 4) :
    (∃ w, w ∈ knotEdgeOf m n (Sum.inr (Sum.inl j)) ∧ w ∈ knotEdgeOf m n (knotCross k)) ↔
      ((j : ℕ) = 0 ∧ ((k : ℕ) = 0 ∨ (k : ℕ) = 3)) ∨
        ((j : ℕ) + 1 = n ∧ ((k : ℕ) = 1 ∨ (k : ℕ) = 2)) := by
  have hj : (j : ℕ) ≠ n := j.isLt.ne
  fin_cases k <;>
    simp [knotEdgeOf, knotCross, knotC₁, knotC₂, knotC₃, knotC₄, Fin.ext_iff, hj]

/-- Two distinct cross edges meet exactly when their indices have different parities. -/
private theorem meet_cross_cross {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (k k' : Fin 4) (hk : k ≠ k') :
    (∃ w, w ∈ knotEdgeOf m n (knotCross k) ∧ w ∈ knotEdgeOf m n (knotCross k')) ↔
      (k : ℕ) % 2 ≠ (k' : ℕ) % 2 := by
  have hm0 : (0 : ℕ) ≠ m := by omega
  have hn0 : (0 : ℕ) ≠ n := by omega
  fin_cases k <;> fin_cases k' <;>
    simp_all [knotEdgeOf, knotCross, knotC₁, knotC₂, knotC₃, knotC₄, Fin.ext_iff,
      hm0.symm, hn0.symm]

/-- Adjacency in `knotGraph m n` is given by `KnotAdj m n`. -/
private theorem graph_adj_def (m n : ℕ) (u v : KnotVertex m n) :
    (knotGraph m n).Adj u v ↔ KnotAdj m n u v := Iff.rfl

/-- For `m, n ≥ 2`, two vertices of `knotGraph m n` are adjacent exactly when their edges in the
host graph are distinct and share an end. -/
theorem knotEdgeOf_meet_iff {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (u v : KnotVertex m n) :
    (u ≠ v ∧ ∃ w, w ∈ knotEdgeOf m n u ∧ w ∈ knotEdgeOf m n v) ↔ (knotGraph m n).Adj u v := by
  rw [graph_adj_def]
  rcases u with i | j | k <;> rcases v with i' | j' | k'
  · have hi := i.isLt
    have hi' := i'.isLt
    simp only [knotEdgeOf, sym2_meet, KnotAdj, ne_eq, Sum.inl.injEq, Fin.ext_iff, Fin.val_castSucc,
      Fin.val_succ]
    omega
  · simp only [knotEdgeOf, sym2_meet, KnotAdj, reduceCtorEq, or_self, and_false]
  · constructor
    · rintro ⟨-, h⟩
      exact (meet_inl_cross i k').mp h
    · intro h
      exact ⟨by simp, (meet_inl_cross i k').mpr h⟩
  · simp only [knotEdgeOf, sym2_meet, KnotAdj, reduceCtorEq, or_self, and_false]
  · have hj := j.isLt
    have hj' := j'.isLt
    simp only [knotEdgeOf, sym2_meet, KnotAdj, ne_eq, Sum.inr.injEq, Sum.inl.injEq, Fin.ext_iff,
      Fin.val_castSucc, Fin.val_succ]
    omega
  · constructor
    · rintro ⟨-, h⟩
      exact (meet_inr_cross j k').mp h
    · intro h
      exact ⟨by simp, (meet_inr_cross j k').mpr h⟩
  · constructor
    · rintro ⟨-, h⟩
      exact (meet_inl_cross i' k).mp ((meet_comm _ _).mp h)
    · intro h
      exact ⟨by simp, (meet_comm _ _).mpr ((meet_inl_cross i' k).mpr h)⟩
  · constructor
    · rintro ⟨-, h⟩
      exact (meet_inr_cross j' k).mp ((meet_comm _ _).mp h)
    · intro h
      exact ⟨by simp, (meet_comm _ _).mpr ((meet_inr_cross j' k).mpr h)⟩
  · constructor
    · rintro ⟨hne, h⟩
      have hk : k ≠ k' := fun hkk => hne (by rw [hkk])
      exact (meet_cross_cross hm hn k k' hk).mp h
    · intro h
      have hk : k ≠ k' := fun hkk => h (by rw [hkk])
      exact ⟨by simpa [Sum.inr.injEq] using hk, (meet_cross_cross hm hn k k' hk).mpr h⟩

/-! ### Degrees: the four corners of the four-cycle are the branch-vertices -/

/-- Three pairwise distinct elements form a set of cardinality at least `3`. -/
private theorem three_le_ncard_triple {α : Type*} {a b c : α} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : 3 ≤ ({a, b, c} : Set α).ncard := by
  have h1 : ({b, c} : Set α).ncard = 2 := Set.ncard_pair hbc
  have h2 : a ∉ ({b, c} : Set α) := by simp [hab, hac]
  rw [Set.ncard_insert_of_notMem h2 (Set.toFinite _), h1]

/-- A subset of a two-element set has cardinality at most `2`. -/
private theorem ncard_le_two_of_subset {α : Type*} [Finite α] {s : Set α} {a b : α}
    (h : s ⊆ ({a, b} : Set α)) : s.ncard ≤ 2 := by
  refine le_trans (Set.ncard_le_ncard h (Set.toFinite _)) ?_
  exact le_trans (Set.ncard_insert_le _ _) (by simp)

/-- A set containing three pairwise distinct elements has cardinality at least `3`. -/
private theorem three_le_ncard_of_subset {α : Type*} [Finite α] {s : Set α} {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (h : ({a, b, c} : Set α) ⊆ s) :
    3 ≤ s.ncard :=
  le_trans (three_le_ncard_triple hab hac hbc) (Set.ncard_le_ncard h (Set.toFinite _))

/-- For `m, n ≥ 2`, the branch-vertices of the host graph are its four corners. -/
theorem branchVertices_knotHost {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    branchVertices (knotHost m n) = ({knotC₁ m n, knotC₂ m n, knotC₃ m n, knotC₄ m n} : Set
        (KnotHost m n)) := by
  have hml : ((Fin.last m : Fin (m + 1)) : ℕ) = m := rfl
  have hnl : ((Fin.last n : Fin (n + 1)) : ℕ) = n := rfl
  ext w
  simp only [mem_branchVertices_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
    knotC₁, knotC₂, knotC₃, knotC₄]
  constructor
  · intro hw
    by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2, h3, h4⟩ := hcon
    have hle : ((knotHost m n).neighborSet w).ncard ≤ 2 := by
      rcases w with i | i
      · have hi0 : i.val ≠ 0 := by
          intro h; exact h1 (congrArg Sum.inl (Fin.ext (by simpa using h)))
        have him : i.val ≠ m := by
          intro h; exact h3 (congrArg Sum.inl (Fin.ext (by simp [h])))
        have hi := i.isLt
        refine ncard_le_two_of_subset (a := Sum.inl ⟨i.val - 1, by omega⟩)
          (b := Sum.inl ⟨i.val + 1, by omega⟩) ?_
        rintro (u | u) hu
        · simp only [SimpleGraph.mem_neighborSet, knotHost_adj_inl_inl] at hu
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sum.inl.injEq, Fin.ext_iff]
          omega
        · simp only [SimpleGraph.mem_neighborSet, knotHost_adj_inl_inr] at hu
          omega
      · have hi0 : i.val ≠ 0 := by
          intro h; exact h2 (congrArg Sum.inr (Fin.ext (by simpa using h)))
        have him : i.val ≠ n := by
          intro h; exact h4 (congrArg Sum.inr (Fin.ext (by simp [h])))
        have hi := i.isLt
        refine ncard_le_two_of_subset (a := Sum.inr ⟨i.val - 1, by omega⟩)
          (b := Sum.inr ⟨i.val + 1, by omega⟩) ?_
        rintro (u | u) hu
        · simp only [SimpleGraph.mem_neighborSet, knotHost_adj_inr_inl] at hu
          omega
        · simp only [SimpleGraph.mem_neighborSet, knotHost_adj_inr_inr] at hu
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sum.inr.injEq, Fin.ext_iff]
          omega
    omega
  · have key : ∀ (a b c w : KnotHost m n), a ≠ b → a ≠ c → b ≠ c →
        (knotHost m n).Adj w a → (knotHost m n).Adj w b → (knotHost m n).Adj w c →
        3 ≤ ((knotHost m n).neighborSet w).ncard := by
      intro a b c w hab hac hbc ha hb hc
      refine three_le_ncard_of_subset hab hac hbc ?_
      rintro x hx
      rcases hx with rfl | rfl | rfl
      exacts [ha, hb, hc]
    rintro (rfl | rfl | rfl | rfl)
    · refine key (Sum.inl ⟨1, by omega⟩) (Sum.inr 0) (Sum.inr (Fin.last n)) _
        (by simp) (by simp) ?_ (by simp) (by simp) (by simp)
      simp only [ne_eq, Sum.inr.injEq, Fin.ext_iff, Fin.val_zero, hnl]
      omega
    · refine key (Sum.inr ⟨1, by omega⟩) (Sum.inl 0) (Sum.inl (Fin.last m)) _
        (by simp) (by simp) ?_ (by simp) (by simp) (by simp)
      simp only [ne_eq, Sum.inl.injEq, Fin.ext_iff, Fin.val_zero, hml]
      omega
    · refine key (Sum.inl ⟨m - 1, by omega⟩) (Sum.inr 0) (Sum.inr (Fin.last n)) _
        (by simp) (by simp) ?_ (by simp only [knotHost_adj_inl_inl, Fin.val_last]; omega)
        (by simp) (by simp)
      simp only [ne_eq, Sum.inr.injEq, Fin.ext_iff, Fin.val_zero, hnl]
      omega
    · refine key (Sum.inr ⟨n - 1, by omega⟩) (Sum.inl 0) (Sum.inl (Fin.last m)) _
        (by simp) (by simp) ?_ (by simp only [knotHost_adj_inr_inr, Fin.val_last]; omega)
        (by simp) (by simp)
      simp only [ne_eq, Sum.inl.injEq, Fin.ext_iff, Fin.val_zero, hml]
      omega

end PaperLib.PerfectGraph
