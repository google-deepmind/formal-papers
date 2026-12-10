/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Knot.FromTwist
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Edges at the ends of knots and rungs

This file collects small facts used in the proof of the connected set theorem for striations. Some
restate the conditions in the definition of a knot with the ends in another order, or read them the
other way round. For example, if the only edges between a path `P` and the ends `c, c'` of an
antipath are `ac` and `a'c'`, then `a` is the only vertex of `P` adjacent to `c`. Others describe
how the ends `a` and `b` of a rung see an antistrip that is parallel or co-parallel to the strip.
Both ends see every vertex of the middle set, no vertex of the end sets sees both, and every vertex
of the antistrip sees one of them. On each antirung there is a vertex adjacent to `a` and to no
other vertex of the rung, and one adjacent to `b` and to no other vertex of the rung.

## Main results

* `adj_pattern_of_parallel_or_coParallel`: how rung ends see an antistrip
* `exists_rung_end_private_neighbours_on_antirung`: private neighbours on an antirung

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- If `l'` is `l` or its reverse, then a vertex lies on `l'` exactly when it lies on `l`. -/
theorem mem_iff_mem_of_eq_or_reverse {l l' : List V} (h : l' = l ∨ l' = l.reverse) (v : V) :
    v ∈ l' ↔ v ∈ l := by
  rcases h with rfl | rfl
  · exact Iff.rfl
  · exact List.mem_reverse

omit [Fintype V] [DecidableEq V] in
/-- Every strip has a rung. -/
theorem IsStrip.exists_sRung {G : SimpleGraph V} {R : Set V × Set V × Set V}
    (h : IsStrip G R) : ∃ p : List V, IsSRung G R p := by
  obtain ⟨A, C, B⟩ := R
  obtain ⟨-, -, -, ⟨a, ha⟩, -, hcov⟩ := h
  obtain ⟨p, hp, -⟩ := hcov a (Set.mem_union_left _ (Set.mem_union_left _ ha))
  exact ⟨p, hp⟩

omit [Fintype V] [DecidableEq V] in
/-- Every vertex of a strip lies on some rung. -/
theorem IsStrip.exists_sRung_mem {G : SimpleGraph V} {Sx : Set V × Set V × Set V}
    (h : IsStrip G Sx) {v : V} (hv : v ∈ stripVertices Sx) :
    ∃ p : List V, IsSRung G Sx p ∧ v ∈ p := by
  obtain ⟨A, C, B⟩ := Sx
  obtain ⟨-, -, -, -, -, hcov⟩ := h
  exact hcov v hv

omit [Fintype V] [DecidableEq V] in
/-- The two ends of a path are determined by the list. -/
theorem end_eq_of_same_path {G : SimpleGraph V} {p : List V} {a b c d : V}
    (h : IsPathFrom G p a b) (h' : IsPathFrom G p c d) : a = c ∧ b = d :=
  ⟨Option.some.inj (h.2.1.symm.trans h'.2.1), Option.some.inj (h.2.2.symm.trans h'.2.2)⟩

omit [Fintype V] [DecidableEq V] in
/-- Suppose the only edges between the path `P` and the vertices `c ≠ c'` are `ac` and `a'c'`. Then
no vertex of `P` other than `a` is adjacent to `c`. -/
theorem not_adj_of_knotEdges {G : SimpleGraph V} {P : List V} {a a' c c' : V} (hcc : c ≠ c')
    (E : ∀ u ∈ P, ∀ w ∈ ({c, c'} : Set V),
      (G.Adj u w ↔ ((u = a ∧ w = c) ∨ (u = a' ∧ w = c')))) :
    ∀ u ∈ P, u ≠ a → ¬ G.Adj u c := by
  intro u hu hua hadj
  rcases (E u hu c (Set.mem_insert _ _)).mp hadj with ⟨h1, -⟩ | ⟨-, h2⟩
  · exact hua h1
  · exact hcc h2

omit [DecidableEq V] [Fintype V] in
/-- Suppose the only edges between the path `P` and the vertices `c ≠ c'` are `ac` and `a'c'`. The
same statement holds with `a, a'` exchanged and `c, c'` exchanged. -/
theorem knotEdges_swap {G : SimpleGraph V} {P : List V} {a a' c c' : V}
    (E : ∀ u ∈ P, ∀ w ∈ ({c, c'} : Set V),
      (G.Adj u w ↔ ((u = a ∧ w = c) ∨ (u = a' ∧ w = c')))) :
    ∀ u ∈ P, ∀ w ∈ ({c', c} : Set V),
      (G.Adj u w ↔ ((u = a' ∧ w = c') ∨ (u = a ∧ w = c))) := by
  classical
  intro u hu w hw
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
  have h := E u hu w (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)
  tauto

omit [DecidableEq V] [Fintype V] in
/-- Suppose the only vertex of `Q` not adjacent to `a` is `x'`, and the only vertex of `Q` not
adjacent to `a'` is `x`. The same statement holds with `a, a'` exchanged and `x, x'` exchanged. -/
theorem knotNonadj_swap_ends {G : SimpleGraph V} {Q : List V} {a a' x x' : V}
    (N : ∀ u ∈ Q, ∀ w ∈ ({a, a'} : Set V),
      (¬ G.Adj u w ↔ ((w = a ∧ u = x') ∨ (w = a' ∧ u = x)))) :
    ∀ u ∈ Q, ∀ w ∈ ({a', a} : Set V),
      (¬ G.Adj u w ↔ ((w = a' ∧ u = x) ∨ (w = a ∧ u = x'))) := by
  classical
  intro u hu w hw
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
  have h := N u hu w (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)
  tauto

omit [Fintype V] [DecidableEq V] in
/-- Suppose the only vertex of `Q` not adjacent to `a` is `x'`, and the only vertex of `Q` not
adjacent to `a'` is `x`. If `a ≠ a'`, `x ≠ x'` and `x` lies on `Q`, then `x` is adjacent to `a`. -/
theorem adj_end_of_knotNonadj {G : SimpleGraph V} {Q : List V} {a a' x x' : V}
    (haa : a ≠ a') (hxx : x ≠ x') (hxQ : x ∈ Q)
    (N : ∀ u ∈ Q, ∀ w ∈ ({a, a'} : Set V),
      (¬ G.Adj u w ↔ ((w = a ∧ u = x') ∨ (w = a' ∧ u = x)))) :
    G.Adj x a := by
  by_contra h
  rcases (N x hxQ a (Set.mem_insert _ _)).mp h with ⟨-, h2⟩ | ⟨h1, -⟩
  · exact hxx h2
  · exact haa h1

omit [Fintype V] [DecidableEq V] in
/-- Suppose the only vertex of `Q` not adjacent to `a` is `x'`, and the only vertex of `Q` not
adjacent to `a'` is `x`. If `a ≠ a'` and `x ≠ x'`, then every vertex of `Q` is adjacent to `a` or to
`a'`. -/
theorem adj_or_adj_end_of_knotNonadj {G : SimpleGraph V} {Q : List V} {a a' x x' : V}
    (haa : a ≠ a') (hxx : x ≠ x')
    (N : ∀ u ∈ Q, ∀ w ∈ ({a, a'} : Set V),
      (¬ G.Adj u w ↔ ((w = a ∧ u = x') ∨ (w = a' ∧ u = x)))) :
    ∀ u ∈ Q, G.Adj u a ∨ G.Adj u a' := by
  intro u hu
  by_contra h
  rw [not_or] at h
  obtain ⟨h1, h2⟩ := h
  rcases (N u hu a (Set.mem_insert _ _)).mp h1 with ⟨-, e1⟩ | ⟨e1, -⟩
  · rcases (N u hu a' (Set.mem_insert_of_mem _ rfl)).mp h2 with ⟨e2, -⟩ | ⟨-, e2⟩
    · exact haa e2.symm
    · exact hxx (e2.symm.trans e1)
  · exact haa e1

omit [DecidableEq V] [Fintype V] in
/-- If a rung of the strip `(A, C, B)` runs from `a` to `b`, then `a ∈ A` and `b ∈ B`. -/
theorem mem_ends_of_isSRung [Finite V] {G : SimpleGraph V} {Sx : Set V × Set V × Set V} {p : List V}
    {a b : V}
    (h : IsSRung G Sx p) (hab : IsPathFrom G p a b) : a ∈ Sx.1 ∧ b ∈ Sx.2.2 := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨A, C, B⟩ := Sx
  obtain ⟨a', b', hpath, haA, hbB, -, -, -⟩ := h
  obtain ⟨rfl, rfl⟩ := end_eq_of_same_path hpath hab
  exact ⟨haA, hbB⟩

omit [Fintype V] [DecidableEq V] in
/-- Let the strip `(A, C, B)` be parallel or co-parallel to the antistrip `T`, and let `a ∈ A` and
`b ∈ B`. Then every vertex of `T` is adjacent to `a` or to `b`. -/
theorem adj_or_adj_of_parallel_or_coParallel {G : SimpleGraph V} {Sx Tx : Set V × Set V × Set V} {a
    b : V}
    (hpar : ParallelStripAntistrip G Sx Tx ∨ CoParallel G Sx Tx)
    (haA : a ∈ Sx.1) (hbB : b ∈ Sx.2.2) :
    ∀ w ∈ stripVertices Tx, G.Adj a w ∨ G.Adj b w := by
  obtain ⟨A, C, B⟩ := Sx
  obtain ⟨X, Z, Y⟩ := Tx
  simp only at haA hbB
  intro w hw
  have hw' : w ∈ X ∨ w ∈ Y ∨ w ∈ Z := by
    rcases hw with (h | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  rcases hpar with ⟨⟨hA, hB⟩, -⟩ | hco
  · rcases hw' with h | h | h
    · exact Or.inl (hA haA (Or.inl h))
    · exact Or.inr (hB hbB (Or.inl h))
    · exact Or.inl (hA haA (Or.inr h))
  · obtain ⟨⟨hA, hB⟩, -⟩ := hco
    rcases hw' with h | h | h
    · exact Or.inr (hB hbB (Or.inl h))
    · exact Or.inl (hA haA (Or.inl h))
    · exact Or.inl (hA haA (Or.inr h))

omit [Fintype V] [DecidableEq V] in
/-- Let the strip `(A, C, B)` be parallel or co-parallel to the antistrip `T`, and let `a ∈ A` and
`b ∈ B`. Then every antirung of `T` has a vertex adjacent to `a` and not to `b`, and a vertex
adjacent to `b` and not to `a`. -/
theorem exists_separating_pair_on_antirung {G : SimpleGraph V} {Sx Tx : Set V × Set V × Set V} {q :
    List V} {a b : V}
    (hpar : ParallelStripAntistrip G Sx Tx ∨ CoParallel G Sx Tx)
    (haA : a ∈ Sx.1) (hbB : b ∈ Sx.2.2) (hq : IsSRung Gᶜ Tx q) :
    ∃ z ∈ q, ∃ z' ∈ q, G.Adj a z ∧ ¬ G.Adj b z ∧ G.Adj b z' ∧ ¬ G.Adj a z' := by
  obtain ⟨A, C, B⟩ := Sx
  obtain ⟨X, Z, Y⟩ := Tx
  simp only at haA hbB
  obtain ⟨x, y, hpath, hxX, hyY, -, -, -⟩ := hq
  obtain ⟨hxq, hyq⟩ := isPathFrom_ends_mem hpath
  rcases hpar with ⟨⟨hA, hB⟩, hAX, hAY⟩ | hco
  · exact ⟨x, hxq, y, hyq, hA haA (Or.inl hxX),
      fun h => hAX hxX (Or.inl hbB) h.symm,
      hB hbB (Or.inl hyY), fun h => hAY hyY (Or.inl haA) h.symm⟩
  · obtain ⟨⟨hA, hB⟩, hAX, hAY⟩ := hco
    exact ⟨y, hyq, x, hxq, hA haA (Or.inl hyY),
      fun h => hAX hyY (Or.inl hbB) h.symm,
      hB hbB (Or.inl hxX), fun h => hAY hxX (Or.inl haA) h.symm⟩

omit [DecidableEq V] [Fintype V] in
/-- Let the strip `S` be parallel or co-parallel to the antistrip `T`, let `p` be a rung of `S` from
`a` to `b`, and let `q` be an antirung of `T`. Then `q` has a vertex adjacent to `a` and to no other
vertex of `p`, and a vertex adjacent to `b` and to no other vertex of `p`. -/
theorem exists_rung_end_private_neighbours_on_antirung [Finite V] {G : SimpleGraph V} {Sx Tx : Set
    V × Set V × Set V} {p q : List V}
    {a b : V} (hpar : ParallelStripAntistrip G Sx Tx ∨ CoParallel G Sx Tx)
    (hp : IsSRung G Sx p) (hpab : IsPathFrom G p a b) (hq : IsSRung Gᶜ Tx q) :
    ∃ z ∈ q, ∃ z' ∈ q,
      (G.Adj a z ∧ ∀ v ∈ p, v ≠ a → ¬ G.Adj v z) ∧
      (G.Adj b z' ∧ ∀ v ∈ p, v ≠ b → ¬ G.Adj v z') := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨A, C, B⟩ := Sx
  obtain ⟨X, Z, Y⟩ := Tx
  obtain ⟨a2, b2, hpath2, haA0, hbB0, htri0⟩ := isSRung_trichotomy hp
  obtain ⟨f1, f2⟩ := end_eq_of_same_path hpath2 hpab
  have haA : a ∈ A := f1 ▸ haA0
  have hbB : b ∈ B := f2 ▸ hbB0
  obtain ⟨x, y, hqpath, hxX, hyY, -, -, -⟩ := hq
  obtain ⟨hxq, hyq⟩ := isPathFrom_ends_mem hqpath
  have htri' : ∀ v ∈ p, v = a ∨ v = b ∨ v ∈ C := by
    intro v hv
    have h := htri0 v hv
    rw [f1, f2] at h
    exact h
  rcases hpar with ⟨⟨hA, hB⟩, hAX, hAY⟩ | hco
  · refine ⟨x, hxq, y, hyq, ⟨hA haA (Or.inl hxX), ?_⟩,
      ⟨hB hbB (Or.inl hyY), ?_⟩⟩
    · intro v hv hva hadj
      rcases htri' v hv with h | h | h
      · exact hva h
      · exact hAX hxX (Or.inl (h ▸ hbB)) hadj.symm
      · exact hAX hxX (Or.inr h) hadj.symm
    · intro v hv hvb hadj
      rcases htri' v hv with h | h | h
      · exact hAY hyY (Or.inl (h ▸ haA)) hadj.symm
      · exact hvb h
      · exact hAY hyY (Or.inr h) hadj.symm
  · obtain ⟨⟨hA, hB⟩, hAX, hAY⟩ := hco
    refine ⟨y, hyq, x, hxq, ⟨hA haA (Or.inl hyY), ?_⟩,
      ⟨hB hbB (Or.inl hxX), ?_⟩⟩
    · intro v hv hva hadj
      rcases htri' v hv with h | h | h
      · exact hva h
      · exact hAX hyY (Or.inl (h ▸ hbB)) hadj.symm
      · exact hAX hyY (Or.inr h) hadj.symm
    · intro v hv hvb hadj
      rcases htri' v hv with h | h | h
      · exact hAY hxX (Or.inl (h ▸ haA)) hadj.symm
      · exact hvb h
      · exact hAY hxX (Or.inr h) hadj.symm

omit [Fintype V] [DecidableEq V] in
/-- The two end sets of a strip are disjoint. -/
theorem strip_ends_disjoint {G : SimpleGraph V} {Sx : Set V × Set V × Set V}
    (h : IsStrip G Sx) : Disjoint Sx.1 Sx.2.2 := by
  obtain ⟨A, C, B⟩ := Sx
  exact h.1

omit [Fintype V] [DecidableEq V] in
/-- Let the strip `(A, C, B)` be parallel or co-parallel to the antistrip `(X, Z, Y)`, and let `a ∈
A` and `b ∈ B`. Then `a` and `b` are both adjacent to every vertex of `Z`, and no vertex of `X ∪ Y`
is adjacent to both. -/
theorem adj_pattern_of_parallel_or_coParallel {G : SimpleGraph V} {Sx Tx : Set V × Set V × Set V}
    {a b : V}
    (hpar : ParallelStripAntistrip G Sx Tx ∨ CoParallel G Sx Tx)
    (haA : a ∈ Sx.1) (hbB : b ∈ Sx.2.2) :
    (∀ z ∈ Tx.2.1, G.Adj a z ∧ G.Adj b z) ∧
    (∀ z ∈ Tx.1 ∪ Tx.2.2, ¬ (G.Adj a z ∧ G.Adj b z)) := by
  obtain ⟨A, C, B⟩ := Sx
  obtain ⟨X, Z, Y⟩ := Tx
  simp only at haA hbB ⊢
  rcases hpar with ⟨⟨hA, hB⟩, hAX, hAY⟩ | hco
  · refine ⟨fun z hz => ⟨hA haA (Or.inr hz), hB hbB (Or.inr hz)⟩, ?_⟩
    rintro z (hz | hz) ⟨h1, h2⟩
    · exact hAX hz (Or.inl hbB) h2.symm
    · exact hAY hz (Or.inl haA) h1.symm
  · obtain ⟨⟨hA, hB⟩, hAX, hAY⟩ := hco
    refine ⟨fun z hz => ⟨hA haA (Or.inr hz), hB hbB (Or.inr hz)⟩, ?_⟩
    rintro z (hz | hz) ⟨h1, h2⟩
    · exact hAY hz (Or.inl haA) h1.symm
    · exact hAX hz (Or.inl hbB) h2.symm

end PaperLib.PerfectGraph
