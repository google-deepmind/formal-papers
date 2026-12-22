/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Connectivity.Block
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.CutVertex

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.FinCases

/-!
# Cycle Splitting and Block Subpath Properties in Simple Graphs

This module develops combinatorial vertex-list cycle splitting along a subpath and universal
block-subpath properties in arbitrary simple graphs, under standard Lean axioms and without any
finiteness or embedding assumptions.

## Main definitions

* `PaperLib.SimpleGraph.IsAdjChain`: predicate asserting that consecutive vertices of a list are
  adjacent in `G`.
* `PaperLib.SimpleGraph.IsSimpleCycle`: predicate for a duplicate-free vertex list of length
  at least `3` with cyclic adjacencies in `G`.
* `PaperLib.SimpleGraph.cycleEdgeSet`: unordered edge set of consecutive cyclic pairs along a
  vertex list.
* `PaperLib.SimpleGraph.walkOfAdjChain`: canonical walk induced by a nonempty adjacency chain.

## Main results

* `PaperLib.SimpleGraph.cycle_edge_neighbors`: any cycle edge incident to `C[i]` joins it to its
  cyclic successor or predecessor.
* `PaperLib.SimpleGraph.cycle_split_of_subpath`: aligns a simple subpath `L` along a rotation or
  reversal of a simple cycle list `C`, splitting `C` into internally disjoint and edge-disjoint
  simple paths `pTop` and `pBot`.
* `PaperLib.SimpleGraph.no_external_path_of_isBlock`: no simple path of length `≥ 2` between two
  vertices of a block `B` has all internal vertices outside `B`.
* `PaperLib.SimpleGraph.adj_mem_block_of_not_isCutVertex`: every neighbor of a non-cut vertex in a
  block `B` also belongs to `B`.
* `PaperLib.SimpleGraph.exists_subpath_outside`: any simple path between two vertices of `B` that
  visits a vertex outside `B` contains a simple subpath of length `≥ 2` with endpoints in `B` and
  all internal vertices outside `B`.

## References

* R. Diestel, *Graph Theory*, 6th ed., Graduate Texts in Mathematics 173, Springer, 2025,
  Section 3.1, DOI `10.1007/978-3-662-70107-2`.
* H. Whitney, *Non-separable and planar graphs*, Trans. Amer. Math. Soc. 34 (1932), 339–362,
  DOI `10.1090/s0002-9947-1932-1501641-2`.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

section CycleLists

variable {V : Type*}

/-- A list of vertices forming consecutive edges in `G`. -/
@[expose]
def IsAdjChain (G : SimpleGraph V) (L : List V) : Prop :=
  ∀ (i : ℕ) (hi : i + 1 < L.length), G.Adj L[i] L[i + 1]

/-- A simple cycle in `G`, represented as a nodup vertex list of length at least `3` with cyclic
adjacencies. -/
@[expose]
def IsSimpleCycle (G : SimpleGraph V) (C : List V) : Prop :=
  C.Nodup ∧ 3 ≤ C.length ∧
    ∀ (i : ℕ) (hi : i < C.length),
      G.Adj C[i] (C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)))

/-- The set of undirected edges appearing consecutively (cyclically) around `C`. -/
@[expose]
def cycleEdgeSet (C : List V) : Set (Sym2 V) :=
  {e | ∃ (i : ℕ) (hi : i < C.length),
    e = s(C[i], C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)))}

/-- Convert a nonempty adjacency chain into a walk with the exact same vertex support. -/
@[expose]
def walkOfAdjChain {G : SimpleGraph V} :
    ∀ (L : List V) (hL : L ≠ []) (_ : IsAdjChain G L), G.Walk (L.head hL) (L.getLast hL)
  | [], hL, _ => (hL rfl).elim
  | [_], _, _ => Walk.nil
  | a :: b :: t, _, hch =>
    Walk.cons (show G.Adj a b from hch 0 (by simp))
      (walkOfAdjChain (b :: t) (List.cons_ne_nil _ _) fun i hi ↦ by
        have hi' : i + 1 + 1 < (a :: b :: t).length := by
          simp only [List.length_cons] at hi ⊢; omega
        have h := hch (i + 1) hi'
        simpa only [List.getElem_cons_succ] using h)

private lemma list_getElem_eq {α : Type*} {L : List α} {i j : ℕ}
    (hi : i < L.length) (hj : j < L.length) (h : i = j) : L[i]'hi = L[j]'hj := by
  subst h; rfl

private lemma isPath_copy {G : SimpleGraph V} {u v u' v' : V} {p : G.Walk u v}
    (hp : p.IsPath) (hu : u = u') (hv : v = v') : (p.copy hu hv).IsPath := by
  rw [Walk.isPath_def, Walk.support_copy]
  exact hp.support_nodup

private lemma reverse_rotate_eq (L : List V) (k : ℕ) :
    (L.rotate k).reverse = L.reverse.rotate ((L.length - k % L.length) % L.length) := by
  by_cases h0 : L.length = 0
  · rw [List.length_eq_zero_iff.mp h0]; simp
  · have hpos : 0 < L.length := Nat.pos_of_ne_zero h0
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.getElem_reverse, List.getElem_rotate, List.length_rotate,
        List.length_reverse]
      have hi : i < L.length := by simpa using h1
      have hkm : k % L.length < L.length := Nat.mod_lt _ hpos
      have hA : (L.length - 1 - i + k) % L.length =
          (L.length - 1 - i + k % L.length) % L.length := by
        rw [Nat.add_mod_mod]
      have hB : (i + (L.length - k % L.length) % L.length) % L.length =
          (i + (L.length - k % L.length)) % L.length := by
        rw [Nat.add_mod_mod]
      have hidx : (L.length - 1 - i + k) % L.length =
          L.length - 1 - (i + (L.length - k % L.length) % L.length) % L.length := by
        rw [hA, hB]
        by_cases hlt : i + (L.length - k % L.length) < L.length
        · rw [Nat.mod_eq_of_lt hlt]
          have hval : L.length - 1 - i + k % L.length =
              (L.length - 1 - (i + (L.length - k % L.length))) + L.length := by omega
          rw [hval, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        · have hki : k % L.length ≤ i := by omega
          have hsub : i + (L.length - k % L.length) = (i - k % L.length) + L.length := by omega
          have hval : L.length - 1 - i + k % L.length = L.length - 1 - (i - k % L.length) := by
            omega
          rw [hsub, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega : i - k % L.length < L.length),
            hval,
            Nat.mod_eq_of_lt (by omega : L.length - 1 - (i - k % L.length) < L.length)]
      exact list_getElem_eq _ _ hidx

/-- The support of `walkOfAdjChain L hL hch` equals `L`. -/
lemma walkOfAdjChain_support {G : SimpleGraph V} :
    ∀ (L : List V) (hL : L ≠ []) (hch : IsAdjChain G L),
      (walkOfAdjChain L hL hch).support = L
  | [], hL, _ => (hL rfl).elim
  | [_], _, _ => rfl
  | a :: b :: t, _, _ =>
    congrArg (a :: ·) (walkOfAdjChain_support (b :: t) (List.cons_ne_nil _ _) _)

/-- If an adjacency chain `L` is nodup, then `walkOfAdjChain L hL hch` is a simple path. -/
lemma walkOfAdjChain_isPath {G : SimpleGraph V} {L : List V} (hL : L ≠ [])
    (hch : IsAdjChain G L) (hnodup : L.Nodup) : (walkOfAdjChain L hL hch).IsPath := by
  rw [Walk.isPath_def, walkOfAdjChain_support]
  exact hnodup

/-- An edge belongs to `(walkOfAdjChain L hL hch).edges` iff it joins consecutive entries of
`L`. -/
lemma mem_edges_walkOfAdjChain_iff {G : SimpleGraph V} :
    ∀ (L : List V) (hL : L ≠ []) (hch : IsAdjChain G L) (e : Sym2 V),
      e ∈ (walkOfAdjChain L hL hch).edges ↔
        ∃ (i : ℕ) (hi : i + 1 < L.length), e = s(L[i], L[i + 1])
  | [], hL, _, _ => (hL rfl).elim
  | [_], _, _, _ => by simp [walkOfAdjChain]
  | a :: b :: t, _, hch, e => by
    let hch' : IsAdjChain G (b :: t) := fun i hi ↦ by
      have hi' : i + 1 + 1 < (a :: b :: t).length := by
        simp only [List.length_cons] at hi ⊢; omega
      simpa only [List.getElem_cons_succ] using hch (i + 1) hi'
    have hcons : (walkOfAdjChain (a :: b :: t) (List.cons_ne_nil _ _) hch).edges =
        s(a, b) :: (walkOfAdjChain (b :: t) (List.cons_ne_nil _ _) hch').edges := rfl
    rw [hcons, List.mem_cons, mem_edges_walkOfAdjChain_iff (b :: t) (List.cons_ne_nil _ _) hch']
    constructor
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨0, by simp, rfl⟩
      · exact ⟨i + 1, by simp at hi ⊢; omega, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      cases i with
      | zero => exact Or.inl rfl
      | succ j => exact Or.inr ⟨j, by simp at hi ⊢; omega, rfl⟩

/-- The vertex support of any walk is an adjacency chain. -/
lemma isAdjChain_support {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v), IsAdjChain G p.support
  | _, _, .nil => fun i hi ↦ by simp at hi
  | u, _, .cons (v := w) h q => fun i hi ↦ by
    cases i with
    | zero =>
      cases q with
      | nil => simpa using h
      | cons h' r => simpa using h
    | succ j =>
      simpa using isAdjChain_support q j (by simp at hi ⊢; omega)

/-- Reversing an adjacency chain produces an adjacency chain. -/
lemma isAdjChain_reverse {G : SimpleGraph V} {L : List V} (hch : IsAdjChain G L) :
    IsAdjChain G L.reverse := by
  intro i hi
  rw [List.length_reverse] at hi
  rw [List.getElem_reverse, List.getElem_reverse]
  have h2 : L.length - 1 - (i + 1) + 1 < L.length := by omega
  have hadj := (hch (L.length - 1 - (i + 1)) h2).symm
  have heq : L[L.length - 1 - (i + 1) + 1]'h2 = L[L.length - 1 - i]'(by omega) := by
    congr 1; omega
  rwa [heq] at hadj

/-- Every simple cycle list has positive length. -/
lemma IsSimpleCycle.length_pos {G : SimpleGraph V} {C : List V} (hC : IsSimpleCycle G C) :
    0 < C.length := by have := hC.2.1; omega

/-- Every pair in `cycleEdgeSet C` is an edge of `G` when `C` is a simple cycle list. -/
lemma IsSimpleCycle.adj_of_mem_cycleEdgeSet {G : SimpleGraph V} {C : List V}
    (hC : IsSimpleCycle G C) {u v : V} (he : s(u, v) ∈ cycleEdgeSet C) : G.Adj u v := by
  rcases he with ⟨i, hi, hEq⟩
  have hadj := hC.2.2 i hi
  rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hadj
  · exact hadj.symm

/-- Both endpoints of any edge in `cycleEdgeSet C` belong to `C`. -/
lemma mem_of_mem_cycleEdgeSet {C : List V} {u v : V} (he : s(u, v) ∈ cycleEdgeSet C) :
    u ∈ C ∧ v ∈ C := by
  rcases he with ⟨i, hi, hEq⟩
  rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨List.getElem_mem hi, List.getElem_mem _⟩
  · exact ⟨List.getElem_mem _, List.getElem_mem hi⟩

/-- Cyclic rotation preserves `cycleEdgeSet`. -/
@[simp]
lemma cycleEdgeSet_rotate (C : List V) (k : ℕ) :
    cycleEdgeSet (C.rotate k) = cycleEdgeSet C := by
  rcases eq_or_ne C.length 0 with h0 | hpos
  · have hC : C = [] := List.eq_nil_of_length_eq_zero h0
    subst hC; simp [cycleEdgeSet]
  have hlen : 0 < C.length := Nat.pos_of_ne_zero hpos
  ext e
  simp only [cycleEdgeSet, Set.mem_ofPred_eq, List.length_rotate]
  constructor
  · rintro ⟨i, hi, rfl⟩
    refine ⟨(i + k) % C.length, Nat.mod_lt _ hlen, ?_⟩
    simp only [List.getElem_rotate]
    have hmod : ((i + 1) % C.length + k) % C.length = ((i + k) % C.length + 1) % C.length := by
      rw [Nat.mod_add_mod, Nat.mod_add_mod]; congr 1; omega
    congr 2
  · rintro ⟨j, hj, rfl⟩
    let i := (j + (C.length - k % C.length)) % C.length
    have hi : i < C.length := Nat.mod_lt _ hlen
    have hik : (i + k) % C.length = j := by
      have hk : k % C.length < C.length := Nat.mod_lt _ hlen
      calc (i + k) % C.length
          = (j + (C.length - k % C.length) + k) % C.length := by
            simp only [i]; exact Nat.mod_add_mod _ _ _
        _ = ((j + (C.length - k % C.length)) % C.length + k % C.length) % C.length :=
            Nat.add_mod _ _ _
        _ = (j + (C.length - k % C.length) + k % C.length) % C.length :=
            Nat.mod_add_mod _ _ _
        _ = (j + C.length) % C.length := by congr 1; omega
        _ = j := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    refine ⟨i, hi, ?_⟩
    simp only [List.getElem_rotate]
    have hnext : ((i + 1) % C.length + k) % C.length = (j + 1) % C.length := by
      calc ((i + 1) % C.length + k) % C.length
          = ((i + k) + 1) % C.length := by rw [Nat.mod_add_mod]; congr 1; omega
        _ = ((i + k) % C.length + 1) % C.length := by rw [Nat.mod_add_mod]
        _ = (j + 1) % C.length := by rw [hik]
    congr 2
    · exact hik.symm
    · exact hnext.symm

/-- Cyclic rotation preserves simple cycle lists. -/
lemma IsSimpleCycle.rotate {G : SimpleGraph V} {C : List V} (hC : IsSimpleCycle G C)
    (k : ℕ) : IsSimpleCycle G (C.rotate k) := by
  refine ⟨List.nodup_rotate.mpr hC.1, by simpa using hC.2.1, fun i hi ↦ ?_⟩
  have hmem : s((C.rotate k)[i], (C.rotate k)[(i + 1) % (C.rotate k).length]'(Nat.mod_lt _
      (by simp at hi ⊢; omega))) ∈ cycleEdgeSet (C.rotate k) := ⟨i, hi, rfl⟩
  rw [cycleEdgeSet_rotate] at hmem
  exact hC.adj_of_mem_cycleEdgeSet hmem

/-- Reversal preserves `cycleEdgeSet`. -/
@[simp]
lemma cycleEdgeSet_reverse (C : List V) :
    cycleEdgeSet C.reverse = cycleEdgeSet C := by
  rcases eq_or_ne C.length 0 with h0 | hpos
  · have hC : C = [] := List.eq_nil_of_length_eq_zero h0
    subst hC; simp [cycleEdgeSet]
  have hlen : 0 < C.length := Nat.pos_of_ne_zero hpos
  ext e
  simp only [cycleEdgeSet, Set.mem_ofPred_eq, List.length_reverse]
  constructor
  · rintro ⟨i, hi, rfl⟩
    by_cases hlast : i + 1 < C.length
    · have hmod : (i + 1) % C.length = i + 1 := Nat.mod_eq_of_lt hlast
      refine ⟨C.length - 1 - (i + 1), by omega, ?_⟩
      simp only [List.getElem_reverse, hmod]
      rw [Sym2.eq_swap]
      have hidx : (C.length - 1 - (i + 1) + 1) % C.length = C.length - 1 - i := by
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      congr 2
      exact hidx.symm
    · have hi_eq : i = C.length - 1 := by omega
      subst hi_eq
      have hmod1 : (C.length - 1 + 1) % C.length = 0 := by
        rw [Nat.sub_add_cancel hlen, Nat.mod_self]
      refine ⟨C.length - 1, by omega, ?_⟩
      simp only [List.getElem_reverse, hmod1, Nat.sub_self, Nat.sub_zero]
      rw [Sym2.eq_swap]
  · rintro ⟨j, hj, rfl⟩
    by_cases hlast : j + 1 < C.length
    · have hmod : (j + 1) % C.length = j + 1 := Nat.mod_eq_of_lt hlast
      refine ⟨C.length - 1 - (j + 1), by omega, ?_⟩
      simp only [List.getElem_reverse, hmod]
      have hmod2 : (C.length - 1 - (j + 1) + 1) % C.length = C.length - 1 - j := by
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      simp only [hmod2]
      have ha : C.length - 1 - (C.length - 1 - (j + 1)) = j + 1 := by omega
      have hb : C.length - 1 - (C.length - 1 - j) = j := by omega
      rw [Sym2.eq_swap]
      congr 2
      · exact ha.symm
      · exact hb.symm
    · have hj_eq : j = C.length - 1 := by omega
      subst hj_eq
      have hmod1 : (C.length - 1 + 1) % C.length = 0 := by
        rw [Nat.sub_add_cancel hlen, Nat.mod_self]
      refine ⟨C.length - 1, by omega, ?_⟩
      simp only [List.getElem_reverse, hmod1, Nat.sub_self, Nat.sub_zero]
      rw [Sym2.eq_swap]

/-- Reversal preserves simple cycle lists. -/
lemma IsSimpleCycle.reverse {G : SimpleGraph V} {C : List V} (hC : IsSimpleCycle G C) :
    IsSimpleCycle G C.reverse := by
  refine ⟨List.nodup_reverse.mpr hC.1, by simpa using hC.2.1, fun i hi ↦ ?_⟩
  have hmem : s(C.reverse[i], C.reverse[(i + 1) % C.reverse.length]'(Nat.mod_lt _
      (by simp at hi ⊢; omega))) ∈ cycleEdgeSet C.reverse := ⟨i, hi, rfl⟩
  rw [cycleEdgeSet_reverse] at hmem
  exact hC.adj_of_mem_cycleEdgeSet hmem

/-- Given an edge `s(u, v)` of a simple cycle list `C`, orient `C` via rotation or reversal
rotation so that its endpoints `(head, getLast)` equal `(u, v)`. -/
lemma IsSimpleCycle.exists_rotate_edge {G : SimpleGraph V} {C : List V}
    (hC : IsSimpleCycle G C) {u v : V} (he : s(u, v) ∈ cycleEdgeSet C) :
    ∃ C' : List V, (∃ k, C' = C.rotate k ∨ C' = C.reverse.rotate k) ∧
      ∃ (hne : C' ≠ []), C'.head hne = u ∧ C'.getLast hne = v := by
  obtain ⟨i, hi, heq⟩ := he
  have h3 : 3 ≤ C.length := hC.2.1
  rcases Sym2.eq_iff.mp heq with ⟨hu, hv⟩ | ⟨hv, hu⟩
  · let C1 := C.reverse
    have hlen1 : C1.length = C.length := List.length_reverse
    let j : ℕ := C.length - 1 - i
    have hj : j < C1.length := by omega
    have hC1_j : C1[j]'hj = u := by
      simp only [C1, List.getElem_reverse]
      have hidx : C.length - 1 - j = i := by omega
      simpa only [hidx] using hu.symm
    have hC1_prev : C1[(j + C1.length - 1) % C1.length]'(Nat.mod_lt _ (by omega)) = v := by
      by_cases hi1 : i + 1 < C.length
      · have hmod1 : (i + 1) % C.length = i + 1 := Nat.mod_eq_of_lt hi1
        have hmod2 : (j + C1.length - 1) % C1.length = C.length - 1 - (i + 1) := by
          have : j + C1.length - 1 = C.length + (C.length - 1 - (i + 1)) := by omega
          rw [this, hlen1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        simp only [C1, hmod2, List.getElem_reverse]
        have hidx : C.length - 1 - (C.length - 1 - (i + 1)) = i + 1 := by omega
        simpa only [hidx, hmod1] using hv.symm
      · have hi_last : i = C.length - 1 := by omega
        have hmod1 : (i + 1) % C.length = 0 := by
          rw [hi_last, Nat.sub_add_cancel (by omega), Nat.mod_self]
        have hj0 : j = 0 := by omega
        have hmod2 : (j + C1.length - 1) % C1.length = C.length - 1 := by
          rw [hj0, zero_add, hlen1, Nat.mod_eq_of_lt (by omega)]
        simp only [C1, hmod2, List.getElem_reverse, Nat.sub_self]
        simpa only [hmod1] using hv.symm
    let C' := C1.rotate j
    have hlen' : C'.length = C1.length := List.length_rotate C1 j
    have hne : C' ≠ [] := by intro h0; rw [h0] at hlen'; simp at hlen'; omega
    refine ⟨C', ⟨j, Or.inr rfl⟩, hne, ?_, ?_⟩
    · rw [List.head_eq_getElem_zero]
      simp only [C', List.getElem_rotate, zero_add, Nat.mod_eq_of_lt hj, hC1_j]
    · rw [List.getLast_eq_getElem]
      simp only [C', List.getElem_rotate, hlen']
      have hidx : (C1.length - 1 + j) % C1.length = (j + C1.length - 1) % C1.length := by
        congr 1; omega
      simpa only [hidx] using hC1_prev
  · let k : ℕ := (i + 1) % C.length
    have hk : k < C.length := Nat.mod_lt _ (by omega)
    let C' := C.rotate k
    have hlen' : C'.length = C.length := List.length_rotate C k
    have hne : C' ≠ [] := by intro h0; rw [h0] at hlen'; simp at hlen'; omega
    refine ⟨C', ⟨k, Or.inl rfl⟩, hne, ?_, ?_⟩
    · rw [List.head_eq_getElem_zero]
      simp only [C', List.getElem_rotate, zero_add, Nat.mod_eq_of_lt hk]
      exact hv.symm
    · rw [List.getLast_eq_getElem]
      simp only [C', List.getElem_rotate, hlen']
      have hidx : (C.length - 1 + k) % C.length = i := by
        by_cases hi1 : i + 1 < C.length
        · have hk' : k = i + 1 := Nat.mod_eq_of_lt hi1
          have : C.length - 1 + k = C.length + i := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt hi]
        · have hi_last : i = C.length - 1 := by omega
          have hk' : k = 0 := by
            dsimp only [k]; rw [hi_last, Nat.sub_add_cancel (by omega), Nat.mod_self]
          rw [hk', add_zero, Nat.mod_eq_of_lt (by omega), hi_last]
      simpa only [hidx] using hu.symm

/-- Split a simple cycle list `C` at index `0` and index `k` (`0 < k < C.length`) into two
internally disjoint simple paths between `C[0]` and `C[k]`. -/
theorem IsSimpleCycle.split_at_zero_k {G : SimpleGraph V} {C : List V}
    (hC : IsSimpleCycle G C) {k : ℕ} (hk0 : 0 < k) (hk : k < C.length) :
    ∃ (P₁ P₂ : G.Walk (C[0]'(by omega)) (C[k]'hk)),
      P₁.IsPath ∧ P₂.IsPath ∧
      P₁.support = C.take (k + 1) ∧
      P₂.support = (C[0]'(by omega)) :: (C.drop k).reverse ∧
      (∀ x, x ∈ P₁.support → x ∈ P₂.support → x = C[0]'(by omega) ∨ x = C[k]'hk) ∧
      (∀ x, x ∈ C ↔ x ∈ P₁.support ∨ x ∈ P₂.support) ∧
      (∀ e, e ∈ cycleEdgeSet C ↔ e ∈ P₁.edges ∨ e ∈ P₂.edges) ∧
      (∀ e, e ∈ P₁.edges → e ∉ P₂.edges) := by
  set n := C.length
  have hlen : 3 ≤ n := hC.2.1
  let L₁ : List V := C.take (k + 1)
  have hL₁_len : L₁.length = k + 1 := by simp [L₁]; omega
  have hL₁_ne : L₁ ≠ [] := by intro h; simp [h] at hL₁_len
  have hL₁_head : L₁.head hL₁_ne = C[0]'(by omega) := by
    rw [List.head_eq_getElem_zero]; simp [L₁]
  have hL₁_last : L₁.getLast hL₁_ne = C[k]'hk := by
    rw [List.getLast_eq_getElem]; simp [L₁, hL₁_len]
  have hL₁_ch : IsAdjChain G L₁ := by
    intro i hi
    rw [hL₁_len] at hi
    have hmod : (i + 1) % C.length = i + 1 := Nat.mod_eq_of_lt (by omega)
    have hadj := hC.2.2 i (by omega)
    simp only [L₁, List.getElem_take]
    simpa only [hmod] using hadj
  have hL₁_nodup : L₁.Nodup := hC.1.sublist (List.take_sublist _ _)
  let L₂ : List V := (C[0]'(by omega)) :: (C.drop k).reverse
  have hdrop_len : (C.drop k).length = n - k := List.length_drop
  have hL₂_len : L₂.length = n - k + 1 := by simp [L₂, hdrop_len]
  have hL₂_ne : L₂ ≠ [] := List.cons_ne_nil _ _
  have hL₂_head : L₂.head hL₂_ne = C[0]'(by omega) := rfl
  have hL₂_last : L₂.getLast hL₂_ne = C[k]'hk := by
    have hrev_ne : (C.drop k).reverse ≠ [] := by
      simp [List.drop_eq_nil_iff]; omega
    rw [List.getLast_cons hrev_ne, List.getLast_reverse, List.head_eq_getElem_zero]
    simp
  have hL₂_ch : IsAdjChain G L₂ := by
    intro i hi
    cases i with
    | zero =>
      have hadj := hC.2.2 (C.length - 1) (by omega)
      have hmod : (C.length - 1 + 1) % C.length = 0 := by
        rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
      have hidx : L₂[1]'(by omega) = C[C.length - 1]'(by omega) := by
        simp only [L₂, List.getElem_cons_succ, List.getElem_reverse, List.getElem_drop, hdrop_len]
        congr 1; omega
      rw [hidx]
      simpa only [L₂, List.getElem_cons_zero, hmod] using hadj.symm
    | succ j =>
      have hj : j + 1 < n - k := by rw [hL₂_len] at hi; omega
      have hch_drop : IsAdjChain G (C.drop k) := fun t ht ↦ by
        rw [hdrop_len] at ht
        have hmod : (k + t + 1) % C.length = k + (t + 1) := by
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        have hadj := hC.2.2 (k + t) (by omega)
        simp only [List.getElem_drop]
        have hidx : C[(k + t + 1) % C.length]'(Nat.mod_lt _ (by omega)) =
            C[k + (t + 1)]'(by omega) := by
          simp only [hmod]
        rwa [hidx] at hadj
      exact isAdjChain_reverse hch_drop j (by simpa [hdrop_len] using hj)
  have hL₂_nodup : L₂.Nodup := by
    rw [List.nodup_cons]
    refine ⟨fun hmem ↦ ?_, List.nodup_reverse.mpr (hC.1.sublist (List.drop_sublist _ _))⟩
    rw [List.mem_reverse, List.mem_iff_getElem] at hmem
    obtain ⟨j, hj, hEq⟩ := hmem
    simp only [List.getElem_drop] at hEq
    have := (List.Nodup.getElem_inj_iff hC.1).mp hEq
    omega
  let P₁ : G.Walk (C[0]'(by omega)) (C[k]'hk) :=
    (walkOfAdjChain L₁ hL₁_ne hL₁_ch).copy hL₁_head hL₁_last
  let P₂ : G.Walk (C[0]'(by omega)) (C[k]'hk) :=
    (walkOfAdjChain L₂ hL₂_ne hL₂_ch).copy hL₂_head hL₂_last
  have hP₁_supp : P₁.support = L₁ := by
    rw [Walk.support_copy, walkOfAdjChain_support]
  have hP₂_supp : P₂.support = L₂ := by
    rw [Walk.support_copy, walkOfAdjChain_support]
  have hP₁_edges : ∀ e, e ∈ P₁.edges ↔ ∃ (i : ℕ) (hi : i < k),
      e = s(C[i]'(by omega), C[i + 1]'(by omega)) := by
    intro e
    rw [Walk.edges_copy, mem_edges_walkOfAdjChain_iff]
    constructor
    · rintro ⟨i, hi, rfl⟩
      rw [hL₁_len] at hi
      exact ⟨i, by omega, by simp [L₁]⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, by rw [hL₁_len]; omega, by simp [L₁]⟩
  have hP₂_edges : ∀ e, e ∈ P₂.edges ↔ ∃ (i : ℕ) (_ : k ≤ i) (hi : i < n),
      e = s(C[i]'hi, C[(i + 1) % n]'(Nat.mod_lt _ (by omega))) := by
    intro e
    rw [Walk.edges_copy, mem_edges_walkOfAdjChain_iff]
    constructor
    · rintro ⟨j, hj, rfl⟩
      rw [hL₂_len] at hj
      cases j with
      | zero =>
        refine ⟨n - 1, by omega, by omega, ?_⟩
        have hmod : (n - 1 + 1) % n = 0 := by rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
        simp only [L₂, List.getElem_cons_zero, List.getElem_cons_succ, List.getElem_reverse,
          List.getElem_drop, hdrop_len, hmod]
        rw [Sym2.eq_swap]; congr 2; omega
      | succ t =>
        refine ⟨n - 1 - (t + 1), by omega, by omega, ?_⟩
        have hmod : (n - 1 - (t + 1) + 1) % n = n - 1 - t := by
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        simp only [L₂, List.getElem_cons_succ, List.getElem_reverse, List.getElem_drop,
          hdrop_len, hmod]
        rw [Sym2.eq_swap]; congr 2 <;> omega
    · rintro ⟨i, hki, hi, rfl⟩
      by_cases hlast : i + 1 < n
      · refine ⟨n - 1 - i, by rw [hL₂_len]; omega, ?_⟩
        have hpos : ∃ t, n - 1 - i = t + 1 := ⟨n - 2 - i, by omega⟩
        rcases hpos with ⟨t, ht⟩
        have hmod : (i + 1) % n = i + 1 := Nat.mod_eq_of_lt hlast
        simp only [ht, L₂, List.getElem_cons_succ, List.getElem_reverse, List.getElem_drop,
          hdrop_len, hmod]
        rw [Sym2.eq_swap]; congr 2 <;> omega
      · have hi_eq : i = n - 1 := by omega
        subst hi_eq
        refine ⟨0, by rw [hL₂_len]; omega, ?_⟩
        have hmod : (n - 1 + 1) % n = 0 := by rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
        simp only [L₂, List.getElem_cons_zero, List.getElem_cons_succ, List.getElem_reverse,
          List.getElem_drop, hdrop_len, hmod]
        rw [Sym2.eq_swap]; congr 2; omega
  refine ⟨P₁, P₂, isPath_copy (walkOfAdjChain_isPath hL₁_ne hL₁_ch hL₁_nodup) _ _,
    isPath_copy (walkOfAdjChain_isPath hL₂_ne hL₂_ch hL₂_nodup) _ _, hP₁_supp, hP₂_supp,
    ?_, ?_, ?_, ?_⟩
  · intro x hx1 hx2
    rw [hP₁_supp] at hx1; rw [hP₂_supp] at hx2
    rcases List.mem_cons.mp hx2 with rfl | hx2'
    · exact Or.inl rfl
    · rw [List.mem_reverse, List.mem_iff_getElem] at hx2'
      rw [List.mem_iff_getElem] at hx1
      obtain ⟨i, hi, rfl⟩ := hx1
      obtain ⟨j, hj, hEq⟩ := hx2'
      simp only [L₁, List.getElem_take, List.getElem_drop] at hEq
      have hidx := (List.Nodup.getElem_inj_iff hC.1).mp hEq
      rw [hL₁_len] at hi
      have hjk : i = k := by omega
      subst hjk
      exact Or.inr (by simp [L₁])
  · intro x
    rw [hP₁_supp, hP₂_supp]
    constructor
    · intro hx
      rw [List.mem_iff_getElem] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      by_cases hik : i ≤ k
      · left; exact List.mem_iff_getElem.mpr ⟨i, by rw [hL₁_len]; omega, by simp [L₁]⟩
      · right; apply List.mem_cons_of_mem; rw [List.mem_reverse]
        exact List.mem_iff_getElem.mpr ⟨i - k, by rw [hdrop_len]; omega, by
          simp only [List.getElem_drop]; congr 1; omega⟩
    · rintro (hx | hx)
      · exact List.mem_of_mem_take hx
      · rcases List.mem_cons.mp hx with rfl | hx'
        · exact List.getElem_mem _
        · rw [List.mem_reverse] at hx'
          exact List.mem_of_mem_drop hx'
  · intro e
    rw [hP₁_edges, hP₂_edges]
    constructor
    · rintro ⟨i, hi, rfl⟩
      by_cases hik : i < k
      · left
        have hmod : (i + 1) % C.length = i + 1 := Nat.mod_eq_of_lt (by omega)
        exact ⟨i, hik, by congr 2⟩
      · right; exact ⟨i, by omega, hi, rfl⟩
    · rintro (⟨i, hik, rfl⟩ | ⟨i, _, hi, rfl⟩)
      · have hmod : (i + 1) % C.length = i + 1 := Nat.mod_eq_of_lt (by omega)
        exact ⟨i, by omega, by congr 2; exact hmod.symm⟩
      · exact ⟨i, hi, rfl⟩
  · intro e he1 he2
    rw [hP₁_edges] at he1; rw [hP₂_edges] at he2
    obtain ⟨i, hik, rfl⟩ := he1
    obtain ⟨j, hkj, hj, hEq⟩ := he2
    have hidx_eq : ∀ {a b : ℕ} (ha : a < n) (hb : b < n), C[a]'ha = C[b]'hb → a = b :=
      fun ha hb h ↦ (List.Nodup.getElem_inj_iff hC.1).mp h
    rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := hidx_eq (by omega) hj h1; omega
    · have ha := hidx_eq (by omega) (Nat.mod_lt _ (by omega)) h1
      have hb := hidx_eq (by omega) hj h2
      by_cases hlast : j + 1 < n
      · rw [Nat.mod_eq_of_lt hlast] at ha; omega
      · have hj_eq : j = n - 1 := by omega
        subst hj_eq
        rw [Nat.sub_add_cancel (by omega), Nat.mod_self] at ha
        omega

/-- On a simple cycle list `C`, any cycle edge incident to `C[i]` connects `C[i]` to its
successor or predecessor on `C`. -/
lemma cycle_edge_neighbors {G : SimpleGraph V} {C : List V} (hC : IsSimpleCycle G C)
    {i : ℕ} (hi : i < C.length) {w : V} (he : s(C[i]'hi, w) ∈ cycleEdgeSet C) :
    w = C[(i + 1) % C.length]'(Nat.mod_lt _ hC.length_pos) ∨
    w = C[(i + C.length - 1) % C.length]'(Nat.mod_lt _ hC.length_pos) := by
  have hlen : 3 ≤ C.length := hC.2.1
  have hinj := List.nodup_iff_injective_getElem.mp hC.1
  obtain ⟨j, hj, hEq⟩ := he
  rw [Sym2.eq_iff] at hEq
  rcases hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hij : j = i :=
      congrArg Fin.val (hinj h1.symm : (⟨j, hj⟩ : Fin C.length) = ⟨i, hi⟩)
    subst hij
    exact Or.inl h2
  · have hij : (j + 1) % C.length = i :=
      congrArg Fin.val (hinj h1.symm :
        (⟨(j + 1) % C.length, Nat.mod_lt _ hC.length_pos⟩ : Fin C.length) = ⟨i, hi⟩)
    have hj_eq : j = (i + C.length - 1) % C.length := by
      by_cases hjm : j + 1 < C.length
      · rw [Nat.mod_eq_of_lt hjm] at hij
        subst hij
        have : j + 1 + C.length - 1 = j + C.length := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
      · have hje : j = C.length - 1 := by omega
        subst hje
        have h0 : (C.length - 1 + 1) % C.length = 0 := by
          rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
        rw [h0] at hij
        subst hij
        simp [Nat.mod_eq_of_lt (by omega : C.length - 1 < C.length)]
    right
    rw [h2]
    exact list_getElem_eq _ _ hj_eq

/-- Align a simple path `L` whose consecutive edges belong to `cycleEdgeSet C` as a prefix of
a rotation or reversal rotation `C₁` of `C`, splitting `C₁` into `pTop` (with support `L`) and
`pBot`. -/
theorem cycle_split_of_subpath {G : SimpleGraph V} {C : List V} (hC : IsSimpleCycle G C)
    {L : List V} (hL_nodup : L.Nodup) (hL_len : 2 ≤ L.length)
    (hL_edges : ∀ i (hi : i + 1 < L.length),
      s(L[i]'(by omega), L[i + 1]'hi) ∈ cycleEdgeSet C) :
    let hL_ne : L ≠ [] := fun h0 ↦ by simp [h0] at hL_len
    ∃ (C₁ : List V) (k : ℕ) (pTop pBot : G.Walk (L.head hL_ne) (L.getLast hL_ne)),
      (C₁ = C.rotate k ∨ C₁ = C.reverse.rotate k) ∧
      C₁.take L.length = L ∧
      pTop.IsPath ∧ pBot.IsPath ∧
      pTop.support = L ∧
      pBot.support = (L.head hL_ne) :: (C₁.drop (L.length - 1)).reverse ∧
      (∀ x, x ∈ pTop.support → x ∈ pBot.support →
        x = L.head hL_ne ∨ x = L.getLast hL_ne) ∧
      (∀ x, x ∈ C ↔ x ∈ pTop.support ∨ x ∈ pBot.support) ∧
      (∀ e, e ∈ cycleEdgeSet C ↔ e ∈ pTop.edges ∨ e ∈ pBot.edges) ∧
      (∀ e, e ∈ pTop.edges → e ∉ pBot.edges) := by
  intro hL_ne
  have he0 : s(L[0]'(by omega), L[1]'(by omega)) ∈ cycleEdgeSet C := hL_edges 0 (by omega)
  obtain ⟨C0, ⟨k0, hk0⟩, hC0_ne, hC0_head, hC0_last⟩ := hC.exists_rotate_edge he0
  have hC0_len : C0.length = C.length := by
    rcases hk0 with rfl | rfl <;> simp
  have hn3 : 3 ≤ C.length := hC.2.1
  let C₁ : List V := C0.reverse.rotate (C.length - 1)
  have hC1_len : C₁.length = C.length := by simp [C₁, hC0_len]
  have hC1_rot : ∃ k, C₁ = C.rotate k ∨ C₁ = C.reverse.rotate k := by
    rcases hk0 with rfl | rfl
    · refine ⟨(C.length - k0 % C.length) % C.length + (C.length - 1), Or.inr ?_⟩
      simp only [C₁, reverse_rotate_eq, List.rotate_rotate]
    · refine ⟨(C.length - k0 % C.length) % C.length + (C.length - 1), Or.inl ?_⟩
      have hrev := reverse_rotate_eq C.reverse k0
      rw [List.reverse_reverse, List.length_reverse] at hrev
      simp only [C₁, hrev, List.rotate_rotate]
  obtain ⟨k, hk⟩ := hC1_rot
  have hC1_cyc : IsSimpleCycle G C₁ := by
    rcases hk with hEq | hEq <;> rw [hEq]
    · exact hC.rotate k
    · exact hC.reverse.rotate k
  have hC1_edges : cycleEdgeSet C₁ = cycleEdgeSet C := by
    rcases hk with hEq | hEq <;> rw [hEq]
    · exact cycleEdgeSet_rotate C k
    · rw [cycleEdgeSet_rotate, cycleEdgeSet_reverse]
  have hC1_mem : ∀ x, x ∈ C₁ ↔ x ∈ C := fun x ↦ by
    rcases hk with hEq | hEq <;> rw [hEq]
    · exact List.mem_rotate
    · rw [List.mem_rotate, List.mem_reverse]
  have hC1_0 : C₁[0]'(by omega) = L[0]'(by omega) := by
    simp only [C₁, List.getElem_rotate, List.getElem_reverse, List.length_reverse]
    have hidx : C0.length - 1 - (0 + (C.length - 1)) % C0.length = 0 := by
      rw [hC0_len, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
    rw [list_getElem_eq _ (by omega) hidx, ← List.head_eq_getElem_zero hC0_ne, hC0_head]
  have hC1_1 : C₁[1]'(by omega) = L[1]'(by omega) := by
    simp only [C₁, List.getElem_rotate, List.getElem_reverse, List.length_reverse]
    have hidx : C0.length - 1 - (1 + (C.length - 1)) % C0.length = C0.length - 1 := by
      have : 1 + (C.length - 1) = C.length := by omega
      rw [this, hC0_len, Nat.mod_self]; omega
    rw [list_getElem_eq _ (by omega) hidx, ← List.getLast_eq_getElem hC0_ne, hC0_last]
  have hL_sub_C1 : ∀ x ∈ L, x ∈ C₁ := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    rw [hC1_mem]
    by_cases hi1 : i + 1 < L.length
    · exact (mem_of_mem_cycleEdgeSet (hL_edges i hi1)).1
    · have hprev := hL_edges (i - 1) (by omega)
      have hidx : i - 1 + 1 = i := by omega
      have hprev' : s(L[i - 1]'(by omega), L[i]'hi) ∈ cycleEdgeSet C := by
        simpa only [hidx] using hprev
      exact (mem_of_mem_cycleEdgeSet hprev').2
  have hL_le_n : L.length ≤ C.length := by
    classical
    have h1 : L.toFinset ⊆ C₁.toFinset := fun x hx ↦
      List.mem_toFinset.mpr (hL_sub_C1 x (List.mem_toFinset.mp hx))
    have hcard := Finset.card_le_card h1
    rw [List.toFinset_card_of_nodup hL_nodup, List.toFinset_card_of_nodup hC1_cyc.1] at hcard
    omega
  have hmatch : ∀ i (hi : i < L.length), C₁[i]'(by omega) = L[i]'hi := by
    intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      intro hi
      match i with
      | 0 => exact hC1_0
      | 1 => exact hC1_1
      | j + 2 =>
        have h0 := ih j (by omega) (by omega)
        have h1 := ih (j + 1) (by omega) (by omega)
        have he := hL_edges (j + 1) hi
        rw [← hC1_edges, ← h1] at he
        rcases cycle_edge_neighbors hC1_cyc (i := j + 1) (by omega) he with hnext | hprev
        · have hmod : (j + 1 + 1) % C₁.length = j + 2 := Nat.mod_eq_of_lt (by omega)
          have hEq :=
            list_getElem_eq (L := C₁) (Nat.mod_lt _ hC1_cyc.length_pos) (by omega) hmod
          exact (hnext.trans hEq).symm
        · exfalso
          have hmod : (j + 1 + C₁.length - 1) % C₁.length = j := by
            have : j + 1 + C₁.length - 1 = j + C₁.length := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have hEq :=
            list_getElem_eq (L := C₁) (Nat.mod_lt _ hC1_cyc.length_pos) (by omega) hmod
          have hdup : L[j + 2]'hi = L[j]'(by omega) := hprev.trans (hEq.trans h0)
          have hinjL := List.nodup_iff_injective_getElem.mp hL_nodup
          have hfin : (⟨j + 2, hi⟩ : Fin L.length) = ⟨j, by omega⟩ := hinjL hdup
          have : j + 2 = j := congrArg Fin.val hfin
          omega
  have htake : C₁.take L.length = L := by
    apply List.ext_getElem
    · simp [hC1_len, Nat.min_eq_left hL_le_n]
    · intro i h1 h2
      rw [List.getElem_take]
      exact hmatch i h2
  let m := L.length - 1
  have hm0 : 0 < m := by omega
  have hm_lt : m < C₁.length := by omega
  obtain ⟨P₁, P₂, hP1, hP2, hP1_supp, hP2_supp, hinter, hverts, hedges, hdisj⟩ :=
    hC1_cyc.split_at_zero_k hm0 hm_lt
  have hhead_eq : C₁[0]'(by omega) = L.head hL_ne := by
    rw [List.head_eq_getElem_zero hL_ne]; exact hC1_0
  have hlast_eq : C₁[m]'hm_lt = L.getLast hL_ne := by
    rw [List.getLast_eq_getElem hL_ne]; exact hmatch m (by omega)
  let pTop : G.Walk (L.head hL_ne) (L.getLast hL_ne) := P₁.copy hhead_eq hlast_eq
  let pBot : G.Walk (L.head hL_ne) (L.getLast hL_ne) := P₂.copy hhead_eq hlast_eq
  have hm1 : m + 1 = L.length := by omega
  refine ⟨C₁, k, pTop, pBot, hk, htake,
    isPath_copy hP1 hhead_eq hlast_eq, isPath_copy hP2 hhead_eq hlast_eq, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Walk.support_copy, hP1_supp, hm1, htake]
  · rw [Walk.support_copy, hP2_supp, hhead_eq]
  · intro x hx1 hx2
    rw [Walk.support_copy] at hx1 hx2
    rcases hinter x hx1 hx2 with rfl | rfl
    · exact Or.inl hhead_eq
    · exact Or.inr hlast_eq
  · intro x
    rw [← hC1_mem, hverts, Walk.support_copy, Walk.support_copy]
  · intro e
    rw [← hC1_edges, hedges, Walk.edges_copy, Walk.edges_copy]
  · intro e he
    rw [Walk.edges_copy] at he ⊢
    exact hdisj e he

end CycleLists

section BlockSubpaths

variable {V : Type*}

private lemma mem_support_map_induce_val {G : SimpleGraph V} {s : Set V} {a b : s}
    (q : (G.induce s).Walk a b) {x : V}
    (hx : x ∈ (q.map (Embedding.induce s).toHom).support) :
    ∃ u : s, u ∈ q.support ∧ u.val = x := by
  rw [Walk.support_map, List.mem_map] at hx
  exact hx

private lemma val_mem_support_of_induce {G : SimpleGraph V} {s : Set V} {a b : V}
    {w : G.Walk a b} {hw : ∀ z ∈ w.support, z ∈ s} {u : s}
    (hu : u ∈ (w.induce s hw).support) : u.val ∈ w.support := by
  induction w with
  | nil =>
    simp only [Walk.induce_nil, Walk.support_nil, List.mem_singleton] at hu ⊢
    exact congrArg Subtype.val hu
  | cons _ _ ih =>
    simp only [Walk.induce_cons, Walk.support_cons, List.mem_cons] at hu ⊢
    rcases hu with rfl | hu'
    · exact Or.inl rfl
    · exact Or.inr (ih hu')

private lemma notMem_dropUntil_of_mem_takeUntil [DecidableEq V] {G : SimpleGraph V}
    {x y c z : V} {p : G.Walk x y} (hp : p.IsPath) (hcp : c ∈ p.support) (hzc : z ≠ c)
    (hz : z ∈ (p.takeUntil c hcp).support) : z ∉ (p.dropUntil c hcp).support := by
  intro hv_drop
  have hspec := p.take_spec hcp
  have hnd : ((p.takeUntil c hcp).append (p.dropUntil c hcp)).support.Nodup := by
    rw [hspec]; exact hp.support_nodup
  rw [Walk.support_append] at hnd
  have hlt : (p.takeUntil c hcp).support = (p.takeUntil c hcp).support.dropLast ++ [c] := by
    have hlast := Walk.getLast_support (p.takeUntil c hcp)
    exact (List.dropLast_append_getLast _).symm.trans (by rw [hlast])
  have hmem_t : z ∈ (p.takeUntil c hcp).support.dropLast := by
    rw [hlt, List.mem_append, List.mem_singleton] at hz
    exact hz.resolve_right hzc
  have hdrop_tail : z ∈ (p.dropUntil c hcp).support.tail := by
    cases hd : (p.dropUntil c hcp).support with
    | nil => exact (Walk.support_ne_nil _ hd).elim
    | cons h0 t0 =>
      have hh0 : h0 = c := by simpa [hd] using Walk.head_support (p.dropUntil c hcp)
      rw [hd, List.mem_cons] at hv_drop
      exact hv_drop.resolve_left (hh0 ▸ hzc)
  exact (List.nodup_append.mp hnd).2.2 z (List.dropLast_subset _ hmem_t) z hdrop_tail rfl

private lemma not_isCutVertex_of_forall_avoid {G : SimpleGraph V} {v : V}
    (h : ∀ u w : V, u ≠ v → w ≠ v → ∃ p : G.Walk u w, v ∉ p.support) :
    ¬ G.IsCutVertex v := by
  rw [isCutVertex_iff_exists_forall_walk_mem_support]
  rintro ⟨u, w, huv, hwv, -, hall⟩
  obtain ⟨p, hp⟩ := h u w huv hwv
  exact hp (hall p)

/-- No simple path of length `≥ 2` between two vertices of a block `B` has all internal vertices
outside `B`. -/
theorem no_external_path_of_isBlock {H : SimpleGraph V} {B : Set V} (hB : H.IsBlock B)
    {x y : V} (hxB : x ∈ B) (hyB : y ∈ B) (p : H.Walk x y) (hp : p.IsPath)
    (hlen : 2 ≤ p.length) (hint : ∀ z ∈ p.support, z ≠ x → z ≠ y → z ∉ B) : False := by
  classical
  have hxy : x ≠ y := by
    intro hEq; subst hEq
    cases p with
    | nil => simp at hlen
    | cons _ p' =>
      have hnd := hp.support_nodup
      rw [Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1 p'.end_mem_support
  let S : Set V := B ∪ {z : V | z ∈ p.support}
  have hsub : B ⊆ S := Set.subset_union_left
  have hBS_conn : (H.induce S).Connected := by
    refine @SimpleGraph.Connected.mk S (H.induce S) (fun a b ↦ ?_) ⟨⟨x, hsub hxB⟩⟩
    have hreach_x : ∀ c : S, (H.induce S).Reachable c ⟨x, hsub hxB⟩ := by
      rintro ⟨c, hcB | hcp⟩
      · obtain ⟨q⟩ := hB.connected ⟨c, hcB⟩ ⟨x, hxB⟩
        exact ⟨(q.map (Embedding.induce B).toHom).induce S fun z hz ↦ Or.inl (by
          obtain ⟨w, -, rfl⟩ := mem_support_map_induce_val q hz; exact w.property)⟩
      · let q := (p.takeUntil c hcp).reverse
        exact ⟨q.induce S fun z hz ↦ Or.inr (by
          rw [Walk.support_reverse, List.mem_reverse] at hz
          exact p.support_takeUntil_subset_support hcp hz)⟩
    exact (hreach_x a).trans (hreach_x b).symm
  have hBS_ncut : ∀ v : S, ¬ (H.induce S).IsCutVertex v := by
    intro v
    have hne : ∃ a0 : S, a0 ≠ v ∧ a0.val ∈ B := by
      by_cases hvx : v.val = x
      · refine ⟨⟨y, hsub hyB⟩, fun hEq ↦ hxy ?_, hyB⟩
        rw [← hvx, ← congrArg Subtype.val hEq]
      · exact ⟨⟨x, hsub hxB⟩, fun hEq ↦ hvx (congrArg Subtype.val hEq).symm, hxB⟩
    obtain ⟨a0, ha0_ne, ha0B⟩ := hne
    have hB_to_a0 : ∀ (b0 : V) (hb0B : b0 ∈ B), b0 ≠ v.val →
        ∃ r : (H.induce S).Walk ⟨b0, Or.inl hb0B⟩ a0, v ∉ r.support := by
      intro b0 hb0B hb0v
      by_cases hvB : v.val ∈ B
      · obtain ⟨r, hr⟩ := exists_walk_forall_mem_support_mem_and_ne
          hB.connected hB.not_isCutVertex hb0B ha0B hb0v
          (fun hEq ↦ ha0_ne (Subtype.ext hEq))
        refine ⟨r.induce S fun z hz ↦ Or.inl (hr z hz).1, fun hv_mem ↦ ?_⟩
        exact (hr v.val (val_mem_support_of_induce hv_mem)).2 rfl
      · obtain ⟨q⟩ := hB.connected ⟨b0, hb0B⟩ ⟨a0.val, ha0B⟩
        let r : H.Walk b0 a0.val := q.map (Embedding.induce B).toHom
        refine ⟨r.induce S fun z hz ↦ Or.inl ?_, fun hv_mem ↦ ?_⟩
        · obtain ⟨w, -, rfl⟩ := mem_support_map_induce_val q hz; exact w.property
        · obtain ⟨w, -, hwv⟩ := mem_support_map_induce_val q (val_mem_support_of_induce hv_mem)
          exact hvB (hwv ▸ w.property)
    have hto_a0 : ∀ c : S, c ≠ v → ∃ r : (H.induce S).Walk c a0, v ∉ r.support := by
      rintro ⟨c, hcB | hcp⟩ hcv
      · exact hB_to_a0 c hcB (fun hEq ↦ hcv (Subtype.ext hEq))
      · by_cases hv_take : v.val ∈ (p.takeUntil c hcp).support
        · have hv_not_drop : v.val ∉ (p.dropUntil c hcp).support :=
            notMem_dropUntil_of_mem_takeUntil hp hcp
              (fun hEq ↦ hcv (Subtype.ext hEq.symm)) hv_take
          have hyv : y ≠ v.val := fun hEq ↦
            hv_not_drop (hEq ▸ (p.dropUntil c hcp).end_mem_support)
          obtain ⟨r2, hr2v⟩ := hB_to_a0 y hyB hyv
          let r1 : (H.induce S).Walk ⟨c, Or.inr hcp⟩ ⟨y, Or.inl hyB⟩ :=
            (p.dropUntil c hcp).induce S fun z hz ↦
              Or.inr (p.support_dropUntil_subset_support hcp hz)
          refine ⟨r1.append r2, fun hv_mem ↦ ?_⟩
          rcases (Walk.mem_support_append_iff r1 r2).mp hv_mem with h1 | h2
          · exact hv_not_drop (val_mem_support_of_induce h1)
          · exact hr2v h2
        · have hxv : x ≠ v.val := fun hEq ↦
            hv_take (hEq ▸ (p.takeUntil c hcp).start_mem_support)
          obtain ⟨r2, hr2v⟩ := hB_to_a0 x hxB hxv
          let r1 : (H.induce S).Walk ⟨c, Or.inr hcp⟩ ⟨x, Or.inl hxB⟩ :=
            (p.takeUntil c hcp).reverse.induce S fun z hz ↦ Or.inr (by
              rw [Walk.support_reverse, List.mem_reverse] at hz
              exact p.support_takeUntil_subset_support hcp hz)
          refine ⟨r1.append r2, fun hv_mem ↦ ?_⟩
          rcases (Walk.mem_support_append_iff r1 r2).mp hv_mem with h1 | h2
          · have hv' := val_mem_support_of_induce h1
            rw [Walk.support_reverse, List.mem_reverse] at hv'
            exact hv_take hv'
          · exact hr2v h2
    refine not_isCutVertex_of_forall_avoid fun u w huv hwv ↦ ?_
    obtain ⟨r1, hr1⟩ := hto_a0 u huv
    obtain ⟨r2, hr2⟩ := hto_a0 w hwv
    refine ⟨r1.append r2.reverse, fun hv_mem ↦ ?_⟩
    rcases (Walk.mem_support_append_iff r1 r2.reverse).mp hv_mem with h1 | h2
    · exact hr1 h1
    · rw [Walk.support_reverse, List.mem_reverse] at h2; exact hr2 h2
  have hSeq : B = S := hB.eq_of_subset hBS_conn hBS_ncut hsub
  cases p with
  | nil => simp at hlen
  | @cons _ w _ hxw p' =>
    cases p' with
    | nil => simp at hlen
    | @cons _ w2 _ hww2 p'' =>
      have hw_mem : w ∈ (Walk.cons hxw (Walk.cons hww2 p'')).support := by simp
      have hnd := hp.support_nodup
      rw [Walk.support_cons, Walk.support_cons, List.nodup_cons, List.nodup_cons] at hnd
      have hwx : w ≠ x := fun hEq ↦ hnd.1 (by simp [hEq])
      have hwy : w ≠ y := fun hEq ↦ hnd.2.1 (hEq ▸ p''.end_mem_support)
      have hw_notB : w ∉ B := hint w hw_mem hwx hwy
      exact hw_notB (hSeq ▸ Or.inr hw_mem)

/-- If `v` is not a cut vertex of `H` and belongs to a block `B`, then every neighbor of `v` in
`H` also belongs to `B`. -/
lemma adj_mem_block_of_not_isCutVertex {H : SimpleGraph V} {B : Set V} (hB : H.IsBlock B)
    {v w : V} (hvB : v ∈ B) (hncut : ¬ H.IsCutVertex v) (hvw : H.Adj v w) : w ∈ B := by
  classical
  by_contra hwB
  by_cases hsing : ∀ b ∈ B, b = v
  · let S : Set V := {v, w}
    have hsub : B ⊆ S := fun b hb ↦ by simp [S, hsing b hb]
    have hS_conn : (H.induce S).Connected := by
      refine @SimpleGraph.Connected.mk S (H.induce S) (fun a b ↦ ?_) ⟨⟨v, Or.inl rfl⟩⟩
      have hto_v : ∀ c : S, (H.induce S).Reachable c ⟨v, Or.inl rfl⟩ := by
        rintro ⟨c, rfl | rfl⟩
        · exact Reachable.refl _
        · exact Adj.reachable hvw.symm
      exact (hto_v a).trans (hto_v b).symm
    have hS_ncut : ∀ c : S, ¬ (H.induce S).IsCutVertex c := by
      intro c
      refine not_isCutVertex_of_forall_avoid fun x y hxc hyc ↦ ?_
      have hxy : x = y := by
        rcases c with ⟨c, rfl | rfl⟩
        · rcases x with ⟨x, rfl | rfl⟩
          · exact (hxc rfl).elim
          · rcases y with ⟨y, rfl | rfl⟩
            · exact (hyc rfl).elim
            · rfl
        · rcases x with ⟨x, rfl | rfl⟩
          · rcases y with ⟨y, rfl | rfl⟩
            · rfl
            · exact (hyc rfl).elim
          · exact (hxc rfl).elim
      subst hxy
      exact ⟨Walk.nil, by simp [hxc.symm]⟩
    have hSeq : B = S := hB.eq_of_subset hS_conn hS_ncut hsub
    exact hwB (hSeq ▸ Or.inr rfl)
  · push Not at hsing
    obtain ⟨d, hdB, hdv⟩ := hsing
    have hreach_vd : H.Reachable v d := by
      obtain ⟨q⟩ := hB.connected ⟨v, hvB⟩ ⟨d, hdB⟩
      exact ⟨q.map (Embedding.induce B).toHom⟩
    have hreach_wd : H.Reachable w d := (Adj.reachable hvw.symm).trans hreach_vd
    have hex_avoid : ∃ p : H.Walk w d, v ∉ p.support := by
      by_contra hno
      push Not at hno
      exact hncut (isCutVertex_iff_exists_forall_walk_mem_support.mpr
        ⟨w, d, hvw.ne.symm, hdv, hreach_wd, hno⟩)
    obtain ⟨p0, hp0v⟩ := hex_avoid
    let p : H.Walk w d := p0.toPath
    have hp : p.IsPath := p0.toPath.property
    have hpv : v ∉ p.support := fun hm ↦ hp0v (Walk.support_toPath_subset_support p0 hm)
    have hps_ne : p.support ≠ [] := Walk.support_ne_nil p
    have hex_inB : ∃ k, ∃ hk : k < p.support.length, p.support[k]'hk ∈ B :=
      ⟨p.support.length - 1, Nat.sub_lt (List.length_pos_of_ne_nil hps_ne) Nat.one_pos,
        by rw [← List.getLast_eq_getElem hps_ne, Walk.getLast_support]; exact hdB⟩
    let k := Nat.find hex_inB
    obtain ⟨hk_lt, hk_mem⟩ := Nat.find_spec hex_inB
    have hk_min : ∀ j < k, ∀ hj : j < p.support.length, p.support[j]'hj ∉ B :=
      fun j hj hjl hB' ↦ Nat.find_min hex_inB hj ⟨hjl, hB'⟩
    have hk_pos : 0 < k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      have h0_mem : p.support[0]'(by omega) ∈ B :=
        (list_getElem_eq (by omega) hk_lt hk0.symm) ▸ hk_mem
      rw [← List.head_eq_getElem_zero hps_ne, Walk.head_support] at h0_mem
      exact hwB h0_mem
    let slice : List V := p.support.take (k + 1)
    have hslice_len : slice.length = k + 1 := by
      simp only [slice, List.length_take]; omega
    have hslice_ne : slice ≠ [] := fun h0 ↦ by simp [h0] at hslice_len
    have hslice_ch : IsAdjChain H slice := fun i hi ↦ by
      simp only [slice, List.getElem_take]
      exact isAdjChain_support p i (by omega)
    have hslice_nd : slice.Nodup := hp.support_nodup.sublist (List.take_sublist _ _)
    let q0_raw : H.Walk (slice.head hslice_ne) (slice.getLast hslice_ne) :=
      walkOfAdjChain slice hslice_ne hslice_ch
    have hsh : slice.head hslice_ne = w := by
      rw [List.head_eq_getElem_zero]
      simp only [slice, List.getElem_take]
      rw [← List.head_eq_getElem_zero hps_ne, Walk.head_support]
    have hsl : slice.getLast hslice_ne = p.support[k]'hk_lt := by
      rw [List.getLast_eq_getElem]
      simp only [slice, List.getElem_take, hslice_len, Nat.add_sub_cancel]
    let b : V := p.support[k]'hk_lt
    let q0 : H.Walk w b := q0_raw.copy hsh hsl
    have hq0_supp : q0.support = slice := by
      rw [Walk.support_copy, walkOfAdjChain_support]
    have hq0_path : q0.IsPath :=
      isPath_copy (walkOfAdjChain_isPath hslice_ne hslice_ch hslice_nd) hsh hsl
    have hv_not_q0 : v ∉ q0.support := fun hm ↦ by
      have hm' : v ∈ slice := hq0_supp ▸ hm
      exact hpv (List.take_subset (k + 1) p.support hm')
    let q : H.Walk v b := Walk.cons hvw q0
    have hq_path : q.IsPath := (Walk.cons_isPath_iff hvw q0).mpr ⟨hq0_path, hv_not_q0⟩
    have hq_len : 2 ≤ q.length := by
      have h1 : q0.support.length = q0.length + 1 := Walk.length_support q0
      rw [hq0_supp, hslice_len] at h1
      simp only [q, Walk.length_cons]
      omega
    exact no_external_path_of_isBlock hB hvB hk_mem q hq_path hq_len fun z hz hzv hzb ↦ by
      rw [Walk.support_cons, List.mem_cons] at hz
      have hz0 : z ∈ slice := hq0_supp ▸ hz.resolve_left hzv
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hz0
      have hjk : j < k := by
        by_contra hge
        have hjeq : j = k := by omega
        apply hzb
        simp only [slice, List.getElem_take]
        exact list_getElem_eq _ _ hjeq
      simp only [slice, List.getElem_take]
      exact hk_min j hjk (by omega)

/-- If a simple path `q` between two vertices of `B` visits some vertex outside `B`, it contains
a simple subpath of length `≥ 2` between two vertices of `B` whose internal vertices all lie
outside `B`. -/
lemma exists_subpath_outside {G : SimpleGraph V} {B : Set V} {x y : V}
    (hxB : x ∈ B) (hyB : y ∈ B) (q : G.Walk x y) (hq : q.IsPath)
    (hex : ∃ z ∈ q.support, z ∉ B) :
    ∃ (b₁ b₂ : V) (r : G.Walk b₁ b₂),
      b₁ ∈ B ∧ b₂ ∈ B ∧ r.IsPath ∧ 2 ≤ r.length ∧
      (∀ z ∈ r.support, z ∈ q.support) ∧
      (∀ z ∈ r.support, z ≠ b₁ → z ≠ b₂ → z ∉ B) := by
  classical
  have hqs_ne : q.support ≠ [] := Walk.support_ne_nil q
  have hex_k : ∃ k, ∃ hk : k < q.support.length, q.support[k]'hk ∉ B := by
    obtain ⟨z, hz, hzB⟩ := hex
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hz
    exact ⟨k, hk, hzB⟩
  let k := Nat.find hex_k
  obtain ⟨hk_lt, hk_out⟩ := Nat.find_spec hex_k
  have hk_pos : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    have h0_out : q.support[0]'(by omega) ∉ B :=
      (list_getElem_eq (by omega) hk_lt hk0.symm) ▸ hk_out
    rw [← List.head_eq_getElem_zero hqs_ne, Walk.head_support] at h0_out
    exact h0_out hxB
  have hkm1_in : q.support[k - 1]'(by omega) ∈ B := by
    by_contra hout
    exact Nat.find_min hex_k (by omega : k - 1 < k) ⟨by omega, hout⟩
  have hex_m : ∃ m, ∃ hm : m < q.support.length, k < m ∧ q.support[m]'hm ∈ B := by
    have hlast_idx : q.support.length - 1 < q.support.length :=
      Nat.sub_lt (List.length_pos_of_ne_nil hqs_ne) Nat.one_pos
    have hlast_in : q.support[q.support.length - 1]'hlast_idx ∈ B := by
      rw [← List.getLast_eq_getElem hqs_ne, Walk.getLast_support]; exact hyB
    have hk_ne_last : k ≠ q.support.length - 1 := fun hEq ↦
      hk_out ((list_getElem_eq hk_lt hlast_idx hEq).symm ▸ hlast_in)
    exact ⟨q.support.length - 1, hlast_idx, by omega, hlast_in⟩
  let m := Nat.find hex_m
  obtain ⟨hm_lt, hkm, hm_in⟩ := Nat.find_spec hex_m
  have hm_min :
      ∀ j, k ≤ j → j < m → ∀ hj : j < q.support.length, q.support[j]'hj ∉ B := by
    intro j hkj hjm hj hB
    by_cases heq : j = k
    · exact hk_out ((list_getElem_eq hj hk_lt heq) ▸ hB)
    · exact Nat.find_min hex_m hjm ⟨hj, by omega, hB⟩
  let slice : List V := (q.support.drop (k - 1)).take (m - (k - 1) + 1)
  have hslice_len : slice.length = m - (k - 1) + 1 := by
    simp only [slice, List.length_take, List.length_drop]; omega
  have hslice_ne : slice ≠ [] := fun h0 ↦ by simp [h0] at hslice_len
  have hslice_get : ∀ i (hi : i < slice.length),
      slice[i]'hi = q.support[k - 1 + i]'(by omega) := fun i hi ↦ by
    simp only [slice, List.getElem_take, List.getElem_drop]
  have hq_ch : IsAdjChain G q.support := isAdjChain_support q
  have hslice_ch : IsAdjChain G slice := fun i hi ↦ by
    rw [hslice_get i (by omega), hslice_get (i + 1) hi]
    have h1 := hq_ch (k - 1 + i) (by omega)
    have hidx : k - 1 + (i + 1) = k - 1 + i + 1 := by omega
    simpa only [hidx] using h1
  have hslice_nd : slice.Nodup :=
    (hq.support_nodup.sublist (List.drop_sublist _ _)).sublist (List.take_sublist _ _)
  let r : G.Walk (slice.head hslice_ne) (slice.getLast hslice_ne) :=
    walkOfAdjChain slice hslice_ne hslice_ch
  have hr_supp : r.support = slice := walkOfAdjChain_support slice hslice_ne hslice_ch
  have hr_path : r.IsPath := walkOfAdjChain_isPath hslice_ne hslice_ch hslice_nd
  have hr_len : 2 ≤ r.length := by
    have h1 : r.support.length = r.length + 1 := Walk.length_support r
    rw [hr_supp, hslice_len] at h1
    omega
  have hhead_eq : slice.head hslice_ne = q.support[k - 1]'(by omega) := by
    rw [List.head_eq_getElem_zero, hslice_get 0 (by omega)]; simp only [Nat.add_zero]
  have hlast_eq : slice.getLast hslice_ne = q.support[m]'hm_lt := by
    rw [List.getLast_eq_getElem, hslice_get (slice.length - 1) (by omega)]
    exact list_getElem_eq _ _ (by omega)
  refine ⟨slice.head hslice_ne, slice.getLast hslice_ne, r,
    hhead_eq ▸ hkm1_in, hlast_eq ▸ hm_in, hr_path, hr_len, ?_, ?_⟩
  · intro z hz
    rw [hr_supp] at hz
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
    rw [hslice_get i hi]
    exact List.getElem_mem _
  · intro z hz hz1 hz2
    rw [hr_supp] at hz
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
    have hi0 : 0 < i := by
      by_contra h0
      have hEq0 : i = 0 := by omega
      apply hz1
      rw [List.head_eq_getElem_zero]
      exact list_getElem_eq _ _ hEq0
    have hi_last : i < slice.length - 1 := by
      by_contra hge
      have hl : i = slice.length - 1 := by omega
      apply hz2
      rw [List.getLast_eq_getElem]
      exact list_getElem_eq _ _ hl
    rw [hslice_get i hi]
    exact hm_min (k - 1 + i) (by omega) (by omega) (by omega)

end BlockSubpaths

section ConcreteExamples

private lemma cycleGraph_four_isSimpleCycleList :
    IsSimpleCycle (cycleGraph 4) ([0, 1, 2, 3] : List (Fin 4)) := by
  refine ⟨by decide, by decide, fun i hi ↦ ?_⟩
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by simp at hi; omega) with rfl | rfl | rfl | rfl
  · exact cycleGraph_adj.mpr (Or.inr rfl)
  · exact cycleGraph_adj.mpr (Or.inr rfl)
  · exact cycleGraph_adj.mpr (Or.inr rfl)
  · exact cycleGraph_adj.mpr (Or.inr rfl)

example :
    ∃ (C₁ : List (Fin 4)) (k : ℕ)
      (pTop pBot : (cycleGraph 4).Walk (0 : Fin 4) (2 : Fin 4)),
      (C₁ = ([0, 1, 2, 3] : List (Fin 4)).rotate k ∨
        C₁ = ([0, 1, 2, 3] : List (Fin 4)).reverse.rotate k) ∧
      C₁.take 3 = [0, 1, 2] ∧
      pTop.IsPath ∧ pBot.IsPath ∧
      pTop.support = [0, 1, 2] ∧
      pBot.support = 0 :: (C₁.drop 2).reverse := by
  have hC := cycleGraph_four_isSimpleCycleList
  have hL_nd : ([0, 1, 2] : List (Fin 4)).Nodup := by decide
  have hL_len : 2 ≤ ([0, 1, 2] : List (Fin 4)).length := by decide
  have hL_edges : ∀ i (hi : i + 1 < ([0, 1, 2] : List (Fin 4)).length),
      s(([0, 1, 2] : List (Fin 4))[i]'(by omega), ([0, 1, 2] : List (Fin 4))[i + 1]'hi) ∈
        cycleEdgeSet [0, 1, 2, 3] := by
    intro i hi
    have : i = 0 ∨ i = 1 := by simp at hi; omega
    rcases this with rfl | rfl
    · exact ⟨0, by decide, rfl⟩
    · exact ⟨1, by decide, rfl⟩
  obtain ⟨C₁, k, pTop, pBot, hrot, htake, hpT, hpB, hsT, hsB, -⟩ :=
    cycle_split_of_subpath hC hL_nd hL_len hL_edges
  exact ⟨C₁, k, pTop, pBot, hrot, htake, hpT, hpB, hsT, hsB⟩

private lemma k4Pendant_isBlock :
    let G : SimpleGraph (Fin 5) :=
      SimpleGraph.fromRel (fun a b ↦ (a.val < 4 ∧ b.val < 4) ∨ (a = 0 ∧ b = 4))
    let B : Set (Fin 5) := {x : Fin 5 | x.val < 4}
    G.IsBlock B := by
  intro G B
  have hadj : ∀ x y : Fin 5, G.Adj x y ↔
      x ≠ y ∧ ((x.val < 4 ∧ y.val < 4) ∨ (x = 0 ∧ y = 4) ∨ (x = 4 ∧ y = 0)) := by
    intro x y; simp [G, SimpleGraph.fromRel_adj]; tauto
  have : Nonempty B := ⟨⟨0, by decide⟩⟩
  rw [isBlock_iff]
  refine ⟨⟨fun a b ↦ ?_⟩, fun v hv ↦ ?_, fun S hS_conn hS_ncut hBS ↦ ?_⟩
  · by_cases hab : a = b
    · subst hab; exact Reachable.rfl
    · refine Adj.reachable ?_
      rw [induce_adj, hadj]
      exact ⟨fun hEq ↦ hab (Subtype.ext hEq), Or.inl ⟨a.property, b.property⟩⟩
  · rw [isCutVertex_iff_exists_forall_walk_mem_support] at hv
    obtain ⟨u, w, huv, hwv, -, hall⟩ := hv
    rcases eq_or_ne u w with rfl | huw
    · have hmem := hall Walk.nil
      simp only [Walk.support_nil, List.mem_singleton] at hmem
      exact huv hmem.symm
    · have hadjB : (G.induce B).Adj u w := by
        rw [induce_adj, hadj]
        exact ⟨fun hEq ↦ huw (Subtype.ext hEq), Or.inl ⟨u.property, w.property⟩⟩
      have hmem := hall (Walk.cons hadjB Walk.nil)
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false]
        at hmem
      rcases hmem with rfl | rfl
      · exact huv rfl
      · exact hwv rfl
  · by_contra hne
    have h4S : (4 : Fin 5) ∈ S := by
      by_contra h4
      exact hne (Set.Subset.antisymm hBS fun x hx ↦ by
        fin_cases x
        · exact (by decide : (0 : Fin 5) ∈ B)
        · exact (by decide : (1 : Fin 5) ∈ B)
        · exact (by decide : (2 : Fin 5) ∈ B)
        · exact (by decide : (3 : Fin 5) ∈ B)
        · exact (h4 hx).elim)
    have h0S : (0 : Fin 5) ∈ S := hBS (by decide : (0 : Fin 5) ∈ B)
    have h1S : (1 : Fin 5) ∈ S := hBS (by decide : (1 : Fin 5) ∈ B)
    apply hS_ncut ⟨0, h0S⟩
    rw [isCutVertex_iff_exists_forall_walk_mem_support]
    refine ⟨⟨4, h4S⟩, ⟨1, h1S⟩, fun h ↦ by injection h with h'; exact absurd h' (by decide),
      fun h ↦ by injection h with h'; exact absurd h' (by decide), hS_conn _ _, fun p ↦ ?_⟩
    by_contra h0_not
    have hstep : ∀ {x y : S} (q : (G.induce S).Walk x y), x.val = 4 → y.val ≠ 4 →
        ∃ b : S, b ∈ q.support ∧ b.val = 0 := by
      intro x y q
      induction q with
      | nil => intro hx hy; exact (hy hx).elim
      | @cons a₁ a₂ b₁ h12 q' _ =>
        intro ha1 _
        rw [induce_adj, hadj] at h12
        have ha2 : a₂.val = 0 := by
          rcases h12.2 with ⟨hlt, _⟩ | ⟨h0, _⟩ | ⟨_, h0⟩
          · exfalso; rw [ha1] at hlt; omega
          · exfalso; rw [ha1] at h0; exact absurd h0 (by decide)
          · exact h0
        exact ⟨a₂, Walk.support_cons _ _ ▸ List.mem_cons_of_mem _ q'.start_mem_support, ha2⟩
    obtain ⟨b, hb_mem, hb0⟩ := hstep p rfl (by decide : (1 : Fin 5) ≠ 4)
    exact h0_not ((Subtype.ext hb0 : b = ⟨0, h0S⟩) ▸ hb_mem)

example :
    let G : SimpleGraph (Fin 5) :=
      SimpleGraph.fromRel (fun a b ↦ (a.val < 4 ∧ b.val < 4) ∨ (a = 0 ∧ b = 4))
    let B : Set (Fin 5) := {x : Fin 5 | x.val < 4}
    G.IsBlock B ∧ ¬ G.IsCutVertex 1 ∧ G.Adj 1 2 ∧ (2 : Fin 5) ∈ B := by
  intro G B
  have hadj : ∀ x y : Fin 5, G.Adj x y ↔
      x ≠ y ∧ ((x.val < 4 ∧ y.val < 4) ∨ (x = 0 ∧ y = 4) ∨ (x = 4 ∧ y = 0)) := by
    intro x y; simp [G, SimpleGraph.fromRel_adj]; tauto
  have hB : G.IsBlock B := k4Pendant_isBlock
  have h1B : (1 : Fin 5) ∈ B := by decide
  have hncut : ¬ G.IsCutVertex 1 := by
    rw [isCutVertex_iff_exists_forall_walk_mem_support]
    rintro ⟨u, w, hu1, hw1, -, hall⟩
    have hreach0 : ∀ z : Fin 5, z ≠ 1 → ∃ q : G.Walk z 0, (1 : Fin 5) ∉ q.support := by
      intro z hz1
      by_cases hz0 : z = 0
      · subst hz0; exact ⟨Walk.nil, by simp⟩
      · have hzd : G.Adj z 0 := (hadj z 0).mpr ⟨hz0, by fin_cases z <;> simp_all⟩
        exact ⟨Walk.cons hzd Walk.nil, by simp [hz1.symm]⟩
    obtain ⟨qu, hqu⟩ := hreach0 u hu1
    obtain ⟨qw, hqw⟩ := hreach0 w hw1
    have hm := hall (qu.append qw.reverse)
    rcases (Walk.mem_support_append_iff _ _).mp hm with h1 | h2
    · exact hqu h1
    · rw [Walk.support_reverse, List.mem_reverse] at h2
      exact hqw h2
  have h12 : G.Adj 1 2 := (hadj 1 2).mpr ⟨by decide, Or.inl ⟨by decide, by decide⟩⟩
  exact ⟨hB, hncut, h12, adj_mem_block_of_not_isCutVertex hB h1B hncut h12⟩

example :
    let G := completeGraph (Fin 4)
    let B : Set (Fin 4) := {0, 1}
    ∃ (b₁ b₂ : Fin 4) (r : G.Walk b₁ b₂),
      b₁ ∈ B ∧ b₂ ∈ B ∧ r.IsPath ∧ 2 ≤ r.length ∧
      (∀ z ∈ r.support, z ≠ b₁ → z ≠ b₂ → z ∉ B) := by
  intro G B
  have h02 : G.Adj 0 2 := by decide
  have h21 : G.Adj 2 1 := by decide
  let q : G.Walk 0 1 := Walk.cons h02 (Walk.cons h21 Walk.nil)
  have hq : q.IsPath := by
    rw [Walk.isPath_def]
    simp only [q, Walk.support_cons, Walk.support_nil]
    decide
  obtain ⟨b₁, b₂, r, hb1, hb2, hr, hlen, -, hint⟩ :=
    exists_subpath_outside (G := G) (B := B) (by simp [B]) (by simp [B]) q hq
      ⟨2, by simp [q], by simp [B]⟩
  exact ⟨b₁, b₂, r, hb1, hb2, hr, hlen, hint⟩

end ConcreteExamples

end PaperLib.SimpleGraph
