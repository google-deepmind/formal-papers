/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Hyperprism.FromEvenPrism
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Defs
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Counting
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.TypeStar

/-!
# An explicit theta graph

This file builds the theta graph with prescribed numbers of internal vertices on its three tracks,
on an explicit vertex type and then on `Fin`. It indexes the edges of the three tracks and matches
them with the vertices of the paths of a prism. This gives an isomorphism from the line graph of the
theta graph to the prism.

## Main definitions

* `RawThetaVertex`: the vertex type of the explicit theta graph
* `RawThetaVertex.left`: the first end of the theta graph
* `RawThetaVertex.right`: the second end of the theta graph
* `RawThetaVertex.mid`: an internal vertex of a track
* `rawThetaTrack`: a track of the theta graph
* `rawThetaEdges`: the edges of the three tracks
* `rawTheta`: the explicit theta graph
* `ThetaEdgeIndex`: the index type for edges of the three tracks
* `rawThetaEdgeAt`: the edge at a given index
* `rawThetaIndexedEdge`: the same edge as an element of the edge set
* `rungSize`: the length of a path of a prism
* `rungVertex`: the vertex of a prism at a given index
* `rungInK`: the same vertex as an element of the prism vertex set
* `rawPrismIso`: the line graph of the theta graph is the prism
* `rawThetaFinEquiv`: the vertices of the theta graph as a `Fin` type
* `rawThetaFin`: the theta graph on `Fin`
* `rawThetaFinLeft`: the first end on `Fin`
* `rawThetaFinRight`: the second end on `Fin`
* `rawThetaFinTrack`: a track on `Fin`
* `IsRawThetaDatum`: the vertex and edge conditions of a theta graph

## Main results

* `rawPrismIso_rawThetaIndexedEdge`: the isomorphism matches indices
* `isRawThetaDatum_rawThetaFin`: the theta graph on `Fin` is a theta graph

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- The vertex type of the theta graph with `n i` internal vertices on track `i`. -/
abbrev RawThetaVertex (n : Fin 3 → ℕ) := Fin 2 ⊕ Σ i : Fin 3, Fin (n i)

/-- The first end of the theta graph. -/
@[expose] def RawThetaVertex.left (n : Fin 3 → ℕ) : RawThetaVertex n := Sum.inl 0
/-- The second end of the theta graph. -/
@[expose] def RawThetaVertex.right (n : Fin 3 → ℕ) : RawThetaVertex n := Sum.inl 1
/-- The `k`-th internal vertex on track `i`. -/
def RawThetaVertex.mid (n : Fin 3 → ℕ) (i : Fin 3) (k : Fin (n i)) : RawThetaVertex n :=
  Sum.inr ⟨i, k⟩

/-- Track `i` of the theta graph, from the first end to the second end through `n i` internal
vertices. -/
@[expose] def rawThetaTrack (n : Fin 3 → ℕ) (i : Fin 3) : List (RawThetaVertex n) :=
  [RawThetaVertex.left n] ++ (List.finRange (n i)).map (RawThetaVertex.mid n i) ++
      [RawThetaVertex.right n]

/-- The theta graph has `n 0 + n 1 + n 2 + 2` vertices. -/
theorem card_rawThetaVertex (n : Fin 3 → ℕ) :
    Fintype.card (RawThetaVertex n) = n 0 + n 1 + n 2 + 2 := by
  simp only [RawThetaVertex, Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma,
    Fin.sum_univ_three]
  omega

/-- Track `i` has `n i + 2` vertices. -/
theorem rawThetaTrack_length (n : Fin 3 → ℕ) (i : Fin 3) : (rawThetaTrack n i).length = n i +
    2 := by
  simp only [rawThetaTrack, List.length_append, List.length_cons, List.length_nil,
    List.length_map, List.length_finRange]
  omega

private theorem q_interior (n : Fin 3 → ℕ) (i : Fin 3) : trackInterior (rawThetaTrack n i) =
    (List.finRange (n i)).map (RawThetaVertex.mid n i) := by
  simp only [rawThetaTrack, trackInterior, List.cons_append, List.nil_append, List.tail_cons,
    List.dropLast_concat]

private theorem q_nodup (n : Fin 3 → ℕ) (i : Fin 3) : (rawThetaTrack n i).Nodup := by
  have hmid : Function.Injective (RawThetaVertex.mid n i) := by
    intro k l h
    apply Fin.ext
    have hv := congrArg (fun z : RawThetaVertex n =>
      match z with
      | Sum.inl _ => 0
      | Sum.inr z => z.2.val + 1) h
    simp only [RawThetaVertex.mid] at hv
    omega
  have hm : ((List.finRange (n i)).map (RawThetaVertex.mid n i)).Nodup :=
    (List.nodup_finRange _).map hmid
  rw [rawThetaTrack, List.singleton_append, List.cons_append, List.nodup_cons]
  refine ⟨?_, ?_⟩
  · simp only [List.mem_append, List.mem_map, List.mem_singleton, not_or]
    refine ⟨fun ⟨k, _, hk⟩ => Sum.inr_ne_inl hk, fun h => ?_⟩
    exact (by decide : (0 : Fin 2) ≠ 1) (Sum.inl_injective h)
  · rw [List.nodup_append]
    refine ⟨hm, List.nodup_singleton _, ?_⟩
    intro x hx y hy
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp hx
    rw [List.mem_singleton.mp hy]
    exact Sum.inr_ne_inl

private theorem q_head (n : Fin 3 → ℕ) (i : Fin 3) : (rawThetaTrack n i).head? = some
    (RawThetaVertex.left n) := by
  simp only [rawThetaTrack, List.cons_append, List.head?_cons]

private theorem q_last (n : Fin 3 → ℕ) (i : Fin 3) : (rawThetaTrack n i).getLast? = some
    (RawThetaVertex.right n) := by
  simp only [rawThetaTrack, List.singleton_append, List.getLast?_concat]

/-- The edges of the three tracks. -/
@[expose] def rawThetaEdges (n : Fin 3 → ℕ) : Set (Sym2 (RawThetaVertex n)) :=
  ⋃ i : Fin 3, trackEdges (rawThetaTrack n i)

/-- The theta graph whose edges are those of the three tracks. -/
@[expose] def rawTheta (n : Fin 3 → ℕ) : SimpleGraph (RawThetaVertex n) :=
  SimpleGraph.fromEdgeSet (rawThetaEdges n)

private theorem edges_disjoint_diag (n : Fin 3 → ℕ) :
    Disjoint (rawThetaEdges n) (Sym2.diagSet : Set (Sym2 (RawThetaVertex n))) := by
  rw [Set.disjoint_left]
  intro e he hd
  simp only [rawThetaEdges, Set.mem_iUnion] at he
  obtain ⟨i, k, hk, rfl⟩ := he
  rw [Sym2.mem_diagSet, Sym2.mk_isDiag_iff] at hd
  have hidx := (q_nodup n i).getElem_inj_iff.mp hd
  omega

/-- The edge set of the theta graph is the set of edges of the three tracks. -/
private theorem rawTheta_edgeSet (n : Fin 3 → ℕ) : (rawTheta n).edgeSet = rawThetaEdges n := by
  rw [rawTheta, SimpleGraph.edgeSet_fromEdgeSet]
  exact sdiff_eq_left.mpr (edges_disjoint_diag n)

private theorem q_track (n : Fin 3 → ℕ) (i : Fin 3) :
    IsTrackFrom (rawTheta n) (rawThetaTrack n i) (RawThetaVertex.left n) (RawThetaVertex.right
        n) := by
  refine ⟨⟨?_, q_nodup n i, ?_⟩, q_head n i, q_last n i⟩
  · simp only [rawThetaTrack, List.cons_append, ne_eq, reduceCtorEq,
      not_false_eq_true]
  · intro k hk
    rw [rawTheta, SimpleGraph.fromEdgeSet_adj]
    refine ⟨?_, ?_⟩
    · simp only [rawThetaEdges, Set.mem_iUnion]
      exact ⟨i, k, hk, rfl⟩
    · intro heq
      have hidx := (q_nodup n i).getElem_inj_iff.mp heq
      omega

private theorem q_interior_disjoint (n : Fin 3 → ℕ) {i j : Fin 3} (hij : i ≠ j) :
    ∀ v ∈ trackInterior (rawThetaTrack n i), v ∉ rawThetaTrack n j := by
  intro v hv hvj
  rw [q_interior] at hv
  obtain ⟨k, -, rfl⟩ := List.mem_map.mp hv
  simp only [rawThetaTrack, List.mem_append, List.mem_singleton, List.mem_map,
    RawThetaVertex.left, RawThetaVertex.right, RawThetaVertex.mid] at hvj
  rcases hvj with (h | ⟨l, -, h⟩) | h
  · exact Sum.inr_ne_inl h
  · exact hij (congrArg Sigma.fst (Sum.inr_injective h)).symm
  · exact Sum.inr_ne_inl h

private theorem q_interior_ne_ends (n : Fin 3 → ℕ) (i : Fin 3) :
    ∀ v ∈ trackInterior (rawThetaTrack n i), v ≠ RawThetaVertex.left n ∧ v ≠ RawThetaVertex.right
        n := by
  intro v hv
  rw [q_interior] at hv
  obtain ⟨k, -, rfl⟩ := List.mem_map.mp hv
  exact ⟨Sum.inr_ne_inl, Sum.inr_ne_inl⟩

private theorem q_cover (n : Fin 3 → ℕ) (v : RawThetaVertex n) :
    v = RawThetaVertex.left n ∨ v = RawThetaVertex.right n ∨ ∃ i : Fin 3, v ∈ trackInterior
        (rawThetaTrack n i) := by
  rcases v with v | v
  · fin_cases v
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · rcases v with ⟨i, k⟩
    refine Or.inr (Or.inr ⟨i, ?_⟩)
    rw [q_interior]
    exact List.mem_map.mpr ⟨k, List.mem_finRange _, rfl⟩

/-- Indices for the edges of the three tracks: a track and a position on it. -/
abbrev ThetaEdgeIndex (n : Fin 3 → ℕ) := Σ i : Fin 3, Fin (n i + 1)

/-- The edge on the track given by the first coordinate of `p` at the position given by the
second coordinate of `p`. -/
@[expose] def rawThetaEdgeAt (n : Fin 3 → ℕ) (p : ThetaEdgeIndex n) : Sym2 (RawThetaVertex n) :=
  s((rawThetaTrack n p.1)[p.2.val]'(by rw [rawThetaTrack_length]; omega),
    (rawThetaTrack n p.1)[p.2.val + 1]'(by rw [rawThetaTrack_length]; omega))

/-- Each indexed edge is an edge of the theta graph. -/
private theorem rawThetaEdgeAt_mem (n : Fin 3 → ℕ) (p : ThetaEdgeIndex n) : rawThetaEdgeAt n p ∈
    rawThetaEdges n := by
  simp only [rawThetaEdges, Set.mem_iUnion]
  exact ⟨p.1, p.2.val, by rw [rawThetaTrack_length]; omega, rfl⟩

private theorem exists_edgeIndex_of_mem_edges (n : Fin 3 → ℕ) {e : Sym2 (RawThetaVertex n)}
    (he : e ∈ rawThetaEdges n) : ∃ p : ThetaEdgeIndex n, rawThetaEdgeAt n p = e := by
  simp only [rawThetaEdges, Set.mem_iUnion] at he
  obtain ⟨i, k, hk, rfl⟩ := he
  have hk' : k < n i + 1 := by rw [rawThetaTrack_length] at hk; omega
  exact ⟨⟨i, ⟨k, hk'⟩⟩, rfl⟩

private theorem edgeAt_same_eq_iff (n : Fin 3 → ℕ) (i : Fin 3)
    (k l : Fin (n i + 1)) :
    rawThetaEdgeAt n ⟨i, k⟩ = rawThetaEdgeAt n ⟨i, l⟩ ↔ k = l := by
  constructor
  · intro h
    rw [rawThetaEdgeAt, rawThetaEdgeAt, Sym2.eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · apply Fin.ext
      exact (q_nodup n i).getElem_inj_iff.mp h1
    · have hi1 := (q_nodup n i).getElem_inj_iff.mp h1
      have hi2 := (q_nodup n i).getElem_inj_iff.mp h2
      omega
  · rintro rfl
    rfl

/-- Two different edges of the same track meet exactly when their positions are consecutive. -/
private theorem rawThetaEdgeAt_same_meet_iff (n : Fin 3 → ℕ) (i : Fin 3)
    (k l : Fin (n i + 1)) :
    (rawThetaEdgeAt n ⟨i, k⟩ ≠ rawThetaEdgeAt n ⟨i, l⟩ ∧
      ∃ v, v ∈ rawThetaEdgeAt n ⟨i, k⟩ ∧ v ∈ rawThetaEdgeAt n ⟨i, l⟩) ↔
      (k.val + 1 = l.val ∨ l.val + 1 = k.val) := by
  constructor
  · rintro ⟨hne, v, hvk, hvl⟩
    have hkl : k.val ≠ l.val := by
      intro h
      exact hne ((edgeAt_same_eq_iff n i k l).mpr (Fin.ext h))
    simp only [rawThetaEdgeAt, Sym2.mem_iff] at hvk hvl
    rcases hvk with h1 | h1 <;> rcases hvl with h2 | h2
    · have he := (q_nodup n i).getElem_inj_iff.mp (h1.symm.trans h2)
      exact False.elim (hkl he)
    · have he := (q_nodup n i).getElem_inj_iff.mp (h1.symm.trans h2)
      exact Or.inr (by omega)
    · have he := (q_nodup n i).getElem_inj_iff.mp (h1.symm.trans h2)
      exact Or.inl (by omega)
    · have he := (q_nodup n i).getElem_inj_iff.mp (h1.symm.trans h2)
      exact False.elim (hkl (by omega))
  · intro h
    refine ⟨?_, ?_⟩
    · intro heq
      have he := (edgeAt_same_eq_iff n i k l).mp heq
      rcases h with h | h <;> omega
    · rcases h with h | h
      · refine ⟨(rawThetaTrack n i)[k.val + 1]'(by rw [rawThetaTrack_length]; omega), ?_, ?_⟩
        · rw [rawThetaEdgeAt, Sym2.mem_iff]
          exact Or.inr rfl
        · rw [rawThetaEdgeAt, Sym2.mem_iff]
          exact Or.inl (by congr)
      · refine ⟨(rawThetaTrack n i)[l.val + 1]'(by rw [rawThetaTrack_length]; omega), ?_, ?_⟩
        · rw [rawThetaEdgeAt, Sym2.mem_iff]
          exact Or.inl (by congr)
        · rw [rawThetaEdgeAt, Sym2.mem_iff]
          exact Or.inr rfl

private theorem q_intersection (n : Fin 3 → ℕ) {i j : Fin 3} (hij : i ≠ j)
    {v : RawThetaVertex n} (hi : v ∈ rawThetaTrack n i) (hj : v ∈ rawThetaTrack n j) :
    v = RawThetaVertex.left n ∨ v = RawThetaVertex.right n := by
  rcases v with v | ⟨t, k⟩
  · fin_cases v
    · exact Or.inl rfl
    · exact Or.inr rfl
  · exfalso
    have hmem : ∀ s : Fin 3, (Sum.inr ⟨t, k⟩ : RawThetaVertex n) ∈ rawThetaTrack n s → t = s := by
      intro s hs
      simp only [rawThetaTrack, List.mem_append, List.mem_singleton, List.mem_map,
        RawThetaVertex.left, RawThetaVertex.right, RawThetaVertex.mid] at hs
      rcases hs with (h | ⟨l, -, h⟩) | h
      · exact (Sum.inr_ne_inl h).elim
      · exact (congrArg Sigma.fst (Sum.inr_injective h)).symm
      · exact (Sum.inr_ne_inl h).elim
    exact hij ((hmem i hi).symm.trans (hmem j hj))

private theorem q_get_eq_x_iff (n : Fin 3 → ℕ) (i : Fin 3) (k : ℕ)
    (hk : k < (rawThetaTrack n i).length) :
    (rawThetaTrack n i)[k]'hk = RawThetaVertex.left n ↔ k = 0 := by
  have h0 : (rawThetaTrack n i)[0]'(by rw [rawThetaTrack_length]; omega) =
      RawThetaVertex.left n := by
    simp only [rawThetaTrack, List.cons_append, List.getElem_cons_zero]
  constructor
  · intro h
    exact (q_nodup n i).getElem_inj_iff.mp (h.trans h0.symm)
  · rintro rfl
    exact h0

private theorem q_get_eq_y_iff (n : Fin 3 → ℕ) (i : Fin 3) (k : ℕ)
    (hk : k < (rawThetaTrack n i).length) :
    (rawThetaTrack n i)[k]'hk = RawThetaVertex.right n ↔ k = n i + 1 := by
  have hlast : (rawThetaTrack n i)[n i + 1]'(by rw [rawThetaTrack_length]; omega) =
      RawThetaVertex.right n := by
    have h := getElem_last_of_getLast? (q_last n i) (by rw [rawThetaTrack_length]; omega)
    have heq : (rawThetaTrack n i).length - 1 = n i + 1 := by rw [rawThetaTrack_length]; omega
    exact (getElem_eq_of_index_eq (rawThetaTrack n i) heq.symm _ _).trans h
  constructor
  · intro h
    exact (q_nodup n i).getElem_inj_iff.mp (h.trans hlast.symm)
  · intro h
    have he := getElem_eq_of_index_eq
      (rawThetaTrack n i) h hk (by rw [rawThetaTrack_length]; omega)
    exact he.trans hlast

private theorem edgeAt_has_interior_endpoint (n : Fin 3 → ℕ) (i : Fin 3)
    (hn : 1 ≤ n i) (k : Fin (n i + 1)) :
    ∃ v, v ∈ rawThetaEdgeAt n ⟨i, k⟩ ∧ v ∈ trackInterior (rawThetaTrack n i) := by
  by_cases hk : k.val < n i
  · refine ⟨(rawThetaTrack n i)[k.val + 1]'(by rw [rawThetaTrack_length]; omega), ?_, ?_⟩
    · rw [rawThetaEdgeAt, Sym2.mem_iff]
      exact Or.inr rfl
    · exact mem_trackInterior_getElem
        (rawThetaTrack n i) k.val (by rw [rawThetaTrack_length]; omega)
  · have hkeq : k.val = n i := by omega
    refine ⟨(rawThetaTrack n i)[k.val]'(by rw [rawThetaTrack_length]; omega), ?_, ?_⟩
    · rw [rawThetaEdgeAt, Sym2.mem_iff]
      exact Or.inl rfl
    · have hm := mem_trackInterior_getElem
        (rawThetaTrack n i) (k.val - 1) (by rw [rawThetaTrack_length]; omega)
      have hkk : k.val - 1 + 1 = k.val := by omega
      have he := getElem_eq_of_index_eq (rawThetaTrack n i) hkk
        (by rw [rawThetaTrack_length]; omega) (by rw [rawThetaTrack_length]; omega)
      rwa [he] at hm

private theorem edgeAt_cross_ne (n : Fin 3 → ℕ) {i j : Fin 3} (hij : i ≠ j)
    (hni : 1 ≤ n i) (k : Fin (n i + 1)) (l : Fin (n j + 1)) :
    rawThetaEdgeAt n ⟨i, k⟩ ≠ rawThetaEdgeAt n ⟨j, l⟩ := by
  intro heq
  obtain ⟨v, hve, hvint⟩ := edgeAt_has_interior_endpoint n i hni k
  have hve' : v ∈ rawThetaEdgeAt n ⟨j, l⟩ := by rwa [← heq]
  have hvqj : v ∈ rawThetaTrack n j := by
    rw [rawThetaEdgeAt, Sym2.mem_iff] at hve'
    rcases hve' with h | h
    · rw [h]
      exact List.getElem_mem _
    · rw [h]
      exact List.getElem_mem _
  exact q_interior_disjoint n hij v hvint hvqj

/-- Edges of two different tracks meet exactly when both are first edges or both are last edges. -/
private theorem rawThetaEdgeAt_cross_meet_iff (n : Fin 3 → ℕ) {i j : Fin 3} (hij : i ≠ j)
    (hni : 1 ≤ n i) (k : Fin (n i + 1)) (l : Fin (n j + 1)) :
    (rawThetaEdgeAt n ⟨i, k⟩ ≠ rawThetaEdgeAt n ⟨j, l⟩ ∧
      ∃ v, v ∈ rawThetaEdgeAt n ⟨i, k⟩ ∧ v ∈ rawThetaEdgeAt n ⟨j, l⟩) ↔
      ((k.val = 0 ∧ l.val = 0) ∨ (k.val = n i ∧ l.val = n j)) := by
  constructor
  · rintro ⟨-, v, hvk, hvl⟩
    have hvqi : v ∈ rawThetaTrack n i := by
      rw [rawThetaEdgeAt, Sym2.mem_iff] at hvk
      rcases hvk with h | h <;> rw [h] <;> exact List.getElem_mem _
    have hvqj : v ∈ rawThetaTrack n j := by
      rw [rawThetaEdgeAt, Sym2.mem_iff] at hvl
      rcases hvl with h | h <;> rw [h] <;> exact List.getElem_mem _
    rcases q_intersection n hij hvqi hvqj with hxv | hyv
    · left
      constructor
      · rw [rawThetaEdgeAt, Sym2.mem_iff] at hvk
        rcases hvk with h | h
        · exact (q_get_eq_x_iff n i k.val _).mp (h.symm.trans hxv)
        · have he := (q_get_eq_x_iff n i (k.val + 1) _).mp (h.symm.trans hxv)
          omega
      · rw [rawThetaEdgeAt, Sym2.mem_iff] at hvl
        rcases hvl with h | h
        · exact (q_get_eq_x_iff n j l.val _).mp (h.symm.trans hxv)
        · have he := (q_get_eq_x_iff n j (l.val + 1) _).mp (h.symm.trans hxv)
          omega
    · right
      constructor
      · rw [rawThetaEdgeAt, Sym2.mem_iff] at hvk
        rcases hvk with h | h
        · have he := (q_get_eq_y_iff n i k.val _).mp (h.symm.trans hyv)
          omega
        · have he := (q_get_eq_y_iff n i (k.val + 1) _).mp (h.symm.trans hyv)
          omega
      · rw [rawThetaEdgeAt, Sym2.mem_iff] at hvl
        rcases hvl with h | h
        · have he := (q_get_eq_y_iff n j l.val _).mp (h.symm.trans hyv)
          omega
        · have he := (q_get_eq_y_iff n j (l.val + 1) _).mp (h.symm.trans hyv)
          omega
  · intro h
    refine ⟨edgeAt_cross_ne n hij hni k l, ?_⟩
    rcases h with ⟨hk, hl⟩ | ⟨hk, hl⟩
    · refine ⟨RawThetaVertex.left n, ?_, ?_⟩
      · rw [rawThetaEdgeAt, Sym2.mem_iff]
        exact Or.inl ((q_get_eq_x_iff n i k.val _).mpr hk).symm
      · rw [rawThetaEdgeAt, Sym2.mem_iff]
        exact Or.inl ((q_get_eq_x_iff n j l.val _).mpr hl).symm
    · refine ⟨RawThetaVertex.right n, ?_, ?_⟩
      · rw [rawThetaEdgeAt, Sym2.mem_iff]
        exact Or.inr ((q_get_eq_y_iff n i (k.val + 1) _).mpr (by omega)).symm
      · rw [rawThetaEdgeAt, Sym2.mem_iff]
        exact Or.inr ((q_get_eq_y_iff n j (l.val + 1) _).mpr (by omega)).symm

/-- The edge indexed by `p`, as an element of the edge set. -/
@[expose] def rawThetaIndexedEdge (n : Fin 3 → ℕ) (p : ThetaEdgeIndex n) : (rawTheta n).edgeSet :=
  ⟨rawThetaEdgeAt n p, by rw [rawTheta_edgeSet]; exact rawThetaEdgeAt_mem n p⟩

/-- If every track has an internal vertex, each edge has exactly one index. -/
private theorem rawThetaIndexedEdge_bijective (n : Fin 3 → ℕ) (hn : ∀ i, 1 ≤ n i) :
    Function.Bijective (rawThetaIndexedEdge n) := by
  constructor
  · rintro ⟨i, k⟩ ⟨j, l⟩ h
    have he : rawThetaEdgeAt n ⟨i, k⟩ = rawThetaEdgeAt n ⟨j, l⟩ := Subtype.mk.inj h
    by_cases hij : i = j
    · subst j
      have hkl := (edgeAt_same_eq_iff n i k l).mp he
      subst l
      rfl
    · exact False.elim (edgeAt_cross_ne n hij (hn i) k l he)
  · intro e
    have he : (e : Sym2 (RawThetaVertex n)) ∈ rawThetaEdges n := by
      rw [← rawTheta_edgeSet]
      exact e.2
    obtain ⟨p, hp⟩ := exists_edgeIndex_of_mem_edges n he
    exact ⟨p, Subtype.ext hp⟩

/-- The bijection between indices and edges, when every track has an internal vertex. -/
private noncomputable def rawThetaEdgeEquiv (n : Fin 3 → ℕ) (hn : ∀ i, 1 ≤ n i) :
    ThetaEdgeIndex n ≃ (rawTheta n).edgeSet :=
  Equiv.ofBijective (rawThetaIndexedEdge n) (rawThetaIndexedEdge_bijective n hn)

/-- The bijection sends an index to its edge. -/
private theorem rawThetaEdgeEquiv_apply (n : Fin 3 → ℕ) (hn : ∀ i, 1 ≤ n i)
    (p : ThetaEdgeIndex n) : rawThetaEdgeEquiv n hn p = rawThetaIndexedEdge n p := rfl

/-- The length of the `i`-th path of a prism. -/
@[expose] def rungSize {V : Type*} (R : Fin 3 → List V) (i : Fin 3) : ℕ :=
  pathLength (R i)

/-- The `i`-th path of a prism has `rungSize R i + 1` vertices. -/
theorem rungSize_add_one {V : Type*} {G : SimpleGraph V} {a b : Fin 3 → V}
    {R : Fin 3 → List V} (hprism : FormPrism G a b (R 0) (R 1) (R 2))
    (i : Fin 3) : rungSize R i + 1 = (R i).length := by
  have h2 := formPrism_two_le_length hprism i
  rw [rungSize, pathLength.eq_1]
  omega

/-- Each path of a prism has length at least one. -/
private theorem one_le_rungSize {V : Type*} {G : SimpleGraph V} {a b : Fin 3 → V}
    {R : Fin 3 → List V} (hprism : FormPrism G a b (R 0) (R 1) (R 2)) :
    ∀ i, 1 ≤ rungSize R i := by
  intro i
  have h2 := formPrism_two_le_length hprism i
  rw [rungSize, pathLength.eq_1]
  omega

/-- The vertex of path `R p.fst` at the position given by the second coordinate of `p`. -/
@[expose] def rungVertex {V : Type*} (R : Fin 3 → List V)
    (h2 : ∀ i, 2 ≤ (R i).length) (p : ThetaEdgeIndex (rungSize R)) : V :=
  (R p.1)[p.2.val]'(by
    have hp : p.2.val < pathLength (R p.1) + 1 := p.2.isLt
    have hlen := pathLength.eq_1 (R p.1)
    have hi := h2 p.1
    omega)

/-- The indexed vertex lies on its path. -/
private theorem rungVertex_mem {V : Type*} (R : Fin 3 → List V)
    (h2 : ∀ i, 2 ≤ (R i).length) (p : ThetaEdgeIndex (rungSize R)) :
    rungVertex R h2 p ∈ R p.1 := by
  exact List.getElem_mem _

/-- The vertex of path `i` at position `k` is `a i` exactly when `k = 0`. -/
private theorem rungVertex_eq_a_iff {V : Type*} {G : SimpleGraph V} {a b : Fin 3 → V}
    {R : Fin 3 → List V} (hprism : FormPrism G a b (R 0) (R 1) (R 2))
    (i : Fin 3) (k : Fin (rungSize R i + 1)) :
    rungVertex R (formPrism_two_le_length hprism) ⟨i, k⟩ = a i ↔ k.val = 0 := by
  have ⟨⟨_, hnd, _⟩, hhead?, _⟩ := formPrism_path hprism i
  have h0 : (R i)[0]'(by have := formPrism_two_le_length hprism i; omega) = a i :=
    getElem_zero_of_head? hhead? (by have := formPrism_two_le_length hprism i; omega)
  constructor
  · intro h
    exact hnd.getElem_inj_iff.mp (h.trans h0.symm)
  · intro hk
    have he := getElem_eq_of_index_eq
      (R i) hk (by rw [← rungSize_add_one hprism i]; exact k.isLt)
      (by have := formPrism_two_le_length hprism i; omega)
    exact he.trans h0

/-- The vertex of path `i` at position `k` is `b i` exactly when `k` is the last position. -/
private theorem rungVertex_eq_b_iff {V : Type*} {G : SimpleGraph V} {a b : Fin 3 → V}
    {R : Fin 3 → List V} (hprism : FormPrism G a b (R 0) (R 1) (R 2))
    (i : Fin 3) (k : Fin (rungSize R i + 1)) :
    rungVertex R (formPrism_two_le_length hprism) ⟨i, k⟩ = b i ↔
      k.val = rungSize R i := by
  have ⟨⟨_, hnd, _⟩, _, hlast?⟩ := formPrism_path hprism i
  have hlast :
      (R i)[rungSize R i]'(by rw [← rungSize_add_one hprism i]; omega) = b i := by
    have h := getElem_last_of_getLast? hlast? (by have := formPrism_two_le_length hprism i; omega)
    have heq : (R i).length - 1 = rungSize R i := by
      rw [rungSize, pathLength.eq_1]
    exact (getElem_eq_of_index_eq (R i) heq.symm _ _).trans h
  constructor
  · intro h
    exact hnd.getElem_inj_iff.mp (h.trans hlast.symm)
  · intro hk
    have he := getElem_eq_of_index_eq
      (R i) hk (by rw [← rungSize_add_one hprism i]; exact k.isLt)
      (by rw [← rungSize_add_one hprism i]; omega)
    exact he.trans hlast

/-- The prism vertex indexed by `p`, as an element of the prism vertex set `K`. -/
@[expose] def rungInK {V : Type*} {G : SimpleGraph V} (a b : Fin 3 → V)
    (R : Fin 3 → List V) (K : Set V)
    (hprism : FormPrism G a b (R 0) (R 1) (R 2))
    (hK : K = {v : V | v ∈ R 0} ∪ {v : V | v ∈ R 1} ∪ {v : V | v ∈ R 2})
    (p : ThetaEdgeIndex (rungSize R)) : K :=
  ⟨rungVertex R (formPrism_two_le_length hprism) p, by
    rw [hK]
    rcases p with ⟨i, k⟩
    fin_cases i
    · exact Or.inl (Or.inl (rungVertex_mem R _ ⟨0, k⟩))
    · exact Or.inl (Or.inr (rungVertex_mem R _ ⟨1, k⟩))
    · exact Or.inr (rungVertex_mem R _ ⟨2, k⟩)⟩

/-- Each vertex of the prism has exactly one index. -/
private theorem rungInK_bijective {V : Type*} {G : SimpleGraph V} (a b : Fin 3 → V)
    (R : Fin 3 → List V) (K : Set V)
    (hprism : FormPrism G a b (R 0) (R 1) (R 2))
    (hK : K = {v : V | v ∈ R 0} ∪ {v : V | v ∈ R 1} ∪ {v : V | v ∈ R 2}) :
    Function.Bijective (rungInK a b R K hprism hK) := by
  constructor
  · rintro ⟨i, k⟩ ⟨j, l⟩ h
    have he :
        rungVertex R (formPrism_two_le_length hprism) ⟨i, k⟩ =
          rungVertex R (formPrism_two_le_length hprism) ⟨j, l⟩ := Subtype.mk.inj h
    by_cases hij : i = j
    · subst j
      have ⟨⟨_, hnd, _⟩, _, _⟩ := formPrism_path hprism i
      have hidx := hnd.getElem_inj_iff.mp he
      have hkl : k = l := Fin.ext hidx
      subst l
      rfl
    · have hmi := rungVertex_mem R (formPrism_two_le_length hprism) ⟨i, k⟩
      have hmj := rungVertex_mem R (formPrism_two_le_length hprism) ⟨j, l⟩
      rw [he] at hmi
      exact False.elim (formPrism_disjoint hprism hij _ hmi hmj)
  · intro v
    have hv : (v : V) ∈
        ({v : V | v ∈ R 0} ∪ {v : V | v ∈ R 1} ∪ {v : V | v ∈ R 2}) := by
      rw [← hK]
      exact v.2
    rcases hv with (hv | hv) | hv
    · obtain ⟨k, hk, hkv⟩ := List.getElem_of_mem hv
      have hk' : k < rungSize R 0 + 1 := by rw [rungSize_add_one hprism]; exact hk
      exact ⟨⟨0, ⟨k, hk'⟩⟩, Subtype.ext hkv⟩
    · obtain ⟨k, hk, hkv⟩ := List.getElem_of_mem hv
      have hk' : k < rungSize R 1 + 1 := by rw [rungSize_add_one hprism]; exact hk
      exact ⟨⟨1, ⟨k, hk'⟩⟩, Subtype.ext hkv⟩
    · obtain ⟨k, hk, hkv⟩ := List.getElem_of_mem hv
      have hk' : k < rungSize R 2 + 1 := by rw [rungSize_add_one hprism]; exact hk
      exact ⟨⟨2, ⟨k, hk'⟩⟩, Subtype.ext hkv⟩

/-- The bijection between `ThetaEdgeIndex (rungSize R)` and the vertex set `K` of the prism. -/
private noncomputable def rungEquiv {V : Type*} {G : SimpleGraph V} (a b : Fin 3 → V)
    (R : Fin 3 → List V) (K : Set V)
    (hprism : FormPrism G a b (R 0) (R 1) (R 2))
    (hK : K = {v : V | v ∈ R 0} ∪ {v : V | v ∈ R 1} ∪ {v : V | v ∈ R 2}) :
    ThetaEdgeIndex (rungSize R) ≃ K :=
  Equiv.ofBijective (rungInK a b R K hprism hK)
    (rungInK_bijective a b R K hprism hK)

/-- The bijection sends an index to its vertex. -/
private theorem rungEquiv_apply {V : Type*} {G : SimpleGraph V} (a b : Fin 3 → V)
    (R : Fin 3 → List V) (K : Set V)
    (hprism : FormPrism G a b (R 0) (R 1) (R 2))
    (hK : K = {v : V | v ∈ R 0} ∪ {v : V | v ∈ R 1} ∪ {v : V | v ∈ R 2})
    (p : ThetaEdgeIndex (rungSize R)) :
    rungEquiv a b R K hprism hK p = rungInK a b R K hprism hK p := rfl

/-- Graph isomorphism from the line graph of `rawTheta (rungSize R)` to the prism induced on
`K`. -/
noncomputable def rawPrismIso {V : Type*} (G : SimpleGraph V)
    (a b : Fin 3 → V) (R : Fin 3 → List V) (K : Set V)
    (hprism : FormPrism G a b (R 0) (R 1) (R 2))
    (hK : K = {v : V | v ∈ R 0} ∪ {v : V | v ∈ R 1} ∪ {v : V | v ∈ R 2}) :
    (rawTheta (rungSize R)).lineGraph ≃g G.induce K := by
  let hn : ∀ i, 1 ≤ rungSize R i := one_le_rungSize hprism
  let ee := rawThetaEdgeEquiv (rungSize R) hn
  let re := rungEquiv a b R K hprism hK
  refine { toEquiv := ee.symm.trans re, map_rel_iff' := ?_ }
  intro e f
  obtain ⟨⟨i, k⟩, rfl⟩ := ee.surjective e
  obtain ⟨⟨j, l⟩, rfl⟩ := ee.surjective f
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
  simp only [ee, re, rawThetaEdgeEquiv_apply, rungEquiv_apply]
  rw [SimpleGraph.lineGraph_adj_iff_exists, SimpleGraph.induce_adj]
  simp only [rungInK]
  have hne :
      rawThetaIndexedEdge (rungSize R) ⟨i, k⟩ ≠ rawThetaIndexedEdge (rungSize R) ⟨j, l⟩ ↔
        rawThetaEdgeAt (rungSize R) ⟨i, k⟩ ≠ rawThetaEdgeAt (rungSize R) ⟨j, l⟩ :=
    ⟨fun h hval => h (Subtype.ext hval), fun h hsub => h (congrArg Subtype.val hsub)⟩
  rw [hne]
  dsimp only [rawThetaIndexedEdge]
  by_cases hij : i = j
  · subst j
    rw [rawThetaEdgeAt_same_meet_iff]
    exact (formPrism_path hprism i).1.adj_iff
      (by rw [← rungSize_add_one hprism i]; exact k.isLt)
      (by rw [← rungSize_add_one hprism i]; exact l.isLt)
  · rw [rawThetaEdgeAt_cross_meet_iff (hij := hij) (hni := hn i)]
    rw [formPrism_cross hprism hij
      _ (rungVertex_mem R (formPrism_two_le_length hprism) ⟨i, k⟩)
      _ (rungVertex_mem R (formPrism_two_le_length hprism) ⟨j, l⟩),
      rungVertex_eq_a_iff hprism, rungVertex_eq_a_iff hprism,
      rungVertex_eq_b_iff hprism, rungVertex_eq_b_iff hprism]

/-- The isomorphism sends the edge with a given index to the prism vertex with the same index. -/
@[simp] theorem rawPrismIso_rawThetaIndexedEdge {V : Type*}
    (G : SimpleGraph V) (a b : Fin 3 → V) (R : Fin 3 → List V) (K : Set V)
    (hprism : FormPrism G a b (R 0) (R 1) (R 2))
    (hK : K = {v : V | v ∈ R 0} ∪ {v : V | v ∈ R 1} ∪ {v : V | v ∈ R 2})
    (p : ThetaEdgeIndex (rungSize R)) :
    rawPrismIso G a b R K hprism hK (rawThetaIndexedEdge (rungSize R) p) =
      rungInK a b R K hprism hK p := by
  dsimp only [rawPrismIso, RelIso.coe_fn_mk, Equiv.trans_apply]
  rw [← rawThetaEdgeEquiv_apply (rungSize R) (one_le_rungSize hprism) p,
    Equiv.symm_apply_apply, rungEquiv_apply]

/-- The bijection between the vertices of the theta graph and `Fin (n 0 + n 1 + n 2 + 2)`. -/
@[expose] noncomputable def rawThetaFinEquiv (n : Fin 3 → ℕ) :
    RawThetaVertex n ≃ Fin (n 0 + n 1 + n 2 + 2) :=
  Fintype.equivFinOfCardEq (card_rawThetaVertex n)

/-- The theta graph moved to `Fin (n 0 + n 1 + n 2 + 2)`. -/
@[expose] noncomputable def rawThetaFin (n : Fin 3 → ℕ) :
    SimpleGraph (Fin (n 0 + n 1 + n 2 + 2)) :=
  (rawTheta n).map (rawThetaFinEquiv n).toEmbedding

/-- The first end of the theta graph on `Fin`. -/
@[expose] noncomputable def rawThetaFinLeft (n : Fin 3 → ℕ) : Fin (n 0 + n 1 + n 2 + 2) :=
  rawThetaFinEquiv n (RawThetaVertex.left n)

/-- The second end of the theta graph on `Fin`. -/
@[expose] noncomputable def rawThetaFinRight (n : Fin 3 → ℕ) : Fin (n 0 + n 1 + n 2 + 2) :=
  rawThetaFinEquiv n (RawThetaVertex.right n)

/-- Track `i` of the theta graph on `Fin`. -/
@[expose] noncomputable def rawThetaFinTrack (n : Fin 3 → ℕ) (i : Fin 3) :
    List (Fin (n 0 + n 1 + n 2 + 2)) :=
  (rawThetaTrack n i).map (rawThetaFinEquiv n)

/-- The vertex/edge clauses of a theta presentation, before tying its edges to a prism. -/
@[expose] def IsRawThetaDatum {W : Type*} (Theta : SimpleGraph W) (xx yy : W)
    (Q : Fin 3 → List W) : Prop :=
  xx ≠ yy ∧
  (∀ i : Fin 3, IsTrackFrom Theta (Q i) xx yy) ∧
  (∀ i : Fin 3, 2 ≤ (Q i).length) ∧
  (∀ i j : Fin 3, i ≠ j → ∀ v ∈ trackInterior (Q i), v ∉ Q j) ∧
  (∀ i : Fin 3, ∀ v ∈ trackInterior (Q i), v ≠ xx ∧ v ≠ yy) ∧
  (∀ v : W, v = xx ∨ v = yy ∨ ∃ i : Fin 3, v ∈ trackInterior (Q i)) ∧
  Theta.edgeSet = ⋃ i : Fin 3, trackEdges (Q i)

/-- The theta graph on `Fin` satisfies the vertex and edge conditions of a theta graph. -/
theorem isRawThetaDatum_rawThetaFin (n : Fin 3 → ℕ) :
    IsRawThetaDatum (rawThetaFin n) (rawThetaFinLeft n) (rawThetaFinRight n) (rawThetaFinTrack
        n) := by
  let psi : rawTheta n ≃g rawThetaFin n := SimpleGraph.Iso.map (rawThetaFinEquiv n) (rawTheta n)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h' : RawThetaVertex.left n = RawThetaVertex.right n :=
      (rawThetaFinEquiv n).injective h
    exact (by decide : (0 : Fin 2) ≠ 1) (Sum.inl_injective h')
  · intro i
    exact isTrackFrom_map psi (q_track n i)
  · intro i
    simp only [rawThetaFinTrack, List.length_map, rawThetaTrack_length]
    omega
  · intro i j hij v hv hvj
    rw [rawThetaFinTrack, trackInterior_map] at hv
    rw [rawThetaFinTrack] at hvj
    obtain ⟨v0, hv0, rfl⟩ := List.mem_map.mp hv
    obtain ⟨w0, hw0, heq⟩ := List.mem_map.mp hvj
    exact q_interior_disjoint n hij v0 hv0
      ((rawThetaFinEquiv n).injective heq ▸ hw0)
  · intro i v hv
    rw [rawThetaFinTrack, trackInterior_map] at hv
    obtain ⟨v0, hv0, rfl⟩ := List.mem_map.mp hv
    obtain ⟨hx0, hy0⟩ := q_interior_ne_ends n i v0 hv0
    exact ⟨fun h => hx0 ((rawThetaFinEquiv n).injective h),
      fun h => hy0 ((rawThetaFinEquiv n).injective h)⟩
  · intro v
    rcases q_cover n ((rawThetaFinEquiv n).symm v) with hx0 | hy0 | ⟨i, hi⟩
    · exact Or.inl (by
        simpa only [rawThetaFinLeft, Equiv.apply_symm_apply] using
          congrArg (rawThetaFinEquiv n) hx0)
    · exact Or.inr (Or.inl (by
        simpa only [rawThetaFinRight, Equiv.apply_symm_apply] using
          congrArg (rawThetaFinEquiv n) hy0))
    · refine Or.inr (Or.inr ⟨i, ?_⟩)
      rw [rawThetaFinTrack, trackInterior_map]
      exact List.mem_map.mpr ⟨(rawThetaFinEquiv n).symm v, hi, Equiv.apply_symm_apply _ v⟩
  · rw [← edgeSet_image_of_iso psi,
      rawTheta_edgeSet]
    ext e
    constructor
    · rintro ⟨d, hd, rfl⟩
      simp only [rawThetaEdges, Set.mem_iUnion] at hd
      obtain ⟨i, hi⟩ := hd
      simp only [Set.mem_iUnion]
      refine ⟨i, ?_⟩
      rw [rawThetaFinTrack, trackEdges_map]
      exact ⟨d, hi, rfl⟩
    · simp only [Set.mem_iUnion]
      rintro ⟨i, hi⟩
      rw [rawThetaFinTrack, trackEdges_map] at hi
      obtain ⟨d, hd, rfl⟩ := hi
      refine ⟨d, ?_, rfl⟩
      simp only [rawThetaEdges, Set.mem_iUnion]
      exact ⟨i, hd⟩

end PaperLib.PerfectGraph
