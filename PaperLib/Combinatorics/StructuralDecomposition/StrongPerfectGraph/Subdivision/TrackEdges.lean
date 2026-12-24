/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Defs
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Counting

/-!
# The edges of a track by position

The edges of a track are the pairs of consecutive entries. This file names the edge at a given
position and collects facts about the first and last edges, the edges of a piece of a track, and the
line graph of a track.

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- The edge of the list `q` between the entries at positions `i` and `i + 1`. -/
@[expose] def trackEdgeAt {W : Type*} (q : List W) (i : Fin (q.length - 1)) : Sym2 W :=
  s(q[i.val]'(by have := i.isLt; omega), q[i.val + 1]'(by have := i.isLt; omega))

/-- A three-vertex track has exactly two edges. -/
theorem trackEdges_triple {W : Type*} (a b c : W) :
    trackEdges [a, b, c] = {s(a, b), s(b, c)} := by
  ext e
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hlen : ([a, b, c] : List W).length = 3 := rfl
    have hi0 : i = 0 ∨ i = 1 := by omega
    rcases hi0 with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨0, by simp, rfl⟩
    · exact ⟨1, by simp, rfl⟩

/-- A track with two distinct ends has at least two vertices. -/
theorem two_le_length_of_isTrackFrom_ne {W : Type*} {H : SimpleGraph W} {q : List W} {u
    v : W}
    (h : IsTrackFrom H q u v) (huv : u ≠ v) : 2 ≤ q.length := by
  by_contra hc
  have h0 : 0 < q.length := by
    rcases q with _ | ⟨a, l⟩
    · exact absurd rfl h.1.1
    · simp
  have h1 : q.length = 1 := by omega
  have e0 : q[0]'h0 = u := track_head h h0
  have e1 : q[q.length - 1]'(by omega) = v :=
    track_getLast h h0
  apply huv
  rw [← e0, ← e1]
  exact (getElem_eq_of_index_eq q (by omega) _ _).symm

/-- In a list without repeated entries, different positions give different edges. -/
theorem trackEdgeAt_injective {W : Type*} (q : List W) (hnd : q.Nodup) :
    Function.Injective (trackEdgeAt q) := by
  intro i j hij
  rcases Sym2.eq_iff.mp hij with ⟨h1, -⟩ | ⟨h1, h2⟩
  · exact Fin.val_injective (hnd.getElem_inj_iff.mp h1)
  · have h1' := hnd.getElem_inj_iff.mp h1
    have h2' := hnd.getElem_inj_iff.mp h2
    exact Fin.val_injective (by omega)

/-- No edge of a list without repeated entries is a loop. -/
theorem trackEdges_disjoint_diag {W : Type*} (q : List W) (hnd : q.Nodup) :
    Disjoint (trackEdges q) (@Sym2.diagSet W) := by
  rw [Set.disjoint_left]
  intro e he hdiag
  obtain ⟨i, hi, rfl⟩ := he
  rw [Sym2.mem_diagSet, Sym2.mk_isDiag_iff] at hdiag
  exact (by omega : i ≠ i + 1) (hnd.getElem_inj_iff.mp hdiag)

/-- The edges of a list are the edges at its positions. -/
theorem trackEdges_eq_range {W : Type*} (q : List W) :
    trackEdges q = Set.range (trackEdgeAt q) := by
  ext e
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨⟨i, by omega⟩, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i.val, by have := i.isLt; omega, rfl⟩

/-- A vertex on both the first and the second edge of a track with at least three vertices is its
second vertex. -/
theorem second_vertex_eq {W : Type*} {D : SimpleGraph W} {t : List W} (ht : IsTrackList D t)
    (h3 : 3 ≤ t.length) {c : W}
    (h1 : c ∈ s(t[0]'(by omega), t[1]'(by omega)))
    (h2 : c ∈ s(t[1]'(by omega), t[2]'(by omega))) :
    t[1]'(by omega) = c := by
  have hnd := ht.nodup
  rcases Sym2.mem_iff.mp h1 with hc0 | hc1
  · rcases Sym2.mem_iff.mp h2 with hc1 | hc2
    · exact hc1.symm
    · exact absurd (hnd.getElem_inj_iff.mp (hc0.symm.trans hc2)) (by omega)
  · exact hc1.symm

/-- An injective map of edges preserves and reflects adjacency in the line graph. -/
theorem lineGraph_map_adj_iff {A W : Type*} (Theta : SimpleGraph A)
    (D : SimpleGraph W) (r : A → W) (hr : Function.Injective r)
    (hedge : ∀ e : Theta.edgeSet, Sym2.map r (e : Sym2 A) ∈ D.edgeSet)
    (e f : Theta.edgeSet) :
    D.lineGraph.Adj ⟨Sym2.map r (e : Sym2 A), hedge e⟩
        ⟨Sym2.map r (f : Sym2 A), hedge f⟩ ↔
      Theta.lineGraph.Adj e f := by
  rw [SimpleGraph.lineGraph_adj_iff_exists, SimpleGraph.lineGraph_adj_iff_exists]
  constructor
  · rintro ⟨hne, v, hve, hvf⟩
    refine ⟨?_, ?_⟩
    · intro hef
      apply hne
      apply Subtype.ext
      rw [hef]
    · obtain ⟨a, hae, hav⟩ := Sym2.mem_map.mp hve
      obtain ⟨b, hbf, hbv⟩ := Sym2.mem_map.mp hvf
      have hab : a = b := hr (hav.trans hbv.symm)
      subst b
      exact ⟨a, hae, hbf⟩
  · rintro ⟨hne, a, hae, haf⟩
    refine ⟨?_, r a, Sym2.mem_map.mpr ⟨a, hae, rfl⟩,
      Sym2.mem_map.mpr ⟨a, haf, rfl⟩⟩
    intro hef
    apply hne
    apply Subtype.ext
    exact Sym2.map.injective hr (congrArg Subtype.val hef)

/-- The edges of a piece of a list are edges of the list. -/
theorem trackEdges_slice_subset {W : Type*} (q : List W) {a b : ℕ}
    (hb : b < q.length) (hab : a ≤ b) :
    trackEdges ((q.drop a).take (b - a + 1)) ⊆ trackEdges q := by
  rintro e ⟨i, hi, rfl⟩
  have hlen := length_slice q hab hb
  have hia : a + i + 1 < q.length := by omega
  refine ⟨a + i, hia, ?_⟩
  rw [getElem_slice q (by omega),
    getElem_slice q hi]
  congr 2

/-- The only edge of a track incident with its first vertex is its first edge. -/
theorem head_edge_unique {W : Type*} {H : SimpleGraph W} {q : List W} (hq : IsTrackList H q)
    (h2 : 2 ≤ q.length) {e : Sym2 W} (he : e ∈ trackEdges q)
    (hmem : q[0]'(by omega) ∈ e) :
    e = s(q[0]'(by omega), q[1]'(by omega)) := by
  classical
  obtain ⟨k, hk, rfl⟩ := he
  rcases Sym2.mem_iff.mp hmem with h | h
  · have hki : (0 : ℕ) = k := hq.2.1.getElem_inj_iff.mp h
    subst k
    rfl
  · have hki : (0 : ℕ) = k + 1 := hq.2.1.getElem_inj_iff.mp h
    omega

/-- The only edge of a track incident with its last vertex is its last edge. -/
theorem last_edge_unique {W : Type*} {H : SimpleGraph W} {q : List W} (hq : IsTrackList H q)
    (h2 : 2 ≤ q.length) {e : Sym2 W} (he : e ∈ trackEdges q)
    (hmem : q[q.length - 1]'(by omega) ∈ e) :
    e = s(q[q.length - 2]'(by omega), q[q.length - 2 + 1]'(by omega)) := by
  classical
  obtain ⟨k, hk, rfl⟩ := he
  rcases Sym2.mem_iff.mp hmem with h | h
  · have hki : q.length - 1 = k := hq.2.1.getElem_inj_iff.mp h
    omega
  · have hki : q.length - 1 = k + 1 := hq.2.1.getElem_inj_iff.mp h
    have hk' : k = q.length - 2 := by omega
    subst k
    rfl

/-- Two edges along a duplicate-free list `q` are adjacent in `D.lineGraph` iff their indices are
consecutive. -/
theorem lineGraph_trackEdgeAt_adj_iff {W : Type*} (D : SimpleGraph W) (q : List W)
    (hnd : q.Nodup) (hedge : ∀ i : Fin (q.length - 1), trackEdgeAt q i ∈ D.edgeSet)
    (i j : Fin (q.length - 1)) :
    D.lineGraph.Adj ⟨trackEdgeAt q i, hedge i⟩ ⟨trackEdgeAt q j, hedge j⟩ ↔
      (i.val + 1 = j.val ∨ j.val + 1 = i.val) := by
  rw [SimpleGraph.lineGraph_adj_iff_exists]
  constructor
  · rintro ⟨hne, v, hvi, hvj⟩
    dsimp [trackEdgeAt] at hvi hvj
    rcases Sym2.mem_iff.mp hvi with hvi | hvi <;>
      rcases Sym2.mem_iff.mp hvj with hvj | hvj
    · have hidx := hnd.getElem_inj_iff.mp (hvi.symm.trans hvj)
      have hij : i = j := Fin.val_injective hidx
      subst j
      exact (hne rfl).elim
    · right
      exact hnd.getElem_inj_iff.mp (hvj.symm.trans hvi)
    · left
      exact hnd.getElem_inj_iff.mp (hvi.symm.trans hvj)
    · have hidx := hnd.getElem_inj_iff.mp (hvi.symm.trans hvj)
      have hijv : i.val = j.val := by omega
      have hij : i = j := Fin.val_injective hijv
      subst j
      exact (hne rfl).elim
  · intro hij
    have hne : (⟨trackEdgeAt q i, hedge i⟩ : D.edgeSet) ≠
        ⟨trackEdgeAt q j, hedge j⟩ := by
      intro h
      have hv : trackEdgeAt q i = trackEdgeAt q j := congrArg Subtype.val h
      have heq := trackEdgeAt_injective q hnd hv
      have : i.val = j.val := congrArg Fin.val heq
      omega
    rcases hij with hij | hij
    · refine ⟨hne, q[i.val + 1]'(by have := i.isLt; omega), Sym2.mem_mk_right _ _, ?_⟩
      dsimp [trackEdgeAt]
      apply Sym2.mem_iff.mpr
      left
      exact hnd.getElem_inj_iff.mpr hij
    · refine ⟨hne, q[j.val + 1]'(by have := j.isLt; omega), ?_, Sym2.mem_mk_right _ _⟩
      dsimp [trackEdgeAt]
      apply Sym2.mem_iff.mpr
      left
      exact hnd.getElem_inj_iff.mpr hij

end PaperLib.PerfectGraph
