/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.SmallAttachment.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.TrackRung
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Adjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Indices
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.VertexOntoTriangle
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackEdges
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackGlue
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackSlice
import Mathlib.Tactic.TypeStar

/-!
# A path attached to a cycle of the subdivision

Let a cycle of `H` consist of a track `q` from `a` to `b` and a track from `a` to `b` through a
vertex `w` off `q`. Let `R` be a path of `G` outside the rungs of this cycle. Its first vertex sees
the two edges of the cycle at `w`, its last vertex `p` sees only edges of `q`, and `R` has no other
edge to the cycle. If `G` is Berge and `p` sees an edge of `q`, this file shows that the edges of
`q` seen by `p` are the two edges at an internal vertex of `q`.

If `p` sees two edges of `q` that do not meet, then `p` can be linked onto the triangle formed by
the first vertex of `R` and the two edges at `w`. If `p` sees only one edge of `q`, then the vertex
of `G` given to this edge can be linked onto the same triangle. Both contradict the fact that a
linked vertex sees two vertices of the triangle.

## Main results

* `TrackCycle.of_track`: a track from `a` to `b` splits at `w` and closes a cycle with `q`
* `TrackCycle.withPath_of_track`: a path reached from `w` along a further track
* `CycleWithPath.exists_star`: the edges of `q` seen by `p` are the two edges at a vertex

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
* F. Roussel, P. Rubio, *About skew partitions in minimal imperfect graphs*, J. Combin. Theory Ser.
  B 83 (2001) 171–190, doi:10.1006/jctb.2001.2044
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {K : Set V}
  {φ : H.lineGraph ≃g G.induce K}

/-! ### Tracks that meet in one vertex -/

/-- Let `A` be a track from `w`, and let `f` be an edge whose ends on `A` are all equal to `w`. Then
the vertices given to an edge `e` of `A` and to `f` are adjacent exactly when `e` is the first edge
of `A` and `f` contains `w`. -/
private theorem adj_trackEdge_iff {A : List W} {w a : W} (hA : IsTrackFrom H A w a)
    (hA2 : 2 ≤ A.length) {e f : Sym2 W} (he : e ∈ H.edgeSet) (hf : f ∈ H.edgeSet)
    (heA : e ∈ trackEdges A) (hmeet : ∀ z ∈ A, z ∈ f → z = w) :
    G.Adj (φ ⟨e, he⟩) (φ ⟨f, hf⟩) ↔
      (φ ⟨e, he⟩ : V) = firstRungVertex φ A hA.isTrackList hA2 ∧ w ∈ f := by
  rw [apply_eq_firstRungVertex_iff hA hA2 he heA, adj_iff_edges_meet φ]
  constructor
  · rintro ⟨-, z, hze, hzf⟩
    have hzw : z = w := hmeet z (ends_mem_of_mem_trackEdges heA hze) hzf
    exact ⟨hzw ▸ hze, hzw ▸ hzf⟩
  · rintro ⟨hwe, hwf⟩
    refine ⟨fun hef : e = f => ?_, w, hwe, hwf⟩
    obtain ⟨z, hz, hzw⟩ := exists_mem_ne_of_mem_edgeSet he w
    exact hzw (hmeet z (ends_mem_of_mem_trackEdges heA hz) (hef ▸ hz))

/-- In a bipartite graph `H`, an edge `g` that misses `w` cannot meet two edges at `w`. -/
private theorem false_of_adj_two_edges_at (hbip : H.IsBipartite) {w : W} {e f g : Sym2 W}
    (he : e ∈ H.edgeSet) (hf : f ∈ H.edgeSet) (hg : g ∈ H.edgeSet) (hef : e ≠ f) (hwe : w ∈ e)
    (hwf : w ∈ f) (hwg : w ∉ g) (hge : G.Adj (φ ⟨g, hg⟩) (φ ⟨e, he⟩))
    (hgf : G.Adj (φ ⟨g, hg⟩) (φ ⟨f, hf⟩)) : False := by
  obtain ⟨hne, hme⟩ := (adj_iff_edges_meet φ).mp hge
  obtain ⟨hnf, hmf⟩ := (adj_iff_edges_meet φ).mp hgf
  obtain ⟨d, hdg, hde, hdf⟩ :=
    exists_common_of_three hbip hg he hf hne hnf hme hmf ⟨w, hwe, hwf⟩
  have hwd : w ≠ d := fun hc => hwg (hc ▸ hdg)
  exact hef (((Sym2.mem_and_mem_iff hwd).mp ⟨hwe, hde⟩).trans
    ((Sym2.mem_and_mem_iff hwd).mp ⟨hwf, hdf⟩).symm)

/-- Let `A` and `B` be tracks from `w` that meet only in `w`. Let `R` be a path from `t` outside
their rungs, such that `t` sees the two edges at `w` and `R` has no other edge to the two rungs. If
`v` has neighbours on both rungs and on `R`, then `v` can be linked onto the triangle formed by the
two edges at `w` and `t`. -/
private theorem canBeLinkedOntoTriangle_of_two_tracks {A B : List W} {w a b : W}
    (hA : IsTrackFrom H A w a) (hB : IsTrackFrom H B w b) (hA2 : 2 ≤ A.length)
    (hB2 : 2 ≤ B.length) (hAB : ∀ z ∈ A, z ∈ B → z = w) {R : List V} {t v : V}
    (hR : IsPathList G R) (ht : R.head? = some t)
    (hRne : ∀ x ∈ R, x ∉ edgeImage φ (trackEdges A ∪ trackEdges B))
    (hRadj : ∀ x ∈ R, ∀ (e : Sym2 W) (he : e ∈ H.edgeSet), e ∈ trackEdges A ∪ trackEdges B →
      (G.Adj x (φ ⟨e, he⟩) ↔ x = t ∧ w ∈ e))
    (hvA : ∃ x ∈ trackRung φ A hA.isTrackList, G.Adj v x)
    (hvB : ∃ x ∈ trackRung φ B hB.isTrackList, G.Adj v x) (hvR : ∃ x ∈ R, G.Adj v x) :
    VertexCanBeLinkedOntoTriangle G v ![firstRungVertex φ A hA.isTrackList hA2,
      firstRungVertex φ B hB.isTrackList hB2, t] := by
  have hpA := trackRung_isPathFrom_ends φ hA hA2
  have hpB := trackRung_isPathFrom_ends φ hB hB2
  have hmA := firstRungVertex_mem φ hA.isTrackList hA2
  have hmB := firstRungVertex_mem φ hB.isTrackList hB2
  have htR := List.mem_of_mem_head? ht
  have hadjAB : ∀ x ∈ trackRung φ A hA.isTrackList, ∀ y ∈ trackRung φ B hB.isTrackList,
      (G.Adj x y ↔ x = firstRungVertex φ A hA.isTrackList hA2 ∧
        y = firstRungVertex φ B hB.isTrackList hB2) := by
    intro x hxA y hyB
    obtain ⟨e, he, heA, rfl⟩ := (mem_trackRung_iff φ hA.isTrackList).mp hxA
    obtain ⟨f, hf, hfB, rfl⟩ := (mem_trackRung_iff φ hB.isTrackList).mp hyB
    rw [adj_trackEdge_iff hA hA2 he hf heA
        fun z hz hzf => hAB z hz (ends_mem_of_mem_trackEdges hfB hzf),
      apply_eq_firstRungVertex_iff hB hB2 hf hfB]
  -- the rung of `A` or `B` is disjoint from `R` and has only one edge to `R`
  have hrung {D : List W} {d : W} (hD : IsTrackFrom H D w d) (hD2 : 2 ≤ D.length)
      (hsub : trackEdges D ⊆ trackEdges A ∪ trackEdges B) :
      ∀ x ∈ trackRung φ D hD.isTrackList, x ∉ R ∧ ∀ y ∈ R,
        (G.Adj x y ↔ x = firstRungVertex φ D hD.isTrackList hD2 ∧ y = t) := by
    intro x hx
    obtain ⟨e, he, heD, rfl⟩ := (mem_trackRung_iff φ hD.isTrackList).mp hx
    refine ⟨fun hxR => hRne _ hxR ((apply_mem_edgeImage_iff he).mpr (hsub heD)), fun y hy => ?_⟩
    rw [G.adj_comm, hRadj y hy e he (hsub heD), apply_eq_firstRungVertex_iff hD hD2 he heD,
      and_comm]
  have hAR := hrung hA hA2 Set.subset_union_left
  have hBR := hrung hB hB2 Set.subset_union_right
  exact ⟨_, isTriangleLinkage_of_paths hpA.isPathList hpB.isPathList hR
    (trackRung_disjoint φ hA.isTrackList hB.isTrackList
      (hA.isTrackList.disjoint_trackEdges_of_meet hAB))
    (fun x hx => (hAR x hx).1) (fun x hx => (hBR x hx).1) (Or.inl hpA.head?_eq)
    (Or.inl hpB.head?_eq) (Or.inl ht) ((hadjAB _ hmA _ hmB).mpr ⟨rfl, rfl⟩)
    (((hAR _ hmA).2 t htR).mpr ⟨rfl, rfl⟩) (((hBR _ hmB).2 t htR).mpr ⟨rfl, rfl⟩)
    (fun x hx y hy => (hadjAB x hx y hy).mp) (fun x hx y hy => ((hAR x hx).2 y hy).mp)
    (fun x hx y hy => ((hBR x hx).2 y hy).mp) hvA hvB hvR⟩

/-! ### Cycles made of three tracks -/

variable {D₁ D₂ q : List W} {w a b : W}

/-- Let `D` and `q` be tracks from `a` to `b` that meet only in their ends, and let `w` be a vertex
of `D` off `q`. The two pieces of `D` from `w` form a cycle with `q`. -/
theorem TrackCycle.of_track {D : List W} (hD : IsTrackFrom H D a b) (hq : IsTrackFrom H q a b)
    (hmeet : ∀ z ∈ D, z ∈ q → z = a ∨ z = b) (hw : w ∈ D) (hwq : w ∉ q) :
    ∃ D₁ D₂ : List W, TrackCycle H D₁ D₂ q w a b ∧ (∀ z, z ∈ D₁ ∨ z ∈ D₂ → z ∈ D) ∧
      trackEdges D₁ ∪ trackEdges D₂ = trackEdges D := by
  obtain ⟨l, t, rfl⟩ := List.append_of_mem hw
  obtain ⟨h₁, h₂⟩ := hD.split
  have hm : ∀ z ∈ l ++ [w], z ∈ w :: t → z = w := fun z hz hz' => by
    rcases List.mem_append.mp hz with hz | hz
    · exact (List.disjoint_of_nodup_append hD.nodup hz hz').elim
    · exact List.mem_singleton.mp hz
  have hsub₁ : ∀ z ∈ l ++ [w], z ∈ l ++ w :: t := by
    simp only [List.mem_append, List.mem_cons]
    tauto
  have hsub₂ : ∀ z ∈ w :: t, z ∈ l ++ w :: t := fun z => List.mem_append_right l
  refine ⟨(l ++ [w]).reverse, w :: t, ⟨h₁.reverse, h₂, hq, fun z hz => ?_,
    fun z hz hzq => ?_, fun z hz hzq => ?_, hwq⟩, ?_, ?_⟩
  · exact hm z (List.mem_reverse.mp hz)
  · rw [List.mem_reverse] at hz
    refine (hmeet z (hsub₁ z hz) hzq).resolve_right fun hzb => hwq ?_
    exact hm z hz (hzb ▸ List.mem_of_mem_getLast? h₂.getLast?_eq) ▸ hzq
  · refine (hmeet z (hsub₂ z hz) hzq).resolve_left fun hza => hwq ?_
    exact hm z (hza ▸ List.mem_of_mem_head? h₁.head?_eq) hz ▸ hzq
  · exact fun z hz => hz.elim (fun hz => hsub₁ z (List.mem_reverse.mp hz)) (hsub₂ z)
  · rw [trackEdges_reverse, ← trackEdges_append_cons]

/-- An end of an edge of the cycle lies on one of the three tracks. -/
private theorem mem_track_of_mem_edge {e : Sym2 W}
    (he : e ∈ trackEdges D₁ ∪ trackEdges D₂ ∪ trackEdges q) {z : W} (hz : z ∈ e) :
    z ∈ D₁ ∨ z ∈ D₂ ∨ z ∈ q := by
  rcases he with (he | he) | he
  · exact Or.inl (ends_mem_of_mem_trackEdges he hz)
  · exact Or.inr (Or.inl (ends_mem_of_mem_trackEdges he hz))
  · exact Or.inr (Or.inr (ends_mem_of_mem_trackEdges he hz))

namespace TrackCycle

variable (h : TrackCycle H D₁ D₂ q w a b)
include h

/-- Suppose `x` comes before `y` on `q`. Then there are two tracks along the cycle from `w` to `x`
and to `y` that meet only in `w`. The first one contains the edges of `q` before `x`, and the second
one those after `y`. -/
private theorem exists_arms {l m r : List W} {x y : W} (hq : q = l ++ x :: (m ++ y :: r)) :
    ∃ A B : List W, IsTrackFrom H A w x ∧ IsTrackFrom H B w y ∧
      2 ≤ A.length ∧ 2 ≤ B.length ∧ (∀ z ∈ A, z ∈ B → z = w) ∧
      trackEdges A ∪ trackEdges B ⊆ trackEdges D₁ ∪ trackEdges D₂ ∪ trackEdges q ∧
      trackEdges (l ++ [x]) ⊆ trackEdges A ∧ trackEdges (y :: r) ⊆ trackEdges B := by
  have hq' : q = (l ++ x :: m) ++ y :: r := by simp [hq]
  have hx := (hq ▸ h.base).split.1
  have hy := (hq' ▸ h.base).split.2
  have hxq : ∀ z ∈ l ++ [x], z ∈ q := by
    simp only [hq, List.mem_append, List.mem_cons]
    tauto
  have hyq : ∀ z ∈ y :: r, z ∈ q := fun z hz => hq' ▸ List.mem_append_right _ hz
  have hxy : ∀ z ∈ l ++ [x], z ∉ y :: r := fun z hz hz' =>
    List.disjoint_of_nodup_append (hq' ▸ h.base.nodup) (by
      simp only [List.mem_append, List.mem_cons] at hz ⊢
      tauto) hz'
  have hyr := hy.reverse
  have hA := h.first.append_tail hx fun z hz hz' => h.meet_first z hz (hxq z hz')
  have hB := h.second.append_tail hyr fun z hz hz' =>
    h.meet_second z hz (hyq z (List.mem_reverse.mp hz'))
  have hAE := h.first.trackEdges_append_tail hx
  have hBE := h.second.trackEdges_append_tail hyr
  rw [trackEdges_reverse] at hBE
  refine ⟨_, _, hA, hB, hA.two_le_length_iff.mpr fun hc => h.notMem (hc ▸ hxq x (by simp)),
    hB.two_le_length_iff.mpr fun hc => h.notMem (hc ▸ hyq y (by simp)), fun z hzA hzB => ?_, ?_,
    hAE ▸ Set.subset_union_right, hBE ▸ Set.subset_union_right⟩
  · replace hzA := (List.mem_append.mp hzA).imp_right List.mem_of_mem_tail
    replace hzB := (List.mem_append.mp hzB).imp_right fun h =>
      List.mem_reverse.mp (List.mem_of_mem_tail h)
    rcases hzA with hzA | hzA <;> rcases hzB with hzB | hzB
    · exact h.meet z hzA hzB
    · have hza := h.meet_first z hzA (hyq z hzB)
      exact (hxy z (hza ▸ List.mem_of_mem_head? hx.head?_eq) hzB).elim
    · have hzb := h.meet_second z hzB (hxq z hzA)
      exact (hxy z hzA (hzb ▸ List.mem_of_mem_getLast? hy.getLast?_eq)).elim
    · exact (hxy z hzA hzB).elim
  · have hxE : trackEdges (l ++ [x]) ⊆ trackEdges q := by
      rw [hq, trackEdges_append_cons l (m ++ y :: r)]
      exact Set.subset_union_left
    have hyE : trackEdges (y :: r) ⊆ trackEdges q := by
      rw [hq', trackEdges_append_cons]
      exact Set.subset_union_right
    rw [hAE, hBE]
    exact Set.union_subset (Set.union_subset_union Set.subset_union_left hxE)
      (Set.union_subset_union Set.subset_union_right hyE)

end TrackCycle

/-! ### A path attached to the cycle -/

/-- Let `T` be a track from the vertex `w` of a cycle to `c`, with `c ≠ w`, that meets the cycle
only in `w`. Let `P` be a path from `p'` to `p` outside the appearance. Suppose `p'` sees an edge of
`T` exactly when it contains `c`, the other vertices of `P` see no edge of `T`, and only `p` sees
the cycle, in edges of `q`. Then the rung of `T` followed by `P` is attached to the cycle at `w`. -/
theorem TrackCycle.withPath_of_track (h : TrackCycle H D₁ D₂ q w a b) {T : List W} {c : W}
    (hT : IsTrackFrom H T w c) (hT2 : 2 ≤ T.length)
    (hmeet : ∀ z ∈ T, z ∈ D₁ ∨ z ∈ D₂ ∨ z ∈ q → z = w) {P : List V} {p' p : V}
    (hP : IsPathFrom G P p' p) (hPK : ∀ x ∈ P, x ∉ K)
    (hfirst : ∀ (e : Sym2 W) (he : e ∈ H.edgeSet), e ∈ trackEdges T →
      (G.Adj p' (φ ⟨e, he⟩) ↔ c ∈ e))
    (hother : ∀ x ∈ P, x ≠ p' → ∀ (e : Sym2 W) (he : e ∈ H.edgeSet), e ∈ trackEdges T →
      ¬ G.Adj x (φ ⟨e, he⟩))
    (hcycle : ∀ x ∈ P, x ≠ p → ∀ (e : Sym2 W) (he : e ∈ H.edgeSet),
      e ∈ trackEdges D₁ ∪ trackEdges D₂ ∪ trackEdges q → ¬ G.Adj x (φ ⟨e, he⟩))
    (hlast : ∀ (e : Sym2 W) (he : e ∈ H.edgeSet), e ∈ trackEdges D₁ ∪ trackEdges D₂ →
      ¬ G.Adj p (φ ⟨e, he⟩)) :
    CycleWithPath φ D₁ D₂ q w a b (trackRung φ T hT.isTrackList ++ P)
      (firstRungVertex φ T hT.isTrackList hT2) p := by
  have hfirstK : firstRungVertex φ T hT.isTrackList hT2 ∈ K :=
    trackRung_subset_K φ T hT.isTrackList _ (firstRungVertex_mem φ hT.isTrackList hT2)
  have hmeet' : ∀ (e : Sym2 W), e ∈ trackEdges D₁ ∪ trackEdges D₂ ∪ trackEdges q →
      ∀ z ∈ T, z ∈ e → z = w := fun e he z hz hze => hmeet z hz (mem_track_of_mem_edge he hze)
  refine ⟨h, (trackRung_isPathFrom_ends φ hT hT2).append hP ?_ ?_, ?_, ?_, ?_, hlast⟩
  · exact fun x hx hxP => hPK x hxP (trackRung_subset_K φ T hT.isTrackList x hx)
  · intro x hx y hy
    obtain ⟨e, he, heT, rfl⟩ := (mem_trackRung_iff φ hT.isTrackList).mp hx
    rw [apply_eq_lastRungVertex_iff hT hT2 he heT, G.adj_comm]
    by_cases hyp : y = p'
    · rw [hyp, hfirst e he heT]
      exact (and_iff_left rfl).symm
    · exact ⟨fun hc => (hother y hy hyp e he heT hc).elim, fun hc => (hyp hc.2).elim⟩
  · exact fun hc => hPK p hP.ends_mem.2 (hc ▸ hfirstK)
  · intro x hx hxC
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨e, he, heT, rfl⟩ := (mem_trackRung_iff φ hT.isTrackList).mp hx
      obtain ⟨z, hz, hzw⟩ := exists_mem_ne_of_mem_edgeSet he w
      exact hzw (hmeet' e ((apply_mem_edgeImage_iff he).mp hxC) z
        (ends_mem_of_mem_trackEdges heT hz) hz)
    · exact hPK x hx (edgeImage_subset hxC)
  · intro x hx hxp f hf hfC
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨e, he, heT, rfl⟩ := (mem_trackRung_iff φ hT.isTrackList).mp hx
      exact adj_trackEdge_iff hT hT2 he hf heT (hmeet' f hfC)
    · exact ⟨fun hc => (hcycle x hx hxp f hf hfC hc).elim,
        fun hc => (hPK x hx (hc.1 ▸ hfirstK)).elim⟩

namespace CycleWithPath

variable {R : List V} {t p : V} (h : CycleWithPath φ D₁ D₂ q w a b R t p)
include h

/-- The vertex `p` misses the first vertex of the rung of a track from `w` along the cycle. -/
private theorem not_adj_firstRungVertex {A : List W} {c : W} (hA : IsTrackFrom H A w c)
    (hA2 : 2 ≤ A.length) (hAC : trackEdges A ⊆ trackEdges D₁ ∪ trackEdges D₂ ∪ trackEdges q) :
    ¬ G.Adj p (firstRungVertex φ A hA.isTrackList hA2) := by
  rcases hAC (firstTrackEdge_mem_trackEdges hA2) with hD | hq
  · exact h.last_not_adj _ (hA.isTrackList.firstTrackEdge_mem hA2) hD
  · exact (h.notMem (ends_mem_of_mem_trackEdges hq (hA.mem_firstTrackEdge hA2))).elim

/-- Two tracks from `w` along the cycle that meet only in `w` and a first piece of `R` link every
vertex with neighbours on all three onto the triangle at `w`. -/
private theorem canBeLinked {A B : List W} {c d : W} (hA : IsTrackFrom H A w c)
    (hB : IsTrackFrom H B w d) (hA2 : 2 ≤ A.length) (hB2 : 2 ≤ B.length)
    (hAB : ∀ z ∈ A, z ∈ B → z = w)
    (hC : trackEdges A ∪ trackEdges B ⊆ trackEdges D₁ ∪ trackEdges D₂ ∪ trackEdges q)
    {R' : List V} (hR' : IsPathList G R') (ht : R'.head? = some t) (hsub : ∀ x ∈ R', x ∈ R)
    (hp : p ∈ R' → ∀ (e : Sym2 W) (he : e ∈ H.edgeSet), e ∈ trackEdges A ∪ trackEdges B →
      ¬ G.Adj p (φ ⟨e, he⟩)) {v : V}
    (hvA : ∃ x ∈ trackRung φ A hA.isTrackList, G.Adj v x)
    (hvB : ∃ x ∈ trackRung φ B hB.isTrackList, G.Adj v x) (hvR : ∃ x ∈ R', G.Adj v x) :
    VertexCanBeLinkedOntoTriangle G v ![firstRungVertex φ A hA.isTrackList hA2,
      firstRungVertex φ B hB.isTrackList hB2, t] := by
  refine canBeLinkedOntoTriangle_of_two_tracks hA hB hA2 hB2 hAB hR' ht ?_ ?_ hvA hvB hvR
  · rintro x hx ⟨e, he, heAB, rfl⟩
    exact h.disjoint _ (hsub _ hx) ((apply_mem_edgeImage_iff he).mpr (hC heAB))
  · intro x hx e he heAB
    by_cases hxp : x = p
    · rw [hxp]
      exact ⟨fun hc => (hp (hxp ▸ hx) e he heAB hc).elim, fun hc => (h.ends_ne hc.1.symm).elim⟩
    · exact h.adj_iff x (hsub x hx) hxp e he (hC heAB)

/-- Suppose `x` comes before `y` on `q`. Then `p` cannot see an edge of `q` before `x` and an edge
of `q` after `y`. -/
private theorem not_adj_of_gap (hG : IsBerge G) {l m r : List W} {x y : W}
    (hq : q = l ++ x :: (m ++ y :: r)) {e f : Sym2 W} (he : e ∈ H.edgeSet) (hf : f ∈ H.edgeSet)
    (hel : e ∈ trackEdges (l ++ [x])) (hfr : f ∈ trackEdges (y :: r))
    (hpe : G.Adj p (φ ⟨e, he⟩)) : ¬ G.Adj p (φ ⟨f, hf⟩) := by
  intro hpf
  obtain ⟨A, B, hA, hB, hA2, hB2, hAB, hC, hlA, hrB⟩ := h.toTrackCycle.exists_arms hq
  have hR2 := h.path.two_le_length_of_ends_ne h.ends_ne
  obtain ⟨x, hx, hpx⟩ :=
    h.path.isPathList.exists_adj_mem hR2 h.path.ends_mem.2
  have hR' := h.path.dropLast hR2
  have hpA := h.not_adj_firstRungVertex hA hA2 (Set.subset_union_left.trans hC)
  have hpB := h.not_adj_firstRungVertex hB hB2 (Set.subset_union_right.trans hC)
  rcases fin3_cases_of_nontrivial <| adj_two_of_linked_onto_triangle hG
    (h.canBeLinked hA hB hA2 hB2 hAB hC hR'.isPathList
      hR'.head?_eq (fun y hy => List.mem_of_mem_dropLast hy)
      (fun hp => ((h.path.mem_dropLast_iff.mp hp).2 rfl).elim)
      ⟨_, (mem_trackRung_iff φ hA.isTrackList).mpr ((apply_mem_edgeImage_iff he).mpr (hlA hel)),
        hpe⟩
      ⟨_, (mem_trackRung_iff φ hB.isTrackList).mpr ((apply_mem_edgeImage_iff hf).mpr (hrB hfr)),
        hpf⟩
      ⟨x, h.path.mem_dropLast_iff.mpr ⟨hx, hpx.ne'⟩, hpx⟩) with
    ⟨h', -⟩ | ⟨h', -⟩ | ⟨h', -⟩
  exacts [hpA h', hpA h', hpB h']

/-- If `p` sees an edge `xy` of `q`, then it sees another edge of `q`. -/
private theorem exists_second_adj (hG : IsBerge G) (hbip : H.IsBipartite) {l r : List W} {x y : W}
    (hq : q = l ++ x :: y :: r) (hxy : s(x, y) ∈ H.edgeSet) (hp : G.Adj p (φ ⟨s(x, y), hxy⟩)) :
    ∃ (e : Sym2 W) (he : e ∈ H.edgeSet), e ∈ trackEdges q ∧ e ≠ s(x, y) ∧
      G.Adj p (φ ⟨e, he⟩) := by
  by_contra! hno
  obtain ⟨A, B, hA, hB, hA2, hB2, hAB, hC, -, -⟩ := h.toTrackCycle.exists_arms (m := []) hq
  have hxA := List.mem_of_mem_getLast? hA.getLast?_eq
  have hyB := List.mem_of_mem_getLast? hB.getLast?_eq
  have hxq : x ∈ q := by simp [hq]
  have hyq : y ∈ q := by simp [hq]
  have hA' : s(x, y) ∉ trackEdges A := fun hc =>
    h.notMem (hAB y (mem_of_mem_trackEdges hc).2 hyB ▸ hyq)
  have hB' : s(x, y) ∉ trackEdges B := fun hc =>
    h.notMem (hAB x hxA (mem_of_mem_trackEdges hc).1 ▸ hxq)
  have hw : w ∉ s(x, y) := fun hc =>
    (Sym2.mem_iff.mp hc).elim (fun hc => h.notMem (hc ▸ hxq)) fun hc => h.notMem (hc ▸ hyq)
  -- the edge `xy` meets the last edge of each arm
  have hadj : ∀ {T : List W} {c : W} (hT : IsTrackFrom H T w c) (hT2 : 2 ≤ T.length),
      s(x, y) ∉ trackEdges T → c ∈ s(x, y) →
      G.Adj (φ ⟨s(x, y), hxy⟩) (lastRungVertex φ T hT.isTrackList hT2) := fun hT hT2 hxyT hc =>
    (adj_iff_edges_meet φ).mpr ⟨fun h => hxyT ((show s(x, y) = lastTrackEdge _ hT2 from h) ▸
      lastTrackEdge_mem_trackEdges hT2), _, hc, hT.mem_lastTrackEdge hT2⟩
  have hp' : ∀ (e : Sym2 W) (he : e ∈ H.edgeSet), e ∈ trackEdges A ∪ trackEdges B →
      ¬ G.Adj p (φ ⟨e, he⟩) := by
    intro e he heAB
    rcases hC heAB with hD | heq
    · exact h.last_not_adj e he hD
    · refine hno e he heq ?_
      rintro rfl
      exact heAB.elim hA' hB'
  have hlink := h.canBeLinked hA hB hA2 hB2 hAB hC h.path.isPathList h.path.head?_eq
    (fun _ hx => hx) (fun _ => hp')
    ⟨_, lastRungVertex_mem φ hA.isTrackList hA2, hadj hA hA2 hA' (Sym2.mem_mk_left _ _)⟩
    ⟨_, lastRungVertex_mem φ hB.isTrackList hB2, hadj hB hB2 hB' (Sym2.mem_mk_right _ _)⟩
    ⟨p, h.path.ends_mem.2, hp.symm⟩
  have hnt : ¬ G.Adj (φ ⟨s(x, y), hxy⟩) t := fun hc =>
    hw ((h.adj_iff t h.path.ends_mem.1 h.ends_ne _ _ (Or.inr (by
      rw [hq, trackEdges_append_cons, trackEdges_cons_cons]
      exact Or.inr (Set.mem_insert _ _)))).mp hc.symm).2
  rcases fin3_cases_of_nontrivial (adj_two_of_linked_onto_triangle hG hlink) with
    ⟨h₁, h₂⟩ | ⟨-, h₃⟩ | ⟨-, h₃⟩
  · refine false_of_adj_two_edges_at hbip (hA.isTrackList.firstTrackEdge_mem hA2)
      (hB.isTrackList.firstTrackEdge_mem hB2) hxy (fun hc => ?_) (hA.mem_firstTrackEdge hA2)
      (hB.mem_firstTrackEdge hB2) hw h₁ h₂
    exact Set.disjoint_left.mp (hA.isTrackList.disjoint_trackEdges_of_meet hAB)
      (firstTrackEdge_mem_trackEdges hA2) (hc ▸ firstTrackEdge_mem_trackEdges hB2)
  · exact hnt h₃
  · exact hnt h₃

/-- If `G` is Berge, `H` is bipartite and `p` sees an edge of `q`, then the edges of `q` seen by `p`
are the two edges at an internal vertex of `q`. -/
theorem exists_star (hG : IsBerge G) (hbip : H.IsBipartite)
    (hp : ∃ (e : Sym2 W) (he : e ∈ H.edgeSet), e ∈ trackEdges q ∧ G.Adj p (φ ⟨e, he⟩)) :
    ∃ d ∈ interior q, ∀ (e : Sym2 W) (he : e ∈ H.edgeSet), e ∈ trackEdges q →
      (G.Adj p (φ ⟨e, he⟩) ↔ d ∈ e) := by
  obtain ⟨e, he, heq, hpe⟩ := hp
  -- the first edge `xy` of `q` that `p` sees
  obtain ⟨l, x, y, r, hq, ⟨hxy, hpxy⟩, hl⟩ :=
    exists_first_trackEdge (E := edgePreimage φ (G.neighborSet p)) ⟨e, heq, he, hpe⟩
  obtain ⟨f, hf, hfq, hfxy, hpf⟩ := h.exists_second_adj hG hbip hq hxy hpxy
  have hE : trackEdges q = trackEdges (l ++ [x]) ∪ insert s(x, y) (trackEdges (y :: r)) := by
    rw [hq, trackEdges_append_cons, trackEdges_cons_cons]
  have hfr : f ∈ trackEdges (y :: r) :=
    ((hE.subset hfq).resolve_left fun h => hl f h ⟨hf, hpf⟩).resolve_left hfxy
  cases r with
  | nil => simp [trackEdges_singleton] at hfr
  | cons z r =>
    have hq' : q = (l ++ [x]) ++ y :: ([] ++ z :: r) := by simp [hq]
    rw [trackEdges_cons_cons] at hE hfr
    have hxyE : s(x, y) ∈ trackEdges (l ++ [x] ++ [y]) := by
      rw [List.append_assoc]
      exact (trackEdges_append_cons l [y] x).ge (Or.inr (trackEdges_pair x y ▸ rfl))
    -- the edge after `xy` is the only other one
    have hr : ∀ (g : Sym2 W) (hg : g ∈ H.edgeSet), g ∈ trackEdges (z :: r) →
        ¬ G.Adj p (φ ⟨g, hg⟩) := fun g hg hgr =>
      h.not_adj_of_gap hG hq' hxy hg hxyE hgr hpxy
    obtain rfl : f = s(y, z) := hfr.resolve_right fun h => hr f hf h hpf
    have hnd : ((l ++ [x]) ++ y :: z :: r).Nodup := hq' ▸ h.base.nodup
    have hyl : y ∉ l ++ [x] := fun hy => List.disjoint_of_nodup_append hnd hy (by simp)
    have hyr : y ∉ z :: r := (List.nodup_cons.mp hnd.of_append_right).1
    refine ⟨y, ?_, fun g hg hgq => ?_⟩
    · rw [hq', List.nil_append, interior_append_cons y (by simp) (by simp)]
      simp
    · rcases hE.subset hgq with hgl | rfl | rfl | hgr
      · exact iff_of_false (fun h => hl g hgl ⟨hg, h⟩) fun h =>
          hyl (ends_mem_of_mem_trackEdges hgl h)
      · exact iff_of_true hpxy (Sym2.mem_mk_right _ _)
      · exact iff_of_true hpf (Sym2.mem_mk_left _ _)
      · exact iff_of_false (hr g hg hgr) fun h => hyr (ends_mem_of_mem_trackEdges hgr h)

end CycleWithPath

end PaperLib.PerfectGraph
