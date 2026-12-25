/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungReplacement.RungSystem
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackEdges
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackSlice
import Mathlib.Tactic.TypeStar

/-!
# The path of rungs along a track

Let the lists `R u v` form a rung system of `J` in `G`. Take a track of `J` and put the rungs of its
edges one after the other. This file shows that the result is a path of `G`. Two such paths, for
tracks with no common edge, are joined only by edges between vertices in the set at a common vertex
of the tracks. So three tracks of `J` between two vertices, which meet only at these vertices, give
a prism in `G`.

## Main definitions

* `rungPath`: the rungs of the edges of a track, one after the other

## Main results

* `mem_rungPath_iff`: the vertices of the path of rungs
* `IsRungSystem.adj_iff_of_mem_rungPath`: adjacency between the paths of two tracks
* `IsRungSystem.exists_isPathFrom_rungPath`: the rungs along a track form a path
* `IsRungSystem.adj_iff_of_common_ends`: adjacency between the paths of two tracks with common ends
* `IsRungSystem.exists_isPrism_rungPath`: three tracks give a prism

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V U : Type*} {G : SimpleGraph V} {J : SimpleGraph U} {R : U → U → List V}

/-- The lists `R u v` for the consecutive pairs `uv` of a list, one after the other. -/
@[expose] def rungPath (R : U → U → List V) : List U → List V
  | u :: v :: q => R u v ++ rungPath R (v :: q)
  | _ => []

/-- The path of rungs along a track depends only on the rungs of the edges of the track. -/
theorem rungPath_congr {R' : U → U → List V} : ∀ {q : List U},
    (∀ a b, s(a, b) ∈ trackEdges q → R' a b = R a b) → rungPath R' q = rungPath R q
  | [], _ => rfl
  | [_], _ => rfl
  | u :: v :: q, h => by
    rw [trackEdges_cons_cons] at h
    rw [rungPath, rungPath, h u v (Set.mem_insert _ _),
      rungPath_congr fun a b hab => h a b (Set.mem_insert_of_mem _ hab)]

namespace IsRungSystem

variable (hR : IsRungSystem G J R)

include hR

/-- The vertices of the path of rungs along a track are the vertices of the rungs of its edges. -/
theorem mem_rungPath_iff {x : V} : ∀ {q : List U}, IsTrackList J q →
    (x ∈ rungPath R q ↔ ∃ a b, s(a, b) ∈ trackEdges q ∧ x ∈ R a b)
  | [], h => absurd rfl h.ne_nil
  | [_], _ => by simp [rungPath, trackEdges]
  | u :: v :: q, h => by
    have huv : J.Adj u v := h.adj 0 (by simp)
    rw [rungPath, List.mem_append, mem_rungPath_iff (isTrackList_iff_isChain.mpr
      ⟨List.cons_ne_nil _ _, h.nodup.of_cons, h.isChain.tail⟩), trackEdges_cons_cons]
    constructor
    · rintro (hx | ⟨a, b, hab, hx⟩)
      exacts [⟨u, v, Set.mem_insert _ _, hx⟩, ⟨a, b, Set.mem_insert_of_mem _ hab, hx⟩]
    · rintro ⟨a, b, hab | hab, hx⟩
      exacts [Or.inl ((hR.mem_congr huv hab.symm).mpr hx), Or.inr ⟨a, b, hab, hx⟩]

/-- If a vertex on the rungs along a track is in the set at `w`, then `w` lies on the track. -/
private theorem mem_of_mem_rungHeads {q : List U} (hq : IsTrackList J q) {x : V}
    (hx : x ∈ rungPath R q) {w : U} (hxw : x ∈ rungHeads J R w) : w ∈ q := by
  obtain ⟨a, b, hab, hx⟩ := (hR.mem_rungPath_iff hq).mp hx
  exact ends_mem_of_mem_trackEdges hab (Sym2.mem_iff.mpr
    (hR.eq_or_eq_of_mem_rungHeads (hq.trackEdges_subset_edgeSet hab) hx hxw))

/-- Let `p` and `q` be tracks of `J` with no common edge. A vertex on the rungs along `p` and a
vertex on the rungs along `q` are different, and they are adjacent exactly when both are in the set
at some common vertex of `p` and `q`. -/
theorem adj_iff_of_mem_rungPath {p q : List U} (hp : IsTrackList J p) (hq : IsTrackList J q)
    (hpq : Disjoint (trackEdges p) (trackEdges q)) {x y : V} (hx : x ∈ rungPath R p)
    (hy : y ∈ rungPath R q) :
    x ≠ y ∧ (G.Adj x y ↔ ∃ w ∈ p, w ∈ q ∧ x ∈ rungHeads J R w ∧ y ∈ rungHeads J R w) := by
  obtain ⟨a, b, hab, hxR⟩ := (hR.mem_rungPath_iff hp).mp hx
  obtain ⟨c, d, hcd, hyR⟩ := (hR.mem_rungPath_iff hq).mp hy
  have hne : s(a, b) ≠ s(c, d) := fun h => Set.disjoint_left.mp hpq hab (h ▸ hcd)
  have habJ := hp.trackEdges_subset_edgeSet hab
  have hcdJ := hq.trackEdges_subset_edgeSet hcd
  refine ⟨fun h => hne (hR.edge_eq habJ hcdJ hxR (h ▸ hyR)), ?_⟩
  rw [hR.adj_iff habJ hcdJ hne hxR hyR]
  exact ⟨fun ⟨w, hxw, hyw⟩ => ⟨w, hR.mem_of_mem_rungHeads hp hx hxw,
    hR.mem_of_mem_rungHeads hq hy hyw, hxw, hyw⟩, fun ⟨w, _, _, h⟩ => ⟨w, h⟩⟩

/-- For a track of `J` from `u` to another vertex `v`, the rungs of its edges, one after the other,
form a path of `G`. The first vertex of this path is its only vertex in the set at `u`, and the last
vertex is its only vertex in the set at `v`. -/
theorem exists_isPathFrom_rungPath : ∀ {q : List U} {u v : U}, IsTrackFrom J q u v → u ≠ v →
    ∃ s t, IsPathFrom G (rungPath R q) s t ∧
      (∀ x ∈ rungPath R q, (x ∈ rungHeads J R u ↔ x = s)) ∧
      ∀ x ∈ rungPath R q, (x ∈ rungHeads J R v ↔ x = t)
  | [], _, _, h, _ => absurd rfl h.ne_nil
  | [a], u, v, h, hne => by
    obtain rfl : a = u := by simpa using h.head?_eq
    obtain rfl : a = v := by simpa using h.getLast?_eq
    exact absurd rfl hne
  | [a, b], u, v, h, _ => by
    obtain rfl : a = u := by simpa using h.head?_eq
    obtain rfl : b = v := by simpa using h.getLast?_eq
    rw [rungPath, rungPath, List.append_nil]
    · exact hR.exists_isPathFrom (h.adj 0 (by simp))
    · simp
  | a :: b :: c :: l, u, v, h, _ => by
    obtain rfl : a = u := by simpa using h.head?_eq
    have hq : IsTrackFrom J (b :: c :: l) b v := h.tail
    have hbv : b ≠ v := fun hbv => (List.nodup_cons.mp hq.nodup).1
      (hbv ▸ List.mem_of_getLast? (List.getLast?_cons_cons ▸ hq.getLast?_eq))
    have hab : J.Adj a b := h.adj 0 (by simp)
    have haq : a ∉ b :: c :: l := (List.nodup_cons.mp h.nodup).1
    obtain ⟨s, t, hp, hs, ht⟩ := hR.exists_isPathFrom hab
    obtain ⟨s', t', hp', hs', ht'⟩ := exists_isPathFrom_rungPath hq hbv
    -- the rung `R a b` and the path of the other rungs are joined only by the edge `ts'`
    have hmeet : ∀ z ∈ [a, b], z ∈ b :: c :: l → z = b := fun z hz hz' =>
      (List.mem_pair.mp hz).resolve_left fun h => haq (h ▸ hz')
    have hcross : ∀ x ∈ R a b, ∀ y ∈ rungPath R (b :: c :: l),
        x ≠ y ∧ (G.Adj x y ↔ x = t ∧ y = s') := by
      intro x hx y hy
      obtain ⟨hxy, hadj⟩ := hR.adj_iff_of_mem_rungPath (isTrackFrom_pair hab).isTrackList
        hq.isTrackList ((isTrackFrom_pair hab).isTrackList.disjoint_trackEdges_of_meet hmeet)
        (show x ∈ rungPath R [a, b] by simpa [rungPath] using hx) hy
      refine ⟨hxy, hadj.trans ?_⟩
      rw [← ht x hx, ← hs' y hy]
      exact ⟨fun ⟨w, hw, hw', h⟩ => hmeet w hw hw' ▸ h, fun h => ⟨b, by simp, by simp, h⟩⟩
    refine ⟨s, t', hp.append hp' (fun x hx hx' => (hcross x hx x hx').1 rfl)
      fun x hx y hy => (hcross x hx y hy).2, fun x hx => ?_, fun x hx => ?_⟩
    · rcases List.mem_append.mp hx with hx | hx
      · exact hs x hx
      · exact iff_of_false (fun h => haq (hR.mem_of_mem_rungHeads hq.isTrackList hx h))
          fun h => (hcross s hp.ends_mem.1 x hx).1 h.symm
    · rcases List.mem_append.mp hx with hx | hx
      · refine iff_of_false (fun h' => ?_) fun h =>
          (hcross x hx t' hp'.ends_mem.2).1 h
        rcases hR.eq_or_eq_of_mem_rungHeads hab hx h' with rfl | rfl
        exacts [haq (List.mem_of_getLast? hq.getLast?_eq), hbv rfl]
      · exact ht' x hx

/-- For a track of `J` from `u` to `v`, the path of rungs along the track has only one vertex in the
set at `u` and only one vertex in the set at `v`. -/
theorem eq_of_mem_rungPath {q : List U} {u v w : U} (hq : IsTrackFrom J q u v) (huv : u ≠ v)
    (hw : w = u ∨ w = v) {x y : V} (hx : x ∈ rungPath R q) (hy : y ∈ rungPath R q)
    (hxw : x ∈ rungHeads J R w) (hyw : y ∈ rungHeads J R w) : x = y := by
  obtain ⟨s, t, -, hs, ht⟩ := hR.exists_isPathFrom_rungPath hq huv
  rcases hw with rfl | rfl
  exacts [((hs x hx).mp hxw).trans ((hs y hy).mp hyw).symm,
    ((ht x hx).mp hxw).trans ((ht y hy).mp hyw).symm]

/-- Let `p` and `q` be tracks of `J` from `u` to `v` that have no common edge and meet only at their
ends. Then a vertex on the rungs along `p` and a vertex on the rungs along `q` are adjacent exactly
when both are in the set at `u` or both are in the set at `v`. -/
theorem adj_iff_of_common_ends {p q : List U} {u v : U} (hp : IsTrackFrom J p u v)
    (hq : IsTrackFrom J q u v) (hpq : Disjoint (trackEdges p) (trackEdges q))
    (hmeet : ∀ z ∈ p, z ∈ q → z = u ∨ z = v) {x y : V} (hx : x ∈ rungPath R p)
    (hy : y ∈ rungPath R q) :
    G.Adj x y ↔ x ∈ rungHeads J R u ∧ y ∈ rungHeads J R u ∨
      x ∈ rungHeads J R v ∧ y ∈ rungHeads J R v := by
  rw [(hR.adj_iff_of_mem_rungPath hp.isTrackList hq.isTrackList hpq hx hy).2]
  constructor
  · rintro ⟨w, hw, hw', h⟩
    rcases hmeet w hw hw' with rfl | rfl
    exacts [Or.inl h, Or.inr h]
  · rintro (h | h)
    exacts [⟨u, List.mem_of_mem_head? hp.head?_eq, List.mem_of_mem_head? hq.head?_eq, h⟩,
      ⟨v, List.mem_of_getLast? hp.getLast?_eq, List.mem_of_getLast? hq.getLast?_eq, h⟩]

/-- Let three tracks of `J` from `u` to `v` have pairwise no common edge and meet only at their
ends, and suppose that no vertex is in both sets at `u` and `v`. Then the paths of rungs along the
tracks form a prism, whose triangles lie in the set at `u` and in the set at `v`. -/
theorem exists_isPrism_rungPath {p : Fin 3 → List U} {u v : U}
    (hp : ∀ i, IsTrackFrom J (p i) u v) (huv : u ≠ v)
    (hedges : ∀ i j, i ≠ j → Disjoint (trackEdges (p i)) (trackEdges (p j)))
    (hmeet : ∀ i j, i ≠ j → ∀ z ∈ p i, z ∈ p j → z = u ∨ z = v)
    (hdisj : Disjoint (rungHeads J R u) (rungHeads J R v)) :
    ∃ a b : Fin 3 → V, IsPrism G a b (fun i => rungPath R (p i)) ∧
      (∀ i, a i ∈ rungHeads J R u) ∧ ∀ i, b i ∈ rungHeads J R v := by
  choose a b hab ha hb using fun i => hR.exists_isPathFrom_rungPath (hp i) huv
  have haN : ∀ i, a i ∈ rungHeads J R u := fun i =>
    (ha i _ (hab i).ends_mem.1).mpr rfl
  have hbN : ∀ i, b i ∈ rungHeads J R v := fun i =>
    (hb i _ (hab i).ends_mem.2).mpr rfl
  refine ⟨a, b, ⟨hab, fun i h => Set.disjoint_left.mp hdisj (haN i) (h ▸ hbN i), ?_⟩, haN, hbN⟩
  intro i j hij x y hx hy
  rw [hR.adj_iff_of_common_ends (hp i) (hp j) (hedges i j hij) (hmeet i j hij) hx hy,
    ha i x hx, ha j y hy, hb i x hx, hb j y hy]

end IsRungSystem

end PaperLib.PerfectGraph
