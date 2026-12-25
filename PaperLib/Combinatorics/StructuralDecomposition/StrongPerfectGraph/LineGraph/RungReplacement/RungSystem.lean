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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.VertexConnectivity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.Axioms
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.CrossAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.FromAppearance
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.RungChoices
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.RungParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.RungSymmetry
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Perfect.BasicClasses.LineGraph
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.K33
import Mathlib.Tactic.TypeStar

/-!
# Strip systems with one rung in each strip

Let `J` be a 3-connected graph and let `G` be a Berge graph. An appearance of `J` in `G` is the same
as a `J`-strip system in which every strip is the vertex set of one rung. Such a system is given by
its rungs `R u v` alone, since the set at a vertex `u` consists of the first vertices of the rungs
`R u v`. This file defines these rung systems. It shows that every choice of rungs of a strip system
is a rung system, and it proves facts on adjacency in a rung system.

## Main definitions

* `rungHeads`: the set of the first vertices of the rungs at a vertex of `J`
* `IsRungSystem`: strip systems with one rung in each strip
* `IsEvenRung`: a rung of positive even length in a rung system

## Main results

* `RungChoice.isRungSystem`: a choice of rungs of a strip system is a rung system
* `IsRungSystem.adj_iff`: adjacency between two different rungs
* `IsRungSystem.three_le_ncard_rungHeads`: there are at least three rungs at each vertex of `J`
* `IsRungSystem.mem_rungHeads_of_two_adj`: a vertex with two neighbours in the set at `u` is in this
  set

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V U : Type*} {G : SimpleGraph V} {J : SimpleGraph U}

/-- The set of the first vertices of the lists `R u v`, over all neighbours `v` of `u` in `J`. -/
@[expose] def rungHeads (J : SimpleGraph U) (R : U → U → List V) (u : U) : Set V :=
  {x | ∃ v, J.Adj u v ∧ (R u v).head? = some x}

/-- The lists `R u v` form a rung system. Their vertex sets are the strips of a `J`-strip system in
`G`, where the set at each vertex `u` of `J` consists of the first vertices of the lists `R u v`,
and the lists `R u v` are a choice of rungs in this strip system. -/
structure IsRungSystem (G : SimpleGraph V) (J : SimpleGraph U) (R : U → U → List V) : Prop where
  /-- The vertex sets of the rungs are the strips of a strip system. -/
  isJStripSystem : IsJStripSystem G J (fun u v => {x | x ∈ R u v}) (rungHeads J R)
  /-- The lists `R u v` are a choice of rungs. -/
  rungChoice : RungChoice G J (fun u v => {x | x ∈ R u v}) (rungHeads J R) R

/-- Every vertex in the set at `u` lies on a rung at `u`. -/
theorem exists_mem_of_mem_rungHeads {R : U → U → List V} {u : U} {x : V}
    (hx : x ∈ rungHeads J R u) : ∃ v, J.Adj u v ∧ x ∈ R u v :=
  hx.imp fun _ h => ⟨h.1, List.mem_of_mem_head? h.2⟩

/-- The set at `w` does not change if the rungs that start at `w` keep their first vertices. -/
theorem rungHeads_congr {R R' : U → U → List V} {w : U}
    (h : ∀ v, J.Adj w v → (R' w v).head? = (R w v).head?) :
    rungHeads J R' w = rungHeads J R w :=
  Set.ext fun _ => exists_congr fun v => and_congr_right fun hv => by rw [h v hv]

/-- The sets at the vertices of `J` lie on the rungs. -/
theorem rungHeads_subset {R : U → U → List V} (u : U) : rungHeads J R u ⊆ rungUnion J R :=
  fun _ hx => mem_rungUnion.mpr ⟨u, exists_mem_of_mem_rungHeads hx⟩

/-! ### Choices of rungs of a strip system -/

section Choice

variable {S : U → U → Set V} {N : U → Set V} {R : U → U → List V}

/-- For a choice of rungs, the first vertices of the rungs at `u` are the vertices of `N u` on the
chosen rungs. -/
theorem RungChoice.rungHeads_eq (hR : RungChoice G J S N R) (hSN : IsJStripSystem G J S N) (u : U) :
    rungHeads J R u = N u ∩ rungUnion J R := by
  ext x
  constructor
  · rintro ⟨v, huv, hx⟩
    obtain ⟨s, t, hp, hs, -⟩ := (hR.isUVRung u v huv).exists_isPathFrom
    obtain rfl : s = x := Option.some_injective _ (hp.head?_eq.symm.trans hx)
    have hsR := hp.ends_mem.1
    exact ⟨(hs s hsR).mpr rfl, mem_rungUnion.mpr ⟨u, v, huv, hsR⟩⟩
  · rintro ⟨hxN, hxR⟩
    obtain ⟨v, huv, hx⟩ := hR.exists_mem_of_mem_N hSN hxR hxN
    obtain ⟨s, t, hp, hs, -⟩ := (hR.isUVRung u v huv).exists_isPathFrom
    obtain rfl := (hs x hx).mp hxN
    exact ⟨v, huv, hp.head?_eq⟩

/-- A choice of rungs of a `J`-strip system in a Berge graph is a rung system, for `J`
3-connected. -/
theorem RungChoice.isRungSystem [Finite U] (hG : IsBerge G) (hJ : J.IsVertexConnected 3)
    (hSN : IsJStripSystem G J S N) (hR : RungChoice G J S N R) : IsRungSystem G J R := by
  have hN := hR.rungHeads_eq hSN
  have hS : ∀ {u v x}, J.Adj u v → x ∈ R u v → x ∈ S u v := fun huv =>
    (hR.isUVRung _ _ huv).mem_strip _
  have hmem : ∀ {u v w x}, J.Adj u v → x ∈ R u v → (x ∈ rungHeads J R w ↔ x ∈ N w) :=
    fun {u v w x} huv hx => by
      rw [hN w]
      exact and_iff_left (mem_rungUnion.mpr ⟨u, v, huv, hx⟩)
  have hrung : ∀ u v, J.Adj u v →
      IsUVRung G J (fun u v => {x | x ∈ R u v}) (rungHeads J R) u v (R u v) := by
    intro u v huv
    obtain ⟨s, t, hp, hs, ht⟩ := (hR.isUVRung u v huv).exists_isPathFrom
    exact ⟨huv, fun _ hx => hx, s, t, hp, fun x hx => (hmem huv hx).trans (hs x hx),
      fun x hx => (hmem huv hx).trans (ht x hx)⟩
  exact ⟨isJStripSystem_of_adj_iff
    (fun u v huv => Set.ext fun x => by
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hR.reverse u v huv, List.mem_reverse])
    (fun u v w x huv hwx z hz hz' => hSN.edge_eq_of_mem_strips huv hwx (hS huv hz) (hS hwx hz'))
    (fun u x hx => exists_mem_of_mem_rungHeads hx) (fun u v huv x hx => ⟨R u v, hrung u v huv, hx⟩)
    (fun u v w x huv hwx hne a ha b hb =>
      (hSN.adj_iff_exists_mem_N_of_ne_edges huv hwx hne (hS huv ha) (hS hwx hb)).trans
        (exists_congr fun c => and_congr (hmem huv ha).symm (hmem hwx hb).symm))
    ⟨R, hrung, fun c hlen hnd hadj => sum_rung_lengths_modEq hG hJ hSN hR.isUVRung hlen hnd hadj⟩,
    hrung, hR.reverse⟩

end Choice

/-! ### Adjacency in a rung system -/

namespace IsRungSystem

variable {R : U → U → List V} (hR : IsRungSystem G J R)

include hR

/-- The rung `R u v` is a path whose first vertex is its only vertex in the set at `u`, and whose
last vertex is its only vertex in the set at `v`. -/
theorem exists_isPathFrom {u v : U} (huv : J.Adj u v) :
    ∃ s t, IsPathFrom G (R u v) s t ∧ (∀ x ∈ R u v, (x ∈ rungHeads J R u ↔ x = s)) ∧
      ∀ x ∈ R u v, (x ∈ rungHeads J R v ↔ x = t) :=
  (hR.rungChoice.isUVRung u v huv).exists_isPathFrom

/-- The rung `R v u` has the same vertices as `R u v`. -/
theorem mem_symm {u v : U} (huv : J.Adj u v) {x : V} : x ∈ R v u ↔ x ∈ R u v := by
  rw [hR.rungChoice.reverse u v huv, List.mem_reverse]

/-- Rungs of different edges of `J` are disjoint. -/
theorem edge_eq {u v w x : U} (huv : J.Adj u v) (hwx : J.Adj w x) {z : V} (hz : z ∈ R u v)
    (hz' : z ∈ R w x) : s(u, v) = s(w, x) :=
  hR.isJStripSystem.edge_eq_of_mem_strips huv hwx hz hz'

/-- The rungs of equal edges of `J` have the same vertices. -/
theorem mem_congr {u v w x : U} (huv : J.Adj u v) (he : s(u, v) = s(w, x)) {z : V} :
    z ∈ R u v ↔ z ∈ R w x :=
  Set.ext_iff.mp (hR.isJStripSystem.strip_congr huv he) z

/-- If a vertex of `R u v` is in the set at `w`, then `w` is `u` or `v`. -/
theorem eq_or_eq_of_mem_rungHeads {u v w : U} (huv : J.Adj u v) {x : V} (hx : x ∈ R u v)
    (hxw : x ∈ rungHeads J R w) : w = u ∨ w = v :=
  hR.isJStripSystem.eq_or_eq_of_mem_strip_of_mem_N huv hx hxw

/-- If a vertex of a rung is in the sets at two adjacent vertices `u` and `v`, then it lies on `R u
v`, and this rung has length zero. -/
private theorem pathLength_eq_zero {u v : U} (huv : J.Adj u v) {x : V} (hxu : x ∈ rungHeads J R u)
    (hxv : x ∈ rungHeads J R v) : x ∈ R u v ∧ pathLength (R u v) = 0 :=
  have hx := hR.isJStripSystem.N_inter_N_subset_strip huv ⟨hxu, hxv⟩
  ⟨hx, (hR.rungChoice.isUVRung u v huv).pathLength_eq_zero_of_common_end hx hxu hxv⟩

/-- If the rung `R u v` has positive length, then the sets at `u` and `v` are disjoint. -/
theorem disjoint_rungHeads {u v : U} (huv : J.Adj u v) (hpos : 1 ≤ pathLength (R u v)) :
    Disjoint (rungHeads J R u) (rungHeads J R v) :=
  Set.disjoint_left.mpr fun _ hxu hxv =>
    Nat.one_le_iff_ne_zero.mp hpos (hR.pathLength_eq_zero huv hxu hxv).2

/-- Vertices on the rungs of two different edges of `J` are adjacent exactly when both are in the
set at some vertex of `J`. -/
theorem adj_iff {a b c d : U} (hab : J.Adj a b) (hcd : J.Adj c d) (hne : s(a, b) ≠ s(c, d))
    {x y : V} (hx : x ∈ R a b) (hy : y ∈ R c d) :
    G.Adj x y ↔ ∃ w, x ∈ rungHeads J R w ∧ y ∈ rungHeads J R w :=
  hR.isJStripSystem.adj_iff_exists_mem_N_of_ne_edges hab hcd hne hx hy

/-- Two different vertices in the set at `u` lie on rungs of different edges. -/
theorem ne_of_mem_rungHeads {u v w : U} (huv : J.Adj u v) {x y : V} (hx : x ∈ rungHeads J R u)
    (hy : y ∈ rungHeads J R u) (hxy : x ≠ y) (hxv : x ∈ R u v) (hyw : y ∈ R u w) : v ≠ w := by
  rintro rfl
  obtain ⟨s, t, -, hs, -⟩ := hR.exists_isPathFrom huv
  exact hxy (((hs x hxv).mp hx).trans ((hs y hyw).mp hy).symm)

/-- The set at `u` is a clique. -/
theorem adj_of_mem_rungHeads {u : U} {x y : V} (hx : x ∈ rungHeads J R u)
    (hy : y ∈ rungHeads J R u) (hxy : x ≠ y) : G.Adj x y := by
  obtain ⟨v, huv, hxv⟩ := exists_mem_of_mem_rungHeads hx
  obtain ⟨w, huw, hyw⟩ := exists_mem_of_mem_rungHeads hy
  have hvw := hR.ne_of_mem_rungHeads huv hx hy hxy hxv hyw
  exact (hR.adj_iff huv huw (fun h => hvw (Sym2.congr_right.mp h)) hxv hyw).mpr ⟨u, hx, hy⟩

/-- Let the rung `R u v` have positive length, and let `x` be a vertex in the set at `u` that is not
on this rung. Then the neighbours of `x` on the rung are its vertices in the set at `u`. -/
theorem adj_iff_of_notMem {u v : U} (huv : J.Adj u v) (hpos : 1 ≤ pathLength (R u v)) {x y : V}
    (hx : x ∈ rungHeads J R u) (hxR : x ∉ R u v) (hy : y ∈ R u v) :
    G.Adj x y ↔ y ∈ rungHeads J R u := by
  refine ⟨fun hxy => ?_, fun h => hR.adj_of_mem_rungHeads hx h fun h => hxR (h ▸ hy)⟩
  obtain ⟨w, huw, hxw⟩ := exists_mem_of_mem_rungHeads hx
  obtain ⟨c, hxc, hyc⟩ := (hR.adj_iff huw huv
    (fun h => hxR ((hR.mem_congr huw h).mp hxw)) hxw hy).mp hxy
  rcases hR.eq_or_eq_of_mem_rungHeads huv hy hyc with rfl | rfl
  exacts [hyc, absurd hxc (Set.disjoint_left.mp (hR.disjoint_rungHeads huv hpos) hx)]

/-- If `J` is 3-connected, then some vertex in the set at `u` is not on the rung `R u v`. -/
theorem exists_mem_rungHeads_notMem [Finite U] (hJ : J.IsVertexConnected 3) {u v : U}
    (huv : J.Adj u v) : ∃ x ∈ rungHeads J R u, x ∉ R u v := by
  obtain ⟨w, huw, hwv, -⟩ := hJ.exists_adj_ne_ne u v v
  obtain ⟨s, t, hp, hs, -⟩ := hR.exists_isPathFrom huw
  have hsR := hp.ends_mem.1
  exact ⟨s, (hs s hsR).mpr rfl, fun h => hwv (Sym2.congr_right.mp (hR.edge_eq huw huv hsR h))⟩

/-- If `J` is 3-connected, then the set at each vertex of `J` has at least three vertices. -/
theorem three_le_ncard_rungHeads [Finite V] [Finite U] (hJ : J.IsVertexConnected 3) (u : U) :
    3 ≤ (rungHeads J R u).ncard := by
  have hex : ∀ v : J.neighborSet u, ∃ x, x ∈ rungHeads J R u ∧ x ∈ R u v := fun ⟨v, huv⟩ =>
    let ⟨x, hx, _, hxN, _⟩ := (hR.rungChoice.isUVRung u v huv).exists_head
    ⟨x, hxN, hx⟩
  choose f hf hfR using hex
  refine (hJ.three_le_ncard_neighborSet u).trans ?_
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  refine Nat.card_le_card_of_injective (fun v => ⟨f v, hf v⟩) fun v w h => Subtype.ext ?_
  have hfw : f v = f w := congrArg Subtype.val h
  exact Sym2.congr_right.mp (hR.edge_eq v.property w.property (hfR v) (hfw ▸ hfR w))

/-- Let `J` be 3-connected and `G` be Berge. If a vertex of the rung system has two different
neighbours in the set at `u`, then it is in this set. Otherwise it would be the vertex of a rung of
length zero in a triangle of `J` with three such rungs. -/
theorem mem_rungHeads_of_two_adj [Finite U] (hG : IsBerge G) (hJ : J.IsVertexConnected 3) {u : U}
    {x y z : V} (hz : z ∈ rungUnion J R) (hx : x ∈ rungHeads J R u) (hy : y ∈ rungHeads J R u)
    (hxy : x ≠ y) (hzx : G.Adj z x) (hzy : G.Adj z y) : z ∈ rungHeads J R u := by
  obtain ⟨a, b, hab, hzR⟩ := mem_rungUnion.mp hz
  obtain ⟨v, huv, hxv⟩ := exists_mem_of_mem_rungHeads hx
  obtain ⟨w, huw, hyw⟩ := exists_mem_of_mem_rungHeads hy
  have hvw := hR.ne_of_mem_rungHeads huv hx hy hxy hxv hyw
  by_contra hzu
  have key : ∀ {v' x'}, J.Adj u v' → x' ∈ R u v' → G.Adj z x' →
      z ∈ R u v' ∨ z ∈ rungHeads J R v' ∧ x' ∈ rungHeads J R v' := by
    intro v' x' huv' hx' hadj
    by_cases he : s(a, b) = s(u, v')
    · exact Or.inl ((hR.mem_congr hab he).mp hzR)
    obtain ⟨c, hzc, hxc⟩ := (hR.adj_iff hab huv' he hzR hx').mp hadj
    rcases hR.eq_or_eq_of_mem_rungHeads huv' hx' hxc with rfl | rfl
    exacts [absurd hzc hzu, Or.inr ⟨hzc, hxc⟩]
  rcases key huv hxv hzx with h | ⟨hzv, hxv'⟩ <;> rcases key huw hyw hzy with h' | ⟨hzw, hyw'⟩
  · exact hvw (Sym2.congr_right.mp (hR.edge_eq huv huw h h'))
  · exact (hR.eq_or_eq_of_mem_rungHeads huv h hzw).elim huw.ne' hvw.symm
  · exact (hR.eq_or_eq_of_mem_rungHeads huw h' hzv).elim huv.ne' hvw
  -- the three rungs around the triangle `uvw` have length zero
  have hvwJ : J.Adj v w := by
    rcases hR.eq_or_eq_of_mem_rungHeads hab hzR hzv with rfl | rfl <;>
      rcases hR.eq_or_eq_of_mem_rungHeads hab hzR hzw with rfl | rfl
    exacts [absurd rfl hvw, hab, hab.symm, absurd rfl hvw]
  have hodd := odd_sum_rung_lengths_triangle hG hJ hR.isJStripSystem hR.rungChoice.isUVRung huv hvwJ
    huw.symm
  rw [(hR.pathLength_eq_zero huv hx hxv').2, (hR.pathLength_eq_zero hvwJ hzv hzw).2,
    (hR.pathLength_eq_zero huw.symm hyw' hy).2] at hodd
  exact absurd hodd (by decide)

end IsRungSystem

/-- The lists `R u v` form a rung system of `J` in `G`, and the rung of the edge `c₁c₂` has positive
even length. -/
structure IsEvenRung {V U : Type*} (G : SimpleGraph V) (J : SimpleGraph U) (R : U → U → List V)
    (c₁ c₂ : U) : Prop extends IsRungSystem G J R where
  /-- The vertices `c₁` and `c₂` are the ends of an edge of `J`. -/
  adj : J.Adj c₁ c₂
  /-- The rung of this edge has even length. -/
  even : Even (pathLength (R c₁ c₂))
  /-- The rung of this edge has positive length. -/
  one_le : 1 ≤ pathLength (R c₁ c₂)

/-- The two ends of a rung of positive even length can be exchanged. -/
theorem IsEvenRung.symm {V U : Type*} {G : SimpleGraph V} {J : SimpleGraph U} {R : U → U → List V}
    {c₁ c₂ : U} (h : IsEvenRung G J R c₁ c₂) : IsEvenRung G J R c₂ c₁ where
  toIsRungSystem := h.toIsRungSystem
  adj := h.adj.symm
  even := h.rungChoice.pathLength_symm h.adj ▸ h.even
  one_le := h.rungChoice.pathLength_symm h.adj ▸ h.one_le

section Examples

/-- The graph `K₃,₃` is bipartite, so it appears in its line graph. The edges of `K₃,₃` are the
rungs of this appearance. -/
example : ∃ R, IsRungSystem (completeBipartiteGraph (Fin 3) (Fin 3)).lineGraph
    (completeBipartiteGraph (Fin 3) (Fin 3)) R := by
  have hJ := k33_three_connected
  have hbip := SimpleGraph.IsBipartite.completeBipartiteGraph (Fin 3) (Fin 3)
  obtain ⟨S, N, R, hSN, hForms, -, -⟩ := IsAppearance.exists_stripSystem (K := Set.univ)
    ⟨⟨isSubdivision_self _, hbip⟩, ⟨(SimpleGraph.induceUnivIso _).symm⟩⟩
  exact ⟨R, (rungChoice_of_formsLineGraph hJ hSN hForms).isRungSystem
    (PaperLib.SimpleGraph.IsPerfect.isBerge (isPerfect_lineGraph_of_isBipartite _ hbip)) hJ hSN⟩

end Examples

end PaperLib.PerfectGraph
