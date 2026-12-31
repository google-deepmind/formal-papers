/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Adjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.Axioms
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.Dictionary.RungEnds
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.RungChoices
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.RungSymmetry
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.BranchVertices
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Isomorphism
import Mathlib.Tactic.TypeStar

/-!
# A zero-length rung from a degenerate choice

Let `(S, N)` be a `J`-strip system with `J` 3-connected. Suppose one choice of rungs forms a
nondegenerate appearance of `J` and another forms a degenerate one. This file shows that some edge
`uv` of `J` has a rung of length zero in the second choice and a longer rung in the first. The
reason is that the rungs of length zero describe the edges between branch-vertices. A vertex that is
the whole rung `R u v` lies in `N u` and in `N v`, so it comes from an edge that joins the
branch-vertices of `u` and `v`. Conversely, such an edge comes from a rung of length zero. If every
rung of length zero in the second choice also had length zero in the first, then the edges that make
the second appearance degenerate would also be present in the first.

## Main results

* `exists_zero_rung_dictionary`: rungs of length zero and edges between branch-vertices
* `degenerate_of_zero_four_cycle`: four rungs of length zero that make `K₄` degenerate
* `exists_zero_four_cycle_of_degenerate`: the four rungs of length zero in a degenerate appearance
* `exists_zero_rung_of_degenerate`: the zero-length rung

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V U W : Type*} {G : SimpleGraph V} {J : SimpleGraph U} {S : U → U → Set V}
  {N : U → Set V}

/-- Let `(S, N)` be a `J`-strip system with `J` 3-connected, and let a choice of rungs `R` form
`L(H)`. Then there is an injective map `ι` from the vertices of `J` onto the branch-vertices of `H`
with two properties. The vertices `ι u` and `ι v` are adjacent exactly when `uv` is an edge of `J`
and `R u v` has length zero. Every vertex of `H` is a branch-vertex exactly when all rungs have
length zero. -/
theorem exists_zero_rung_dictionary [Finite U] [Finite W] (hJ : J.IsVertexConnected 3)
    (hSN : IsJStripSystem G J S N) {H : SimpleGraph W} {R : U → U → List V}
    (hForms : FormsLineGraph G J S N R H) :
    ∃ ι : U → W, Function.Injective ι ∧ Set.range ι = branchVertices H ∧
      (∀ u v : U, H.Adj (ι u) (ι v) ↔ J.Adj u v ∧ pathLength (R u v) = 0) ∧
      (Function.Surjective ι ↔ ∀ u v : U, J.Adj u v → pathLength (R u v) = 0) := by
  have hR := rungChoice_of_formsLineGraph hJ hSN hForms
  obtain ⟨φ⟩ := hForms.isAppearance.nonempty_iso
  obtain ⟨ι, hι⟩ := exists_incidence_dictionary hJ hSN hForms φ
  -- the vertex of a rung of length zero comes from an edge between the two branch-vertices
  have hzero : ∀ u v : U, J.Adj u v → pathLength (R u v) = 0 →
      ∀ e : H.edgeSet, (φ e : V) ∈ R u v → (e : Sym2 W) = s(ι u, ι v) := by
    intro u v huv hlen e he
    obtain ⟨s, t, hpath, hs, ht⟩ := (hR.isUVRung u v huv).exists_isPathFrom
    have hst : s = t := by
      by_contra h
      have := hpath.one_le_pathLength_of_ends_ne h
      omega
    have hes := hpath.eq_of_mem_of_ends_eq hst _ he
    exact (Sym2.mem_and_mem_iff fun h => huv.ne (hι.injective h)).mp
      ⟨(hι.mem_iff u e).mpr ((hs _ he).mpr hes),
        (hι.mem_iff v e).mpr ((ht _ he).mpr (hes.trans hst))⟩
  -- an edge between two branch-vertices comes from a rung of length zero
  have hadj : ∀ u v : U, H.Adj (ι u) (ι v) → J.Adj u v ∧ pathLength (R u v) = 0 := by
    intro u v h
    have hu := (hι.mem_iff u ⟨s(ι u, ι v), h⟩).mp (Sym2.mem_mk_left _ _)
    have hv := (hι.mem_iff v ⟨s(ι u, ι v), h⟩).mp (Sym2.mem_mk_right _ _)
    obtain ⟨w, huw, hxR⟩ := hR.exists_mem_of_mem_N hSN (φ ⟨s(ι u, ι v), h⟩).property hu
    have hvw : v = w := (hSN.eq_or_eq_of_mem_strip_of_mem_N huw
      ((hR.isUVRung u w huw).mem_strip _ hxR) hv).resolve_left fun hvu => h.ne (by rw [hvu])
    subst hvw
    exact ⟨huw, (hR.isUVRung u v huw).pathLength_eq_zero_of_common_end hxR hu hv⟩
  refine ⟨ι, hι.injective, hι.range_eq, fun u v => ⟨hadj u v, fun ⟨huv, hlen⟩ => ?_⟩,
    fun hsurj u v huv => ?_, fun hall w => ?_⟩
  · obtain ⟨x, hxR, -⟩ := (hR.isUVRung u v huv).exists_head
    obtain ⟨e, he, rfl⟩ := exists_edge φ (mem_rungUnion.mpr ⟨u, v, huv, hxR⟩)
    have hes : e = s(ι u, ι v) := hzero u v huv hlen ⟨e, he⟩ hxR
    rw [← SimpleGraph.mem_edgeSet, ← hes]
    exact he
  · -- the edge of the first vertex of `R u v` joins `ι u` to some `ι w`, and then `w = v`
    obtain ⟨x, hxR, hxS, hxN, -⟩ := (hR.isUVRung u v huv).exists_head
    obtain ⟨e, he, rfl⟩ := exists_edge φ (mem_rungUnion.mpr ⟨u, v, huv, hxR⟩)
    obtain ⟨z, hz⟩ : ∃ z, e = s(ι u, z) := Sym2.mem_iff_exists.mp ((hι.mem_iff u ⟨e, he⟩).mpr hxN)
    obtain ⟨w, rfl⟩ := hsurj z
    subst hz
    have hxw := (hι.mem_iff w ⟨s(ι u, ι w), he⟩).mp (Sym2.mem_mk_right _ _)
    obtain ⟨huw, hlen⟩ := hadj u w he
    have hwv : w = v :=
      (hSN.eq_or_eq_of_mem_strip_of_mem_N huv hxS hxw).resolve_left huw.ne'
    rwa [← hwv]
  · -- the vertex `w` lies on an edge, and this edge comes from a rung of length zero
    obtain ⟨z, hz⟩ :=
      (hForms.isAppearance.isBipartiteSubdivision.1.cyclicallyThreeConnected hJ).exists_adj w
    obtain ⟨u, v, huv, hxR⟩ := mem_rungUnion.mp (φ ⟨s(w, z), hz⟩).property
    have hes : s(w, z) = s(ι u, ι v) := hzero u v huv (hall u v huv) ⟨s(w, z), hz⟩ hxR
    have hw : w ∈ s(ι u, ι v) := by
      rw [← hes]
      exact Sym2.mem_mk_left w z
    rcases Sym2.mem_iff.mp hw with h | h
    · exact ⟨u, h.symm⟩
    · exact ⟨v, h.symm⟩

/-- Let `(S, N)` be a `J`-strip system, and let a choice of rungs `R` form `L(H)`, where `J` is
isomorphic to `K₄` with distinct vertices `a, b, c, d`. If the rungs `R a b`, `R b c`, `R c d` and
`R d a` all have length zero, then the appearance given by `H` is degenerate. -/
theorem degenerate_of_zero_four_cycle [Finite U] [Finite W]
    {H : SimpleGraph W} {R : U → U → List V} (hJ : J.IsVertexConnected 3)
    (hSN : IsJStripSystem G J S N) (hForms : FormsLineGraph G J S N R H)
    (hK4 : Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4))))
    {a b c d : U} (hnd : [a, b, c, d].Nodup) (hcover : ∀ u, u = a ∨ u = b ∨ u = c ∨ u = d)
    (hab : pathLength (R a b) = 0) (hbc : pathLength (R b c) = 0) (hcd : pathLength (R c d) = 0)
    (hda : pathLength (R d a) = 0) : DegenerateAppearance J H := by
  obtain ⟨ι, hinj, hrange, hadj, -⟩ := exists_zero_rung_dictionary hJ hSN hForms
  obtain ⟨e⟩ := id hK4
  have hne : ∀ {u v}, u ≠ v → pathLength (R u v) = 0 → H.Adj (ι u) (ι v) := fun huv h =>
    (hadj _ _).mpr ⟨e.map_adj_iff.mp (e.injective.ne huv), h⟩
  refine Or.inl ⟨hK4, ι a, ι b, ι c, ι d, hnd.map hinj, ?_, ?_, ?_, ?_,
    fun w hw => ?_⟩
  · exact hne (fun h => by simp [h] at hnd) hab
  · exact hne (fun h => by simp [h] at hnd) hbc
  · exact hne (fun h => by simp [h] at hnd) hcd
  · exact hne (fun h => by simp [h] at hnd) hda
  obtain ⟨u, rfl⟩ := hrange.superset hw
  rcases hcover u with he | he | he | he <;> rw [he] <;> simp

/-- Let `(S, N)` be a `J`-strip system, and let a choice of rungs `R` form `L(H)`, where `J` is
isomorphic to `K₄` and the line graph of `H` is degenerate. Then the vertices of `J` can be named
`a, b, c, d` so that the rungs `R a b`, `R b c`, `R c d` and `R d a` have length zero and the rungs
`R a c` and `R b d` do not. -/
theorem exists_zero_four_cycle_of_degenerate [Finite U] [Finite W] {H : SimpleGraph W}
    {R : U → U → List V} (hJ : J.IsVertexConnected 3) (hSN : IsJStripSystem G J S N)
    (hForms : FormsLineGraph G J S N R H) (hK4 : Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4))))
    (hdeg : DegenerateK4Appearance H) :
    ∃ a b c d : U, [a, b, c, d].Nodup ∧ (∀ u, u = a ∨ u = b ∨ u = c ∨ u = d) ∧
      (pathLength (R a b) = 0 ∧ pathLength (R b c) = 0 ∧ pathLength (R c d) = 0 ∧
        pathLength (R d a) = 0) ∧ pathLength (R a c) ≠ 0 ∧ pathLength (R b d) ≠ 0 := by
  obtain ⟨ι, hinj, hrange, hadj, -⟩ := exists_zero_rung_dictionary hJ hSN hForms
  obtain ⟨a, b, c, d, hdeg⟩ := hdeg
  obtain ⟨e⟩ := hK4
  -- the four-cycle consists of the branch-vertices
  have hcycle := hrange.trans (hdeg.branchVertices_eq (by
    rw [← hrange, Set.ncard_range_of_injective hinj, Nat.card_congr e.toEquiv, Nat.card_fin]))
  obtain ⟨hnd, hab, hbc, hcd, hda, -⟩ := hdeg
  obtain ⟨a, rfl⟩ : a ∈ Set.range ι := hcycle.superset (by simp)
  obtain ⟨b, rfl⟩ : b ∈ Set.range ι := hcycle.superset (by simp)
  obtain ⟨c, rfl⟩ : c ∈ Set.range ι := hcycle.superset (by simp)
  obtain ⟨d, rfl⟩ : d ∈ Set.range ι := hcycle.superset (by simp)
  have hnd' : [a, b, c, d].Nodup := List.Nodup.of_map ι (l := [a, b, c, d]) hnd
  -- the other two edges do not close triangles in the bipartite graph `H`
  have hpos : ∀ {u v w}, H.Adj (ι u) (ι v) → H.Adj (ι v) (ι w) → u ≠ w → pathLength (R u w) ≠ 0 :=
    fun huv hvw huw h => no_triangle_of_bipartite hForms.isAppearance.isBipartiteSubdivision.2 huv
      hvw ((hadj _ _).mpr ⟨e.map_adj_iff.mp (e.injective.ne huw), h⟩)
  refine ⟨a, b, c, d, hnd', fun u => ?_, ⟨((hadj _ _).mp hab).2, ((hadj _ _).mp hbc).2,
    ((hadj _ _).mp hcd).2, ((hadj _ _).mp hda).2⟩, hpos hab hbc ?_, hpos hbc hcd ?_⟩
  · have hu := hcycle.subset (Set.mem_range_self u)
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff, hinj.eq_iff] using hu
  · rintro rfl
    simp at hnd'
  · rintro rfl
    simp at hnd'

/-- Let `(S, N)` be a `J`-strip system with `J` 3-connected. If a choice of rungs forms a
nondegenerate appearance of `J` and another choice forms a degenerate appearance, then for some edge
`uv` of `J` the second choice has a rung of length zero and the first has a rung of length at least
one. -/
theorem exists_zero_rung_of_degenerate [Finite U] (hJ : J.IsVertexConnected 3)
    (hSN : IsJStripSystem G J S N) {n n' : ℕ} {H : SimpleGraph (Fin n)} {H' : SimpleGraph (Fin n')}
    {Rn Rd : U → U → List V}
    (hforms : FormsLineGraph G J S N Rn H) (hnondeg : NondegenerateAppearance J H)
    (hforms' : FormsLineGraph G J S N Rd H') (hdeg : DegenerateAppearance J H') :
    ∃ u v : U, J.Adj u v ∧ pathLength (Rd u v) = 0 ∧ 1 ≤ pathLength (Rn u v) := by
  by_contra! hcontra
  have hzero : ∀ u v : U, J.Adj u v → pathLength (Rd u v) = 0 → pathLength (Rn u v) = 0 :=
    fun u v huv h => Nat.lt_one_iff.mp (hcontra u v huv h)
  apply hnondeg
  rcases hdeg with ⟨hK4, hdeg⟩ | ⟨hnK4, ⟨eJ⟩, ⟨eH'⟩⟩
  · obtain ⟨a, b, c, d, hnd, hcover, ⟨hab, hbc, hcd, hda⟩, -⟩ :=
      exists_zero_four_cycle_of_degenerate hJ hSN hforms' hK4 hdeg
    obtain ⟨e⟩ := id hK4
    have hne : ∀ {u v}, u ≠ v → pathLength (Rd u v) = 0 → pathLength (Rn u v) = 0 := fun huv =>
      hzero _ _ (e.map_adj_iff.mp (e.injective.ne huv))
    obtain ⟨⟨hab', -, had', -⟩, ⟨hbc', -⟩, ⟨hcd', -⟩, -⟩ := by
      simpa only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or] using hnd
    exact degenerate_of_zero_four_cycle hJ hSN hforms hK4 hnd hcover (hne hab' hab)
      (hne hbc' hbc) (hne hcd' hcd) (hne (Ne.symm had') hda)
  · -- both graphs have six vertices, so every vertex of `H'` is a branch-vertex
    obtain ⟨ι, hinj, -, hadj, hall⟩ := exists_zero_rung_dictionary hJ hSN hforms
    obtain ⟨ι', hinj', -, -, hall'⟩ := exists_zero_rung_dictionary hJ hSN hforms'
    have hsurj' : Function.Surjective ι' :=
      hinj'.surjective_of_finite (eJ.toEquiv.trans eH'.symm.toEquiv)
    have hlen : ∀ u v : U, J.Adj u v → pathLength (Rn u v) = 0 := fun u v huv =>
      hzero u v huv (hall'.mp hsurj' u v huv)
    let e : J ≃g H :=
      { toEquiv := Equiv.ofBijective ι ⟨hinj, hall.mpr hlen⟩
        map_rel_iff' := fun {u v} => (hadj u v).trans ⟨And.left, fun h => ⟨h, hlen u v h⟩⟩ }
    exact Or.inr ⟨hnK4, ⟨eJ⟩, ⟨e.symm.trans eJ⟩⟩

end PaperLib.PerfectGraph
