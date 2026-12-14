/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Datum.K4Datum
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Datum.ComposeWitness
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.TypeStar

/-!
# Suppressing a vertex of degree two

To suppress a vertex `u` with two nonadjacent neighbours `a` and `b`, delete `u` and add the edge
`ab`. This file defines that graph and shows that a subdivision of `K₄` in it gives one in the
original graph, where the new edge is replaced by the track `a-u-b`. It is a step in the proof of
Dirac's theorem.

## Main definitions

* `Without`: the vertices other than `u`
* `suppressVertexGraph`: the graph with `u` deleted and the edge `ab` added

## Main results

* `hasK4Datum_of_suppress_vertex`: a subdivision lifts through suppression

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
* G. A. Dirac, *A property of 4-chromatic graphs and some remarks on critical graphs*, J. London
  Math. Soc. 27 (1952) 85–92, doi:10.1112/jlms/s1-27.1.85
-/

public section

namespace PaperLib.PerfectGraph

variable {U : Type*} [DecidableEq U]

/-- The subtype of vertices in `U` other than `u`. -/
abbrev Without (u : U) := {x : U // x ≠ u}

/-- The graph on `Without u` obtained from `G` by deleting `u` and adding the edge between `a`
and `b`. -/
@[expose] def suppressVertexGraph (G : SimpleGraph U) (u a b : U)
    (ha : a ≠ u) (hb : b ≠ u) : SimpleGraph (Without u) :=
  G.induce ({u} : Set U)ᶜ ⊔ SimpleGraph.edge (⟨a, ha⟩ : Without u) (⟨b, hb⟩ : Without u)

/-- The track in `G` corresponding to an edge of the suppressed graph. -/
private def suppressTrack (u a b : U) (x y : Without u) : List U :=
  if s((x : U), (y : U)) = s(a, b) then [(x : U), u, (y : U)] else [(x : U), (y : U)]

/-- Reversing the ends reverses the suppression track. -/
private theorem suppressTrack_reverse (u a b : U) (x y : Without u) :
    suppressTrack u a b y x = (suppressTrack u a b x y).reverse := by
  simp only [suppressTrack, Sym2.eq_swap]
  split_ifs <;> simp_all

omit [DecidableEq U] in
/-- A pair equal to `s(a, b)` has ends `a` and `b` in one of the two orders. -/
private theorem inserted_pair_ends {u a b : U} {x y : Without u}
    (hpair : s((x : U), (y : U)) = s(a, b)) :
    ((x : U) = a ∧ (y : U) = b) ∨ ((x : U) = b ∧ (y : U) = a) :=
  Sym2.eq_iff.mp hpair

omit [DecidableEq U] in
/-- Every edge of the suppressed graph other than `ab` is already an edge of `G`. -/
private theorem old_adj_of_suppressed_adj {G : SimpleGraph U} {u a b : U}
    {ha : a ≠ u} {hb : b ≠ u} {x y : Without u}
    (hxy : (suppressVertexGraph G u a b ha hb).Adj x y)
    (hne : s((x : U), (y : U)) ≠ s(a, b)) : G.Adj (x : U) (y : U) := by
  rcases hxy with hxy | hxy
  · exact hxy
  · rw [SimpleGraph.adj_edge] at hxy
    have hp : s((x : U), (y : U)) = s(a, b) := by
      simpa [Sym2.map_mk] using
        congrArg (Sym2.map (fun z : Without u ↦ (z : U))) hxy.1.symm
    exact (hne hp).elim

/-- The suppressed graph embeds as a subdivision in `G` by replacing `ab` with `a-u-b`. -/
private theorem suppressionWitness {G : SimpleGraph U} {u a b : U}
    (hau : G.Adj a u) (hub : G.Adj u b) :
    SubdivWitness
      (suppressVertexGraph G u a b hau.ne hub.ne.symm) G
      (fun x : Without u ↦ (x : U)) (suppressTrack u a b) := by
  refine ⟨Subtype.val_injective, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    have hxyne : x ≠ y := hxy.ne
    by_cases hp : s((x : U), (y : U)) = s(a, b)
    · have hxu : G.Adj (x : U) u := by
        rcases inserted_pair_ends hp with ⟨hx, -⟩ | ⟨hx, -⟩
        · simpa [hx] using hau
        · simpa [hx] using hub.symm
      have huy : G.Adj u (y : U) := by
        rcases inserted_pair_ends hp with ⟨-, hy⟩ | ⟨-, hy⟩
        · simpa [hy] using hub
        · simpa [hy] using hau.symm
      have hvalne : (x : U) ≠ (y : U) := fun h ↦ hxyne (Subtype.ext h)
      rw [suppressTrack, ite_eq_left hp]
      refine ⟨⟨by simp, ?_, ?_⟩, by simp, by simp⟩
      · have huyne : u ≠ (y : U) := y.property.symm
        simp [x.property, huyne, hvalne]
      · intro i hi
        have hi' : i = 0 ∨ i = 1 := by simp only [List.length_cons, List.length_nil] at hi; omega
        rcases hi' with rfl | rfl
        · simpa using hxu
        · simpa using huy
    · have hold : G.Adj (x : U) (y : U) := old_adj_of_suppressed_adj hxy hp
      have hvalne : (x : U) ≠ (y : U) := fun h ↦ hxyne (Subtype.ext h)
      rw [suppressTrack, ite_eq_right hp]
      refine ⟨⟨by simp, by simpa using hvalne, ?_⟩, by simp, by simp⟩
      · intro i hi
        have : i = 0 := by simp only [List.length_cons, List.length_nil] at hi; omega
        subst i
        simpa using hold
  · intro x y _
    by_cases hp : s((x : U), (y : U)) = s(a, b) <;>
      simp [suppressTrack, hp, trackLength]
  · intro x y _
    exact suppressTrack_reverse u a b x y
  · intro x y x' y' hxy hxy' hedge w hw hmem
    by_cases hp : s((x : U), (y : U)) = s(a, b)
    · have hw' : w = u := by simpa [suppressTrack, hp, trackInterior] using hw
      subst w
      have hp' : s((x' : U), (y' : U)) ≠ s(a, b) := by
        intro h
        apply hedge
        apply Sym2.map.injective Subtype.val_injective
        simpa [Sym2.map_mk] using hp.trans h.symm
      rw [suppressTrack, ite_eq_right hp'] at hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h | h
      · exact x'.property h.symm
      · exact y'.property h.symm
    · simp [suppressTrack, hp, trackInterior] at hw
  · intro x y hxy w hw hrange
    by_cases hp : s((x : U), (y : U)) = s(a, b)
    · have hw' : w = u := by simpa [suppressTrack, hp, trackInterior] using hw
      subst w
      rcases hrange with ⟨z, hz⟩
      exact z.property hz
    · simp [suppressTrack, hp, trackInterior] at hw

omit [DecidableEq U] in
/-- A datum in the graph obtained by suppressing `u` lifts to the original graph. -/
theorem hasK4Datum_of_suppress_vertex {G : SimpleGraph U} {u a b : U}
    (hau : G.Adj a u) (hub : G.Adj u b)
    (hdat : HasK4Datum (suppressVertexGraph G u a b hau.ne hub.ne.symm)) : HasK4Datum G :=
  open scoped Classical in
  hasK4Datum_of_subdivWitness hdat (suppressionWitness hau hub)

end PaperLib.PerfectGraph
