/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedSets
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Components
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.VertexConnectivity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.BranchVertices
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackEdges
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackWalk
import Mathlib.Tactic.TypeStar

/-!
# Deleting vertices from a cyclically 3-connected graph

A cyclically 3-connected graph `H` is a subdivision of a 3-connected graph `J`. This file shows two
facts about deleting a few vertices from `H`. After deleting at most two vertices, any two remaining
branch-vertices are still joined. After deleting at most one vertex, the whole graph stays
connected, so `H` has no cutvertex.

The reason is the same in both cases. A deleted vertex of `H` is either a branch-vertex or an
internal vertex of one track. So it removes from `J` either one vertex or one edge, and a
3-connected graph stays connected after losing two vertices or edges.

As a consequence, if `S` has at least two vertices, every nonempty component of the complement of
`S` has at least two attachments in `S`.

## Main results

* `reachableIn_of_deleted`: deleting vertices and edges, fewer than three in total, from the
  3-connected graph
* `CyclicallyThreeConnected.reachableIn_compl`: deleting two vertices keeps the remaining
  branch-vertices joined
* `CyclicallyThreeConnected.connectedSet_compl_of_subsingleton`: no cutvertex
* `CyclicallyThreeConnected.isVertexConnected_two`: the graph is 2-connected
* `CyclicallyThreeConnected.two_attachments_of_component`: a component has two attachments

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {W : Type*} {H : SimpleGraph W} {X : Set W}

/-! ### Deleting vertices of a subdivision -/

/-- Let `J` be 3-connected, and delete from `J` a set `A` of vertices and a set `E` of edges, fewer
than three in total. Let `f` map the vertices outside `A` into `X`, so that the ends of every edge
that is left go to vertices that reach each other inside `X`. Then the images of any two vertices
outside `A` reach each other inside `X`. -/
theorem reachableIn_of_deleted {U : Type*} [Finite U] {J : SimpleGraph U}
    (hJ : J.IsVertexConnected 3) (f : U → W) {A : Set U} {E : Set (Sym2 U)}
    (hAE : A.encard + E.encard < 3) (hmem : ∀ c ∉ A, f c ∈ X)
    (hedge : ∀ c ∉ A, ∀ d ∉ A, J.Adj c d → s(c, d) ∉ E → ReachableIn H X (f c) (f d))
    {p q : U} (hp : p ∉ A) (hq : q ∉ A) : ReachableIn H X (f p) (f q) := by
  have hconn : ConnectedSet (J.deleteEdges E) Aᶜ :=
    (hJ.connected_deleteEdges_induce_compl hAE).preconnected
  refine (hconn.reachableIn subset_rfl hp hq).map f hmem fun c hc d hd hcd => ?_
  obtain ⟨hcd, hne⟩ := SimpleGraph.deleteEdges_adj.mp hcd
  exact hedge c hc d hd hcd hne

/-- Let `ι` and `T` place a subdivision of a 3-connected graph `J` inside `H`, and delete a set `S`
of at most two vertices of `H`. Then any two vertices `ι p` and `ι q` outside `S` still reach each
other. The reason is that a vertex of `S` is some `ι u` or an internal vertex of one track, so it
destroys at most one vertex or one edge of `J`. -/
private theorem SubdivWitness.reachableIn_compl {U : Type*} [Finite U] {J : SimpleGraph U}
    (hJ : J.IsVertexConnected 3) {ι : U → W} {T : U → U → List W} (hD : SubdivWitness J H ι T)
    {S : Set W} (hS : S.encard ≤ 2) {p q : U} (hp : ι p ∉ S) (hq : ι q ∉ S) :
    ReachableIn H Sᶜ (ι p) (ι q) := by
  have : Nonempty W := ⟨ι p⟩
  have : Nonempty U := ⟨p⟩
  -- `E` is the set of edges whose track has an internal vertex in `S`
  let E : Set (Sym2 U) := {e | ∃ x ∈ S, ∃ a b, J.Adj a b ∧ e = s(a, b) ∧ x ∈ interior (T a b)}
  have hE : ∀ e ∈ E, ∃ x ∈ S, ∃ a b, J.Adj a b ∧ e = s(a, b) ∧ x ∈ interior (T a b) :=
    fun _ he => he
  choose! g hgS a b hab he hgi using hE
  have hginj : Set.InjOn g E := by
    intro e h e' h' hgg
    by_contra hne
    refine hD.disj _ _ _ _ (hab e h) (hab e' h') ?_ _ (hgi e h) ?_
    · rwa [← he e h, ← he e' h']
    · rw [hgg]
      exact interior_subset (hgi e' h')
  have hcard : (ι ⁻¹' S).encard + E.encard < 3 := by
    have hdisj : Disjoint (ι '' (ι ⁻¹' S)) (g '' E) := by
      rw [Set.disjoint_left]
      rintro _ ⟨u, -, rfl⟩ ⟨e, h, hgu⟩
      exact hD.new _ _ (hab e h) _ (hgi e h) ⟨u, hgu.symm⟩
    rw [← hD.inj.encard_image (ι ⁻¹' S), ← hginj.encard_image, ← Set.encard_union_eq hdisj]
    exact ((Set.encard_le_encard (Set.union_subset (Set.image_preimage_subset ι S)
      (Set.image_subset_iff.mpr hgS))).trans hS).trans_lt (by norm_num)
  refine reachableIn_of_deleted hJ ι hcard (fun _ hc => hc) (fun c hc d hd hcd hne => ?_) hp hq
  refine (hD.track c d hcd).reachableIn fun z hz hzS => ?_
  by_cases hint : z ∈ interior (T c d)
  · exact hne ⟨z, hzS, c, d, hcd, rfl, hint⟩
  · rcases (hD.track c d hcd).eq_or_eq_of_notMem_interior hz hint with rfl | rfl
    · exact hc hzS
    · exact hd hzS

/-- After deleting a set `S` of at most two vertices from a cyclically 3-connected graph, any two
branch-vertices outside `S` still reach each other. -/
theorem CyclicallyThreeConnected.reachableIn_compl (hc3 : CyclicallyThreeConnected H) {S : Set W}
    (hS : S.encard ≤ 2) {u v : W} (hub : u ∈ branchVertices H) (hvb : v ∈ branchVertices H)
    (hu : u ∉ S) (hv : v ∉ S) : ReachableIn H Sᶜ u v := by
  obtain ⟨n, J, hJ, ι, T, hD⟩ := hc3
  rw [branch_eq_range hJ hD] at hub hvb
  obtain ⟨p, rfl⟩ := hub
  obtain ⟨q, rfl⟩ := hvb
  exact hD.reachableIn_compl hJ hS hu hv

/-! ### No cutvertex -/

/-- A cyclically 3-connected graph stays connected after deleting a set of at most one vertex. So it
has no cutvertex. -/
theorem CyclicallyThreeConnected.connectedSet_compl_of_subsingleton
    (hc3 : CyclicallyThreeConnected H) {A : Set W} (hA : A.Subsingleton) : ConnectedSet H Aᶜ := by
  obtain ⟨n, J, hJ, ι, T, hD⟩ := hc3
  -- every remaining vertex reaches some remaining `ι x` along its track
  have hreduce : ∀ w ∉ A, ∃ x, ReachableIn H Aᶜ w (ι x) := by
    intro w hw
    rcases hD.cover w with ⟨x, rfl⟩ | ⟨x, y, hxy, hint⟩
    · exact ⟨x, .refl hw⟩
    · rcases (hD.track x y hxy).reachableIn_or_reachableIn (X := Aᶜ)
          (fun z hz z' hz' => hA (not_not.mp hz.2) (not_not.mp hz'.2)) (interior_subset hint) hw
        with h | h
      · exact ⟨x, h⟩
      · exact ⟨y, h⟩
  have hA2 : A.encard ≤ 2 := (Set.encard_le_one_iff_subsingleton.mpr hA).trans (by norm_num)
  refine connectedSet_of_forall_reachableIn fun u hu v hv => ?_
  obtain ⟨x, hx⟩ := hreduce u hu
  obtain ⟨y, hy⟩ := hreduce v hv
  exact hx.trans ((hD.reachableIn_compl hJ hA2 hx.mem_right hy.mem_right).trans hy.symm)

/-- A finite cyclically 3-connected graph is 2-connected. -/
theorem CyclicallyThreeConnected.isVertexConnected_two [Finite W]
    (hc3 : CyclicallyThreeConnected H) : H.IsVertexConnected 2 := by
  refine SimpleGraph.isVertexConnected_iff.mpr ⟨?_, fun s hs => ?_⟩
  · obtain ⟨n, J, hJ, ι, T, hD⟩ := hc3
    have h : 2 + 1 ≤ Nat.card W := (Nat.le_succ _).trans
      (hJ.add_one_le_natCard.trans (Nat.card_le_card_of_injective ι hD.inj))
    rw [ENat.card_eq_coe_natCard]
    exact_mod_cast h
  · exact hc3.connectedSet_compl_of_subsingleton
      (Set.encard_le_one_iff_subsingleton.mp (Order.le_of_lt_add_one hs))

/-! ### Attachments of a component -/

/-- Let `H` be cyclically 3-connected, and let `S` have at least two vertices. Then every nonempty
component of the complement of `S` has neighbours at two or more vertices of `S`. -/
theorem CyclicallyThreeConnected.two_attachments_of_component [Finite W]
    (hc3 : CyclicallyThreeConnected H) (S F : Set W) (hF : IsComponent H Sᶜ F) (hFne : F.Nonempty)
    (hS : 2 ≤ S.ncard) : 2 ≤ {w ∈ S | ∃ f ∈ F, H.Adj f w}.ncard := by
  by_contra hcon
  have hconn := hc3.connectedSet_compl_of_subsingleton
    (Set.ncard_le_one_iff_subsingleton (s := {w ∈ S | ∃ f ∈ F, H.Adj f w}).mp (by omega))
  obtain ⟨f, hf⟩ := hFne
  -- without its attachments `S` is cut off from `F`, so `S` consists of attachments
  have hSA : S ⊆ {w ∈ S | ∃ f ∈ F, H.Adj f w} := by
    intro w hw
    by_contra hwA
    refine hF.subset ((hconn.reachableIn subset_rfl (fun h => hF.subset hf h.1) hwA).mem_of_closed
      ?_ hf) hw
    exact fun x hx y hy hadj => hF.mem_of_adj hx (fun hyS => hy ⟨hyS, x, hx, hadj⟩) hadj
  have := Set.ncard_le_ncard hSA
  omega

end PaperLib.PerfectGraph
