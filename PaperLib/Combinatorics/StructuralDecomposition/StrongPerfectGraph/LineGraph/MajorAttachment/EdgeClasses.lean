/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.VertexConnectivity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.BranchVertices
import Mathlib.Tactic.TypeStar

/-!
# Three classes of edges of a subdivision

In the proof of statement 6.1 the edges of `H` that matter fall into three disjoint sets `X`, `X₁`
and `X₂`, and both `X ∪ X₁` and `X ∪ X₂` saturate the line graph of `H`. This file states this
situation for a bipartite subdivision `H` of a 3-connected graph `J`, with no reference to the graph
in which the line graph of `H` appears.

The edges of `H` at a branch-vertex `ι u` are the first edges of the tracks `T u v`. So the classes
are described by three relations on the vertices of `J`: the track from `u` to `v` starts with an
edge of `X`, of `X₁` or of `X₂`. At each vertex `u` at most one track starts in `X₁`, at most one in
`X₂`, and all others start in `X`.

## Main results

* `EdgeClasses.symm`: the sets `X₁` and `X₂` can be exchanged
* `EdgeClasses.split_of_compl`: of two tracks at a vertex that do not start in `X`, one starts in
  `X₁` and the other in `X₂`
* `EdgeClasses.startsIn_of_ne`: the third tracks at a vertex start in `X`
* `EdgeClasses.exists_startsIn`: at each vertex some track starts in `X`
* `EdgeClasses.exists_split`: at some vertex two tracks start outside `X`
* `EdgeClasses.exists_split_of_unique`: this holds at each vertex where only one track starts in `X`
* `EdgeClasses.exists_two_startsIn`: at all other vertices two tracks start in `X`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 6.1)
-/

public section

namespace PaperLib.PerfectGraph

variable {U W : Type*} {J : SimpleGraph U} {H : SimpleGraph W} {ι : U → W} {T : U → U → List W}
  {X X₁ X₂ S : Set (Sym2 W)} {u v w t : U}

/-- A track that starts in a set of edges belongs to an edge of `J`. -/
@[grind →] theorem StartsIn.adj (h : StartsIn J ι T S u v) : J.Adj u v ∧ J.Adj v u ∧ u ≠ v :=
  ⟨h.1, h.1.symm, h.1.ne⟩

/-- Each track starts in `S` or in its complement. -/
theorem startsIn_or_compl (h : J.Adj u v) :
    StartsIn J ι T S u v ∨ StartsIn J ι T Sᶜ u v :=
  (em _).imp (⟨h, ·⟩) (⟨h, ·⟩)

/-- No track starts both in `S` and in its complement. -/
@[grind →] theorem StartsIn.not_compl (h : StartsIn J ι T S u v) : ¬ StartsIn J ι T Sᶜ u v :=
  fun h' => h'.2 h.2

/-- A track that starts in `S` and a track from the same vertex that does not start in `S` have
different ends. -/
theorem StartsIn.ne_of_compl (hv : StartsIn J ι T S u v) (hw : StartsIn J ι T Sᶜ u w) : v ≠ w :=
  fun h => hv.not_compl (h ▸ hw)

namespace EdgeClasses

/-- The sets `X₁` and `X₂` can be exchanged. -/
theorem symm (h : EdgeClasses J H ι T X X₁ X₂) : EdgeClasses J H ι T X X₂ X₁ :=
  ⟨h.threeConnected, h.subdivision, h.isBipartite, Set.union_right_comm X X₁ X₂ ▸ h.subset,
    h.disjoint₂, h.disjoint₁, h.disjoint.symm, h.saturates₂, h.saturates₁, h.not_saturates⟩

/-- The branch map and the tracks place a subdivision of `J` inside `H`. -/
theorem witness (h : EdgeClasses J H ι T X X₁ X₂) : SubdivWitness J H ι T :=
  h.subdivision.toSubdivWitness

/-- The two tracks of an edge of `J` have the same length. -/
@[grind →] theorem length_comm (h : EdgeClasses J H ι T X X₁ X₂) (huv : J.Adj u v) :
    pathLength (T v u) = pathLength (T u v) :=
  h.witness.pathLength_track_comm huv

/-- A track of length one from `u` to `v` starts in `S` at `v` when it starts in `S` at `u`. -/
@[grind →] theorem startsIn_comm (h : EdgeClasses J H ι T X X₁ X₂) (huv : StartsIn J ι T S u v)
    (h1 : pathLength (T u v) = 1) : StartsIn J ι T S v u :=
  ⟨huv.1.symm, h.witness.startEdge_comm huv.1 h1 ▸ huv.2⟩

/-- No track starts both in `X` and in `X₁`. -/
@[grind →] theorem not_startsIn₁ (h : EdgeClasses J H ι T X X₁ X₂) (huv : StartsIn J ι T X u v) :
    ¬ StartsIn J ι T X₁ u v := fun h₁ => Set.disjoint_left.mp h.disjoint₁ huv.2 h₁.2

/-- A track that starts in `X₁` does not start in `X`. -/
theorem compl_of_startsIn₁ (h : EdgeClasses J H ι T X X₁ X₂) (huv : StartsIn J ι T X₁ u v) :
    StartsIn J ι T Xᶜ u v := ⟨huv.1, fun hX => h.not_startsIn₁ ⟨huv.1, hX⟩ huv⟩

/-- No track starts both in `X₁` and in `X₂`. -/
@[grind →] theorem not_startsIn₁₂ (h : EdgeClasses J H ι T X X₁ X₂)
    (huv : StartsIn J ι T X₁ u v) : ¬ StartsIn J ι T X₂ u v :=
  fun h₂ => Set.disjoint_left.mp h.disjoint huv.2 h₂.2

/-- Of two edges at a branch-vertex that are not in `X`, one lies in `X₁` and the other in `X₂`. -/
theorem mem_of_notMem (h : EdgeClasses J H ι T X X₁ X₂) {z : W} (hz : z ∈ branchVertices H)
    {e f : Sym2 W} (he : e ∈ H.incidenceSet z) (hf : f ∈ H.incidenceSet z) (hef : e ≠ f)
    (heX : e ∉ X) (hfX : f ∉ X) : e ∈ X₁ ∧ f ∈ X₂ ∨ e ∈ X₂ ∧ f ∈ X₁ := by
  have h₁ : e ∈ X₁ ∨ f ∈ X₁ := by
    by_contra! hc
    exact hef (h.saturates₁ z hz ⟨he, not_or.mpr ⟨heX, hc.1⟩⟩ ⟨hf, not_or.mpr ⟨hfX, hc.2⟩⟩)
  have h₂ : e ∈ X₂ ∨ f ∈ X₂ := by
    by_contra! hc
    exact hef (h.saturates₂ z hz ⟨he, not_or.mpr ⟨heX, hc.1⟩⟩ ⟨hf, not_or.mpr ⟨hfX, hc.2⟩⟩)
  have he' : e ∈ X₁ → e ∉ X₂ := fun h₁ => Set.disjoint_left.mp h.disjoint h₁
  have hf' : f ∈ X₁ → f ∉ X₂ := fun h₁ => Set.disjoint_left.mp h.disjoint h₁
  tauto

/-- If two edges at a branch-vertex are not in `X`, then all other edges at this vertex are in
`X`. -/
theorem mem_of_ne (h : EdgeClasses J H ι T X X₁ X₂) {z : W} (hz : z ∈ branchVertices H)
    {e f g : Sym2 W} (he : e ∈ H.incidenceSet z) (hf : f ∈ H.incidenceSet z) (hef : e ≠ f)
    (heX : e ∉ X) (hfX : f ∉ X) (hg : g ∈ H.incidenceSet z) (hge : g ≠ e) (hgf : g ≠ f) :
    g ∈ X := by
  by_contra hgX
  have h₁ := h.mem_of_notMem hz he hf hef heX hfX
  have h₂ := h.mem_of_notMem hz hg he hge hgX heX
  have h₃ := h.mem_of_notMem hz hg hf hgf hgX hfX
  have hdisj := fun e (he : e ∈ X₁) => Set.disjoint_left.mp h.disjoint he
  have := hdisj e
  have := hdisj f
  have := hdisj g
  tauto

variable [Finite U]

/-- Every vertex `ι u` is a branch-vertex. -/
theorem mem_branchVertices (h : EdgeClasses J H ι T X X₁ X₂) (u : U) : ι u ∈ branchVertices H :=
  branch_eq_range h.threeConnected h.subdivision ▸ ⟨u, rfl⟩

/-- Of two tracks from `u` that do not start in `X`, one starts in `X₁` and the other in `X₂`. -/
theorem split_of_compl (h : EdgeClasses J H ι T X X₁ X₂) (hs : IsSplit J ι T X u v w) :
    StartsIn J ι T X₁ u v ∧ StartsIn J ι T X₂ u w ∨
      StartsIn J ι T X₂ u v ∧ StartsIn J ι T X₁ u w :=
  (h.mem_of_notMem (h.mem_branchVertices u) (h.witness.startEdge_mem_incidenceSet hs.left.1)
    (h.witness.startEdge_mem_incidenceSet hs.right.1)
    (hs.ne ∘ h.witness.startEdge_injective hs.left.1 hs.right.1) hs.left.2 hs.right.2).imp
    (fun h' => ⟨⟨hs.left.1, h'.1⟩, ⟨hs.right.1, h'.2⟩⟩)
    fun h' => ⟨⟨hs.left.1, h'.1⟩, ⟨hs.right.1, h'.2⟩⟩

/-- If one track from `u` starts in `X₁` and another one does not start in `X`, then the second one
starts in `X₂`. -/
theorem startsIn₂_of_ne (h : EdgeClasses J H ι T X X₁ X₂) (hv : StartsIn J ι T X₁ u v)
    (hw : StartsIn J ι T Xᶜ u w) (hvw : v ≠ w) : StartsIn J ι T X₂ u w :=
  (h.split_of_compl ⟨h.compl_of_startsIn₁ hv, hw, hvw⟩).elim (·.2) fun h' =>
    (h.not_startsIn₁₂ hv h'.1).elim

/-- If two tracks from `u` do not start in `X`, then all other tracks from `u` start in `X`. -/
theorem startsIn_of_ne (h : EdgeClasses J H ι T X X₁ X₂) (hs : IsSplit J ι T X u v w)
    (hut : J.Adj u t) (htv : t ≠ v) (htw : t ≠ w) :
    StartsIn J ι T X u t := by
  have hinc := fun {v} => h.witness.startEdge_mem_incidenceSet (v := v) (u := u)
  have hinj := fun {v w} => h.witness.startEdge_injective (v := v) (w := w) (u := u)
  exact ⟨hut, h.mem_of_ne (h.mem_branchVertices u) (hinc hs.left.1) (hinc hs.right.1)
    (hs.ne ∘ hinj hs.left.1 hs.right.1) hs.left.2 hs.right.2 (hinc hut)
    (htv ∘ hinj hut hs.left.1) (htw ∘ hinj hut hs.right.1)⟩

/-- If two tracks from `u` do not start in `X`, and only the track to `t` starts in `X`, then `u`
has only three neighbours. -/
theorem eq_of_adj (h : EdgeClasses J H ι T X X₁ X₂) (hu : IsSplit J ι T X u v w)
    (ht : ∀ s, StartsIn J ι T X u s → s = t) (s : U) (hs : J.Adj u s) : s = t ∨ s = v ∨ s = w := by
  by_contra! hne
  exact hne.1 (ht s (h.startsIn_of_ne hu hs hne.2.1 hne.2.2))

/-- At some vertex of `J` two tracks do not start in `X`. -/
theorem exists_split (h : EdgeClasses J H ι T X X₁ X₂) : ∃ u v w, IsSplit J ι T X u v w := by
  have hn := h.not_saturates
  simp only [SaturatesLineGraph, not_forall, Set.not_subsingleton_iff] at hn
  obtain ⟨z, hz, e, ⟨he, heX⟩, f, ⟨hf, hfX⟩, hef⟩ := hn
  obtain ⟨u, rfl⟩ := branch_eq_range h.threeConnected h.subdivision ▸ hz
  obtain ⟨v, huv, rfl⟩ := h.subdivision.exists_eq_startEdge he
  obtain ⟨w, huw, rfl⟩ := h.subdivision.exists_eq_startEdge hf
  exact ⟨u, v, w, ⟨huv, heX⟩, ⟨huw, hfX⟩, by rintro rfl; exact hef rfl⟩

/-- If no track from `u` other than the one to `t` starts in `X`, then every track from `u` that
does not start in `X` is one of two such tracks. -/
theorem exists_split_of_compl (h : EdgeClasses J H ι T X X₁ X₂)
    (hu : ∀ s, StartsIn J ι T X u s → s = t) (hv : StartsIn J ι T Xᶜ u v) :
    ∃ w, IsSplit J ι T X u v w := by
  obtain ⟨w, huw, hwt, hwv⟩ := h.threeConnected.exists_adj_ne_ne u t v
  exact ⟨w, hv, (startsIn_or_compl huw).resolve_left (hwt ∘ hu w), hwv.symm⟩

/-- If no track from `u` other than the one to `t` starts in `X`, then two tracks from `u` do not
start in `X`. -/
theorem exists_split_of_unique (h : EdgeClasses J H ι T X X₁ X₂)
    (hu : ∀ s, StartsIn J ι T X u s → s = t) :
    ∃ v w, IsSplit J ι T X u v w := by
  obtain ⟨v, huv, hvt, -⟩ := h.threeConnected.exists_adj_ne_ne u t t
  exact ⟨v, h.exists_split_of_compl hu ((startsIn_or_compl huv).resolve_left (hvt ∘ hu v))⟩

/-- At each vertex of `J` some track starts in `X`. -/
theorem exists_startsIn (h : EdgeClasses J H ι T X X₁ X₂) (u : U) : ∃ t, StartsIn J ι T X u t := by
  by_contra! hc
  obtain ⟨v, w, hu⟩ := h.exists_split_of_unique (t := u) fun s hs => (hc s hs).elim
  obtain ⟨t, hut, htv, htw⟩ := h.threeConnected.exists_adj_ne_ne u v w
  exact hc t (h.startsIn_of_ne hu hut htv htw)

/-- If at most one track from `u` does not start in `X`, then two tracks from `u` start in `X`. -/
theorem exists_two_startsIn (h : EdgeClasses J H ι T X X₁ X₂)
    (hu : ∀ v w, StartsIn J ι T Xᶜ u v → StartsIn J ι T Xᶜ u w → v = w) :
    ∃ v w, StartsIn J ι T X u v ∧ StartsIn J ι T X u w ∧ v ≠ w := by
  by_contra! hc
  obtain ⟨v, huv⟩ := h.threeConnected.exists_adj u
  obtain ⟨w, huw, hwv, -⟩ := h.threeConnected.exists_adj_ne_ne u v v
  obtain ⟨t, hut, htv, htw⟩ := h.threeConnected.exists_adj_ne_ne u v w
  have h₁ := startsIn_or_compl (ι := ι) (T := T) (S := X) huv
  have h₂ := startsIn_or_compl (ι := ι) (T := T) (S := X) huw
  have h₃ := startsIn_or_compl (ι := ι) (T := T) (S := X) hut
  grind

end EdgeClasses

end PaperLib.PerfectGraph
