/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.SmallAttachment.StarBranch.StarBranchContext
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.SmallAttachment.TwoStars.BranchDeletedGraph
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.SmallAttachment.TwoStars.OffBranchConnectivity
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.BranchComplementConnected
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.BranchTracks
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.Counting
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.Datum.Compose
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.NoEvenTrack.WindowEdgeStructure
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.TrackThroughEdgeParts
import Mathlib.Tactic.TypeStar

/-!
# Tracks off the branch between the two cliques

When `c₁` and `c₂` are joined by a branch, the argument runs in the graph obtained from `H` by
deleting the edges and internal vertices of that branch. This file shows that this graph satisfies
the hypotheses of the theorem on tracks through prescribed edge parts. It also defines the split of
the remaining edges at `cᵢ` by adjacency to the end of the path.

## Main definitions

* `adjPartOff`: edges at `c` off `E` whose image is adjacent to `p`
* `nonAdjPartOff`: edges at `c` off `E` whose image is not adjacent to `p`

## Main results

* `exists_partitioned_track_off_branch`: a track through the prescribed edge parts in the graph
  without the branch
* `far_end_off_branch`: the far end of an edge at a branch end lies off the branch

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {W : Type*} [Fintype W] [DecidableEq W]

omit [DecidableEq W] [Fintype W] in
/-- In a cyclically 3-connected graph, the vertices off a branch with at least two vertices form a
connected set. This restates `branch_complement_connected`. -/
theorem connectedSet_compl_of_isBranch [Finite W] {H : SimpleGraph W}
    (hc3 : CyclicallyThreeConnected H)
    {q : List W} (hq : IsBranch H q) (hq2 : 2 ≤ q.length) :
    ConnectedSet H ({x : W | x ∈ q}ᶜ) :=
  haveI := Fintype.ofFinite W
  open scoped Classical in
  branch_complement_connected hc3 hq hq2

omit [DecidableEq W] [Fintype W] in
/-- The far end of an edge at an end of the branch that is not an edge of the branch lies off
the branch. -/
theorem far_end_off_branch [Finite W] {H : SimpleGraph W} {q : List W} {c₁ c₂ : W}
    (hq : IsBranch H q) (hfrom : IsTrackFrom H q c₁ c₂)
    (hchord : ∀ f ∈ H.edgeSet, c₁ ∈ f → c₂ ∈ f → f ∈ trackEdges q)
    {c : W} (hc : c = c₁ ∨ c = c₂) {e : Sym2 W} (he : e ∈ H.edgeSet) (hce : c ∈ e)
    (hE : e ∉ trackEdges q) : ∃ a, e = s(c, a) ∧ H.Adj c a ∧ a ∉ q := by
  have := Fintype.ofFinite W
  classical
  obtain ⟨a, rfl⟩ := Sym2.mem_iff_exists.mp hce
  have hadj : H.Adj c a := he
  refine ⟨a, rfl, hadj, ?_⟩
  intro haq
  by_cases hint : a ∈ trackInterior q
  · obtain ⟨j, hj, hja⟩ := mem_trackInterior_iff q a |>.mp hint
    have hsub : incidentEdges H (q[j + 1]'(by omega)) ⊆ trackEdges q :=
      incidentEdges_internal_subset hq (by omega) (by omega)
    rw [hja] at hsub
    exact hE (hsub ⟨he, Sym2.mem_mk_right _ _⟩)
  · have hends := mem_ends_of_mem hfrom.head?_eq hfrom.getLast?_eq haq hint
    have hne : a ≠ c := hadj.ne'
    refine hE (hchord _ he ?_ ?_)
    · rcases hc with rfl | rfl
      · exact Sym2.mem_mk_left _ _
      · rcases hends with rfl | rfl
        · exact Sym2.mem_mk_right _ _
        · exact absurd rfl hne
    · rcases hc with rfl | rfl
      · rcases hends with rfl | rfl
        · exact absurd rfl hne
        · exact Sym2.mem_mk_right _ _
      · exact Sym2.mem_mk_left _ _

omit [DecidableEq W] [Fintype W] in
/-- Deleting the edges and internal vertices of a branch `q` from a cyclically 3-connected graph
leaves the complement of any off-branch edge incident with an end of `q` connected. -/
private theorem connectedSet_compl_edge_deleteEdgesInduce [Finite W] {H : SimpleGraph W}
    (hc3 : CyclicallyThreeConnected H) {c₁ c₂ : W} {q : List W}
    (hq : IsBranch H q) (hfrom : IsTrackFrom H q c₁ c₂) (hne12 : c₁ ≠ c₂)
    {c a : W} {u v : ↥({x : W | x ∉ trackInterior q})}
    (hc : c = c₁ ∨ c = c₂) (haq : a ∉ q) (hadj : H.Adj c a)
    (huv : ((u : W) = c ∧ (v : W) = a) ∨ ((u : W) = a ∧ (v : W) = c)) :
    ConnectedSet (deleteEdgesInduce H (trackEdges q) {x : W | x ∉ trackInterior q})
      (({u, v} : Set ↥({x : W | x ∉ trackInterior q}))ᶜ) := by
  have := Fintype.ofFinite W
  classical
  have hedgeY : ∀ x ∈ (({c, a} : Set W)ᶜ) \ {x : W | x ∈ trackInterior q},
      ∀ y ∈ (({c, a} : Set W)ᶜ) \ {x : W | x ∈ trackInterior q}, s(x, y) ∉ trackEdges q := by
    intro x hx y hy hmem
    rcases trackEdge_endpoint hfrom hmem with ⟨z, hz, hze⟩ | heq
    · rcases Sym2.mem_iff.mp hze with h | h
      · exact hx.2 (h ▸ hz)
      · exact hy.2 (h ▸ hz)
    · have hcmem : c ∈ s(x, y) := by
        rw [heq]; rcases hc with rfl | rfl
        · exact Sym2.mem_mk_left _ _
        · exact Sym2.mem_mk_right _ _
      rcases Sym2.mem_iff.mp hcmem with h | h
      · exact hx.1 (Or.inl h.symm)
      · exact hy.1 (Or.inl h.symm)
  have hmemuv : ∀ x : W, (x = (u : W) ∨ x = (v : W)) ↔ (x = c ∨ x = a) := by
    rcases huv with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> tauto
  have hY : ConnectedSet H ((({c, a} : Set W)ᶜ) \ {x : W | x ∈ trackInterior q}) := by
    rcases hc with rfl | rfl
    · exact interior_edge_complement_connected hc3 hq hfrom (Or.inl rfl) (Or.inr rfl)
        hne12 haq hadj
    · exact interior_edge_complement_connected hc3 hq hfrom (Or.inr rfl) (Or.inl rfl)
        (Ne.symm hne12) haq hadj
  refine connectedSet_deleteEdgesInduce ?_ hedgeY hY
  intro x
  constructor
  · rintro ⟨hx1, hx2⟩
    refine ⟨hx2, ?_⟩
    rintro (h | h)
    · exact hx1 ((hmemuv x).mp (Or.inl (congrArg Subtype.val h)))
    · exact hx1 ((hmemuv x).mp (Or.inr (congrArg Subtype.val h)))
  · rintro ⟨hxS, hxT⟩
    refine ⟨?_, hxS⟩
    intro hcon
    rcases (hmemuv x).mpr hcon with h | h
    · exact hxT (Or.inl (Subtype.ext h))
    · exact hxT (Or.inr (Subtype.ext h))

omit [DecidableEq W] [Fintype W] in
/-- Deleting the edges and internal vertices of a branch `q` leaves the complement of its two
endpoints connected. -/
private theorem connectedSet_compl_ends_deleteEdgesInduce [Finite W] {H : SimpleGraph W}
    (hc3 : CyclicallyThreeConnected H) {c₁ c₂ : W} {q : List W}
    (hq : IsBranch H q) (hfrom : IsTrackFrom H q c₁ c₂) (hq2 : 2 ≤ q.length)
    (hc₁S : c₁ ∈ {x : W | x ∉ trackInterior q}) (hc₂S : c₂ ∈ {x : W | x ∉ trackInterior q}) :
    ConnectedSet (deleteEdgesInduce H (trackEdges q) {x : W | x ∉ trackInterior q})
      (({⟨c₁, hc₁S⟩, ⟨c₂, hc₂S⟩} : Set ↥({x : W | x ∉ trackInterior q}))ᶜ) := by
  have hc₁q : c₁ ∈ q := List.mem_of_head? hfrom.head?_eq
  have hc₂q : c₂ ∈ q := List.mem_of_getLast? hfrom.getLast?_eq
  refine connectedSet_deleteEdgesInduce ?_ ?_ (connectedSet_compl_of_isBranch hc3 hq hq2)
  · intro x
    constructor
    · intro hx
      have hxS : x ∈ {x : W | x ∉ trackInterior q} := fun hcon =>
        hx (mem_track_of_mem_trackInterior hcon)
      refine ⟨hxS, ?_⟩
      rintro (h | h)
      · exact hx (by rw [show x = c₁ from congrArg Subtype.val h]; exact hc₁q)
      · exact hx (by rw [show x = c₂ from congrArg Subtype.val h]; exact hc₂q)
    · rintro ⟨hxS, hxT⟩ hxq
      rcases (mem_iff_interior_or_end hfrom).mp hxq with h | h | h
      · exact hxS h
      · exact hxT (Or.inl (Subtype.ext h))
      · exact hxT (Or.inr (Subtype.ext h))
  · intro x hx y _ hmem
    exact hx (mem_of_mem_trackEdges hmem).1

omit [DecidableEq W] [Fintype W] in
/-- Mapping a partitioned track in `deleteEdgesInduce H (trackEdges q) S` back to `H` preserves
the length, track property, branch avoidance, and prescribed end edges. -/
private theorem map_val_partitioned_track {H : SimpleGraph W} {q : List W} {S : Set W}
    {C₁ D₁ C₂ : Set (Sym2 W)} {c₂ : ↥S} {t : List ↥S} (ht3 : 3 ≤ t.length)
    (htrack : IsTrackList (deleteEdgesInduce H (trackEdges q) S) t)
    (htA : s(t[0], t[1]) ∈ (Sym2.map Subtype.val ⁻¹' C₁ : Set (Sym2 ↥S)))
    (htB : s(t[1], t[2]) ∈ (Sym2.map Subtype.val ⁻¹' D₁ : Set (Sym2 ↥S)))
    (htlast : t.getLast? = some c₂)
    (htA' : s(t[t.length - 2], t[t.length - 1]) ∈ (Sym2.map Subtype.val ⁻¹' C₂ : Set (Sym2 ↥S))) :
    ∃ (t' : List W) (_ht : 3 ≤ t'.length), IsTrackList H t' ∧
      (∀ e ∈ trackEdges t', e ∉ trackEdges q) ∧
      s(t'[0], t'[1]) ∈ C₁ ∧ s(t'[1], t'[2]) ∈ D₁ ∧
      t'.getLast? = some (c₂ : W) ∧ s(t'[t'.length - 2], t'[t'.length - 1]) ∈ C₂ := by
  refine ⟨t.map Subtype.val, by rw [List.length_map]; exact ht3,
    isTrackList_map_val_of_deleteEdgesInduce htrack, trackEdges_map_notMem htrack, ?_, ?_, ?_, ?_⟩
  · rw [List.getElem_map, List.getElem_map]; exact htA
  · rw [List.getElem_map, List.getElem_map]; exact htB
  · rw [List.getLast?_map, htlast]; rfl
  · simp only [List.length_map]
    rw [List.getElem_map, List.getElem_map]; exact htA'

omit [DecidableEq W] [Fintype W] in
/-- If no single vertex of `H` covers `A₁ ∪ A₂`, then no vertex of `S` covers their preimages. -/
private theorem not_exists_cover_preimage {H : SimpleGraph W} {q : List W} {S : Set W}
    {c₁ c₂ : W} {A₁ B₁ A₂ B₂ : Set (Sym2 W)}
    (hpart₁ : A₁ ∪ B₁ = incidentEdges H c₁ \ trackEdges q)
    (hpart₂ : A₂ ∪ B₂ = incidentEdges H c₂ \ trackEdges q)
    (hlift : ∀ c : W, (c = c₁ ∨ c = c₂) → ∀ e ∈ incidentEdges H c \ trackEdges q,
      ∃ e' : Sym2 ↥S, Sym2.map Subtype.val e' = e)
    (hnocover : ¬ ∃ w : W, ∀ e ∈ A₁ ∪ A₂, w ∈ e) :
    ¬ ∃ w : ↥S, ∀ e ∈ (Sym2.map Subtype.val ⁻¹' A₁ ∪
      Sym2.map Subtype.val ⁻¹' A₂ : Set (Sym2 ↥S)), w ∈ e := by
  rintro ⟨w, hw⟩
  refine hnocover ⟨(w : W), fun e he => ?_⟩
  have key : ∀ (c : W) (C D : Set (Sym2 W)), (c = c₁ ∨ c = c₂) →
      C ∪ D = incidentEdges H c \ trackEdges q → e ∈ C →
      (∀ e' : Sym2 ↥S, e' ∈ (Sym2.map Subtype.val ⁻¹' C : Set (Sym2 ↥S)) → w ∈ e') →
      (w : W) ∈ e := by
    intro c C D hc hpart heC hcov
    obtain ⟨e', he'⟩ := hlift c hc e (hpart ▸ Set.mem_union_left D heC)
    have hwe' : w ∈ e' := hcov e' (by rw [Set.mem_preimage, he']; exact heC)
    rw [← he']
    exact Sym2.mem_map.mpr ⟨w, hwe', rfl⟩
  rcases he with he | he
  · exact key c₁ A₁ B₁ (Or.inl rfl) hpart₁ he (fun e' h => hw e' (Or.inl h))
  · exact key c₂ A₂ B₂ (Or.inr rfl) hpart₂ he (fun e' h => hw e' (Or.inr h))

omit [DecidableEq W] [Fintype W] in
/-- Let `q` be a branch from `c₁` to `c₂`, and split the edges at each `cᵢ` off the branch into
parts `Aᵢ` and `Bᵢ` as in `exists_track_through_edge_parts`. Then, in the graph obtained by deleting
the edges and internal vertices of `q`, there is a track through the prescribed parts, possibly
after exchanging the two ends. Its edges avoid the branch. -/
theorem exists_partitioned_track_off_branch [Finite W] {H : SimpleGraph W} (hc3 :
    CyclicallyThreeConnected H)
    {c₁ c₂ : W} {q : List W} (hq : IsBranch H q) (hfrom : IsTrackFrom H q c₁ c₂)
    (hq2 : 2 ≤ q.length)
    (hchord : ∀ f ∈ H.edgeSet, c₁ ∈ f → c₂ ∈ f → f ∈ trackEdges q)
    (A₁ B₁ A₂ B₂ : Set (Sym2 W))
    (hpart₁ : A₁ ∪ B₁ = incidentEdges H c₁ \ trackEdges q) (hdisj₁ : Disjoint A₁ B₁)
    (hpart₂ : A₂ ∪ B₂ = incidentEdges H c₂ \ trackEdges q) (hdisj₂ : Disjoint A₂ B₂)
    (hA₁ : A₁.Nonempty) (hA₂ : A₂.Nonempty) (hB : B₁.Nonempty ∨ B₂.Nonempty)
    (hnocover : ¬ ∃ w : W, ∀ e ∈ A₁ ∪ A₂, w ∈ e) :
    (∃ (t : List W) (_ht : 3 ≤ t.length), IsTrackList H t ∧
        (∀ e ∈ trackEdges t, e ∉ trackEdges q) ∧
        s(t[0], t[1]) ∈ A₁ ∧ s(t[1], t[2]) ∈ B₁ ∧
        t.getLast? = some c₂ ∧ s(t[t.length - 2], t[t.length - 1]) ∈ A₂) ∨
    (∃ (t : List W) (_ht : 3 ≤ t.length), IsTrackList H t ∧
        (∀ e ∈ trackEdges t, e ∉ trackEdges q) ∧
        s(t[0], t[1]) ∈ A₂ ∧ s(t[1], t[2]) ∈ B₂ ∧
        t.getLast? = some c₁ ∧ s(t[t.length - 2], t[t.length - 1]) ∈ A₁) := by
  have := Fintype.ofFinite W
  classical
  set S : Set W := {x : W | x ∉ trackInterior q} with hSdef
  have : Fintype ↥S := Fintype.ofFinite _
  have : DecidableEq ↥S := fun a b => Classical.dec _
  have hnd : q.Nodup := hq.1.nodup
  have hc₁S : c₁ ∈ S := head_notMem_trackInterior hnd hfrom.head?_eq
  have hc₂S : c₂ ∈ S := getLast_notMem_trackInterior hnd hfrom.getLast?_eq
  have hne12 : c₁ ≠ c₂ := ends_ne_of_isTrackFrom hnd hq2 hfrom
  have hfar : ∀ c : W, (c = c₁ ∨ c = c₂) → ∀ e ∈ incidentEdges H c \ trackEdges q,
      ∃ a, e = s(c, a) ∧ H.Adj c a ∧ a ∉ q := fun c hc e he =>
    far_end_off_branch hq hfrom hchord hc he.1.1 he.1.2 he.2
  have hlift : ∀ c : W, (c = c₁ ∨ c = c₂) → ∀ e ∈ incidentEdges H c \ trackEdges q,
      ∃ e' : Sym2 ↥S, Sym2.map Subtype.val e' = e := by
    intro c hc e he
    obtain ⟨a, rfl, _, haq⟩ := hfar c hc e he
    have hcS : c ∈ S := by rcases hc with rfl | rfl <;> assumption
    have haS : a ∈ S := fun hcon => haq (mem_track_of_mem_trackInterior hcon)
    exact ⟨s(⟨c, hcS⟩, ⟨a, haS⟩), by simp⟩
  have hnadj' : ¬ (deleteEdgesInduce H (trackEdges q) S).Adj ⟨c₁, hc₁S⟩ ⟨c₂, hc₂S⟩ := by
    intro hadj
    rw [deleteEdgesInduce_adj] at hadj
    exact hadj.2 (hchord _ hadj.1 (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _))
  have hconn' := connectedSet_compl_ends_deleteEdgesInduce hc3 hq hfrom hq2 hc₁S hc₂S
  have hpartS₁ : Sym2.map Subtype.val ⁻¹' A₁ ∪ Sym2.map Subtype.val ⁻¹' B₁
      = incidentEdges (deleteEdgesInduce H (trackEdges q) S) ⟨c₁, hc₁S⟩ := by
    rw [incidentEdges_deleteEdgesInduce hc₁S, ← hpart₁, Set.preimage_union]
  have hpartS₂ : Sym2.map Subtype.val ⁻¹' A₂ ∪ Sym2.map Subtype.val ⁻¹' B₂
      = incidentEdges (deleteEdgesInduce H (trackEdges q) S) ⟨c₂, hc₂S⟩ := by
    rw [incidentEdges_deleteEdgesInduce hc₂S, ← hpart₂, Set.preimage_union]
  have hdisjS₁ : Disjoint (Sym2.map Subtype.val ⁻¹' A₁ : Set (Sym2 ↥S))
      (Sym2.map Subtype.val ⁻¹' B₁) :=
    Set.disjoint_left.mpr fun _ he he' => Set.disjoint_left.mp hdisj₁ he he'
  have hdisjS₂ : Disjoint (Sym2.map Subtype.val ⁻¹' A₂ : Set (Sym2 ↥S))
      (Sym2.map Subtype.val ⁻¹' B₂) :=
    Set.disjoint_left.mpr fun _ he he' => Set.disjoint_left.mp hdisj₂ he he'
  have hne : ∀ (c : W) (C D : Set (Sym2 W)), (c = c₁ ∨ c = c₂) →
      C ∪ D = incidentEdges H c \ trackEdges q → C.Nonempty →
      (Sym2.map Subtype.val ⁻¹' C : Set (Sym2 ↥S)).Nonempty := by
    intro c C D hc hpart ⟨e, he⟩
    obtain ⟨e', he'⟩ := hlift c hc e (hpart ▸ Set.mem_union_left D he)
    exact ⟨e', by rw [Set.mem_preimage, he']; exact he⟩
  have hAS₁ := hne c₁ A₁ B₁ (Or.inl rfl) hpart₁ hA₁
  have hAS₂ := hne c₂ A₂ B₂ (Or.inr rfl) hpart₂ hA₂
  have hBS : (Sym2.map Subtype.val ⁻¹' B₁ : Set (Sym2 ↥S)).Nonempty ∨
      (Sym2.map Subtype.val ⁻¹' B₂ : Set (Sym2 ↥S)).Nonempty := by
    rcases hB with h | h
    · exact Or.inl (hne c₁ B₁ A₁ (Or.inl rfl) (by rw [Set.union_comm]; exact hpart₁) h)
    · exact Or.inr (hne c₂ B₂ A₂ (Or.inr rfl) (by rw [Set.union_comm]; exact hpart₂) h)
  have hAconnS : ∀ e ∈ (Sym2.map Subtype.val ⁻¹' A₁ ∪ Sym2.map Subtype.val ⁻¹' A₂ :
        Set (Sym2 ↥S)),
      ∀ u v : ↥S, e = s(u, v) →
        ConnectedSet (deleteEdgesInduce H (trackEdges q) S) (({u, v} : Set ↥S)ᶜ) := by
    rintro _ he u v rfl
    have hmapeq : Sym2.map Subtype.val s(u, v) = s((u : W), (v : W)) := by simp
    rcases he with he | he
    · rw [Set.mem_preimage, hmapeq] at he
      obtain ⟨a, hea, hadj, haq⟩ := hfar c₁ (Or.inl rfl) _ (hpart₁ ▸ Set.mem_union_left B₁ he)
      exact connectedSet_compl_edge_deleteEdgesInduce hc3 hq hfrom hne12 (Or.inl rfl) haq hadj
        (Sym2.eq_iff.mp hea)
    · rw [Set.mem_preimage, hmapeq] at he
      obtain ⟨a, hea, hadj, haq⟩ := hfar c₂ (Or.inr rfl) _ (hpart₂ ▸ Set.mem_union_left B₂ he)
      exact connectedSet_compl_edge_deleteEdgesInduce hc3 hq hfrom hne12 (Or.inr rfl) haq hadj
        (Sym2.eq_iff.mp hea)
  have hnocoverS := not_exists_cover_preimage hpart₁ hpart₂ hlift hnocover
  rcases exists_track_through_edge_parts (deleteEdgesInduce H (trackEdges q) S)
      ⟨c₁, hc₁S⟩ ⟨c₂, hc₂S⟩ hnadj' hconn' _ _ _ _ hpartS₁ hdisjS₁ hpartS₂ hdisjS₂
      hAS₁ hAS₂ hBS hAconnS hnocoverS with
    ⟨t, ht3, htrack, htA, htB, htlast, htA'⟩ | ⟨t, ht3, htrack, htA, htB, htlast, htA'⟩
  · exact Or.inl (map_val_partitioned_track ht3 htrack htA htB htlast htA')
  · exact Or.inr (map_val_partitioned_track ht3 htrack htA htB htlast htA')

/-! ## The two parts of the edges at a star vertex, off the branch -/

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} {n : ℕ} {H : SimpleGraph (Fin n)} {K : Set V}
  {φ : H.lineGraph ≃g G.induce K}

/-- The edges at `c` not in `E` whose image in the appearance is adjacent to `p`. -/
@[expose] def adjPartOff (G : SimpleGraph V) {H : SimpleGraph (Fin n)} {K : Set V}
    (φ : H.lineGraph ≃g G.induce K) (p : V) (c : Fin n) (E : Set (Sym2 (Fin n))) :
    Set (Sym2 (Fin n)) :=
  {e | ∃ he : e ∈ H.edgeSet, c ∈ e ∧ e ∉ E ∧ G.Adj p (φ ⟨e, he⟩ : V)}

/-- The edges at `c` not in `E` whose image in the appearance is not adjacent to `p`. -/
@[expose] def nonAdjPartOff (G : SimpleGraph V) {H : SimpleGraph (Fin n)} {K : Set V}
    (φ : H.lineGraph ≃g G.induce K) (p : V) (c : Fin n) (E : Set (Sym2 (Fin n))) :
    Set (Sym2 (Fin n)) :=
  {e | ∃ he : e ∈ H.edgeSet, c ∈ e ∧ e ∉ E ∧ ¬ G.Adj p (φ ⟨e, he⟩ : V)}

omit [Fintype V] [DecidableEq V] in
/-- The two parts together are the edges at `c` not in `E`. -/
theorem adjPartOff_union_nonAdjPartOff (p : V) (c : Fin n) (E : Set (Sym2 (Fin n))) :
    adjPartOff G φ p c E ∪ nonAdjPartOff G φ p c E = incidentEdges H c \ E := by
  classical
  ext e
  constructor
  · rintro (⟨he, hce, hE, -⟩ | ⟨he, hce, hE, -⟩) <;> exact ⟨⟨he, hce⟩, hE⟩
  · rintro ⟨⟨he, hce⟩, hE⟩
    by_cases hadj : G.Adj p (φ ⟨e, he⟩ : V)
    · exact Or.inl ⟨he, hce, hE, hadj⟩
    · exact Or.inr ⟨he, hce, hE, hadj⟩

omit [Fintype V] [DecidableEq V] in
/-- The two parts are disjoint. -/
theorem disjoint_adjPartOff_nonAdjPartOff (p : V) (c : Fin n) (E : Set (Sym2 (Fin n))) :
    Disjoint (adjPartOff G φ p c E) (nonAdjPartOff G φ p c E) := by
  rw [Set.disjoint_left]
  rintro e ⟨he, -, -, hadj⟩ ⟨he', -, -, hnadj⟩
  exact hnadj hadj

omit [Fintype V] [DecidableEq V] in
/-- An edge of `adjPartOff` meets `c`. -/
theorem mem_incident_of_adjPartOff {p : V} {c : Fin n} {E : Set (Sym2 (Fin n))}
    {e : Sym2 (Fin n)} (he : e ∈ adjPartOff G φ p c E) : c ∈ e := he.choose_spec.1

omit [Fintype V] [DecidableEq V] in
/-- An edge of `nonAdjPartOff` meets `c`. -/
theorem mem_incident_of_nonAdjPartOff {p : V} {c : Fin n} {E : Set (Sym2 (Fin n))}
    {e : Sym2 (Fin n)} (he : e ∈ nonAdjPartOff G φ p c E) : c ∈ e := he.choose_spec.1

omit [Fintype V] [DecidableEq V] in
/-- A vertex of the star of `c` off the rung, adjacent to `p`, comes from an edge of
`adjPartOff`. -/
theorem exists_adjPartOff_edge {N : Fin n → Set V} {q : List (Fin n)} {R : List V} {r : V}
    (hstar : ∀ d : Fin n, N d = edgeImage φ (incidentEdges H d))
    (hRset : {x : V | x ∈ R} = edgeImage φ (trackEdges q))
    {c : Fin n} (hi : N c ∩ {x : V | x ∈ R} = {r})
    {p x : V} (hx : x ∈ N c \ {r}) (hadj : G.Adj p x) :
    ∃ (e : Sym2 (Fin n)) (he : e ∈ H.edgeSet),
      e ∈ adjPartOff G φ p c (trackEdges q) ∧ x = (φ ⟨e, he⟩ : V) := by
  have hxN := hx.1
  rw [hstar c] at hxN
  obtain ⟨e, he, hce, rfl⟩ := hxN
  refine ⟨e, he, ⟨he, hce.2, ?_, hadj⟩, rfl⟩
  intro hEq
  have hmem : (φ ⟨e, he⟩ : V) ∈ N c ∩ {y : V | y ∈ R} := by
    refine ⟨hx.1, ?_⟩
    rw [hRset]
    exact ⟨e, he, hEq, rfl⟩
  rw [hi] at hmem
  exact hx.2 hmem

omit [Fintype V] [DecidableEq V] in
/-- A vertex of the star of `c` off the rung, not adjacent to `p`, comes from an edge of
`nonAdjPartOff`. -/
theorem exists_nonAdjPartOff_edge {N : Fin n → Set V} {q : List (Fin n)} {R : List V} {r : V}
    (hstar : ∀ d : Fin n, N d = edgeImage φ (incidentEdges H d))
    (hRset : {x : V | x ∈ R} = edgeImage φ (trackEdges q))
    {c : Fin n} (hi : N c ∩ {x : V | x ∈ R} = {r})
    {p x : V} (hx : x ∈ N c \ {r}) (hadj : ¬ G.Adj p x) :
    ∃ (e : Sym2 (Fin n)) (he : e ∈ H.edgeSet),
      e ∈ nonAdjPartOff G φ p c (trackEdges q) ∧ x = (φ ⟨e, he⟩ : V) := by
  have hxN := hx.1
  rw [hstar c] at hxN
  obtain ⟨e, he, hce, rfl⟩ := hxN
  refine ⟨e, he, ⟨he, hce.2, ?_, hadj⟩, rfl⟩
  intro hEq
  have hmem : (φ ⟨e, he⟩ : V) ∈ N c ∩ {y : V | y ∈ R} := by
    refine ⟨hx.1, ?_⟩
    rw [hRset]
    exact ⟨e, he, hEq, rfl⟩
  rw [hi] at hmem
  exact hx.2 hmem

omit [Fintype V] [DecidableEq V] in
private theorem edge_of_adjPartOff {p : V} {c : Fin n} {E : Set (Sym2 (Fin n))}
    {e : Sym2 (Fin n)} (he : e ∈ adjPartOff G φ p c E) : e ∈ H.edgeSet := he.choose

omit [Fintype V] [DecidableEq V] in
/-- An edge of `adjPartOff` is not in `E`. -/
theorem notMem_of_adjPartOff {p : V} {c : Fin n} {E : Set (Sym2 (Fin n))}
    {e : Sym2 (Fin n)} (he : e ∈ adjPartOff G φ p c E) : e ∉ E := he.choose_spec.2.1

omit [Fintype V] [DecidableEq V] in
private theorem notMem_of_nonAdjPartOff {p : V} {c : Fin n} {E : Set (Sym2 (Fin n))}
    {e : Sym2 (Fin n)} (he : e ∈ nonAdjPartOff G φ p c E) : e ∉ E := he.choose_spec.2.1

end PaperLib.PerfectGraph
