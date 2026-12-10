/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.SmallAttachment.VertexAttachmentTracks
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.Dictionary.Branches
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.TrackRung
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.BranchTracks
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.Counting
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.Datum.Compose
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.NoEvenTrack.SixOutcomes
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# The case of a single vertex

This file proves the small attachment theorem when `F` is a single vertex `y` that is not major. Its
attachments, read as edges of `H`, have no even track between them, so the theorem on edge sets with
no even track describes them. Each of its outcomes gives an alternative of `PathAttachmentOutcome`
for the one-vertex path.

## Main results

* `connectedSetAttachmentOutcome_of_singleton`: the theorem for a single vertex that is not major
* `two_edges_at_interior`: an internal vertex of a track lies on two of its edges

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

section Helpers

variable {W : Type*} {H : SimpleGraph W}

/-- The only edge of a track incident with its first vertex is its first edge. -/
private theorem head_edge_unique' {q : List W} (hq : IsTrackList H q) (h2 : 2 ≤ q.length)
    {e : Sym2 W} (he : e ∈ trackEdges q) (hmem : q[0]'(by omega) ∈ e) :
    e = s(q[0]'(by omega), q[0 + 1]'(by omega)) := by
  obtain ⟨i, hi, rfl⟩ := he
  have hnd := hq.nodup
  rcases Sym2.mem_iff.mp hmem with h | h
  · have h' : (0 : ℕ) = i := hnd.getElem_inj_iff.mp h
    subst h'
    rfl
  · have h' : (0 : ℕ) = i + 1 := hnd.getElem_inj_iff.mp h
    omega

/-- The only edge of a track incident with its last vertex is its last edge. -/
private theorem last_edge_unique' {q : List W} (hq : IsTrackList H q) (h2 : 2 ≤ q.length)
    {e : Sym2 W} (he : e ∈ trackEdges q) (hmem : q[q.length - 1]'(by omega) ∈ e) :
    e = s(q[q.length - 2]'(by omega), q[q.length - 2 + 1]'(by omega)) := by
  obtain ⟨i, hi, rfl⟩ := he
  have hnd := hq.nodup
  rcases Sym2.mem_iff.mp hmem with h | h
  · have h' : q.length - 1 = i := hnd.getElem_inj_iff.mp h
    omega
  · have h' : q.length - 1 = i + 1 := hnd.getElem_inj_iff.mp h
    have hi0 : i = q.length - 2 := by omega
    subst hi0
    rfl

/-- An internal vertex of a track lies on two distinct edges of it. -/
theorem two_edges_at_interior {q : List W} (hq : IsTrackList H q) {w : W}
    (hw : w ∈ trackInterior q) :
    ∃ e f : Sym2 W, e ∈ trackEdges q ∧ f ∈ trackEdges q ∧ e ≠ f ∧ w ∈ e ∧ w ∈ f := by
  obtain ⟨j, hj, rfl⟩ := (mem_trackInterior_iff q w).mp hw
  refine ⟨s(q[j]'(by omega), q[j + 1]'(by omega)),
    s(q[j + 1]'(by omega), q[j + 1 + 1]'(by omega)),
    ⟨j, by omega, rfl⟩, ⟨j + 1, by omega, rfl⟩, ?_, ?_, ?_⟩
  · intro hc
    rcases Sym2.eq_iff.mp hc with ⟨h1, -⟩ | ⟨h1, -⟩
    · have := hq.nodup.getElem_inj_iff.mp h1; omega
    · have := hq.nodup.getElem_inj_iff.mp h1; omega
  · exact Sym2.mem_mk_right _ _
  · exact Sym2.mem_mk_left _ _

end Helpers

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The two ends of a branch of `H` are branch-vertices. -/
private theorem ends_mem_branchVertices {m : ℕ} {J : SimpleGraph (Fin m)} {n : ℕ}
    {H : SimpleGraph (Fin n)} {ι : Fin m → Fin n} {T : Fin m → Fin m → List (Fin n)}
    (hι : Function.Injective ι)
    (htrack : ∀ (u v : Fin m), J.Adj u v → IsTrackFrom H (T u v) (ι u) (ι v))
    (hlenT : ∀ (u v : Fin m), J.Adj u v → 1 ≤ trackLength (T u v))
    (hrev : ∀ (u v : Fin m), J.Adj u v → T v u = (T u v).reverse)
    (hdisjint : ∀ (u v u' v' : Fin m), J.Adj u v → J.Adj u' v' → s(u, v) ≠ s(u', v') →
      ∀ w ∈ trackInterior (T u v), w ∉ T u' v')
    (hnew : ∀ (u v : Fin m), J.Adj u v → ∀ w ∈ trackInterior (T u v), w ∉ Set.range ι)
    (hcover : ∀ (w : Fin n), (∃ (u : Fin m), w = ι u) ∨ ∃ (u : Fin m) (v : Fin m), J.Adj u v ∧
      w ∈ trackInterior (T u v))
    (hedges : H.edgeSet = ⋃ (u : Fin m), ⋃ (v : Fin m), ⋃ (_ : J.Adj u v), trackEdges (T u v))
    (hdeg : ∀ (u : Fin m), 3 ≤ (J.neighborSet u).ncard) (hbv₁ : Set.range ι ⊆ branchVertices H)
    (h2le : ∀ (q : List (Fin n)), IsBranch H q → 2 ≤ q.length) :
    ∀ (q : List (Fin n)) (c₁ c₂ : Fin n), IsBranch H q → IsTrackFrom H q c₁ c₂ →
      c₁ ∈ branchVertices H ∧ c₂ ∈ branchVertices H := by
  intro q c₁ c₂ hbranch hfrom
  have hq2 := h2le q hbranch
  have hqt : IsTrackList H q := hbranch.1
  obtain ⟨u, v, huv, heq⟩ := exists_trackEdges_eq_of_isBranch
    hι htrack hlenT hrev hdisjint hnew hcover hedges hdeg hbranch hq2
  have hc₁ : q[0]'(by omega) = c₁ := track_head hfrom (by omega)
  have hc₂ : q[q.length - 1]'(by omega) = c₂ := by
    have h' := hfrom.2.2
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at h'
    exact Option.some_injective _ h'
  have hfirst : s(q[0]'(by omega), q[0 + 1]'(by omega)) ∈ trackEdges q := ⟨0, by omega, rfl⟩
  have hlast : s(q[q.length - 2]'(by omega), q[q.length - 2 + 1]'(by omega)) ∈ trackEdges q :=
    ⟨q.length - 2, by omega, rfl⟩
  have key : ∀ (w : Fin n), (∃ e ∈ trackEdges q, w ∈ e) →
      (∀ e f : Sym2 (Fin n), e ∈ trackEdges q → f ∈ trackEdges q → w ∈ e → w ∈ f → e = f) →
      w ∈ branchVertices H := by
    intro w ⟨e0, he0, hwe0⟩ huniq
    have hmemT : w ∈ T u v := by
      obtain ⟨d, rfl⟩ := Sym2.mem_iff_exists.mp hwe0
      exact (mem_of_mem_trackEdges (heq ▸ he0)).1
    have hnotint : w ∉ trackInterior (T u v) := by
      intro hc
      obtain ⟨e, f, he, hf, hef, hme, hmf⟩ := two_edges_at_interior (htrack u v huv).1 hc
      rw [← heq] at he hf
      exact hef (huniq e f he hf hme hmf)
    rcases mem_ends_of_mem (htrack u v huv).2.1 (htrack u v huv).2.2
      hmemT hnotint with h | h
    · exact hbv₁ ⟨u, h.symm⟩
    · exact hbv₁ ⟨v, h.symm⟩
  constructor
  · rw [← hc₁]
    refine key _ ⟨_, hfirst, Sym2.mem_mk_left _ _⟩ ?_
    intro e f he hf hme hmf
    exact (head_edge_unique' hqt hq2 he hme).trans (head_edge_unique' hqt hq2 hf hmf).symm
  · rw [← hc₂]
    refine key _ ⟨_, hlast, ?_⟩ ?_
    · have hidx : q[q.length - 2 + 1]'(by omega) = q[q.length - 1]'(by omega) :=
        getElem_eq_of_index_eq q (by omega) _ _
      rw [← hidx]
      exact Sym2.mem_mk_right _ _
    · intro e f he hf hme hmf
      exact (last_edge_unique' hqt hq2 he hme).trans (last_edge_unique' hqt hq2 hf hmf).symm

/-- A vertex lies on the rung of `q` exactly when it is the image under `φ` of an edge of `q`. -/
private theorem mem_trackRung_iff_mem_image {V : Type*} {G : SimpleGraph V} {n : ℕ}
    {H : SimpleGraph (Fin n)} {K : Set V} {φ : H.lineGraph ≃g SimpleGraph.induce K G}
    {q : List (Fin n)} (hq2 : 2 ≤ q.length) {hqt : IsTrackList H q} :
    ∀ (x : V), x ∈ trackRung φ q hqt ↔ ∃ (e : Sym2 (Fin n)) (he : e ∈ H.edgeSet),
      e ∈ trackEdges q ∧ x = ↑(φ ⟨e, he⟩) := by
  intro x
  constructor
  · intro hx
    obtain ⟨k, hklen, hke⟩ := List.mem_iff_getElem.mp hx
    have hk : k < trackLength q := by
      rwa [trackRung_length] at hklen
    have hk1 : k + 1 < q.length := by simp only [trackLength] at hk; omega
    have hE : s(q[k]'(by omega), q[k + 1]'hk1) ∈ H.edgeSet :=
      trackEdge_mem_edgeSet hqt k hk1
    refine ⟨_, hE, ⟨k, hk1, rfl⟩, ?_⟩
    rw [← hke, trackRung_getElem φ q hqt k hklen hk1 hE]
  · rintro ⟨e, he, ⟨k, hk1, hke⟩, rfl⟩
    have hklen : k < (trackRung φ q hqt).length := by
      rw [trackRung_length]; simp only [trackLength]; omega
    have hE : s(q[k]'(by omega), q[k + 1]'hk1) ∈ H.edgeSet :=
      trackEdge_mem_edgeSet hqt k hk1
    have hval : (trackRung φ q hqt)[k]'hklen = (↑(φ ⟨e, he⟩) : V) := by
      rw [trackRung_getElem φ q hqt k hklen hk1 hE]
      exact congrArg (fun t : ↥H.edgeSet => (↑(φ t) : V)) (Subtype.ext hke.symm)
    rw [← hval]
    exact List.getElem_mem hklen

/-- Let `q` be a branch from `b₁`. The end set `N b₁` meets the rung of `q` only in the image of
the first edge of `q`. -/
private theorem first_end_inter_trackRung {V : Type*} {G : SimpleGraph V} {n : ℕ}
    {H : SimpleGraph (Fin n)} {K : Set V} {φ : H.lineGraph ≃g G.induce K} {N : Fin n → Set V}
    (hN : ∀ c : Fin n, N c = {x : V | ∃ (e : Sym2 (Fin n)) (he : e ∈ H.edgeSet),
      e ∈ incidentEdges H c ∧ x = (↑(φ ⟨e, he⟩) : V)})
    {q : List (Fin n)} {b₁ b₂ : Fin n} (hqt : IsTrackList H q) (hq2 : 2 ≤ q.length)
    (hfrom : IsTrackFrom H q b₁ b₂)
    (hE0 : s(q[0]'(by omega), q[0 + 1]'(by omega)) ∈ H.edgeSet) :
    N b₁ ∩ {x : V | x ∈ trackRung φ q hqt} =
      {(↑(φ ⟨s(q[0]'(by omega), q[0 + 1]'(by omega)), hE0⟩) : V)} := by
  have hb₁q : q[0]'(by omega) = b₁ := track_head hfrom (by omega)
  ext x
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hx1, hx2⟩
    rw [hN b₁] at hx1
    obtain ⟨e, he, hein, rfl⟩ := hx1
    obtain ⟨e', he', hetr, hxe⟩ := (mem_trackRung_iff_mem_image hq2 _).mp hx2
    have hee : e = e' := congrArg Subtype.val (φ.injective (Subtype.ext hxe))
    have hetr' : e ∈ trackEdges q := by rw [hee]; exact hetr
    have hq0 : q[0]'(by omega) ∈ e := by rw [hb₁q]; exact hein.2
    exact congrArg (fun t : ↥H.edgeSet => (↑(φ t) : V))
      (Subtype.ext (head_edge_unique' hqt hq2 hetr' hq0))
  · rintro rfl
    refine ⟨?_, (mem_trackRung_iff_mem_image hq2 _).mpr ⟨_, hE0, ⟨0, by omega, rfl⟩, rfl⟩⟩
    rw [hN b₁]
    exact ⟨_, hE0, ⟨hE0, by rw [← hb₁q]; exact Sym2.mem_mk_left _ _⟩, rfl⟩

/-- Let `q` be a branch to `b₂`. The end set `N b₂` meets the rung of `q` only in the image of
the last edge of `q`. -/
private theorem last_end_inter_trackRung {V : Type*} {G : SimpleGraph V} {n : ℕ}
    {H : SimpleGraph (Fin n)} {K : Set V} {φ : H.lineGraph ≃g G.induce K} {N : Fin n → Set V}
    (hN : ∀ c : Fin n, N c = {x : V | ∃ (e : Sym2 (Fin n)) (he : e ∈ H.edgeSet),
      e ∈ incidentEdges H c ∧ x = (↑(φ ⟨e, he⟩) : V)})
    {q : List (Fin n)} {b₁ b₂ : Fin n} (hqt : IsTrackList H q) (hq2 : 2 ≤ q.length)
    (hfrom : IsTrackFrom H q b₁ b₂)
    (hEl : s(q[q.length - 2]'(by omega), q[q.length - 2 + 1]'(by omega)) ∈ H.edgeSet) :
    N b₂ ∩ {x : V | x ∈ trackRung φ q hqt} =
      {(↑(φ ⟨s(q[q.length - 2]'(by omega), q[q.length - 2 + 1]'(by omega)), hEl⟩) : V)} := by
  have hb₂q : q[q.length - 1]'(by omega) = b₂ := by
    have h' := hfrom.getLast?_eq
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at h'
    exact Option.some_injective _ h'
  have hidx : q[q.length - 2 + 1]'(by omega) = q[q.length - 1]'(by omega) :=
    getElem_eq_of_index_eq q (by omega) _ _
  ext x
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hx1, hx2⟩
    rw [hN b₂] at hx1
    obtain ⟨e, he, hein, rfl⟩ := hx1
    obtain ⟨e', he', hetr, hxe⟩ := (mem_trackRung_iff_mem_image hq2 _).mp hx2
    have hee : e = e' := congrArg Subtype.val (φ.injective (Subtype.ext hxe))
    have hetr' : e ∈ trackEdges q := by rw [hee]; exact hetr
    have hqL : q[q.length - 1]'(by omega) ∈ e := by rw [hb₂q]; exact hein.2
    exact congrArg (fun t : ↥H.edgeSet => (↑(φ t) : V))
      (Subtype.ext (last_edge_unique' hqt hq2 hetr' hqL))
  · rintro rfl
    refine ⟨?_, (mem_trackRung_iff_mem_image hq2 _).mpr
      ⟨_, hEl, ⟨q.length - 2, by omega, rfl⟩, rfl⟩⟩
    rw [hN b₂]
    refine ⟨_, hEl, ⟨hEl, ?_⟩, rfl⟩
    rw [← hb₂q, ← hidx]
    exact Sym2.mem_mk_right _ _

/-- If the attachments of `y` outside the branch `q` are the edges at `b₁` and `b₂`, then `y` is
adjacent to every vertex of `N b₁ ∪ N b₂` other than the images of the first and last edges of `q`.
-/
private theorem adj_of_mem_ends_diff {V : Type*} [Finite V] {G : SimpleGraph V} {n : ℕ}
    {H : SimpleGraph (Fin n)} {K : Set V} {φ : H.lineGraph ≃g SimpleGraph.induce K G}
    {N : Fin n → Set V}
    (hN : ∀ (c : Fin n), N c = {x : V | ∃ (e : Sym2 (Fin n)) (he : e ∈ H.edgeSet),
      e ∈ incidentEdges H c ∧ x = ↑(φ ⟨e, he⟩)}) {y : V} {X : Set (Sym2 (Fin n))}
    (hXdef : X = {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet, (↑(φ ⟨e, he⟩) :
      V) ∈ attachments G {y} K}) (hnotlocal : ¬LocalForLineGraph H X)
    (hattach : ∀ (e : Sym2 (Fin n)) (he : e ∈ H.edgeSet), ↑(φ ⟨e, he⟩) ∈ attachments G {y} K ↔
      G.Adj y ↑(φ ⟨e, he⟩)) (hXE : X ⊆ H.edgeSet) {q : List (Fin n)} {b₁ b₂ : Fin n}
    (hXdiff : X \ trackEdges q = (incidentEdges H b₁ ∪ incidentEdges H b₂) \ trackEdges q)
    (hq2 : 2 ≤ q.length) (hqt : IsTrackList H q) (hb₁q : q[0] = b₁) (hb₂q : q[q.length - 1] = b₂)
    {hE0 : s(q[0], q[0 + 1]) ∈ H.edgeSet}
    {hEl : s(q[q.length - 2], q[q.length - 2 + 1]) ∈ H.edgeSet} :
    ∀ x ∈ (N b₁ ∪ N b₂) \ {↑(φ ⟨s(q[0], q[0 + 1]), hE0⟩), ↑(φ ⟨s(q[q.length - 2],
      q[q.length - 2 + 1]), hEl⟩)}, G.Adj y x := by
  have := Fintype.ofFinite V
  subst hXdef
  set X : Set (Sym2 (Fin n)) :=
    {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet, (↑(φ ⟨e, he⟩) : V) ∈ attachments G {y} K} with hXdef
  -- `y` is complete to `(N b₁ ∪ N b₂) \ {r₁, r₂}`
  rintro x ⟨hx1, hx2⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx2
  have heX : ∃ (e : Sym2 (Fin n)) (he : e ∈ H.edgeSet),
      e ∈ X ∧ x = (↑(φ ⟨e, he⟩) : V) := by
    rcases hx1 with h | h
    · rw [hN b₁] at h
      obtain ⟨e, he, hein, rfl⟩ := h
      refine ⟨e, he, ?_, rfl⟩
      by_cases hetr : e ∈ trackEdges q
      · exfalso
        apply hx2.1
        have hq0 : q[0]'(by omega) ∈ e := by rw [hb₁q]; exact hein.2
        exact congrArg (fun t : ↥H.edgeSet => (↑(φ t) : V))
          (Subtype.ext (head_edge_unique' hqt hq2 hetr hq0))
      · have : e ∈ X \ trackEdges q := by
          rw [hXdiff]; exact ⟨Or.inl hein, hetr⟩
        exact this.1
    · rw [hN b₂] at h
      obtain ⟨e, he, hein, rfl⟩ := h
      refine ⟨e, he, ?_, rfl⟩
      by_cases hetr : e ∈ trackEdges q
      · exfalso
        apply hx2.2
        have hqL : q[q.length - 1]'(by omega) ∈ e := by rw [hb₂q]; exact hein.2
        exact congrArg (fun t : ↥H.edgeSet => (↑(φ t) : V))
          (Subtype.ext (last_edge_unique' hqt hq2 hetr hqL))
      · have : e ∈ X \ trackEdges q := by
          rw [hXdiff]; exact ⟨Or.inr hein, hetr⟩
        exact this.1
  obtain ⟨e, he, hmem, rfl⟩ := heX
  rw [hXdef] at hmem
  obtain ⟨he', hm⟩ := hmem
  exact (hattach e he').mp hm

omit [DecidableEq V] [Fintype V] in
/-- Handles the branch-plus-one-end attachment case for a singleton `{y}`. -/
private theorem singleton_outcome_branch_one_end {G : SimpleGraph V} {n : ℕ}
    {H : SimpleGraph (Fin n)} {K : Set V} {φ : H.lineGraph ≃g G.induce K} {N : Fin n → Set V}
    (hN : ∀ c : Fin n, N c =
      {x : V | ∃ (e : Sym2 (Fin n)) (he : e ∈ H.edgeSet),
        e ∈ incidentEdges H c ∧ x = (↑(φ ⟨e, he⟩) : V)})
    {y : V} {X : Set (Sym2 (Fin n))}
    (hXdef : X = {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet,
      (↑(φ ⟨e, he⟩) : V) ∈ attachments G {y} K})
    (hnotlocal : ¬ LocalForLineGraph H X)
    (hattach : ∀ (e : Sym2 (Fin n)) (he : e ∈ H.edgeSet),
      (↑(φ ⟨e, he⟩) : V) ∈ attachments G {y} K ↔ G.Adj y (↑(φ ⟨e, he⟩) : V))
    (hXE : X ⊆ H.edgeSet)
    {q : List (Fin n)} {b₁ b₂ : Fin n} (hb₁bv : b₁ ∈ branchVertices H)
    (hb₂bv : b₂ ∈ branchVertices H)
    (hbranch : IsBranch H q) (hfrom : IsTrackFrom H q b₁ b₂) (hq2 : 2 ≤ q.length)
    (hXdiff : X \ trackEdges q = incidentEdges H b₁ \ trackEdges q) :
    ∃ (b₁' b₂' : Fin n) (q' : List (Fin n)) (R : List V) (r₁ r₂ : V),
      b₁' ∈ branchVertices H ∧ b₂' ∈ branchVertices H ∧
      IsBranch H q' ∧ IsTrackFrom H q' b₁' b₂' ∧
      IsPathList G R ∧
      {x : V | x ∈ R} =
        {x : V | ∃ (e : Sym2 (Fin n)) (he : e ∈ H.edgeSet),
          e ∈ trackEdges q' ∧ x = (↑(φ ⟨e, he⟩) : V)} ∧
      N b₁' ∩ {x : V | x ∈ R} = {r₁} ∧ N b₂' ∩ {x : V | x ∈ R} = {r₂} ∧
      ((∀ x ∈ N b₁' \ {r₁}, G.Adj y x) ∧
        (∃ x ∈ {z : V | z ∈ R} \ {r₁}, G.Adj y x) ∧
        (∀ x ∈ ([y] : List V), ∀ z ∈ K, z ≠ r₁ → G.Adj x z →
          (x = y ∧ z ∈ N b₁' \ {r₁}) ∨ (x = y ∧ z ∈ {w : V | w ∈ R} \ {r₁}))) := by
  classical
  have hqt : IsTrackList H q := hbranch.1
  have hb₁q : q[0]'(by omega) = b₁ := track_head hfrom (by omega)
  have hE0 : s(q[0]'(by omega), q[0 + 1]'(by omega)) ∈ H.edgeSet :=
    trackEdge_mem_edgeSet hqt 0 (by omega)
  have hEl : s(q[q.length - 2]'(by omega), q[q.length - 2 + 1]'(by omega)) ∈ H.edgeSet :=
    trackEdge_mem_edgeSet hqt (q.length - 2) (by omega)
  have hRpath : IsPathList G (trackRung φ q hqt) :=
    trackRung_isPathList φ q hqt (by simp only [trackLength]; omega)
  have hRset : ∀ x : V, x ∈ trackRung φ q hqt ↔
      ∃ (e : Sym2 (Fin n)) (he : e ∈ H.edgeSet), e ∈ trackEdges q ∧ x = (↑(φ ⟨e, he⟩) : V) :=
    mem_trackRung_iff_mem_image hq2
  have hNb₁ : N b₁ ∩ {x : V | x ∈ trackRung φ q hqt} =
      {(↑(φ ⟨s(q[0]'(by omega), q[0 + 1]'(by omega)), hE0⟩) : V)} :=
    first_end_inter_trackRung hN hqt hq2 hfrom hE0
  have hNb₂ : N b₂ ∩ {x : V | x ∈ trackRung φ q hqt} =
      {(↑(φ ⟨s(q[q.length - 2]'(by omega), q[q.length - 2 + 1]'(by omega)), hEl⟩) : V)} :=
    last_end_inter_trackRung hN hqt hq2 hfrom hEl
  refine ⟨b₁, b₂, q, trackRung φ q hqt, _, _, hb₁bv, hb₂bv, hbranch, hfrom, hRpath,
    Set.ext hRset, hNb₁, hNb₂, ?_, ?_, ?_⟩
  · rintro x ⟨hx1, hx2⟩
    rw [hN b₁] at hx1
    obtain ⟨e, he, hein, rfl⟩ := hx1
    have heX : e ∈ X := by
      by_cases hetr : e ∈ trackEdges q
      · exfalso
        apply hx2
        have hq0 : q[0]'(by omega) ∈ e := by rw [hb₁q]; exact hein.2
        exact congrArg (fun t : ↥H.edgeSet => (↑(φ t) : V))
          (Subtype.ext (head_edge_unique' hqt hq2 hetr hq0))
      · have : e ∈ X \ trackEdges q := by rw [hXdiff]; exact ⟨hein, hetr⟩
        exact this.1
    rw [hXdef] at heX
    obtain ⟨he', hm⟩ := heX
    exact (hattach e he').mp hm
  · by_contra hcon
    apply hnotlocal
    refine Or.inl ⟨b₁, hb₁bv, ?_⟩
    intro e heX
    by_cases hetr : e ∈ trackEdges q
    · have he : e ∈ H.edgeSet := hXE heX
      have hadj : G.Adj y (↑(φ ⟨e, he⟩) : V) := by
        rw [hXdef] at heX; obtain ⟨he'', hm⟩ := heX; exact (hattach e he'').mp hm
      have hmemR : (↑(φ ⟨e, he⟩) : V) ∈ trackRung φ q hqt := (hRset _).mpr ⟨e, he, hetr, rfl⟩
      have hEq : (↑(φ ⟨e, he⟩) : V) =
          (↑(φ ⟨s(q[0]'(by omega), q[0 + 1]'(by omega)), hE0⟩) : V) := by
        by_contra hne
        exact hcon ⟨_, ⟨hmemR, hne⟩, hadj⟩
      have hee : e = s(q[0]'(by omega), q[0 + 1]'(by omega)) :=
        congrArg Subtype.val (φ.injective (Subtype.ext hEq))
      exact ⟨he, by rw [hee, ← hb₁q]; exact Sym2.mem_mk_left _ _⟩
    · have : e ∈ X \ trackEdges q := ⟨heX, hetr⟩
      rw [hXdiff] at this
      exact this.1
  · intro x hx z hz hzr hadj
    have hxy : x = y := by simpa using hx
    rw [hxy] at hadj
    obtain ⟨e, he, rfl⟩ : ∃ (e : Sym2 (Fin n)) (he : e ∈ H.edgeSet), z = (↑(φ ⟨e, he⟩) : V) :=
      ⟨(φ.symm ⟨z, hz⟩).1, (φ.symm ⟨z, hz⟩).2, by
        have h1 : (⟨(φ.symm ⟨z, hz⟩).1, (φ.symm ⟨z, hz⟩).2⟩ : ↥H.edgeSet) = φ.symm ⟨z, hz⟩ := rfl
        rw [h1, φ.apply_symm_apply]⟩
    have heX : e ∈ X := by rw [hXdef]; exact ⟨he, (hattach e he).mpr hadj⟩
    by_cases hetr : e ∈ trackEdges q
    · exact Or.inr ⟨hxy, ⟨(hRset _).mpr ⟨e, he, hetr, rfl⟩, hzr⟩⟩
    · have hin : e ∈ incidentEdges H b₁ := by
        have : e ∈ X \ trackEdges q := ⟨heX, hetr⟩; rw [hXdiff] at this; exact this.1
      exact Or.inl ⟨hxy, ⟨by rw [hN b₁]; exact ⟨e, he, hin, rfl⟩, hzr⟩⟩

omit [DecidableEq V] [Fintype V] in
/-- Handles the odd-branch-plus-both-ends attachment case for a singleton `{y}`. -/
private theorem singleton_outcome_branch_both_ends [Finite V] {G : SimpleGraph V} {n : ℕ}
    {H : SimpleGraph (Fin n)} {K : Set V} {φ : H.lineGraph ≃g G.induce K} {N : Fin n → Set V}
    (hN : ∀ c : Fin n, N c =
      {x : V | ∃ (e : Sym2 (Fin n)) (he : e ∈ H.edgeSet),
        e ∈ incidentEdges H c ∧ x = (↑(φ ⟨e, he⟩) : V)})
    {y : V} {X : Set (Sym2 (Fin n))}
    (hXdef : X = {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet,
      (↑(φ ⟨e, he⟩) : V) ∈ attachments G {y} K})
    (hnotlocal : ¬ LocalForLineGraph H X)
    (hattach : ∀ (e : Sym2 (Fin n)) (he : e ∈ H.edgeSet),
      (↑(φ ⟨e, he⟩) : V) ∈ attachments G {y} K ↔ G.Adj y (↑(φ ⟨e, he⟩) : V))
    (hXE : X ⊆ H.edgeSet)
    {q : List (Fin n)} {b₁ b₂ : Fin n} (hb₁bv : b₁ ∈ branchVertices H)
    (hb₂bv : b₂ ∈ branchVertices H)
    (hbranch : IsBranch H q) (hfrom : IsTrackFrom H q b₁ b₂) (hq2 : 2 ≤ q.length)
    (hodd : Odd (trackLength q))
    (hXdiff : X \ trackEdges q = (incidentEdges H b₁ ∪ incidentEdges H b₂) \ trackEdges q) :
    ∃ (b₁' b₂' : Fin n) (q' : List (Fin n)) (R : List V) (r₁ r₂ : V),
      b₁' ∈ branchVertices H ∧ b₂' ∈ branchVertices H ∧
      IsBranch H q' ∧ IsTrackFrom H q' b₁' b₂' ∧
      IsPathList G R ∧
      {x : V | x ∈ R} =
        {x : V | ∃ (e : Sym2 (Fin n)) (he : e ∈ H.edgeSet),
          e ∈ trackEdges q' ∧ x = (↑(φ ⟨e, he⟩) : V)} ∧
      N b₁' ∩ {x : V | x ∈ R} = {r₁} ∧ N b₂' ∩ {x : V | x ∈ R} = {r₂} ∧
      ((∀ x ∈ (N b₁' ∪ N b₂') \ {r₁, r₂}, G.Adj y x) ∧
        (∀ z ∈ K, G.Adj y z → z ∈ N b₁' ∪ N b₂' ∪ {w : V | w ∈ R}) ∧
        Even (pathLength R)) := by
  classical
  have hqt : IsTrackList H q := hbranch.1
  have hb₁q : q[0]'(by omega) = b₁ := track_head hfrom (by omega)
  have hb₂q : q[q.length - 1]'(by omega) = b₂ := by
    have h' := hfrom.getLast?_eq
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at h'
    exact Option.some_injective _ h'
  have hE0 : s(q[0]'(by omega), q[0 + 1]'(by omega)) ∈ H.edgeSet :=
    trackEdge_mem_edgeSet hqt 0 (by omega)
  have hEl : s(q[q.length - 2]'(by omega), q[q.length - 2 + 1]'(by omega)) ∈ H.edgeSet :=
    trackEdge_mem_edgeSet hqt (q.length - 2) (by omega)
  have hRpath : IsPathList G (trackRung φ q hqt) :=
    trackRung_isPathList φ q hqt (by simp only [trackLength]; omega)
  have hRset : ∀ x : V, x ∈ trackRung φ q hqt ↔
      ∃ (e : Sym2 (Fin n)) (he : e ∈ H.edgeSet), e ∈ trackEdges q ∧ x = (↑(φ ⟨e, he⟩) : V) :=
    mem_trackRung_iff_mem_image hq2
  have hNb₁ : N b₁ ∩ {x : V | x ∈ trackRung φ q hqt} =
      {(↑(φ ⟨s(q[0]'(by omega), q[0 + 1]'(by omega)), hE0⟩) : V)} :=
    first_end_inter_trackRung hN hqt hq2 hfrom hE0
  have hNb₂ : N b₂ ∩ {x : V | x ∈ trackRung φ q hqt} =
      {(↑(φ ⟨s(q[q.length - 2]'(by omega), q[q.length - 2 + 1]'(by omega)), hEl⟩) : V)} :=
    last_end_inter_trackRung hN hqt hq2 hfrom hEl
  refine ⟨b₁, b₂, q, trackRung φ q hqt, _, _, hb₁bv, hb₂bv, hbranch, hfrom, hRpath,
    Set.ext hRset, hNb₁, hNb₂, ?_, ?_, ?_⟩
  · exact adj_of_mem_ends_diff hN hXdef hnotlocal hattach hXE hXdiff hq2 hqt hb₁q hb₂q
  · intro z hz hadj
    obtain ⟨e, he, rfl⟩ : ∃ (e : Sym2 (Fin n)) (he : e ∈ H.edgeSet), z = (↑(φ ⟨e, he⟩) : V) :=
      ⟨(φ.symm ⟨z, hz⟩).1, (φ.symm ⟨z, hz⟩).2, by
        have h1 : (⟨(φ.symm ⟨z, hz⟩).1, (φ.symm ⟨z, hz⟩).2⟩ : ↥H.edgeSet) = φ.symm ⟨z, hz⟩ := rfl
        rw [h1, φ.apply_symm_apply]⟩
    have heX : e ∈ X := by rw [hXdef]; exact ⟨he, (hattach e he).mpr hadj⟩
    by_cases hetr : e ∈ trackEdges q
    · exact Or.inr ((hRset _).mpr ⟨e, he, hetr, rfl⟩)
    · have hin : e ∈ incidentEdges H b₁ ∪ incidentEdges H b₂ := by
        have : e ∈ X \ trackEdges q := ⟨heX, hetr⟩; rw [hXdiff] at this; exact this.1
      rcases hin with h | h
      · exact Or.inl (Or.inl (by rw [hN b₁]; exact ⟨e, he, h, rfl⟩))
      · exact Or.inl (Or.inr (by rw [hN b₂]; exact ⟨e, he, h, rfl⟩))
  · rw [trackRung_pathLength]; obtain ⟨k, hk⟩ := hodd; rw [hk]; exact ⟨k, by omega⟩

omit [DecidableEq V] [Fintype V] in
/-- Handles the two-nonadjacent-stars attachment case for a singleton `{y}`. -/
private theorem singleton_outcome_two_stars {G : SimpleGraph V} {n : ℕ}
    {H : SimpleGraph (Fin n)} {K : Set V} {φ : H.lineGraph ≃g G.induce K} {N : Fin n → Set V}
    (hN : ∀ c : Fin n, N c =
      {x : V | ∃ (e : Sym2 (Fin n)) (he : e ∈ H.edgeSet),
        e ∈ incidentEdges H c ∧ x = (↑(φ ⟨e, he⟩) : V)})
    {y : V} {X : Set (Sym2 (Fin n))}
    (hXdef : X = {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet,
      (↑(φ ⟨e, he⟩) : V) ∈ attachments G {y} K})
    (hattach : ∀ (e : Sym2 (Fin n)) (he : e ∈ H.edgeSet),
      (↑(φ ⟨e, he⟩) : V) ∈ attachments G {y} K ↔ G.Adj y (↑(φ ⟨e, he⟩) : V))
    {c₁ c₂ : Fin n} (hnb : ¬ ∃ q : List (Fin n), IsBranch H q ∧ c₁ ∈ q ∧ c₂ ∈ q)
    (hXeq : X = incidentEdges H c₁ ∪ incidentEdges H c₂) :
    ∃ c₁' c₂' : Fin n,
      (¬ ∃ q : List (Fin n), IsBranch H q ∧ c₁' ∈ q ∧ c₂' ∈ q) ∧
      (∀ x ∈ N c₁', G.Adj y x) ∧ (∀ x ∈ N c₂', G.Adj y x) ∧
      (∀ x ∈ ([y] : List V), ∀ z ∈ K, G.Adj x z → (x = y ∧ z ∈ N c₁') ∨ (x = y ∧ z ∈ N c₂')) := by
  refine ⟨c₁, c₂, hnb, ?_, ?_, ?_⟩
  · intro x hx
    rw [hN c₁] at hx
    obtain ⟨e, -, hein, rfl⟩ := hx
    have heX : e ∈ X := by rw [hXeq]; exact Or.inl hein
    rw [hXdef] at heX
    obtain ⟨he', hm⟩ := heX
    exact (hattach e he').mp hm
  · intro x hx
    rw [hN c₂] at hx
    obtain ⟨e, -, hein, rfl⟩ := hx
    have heX : e ∈ X := by rw [hXeq]; exact Or.inr hein
    rw [hXdef] at heX
    obtain ⟨he', hm⟩ := heX
    exact (hattach e he').mp hm
  · intro x hx z hz hadj
    have hxy : x = y := by simpa using hx
    rw [hxy] at hadj
    obtain ⟨e, he, rfl⟩ : ∃ (e : Sym2 (Fin n)) (he : e ∈ H.edgeSet), z = (↑(φ ⟨e, he⟩) : V) :=
      ⟨(φ.symm ⟨z, hz⟩).1, (φ.symm ⟨z, hz⟩).2, by
        have h1 : (⟨(φ.symm ⟨z, hz⟩).1, (φ.symm ⟨z, hz⟩).2⟩ : ↥H.edgeSet) = φ.symm ⟨z, hz⟩ := rfl
        rw [h1, φ.apply_symm_apply]⟩
    have heX : e ∈ X := by rw [hXdef]; exact ⟨he, (hattach e he).mpr hadj⟩
    rw [hXeq] at heX
    rcases heX with h | h
    · exact Or.inl ⟨hxy, by rw [hN c₁]; exact ⟨e, he, h, rfl⟩⟩
    · exact Or.inr ⟨hxy, by rw [hN c₂]; exact ⟨e, he, h, rfl⟩⟩

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be Berge and let `y` be a vertex outside the appearance whose attachments are not local
and which is not major. Then some induced path inside `{y}` satisfies the alternatives of
`PathAttachmentOutcome`. -/
theorem connectedSetAttachmentOutcome_of_singleton [Finite V] (G : SimpleGraph V) (hG : IsBerge G)
    (m : ℕ) (J : SimpleGraph (Fin m)) (hJ : IsKConnected J 3)
    (n : ℕ) (H : SimpleGraph (Fin n)) (K : Set V)
    (hsub : IsBipartiteSubdivision J H)
    (φ : H.lineGraph ≃g G.induce K)
    (N : Fin n → Set V)
    (hN : ∀ c : Fin n, N c =
      {x : V | ∃ (e : Sym2 (Fin n)) (he : e ∈ H.edgeSet),
        e ∈ incidentEdges H c ∧ x = (↑(φ ⟨e, he⟩) : V)})
    (y : V) (hyK : y ∉ K)
    (hnotlocal : ¬ LocalForLineGraph H
      {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet,
        (↑(φ ⟨e, he⟩) : V) ∈ attachments G {y} K})
    (hnomajor : ¬ MajorForLineGraph G H K φ y) :
    ∃ (P : List V) (p₁ p₂ : V), IsPathFrom G P p₁ p₂ ∧ (∀ x ∈ P, x ∈ ({y} : Set V)) ∧
      ((∃ c₁ c₂ : Fin n,
          (¬ ∃ q : List (Fin n), IsBranch H q ∧ c₁ ∈ q ∧ c₂ ∈ q) ∧
          (∀ x ∈ N c₁, G.Adj p₁ x) ∧ (∀ x ∈ N c₂, G.Adj p₂ x) ∧
          (∀ x ∈ P, ∀ y ∈ K, G.Adj x y → (x = p₁ ∧ y ∈ N c₁) ∨ (x = p₂ ∧ y ∈ N c₂))) ∨
       (∃ (b₁ b₂ : Fin n) (q : List (Fin n)) (R : List V) (r₁ r₂ : V),
          b₁ ∈ branchVertices H ∧ b₂ ∈ branchVertices H ∧
          IsBranch H q ∧ IsTrackFrom H q b₁ b₂ ∧
          IsPathList G R ∧
          {x : V | x ∈ R} =
            {x : V | ∃ (e : Sym2 (Fin n)) (he : e ∈ H.edgeSet),
              e ∈ trackEdges q ∧ x = (↑(φ ⟨e, he⟩) : V)} ∧
          N b₁ ∩ {x : V | x ∈ R} = {r₁} ∧ N b₂ ∩ {x : V | x ∈ R} = {r₂} ∧
          (((∀ x ∈ N b₁ \ {r₁}, G.Adj p₁ x) ∧
            (∃ x ∈ {y : V | y ∈ R} \ {r₁}, G.Adj p₂ x) ∧
            (∀ x ∈ P, ∀ y ∈ K, y ≠ r₁ → G.Adj x y →
              (x = p₁ ∧ y ∈ N b₁ \ {r₁}) ∨ (x = p₂ ∧ y ∈ {z : V | z ∈ R} \ {r₁}))) ∨
           ((∀ x ∈ N b₁ \ {r₁}, G.Adj p₁ x) ∧ (∀ x ∈ N b₂ \ {r₂}, G.Adj p₂ x) ∧
            (∀ x ∈ P, ∀ y ∈ K, G.Adj x y →
              (x = p₁ ∧ y ∈ N b₁ \ {r₁}) ∨ (x = p₂ ∧ y ∈ N b₂ \ {r₂}) ∨
              (x = p₁ ∧ y = r₁) ∨ (x = p₂ ∧ y = r₂)) ∧
            (Even (pathLength P) ↔ Even (pathLength R))) ∨
           (p₁ = p₂ ∧ (∀ x ∈ (N b₁ ∪ N b₂) \ {r₁, r₂}, G.Adj p₁ x) ∧
            (∀ y ∈ K, G.Adj p₁ y → y ∈ N b₁ ∪ N b₂ ∪ {z : V | z ∈ R}) ∧
            Even (pathLength R)) ∨
           (r₁ = r₂ ∧ (∀ x ∈ N b₁ \ {r₁}, G.Adj p₁ x) ∧ (∀ x ∈ N b₂ \ {r₂}, G.Adj p₂ x) ∧
            (∀ x ∈ P, ∀ y ∈ K, y ≠ r₁ → G.Adj x y →
              (x = p₁ ∧ y ∈ N b₁ \ {r₁}) ∨ (x = p₂ ∧ y ∈ N b₂ \ {r₂})) ∧
            Even (pathLength P))))) := by
  have := Fintype.ofFinite V
  classical
  set X : Set (Sym2 (Fin n)) := {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet,
    (↑(φ ⟨e, he⟩) : V) ∈ attachments G {y} K} with hXdef
  have hattach : ∀ (e : Sym2 (Fin n)) (he : e ∈ H.edgeSet),
      (↑(φ ⟨e, he⟩) : V) ∈ attachments G {y} K ↔ G.Adj y (↑(φ ⟨e, he⟩) : V) := by
    intro e he
    refine ⟨?_, fun h => ⟨Subtype.coe_prop _, y, rfl, h.symm⟩⟩
    rintro ⟨-, z, hz, hadj⟩
    have hzy : z = y := hz
    rw [hzy] at hadj
    exact hadj.symm
  have hXE : X ⊆ H.edgeSet := by rw [hXdef]; rintro e ⟨he, -⟩; exact he
  have hPfrom : IsPathFrom G [y] y y := by
    refine ⟨⟨by simp, by simp, ?_⟩, rfl, rfl⟩
    intro i j hi hj
    simp only [List.length_singleton] at hi hj
    have hi0 : i = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hi0; subst hj0; simp
  obtain ⟨ι, T, hι, htrack, hlenT, hrev, hdisjint, hnew, hcover, hedges⟩ := hsub.1
  have hdeg : ∀ u : Fin m, 3 ≤ (J.neighborSet u).ncard := fun u =>
    three_le_degree_of_three_connected J hJ u
  have hbv₁ : Set.range ι ⊆ branchVertices H :=
    range_subset_branchVertices hι htrack hlenT hdisjint hnew hdeg
  have hnbr : ∀ w : Fin n, ∃ x : Fin n, H.Adj w x := by
    intro w
    rcases hcover w with ⟨a, rfl⟩ | ⟨a, b, hab, hwint⟩
    · have h3 := hdeg a
      obtain ⟨v0, hv0⟩ : (J.neighborSet a).Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
      have ht := htrack a v0 hv0
      have hl := hlenT a v0 hv0
      have h2 : 2 ≤ (T a v0).length := by simp only [trackLength] at hl; omega
      refine ⟨(T a v0)[1]'(by omega), ?_⟩
      have hadj := ht.adj 0 (by omega)
      rwa [track_head ht (by omega)] at hadj
    · obtain ⟨j, hj, rfl⟩ := (mem_trackInterior_iff _ _).mp hwint
      exact ⟨(T a b)[j + 1 + 1]'(by omega), (htrack a b hab).adj (j + 1) (by omega)⟩
  have h2le : ∀ q : List (Fin n), IsBranch H q → 2 ≤ q.length := fun q hq =>
    two_le_length_of_isBranch_of_forall_exists_adj hnbr hq
  have hEndBV := ends_mem_branchVertices hι htrack hlenT hrev hdisjint hnew hcover hedges
    hdeg hbv₁ h2le
  have hnotrack := noEvenTrackBetweenEdges_attachments_of_vertex G hG n H K φ y hyK
  obtain ⟨hsix, -⟩ := noEvenTrack_outcomes_and_count H hsub.2
    ⟨m, J, hJ, ⟨ι, T, hι, htrack, hlenT, hrev, hdisjint, hnew, hcover, hedges⟩⟩ X hXE hnotrack
  refine ⟨[y], y, y, hPfrom, by simp, ?_⟩
  rcases hsix with hsat | hloc1 | hloc2 | hfour | hfive | hsix6
  · exfalso
    apply hnomajor
    refine ⟨hyK, ?_⟩
    have hXeq : X = {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet, G.Adj y (↑(φ ⟨e, he⟩) : V)} := by
      rw [hXdef]
      ext e
      exact ⟨fun ⟨he, hm⟩ => ⟨he, (hattach e he).mp hm⟩,
        fun ⟨he, hm⟩ => ⟨he, (hattach e he).mpr hm⟩⟩
    rwa [← hXeq]
  · exact absurd (Or.inl hloc1) hnotlocal
  · exact absurd (Or.inr hloc2) hnotlocal
  · obtain ⟨q, b₁, b₂, hbranch, hfrom, hXdiff⟩ := hfour
    obtain ⟨hb₁bv, hb₂bv⟩ := hEndBV q b₁ b₂ hbranch hfrom
    obtain ⟨b₁', b₂', q', R, r₁, r₂, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
      singleton_outcome_branch_one_end hN hXdef hnotlocal hattach hXE hb₁bv hb₂bv hbranch hfrom
        (h2le q hbranch) hXdiff
    exact Or.inr ⟨b₁', b₂', q', R, r₁, r₂, h1, h2, h3, h4, h5, h6, h7, h8, Or.inl h9⟩
  · obtain ⟨q, b₁, b₂, hbranch, hfrom, hodd, hXdiff⟩ := hfive
    obtain ⟨hb₁bv, hb₂bv⟩ := hEndBV q b₁ b₂ hbranch hfrom
    obtain ⟨b₁', b₂', q', R, r₁, r₂, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
      singleton_outcome_branch_both_ends hN hXdef hnotlocal hattach hXE hb₁bv hb₂bv hbranch hfrom
        (h2le q hbranch) hodd hXdiff
    exact Or.inr ⟨b₁', b₂', q', R, r₁, r₂, h1, h2, h3, h4, h5, h6, h7, h8,
      Or.inr (Or.inr (Or.inl ⟨rfl, h9⟩))⟩
  · obtain ⟨c₁, c₂, -, hnb, hXeq6⟩ := hsix6
    exact Or.inl (singleton_outcome_two_stars hN hXdef hattach hnb hXeq6)

end PaperLib.PerfectGraph
