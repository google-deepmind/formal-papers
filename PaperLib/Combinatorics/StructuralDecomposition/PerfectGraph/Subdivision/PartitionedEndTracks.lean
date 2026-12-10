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
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.EdgePartitionEnds
public import Mathlib.Order.CompletePartialOrder
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.MajorAttachment.HangingTracks
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.CleanTrack
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.TrackGlue
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.TrackSlice
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Tracks through partitioned edge stars

This file proves the theorem on partitioned edge stars. For two nonadjacent vertices whose incident
edges are split into parts, it finds a track that leaves one vertex through prescribed parts and
reaches the other through a prescribed part.

## Main results

* `exists_partitionedEndTrack`: a track through prescribed parts of two edge stars

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {W : Type*} [Fintype W] [DecidableEq W]

omit [Fintype W] [DecidableEq W] in
/-- Every neighbour of `c` lies in the union of the endpoint sets of a partition of its star. -/
private theorem mem_endpoint_union_of_adj {H : SimpleGraph W} {c z : W}
    {A B : Set (Sym2 W)} (hpart : A ∪ B = incidentEdges H c) (hcz : H.Adj c z) :
    z ∈ endsAt c A ∪ endsAt c B := by
  have hi : s(c, z) ∈ incidentEdges H c := ⟨by
    rw [SimpleGraph.mem_edgeSet]
    exact hcz, by simp⟩
  have hu : s(c, z) ∈ A ∪ B := by rw [hpart]; exact hi
  exact hu

omit [DecidableEq W] [Fintype W] in
/-- A track meeting the neighbours of `c` only at its last vertex cannot pass through `c`. -/
private theorem center_not_mem_endpoint_clean_track [Finite W] {H : SimpleGraph W} {c p q : W}
    {A B : Set (Sym2 W)} {P : List W}
    (hpart : A ∪ B = incidentEdges H c) (hP : IsTrackFrom H P p q)
    (hpc : p ≠ c) (hqc : q ≠ c)
    (hclean : ∀ z ∈ P, z ∈ endsAt c A ∪ endsAt c B → z = q) : c ∉ P := by
  classical
  have := Fintype.ofFinite W
  obtain ⟨⟨hPne, hPnd, hPadj⟩, hPhead, hPlast⟩ := hP
  intro hcP
  obtain ⟨i, hi, hic⟩ := List.mem_iff_getElem.mp hcP
  have hpos : 0 < P.length := List.length_pos_of_ne_nil hPne
  have hi0 : i ≠ 0 := by
    intro h
    have hp0 := head_getElem hPhead hpos
    exact hpc (hp0.symm.trans (by simpa [h] using hic))
  have hilast : i ≠ P.length - 1 := by
    intro h
    have hlast := last_getElem hPlast hpos
    exact hqc (hlast.symm.trans (by simpa [h] using hic))
  have hprev := hPadj (i - 1) (by omega)
  have hnext := hPadj i (by omega)
  have hprevAdj : H.Adj c (P[i - 1]'(by omega)) := by
    have heq : P[i]'(by omega) = c := by simpa using hic
    have hstep : P[i - 1 + 1]'(by omega) = P[i]'(by omega) :=
      geq P (by omega) _ _
    rw [hstep, heq] at hprev
    exact hprev.symm
  have hnextAdj : H.Adj c (P[i + 1]'(by omega)) := by
    have heq : P[i]'(by omega) = c := by simpa using hic
    rw [heq] at hnext
    exact hnext
  have hprevEnd := mem_endpoint_union_of_adj hpart hprevAdj
  have hnextEnd := mem_endpoint_union_of_adj hpart hnextAdj
  have hpq := hclean _ (List.getElem_mem _) hprevEnd
  have hnq := hclean _ (List.getElem_mem _) hnextEnd
  have heq : P[i - 1]'(by omega) = P[i + 1]'(by omega) := hpq.trans hnq.symm
  have hidx := hPnd.getElem_inj_iff.mp heq
  omega

omit [DecidableEq W] [Fintype W] in
/-- If no single vertex covers `A₁ ∪ A₂`, then their endpoint sets at `c₁` and `c₂` have at least
two vertices in total. -/
private theorem endpoint_union_not_subsingleton [Finite W] {H : SimpleGraph W} {c₁ c₂ : W}
    {A₁ B₁ A₂ B₂ : Set (Sym2 W)}
    (hpart₁ : A₁ ∪ B₁ = incidentEdges H c₁)
    (hpart₂ : A₂ ∪ B₂ = incidentEdges H c₂)
    (hA₁ : A₁.Nonempty)
    (hnocover : ¬ ∃ w : W, ∀ e ∈ A₁ ∪ A₂, w ∈ e) :
    ¬ (endsAt c₁ A₁ ∪ endsAt c₂ A₂).Subsingleton := by
  classical
  have := Fintype.ofFinite W
  intro hsub
  obtain ⟨x, hx⟩ := endpoints_nonempty hpart₁ hA₁
  apply hnocover
  refine ⟨x, ?_⟩
  intro e he
  rcases he with he | he
  · obtain ⟨z, hz, rfl⟩ := exists_endpoint_of_mem hpart₁ he
    have hzx := hsub (Or.inl hz) (Or.inl hx)
    simp [hzx]
  · obtain ⟨z, hz, rfl⟩ := exists_endpoint_of_mem hpart₂ he
    have hzx := hsub (Or.inr hz) (Or.inl hx)
    simp [hzx]

omit [Fintype W] [DecidableEq W] in
/-- Given two nonempty sets whose union has at least two elements, some element of the first does
not cover the second. -/
private theorem choose_left_not_cover_right {X₁ X₂ : Set W}
    (hX₁ : X₁.Nonempty) (hX₂ : X₂.Nonempty)
    (hlarge : ¬ (X₁ ∪ X₂).Subsingleton) :
    ∃ x ∈ X₁, ¬ X₂ ⊆ {x} := by
  by_contra h
  push Not at h
  obtain ⟨a, ha⟩ := hX₁
  obtain ⟨b, hb⟩ := hX₂
  have hba : b = a := Set.mem_singleton_iff.mp (h a ha hb)
  apply hlarge
  intro x hx y hy
  have hxa : x = a := by
    rcases hx with hx | hx
    · exact (Set.mem_singleton_iff.mp (h x hx hb)).symm.trans hba
    · exact Set.mem_singleton_iff.mp (h a ha hx)
  have hya : y = a := by
    rcases hy with hy | hy
    · exact (Set.mem_singleton_iff.mp (h y hy hb)).symm.trans hba
    · exact Set.mem_singleton_iff.mp (h a ha hy)
  exact hxa.trans hya.symm

omit [DecidableEq W] [Fintype W] in
/-- Any element of a non-subsingleton union of two nonempty sets lies in one set while the other
contains a different element. -/
private theorem choose_opposite {X₁ X₂ : Set W} {q : W}
    (hX₁ : X₁.Nonempty) (hX₂ : X₂.Nonempty)
    (hlarge : ¬ (X₁ ∪ X₂).Subsingleton) (hq : q ∈ X₁ ∪ X₂) :
    (q ∈ X₁ ∧ ∃ x ∈ X₂, x ≠ q) ∨ (q ∈ X₂ ∧ ∃ x ∈ X₁, x ≠ q) := by
  classical
  by_cases hq₁ : q ∈ X₁
  · by_cases hother : ∃ x ∈ X₂, x ≠ q
    · exact Or.inl ⟨hq₁, hother⟩
    · right
      push Not at hother
      obtain ⟨z, hz⟩ := hX₂
      have hzq : z = q := hother z hz
      refine ⟨hzq ▸ hz, ?_⟩
      by_contra hnone
      push Not at hnone
      apply hlarge
      intro a ha b hb
      have haq : a = q := by
        rcases ha with ha | ha
        · exact hnone a ha
        · exact hother a ha
      have hbq : b = q := by
        rcases hb with hb | hb
        · exact hnone b hb
        · exact hother b hb
      exact haq.trans hbq.symm
  · right
    have hq₂ : q ∈ X₂ := hq.resolve_left hq₁
    refine ⟨hq₂, ?_⟩
    obtain ⟨x, hx⟩ := hX₁
    exact ⟨x, hx, fun h => hq₁ (h ▸ hx)⟩

omit [Fintype W] [DecidableEq W] in
/-- Gluing a track `Q` ending at a first meeting point `r ∈ P` to the suffix of `P` gives a track
to the last vertex of `P`. -/
private theorem glue_to_last {H : SimpleGraph W} {P Q : List W} {p last q r : W}
    (hP : IsTrackFrom H P p last) (hQ : IsTrackFrom H Q q r) (hrP : r ∈ P)
    (hcleanQ : ∀ z ∈ Q, z ∈ P → z = r) :
    ∃ R : List W, IsTrackFrom H R q last ∧ ∀ z ∈ R, z ∈ Q ∨ z ∈ P := by
  obtain ⟨i, hi, hir⟩ := List.mem_iff_getElem.mp hrP
  have hpos : 0 < P.length := List.length_pos_of_ne_nil hP.1.1
  let S := trackSlice P i (P.length - 1)
  have hS : IsTrackFrom H S r last := by
    have hlen1 : P.length - 1 < P.length := by omega
    have hil : i ≤ P.length - 1 := by omega
    have hs := isTrackFrom_trackSlice hP.1 hlen1 hil
    have hlast := last_getElem hP.2.2 hpos
    simpa only [S, hir, hlast] using hs
  have hcommon : ∀ z : W, z ∈ Q → z ∈ S → z = r := by
    intro z hzQ hzS
    exact hcleanQ z hzQ (mem_of_mem_trackSlice hzS)
  let R := Q ++ S.tail
  have hglue := isTrackFrom_append_tail H Q S q r last hQ hS hcommon
  refine ⟨R, hglue.1, ?_⟩
  intro z hz
  rcases hglue.2 z hz with hz | hz
  · exact Or.inl hz
  · exact Or.inr (mem_of_mem_trackSlice hz)

omit [Fintype W] [DecidableEq W] in
/-- Gluing the prefix of `P` up to `r` to the reverse of `Q` gives a track from the first vertex
of `P` to the start of `Q`. -/
private theorem glue_from_first {H : SimpleGraph W} {P Q : List W} {first last q r : W}
    (hP : IsTrackFrom H P first last) (hQ : IsTrackFrom H Q q r) (hrP : r ∈ P)
    (hcleanQ : ∀ z ∈ Q, z ∈ P → z = r) :
    ∃ R : List W, IsTrackFrom H R first q ∧ ∀ z ∈ R, z ∈ P ∨ z ∈ Q := by
  obtain ⟨i, hi, hir⟩ := List.mem_iff_getElem.mp hrP
  have hpos : 0 < P.length := List.length_pos_of_ne_nil hP.1.1
  let S := trackSlice P 0 i
  have hS : IsTrackFrom H S first r := by
    have hs := isTrackFrom_trackSlice hP.1 hi (Nat.zero_le i)
    have hfirst := head_getElem hP.2.1 hpos
    simpa only [S, hfirst, hir] using hs
  have hQr : IsTrackFrom H Q.reverse r q :=
    isTrackFrom_reverse hQ
  have hcommon : ∀ z : W, z ∈ S → z ∈ Q.reverse → z = r := by
    intro z hzS hzQ
    apply hcleanQ z
    · simpa using hzQ
    · exact mem_of_mem_trackSlice hzS
  let R := S ++ Q.reverse.tail
  have hglue := isTrackFrom_append_tail H S Q.reverse first r q hS hQr hcommon
  refine ⟨R, hglue.1, ?_⟩
  intro z hz
  rcases hglue.2 z hz with hz | hz
  · exact Or.inl (mem_of_mem_trackSlice hz)
  · exact Or.inr (by simpa using hz)

omit [Fintype W] [DecidableEq W] in
/-- Reversing the suffix of `P` starting at `r ∈ P` gives a track from the last vertex of `P` to
`r`. -/
private theorem reverse_suffix {H : SimpleGraph W} {P : List W} {first last r : W}
    (hP : IsTrackFrom H P first last) (hrP : r ∈ P) :
    ∃ R : List W, IsTrackFrom H R last r ∧ ∀ z ∈ R, z ∈ P := by
  obtain ⟨i, hi, hir⟩ := List.mem_iff_getElem.mp hrP
  have hpos : 0 < P.length := List.length_pos_of_ne_nil hP.1.1
  let S := trackSlice P i (P.length - 1)
  have hS : IsTrackFrom H S r last := by
    have hlen1 : P.length - 1 < P.length := by omega
    have hil : i ≤ P.length - 1 := by omega
    have hs := isTrackFrom_trackSlice hP.1 hlen1 hil
    have hlast := last_getElem hP.2.2 hpos
    simpa only [S, hir, hlast] using hs
  refine ⟨S.reverse, isTrackFrom_reverse hS, ?_⟩
  intro z hz
  apply mem_of_mem_trackSlice (R := P)
  simpa using hz

omit [DecidableEq W] [Fintype W] in
/-- A track from `endsAt c₁ B₁` to `endsAt c₂ B₂` that avoids `c₁, c₂` and
`endsAt c₁ A₁ ∪ endsAt c₂ A₂` yields a partitioned end track. -/
private theorem partitionedEndTrack_of_avoiding_track [Finite W] (H : SimpleGraph W) (c₁ c₂ : W)
    (hcne : c₁ ≠ c₂) (hnadj : ¬ H.Adj c₁ c₂) (hconn : ConnectedSet H (({c₁, c₂} : Set W)ᶜ))
    {A₁ B₁ A₂ B₂ : Set (Sym2 W)}
    (hpart₁ : A₁ ∪ B₁ = incidentEdges H c₁) (hpart₂ : A₂ ∪ B₂ = incidentEdges H c₂)
    (hX₁ : (endsAt c₁ A₁).Nonempty) (hX₂ : (endsAt c₂ A₂).Nonempty)
    (hlarge : ¬ (endsAt c₁ A₁ ∪ endsAt c₂ A₂).Subsingleton)
    {p₁ pₙ : W} {P : List W} (hP : IsTrackFrom H P p₁ pₙ)
    (hp₁Y : p₁ ∈ endsAt c₁ B₁) (hpₙY₂ : pₙ ∈ endsAt c₂ B₂)
    (hc₁P : c₁ ∉ P) (hc₂P : c₂ ∉ P)
    (hPavoidX : ∀ z ∈ P, z ∉ endsAt c₁ A₁ ∪ endsAt c₂ A₂) :
    PartitionedEndTrack H c₂ A₁ B₁ A₂ ∨ PartitionedEndTrack H c₁ A₂ B₂ A₁ := by
  classical
  have := Fintype.ofFinite W
  have hpart₁' : B₁ ∪ A₁ = incidentEdges H c₁ := by rw [Set.union_comm, hpart₁]
  have hpart₂' : B₂ ∪ A₂ = incidentEdges H c₂ := by rw [Set.union_comm, hpart₂]
  let VP : Set W := {z | z ∈ P}
  have hVP : VP.Nonempty := ⟨p₁, List.mem_of_head? hP.2.1⟩
  have hXsub : endsAt c₁ A₁ ∪ endsAt c₂ A₂ ⊆ ({c₁, c₂} : Set W)ᶜ := by
    intro z hz hzbad
    rcases hz with hzX₁ | hzX₂
    · rcases hzbad with hzc₁ | hzc₂
      · exact ne_center_of_mem_endpoints hpart₁ hzX₁ hzc₁
      · exact hnadj (hzc₂ ▸ adj_of_mem_endpoints hpart₁ hzX₁)
    · rcases hzbad with hzc₁ | hzc₂
      · exact hnadj (hzc₁ ▸ adj_of_mem_endpoints hpart₂ hzX₂).symm
      · exact ne_center_of_mem_endpoints hpart₂ hzX₂ hzc₂
  have hVPsub : VP ⊆ ({c₁, c₂} : Set W)ᶜ := by
    intro z hz hzbad
    rcases hzbad with hzc₁ | hzc₂
    · exact hc₁P (hzc₁ ▸ hz)
    · exact hc₂P (hzc₂ ▸ hz)
  obtain ⟨q, hqX, r, hrP, Q, hQ, hQS, hQcleanX, hQcleanP⟩ :=
    exists_track_meeting_sets_only_at_ends H (({c₁, c₂} : Set W)ᶜ)
      (endsAt c₁ A₁ ∪ endsAt c₂ A₂) VP hconn (hX₁.mono Set.subset_union_left) hVP hXsub hVPsub
  rcases choose_opposite hX₁ hX₂ hlarge hqX with
      ⟨hqX₁, x₂, hx₂, hxq⟩ | ⟨hqX₂, x₁', hx₁', hxq⟩
  · obtain ⟨R, hR, hRmem⟩ := glue_to_last hP hQ hrP (fun z hzQ hzP => hQcleanP z hzQ hzP)
    have hx₂R : x₂ ∉ R := fun hxR =>
      (hRmem x₂ hxR).elim (fun h => hxq (hQcleanX x₂ h (Or.inr hx₂)))
        (fun h => hPavoidX x₂ h (Or.inr hx₂))
    have hc₂R : c₂ ∉ R := fun hcR =>
      (hRmem c₂ hcR).elim (fun h => hQS c₂ h (Or.inr rfl)) hc₂P
    have hc₁R : c₁ ∉ R := fun hcR =>
      (hRmem c₁ hcR).elim (fun h => hQS c₁ h (Or.inl rfl)) hc₁P
    right
    apply partitionedEndTrack_of_middle_track (isTrackFrom_reverse hR)
    · simpa using hc₂R
    · simpa using hc₁R
    · simpa using hx₂R
    · exact hcne.symm
    · exact fun h => hnadj h.symm
    · exact (adj_of_mem_endpoints hpart₂ hx₂).symm
    · exact adj_of_mem_endpoints hpart₂' hpₙY₂
    · exact (adj_of_mem_endpoints hpart₁ hqX₁).symm
    · simpa only [Sym2.eq_swap, endsAt, Set.mem_ofPred_eq] using hx₂
    · exact hpₙY₂
    · simpa only [Sym2.eq_swap, endsAt, Set.mem_ofPred_eq] using hqX₁
  · obtain ⟨R, hR, hRmem⟩ := glue_from_first hP hQ hrP (fun z hzQ hzP => hQcleanP z hzQ hzP)
    have hx₁R : x₁' ∉ R := fun hxR =>
      (hRmem x₁' hxR).elim (fun h => hPavoidX x₁' h (Or.inl hx₁'))
        (fun h => hxq (hQcleanX x₁' h (Or.inl hx₁')))
    have hc₁R : c₁ ∉ R := fun hcR =>
      (hRmem c₁ hcR).elim hc₁P (fun h => hQS c₁ h (Or.inl rfl))
    have hc₂R : c₂ ∉ R := fun hcR =>
      (hRmem c₂ hcR).elim hc₂P (fun h => hQS c₂ h (Or.inr rfl))
    left
    apply partitionedEndTrack_of_middle_track hR hc₁R hc₂R hx₁R hcne hnadj
      (adj_of_mem_endpoints hpart₁ hx₁').symm
      (adj_of_mem_endpoints hpart₁' hp₁Y)
      (adj_of_mem_endpoints hpart₂ hqX₂).symm
    · simpa only [Sym2.eq_swap, endsAt, Set.mem_ofPred_eq] using hx₁'
    · exact hp₁Y
    · simpa only [Sym2.eq_swap, endsAt, Set.mem_ofPred_eq] using hqX₂

omit [DecidableEq W] [Fintype W] in
/-- Asymmetric case of `exists_partitionedEndTrack` where `B₁` is nonempty. -/
private theorem core_of_B₁_nonempty [Finite W] (H : SimpleGraph W) (c₁ c₂ : W)
    (hnadj : ¬ H.Adj c₁ c₂)
    (hconn : ConnectedSet H (({c₁, c₂} : Set W)ᶜ))
    (A₁ B₁ A₂ B₂ : Set (Sym2 W))
    (hpart₁ : A₁ ∪ B₁ = incidentEdges H c₁) (hdisj₁ : Disjoint A₁ B₁)
    (hpart₂ : A₂ ∪ B₂ = incidentEdges H c₂)
    (hA₁ : A₁.Nonempty) (hA₂ : A₂.Nonempty) (hB₁ : B₁.Nonempty)
    (hAconn : ∀ e ∈ A₁ ∪ A₂, ∀ u v : W, e = s(u, v) →
      ConnectedSet H (({u, v} : Set W)ᶜ))
    (hnocover : ¬ ∃ w : W, ∀ e ∈ A₁ ∪ A₂, w ∈ e) :
    PartitionedEndTrack H c₂ A₁ B₁ A₂ ∨ PartitionedEndTrack H c₁ A₂ B₂ A₁ := by
  classical
  have := Fintype.ofFinite W
  let X₁ := endsAt c₁ A₁
  let Y₁ := endsAt c₁ B₁
  let X₂ := endsAt c₂ A₂
  let Y₂ := endsAt c₂ B₂
  have hpart₁' : B₁ ∪ A₁ = incidentEdges H c₁ := by rw [Set.union_comm, hpart₁]
  have hpart₂' : B₂ ∪ A₂ = incidentEdges H c₂ := by rw [Set.union_comm, hpart₂]
  have hX₁ : X₁.Nonempty := endpoints_nonempty hpart₁ hA₁
  have hY₁ : Y₁.Nonempty := endpoints_nonempty hpart₁' hB₁
  have hX₂ : X₂.Nonempty := endpoints_nonempty hpart₂ hA₂
  have hcne : c₁ ≠ c₂ := by
    intro hcc
    apply hnocover
    refine ⟨c₁, fun e he => ?_⟩
    rcases he with he | he
    · exact (part_subset_incident hpart₁ he).2
    · simpa [hcc] using (part_subset_incident hpart₂ he).2
  have hlarge : ¬ (X₁ ∪ X₂).Subsingleton :=
    endpoint_union_not_subsingleton hpart₁ hpart₂ hA₁ hnocover
  obtain ⟨x₁, hx₁, hnotcover⟩ := choose_left_not_cover_right hX₁ hX₂ hlarge
  obtain ⟨x₂zero, hx₂zero, hx₂zeronot⟩ := Set.not_subset.mp hnotcover
  have hx₂zerone : x₂zero ≠ x₁ := by simpa using hx₂zeronot
  let Z₂ : Set W := (X₂ ∪ Y₂) ∩ ({c₁, x₁} : Set W)ᶜ
  have hY₁sub : Y₁ ⊆ ({c₁, x₁} : Set W)ᶜ := by
    intro z hz hzbad
    rcases hzbad with hzc | hzx
    · exact ne_center_of_mem_endpoints hpart₁' hz hzc
    · exact Set.disjoint_left.mp hdisj₁ hx₁ (hzx ▸ hz)
  have hZ₂ : Z₂.Nonempty := by
    refine ⟨x₂zero, Or.inl hx₂zero, ?_⟩
    rintro (hc | hx)
    · exact hnadj (hc ▸ adj_of_mem_endpoints hpart₂ hx₂zero).symm
    · exact hx₂zerone hx
  have hconnP : ConnectedSet H (({c₁, x₁} : Set W)ᶜ) :=
    hAconn (s(c₁, x₁)) (Or.inl hx₁) c₁ x₁ rfl
  obtain ⟨p₁, hp₁Y, pₙ, hpₙZ, P, hP, hPS, -, hPcleanZ⟩ :=
    exists_track_meeting_sets_only_at_ends H (({c₁, x₁} : Set W)ᶜ) Y₁ Z₂
      hconnP hY₁ hZ₂ hY₁sub (fun _ hz => hz.2)
  have hp₁ne : p₁ ≠ c₂ := fun h => hnadj (h ▸ adj_of_mem_endpoints hpart₁' hp₁Y)
  have hpₙne : pₙ ≠ c₂ := fun h => hpₙZ.1.elim
    (fun hX => ne_center_of_mem_endpoints hpart₂ hX h)
    (fun hY => ne_center_of_mem_endpoints hpart₂' hY h)
  have hc₂P : c₂ ∉ P :=
    center_not_mem_endpoint_clean_track hpart₂ hP hp₁ne hpₙne
      (fun z hzP hzEnd => hPcleanZ z hzP ⟨hzEnd, hPS z hzP⟩)
  by_cases hpₙX₂ : pₙ ∈ X₂
  · left
    apply partitionedEndTrack_of_middle_track hP (fun h => hPS c₁ h (Or.inl rfl)) hc₂P
      (fun h => hPS x₁ h (Or.inr rfl)) hcne hnadj
      (adj_of_mem_endpoints hpart₁ hx₁).symm
      (adj_of_mem_endpoints hpart₁' hp₁Y)
      (adj_of_mem_endpoints hpart₂ hpₙX₂).symm
    · simpa only [Sym2.eq_swap, X₁, endsAt, Set.mem_ofPred_eq] using hx₁
    · exact hp₁Y
    · simpa only [Sym2.eq_swap, X₂, endsAt, Set.mem_ofPred_eq] using hpₙX₂
  have hpₙY₂ : pₙ ∈ Y₂ := hpₙZ.1.resolve_left hpₙX₂
  by_cases hPX₁ : ∃ r ∈ P, r ∈ X₁
  · obtain ⟨r, hrP, hrX₁⟩ := hPX₁
    obtain ⟨x₂, hx₂⟩ := hX₂
    have hx₂P : x₂ ∉ P := fun hxP =>
      hpₙX₂ (hPcleanZ x₂ hxP ⟨Or.inl hx₂, hPS x₂ hxP⟩ ▸ hx₂)
    obtain ⟨R, hR, hRP⟩ := reverse_suffix hP hrP
    right
    apply partitionedEndTrack_of_middle_track hR (fun h => hc₂P (hRP c₂ h))
      (fun h => hPS c₁ (hRP c₁ h) (Or.inl rfl)) (fun h => hx₂P (hRP x₂ h))
      hcne.symm (fun h => hnadj h.symm)
      (adj_of_mem_endpoints hpart₂ hx₂).symm
      (adj_of_mem_endpoints hpart₂' hpₙY₂)
      (adj_of_mem_endpoints hpart₁ hrX₁).symm
    · simpa only [Sym2.eq_swap, X₂, endsAt, Set.mem_ofPred_eq] using hx₂
    · exact hpₙY₂
    · simpa only [Sym2.eq_swap, X₁, endsAt, Set.mem_ofPred_eq] using hrX₁
  have hPavoidX : ∀ z ∈ P, z ∉ X₁ ∪ X₂ := by
    rintro z hzP (hzX₁ | hzX₂)
    · exact hPX₁ ⟨z, hzP, hzX₁⟩
    · exact hpₙX₂ (hPcleanZ z hzP ⟨Or.inl hzX₂, hPS z hzP⟩ ▸ hzX₂)
  exact partitionedEndTrack_of_avoiding_track H c₁ c₂ hcne hnadj hconn hpart₁ hpart₂
    hX₁ hX₂ hlarge hP hp₁Y hpₙY₂ (fun h => hPS c₁ h (Or.inl rfl)) hc₂P hPavoidX

omit [DecidableEq W] [Fintype W] in
/-- Let `c₁, c₂` be nonadjacent with `H - {c₁, c₂}` connected, and split the edges at `cᵢ` into `Aᵢ`
and `Bᵢ` with `A₁, A₂` nonempty, some `Bᵢ` nonempty, no vertex meeting all edges of `A₁ ∪ A₂`, and
`H` minus the ends of each edge of `A₁ ∪ A₂` connected. Then there is a track whose first two edges
are in `A₁` and `B₁` and which ends at `c₂` with last edge in `A₂`, or the same with `1` and `2`
exchanged. -/
theorem exists_partitionedEndTrack [Finite W] (H : SimpleGraph W) (c₁ c₂ : W)
    (hnadj : ¬ H.Adj c₁ c₂)
    (hconn : ConnectedSet H (({c₁, c₂} : Set W)ᶜ))
    (A₁ B₁ A₂ B₂ : Set (Sym2 W))
    (hpart₁ : A₁ ∪ B₁ = incidentEdges H c₁) (hdisj₁ : Disjoint A₁ B₁)
    (hpart₂ : A₂ ∪ B₂ = incidentEdges H c₂) (hdisj₂ : Disjoint A₂ B₂)
    (hA₁ : A₁.Nonempty) (hA₂ : A₂.Nonempty) (hB : B₁.Nonempty ∨ B₂.Nonempty)
    (hAconn : ∀ e ∈ A₁ ∪ A₂, ∀ u v : W, e = s(u, v) →
      ConnectedSet H (({u, v} : Set W)ᶜ))
    (hnocover : ¬ ∃ w : W, ∀ e ∈ A₁ ∪ A₂, w ∈ e) :
    PartitionedEndTrack H c₂ A₁ B₁ A₂ ∨ PartitionedEndTrack H c₁ A₂ B₂ A₁ := by
  classical
  have := Fintype.ofFinite W
  rcases hB with hB₁ | hB₂
  · exact core_of_B₁_nonempty H c₁ c₂ hnadj hconn A₁ B₁ A₂ B₂ hpart₁ hdisj₁
      hpart₂ hA₁ hA₂ hB₁ hAconn hnocover
  · have hconn' : ConnectedSet H (({c₂, c₁} : Set W)ᶜ) := by
      simpa [Set.pair_comm] using hconn
    have hAconn' : ∀ e ∈ A₂ ∪ A₁, ∀ u v : W, e = s(u, v) →
        ConnectedSet H (({u, v} : Set W)ᶜ) := by
      intro e he u v huv
      exact hAconn e (by simpa [Set.union_comm] using he) u v huv
    have hnocover' : ¬ ∃ w : W, ∀ e ∈ A₂ ∪ A₁, w ∈ e := by
      simpa [Set.union_comm] using hnocover
    rcases core_of_B₁_nonempty H c₂ c₁ (fun h => hnadj h.symm) hconn'
      A₂ B₂ A₁ B₁ hpart₂ hdisj₂ hpart₁ hA₂ hA₁ hB₂
      hAconn' hnocover' with h | h
    · exact Or.inr h
    · exact Or.inl h

end PaperLib.PerfectGraph
