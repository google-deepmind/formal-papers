/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungReplacement.BranchDeletion
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungReplacement.DominantVertices
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.ThreeTracksPrism
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungLength
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungReplacement.AppearanceCliqueFacts
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungReplacement.TrackRungSplit
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.RungBranch
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Construction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.BranchEnds
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.BranchInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.BranchTracks
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Counting
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.ThreeTracksFromEdge
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackExpansion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackParity
import Mathlib.Tactic.TypeStar

/-!
# Matched prisms at a shared end

This file builds the two prisms related by rung replacement when the replaced branch shares one end
with the distinguished branch. The two prisms differ only in one rung and one vertex of the triangle
at `c₁`.

## Main results

* `shared_end_prism_pair_core`: two prisms related by rung replacement at a shared end

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- Exchanging the second and third paths of a prism gives a prism again. -/
theorem formPrism_swap_second_third {V : Type*} {G : SimpleGraph V} {a b : Fin 3 → V} {P₁ P₂ P₃ :
    List V}
    (h : FormPrism G a b P₁ P₂ P₃) :
    FormPrism G ![a 0, a 2, a 1] ![b 0, b 2, b 1] P₁ P₃ P₂ := by
  obtain ⟨hA, hB, hAB, hq1, hq2, hq3, e12, e13, e23⟩ := h
  refine formPrism_of_data
    (hA 0 2 (by decide)) (hA 0 1 (by decide)) ((hA 1 2 (by decide)).symm)
    (hB 0 2 (by decide)) (hB 0 1 (by decide)) ((hB 1 2 (by decide)).symm)
    (hAB 0 0) (hAB 0 2) (hAB 0 1) (hAB 2 0) (hAB 2 2) (hAB 2 1)
    (hAB 1 0) (hAB 1 2) (hAB 1 1) hq1 hq3 hq2 e13 e12 ?_
  intro u hu v hv
  rw [SimpleGraph.adj_comm, e23 v hv u hu]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨h2, h1⟩
    · exact Or.inr ⟨h2, h1⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨h2, h1⟩
    · exact Or.inr ⟨h2, h1⟩

/-- Replacing the prefix rung of an even-length track rung by a same-parity path keeps parity and
length at least two. -/
private theorem swapped_path_even_and_two_le {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} {K : Set V}
    {φ : H.lineGraph ≃g SimpleGraph.induce K G} {t LT : List W} (ht2 : 2 ≤ t.length)
    (ht : IsBranch H t) {Rt R' S : List V} (hRt : IsPathList G Rt)
    (hRtset : {x : V | x ∈ Rt} = rungSet G H K φ t) (hR' : IsPathList G R')
    (hpar : Even (pathLength R') ↔ Even (pathLength Rt)) {c₁ c₂ : W}
    (hLT : IsTrackFrom H LT c₁ c₂)
    (hP₁even : Even (pathLength (trackRung φ LT hLT.isTrackList)))
    (hsplit : trackRung φ LT hLT.isTrackList = trackRung φ t ht.1 ++ S) (hSne : S ≠ []) :
    Even (pathLength (R' ++ S)) ∧ 2 ≤ pathLength (R' ++ S) := by
  have hRtlen : Rt.length = trackLength t :=
    rung_length_eq_trackLength φ t ht.1 (by simp only [trackLength]; omega) Rt hRt hRtset
  have htrlen : (trackRung φ t ht.1).length = trackLength t := trackRung_length φ t ht.1
  have hP₁len' : (trackRung φ LT hLT.isTrackList).length = trackLength t + S.length := by
    rw [hsplit, List.length_append, htrlen]
  have hSlenpos : 1 ≤ S.length := List.length_pos_iff.mpr hSne
  have hR'pos : 1 ≤ R'.length := path_length_pos hR'
  have htlpos : 1 ≤ trackLength t := by simp only [trackLength]; omega
  have hRtpos : 1 ≤ Rt.length := by omega
  have hE1 : (trackRung φ LT hLT.isTrackList).length % 2 = 1 := by
    have h1 := hP₁even
    rw [Nat.even_iff] at h1
    simp only [pathLength] at h1
    have hpos : 1 ≤ (trackRung φ LT hLT.isTrackList).length := by omega
    omega
  have hEp : R'.length % 2 = Rt.length % 2 := by
    rcases Nat.even_or_odd (pathLength R') with hev | hod
    · have h2 := hpar.mp hev
      rw [Nat.even_iff] at hev h2
      simp only [pathLength] at hev h2
      omega
    · have h2 : ¬ Even (pathLength Rt) := fun hc => (Nat.not_even_iff_odd.mpr hod) (hpar.mpr hc)
      rw [Nat.not_even_iff_odd, Nat.odd_iff] at h2
      rw [Nat.odd_iff] at hod
      simp only [pathLength] at hod h2
      omega
  have hnewlen : (R' ++ S).length = R'.length + S.length := List.length_append
  have hP₁'even : Even (pathLength (R' ++ S)) := by
    rw [Nat.even_iff]
    simp only [pathLength, hnewlen]
    omega
  refine ⟨hP₁'even, ?_⟩
  have hev := hP₁'even
  rw [Nat.even_iff] at hev
  simp only [pathLength, hnewlen] at hev ⊢
  omega

/-- Edges between the replaced path `R' ++ S` and another prism rung meet only at the ends. -/
private theorem swapped_path_cross_adj_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {K : Set V} {φ : H.lineGraph ≃g SimpleGraph.induce K G} {c₁ b₂ : W}
    {Rt R' S P₁ : List V} {Q : List W} (hQ : IsTrackList H Q)
    {r r₂ p s₂ β0 qFirst qLast : V} (hpK : p ∉ K)
    (hbdry : ∀ a ∈ R', ∀ y ∈ K, y ∉ Rt →
      (G.Adj a y ↔ a = p ∧ y ∈ vertexStar G H K φ c₁ \ {r} ∨ a = s₂ ∧ y ∈ vertexStar G H K φ b₂ \
          {r₂}))
    (hrmem : r ∈ Rt) (hSRt : ∀ ww ∈ S, ww ∉ Rt) (hSK : ∀ ww ∈ S, ww ∈ K)
    (hSsub : ∀ a ∈ S, a ∈ P₁) (hnotβ0 : ∀ a ∈ R', a ≠ β0)
    (hE : ∀ a ∈ P₁, ∀ b ∈ trackRung φ Q hQ, G.Adj a b ↔ (a = r ∧ b = qFirst) ∨ (a = β0 ∧ b = qLast))
    (hqFirst_ne : qFirst ≠ r)
    (hQRt : ∀ ww ∈ trackRung φ Q hQ, ww ∉ Rt)
    (hQNb₂ : ∀ ww ∈ trackRung φ Q hQ, ww ∉ vertexStar G H K φ b₂)
    (hQNc₁ : ∀ ww ∈ trackRung φ Q hQ, ww ∈ vertexStar G H K φ c₁ ↔ ww = qFirst) :
    ∀ a ∈ R' ++ S, ∀ b ∈ trackRung φ Q hQ,
      G.Adj a b ↔ (a = p ∧ b = qFirst) ∨ (a = β0 ∧ b = qLast) := by
  intro a ha b hb
  rcases List.mem_append.mp ha with ha' | ha'
  · rw [hbdry a ha' b (trackRung_subset_K φ Q hQ b hb) (hQRt b hb)]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inl ⟨h1, (hQNc₁ b hb).mp h2.1⟩
      · exact absurd h2.1 (hQNb₂ b hb)
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inl ⟨h1, (hQNc₁ b hb).mpr h2, by rw [h2]; exact hqFirst_ne⟩
      · exact absurd h1 (hnotβ0 a ha')
  · rw [hE a (hSsub a ha') b hb]
    have har : a ≠ r := fun hc => hSRt a ha' (hc ▸ hrmem)
    have hap : a ≠ p := fun hc => hpK (hc ▸ hSK a ha')
    constructor
    · rintro (⟨h1, -⟩ | h1)
      · exact absurd h1 har
      · exact Or.inr h1
    · rintro (⟨h1, -⟩ | h1)
      · exact absurd h1 hap
      · exact Or.inr h1

/-- The last step: unpack the old prism, glue the replacement path onto the continuation `S`, and
assemble the two prisms. -/
private theorem prism_pair_of_tracks {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} {K : Set V} {φ : H.lineGraph ≃g SimpleGraph.induce K G} {B : List W}
    {hB2 : 2 ≤ B.length} {c₁ c₂ : W} (hfrom : IsTrackFrom H B c₁ c₂) {t : List W}
    (ht2 : 2 ≤ t.length) {b₂ : W} (ht : IsBranch H t) {Rt : List V} (hRt : IsPathList G Rt)
    (hRtset : {x : V | x ∈ Rt} = rungSet G H K φ t) {r r₂ : V}
    (hr : vertexStar G H K φ c₁ ∩ {x : V | x ∈ Rt} = {r}) {R' : List V} {p s₂ : V}
    (hR' : IsPathFrom G R' p s₂) (hpK : p ∉ K) (hdisj : ∀ x ∈ R', x ∈ K → x ∈ Rt)
    (hbdry : ∀ x ∈ R', ∀ y ∈ K, y ∉ Rt → (G.Adj x y ↔ x = p ∧ y ∈ vertexStar G H K φ c₁ \ {r} ∨ x
        = s₂ ∧
      y ∈ vertexStar G H K φ b₂ \ {r₂})) (hpar : Even (pathLength R') ↔ Even (pathLength Rt))
          {x : V}
    (hx : x ∈ vertexStar G H K φ c₁ \ {r})
    (hz : firstRungVertex φ B (IsTrackFrom.isTrackList hfrom) hB2 ∈ vertexStar G H K φ c₁ \ {r})
    (hrmem : r ∈ vertexStar G H K φ c₁ ∩ {y : V | y ∈ Rt}) {LT : List W} {hLT2 : 2 ≤ LT.length}
    {OT : List W} {hOT2 : 2 ≤ OT.length} (hLT : IsTrackFrom H LT c₁ c₂)
    (hOT : IsTrackFrom H OT c₁ c₂)
    (hform : FormPrism G ![r, x,
      firstRungVertex φ B (IsTrackFrom.isTrackList hfrom) hB2] ![lastRungVertex φ LT
      (IsTrackFrom.isTrackList hLT) hLT2,
      lastRungVertex φ OT (IsTrackFrom.isTrackList hOT) hOT2,
      lastRungVertex φ B (IsTrackFrom.isTrackList hfrom) hB2] (trackRung φ LT
      (IsTrackFrom.isTrackList hLT)) (trackRung φ OT (IsTrackFrom.isTrackList hOT)) (trackRung φ B
      (IsTrackFrom.isTrackList hfrom)))
    (hP₁even : Even (pathLength (trackRung φ LT (IsTrackFrom.isTrackList hLT))))
    (hP₂even : Even (pathLength (trackRung φ OT (IsTrackFrom.isTrackList hOT))))
    (hP₃even : Even (pathLength (trackRung φ B (IsTrackFrom.isTrackList hfrom))))
    (hP₁len : 2 ≤ pathLength (trackRung φ LT (IsTrackFrom.isTrackList hLT)))
    (hP₂len : 2 ≤ pathLength (trackRung φ OT (IsTrackFrom.isTrackList hOT)))
    (hP₃len : 2 ≤ pathLength (trackRung φ B (IsTrackFrom.isTrackList hfrom))) {S : List V}
    (hsplit : trackRung φ LT (IsTrackFrom.isTrackList hLT) = trackRung φ t ht.left ++ S)
    (hSRt : ∀ ww ∈ S, ww ∉ Rt) (hSK : ∀ ww ∈ S, ww ∈ K) (hSNc₁ : ∀ ww ∈ S, ww ∉ vertexStar G H
        K φ c₁)
    {m₁ ll : V} (hSpath : IsPathFrom G S m₁ ll) (hSNb₂ : ∀ ww ∈ S, ww ∈ vertexStar G H K φ b₂ ↔
        ww = m₁)
    (hllS : ll ∈ S) (hm₁r₂ : m₁ ≠ r₂)
    (hP₂Rt : ∀ ww ∈ trackRung φ OT (IsTrackFrom.isTrackList hOT), ww ∉ Rt)
    (hP₃Rt : ∀ ww ∈ trackRung φ B (IsTrackFrom.isTrackList hfrom), ww ∉ Rt)
    (hP₂Nb₂ : ∀ ww ∈ trackRung φ OT (IsTrackFrom.isTrackList hOT), ww ∉ vertexStar G H K φ b₂)
    (hP₃Nb₂ : ∀ ww ∈ trackRung φ B (IsTrackFrom.isTrackList hfrom), ww ∉ vertexStar G H K φ b₂)
    (hP₂Nc₁ : ∀ ww ∈ trackRung φ OT (IsTrackFrom.isTrackList hOT), ww ∈ vertexStar G H K φ c₁ ↔
        ww = x)
    (hP₃Nc₁ : ∀ ww ∈ trackRung φ B (IsTrackFrom.isTrackList hfrom), ww ∈ vertexStar G H K φ c₁ ↔
      ww = firstRungVertex φ B (IsTrackFrom.isTrackList hfrom) hB2) :
    ∃ (bb : Fin 3 → V) (P₁ : List V) (P₂ : List V) (P₃ : List V) (P₁' : List V),
      bb 0 ∈ vertexStar G H K φ c₂ ∧ bb 1 ∈ vertexStar G H K φ c₂ ∧ bb 2 ∈ vertexStar G H K φ c₂ ∧
          bb 0 ≠ bb 1 ∧
      bb 0 ≠ bb 2 ∧ bb 1 ≠ bb 2 ∧ FormPrism G ![r, x,
      firstRungVertex φ B (IsTrackFrom.isTrackList hfrom) hB2] bb P₁ P₂ P₃ ∧
      Even (pathLength P₁) ∧ Even (pathLength P₂) ∧ Even (pathLength P₃) ∧ 2 ≤ pathLength P₁ ∧
      2 ≤ pathLength P₂ ∧ 2 ≤ pathLength P₃ ∧ Even (pathLength P₁') ∧
      2 ≤ pathLength P₁' ∧ IsPathFrom G P₁ r (bb 0) ∧ IsPathFrom G P₁' p (bb 0) ∧
      FormPrism G ![p, x,
      firstRungVertex φ B (IsTrackFrom.isTrackList hfrom) hB2] bb P₁' P₂ P₃ := by
  obtain ⟨hA, hBt, hAB, hq1, hq2, hq3, e12, e13, e23⟩ := hform
  set β0 : V := lastRungVertex φ LT hLT.isTrackList hLT2 with hβ0def
  set β1 : V := lastRungVertex φ OT hOT.isTrackList hOT2 with hβ1def
  set β2 : V := lastRungVertex φ B hfrom.isTrackList hB2 with hβ2def
  have hq1' : IsPathFrom G (trackRung φ LT hLT.isTrackList) r β0 := by simpa using hq1
  have hq2' : IsPathFrom G (trackRung φ OT hOT.isTrackList) x β1 := by simpa using hq2
  have hq3' : IsPathFrom G (trackRung φ B hfrom.isTrackList)
      (firstRungVertex φ B hfrom.isTrackList hB2) β2 := by simpa using hq3
  have E12 : ∀ a ∈ trackRung φ LT hLT.isTrackList, ∀ b ∈ trackRung φ OT hOT.isTrackList,
      (G.Adj a b ↔ (a = r ∧ b = x) ∨ (a = β0 ∧ b = β1)) := by simpa using e12
  have E13 : ∀ a ∈ trackRung φ LT hLT.isTrackList, ∀ b ∈ trackRung φ B hfrom.isTrackList,
      (G.Adj a b ↔ (a = r ∧ b = firstRungVertex φ B hfrom.isTrackList hB2) ∨ (a = β0 ∧ b = β2)) :=
    by simpa using e13
  have hβ0N : β0 ∈ vertexStar G H K φ c₂ :=
    ⟨lastTrackEdge LT hLT2, lastTrackEdge_mem hLT.isTrackList hLT2,
      ⟨lastTrackEdge_mem hLT.isTrackList hLT2, lastTrackEdge_contains hLT hLT2⟩, rfl⟩
  have hβ1N : β1 ∈ vertexStar G H K φ c₂ :=
    ⟨lastTrackEdge OT hOT2, lastTrackEdge_mem hOT.isTrackList hOT2,
      ⟨lastTrackEdge_mem hOT.isTrackList hOT2, lastTrackEdge_contains hOT hOT2⟩, rfl⟩
  have hβ2N : β2 ∈ vertexStar G H K φ c₂ :=
    ⟨lastTrackEdge B hB2, lastTrackEdge_mem hfrom.isTrackList hB2,
      ⟨lastTrackEdge_mem hfrom.isTrackList hB2, lastTrackEdge_contains hfrom hB2⟩, rfl⟩
  have hSne : S ≠ [] := hSpath.isPathList.ne_nil
  have hβ0ll : β0 = ll := by
    have h1 : (trackRung φ LT hLT.isTrackList).getLast? = some β0 := hq1'.getLast?_eq
    rw [hsplit, List.getLast?_append_of_ne_nil _ hSne, hSpath.getLast?_eq] at h1
    exact (Option.some_injective _ h1).symm
  have hβ0Rt : β0 ∉ Rt := hSRt β0 (hβ0ll ▸ hllS)
  have hoffRt : ∀ ww ∈ vertexStar G H K φ c₁, ww ≠ r → ww ∉ Rt := by
    intro ww hw hwr hcon
    have hmem : ww ∈ vertexStar G H K φ c₁ ∩ {q : V | q ∈ Rt} := ⟨hw, hcon⟩
    rw [hr] at hmem
    exact hwr hmem
  have hpR' : p ∈ R' := (isPathFrom_ends_mem hR').1
  have hpx : G.Adj p x :=
    (hbdry p hpR' x (nset_subset_K G H K φ c₁ hx.1) (hoffRt x hx.1 hx.2)).mpr (Or.inl ⟨rfl, hx⟩)
  have hpz : G.Adj p (firstRungVertex φ B hfrom.isTrackList hB2) :=
    (hbdry p hpR' _ (nset_subset_K G H K φ c₁ hz.1) (hoffRt _ hz.1 hz.2)).mpr (Or.inl ⟨rfl, hz⟩)
  have hdisjR'S : ∀ q ∈ R', q ∉ S := fun q hq hqS => hSRt q hqS (hdisj q hq (hSK q hqS))
  have hcrossR'S : ∀ a ∈ R', ∀ vv ∈ S, (G.Adj a vv ↔ (a = s₂ ∧ vv = m₁)) := by
    intro a ha vv hv
    rw [hbdry a ha vv (hSK vv hv) (hSRt vv hv)]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact absurd h2.1 (hSNc₁ vv hv)
      · exact ⟨h1, (hSNb₂ vv hv).mp h2.1⟩
    · rintro ⟨h1, h2⟩
      exact Or.inr ⟨h1, (hSNb₂ vv hv).mpr h2, by rw [h2]; exact hm₁r₂⟩
  have hP₁'path : IsPathFrom G (R' ++ S) p β0 := by
    rw [hβ0ll]
    exact glue_path hR' hSpath hdisjR'S hcrossR'S
  obtain ⟨hP₁'even, hP₁'len⟩ :=
    swapped_path_even_and_two_le ht2 ht hRt hRtset hR'.isPathList hpar hLT hP₁even hsplit hSne
  have hSsub : ∀ a ∈ S, a ∈ trackRung φ LT hLT.isTrackList := fun a ha =>
    hsplit ▸ List.mem_append_right _ ha
  have hpne : ∀ ww : V, ww ∈ K → p ≠ ww := fun ww hw hc => hpK (hc ▸ hw)
  have hβ0K : β0 ∈ K := nset_subset_K G H K φ c₂ hβ0N
  have hnotβ0 : ∀ a ∈ R', a ≠ β0 := fun a ha hc => hβ0Rt (hc ▸ hdisj a ha (hc ▸ hβ0K))
  have hnewE12 := swapped_path_cross_adj_iff hOT.isTrackList hpK hbdry hrmem.2 hSRt hSK hSsub
    hnotβ0 E12 hx.2 hP₂Rt hP₂Nb₂ hP₂Nc₁
  have hnewE13 := swapped_path_cross_adj_iff hfrom.isTrackList hpK hbdry hrmem.2 hSRt hSK hSsub
    hnotβ0 E13 hz.2 hP₃Rt hP₃Nb₂ hP₃Nc₁
  refine ⟨![β0, β1, β2], trackRung φ LT hLT.isTrackList, trackRung φ OT hOT.isTrackList,
    trackRung φ B hfrom.isTrackList, R' ++ S, hβ0N, hβ1N, hβ2N, ?_, ?_, ?_,
    ⟨hA, hBt, hAB, hq1, hq2, hq3, e12, e13, e23⟩, hP₁even, hP₂even, hP₃even, hP₁len, hP₂len,
    hP₃len, hP₁'even, hP₁'len, by simpa using hq1', by simpa using hP₁'path, ?_⟩
  · simpa using (hBt 0 1 (by decide)).ne
  · simpa using (hBt 0 2 (by decide)).ne
  · simpa using (hBt 1 2 (by decide)).ne
  · refine formPrism_of_data hpx hpz (by simpa using hA 1 2 (by decide))
      (by simpa using hBt 0 1 (by decide)) (by simpa using hBt 0 2 (by decide))
      (by simpa using hBt 1 2 (by decide)) (hpne β0 hβ0K)
      (hpne β1 (nset_subset_K G H K φ c₂ hβ1N)) (hpne β2 (nset_subset_K G H K φ c₂ hβ2N))
      (by simpa using hAB 1 0) (by simpa using hAB 1 1) (by simpa using hAB 1 2)
      (by simpa using hAB 2 0) (by simpa using hAB 2 1) (by simpa using hAB 2 2)
      hP₁'path hq2' hq3' hnewE12 hnewE13 (by simpa using e23)

/-- In a bipartite subdivision where `B` is an odd-length track between nonadjacent vertices
`c₁` and `c₂`, every track between `c₁` and `c₂` yields an even-length rung of length at least 2. -/
private theorem trackRung_even_and_two_le_of_bipartite {V U W : Type*}
    {G : SimpleGraph V} {J : SimpleGraph U} {H : SimpleGraph W} {K : Set V}
    {φ : H.lineGraph ≃g SimpleGraph.induce K G} (happ : IsAppearance G J H K)
    {B LT OT : List W} {c₁ c₂ : W} (hfrom : IsTrackFrom H B c₁ c₂) (hodd : Odd (trackLength B))
    (hlen : 3 ≤ trackLength B) (hcnadj : ¬H.Adj c₁ c₂)
    (hLT : IsTrackFrom H LT c₁ c₂) (hOT : IsTrackFrom H OT c₁ c₂) :
    Even (pathLength (trackRung φ LT hLT.isTrackList)) ∧
    Even (pathLength (trackRung φ OT hOT.isTrackList)) ∧
    Even (pathLength (trackRung φ B hfrom.isTrackList)) ∧
    2 ≤ pathLength (trackRung φ LT hLT.isTrackList) ∧
    2 ≤ pathLength (trackRung φ OT hOT.isTrackList) ∧
    2 ≤ pathLength (trackRung φ B hfrom.isTrackList) := by
  obtain ⟨col⟩ := exists_boolColoring_of_isBipartite happ.isBipartiteSubdivision.2
  have hcolne : col c₁ ≠ col c₂ := fun heq =>
    (Nat.not_even_iff_odd.mpr hodd) ((even_trackLength_iff col hfrom).2 heq)
  have hoddOf : ∀ (q : List W), IsTrackFrom H q c₁ c₂ → Odd (trackLength q) := fun q hq =>
    Nat.not_even_iff_odd.mp (fun heven => hcolne ((even_trackLength_iff col hq).1 heven))
  have hLTodd : Odd (trackLength LT) := hoddOf LT hLT
  have hOTodd : Odd (trackLength OT) := hoddOf OT hOT
  have hLT3 := three_le_trackLength_of_odd_of_nonadj hLT hLTodd hcnadj
  have hOT3 := three_le_trackLength_of_odd_of_nonadj hOT hOTodd hcnadj
  have hevenOf : ∀ (q : List W) (hq : IsTrackList H q), Odd (trackLength q) →
      Even (pathLength (trackRung φ q hq)) := by
    intro q hq ⟨k, hk⟩
    exact ⟨k, by rw [trackRung_pathLength]; omega⟩
  refine ⟨hevenOf LT hLT.isTrackList hLTodd, hevenOf OT hOT.isTrackList hOTodd,
    hevenOf B hfrom.isTrackList hodd, ?_, ?_, ?_⟩
  · rw [trackRung_pathLength]; omega
  · rw [trackRung_pathLength]; omega
  · rw [trackRung_pathLength]; omega

/-- Splitting the expanded track `LT` after its initial branch `t` yields a continuation rung `S`
disjoint from `Rt` and `vertexStar c₁` with a unique vertex in `vertexStar b₂`. -/
private theorem split_track_continuation_facts {V U W : Type*} {G : SimpleGraph V}
    {J : SimpleGraph U} {H : SimpleGraph W} {K : Set V}
    {φ : H.lineGraph ≃g SimpleGraph.induce K G} {c₁ c₂ b₂ : W} {t : List W} (ht : IsBranch H t)
    (htf : IsTrackFrom H t c₁ b₂) {Rt : List V} {r₂ : V}
    (hr₂ : vertexStar G H K φ b₂ ∩ {x : V | x ∈ Rt} = {r₂})
    (hRtTr : {y : V | y ∈ Rt} = {y : V | y ∈ trackRung φ t ht.left})
    {ι : U → W} {T : U → U → List W} (hS : SubdivWitness J H ι T)
    {u v w : U} (hvc₂ : ι v = c₂) (huw : J.Adj u w) (hwb₂ : ι w = b₂) (htT : t = T u w)
    (hb₂c₂ : b₂ ≠ c₂) (hc₁b₂ : c₁ ≠ b₂) {Qt restt : List U} (hQt : IsTrackFrom J Qt u v)
    (hQtshape : Qt = u :: w :: restt) {LT : List W} (hLTdef : LT = expandTracks ι T Qt)
    (hLT : IsTrackFrom H LT c₁ c₂) (hQttail : List.IsChain J.Adj (w :: restt)) :
    ∃ (M' : List W) (S : List V) (m₁ ll : V),
      LT = t ++ M' ∧
      trackRung φ LT hLT.isTrackList = trackRung φ t ht.left ++ S ∧
      (∀ ww ∈ S, ww ∉ Rt) ∧ (∀ ww ∈ S, ww ∈ K) ∧
      (∀ ww ∈ S, ww ∉ vertexStar G H K φ c₁) ∧
      IsPathFrom G S m₁ ll ∧ (∀ ww ∈ S, ww ∈ vertexStar G H K φ b₂ ↔ ww = m₁) ∧
      ll ∈ S ∧ m₁ ≠ r₂ := by
  obtain ⟨M, hMdef⟩ : ∃ M : List W, M = expandTracks ι T (w :: restt) := ⟨_, rfl⟩
  have hMtrack : IsTrackFrom H M b₂ c₂ := by
    have hh := expandTracks_isTrackFrom hS (isTrackFrom_tail (hQtshape ▸ hQt))
    rw [hMdef]
    simpa [hwb₂, hvc₂] using hh
  obtain ⟨M', hM'⟩ : ∃ M' : List W, M = b₂ :: M' :=
    ⟨M.tail, (List.cons_head?_tail hMtrack.head?_eq).symm⟩
  have hLTsplit : LT = t ++ M' := by
    rw [hLTdef, hQtshape, expandTracks_cons_cons_full hS u w restt huw hQttail, ← htT,
      ← hMdef, hM']
    simp
  have hMtrack' : IsTrackFrom H (b₂ :: M') b₂ c₂ := hM' ▸ hMtrack
  have hM2 : 2 ≤ (b₂ :: M').length := by
    rcases M'.eq_nil_or_concat with hnil | ⟨l, a, hla⟩
    · exfalso
      apply hb₂c₂
      have hlast := hMtrack'.getLast?_eq
      rw [hnil] at hlast
      simpa using hlast
    · rw [hla]; simp
  have hsplit : trackRung φ LT hLT.isTrackList =
      trackRung φ t ht.1 ++ trackRung φ (b₂ :: M') hMtrack'.isTrackList := by
    rw [trackRung_congr φ hLT.isTrackList (hLTsplit ▸ hLT.isTrackList) hLTsplit]
    exact trackRung_append φ ht.1 hMtrack'.isTrackList _ htf.getLast?_eq
  set S : List V := trackRung φ (b₂ :: M') hMtrack'.isTrackList
  have hdisjtM' : ∀ q ∈ t, q ∉ M' := by
    have hdd := (List.nodup_append.mp (hLTsplit ▸ hLT.nodup)).2.2
    intro q hq hq'
    exact hdd q hq q hq' rfl
  have hMt : ∀ q ∈ (b₂ :: M'), q ∈ t → q = b₂ := by
    intro q hq hqt
    rcases List.mem_cons.mp hq with h | h
    · exact h
    · exact absurd h (hdisjtM' q hqt)
  have hedgeMt : ∀ e ∈ trackEdges (b₂ :: M'), e ∉ trackEdges t := by
    rintro e ⟨i, hi, rfl⟩ hcon
    have e1 := hMt _ (List.getElem_mem _) (mem_of_mem_trackEdges hcon).1
    have e2 := hMt _ (List.getElem_mem _) (mem_of_mem_trackEdges hcon).2
    have heq : (b₂ :: M')[i]'(by omega) = (b₂ :: M')[i + 1]'hi := by rw [e1, e2]
    have := (List.Nodup.getElem_inj_iff hMtrack'.nodup).mp heq
    omega
  have hSRt : ∀ ww ∈ S, ww ∉ Rt := by
    intro ww hww hcon
    have hww' : ww ∈ trackRung φ t ht.1 := (Set.ext_iff.mp hRtTr ww).mp hcon
    exact trackRung_disjoint φ hMtrack'.isTrackList ht.1 hedgeMt ww hww hww'
  have hc₁M : c₁ ∉ (b₂ :: M') := fun hcon =>
    hc₁b₂ (hMt c₁ hcon (List.mem_of_mem_head? htf.head?_eq))
  set m₁ : V := firstRungVertex φ (b₂ :: M') hMtrack'.isTrackList hM2
  set ll : V := lastRungVertex φ (b₂ :: M') hMtrack'.isTrackList hM2
  have hm₁r₂ : m₁ ≠ r₂ := by
    intro hc
    refine hSRt m₁ (firstRungVertex_mem φ hMtrack'.isTrackList hM2) ?_
    rw [hc]
    have hmem : r₂ ∈ vertexStar G H K φ b₂ ∩ {q : V | q ∈ Rt} := by rw [hr₂]; exact rfl
    exact hmem.2
  exact ⟨M', S, m₁, ll, hLTsplit, hsplit, hSRt, trackRung_subset_K φ _ hMtrack'.isTrackList,
    notMem_nset_of_notMem_track φ hMtrack'.isTrackList hc₁M,
    trackRung_isPathFrom_ends φ hMtrack' hM2, mem_nset_trackRung_iff φ hMtrack' hM2,
    lastRungVertex_mem φ hMtrack'.isTrackList hM2, hm₁r₂⟩

/-- The other two prism tracks `OT` and `B` avoid `Rt` and `vertexStar b₂`, and each meets
`vertexStar c₁` only at its first rung vertex. -/
private theorem other_tracks_avoid_replaced_branch {V U W : Type*} [Finite U] [Finite W]
    {G : SimpleGraph V} {J : SimpleGraph U} (hJ : IsKConnected J 3) {H : SimpleGraph W} {K : Set V}
    {φ : H.lineGraph ≃g SimpleGraph.induce K G} (happ : IsAppearance G J H K)
    {B : List W} {hB2 : 2 ≤ B.length} {c₁ c₂ b₂ : W} (hbranch : IsBranch H B)
    (hfrom : IsTrackFrom H B c₁ c₂) {t : List W} (ht2 : 2 ≤ t.length) (ht : IsBranch H t)
    (htf : IsTrackFrom H t c₁ b₂) (hne : trackEdges t ≠ trackEdges B) {Rt : List V}
    {ι : U → W} {T : U → U → List W}
    (htrack : ∀ (u v : U), J.Adj u v → IsTrackFrom H (T u v) (ι u) (ι v))
    (hnew : ∀ (u v : U), J.Adj u v → ∀ w ∈ trackInterior (T u v), w ∉ Set.range ι)
    (hcne : c₁ ≠ c₂) (hRtTr : {y : V | y ∈ Rt} = {y : V | y ∈ trackRung φ t ht.left})
    {u v w : U} (huv : J.Adj u v) (huc₁ : ι u = c₁) (hvc₂ : ι v = c₂) (hBT : B = T u v)
    (huw : J.Adj u w) (hwb₂ : ι w = b₂) (htT : t = T u w) (hb₂c₂ : b₂ ≠ c₂) (hc₁b₂ : c₁ ≠ b₂)
    {LT M' OT : List W} {hOT2 : 2 ≤ OT.length} (hLTsplit : LT = t ++ M')
    (hOT : IsTrackFrom H OT c₁ c₂) (hdLTOT : ∀ q ∈ LT, q ∈ OT → q = c₁ ∨ q = c₂)
    {x : V} (hOTfirst : firstRungVertex φ OT hOT.isTrackList hOT2 = x) :
    (∀ ww ∈ trackRung φ OT hOT.isTrackList, ww ∉ Rt) ∧
    (∀ ww ∈ trackRung φ B hfrom.isTrackList, ww ∉ Rt) ∧
    (∀ ww ∈ trackRung φ OT hOT.isTrackList, ww ∉ vertexStar G H K φ b₂) ∧
    (∀ ww ∈ trackRung φ B hfrom.isTrackList, ww ∉ vertexStar G H K φ b₂) ∧
    (∀ ww ∈ trackRung φ OT hOT.isTrackList, ww ∈ vertexStar G H K φ c₁ ↔ ww = x) ∧
    (∀ ww ∈ trackRung φ B hfrom.isTrackList,
      ww ∈ vertexStar G H K φ c₁ ↔ ww = firstRungVertex φ B hfrom.isTrackList hB2) := by
  have hc₂t : c₂ ∉ t := by
    intro hcon
    rw [htT] at hcon
    have hnotint : c₂ ∉ trackInterior (T u w) := fun hi => hnew u w huw c₂ hi ⟨v, hvc₂⟩
    rcases mem_ends_of_mem
        (htrack u w huw).head?_eq (htrack u w huw).getLast?_eq hcon hnotint with h | h
    · exact hcne (by rw [← huc₁, ← h])
    · exact hb₂c₂ (by rw [← hwb₂, ← h])
  have hb₂B : b₂ ∉ B := by
    intro hcon
    rw [hBT] at hcon
    have hnotint : b₂ ∉ trackInterior (T u v) := fun hi => hnew u v huv b₂ hi ⟨w, hwb₂⟩
    rcases mem_ends_of_mem
        (htrack u v huv).head?_eq (htrack u v huv).getLast?_eq hcon hnotint with h | h
    · exact hc₁b₂ (by rw [← huc₁, ← h])
    · exact hb₂c₂ (by rw [← hvc₂, ← h])
  have hOTt : ∀ q ∈ OT, q ∈ t → q = c₁ := by
    intro q h1 h2
    rcases hdLTOT q (hLTsplit ▸ List.mem_append_left _ h2) h1 with h | h
    · exact h
    · exact absurd (h ▸ h2) hc₂t
  have hb₂OT : b₂ ∉ OT := fun hcon =>
    hc₁b₂ (hOTt b₂ hcon (List.mem_of_mem_getLast? htf.getLast?_eq)).symm
  have hedgeOTt : ∀ e ∈ trackEdges OT, e ∉ trackEdges t := by
    rintro e ⟨i, hi, rfl⟩ hcon
    have e1 := hOTt _ (List.getElem_mem _) (mem_of_mem_trackEdges hcon).1
    have e2 := hOTt _ (List.getElem_mem _) (mem_of_mem_trackEdges hcon).2
    have heq : OT[i]'(by omega) = OT[i + 1]'hi := by rw [e1, e2]
    have := (List.Nodup.getElem_inj_iff hOT.nodup).mp heq
    omega
  have hedgeBt : ∀ e ∈ trackEdges B, e ∉ trackEdges t := fun e he hcon =>
    trackEdges_disjoint_of_ne hJ happ.isBipartiteSubdivision.1 hbranch hB2 ht ht2 hne e hcon he
  have hnotRt : ∀ (q : List W) (hq : IsTrackList H q),
      (∀ e ∈ trackEdges q, e ∉ trackEdges t) → ∀ ww ∈ trackRung φ q hq, ww ∉ Rt := by
    intro q hq hqd ww hww hcon
    have hww' : ww ∈ trackRung φ t ht.1 := (Set.ext_iff.mp hRtTr ww).mp hcon
    exact trackRung_disjoint φ hq ht.1 hqd ww hww hww'
  refine ⟨hnotRt OT hOT.isTrackList hedgeOTt, hnotRt B hfrom.isTrackList hedgeBt,
    notMem_nset_of_notMem_track φ hOT.isTrackList hb₂OT,
    notMem_nset_of_notMem_track φ hfrom.isTrackList hb₂B, ?_,
    mem_nset_trackRung_iff φ hfrom hB2⟩
  intro ww hww
  rw [mem_nset_trackRung_iff φ hOT hOT2 ww hww, hOTfirst]

/-- The middle step: from the three tracks of `H` and their prism, split the first track at `b₂`,
build the continuation `S`, and check that the other two tracks avoid the replaced branch. -/
private theorem prism_pair_of_three_tracks {V U W : Type*} [Finite U] [Finite W]
    {G : SimpleGraph V} {J : SimpleGraph U} (hJ : IsKConnected J 3) {H : SimpleGraph W} {K : Set V}
    {φ : H.lineGraph ≃g SimpleGraph.induce K G} (happ : IsAppearance G J H K) {B : List W}
    {hB2 : 2 ≤ B.length} {c₁ c₂ : W} (hbranch : IsBranch H B) (hfrom : IsTrackFrom H B c₁ c₂)
    (hodd : Odd (trackLength B)) (hlen : 3 ≤ trackLength B) {t : List W} (ht2 : 2 ≤ t.length)
    {b₂ : W} (ht : IsBranch H t) (htf : IsTrackFrom H t c₁ b₂) (hne : trackEdges t ≠ trackEdges B)
    {Rt : List V} (hRt : IsPathList G Rt) (hRtset : {x : V | x ∈ Rt} = rungSet G H K φ t) {r r₂ : V}
    (hr : vertexStar G H K φ c₁ ∩ {x : V | x ∈ Rt} = {r})
    (hr₂ : vertexStar G H K φ b₂ ∩ {x : V | x ∈ Rt} = {r₂}) {R' : List V} {p s₂ : V}
    (hR' : IsPathFrom G R' p s₂) (hpK : p ∉ K) (hdisj : ∀ x ∈ R', x ∈ K → x ∈ Rt)
    (hbdry : ∀ x ∈ R', ∀ y ∈ K, y ∉ Rt → (G.Adj x y ↔ x = p ∧ y ∈ vertexStar G H K φ c₁ \ {r} ∨ x
        = s₂ ∧
      y ∈ vertexStar G H K φ b₂ \ {r₂})) (hpar : Even (pathLength R') ↔ Even (pathLength Rt))
          {x : V}
    (hx : x ∈ vertexStar G H K φ c₁ \ {r})
    (hz : firstRungVertex φ B (IsTrackFrom.isTrackList hfrom) hB2 ∈ vertexStar G H K φ c₁ \ {r})
    {ι : U → W} {T : U → U → List W}
    (htrack : ∀ (u v : U), J.Adj u v → IsTrackFrom H (T u v) (ι u) (ι v))
    (hnew : ∀ (u v : U), J.Adj u v → ∀ w ∈ trackInterior (T u v), w ∉ Set.range ι)
    (hS : SubdivWitness J H ι T) (hcne : c₁ ≠ c₂) (hcnadj : ¬H.Adj c₁ c₂)
    (hrmem : r ∈ vertexStar G H K φ c₁ ∩ {y : V | y ∈ Rt})
    (hRtTr : {y : V | y ∈ Rt} = {y : V | y ∈ trackRung φ t ht.left}) {u v : U} (huv : J.Adj u v)
    (huc₁ : ι u = c₁) (hvc₂ : ι v = c₂) (hBT : B = T u v) {w : U} (huw : J.Adj u w)
    (hwb₂ : ι w = b₂) (htT : t = T u w) (hb₂c₂ : b₂ ≠ c₂) (hc₁b₂ : c₁ ≠ b₂) {Qt : List U}
    (hQt : IsTrackFrom J Qt u v) {restt : List U} (hQtshape : Qt = u :: w :: restt) {LT : List W}
    {hLT2 : 2 ≤ LT.length} (hLTdef : LT = expandTracks ι T Qt) {OT : List W} {hOT2 : 2 ≤ OT.length}
    (hLT : IsTrackFrom H LT c₁ c₂) (hOT : IsTrackFrom H OT c₁ c₂)
    (hdLTOT : ∀ q ∈ LT, q ∈ OT → q = c₁ ∨ q = c₂) (hQttail : List.IsChain J.Adj (w :: restt))
    (hOTfirst : firstRungVertex φ OT (IsTrackFrom.isTrackList hOT) hOT2 = x)
    (hform : FormPrism G ![r, x,
      firstRungVertex φ B (IsTrackFrom.isTrackList hfrom) hB2] ![lastRungVertex φ LT
      (IsTrackFrom.isTrackList hLT) hLT2,
      lastRungVertex φ OT (IsTrackFrom.isTrackList hOT) hOT2,
      lastRungVertex φ B (IsTrackFrom.isTrackList hfrom) hB2] (trackRung φ LT
      (IsTrackFrom.isTrackList hLT)) (trackRung φ OT (IsTrackFrom.isTrackList hOT)) (trackRung φ B
      (IsTrackFrom.isTrackList hfrom))) :
    ∃ (bb : Fin 3 → V) (P₁ : List V) (P₂ : List V) (P₃ : List V) (P₁' : List V),
      bb 0 ∈ vertexStar G H K φ c₂ ∧ bb 1 ∈ vertexStar G H K φ c₂ ∧ bb 2 ∈ vertexStar G H K φ c₂ ∧
          bb 0 ≠ bb 1 ∧
      bb 0 ≠ bb 2 ∧ bb 1 ≠ bb 2 ∧ FormPrism G ![r, x,
      firstRungVertex φ B (IsTrackFrom.isTrackList hfrom) hB2] bb P₁ P₂ P₃ ∧
      Even (pathLength P₁) ∧ Even (pathLength P₂) ∧ Even (pathLength P₃) ∧ 2 ≤ pathLength P₁ ∧
      2 ≤ pathLength P₂ ∧ 2 ≤ pathLength P₃ ∧ Even (pathLength P₁') ∧
      2 ≤ pathLength P₁' ∧ IsPathFrom G P₁ r (bb 0) ∧ IsPathFrom G P₁' p (bb 0) ∧
      FormPrism G ![p, x,
      firstRungVertex φ B (IsTrackFrom.isTrackList hfrom) hB2] bb P₁' P₂ P₃ := by
  obtain ⟨hP₁even, hP₂even, hP₃even, hP₁len, hP₂len, hP₃len⟩ :=
    trackRung_even_and_two_le_of_bipartite happ hfrom hodd hlen hcnadj hLT hOT
  obtain ⟨M', S, m₁, ll, hLTsplit, hsplit, hSRt, hSK, hSNc₁, hSpath, hSNb₂, hllS, hm₁r₂⟩ :=
    split_track_continuation_facts ht htf hr₂ hRtTr hS hvc₂ huw hwb₂ htT hb₂c₂ hc₁b₂
      hQt hQtshape hLTdef hLT hQttail
  obtain ⟨hP₂Rt, hP₃Rt, hP₂Nb₂, hP₃Nb₂, hP₂Nc₁, hP₃Nc₁⟩ :=
    other_tracks_avoid_replaced_branch hJ happ hbranch hfrom ht2 ht htf hne htrack hnew
      hcne hRtTr huv huc₁ hvc₂ hBT huw hwb₂ htT hb₂c₂ hc₁b₂ hLTsplit hOT hdLTOT hOTfirst
  exact prism_pair_of_tracks hfrom ht2 ht hRt hRtset hr hR' hpK hdisj hbdry hpar hx hz hrmem hLT hOT
    hform hP₁even hP₂even hP₃even hP₁len hP₂len hP₃len hsplit hSRt hSK hSNc₁ hSpath hSNb₂ hllS hm₁r₂
    hP₂Rt hP₃Rt hP₂Nb₂ hP₃Nb₂ hP₂Nc₁ hP₃Nc₁

/-- Every branch of `H` between two branch vertices equals the subdivision track `T a b` of a
unique oriented edge `a b` of `J`. -/
private theorem exists_subdiv_edge_of_branch {U W : Type*} [Finite W] {J : SimpleGraph U}
    {H : SimpleGraph W} {ι : U → W} {T : U → U → List W} (hι : Function.Injective ι)
    (htrack : ∀ (u v : U), J.Adj u v → IsTrackFrom H (T u v) (ι u) (ι v))
    (hlenT : ∀ (u v : U), J.Adj u v → 1 ≤ trackLength (T u v))
    (hrev : ∀ (u v : U), J.Adj u v → T v u = (T u v).reverse)
    (hdisjT : ∀ (u₁ v₁ u₂ v₂ : U), J.Adj u₁ v₁ → J.Adj u₂ v₂ → s(u₁, v₁) ≠ s(u₂, v₂) →
      ∀ w ∈ trackInterior (T u₁ v₁), w ∉ T u₂ v₂)
    (hnew : ∀ (u v : U), J.Adj u v → ∀ w ∈ trackInterior (T u v), w ∉ Set.range ι)
    (hcover : ∀ w : W, (∃ u, w = ι u) ∨ ∃ u v : U, J.Adj u v ∧ w ∈ trackInterior (T u v))
    (hedges : H.edgeSet = ⋃ (u : U) (v : U) (_ : J.Adj u v), trackEdges (T u v))
    (hdeg : ∀ a : U, 3 ≤ (J.neighborSet a).ncard) {P : List W} {x y : W}
    (hP : IsBranch H P) (hP2 : 2 ≤ P.length) (hPf : IsTrackFrom H P x y)
    (hx : x ∈ branchVertices H) (hy : y ∈ branchVertices H) :
    ∃ a b : U, J.Adj a b ∧ ι a = x ∧ ι b = y ∧ P = T a b := by
  obtain ⟨u₀, v₀, hu₀v₀, hPedges, hends⟩ :=
    exists_trackEdges_eq_and_ends hι htrack hlenT hrev hdisjT hnew hcover hedges hdeg hP hP2 hPf
      hx hy
  rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hTfrom : IsTrackFrom H (T u₀ v₀) x y := by simpa [h1, h2] using htrack u₀ v₀ hu₀v₀
    exact ⟨u₀, v₀, hu₀v₀, h1.symm, h2.symm, eq_of_trackEdges_subset_of_nodup hPf.nodup
      hTfrom.nodup hPf.head?_eq hTfrom.head?_eq hPf.getLast?_eq hTfrom.getLast?_eq
      (by rw [hPedges])⟩
  · have hTfrom : IsTrackFrom H (T v₀ u₀) x y := by simpa [h1, h2] using htrack v₀ u₀ hu₀v₀.symm
    have hPedges' : trackEdges P = trackEdges (T v₀ u₀) := by
      rw [hrev u₀ v₀ hu₀v₀, trackEdges_reverse]; exact hPedges
    exact ⟨v₀, u₀, hu₀v₀.symm, h1.symm, h2.symm, eq_of_trackEdges_subset_of_nodup hPf.nodup
      hTfrom.nodup hPf.head?_eq hTfrom.head?_eq hPf.getLast?_eq hTfrom.getLast?_eq
      (by rw [hPedges'])⟩

/-- Given three distinct edges of `J` leaving `u`, expand the resulting three internally disjoint
`u`-`v` tracks of `J` into a prism in `G` whose triangle at `c₁` is `![r, x, firstRungVertex B]`. -/
private theorem three_tracks_prism_from_J_edges {V U W : Type*} [Finite U]
    {G : SimpleGraph V} {J : SimpleGraph U} (hJ : IsKConnected J 3) {H : SimpleGraph W} {K : Set V}
    {φ : H.lineGraph ≃g G.induce K} {B : List W} {c₁ c₂ : W} (hfrom : IsTrackFrom H B c₁ c₂)
    (hB2 : 2 ≤ B.length) {t : List W} {b₂ : W} (ht : IsBranch H t) (ht2 : 2 ≤ t.length)
    (htf : IsTrackFrom H t c₁ b₂) {r x : V} (hrfirst : firstRungVertex φ t ht.1 ht2 = r)
    {ι : U → W} {T : U → U → List W} (hS : SubdivWitness J H ι T)
    (hcne : c₁ ≠ c₂) (hcnadj : ¬H.Adj c₁ c₂) {u v w y : U} (huv : J.Adj u v)
    (huc₁ : ι u = c₁) (hvc₂ : ι v = c₂) (hBT : B = T u v) (huw : J.Adj u w) (htT : t = T u w)
    (huy : J.Adj u y) (hwv : w ≠ v) (hyv : y ≠ v) (hyw : y ≠ w)
    {e₀ : Sym2 W} (he₀E : e₀ ∈ H.edgeSet) (he₀c₁ : c₁ ∈ e₀)
    (hxeq : x = (φ ⟨e₀, he₀E⟩ : V)) (he₀T : e₀ ∈ trackEdges (T u y)) :
    ∃ (Qt restt : List U) (LT OT : List W) (hLT2 : 2 ≤ LT.length) (hOT2 : 2 ≤ OT.length)
      (hLT : IsTrackFrom H LT c₁ c₂) (hOT : IsTrackFrom H OT c₁ c₂),
      IsTrackFrom J Qt u v ∧ Qt = u :: w :: restt ∧ LT = expandTracks ι T Qt ∧
      (∀ q ∈ LT, q ∈ OT → q = c₁ ∨ q = c₂) ∧ List.IsChain J.Adj (w :: restt) ∧
      firstRungVertex φ OT hOT.isTrackList hOT2 = x ∧
      FormPrism G ![r, x, firstRungVertex φ B hfrom.isTrackList hB2]
        ![lastRungVertex φ LT hLT.isTrackList hLT2, lastRungVertex φ OT hOT.isTrackList hOT2,
          lastRungVertex φ B hfrom.isTrackList hB2]
        (trackRung φ LT hLT.isTrackList) (trackRung φ OT hOT.isTrackList)
        (trackRung φ B hfrom.isTrackList) := by
  have hew : s(u, w) ≠ s(u, v) := fun hc => hwv (Sym2.congr_right.mp hc)
  have hey : s(u, y) ≠ s(u, v) := fun hc => hyv (Sym2.congr_right.mp hc)
  have hewy : s(u, w) ≠ s(u, y) := fun hc => hyw (Sym2.congr_right.mp hc).symm
  obtain ⟨-, Qt, Qo, -, hQt, hQo, -, -, hdto, -, hfirstt, hfirsto⟩ :=
    exists_three_tracks_of_adj J hJ u v huv (s(u, w)) (s(u, y))
      huw huy (by simp) (by simp) hew hey hewy
  obtain ⟨w₁, restt, hQtshape, hw₁⟩ := hfirstt
  obtain ⟨y₁, resto, hQoshape, hy₁⟩ := hfirsto
  rw [Sym2.congr_right.mp hw₁] at hQtshape
  rw [Sym2.congr_right.mp hy₁] at hQoshape
  have hQt2 : 2 ≤ Qt.length := by rw [hQtshape]; simp
  have hQo2 : 2 ≤ Qo.length := by rw [hQoshape]; simp
  have havoidt : s(u, v) ∉ trackEdges Qt := by
    intro he
    have heq := edge_eq_firstTrackEdge hQt hQt2 he (by simp)
    have hfst : firstTrackEdge Qt hQt2 = s(u, w) := by simp [firstTrackEdge, hQtshape]
    exact hwv (Sym2.congr_right.mp (heq.trans hfst)).symm
  have havoido : s(u, v) ∉ trackEdges Qo := by
    intro he
    have heq := edge_eq_firstTrackEdge hQo hQo2 he (by simp)
    have hfst : firstTrackEdge Qo hQo2 = s(u, y) := by simp [firstTrackEdge, hQoshape]
    exact hyv (Sym2.congr_right.mp (heq.trans hfst)).symm
  have hQtchain : List.IsChain J.Adj Qt := List.isChain_iff_getElem.mpr hQt.adj
  have hQochain : List.IsChain J.Adj Qo := List.isChain_iff_getElem.mpr hQo.adj
  set LT : List W := expandTracks ι T Qt with hLTdef
  set OT : List W := expandTracks ι T Qo with hOTdef
  have hLT : IsTrackFrom H LT c₁ c₂ := by
    simpa [hLTdef, huc₁, hvc₂] using expandTracks_isTrackFrom hS hQt
  have hOT : IsTrackFrom H OT c₁ c₂ := by
    simpa [hOTdef, huc₁, hvc₂] using expandTracks_isTrackFrom hS hQo
  have hLT2 : 2 ≤ LT.length := two_le_expandTracks_length hS hQtchain hQt2
  have hOT2 : 2 ≤ OT.length := two_le_expandTracks_length hS hQochain hQo2
  have hbase : IsTrackFrom J [u, v] u v := by
    refine ⟨⟨by simp, by simp [huv.ne], ?_⟩, rfl, rfl⟩
    intro i hi
    have hi0 : i = 0 := by simp only [List.length_cons, List.length_nil] at hi; omega
    subst hi0
    simpa using huv
  have hExpandBase : expandTracks ι T [u, v] = B := by
    have hEq := expandTracks_cons_cons_full hS u v [] huv (by simp)
    have hEq' : expandTracks ι T [u, v] = T u v := by simpa using hEq
    exact hEq'.trans hBT.symm
  have htrivt : ∀ q ∈ [u, v], q ∈ Qt → q = u ∨ q = v := by intro q hq _; simpa using hq
  have htrivo : ∀ q ∈ [u, v], q ∈ Qo → q = u ∨ q = v := by intro q hq _; simpa using hq
  have hdLTB : ∀ q ∈ LT, q ∈ B → q = c₁ ∨ q = c₂ := fun q h1 h2 => by
    simpa [huc₁, hvc₂] using expandTracks_meet_only_ends hS hbase hQt htrivt (Or.inr havoidt) q
      (hExpandBase.symm ▸ h2) h1
  have hdOTB : ∀ q ∈ OT, q ∈ B → q = c₁ ∨ q = c₂ := fun q h1 h2 => by
    simpa [huc₁, hvc₂] using expandTracks_meet_only_ends hS hbase hQo htrivo (Or.inr havoido) q
      (hExpandBase.symm ▸ h2) h1
  have hdLTOT : ∀ q ∈ LT, q ∈ OT → q = c₁ ∨ q = c₂ := fun q h1 h2 => by
    simpa [huc₁, hvc₂] using expandTracks_meet_only_ends hS hQt hQo hdto (Or.inl havoidt) q h1 h2
  have hQttail : List.IsChain J.Adj (w :: restt) := by
    rw [hQtshape] at hQtchain; exact hQtchain.tail
  have hQotail : List.IsChain J.Adj (y :: resto) := by
    rw [hQoshape] at hQochain; exact hQochain.tail
  have hfirsttEdge : firstTrackEdge t ht2 ∈ trackEdges LT := by
    rw [hLTdef, hQtshape]
    exact trackEdges_expandTracks_prefix hS huw hQttail
      (by rw [← htT]; exact firstTrackEdge_mem_trackEdges ht2)
  have hLTfirst : firstRungVertex φ LT hLT.isTrackList hLT2 = r := by
    have heq := edge_eq_firstTrackEdge hLT hLT2 hfirsttEdge (firstTrackEdge_contains htf ht2)
    rw [← hrfirst]
    simp only [firstRungVertex]
    exact congrArg (fun q : H.edgeSet => (φ q : V)) (Subtype.ext heq.symm)
  have he₀OT : e₀ ∈ trackEdges OT := by
    rw [hOTdef, hQoshape]
    exact trackEdges_expandTracks_prefix hS huy hQotail he₀T
  have hOTfirst : firstRungVertex φ OT hOT.isTrackList hOT2 = x := by
    have heq := edge_eq_firstTrackEdge hOT hOT2 he₀OT he₀c₁
    rw [hxeq]
    simp only [firstRungVertex]
    exact congrArg (fun q : H.edgeSet => (φ q : V)) (Subtype.ext heq.symm)
  have hform := formPrism_of_three_tracks φ hLT hOT hfrom hLT2 hOT2 hB2 hcne hcnadj
    hdLTOT hdLTB hdOTB
  rw [hLTfirst, hOTfirst] at hform
  exact ⟨Qt, restt, LT, OT, hLT2, hOT2, hLT, hOT, hQt, hQtshape, hLTdef, hdLTOT, hQttail,
    hOTfirst, hform⟩

/-- **The matched prisms of the shared-end case, with the distinguished rung end in the third
slot of the triangle.**  This is the geometric heart; the general statement follows by
exchanging the two non-`r` triangle vertices. -/
theorem shared_end_prism_pair_core {V U W : Type*} [Finite U]
    [Finite W]
    (G : SimpleGraph V) (J : SimpleGraph U) (hJ : IsKConnected J 3)
    (H : SimpleGraph W) (K : Set V) (φ : H.lineGraph ≃g G.induce K)
    (happ : IsAppearance G J H K)
    (B : List W) (c₁ c₂ : W) (hbranch : IsBranch H B) (hfrom : IsTrackFrom H B c₁ c₂)
    (hodd : Odd (trackLength B)) (hlen : 3 ≤ trackLength B)
    (t : List W) (b₂ : W) (ht : IsBranch H t) (htf : IsTrackFrom H t c₁ b₂)
    (hne : trackEdges t ≠ trackEdges B)
    (Rt : List V) (hRt : IsPathList G Rt) (hRtset : {x : V | x ∈ Rt} = rungSet G H K φ t)
    (r r₂ : V)
    (hr : vertexStar G H K φ c₁ ∩ {x : V | x ∈ Rt} = {r})
    (hr₂ : vertexStar G H K φ b₂ ∩ {x : V | x ∈ Rt} = {r₂})
    (R' : List V) (p s₂ : V) (hR' : IsPathFrom G R' p s₂) (hpK : p ∉ K)
    (hdisj : ∀ x ∈ R', x ∈ K → x ∈ Rt)
    (hbdry : ∀ x ∈ R', ∀ y ∈ K, y ∉ Rt →
      (G.Adj x y ↔ (x = p ∧ y ∈ vertexStar G H K φ c₁ \ {r}) ∨
        (x = s₂ ∧ y ∈ vertexStar G H K φ b₂ \ {r₂})))
    (hpar : Even (pathLength R') ↔ Even (pathLength Rt))
    (hB2 : 2 ≤ B.length)
    (x z : V) (hx : x ∈ vertexStar G H K φ c₁ \ {r}) (hz : z ∈ vertexStar G H K φ c₁ \ {r}) (hxz :
        x ≠ z)
    (hanchor : z = firstRungVertex φ B hfrom.isTrackList hB2) :
    ∃ (bb : Fin 3 → V) (P₁ P₂ P₃ P₁' : List V),
      bb 0 ∈ vertexStar G H K φ c₂ ∧ bb 1 ∈ vertexStar G H K φ c₂ ∧ bb 2 ∈ vertexStar G H K φ c₂ ∧
      bb 0 ≠ bb 1 ∧ bb 0 ≠ bb 2 ∧ bb 1 ≠ bb 2 ∧
      FormPrism G ![r, x, z] bb P₁ P₂ P₃ ∧
      Even (pathLength P₁) ∧ Even (pathLength P₂) ∧ Even (pathLength P₃) ∧
      2 ≤ pathLength P₁ ∧ 2 ≤ pathLength P₂ ∧ 2 ≤ pathLength P₃ ∧
      Even (pathLength P₁') ∧ 2 ≤ pathLength P₁' ∧
      IsPathFrom G P₁ r (bb 0) ∧ IsPathFrom G P₁' p (bb 0) ∧
      FormPrism G ![p, x, z] bb P₁' P₂ P₃ := by
  classical
  subst hanchor
  obtain ⟨ι, T, hι, htrack, hlenT, hrev, hdisjT, hnew, hcover, hedges⟩ :=
    happ.isBipartiteSubdivision.1
  have hS : SubdivWitness J H ι T := ⟨hι, htrack, hlenT, hrev, hdisjT, hnew⟩
  have hdeg : ∀ a : U, 3 ≤ (J.neighborSet a).ncard :=
    three_le_degree_of_three_connected J hJ
  obtain ⟨hcne, hc₁branch, hc₂branch, hcnadj⟩ :=
    branchEnds_ne_and_not_adj J hJ H happ.isBipartiteSubdivision.1 B c₁ c₂
      hbranch hfrom (by omega)
  have hrmem : r ∈ vertexStar G H K φ c₁ ∩ {y : V | y ∈ Rt} := by rw [hr]; exact rfl
  have hrRt : r ∈ rungSet G H K φ t := by rw [← hRtset]; exact hrmem.2
  have ht2 : 2 ≤ t.length := by
    obtain ⟨e, -, ⟨i, hi, -⟩, -⟩ := hrRt
    omega
  obtain ⟨-, hb₂branch⟩ :=
    branchEnds_mem_branchVertices J hJ H happ.isBipartiteSubdivision.1
      t c₁ b₂ ht htf (by simp only [trackLength]; omega)
  have hRtTr : {y : V | y ∈ Rt} = {y : V | y ∈ trackRung φ t ht.1} :=
    hRtset.trans (rungSet_eq_trackRung φ t ht.1)
  have hrfirst : firstRungVertex φ t ht.1 ht2 = r := by
    have hmem : firstRungVertex φ t ht.1 ht2 ∈ vertexStar G H K φ c₁ ∩ {y : V | y ∈ Rt} := by
      refine ⟨⟨firstTrackEdge t ht2, firstTrackEdge_mem ht.1 ht2,
        ⟨firstTrackEdge_mem ht.1 ht2, firstTrackEdge_contains htf ht2⟩, rfl⟩, ?_⟩
      rw [hRtTr]
      exact firstRungVertex_mem φ ht.1 ht2
    rw [hr] at hmem
    exact hmem
  obtain ⟨u, v, huv, huc₁, hvc₂, hBT⟩ :=
    exists_subdiv_edge_of_branch hι htrack hlenT hrev hdisjT hnew hcover hedges hdeg
      hbranch hB2 hfrom hc₁branch hc₂branch
  obtain ⟨a, w, haw, hac₁, hwb₂, htTa⟩ :=
    exists_subdiv_edge_of_branch hι htrack hlenT hrev hdisjT hnew hcover hedges hdeg
      ht ht2 htf hc₁branch hb₂branch
  have hau : a = u := hι (by rw [hac₁, huc₁])
  rw [hau] at haw htTa
  have hwv : w ≠ v := fun hc => hne (by rw [htTa, hc, hBT])
  have hb₂c₂ : b₂ ≠ c₂ := by rw [← hwb₂, ← hvc₂]; exact fun hc => hwv (hι hc)
  have hc₁b₂ : c₁ ≠ b₂ := by rw [← huc₁, ← hwb₂]; exact fun hc => haw.ne (hι hc)
  obtain ⟨e₀, he₀E, he₀inc, hxeq⟩ := hx.1
  obtain ⟨y, huy, he₀T⟩ := edge_at_embedded_vertex hS hedges he₀E (huc₁.symm ▸ he₀inc.2)
  have hyv : y ≠ v := by
    intro hc
    subst hc
    have heq := edge_eq_firstTrackEdge hfrom hB2 (hBT ▸ he₀T) he₀inc.2
    exact hxz (by
      rw [hxeq]; simp only [firstRungVertex]
      exact congrArg (fun q : H.edgeSet => (φ q : V)) (Subtype.ext heq))
  have hyw : y ≠ w := by
    intro hc
    subst hc
    have heq := edge_eq_firstTrackEdge htf ht2 (htTa ▸ he₀T) he₀inc.2
    refine hx.2 ?_
    rw [Set.mem_singleton_iff, ← hrfirst, hxeq]
    simp only [firstRungVertex]
    exact congrArg (fun q : H.edgeSet => (φ q : V)) (Subtype.ext heq)
  obtain ⟨Qt, restt, LT, OT, hLT2, hOT2, hLT, hOT, hQt, hQtshape, hLTdef, hdLTOT, hQttail,
    hOTfirst, hform⟩ :=
    three_tracks_prism_from_J_edges hJ hfrom hB2 ht ht2 htf hrfirst hS hcne hcnadj
      huv huc₁ hvc₂ hBT haw htTa huy hwv hyv hyw he₀E he₀inc.2 hxeq he₀T
  exact prism_pair_of_three_tracks hJ happ hbranch hfrom hodd hlen ht2 ht htf hne hRt hRtset hr hr₂
    hR' hpK hdisj hbdry hpar hx hz htrack hnew hS hcne hcnadj hrmem hRtTr huv huc₁ hvc₂ hBT haw hwb₂
    htTa hb₂c₂ hc₁b₂ hQt hQtshape hLTdef hLT hOT hdLTOT hQttail hOTfirst hform

end PaperLib.PerfectGraph
