/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.MajorAttachment.EvenCaseProperties
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.MajorAttachment.MajorAttachmentOutcome
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.MajorAttachment.TriadBranchChoice
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.MajorAttachment.DegreeTwoJunction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.MajorAttachment.HangingTracks
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.MajorAttachment.JunctionCases
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.MajorAttachment.JunctionTriads
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.MajorAttachment.SubdivisionBranchFacts
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.Dictionary.RungEnds
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.BranchEnds
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.Counting
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.TrackParity
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# The steps of the even case

This file proves the main steps of the configuration argument in the even antipath case of the major
attachment theorem. It chooses the configuration with `B₃` as long as possible, finds complete edges
at `b₁` and `b₂` that miss `e₃`, and handles the two ways these edges can sit.

## Main definitions

* `BranchChoiceMaximal`: a branch choice whose third branch is as long as possible

## Main results

* `exists_maximal_branchChoice`: a branch choice with longest third branch exists
* `exists_complete_edges_missing_third_edge`: two complete edges that miss the third edge
* `majorAttachmentOutcome_of_adjacent_far_ends`: the outcome when two far ends are adjacent

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-- The branch `B₃` is as long as possible over all configurations as in `BranchChoice`, that is,
over all choices of `b`, of `e₁` and `e₂`, and of the third edge `e₃` at `b`. -/
def BranchChoiceMaximal {V : Type*} (G : SimpleGraph V) {n : ℕ} (H : SimpleGraph (Fin n))
    (K : Set V) (φ : H.lineGraph ≃g G.induce K) (Y : Set V) (y₁ y₂ : V)
    (B₃ : List (Fin n)) : Prop :=
  ∀ (b' : Fin n) (e₁' e₂' e₃' : Sym2 (Fin n)) (B₁' B₂' B₃' : List (Fin n))
      (b₁' b₂' b₃' : Fin n),
    BranchChoice G H K φ Y y₁ y₂ b' e₁' e₂' e₃' B₁' B₂' B₃' b₁' b₂' b₃' →
      trackLength B₃' ≤ trackLength B₃

/-- There is a configuration as in `BranchChoice` whose third branch is as long as possible. Such a
configuration exists by `exists_branchChoice`, and the length of `B₃` is bounded by the number of
vertices of `H`. -/
theorem exists_maximal_branchChoice
    {V : Type*} [Finite V] (G : SimpleGraph V)
    (m : ℕ) (J : SimpleGraph (Fin m)) (hJ : IsKConnected J 3)
    (n : ℕ) (H : SimpleGraph (Fin n)) (K : Set V)
    (hsub : IsBipartiteSubdivision J H)
    (φ : H.lineGraph ≃g G.induce K)
    (Y : Set V)
    (hnotsat : ¬ SaturatesLineGraph H (completeEdges G H K φ Y))
    (hmin : ∀ Y₁ : Set V, Y₁ ⊂ Y → AnticonnectedSet G Y₁ →
      SaturatesLineGraph H (completeEdges G H K φ Y₁))
    (y₁ y₂ : V) (Q : List V) (hQ : IsAntipathFrom G Q y₁ y₂)
    (hQY : ∀ v : V, v ∈ Q ↔ v ∈ Y) (hy : y₁ ≠ y₂) :
    ∃ (b : Fin n) (e₁ e₂ e₃ : Sym2 (Fin n)) (B₁ B₂ B₃ : List (Fin n)) (b₁ b₂ b₃ : Fin n),
      BranchChoice G H K φ Y y₁ y₂ b e₁ e₂ e₃ B₁ B₂ B₃ b₁ b₂ b₃ ∧
        BranchChoiceMaximal G H K φ Y y₁ y₂ B₃ := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨b₀, e₁₀, e₂₀, e₃₀, B₁₀, B₂₀, B₃₀, b₁₀, b₂₀, b₃₀, hchoice₀⟩ :=
    exists_branchChoice G m J hJ n H K hsub φ Y hnotsat hmin y₁ y₂ Q hQ hQY hy
  have branchChoice_nodup :
      ∀ {b : Fin n} {e₁ e₂ e₃ : Sym2 (Fin n)}
          {B₁ B₂ B₃ : List (Fin n)} {b₁ b₂ b₃ : Fin n},
        BranchChoice G H K φ Y y₁ y₂ b e₁ e₂ e₃ B₁ B₂ B₃ b₁ b₂ b₃ →
          B₃.Nodup := by
    intro b e₁ e₂ e₃ B₁ B₂ B₃ b₁ b₂ b₃ hchoice
    rcases hchoice with
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hB₃, _, _⟩
    exact hB₃.1.2.1
  let P : ℕ → Prop := fun k =>
    ∃ (b : Fin n) (e₁ e₂ e₃ : Sym2 (Fin n))
        (B₁ B₂ B₃ : List (Fin n)) (b₁ b₂ b₃ : Fin n),
      BranchChoice G H K φ Y y₁ y₂ b e₁ e₂ e₃ B₁ B₂ B₃ b₁ b₂ b₃ ∧
        trackLength B₃ = k
  let S : Finset ℕ := (Finset.range (n + 1)).filter P
  have hlength₀ : B₃₀.length ≤ n := by
    simpa using (branchChoice_nodup hchoice₀).length_le_card
  have hmem₀ : trackLength B₃₀ ∈ S := by
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · apply Finset.mem_range.mpr
      unfold trackLength
      omega
    · exact ⟨b₀, e₁₀, e₂₀, e₃₀, B₁₀, B₂₀, B₃₀, b₁₀, b₂₀, b₃₀, hchoice₀, rfl⟩
  have hS : S.Nonempty := ⟨trackLength B₃₀, hmem₀⟩
  have hmaxmem : S.max' hS ∈ S := Finset.max'_mem S hS
  rcases Finset.mem_filter.mp hmaxmem with ⟨_, hmaxP⟩
  rcases hmaxP with
    ⟨b, e₁, e₂, e₃, B₁, B₂, B₃, b₁, b₂, b₃, hchoice, hlength⟩
  refine ⟨b, e₁, e₂, e₃, B₁, B₂, B₃, b₁, b₂, b₃, hchoice, ?_⟩
  intro b' e₁' e₂' e₃' B₁' B₂' B₃' b₁' b₂' b₃' hchoice'
  have hlength' : B₃'.length ≤ n := by
    simpa using (branchChoice_nodup hchoice').length_le_card
  have hmem' : trackLength B₃' ∈ S := by
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · apply Finset.mem_range.mpr
      unfold trackLength
      omega
    · exact ⟨b', e₁', e₂', e₃', B₁', B₂', B₃', b₁', b₂', b₃', hchoice', rfl⟩
  rw [hlength]
  exact Finset.le_max' S (trackLength B₃') hmem'

/-- The last step of `ncard_neighborSet_eq_three`. With a fourth edge `b v` at `b`, the track
`b₃ b₁ b₂ b v` is even, starts with the complete edge `f`, ends with the complete edge `b v`, and
its middle edges are not complete. By `PenultimateIncidence`, a complete edge at `b₂` contains `b₁`
or `b`, which is false. -/
private theorem false_of_fourth_edge_at_b {V : Type*} [Finite V] {G : SimpleGraph V} {n : ℕ}
    {H : SimpleGraph (Fin n)} {K : Set V} {φ : H.lineGraph ≃g SimpleGraph.induce K G} {Y : Set V}
    (hmin : ∀ Y₁ ⊂ Y, AnticonnectedSet G Y₁ → SaturatesLineGraph H (completeEdges G H K φ Y₁))
    {y₁ y₂ : V} {Q : List V} (hQ : IsAntipathFrom G Q y₁ y₂) (hQY : ∀ (v : V), v ∈ Q ↔ v ∈ Y)
    (hy : y₁ ≠ y₂) (h9 : PenultimateIncidence G H K φ Y y₁ y₂) {b : Fin n} {e₂ : Sym2 (Fin n)}
    {b₁ b₂ b₃ : Fin n} {f : Sym2 (Fin n)} (hfX : f ∈ completeEdges G H K φ Y) (hfeq : f = s(b₁, b₃))
    (he₂inc : e₂ ∈ incidentEdges H b) (he₂X₂ : e₂ ∈ extraEdges G H K φ Y y₂)
    (hb₂V : b₂ ∈ branchVertices H) (hbb₁ : b ≠ b₁) (hbb₂ : b ≠ b₂) (hbb₃ : b ≠ b₃) (hb₁b₂ : b₁ ≠ b₂)
    (hb₁b₃ : b₁ ≠ b₃) (hb₂b₃ : b₂ ≠ b₃)
    (hXX₁ : Disjoint (completeEdges G H K φ Y) (extraEdges G H K φ Y y₁))
    (hXX₂ : Disjoint (completeEdges G H K φ Y) (extraEdges G H K φ Y y₂)) {a₁ : Sym2 (Fin n)}
    (ha₁ : a₁ ∈ incidentEdges H b₁ ∧ a₁ ∈ extraEdges G H K φ Y y₁) (he₂eq : e₂ = s(b, b₂))
    (ha₁eq : a₁ = s(b₁, b₂)) {g : Sym2 (Fin n)} (hginc : g ∈ incidentEdges H b)
    (hgX : g ∈ completeEdges G H K φ Y) {v : Fin n} (hgeq : g = s(b, v)) (hbv : b ≠ v)
    (hvb₁ : v ≠ b₁) (hvb₂ : v ≠ b₂) (hvb₃ : v ≠ b₃) :
    False := by
  have := Fintype.ofFinite V
  let P : List (Fin n) := [b₃, b₁, b₂, b, v]
  have hP : IsTrackList H P := by
    refine ⟨by simp [P], ?_, ?_⟩
    · simp only [P, List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
        or_false, not_or]
      exact ⟨⟨hb₁b₃.symm, hb₂b₃.symm, hbb₃.symm, hvb₃.symm⟩,
        ⟨⟨hb₁b₂, hbb₁.symm, hvb₁.symm⟩,
          ⟨⟨hbb₂.symm, hvb₂.symm⟩, ⟨hbv, by simp⟩⟩⟩⟩
    · intro i hi
      have hi' : i ≤ 3 := by simp only [P, List.length_cons, List.length_nil] at hi; omega
      interval_cases i <;> simp only [P, List.getElem_cons_zero, List.getElem_cons_succ]
      · apply H.mem_edgeSet.mp
        rw [Sym2.eq_swap, ← hfeq]
        exact hfX.1
      · apply H.mem_edgeSet.mp
        rw [← ha₁eq]
        exact ha₁.1.1
      · exact (H.mem_edgeSet.mp (he₂eq ▸ he₂inc.1)).symm
      · apply H.mem_edgeSet.mp
        rw [← hgeq]
        exact hginc.1
  have hPfirst :
      s(P[0]'(by simp [P]), P[1]'(by simp [P])) ∈ completeEdges G H K φ Y := by
    simp only [P, List.getElem_cons_zero, List.getElem_cons_succ]
    rw [Sym2.eq_swap, ← hfeq]
    exact hfX
  have hPlast :
      s(P[P.length - 2]'(by simp [P]), P[P.length - 1]'(by simp [P]))
        ∈ completeEdges G H K φ Y := by
    simpa only [P, List.length_cons, List.length_nil, List.getElem_cons_zero,
      List.getElem_cons_succ, hgeq] using hgX
  have hPint : ∀ i : ℕ, 1 ≤ i → ∀ _hi : i + 2 < P.length,
      s(P[i]'(by omega), P[i + 1]'(by omega)) ∉ completeEdges G H K φ Y := by
    intro i hi hi2
    have hi' : i ≤ 2 := by simp only [P, List.length_cons, List.length_nil] at hi2; omega
    interval_cases i
    · simp only [P, List.getElem_cons_zero, List.getElem_cons_succ]
      rw [← ha₁eq]
      exact Set.disjoint_right.mp hXX₁ ha₁.2
    · simp only [P, List.getElem_cons_zero, List.getElem_cons_succ]
      rw [Sym2.eq_swap, ← he₂eq]
      exact Set.disjoint_right.mp hXX₂ he₂X₂
  obtain ⟨x, hxinc, hxX⟩ :=
    exists_complete_incident G n H K φ Y hmin y₁ y₂ Q hQ hQY hy b₂ hb₂V
  have hxb₁ : b₁ ∉ x := by
    intro hxb₁
    have hxeq : x = s(b₁, b₂) :=
      eq_sym2_of_mem_mem hb₁b₂ hxb₁
          hxinc.2
    exact (Set.disjoint_left.mp hXX₁ hxX) (by rw [hxeq, ← ha₁eq]; exact ha₁.2)
  have hxb : b ∉ x := by
    intro hxb
    have hxeq : x = s(b, b₂) :=
      eq_sym2_of_mem_mem hbb₂ hxb hxinc.2
    exact (Set.disjoint_left.mp hXX₂ hxX) (by rw [hxeq, ← he₂eq]; exact he₂X₂)
  have hpen := h9 Y (Or.inl rfl) P hP (by simp [P]) (by
    refine ⟨2, ?_⟩
    simp only [trackLength, List.length_cons, List.length_nil, zero_add, Nat.reduceAdd,
        Nat.add_one_sub_one, P])
    hPfirst hPlast hPint x hxX
  rcases hpen with hpen | hpen
  · exact hxb₁ (by simpa [P] using hpen)
  · exact hxb (by simpa [P] using hpen)

/-- The branch-vertex `b` has exactly three neighbours in `H`. -/
private theorem ncard_neighborSet_eq_three {V : Type*} [Finite V] {G : SimpleGraph V} {m : ℕ}
    {J : SimpleGraph (Fin m)} (hJ : IsKConnected J 3) {n : ℕ} {H : SimpleGraph (Fin n)} {K : Set V}
    (hsub : IsBipartiteSubdivision J H) {φ : H.lineGraph ≃g SimpleGraph.induce K G} {Y : Set V}
    (hmin : ∀ Y₁ ⊂ Y, AnticonnectedSet G Y₁ → SaturatesLineGraph H (completeEdges G H K φ Y₁))
    {y₁ y₂ : V} {Q : List V} (hQ : IsAntipathFrom G Q y₁ y₂) (hQY : ∀ (v : V), v ∈ Q ↔ v ∈ Y)
    (hy : y₁ ≠ y₂) (h9 : PenultimateIncidence G H K φ Y y₁ y₂) {b : Fin n} {e₁ e₂ e₃ : Sym2 (Fin n)}
    {B₁ : List (Fin n)} {b₁ b₂ b₃ : Fin n} {f : Sym2 (Fin n)} (hfX : f ∈ completeEdges G H K φ Y)
    (hfeq : f = s(b₁, b₃)) (he₃eq : e₃ = s(b, b₃)) (hB₁long : 2 ≤ trackLength B₁)
    (hbV : b ∈ branchVertices H) (he₁inc : e₁ ∈ incidentEdges H b)
    (he₁X₁ : e₁ ∈ extraEdges G H K φ Y y₁) (he₂inc : e₂ ∈ incidentEdges H b)
    (he₂X₂ : e₂ ∈ extraEdges G H K φ Y y₂) (hB₁ : IsBranch H B₁) (hfrom₁ : IsTrackFrom H B₁ b b₁)
    (hb₂V : b₂ ∈ branchVertices H) (hbb₁ : b ≠ b₁) (hbb₂ : b ≠ b₂) (hbb₃ : b ≠ b₃) (hb₁b₂ : b₁ ≠ b₂)
    (hb₁b₃ : b₁ ≠ b₃) (hb₂b₃ : b₂ ≠ b₃)
    (hXX₁ : Disjoint (completeEdges G H K φ Y) (extraEdges G H K φ Y y₁))
    (hXX₂ : Disjoint (completeEdges G H K φ Y) (extraEdges G H K φ Y y₂))
    (hX₁X₂ : Disjoint (extraEdges G H K φ Y y₁) (extraEdges G H K φ Y y₂))
    (hsat₁ : SaturatesLineGraph H (completeEdges G H K φ Y ∪ extraEdges G H K φ Y y₁))
    (hsat₂ : SaturatesLineGraph H (completeEdges G H K φ Y ∪ extraEdges G H K φ Y y₂))
    {a₁ : Sym2 (Fin n)} (ha₁ : a₁ ∈ incidentEdges H b₁ ∧ a₁ ∈ extraEdges G H K φ Y y₁)
    (he₂eq : e₂ = s(b, b₂)) (ha₁eq : a₁ = s(b₁, b₂)) :
    (H.neighborSet b).ncard = 3 := by
  have := Fintype.ofFinite V
  by_contra hne3
  have hdeg4 : 4 ≤ (incidentEdges H b).ncard := by
    rw [incidentEdges_ncard]
    exact lt_of_le_of_ne (mem_branchVertices_iff.mp hbV) (Ne.symm hne3)
  have hnsub : ¬ incidentEdges H b ⊆ ({e₁, e₂, e₃} : Set (Sym2 (Fin n))) := by
    intro hs
    have hle := Set.ncard_le_ncard hs (Set.toFinite _)
    have hthree : ({e₁, e₂, e₃} : Set (Sym2 (Fin n))).ncard ≤ 3 := by
      have htwo := Set.ncard_insert_le e₂ ({e₃} : Set (Sym2 (Fin n)))
      calc
        ({e₁, e₂, e₃} : Set (Sym2 (Fin n))).ncard
            ≤ ({e₂, e₃} : Set (Sym2 (Fin n))).ncard + 1 := Set.ncard_insert_le _ _
        _ ≤ ({e₃} : Set (Sym2 (Fin n))).ncard + 1 + 1 := by omega
        _ = 3 := by simp
    omega
  obtain ⟨g, hginc, hgnot⟩ := Set.not_subset.mp hnsub
  have hgne₁ : g ≠ e₁ := fun h => hgnot (by simp [h])
  have hgne₂ : g ≠ e₂ := fun h => hgnot (by simp [h])
  have hgne₃ : g ≠ e₃ := fun h => hgnot (by simp [h])
  have hgX : g ∈ completeEdges G H K φ Y :=
    other_incident_is_complete φ Y y₁ y₂ hbV he₁inc he₁X₁ he₂inc he₂X₂
      hginc hgne₁ hgne₂ hXX₁ hXX₂ hX₁X₂ hsat₁ hsat₂
  obtain ⟨v, hgeq⟩ := Sym2.mem_iff_exists.mp hginc.2
  have hbv : b ≠ v := by
    have hadj : H.Adj b v := by
      apply H.mem_edgeSet.mp
      rw [← hgeq]
      exact hginc.1
    exact hadj.ne
  have hvb₁ : v ≠ b₁ := by
    intro hv
    have hadj : H.Adj b b₁ := by
      apply H.mem_edgeSet.mp
      have hgE : s(b, v) ∈ H.edgeSet := by rw [← hgeq]; exact hginc.1
      simpa [hv] using hgE
    exact (branchEnds_ne_and_not_adj
      J hJ H hsub.1 B₁ b b₁ hB₁ hfrom₁ hB₁long).2.2.2 hadj
  have hvb₂ : v ≠ b₂ := by
    intro hv
    apply hgne₂
    rw [hgeq, hv, he₂eq]
  have hvb₃ : v ≠ b₃ := by
    intro hv
    apply hgne₃
    rw [hgeq, hv, he₃eq]
  exact false_of_fourth_edge_at_b hmin hQ hQY hy h9 hfX hfeq he₂inc he₂X₂ hb₂V hbb₁ hbb₂ hbb₃ hb₁b₂
    hb₁b₃ hb₂b₃ hXX₁ hXX₂ ha₁ he₂eq ha₁eq hginc hgX hgeq hbv hvb₁ hvb₂ hvb₃

/-- The last step of `exists_complete_edge_missing_third_edge_left`. The track `D` of the
subdivision from `b₂` to `b₃` is a branch of even length, so it has at least two edges. With the
single edges from `b₂` to `b₁` and to `b`, it gives a choice of branches at `b₂` whose third branch
is longer than `B₃`. This contradicts the choice of `B₃`. -/
private theorem false_of_longer_branch_at_b₂ {V : Type*} [Finite V] {G : SimpleGraph V} {m : ℕ}
    {J : SimpleGraph (Fin m)} {n : ℕ} {H : SimpleGraph (Fin n)} {K : Set V}
    (hsub : IsBipartiteSubdivision J H) {φ : H.lineGraph ≃g SimpleGraph.induce K G} {Y : Set V}
    {y₁ y₂ : V} {b : Fin n} {e₂ : Sym2 (Fin n)} {B₃ : List (Fin n)} {b₁ b₂ b₃ : Fin n}
    (hmax : BranchChoiceMaximal G H K φ Y y₁ y₂ B₃) (hB₃one : trackLength B₃ = 1)
    (hbV : b ∈ branchVertices H) (he₂inc : e₂ ∈ incidentEdges H b)
    (he₂X₂ : e₂ ∈ extraEdges G H K φ Y y₂) (hb₁V : b₁ ∈ branchVertices H)
    (hb₂V : b₂ ∈ branchVertices H) (hbb₂ : b ≠ b₂) (hbb₃ : b ≠ b₃) (hb₁b₂ : b₁ ≠ b₂)
    (hb₁b₃ : b₁ ≠ b₃) (hXX₁ : Disjoint (completeEdges G H K φ Y) (extraEdges G H K φ Y y₁))
    (hXX₂ : Disjoint (completeEdges G H K φ Y) (extraEdges G H K φ Y y₂))
    (hX₁X₂ : Disjoint (extraEdges G H K φ Y y₁) (extraEdges G H K φ Y y₂)) {a₁ : Sym2 (Fin n)}
    (ha₁ : a₁ ∈ incidentEdges H b₁ ∧ a₁ ∈ extraEdges G H K φ Y y₁) (he₂eq : e₂ = s(b, b₂))
    (ha₁eq : a₁ = s(b₁, b₂)) {ι : Fin m → Fin n} {T : Fin m → Fin m → List (Fin n)}
    (hι : Function.Injective ι)
    (htrack : ∀ (u v : Fin m), J.Adj u v → IsTrackFrom H (T u v) (ι u) (ι v))
    (hTlen : ∀ (u v : Fin m), J.Adj u v → 1 ≤ trackLength (T u v))
    (hrev : ∀ (u v : Fin m), J.Adj u v → T v u = (T u v).reverse)
    (hdisj : ∀ (u v u' v' : Fin m), J.Adj u v → J.Adj u' v' → s(u, v) ≠ s(u', v') →
      ∀ w ∈ trackInterior (T u v), w ∉ T u' v')
    (hnew : ∀ (u v : Fin m), J.Adj u v → ∀ w ∈ trackInterior (T u v), w ∉ Set.range ι)
    (hcover : ∀ (w : Fin n), (∃ (u : Fin m), w = ι u) ∨ ∃ (u : Fin m) (v : Fin m), J.Adj u v ∧
      w ∈ trackInterior (T u v))
    (hedges : H.edgeSet = ⋃ (u : Fin m), ⋃ (v : Fin m), ⋃ (_ : J.Adj u v), trackEdges (T u v))
    (hJdeg : ∀ (u : Fin m), 3 ≤ (J.neighborSet u).ncard) {u₀ u₁ u₂ u₃ : Fin m} (h0 : b = ι u₀)
    (h1 : b₁ = ι u₁) (h2 : b₂ = ι u₂) (h3 : b₃ = ι u₃) (hH02 : H.Adj (ι u₀) (ι u₂))
    (hH03 : H.Adj (ι u₀) (ι u₃)) (hH12 : H.Adj (ι u₁) (ι u₂)) (hJ02 : J.Adj u₀ u₂)
    (hJ12 : J.Adj u₁ u₂) (hJ23 : J.Adj u₂ u₃) :
    False := by
  have := Fintype.ofFinite V
  let D : List (Fin n) := T u₂ u₃
  have hDfrom : IsTrackFrom H D b₂ b₃ := by
    dsimp [D]
    rw [h2, h3]
    exact htrack u₂ u₃ hJ23
  have hDpos : 1 ≤ trackLength D := hTlen u₂ u₃ hJ23
  have hDbranch : IsBranch H D :=
    subdivision_track_isBranch hι htrack hTlen hrev hdisj hnew hcover hedges hJdeg hJ23
  obtain ⟨col⟩ :=
    exists_boolColoring_of_isBipartite
        hsub.2
  have hcol02 : col (ι u₀) ≠ col (ι u₂) := col.valid hH02
  have hcol03 : col (ι u₀) ≠ col (ι u₃) := col.valid hH03
  have hcol23 : col b₂ = col b₃ := by
    rw [h2, h3]
    exact bool_eq_of_ne_ne (col (ι u₀)) (col (ι u₂)) (col (ι u₃)) hcol02 hcol03
  have hDeven : Even (trackLength D) :=
    (even_trackLength_iff
      (H := H) (q := D) (a := b₂) (b := b₃) col hDfrom).mpr hcol23
  have hDlong : 2 ≤ trackLength D := by
    rcases hDeven with ⟨k, hk⟩
    omega
  let C₁ : List (Fin n) := T u₂ u₁
  let C₂ : List (Fin n) := T u₂ u₀
  have hC₁from : IsTrackFrom H C₁ b₂ b₁ := by
    dsimp [C₁]
    rw [h2, h1]
    exact htrack u₂ u₁ hJ12.symm
  have hC₂from : IsTrackFrom H C₂ b₂ b := by
    dsimp [C₂]
    rw [h2, h0]
    exact htrack u₂ u₀ hJ02.symm
  have hC₁branch : IsBranch H C₁ :=
    subdivision_track_isBranch hι htrack hTlen hrev hdisj hnew hcover hedges hJdeg hJ12.symm
  have hC₂branch : IsBranch H C₂ :=
    subdivision_track_isBranch hι htrack hTlen hrev hdisj hnew hcover hedges hJdeg hJ02.symm
  have hC₁len : C₁.length = 2 :=
    subdivision_track_length_two_of_adj hι htrack hrev hnew hedges hH12.symm
  have hC₂len : C₂.length = 2 :=
    subdivision_track_length_two_of_adj hι htrack hrev hnew hedges hH02.symm
  have ha₁C₁ : a₁ ∈ trackEdges C₁ := by
    rw [trackEdges_of_len_two hC₁from hC₁len,
      ha₁eq, Sym2.eq_swap]
    exact Set.mem_singleton _
  have he₂C₂ : e₂ ∈ trackEdges C₂ := by
    rw [trackEdges_of_len_two hC₂from hC₂len,
      he₂eq, Sym2.eq_swap]
    exact Set.mem_singleton _
  have hDlen : 2 ≤ D.length := by simp only [trackLength] at hDpos; omega
  let d : Sym2 (Fin n) := s(D[0]'(by omega), D[1]'(by omega))
  have hdD : d ∈ trackEdges D := ⟨0, by omega, rfl⟩
  have hdE : d ∈ H.edgeSet := hDfrom.adj 0 (by omega)
  have hD0 : D[0]'(by omega) = b₂ :=
    head_getElem hDfrom.head?_eq (by omega)
  have hb₂d : b₂ ∈ d := by dsimp [d]; rw [← hD0]; simp
  have hdinc : d ∈ incidentEdges H b₂ := ⟨hdE, hb₂d⟩
  have hdne₁ : d ≠ a₁ := by
    intro h
    have hb₁d : b₁ ∈ d := h ▸ ha₁.1.2
    exact branch_edge_avoids_other_branchVertex hDbranch hDfrom hdD hb₁V
      hb₁b₂ hb₁b₃ hb₁d
  have hdne₂ : d ≠ e₂ := by
    intro h
    have hbd : b ∈ d := h ▸ he₂inc.2
    exact branch_edge_avoids_other_branchVertex hDbranch hDfrom hdD hbV
      hbb₂ hbb₃ hbd
  have ha₁ne₂ : a₁ ≠ e₂ := by
    intro h
    exact (Set.disjoint_left.mp hX₁X₂ ha₁.2) (h ▸ he₂X₂)
  have he₂atb₂ : e₂ ∈ incidentEdges H b₂ := by
    refine ⟨he₂inc.1, ?_⟩
    rw [he₂eq]
    simp
  have ha₁atb₂ : a₁ ∈ incidentEdges H b₂ := by
    refine ⟨ha₁.1.1, ?_⟩
    rw [ha₁eq]
    simp
  have hchoice₂ :
      BranchChoice G H K φ Y y₁ y₂ b₂ a₁ e₂ d C₁ C₂ D b₁ b b₃ := by
    exact ⟨hb₂V,
      ⟨a₁, ha₁atb₂, e₂, he₂atb₂, ha₁ne₂,
        Set.disjoint_right.mp hXX₁ ha₁.2, Set.disjoint_right.mp hXX₂ he₂X₂⟩,
      ha₁atb₂, ha₁.2, he₂atb₂, he₂X₂, hdinc, hdne₁, hdne₂,
      hC₁branch, ha₁C₁, hC₁from, hC₂branch, he₂C₂, hC₂from,
      hDbranch, hdD, hDfrom⟩
  have hleD := hmax b₂ a₁ e₂ d C₁ C₂ D b₁ b b₃ hchoice₂
  rw [hB₃one] at hleD
  omega

/-- The step of `exists_complete_edge_missing_third_edge_left` in `J`. The branch-vertices `b`,
`b₁`, `b₂` and `b₃` come from four vertices of `J`, and the vertices for `b` and `b₁` have degree
three. So `J` has exactly these four vertices, and the vertices for `b₂` and `b₃` are adjacent in
`J`. Then the last step applies. -/
private theorem false_of_four_branchVertices {V : Type*} [Finite V] {G : SimpleGraph V} {m : ℕ}
    {J : SimpleGraph (Fin m)} (hJ : IsKConnected J 3) {n : ℕ} {H : SimpleGraph (Fin n)} {K : Set V}
    (hsub : IsBipartiteSubdivision J H) {φ : H.lineGraph ≃g SimpleGraph.induce K G} {Y : Set V}
    {y₁ y₂ : V} {b : Fin n} {e₂ e₃ : Sym2 (Fin n)} {B₁ B₃ : List (Fin n)} {b₁ b₂ b₃ : Fin n}
    (hmax : BranchChoiceMaximal G H K φ Y y₁ y₂ B₃) {f : Sym2 (Fin n)}
    (hfX : f ∈ completeEdges G H K φ Y) (hfeq : f = s(b₁, b₃)) (hB₃one : trackLength B₃ = 1)
    (he₃eq : e₃ = s(b, b₃)) (hbV : b ∈ branchVertices H) (he₂inc : e₂ ∈ incidentEdges H b)
    (he₂X₂ : e₂ ∈ extraEdges G H K φ Y y₂) (he₃inc : e₃ ∈ incidentEdges H b) (hB₁ : IsBranch H B₁)
    (hfrom₁ : IsTrackFrom H B₁ b b₁) (hB₁pos : 1 ≤ trackLength B₁) (hb₁V : b₁ ∈ branchVertices H)
    (hb₂V : b₂ ∈ branchVertices H) (hb₃V : b₃ ∈ branchVertices H) (hbb₁ : b ≠ b₁) (hbb₂ : b ≠ b₂)
    (hbb₃ : b ≠ b₃) (hb₁b₂ : b₁ ≠ b₂) (hb₁b₃ : b₁ ≠ b₃) (hb₂b₃ : b₂ ≠ b₃)
    (hXX₁ : Disjoint (completeEdges G H K φ Y) (extraEdges G H K φ Y y₁))
    (hXX₂ : Disjoint (completeEdges G H K φ Y) (extraEdges G H K φ Y y₂))
    (hX₁X₂ : Disjoint (extraEdges G H K φ Y y₁) (extraEdges G H K φ Y y₂))
    (hb₁deg : (H.neighborSet b₁).ncard = 3) {a₁ : Sym2 (Fin n)}
    (ha₁ : a₁ ∈ incidentEdges H b₁ ∧ a₁ ∈ extraEdges G H K φ Y y₁) (he₂eq : e₂ = s(b, b₂))
    (ha₁eq : a₁ = s(b₁, b₂)) (hbdeg : (H.neighborSet b).ncard = 3) :
    False := by
  have := Fintype.ofFinite V
  obtain ⟨ι, T, hι, htrack, hTlen, hrev, hdisj, hnew, hcover, hedges⟩ := hsub.1
  have hJdeg : ∀ u : Fin m, 3 ≤ (J.neighborSet u).ncard :=
    three_le_degree_of_three_connected J hJ
  have hbrange : branchVertices H ⊆ Set.range ι :=
    branchVertices_subset_range
      htrack hrev hdisj hcover hedges
  obtain ⟨u₀, hu₀⟩ := hbrange hbV
  obtain ⟨u₁, hu₁⟩ := hbrange hb₁V
  obtain ⟨u₂, hu₂⟩ := hbrange hb₂V
  obtain ⟨u₃, hu₃⟩ := hbrange hb₃V
  have h0 : b = ι u₀ := hu₀.symm
  have h1 : b₁ = ι u₁ := hu₁.symm
  have h2 : b₂ = ι u₂ := hu₂.symm
  have h3 : b₃ = ι u₃ := hu₃.symm
  have hu01 : u₀ ≠ u₁ := fun h => hbb₁ (by rw [h0, h1, h])
  have hu02 : u₀ ≠ u₂ := fun h => hbb₂ (by rw [h0, h2, h])
  have hu03 : u₀ ≠ u₃ := fun h => hbb₃ (by rw [h0, h3, h])
  have hu12 : u₁ ≠ u₂ := fun h => hb₁b₂ (by rw [h1, h2, h])
  have hu13 : u₁ ≠ u₃ := fun h => hb₁b₃ (by rw [h1, h3, h])
  have hu23 : u₂ ≠ u₃ := fun h => hb₂b₃ (by rw [h2, h3, h])
  have hH02 : H.Adj (ι u₀) (ι u₂) := by
    rw [← h0, ← h2]
    apply H.mem_edgeSet.mp
    rw [← he₂eq]
    exact he₂inc.1
  have hH03 : H.Adj (ι u₀) (ι u₃) := by
    rw [← h0, ← h3]
    apply H.mem_edgeSet.mp
    rw [← he₃eq]
    exact he₃inc.1
  have hH12 : H.Adj (ι u₁) (ι u₂) := by
    rw [← h1, ← h2]
    apply H.mem_edgeSet.mp
    rw [← ha₁eq]
    exact ha₁.1.1
  have hH13 : H.Adj (ι u₁) (ι u₃) := by
    rw [← h1, ← h3]
    apply H.mem_edgeSet.mp
    rw [← hfeq]
    exact hfX.1
  have hJ01 : J.Adj u₀ u₁ :=
    original_adj_of_branch_ends hι htrack hTlen hrev hdisj hnew hcover hedges hJdeg
      hB₁ hfrom₁ hB₁pos h0 h1
  have hJ02 : J.Adj u₀ u₂ := original_adj_of_subdivision_adj hι htrack hnew hedges hH02
  have hJ03 : J.Adj u₀ u₃ := original_adj_of_subdivision_adj hι htrack hnew hedges hH03
  have hJ12 : J.Adj u₁ u₂ := original_adj_of_subdivision_adj hι htrack hnew hedges hH12
  have hJ13 : J.Adj u₁ u₃ := original_adj_of_subdivision_adj hι htrack hnew hedges hH13
  have hJdeg0 : (J.neighborSet u₀).ncard = 3 := by
    apply le_antisymm
    · calc
        (J.neighborSet u₀).ncard ≤ (H.neighborSet (ι u₀)).ncard :=
          original_degree_le_subdivision_degree hι htrack hTlen hdisj hnew u₀
        _ = 3 := by rw [← h0, hbdeg]
    · exact hJdeg u₀
  have hJdeg1 : (J.neighborSet u₁).ncard = 3 := by
    apply le_antisymm
    · calc
        (J.neighborSet u₁).ncard ≤ (H.neighborSet (ι u₁)).ncard :=
          original_degree_le_subdivision_degree hι htrack hTlen hdisj hnew u₁
        _ = 3 := by rw [← h1, hb₁deg]
    · exact hJdeg u₁
  have hall : ∀ x : Fin m, x = u₀ ∨ x = u₁ ∨ x = u₂ ∨ x = u₃ :=
    four_vertices_of_two_degree_three hJ hJ01 hJ02 hJ03 hJ12 hJ13 hu23 hJdeg0 hJdeg1
  have hJ23 : J.Adj u₂ u₃ := by
    by_contra hnot
    have hsubN : J.neighborSet u₂ ⊆ ({u₀, u₁} : Set (Fin m)) := by
      intro x hx
      rcases hall x with rfl | rfl | rfl | rfl
      · simp
      · simp
      · exact False.elim (J.loopless.irrefl _ hx)
      · exact False.elim (hnot hx)
    have hle := Set.ncard_le_ncard hsubN (Set.toFinite _)
    rw [Set.ncard_pair hu01] at hle
    have hthree := hJdeg u₂
    omega
  exact false_of_longer_branch_at_b₂ hsub hmax hB₃one hbV he₂inc he₂X₂ hb₁V hb₂V hbb₂ hbb₃ hb₁b₂
    hb₁b₃ hXX₁ hXX₂ hX₁X₂ ha₁ he₂eq ha₁eq hι htrack hTlen hrev hdisj hnew hcover hedges hJdeg h0 h1
    h2 h3 hH02 hH03 hH12 hJ02 hJ12 hJ23

private theorem exists_complete_edge_missing_third_edge_left
    {V : Type*} [Finite V] (G : SimpleGraph V)
    (m : ℕ) (J : SimpleGraph (Fin m)) (hJ : IsKConnected J 3)
    (n : ℕ) (H : SimpleGraph (Fin n)) (K : Set V)
    (hsub : IsBipartiteSubdivision J H)
    (φ : H.lineGraph ≃g G.induce K)
    (Y : Set V)
    (hmin : ∀ Y₁ : Set V, Y₁ ⊂ Y → AnticonnectedSet G Y₁ →
      SaturatesLineGraph H (completeEdges G H K φ Y₁))
    (y₁ y₂ : V) (Q : List V) (hQ : IsAntipathFrom G Q y₁ y₂)
    (hQY : ∀ v : V, v ∈ Q ↔ v ∈ Y) (hy : y₁ ≠ y₂)
    (h8 : ExtraEdgesMeet G H K φ Y y₁ y₂)
    (h9 : PenultimateIncidence G H K φ Y y₁ y₂)
    (b : Fin n) (e₁ e₂ e₃ : Sym2 (Fin n)) (B₁ B₂ B₃ : List (Fin n))
    (b₁ b₂ b₃ : Fin n)
    (hbc : BranchChoice G H K φ Y y₁ y₂ b e₁ e₂ e₃ B₁ B₂ B₃ b₁ b₂ b₃)
    (hmax : BranchChoiceMaximal G H K φ Y y₁ y₂ B₃) :
    ∃ f₁ ∈ completeEdges G H K φ Y, b₁ ∈ f₁ ∧ ¬ MeetEdges f₁ e₃ := by
  have := Fintype.ofFinite V
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨f, hfX, hfinc, hfeq, hb₁tri, hB₃one, he₃eq, hB₁long⟩ :=
    branch_shape_of_complete_edges_meet_third_edge G m J hJ n H K hsub φ Y hmin y₁ y₂ Q hQ hQY hy
      b e₁ e₂ e₃ B₁ B₂ B₃ b₁ b₂ b₃ hbc hcon
  rcases hbc with ⟨hbV, hnon, he₁inc, he₁X₁, he₂inc, he₂X₂, he₃inc,
    he₃e₁, he₃e₂, hB₁, he₁B₁, hfrom₁, hB₂, he₂B₂, hfrom₂,
    hB₃, he₃B₃, hfrom₃⟩
  have hbc' : BranchChoice G H K φ Y y₁ y₂ b e₁ e₂ e₃ B₁ B₂ B₃ b₁ b₂ b₃ :=
    ⟨hbV, hnon, he₁inc, he₁X₁, he₂inc, he₂X₂, he₃inc, he₃e₁, he₃e₂,
      hB₁, he₁B₁, hfrom₁, hB₂, he₂B₂, hfrom₂, hB₃, he₃B₃, hfrom₃⟩
  rcases branchChoice_basic G m J hJ n H K hsub φ Y hmin y₁ y₂ Q hQ hQY hy
      b e₁ e₂ e₃ B₁ B₂ B₃ b₁ b₂ b₃ hbc' with
    ⟨hB₁pos, hB₂pos, hB₃pos, -, hb₁V, hb₂V, hb₃V, hbb₁, hbb₂, hbb₃,
      hb₁b₂, hb₁b₃, hb₂b₃⟩
  obtain ⟨-, -, -, hXX₁, hXX₂, hX₁X₂, hsat₁, hsat₂⟩ :=
    completeEdges_extraEdges_disjoint_saturate G H K φ Y hmin y₁ y₂ Q hQ hQY hy
  obtain ⟨hb₁deg, -, hX₁uniq, -⟩ :=
    triad_facts G n H K φ Y hmin y₁ y₂ Q hQ hQY hy b₁ hb₁tri
  obtain ⟨a₁, ha₁, -⟩ := hX₁uniq
  have ha₁e₂ : MeetEdges a₁ e₂ := h8 a₁ e₂ ha₁.2 he₂X₂
  have ha₁ne₁ : a₁ ≠ e₁ := by
    intro hae
    have hb₁e₁ : b₁ ∈ e₁ := hae ▸ ha₁.1.2
    have he₁eq : e₁ = s(b, b₁) :=
      eq_sym2_of_mem_mem hbb₁
        he₁inc.2 hb₁e₁
    have hadj : H.Adj b b₁ := by
      apply H.mem_edgeSet.mp
      rw [← he₁eq]
      exact he₁inc.1
    exact (branchEnds_ne_and_not_adj
      J hJ H hsub.1 B₁ b b₁ hB₁ hfrom₁ hB₁long).2.2.2 hadj
  obtain ⟨hB₂one, he₂eq, ha₁eq⟩ :=
    identify_cross_meeting J hJ H hsub.1 hB₂ hfrom₂ hB₁ hfrom₁
      hB₂pos hB₁pos hb₁V hbb₁.symm hb₁b₂ he₂B₂ he₂inc.2
      he₁B₁ ha₁.1.1 ha₁.1.2 ha₁ne₁ ha₁e₂
  have he₃X : e₃ ∈ completeEdges G H K φ Y :=
    other_incident_is_complete φ Y y₁ y₂ hbV he₁inc he₁X₁ he₂inc he₂X₂
      he₃inc he₃e₁ he₃e₂ hXX₁ hXX₂ hX₁X₂ hsat₁ hsat₂
  have hbdeg : (H.neighborSet b).ncard = 3 :=
    ncard_neighborSet_eq_three hJ hsub hmin hQ hQY hy h9 hfX hfeq he₃eq hB₁long hbV he₁inc he₁X₁
      he₂inc he₂X₂ hB₁ hfrom₁ hb₂V hbb₁ hbb₂ hbb₃ hb₁b₂ hb₁b₃ hb₂b₃ hXX₁ hXX₂ hX₁X₂ hsat₁ hsat₂ ha₁
      he₂eq ha₁eq
  exact false_of_four_branchVertices hJ hsub hmax hfX hfeq hB₃one he₃eq hbV he₂inc he₂X₂ he₃inc hB₁
    hfrom₁ hB₁pos hb₁V hb₂V hb₃V hbb₁ hbb₂ hbb₃ hb₁b₂ hb₁b₃ hb₂b₃ hXX₁ hXX₂ hX₁X₂ hb₁deg ha₁ he₂eq
    ha₁eq hbdeg

/-- With `B₃` as long as possible, for `i = 1, 2` there is a `Y`-complete edge at `bᵢ` that does not
meet `e₃`. -/
theorem exists_complete_edges_missing_third_edge
    {V : Type*} [Finite V] (G : SimpleGraph V)
    (m : ℕ) (J : SimpleGraph (Fin m)) (hJ : IsKConnected J 3)
    (n : ℕ) (H : SimpleGraph (Fin n)) (K : Set V)
    (hsub : IsBipartiteSubdivision J H)
    (φ : H.lineGraph ≃g G.induce K)
    (Y : Set V) (hYanti : AnticonnectedSet G Y)
    (hYmajor : ∀ y ∈ Y, MajorForLineGraph G H K φ y)
    (hnotsat : ¬ SaturatesLineGraph H (completeEdges G H K φ Y))
    (hmin : ∀ Y₁ : Set V, Y₁ ⊂ Y → AnticonnectedSet G Y₁ →
      SaturatesLineGraph H (completeEdges G H K φ Y₁))
    (y₁ y₂ : V) (Q : List V) (hQ : IsAntipathFrom G Q y₁ y₂)
    (hQY : ∀ v : V, v ∈ Q ↔ v ∈ Y) (hy : y₁ ≠ y₂)
    (hQeven : Even (pathLength Q))
    (h8 : ExtraEdgesMeet G H K φ Y y₁ y₂)
    (h9 : PenultimateIncidence G H K φ Y y₁ y₂)
    (h10 : CompleteAtTripleJunction G H K φ Y)
    (b : Fin n) (e₁ e₂ e₃ : Sym2 (Fin n)) (B₁ B₂ B₃ : List (Fin n)) (b₁ b₂ b₃ : Fin n)
    (hbc : BranchChoice G H K φ Y y₁ y₂ b e₁ e₂ e₃ B₁ B₂ B₃ b₁ b₂ b₃)
    (hmax : BranchChoiceMaximal G H K φ Y y₁ y₂ B₃) :
    (∃ f₁ ∈ completeEdges G H K φ Y, b₁ ∈ f₁ ∧ ¬ MeetEdges f₁ e₃) ∧
      (∃ f₂ ∈ completeEdges G H K φ Y, b₂ ∈ f₂ ∧ ¬ MeetEdges f₂ e₃) := by
  have := Fintype.ofFinite V
  classical
  refine ⟨exists_complete_edge_missing_third_edge_left G m J hJ n H K hsub φ Y
    hmin y₁ y₂ Q hQ hQY hy h8 h9 b e₁ e₂ e₃ B₁ B₂ B₃ b₁ b₂ b₃ hbc hmax, ?_⟩
  have hQrev : IsAntipathFrom G Q.reverse y₂ y₁ :=
    isAntipathFrom_reverse hQ
  have hQYrev : ∀ v : V, v ∈ Q.reverse ↔ v ∈ Y := by
    intro v
    simpa using hQY v
  have hQevenrev : Even (pathLength Q.reverse) := by
    simpa only [pathLength_reverse] using hQeven
  have h8swap : ExtraEdgesMeet G H K φ Y y₂ y₁ := by
    intro a₂ a₁ ha₂ ha₁
    have hm := h8 a₁ a₂ ha₁ ha₂
    simpa only [MeetEdges, DisjointEdges, and_comm] using hm
  have h9swap : PenultimateIncidence G H K φ Y y₂ y₁ := by
    intro Y' hY' P hP hlen heven hfirst hlast hint f hf
    apply h9 Y' _ P hP hlen heven hfirst hlast hint f hf
    rcases hY' with rfl | hY' | hY'
    · exact Or.inl rfl
    · exact Or.inr (Or.inr hY')
    · exact Or.inr (Or.inl hY')
  have hbcswap :
      BranchChoice G H K φ Y y₂ y₁ b e₂ e₁ e₃ B₂ B₁ B₃ b₂ b₁ b₃ := by
    rcases hbc with ⟨hbV, hnon, he₁inc, he₁X₁, he₂inc, he₂X₂, he₃inc,
      he₃e₁, he₃e₂, hB₁, he₁B₁, hfrom₁, hB₂, he₂B₂, hfrom₂,
      hB₃, he₃B₃, hfrom₃⟩
    exact ⟨hbV, hnon, he₂inc, he₂X₂, he₁inc, he₁X₁, he₃inc,
      he₃e₂, he₃e₁, hB₂, he₂B₂, hfrom₂, hB₁, he₁B₁, hfrom₁,
      hB₃, he₃B₃, hfrom₃⟩
  have hmaxswap : BranchChoiceMaximal G H K φ Y y₂ y₁ B₃ := by
    intro b' e₂' e₁' e₃' B₂' B₁' B₃' b₂' b₁' b₃' hchoice
    apply hmax b' e₁' e₂' e₃' B₁' B₂' B₃' b₁' b₂' b₃'
    rcases hchoice with ⟨hbV, hnon, he₂inc, he₂X₂, he₁inc, he₁X₁, he₃inc,
      he₃e₂, he₃e₁, hB₂, he₂B₂, hfrom₂, hB₁, he₁B₁, hfrom₁,
      hB₃, he₃B₃, hfrom₃⟩
    exact ⟨hbV, hnon, he₁inc, he₁X₁, he₂inc, he₂X₂, he₃inc,
      he₃e₁, he₃e₂, hB₁, he₁B₁, hfrom₁, hB₂, he₂B₂, hfrom₂,
      hB₃, he₃B₃, hfrom₃⟩
  exact exists_complete_edge_missing_third_edge_left G m J hJ n H K hsub φ Y
    hmin y₂ y₁ Q.reverse hQrev hQYrev hy.symm h8swap h9swap
    b e₂ e₁ e₃ B₂ B₁ B₃ b₂ b₁ b₃ hbcswap hmaxswap

/-- If there are `Y`-complete edges `f₁, f₂` at `b₁, b₂` that miss `e₃` and are both different from
`b₁b₂`, then `MajorAttachmentOutcome` holds. -/
theorem majorAttachmentOutcome_of_complete_edges_missing_third_edge
    {V : Type*} [Finite V] (G : SimpleGraph V)
    (m : ℕ) (J : SimpleGraph (Fin m)) (hJ : IsKConnected J 3)
    (n : ℕ) (H : SimpleGraph (Fin n)) (K : Set V)
    (hsub : IsBipartiteSubdivision J H)
    (φ : H.lineGraph ≃g G.induce K)
    (Y : Set V)
    (hYmajor : ∀ y ∈ Y, MajorForLineGraph G H K φ y)
    (hmin : ∀ Y₁ : Set V, Y₁ ⊂ Y → AnticonnectedSet G Y₁ →
      SaturatesLineGraph H (completeEdges G H K φ Y₁))
    (y₁ y₂ : V) (Q : List V) (hQ : IsAntipathFrom G Q y₁ y₂)
    (hQY : ∀ v : V, v ∈ Q ↔ v ∈ Y) (hy : y₁ ≠ y₂)
    (hQeven : Even (pathLength Q))
    (h8 : ExtraEdgesMeet G H K φ Y y₁ y₂)
    (h9 : PenultimateIncidence G H K φ Y y₁ y₂)
    (h10 : CompleteAtTripleJunction G H K φ Y)
    (b : Fin n) (e₁ e₂ e₃ : Sym2 (Fin n)) (B₁ B₂ B₃ : List (Fin n)) (b₁ b₂ b₃ : Fin n)
    (hbc : BranchChoice G H K φ Y y₁ y₂ b e₁ e₂ e₃ B₁ B₂ B₃ b₁ b₂ b₃)
    (f₁ f₂ : Sym2 (Fin n))
    (hf₁X : f₁ ∈ completeEdges G H K φ Y) (hf₁b : b₁ ∈ f₁) (hf₁e : ¬ MeetEdges f₁ e₃)
    (hf₂X : f₂ ∈ completeEdges G H K φ Y) (hf₂b : b₂ ∈ f₂) (hf₂e : ¬ MeetEdges f₂ e₃)
    (hf₁ne : f₁ ≠ s(b₁, b₂)) (hf₂ne : f₂ ≠ s(b₁, b₂)) :
    MajorAttachmentOutcome G m J n H K φ Y := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨d₁, d₂, u, v, hd₁, hd₁X, hd₂, hd₂X, hf₁eq, hf₂eq,
      hd₁eq, hd₂eq, hu₁, hu₂, hv₁, hv₂, huv, hvdeg⟩ :=
    junction_degree_two_or_three G m J hJ n H K hsub φ Y hmin y₁ y₂ Q
      hQ hQY hy h8 h9 h10 b e₁ e₂ e₃ B₁ B₂ B₃ b₁ b₂ b₃ hbc f₁ f₂
      hf₁X hf₁b hf₁e hf₂X hf₂b hf₂e hf₁ne hf₂ne
  by_cases hvb₃ : v = b₃
  · exact majorAttachmentOutcome_of_even_case_junction_at_end G m J hJ n H K hsub φ Y
      hmin y₁ y₂ Q hQ hQY hy h8 h9 h10 b e₁ e₂ e₃ B₁ B₂ B₃
      b₁ b₂ b₃ hbc f₁ f₂ d₁ d₂ u v hf₁X hf₁b hf₁e hf₂X hf₂b hf₂e
      hf₁ne hf₂ne hd₁ hd₁X hd₂ hd₂X hf₁eq hf₂eq hd₁eq hd₂eq hu₁ hu₂ hv₁
      hv₂ huv hvdeg hvb₃
  · rcases hvdeg with hvdeg | hvdeg
    · exact majorAttachmentOutcome_of_degree_two_junction G m J hJ n H K hsub φ Y hYmajor hmin
        y₁ y₂ Q hQ hQY hy hQeven h8 h9 h10 b e₁ e₂ e₃ B₁ B₂ B₃ b₁ b₂ b₃
        hbc f₁ f₂ d₁ d₂ u v hf₁X hf₁b hf₁e hf₂X hf₂b hf₂e hf₁ne hf₂ne
        hd₁ hd₁X hd₂ hd₂X hf₁eq hf₂eq hd₁eq hd₂eq hu₁ hu₂ hv₁ hv₂ huv hvdeg
    · exact majorAttachmentOutcome_of_even_case_junction_degree_three G m J hJ n H K hsub φ Y
        hYmajor hmin y₁ y₂ Q hQ hQY hy hQeven h8 h9 h10 b e₁ e₂ e₃
        B₁ B₂ B₃ b₁ b₂ b₃ hbc f₁ f₂ d₁ d₂ u v hf₁X hf₁b hf₁e hf₂X hf₂b
        hf₂e hf₁ne hf₂ne hd₁ hd₁X hd₂ hd₂X hf₁eq hf₂eq hd₁eq hd₂eq hu₁ hu₂
        hv₁ hv₂ huv hvb₃ hvdeg

/-- Exactly one of `B₁` and `B₂` is even, once `b₁b₂` is an edge. So by symmetry we may assume
that `B₁` is even and `B₂` is odd. `B₁`, followed by the edge `b₁b₂`, followed by the
reverse of `B₂`, is a cycle of `H` through `b` of length `trackLength B₁ + trackLength B₂ + 1`;
since `H` is bipartite that length is even, so `trackLength B₁ + trackLength B₂` is odd. -/
private theorem branch_parity
    {V : Type*} (G : SimpleGraph V)
    (m : ℕ) (J : SimpleGraph (Fin m))
    (n : ℕ) (H : SimpleGraph (Fin n)) (K : Set V)
    (hsub : IsBipartiteSubdivision J H)
    (φ : H.lineGraph ≃g G.induce K)
    (Y : Set V) (y₁ y₂ : V)
    (b : Fin n) (e₁ e₂ e₃ : Sym2 (Fin n)) (B₁ B₂ B₃ : List (Fin n)) (b₁ b₂ b₃ : Fin n)
    (hbc : BranchChoice G H K φ Y y₁ y₂ b e₁ e₂ e₃ B₁ B₂ B₃ b₁ b₂ b₃)
    (hadj : H.Adj b₁ b₂) :
    (Even (trackLength B₁) ∧ Odd (trackLength B₂)) ∨
      (Odd (trackLength B₁) ∧ Even (trackLength B₂)) := by
  classical
  rcases hbc with
    ⟨_, _, _, _, _, _, _, _, _, _, _, hfrom₁, _, _, hfrom₂, _, _, _⟩
  obtain ⟨col⟩ :=
    exists_boolColoring_of_isBipartite hsub.2
  have hcolne : col b₁ ≠ col b₂ := col.valid hadj
  have hpar₁ : Even (trackLength B₁) ↔ col b = col b₁ :=
    even_trackLength_iff col hfrom₁
  have hpar₂ : Even (trackLength B₂) ↔ col b = col b₂ :=
    even_trackLength_iff col hfrom₂
  rcases Nat.even_or_odd (trackLength B₁) with heven₁ | hodd₁
  · refine Or.inl ⟨heven₁, Nat.not_even_iff_odd.mp ?_⟩
    intro heven₂
    exact hcolne ((hpar₁.mp heven₁).symm.trans (hpar₂.mp heven₂))
  · refine Or.inr ⟨hodd₁, hpar₂.mpr ?_⟩
    have hcol₁ : col b ≠ col b₁ := fun heq =>
      (Nat.not_even_iff_odd.mpr hodd₁) (hpar₁.mpr heq)
    cases hb : col b <;> cases hb₁ : col b₁ <;> cases hb₂ : col b₂ <;>
      simp_all

/-- In the even case, if `b₁` and `b₂` are adjacent and `b₁b₂` is `Y`-complete, then
`MajorAttachmentOutcome` holds. By symmetry one may assume that `B₁` is even and `B₂` is odd. -/
theorem majorAttachmentOutcome_of_adjacent_far_ends
    {V : Type*} [Finite V] (G : SimpleGraph V) (hG : IsBerge G)
    (m : ℕ) (J : SimpleGraph (Fin m)) (hJ : IsKConnected J 3)
    (n : ℕ) (H : SimpleGraph (Fin n)) (K : Set V)
    (hsub : IsBipartiteSubdivision J H)
    (φ : H.lineGraph ≃g G.induce K)
    (Y : Set V) (hYanti : AnticonnectedSet G Y)
    (hYmajor : ∀ y ∈ Y, MajorForLineGraph G H K φ y)
    (hnotsat : ¬ SaturatesLineGraph H (completeEdges G H K φ Y))
    (hmin : ∀ Y₁ : Set V, Y₁ ⊂ Y → AnticonnectedSet G Y₁ →
      SaturatesLineGraph H (completeEdges G H K φ Y₁))
    (y₁ y₂ : V) (Q : List V) (hQ : IsAntipathFrom G Q y₁ y₂)
    (hQY : ∀ v : V, v ∈ Q ↔ v ∈ Y) (hy : y₁ ≠ y₂)
    (hQeven : Even (pathLength Q))
    (h8 : ExtraEdgesMeet G H K φ Y y₁ y₂)
    (h9 : PenultimateIncidence G H K φ Y y₁ y₂)
    (h10 : CompleteAtTripleJunction G H K φ Y)
    (b : Fin n) (e₁ e₂ e₃ : Sym2 (Fin n)) (B₁ B₂ B₃ : List (Fin n)) (b₁ b₂ b₃ : Fin n)
    (hbc : BranchChoice G H K φ Y y₁ y₂ b e₁ e₂ e₃ B₁ B₂ B₃ b₁ b₂ b₃)
    (hmax : BranchChoiceMaximal G H K φ Y y₁ y₂ B₃)
    (hadj : H.Adj b₁ b₂)
    (hXb : s(b₁, b₂) ∈ completeEdges G H K φ Y) :
    MajorAttachmentOutcome G m J n H K φ Y := by
  have := Fintype.ofFinite V
  classical
  rcases branch_parity G m J n H K hsub φ Y y₁ y₂ b e₁ e₂ e₃ B₁ B₂ B₃
      b₁ b₂ b₃ hbc hadj with hpar | hpar
  · exact majorAttachmentOutcome_of_adjacent_far_ends_oriented G hG m J hJ n H K hsub φ Y hYanti
      hYmajor
      hmin y₁ y₂ Q hQ hQY hy h8 h9 h10 b e₁ e₂ e₃ B₁ B₂ B₃
      b₁ b₂ b₃ hbc hadj hXb hpar.1
  · have hQrev : IsAntipathFrom G Q.reverse y₂ y₁ :=
      isAntipathFrom_reverse hQ
    have hQYrev : ∀ v : V, v ∈ Q.reverse ↔ v ∈ Y := by
      intro v
      simpa using hQY v
    have hQevenrev : Even (pathLength Q.reverse) := by
      simpa only [pathLength_reverse] using hQeven
    have h8swap : ExtraEdgesMeet G H K φ Y y₂ y₁ := by
      intro a₂ a₁ ha₂ ha₁
      have hm := h8 a₁ a₂ ha₁ ha₂
      simpa only [MeetEdges, DisjointEdges, and_comm] using hm
    have h9swap : PenultimateIncidence G H K φ Y y₂ y₁ := by
      intro Y' hY' P hP hlen heven hfirst hlast hint f hf
      apply h9 Y' _ P hP hlen heven hfirst hlast hint f hf
      rcases hY' with rfl | hY' | hY'
      · exact Or.inl rfl
      · exact Or.inr (Or.inr hY')
      · exact Or.inr (Or.inl hY')
    have hbcswap :
        BranchChoice G H K φ Y y₂ y₁ b e₂ e₁ e₃ B₂ B₁ B₃ b₂ b₁ b₃ := by
      rcases hbc with ⟨hbV, hnon, he₁inc, he₁X₁, he₂inc, he₂X₂, he₃inc,
        he₃e₁, he₃e₂, hB₁, he₁B₁, hfrom₁, hB₂, he₂B₂, hfrom₂,
        hB₃, he₃B₃, hfrom₃⟩
      exact ⟨hbV, hnon, he₂inc, he₂X₂, he₁inc, he₁X₁, he₃inc,
        he₃e₂, he₃e₁, hB₂, he₂B₂, hfrom₂, hB₁, he₁B₁, hfrom₁,
        hB₃, he₃B₃, hfrom₃⟩
    have hXbswap : s(b₂, b₁) ∈ completeEdges G H K φ Y := by
      simpa only [Sym2.eq_swap] using hXb
    exact majorAttachmentOutcome_of_adjacent_far_ends_oriented G hG m J hJ n H K hsub φ Y hYanti
        hYmajor
      hmin y₂ y₁ Q.reverse hQrev hQYrev hy.symm h8swap h9swap
      h10 b e₂ e₁ e₃ B₂ B₁ B₃ b₂ b₁ b₃ hbcswap hadj.symm hXbswap hpar.2

end PaperLib.PerfectGraph
