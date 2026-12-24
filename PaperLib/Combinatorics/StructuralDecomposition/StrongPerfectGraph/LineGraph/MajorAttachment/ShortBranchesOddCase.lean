/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.TriadBranchChoice
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Indices
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Adjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.CompleteEdgeExtraPair
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.CubicBipartitionK33
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.K33EdgeClasses
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.K33EnlargementComplement
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.NoMixedFourCycle
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.ShortBranchesLabelled
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.SubdivisionBranchFacts
import Mathlib.Tactic.TypeStar

/-!
# Three short branches in the odd case

This file treats the last case of the odd antipath argument, where the three branches at `b` are
single edges. It identifies `J` and `H` as `K₃,₃` and builds an enlargement that appears in the
complement.

## Main definitions

* `ShortBranchConfiguration`: the configuration with all branches short in the odd case

## Main results

* `shortBranchConfiguration_of_odd`: the odd case gives the short branch configuration
* `majorAttachmentOutcome_of_short_branches`: the short branch configuration gives the third outcome

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-- The vertices `x₁` and `x₂` at the far ends of `f₁` and `f₂`, together with their edges to `b₃`.
-/
def ShortBranchConfiguration {V : Type*} (G : SimpleGraph V)
    {n : ℕ} (H : SimpleGraph (Fin n)) (K : Set V)
    (φ : H.lineGraph ≃g G.induce K) (Y : Set V)
    (b₁ b₂ b₃ x₁ x₂ : Fin n) (f₁ f₂ : Sym2 (Fin n)) : Prop :=
  f₁ = s(b₁, x₁) ∧ f₂ = s(b₂, x₂) ∧ x₁ ≠ x₂ ∧
  H.Adj b₁ x₁ ∧ H.Adj b₂ x₂ ∧ H.Adj x₁ b₃ ∧ H.Adj x₂ b₃ ∧
  s(x₁, b₃) ∉ completeEdges G H K φ Y ∧
  s(x₂, b₃) ∉ completeEdges G H K φ Y

/-- A `Y`-complete edge `f = s(bi, xi)` meeting one of the two extra edges at the triad `b₃` forces
`xi` to be adjacent to `b₃` via a non-complete edge. -/
private theorem adj_and_noncomplete_to_third_end {V : Type*} {G : SimpleGraph V}
    (hG : IsBerge G) {n : ℕ} {H : SimpleGraph (Fin n)} (hbip : H.IsBipartite) {K : Set V}
    {φ : H.lineGraph ≃g G.induce K} {Y : Set V}
    (hYmajor : ∀ y ∈ Y, MajorForLineGraph G H K φ y)
    {y₁ y₂ : V} {Q : List V} (hQ : IsAntipathFrom G Q y₁ y₂)
    (hQY : ∀ v : V, v ∈ Q ↔ v ∈ Y) (hy : y₁ ≠ y₂) (hQodd : Odd (pathLength Q))
    {b b₃ bi xi : Fin n} {f g₁ g₂ : Sym2 (Fin n)}
    (hXX₁ : Disjoint (completeEdges G H K φ Y) (extraEdges G H K φ Y y₁))
    (hXX₂ : Disjoint (completeEdges G H K φ Y) (extraEdges G H K φ Y y₂))
    (hbb₃A : H.Adj b b₃) (hbbi : H.Adj b bi) (hbibr : bi ≠ b₃) (hxibr : xi ≠ b₃)
    (hfeq : f = s(bi, xi)) (hfX : f ∈ completeEdges G H K φ Y)
    (hg₁ : g₁ ∈ H.incidenceSet b₃ ∧ g₁ ∈ extraEdges G H K φ Y y₁)
    (hg₂ : g₂ ∈ H.incidenceSet b₃ ∧ g₂ ∈ extraEdges G H K φ Y y₂) :
    H.Adj xi b₃ ∧ s(xi, b₃) ∉ completeEdges G H K φ Y := by
  have hg₁g₂ : MeetEdges g₁ g₂ := fun hdisj => hdisj b₃ ⟨hg₁.1.2, hg₂.1.2⟩
  have hm := complete_edge_meets_extra_pair_of_odd_antipath G hG H K φ Y hYmajor y₁ y₂ Q hQ hQY
    hy hQodd g₁ g₂ f hg₁.2 hg₂.2 hg₁g₂ hfX
  have finish : ∀ (g : Sym2 (Fin n)), g ∈ H.incidenceSet b₃ →
      g ∉ completeEdges G H K φ Y → MeetEdges f g →
      H.Adj xi b₃ ∧ s(xi, b₃) ∉ completeEdges G H K φ Y := fun g hginc hgnotX hmeet => by
    obtain ⟨w, hwf, hwg⟩ := exists_common_end hmeet
    rw [hfeq] at hwf
    rcases Sym2.mem_iff.mp hwf with hwi | hwx
    · have hgeq : g = s(b₃, bi) := eq_sym2_of_mem_mem hbibr.symm hginc.2 (hwi ▸ hwg)
      have hbi3 : H.Adj bi b₃ := H.mem_edgeSet.mp (by rw [Sym2.eq_swap, ← hgeq]; exact hginc.1)
      exact False.elim (no_triangle_of_bipartite hbip hbbi.symm hbb₃A hbi3)
    · have hgeq : g = s(b₃, xi) := eq_sym2_of_mem_mem hxibr.symm hginc.2 (hwx ▸ hwg)
      exact ⟨(H.mem_edgeSet.mp (hgeq ▸ hginc.1)).symm, by simpa [hgeq, Sym2.eq_swap] using hgnotX⟩
  rcases hm with hm | hm
  · exact finish g₁ hg₁.1 (Set.disjoint_right.mp hXX₁ hg₁.2) hm
  · exact finish g₂ hg₂.1 (Set.disjoint_right.mp hXX₂ hg₂.2) hm

/-- If `Q` is odd and the three branches at `b` are single edges, then the configuration
`ShortBranchConfiguration` exists. -/
theorem shortBranchConfiguration_of_odd
    {V : Type*} (G : SimpleGraph V) (hG : IsBerge G)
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
    (hQodd : Odd (pathLength Q))
    (b : Fin n) (e₁ e₂ e₃ : Sym2 (Fin n)) (B₁ B₂ B₃ : List (Fin n))
    (b₁ b₂ b₃ : Fin n)
    (hbc : BranchChoice G H K φ Y y₁ y₂ b e₁ e₂ e₃ B₁ B₂ B₃ b₁ b₂ b₃)
    (f₁ f₂ f₃ : Sym2 (Fin n))
    (hf : BranchEndEdgeChoice G H K φ Y B₁ B₂ B₃ b₁ b₂ b₃ f₁ f₂ f₃)
    (htriad₃ : Triad G H K φ Y b₃)
    (hB₁ : pathLength B₁ = 1) (hB₂ : pathLength B₂ = 1)
    (hB₃ : pathLength B₃ = 1) :
    ∃ x₁ x₂ : Fin n, ShortBranchConfiguration G H K φ Y b₁ b₂ b₃ x₁ x₂ f₁ f₂ := by
  classical
  obtain ⟨-, -, -, -, -, -, -, hbb₁, hbb₂, -, hb₁b₂, hb₁b₃, hb₂b₃⟩ :=
    branchChoice_basic G m J hJ n H K hsub φ Y hmin y₁ y₂ Q hQ hQY hy
      b e₁ e₂ e₃ B₁ B₂ B₃ b₁ b₂ b₃ hbc
  obtain ⟨hbV, -, he₁inc, he₁X₁, he₂inc, he₂X₂, he₃inc, -, -,
    -, he₁B₁, hfrom₁, -, he₂B₂, hfrom₂, -, he₃B₃, hfrom₃⟩ := hbc
  obtain ⟨⟨hf₁X, hf₁inc, -⟩, ⟨hf₂X, hf₂inc, -⟩, -⟩ := hf
  obtain ⟨-, -, -, hXX₁, hXX₂, -, -, -⟩ :=
    completeEdges_extraEdges_disjoint_saturate G H K φ Y hmin y₁ y₂ Q hQ hQY hy
  have he₁eq : e₁ = s(b, b₁) := by
    rw [trackEdges_eq_singleton_of_length_one hfrom₁ hB₁] at he₁B₁
    exact Set.mem_singleton_iff.mp he₁B₁
  have he₂eq : e₂ = s(b, b₂) := by
    rw [trackEdges_eq_singleton_of_length_one hfrom₂ hB₂] at he₂B₂
    exact Set.mem_singleton_iff.mp he₂B₂
  have he₃eq : e₃ = s(b, b₃) := by
    rw [trackEdges_eq_singleton_of_length_one hfrom₃ hB₃] at he₃B₃
    exact Set.mem_singleton_iff.mp he₃B₃
  obtain ⟨x₁, -, hf₁eq⟩ := edge_track_from_incident hf₁inc
  obtain ⟨x₂, -, hf₂eq⟩ := edge_track_from_incident hf₂inc
  have hb₁x₁ : H.Adj b₁ x₁ := H.mem_edgeSet.mp (hf₁eq ▸ hf₁inc.1)
  have hb₂x₂ : H.Adj b₂ x₂ := H.mem_edgeSet.mp (hf₂eq ▸ hf₂inc.1)
  have hbb₁A : H.Adj b b₁ := H.mem_edgeSet.mp (he₁eq ▸ he₁inc.1)
  have hbb₂A : H.Adj b b₂ := H.mem_edgeSet.mp (he₂eq ▸ he₂inc.1)
  have hbb₃A : H.Adj b b₃ := H.mem_edgeSet.mp (he₃eq ▸ he₃inc.1)
  have hx₁b : x₁ ≠ b := fun h =>
    Set.disjoint_left.mp hXX₁ hf₁X (by rw [hf₁eq, h, Sym2.eq_swap, ← he₁eq]; exact he₁X₁)
  have hx₁b₃ : x₁ ≠ b₃ := fun h => no_triangle_of_bipartite hsub.2 hbb₁A.symm hbb₃A (h ▸ hb₁x₁)
  have hx₂b₃ : x₂ ≠ b₃ := fun h => no_triangle_of_bipartite hsub.2 hbb₂A.symm hbb₃A (h ▸ hb₂x₂)
  have hx₁x₂ : x₁ ≠ x₂ := fun hxeq => by
    have hb₂x₁ : b₂ ≠ x₁ := hxeq ▸ hb₂x₂.ne
    have hnd : [b₁, b, b₂, x₁].Nodup := by
      simp [hbb₁.symm, hb₁b₂, hb₁x₁.ne, hbb₂, hx₁b.symm, hb₂x₁]
    exact no_mixed_four_cycle_of_odd_antipath G hG H hsub.2 K φ Y hYmajor hmin y₁ y₂ Q hQ hQY
      hy hQodd b₁ b b₂ x₁ hnd hbb₁A.symm hbb₂A (hxeq ▸ hb₂x₂) hb₁x₁.symm hbV
      (by simpa [he₁eq, Sym2.eq_swap] using he₁X₁) (by simpa [he₂eq] using he₂X₂)
      (by simpa [hf₂eq, hxeq] using hf₂X) (by simpa [hf₁eq, Sym2.eq_swap] using hf₁X)
  obtain ⟨-, -, ⟨g₁, hg₁, -⟩, ⟨g₂, hg₂, -⟩⟩ :=
    triad_facts G n H K φ Y hmin y₁ y₂ Q hQ hQY hy b₃ htriad₃
  obtain ⟨hx₁b₃A, hx₁b₃X⟩ := adj_and_noncomplete_to_third_end hG hsub.2 hYmajor hQ hQY hy hQodd
    hXX₁ hXX₂ hbb₃A hbb₁A hb₁b₃ hx₁b₃ hf₁eq hf₁X hg₁ hg₂
  obtain ⟨hx₂b₃A, hx₂b₃X⟩ := adj_and_noncomplete_to_third_end hG hsub.2 hYmajor hQ hQY hy hQodd
    hXX₁ hXX₂ hbb₃A hbb₂A hb₂b₃ hx₂b₃ hf₂eq hf₂X hg₁ hg₂
  exact ⟨x₁, x₂, hf₁eq, hf₂eq, hx₁x₂, hb₁x₁, hb₂x₂, hx₁b₃A, hx₂b₃A, hx₁b₃X, hx₂b₃X⟩

/-- If `Q` is odd, the three branches at `b` are single edges, and `ShortBranchConfiguration` holds,
then `J` is `K₃,₃`, `L(H)` is degenerate, and a `J`-enlargement appears in `Gᶜ`. So
`MajorAttachmentOutcome` holds. -/
theorem majorAttachmentOutcome_of_short_branches
    {V : Type*} (G : SimpleGraph V) (hG : IsBerge G)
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
    (hQodd : Odd (pathLength Q))
    (b : Fin n) (e₁ e₂ e₃ : Sym2 (Fin n)) (B₁ B₂ B₃ : List (Fin n))
    (b₁ b₂ b₃ : Fin n)
    (hbc : BranchChoice G H K φ Y y₁ y₂ b e₁ e₂ e₃ B₁ B₂ B₃ b₁ b₂ b₃)
    (f₁ f₂ f₃ : Sym2 (Fin n))
    (hf : BranchEndEdgeChoice G H K φ Y B₁ B₂ B₃ b₁ b₂ b₃ f₁ f₂ f₃)
    (htriad : Triad G H K φ Y b)
    (htriad₃ : Triad G H K φ Y b₃)
    (hB₁ : pathLength B₁ = 1) (hB₂ : pathLength B₂ = 1)
    (hB₃ : pathLength B₃ = 1)
    (hskeleton : ∃ x₁ x₂ : Fin n,
      ShortBranchConfiguration G H K φ Y b₁ b₂ b₃ x₁ x₂ f₁ f₂) :
    Nonempty (J ≃g completeBipartiteGraph (Fin 3) (Fin 3)) ∧
      DegenerateAppearance J H ∧
      ∃ (m' : ℕ) (J' : SimpleGraph (Fin m')),
        IsJEnlargement J J' ∧ Appears Gᶜ J' := by
  classical
  obtain ⟨x₁, x₂, hf₁eq, hf₂eq, hx₁x₂, hb₁x₁, hb₂x₂, hx₁b₃, hx₂b₃, _, _⟩ := hskeleton
  let a : Fin 3 → Fin n := ![b, x₁, x₂]
  let c : Fin 3 → Fin n := ![b₁, b₂, b₃]
  obtain ⟨ha, hc, hcross, hta, htc⟩ := k33_labelling_of_short_branches
    G hG m J hJ n H K hsub φ Y hYmajor hmin y₁ y₂ Q hQ hQY hy hQodd
    b e₁ e₂ e₃ B₁ B₂ B₃ b₁ b₂ b₃ hbc f₁ f₂ f₃ hf htriad htriad₃
    hB₁ hB₂ hB₃ x₁ x₂ hf₁eq hf₂eq hx₁x₂ hb₁x₁ hb₂x₂ hx₁b₃ hx₂b₃
  have hda : ∀ i, (H.neighborSet (a i)).ncard = 3 := fun i =>
    (triad_facts G n H K φ Y hmin y₁ y₂ Q hQ hQY hy (a i) (hta i)).1
  have hdc : ∀ i, (H.neighborSet (c i)).ncard = 3 := fun i =>
    (triad_facts G n H K φ Y hmin y₁ y₂ Q hQ hQY hy (c i) (htc i)).1
  have hident := degenerate_of_cubic_bipartition J hJ H hsub
    a c ha hc hcross hda hdc
  obtain ⟨_, _, _, hd1, hd2, hd12, hs1, hs2⟩ :=
    completeEdges_extraEdges_disjoint_saturate G H K φ Y hmin y₁ y₂ Q hQ hQY hy
  rcases hbc with ⟨_, _, _, he₁X₁, _, he₂X₂, _, _, _,
    _, he₁B₁, hfrom₁, _, he₂B₂, hfrom₂, _, _, _⟩
  have he₁eq : e₁ = s(b, b₁) := by
    rwa [trackEdges_eq_singleton_of_length_one hfrom₁ hB₁] at he₁B₁
  have he₂eq : e₂ = s(b, b₂) := by
    rwa [trackEdges_eq_singleton_of_length_one hfrom₂ hB₂] at he₂B₂
  obtain ⟨⟨hf₁X, -, -⟩, ⟨hf₂X, -, -⟩, -⟩ := hf
  have hclasses := k33_edge_classes_of_triads G H K φ Y y₁ y₂ a c ha hc
    hcross hta htc hd1 hd2 hd12 hs1 hs2
    (by
      simpa only [a, c, he₁eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        using he₁X₁)
    (by
      simpa only [a, c, he₂eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        using he₂X₂)
    (by simpa [a, c, hf₁eq, Sym2.eq_swap] using hf₁X)
    (by simpa [a, c, hf₂eq, Sym2.eq_swap] using hf₂X)
  refine ⟨hident.1, hident.2, 6, k33ModelEnlarged,
    isJEnlargement_k33ModelEnlarged J hident.1, ?_⟩
  exact k33_enlargement_appears_compl G H K φ Y
    (fun y hy => (hYmajor y hy).1) Q y₁ y₂ hQ hQY hQodd a c ha hc hcross hclasses

end PaperLib.PerfectGraph
