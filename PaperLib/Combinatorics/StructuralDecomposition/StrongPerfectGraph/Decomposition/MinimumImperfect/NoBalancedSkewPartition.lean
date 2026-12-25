/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Anticomponent
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Components
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedSets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.MinimumImperfect.AdjoinedVertexBerge
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.MinimumImperfect.NoStarCutset
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.MinimumImperfect.SplitOverComponents
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Perfect.CliqueNumber
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Perfect.MinimumImperfect.IsoInvariance
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Perfect.MinimumImperfect.SmallerPerfect
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Perfect.WeightedColouring
import Mathlib.Tactic.TypeStar

/-!
# A minimum imperfect graph has no balanced skew partition

Suppose `(A, B)` is a balanced skew partition of a minimum imperfect graph `G`. Choose an
anticomponent `B₁` of `B`. The proof splits the vertices into two sets, one containing `B₁` and the
other containing the rest of `B`, so that the first has clique number at most `ω(B₁)` and the second
has clique number at most `ω(G) - ω(B₁)`. This is impossible, because the two sets induce perfect
graphs. It is enough to split each component `P` of `A` on its own
(`MinimumImperfect.false_of_split_components`).

For this, add to `G` a new vertex adjacent to `B₁`. The new graph is Berge, and at least two
vertices of `A` are outside `P`, so the subgraph induced on `B`, `P` and the new vertex is perfect.
We take a colouring of it in which the new vertex has a set of `ω(G) - ω(B₁)` colours, and split `P`
by these colours.

## Main results

* `MinimumImperfect.not_admitsBalancedSkewPartition`: no balanced skew partition

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 1.5)
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Finite V] {G : SimpleGraph V} {A B B₁ P : Set V}

/-- Let `(A, B)` be a skew partition of a minimum imperfect graph, and let `P` be a component of
`A`. Then at least two vertices of `A` lie outside `P`. If `a` were the only one, then `a` would
have no neighbour in `P`, so `A` would be a star cutset of the complement with centre `a`. -/
private theorem exists_two_mem_sdiff (hG : MinimumImperfect G) (hAB : IsSkewPartition G A B)
    (hP : IsComponent G A P) : ∃ a ∈ A \ P, ∃ b ∈ A \ P, a ≠ b := by
  obtain ⟨hcompl, hA, hB⟩ := hAB
  obtain ⟨a, ha⟩ : (A \ P).Nonempty :=
    Set.sdiff_nonempty.mpr fun h => hA (h.antisymm hP.subset ▸ hP.connectedSet)
  refine ⟨a, ha, by_contra fun hno => ?_⟩
  push Not at hno
  refine hG.compl.not_admitsStarCutset
    ⟨B, A, hcompl.symm, hB, a, ha.1, fun u hu hne => ⟨hne.symm, ?_⟩⟩
  exact fun h => ha.2 (hP.mem_of_adj (by_contra fun hu' => hne (hno u ⟨hu, hu'⟩).symm) ha.1 h.symm)

/-- Let `(A, B)` be a balanced skew partition of a minimum imperfect graph `G`, let `B₁` be an
anticomponent of `B`, and let `P` be a component of `A`. Then there is `C ⊆ P` with
`ω(B₁ ∪ C) ≤ ω(B₁)` and `ω((B \ B₁) ∪ (P \ C)) ≤ ω(G) - ω(B₁)`. -/
private theorem exists_subset_cliqueNum_split (hG : MinimumImperfect G)
    (hAB : IsBalancedSkewPartition G A B) (hB₁ : IsAnticomponent G B B₁) (hP : IsComponent G A P) :
    ∃ C ⊆ P, (G.induce (B₁ ∪ C)).cliqueNum ≤ (G.induce B₁).cliqueNum ∧
      (G.induce ((B \ B₁) ∪ (P \ C))).cliqueNum ≤ G.cliqueNum - (G.induce B₁).cliqueNum := by
  have hs := G.cliqueNum_induce_le B₁
  have hcn : ∀ Y : Set V, (G.induce Y).cliqueNum =
      ((G.attachCliqueGraph B₁).induce (some '' Y)).cliqueNum := fun Y =>
    SimpleGraph.cliqueNum_congr ((SimpleGraph.attachCliqueGraphSomeEmbedding G B₁).isoInduceImage Y)
  -- the new vertex with `B` and `P` gives fewer vertices than `G` has
  have hperf : ((G.attachCliqueGraph B₁).induce (some '' (B ∪ P) ∪ {none})).IsPerfect := by
    refine hG.isPerfect_of_berge_of_card_lt _
      ((berge_attachCliqueGraph hG.isBerge hAB.isCompl.sup_eq_top hAB.isBalanced hB₁).induce _) ?_
    obtain ⟨a, ha, b, hb, hab⟩ := exists_two_mem_sdiff hG hAB.toIsSkewPartition hP
    have hsub : B ∪ P ⊆ {a, b}ᶜ := by
      rintro x hx (rfl | rfl)
      exacts [hx.elim (Set.disjoint_left.mp hAB.isCompl.disjoint ha.1) ha.2,
        hx.elim (Set.disjoint_left.mp hAB.isCompl.disjoint hb.1) hb.2]
    have h₁ := Set.ncard_le_ncard hsub
    have h₂ := Set.ncard_add_ncard_compl {a, b}
    rw [Set.ncard_pair hab] at h₂
    have h₃ := Set.ncard_insert_le none (some '' (B ∪ P))
    rw [Set.ncard_image_of_injective _ (Option.some_injective V)] at h₃
    rw [Set.union_singleton, Nat.card_coe_set_eq]
    omega
  -- colour this graph with `ω(G)` colours, where the new vertex gets a set of `ω(G) - ω(B₁)`
  -- colours
  obtain ⟨c, φ, hφw, -, hcφ⟩ := exists_colouring_and_sets (n := G.cliqueNum) (by simp) hperf
    (fun _ => G.cliqueNum - (G.induce B₁).cliqueNum) fun L hL _ N hN hNadj => by
      rcases Finset.subset_singleton_iff.mp (Finset.coe_subset.mp (by simpa using hL) : L ⊆ {none})
        with rfl | rfl
      · rw [Finset.sum_empty, add_zero]
        exact (cliqueNum_induce_mono _ hN).trans
          ((hcn _).symm.trans_le (G.cliqueNum_induce_le _))
      · -- the neighbours of the new vertex are the vertices of `B₁`
        have hsub : N ⊆ some '' B₁ := fun y hy => by
          obtain ⟨x, -, rfl⟩ := hN hy
          exact ⟨x, by simpa using hNadj _ hy none (Finset.mem_singleton_self _), rfl⟩
        have := cliqueNum_induce_mono (G.attachCliqueGraph B₁) hsub
        rw [← hcn] at this
        rw [Finset.sum_singleton]
        omega
  have hT := hφw none rfl
  have hTc := (Set.ncard_add_ncard_compl (φ none)).trans (Nat.card_fin _)
  have hmem : ∀ x ∈ B ∪ P, some x ∈ some '' (B ∪ P) := fun x => Set.mem_image_of_mem some
  have hB₁T : ∀ (x : V) (hx : x ∈ B₁), c ⟨some x, hmem x (Or.inl (hB₁.subset hx))⟩ ∉ φ none :=
    fun x hx => hcφ _ _ none rfl (by simpa using hx)
  -- let `C` be the set of vertices of `P` whose colours are not among those of the new vertex
  refine ⟨{x ∈ P | ∀ hx : x ∈ B ∪ P, c ⟨some x, hmem x hx⟩ ∉ φ none}, Set.sep_subset _ _, ?_, ?_⟩
  · rw [hcn]
    refine le_trans (cliqueNum_le_ncard_of_colouring c (T := (φ none)ᶜ) ?_) (by omega)
    rintro _ ⟨x, hx | hx, rfl⟩
    exacts [⟨_, hB₁T x hx⟩, ⟨_, hx.2 (Or.inr hx.1)⟩]
  · -- the colours of a maximum clique `K` of `B₁` are not used by the vertices of the second set
    obtain ⟨K, hKB₁, hK, hKcard⟩ := exists_clique_card_eq_cliqueNum G B₁
    let col : K → Fin G.cliqueNum := fun x =>
      c ⟨some ↑x, hmem x (Or.inl (hB₁.subset (hKB₁ x.property)))⟩
    have hinj : Function.Injective col := fun x y h => by_contra fun hne =>
      c.valid (v := ⟨some ↑x, _⟩) (w := ⟨some ↑y, _⟩)
        (by simpa using hK x.property y.property fun h' => hne (Subtype.ext h')) h
    have hKc := (Set.ncard_add_ncard_compl (Set.range col)).trans (Nat.card_fin _)
    rw [Set.ncard_range_of_injective hinj, Nat.card_eq_finsetCard, hKcard] at hKc
    rw [hcn]
    refine le_trans (cliqueNum_le_ncard_of_colouring c (T := (Set.range col)ᶜ) ?_) (by omega)
    rintro _ ⟨x, hx | hx, rfl⟩
    · refine ⟨hmem x (Or.inl hx.1), ?_⟩
      rintro ⟨y, hy⟩
      exact c.valid (v := ⟨some ↑y, _⟩) (w := ⟨some x, _⟩)
        (by simpa using hB₁.complete_sdiff (hKB₁ y.property) hx) hy
    · refine ⟨hmem x (Or.inr hx.1), ?_⟩
      rintro ⟨y, hy⟩
      exact hx.2 ⟨hx.1, fun _ h => hB₁T y (hKB₁ y.property) (hy.symm ▸ h : col y ∈ φ none)⟩

/-- A minimum imperfect graph admits no balanced skew partition. This is statement 1.5 of
Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem MinimumImperfect.not_admitsBalancedSkewPartition {G : SimpleGraph V}
    (hG : MinimumImperfect G) : ¬ AdmitsBalancedSkewPartition G := by
  rintro ⟨A, B, hAB⟩
  obtain ⟨b, hb⟩ := nonempty_of_not_connected hAB.not_anticonnectedSet
  obtain ⟨B₁, hB₁, hbB₁⟩ := exists_isComponent_mem Gᶜ B hb
  exact hG.false_of_split_components hAB.isCompl (nonempty_of_not_connected hAB.not_connectedSet)
    hB₁.subset ⟨b, hbB₁⟩ ((IsAnticomponent.cliqueNum_lt hB₁ hAB.not_anticonnectedSet).trans_le
      (G.cliqueNum_induce_le B)) fun P hP => exists_subset_cliqueNum_split hG hAB hB₁ hP

end PaperLib.PerfectGraph
