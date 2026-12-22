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
import TauCeti.Combinatorics.SimpleGraph.Clique.Basic
import PaperLib.Combinatorics.HereditaryGraph.ChiBounded
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Anticomponent
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Components
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.MinimumImperfect.BalancedSkew.ComponentSplit
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Perfect.CliqueNumber
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Perfect.CliqueNumberUnion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Perfect.MinimumImperfect.NotColourable
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Perfect.MinimumImperfect.SmallerPerfect
import Mathlib.Tactic.TypeStar

/-!
# Minimum imperfect graphs have no balanced skew partition

Suppose `(A, B)` is a balanced skew partition of a minimum imperfect graph `G` whose largest clique
has `t` vertices. Choose an anticomponent `B₁` of `B`, and let `s` be the size of its largest
clique, so that `s < t`. The proof splits the vertices into two sets, one containing `B₁` and the
other containing the rest of `B`, so that the first has clique number `s` and the second has clique
number at most `t - s`. Both sets are smaller than `G`, so they induce perfect graphs. Colouring
them with `s` and `t - s` colours gives a colouring of `G` with `t` colours, which is impossible for
a minimum imperfect graph.

## Main results

* `not_admitsBalancedSkewPartition_of_minimumImperfect`: no balanced skew partition

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 1.5)
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}
/-- In `not_admitsBalancedSkewPartition_of_minimumImperfect`, the sets `C` and `D` cover the vertex
set, and neither of them is all of it. A vertex of a component `P` of `A` lies in `f P` or in
`P \ f P`, distinct components are disjoint, and `B₁` and `B \ B₁` are nonempty. -/
private theorem union_eq_univ_and_ne_univ_of_split [Finite V] {G : SimpleGraph V}
    {A B B₁ CC DD : Set V} {f : Set V → Set V} (hcov : A ∪ B = Set.univ)
    (hdisjAB : Disjoint A B) (hB₁B : B₁ ⊆ B)
    (hfsub : ∀ P, IsComponent G A P → f P ⊆ P)
    (hmemC : ∀ x : V, x ∈ CC ↔ (x ∈ B₁ ∨ ∃ P, IsComponent G A P ∧ x ∈ f P))
    (hmemD : ∀ x : V, x ∈ DD ↔ (x ∈ B \ B₁ ∨ ∃ P, IsComponent G A P ∧ x ∈ P \ f P))
    (hB₁ne : B₁.Nonempty) (hBB₁ne : (B \ B₁).Nonempty) :
    CC ∪ DD = Set.univ ∧ CC ≠ Set.univ ∧ DD ≠ Set.univ := by
  have hdisjCD : Disjoint CC DD := by
    rw [Set.disjoint_left]
    intro x hxC hxD
    rcases (hmemC x).mp hxC with hxB₁ | ⟨P, hP, hxfP⟩
    · rcases (hmemD x).mp hxD with hxBB₁ | ⟨Q, hQ, hxQ⟩
      · exact hxBB₁.2 hxB₁
      · exact Set.disjoint_left.mp hdisjAB (hQ.1 hxQ.1) (hB₁B hxB₁)
    · rcases (hmemD x).mp hxD with hxBB₁ | ⟨Q, hQ, hxQ⟩
      · exact Set.disjoint_left.mp hdisjAB (hP.1 (hfsub P hP hxfP)) hxBB₁.1
      · -- Distinct components are disjoint, so `x ∈ f P ⊆ P` and `x ∈ Q` force `P = Q`.
        by_cases hPQ : P = Q
        · subst hPQ
          exact hxQ.2 hxfP
        · exact Set.disjoint_left.mp
            (disjoint_of_isComponent G hP hQ hPQ)
            (hfsub P hP hxfP) hxQ.1
  refine ⟨?_, ?_, ?_⟩
  · refine Set.eq_univ_of_forall (fun x => ?_)
    have hx : x ∈ A ∪ B := by rw [hcov]; exact Set.mem_univ x
    rcases (Set.mem_union x A B).mp hx with hxA | hxB
    · obtain ⟨P, hP, hxP⟩ := exists_isComponent_mem G A hxA
      by_cases hxf : x ∈ f P
      · exact Or.inl ((hmemC x).mpr (Or.inr ⟨P, hP, hxf⟩))
      · exact Or.inr ((hmemD x).mpr (Or.inr ⟨P, hP, hxP, hxf⟩))
    · by_cases hxB₁ : x ∈ B₁
      · exact Or.inl ((hmemC x).mpr (Or.inl hxB₁))
      · exact Or.inr ((hmemD x).mpr (Or.inl ⟨hxB, hxB₁⟩))
  · obtain ⟨v, hv⟩ := hBB₁ne
    intro h
    have hvC : v ∈ CC := by rw [h]; exact Set.mem_univ v
    exact Set.disjoint_left.mp hdisjCD hvC ((hmemD v).mpr (Or.inl hv))
  · obtain ⟨v, hv⟩ := hB₁ne
    intro h
    have hvD : v ∈ DD := by rw [h]; exact Set.mem_univ v
    exact Set.disjoint_left.mp hdisjCD ((hmemC v).mpr (Or.inl hv)) hvD

/-- A minimum imperfect graph admits no balanced skew partition. This is statement 1.5 of
Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem not_admitsBalancedSkewPartition_of_minimumImperfect [Finite V] (G : SimpleGraph V) (hG :
    MinimumImperfect G) :
    ¬ AdmitsBalancedSkewPartition G := by
  classical
  -- let `(A, B)` be a balanced skew partition of `G`
  rintro ⟨A, B, hAB⟩
  obtain ⟨hcov, hdisjAB, hAnc, hBna⟩ := hAB.1
  -- `A` and `B` are nonempty (`∅` is connected and anticonnected).
  have hAne : A.Nonempty := by
    rcases Set.eq_empty_or_nonempty A with rfl | h
    · exact absurd (by intro u v; exact absurd u.property (Set.notMem_empty _)) hAnc
    · exact h
  have hBne : B.Nonempty := by
    rcases Set.eq_empty_or_nonempty B with rfl | h
    · exact absurd (by intro u v; exact absurd u.property (Set.notMem_empty _)) hBna
    · exact h
  -- take an anticomponent `B₁` of `B`
  obtain ⟨b, hb⟩ := hBne
  obtain ⟨B₁, hB₁c, hbB₁⟩ := exists_isComponent_mem Gᶜ B hb
  have hB₁ : IsAnticomponent G B B₁ := hB₁c
  -- `s := ω(B₁)`, `t := ω(A ∪ B)`, and `s < t`.
  have hst : (G.induce B₁).cliqueNum < (G.induce (A ∪ B)).cliqueNum :=
    lt_of_lt_of_le (cliqueNum_lt_of_isAnticomponent G hB₁ hBna)
      (cliqueNum_induce_mono G Set.subset_union_right)
  have hsplit : ∀ P : Set V, IsComponent G A P →
      ∃ C : Set V, C ⊆ P ∧
        (G.induce (C ∪ B₁)).cliqueNum = (G.induce B₁).cliqueNum ∧
        (G.induce ((P \ C) ∪ (B \ B₁))).cliqueNum ≤
          (G.induce (A ∪ B)).cliqueNum - (G.induce B₁).cliqueNum :=
    fun P hP => exists_subset_cliqueNum_split hG hAB hB₁ hP
  choose! f hfsub hfC hfD using hsplit
  -- Let `C = B₁ ∪ C₁ ∪ ⋯ ∪ C_m` and `D = V(G) \ C`. Written out, `D` is the set
  -- `(B \ B₁) ∪ ⋃_P (P \ C_P)`.
  obtain ⟨CC, hCC⟩ :
      ∃ X : Set V, X = B₁ ∪ ⋃ P ∈ {Q : Set V | IsComponent G A Q}, f P := ⟨_, rfl⟩
  obtain ⟨DD, hDD⟩ :
      ∃ X : Set V, X = (B \ B₁) ∪ ⋃ P ∈ {Q : Set V | IsComponent G A Q}, (P \ f P) :=
    ⟨_, rfl⟩
  have hmemC : ∀ x : V, x ∈ CC ↔ (x ∈ B₁ ∨ ∃ P, IsComponent G A P ∧ x ∈ f P) := by
    intro x
    rw [hCC]
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  have hmemD : ∀ x : V,
      x ∈ DD ↔ (x ∈ B \ B₁ ∨ ∃ P, IsComponent G A P ∧ x ∈ P \ f P) := by
    intro x
    rw [hDD]
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  -- there are no edges between different anticomponents of `A`, so `ω(C) = s`
  have hCle : (G.induce CC).cliqueNum ≤ (G.induce B₁).cliqueNum := by
    rw [hCC]
    refine cliqueNum_union_iUnion_le
      (R := B₁) (f := f) (k := (G.induce B₁).cliqueNum) G hAne
      (fun P hP => hfsub P hP) (fun P hP => ?_)
    rw [Set.union_comm B₁ (f P)]
    exact le_of_eq (hfC P hP)
  have hB₁sub : B₁ ⊆ CC := by rw [hCC]; exact Set.subset_union_left
  have hCeq : (G.induce CC).cliqueNum = (G.induce B₁).cliqueNum :=
    le_antisymm hCle (cliqueNum_induce_mono G hB₁sub)
  -- in the same way `ω(D) ≤ t - s`
  have hDle : (G.induce DD).cliqueNum ≤
      (G.induce (A ∪ B)).cliqueNum - (G.induce B₁).cliqueNum := by
    rw [hDD]
    refine cliqueNum_union_iUnion_le
      (R := B \ B₁) (f := fun P => P \ f P)
      (k := (G.induce (A ∪ B)).cliqueNum - (G.induce B₁).cliqueNum) G hAne
      (fun P _ => Set.sdiff_subset) (fun P hP => ?_)
    rw [Set.union_comm (B \ B₁) (P \ f P)]
    exact hfD P hP
  -- `C` and `D` partition `V(G)` into proper subsets, because `B₁` and `B \ B₁` are nonempty
  obtain ⟨hcovCD, hCuniv, hDuniv⟩ := union_eq_univ_and_ne_univ_of_split hcov hdisjAB hB₁c.1 hfsub
    hmemC hmemD (nonempty_of_isAnticomponent G hB₁ hBna)
    (sdiff_nonempty_of_isAnticomponent G hB₁ hBna)
  -- `G|C` and `G|D` are both perfect
  have hpC := isPerfect_induce_of_ne_univ hG hCuniv
  have hpD := isPerfect_induce_of_ne_univ hG hDuniv
  -- by perfection, `C` is `s`-colourable and `D` is `(t - s)`-colourable
  have hcolC : (G.induce CC).Colorable ((G.induce B₁).cliqueNum) :=
    SimpleGraph.Colorable.mono (le_of_eq hCeq)
      (colorable_cliqueNum_of_isPerfect (G.induce CC) hpC)
  have hcolD : (G.induce DD).Colorable
      ((G.induce (A ∪ B)).cliqueNum - (G.induce B₁).cliqueNum) :=
    SimpleGraph.Colorable.mono hDle
      (colorable_cliqueNum_of_isPerfect (G.induce DD) hpD)
  -- combining the two colourings colours `G` with `t` colours
  have hcolG : G.Colorable ((G.induce (A ∪ B)).cliqueNum) := by
    have h := SimpleGraph.colorable_of_union_induce
      (fun v => Set.eq_univ_iff_forall.mp hcovCD v) hcolC hcolD
    rwa [Nat.add_sub_cancel' (le_of_lt hst)] at h
  -- `A ∪ B = V(G)`, so `t = ω(G)` and this contradicts
  -- `MinimumImperfectNotCliqueNumColorable.not_colorable_cliqueNum`.
  have htG : (G.induce (A ∪ B)).cliqueNum = G.cliqueNum := by
    rw [hcov]
    exact SimpleGraph.cliqueNum_congr (SimpleGraph.induceUnivIso G)
  rw [htG] at hcolG
  exact not_colorable_cliqueNum hG hcolG

end PaperLib.PerfectGraph
