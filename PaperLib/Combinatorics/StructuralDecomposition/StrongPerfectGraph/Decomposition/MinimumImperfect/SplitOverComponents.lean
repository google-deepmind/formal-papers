/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Components
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Perfect.CliqueNumber
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Perfect.MinimumImperfect.NotColourable
import Mathlib.Tactic.TypeStar

/-!
# Splitting the components of one side

Let the vertices of a minimum imperfect graph `G` be split into `A` and `B`, where `A` is nonempty,
and let `B₁` be a nonempty subset of `B`. Let `k` be a number less than `ω(G)`. Suppose each
component `P` of `A` can be split into two sets such that the first one together with `B₁` has
clique number at most `k`, and the second one together with `B \ B₁` has clique number at most
`ω(G) - k`. A clique meets at most one component of `A`, so the same bounds hold when the splits of
all components are put together. This gives two sets whose clique numbers have sum at most `ω(G)`,
which is impossible in a minimum imperfect graph (`MinimumImperfect.cliqueNum_lt_add`).

## Main results

* `MinimumImperfect.false_of_split_components`: such splits do not exist

## References

* V. Chvátal, *Star-cutsets and perfect graphs*, J. Combin. Theory Ser. B 39 (1985) 189–199,
  doi:10.1016/0095-8956(85)90049-8
* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V}

/-- Suppose `ω(R ∪ (P ∩ Z)) ≤ k` for every component `P` of a nonempty set `A`. Then
`ω(R ∪ (A ∩ Z)) ≤ k`, since a clique meets at most one component of `A`. -/
private theorem cliqueNum_union_inter_le [Finite V] {A R Z : Set V} {k : ℕ} (hA : A.Nonempty)
    (h : ∀ P, IsComponent G A P → (G.induce (R ∪ (P ∩ Z))).cliqueNum ≤ k) :
    (G.induce (R ∪ (A ∩ Z))).cliqueNum ≤ k := by
  obtain ⟨K, hKU, hK, hcard⟩ := exists_clique_card_eq_cliqueNum G (R ∪ (A ∩ Z))
  rw [← hcard]
  by_cases hKR : (K : Set V) ⊆ R
  · obtain ⟨a, ha⟩ := hA
    obtain ⟨P, hP, -⟩ := exists_isComponent_mem G A ha
    exact (card_le_cliqueNum_induce G (hKR.trans Set.subset_union_left) hK).trans (h P hP)
  · obtain ⟨x, hxK, hxR⟩ := Set.not_subset.mp hKR
    obtain ⟨P, hP, hxP⟩ := exists_isComponent_mem G A ((hKU hxK).resolve_left hxR).1
    refine (card_le_cliqueNum_induce G (fun y hy => (hKU hy).imp_right fun hyA => ⟨?_, hyA.2⟩)
      hK).trans (h P hP)
    rcases eq_or_ne x y with rfl | hne
    exacts [hxP, hP.mem_of_adj hxP hyA.1 (hK hxK hy hne)]

/-- Let `A` and `B` split the vertices of a minimum imperfect graph `G`, with `A` nonempty. Let
`B₁ ⊆ B` be nonempty, and let `k < ω(G)`. Then some component `P` of `A` has no subset `C` with
`ω(B₁ ∪ C) ≤ k` and `ω((B \ B₁) ∪ (P \ C)) ≤ ω(G) - k`. -/
theorem MinimumImperfect.false_of_split_components [Finite V] (hG : MinimumImperfect G)
    {A B B₁ : Set V} (hAB : IsCompl A B) (hA : A.Nonempty) (hB₁ : B₁ ⊆ B) (hne : B₁.Nonempty)
    {k : ℕ} (hk : k < G.cliqueNum)
    (h : ∀ P, IsComponent G A P → ∃ C ⊆ P, (G.induce (B₁ ∪ C)).cliqueNum ≤ k ∧
      (G.induce ((B \ B₁) ∪ (P \ C))).cliqueNum ≤ G.cliqueNum - k) : False := by
  choose! f hfP hf₁ hf₂ using h
  -- put the splits of the components of `A` together
  obtain ⟨Z, hZ⟩ : ∃ Z : Set V, ∀ P, IsComponent G A P → P ∩ Z = f P := by
    refine ⟨{x | ∃ P, IsComponent G A P ∧ x ∈ f P}, fun P hP => Set.ext fun x => ⟨?_, fun hx =>
      ⟨hfP P hP hx, P, hP, hx⟩⟩⟩
    rintro ⟨hxP, Q, hQ, hx⟩
    obtain rfl : P = Q := by_contra fun hne =>
      Set.disjoint_left.mp (hP.disjoint hQ hne) hxP (hfP Q hQ hx)
    exact hx
  have h₁ := cliqueNum_union_inter_le (R := B₁) (Z := Z) hA fun P hP => by
    rw [hZ P hP]
    exact hf₁ P hP
  have h₂ := cliqueNum_union_inter_le (R := B \ B₁) (Z := Zᶜ) hA fun P hP => by
    rw [← Set.sdiff_eq, ← Set.sdiff_self_inter (s := P), hZ P hP]
    exact hf₂ P hP
  have hcompl : (B₁ ∪ (A ∩ Z))ᶜ = (B \ B₁) ∪ (A ∩ Zᶜ) := by
    ext x
    rcases (hAB.sup_eq_top.superset (Set.mem_univ x) : x ∈ A ∪ B) with hx | hx
    · have hxB := Set.disjoint_left.mp hAB.disjoint hx
      have hxB₁ : x ∉ B₁ := fun h => hxB (hB₁ h)
      simp [hx, hxB, hxB₁]
    · have hxA := Set.disjoint_right.mp hAB.disjoint hx
      simp [hx, hxA]
  have hlt := hG.cliqueNum_lt_add (hne.mono Set.subset_union_left) (X := B₁ ∪ (A ∩ Z))
    (Set.nonempty_compl.mpr fun h => ?_)
  · rw [hcompl] at hlt
    omega
  · rw [h, SimpleGraph.cliqueNum_congr (SimpleGraph.induceUnivIso G)] at h₁
    omega

end PaperLib.PerfectGraph
