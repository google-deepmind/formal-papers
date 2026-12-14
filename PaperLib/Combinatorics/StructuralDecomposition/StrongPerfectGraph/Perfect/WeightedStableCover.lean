/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs
public import Mathlib.Order.CompletePartialOrder
import PaperLib.Combinatorics.SimpleGraph.WeakPerfect.Replication
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Perfect.CliqueNumber
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Covering a perfect graph with stable sets by weight

Give each vertex `z` of a perfect graph a weight `w z`. This file shows that there are stable sets
`S 0, …, S (m - 1)`, where `m` is the largest total weight of a clique, such that each vertex `z`
lies in exactly `w z` of them. Replacing each vertex `z` by a clique of `w z` copies keeps the graph
perfect (`SimpleGraph.IsPerfect.cliqueReplication`), and a colouring of the new graph with `m`
colours gives the stable sets.

## Main results

* `exists_weighted_stable_cover`: the stable sets
* `exists_weighted_colouring`: the same fact as a colouring that gives each vertex `z` a set of
  `w z` colours

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- Let `L` be perfect with weights `w`, and let `m` be the largest total weight of a clique. Then
there are `m` stable sets such that every vertex `z` lies in exactly `w z` of them. -/
theorem exists_weighted_stable_cover
    {W : Type*} [Fintype W]
    (L : SimpleGraph W) (w : W → ℕ) (hL : L.IsPerfect) :
    let cliqueWeights : Finset ℕ :=
      (@Finset.filter (Finset W)
        (fun Q ↦ L.IsClique (Q : Set W))
        (fun _ ↦ Classical.propDecidable _)
        Finset.univ.powerset).image (fun Q ↦ ∑ z ∈ Q, w z)
    let hnonempty : cliqueWeights.Nonempty := by
      refine ⟨0, ?_⟩
      simp only [cliqueWeights, Finset.mem_image]
      refine ⟨∅, ?_, by simp⟩
      simp
    let omega_w : ℕ := cliqueWeights.max' hnonempty
    ∃ S : Fin omega_w → Set W,
      (∀ i, Set.Pairwise (S i) (fun x y ↦ ¬ L.Adj x y)) ∧
      ∀ z, {i | z ∈ S i}.ncard = w z := by
  classical
  intro cliqueWeights hnonempty omega_w
  -- `Lw` replaces each vertex `z` by a clique of `w z` copies `⟨z, i⟩`
  let Lw := L.cliqueReplication w
  obtain ⟨R, hR⟩ := SimpleGraph.exists_isNClique_cliqueNum (G := Lw)
  -- the vertices with a copy in the largest clique `R` form a clique of `L`
  let Q : Finset W := R.image Sigma.fst
  have hQclique : L.IsClique (Q : Set W) := by
    intro x hx y hy hxy
    simp only [Q, Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx hy
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    have hab : a ≠ b := fun e ↦ hxy (congrArg Sigma.fst e)
    exact (SimpleGraph.cliqueReplication_adj.mp (hR.1 ha hb hab)).resolve_left
      (fun h ↦ hxy h.1)
  -- `R` has at most `w z` copies of each such vertex `z`
  have hRcard : R.card ≤ ∑ z ∈ Q, w z := by
    calc R.card ≤ (Q.sigma fun z ↦ (Finset.univ : Finset (Fin (w z)))).card :=
          Finset.card_le_card fun p hp ↦
            Finset.mem_sigma.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_univ _⟩
      _ = ∑ z ∈ Q, w z := by simp
  have hQweight_mem : (∑ z ∈ Q, w z) ∈ cliqueWeights := by
    refine Finset.mem_image.mpr ⟨Q, ?_, rfl⟩
    simpa [cliqueWeights] using hQclique
  have hcliqueNum_le : Lw.cliqueNum ≤ omega_w := by
    rw [← hR.2]
    exact hRcard.trans (Finset.le_max' cliqueWeights (∑ z ∈ Q, w z) hQweight_mem)
  obtain ⟨color⟩ :=
    (colorable_cliqueNum_of_isPerfect Lw (hL.cliqueReplication w)).mono hcliqueNum_le
  refine ⟨fun c ↦ {z | ∃ i, color ⟨z, i⟩ = c}, ?_, fun z ↦ ?_⟩
  · rintro c x ⟨i, hi⟩ y ⟨j, hj⟩ - hxy
    exact color.valid (SimpleGraph.cliqueReplication_adj.mpr (Or.inr hxy)) (hi.trans hj.symm)
  · -- the copies of `z` form a clique, so they get `w z` different colours
    have hinj : Function.Injective fun i : Fin (w z) ↦ color ⟨z, i⟩ := by
      intro i j hij
      by_contra hne
      have hadj : Lw.Adj ⟨z, i⟩ ⟨z, j⟩ :=
        SimpleGraph.cliqueReplication_adj.mpr (Or.inl ⟨rfl, fun h ↦ hne (Fin.ext h)⟩)
      exact color.valid hadj hij
    change (Set.range fun i : Fin (w z) ↦ color ⟨z, i⟩).ncard = w z
    rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Let `L` be perfect with weights `w`, and suppose every clique of `L` has total weight at most
`n`. Then each vertex `z` can be given a set of `w z` colours out of `n` so that adjacent vertices
get disjoint sets. -/
theorem exists_weighted_colouring {W : Type*} [Finite W] (L : SimpleGraph W) (hL : L.IsPerfect)
    (w : W → ℕ) (n : ℕ) (hw : ∀ Q : Finset W, L.IsClique (Q : Set W) → ∑ z ∈ Q, w z ≤ n) :
    ∃ P : W → Set (Fin n), (∀ z, (P z).ncard = w z) ∧
      ∀ x y, L.Adj x y → Disjoint (P x) (P y) := by
  have := Fintype.ofFinite W
  have hcov := exists_weighted_stable_cover L w hL
  extract_lets cliqueWeights hne m at hcov
  obtain ⟨S, hstable, hcount⟩ := hcov
  have hm : m ≤ n := by
    obtain ⟨Q, hQ, hQw⟩ := Finset.mem_image.mp (Finset.max'_mem cliqueWeights hne)
    exact hQw.symm.trans_le
      (hw Q (@Finset.mem_filter _ _ (fun _ ↦ Classical.propDecidable _) _ _ |>.mp hQ).2)
  refine ⟨fun z => Fin.castLE hm '' {i | z ∈ S i}, fun z => ?_, fun x y hxy => ?_⟩
  · rw [Set.ncard_image_of_injective _ (Fin.castLE_injective hm)]
    exact hcount z
  · rw [Set.disjoint_left]
    rintro _ ⟨i, hi, rfl⟩ ⟨j, hj, hij⟩
    obtain rfl := Fin.castLE_injective hm hij
    exact hstable j hi hj hxy.ne hxy

end PaperLib.PerfectGraph
