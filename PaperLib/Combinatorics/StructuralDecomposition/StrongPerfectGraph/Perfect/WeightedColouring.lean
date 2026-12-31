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
import PaperLib.Combinatorics.SimpleGraph.WeakPerfect.Replication
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Perfect.CliqueNumber
import Mathlib.Tactic.TypeStar

/-!
# Weighted colourings of perfect graphs

Give each vertex `z` of a perfect graph `K` a weight `w z`. If every clique has total weight at
most `n`, then each vertex `z` can be given a set of `w z` colours out of `n`, such that adjacent
vertices get disjoint sets. To see this, replace each vertex `z` by a clique of `w z` copies. The
new graph is perfect (`SimpleGraph.IsPerfect.cliqueReplication`), so it has a colouring with `n`
colours.

The main result is about a perfect graph induced on the union of two disjoint sets `X` and `S`,
where the vertices of `X` have weight one. If every clique has total weight at most `n`, then `X`
gets a colouring with `n` colours, and every vertex of `S` gets a set of colours that no neighbour
in `X` uses.

## Main results

* `exists_colouring_and_sets`: the colouring of `X` and the sets of colours on `S`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open scoped Finset

variable {V : Type*} {G : SimpleGraph V}

/-- Let `K` be a perfect graph with weights `w`, and suppose every clique has total weight at most
`n`. Then each vertex `z` can be given a set of `w z` colours out of `n` so that adjacent vertices
get disjoint sets. -/
private theorem exists_weighted_colouring {W : Type*} [Finite W] {K : SimpleGraph W}
    (hK : K.IsPerfect) (w : W → ℕ) {n : ℕ}
    (hw : ∀ Q : Finset W, K.IsClique (Q : Set W) → ∑ z ∈ Q, w z ≤ n) :
    ∃ φ : W → Set (Fin n), (∀ z, (φ z).ncard = w z) ∧ ∀ x y, K.Adj x y → Disjoint (φ x) (φ y) := by
  classical
  -- a clique `R` of the replicated graph has at most `w z` copies of each vertex `z`
  have hle : (K.cliqueReplication w).cliqueNum ≤ n := by
    obtain ⟨R, hR⟩ := SimpleGraph.exists_isNClique_cliqueNum (G := K.cliqueReplication w)
    calc (K.cliqueReplication w).cliqueNum = #R := hR.card_eq.symm
      _ ≤ #((R.image Sigma.fst).sigma fun z => (Finset.univ : Finset (Fin (w z)))) :=
          Finset.card_le_card fun p hp =>
            Finset.mem_sigma.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_univ _⟩
      _ = ∑ z ∈ R.image Sigma.fst, w z := by simp
      _ ≤ n := by
          refine hw _ ?_
          rw [Finset.coe_image]
          rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hne
          exact (SimpleGraph.cliqueReplication_adj.mp (hR.isClique hp hq fun h => hne (h ▸ rfl)))
            |>.resolve_left fun h => hne h.1
  obtain ⟨color⟩ := (colorable_cliqueNum_of_isPerfect _ (hK.cliqueReplication w)).mono hle
  refine ⟨fun z => Set.range fun i : Fin (w z) => color ⟨z, i⟩, fun z => ?_, fun x y hxy => ?_⟩
  · -- the copies of `z` form a clique, so they get `w z` different colours
    have hinj : Function.Injective fun i : Fin (w z) => color ⟨z, i⟩ := fun i j hij =>
      by_contra fun hne => color.valid (v := ⟨z, i⟩) (w := ⟨z, j⟩)
        (SimpleGraph.cliqueReplication_adj.mpr (Or.inl ⟨rfl, fun h => hne (Fin.ext h)⟩)) hij
    rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin]
  · rw [Set.disjoint_left]
    rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
    exact color.valid (v := ⟨x, i⟩) (w := ⟨y, j⟩)
      (SimpleGraph.cliqueReplication_adj.mpr (Or.inr hxy)) hj.symm

/-- Let `G` restricted to `X ∪ S` be perfect with `X` and `S` disjoint, let `w` be weights on `S`,
and suppose that `ω(N)` plus the total weight of `L` is at most `n` for every clique `L` inside `S`
and every set `N ⊆ X` of common neighbours of `L`. Then there are a colouring of `G` restricted to
`X` with `n` colours, and a set of `w z` colours for each `z ∈ S`, such that adjacent vertices of
`S` get disjoint sets, and the colour of a vertex of `X` is not in the set of a neighbour in `S`. -/
theorem exists_colouring_and_sets [Finite V] {X S : Set V} (hXS : Disjoint X S)
    (hperf : (G.induce (X ∪ S)).IsPerfect) (w : V → ℕ) {n : ℕ}
    (hw : ∀ L : Finset V, (L : Set V) ⊆ S → G.IsClique (L : Set V) → ∀ N ⊆ X,
      (∀ x ∈ N, ∀ z ∈ L, G.Adj x z) → (G.induce N).cliqueNum + ∑ z ∈ L, w z ≤ n) :
    ∃ (c : (G.induce X).Coloring (Fin n)) (φ : V → Set (Fin n)), (∀ z ∈ S, (φ z).ncard = w z) ∧
      (∀ x ∈ S, ∀ y ∈ S, G.Adj x y → Disjoint (φ x) (φ y)) ∧
      ∀ (x : V) (hx : x ∈ X), ∀ z ∈ S, G.Adj x z → c ⟨x, hx⟩ ∉ φ z := by
  classical
  have hSX : ∀ {z}, z ∈ S → z ∉ X := fun hz hzX => Set.disjoint_left.mp hXS hzX hz
  obtain ⟨φ, hφw, hφ⟩ := exists_weighted_colouring hperf (fun z => if ↑z ∈ X then 1 else w z)
    (n := n) fun Q hQ => by
      -- split the clique `Q` into its part in `X` and its part `L` in `S`
      have hQ' : G.IsClique (Q.map (Function.Embedding.subtype _) : Set V) := by
        rw [Finset.coe_map]
        rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
        exact hQ hx hy fun h => hne (h ▸ rfl)
      have hsub : ∀ z ∈ Q.map (Function.Embedding.subtype _), z ∈ X ∪ S := fun z hz =>
        Finset.property_of_mem_map_subtype Q hz
      refine (Finset.sum_map Q (Function.Embedding.subtype _)
        fun z => if z ∈ X then 1 else w z).symm.trans_le ?_
      generalize Q.map (Function.Embedding.subtype _) = R at hQ' hsub ⊢
      rw [Finset.sum_ite, Finset.sum_const, smul_eq_mul, mul_one]
      refine le_trans (Nat.add_le_add_right (card_le_cliqueNum_induce G subset_rfl
        (hQ'.subset (Finset.coe_subset.mpr (Finset.filter_subset _ _)))) _)
        (hw {z ∈ R | z ∉ X} (fun z hz => ?_)
          (hQ'.subset (Finset.coe_subset.mpr (Finset.filter_subset _ _)))
          _ (fun x hx => (Finset.mem_filter.mp hx).2) fun x hx z hz => ?_)
      · obtain ⟨hzR, hzX⟩ := Finset.mem_filter.mp hz
        exact (hsub z hzR).resolve_left hzX
      · obtain ⟨hxR, hxX⟩ := Finset.mem_filter.mp hx
        obtain ⟨hzR, hzX⟩ := Finset.mem_filter.mp hz
        exact hQ' hxR hzR fun h => hzX (h ▸ hxX)
  -- a vertex of `X` has one colour
  have hone : ∀ x : X, ∃ c, φ ⟨x, Set.mem_union_left S x.property⟩ = {c} := fun x =>
    Set.ncard_eq_one.mp ((hφw _).trans (ite_eq_left x.property))
  choose c hc using hone
  obtain ⟨ψ, hψ⟩ : ∃ ψ : V → Set (Fin n), ∀ (z : V) (hz : z ∈ S),
      ψ z = φ ⟨z, Set.mem_union_right X hz⟩ :=
    ⟨fun z => if hz : z ∈ S then φ ⟨z, Set.mem_union_right X hz⟩ else ∅,
      fun z hz => dite_eq_left hz⟩
  refine ⟨SimpleGraph.Coloring.mk c fun {x y} hxy h => ?_, ψ, fun z hz => ?_,
    fun x hx y hy hxy => ?_, fun x hx z hz hxz h => ?_⟩
  · have hdisj := hφ ⟨x, Set.mem_union_left S x.property⟩ ⟨y, Set.mem_union_left S y.property⟩ hxy
    rw [hc, hc, h] at hdisj
    exact Set.disjoint_singleton.mp hdisj rfl
  · rw [hψ z hz, hφw]
    exact ite_eq_right (hSX hz)
  · rw [hψ x hx, hψ y hy]
    exact hφ _ _ hxy
  · have hdisj := hφ ⟨x, Set.mem_union_left S hx⟩ ⟨z, Set.mem_union_right X hz⟩ hxz
    rw [hc ⟨x, hx⟩, Set.disjoint_singleton_left, ← hψ z hz] at hdisj
    exact hdisj h

end PaperLib.PerfectGraph
