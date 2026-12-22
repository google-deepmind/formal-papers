module

public import PaperLib.Combinatorics.SimpleGraph.Fragment
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Basic Structure, Cluster Connectivity, and Star Neighborhoods of Dual-Cube Graphs

This module develops the basic structure, cluster connectivity, and star-leaf neighborhood
theory of the $n$-dimensional dual-cube graph `SimpleGraph.dualCubeGraph n` ($D_n$):

1. **Carriers and bitstring equivalence**: `SimpleGraph.DualCubeVertex`,
   `SimpleGraph.dualCubeGraph`, decidable adjacency, the canonical $(2n - 1)$-bitstring
   equivalence `SimpleGraph.dualCubeBitstringEquiv` (`1 ≤ n`), exact vertex cardinality
   `2 ^ (2 * n - 1)`, and the class-swapping automorphism `SimpleGraph.dualCubeClassSwapIso`.
2. **Clusters, tags, and outside-neighbor involution**: `SimpleGraph.dualCubeTag`,
   `SimpleGraph.dualCubeCluster` with isomorphism `SimpleGraph.dualCubeClusterIso` to
   `SimpleGraph.hypercubeGraph (n - 1)`, and the cross-class matching involution
   `SimpleGraph.dualCubeOutside`.
3. **Structural properties**: bipartiteness (`SimpleGraph.isBipartite_dualCubeGraph`),
   $n$-regularity (`SimpleGraph.degree_dualCubeGraph`,
   `SimpleGraph.isRegularOfDegree_dualCubeGraph`), non-completeness
   (`SimpleGraph.dualCubeGraph_ne_top`), and `SimpleGraph.dualCubeTwoIsoCycleGraphEight`
   ($D_2 \simeq_g C_8$).
4. **Cluster cross-edges and connectivity**: unique cross edges between opposite-class clusters
   and subgraph cluster connectivity (`SimpleGraph.connected_induce_biUnion_dualCubeCluster`,
   `SimpleGraph.connected_dualCubeGraph`).
5. **Star-leaf sets and external neighborhoods**: `SimpleGraph.dualCubeStarLeaves`,
   `SimpleGraph.isIndepSet_dualCubeStarLeaves`, and
   `SimpleGraph.ncard_externalNeighborSet_dualCubeStarLeaves`.

## Main declarations

* `SimpleGraph.DualCubeVertex`, `SimpleGraph.dualCubeGraph`,
  `SimpleGraph.dualCubeBitstringEquiv`, `SimpleGraph.dualCubeGraph_adj_bitstring_iff`,
  `SimpleGraph.card_dualCubeVertex`, `SimpleGraph.dualCubeClassSwapIso`.
* `SimpleGraph.dualCubeTag`, `SimpleGraph.dualCubeCluster`,
  `SimpleGraph.dualCubeCluster_disjoint`, `SimpleGraph.dualCubeClusterIso`,
  `SimpleGraph.ncard_dualCubeCluster`, `SimpleGraph.dualCubeOutside`.
* `SimpleGraph.isBipartite_dualCubeGraph`, `SimpleGraph.degree_dualCubeGraph`,
  `SimpleGraph.isRegularOfDegree_dualCubeGraph`, `SimpleGraph.dualCubeGraph_ne_top`,
  `SimpleGraph.dualCubeTwoIsoCycleGraphEight`.
* `SimpleGraph.existsUnique_crossEdge_dualCubeCluster`,
  `SimpleGraph.connected_induce_biUnion_dualCubeCluster`,
  `SimpleGraph.connected_induce_compl_biUnion_dualCubeCluster`,
  `SimpleGraph.connected_dualCubeGraph`.
* `SimpleGraph.dualCubeStarLeaves`, `SimpleGraph.isIndepSet_dualCubeStarLeaves`,
  `SimpleGraph.ncard_externalNeighborSet_dualCubeStarLeaves`.

## References

* Shu-Li Zhao, Rong-Xia Hao, Eddie Cheng, *Two kinds of generalized connectivity of dual cubes*,
  arXiv:1803.10414 (2018) (source licensed under CC0 1.0).
-/

@[expose] public section

open Finset Function

namespace SimpleGraph

/-! ### 1. Carrier, Adjacency, and Bitstring Equivalence -/

section Carriers

/-- Vertices of the $n$-dimensional dual-cube graph $D_n$, represented as triples `(x, y, b)`
where `x, y : Fin (n - 1) → Bool` are the class-0 and class-1 coordinates and `b : Bool` is the
class indicator bit. -/
abbrev DualCubeVertex (n : ℕ) : Type :=
  (Fin (n - 1) → Bool) × (Fin (n - 1) → Bool) × Bool

/-- The $n$-dimensional dual-cube graph $D_n$ on `DualCubeVertex n`. -/
def dualCubeGraph (n : ℕ) : SimpleGraph (DualCubeVertex n) where
  Adj u v :=
    (u.2.2 = false ∧ v.2.2 = false ∧ u.2.1 = v.2.1 ∧ (hypercubeGraph (n - 1)).Adj u.1 v.1) ∨
    (u.2.2 = true ∧ v.2.2 = true ∧ u.1 = v.1 ∧ (hypercubeGraph (n - 1)).Adj u.2.1 v.2.1) ∨
    (u.2.2 ≠ v.2.2 ∧ u.1 = v.1 ∧ u.2.1 = v.2.1)
  symm := ⟨by
    intro u v h
    rcases h with ⟨hu, hv, hy, hadj⟩ | ⟨hu, hv, hx, hadj⟩ | ⟨hb, hx, hy⟩
    · exact Or.inl ⟨hv, hu, hy.symm, hadj.symm⟩
    · exact Or.inr (Or.inl ⟨hv, hu, hx.symm, hadj.symm⟩)
    · exact Or.inr (Or.inr ⟨hb.symm, hx.symm, hy.symm⟩)⟩
  loopless := ⟨by
    intro u h
    rcases h with ⟨_, _, _, hadj⟩ | ⟨_, _, _, hadj⟩ | ⟨hb, _, _⟩
    · exact (hypercubeGraph (n - 1)).loopless.irrefl u.1 hadj
    · exact (hypercubeGraph (n - 1)).loopless.irrefl u.2.1 hadj
    · exact hb rfl⟩

/-- Definitional expansion of `SimpleGraph.dualCubeGraph`. -/
theorem dualCubeGraph_def (n : ℕ) : dualCubeGraph n =
      { Adj := fun u v ↦
          (u.2.2 = false ∧ v.2.2 = false ∧ u.2.1 = v.2.1 ∧
            (hypercubeGraph (n - 1)).Adj u.1 v.1) ∨
          (u.2.2 = true ∧ v.2.2 = true ∧ u.1 = v.1 ∧
            (hypercubeGraph (n - 1)).Adj u.2.1 v.2.1) ∨
          (u.2.2 ≠ v.2.2 ∧ u.1 = v.1 ∧ u.2.1 = v.2.1)
        symm := ⟨by
          intro u v h
          rcases h with ⟨hu, hv, hy, hadj⟩ | ⟨hu, hv, hx, hadj⟩ | ⟨hb, hx, hy⟩
          · exact Or.inl ⟨hv, hu, hy.symm, hadj.symm⟩
          · exact Or.inr (Or.inl ⟨hv, hu, hx.symm, hadj.symm⟩)
          · exact Or.inr (Or.inr ⟨hb.symm, hx.symm, hy.symm⟩)⟩
        loopless := ⟨by
          intro u h
          rcases h with ⟨_, _, _, hadj⟩ | ⟨_, _, _, hadj⟩ | ⟨hb, _, _⟩
          · exact (hypercubeGraph (n - 1)).loopless.irrefl u.1 hadj
          · exact (hypercubeGraph (n - 1)).loopless.irrefl u.2.1 hadj
          · exact hb rfl⟩ } := rfl

/-- Adjacency characterization of `SimpleGraph.dualCubeGraph`. -/
@[simp, grind =]
theorem dualCubeGraph_adj {n : ℕ} {u v : DualCubeVertex n} :
    (dualCubeGraph n).Adj u v ↔
      (u.2.2 = false ∧ v.2.2 = false ∧ u.2.1 = v.2.1 ∧ (hypercubeGraph (n - 1)).Adj u.1 v.1) ∨
      (u.2.2 = true ∧ v.2.2 = true ∧ u.1 = v.1 ∧ (hypercubeGraph (n - 1)).Adj u.2.1 v.2.1) ∨
      (u.2.2 ≠ v.2.2 ∧ u.1 = v.1 ∧ u.2.1 = v.2.1) := Iff.rfl

/-- Decidable adjacency instance for `SimpleGraph.dualCubeGraph`. -/
instance instDecidableRelDualCubeGraphAdj (n : ℕ) : DecidableRel (dualCubeGraph n).Adj :=
  fun u v ↦ decidable_of_iff
    ((u.2.2 = false ∧ v.2.2 = false ∧ u.2.1 = v.2.1 ∧ (hypercubeGraph (n - 1)).Adj u.1 v.1) ∨
      (u.2.2 = true ∧ v.2.2 = true ∧ u.1 = v.1 ∧ (hypercubeGraph (n - 1)).Adj u.2.1 v.2.1) ∨
      (u.2.2 ≠ v.2.2 ∧ u.1 = v.1 ∧ u.2.1 = v.2.1))
    dualCubeGraph_adj.symm

/-- Canonical equivalence between `DualCubeVertex n` and $(2n - 1)$-bit binary strings for
`1 ≤ n`, placing the class-0 bits at indices `0 .. n - 2`, class-1 bits at `n - 1 .. 2n - 3`,
and the class bit at index `2n - 2`. -/
def dualCubeBitstringEquiv (n : ℕ) (hn : 1 ≤ n) :
    DualCubeVertex n ≃ (Fin (2 * n - 1) → Bool) where
  toFun v k :=
    if hk1 : k.val < n - 1 then v.1 ⟨k.val, hk1⟩
    else if hk2 : k.val < 2 * (n - 1) then v.2.1 ⟨k.val - (n - 1), by omega⟩
    else v.2.2
  invFun s :=
    (fun i ↦ s ⟨i.val, by omega⟩, fun i ↦ s ⟨(n - 1) + i.val, by omega⟩, s ⟨2 * n - 2, by omega⟩)
  left_inv := by
    rintro ⟨x, y, b⟩
    ext i
    · have hi : i.val < n - 1 := i.isLt
      simp [hi]
    · have h1 : ¬ (n - 1 + i.val < n - 1) := by omega
      have h2 : n - 1 + i.val < 2 * (n - 1) := by omega
      simp [h1, h2]
    · have h1 : ¬ (2 * n - 2 < n - 1) := by omega
      have h2 : ¬ (2 * n - 2 < 2 * (n - 1)) := by omega
      simp [h1, h2]
  right_inv s := by
    ext k
    dsimp only
    split_ifs with hk1 hk2
    · rfl
    · congr 1; exact Fin.ext (by dsimp only; omega)
    · congr 1; exact Fin.ext (by dsimp only; omega)

private lemma dualCubeBitstringEquiv_apply_lt {n : ℕ} (hn : 1 ≤ n) (v : DualCubeVertex n)
    (i : Fin (n - 1)) :
    dualCubeBitstringEquiv n hn v ⟨i.val, by omega⟩ = v.1 i := by
  have hi : i.val < n - 1 := i.isLt
  simp [dualCubeBitstringEquiv, hi]

private lemma dualCubeBitstringEquiv_apply_mid {n : ℕ} (hn : 1 ≤ n) (v : DualCubeVertex n)
    (i : Fin (n - 1)) :
    dualCubeBitstringEquiv n hn v ⟨(n - 1) + i.val, by omega⟩ = v.2.1 i := by
  have h1 : ¬ (n - 1 + i.val < n - 1) := by omega
  have h2 : n - 1 + i.val < 2 * (n - 1) := by omega
  simp [dualCubeBitstringEquiv, h1, h2]

private lemma dualCubeBitstringEquiv_apply_last {n : ℕ} (hn : 1 ≤ n) (v : DualCubeVertex n) :
    dualCubeBitstringEquiv n hn v ⟨2 * n - 2, by omega⟩ = v.2.2 := by
  have h1 : ¬ (2 * n - 2 < n - 1) := by omega
  have h2 : ¬ (2 * n - 2 < 2 * (n - 1)) := by omega
  simp [dualCubeBitstringEquiv, h1, h2]

/-- Bitstring characterization of adjacency in `SimpleGraph.dualCubeGraph n` for `1 ≤ n`. -/
theorem dualCubeGraph_adj_bitstring_iff {n : ℕ} (hn : 1 ≤ n) {u v : DualCubeVertex n} :
    (dualCubeGraph n).Adj u v ↔
      let s := dualCubeBitstringEquiv n hn u
      let t := dualCubeBitstringEquiv n hn v
      ∃ i : Fin (2 * n - 1), s i ≠ t i ∧ (∀ j, j ≠ i → s j = t j) ∧
        (i.val = 2 * n - 2 ∨
          (s ⟨2 * n - 2, by omega⟩ = false ∧ i.val < n - 1) ∨
          (s ⟨2 * n - 2, by omega⟩ = true ∧ n - 1 ≤ i.val ∧ i.val < 2 * n - 2)) := by
  dsimp only
  set s := dualCubeBitstringEquiv n hn u
  set t := dualCubeBitstringEquiv n hn v
  have hs1 (i : Fin (n - 1)) : s ⟨i.val, by omega⟩ = u.1 i :=
    dualCubeBitstringEquiv_apply_lt hn u i
  have ht1 (i : Fin (n - 1)) : t ⟨i.val, by omega⟩ = v.1 i :=
    dualCubeBitstringEquiv_apply_lt hn v i
  have hs2 (i : Fin (n - 1)) : s ⟨(n - 1) + i.val, by omega⟩ = u.2.1 i :=
    dualCubeBitstringEquiv_apply_mid hn u i
  have ht2 (i : Fin (n - 1)) : t ⟨(n - 1) + i.val, by omega⟩ = v.2.1 i :=
    dualCubeBitstringEquiv_apply_mid hn v i
  have hs3 : s ⟨2 * n - 2, by omega⟩ = u.2.2 := dualCubeBitstringEquiv_apply_last hn u
  have ht3 : t ⟨2 * n - 2, by omega⟩ = v.2.2 := dualCubeBitstringEquiv_apply_last hn v
  rw [dualCubeGraph_adj]
  constructor
  · rintro (⟨hu, hv, hy, hadj⟩ | ⟨hu, hv, hx, hadj⟩ | ⟨hb, hx, hy⟩)
    · rw [hypercubeGraph_adj] at hadj
      obtain ⟨i₀, hne, heq⟩ := hadj
      refine ⟨⟨i₀.val, by omega⟩, ?_, ?_, Or.inr (Or.inl ⟨by simpa [hs3], i₀.isLt⟩)⟩
      · simpa [hs1, ht1] using hne
      · intro j hj
        by_cases hj1 : j.val < n - 1
        · have hj' : (⟨j.val, hj1⟩ : Fin (n - 1)) ≠ i₀ :=
            fun h ↦ hj (Fin.ext (by simpa using congrArg Fin.val h))
          simpa [hs1 ⟨j.val, hj1⟩, ht1 ⟨j.val, hj1⟩] using heq ⟨j.val, hj1⟩ hj'
        · by_cases hj2 : j.val < 2 * (n - 1)
          · have hmk : (⟨(n - 1) + (j.val - (n - 1)), by omega⟩ : Fin (2 * n - 1)) = j :=
              Fin.ext (by dsimp only; omega)
            rw [← hmk, hs2 ⟨j.val - (n - 1), by omega⟩, ht2 ⟨j.val - (n - 1), by omega⟩, hy]
          · have hmk : (⟨2 * n - 2, by omega⟩ : Fin (2 * n - 1)) = j :=
              Fin.ext (by dsimp only; omega)
            rw [← hmk, hs3, ht3, hu, hv]
    · rw [hypercubeGraph_adj] at hadj
      obtain ⟨i₀, hne, heq⟩ := hadj
      refine ⟨⟨(n - 1) + i₀.val, by omega⟩, ?_, ?_,
        Or.inr (Or.inr ⟨by simpa [hs3], by dsimp only; omega, by dsimp only; omega⟩)⟩
      · simpa [hs2, ht2] using hne
      · intro j hj
        by_cases hj1 : j.val < n - 1
        · have hmk : (⟨j.val, by omega⟩ : Fin (2 * n - 1)) = j := rfl
          rw [← hmk, hs1 ⟨j.val, hj1⟩, ht1 ⟨j.val, hj1⟩, hx]
        · by_cases hj2 : j.val < 2 * (n - 1)
          · have hj' : (⟨j.val - (n - 1), by omega⟩ : Fin (n - 1)) ≠ i₀ :=
              fun h ↦ hj (Fin.ext (by
                have hv := congrArg Fin.val h; dsimp only at hv ⊢; omega))
            have hmk : (⟨(n - 1) + (j.val - (n - 1)), by omega⟩ : Fin (2 * n - 1)) = j :=
              Fin.ext (by dsimp only; omega)
            rw [← hmk, hs2 ⟨j.val - (n - 1), by omega⟩, ht2 ⟨j.val - (n - 1), by omega⟩]
            exact heq _ hj'
          · have hmk : (⟨2 * n - 2, by omega⟩ : Fin (2 * n - 1)) = j :=
              Fin.ext (by dsimp only; omega)
            rw [← hmk, hs3, ht3, hu, hv]
    · refine ⟨⟨2 * n - 2, by omega⟩, ?_, ?_, Or.inl rfl⟩
      · simpa [hs3, ht3] using hb
      · intro j hj
        have hlt : j.val < 2 * (n - 1) := by
          by_contra hge
          exact hj (Fin.ext (by dsimp only; omega))
        by_cases hj1 : j.val < n - 1
        · have hmk : (⟨j.val, by omega⟩ : Fin (2 * n - 1)) = j := rfl
          rw [← hmk, hs1 ⟨j.val, hj1⟩, ht1 ⟨j.val, hj1⟩, hx]
        · have hmk : (⟨(n - 1) + (j.val - (n - 1)), by omega⟩ : Fin (2 * n - 1)) = j :=
            Fin.ext (by dsimp only; omega)
          rw [← hmk, hs2 ⟨j.val - (n - 1), by omega⟩, ht2 ⟨j.val - (n - 1), by omega⟩, hy]
  · rintro ⟨i, hne, heq, hi | ⟨hsf, hi1⟩ | ⟨hst, hi1, hi2⟩⟩
    · refine Or.inr (Or.inr ⟨?_, ?_, ?_⟩)
      · have hmk : (⟨2 * n - 2, by omega⟩ : Fin (2 * n - 1)) = i := Fin.ext hi.symm
        rw [← hs3, ← ht3, hmk]; exact hne
      · ext j
        have hne_j : (⟨j.val, by omega⟩ : Fin (2 * n - 1)) ≠ i :=
          fun h ↦ by have hv := congrArg Fin.val h; dsimp only at hv; omega
        rw [← hs1, ← ht1]; exact heq _ hne_j
      · ext j
        have hne_j : (⟨(n - 1) + j.val, by omega⟩ : Fin (2 * n - 1)) ≠ i :=
          fun h ↦ by have hv := congrArg Fin.val h; dsimp only at hv; omega
        rw [← hs2, ← ht2]; exact heq _ hne_j
    · have hne_last : (⟨2 * n - 2, by omega⟩ : Fin (2 * n - 1)) ≠ i :=
        fun h ↦ by have hv := congrArg Fin.val h; dsimp only at hv; omega
      have hlast_eq : s ⟨2 * n - 2, by omega⟩ = t ⟨2 * n - 2, by omega⟩ := heq _ hne_last
      refine Or.inl ⟨?_, ?_, ?_, ?_⟩
      · rwa [← hs3]
      · rw [← ht3, ← hlast_eq, hsf]
      · ext j
        have hne_j : (⟨(n - 1) + j.val, by omega⟩ : Fin (2 * n - 1)) ≠ i :=
          fun h ↦ by have hv := congrArg Fin.val h; dsimp only at hv; omega
        rw [← hs2, ← ht2]; exact heq _ hne_j
      · rw [hypercubeGraph_adj]
        refine ⟨⟨i.val, hi1⟩, ?_, fun j hj ↦ ?_⟩
        · rw [← hs1, ← ht1]; exact hne
        · have hne_j : (⟨j.val, by omega⟩ : Fin (2 * n - 1)) ≠ i :=
            fun h ↦ hj (Fin.ext (by have hv := congrArg Fin.val h; dsimp only at hv ⊢; exact hv))
          rw [← hs1, ← ht1]; exact heq _ hne_j
    · have hne_last : (⟨2 * n - 2, by omega⟩ : Fin (2 * n - 1)) ≠ i :=
        fun h ↦ by have hv := congrArg Fin.val h; dsimp only at hv; omega
      have hlast_eq : s ⟨2 * n - 2, by omega⟩ = t ⟨2 * n - 2, by omega⟩ := heq _ hne_last
      refine Or.inr (Or.inl ⟨?_, ?_, ?_, ?_⟩)
      · rwa [← hs3]
      · rw [← ht3, ← hlast_eq, hst]
      · ext j
        have hne_j : (⟨j.val, by omega⟩ : Fin (2 * n - 1)) ≠ i :=
          fun h ↦ by have hv := congrArg Fin.val h; dsimp only at hv; omega
        rw [← hs1, ← ht1]; exact heq _ hne_j
      · rw [hypercubeGraph_adj]
        refine ⟨⟨i.val - (n - 1), by omega⟩, ?_, fun j hj ↦ ?_⟩
        · have hmk : (⟨(n - 1) + (i.val - (n - 1)), by omega⟩ : Fin (2 * n - 1)) = i :=
            Fin.ext (by dsimp only; omega)
          rw [← hs2 ⟨i.val - (n - 1), by omega⟩, ← ht2 ⟨i.val - (n - 1), by omega⟩, hmk]; exact hne
        · have hne_j : (⟨(n - 1) + j.val, by omega⟩ : Fin (2 * n - 1)) ≠ i :=
            fun h ↦ hj (Fin.ext (by
              have hv := congrArg Fin.val h; dsimp only at hv ⊢; omega))
          rw [← hs2, ← ht2]; exact heq _ hne_j

/-- Exact cardinality of `DualCubeVertex n` for any `n : ℕ`. -/
theorem card_dualCubeVertex_eq (n : ℕ) :
    Fintype.card (DualCubeVertex n) = 2 ^ (2 * (n - 1) + 1) := by
  simp only [DualCubeVertex, Fintype.card_prod, Fintype.card_pi, Fintype.card_bool,
    Finset.prod_const, Finset.card_fin]
  ring

/-- Exact cardinality `2 ^ (2 * n - 1)` of `DualCubeVertex n` for `1 ≤ n`. -/
theorem card_dualCubeVertex {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card (DualCubeVertex n) = 2 ^ (2 * n - 1) := by
  rw [Fintype.card_congr (dualCubeBitstringEquiv n hn)]
  simp [Fintype.card_pi]

/-- The class-swapping automorphism of `SimpleGraph.dualCubeGraph n` mapping `(x, y, b)` to
`(y, x, !b)`. -/
def dualCubeClassSwapIso (n : ℕ) : dualCubeGraph n ≃g dualCubeGraph n where
  toFun v := (v.2.1, v.1, !v.2.2)
  invFun v := (v.2.1, v.1, !v.2.2)
  left_inv v := by rcases v with ⟨x, y, b⟩; simp
  right_inv v := by rcases v with ⟨x, y, b⟩; simp
  map_rel_iff' {u v} := by
    simp only [dualCubeGraph_adj, ne_eq]
    constructor
    · rintro (⟨hu, hv, hy, hadj⟩ | ⟨hu, hv, hx, hadj⟩ | ⟨hb, hx, hy⟩)
      · exact Or.inr (Or.inl ⟨by simpa using hu, by simpa using hv, hy, hadj⟩)
      · exact Or.inl ⟨by simpa using hu, by simpa using hv, hx, hadj⟩
      · exact Or.inr (Or.inr ⟨by simpa using hb, hy, hx⟩)
    · rintro (⟨hu, hv, hy, hadj⟩ | ⟨hu, hv, hx, hadj⟩ | ⟨hb, hx, hy⟩)
      · exact Or.inr (Or.inl ⟨by simp [hu], by simp [hv], hy, hadj⟩)
      · exact Or.inl ⟨by simp [hu], by simp [hv], hx, hadj⟩
      · exact Or.inr (Or.inr ⟨by simp [hb], hy, hx⟩)

@[simp, grind =]
theorem dualCubeClassSwapIso_apply (n : ℕ) (v : DualCubeVertex n) :
    dualCubeClassSwapIso n v = (v.2.1, v.1, !v.2.2) := rfl

@[simp, grind =]
theorem dualCubeClassSwapIso_symm_apply (n : ℕ) (v : DualCubeVertex n) :
    (dualCubeClassSwapIso n).symm v = (v.2.1, v.1, !v.2.2) := rfl

@[simp]
theorem dualCubeClassSwapIso_symm (n : ℕ) :
    (dualCubeClassSwapIso n).symm = dualCubeClassSwapIso n := rfl

end Carriers

/-! ### 2. Clusters, Tags, and the Outside-Neighbor Involution -/

section ClustersAndOutside

/-- The cluster tag of a dual-cube vertex: `v.1` in class 1 (`v.2.2 = true`) and `v.2.1` in
class 0 (`v.2.2 = false`). -/
def dualCubeTag {n : ℕ} (v : DualCubeVertex n) : Fin (n - 1) → Bool :=
  if v.2.2 then v.1 else v.2.1

/-- Definitional expansion of `SimpleGraph.dualCubeTag`. -/
theorem dualCubeTag_def {n : ℕ} (v : DualCubeVertex n) :
    dualCubeTag v = if v.2.2 then v.1 else v.2.1 := rfl

@[simp, grind =]
theorem dualCubeTag_false {n : ℕ} (x y : Fin (n - 1) → Bool) :
    dualCubeTag (x, y, false) = y := rfl

@[simp, grind =]
theorem dualCubeTag_true {n : ℕ} (x y : Fin (n - 1) → Bool) :
    dualCubeTag (x, y, true) = x := rfl

theorem dualCubeTag_of_eq_false {n : ℕ} {v : DualCubeVertex n} (h : v.2.2 = false) :
    dualCubeTag v = v.2.1 := by
  simp [dualCubeTag_def, h]

theorem dualCubeTag_of_eq_true {n : ℕ} {v : DualCubeVertex n} (h : v.2.2 = true) :
    dualCubeTag v = v.1 := by
  simp [dualCubeTag_def, h]

/-- The `(n - 1)`-cube cluster in `dualCubeGraph n` of class `cls` and tag `tag`. -/
def dualCubeCluster (n : ℕ) (cls : Bool) (tag : Fin (n - 1) → Bool) : Set (DualCubeVertex n) :=
  if cls then {v | v.2.2 = true ∧ v.1 = tag} else {v | v.2.2 = false ∧ v.2.1 = tag}

/-- Definitional expansion of `SimpleGraph.dualCubeCluster`. -/
theorem dualCubeCluster_def (n : ℕ) (cls : Bool) (tag : Fin (n - 1) → Bool) :
    dualCubeCluster n cls tag =
      if cls then {v | v.2.2 = true ∧ v.1 = tag} else {v | v.2.2 = false ∧ v.2.1 = tag} := rfl

/-- General membership characterization of `SimpleGraph.dualCubeCluster`. -/
theorem mem_dualCubeCluster {n : ℕ} {cls : Bool} {tag : Fin (n - 1) → Bool}
    {v : DualCubeVertex n} :
    v ∈ dualCubeCluster n cls tag ↔ v.2.2 = cls ∧ dualCubeTag v = tag := by
  cases cls <;> cases hb : v.2.2 <;> simp [dualCubeCluster_def, dualCubeTag_def, hb]

/-- Decidable membership instance for `SimpleGraph.dualCubeCluster`. -/
instance instDecidableMemDualCubeCluster (n : ℕ) (cls : Bool) (tag : Fin (n - 1) → Bool)
    (v : DualCubeVertex n) : Decidable (v ∈ dualCubeCluster n cls tag) :=
  decidable_of_iff (v.2.2 = cls ∧ dualCubeTag v = tag) mem_dualCubeCluster.symm

@[simp, grind =]
theorem mem_dualCubeCluster_false {n : ℕ} {tag : Fin (n - 1) → Bool} {v : DualCubeVertex n} :
    v ∈ dualCubeCluster n false tag ↔ v.2.2 = false ∧ v.2.1 = tag := by
  simp [dualCubeCluster_def]

@[simp, grind =]
theorem mem_dualCubeCluster_true {n : ℕ} {tag : Fin (n - 1) → Bool} {v : DualCubeVertex n} :
    v ∈ dualCubeCluster n true tag ↔ v.2.2 = true ∧ v.1 = tag := by
  simp [dualCubeCluster_def]

@[simp]
theorem mem_dualCubeCluster_self {n : ℕ} (v : DualCubeVertex n) :
    v ∈ dualCubeCluster n v.2.2 (dualCubeTag v) :=
  mem_dualCubeCluster.2 ⟨rfl, rfl⟩

/-- Distinct `(cls, tag)` pairs define disjoint clusters in `dualCubeGraph n`. -/
theorem dualCubeCluster_disjoint {n : ℕ} {cls₁ cls₂ : Bool} {tag₁ tag₂ : Fin (n - 1) → Bool}
    (h : cls₁ ≠ cls₂ ∨ tag₁ ≠ tag₂) :
    Disjoint (dualCubeCluster n cls₁ tag₁) (dualCubeCluster n cls₂ tag₂) := by
  rw [Set.disjoint_left]
  intro v hv₁ hv₂
  rw [mem_dualCubeCluster] at hv₁ hv₂
  rcases h with hcls | htag
  · exact hcls (hv₁.1.symm.trans hv₂.1)
  · exact htag (hv₁.2.symm.trans hv₂.2)

/-- Canonical graph isomorphism between the subgraph induced on a cluster
`dualCubeCluster n cls tag` and `hypercubeGraph (n - 1)`. -/
def dualCubeClusterIso (n : ℕ) (cls : Bool) (tag : Fin (n - 1) → Bool) :
    (dualCubeGraph n).induce (dualCubeCluster n cls tag) ≃g hypercubeGraph (n - 1) :=
  match cls with
  | false =>
    { toFun := fun v ↦ v.val.1
      invFun := fun x ↦ ⟨(x, tag, false), mem_dualCubeCluster_false.2 ⟨rfl, rfl⟩⟩
      left_inv := fun v ↦ by
        have hv := mem_dualCubeCluster_false.1 v.property
        ext <;> simp [hv.1, hv.2]
      right_inv := fun _ ↦ rfl
      map_rel_iff' := fun {u v} ↦ by
        have hu := mem_dualCubeCluster_false.1 u.property
        have hv := mem_dualCubeCluster_false.1 v.property
        change (hypercubeGraph (n - 1)).Adj u.val.1 v.val.1 ↔ (dualCubeGraph n).Adj u.val v.val
        rw [dualCubeGraph_adj]
        simp [hu.1, hv.1, hu.2, hv.2] }
  | true =>
    { toFun := fun v ↦ v.val.2.1
      invFun := fun y ↦ ⟨(tag, y, true), mem_dualCubeCluster_true.2 ⟨rfl, rfl⟩⟩
      left_inv := fun v ↦ by
        have hv := mem_dualCubeCluster_true.1 v.property
        ext <;> simp [hv.1, hv.2]
      right_inv := fun _ ↦ rfl
      map_rel_iff' := fun {u v} ↦ by
        have hu := mem_dualCubeCluster_true.1 u.property
        have hv := mem_dualCubeCluster_true.1 v.property
        change (hypercubeGraph (n - 1)).Adj u.val.2.1 v.val.2.1 ↔ (dualCubeGraph n).Adj u.val v.val
        rw [dualCubeGraph_adj]
        simp [hu.1, hv.1, hu.2, hv.2] }

@[simp]
theorem dualCubeClusterIso_false_apply (n : ℕ) (tag : Fin (n - 1) → Bool)
    (v : ↥(dualCubeCluster n false tag)) :
    dualCubeClusterIso n false tag v = v.val.1 := rfl

@[simp]
theorem dualCubeClusterIso_true_apply (n : ℕ) (tag : Fin (n - 1) → Bool)
    (v : ↥(dualCubeCluster n true tag)) :
    dualCubeClusterIso n true tag v = v.val.2.1 := rfl

@[simp]
theorem dualCubeClusterIso_symm_false_apply (n : ℕ) (tag x : Fin (n - 1) → Bool) :
    ((dualCubeClusterIso n false tag).symm x).val = (x, tag, false) := rfl

@[simp]
theorem dualCubeClusterIso_symm_true_apply (n : ℕ) (tag y : Fin (n - 1) → Bool) :
    ((dualCubeClusterIso n true tag).symm y).val = (tag, y, true) := rfl

/-- Every cluster `dualCubeCluster n cls tag` has cardinality `2 ^ (n - 1)`. -/
@[simp]
theorem ncard_dualCubeCluster (n : ℕ) (cls : Bool) (tag : Fin (n - 1) → Bool) :
    (dualCubeCluster n cls tag).ncard = 2 ^ (n - 1) := by
  rw [← Nat.card_coe_set_eq, Nat.card_congr (dualCubeClusterIso n cls tag).toEquiv]
  simp [Fintype.card_pi]

theorem dualCubeClassSwapIso_image_cluster (n : ℕ) (cls : Bool) (tag : Fin (n - 1) → Bool) :
    dualCubeClassSwapIso n '' dualCubeCluster n cls tag = dualCubeCluster n (!cls) tag := by
  ext v
  simp only [Set.mem_image, dualCubeClassSwapIso_apply]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [mem_dualCubeCluster] at hw ⊢
    rcases w with ⟨wx, wy, wb⟩
    cases cls <;> cases wb <;> simp_all [dualCubeTag_def]
  · intro hv
    refine ⟨dualCubeClassSwapIso n v, ?_, by rcases v with ⟨x, y, b⟩; simp⟩
    rw [mem_dualCubeCluster] at hv ⊢
    rcases v with ⟨vx, vy, vb⟩
    cases cls <;> cases vb <;> simp_all [dualCubeTag_def]

/-- The unique opposite-class neighbor of `v : DualCubeVertex n`, obtained by flipping `v.2.2`. -/
def dualCubeOutside {n : ℕ} (v : DualCubeVertex n) : DualCubeVertex n :=
  (v.1, v.2.1, !v.2.2)

/-- Definitional expansion of `SimpleGraph.dualCubeOutside`. -/
theorem dualCubeOutside_def {n : ℕ} (v : DualCubeVertex n) :
    dualCubeOutside v = (v.1, v.2.1, !v.2.2) := rfl

@[simp, grind =]
theorem dualCubeOutside_fst {n : ℕ} (v : DualCubeVertex n) :
    (dualCubeOutside v).1 = v.1 := rfl

@[simp, grind =]
theorem dualCubeOutside_snd_fst {n : ℕ} (v : DualCubeVertex n) :
    (dualCubeOutside v).2.1 = v.2.1 := rfl

@[simp, grind =]
theorem dualCubeOutside_snd_snd {n : ℕ} (v : DualCubeVertex n) :
    (dualCubeOutside v).2.2 = !v.2.2 := rfl

@[simp, grind =]
theorem dualCubeOutside_dualCubeOutside {n : ℕ} (v : DualCubeVertex n) :
    dualCubeOutside (dualCubeOutside v) = v := by
  rcases v with ⟨x, y, b⟩
  simp [dualCubeOutside_def]

theorem dualCubeOutside_involutive (n : ℕ) : Function.Involutive (@dualCubeOutside n) :=
  dualCubeOutside_dualCubeOutside

theorem dualCubeOutside_injective (n : ℕ) : Function.Injective (@dualCubeOutside n) :=
  (dualCubeOutside_involutive n).injective

@[simp]
theorem dualCubeOutside_inj {n : ℕ} {u v : DualCubeVertex n} :
    dualCubeOutside u = dualCubeOutside v ↔ u = v :=
  (dualCubeOutside_injective n).eq_iff

theorem dualCubeOutside_ne_self {n : ℕ} (v : DualCubeVertex n) : dualCubeOutside v ≠ v := by
  intro h
  have h2 := congrArg (fun w : DualCubeVertex n ↦ w.2.2) h
  simp at h2

theorem adj_dualCubeOutside {n : ℕ} (v : DualCubeVertex n) :
    (dualCubeGraph n).Adj v (dualCubeOutside v) := by
  rw [dualCubeGraph_adj]
  exact Or.inr (Or.inr ⟨by simp, rfl, rfl⟩)

theorem dualCubeOutside_adj_iff {n : ℕ} {u v : DualCubeVertex n} :
    (dualCubeGraph n).Adj u v ∧ u.2.2 ≠ v.2.2 ↔ v = dualCubeOutside u := by
  constructor
  · rintro ⟨hadj, hb⟩
    rw [dualCubeGraph_adj] at hadj
    rcases hadj with ⟨hu, hv, _⟩ | ⟨hu, hv, _⟩ | ⟨_, hx, hy⟩
    · exact (hb (hu.trans hv.symm)).elim
    · exact (hb (hu.trans hv.symm)).elim
    · rcases u with ⟨ux, uy, ub⟩
      rcases v with ⟨vx, vy, vb⟩
      simp only at hb hx hy
      subst hx hy
      cases ub <;> cases vb <;> simp_all [dualCubeOutside_def]
  · rintro rfl
    exact ⟨adj_dualCubeOutside u, by simp⟩

theorem adj_iff_eq_dualCubeOutside_of_snd_snd_ne {n : ℕ} {u v : DualCubeVertex n}
    (hb : u.2.2 ≠ v.2.2) :
    (dualCubeGraph n).Adj u v ↔ v = dualCubeOutside u :=
  ⟨fun h ↦ dualCubeOutside_adj_iff.1 ⟨h, hb⟩, fun h ↦ h ▸ adj_dualCubeOutside u⟩

theorem existsUnique_adj_of_snd_snd_ne {n : ℕ} (v : DualCubeVertex n) :
    ∃! w : DualCubeVertex n, w.2.2 ≠ v.2.2 ∧ (dualCubeGraph n).Adj v w := by
  refine ⟨dualCubeOutside v, ⟨by simp, adj_dualCubeOutside v⟩, ?_⟩
  intro w ⟨hwne, hadj⟩
  exact dualCubeOutside_adj_iff.1 ⟨hadj, hwne.symm⟩

theorem adj_dualCubeOutside_iff_eq_of_snd_snd_eq {n : ℕ} {u v : DualCubeVertex n}
    (hb : u.2.2 = v.2.2) :
    (dualCubeGraph n).Adj u (dualCubeOutside v) ↔ u = v := by
  have hb' : u.2.2 ≠ (dualCubeOutside v).2.2 := by simp [hb]
  rw [adj_iff_eq_dualCubeOutside_of_snd_snd_ne hb']
  constructor
  · intro h
    simpa using (congrArg dualCubeOutside h).symm
  · rintro rfl; rfl

@[simp, grind =]
theorem dualCubeTag_dualCubeOutside {n : ℕ} (v : DualCubeVertex n) :
    dualCubeTag (dualCubeOutside v) = if v.2.2 then v.2.1 else v.1 := by
  cases hb : v.2.2 <;> simp [dualCubeTag_def, dualCubeOutside_def, hb]

end ClustersAndOutside

/-! ### 3. Bipartiteness, Regularity, Non-Completeness, and `D_2 ≃g C_8` -/

section StructuralProperties

private lemma card_filter_update_not {m : ℕ} (x : Fin m → Bool) (i : Fin m) :
    #(Finset.univ.filter fun j ↦ Function.update x i (!x i) j = true) =
      if x i then #(Finset.univ.filter fun j ↦ x j = true) - 1
      else #(Finset.univ.filter fun j ↦ x j = true) + 1 := by
  by_cases hxi : x i = true
  · have herase : (Finset.univ.filter fun j ↦ Function.update x i (!x i) j = true) =
        (Finset.univ.filter fun j ↦ x j = true).erase i := by
      ext j; by_cases hji : j = i <;> simp_all
    have himem : i ∈ Finset.univ.filter fun j ↦ x j = true :=
      Finset.mem_filter.2 ⟨Finset.mem_univ i, hxi⟩
    have hcard := Finset.card_erase_add_one himem
    rw [herase]
    simp only [hxi, ↓reduceIte]
    omega
  · have hxi' : x i = false := Bool.eq_false_iff.2 hxi
    have hins : (Finset.univ.filter fun j ↦ Function.update x i (!x i) j = true) =
        insert i (Finset.univ.filter fun j ↦ x j = true) := by
      ext j; by_cases hji : j = i <;> simp_all
    have hnotmem : i ∉ Finset.univ.filter fun j ↦ x j = true := by simp [hxi']
    rw [hins, Finset.card_insert_of_notMem hnotmem]
    simp only [hxi', Bool.false_eq_true, ↓reduceIte]

private lemma one_le_card_filter_of_eq_true {m : ℕ} {x : Fin m → Bool} {i : Fin m}
    (hxi : x i = true) :
    1 ≤ #(Finset.univ.filter fun j ↦ x j = true) :=
  Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hxi⟩⟩

/-- Every dual-cube graph `dualCubeGraph n` is bipartite, witnessed by the parity of the sum of
Hamming weights of both coordinates and the class bit. -/
theorem isBipartite_dualCubeGraph (n : ℕ) : (dualCubeGraph n).IsBipartite := by
  let w (x : Fin (n - 1) → Bool) : ℕ := #(Finset.univ.filter fun j ↦ x j = true)
  refine ⟨Coloring.mk
    (fun u ↦ ⟨(w u.1 + w u.2.1 + u.2.2.toNat) % 2, Nat.mod_lt _ (by decide)⟩) ?_⟩
  intro u v hadj hcol
  have hmod := Fin.mk.inj hcol
  rw [dualCubeGraph_adj] at hadj
  rcases hadj with ⟨hu, hv, hy, hadj⟩ | ⟨hu, hv, hx, hadj⟩ | ⟨hb, hx, hy⟩
  · obtain ⟨i, hv1⟩ := hypercubeGraph_adj_iff_exists_update_not.1 hadj
    have hwu : w v.1 = if u.1 i then w u.1 - 1 else w u.1 + 1 := by
      simp only [w, hv1]
      exact card_filter_update_not u.1 i
    cases hui : u.1 i
    · simp only [hui, Bool.false_eq_true, ↓reduceIte] at hwu
      rw [hwu, hy, hu, hv] at hmod
      omega
    · have h1 := one_le_card_filter_of_eq_true hui
      simp only [hui, ↓reduceIte] at hwu
      change w u.1 ≥ 1 at h1
      rw [hwu, hy, hu, hv] at hmod
      omega
  · obtain ⟨i, hv2⟩ := hypercubeGraph_adj_iff_exists_update_not.1 hadj
    have hwv : w v.2.1 = if u.2.1 i then w u.2.1 - 1 else w u.2.1 + 1 := by
      simp only [w, hv2]
      exact card_filter_update_not u.2.1 i
    cases hui : u.2.1 i
    · simp only [hui, Bool.false_eq_true, ↓reduceIte] at hwv
      rw [hwv, hx, hu, hv] at hmod
      omega
    · have h1 := one_le_card_filter_of_eq_true hui
      simp only [hui, ↓reduceIte] at hwv
      change w u.2.1 ≥ 1 at h1
      rw [hwv, hx, hu, hv] at hmod
      omega
  · rw [hx, hy] at hmod
    cases hub : u.2.2 <;> cases hvb : v.2.2 <;> simp_all <;> omega

/-- Every vertex in `dualCubeGraph n` has degree `n` whenever `1 ≤ n`. -/
@[simp]
theorem degree_dualCubeGraph {n : ℕ} (hn : 1 ≤ n) (v : DualCubeVertex n) :
    (dualCubeGraph n).degree v = n := by
  classical
  cases hvb : v.2.2
  · let f : (Fin (n - 1) → Bool) → DualCubeVertex n := fun x ↦ (x, v.2.1, false)
    have hf_inj : Function.Injective f := fun a b h ↦ congrArg Prod.fst h
    let S : Finset (DualCubeVertex n) := ((hypercubeGraph (n - 1)).neighborFinset v.1).image f
    have hnf : (dualCubeGraph n).neighborFinset v = insert (dualCubeOutside v) S := by
      ext w
      simp only [mem_neighborFinset, dualCubeGraph_adj, Finset.mem_insert, Finset.mem_image, S, f]
      constructor
      · rintro (⟨_, hw22, hw21, hadj⟩ | ⟨hu, _, _⟩ | ⟨hb, hx, hy⟩)
        · refine Or.inr ⟨w.1, hadj, ?_⟩
          rcases w with ⟨wx, wy, wb⟩
          simp only at hw22 hw21
          subst hw22 hw21
          rfl
        · exact (Bool.false_ne_true (hvb.symm.trans hu)).elim
        · refine Or.inl ?_
          rcases w with ⟨wx, wy, wb⟩
          rcases v with ⟨vx, vy, vb⟩
          simp only at hvb hb hx hy
          cases wb <;> simp_all [dualCubeOutside_def]
      · rintro (rfl | ⟨x, hx, rfl⟩)
        · exact Or.inr (Or.inr ⟨by simp, rfl, rfl⟩)
        · exact Or.inl ⟨hvb, rfl, rfl, hx⟩
    have hnotmem : dualCubeOutside v ∉ S := by
      intro hmem
      obtain ⟨x, _, hx⟩ := Finset.mem_image.1 hmem
      have h2 := congrArg (fun w : DualCubeVertex n ↦ w.2.2) hx
      simp [f, hvb] at h2
    rw [← card_neighborFinset_eq_degree, hnf, Finset.card_insert_of_notMem hnotmem,
      Finset.card_image_of_injective _ hf_inj, card_neighborFinset_eq_degree,
      degree_hypercubeGraph]
    omega
  · let f : (Fin (n - 1) → Bool) → DualCubeVertex n := fun y ↦ (v.1, y, true)
    have hf_inj : Function.Injective f := fun a b h ↦ congrArg (fun w ↦ w.2.1) h
    let S : Finset (DualCubeVertex n) := ((hypercubeGraph (n - 1)).neighborFinset v.2.1).image f
    have hnf : (dualCubeGraph n).neighborFinset v = insert (dualCubeOutside v) S := by
      ext w
      simp only [mem_neighborFinset, dualCubeGraph_adj, Finset.mem_insert, Finset.mem_image, S, f]
      constructor
      · rintro (⟨hu, _, _⟩ | ⟨_, hw22, hw1, hadj⟩ | ⟨hb, hx, hy⟩)
        · exact (Bool.false_ne_true (hu.symm.trans hvb)).elim
        · refine Or.inr ⟨w.2.1, hadj, ?_⟩
          rcases w with ⟨wx, wy, wb⟩
          simp only at hw22 hw1
          subst hw22 hw1
          rfl
        · refine Or.inl ?_
          rcases w with ⟨wx, wy, wb⟩
          rcases v with ⟨vx, vy, vb⟩
          simp only at hvb hb hx hy
          cases wb <;> simp_all [dualCubeOutside_def]
      · rintro (rfl | ⟨y, hy, rfl⟩)
        · exact Or.inr (Or.inr ⟨by simp, rfl, rfl⟩)
        · exact Or.inr (Or.inl ⟨hvb, rfl, rfl, hy⟩)
    have hnotmem : dualCubeOutside v ∉ S := by
      intro hmem
      obtain ⟨y, _, hy⟩ := Finset.mem_image.1 hmem
      have h2 := congrArg (fun w : DualCubeVertex n ↦ w.2.2) hy
      simp [f, hvb] at h2
    rw [← card_neighborFinset_eq_degree, hnf, Finset.card_insert_of_notMem hnotmem,
      Finset.card_image_of_injective _ hf_inj, card_neighborFinset_eq_degree,
      degree_hypercubeGraph]
    omega

/-- For `1 ≤ n`, `dualCubeGraph n` is $n$-regular. -/
theorem isRegularOfDegree_dualCubeGraph {n : ℕ} (hn : 1 ≤ n) :
    (dualCubeGraph n).IsRegularOfDegree n :=
  fun v ↦ degree_dualCubeGraph hn v

/-- For `2 ≤ n`, `dualCubeGraph n` is not a complete graph. -/
theorem dualCubeGraph_ne_top {n : ℕ} (hn : 2 ≤ n) : dualCubeGraph n ≠ ⊤ := by
  refine ne_top_iff_exists_not_adj.2 ⟨(fun _ ↦ false, fun _ ↦ false, false),
    (fun _ ↦ true, fun _ ↦ true, false), ?_, ?_⟩
  · intro h
    have h1 := congrArg (fun w : DualCubeVertex n ↦ w.1 ⟨0, by omega⟩) h
    simp at h1
  · rw [dualCubeGraph_adj]
    rintro (⟨_, _, hy, _⟩ | ⟨hu, _, _⟩ | ⟨hb, _, _⟩)
    · have h1 := congrFun hy ⟨0, by omega⟩
      simp at h1
    · simp at hu
    · exact hb rfl

/-- The $2$-dimensional dual-cube graph $D_2$ is isomorphic to the $8$-cycle `cycleGraph 8`. -/
def dualCubeTwoIsoCycleGraphEight : dualCubeGraph 2 ≃g cycleGraph 8 where
  toFun v :=
    match v.1 0, v.2.1 0, v.2.2 with
    | false, false, false => 0
    | true,  false, false => 1
    | true,  false, true  => 2
    | true,  true,  true  => 3
    | true,  true,  false => 4
    | false, true,  false => 5
    | false, true,  true  => 6
    | false, false, true  => 7
  invFun k :=
    match k with
    | 0 => (fun _ ↦ false, fun _ ↦ false, false)
    | 1 => (fun _ ↦ true,  fun _ ↦ false, false)
    | 2 => (fun _ ↦ true,  fun _ ↦ false, true)
    | 3 => (fun _ ↦ true,  fun _ ↦ true,  true)
    | 4 => (fun _ ↦ true,  fun _ ↦ true,  false)
    | 5 => (fun _ ↦ false, fun _ ↦ true,  false)
    | 6 => (fun _ ↦ false, fun _ ↦ true,  true)
    | 7 => (fun _ ↦ false, fun _ ↦ false, true)
  left_inv v := by
    rcases v with ⟨x, y, b⟩
    have hx : x = fun _ ↦ x 0 := funext fun i ↦ by fin_cases i; rfl
    have hy : y = fun _ ↦ y 0 := funext fun i ↦ by fin_cases i; rfl
    rw [hx, hy]
    cases hx0 : x 0 <;> cases hy0 : y 0 <;> cases hb : b <;> rfl
  right_inv k := by
    fin_cases k <;> rfl
  map_rel_iff' {u v} := by
    let toF : DualCubeVertex 2 → Fin 8 := fun w ↦
      match w.1 0, w.2.1 0, w.2.2 with
      | false, false, false => 0
      | true,  false, false => 1
      | true,  false, true  => 2
      | true,  true,  true  => 3
      | true,  true,  false => 4
      | false, true,  false => 5
      | false, true,  true  => 6
      | false, false, true  => 7
    let invF : Fin 8 → DualCubeVertex 2 := fun k ↦
      match k with
      | 0 => (fun _ ↦ false, fun _ ↦ false, false)
      | 1 => (fun _ ↦ true,  fun _ ↦ false, false)
      | 2 => (fun _ ↦ true,  fun _ ↦ false, true)
      | 3 => (fun _ ↦ true,  fun _ ↦ true,  true)
      | 4 => (fun _ ↦ true,  fun _ ↦ true,  false)
      | 5 => (fun _ ↦ false, fun _ ↦ true,  false)
      | 6 => (fun _ ↦ false, fun _ ↦ true,  true)
      | 7 => (fun _ ↦ false, fun _ ↦ false, true)
    have hleft : ∀ a b : Fin 8,
        (dualCubeGraph 2).Adj (invF a) (invF b) ↔ (cycleGraph 8).Adj a b := by
      intro a b
      fin_cases a <;> fin_cases b <;> decide
    have hu : invF (toF u) = u := by
      rcases u with ⟨x, y, b⟩
      have hx : x = fun _ ↦ x 0 := funext fun i ↦ by fin_cases i; rfl
      have hy : y = fun _ ↦ y 0 := funext fun i ↦ by fin_cases i; rfl
      rw [hx, hy]
      cases hx0 : x 0 <;> cases hy0 : y 0 <;> cases hb : b <;> simp [toF, invF]
    have hv : invF (toF v) = v := by
      rcases v with ⟨x, y, b⟩
      have hx : x = fun _ ↦ x 0 := funext fun i ↦ by fin_cases i; rfl
      have hy : y = fun _ ↦ y 0 := funext fun i ↦ by fin_cases i; rfl
      rw [hx, hy]
      cases hx0 : x 0 <;> cases hy0 : y 0 <;> cases hb : b <;> simp [toF, invF]
    have hspec := hleft (toF u) (toF v)
    rw [hu, hv] at hspec
    exact hspec.symm

end StructuralProperties

/-! ### 4. Cluster Cross-Edges and Connectivity Infrastructure -/

section ClusterConnectivity

/-- Distinct vertices in the same cluster have outside neighbors with distinct tags. -/
theorem dualCubeOutside_tag_ne_of_ne {n : ℕ} {cls : Bool} {tag : Fin (n - 1) → Bool}
    {u v : DualCubeVertex n} (hu : u ∈ dualCubeCluster n cls tag)
    (hv : v ∈ dualCubeCluster n cls tag) (huv : u ≠ v) :
    dualCubeTag (dualCubeOutside u) ≠ dualCubeTag (dualCubeOutside v) := by
  intro heq
  apply huv
  rw [mem_dualCubeCluster] at hu hv
  cases hcls : cls
  · subst hcls
    have hu2 : u.2.1 = tag := by simpa [dualCubeTag_def, hu.1] using hu.2
    have hv2 : v.2.1 = tag := by simpa [dualCubeTag_def, hv.1] using hv.2
    have h1 : u.1 = v.1 := by simpa [hu.1, hv.1] using heq
    ext <;> [exact congrFun h1 _; exact congrFun (hu2.trans hv2.symm) _; exact hu.1.trans hv.1.symm]
  · subst hcls
    have hu1 : u.1 = tag := by simpa [dualCubeTag_def, hu.1] using hu.2
    have hv1 : v.1 = tag := by simpa [dualCubeTag_def, hv.1] using hv.2
    have h2 : u.2.1 = v.2.1 := by simpa [hu.1, hv.1] using heq
    ext <;> [exact congrFun (hu1.trans hv1.symm) _; exact congrFun h2 _; exact hu.1.trans hv.1.symm]

/-- `v ↦ dualCubeTag (dualCubeOutside v)` is injective on any single cluster. -/
theorem dualCubeOutside_injOn_tag (n : ℕ) (cls : Bool) (tag : Fin (n - 1) → Bool) :
    Set.InjOn (fun v ↦ dualCubeTag (dualCubeOutside v)) (dualCubeCluster n cls tag) :=
  fun _ hu _ hv heq ↦ by_contra fun hne ↦ dualCubeOutside_tag_ne_of_ne hu hv hne heq

/-- In every cluster `(cls, tag₁)`, there is a unique vertex whose outside neighbor has tag
`tag₂` (equivalently, lies in `dualCubeCluster n (!cls) tag₂`). -/
theorem existsUnique_mem_dualCubeCluster_tag_dualCubeOutside (n : ℕ) (cls : Bool)
    (tag₁ tag₂ : Fin (n - 1) → Bool) :
    ∃! v : DualCubeVertex n,
      v ∈ dualCubeCluster n cls tag₁ ∧ dualCubeOutside v ∈ dualCubeCluster n (!cls) tag₂ := by
  cases cls
  · refine ⟨(tag₂, tag₁, false), ⟨by simp, by simp⟩, ?_⟩
    rintro ⟨x, y, b⟩ ⟨h1, h2⟩
    rw [mem_dualCubeCluster_false] at h1
    simp only [Bool.not_false, mem_dualCubeCluster_true, dualCubeOutside_fst,
      dualCubeOutside_snd_snd] at h2
    ext <;> [exact congrFun h2.2 _; exact congrFun h1.2 _; exact h1.1]
  · refine ⟨(tag₁, tag₂, true), ⟨by simp, by simp⟩, ?_⟩
    rintro ⟨x, y, b⟩ ⟨h1, h2⟩
    rw [mem_dualCubeCluster_true] at h1
    simp only [Bool.not_true, mem_dualCubeCluster_false, dualCubeOutside_snd_fst,
      dualCubeOutside_snd_snd] at h2
    ext <;> [exact congrFun h1.2 _; exact congrFun h2.2 _; exact h1.1]

/-- Between any class-0 cluster and any class-1 cluster there is a unique cross edge in
`dualCubeGraph n`. -/
theorem existsUnique_crossEdge_dualCubeCluster (n : ℕ) (tag₀ tag₁ : Fin (n - 1) → Bool) :
    ∃! p : DualCubeVertex n × DualCubeVertex n,
      p.1 ∈ dualCubeCluster n false tag₀ ∧ p.2 ∈ dualCubeCluster n true tag₁ ∧
        (dualCubeGraph n).Adj p.1 p.2 := by
  refine ⟨((tag₁, tag₀, false), (tag₁, tag₀, true)),
    ⟨by simp, by simp, by simp⟩, ?_⟩
  rintro ⟨u, v⟩ ⟨hu, hv, hadj⟩
  simp only [mem_dualCubeCluster_false] at hu
  simp only [mem_dualCubeCluster_true] at hv
  have hne : u.2.2 ≠ v.2.2 := by simp [hu.1, hv.1]
  obtain rfl : v = dualCubeOutside u := (adj_iff_eq_dualCubeOutside_of_snd_snd_ne hne).1 hadj
  have huv : u = (tag₁, tag₀, false) := by
    ext <;> [exact congrFun hv.2 _; exact congrFun hu.2 _; simp [hu.1]]
  subst huv
  rfl

private lemma reachable_induce_of_subset_cluster {n : ℕ} {S : Set (DualCubeVertex n)}
    {cls : Bool} {tag : Fin (n - 1) → Bool} (hsub : dualCubeCluster n cls tag ⊆ S)
    {u v : ↥S} (hu : u.val ∈ dualCubeCluster n cls tag)
    (hv : v.val ∈ dualCubeCluster n cls tag) :
    ((dualCubeGraph n).induce S).Reachable u v := by
  have hconn : ((dualCubeGraph n).induce (dualCubeCluster n cls tag)).Connected :=
    (dualCubeClusterIso n cls tag).connected_iff.2 (connected_hypercubeGraph (n - 1))
  obtain ⟨w⟩ := hconn ⟨u.val, hu⟩ ⟨v.val, hv⟩
  let incl : (dualCubeGraph n).induce (dualCubeCluster n cls tag) →g (dualCubeGraph n).induce S :=
    ⟨fun x ↦ ⟨x.val, hsub x.property⟩, fun h ↦ h⟩
  exact ⟨w.map incl⟩

/-- Any union of at least one class-0 cluster and at least one class-1 cluster induces a connected
subgraph of `dualCubeGraph n`. -/
theorem connected_induce_biUnion_dualCubeCluster {n : ℕ} {I₀ I₁ : Set (Fin (n - 1) → Bool)}
    (hI₀ : I₀.Nonempty) (hI₁ : I₁.Nonempty) :
    ((dualCubeGraph n).induce
      ((⋃ i ∈ I₀, dualCubeCluster n false i) ∪
        (⋃ j ∈ I₁, dualCubeCluster n true j))).Connected := by
  let S : Set (DualCubeVertex n) :=
    (⋃ i ∈ I₀, dualCubeCluster n false i) ∪ (⋃ j ∈ I₁, dualCubeCluster n true j)
  obtain ⟨i₀, hi₀⟩ := hI₀
  obtain ⟨j₀, hj₀⟩ := hI₁
  have hsub0 {i} (hi : i ∈ I₀) : dualCubeCluster n false i ⊆ S :=
    fun _ hx ↦ Or.inl (Set.mem_biUnion hi hx)
  have hsub1 {j} (hj : j ∈ I₁) : dualCubeCluster n true j ⊆ S :=
    fun _ hx ↦ Or.inr (Set.mem_biUnion hj hx)
  have hroot_mem : (j₀, i₀, true) ∈ dualCubeCluster n true j₀ := by simp
  let root : ↥S := ⟨(j₀, i₀, true), hsub1 hj₀ hroot_mem⟩
  have hreach_root (u : ↥S) : ((dualCubeGraph n).induce S).Reachable u root := by
    rcases u.property with hu0 | hu1
    · obtain ⟨i, hi, hui⟩ := Set.mem_iUnion₂.1 hu0
      have ha_mem : (j₀, i, false) ∈ dualCubeCluster n false i := by simp
      have hb_mem : (j₀, i, true) ∈ dualCubeCluster n true j₀ := by simp
      let a : ↥S := ⟨(j₀, i, false), hsub0 hi ha_mem⟩
      let b : ↥S := ⟨(j₀, i, true), hsub1 hj₀ hb_mem⟩
      have h1 : ((dualCubeGraph n).induce S).Reachable u a :=
        reachable_induce_of_subset_cluster (hsub0 hi) hui ha_mem
      have h2 : ((dualCubeGraph n).induce S).Adj a b := by
        change (dualCubeGraph n).Adj (j₀, i, false) (j₀, i, true)
        simp
      have h3 : ((dualCubeGraph n).induce S).Reachable b root :=
        reachable_induce_of_subset_cluster (hsub1 hj₀) hb_mem hroot_mem
      exact h1.trans (h2.reachable.trans h3)
    · obtain ⟨j, hj, huj⟩ := Set.mem_iUnion₂.1 hu1
      have ha_mem : (j, i₀, true) ∈ dualCubeCluster n true j := by simp
      have hb_mem : (j, i₀, false) ∈ dualCubeCluster n false i₀ := by simp
      have hc_mem : (j₀, i₀, false) ∈ dualCubeCluster n false i₀ := by simp
      let a : ↥S := ⟨(j, i₀, true), hsub1 hj ha_mem⟩
      let b : ↥S := ⟨(j, i₀, false), hsub0 hi₀ hb_mem⟩
      let c : ↥S := ⟨(j₀, i₀, false), hsub0 hi₀ hc_mem⟩
      have h1 : ((dualCubeGraph n).induce S).Reachable u a :=
        reachable_induce_of_subset_cluster (hsub1 hj) huj ha_mem
      have h2 : ((dualCubeGraph n).induce S).Adj a b := by
        change (dualCubeGraph n).Adj (j, i₀, true) (j, i₀, false)
        simp
      have h3 : ((dualCubeGraph n).induce S).Reachable b c :=
        reachable_induce_of_subset_cluster (hsub0 hi₀) hb_mem hc_mem
      have h4 : ((dualCubeGraph n).induce S).Adj c root := by
        change (dualCubeGraph n).Adj (j₀, i₀, false) (j₀, i₀, true)
        simp
      exact h1.trans (h2.reachable.trans (h3.trans h4.reachable))
  refine (connected_iff _).2 ⟨fun u v ↦ (hreach_root u).trans (hreach_root v).symm, ⟨root⟩⟩

/-- Deleting fewer than `2 ^ (n - 1)` whole clusters from each class leaves a connected induced
subgraph of `dualCubeGraph n`. -/
theorem connected_induce_compl_biUnion_dualCubeCluster {n : ℕ}
    (F₀ F₁ : Finset (Fin (n - 1) → Bool))
    (hF₀ : F₀.card < 2 ^ (n - 1)) (hF₁ : F₁.card < 2 ^ (n - 1)) :
    ((dualCubeGraph n).induce
      ((⋃ i ∈ F₀, dualCubeCluster n false i) ∪
        (⋃ j ∈ F₁, dualCubeCluster n true j))ᶜ).Connected := by
  have hcard : Fintype.card (Fin (n - 1) → Bool) = 2 ^ (n - 1) := by simp [Fintype.card_pi]
  have hI₀ : (F₀ᶜ : Set (Fin (n - 1) → Bool)).Nonempty := by
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (by simpa [Finset.card_univ, hcard] using hF₀ : F₀.card < (Finset.univ : Finset _).card)
    exact ⟨i, hi⟩
  have hI₁ : (F₁ᶜ : Set (Fin (n - 1) → Bool)).Nonempty := by
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (by simpa [Finset.card_univ, hcard] using hF₁ : F₁.card < (Finset.univ : Finset _).card)
    exact ⟨j, hj⟩
  have heq :
      ((⋃ i ∈ (F₀ᶜ : Set (Fin (n - 1) → Bool)), dualCubeCluster n false i) ∪
        (⋃ j ∈ (F₁ᶜ : Set (Fin (n - 1) → Bool)), dualCubeCluster n true j)) =
      ((⋃ i ∈ F₀, dualCubeCluster n false i) ∪
        (⋃ j ∈ F₁, dualCubeCluster n true j))ᶜ := by
    ext v
    cases hb : v.2.2 <;> simp [hb]
  exact ((induceEqIso (dualCubeGraph n) heq).connected_iff).1
    (connected_induce_biUnion_dualCubeCluster hI₀ hI₁)

/-- Every dual-cube graph `dualCubeGraph n` is connected. -/
theorem connected_dualCubeGraph (n : ℕ) : (dualCubeGraph n).Connected := by
  have hconn := connected_induce_compl_biUnion_dualCubeCluster (n := n) ∅ ∅
    (by simp) (by simp)
  have heq :
      ((⋃ i ∈ (∅ : Finset (Fin (n - 1) → Bool)), dualCubeCluster n false i) ∪
        (⋃ j ∈ (∅ : Finset (Fin (n - 1) → Bool)), dualCubeCluster n true j))ᶜ =
      (Set.univ : Set (DualCubeVertex n)) := by
    ext v; simp
  have huniv : ((dualCubeGraph n).induce (Set.univ : Set (DualCubeVertex n))).Connected :=
    ((induceEqIso (dualCubeGraph n) heq).connected_iff).1 hconn
  let e : (dualCubeGraph n).induce (Set.univ : Set (DualCubeVertex n)) ≃g dualCubeGraph n :=
    { toEquiv := Equiv.Set.univ (DualCubeVertex n)
      map_rel_iff' := Iff.rfl }
  exact e.connected_iff.1 huniv

end ClusterConnectivity

/-! ### 5. Star-Leaf Sets and Exact External Neighborhoods -/

section StarLeaves

private lemma two_dvd_mul_succ_basic (k : ℕ) : 2 ∣ k * (k + 1) := by
  rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · exact ⟨t * (t + t + 1), by ring⟩
  · exact ⟨(2 * t + 1) * (t + 1), by ring⟩

private lemma two_dvd_pred_mul_basic (k : ℕ) : 2 ∣ (k - 1) * k := by
  rcases k with _ | m
  · simp
  · simpa [Nat.mul_comm] using two_dvd_mul_succ_basic m

/-- Bitwise complement of `x₀ : Fin m → Bool` on the coordinate subset `P : Finset (Fin m)`. -/
def dualCubeFlipSet {m : ℕ} (x₀ : Fin m → Bool) (P : Finset (Fin m)) : Fin m → Bool :=
  fun k ↦ if k ∈ P then !x₀ k else x₀ k

/-- Definitional expansion of `SimpleGraph.dualCubeFlipSet`. -/
theorem dualCubeFlipSet_def {m : ℕ} (x₀ : Fin m → Bool) (P : Finset (Fin m)) :
    dualCubeFlipSet x₀ P = fun k ↦ if k ∈ P then !x₀ k else x₀ k := rfl

@[simp]
theorem dualCubeFlipSet_empty {m : ℕ} (x₀ : Fin m → Bool) :
    dualCubeFlipSet x₀ ∅ = x₀ := by
  ext k; simp [dualCubeFlipSet]

@[simp]
theorem dualCubeFlipSet_singleton {m : ℕ} (x₀ : Fin m → Bool) (i : Fin m) :
    dualCubeFlipSet x₀ {i} = Function.update x₀ i (!x₀ i) := by
  ext k; by_cases hk : k = i <;> simp [dualCubeFlipSet, hk]

theorem dualCubeFlipSet_injective {m : ℕ} (x₀ : Fin m → Bool) :
    Function.Injective (dualCubeFlipSet x₀) := by
  intro P Q h
  ext k
  have hk := congrFun h k
  by_cases hP : k ∈ P <;> by_cases hQ : k ∈ Q <;> simp_all [dualCubeFlipSet]

private lemma dualCubeFlipSet_adj_singleton_pair {m : ℕ} (x₀ : Fin m → Bool) {i j : Fin m}
    (hij : i ≠ j) :
    (hypercubeGraph m).Adj (dualCubeFlipSet x₀ {i}) (dualCubeFlipSet x₀ {i, j}) := by
  rw [hypercubeGraph_adj]
  refine ⟨j, by simp [dualCubeFlipSet, hij.symm], fun k hk ↦ ?_⟩
  by_cases hki : k = i <;> simp [dualCubeFlipSet, hki, hk]

/-- The star-leaf vertex set around `(x₀, y₀, false)` along coordinate set `I` inside class 0. -/
def dualCubeStarLeaves {n : ℕ} (x₀ y₀ : Fin (n - 1) → Bool)
    (I : Finset (Fin (n - 1))) : Set (DualCubeVertex n) :=
  (fun i ↦ (Function.update x₀ i (!x₀ i), y₀, false)) '' (I : Set (Fin (n - 1)))

/-- Definitional expansion of `SimpleGraph.dualCubeStarLeaves`. -/
theorem dualCubeStarLeaves_def {n : ℕ} (x₀ y₀ : Fin (n - 1) → Bool)
    (I : Finset (Fin (n - 1))) :
    dualCubeStarLeaves x₀ y₀ I =
      (fun i ↦ (Function.update x₀ i (!x₀ i), y₀, false)) '' (I : Set (Fin (n - 1))) := rfl

@[simp]
theorem mem_dualCubeStarLeaves {n : ℕ} {x₀ y₀ : Fin (n - 1) → Bool}
    {I : Finset (Fin (n - 1))} {v : DualCubeVertex n} :
    v ∈ dualCubeStarLeaves x₀ y₀ I ↔
      ∃ i ∈ I, v = (Function.update x₀ i (!x₀ i), y₀, false) := by
  simp [dualCubeStarLeaves_def, eq_comm]

private lemma dualCubeStarLeaves_injective {n : ℕ} (x₀ y₀ : Fin (n - 1) → Bool) :
    Function.Injective (fun i : Fin (n - 1) ↦ (Function.update x₀ i (!x₀ i), y₀, false)) := by
  intro i j h
  have h1 := congrArg Prod.fst h
  by_contra hne
  have hi := congrFun h1 i
  simp [Function.update_of_ne hne] at hi

@[simp]
theorem ncard_dualCubeStarLeaves {n : ℕ} (x₀ y₀ : Fin (n - 1) → Bool)
    (I : Finset (Fin (n - 1))) :
    (dualCubeStarLeaves x₀ y₀ I).ncard = I.card := by
  rw [dualCubeStarLeaves_def,
    Set.ncard_image_of_injective _ (dualCubeStarLeaves_injective x₀ y₀),
    Set.ncard_coe_finset]

/-- The star-leaf set `dualCubeStarLeaves x₀ y₀ I` is an independent set in `dualCubeGraph n`. -/
theorem isIndepSet_dualCubeStarLeaves {n : ℕ} (x₀ y₀ : Fin (n - 1) → Bool)
    (I : Finset (Fin (n - 1))) :
    (dualCubeGraph n).IsIndepSet (dualCubeStarLeaves x₀ y₀ I) := by
  intro u hu v hv huv
  rw [mem_dualCubeStarLeaves] at hu hv
  obtain ⟨i, _, rfl⟩ := hu
  obtain ⟨j, _, rfl⟩ := hv
  have hij : i ≠ j := fun h ↦ huv (by subst h; rfl)
  rw [dualCubeGraph_adj]
  rintro (⟨_, _, _, hadj⟩ | ⟨hu, _, _⟩ | ⟨hb, _, _⟩)
  · rw [hypercubeGraph_adj] at hadj
    obtain ⟨k, _, huniq⟩ := hadj
    by_cases hki : k = i
    · have hdj : Function.update x₀ i (!x₀ i) j ≠ Function.update x₀ j (!x₀ j) j := by
        simp [Function.update_of_ne hij.symm]
      exact hdj (huniq j (fun h ↦ hij (hki ▸ h.symm)))
    · have hdi : Function.update x₀ i (!x₀ i) i ≠ Function.update x₀ j (!x₀ j) i := by
        simp [Function.update_of_ne hij]
      exact hdi (huniq i (fun h ↦ hki h.symm))
  · simp at hu
  · exact hb rfl

/-- Explicit four-piece decomposition of the external neighborhood of `dualCubeStarLeaves x₀ y₀ I`
for nonempty `I`. -/
theorem dualCubeStarLeaves_externalNeighborSet_eq {n : ℕ} (x₀ y₀ : Fin (n - 1) → Bool)
    {I : Finset (Fin (n - 1))} (hI : I.Nonempty) :
    (dualCubeGraph n).externalNeighborSet (dualCubeStarLeaves x₀ y₀ I) =
      (({(x₀, y₀, false)} : Finset (DualCubeVertex n)) ∪
        ((I.powersetCard 2).image (fun P ↦ (dualCubeFlipSet x₀ P, y₀, false))) ∪
        ((I ×ˢ (Finset.univ \ I)).image (fun p ↦ (dualCubeFlipSet x₀ {p.1, p.2}, y₀, false))) ∪
        (I.image (fun i ↦ (dualCubeFlipSet x₀ {i}, y₀, true))) : Finset (DualCubeVertex n)) := by
  ext v
  simp only [mem_externalNeighborSet_iff, mem_dualCubeStarLeaves, Finset.mem_coe,
    Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_powersetCard,
    Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hv_not, u, ⟨i, hiI, rfl⟩, hadj⟩
    rw [dualCubeGraph_adj] at hadj
    rcases hadj with ⟨_, hv22, hv21, hadj⟩ | ⟨hu, _, _⟩ | ⟨hb, hv1, hv21⟩
    · obtain ⟨j, hv_upd⟩ := hypercubeGraph_adj_iff_exists_update_not.1 hadj
      rcases v with ⟨vx, vy, vb⟩
      simp only at hv22 hv21 hv_upd
      subst hv22 hv21
      by_cases hji : j = i
      · subst hji
        refine Or.inl (Or.inl (Or.inl ?_))
        ext <;> [simp [hv_upd]; rfl; rfl]
      · have hflip : vx = dualCubeFlipSet x₀ {i, j} := by
          rw [hv_upd]; ext k
          by_cases hkj : k = j <;> by_cases hki : k = i <;> simp_all [dualCubeFlipSet]
        by_cases hjI : j ∈ I
        · refine Or.inl (Or.inl (Or.inr ⟨{i, j}, ⟨Finset.insert_subset_iff.2 ⟨hiI,
            Finset.singleton_subset_iff.2 hjI⟩, Finset.card_pair (Ne.symm hji)⟩, ?_⟩))
          rw [hflip]
        · refine Or.inl (Or.inr ⟨(i, j), ⟨hiI, hjI⟩, ?_⟩)
          rw [hflip]
    · simp at hu
    · refine Or.inr ⟨i, hiI, ?_⟩
      rcases v with ⟨vx, vy, vb⟩
      simp only at hb hv1 hv21
      have hvb : vb = true := by cases vb <;> simp_all
      subst hvb
      ext <;> [simp [← hv1, dualCubeFlipSet_singleton]; exact congrFun hv21 _; rfl]
  · rintro (((rfl | ⟨P, ⟨hPI, hPcard⟩, rfl⟩) | ⟨⟨i, j⟩, ⟨hiI, hjI⟩, rfl⟩) | ⟨i, hiI, rfl⟩)
    · refine ⟨?_, (Function.update x₀ hI.choose (!x₀ hI.choose), y₀, false),
        ⟨hI.choose, hI.choose_spec, rfl⟩, ?_⟩
      · rintro ⟨i, _, heq⟩
        have h1 := congrFun (congrArg Prod.fst heq) i; simp at h1
      · rw [dualCubeGraph_adj]
        exact Or.inl ⟨rfl, rfl, rfl, (hypercubeGraph_adj_iff_exists_update_not.2
          ⟨hI.choose, by simp⟩).symm⟩
    · refine ⟨?_, ?_⟩
      · rintro ⟨i, _, heq⟩
        have hf : dualCubeFlipSet x₀ P = dualCubeFlipSet x₀ {i} := by
          simpa [dualCubeFlipSet_singleton] using congrArg Prod.fst heq
        have hc := congrArg Finset.card (dualCubeFlipSet_injective x₀ hf)
        rw [hPcard, Finset.card_singleton] at hc; omega
      · obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.1 hPcard
        refine ⟨(Function.update x₀ i (!x₀ i), y₀, false),
          ⟨i, hPI (Finset.mem_insert_self i _), rfl⟩, ?_⟩
        rw [dualCubeGraph_adj, ← dualCubeFlipSet_singleton]
        exact Or.inl ⟨rfl, rfl, rfl, dualCubeFlipSet_adj_singleton_pair x₀ hij⟩
    · have hij : i ≠ j := fun h ↦ hjI (h ▸ hiI)
      refine ⟨?_, (Function.update x₀ i (!x₀ i), y₀, false), ⟨i, hiI, rfl⟩, ?_⟩
      · rintro ⟨k, _, heq⟩
        have hf : dualCubeFlipSet x₀ {i, j} = dualCubeFlipSet x₀ {k} := by
          simpa [dualCubeFlipSet_singleton] using congrArg Prod.fst heq
        have hc := congrArg Finset.card (dualCubeFlipSet_injective x₀ hf)
        rw [Finset.card_pair hij, Finset.card_singleton] at hc; omega
      · rw [dualCubeGraph_adj, ← dualCubeFlipSet_singleton]
        exact Or.inl ⟨rfl, rfl, rfl, dualCubeFlipSet_adj_singleton_pair x₀ hij⟩
    · refine ⟨?_, (Function.update x₀ i (!x₀ i), y₀, false), ⟨i, hiI, rfl⟩, ?_⟩
      · rintro ⟨k, _, heq⟩
        have hb := congrArg (fun w : DualCubeVertex n ↦ w.2.2) heq; simp at hb
      · rw [dualCubeGraph_adj, dualCubeFlipSet_singleton]
        exact Or.inr (Or.inr ⟨by simp, rfl, rfl⟩)

/-- Exact external neighborhood cardinality `r * n - r * (r + 1) / 2 + 1` for a star-leaf set
`dualCubeStarLeaves x₀ y₀ I` with `1 ≤ I.card` and `2 ≤ n`. -/
theorem ncard_externalNeighborSet_dualCubeStarLeaves {n : ℕ} (hn : 2 ≤ n)
    (x₀ y₀ : Fin (n - 1) → Bool) {I : Finset (Fin (n - 1))} (hI_pos : 1 ≤ I.card) :
    ((dualCubeGraph n).externalNeighborSet (dualCubeStarLeaves x₀ y₀ I)).ncard =
      I.card * n - I.card * (I.card + 1) / 2 + 1 := by
  have hIne : I.Nonempty := Finset.card_pos.1 hI_pos
  let S₀ : Finset (DualCubeVertex n) := {(x₀, y₀, false)}
  let S₁ : Finset (DualCubeVertex n) :=
    (I.powersetCard 2).image (fun P ↦ (dualCubeFlipSet x₀ P, y₀, false))
  let S₂ : Finset (DualCubeVertex n) :=
    (I ×ˢ (Finset.univ \ I)).image (fun p ↦ (dualCubeFlipSet x₀ {p.1, p.2}, y₀, false))
  let S₃ : Finset (DualCubeVertex n) := I.image (fun i ↦ (dualCubeFlipSet x₀ {i}, y₀, true))
  have hS_eq : (dualCubeGraph n).externalNeighborSet (dualCubeStarLeaves x₀ y₀ I) =
      ((S₀ ∪ S₁ ∪ S₂ ∪ S₃ : Finset (DualCubeVertex n)) : Set (DualCubeVertex n)) :=
    dualCubeStarLeaves_externalNeighborSet_eq x₀ y₀ hIne
  have hS₁_inj : Function.Injective (fun P ↦ (dualCubeFlipSet x₀ P, y₀, false)) :=
    fun _ _ h ↦ dualCubeFlipSet_injective x₀ (congrArg Prod.fst h)
  have hS₂_inj : Set.InjOn (fun p : Fin (n - 1) × Fin (n - 1) ↦
      (dualCubeFlipSet x₀ {p.1, p.2}, y₀, false)) ↑(I ×ˢ (Finset.univ \ I)) := by
    intro ⟨i₁, j₁⟩ hp₁ ⟨i₂, j₂⟩ hp₂ h
    have hp₁' := Finset.mem_product.1 hp₁
    have hp₂' := Finset.mem_product.1 hp₂
    have hi₁ : i₁ ∈ I := hp₁'.1
    have hj₁ : j₁ ∉ I := (Finset.mem_sdiff.1 hp₁'.2).2
    have hi₂ : i₂ ∈ I := hp₂'.1
    have hj₂ : j₂ ∉ I := (Finset.mem_sdiff.1 hp₂'.2).2
    have heq := dualCubeFlipSet_injective x₀ (congrArg Prod.fst h)
    have hmem_i : i₁ ∈ ({i₂, j₂} : Finset _) := heq ▸ Finset.mem_insert_self i₁ _
    have hmem_j : j₁ ∈ ({i₂, j₂} : Finset _) :=
      heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j₁)
    rcases Finset.mem_insert.1 hmem_i with hi | hi
    · rcases Finset.mem_insert.1 hmem_j with hj | hj
      · exact absurd (hj ▸ hi₂) hj₁
      · exact Prod.ext hi (Finset.mem_singleton.1 hj)
    · exact absurd (Finset.mem_singleton.1 hi ▸ hi₁) hj₂
  have hS₃_inj : Function.Injective (fun i : Fin (n - 1) ↦ (dualCubeFlipSet x₀ {i}, y₀, true)) :=
    fun _ _ h ↦ Finset.singleton_injective (dualCubeFlipSet_injective x₀ (congrArg Prod.fst h))
  have hdisj01 : Disjoint S₀ S₁ := Finset.disjoint_left.2 fun v hv0 hv1 ↦ by
    rw [Finset.mem_singleton] at hv0; subst hv0
    obtain ⟨P, hP, heq⟩ := Finset.mem_image.1 hv1
    have hf := dualCubeFlipSet_injective x₀ ((congrArg Prod.fst heq).trans
      (dualCubeFlipSet_empty x₀).symm)
    rw [hf] at hP; simp at hP
  have hdisj01_2 : Disjoint (S₀ ∪ S₁) S₂ := Finset.disjoint_left.2 fun v hv01 hv2 ↦ by
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_image.1 hv2
    have hij' := Finset.mem_product.1 hij
    have hiI : i ∈ I := hij'.1
    have hjI : j ∉ I := (Finset.mem_sdiff.1 hij'.2).2
    have hne : i ≠ j := fun h ↦ hjI (h ▸ hiI)
    rcases Finset.mem_union.1 hv01 with hv0 | hv1
    · rw [Finset.mem_singleton] at hv0
      have hf := dualCubeFlipSet_injective x₀ ((congrArg Prod.fst hv0).trans
        (dualCubeFlipSet_empty x₀).symm)
      have hc := congrArg Finset.card hf
      rw [Finset.card_pair hne, Finset.card_empty] at hc; omega
    · obtain ⟨P, hP, heq⟩ := Finset.mem_image.1 hv1
      have hf := dualCubeFlipSet_injective x₀ (congrArg Prod.fst heq)
      exact hjI ((Finset.mem_powersetCard.1 hP).1 (hf ▸
        Finset.mem_insert_of_mem (Finset.mem_singleton_self j)))
  have hdisj012_3 : Disjoint (S₀ ∪ S₁ ∪ S₂) S₃ := Finset.disjoint_left.2 fun v hv012 hv3 ↦ by
    obtain ⟨i, _, heq⟩ := Finset.mem_image.1 hv3
    have hb : v.2.2 = true := by rw [← heq]
    rcases Finset.mem_union.1 hv012 with hv01 | hv2
    · rcases Finset.mem_union.1 hv01 with hv0 | hv1
      · rw [Finset.mem_singleton] at hv0; subst hv0; simp at hb
      · obtain ⟨P, _, rfl⟩ := Finset.mem_image.1 hv1; simp at hb
    · obtain ⟨p, _, rfl⟩ := Finset.mem_image.1 hv2; simp at hb
  rw [hS_eq, Set.ncard_coe_finset,
    Finset.card_union_of_disjoint hdisj012_3,
    Finset.card_union_of_disjoint hdisj01_2,
    Finset.card_union_of_disjoint hdisj01]
  have hc0 : S₀.card = 1 := Finset.card_singleton _
  have hc1 : S₁.card = I.card * (I.card - 1) / 2 := by
    rw [Finset.card_image_of_injective _ hS₁_inj, Finset.card_powersetCard, Nat.choose_two_right]
  have hc2 : S₂.card = I.card * ((n - 1) - I.card) := by
    rw [Finset.card_image_of_injOn hS₂_inj, Finset.card_product,
      Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ, Fintype.card_fin]
  have hc3 : S₃.card = I.card := Finset.card_image_of_injective _ hS₃_inj
  have hI_le : I.card ≤ n - 1 := by simpa [Fintype.card_fin] using Finset.card_le_univ I
  rw [hc0, hc1, hc2, hc3]
  obtain ⟨q₁, hq₁⟩ := two_dvd_pred_mul_basic I.card
  obtain ⟨q₂, hq₂⟩ := two_dvd_mul_succ_basic I.card
  have hq₁' : I.card * (I.card - 1) = 2 * q₁ := by linarith
  rw [hq₁', Nat.mul_div_cancel_left _ (by decide), hq₂, Nat.mul_div_cancel_left _ (by decide)]
  have hq₂le : q₂ ≤ I.card * n := by
    have : I.card * (I.card + 1) ≤ I.card * (2 * n) := Nat.mul_le_mul_left I.card (by omega)
    rw [hq₂] at this; linarith
  have hn1 : 1 ≤ n := by omega
  zify [hI_pos, hn1, hI_le, hq₂le] at hq₁' hq₂ ⊢
  linarith

end StarLeaves

end SimpleGraph
