module

public import PaperLib.Combinatorics.SimpleGraph.Chordal.Perfection
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# `k`-Trees, `2`-Trees, and Extremal Degree Bounds

This module defines **`k`-trees** (`SimpleGraph.IsKTree`) and **`2`-trees**
(`SimpleGraph.IsTwoTree`) on finite simple graphs (`SimpleGraph V`), establishes their foundational
API, isomorphism invariance, and edge-count formulas, and proves the degree and extremal-diamond
theorems for `2`-trees.

## Main declarations

* **Definitions and foundational API**: `SimpleGraph.IsKTree`, `SimpleGraph.isKTree_def`,
  `SimpleGraph.isKTree_iff`, `SimpleGraph.IsKTree.card_ge`, `SimpleGraph.isKTree_top_of_card`,
  `SimpleGraph.Iso.isKTree_iff`, `SimpleGraph.IsKTree.exists_elim_step`,
  `SimpleGraph.IsKTree.exists_simplicial_degree_eq`, `SimpleGraph.IsKTree.two_mul_card_edgeFinset`.
* **`2`-tree API and degree bounds**: `SimpleGraph.IsTwoTree`, `SimpleGraph.isTwoTree_def`,
  `SimpleGraph.isTwoTree_iff`, `SimpleGraph.IsKTree.isTwoTree`, `SimpleGraph.Iso.isTwoTree_iff`,
  `SimpleGraph.IsTwoTree.card_edgeFinset`, `SimpleGraph.IsTwoTree.two_le_degree`,
  `SimpleGraph.IsTwoTree.not_adj_of_degree_eq_two`,
  `SimpleGraph.IsTwoTree.four_le_maxDegree_of_five_le_card`,
  `SimpleGraph.IsTwoTree.iso_diamondGraph_of_card_eq_four`,
  `SimpleGraph.IsTwoTree.iso_diamondGraph_of_maxDegree_eq_three`,
  `SimpleGraph.IsTwoTree.two_le_maxDegree`,
  `SimpleGraph.IsTwoTree.maxDegree_eq_two_iff_card_eq_three`.
* **Concrete witnesses**: `SimpleGraph.isTwoTree_diamondGraph`,
  `SimpleGraph.maxDegree_diamondGraph`, `SimpleGraph.isTwoTree_top_fin_three`,
  `SimpleGraph.not_isTwoTree_top_fin_four`, `SimpleGraph.isKTree_three_top_fin_four`.

## References

* MacKenzie Carr, Eun-Kyung Cho, Nicholas Crawford, Vesna Iršič, Leilani Pai, et al., *On the
  interval coloring impropriety of graphs*, arXiv:2312.14881 (2023) (source licensed under CC BY
  4.0).
-/

public section

open scoped Finset

universe u v

namespace SimpleGraph

/-! ### 1. `k`-Trees and Foundational API -/

section IsKTree

private lemma natCard_ne {V : Type*} [Finite V] (v : V) :
    Nat.card {x : V | x ≠ v} = Nat.card V - 1 := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have h1 := Fintype.card_subtype_compl (fun x : V ↦ x = v)
  simp only [Fintype.card_unique] at h1
  exact h1

private def isKTreeAt (k : ℕ) :
    ℕ → ∀ {V : Type u} [Finite V], SimpleGraph V → Prop
  | 0, _, _, _ => False
  | m + 1, V, _, G =>
      (m + 1 = k + 1 ∧ G = ⊤) ∨
        (k + 1 < m + 1 ∧
          ∃ (v : V) (U : Finset V),
            (∀ u : V, G.Adj v u ↔ u ∈ U) ∧
            U.card = k ∧
            G.IsClique (U : Set V) ∧
            isKTreeAt k m (G.induce {x : V | x ≠ v}))

/-- A finite simple graph `G` is a **`k`-tree** (`SimpleGraph.IsKTree`) if either `G = ⊤` on
`k + 1` vertices, or `Nat.card V > k + 1` and there exist a vertex `v` and a `k`-clique `U` equal
to the neighborhood of `v` such that deleting `v` leaves a `k`-tree. -/
def IsKTree {V : Type u} (G : SimpleGraph V) [Finite V] (k : ℕ) : Prop :=
  isKTreeAt k (Nat.card V) G

/-- Recursive characterization of `SimpleGraph.IsKTree`. -/
theorem isKTree_iff {V : Type u} [Finite V] {G : SimpleGraph V} {k : ℕ} :
    G.IsKTree k ↔
      (Nat.card V = k + 1 ∧ G = ⊤) ∨
        (k + 1 < Nat.card V ∧
          ∃ (v : V) (U : Finset V),
            (∀ u : V, G.Adj v u ↔ u ∈ U) ∧
            U.card = k ∧
            G.IsClique (U : Set V) ∧
            (G.induce {x : V | x ≠ v}).IsKTree k) := by
  unfold IsKTree
  cases hcard : Nat.card V with
  | zero =>
    simp [isKTreeAt]
  | succ m =>
    have hsub (v : V) : Nat.card {x : V | x ≠ v} = m := by
      rw [natCard_ne v, hcard, Nat.add_sub_cancel]
    simp only [isKTreeAt]
    refine or_congr Iff.rfl (and_congr Iff.rfl (exists_congr fun v ↦ exists_congr fun U ↦ ?_))
    simp only [hsub v]

/-- Definitional expansion of `SimpleGraph.IsKTree`. -/
theorem isKTree_def {V : Type u} [Finite V] (G : SimpleGraph V) (k : ℕ) :
    G.IsKTree k =
      ((Nat.card V = k + 1 ∧ G = ⊤) ∨
        (k + 1 < Nat.card V ∧
          ∃ (v : V) (U : Finset V),
            (∀ u : V, G.Adj v u ↔ u ∈ U) ∧
            U.card = k ∧
            G.IsClique (U : Set V) ∧
            (G.induce {x : V | x ≠ v}).IsKTree k)) :=
  propext isKTree_iff

/-- Every `k`-tree has at least `k + 1` vertices. -/
theorem IsKTree.card_ge {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ}
    (h : G.IsKTree k) : k + 1 ≤ Nat.card V := by
  rcases isKTree_iff.mp h with ⟨hcard, _⟩ | ⟨hlt, _⟩ <;> omega

/-- The complete graph `⊤` on `k + 1` vertices is a `k`-tree. -/
theorem isKTree_top_of_card {V : Type*} [Finite V] {k : ℕ} (h : Nat.card V = k + 1) :
    (⊤ : SimpleGraph V).IsKTree k :=
  isKTree_iff.mpr (.inl ⟨h, rfl⟩)

private lemma isKTree_of_iso_aux :
    ∀ (n : ℕ) {V : Type u} {W : Type v} [Finite V] [Finite W]
      {k : ℕ} {G : SimpleGraph V} {H : SimpleGraph W},
      Nat.card V = n → (G ≃g H) → G.IsKTree k → H.IsKTree k
  | 0, V, W, _, _, k, G, H, hcard, _, hG => by
    have hge := hG.card_ge
    omega
  | m + 1, V, W, _, _, k, G, H, hcard, e, hG => by
    have hcardW : Nat.card W = m + 1 := (Nat.card_congr e.toEquiv).symm.trans hcard
    rw [isKTree_iff]
    rcases isKTree_iff.mp hG with ⟨hV, rfl⟩ | ⟨hlt, v, U, hN, hUcard, hUcl, hInd⟩
    · refine .inl ⟨by omega, ?_⟩
      ext w₁ w₂
      simp only [top_adj, ne_eq]
      refine ⟨fun h ↦ h.ne, fun hne ↦ ?_⟩
      have hne' : e.symm w₁ ≠ e.symm w₂ := fun h ↦ hne (e.symm.injective h)
      exact (e.symm.map_adj_iff.mp ((top_adj _ _).2 hne'))
    · refine .inr ⟨by omega, e v, U.map e.toEquiv.toEmbedding, ?_, by simpa using hUcard, ?_, ?_⟩
      · intro w
        rw [Finset.mem_map]
        constructor
        · intro hadj
          exact ⟨e.symm w, (hN (e.symm w)).mp (by simpa using e.symm.map_adj_iff.mpr hadj),
            by simp⟩
        · rintro ⟨u, huU, rfl⟩
          exact e.map_adj_iff.mpr ((hN u).mpr huU)
      · intro x hx y hy hxy
        rcases Finset.mem_map.mp (Finset.mem_coe.mp hx) with ⟨a, ha, rfl⟩
        rcases Finset.mem_map.mp (Finset.mem_coe.mp hy) with ⟨b, hb, rfl⟩
        have hab : a ≠ b := fun h ↦ hxy (congrArg e h)
        exact e.map_adj_iff.mpr (hUcl ha hb hab)
      · let e' : G.induce {x : V | x ≠ v} ≃g H.induce {y : W | y ≠ e v} :=
          { toFun := fun x ↦ ⟨e x.val, fun h ↦ x.property (e.injective h)⟩
            invFun := fun y ↦ ⟨e.symm y.val, fun h ↦ y.property (by simpa using congrArg e h)⟩
            left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.val)
            right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.val)
            map_rel_iff' := by
              intro a b
              exact e.map_rel_iff }
        have hsub : Nat.card {x : V | x ≠ v} = m := by
          rw [natCard_ne v, hcard, Nat.add_sub_cancel]
        exact isKTree_of_iso_aux m hsub e' hInd

/-- Being a `k`-tree is invariant under graph isomorphism across arbitrary universes. -/
theorem Iso.isKTree_iff {V : Type u} {W : Type v} [Finite V] [Finite W]
    {k : ℕ} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.IsKTree k ↔ H.IsKTree k :=
  ⟨fun h ↦ isKTree_of_iso_aux (Nat.card V) rfl e h,
    fun h ↦ isKTree_of_iso_aux (Nat.card W) rfl e.symm h⟩

/-- If `G` is a `k`-tree with `k + 2 ≤ Nat.card V`, then `G` admits an elimination vertex `v`
with a `k`-clique neighborhood `U` of cardinality `k` whose deletion is a `k`-tree. -/
theorem IsKTree.exists_elim_step {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hG : G.IsKTree k) (hcard : k + 2 ≤ Nat.card V) :
    ∃ (v : V) (U : Finset V),
      (∀ u : V, G.Adj v u ↔ u ∈ U) ∧
      U.card = k ∧
      G.IsClique (U : Set V) ∧
      (G.induce {x : V | x ≠ v}).IsKTree k := by
  rcases isKTree_iff.mp hG with ⟨hV, _⟩ | ⟨_, h⟩
  · omega
  · exact h

/-- On a `Fintype` vertex set with decidable adjacency, a `k`-tree with `k + 2 ≤ Fintype.card V`
contains a simplicial vertex `v` of degree `k` whose deletion `G - v` is a `k`-tree. -/
theorem IsKTree.exists_simplicial_degree_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hG : G.IsKTree k) (hcard : k + 2 ≤ Fintype.card V) :
    ∃ v : V, G.IsSimplicial v ∧ G.degree v = k ∧ (G.induce {x : V | x ≠ v}).IsKTree k := by
  rw [← Nat.card_eq_fintype_card] at hcard
  obtain ⟨v, U, hN, hUcard, hUcl, hInd⟩ := hG.exists_elim_step hcard
  have hNU : G.neighborFinset v = U := by
    ext u
    rw [mem_neighborFinset, hN u]
  have hsimp : G.IsSimplicial v := by
    rw [isSimplicial_iff]
    have hset : G.neighborSet v = (U : Set V) := by
      ext u
      rw [mem_neighborSet, Finset.mem_coe, hN u]
    rwa [hset]
  have hdeg : G.degree v = k := by
    rw [← card_neighborFinset_eq_degree, hNU, hUcard]
  exact ⟨v, hsimp, hdeg, hInd⟩

private lemma degree_induce_ne {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (v : V) (u : {x : V | x ≠ v}) :
    (G.induce {x : V | x ≠ v}).degree u = ((G.neighborFinset u.val).erase v).card := by
  let s : Set V := {x : V | x ≠ v}
  have hmap := congrArg Finset.card (G.map_neighborFinset_induce (s := s) u)
  rw [Finset.card_map] at hmap
  rw [← card_neighborFinset_eq_degree, hmap]
  congr 1
  ext y
  simp [s, Finset.mem_erase, and_comm]

private lemma degree_induce_ne_add_one_of_adj {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v : V} {u : {x : V | x ≠ v}}
    (hadj : G.Adj v u.val) :
    (G.induce {x : V | x ≠ v}).degree u + 1 = G.degree u.val := by
  rw [degree_induce_ne, Finset.card_erase_add_one ((mem_neighborFinset G u.val v).mpr hadj.symm),
    card_neighborFinset_eq_degree]

private lemma degree_induce_ne_eq_of_not_adj {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v : V} {u : {x : V | x ≠ v}}
    (hnadj : ¬ G.Adj v u.val) :
    (G.induce {x : V | x ≠ v}).degree u = G.degree u.val := by
  rw [degree_induce_ne,
    Finset.erase_eq_of_notMem (by simpa [mem_neighborFinset] using fun h ↦ hnadj h.symm),
    card_neighborFinset_eq_degree]

private lemma degree_induce_ne_le {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (v : V) (u : {x : V | x ≠ v}) :
    (G.induce {x : V | x ≠ v}).degree u ≤ G.degree u.val := by
  rw [degree_induce_ne, ← card_neighborFinset_eq_degree]
  exact Finset.card_le_card (Finset.erase_subset _ _)

private lemma card_edgeFinset_eq_induce_ne_add_degree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (v : V) :
    #G.edgeFinset = #(G.induce {x : V | x ≠ v}).edgeFinset + G.degree v := by
  classical
  have hsum :
      ∑ u : V, G.degree u =
        G.degree v + ∑ u : {x : V | x ≠ v}, G.degree u.val := by
    let e : Option {x : V | x ≠ v} ≃ V :=
      { toFun := fun | none => v | some x => x.val
        invFun := fun x ↦ if hx : x = v then none else some ⟨x, hx⟩
        left_inv := by
          rintro (_ | ⟨x, hx⟩)
          · simp
          · dsimp only
            split_ifs with hxv
            · exact (hx hxv).elim
            · rfl
        right_inv := by intro x; by_cases hx : x = v <;> simp [hx] }
    rw [← Fintype.sum_equiv e (fun o ↦ G.degree (e o)) (fun x ↦ G.degree x) (fun _ ↦ rfl),
      Fintype.sum_option]
    rfl
  have hsumSub :
      ∑ u : {x : V | x ≠ v}, G.degree u.val =
        (∑ u : {x : V | x ≠ v}, (G.induce {x : V | x ≠ v}).degree u) + G.degree v := by
    have hterm (u : {x : V | x ≠ v}) :
        G.degree u.val =
          (G.induce {x : V | x ≠ v}).degree u + if G.Adj v u.val then 1 else 0 := by
      by_cases hadj : G.Adj v u.val
      · rw [ite_eq_left_iff.mpr (fun h ↦ (h hadj).elim), degree_induce_ne_add_one_of_adj hadj]
      · rw [ite_eq_right_iff.mpr (fun h ↦ (hadj h).elim), degree_induce_ne_eq_of_not_adj hadj,
          add_zero]
    simp_rw [hterm, Finset.sum_add_distrib]
    congr 1
    rw [← card_neighborFinset_eq_degree, Finset.sum_boole, Nat.cast_id]
    refine Finset.card_bij (fun u _ ↦ u.val) ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      exact (mem_neighborFinset G v u.val).mpr hu
    · intro _ _ _ _ h
      exact Subtype.ext h
    · intro w hw
      have hadj : G.Adj v w := (mem_neighborFinset G v w).mp hw
      exact ⟨⟨w, hadj.ne.symm⟩, by simp [hadj], rfl⟩
  have h2 := G.sum_degrees_eq_twice_card_edges
  have h2sub := (G.induce {x : V | x ≠ v}).sum_degrees_eq_twice_card_edges
  omega

private lemma two_mul_card_edgeFinset_aux :
    ∀ (n : ℕ) {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ},
      Fintype.card V = n → G.IsKTree k →
        2 * #G.edgeFinset + k * (k + 1) = 2 * k * Fintype.card V
  | 0, V, _, G, _, k, hn, hG => by
    have hge := hG.card_ge
    rw [Nat.card_eq_fintype_card, hn] at hge
    omega
  | m + 1, V, _, G, _, k, hn, hG => by
    classical
    by_cases hbase : Fintype.card V = k + 1
    · have htop : G = ⊤ := by
        rcases isKTree_iff.mp hG with ⟨_, htop⟩ | ⟨hlt, _⟩
        · exact htop
        · rw [Nat.card_eq_fintype_card] at hlt
          omega
      subst htop
      have hdeg (v : V) : (⊤ : SimpleGraph V).degree v = k := by
        rw [((⊤ : SimpleGraph V).degree_eq_card_sub_one v).mpr IsUniversal.top, hbase,
          Nat.add_sub_cancel]
      have hdegsum : ∑ _v : V, (⊤ : SimpleGraph V).degree _v = Fintype.card V * k := by
        simp [hdeg]
      have h2 := (⊤ : SimpleGraph V).sum_degrees_eq_twice_card_edges
      rw [hdegsum, hbase, Nat.mul_comm (k + 1) k] at h2
      rw [hbase, Nat.mul_assoc 2 k (k + 1), Nat.two_mul (k * (k + 1)), ← h2]
    · have hge := hG.card_ge
      rw [Nat.card_eq_fintype_card] at hge
      have hk2 : k + 2 ≤ Fintype.card V := by omega
      obtain ⟨v, _, hdeg, hInd⟩ := hG.exists_simplicial_degree_eq hk2
      have hsub : Fintype.card {x : V | x ≠ v} = m := by
        rw [← Nat.card_eq_fintype_card, natCard_ne v, Nat.card_eq_fintype_card, hn,
          Nat.add_sub_cancel]
      have ih := two_mul_card_edgeFinset_aux m hsub hInd
      have hedge := card_edgeFinset_eq_induce_ne_add_degree (G := G) v
      have hcardSub : 2 * k * Fintype.card V = 2 * k * Fintype.card {x : V | x ≠ v} + 2 * k := by
        rw [hn, hsub, Nat.mul_succ]
      rw [hdeg] at hedge
      omega

/-- Edge-count identity for finite `k`-trees:
`2 * #G.edgeFinset + k * (k + 1) = 2 * k * Fintype.card V`. -/
theorem IsKTree.two_mul_card_edgeFinset {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hG : G.IsKTree k) :
    2 * #G.edgeFinset + k * (k + 1) = 2 * k * Fintype.card V :=
  two_mul_card_edgeFinset_aux (Fintype.card V) rfl hG

end IsKTree

/-! ### 2. `2`-Trees and Degree Bounds -/

section IsTwoTree

/-- A finite simple graph `G` is a **`2`-tree** (`SimpleGraph.IsTwoTree`) if it is a `k`-tree
for `k = 2`. -/
def IsTwoTree {V : Type u} (G : SimpleGraph V) [Finite V] : Prop :=
  G.IsKTree 2

/-- Characterization of `SimpleGraph.IsTwoTree` as `G.IsKTree 2`. -/
@[simp, grind =]
theorem isTwoTree_iff {V : Type u} [Finite V] (G : SimpleGraph V) :
    G.IsTwoTree ↔ G.IsKTree 2 := Iff.rfl

/-- Definitional expansion of `SimpleGraph.IsTwoTree`. -/
theorem isTwoTree_def {V : Type u} (G : SimpleGraph V) [Finite V] :
    G.IsTwoTree = G.IsKTree 2 :=
  propext (isTwoTree_iff G)

/-- Extract `SimpleGraph.IsTwoTree` from `G.IsKTree 2`. -/
theorem IsKTree.isTwoTree {V : Type u} [Finite V] {G : SimpleGraph V} (h : G.IsKTree 2) :
    G.IsTwoTree := h

/-- Being a `2`-tree is invariant under graph isomorphism across arbitrary universes. -/
theorem Iso.isTwoTree_iff {V : Type u} {W : Type v} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.IsTwoTree ↔ H.IsTwoTree :=
  e.isKTree_iff

/-- Edge-count formula for finite `2`-trees: `#G.edgeFinset + 3 = 2 * Fintype.card V`. -/
theorem IsTwoTree.card_edgeFinset {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsTwoTree) :
    #G.edgeFinset + 3 = 2 * Fintype.card V := by
  have h := (isTwoTree_iff G |>.mp hG).two_mul_card_edgeFinset
  omega

private lemma two_le_degree_aux :
    ∀ (n : ℕ) {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj],
      Fintype.card V = n → G.IsTwoTree → ∀ v : V, 2 ≤ G.degree v
  | 0, V, _, G, _, hn, hG, v => by
    have hge := (isTwoTree_iff G |>.mp hG).card_ge
    rw [Nat.card_eq_fintype_card, hn] at hge
    omega
  | m + 1, V, _, G, _, hn, hG, v => by
    classical
    by_cases hbase : Fintype.card V = 3
    · have htop : G = ⊤ := by
        rcases isKTree_iff.mp (isTwoTree_iff G |>.mp hG) with ⟨_, htop⟩ | ⟨hlt, _⟩
        · exact htop
        · rw [Nat.card_eq_fintype_card] at hlt
          omega
      subst htop
      rw [((⊤ : SimpleGraph V).degree_eq_card_sub_one v).mpr IsUniversal.top, hbase]
    · have hge := (isTwoTree_iff G |>.mp hG).card_ge
      rw [Nat.card_eq_fintype_card] at hge
      have h4 : 4 ≤ Fintype.card V := by omega
      obtain ⟨w, _, hdeg, hInd⟩ := (isTwoTree_iff G |>.mp hG).exists_simplicial_degree_eq h4
      by_cases hvw : v = w
      · subst hvw; exact hdeg.ge
      · have hsub : Fintype.card {x : V | x ≠ w} = m := by
          rw [← Nat.card_eq_fintype_card, natCard_ne w, Nat.card_eq_fintype_card, hn,
            Nat.add_sub_cancel]
        have ih := two_le_degree_aux m hsub hInd ⟨v, hvw⟩
        exact ih.trans (degree_induce_ne_le w ⟨v, hvw⟩)

/-- Every vertex in a `2`-tree has degree at least `2`. -/
theorem IsTwoTree.two_le_degree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsTwoTree) : ∀ v : V, 2 ≤ G.degree v :=
  two_le_degree_aux (Fintype.card V) rfl hG

private lemma not_adj_of_degree_eq_two_aux :
    ∀ (n : ℕ) {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj],
      Fintype.card V = n → G.IsTwoTree → 4 ≤ Fintype.card V →
        ∀ u v : V, G.degree u = 2 → G.degree v = 2 → ¬ G.Adj u v
  | 0, V, _, G, _, hn, _, h4, _, _, _, _, _ => by omega
  | m + 1, V, _, G, _, hn, hG, h4, u, v, hu, hv, hadj => by
    classical
    obtain ⟨w, _, hdegw, hInd⟩ := (isTwoTree_iff G |>.mp hG).exists_simplicial_degree_eq h4
    have hsub : Fintype.card {x : V | x ≠ w} = m := by
      rw [← Nat.card_eq_fintype_card, natCard_ne w, Nat.card_eq_fintype_card, hn,
        Nat.add_sub_cancel]
    by_cases huw : u = w
    · subst huw
      have hvw : v ≠ u := hadj.ne.symm
      have h1 : (G.induce {x : V | x ≠ u}).degree ⟨v, hvw⟩ + 1 = G.degree v :=
        degree_induce_ne_add_one_of_adj hadj
      have h2 := hInd.isTwoTree.two_le_degree ⟨v, hvw⟩
      omega
    · by_cases hvw : v = w
      · subst hvw
        have h1 : (G.induce {x : V | x ≠ v}).degree ⟨u, huw⟩ + 1 = G.degree u :=
          degree_induce_ne_add_one_of_adj hadj.symm
        have h2 := hInd.isTwoTree.two_le_degree ⟨u, huw⟩
        omega
      · have hnwu : ¬ G.Adj w u := by
          intro hwu
          have h1 : (G.induce {x : V | x ≠ w}).degree ⟨u, huw⟩ + 1 = G.degree u :=
            degree_induce_ne_add_one_of_adj hwu
          have h2 := hInd.isTwoTree.two_le_degree ⟨u, huw⟩
          omega
        have hnwv : ¬ G.Adj w v := by
          intro hwv
          have h1 : (G.induce {x : V | x ≠ w}).degree ⟨v, hvw⟩ + 1 = G.degree v :=
            degree_induce_ne_add_one_of_adj hwv
          have h2 := hInd.isTwoTree.two_le_degree ⟨v, hvw⟩
          omega
        by_cases hcard4 : Fintype.card V = 4
        · have huv : u ≠ v := hadj.ne
          have hdisj : Disjoint (G.neighborFinset w) {u, v} := by
            rw [Finset.disjoint_left]
            intro x hx hxuv
            rw [mem_neighborFinset] at hx
            rcases Finset.mem_insert.mp hxuv with rfl | hx'
            · exact hnwu hx
            · rw [Finset.mem_singleton] at hx'
              subst hx'
              exact hnwv hx
          have hsubW : insert w (G.neighborFinset w ∪ {u, v}) ⊆ Finset.univ :=
            Finset.subset_univ _
          have hwNotMem : w ∉ G.neighborFinset w ∪ {u, v} := by
            simp only [Finset.mem_union, mem_neighborFinset, Finset.mem_singleton,
              Finset.mem_insert]
            rintro (h | h | h)
            · exact G.ne_of_adj h rfl
            · exact huw h.symm
            · exact hvw h.symm
          have hcardUnion :
              (insert w (G.neighborFinset w ∪ {u, v})).card = 5 := by
            rw [Finset.card_insert_of_notMem hwNotMem, Finset.card_union_of_disjoint hdisj,
              card_neighborFinset_eq_degree, hdegw, Finset.card_pair huv]
          have hle := Finset.card_le_univ (insert w (G.neighborFinset w ∪ {u, v}))
          omega
        · have hm4 : 4 ≤ Fintype.card {x : V | x ≠ w} := by
            rw [hsub]
            omega
          have hdu : (G.induce {x : V | x ≠ w}).degree ⟨u, huw⟩ = 2 := by
            rw [degree_induce_ne_eq_of_not_adj hnwu, hu]
          have hdv : (G.induce {x : V | x ≠ w}).degree ⟨v, hvw⟩ = 2 := by
            rw [degree_induce_ne_eq_of_not_adj hnwv, hv]
          exact not_adj_of_degree_eq_two_aux m hsub hInd.isTwoTree hm4 ⟨u, huw⟩ ⟨v, hvw⟩
            hdu hdv hadj

/-- In a `2`-tree on at least `4` vertices, no two vertices of degree `2` are adjacent. -/
theorem IsTwoTree.not_adj_of_degree_eq_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsTwoTree) (hcard : 4 ≤ Fintype.card V) :
    ∀ u v : V, G.degree u = 2 → G.degree v = 2 → ¬ G.Adj u v :=
  not_adj_of_degree_eq_two_aux (Fintype.card V) rfl hG hcard

/-- Every `2`-tree on at least `5` vertices has maximum degree at least `4`. -/
theorem IsTwoTree.four_le_maxDegree_of_five_le_card {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsTwoTree) (hcard : 5 ≤ Fintype.card V) :
    4 ≤ G.maxDegree := by
  classical
  obtain ⟨w, hsimp, hdegw, hInd⟩ :=
    (isTwoTree_iff G |>.mp hG).exists_simplicial_degree_eq (by omega)
  have hNcard : (G.neighborFinset w).card = 2 := by
    rw [card_neighborFinset_eq_degree, hdegw]
  obtain ⟨p, q, hpq, hN⟩ := Finset.card_eq_two.mp hNcard
  have hwp : G.Adj w p := (mem_neighborFinset G w p).mp (hN ▸ Finset.mem_insert_self p {q})
  have hwq : G.Adj w q :=
    (mem_neighborFinset G w q).mp (hN ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q))
  have hpw : p ≠ w := hwp.ne.symm
  have hqw : q ≠ w := hwq.ne.symm
  have hpqAdj : G.Adj p q :=
    (isSimplicial_iff.mp hsimp) ((mem_neighborSet G w p).mpr hwp)
      ((mem_neighborSet G w q).mpr hwq) hpq
  let H := G.induce {x : V | x ≠ w}
  have hH : H.IsTwoTree := hInd.isTwoTree
  have hHcard : 4 ≤ Fintype.card {x : V | x ≠ w} := by
    rw [← Nat.card_eq_fintype_card, natCard_ne w, Nat.card_eq_fintype_card]
    omega
  let p' : {x : V | x ≠ w} := ⟨p, hpw⟩
  let q' : {x : V | x ≠ w} := ⟨q, hqw⟩
  have hp2 : 2 ≤ H.degree p' := hH.two_le_degree p'
  have hq2 : 2 ≤ H.degree q' := hH.two_le_degree q'
  have hnot : ¬ (H.degree p' = 2 ∧ H.degree q' = 2) := by
    rintro ⟨hpEq, hqEq⟩
    exact hH.not_adj_of_degree_eq_two hHcard p' q' hpEq hqEq hpqAdj
  rcases lt_or_ge 2 (H.degree p') with hp3 | hple
  · have hdegp : H.degree p' + 1 = G.degree p := degree_induce_ne_add_one_of_adj hwp
    have hle : G.degree p ≤ G.maxDegree := G.degree_le_maxDegree p
    omega
  · have hq3 : 3 ≤ H.degree q' := by omega
    have hdegq : H.degree q' + 1 = G.degree q := degree_induce_ne_add_one_of_adj hwq
    have hle : G.degree q ≤ G.maxDegree := G.degree_le_maxDegree q
    omega

/-- Every `2`-tree on `4` vertices is isomorphic to `SimpleGraph.diamondGraph`. -/
theorem IsTwoTree.iso_diamondGraph_of_card_eq_four {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsTwoTree) (hcard : Fintype.card V = 4) :
    Nonempty (G ≃g diamondGraph) := by
  classical
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  obtain ⟨w, _, hdegw, hInd⟩ :=
    (isTwoTree_iff G |>.mp hG).exists_simplicial_degree_eq (by omega)
  have hIndCard : Nat.card {x : V | x ≠ w} = 3 := by
    rw [natCard_ne w, Nat.card_eq_fintype_card, hcard]
  have hIndTop : G.induce {x : V | x ≠ w} = ⊤ := by
    rcases isKTree_iff.mp hInd with ⟨_, htop⟩ | ⟨hlt, _⟩
    · exact htop
    · omega
  have hNcard : (G.neighborFinset w).card = 2 := by
    rw [card_neighborFinset_eq_degree, hdegw]
  obtain ⟨a, b, hab, hN⟩ := Finset.card_eq_two.mp hNcard
  have hwa : G.Adj w a := (mem_neighborFinset G w a).mp (hN ▸ Finset.mem_insert_self a {b})
  have hwb : G.Adj w b :=
    (mem_neighborFinset G w b).mp (hN ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
  have haw : a ≠ w := hwa.ne.symm
  have hbw : b ≠ w := hwb.ne.symm
  have hremCard : (Finset.univ \ {w, a, b} : Finset V).card = 1 := by
    have hsub : ({w, a, b} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
    have h3 : ({w, a, b} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hab]
      simp [haw.symm, hbw.symm]
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ, hcard, h3]
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hremCard
  have hcMem : c ∈ Finset.univ \ ({w, a, b} : Finset V) := hc ▸ Finset.mem_singleton_self c
  have hcw : c ≠ w := by
    intro h
    simp [h] at hcMem
  have hca : c ≠ a := by
    intro h
    simp [h] at hcMem
  have hcb : c ≠ b := by
    intro h
    simp [h] at hcMem
  have hnwc : ¬ G.Adj w c := by
    intro hwc
    have hcN : c ∈ ({a, b} : Finset V) := hN ▸ (mem_neighborFinset G w c).mpr hwc
    simp [hca, hcb] at hcN
  have hncw : ¬ G.Adj c w := fun h ↦ hnwc h.symm
  have hIndAdj {x y : V} (hx : x ≠ w) (hy : y ≠ w) (hxy : x ≠ y) : G.Adj x y := by
    have htopAdj : (G.induce {z : V | z ≠ w}).Adj ⟨x, hx⟩ ⟨y, hy⟩ := by
      rw [hIndTop, top_adj]
      exact fun h ↦ hxy (congrArg Subtype.val h)
    exact htopAdj
  let f : Fin 4 → V := ![w, a, b, c]
  have hfInj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      dsimp [f] at hij
    · rfl
    · exact False.elim (haw hij.symm)
    · exact False.elim (hbw hij.symm)
    · exact False.elim (hcw hij.symm)
    · exact False.elim (haw hij)
    · rfl
    · exact False.elim (hab hij)
    · exact False.elim (hca hij.symm)
    · exact False.elim (hbw hij)
    · exact False.elim (hab hij.symm)
    · rfl
    · exact False.elim (hcb hij.symm)
    · exact False.elim (hcw hij)
    · exact False.elim (hca hij)
    · exact False.elim (hcb hij)
    · rfl
  let eEquiv : Fin 4 ≃ V :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfInj, by simp [hcard]⟩)
  let e : diamondGraph ≃g G :=
    { toEquiv := eEquiv
      map_rel_iff' := by
        intro i j
        have habAdj : G.Adj a b := hIndAdj haw hbw hab
        have hacAdj : G.Adj a c := hIndAdj haw hcw hca.symm
        have hbcAdj : G.Adj b c := hIndAdj hbw hcw hcb.symm
        fin_cases i <;> fin_cases j <;>
          simp [eEquiv, f, diamondGraph_adj, hwa, hwa.symm, hwb, hwb.symm, hnwc, hncw,
            habAdj, habAdj.symm, hacAdj, hacAdj.symm, hbcAdj, hbcAdj.symm] }
  exact ⟨e.symm⟩

/-- `SimpleGraph.diamondGraph` is a `2`-tree. -/
theorem isTwoTree_diamondGraph : diamondGraph.IsTwoTree := by
  rw [isTwoTree_iff, isKTree_iff]
  refine .inr ⟨by simp, 0, {1, 2}, ?_, by decide, ?_, ?_⟩
  · intro u
    fin_cases u <;> decide
  · intro x hx y hy hne
    fin_cases x <;> fin_cases y <;> simp_all
  · have htop : diamondGraph.induce {x : Fin 4 | x ≠ 0} = ⊤ := by
      ext ⟨x, hx⟩ ⟨y, hy⟩
      simp only [Set.mem_ofPred_eq] at hx hy
      fin_cases x <;> fin_cases y <;> dsimp at hx hy <;>
        first | exact absurd rfl hx | exact absurd rfl hy | simp [diamondGraph_adj]
    rw [htop]
    refine isKTree_top_of_card (V := {x : Fin 4 | x ≠ 0}) ?_
    rw [natCard_ne (0 : Fin 4)]
    simp

/-- The maximum degree of `SimpleGraph.diamondGraph` is `3`. -/
theorem maxDegree_diamondGraph : diamondGraph.maxDegree = 3 := by
  refine le_antisymm ?_ ?_
  · refine diamondGraph.maxDegree_le_of_forall_degree_le 3 fun v ↦ ?_
    have hlt := diamondGraph.degree_lt_card_verts v
    simp only [Fintype.card_fin] at hlt
    omega
  · have hdeg : diamondGraph.degree 1 = 3 := by decide
    exact hdeg ▸ diamondGraph.degree_le_maxDegree 1

/-- Every `2`-tree has maximum degree at least `2`. -/
theorem IsTwoTree.two_le_maxDegree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsTwoTree) : 2 ≤ G.maxDegree := by
  have hpos : 0 < Fintype.card V := by
    have hge := (isTwoTree_iff G |>.mp hG).card_ge
    rw [Nat.card_eq_fintype_card] at hge
    omega
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp hpos
  exact (hG.two_le_degree v).trans (G.degree_le_maxDegree v)

/-- A `2`-tree has maximum degree `3` only if it has `4` vertices and is isomorphic to
`SimpleGraph.diamondGraph`. -/
theorem IsTwoTree.iso_diamondGraph_of_maxDegree_eq_three {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTwoTree) (hmax : G.maxDegree = 3) :
    Nonempty (G ≃g diamondGraph) := by
  have hge := (isTwoTree_iff G |>.mp hG).card_ge
  rw [Nat.card_eq_fintype_card] at hge
  have hle : Fintype.card V ≤ 4 := by
    by_contra! h5
    have h4 : 4 ≤ G.maxDegree := hG.four_le_maxDegree_of_five_le_card h5
    omega
  have hpos : 0 < Fintype.card V := by omega
  have _ : Nonempty V := Fintype.card_pos_iff.mp hpos
  have hlt := G.maxDegree_lt_card_verts
  have hcard : Fintype.card V = 4 := by omega
  exact hG.iso_diamondGraph_of_card_eq_four hcard

/-- A `2`-tree has maximum degree `2` if and only if it has `3` vertices (so it is `K₃`). -/
theorem IsTwoTree.maxDegree_eq_two_iff_card_eq_three {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTwoTree) :
    G.maxDegree = 2 ↔ Fintype.card V = 3 := by
  constructor
  · intro hmax
    have hge := (isTwoTree_iff G |>.mp hG).card_ge
    rw [Nat.card_eq_fintype_card] at hge
    by_contra hne
    by_cases h4 : Fintype.card V = 4
    · obtain ⟨e⟩ := hG.iso_diamondGraph_of_card_eq_four h4
      rw [e.maxDegree_eq, maxDegree_diamondGraph] at hmax
      omega
    · have h5 : 5 ≤ Fintype.card V := by omega
      have h4deg := hG.four_le_maxDegree_of_five_le_card h5
      omega
  · intro hcard
    have htop : G = ⊤ := by
      rcases isKTree_iff.mp (isTwoTree_iff G |>.mp hG) with ⟨_, htop⟩ | ⟨hlt, _⟩
      · exact htop
      · rw [Nat.card_eq_fintype_card] at hlt
        omega
    subst htop
    have hdeg (v : V) : (⊤ : SimpleGraph V).degree v = 2 := by
      rw [((⊤ : SimpleGraph V).degree_eq_card_sub_one v).mpr IsUniversal.top, hcard]
    have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨v⟩ := hne
    exact le_antisymm
      ((⊤ : SimpleGraph V).maxDegree_le_of_forall_degree_le 2 fun w ↦ (hdeg w).le)
      ((hdeg v).symm.le.trans ((⊤ : SimpleGraph V).degree_le_maxDegree v))

end IsTwoTree

/-! ### 3. Concrete Witnesses -/

section Witnesses

/-- The complete graph `⊤` on `Fin 3` is a `2`-tree. -/
theorem isTwoTree_top_fin_three : (⊤ : SimpleGraph (Fin 3)).IsTwoTree :=
  isKTree_top_of_card (by simp)

/-- The complete graph `⊤` on `Fin 4` is not a `2`-tree. -/
theorem not_isTwoTree_top_fin_four : ¬ (⊤ : SimpleGraph (Fin 4)).IsTwoTree := by
  intro h
  obtain ⟨v, _, hdeg, _⟩ := (isTwoTree_iff _ |>.mp h).exists_simplicial_degree_eq (by simp)
  have h3 : (⊤ : SimpleGraph (Fin 4)).degree v = 3 := by simp
  omega

/-- The complete graph `⊤` on `Fin 4` is a `3`-tree. -/
theorem isKTree_three_top_fin_four : (⊤ : SimpleGraph (Fin 4)).IsKTree 3 :=
  isKTree_top_of_card (by simp)

end Witnesses

end SimpleGraph
