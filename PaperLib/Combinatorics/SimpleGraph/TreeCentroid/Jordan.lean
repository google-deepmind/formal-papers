module

public import PaperLib.Combinatorics.SimpleGraph.TreeCentroid.Defs

import PaperLib.Combinatorics.SimpleGraph.RootedTree
import PaperLib.Combinatorics.SimpleGraph.TreeCentroid.Basic
import PaperLib.Combinatorics.SimpleGraph.TreeSplitting

/-!
# Jordan's Unicentroid and Bicentroid Theorem for Finite Trees

This module formalizes Camille Jordan's classical 1869 centroid dichotomy for finite trees on top
of `PaperLib.Combinatorics.SimpleGraph.TreeCentroid.Defs` and
`PaperLib.Combinatorics.SimpleGraph.TreeSplitting`, together with its equivalence to Liu's
weight-center characterization (`PaperLib.SimpleGraph.weightCenterSet`).

## Main definitions and results

- `PaperLib.SimpleGraph.IsTree.IsUnicentroid`: a vertex `v` in a finite tree `T` is a unicentroid
  if every branch at `v` has cardinality at most `(Fintype.card V - 1) / 2`.
- `PaperLib.SimpleGraph.IsTree.IsBicentroid`: an edge `e ∈ T.edgeSet` is a bicentroid if removing
  `e` splits `T` into two components each of cardinality `Fintype.card V / 2`.
- `PaperLib.SimpleGraph.IsTree.even_card_of_isBicentroid`: existence of a bicentroid forces
  `Fintype.card V` to be even.
- `PaperLib.SimpleGraph.IsTree.unicentroid_unique` and
  `PaperLib.SimpleGraph.IsTree.bicentroid_unique`: uniqueness of the unicentroid and of the
  bicentroid.
- `PaperLib.SimpleGraph.IsTree.not_isUnicentroid_of_isBicentroid`: mutual exclusivity of
  unicentroids and bicentroids.
- `PaperLib.SimpleGraph.IsTree.exists_isUnicentroid_or_exists_isBicentroid`: **Jordan's Theorem
  (1869)** — every finite tree has either a unique unicentroid or a unique bicentroid.
- `PaperLib.SimpleGraph.Iso.isUnicentroid_iff` and `PaperLib.SimpleGraph.Iso.isBicentroid_iff`:
  invariance under graph isomorphism.
- `PaperLib.SimpleGraph.IsTree.isUnicentroid_iff_weightCenterSet_eq_singleton`,
  `PaperLib.SimpleGraph.IsTree.isBicentroid_iff_weightCenterSet_eq_pair`, and
  `PaperLib.SimpleGraph.IsTree.exists_isBicentroid_iff_ncard_weightCenterSet_eq_two`: equivalence
  between Jordan's centroid dichotomy and `PaperLib.SimpleGraph.weightCenterSet T`.
- `PaperLib.SimpleGraph.pathGraph_three_isUnicentroid` and
  `PaperLib.SimpleGraph.pathGraph_four_isBicentroid`: concrete path-graph witnesses.

## References

* C. Jordan, *Sur les assemblages de lignes*, J. Reine Angew. Math. (Crelle's Journal) (1869),
  doi:10.1515/crll.1869.70.185.
* A. N. C. Kang and D. A. Ault, *Some properties of a centroid of a free tree*, Inform. Process.
  Lett. (1975), doi:10.1016/0020-0190(75)90055-1.
* S. L. Mitchell, *Another characterization of the centroid of a tree*, Discrete Math. (1978),
  doi:10.1016/0012-365x(78)90098-5.
* J.-P. Serre, *Trees*, Springer (1980), doi:10.1007/978-3-642-61856-7.
* M. Aigner, *Combinatorial Theory*, Springer (1997), doi:10.1007/978-3-642-59101-3.
* Naveed Ahmed Azam, Seemab Hayat, *Enumeration of Tree-like Multigraphs with a Given Number of
  Vertices, Self-loops and Multiple Edges*, arXiv:2510.22302 (2025) (source licensed under CC BY
  4.0).
-/

open SimpleGraph

public section

namespace PaperLib.SimpleGraph

variable {V : Type*} {W : Type*} {T : SimpleGraph V} {U : SimpleGraph W}

/-! ### 1. Unicentroid and Bicentroid Predicates -/

/-- In a finite tree `T`, a vertex `v` is a *unicentroid* if removing `v` divides `T` into branches
each having at most `(Fintype.card V - 1) / 2` vertices. -/
def IsTree.IsUnicentroid [Fintype V] (hT : T.IsTree) (v : V) : Prop :=
  have := hT.connected
  ∀ u ∈ T.neighborSet v, (T.bridgeReachSet u v).ncard ≤ (Fintype.card V - 1) / 2

/-- Definitional characterization of `PaperLib.SimpleGraph.IsTree.IsUnicentroid`. -/
theorem IsTree.isUnicentroid_def [Fintype V] (hT : T.IsTree) (v : V) :
    IsTree.IsUnicentroid hT v ↔
      ∀ u ∈ T.neighborSet v, (T.bridgeReachSet u v).ncard ≤ (Fintype.card V - 1) / 2 :=
  Iff.rfl

/-- In a finite tree `T`, an edge `e` is a *bicentroid* if `e ∈ T.edgeSet` and removing `e` splits
`T` into two components each containing exactly `Fintype.card V / 2` vertices. -/
def IsTree.IsBicentroid [Fintype V] (hT : T.IsTree) (e : Sym2 V) : Prop :=
  have := hT.connected
  e ∈ T.edgeSet ∧
    ∀ u v : V, e = s(u, v) →
      (T.bridgeReachSet u v).ncard = Fintype.card V / 2 ∧
      (T.bridgeReachSet v u).ncard = Fintype.card V / 2

/-- Definitional characterization of `PaperLib.SimpleGraph.IsTree.IsBicentroid`. -/
theorem IsTree.isBicentroid_def [Fintype V] (hT : T.IsTree) (e : Sym2 V) :
    IsTree.IsBicentroid hT e ↔
      e ∈ T.edgeSet ∧
        ∀ u v : V, e = s(u, v) →
          (T.bridgeReachSet u v).ncard = Fintype.card V / 2 ∧
          (T.bridgeReachSet v u).ncard = Fintype.card V / 2 :=
  Iff.rfl

/-- Constructor for `PaperLib.SimpleGraph.IsTree.IsBicentroid` from an adjacent pair `x ~ y`
whose two bridge sides each have cardinality `Fintype.card V / 2`. -/
theorem IsTree.IsBicentroid.of_adj [Fintype V] {hT : T.IsTree} {x y : V} (hxy : T.Adj x y)
    (hx : (T.bridgeReachSet x y).ncard = Fintype.card V / 2)
    (hy : (T.bridgeReachSet y x).ncard = Fintype.card V / 2) :
    IsTree.IsBicentroid hT s(x, y) := by
  rw [IsTree.isBicentroid_def]
  refine ⟨hxy, fun u v huv ↦ ?_⟩
  rcases Sym2.eq_iff.mp huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨hx, hy⟩
  · exact ⟨hy, hx⟩

/-- If a finite tree `T` has a bicentroid, then `2 * (Fintype.card V / 2) = Fintype.card V`, so
the number of vertices is even. -/
theorem IsTree.even_card_of_isBicentroid [Fintype V] (hT : T.IsTree) {e : Sym2 V}
    (he : IsTree.IsBicentroid hT e) :
    2 * (Fintype.card V / 2) = Fintype.card V := by
  rw [IsTree.isBicentroid_def] at he
  rcases he with ⟨hedge, hhalf⟩
  induction e using Sym2.ind with
  | _ u v =>
    have huv : T.Adj u v := hedge
    obtain ⟨h1, h2⟩ := hhalf u v rfl
    have hsum := hT.ncard_bridgeReachSet_add_swap huv
    omega

/-! ### 2. Uniqueness, Mutual Exclusivity, and Jordan's Existence Theorem -/

/-- In a tree `T`, if `v₁ ~ u₁` and `v₂ ~ u₂` are directed edges pointing toward each other in the
sense that `v₂ ∈ T.bridgeReachSet u₁ v₁` and `v₁ ∈ T.bridgeReachSet u₂ v₂`, then
`T.bridgeReachSet v₁ u₁ ⊆ T.bridgeReachSet u₂ v₂`. -/
private lemma IsTree.bridgeReachSet_subset_of_mutual_mem (hT : T.IsTree) {v₁ u₁ v₂ u₂ : V}
    (h₁ : T.Adj v₁ u₁) (h₂ : T.Adj v₂ u₂)
    (hv₂ : v₂ ∈ T.bridgeReachSet u₁ v₁) (hv₁ : v₁ ∈ T.bridgeReachSet u₂ v₂) :
    T.bridgeReachSet v₁ u₁ ⊆ T.bridgeReachSet u₂ v₂ := by
  intro x hx
  rw [hT.bridgeReachSet_eq_sector h₂, hT.mem_sector_iff] at hv₁ ⊢
  have hv₂_sec : T.dist v₁ u₁ + T.dist u₁ v₂ = T.dist v₁ v₂ := by
    rw [hT.bridgeReachSet_eq_sector h₁, hT.mem_sector_iff,
      hT.isAncestor_iff_dist_add_dist_eq] at hv₂
    exact hv₂
  have hdu₁ : T.dist v₁ u₁ = 1 := dist_eq_one_iff_adj.mpr h₁
  have hdx : T.dist x v₂ = T.dist x v₁ + 1 + T.dist u₁ v₂ :=
    (hT.isBridge_of_adj h₁).dist_eq_add_one_add_of_adj h₁ hx hv₂
  have hanc : hT.IsAncestor v₂ v₁ x := by
    rw [hT.isAncestor_iff_dist_add_dist_eq,
      dist_comm (u := v₂) (v := v₁), dist_comm (u := v₁) (v := x), dist_comm (u := v₂) (v := x)]
    omega
  exact hT.isAncestor_trans hv₁ hanc

/-- In a finite tree `T`, if `v₁ ~ u₁` and `v₂ ~ u₂` point toward each other
(`v₂ ∈ T.bridgeReachSet u₁ v₁` and `v₁ ∈ T.bridgeReachSet u₂ v₂`), then
`Fintype.card V ≤ (T.bridgeReachSet u₁ v₁).ncard + (T.bridgeReachSet u₂ v₂).ncard`, and equality
forces `u₂ = v₁ ∧ u₁ = v₂`. -/
private lemma IsTree.card_le_add_ncard_of_mutual_mem [Fintype V] (hT : T.IsTree)
    {v₁ u₁ v₂ u₂ : V} (h₁ : T.Adj v₁ u₁) (h₂ : T.Adj v₂ u₂)
    (hv₂ : v₂ ∈ T.bridgeReachSet u₁ v₁) (hv₁ : v₁ ∈ T.bridgeReachSet u₂ v₂) :
    Fintype.card V ≤ (T.bridgeReachSet u₁ v₁).ncard + (T.bridgeReachSet u₂ v₂).ncard ∧
      ((T.bridgeReachSet u₁ v₁).ncard + (T.bridgeReachSet u₂ v₂).ncard ≤ Fintype.card V →
        u₂ = v₁ ∧ u₁ = v₂) := by
  have hsub := IsTree.bridgeReachSet_subset_of_mutual_mem hT h₁ h₂ hv₂ hv₁
  have hle : (T.bridgeReachSet v₁ u₁).ncard ≤ (T.bridgeReachSet u₂ v₂).ncard :=
    Set.ncard_le_ncard hsub (Set.toFinite _)
  have hsum := hT.ncard_bridgeReachSet_add_swap h₁
  refine ⟨by omega, fun hle_card ↦ ?_⟩
  have heq_set : T.bridgeReachSet v₁ u₁ = T.bridgeReachSet u₂ v₂ :=
    Set.eq_of_subset_of_ncard_le hsub (by omega) (Set.toFinite _)
  have hu₂_mem : u₂ ∈ T.bridgeReachSet v₁ u₁ :=
    heq_set.symm ▸ T.self_mem_bridgeReachSet u₂ v₂
  have hdist := (hT.isBridge_of_adj h₁).dist_eq_add_one_add_of_adj h₁ hu₂_mem hv₂
  have hd₂ : T.dist u₂ v₂ = 1 := dist_eq_one_iff_adj.mpr h₂.symm
  have hd_u₂v₁ : T.dist u₂ v₁ = 0 := by omega
  have hd_u₁v₂ : T.dist u₁ v₂ = 0 := by omega
  exact ⟨hT.connected.dist_eq_zero_iff.mp hd_u₂v₁, hT.connected.dist_eq_zero_iff.mp hd_u₁v₂⟩

/-- For any two distinct vertices `v₁ ≠ v₂` in a tree `T`, the parent `u₁ = hT.treeParent v₂ v₁`
satisfies `T.Adj v₁ u₁` and `v₂ ∈ T.bridgeReachSet u₁ v₁`. -/
private lemma IsTree.adj_and_mem_bridgeReachSet_treeParent (hT : T.IsTree) {v₁ v₂ : V}
    (hne : v₁ ≠ v₂) :
    T.Adj v₁ (hT.treeParent v₂ v₁) ∧ v₂ ∈ T.bridgeReachSet (hT.treeParent v₂ v₁) v₁ := by
  have hchild : hT.IsChild v₂ (hT.treeParent v₂ v₁) v₁ := hT.isChild_treeParent hne
  have hadj : T.Adj v₁ (hT.treeParent v₂ v₁) := hchild.adj.symm
  refine ⟨hadj, ?_⟩
  rw [hT.bridgeReachSet_eq_sector hadj, hT.mem_sector_iff,
    hT.isAncestor_iff_dist_add_dist_eq, dist_eq_one_iff_adj.mpr hadj,
    dist_comm (u := hT.treeParent v₂ v₁) (v := v₂), dist_comm (u := v₁) (v := v₂)]
  have hlen := hchild.vertexLength_eq
  rw [vertexLength_def, vertexLength_def] at hlen
  omega

/-- **Uniqueness of the unicentroid (Jordan 1869)**: a finite tree has at most one unicentroid. -/
theorem IsTree.unicentroid_unique [Fintype V] (hT : T.IsTree) {v₁ v₂ : V}
    (h₁ : IsTree.IsUnicentroid hT v₁) (h₂ : IsTree.IsUnicentroid hT v₂) : v₁ = v₂ := by
  rw [IsTree.isUnicentroid_def] at h₁ h₂
  by_contra hne
  obtain ⟨hadj₁, hmem₁⟩ := IsTree.adj_and_mem_bridgeReachSet_treeParent hT hne
  obtain ⟨hadj₂, hmem₂⟩ := IsTree.adj_and_mem_bridgeReachSet_treeParent hT (Ne.symm hne)
  have hsum := (IsTree.card_le_add_ncard_of_mutual_mem hT hadj₁ hadj₂ hmem₁ hmem₂).1
  have hub₁ := h₁ (hT.treeParent v₂ v₁) hadj₁
  have hub₂ := h₂ (hT.treeParent v₁ v₂) hadj₂
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v₁⟩
  omega

/-- **Uniqueness of the bicentroid (Jordan 1869)**: a finite tree has at most one bicentroid. -/
theorem IsTree.bicentroid_unique [Fintype V] (hT : T.IsTree) {e₁ e₂ : Sym2 V}
    (h₁ : IsTree.IsBicentroid hT e₁) (h₂ : IsTree.IsBicentroid hT e₂) : e₁ = e₂ := by
  by_contra hne
  have heven := IsTree.even_card_of_isBicentroid hT h₁
  rw [IsTree.isBicentroid_def] at h₁ h₂
  rcases h₁ with ⟨he₁, hhalf₁⟩
  rcases h₂ with ⟨he₂, hhalf₂⟩
  induction e₁ using Sym2.ind with
  | _ a b =>
    induction e₂ using Sym2.ind with
    | _ c d =>
      have hab : T.Adj a b := he₁
      have hcd : T.Adj c d := he₂
      have hc_or : c ∈ T.bridgeReachSet a b ∨ c ∈ T.bridgeReachSet b a :=
        hT.connected.preconnected.mem_bridgeReachSet_or_swap a b c
      obtain ⟨v₁, u₁, heq₁, hadj₁, hc₁⟩ :
          ∃ v₁ u₁ : V, s(a, b) = s(v₁, u₁) ∧ T.Adj v₁ u₁ ∧ c ∈ T.bridgeReachSet u₁ v₁ := by
        rcases hc_or with hcab | hcba
        · exact ⟨b, a, Sym2.eq_swap, hab.symm, hcab⟩
        · exact ⟨a, b, rfl, hab, hcba⟩
      have hne' : s(c, d) ≠ s(u₁, v₁) := by
        rw [Sym2.eq_swap (a := u₁), ← heq₁]
        exact Ne.symm hne
      have hd₁ : d ∈ T.bridgeReachSet u₁ v₁ := (hcd.mem_bridgeReachSet_iff hne').mp hc₁
      have hv₁_or : v₁ ∈ T.bridgeReachSet c d ∨ v₁ ∈ T.bridgeReachSet d c :=
        hT.connected.preconnected.mem_bridgeReachSet_or_swap c d v₁
      obtain ⟨v₂, u₂, heq₂, hadj₂, hv₂_mem, hv₁_mem⟩ :
          ∃ v₂ u₂ : V, s(c, d) = s(v₂, u₂) ∧ T.Adj v₂ u₂ ∧
            v₂ ∈ T.bridgeReachSet u₁ v₁ ∧ v₁ ∈ T.bridgeReachSet u₂ v₂ := by
        rcases hv₁_or with hvcd | hvdc
        · exact ⟨d, c, Sym2.eq_swap, hcd.symm, hd₁, hvcd⟩
        · exact ⟨c, d, rfl, hcd, hc₁, hvdc⟩
      have hcard₁ : (T.bridgeReachSet u₁ v₁).ncard = Fintype.card V / 2 :=
        (hhalf₁ v₁ u₁ heq₁).2
      have hcard₂ : (T.bridgeReachSet u₂ v₂).ncard = Fintype.card V / 2 :=
        (hhalf₂ v₂ u₂ heq₂).2
      obtain ⟨rfl, rfl⟩ :=
        (IsTree.card_le_add_ncard_of_mutual_mem hT hadj₁ hadj₂ hv₂_mem hv₁_mem).2 (by omega)
      exact hne (heq₁.trans (Sym2.eq_swap.trans heq₂.symm))

/-- **Mutual exclusivity of unicentroid and bicentroid (Jordan 1869)**: a finite tree cannot have
both a bicentroid and a unicentroid. -/
theorem IsTree.not_isUnicentroid_of_isBicentroid [Fintype V] (hT : T.IsTree) {e : Sym2 V}
    {v : V} (he : IsTree.IsBicentroid hT e) : ¬IsTree.IsUnicentroid hT v := by
  intro hv
  have heven := IsTree.even_card_of_isBicentroid hT he
  rw [IsTree.isUnicentroid_def] at hv
  rw [IsTree.isBicentroid_def] at he
  rcases he with ⟨hedge, hhalf⟩
  induction e using Sym2.ind with
  | _ x y =>
    have hxy : T.Adj x y := hedge
    have hv_or : v ∈ T.bridgeReachSet x y ∨ v ∈ T.bridgeReachSet y x :=
      hT.connected.preconnected.mem_bridgeReachSet_or_swap x y v
    obtain ⟨v₂, u₂, heq₂, hadj₂, hv_mem⟩ :
        ∃ v₂ u₂ : V, s(x, y) = s(v₂, u₂) ∧ T.Adj v₂ u₂ ∧ v ∈ T.bridgeReachSet u₂ v₂ := by
      rcases hv_or with hvxy | hvyx
      · exact ⟨y, x, Sym2.eq_swap, hxy.symm, hvxy⟩
      · exact ⟨x, y, rfl, hxy, hvyx⟩
    have hne : v ≠ v₂ := fun h ↦
      (hT.isBridge_of_adj hadj₂.symm).notMem_bridgeReachSet (h ▸ hv_mem)
    obtain ⟨hadj₁, hmem₁⟩ := IsTree.adj_and_mem_bridgeReachSet_treeParent hT hne
    have hsum := (IsTree.card_le_add_ncard_of_mutual_mem hT hadj₁ hadj₂ hmem₁ hv_mem).1
    have hub₁ := hv (hT.treeParent v₂ v) hadj₁
    have hcard₂ : (T.bridgeReachSet u₂ v₂).ncard = Fintype.card V / 2 :=
      (hhalf v₂ u₂ heq₂).2
    have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
    omega

/-- **Jordan's Unicentroid and Bicentroid Theorem (1869)**: every finite tree has either a unique
unicentroid or a unique bicentroid. -/
theorem IsTree.exists_isUnicentroid_or_exists_isBicentroid [Fintype V] (hT : T.IsTree) :
    (∃! v : V, IsTree.IsUnicentroid hT v) ∨ (∃! e : Sym2 V, IsTree.IsBicentroid hT e) := by
  obtain ⟨x, hx⟩ := hT.exists_centroid
  by_cases huni : IsTree.IsUnicentroid hT x
  · exact Or.inl ⟨x, huni, fun v hv ↦ IsTree.unicentroid_unique hT hv huni⟩
  · refine Or.inr ?_
    rw [IsTree.isUnicentroid_def] at huni
    push Not at huni
    obtain ⟨y, hxy : T.Adj x y, hy_gt⟩ := huni
    have hy_le : (T.bridgeReachSet y x).ncard ≤ Fintype.card V / 2 := hx y hxy
    have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨x⟩
    have hsum := hT.ncard_bridgeReachSet_add_swap hxy
    have hy_eq : (T.bridgeReachSet y x).ncard = Fintype.card V / 2 := by omega
    have hx_eq : (T.bridgeReachSet x y).ncard = Fintype.card V / 2 := by omega
    have hbi : IsTree.IsBicentroid hT s(x, y) := IsTree.IsBicentroid.of_adj hxy hx_eq hy_eq
    exact ⟨s(x, y), hbi, fun e he ↦ IsTree.bicentroid_unique hT he hbi⟩

/-! ### 3. Isomorphism Invariance and Equivalence with Weight Centers -/

private lemma Iso.ncard_bridgeReachSet_eq (e : T ≃g U) (x y : V) :
    (U.bridgeReachSet (e x) (e y)).ncard = (T.bridgeReachSet x y).ncard := by
  rw [← e.image_bridgeReachSet x y, Set.ncard_image_of_injective _ e.injective]

/-- A graph isomorphism between finite trees preserves unicentroids. -/
theorem Iso.isUnicentroid_iff [Fintype V] [Fintype W] (e : T ≃g U) (hT : T.IsTree)
    (hU : U.IsTree) (v : V) :
    IsTree.IsUnicentroid hU (e v) ↔ IsTree.IsUnicentroid hT v := by
  rw [IsTree.isUnicentroid_def, IsTree.isUnicentroid_def]
  have hcard : Fintype.card W = Fintype.card V := Fintype.card_congr e.toEquiv.symm
  constructor
  · intro hv u hu
    have hu' : U.Adj (e v) (e u) := e.map_adj_iff.mpr hu
    have hle := hv (e u) hu'
    rwa [Iso.ncard_bridgeReachSet_eq e u v, hcard] at hle
  · intro hv w hw
    obtain ⟨u, rfl⟩ := e.surjective w
    have hu : T.Adj v u := e.map_adj_iff.mp hw
    have hle := hv u hu
    rw [Iso.ncard_bridgeReachSet_eq e u v, hcard]
    exact hle

/-- A graph isomorphism between finite trees preserves bicentroids. -/
theorem Iso.isBicentroid_iff [Fintype V] [Fintype W] (e : T ≃g U) (hT : T.IsTree)
    (hU : U.IsTree) (x : Sym2 V) :
    IsTree.IsBicentroid hU (x.map e) ↔ IsTree.IsBicentroid hT x := by
  have hcard : Fintype.card W = Fintype.card V := Fintype.card_congr e.toEquiv.symm
  induction x using Sym2.ind with
  | _ a b =>
    change IsTree.IsBicentroid hU s(e a, e b) ↔ IsTree.IsBicentroid hT s(a, b)
    rw [IsTree.isBicentroid_def, IsTree.isBicentroid_def]
    constructor
    · rintro ⟨hadj, hhalf⟩
      refine ⟨e.map_adj_iff.mp hadj, fun u v huv ↦ ?_⟩
      have heuv : s(e a, e b) = s(e u, e v) := by
        simpa using congrArg (Sym2.map e) huv
      rcases hhalf (e u) (e v) heuv with ⟨h1, h2⟩
      rw [Iso.ncard_bridgeReachSet_eq e, hcard] at h1
      rw [Iso.ncard_bridgeReachSet_eq e, hcard] at h2
      exact ⟨h1, h2⟩
    · rintro ⟨hadj, hhalf⟩
      refine ⟨e.map_adj_iff.mpr hadj, fun u v huv ↦ ?_⟩
      obtain ⟨u₀, rfl⟩ := e.surjective u
      obtain ⟨v₀, rfl⟩ := e.surjective v
      have huv₀ : s(a, b) = s(u₀, v₀) := by
        rcases Sym2.eq_iff.mp huv with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact Sym2.eq_iff.mpr (Or.inl ⟨e.injective ha, e.injective hb⟩)
        · exact Sym2.eq_iff.mpr (Or.inr ⟨e.injective ha, e.injective hb⟩)
      obtain ⟨h1, h2⟩ := hhalf u₀ v₀ huv₀
      rw [Iso.ncard_bridgeReachSet_eq e, Iso.ncard_bridgeReachSet_eq e, hcard]
      exact ⟨h1, h2⟩

private lemma IsTree.card_edgeSide_eq_ncard_bridgeReachSet [Fintype V] (G : SimpleGraph V)
    (x y : V) :
    (G.edgeSide x y).card = (G.bridgeReachSet x y).ncard := by
  rw [← Set.ncard_coe_finset, coe_edgeSide_eq_bridgeReachSet]

/-- A vertex `v` in a finite tree `T` is a unicentroid if and only if it is the unique weight
center (`PaperLib.SimpleGraph.weightCenterSet T = {v}`). -/
theorem IsTree.isUnicentroid_iff_weightCenterSet_eq_singleton [Fintype V] (hT : T.IsTree)
    (v : V) :
    IsTree.IsUnicentroid hT v ↔ weightCenterSet T = {v} := by
  rw [IsTree.isUnicentroid_def, IsTree.weightCenterSet_eq_singleton_iff_forall_adj_lt hT]
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  constructor
  · intro hv u huv
    have hle := hv u huv
    rw [IsTree.card_edgeSide_eq_ncard_bridgeReachSet]
    omega
  · intro hv u huv
    have hlt := hv u huv
    rw [IsTree.card_edgeSide_eq_ncard_bridgeReachSet] at hlt
    omega

/-- An unordered pair `s(u, v)` is a bicentroid of a finite tree `T` if and only if `u ≠ v` and
`PaperLib.SimpleGraph.weightCenterSet T = {u, v}`. -/
theorem IsTree.isBicentroid_iff_weightCenterSet_eq_pair [Fintype V] (hT : T.IsTree) {u v : V} :
    IsTree.IsBicentroid hT s(u, v) ↔ u ≠ v ∧ weightCenterSet T = {u, v} := by
  constructor
  · intro hbi
    rw [IsTree.isBicentroid_def] at hbi
    rcases hbi with ⟨huv, hhalf⟩
    have huv_adj : T.Adj u v := huv
    obtain ⟨hu, hv⟩ := hhalf u v rfl
    have hcard : (T.edgeSide u v).card = (T.edgeSide v u).card := by
      rw [IsTree.card_edgeSide_eq_ncard_bridgeReachSet,
        IsTree.card_edgeSide_eq_ncard_bridgeReachSet]
      omega
    exact ⟨huv_adj.ne, IsTree.weightCenterSet_eq_pair_of_adj_card_eq hT huv_adj hcard⟩
  · rintro ⟨hne, hwc⟩
    have htwo : (weightCenterSet T).ncard = 2 := by
      rw [hwc, Set.ncard_pair hne]
    obtain ⟨a, b, hab_ne, hab_adj, hcard⟩ := (IsTree.ncard_weightCenterSet_eq_two_iff hT).mp htwo
    have hwc_ab : weightCenterSet T = {a, b} :=
      IsTree.weightCenterSet_eq_pair_of_adj_card_eq hT hab_adj hcard
    have hpair : s(u, v) = s(a, b) := by
      have hu_mem : u ∈ ({a, b} : Set V) := by
        rw [← hwc_ab, hwc]
        simp
      have hv_mem : v ∈ ({a, b} : Set V) := by
        rw [← hwc_ab, hwc]
        simp
      rcases hu_mem with rfl | rfl
      · rcases hv_mem with rfl | rfl
        · exact False.elim (hne rfl)
        · rfl
      · rcases hv_mem with rfl | rfl
        · exact Sym2.eq_swap
        · exact False.elim (hne rfl)
    rw [hpair]
    have hncard_eq : (T.bridgeReachSet a b).ncard = (T.bridgeReachSet b a).ncard := by
      rw [← IsTree.card_edgeSide_eq_ncard_bridgeReachSet,
        ← IsTree.card_edgeSide_eq_ncard_bridgeReachSet]
      exact hcard
    have hsum := hT.ncard_bridgeReachSet_add_swap hab_adj
    exact IsTree.IsBicentroid.of_adj hab_adj (by omega) (by omega)

/-- A finite tree `T` has a bicentroid if and only if its weight-center set has cardinality `2`. -/
theorem IsTree.exists_isBicentroid_iff_ncard_weightCenterSet_eq_two [Fintype V] (hT : T.IsTree) :
    (∃ e : Sym2 V, IsTree.IsBicentroid hT e) ↔ (weightCenterSet T).ncard = 2 := by
  constructor
  · rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      obtain ⟨hne, hwc⟩ := (IsTree.isBicentroid_iff_weightCenterSet_eq_pair hT).mp he
      rw [hwc, Set.ncard_pair hne]
  · intro htwo
    obtain ⟨u, v, hne, hadj, hcard⟩ := (IsTree.ncard_weightCenterSet_eq_two_iff hT).mp htwo
    have hwc : weightCenterSet T = {u, v} :=
      IsTree.weightCenterSet_eq_pair_of_adj_card_eq hT hadj hcard
    exact ⟨s(u, v), (IsTree.isBicentroid_iff_weightCenterSet_eq_pair hT).mpr ⟨hne, hwc⟩⟩

/-! ### 4. Concrete Path-Graph Witnesses -/

/-- The path graph $P_3$ has vertex `1` as its unique unicentroid. -/
theorem pathGraph_three_isUnicentroid :
    IsTree.IsUnicentroid (isTree_pathGraph_add_one 2) (1 : Fin 3) :=
  (IsTree.isUnicentroid_iff_weightCenterSet_eq_singleton
    (isTree_pathGraph_add_one 2) 1).mpr pathGraph_three_weightCenterSet

/-- The path graph $P_4$ has edge `s(1, 2)` as its unique bicentroid. -/
theorem pathGraph_four_isBicentroid :
    IsTree.IsBicentroid (isTree_pathGraph_add_one 3) s((1 : Fin 4), 2) :=
  (IsTree.isBicentroid_iff_weightCenterSet_eq_pair (isTree_pathGraph_add_one 3)).mpr
    ⟨by decide, pathGraph_four_weightCenterSet⟩

end PaperLib.SimpleGraph
