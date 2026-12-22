/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.FailedZeroForcing.Products
public import PaperLib.Combinatorics.SignedGraph.RootedProduct
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import TauCeti.Combinatorics.SimpleGraph.PathGraph.AdjSpectrum
public import TauCeti.Combinatorics.SimpleGraph.PathGraph.Basic
public import TauCeti.Combinatorics.SimpleGraph.PathGraph.Counting
public import TauCeti.Combinatorics.SimpleGraph.PathGraph.LapSpectrum

import PaperLib.Combinatorics.SimpleGraph.GraphBurning

/-!
# Centered Branch Graphs and Rooted-Product Structure

Reusable combinatorics for the Godsil–McKay rooted product `SimpleGraph.rootedProduct H K r`
(from `PaperLib.Combinatorics.SignedGraph.RootedProduct`), its canonical embeddings, degrees,
edge count, connectivity and tree characterizations, Jordan centers of small paths, and
`B`-branch graphs with `{P_4}`, `{P_5}`, and `{P_4, P_5}` branch classes. All results are
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `SimpleGraph.rootedProductFiberEmb`, `SimpleGraph.rootedProductRootEmb`,
  `SimpleGraph.rootedProductCongr`, `SimpleGraph.rootedProductUniqueIso`: canonical fiber/root
  embeddings, functorial congruence, and singleton-base isomorphism for the Godsil–McKay rooted
  product.
* `SimpleGraph.IsBranchGraph`, `SimpleGraph.IsBranchTree`: centered branch graphs and branch
  trees over a family of rooted graphs with roots in their Jordan centers.
* `SimpleGraph.p45Type`, `SimpleGraph.p45Graph`, `SimpleGraph.p45Root`,
  `SimpleGraph.IsP4BranchGraph`, `SimpleGraph.IsP5BranchGraph`,
  `SimpleGraph.IsP45BranchGraph`, `SimpleGraph.IsP4BranchTree`, `SimpleGraph.IsP5BranchTree`,
  `SimpleGraph.IsP45BranchTree`, `SimpleGraph.p4BranchCenterRootIso`: `{P_4}`, `{P_5}`, and
  `{P_4, P_5}` branch graphs/trees and root-center normalization on `P_4`.

## Main results

* `SimpleGraph.connected_rootedProduct_iff`, `SimpleGraph.degree_rootedProduct_root`,
  `SimpleGraph.degree_rootedProduct_ne_root`, `SimpleGraph.card_edgeFinset_rootedProduct`,
  `SimpleGraph.isTree_rootedProduct_iff`: connectivity, vertex degrees, edge count, and tree
  characterization for Godsil–McKay rooted products.
* `SimpleGraph.center_pathGraph_four`, `SimpleGraph.center_pathGraph_five`: Jordan centers of
  `P_4` and `P_5`.
* `SimpleGraph.Iso.isBranchGraph_iff`, `SimpleGraph.IsBranchGraph.connected`,
  `SimpleGraph.Iso.isBranchTree_iff`, `SimpleGraph.card_eq_four_mul_of_isP4BranchGraph`,
  `SimpleGraph.card_eq_five_mul_of_isP5BranchGraph`,
  `SimpleGraph.card_eq_of_isP45BranchGraph`: isomorphism invariance, connectivity, and order
  decompositions of branch graphs.
* `SimpleGraph.isP4BranchTree_pathGraph_four`, `SimpleGraph.isP5BranchTree_pathGraph_five`,
  `SimpleGraph.not_isP45BranchGraph_cycleGraph_four_corona_bot`,
  `SimpleGraph.not_isP4BranchGraph_cycleGraph_four_corona_bot`: positive tree witnesses and
  non-membership counterexample `C_4 ∘ K_1`.

## References

* C. D. Godsil and B. D. McKay, *A new graph product and its spectrum*, Bull. Austral. Math. Soc.
  **18** (1978), no. 1, 21–28, `doi:10.1017/s0004972700007760`.
* R. Hammack, W. Imrich, and S. Klavžar, *Handbook of Product Graphs*, 2nd ed., Discrete
  Mathematics and Its Applications, CRC Press, Boca Raton, FL, 2011, `doi:10.1201/b10959`.
* Fahimeh Khosh-Ahang Ghasr, *Bounds for (strong) Roman k-dominations*, arXiv:2604.06818 (2026)
  (source licensed under CC BY 4.0).

## Tags

simple graph, rooted product, branch graph, Jordan center, path graph
-/

public section

namespace SimpleGraph

/-! ### 1. Godsil–McKay Rooted Product Embeddings and Helpers -/

section RootedProduct

variable {I I₁ I₂ : Type*} {V : I → Type*} {V₁ : I₁ → Type*} {V₂ : I₂ → Type*}

/-- Adjacency between vertices in distinct fibers of `rootedProduct H K r`. -/
theorem rootedProduct_adj_of_fst_ne (H : SimpleGraph I) (K : ∀ i, SimpleGraph (V i)) (r : ∀ i, V i)
    {a b : (i : I) × V i} (hab : a.1 ≠ b.1) :
    (rootedProduct H K r).Adj a b ↔ H.Adj a.1 b.1 ∧ a.2 = r a.1 ∧ b.2 = r b.1 :=
  rootedProduct_adj_mk_of_ne (G := H) (H := K) (r := r) hab

/-- Adjacency between root vertices `⟨i, r i⟩` and `⟨j, r j⟩` in `rootedProduct H K r`. -/
theorem rootedProduct_adj_roots (H : SimpleGraph I) (K : ∀ i, SimpleGraph (V i)) (r : ∀ i, V i)
    (i j : I) :
    (rootedProduct H K r).Adj ⟨i, r i⟩ ⟨j, r j⟩ ↔ H.Adj i j :=
  rootedProduct_adj_root

/-- Canonical graph embedding of branch `K i` into `rootedProduct H K r`. -/
@[expose] def rootedProductFiberEmb (H : SimpleGraph I) (K : ∀ i, SimpleGraph (V i))
    (r : ∀ i, V i) (i : I) : K i ↪g rootedProduct H K r where
  toEmbedding :=
    { toFun := fun x ↦ ⟨i, x⟩
      inj' := fun _ _ h ↦ by simpa using h }
  map_rel_iff' := by
    intro a b
    exact rootedProduct_adj_mk_same

/-- Evaluation of `rootedProductFiberEmb` on a fiber vertex. -/
@[simp]
theorem rootedProductFiberEmb_apply (H : SimpleGraph I) (K : ∀ i, SimpleGraph (V i))
    (r : ∀ i, V i) (i : I) (x : V i) :
    rootedProductFiberEmb H K r i x = ⟨i, x⟩ := rfl

/-- Canonical graph embedding of the base graph `H` onto the root section `{⟨i, r i⟩}`. -/
@[expose] def rootedProductRootEmb (H : SimpleGraph I) (K : ∀ i, SimpleGraph (V i))
    (r : ∀ i, V i) : H ↪g rootedProduct H K r where
  toEmbedding :=
    { toFun := fun i ↦ ⟨i, r i⟩
      inj' := fun _ _ h ↦ congrArg Sigma.fst h }
  map_rel_iff' := by
    intro a b
    exact rootedProduct_adj_roots H K r a b

/-- Evaluation of `rootedProductRootEmb` on a base vertex. -/
@[simp]
theorem rootedProductRootEmb_apply (H : SimpleGraph I) (K : ∀ i, SimpleGraph (V i))
    (r : ∀ i, V i) (i : I) :
    rootedProductRootEmb H K r i = ⟨i, r i⟩ := rfl

/-- Congruence isomorphism between Godsil–McKay rooted products along base and root-preserving
fiber isomorphisms. -/
@[expose] def rootedProductCongr {H₁ : SimpleGraph I₁} {H₂ : SimpleGraph I₂}
    {K₁ : ∀ i, SimpleGraph (V₁ i)} {K₂ : ∀ i, SimpleGraph (V₂ i)}
    {r₁ : ∀ i, V₁ i} {r₂ : ∀ i, V₂ i}
    (eI : H₁ ≃g H₂) (eV : ∀ i, K₁ i ≃g K₂ (eI i)) (hr : ∀ i, eV i (r₁ i) = r₂ (eI i)) :
    rootedProduct H₁ K₁ r₁ ≃g rootedProduct H₂ K₂ r₂ where
  toEquiv := Equiv.sigmaCongr eI.toEquiv fun i ↦ (eV i).toEquiv
  map_rel_iff' := by
    rintro ⟨i, x⟩ ⟨j, y⟩
    dsimp [Equiv.sigmaCongr]
    by_cases hij : i = j
    · subst hij
      simp [(eV i).map_adj_iff]
    · have hij' : eI i ≠ eI j := eI.injective.ne hij
      simp [hij, hij', ← hr i, ← hr j, eI.map_adj_iff]

/-- Evaluation of `rootedProductCongr` on a vertex `⟨i, x⟩`. -/
@[simp]
theorem rootedProductCongr_apply {H₁ : SimpleGraph I₁} {H₂ : SimpleGraph I₂}
    {K₁ : ∀ i, SimpleGraph (V₁ i)} {K₂ : ∀ i, SimpleGraph (V₂ i)}
    {r₁ : ∀ i, V₁ i} {r₂ : ∀ i, V₂ i}
    (eI : H₁ ≃g H₂) (eV : ∀ i, K₁ i ≃g K₂ (eI i)) (hr : ∀ i, eV i (r₁ i) = r₂ (eI i))
    (i : I₁) (x : V₁ i) :
    rootedProductCongr eI eV hr ⟨i, x⟩ = ⟨eI i, eV i x⟩ := rfl

/-- When the base vertex type `I` has a unique element `default`, `rootedProduct H K r` is
isomorphic to the sole branch `K default`. -/
@[expose] def rootedProductUniqueIso [Unique I] (H : SimpleGraph I) (K : ∀ i, SimpleGraph (V i))
    (r : ∀ i, V i) : rootedProduct H K r ≃g K default where
  toFun p := (Unique.eq_default p.1) ▸ p.2
  invFun x := ⟨default, x⟩
  left_inv p := by
    rcases p with ⟨i, x⟩
    obtain rfl : i = default := Unique.eq_default i
    rfl
  right_inv _ := rfl
  map_rel_iff' := by
    rintro ⟨i, x⟩ ⟨j, y⟩
    obtain rfl : i = default := Unique.eq_default i
    obtain rfl : j = default := Unique.eq_default j
    simp

/-- Evaluation of the inverse of `rootedProductUniqueIso`. -/
@[simp]
theorem rootedProductUniqueIso_symm_apply [Unique I] (H : SimpleGraph I)
    (K : ∀ i, SimpleGraph (V i)) (r : ∀ i, V i) (x : V default) :
    (rootedProductUniqueIso H K r).symm x = ⟨default, x⟩ := rfl

end RootedProduct

/-! ### 2. Connectivity, Degrees, Edge Counts, and Trees -/

section ConnectivityAndTrees

variable {I : Type*} {V : I → Type*}

private theorem fst_reachable_of_rootedProduct_walk {H : SimpleGraph I}
    {K : ∀ i, SimpleGraph (V i)} {r : ∀ i, V i} {a b : (i : I) × V i}
    (p : (rootedProduct H K r).Walk a b) : H.Reachable a.1 b.1 := by
  induction p with
  | nil => exact Reachable.refl _
  | @cons u v _ huv _ ih =>
    by_cases h : u.1 = v.1
    · rw [h]
      exact ih
    · exact (((rootedProduct_adj_of_fst_ne H K r h).mp huv).1).reachable.trans ih

private theorem fiber_reachable_of_rootedProduct_walk {H : SimpleGraph I}
    {K : ∀ i, SimpleGraph (V i)} {r : ∀ i, V i} (i : I) :
    ∀ {a b : (i : I) × V i}, (rootedProduct H K r).Walk a b →
      (∀ ha : a.1 = i, b.1 ≠ i → (K i).Reachable (ha ▸ a.2) (r i)) ∧
      (a.1 ≠ i → ∀ hb : b.1 = i, (K i).Reachable (r i) (hb ▸ b.2)) ∧
      (∀ (ha : a.1 = i) (hb : b.1 = i), (K i).Reachable (ha ▸ a.2) (hb ▸ b.2))
  | _, _, .nil =>
    ⟨fun ha hb ↦ absurd ha hb, fun ha hb ↦ absurd hb ha, fun ha hb ↦ by
      cases ha; cases hb; exact Reachable.refl _⟩
  | u, b, .cons huv q => by
    obtain ⟨ih1, ih2, ih3⟩ := fiber_reachable_of_rootedProduct_walk i q
    rename_i v
    refine ⟨fun hu hb ↦ ?_, fun hu hb ↦ ?_, fun hu hb ↦ ?_⟩
    · by_cases hv : v.1 = i
      · rcases u with ⟨ui, ux⟩; rcases v with ⟨vi, vx⟩
        dsimp only at hu hv; subst hu; subst hv
        exact (rootedProduct_adj_mk_same.mp huv).reachable.trans (ih1 rfl hb)
      · have huv' := (rootedProduct_adj_of_fst_ne H K r (by rw [hu]; exact Ne.symm hv)).mp huv
        rcases u with ⟨ui, ux⟩; dsimp only at hu; subst hu
        exact huv'.2.1 ▸ Reachable.refl _
    · by_cases hv : v.1 = i
      · have huv' := (rootedProduct_adj_of_fst_ne H K r (by rw [hv]; exact hu)).mp huv
        rcases v with ⟨vi, vx⟩; rcases b with ⟨bi, bx⟩
        dsimp only at hv hb; subst hv; subst hb
        exact huv'.2.2 ▸ ih3 rfl rfl
      · exact ih2 hv hb
    · by_cases hv : v.1 = i
      · rcases u with ⟨ui, ux⟩; rcases v with ⟨vi, vx⟩; rcases b with ⟨bi, bx⟩
        dsimp only at hu hv hb; subst hu; subst hv; subst hb
        exact (rootedProduct_adj_mk_same.mp huv).reachable.trans (ih3 rfl rfl)
      · have huv' := (rootedProduct_adj_of_fst_ne H K r (by rw [hu]; exact Ne.symm hv)).mp huv
        rcases u with ⟨ui, ux⟩; rcases b with ⟨bi, bx⟩
        dsimp only at hu hb; subst hu; subst hb
        exact huv'.2.1 ▸ ih2 hv rfl

/-- The rooted product `rootedProduct H K r` is connected iff `H` is connected and every branch
`K i` is connected. -/
theorem connected_rootedProduct_iff (H : SimpleGraph I) (K : ∀ i, SimpleGraph (V i))
    (r : ∀ i, V i) :
    (rootedProduct H K r).Connected ↔ H.Connected ∧ ∀ i, (K i).Connected := by
  constructor
  · intro hConn
    have hneI : Nonempty I := ⟨hConn.nonempty.some.1⟩
    have hneV : ∀ i, Nonempty (V i) := fun i ↦ ⟨r i⟩
    refine ⟨⟨fun i j ↦ ?_⟩, fun i ↦ ⟨fun x y ↦ ?_⟩⟩
    · obtain ⟨p⟩ := hConn ⟨i, r i⟩ ⟨j, r j⟩
      exact fst_reachable_of_rootedProduct_walk p
    · obtain ⟨p⟩ := hConn ⟨i, x⟩ ⟨i, y⟩
      exact (fiber_reachable_of_rootedProduct_walk i p).2.2 rfl rfl
  · intro ⟨hH, hK⟩
    have : Nonempty ((i : I) × V i) := ⟨⟨hH.nonempty.some, r hH.nonempty.some⟩⟩
    refine ⟨fun ⟨i, x⟩ ⟨j, y⟩ ↦ ?_⟩
    have hx : (rootedProduct H K r).Reachable ⟨i, x⟩ ⟨i, r i⟩ := by
      simpa using ((hK i) x (r i)).map (rootedProductFiberEmb H K r i).toHom
    have hij : (rootedProduct H K r).Reachable ⟨i, r i⟩ ⟨j, r j⟩ := by
      simpa using (hH i j).map (rootedProductRootEmb H K r).toHom
    have hy : (rootedProduct H K r).Reachable ⟨j, r j⟩ ⟨j, y⟩ := by
      simpa using ((hK j) (r j) y).map (rootedProductFiberEmb H K r j).toHom
    exact (hx.trans hij).trans hy

/-- Exact degree of a root vertex `⟨i, r i⟩` in `rootedProduct H K r`. -/
theorem degree_rootedProduct_root [Fintype I] [∀ i, Fintype (V i)] [DecidableEq I]
    [∀ i, DecidableEq (V i)] (H : SimpleGraph I) [DecidableRel H.Adj]
    (K : ∀ i, SimpleGraph (V i)) [∀ i, DecidableRel (K i).Adj] (r : ∀ i, V i) (i : I) :
    (rootedProduct H K r).degree ⟨i, r i⟩ = H.degree i + (K i).degree (r i) := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree,
    ← card_neighborFinset_eq_degree]
  let fH : I ↪ (i : I) × V i := ⟨fun j ↦ ⟨j, r j⟩, fun _ _ h ↦ congrArg Sigma.fst h⟩
  let fK : V i ↪ (i : I) × V i := ⟨fun y ↦ ⟨i, y⟩, fun _ _ h ↦ by simpa using h⟩
  let sH := (H.neighborFinset i).map fH
  let sK := ((K i).neighborFinset (r i)).map fK
  have hdisj : Disjoint sH sK := by
    rw [Finset.disjoint_left]
    rintro ⟨j, y⟩ h1 h2
    simp only [sH, sK, Finset.mem_map, mem_neighborFinset] at h1 h2
    obtain ⟨j', hj', hj'eq⟩ := h1
    obtain ⟨y', _, hy'eq⟩ := h2
    have hji : j' = i := congrArg Sigma.fst (hj'eq.trans hy'eq.symm)
    subst hji
    exact H.ne_of_adj hj' rfl
  have hunion : (rootedProduct H K r).neighborFinset ⟨i, r i⟩ = sH ∪ sK := by
    ext ⟨j, y⟩
    simp only [sH, sK, Finset.mem_union, Finset.mem_map, mem_neighborFinset]
    by_cases hij : i = j
    · subst hij
      simp only [rootedProduct_adj_mk_same]
      constructor
      · intro h; exact Or.inr ⟨y, h, rfl⟩
      · rintro (⟨j', hj', heq⟩ | ⟨y', hy', heq⟩)
        · obtain rfl : j' = i := congrArg Sigma.fst heq
          exact absurd hj' (H.loopless.irrefl j')
        · cases heq
          exact hy'
    · rw [rootedProduct_adj_of_fst_ne H K r (by simp [hij])]
      constructor
      · rintro ⟨hij', _, hy⟩
        exact Or.inl ⟨j, hij', Sigma.ext rfl (heq_of_eq hy.symm)⟩
      · rintro (⟨j', hj', heq⟩ | ⟨y', _, heq⟩)
        · obtain rfl : j' = j := congrArg Sigma.fst heq
          cases heq
          exact ⟨hj', rfl, rfl⟩
        · exact absurd (congrArg Sigma.fst heq) hij
  rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]

/-- Exact degree of a non-root vertex `⟨i, x⟩` (`x ≠ r i`) in `rootedProduct H K r`. -/
theorem degree_rootedProduct_ne_root [Fintype I] [∀ i, Fintype (V i)] [DecidableEq I]
    [∀ i, DecidableEq (V i)] (H : SimpleGraph I) [DecidableRel H.Adj]
    (K : ∀ i, SimpleGraph (V i)) [∀ i, DecidableRel (K i).Adj] (r : ∀ i, V i)
    {i : I} {x : V i} (hx : x ≠ r i) :
    (rootedProduct H K r).degree ⟨i, x⟩ = (K i).degree x := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  refine (Finset.card_bij (fun y _ ↦ (⟨i, y⟩ : (j : I) × V j)) ?_ ?_ ?_).symm
  · intro y hy
    simp only [mem_neighborFinset] at hy ⊢
    exact rootedProduct_adj_mk_same.mpr hy
  · intro _ _ _ _ h
    simpa using h
  · rintro ⟨j, y⟩ hj
    rw [mem_neighborFinset] at hj
    by_cases hij : i = j
    · subst hij
      rw [rootedProduct_adj_mk_same] at hj
      exact ⟨y, (mem_neighborFinset _ _ _).mpr hj, rfl⟩
    · have hne := (rootedProduct_adj_of_fst_ne H K r (by simp [hij])).mp hj
      exact absurd hne.2.1 hx

/-- Exact edge count of a finite rooted product `rootedProduct H K r`. -/
theorem card_edgeFinset_rootedProduct [Fintype I] [∀ i, Fintype (V i)]
    (H : SimpleGraph I) (K : ∀ i, SimpleGraph (V i)) (r : ∀ i, V i)
    [DecidableRel H.Adj] [∀ i, DecidableRel (K i).Adj] [DecidableRel (rootedProduct H K r).Adj] :
    (rootedProduct H K r).edgeFinset.card =
      H.edgeFinset.card + ∑ i : I, (K i).edgeFinset.card := by
  classical
  have hdeg : ∀ (i : I) (x : V i),
      (rootedProduct H K r).degree ⟨i, x⟩ =
        (K i).degree x + if x = r i then H.degree i else 0 := fun i x ↦ by
    by_cases hx : x = r i
    · subst hx
      simp only [↓reduceIte, add_comm]
      convert degree_rootedProduct_root H K r i
    · simp only [hx, ↓reduceIte, add_zero]
      convert degree_rootedProduct_ne_root H K r hx
  have hsum : ∑ p : (i : I) × V i, (rootedProduct H K r).degree p =
      (∑ i : I, ∑ x : V i, (K i).degree x) + ∑ i : I, H.degree i := by
    rw [Fintype.sum_sigma]
    simp_rw [hdeg, Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ by simp
  have hhandP := (rootedProduct H K r).sum_degrees_eq_twice_card_edges
  have hhandH := H.sum_degrees_eq_twice_card_edges
  have hhandK : ∀ i : I, ∑ x : V i, (K i).degree x = 2 * (K i).edgeFinset.card := fun i ↦
    (K i).sum_degrees_eq_twice_card_edges
  simp_rw [hhandK] at hsum
  rw [hhandP, hhandH, ← Finset.mul_sum] at hsum
  omega

/-- A finite rooted product `rootedProduct H K r` is a tree iff `H` is a tree and every branch
`K i` is a tree. -/
theorem isTree_rootedProduct_iff [Finite I] [∀ i, Finite (V i)]
    (H : SimpleGraph I) (K : ∀ i, SimpleGraph (V i)) (r : ∀ i, V i) :
    (rootedProduct H K r).IsTree ↔ H.IsTree ∧ ∀ i, (K i).IsTree := by
  have : Fintype I := Fintype.ofFinite I
  have : ∀ i, Fintype (V i) := fun i ↦ Fintype.ofFinite (V i)
  classical
  constructor
  · intro hT
    have hconn := (connected_rootedProduct_iff H K r).mp hT.connected
    refine ⟨⟨hconn.1, hT.isAcyclic.embedding (rootedProductRootEmb H K r)⟩, fun i ↦
      ⟨hconn.2 i, hT.isAcyclic.embedding (rootedProductFiberEmb H K r i)⟩⟩
  · rintro ⟨hH, hK⟩
    rw [isTree_iff_connected_and_card]
    refine ⟨(connected_rootedProduct_iff H K r).mpr ⟨hH.connected, fun i ↦ (hK i).connected⟩, ?_⟩
    rw [Nat.card_eq_fintype_card, ← edgeFinset_card, card_edgeFinset_rootedProduct,
      Nat.card_eq_fintype_card, Fintype.card_sigma]
    have hEH : H.edgeFinset.card + 1 = Fintype.card I := hH.card_edgeFinset
    have hEK : ∀ i : I, (K i).edgeFinset.card + 1 = Fintype.card (V i) := fun i ↦
      (hK i).card_edgeFinset
    have hsum : (∑ i : I, (K i).edgeFinset.card) + Fintype.card I =
        ∑ i : I, Fintype.card (V i) := by
      calc (∑ i : I, (K i).edgeFinset.card) + Fintype.card I
          = ∑ i : I, ((K i).edgeFinset.card + 1) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
        _ = ∑ i : I, Fintype.card (V i) := Finset.sum_congr rfl fun i _ ↦ hEK i
    omega

end ConnectivityAndTrees

/-! ### 3. Centers of Small Paths and Centered Branch Graphs -/

section BranchGraphs

variable {V : Type*}

private theorem eccent_pathGraph_eq {m : ℕ} (x : Fin (m + 1)) :
    (pathGraph (m + 1)).eccent x = (max x.val (m - x.val) : ℕ) := by
  refine le_antisymm
    (eccent_le_iff _ _ |>.mpr fun y ↦ by rw [edist_pathGraph, Nat.cast_le]; omega) ?_
  rcases le_total x.val (m - x.val) with h | h
  · rw [max_eq_right h]
    calc ((m - x.val : ℕ) : ℕ∞) = (pathGraph (m + 1)).edist x ⟨m, Nat.lt_succ_self m⟩ := by
          rw [edist_pathGraph]
          congr 1
          dsimp only
          omega
      _ ≤ (pathGraph (m + 1)).eccent x := (pathGraph (m + 1)).edist_le_eccent
  · rw [max_eq_left h]
    calc (x.val : ℕ∞) = (pathGraph (m + 1)).edist x ⟨0, Nat.succ_pos m⟩ := by simp [edist_pathGraph]
      _ ≤ (pathGraph (m + 1)).eccent x := (pathGraph (m + 1)).edist_le_eccent

private theorem radius_pathGraph_eq {m : ℕ} :
    (pathGraph (m + 1)).radius = ((m + 1) / 2 : ℕ) := by
  refine le_antisymm ?_ (le_iInf fun i ↦ by rw [eccent_pathGraph_eq, Nat.cast_le]; omega)
  let mid : Fin (m + 1) := ⟨(m + 1) / 2, by omega⟩
  calc (pathGraph (m + 1)).radius
      ≤ (pathGraph (m + 1)).eccent mid := (pathGraph (m + 1)).radius_le_eccent
    _ = (max mid.val (m - mid.val) : ℕ) := eccent_pathGraph_eq mid
    _ = ((m + 1) / 2 : ℕ) := by congr 1; dsimp [mid]; omega

/-- The Jordan center of `pathGraph 4` is `{1, 2}`. -/
theorem center_pathGraph_four : (pathGraph 4).center = {1, 2} := by
  ext x
  rw [mem_center_iff, eccent_pathGraph_eq, radius_pathGraph_eq]
  fin_cases x <;> decide

/-- The Jordan center of `pathGraph 5` is `{2}`. -/
theorem center_pathGraph_five : (pathGraph 5).center = {2} := by
  ext x
  rw [mem_center_iff, eccent_pathGraph_eq, radius_pathGraph_eq]
  fin_cases x <;> decide

/-- A simple graph `G` is a **$\mathcal{B}$-branch graph** for a family of rooted graphs
`(K, r)` (each root `r j` in the Jordan center `(K j).center`) if `G` is isomorphic to a rooted
product `rootedProduct H (fun i ↦ K (idx i)) (fun i ↦ r (idx i))` over some finite connected
base graph `H`. -/
@[expose] def IsBranchGraph {β : Type*} {W : β → Type*} (K : ∀ j, SimpleGraph (W j))
    (r : ∀ j, W j) (G : SimpleGraph V) : Prop :=
  (∀ j, r j ∈ (K j).center) ∧
    ∃ (m : ℕ) (H : SimpleGraph (Fin m)) (idx : Fin m → β),
      H.Connected ∧ Nonempty (G ≃g rootedProduct H (fun i ↦ K (idx i)) (fun i ↦ r (idx i)))

/-- Definitional unfolding of `IsBranchGraph`. -/
theorem isBranchGraph_def {β : Type*} {W : β → Type*} (K : ∀ j, SimpleGraph (W j))
    (r : ∀ j, W j) (G : SimpleGraph V) :
    IsBranchGraph K r G ↔
      (∀ j, r j ∈ (K j).center) ∧
        ∃ (m : ℕ) (H : SimpleGraph (Fin m)) (idx : Fin m → β),
          H.Connected ∧
            Nonempty (G ≃g rootedProduct H (fun i ↦ K (idx i)) (fun i ↦ r (idx i))) := Iff.rfl

/-- Characterization of `IsBranchGraph` via root centrality and a connected finite base graph. -/
@[simp, grind =]
theorem isBranchGraph_iff {β : Type*} {W : β → Type*} (K : ∀ j, SimpleGraph (W j))
    (r : ∀ j, W j) (G : SimpleGraph V) :
    IsBranchGraph K r G ↔
      (∀ j, r j ∈ (K j).center) ∧
        ∃ (m : ℕ) (H : SimpleGraph (Fin m)) (idx : Fin m → β),
          H.Connected ∧
            Nonempty (G ≃g rootedProduct H (fun i ↦ K (idx i)) (fun i ↦ r (idx i))) := Iff.rfl

/-- Graph isomorphisms preserve the `IsBranchGraph` property. -/
theorem Iso.isBranchGraph_iff {β : Type*} {W : β → Type*} (K : ∀ j, SimpleGraph (W j))
    (r : ∀ j, W j) {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) :
    IsBranchGraph K r G₁ ↔ IsBranchGraph K r G₂ := by
  simp only [isBranchGraph_def]
  constructor <;> rintro ⟨hc, m, H, idx, hH, ⟨φ⟩⟩
  · exact ⟨hc, m, H, idx, hH, ⟨e.symm.trans φ⟩⟩
  · exact ⟨hc, m, H, idx, hH, ⟨e.trans φ⟩⟩

/-- Every `IsBranchGraph` is connected. -/
theorem IsBranchGraph.connected {β : Type*} {W : β → Type*} {K : ∀ j, SimpleGraph (W j)}
    {r : ∀ j, W j} (hK : ∀ j, (K j).Connected) {G : SimpleGraph V}
    (hG : IsBranchGraph K r G) : G.Connected := by
  obtain ⟨_, m, H, idx, hH, ⟨e⟩⟩ := (isBranchGraph_iff K r G).mp hG
  exact e.connected_iff.mpr ((connected_rootedProduct_iff H _ _).mpr ⟨hH, fun i ↦ hK (idx i)⟩)

/-- A simple graph `G` is a **$\mathcal{B}$-branch tree** if it is both a tree and a
$\mathcal{B}$-branch graph. -/
@[expose] def IsBranchTree {β : Type*} {W : β → Type*} (K : ∀ j, SimpleGraph (W j))
    (r : ∀ j, W j) (G : SimpleGraph V) : Prop :=
  G.IsTree ∧ IsBranchGraph K r G

/-- Definitional unfolding of `IsBranchTree`. -/
theorem isBranchTree_def {β : Type*} {W : β → Type*} (K : ∀ j, SimpleGraph (W j))
    (r : ∀ j, W j) (G : SimpleGraph V) :
    IsBranchTree K r G ↔ G.IsTree ∧ IsBranchGraph K r G := Iff.rfl

/-- Characterization of `IsBranchTree` as being a tree and a branch graph. -/
@[simp, grind =]
theorem isBranchTree_iff {β : Type*} {W : β → Type*} (K : ∀ j, SimpleGraph (W j))
    (r : ∀ j, W j) (G : SimpleGraph V) :
    IsBranchTree K r G ↔ G.IsTree ∧ IsBranchGraph K r G := Iff.rfl

/-- Graph isomorphisms preserve the `IsBranchTree` property. -/
theorem Iso.isBranchTree_iff {β : Type*} {W : β → Type*} (K : ∀ j, SimpleGraph (W j))
    (r : ∀ j, W j) {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) :
    IsBranchTree K r G₁ ↔ IsBranchTree K r G₂ :=
  and_congr e.isTree_iff (e.isBranchGraph_iff K r)

/-- Vertex carrier for the $\{P_4, P_5\}$ branch family (`false ↦ Fin 4`, `true ↦ Fin 5`). -/
abbrev p45Type : Bool → Type
  | false => Fin 4
  | true => Fin 5

/-- Fintype instance for `p45Type b`. -/
instance instFintypeP45Type (b : Bool) : Fintype (p45Type b) := by
  cases b <;> infer_instance

/-- DecidableEq instance for `p45Type b`. -/
instance instDecidableEqP45Type (b : Bool) : DecidableEq (p45Type b) := by
  cases b <;> infer_instance

/-- Graphs of the $\{P_4, P_5\}$ branch family (`false ↦ pathGraph 4`, `true ↦ pathGraph 5`). -/
abbrev p45Graph : ∀ b : Bool, SimpleGraph (p45Type b)
  | false => pathGraph 4
  | true => pathGraph 5

/-- Decidable adjacency instance for `p45Graph b`. -/
instance instDecidableRelP45GraphAdj (b : Bool) : DecidableRel (p45Graph b).Adj := by
  cases b <;> infer_instance

/-- Canonical roots of the $\{P_4, P_5\}$ branch family (`1 ∈ (pathGraph 4).center`,
`2 ∈ (pathGraph 5).center`). -/
abbrev p45Root : ∀ b : Bool, p45Type b
  | false => 1
  | true => 2

/-- A simple graph `G` is a **$\{P_4\}$-branch graph**. -/
@[expose] def IsP4BranchGraph (G : SimpleGraph V) : Prop :=
  IsBranchGraph (fun _ : Unit ↦ pathGraph 4) (fun _ ↦ (1 : Fin 4)) G

/-- A simple graph `G` is a **$\{P_5\}$-branch graph**. -/
@[expose] def IsP5BranchGraph (G : SimpleGraph V) : Prop :=
  IsBranchGraph (fun _ : Unit ↦ pathGraph 5) (fun _ ↦ (2 : Fin 5)) G

/-- A simple graph `G` is a **$\{P_4, P_5\}$-branch graph**. -/
@[expose] def IsP45BranchGraph (G : SimpleGraph V) : Prop :=
  IsBranchGraph p45Graph p45Root G

/-- A simple graph `G` is a **$\{P_4\}$-branch tree**. -/
@[expose] def IsP4BranchTree (G : SimpleGraph V) : Prop :=
  G.IsTree ∧ IsP4BranchGraph G

/-- A simple graph `G` is a **$\{P_5\}$-branch tree**. -/
@[expose] def IsP5BranchTree (G : SimpleGraph V) : Prop :=
  G.IsTree ∧ IsP5BranchGraph G

/-- A simple graph `G` is a **$\{P_4, P_5\}$-branch tree**. -/
@[expose] def IsP45BranchTree (G : SimpleGraph V) : Prop :=
  G.IsTree ∧ IsP45BranchGraph G

/-- Characterization of `{P_4}`-branch graphs by rooted products with `pathGraph 4` rooted at
`1`. -/
theorem isP4BranchGraph_iff (G : SimpleGraph V) :
    IsP4BranchGraph G ↔
      ∃ (m : ℕ) (H : SimpleGraph (Fin m)),
        H.Connected ∧ Nonempty (G ≃g rootedProduct H (fun _ ↦ pathGraph 4) (fun _ ↦ 1)) := by
  rw [IsP4BranchGraph, isBranchGraph_iff]
  have hc : ∀ _ : Unit, (1 : Fin 4) ∈ (pathGraph 4).center := fun _ ↦ by
    simp [center_pathGraph_four]
  exact ⟨fun ⟨_, m, H, _, hH, he⟩ ↦ ⟨m, H, hH, he⟩,
    fun ⟨m, H, hH, he⟩ ↦ ⟨hc, m, H, fun _ ↦ (), hH, he⟩⟩

/-- Characterization of `{P_5}`-branch graphs by rooted products with `pathGraph 5` rooted at
`2`. -/
theorem isP5BranchGraph_iff (G : SimpleGraph V) :
    IsP5BranchGraph G ↔
      ∃ (m : ℕ) (H : SimpleGraph (Fin m)),
        H.Connected ∧ Nonempty (G ≃g rootedProduct H (fun _ ↦ pathGraph 5) (fun _ ↦ 2)) := by
  rw [IsP5BranchGraph, isBranchGraph_iff]
  have hc : ∀ _ : Unit, (2 : Fin 5) ∈ (pathGraph 5).center := fun _ ↦ by
    simp [center_pathGraph_five]
  exact ⟨fun ⟨_, m, H, _, hH, he⟩ ↦ ⟨m, H, hH, he⟩,
    fun ⟨m, H, hH, he⟩ ↦ ⟨hc, m, H, fun _ ↦ (), hH, he⟩⟩

/-- Characterization of `{P_4, P_5}`-branch graphs by rooted products over `p45Graph` and
`p45Root`. -/
theorem isP45BranchGraph_iff (G : SimpleGraph V) :
    IsP45BranchGraph G ↔
      ∃ (m : ℕ) (H : SimpleGraph (Fin m)) (idx : Fin m → Bool),
        H.Connected ∧ Nonempty (G ≃g rootedProduct H (fun i ↦ p45Graph (idx i))
          (fun i ↦ p45Root (idx i))) := by
  rw [IsP45BranchGraph, isBranchGraph_iff]
  have hc : ∀ b : Bool, p45Root b ∈ (p45Graph b).center := fun
    | false => by simp [center_pathGraph_four]
    | true => by simp [center_pathGraph_five]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hc, h⟩⟩

/-- Graph isomorphisms preserve `{P_4}`-branch graphs. -/
theorem Iso.isP4BranchGraph_iff {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) : IsP4BranchGraph G₁ ↔ IsP4BranchGraph G₂ :=
  e.isBranchGraph_iff _ _

/-- Graph isomorphisms preserve `{P_5}`-branch graphs. -/
theorem Iso.isP5BranchGraph_iff {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) : IsP5BranchGraph G₁ ↔ IsP5BranchGraph G₂ :=
  e.isBranchGraph_iff _ _

/-- Graph isomorphisms preserve `{P_4, P_5}`-branch graphs. -/
theorem Iso.isP45BranchGraph_iff {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) : IsP45BranchGraph G₁ ↔ IsP45BranchGraph G₂ :=
  e.isBranchGraph_iff _ _

/-- Graph isomorphisms preserve `{P_4}`-branch trees. -/
theorem Iso.isP4BranchTree_iff {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) : IsP4BranchTree G₁ ↔ IsP4BranchTree G₂ :=
  and_congr e.isTree_iff e.isP4BranchGraph_iff

/-- Graph isomorphisms preserve `{P_5}`-branch trees. -/
theorem Iso.isP5BranchTree_iff {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) : IsP5BranchTree G₁ ↔ IsP5BranchTree G₂ :=
  and_congr e.isTree_iff e.isP5BranchGraph_iff

/-- Graph isomorphisms preserve `{P_4, P_5}`-branch trees. -/
theorem Iso.isP45BranchTree_iff {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) : IsP45BranchTree G₁ ↔ IsP45BranchTree G₂ :=
  and_congr e.isTree_iff e.isP45BranchGraph_iff

/-- Replacing any centered root `c i ∈ (pathGraph 4).center = {1, 2}` of a `P_4`-branch by root `1`
yields an isomorphic rooted product via `TauCeti.pathGraphRevIso 4`. -/
@[expose] def p4BranchCenterRootIso {I : Type*} (H : SimpleGraph I) (c : I → Fin 4)
    (hc : ∀ i, c i ∈ (pathGraph 4).center) :
    rootedProduct H (fun _ ↦ pathGraph 4) c ≃g
      rootedProduct H (fun _ ↦ pathGraph 4) (fun _ ↦ 1) :=
  rootedProductCongr Iso.refl
    (fun i ↦ if c i = 1 then Iso.refl else TauCeti.pathGraphRevIso 4)
    (fun i ↦ by
      have hci := hc i
      rw [center_pathGraph_four, Set.mem_insert_iff, Set.mem_singleton_iff] at hci
      by_cases h1 : c i = 1
      · simp [h1]
      · have h2 : c i = 2 := hci.resolve_left h1
        simp [h2])

private theorem card_eq_mul_of_isUniformBranchGraph [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {K : SimpleGraph (Fin k)} {r : Fin k}
    (hG : IsBranchGraph (fun _ : Unit ↦ K) (fun _ ↦ r) G) :
    ∃ m : ℕ, 1 ≤ m ∧ Fintype.card V = k * m := by
  obtain ⟨_, m, H, _, hH, ⟨e⟩⟩ := (isBranchGraph_iff _ _ G).mp hG
  refine ⟨m, hH.nonempty.some.pos, ?_⟩
  rw [Fintype.card_congr e.toEquiv, Fintype.card_sigma, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, Fintype.card_fin, smul_eq_mul, mul_comm]

/-- A `{P_4}`-branch graph on a finite vertex type has order `4 * m` (`1 ≤ m`). -/
theorem card_eq_four_mul_of_isP4BranchGraph [Fintype V] {G : SimpleGraph V}
    (hG : IsP4BranchGraph G) :
    ∃ m : ℕ, 1 ≤ m ∧ Fintype.card V = 4 * m :=
  card_eq_mul_of_isUniformBranchGraph hG

/-- A `{P_5}`-branch graph on a finite vertex type has order `5 * m` (`1 ≤ m`). -/
theorem card_eq_five_mul_of_isP5BranchGraph [Fintype V] {G : SimpleGraph V}
    (hG : IsP5BranchGraph G) :
    ∃ m : ℕ, 1 ≤ m ∧ Fintype.card V = 5 * m :=
  card_eq_mul_of_isUniformBranchGraph hG

/-- A `{P_4, P_5}`-branch graph on a finite vertex type decomposes into `r` branches `P_4` and
`r'` branches `P_5`, with `Fintype.card V = 4 * r + 5 * r'` and `1 ≤ r + r'`. -/
theorem card_eq_of_isP45BranchGraph [Fintype V] {G : SimpleGraph V}
    (hG : IsP45BranchGraph G) :
    ∃ r r' : ℕ, 1 ≤ r + r' ∧ Fintype.card V = 4 * r + 5 * r' := by
  obtain ⟨m, H, idx, hH, ⟨e⟩⟩ := (isP45BranchGraph_iff G).mp hG
  let s4 := Finset.univ.filter fun i : Fin m ↦ idx i = false
  let s5 := Finset.univ.filter fun i : Fin m ↦ idx i = true
  have hpart : s4.card + s5.card = m := by
    have := Finset.card_filter_add_card_filter_not
      (p := fun i : Fin m ↦ idx i = false) (s := Finset.univ)
    simpa [s4, s5, Finset.card_univ, Bool.ne_false_iff] using this
  have hpos : 1 ≤ s4.card + s5.card := by
    rw [hpart]
    exact hH.nonempty.some.pos
  refine ⟨s4.card, s5.card, hpos, ?_⟩
  rw [Fintype.card_congr e.toEquiv, Fintype.card_sigma]
  have hterm : ∀ i : Fin m,
      Fintype.card (p45Type (idx i)) =
        (if idx i = false then 4 else 0) + (if idx i = true then 5 else 0) := fun i ↦ by
    cases idx i <;> decide
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, smul_eq_mul, mul_comm]
  rfl

/-- Positive witness: `pathGraph 4` is a `{P_4}`-branch tree. -/
theorem isP4BranchTree_pathGraph_four : IsP4BranchTree (pathGraph 4) := by
  refine ⟨isTree_pathGraph.mpr (by decide), (isP4BranchGraph_iff _).mpr ?_⟩
  refine ⟨1, (⊥ : SimpleGraph (Fin 1)), ⟨fun x y ↦ by rw [Subsingleton.elim x y]⟩,
    ⟨(rootedProductUniqueIso (⊥ : SimpleGraph (Fin 1))
      (fun _ ↦ pathGraph 4) (fun _ ↦ 1)).symm⟩⟩

/-- Positive witness: `pathGraph 5` is a `{P_5}`-branch tree. -/
theorem isP5BranchTree_pathGraph_five : IsP5BranchTree (pathGraph 5) := by
  refine ⟨isTree_pathGraph.mpr (by decide), (isP5BranchGraph_iff _).mpr ?_⟩
  refine ⟨1, (⊥ : SimpleGraph (Fin 1)), ⟨fun x y ↦ by rw [Subsingleton.elim x y]⟩,
    ⟨(rootedProductUniqueIso (⊥ : SimpleGraph (Fin 1))
      (fun _ ↦ pathGraph 5) (fun _ ↦ 2)).symm⟩⟩

/-- Negative witness: `(cycleGraph 4).corona (⊥ : SimpleGraph Unit)` is not a `{P_4, P_5}`-branch
graph (nor a `{P_4}`-branch graph): it has `8` vertices and `8` edges, whereas any
`{P_4, P_5}`-branch graph on `8` vertices has at most `7` edges. -/
theorem not_isP45BranchGraph_cycleGraph_four_corona_bot :
    ¬ IsP45BranchGraph ((cycleGraph 4).corona (⊥ : SimpleGraph Unit)) := by
  classical
  intro hG
  -- Step 1: Order `8` forces `m = 2` and every branch to be `P_4` (`idx i = false`).
  obtain ⟨m, H, idx, hH, ⟨e⟩⟩ := (isP45BranchGraph_iff _).mp hG
  have hcardV : Fintype.card (Fin 4 ⊕ (Fin 4 × Unit)) =
      ∑ i : Fin m, Fintype.card (p45Type (idx i)) := by
    rw [Fintype.card_congr e.toEquiv, Fintype.card_sigma]
  have hge4 : ∀ i : Fin m, 4 ≤ Fintype.card (p45Type (idx i)) := fun i ↦ by
    cases idx i <;> decide
  have hm_le : 4 * m ≤ 8 := calc
    4 * m = ∑ _i : Fin m, 4 := by simp [mul_comm]
    _ ≤ ∑ i : Fin m, Fintype.card (p45Type (idx i)) := Finset.sum_le_sum fun i _ ↦ hge4 i
    _ = 8 := by simpa using hcardV.symm
  have hm_pos : 1 ≤ m := hH.nonempty.some.pos
  have hm2 : m = 2 := by
    rcases (by omega : m = 1 ∨ m = 2) with rfl | rfl
    · have h1 : Fintype.card (p45Type (idx 0)) = 8 := by simpa using hcardV.symm
      cases hidx : idx 0 <;> rw [hidx] at h1 <;> revert h1 <;> decide
    · rfl
  subst hm2
  have hall : ∀ i : Fin 2, idx i = false := fun i ↦ by
    by_contra hi
    have hi_true : idx i = true := Bool.eq_true_of_not_eq_false hi
    have h8 : ∑ j : Fin 2, Fintype.card (p45Type (idx j)) = 8 := by
      simpa using hcardV.symm
    have hge9 : 9 ≤ Fintype.card (p45Type (idx i)) + Fintype.card (p45Type (idx (1 - i))) := by
      have hj := hge4 (1 - i)
      rw [hi_true]
      have : Fintype.card (p45Type true) = 5 := by decide
      omega
    fin_cases i <;> simp [Fin.sum_univ_two] at h8 hge9 <;> omega
  -- Step 2: Any `{P_4}`-branch graph on `2` branches has at most `1 + 3 + 3 = 7` edges.
  have hE_branch : ((rootedProduct H (fun i ↦ p45Graph (idx i))
      (fun i ↦ p45Root (idx i)))).edgeFinset.card ≤ 7 := by
    rw [card_edgeFinset_rootedProduct]
    have hHE : H.edgeFinset.card ≤ 1 := by
      have hhand := H.sum_degrees_eq_twice_card_edges
      have hd : ∀ i : Fin 2, H.degree i ≤ 1 := fun i ↦ by
        rw [← card_neighborFinset_eq_degree]
        have hsub : H.neighborFinset i ⊆ Finset.univ.erase i :=
          Finset.subset_erase.mpr ⟨Finset.subset_univ _, notMem_neighborFinset_self H i⟩
        simpa [Finset.card_erase_of_mem] using Finset.card_le_card hsub
      have hsum : ∑ i : Fin 2, H.degree i ≤ 2 := by
        simpa [Fin.sum_univ_two] using add_le_add (hd 0) (hd 1)
      omega
    have hKE : ∀ i : Fin 2, (p45Graph (idx i)).edgeFinset.card = 3 := fun i ↦ by
      rw [hall i]; decide
    simp only [Fin.sum_univ_two, hKE]
    omega
  -- Step 3: Compare against the `8` edges of `C_4 ∘ K_1`.
  have hE_corona : ((cycleGraph 4).corona (⊥ : SimpleGraph Unit)).edgeFinset.card = 8 := by
    have hhand := ((cycleGraph 4).corona (⊥ : SimpleGraph Unit)).sum_degrees_eq_twice_card_edges
    have hd : ∑ x : Fin 4 ⊕ (Fin 4 × Unit),
        ((cycleGraph 4).corona (⊥ : SimpleGraph Unit)).degree x = 16 := by decide
    omega
  rw [e.card_edgeFinset_eq] at hE_corona
  omega

/-- Negative witness: `(cycleGraph 4).corona (⊥ : SimpleGraph Unit)` is not a
`{P_4}`-branch graph. -/
theorem not_isP4BranchGraph_cycleGraph_four_corona_bot :
    ¬ IsP4BranchGraph ((cycleGraph 4).corona (⊥ : SimpleGraph Unit)) := by
  intro hG
  apply not_isP45BranchGraph_cycleGraph_four_corona_bot
  obtain ⟨m, H, hH, ⟨e⟩⟩ := (isP4BranchGraph_iff _).mp hG
  exact (isP45BranchGraph_iff _).mpr ⟨m, H, fun _ ↦ false, hH, ⟨e⟩⟩

end BranchGraphs

end SimpleGraph
