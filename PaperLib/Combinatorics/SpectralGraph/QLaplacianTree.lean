/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.InternalPartition.TreePartition
public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import PaperLib.Combinatorics.SpectralGraph.QLaplacian

import Mathlib.Data.Finset.Card

/-!
# Rooted-Tree Dynamic Programming for the $q$-Laplacian Generating Polynomial

This module establishes the rooted-tree dynamic programming decomposition and coefficientwise
nonnegativity of the bivariate rooted-tree matching polynomials associated with
`SimpleGraph.qLaplacian`:

1. **Sector finsets and root degree helpers (`SimpleGraph.IsTree.sectorFinset`,
   `SimpleGraph.IsTree.card_sectorFinset_lt`,
   `SimpleGraph.IsTree.childrenFinset_root_eq_neighborFinset`)**:
   finite rooted sectors, strict vertex-count drop onto child sectors, and identification of root
   children with neighbors.
2. **Rooted-tree matching polynomials (`SimpleGraph.rootedTreeFPoly`,
   `SimpleGraph.rootedTreeSPoly`, `SimpleGraph.qLaplacianGenPoly_eq_rootedTreeSPoly_sub`)**:
   the unmatched-root generating polynomial $F(G, r)$ and shifted-root generating polynomial
   $S(G, r)$ satisfying $P_G(y) = S(G, r) - t \, F(G, r)$ for every finite simple graph `G`.
3. **Child-sector DP and nonnegativity (`SimpleGraph.IsTree.rootedTreeFPoly_eq_prod`,
   `SimpleGraph.IsTree.rootedTreeGPoly`, `SimpleGraph.IsTree.rootedTreeSPoly_eq_add`,
   `SimpleGraph.IsTree.coeff_rootedTreeFPoly_nonneg`,
   `SimpleGraph.IsTree.coeff_rootedTreeGPoly_nonneg`,
   `SimpleGraph.IsTree.coeff_rootedTreeSPoly_nonneg`)**: recursive decomposition
   $F(T, r) = \prod_{c \in \mathrm{ch}(r)} S(T_c, c)$ and $S(T, r) = F(T, r) + t y \, G(T, r)$
   yielding nonnegative integer coefficients in $(t, y)$ for $F(T, r)$, $G(T, r)$, and $S(T, r)$.

## References

* Arbind Kumar Lal, Mukesh Kumar Nagar, Sivaramakrishnan Sivasubramanian, *Inequalities among
  two rowed immanants of the $q$-Laplacian of Trees and Odd height peaks in generalized Dyck
  paths*, arXiv:2307.15985 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators

namespace SimpleGraph

/-! ### 1. Rooted-Tree Sector Finsets and Degree Helpers -/

section SectorTree

/-- The finite set of vertices in the rooted sector `hT.sector o u` of a finite tree. -/
noncomputable def IsTree.sectorFinset {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (o u : V) : Finset V :=
  Finset.univ.filter fun v ↦ u ∈ hT.ancestorFinset o v

/-- Definitional unfolding of `SimpleGraph.IsTree.sectorFinset`. -/
theorem IsTree.sectorFinset_def {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (o u : V) :
    hT.sectorFinset o u = Finset.univ.filter fun v ↦ u ∈ hT.ancestorFinset o v := (rfl)

/-- Membership in `hT.sectorFinset o u` characterizes `hT.IsAncestor o u v`. -/
@[simp, grind =]
theorem IsTree.mem_sectorFinset_iff {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) {o u v : V} :
    v ∈ hT.sectorFinset o u ↔ hT.IsAncestor o u v := by
  simp [IsTree.sectorFinset_def, IsTree.mem_ancestorFinset_iff]

/-- Coercing `hT.sectorFinset o u` to `Set V` recovers `hT.sector o u`. -/
theorem IsTree.coe_sectorFinset {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (o u : V) :
    (hT.sectorFinset o u : Set V) = hT.sector o u := by
  ext v; simp

/-- Every vertex belongs to its own sector finset. -/
theorem IsTree.self_mem_sectorFinset {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (o u : V) :
    u ∈ hT.sectorFinset o u := by
  simp

/-- The induced graph on a sector finset of a finite tree is a tree. -/
theorem IsTree.isTree_induce_sectorFinset {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (o u : V) :
    (T.induce (hT.sectorFinset o u : Set V)).IsTree := by
  rw [hT.coe_sectorFinset]
  exact hT.isTree_induce_sector o u

/-- In a finite tree, every child sector finset has strictly fewer vertices than the tree. -/
theorem IsTree.card_sectorFinset_lt {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) {r c : V} (hrc : hT.IsChild r r c) :
    Fintype.card (hT.sectorFinset r c : Set V) < Fintype.card V := by
  rw [Fintype.card_subtype]
  simp only [Finset.mem_coe, Finset.filter_mem_eq_inter, Finset.univ_inter]
  refine Finset.card_lt_card (Finset.ssubset_univ_iff.mpr fun h ↦ ?_)
  have hr : r ∈ hT.sectorFinset r c := by rw [h]; exact Finset.mem_univ r
  exact hT.notMem_sector_of_isChild hrc ((hT.mem_sectorFinset_iff).mp hr)

/-- The children finset of the root `r` in a finite tree coincides with `T.neighborFinset r`. -/
theorem IsTree.childrenFinset_root_eq_neighborFinset {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (r : V) :
    hT.childrenFinset r r = T.neighborFinset r := by
  ext v
  rw [hT.mem_childrenFinset_iff, mem_neighborFinset, hT.adj_iff_isChild_or_isChild (o := r)]
  exact ⟨fun h ↦ Or.inl h, fun h ↦ h.elim id fun h' ↦ absurd rfl h'.ne_root⟩

private lemma mem_sector_of_adj {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) {r c u v : V}
    (hrc : hT.IsChild r r c) (hu : u ∈ hT.sector r c) (hadj : T.Adj u v) (hne : v ≠ r) :
    v ∈ hT.sector r c := by
  rcases (hT.adj_iff_isChild_or_isChild (o := r)).mp hadj with h | h
  · exact hT.isAncestor_trans hu h.isAncestor
  · have hpar := hT.isAncestor_treeParent_of_isChild h
    rcases (hT.isAncestor_iff_eq_or_isAncestor_treeParent (o := r) h.ne_root).mp hu with
        rfl | hanc
    · exact absurd (hpar ▸ h.unique_parent hrc) hne
    · exact hpar ▸ hanc

private lemma ne_root_of_mem_sector_ne {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {r c u : V} (hrc : hT.IsChild r r c) (hu : u ∈ hT.sector r c) (huc : u ≠ c) :
    ¬ T.Adj u r := by
  intro hadj
  rcases (hT.adj_iff_isChild_or_isChild (o := r)).mp hadj with h | h
  · exact absurd rfl h.ne_root
  · have hpar := hT.isAncestor_treeParent_of_isChild h
    rcases (hT.isAncestor_iff_eq_or_isAncestor_treeParent (o := r) h.ne_root).mp hu with
        rfl | hanc
    · exact huc rfl
    · rw [hpar, hT.isAncestor_root_iff] at hanc
      exact hrc.ne hanc.symm

private lemma degree_induce_sectorFinset_ne {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {r c : V} (hrc : hT.IsChild r r c)
    (x : (hT.sectorFinset r c : Set V)) (hxc : x.val ≠ c)
    [DecidableRel (T.induce (hT.sectorFinset r c : Set V)).Adj] :
    (T.induce (hT.sectorFinset r c : Set V)).degree x = T.degree x.val := by
  classical
  refine Finset.card_bij (fun y _ ↦ y.val)
    (fun y hy ↦ by rw [mem_neighborFinset] at hy ⊢; exact hy)
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun y hy ↦ ?_)
  rw [mem_neighborFinset] at hy
  have hx : x.val ∈ hT.sector r c := (hT.mem_sectorFinset_iff).mp x.property
  have hyr : y ≠ r := fun h ↦ ne_root_of_mem_sector_ne hT hrc hx hxc (h ▸ hy)
  exact ⟨⟨y, (hT.mem_sectorFinset_iff).mpr (mem_sector_of_adj hT hrc hx hy hyr)⟩,
    by simp [mem_neighborFinset, hy], rfl⟩

private lemma degree_induce_sectorFinset_root {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {r c : V} (hrc : hT.IsChild r r c)
    [DecidableRel (T.induce (hT.sectorFinset r c : Set V)).Adj] :
    (T.induce (hT.sectorFinset r c : Set V)).degree ⟨c, hT.self_mem_sectorFinset r c⟩ + 1 =
      T.degree c := by
  classical
  have hnot : r ∉ hT.sectorFinset r c := fun hr ↦
    hT.notMem_sector_of_isChild hrc ((hT.mem_sectorFinset_iff).mp hr)
  have hsub : T.neighborFinset c = insert r
      (((T.induce (hT.sectorFinset r c : Set V)).neighborFinset
        ⟨c, hT.self_mem_sectorFinset r c⟩).map ⟨Subtype.val, Subtype.val_injective⟩) := by
    ext y
    simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_map,
      Function.Embedding.coeFn_mk, SimpleGraph.induce_adj, Subtype.exists]
    constructor
    · intro hadj
      by_cases hyr : y = r
      · exact Or.inl hyr
      · refine Or.inr ⟨y, (hT.mem_sectorFinset_iff).mpr
          (mem_sector_of_adj hT hrc (hT.self_mem_sector r c) hadj hyr), hadj, rfl⟩
    · rintro (rfl | ⟨y, _, hadj, rfl⟩)
      · exact hrc.adj.symm
      · exact hadj
  rw [← T.card_neighborFinset_eq_degree, hsub, Finset.card_insert_of_notMem (by
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Subtype.exists, not_exists,
        not_and]
      intro y hy _ hval
      exact hnot (hval ▸ hy)), Finset.card_map, card_neighborFinset_eq_degree]

end SectorTree

/-! ### 2. Rooted-Tree Polynomials `F`, `S`, and `P_G(y) = S(G, r) - t F(G, r)` -/

section RootedPolys

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Rooted-tree matching sum $F(G, r) \in (\mathbb{Z}[t])[y]$ over matchings of `G` avoiding
the root `r`. -/
noncomputable def rootedTreeFPoly (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) :
    Polynomial (Polynomial ℤ) :=
  ∑ M ∈ G.matchingFinsets.filter (fun M ↦ r ∉ M.biUnion Sym2.toFinset),
    (Polynomial.C (Polynomial.X : Polynomial ℤ) * (Polynomial.X - 1)) ^ M.card *
      ∏ v ∈ (Finset.univ \ M.biUnion Sym2.toFinset).erase r,
        Polynomial.C (1 + Polynomial.C ((G.degree v : ℤ) - 1) * Polynomial.X)

/-- Definitional unfolding of `SimpleGraph.rootedTreeFPoly`. -/
theorem rootedTreeFPoly_def (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) :
    G.rootedTreeFPoly r =
      ∑ M ∈ G.matchingFinsets.filter (fun M ↦ r ∉ M.biUnion Sym2.toFinset),
        (Polynomial.C (Polynomial.X : Polynomial ℤ) * (Polynomial.X - 1)) ^ M.card *
          ∏ v ∈ (Finset.univ \ M.biUnion Sym2.toFinset).erase r,
            Polynomial.C (1 + Polynomial.C ((G.degree v : ℤ) - 1) * Polynomial.X) := (rfl)

/-- On a subsingleton vertex type, `G.rootedTreeFPoly r = 1`. -/
@[simp]
theorem rootedTreeFPoly_subsingleton [Subsingleton V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : V) :
    G.rootedTreeFPoly r = 1 := by
  rw [rootedTreeFPoly_def]
  have hflt : G.matchingFinsets.filter (fun M ↦ r ∉ M.biUnion Sym2.toFinset) = {∅} := by
    ext M
    simp only [Finset.mem_filter, mem_matchingFinsets, Finset.mem_singleton]
    constructor
    · intro ⟨hM, _⟩
      by_contra hne
      obtain ⟨e, he⟩ := Finset.ne_empty_iff_nonempty.mp hne
      induction e using Sym2.ind with | _ a b =>
      exact G.ne_of_adj (hM.1 he) (Subsingleton.elim a b)
    · rintro rfl; simp
  rw [hflt, Finset.sum_singleton, Finset.card_empty, pow_zero, one_mul]
  have her : (Finset.univ \ (∅ : Finset (Sym2 V)).biUnion Sym2.toFinset).erase r = ∅ := by
    ext v
    simp [Subsingleton.elim v r]
  rw [her, Finset.prod_empty]

/-- Rooted-tree matching sum $S(G, r) \in (\mathbb{Z}[t])[y]$ obtained from `G.qLaplacianGenPoly`
by replacing the unmatched root factor $1 + (\deg_G(r) - 1)t$ with $1 + \deg_G(r)\, t$. -/
noncomputable def rootedTreeSPoly (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) :
    Polynomial (Polynomial ℤ) :=
  ∑ M ∈ G.matchingFinsets,
    (Polynomial.C (Polynomial.X : Polynomial ℤ) * (Polynomial.X - 1)) ^ M.card *
      ∏ v ∈ Finset.univ \ M.biUnion Sym2.toFinset,
        Polynomial.C (1 + Polynomial.C (if v = r then (G.degree v : ℤ)
          else (G.degree v : ℤ) - 1) * Polynomial.X)

/-- Definitional unfolding of `SimpleGraph.rootedTreeSPoly`. -/
theorem rootedTreeSPoly_def (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) :
    G.rootedTreeSPoly r =
      ∑ M ∈ G.matchingFinsets,
        (Polynomial.C (Polynomial.X : Polynomial ℤ) * (Polynomial.X - 1)) ^ M.card *
          ∏ v ∈ Finset.univ \ M.biUnion Sym2.toFinset,
            Polynomial.C (1 + Polynomial.C (if v = r then (G.degree v : ℤ)
              else (G.degree v : ℤ) - 1) * Polynomial.X) := (rfl)

/-- On a subsingleton vertex type, `G.rootedTreeSPoly r = 1`. -/
@[simp]
theorem rootedTreeSPoly_subsingleton [Subsingleton V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : V) :
    G.rootedTreeSPoly r = 1 := by
  rw [rootedTreeSPoly_def]
  have hm : G.matchingFinsets = {∅} := by
    ext M
    simp only [mem_matchingFinsets, Finset.mem_singleton]
    constructor
    · intro hM
      by_contra hne
      obtain ⟨e, he⟩ := Finset.ne_empty_iff_nonempty.mp hne
      induction e using Sym2.ind with | _ a b =>
      exact G.ne_of_adj (hM.1 he) (Subsingleton.elim a b)
    · rintro rfl; simp
  have hdeg : G.degree r = 0 := by
    rw [← card_neighborFinset_eq_degree, Finset.card_eq_zero]
    ext v; simp [Subsingleton.elim v r]
  rw [hm, Finset.sum_singleton, Finset.card_empty, pow_zero, one_mul, Finset.biUnion_empty,
    Finset.sdiff_empty, Fintype.prod_subsingleton _ r, ite_eq_left rfl, hdeg]
  simp

/-- Exact identity $P_G(y) = S(G, r) - t \, F(G, r)$ holding for any finite simple graph `G`
and vertex `r`. -/
theorem qLaplacianGenPoly_eq_rootedTreeSPoly_sub (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : V) :
    G.qLaplacianGenPoly =
      G.rootedTreeSPoly r - Polynomial.C (Polynomial.X : Polynomial ℤ) * G.rootedTreeFPoly r := by
  rw [qLaplacianGenPoly_eq_sum_matchingFinsets, rootedTreeSPoly_def, rootedTreeFPoly_def,
    Finset.mul_sum]
  rw [← Finset.sum_filter_add_sum_filter_not G.matchingFinsets
      (fun M ↦ r ∉ M.biUnion Sym2.toFinset),
    ← Finset.sum_filter_add_sum_filter_not (s := G.matchingFinsets)
      (p := fun M ↦ r ∉ M.biUnion Sym2.toFinset)]
  have hmatch :
      ∑ M ∈ G.matchingFinsets.filter (fun M ↦ ¬ r ∉ M.biUnion Sym2.toFinset),
          (Polynomial.C (Polynomial.X : Polynomial ℤ) * (Polynomial.X - 1)) ^ M.card *
            ∏ v ∈ Finset.univ \ M.biUnion Sym2.toFinset,
              Polynomial.C (1 + Polynomial.C ((G.degree v : ℤ) - 1) * Polynomial.X) =
        ∑ M ∈ G.matchingFinsets.filter (fun M ↦ ¬ r ∉ M.biUnion Sym2.toFinset),
          (Polynomial.C (Polynomial.X : Polynomial ℤ) * (Polynomial.X - 1)) ^ M.card *
            ∏ v ∈ Finset.univ \ M.biUnion Sym2.toFinset,
              Polynomial.C (1 + Polynomial.C (if v = r then (G.degree v : ℤ)
                else (G.degree v : ℤ) - 1) * Polynomial.X) :=
    Finset.sum_congr rfl fun M hM ↦ congrArg _ <| Finset.prod_congr rfl fun v hv ↦ by
      have hvr : v ≠ r := fun h ↦ by
        rw [Finset.mem_filter, not_not] at hM
        rw [Finset.mem_sdiff] at hv
        exact hv.2 (h ▸ hM.2)
      rw [ite_eq_right hvr]
  have hunmatch :
      ∑ M ∈ G.matchingFinsets.filter (fun M ↦ r ∉ M.biUnion Sym2.toFinset),
          (Polynomial.C (Polynomial.X : Polynomial ℤ) * (Polynomial.X - 1)) ^ M.card *
            ∏ v ∈ Finset.univ \ M.biUnion Sym2.toFinset,
              Polynomial.C (1 + Polynomial.C ((G.degree v : ℤ) - 1) * Polynomial.X) =
        ∑ M ∈ G.matchingFinsets.filter (fun M ↦ r ∉ M.biUnion Sym2.toFinset),
            (Polynomial.C (Polynomial.X : Polynomial ℤ) * (Polynomial.X - 1)) ^ M.card *
              ∏ v ∈ Finset.univ \ M.biUnion Sym2.toFinset,
                Polynomial.C (1 + Polynomial.C (if v = r then (G.degree v : ℤ)
                  else (G.degree v : ℤ) - 1) * Polynomial.X) -
          ∑ M ∈ G.matchingFinsets.filter (fun M ↦ r ∉ M.biUnion Sym2.toFinset),
            Polynomial.C (Polynomial.X : Polynomial ℤ) *
              ((Polynomial.C (Polynomial.X : Polynomial ℤ) * (Polynomial.X - 1)) ^ M.card *
                ∏ v ∈ (Finset.univ \ M.biUnion Sym2.toFinset).erase r,
                  Polynomial.C (1 + Polynomial.C ((G.degree v : ℤ) - 1) * Polynomial.X)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun M hM ↦ ?_
    have hr : r ∈ Finset.univ \ M.biUnion Sym2.toFinset :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hM).2⟩
    have hprod_eq :
        ∏ v ∈ (Finset.univ \ M.biUnion Sym2.toFinset).erase r,
            Polynomial.C (1 + Polynomial.C (if v = r then (G.degree v : ℤ)
              else (G.degree v : ℤ) - 1) * Polynomial.X) =
          ∏ v ∈ (Finset.univ \ M.biUnion Sym2.toFinset).erase r,
            Polynomial.C (1 + Polynomial.C ((G.degree v : ℤ) - 1) * Polynomial.X) :=
      Finset.prod_congr rfl fun v hv ↦ by rw [ite_eq_right (Finset.ne_of_mem_erase hv)]
    rw [← Finset.mul_prod_erase _ _ hr, ← Finset.mul_prod_erase _ _ hr, hprod_eq, ite_eq_left rfl]
    have hlin :
        Polynomial.C (1 + Polynomial.C ((G.degree r : ℤ) - 1) * Polynomial.X) =
          Polynomial.C (1 + Polynomial.C (G.degree r : ℤ) * Polynomial.X) -
            Polynomial.C (Polynomial.X : Polynomial ℤ) := by
      simp only [map_sub, map_add, map_one, map_mul, Polynomial.C_eq_natCast]; ring
    rw [hlin]; ring
  rw [hmatch, hunmatch]; ring

end RootedPolys

/-! ### 3. Child-Sector Decomposition and Coefficient Nonnegativity -/

section ChildDecomposition

private def GenPolyNonneg (P : Polynomial (Polynomial ℤ)) : Prop :=
  ∀ d₁ d₂ : ℕ, 0 ≤ (P.coeff d₁).coeff d₂

private lemma genPolyNonneg_add {P Q : Polynomial (Polynomial ℤ)} (hP : GenPolyNonneg P)
    (hQ : GenPolyNonneg Q) : GenPolyNonneg (P + Q) := fun d₁ d₂ ↦ by
  rw [Polynomial.coeff_add, Polynomial.coeff_add]; exact add_nonneg (hP d₁ d₂) (hQ d₁ d₂)

private lemma genPolyNonneg_mul {P Q : Polynomial (Polynomial ℤ)} (hP : GenPolyNonneg P)
    (hQ : GenPolyNonneg Q) : GenPolyNonneg (P * Q) := fun d₁ d₂ ↦ by
  rw [Polynomial.coeff_mul, Polynomial.finsetSum_coeff]
  refine Finset.sum_nonneg fun ij _ ↦ ?_
  rw [Polynomial.coeff_mul]
  exact Finset.sum_nonneg fun kl _ ↦ mul_nonneg (hP ij.1 kl.1) (hQ ij.2 kl.2)

private lemma genPolyNonneg_sum {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial (Polynomial ℤ)) (hf : ∀ i ∈ s, GenPolyNonneg (f i)) :
    GenPolyNonneg (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => intro d₁ d₂; simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact genPolyNonneg_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma genPolyNonneg_prod {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial (Polynomial ℤ)) (hf : ∀ i ∈ s, GenPolyNonneg (f i)) :
    GenPolyNonneg (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    intro d₁ d₂
    rcases d₁ with _ | d₁ <;> rcases d₂ with _ | d₂ <;> simp [Polynomial.coeff_one]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact genPolyNonneg_mul (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma genPolyNonneg_C_X : GenPolyNonneg (Polynomial.C (Polynomial.X : Polynomial ℤ)) :=
  fun d₁ d₂ ↦ by
    rcases d₁ with _ | d₁
    · simp only [Polynomial.coeff_C_zero, Polynomial.coeff_X]; split_ifs <;> norm_num
    · simp

private lemma genPolyNonneg_C_X_mul_X :
    GenPolyNonneg (Polynomial.C (Polynomial.X : Polynomial ℤ) * Polynomial.X) := by
  refine genPolyNonneg_mul genPolyNonneg_C_X fun d₁ d₂ ↦ ?_
  rw [Polynomial.coeff_X]
  split_ifs
  · rw [Polynomial.coeff_one]; split_ifs <;> norm_num
  · simp

private lemma matchingFinsets_subset_sector_of_notMem {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (r : V)
    {M : Finset (Sym2 V)} (hM : M ∈ T.matchingFinsets) (hr : r ∉ M.biUnion Sym2.toFinset)
    {e : Sym2 V} (he : e ∈ M) :
    ∃! c, hT.IsChild r r c ∧ ∀ v ∈ e, v ∈ hT.sector r c := by
  have hMset := (T.mem_matchingFinsets M).mp hM
  induction e using Sym2.ind with | _ u v =>
  have hadj : T.Adj u v := hMset.1 he
  have hur : u ≠ r := fun h ↦ hr (Finset.mem_biUnion.mpr ⟨s(u, v), he, by simp [h]⟩)
  have hvr : v ≠ r := fun h ↦ hr (Finset.mem_biUnion.mpr ⟨s(u, v), he, by simp [h]⟩)
  obtain ⟨c, ⟨hrc, huc⟩, huniq⟩ := (hT.mem_sector_ne_iff_existsUnique_child (o := r) (u := r)
    (v := u)).mp ⟨hT.isAncestor_root r u, hur⟩
  refine ⟨c, ⟨hrc, fun x hx ↦ ?_⟩, fun c' ⟨hrc', hmem'⟩ ↦ huniq c' ⟨hrc', hmem' u (by simp)⟩⟩
  rcases Sym2.mem_iff.mp hx with rfl | rfl
  · exact huc
  · exact mem_sector_of_adj hT hrc huc hadj hvr

private def sectorSubEmb {V : Type*} (s : Set V) : s ↪ V :=
  ⟨Subtype.val, Subtype.val_injective⟩

private lemma sectorSubEmb_apply {V : Type*} (s : Set V) (x : s) :
    sectorSubEmb s x = x.val := rfl

private noncomputable def sectorUnmatchedToFun {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (r : V)
    (M : {M : T.matchingFinsets // r ∉ M.val.biUnion Sym2.toFinset})
    (c : hT.childrenFinset r r) :
    (T.induce (hT.sectorFinset r c.val : Set V)).matchingFinsets :=
  ⟨M.val.val.preimage (sectorSubEmb (hT.sectorFinset r c.val : Set V)).sym2Map
      (sectorSubEmb (hT.sectorFinset r c.val : Set V)).sym2Map.injective.injOn, by
    rw [mem_matchingFinsets, isMatchingSet_iff]
    have hM := (T.mem_matchingFinsets M.val.val).mp M.val.property
    let emb := (sectorSubEmb (hT.sectorFinset r c.val : Set V)).sym2Map
    refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne ↦ ?_⟩
    · rw [Finset.mem_coe, Finset.mem_preimage] at he
      induction e using Sym2.ind with | _ a b => exact hM.1 he
    · rw [Finset.mem_coe, Finset.mem_preimage] at he₁ he₂
      have hdisj := hM.2 he₁ he₂ (fun h ↦ hne (emb.injective h))
      dsimp only at hdisj
      rw [Set.disjoint_left] at hdisj ⊢
      intro x hx₁ hx₂
      exact hdisj (Sym2.mem_map.mpr ⟨x, hx₁, rfl⟩) (Sym2.mem_map.mpr ⟨x, hx₂, rfl⟩)⟩

private noncomputable def sectorUnmatchedInvFun {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (r : V)
    (f : (c : hT.childrenFinset r r) →
      (T.induce (hT.sectorFinset r c.val : Set V)).matchingFinsets) :
    {M : T.matchingFinsets // r ∉ M.val.biUnion Sym2.toFinset} :=
  ⟨⟨(hT.childrenFinset r r).attach.biUnion fun c ↦
      (f c).val.map (sectorSubEmb (hT.sectorFinset r c.val : Set V)).sym2Map, by
    classical
    rw [mem_matchingFinsets, isMatchingSet_iff]
    refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne ↦ ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_biUnion, Finset.mem_attach, true_and,
        Finset.mem_map] at he
      obtain ⟨c, e', he', rfl⟩ := he
      have hf := ((T.induce (hT.sectorFinset r c.val : Set V)).mem_matchingFinsets (f c).val).mp
        (f c).property
      induction e' using Sym2.ind with | _ a b => exact hf.1 he'
    · simp only [Finset.mem_coe, Finset.mem_biUnion, Finset.mem_attach, true_and,
        Finset.mem_map] at he₁ he₂
      obtain ⟨c₁, e₁', he₁', rfl⟩ := he₁
      obtain ⟨c₂, e₂', he₂', rfl⟩ := he₂
      by_cases hc : c₁ = c₂
      · subst hc
        have hf := ((T.induce (hT.sectorFinset r c₁.val : Set V)).mem_matchingFinsets (f c₁).val).mp
          (f c₁).property
        have hdisj := hf.2 he₁' he₂' (fun h ↦ hne (congrArg _ h))
        dsimp only at hdisj
        rw [Set.disjoint_left] at hdisj ⊢
        rintro x hx₁ hx₂
        obtain ⟨a, ha, rfl⟩ := Sym2.mem_map.mp hx₁
        obtain ⟨b, hb, hab⟩ := Sym2.mem_map.mp hx₂
        exact hdisj ha (Subtype.ext hab ▸ hb)
      · rw [Set.disjoint_left]
        rintro x hx₁ hx₂
        obtain ⟨a, _, rfl⟩ := Sym2.mem_map.mp hx₁
        obtain ⟨b, _, hab⟩ := Sym2.mem_map.mp hx₂
        rw [sectorSubEmb_apply, sectorSubEmb_apply] at hab
        have h1 := (hT.mem_childrenFinset_iff).mp c₁.property
        have h2 := (hT.mem_childrenFinset_iff).mp c₂.property
        exact Set.disjoint_left.mp (hT.disjoint_sector_of_isChild_ne h1 h2
          (fun h ↦ hc (Subtype.ext h)))
          ((hT.mem_sectorFinset_iff).mp a.property) (hab ▸
              (hT.mem_sectorFinset_iff).mp b.property)⟩,
  fun hre ↦ by
    obtain ⟨e, he, hre⟩ := Finset.mem_biUnion.mp hre
    simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Finset.mem_map] at he
    obtain ⟨c, e', _, heeq⟩ := he
    rw [← heeq, Sym2.mem_toFinset, Function.Embedding.sym2Map_apply, Sym2.mem_map] at hre
    obtain ⟨a, _, ha⟩ := hre
    rw [sectorSubEmb_apply] at ha
    have har : r ∈ hT.sectorFinset r c.val := by simpa [ha] using a.property
    exact hT.notMem_sector_of_isChild ((hT.mem_childrenFinset_iff).mp c.property)
      ((hT.mem_sectorFinset_iff (o := r)).mp har)⟩

private noncomputable def sectorUnmatchedEquiv {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (r : V) :
    {M : T.matchingFinsets // r ∉ M.val.biUnion Sym2.toFinset} ≃
      ((c : hT.childrenFinset r r) →
        (T.induce (hT.sectorFinset r c.val : Set V)).matchingFinsets) where
  toFun := sectorUnmatchedToFun hT r
  invFun := sectorUnmatchedInvFun hT r
  left_inv M := by
    classical
    ext e
    dsimp only [sectorUnmatchedToFun, sectorUnmatchedInvFun]
    simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Finset.mem_map,
      Finset.mem_preimage]
    constructor
    · rintro ⟨c, e', he', rfl⟩; exact he'
    · intro he
      obtain ⟨c, ⟨hrc, hsec⟩, -⟩ :=
        matchingFinsets_subset_sector_of_notMem hT r M.val.property M.property he
      induction e using Sym2.ind with | _ a b =>
      refine ⟨⟨c, (hT.mem_childrenFinset_iff).mpr hrc⟩,
        s(⟨a, (hT.mem_sectorFinset_iff).mpr (hsec a (by simp))⟩,
          ⟨b, (hT.mem_sectorFinset_iff).mpr (hsec b (by simp))⟩),
        he, rfl⟩
  right_inv f := by
    classical
    funext c; ext e
    dsimp only [sectorUnmatchedToFun, sectorUnmatchedInvFun]
    simp only [Finset.mem_preimage, Finset.mem_biUnion, Finset.mem_attach, true_and,
      Finset.mem_map]
    constructor
    · rintro ⟨c', e', he', heq⟩
      by_cases hc : c' = c
      · subst hc
        exact (sectorSubEmb (hT.sectorFinset r c'.val : Set V)).sym2Map.injective heq ▸ he'
      · exfalso
        induction e' using Sym2.ind with | _ a b =>
        have ha : a.val ∈ (sectorSubEmb (hT.sectorFinset r c.val : Set V)).sym2Map e := by
          rw [← heq, Function.Embedding.sym2Map_apply, Sym2.mem_map]
          exact ⟨a, by simp, rfl⟩
        rw [Function.Embedding.sym2Map_apply, Sym2.mem_map] at ha
        obtain ⟨a', _, ha'⟩ := ha
        rw [sectorSubEmb_apply] at ha'
        exact Set.disjoint_left.mp (hT.disjoint_sector_of_isChild_ne
          ((hT.mem_childrenFinset_iff).mp c'.property) ((hT.mem_childrenFinset_iff).mp c.property)
          (fun h ↦ hc (Subtype.ext h)))
          ((hT.mem_sectorFinset_iff).mp a.property) (ha' ▸ (hT.mem_sectorFinset_iff).mp a'.property)
    · intro he; exact ⟨c, e, he, rfl⟩

private lemma sectorUnmatchedEquiv_symm_val {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (r : V)
    (f : (c : hT.childrenFinset r r) →
      (T.induce (hT.sectorFinset r c.val : Set V)).matchingFinsets) :
    ((sectorUnmatchedEquiv hT r).symm f).val.val =
      (hT.childrenFinset r r).attach.biUnion fun c ↦
        (f c).val.map (sectorSubEmb (hT.sectorFinset r c.val : Set V)).sym2Map :=
  rfl

private lemma card_sectorUnmatchedEquiv_symm {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (r : V)
    (f : (c : hT.childrenFinset r r) →
      (T.induce (hT.sectorFinset r c.val : Set V)).matchingFinsets) :
    ((sectorUnmatchedEquiv hT r).symm f).val.val.card =
        ∑ c : hT.childrenFinset r r, (f c).val.card := by
  classical
  rw [sectorUnmatchedEquiv_symm_val, Finset.card_biUnion]
  · simp
  · intro c₁ _ c₂ _ hc
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    rw [Finset.mem_map] at he₁ he₂
    obtain ⟨e₁, _, rfl⟩ := he₁
    obtain ⟨e₂, _, heq⟩ := he₂
    induction e₁ using Sym2.ind with | _ a b =>
    have ha : a.val ∈ (sectorSubEmb (hT.sectorFinset r c₂.val : Set V)).sym2Map e₂ := by
      rw [heq, Function.Embedding.sym2Map_apply, Sym2.mem_map]
      exact ⟨a, by simp, rfl⟩
    rw [Function.Embedding.sym2Map_apply, Sym2.mem_map] at ha
    obtain ⟨a', _, ha'⟩ := ha
    rw [sectorSubEmb_apply] at ha'
    exact Set.disjoint_left.mp (hT.disjoint_sector_of_isChild_ne
      ((hT.mem_childrenFinset_iff).mp c₁.property) ((hT.mem_childrenFinset_iff).mp c₂.property)
      (fun h ↦ hc (Subtype.ext h)))
      ((hT.mem_sectorFinset_iff).mp a.property) (ha' ▸ (hT.mem_sectorFinset_iff).mp a'.property)

private lemma mem_biUnion_sectorUnmatchedEquiv_symm {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (r : V)
    (f : (c : hT.childrenFinset r r) →
      (T.induce (hT.sectorFinset r c.val : Set V)).matchingFinsets)
    {c : hT.childrenFinset r r} {v : (hT.sectorFinset r c.val : Set V)} :
    v.val ∈ ((sectorUnmatchedEquiv hT r).symm f).val.val.biUnion Sym2.toFinset ↔
      v ∈ (f c).val.biUnion Sym2.toFinset := by
  classical
  rw [sectorUnmatchedEquiv_symm_val]
  simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Finset.mem_map,
    Sym2.mem_toFinset, Function.Embedding.sym2Map_apply]
  constructor
  · rintro ⟨_, ⟨c', e', he', rfl⟩, hv⟩
    obtain ⟨a, ha, ha_eq⟩ := Sym2.mem_map.mp hv
    have hc : c' = c := Subtype.ext (by
      by_contra hne
      exact Set.disjoint_left.mp (hT.disjoint_sector_of_isChild_ne
        ((hT.mem_childrenFinset_iff).mp c'.property)
            ((hT.mem_childrenFinset_iff).mp c.property) hne)
        ((hT.mem_sectorFinset_iff).mp a.property)
        (by rw [sectorSubEmb_apply] at ha_eq; exact ha_eq ▸
            (hT.mem_sectorFinset_iff).mp v.property))
    subst hc
    exact ⟨e', he', Subtype.ext ha_eq ▸ ha⟩
  · rintro ⟨e, he, hv⟩
    exact ⟨e.map Subtype.val, ⟨c, e, he, rfl⟩,
      Sym2.mem_map.mpr ⟨v, hv, rfl⟩⟩

private noncomputable def childOf {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (r v : V) (hv : v ≠ r) :
    hT.childrenFinset r r :=
  let h := (hT.mem_sector_ne_iff_existsUnique_child (o := r) (u := r) (v := v)).mp
    ⟨hT.isAncestor_root r v, hv⟩
  ⟨Classical.choose h, (hT.mem_childrenFinset_iff).mpr (Classical.choose_spec h).1.1⟩

private lemma childOf_isChild {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (r v : V) (hv : v ≠ r) :
    hT.IsChild r r (childOf hT r v hv).val :=
  (hT.mem_childrenFinset_iff).mp (childOf hT r v hv).property

private lemma mem_sectorFinset_childOf {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (r v : V) (hv : v ≠ r) :
    v ∈ hT.sectorFinset r (childOf hT r v hv).val :=
  let h := (hT.mem_sector_ne_iff_existsUnique_child (o := r) (u := r) (v := v)).mp
    ⟨hT.isAncestor_root r v, hv⟩
  (hT.mem_sectorFinset_iff (o := r)).mpr (Classical.choose_spec h).1.2

private lemma childOf_eq_of_mem {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (r v : V) (hv : v ≠ r)
    {c : hT.childrenFinset r r} (hvc : v ∈ hT.sectorFinset r c.val) :
    childOf hT r v hv = c := by
  let h := (hT.mem_sector_ne_iff_existsUnique_child (o := r) (u := r) (v := v)).mp
    ⟨hT.isAncestor_root r v, hv⟩
  exact Subtype.ext ((Classical.choose_spec h).2 c.val
    ⟨(hT.mem_childrenFinset_iff).mp c.property, (hT.mem_sectorFinset_iff (o := r)).mp hvc⟩).symm

private lemma prod_sdiff_sectorUnmatchedEquiv_symm {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (r : V)
    (f : (c : hT.childrenFinset r r) →
      (T.induce (hT.sectorFinset r c.val : Set V)).matchingFinsets) :
    (∏ v ∈ (Finset.univ \
        ((sectorUnmatchedEquiv hT r).symm f).val.val.biUnion Sym2.toFinset).erase r,
        Polynomial.C (1 + Polynomial.C ((T.degree v : ℤ) - 1) * Polynomial.X)) =
      ∏ c : hT.childrenFinset r r,
        ∏ v ∈ Finset.univ \ (f c).val.biUnion Sym2.toFinset,
          Polynomial.C (1 + Polynomial.C (if v.val = c.val then
            ((T.induce (hT.sectorFinset r c.val : Set V)).degree v : ℤ)
            else ((T.induce (hT.sectorFinset r c.val : Set V)).degree v : ℤ) - 1) *
              Polynomial.X) := by
  classical
  symm
  rw [Finset.prod_sigma']
  symm
  refine Finset.prod_bij
    (fun v hv ↦
      ⟨childOf hT r v (Finset.mem_erase.mp hv).1,
        ⟨v, mem_sectorFinset_childOf hT r v (Finset.mem_erase.mp hv).1⟩⟩)
    (fun v hv ↦ by
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_sdiff, true_and]
      have hv1 := Finset.mem_sdiff.mp (Finset.mem_erase.mp hv).2
      intro hmem
      exact hv1.2 ((mem_biUnion_sectorUnmatchedEquiv_symm hT r f).mpr hmem))
    (fun _ _ _ _ h ↦ by
      exact congrArg
        (fun p : Σ c : hT.childrenFinset r r, (hT.sectorFinset r c.val : Set V) ↦ p.2.val) h)
    (fun p hp ↦ by
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_sdiff, true_and] at hp
      have hne : p.2.val ≠ r := fun h ↦ by
        have hrp : r ∈ hT.sectorFinset r p.1.val := by simpa [h] using p.2.property
        exact hT.notMem_sector_of_isChild ((hT.mem_childrenFinset_iff).mp p.1.property)
          ((hT.mem_sectorFinset_iff (o := r)).mp hrp)
      refine ⟨p.2.val, Finset.mem_erase.mpr ⟨hne, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
        fun hmem ↦ hp ((mem_biUnion_sectorUnmatchedEquiv_symm hT r f).mp hmem)⟩⟩, ?_⟩
      have hceq := childOf_eq_of_mem hT r p.2.val hne p.2.property
      rw [Sigma.ext_iff]
      refine ⟨hceq, ?_⟩
      rcases p with ⟨c0, ⟨x0, hx0⟩⟩
      dsimp only at hceq ⊢
      refine (Subtype.heq_iff_coe_eq (fun y ↦ ?_)).mpr rfl
      simp only [SetLike.mem_coe] at *
      rw [hceq])
    (fun v hv ↦ by
      dsimp only
      set c := childOf hT r v (Finset.mem_erase.mp hv).1
      have hrc := childOf_isChild hT r v (Finset.mem_erase.mp hv).1
      by_cases hvc : v = c.val
      · rw [ite_eq_left hvc]
        have hdeg := degree_induce_sectorFinset_root hT hrc
        have hvc' : (⟨v, mem_sectorFinset_childOf hT r v (Finset.mem_erase.mp hv).1⟩ :
            (hT.sectorFinset r c.val : Set V)) = ⟨c.val, hT.self_mem_sectorFinset r c.val⟩ :=
          Subtype.ext hvc
        have hdv : T.degree v = T.degree c.val := by rw [hvc]
        rw [hvc', hdv, ← hdeg]; simp [c]
      · rw [ite_eq_right hvc, degree_induce_sectorFinset_ne hT hrc
          ⟨v, mem_sectorFinset_childOf hT r v (Finset.mem_erase.mp hv).1⟩ hvc])

/-- Multiplicative child-sector decomposition of `SimpleGraph.rootedTreeFPoly` on any tree:
$F(T, r) = \prod_{c \in \mathrm{ch}(r)} S(T_c, c)$. -/
theorem IsTree.rootedTreeFPoly_eq_prod {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (r : V) :
    T.rootedTreeFPoly r =
      ∏ c ∈ hT.childrenFinset r r,
        (T.induce (hT.sectorFinset r c : Set V)).rootedTreeSPoly
          ⟨c, hT.self_mem_sectorFinset r c⟩ := by
  classical
  rw [rootedTreeFPoly_def, ← Finset.prod_coe_sort (hT.childrenFinset r r)]
  simp_rw [rootedTreeSPoly_def, ← Finset.sum_coe_sort (T.induce _).matchingFinsets]
  rw [Fintype.prod_sum, ← Finset.sum_coe_sort
    (T.matchingFinsets.filter (fun M ↦ r ∉ M.biUnion Sym2.toFinset))]
  let eSub : {M : T.matchingFinsets // r ∉ M.val.biUnion Sym2.toFinset} ≃
      ↑(T.matchingFinsets.filter (fun M ↦ r ∉ M.biUnion Sym2.toFinset)) :=
    ⟨fun x ↦ ⟨x.val.val, Finset.mem_filter.mpr ⟨x.val.property, x.property⟩⟩,
     fun x ↦ ⟨⟨x.val, (Finset.mem_filter.mp x.property).1⟩, (Finset.mem_filter.mp x.property).2⟩,
     fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hsum := Equiv.sum_comp eSub
    (fun x : ↑(T.matchingFinsets.filter (fun M ↦ r ∉ M.biUnion Sym2.toFinset)) ↦
      (Polynomial.C (Polynomial.X : Polynomial ℤ) * (Polynomial.X - 1)) ^ x.val.card *
        ∏ v ∈ (Finset.univ \ x.val.biUnion Sym2.toFinset).erase r,
          Polynomial.C (1 + Polynomial.C ((T.degree v : ℤ) - 1) * Polynomial.X))
  rw [← hsum, ← Equiv.sum_comp (sectorUnmatchedEquiv hT r).symm]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  change (Polynomial.C (Polynomial.X : Polynomial ℤ) * (Polynomial.X - 1)) ^
      ((sectorUnmatchedEquiv hT r).symm f).val.val.card *
      ∏ v ∈ (Finset.univ \
          ((sectorUnmatchedEquiv hT r).symm f).val.val.biUnion Sym2.toFinset).erase r,
        Polynomial.C (1 + Polynomial.C ((T.degree v : ℤ) - 1) * Polynomial.X) = _
  rw [card_sectorUnmatchedEquiv_symm, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    prod_sdiff_sectorUnmatchedEquiv_symm]
  congr 1
  refine Finset.prod_congr rfl fun c _ ↦ Finset.prod_congr rfl fun v _ ↦ ?_
  by_cases hvc : v.val = c.val
  · rw [ite_eq_left hvc, ite_eq_left (Subtype.ext hvc)]
  · rw [ite_eq_right hvc, ite_eq_right (fun h ↦ hvc (congrArg Subtype.val h))]

/-- Recursive dynamic programming polynomial $G(T, r) \in (\mathbb{Z}[t])[y]$ satisfying
$S(T, r) = F(T, r) + t y \, G(T, r)$. -/
noncomputable def IsTree.rootedTreeGPoly {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (r : V) :
    Polynomial (Polynomial ℤ) :=
  ∑ c ∈ (hT.childrenFinset r r).attach,
    let Tc := T.induce (hT.sectorFinset r c.val : Set V)
    let hTc : Tc.IsTree := hT.isTree_induce_sectorFinset r c.val
    let c0 : (hT.sectorFinset r c.val : Set V) := ⟨c.val, hT.self_mem_sectorFinset r c.val⟩
    (Tc.rootedTreeFPoly c0 + Polynomial.C (Polynomial.X : Polynomial ℤ) * hTc.rootedTreeGPoly c0) *
      ∏ c' ∈ (hT.childrenFinset r r).erase c.val,
        (T.induce (hT.sectorFinset r c' : Set V)).rootedTreeSPoly
          ⟨c', hT.self_mem_sectorFinset r c'⟩
termination_by Fintype.card V
decreasing_by
  exact hT.card_sectorFinset_lt (hT.mem_childrenFinset_iff.mp c.property)

/-- Recursive unfolding of `SimpleGraph.IsTree.rootedTreeGPoly`. -/
theorem IsTree.rootedTreeGPoly_def {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (r : V) :
    hT.rootedTreeGPoly r =
      ∑ c ∈ (hT.childrenFinset r r).attach,
        let Tc := T.induce (hT.sectorFinset r c.val : Set V)
        let hTc : Tc.IsTree := hT.isTree_induce_sectorFinset r c.val
        let c0 : (hT.sectorFinset r c.val : Set V) := ⟨c.val, hT.self_mem_sectorFinset r c.val⟩
        (Tc.rootedTreeFPoly c0 +
            Polynomial.C (Polynomial.X : Polynomial ℤ) * hTc.rootedTreeGPoly c0) *
          ∏ c' ∈ (hT.childrenFinset r r).erase c.val,
            (T.induce (hT.sectorFinset r c' : Set V)).rootedTreeSPoly
              ⟨c', hT.self_mem_sectorFinset r c'⟩ := by
  conv_lhs => rw [IsTree.rootedTreeGPoly]

/-- On a subsingleton vertex type, `hT.rootedTreeGPoly r = 0`. -/
@[simp]
theorem IsTree.rootedTreeGPoly_subsingleton {V : Type*} [Fintype V] [DecidableEq V] [Subsingleton V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (r : V) :
    hT.rootedTreeGPoly r = 0 := by
  rw [IsTree.rootedTreeGPoly_def]
  have hem : ∀ c, c ∉ hT.childrenFinset r r := fun c hc ↦
    ((hT.mem_childrenFinset_iff).mp hc).ne (Subsingleton.elim r c)
  exact Finset.sum_eq_zero fun x _ ↦ absurd x.property (hem x.val)

private noncomputable def sectorAvoidChildEquiv {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (r : V)
    (c : hT.childrenFinset r r) :
    {M : T.matchingFinsets // r ∉ M.val.biUnion Sym2.toFinset ∧
        c.val ∉ M.val.biUnion Sym2.toFinset} ≃
      ({M : (T.induce (hT.sectorFinset r c.val : Set V)).matchingFinsets //
          ⟨c.val, hT.self_mem_sectorFinset r c.val⟩ ∉ M.val.biUnion Sym2.toFinset} ×
        ((c' : (hT.childrenFinset r r).erase c.val) →
          (T.induce (hT.sectorFinset r c'.val : Set V)).matchingFinsets)) where
  toFun M :=
    let f := sectorUnmatchedEquiv hT r ⟨M.val, M.property.1⟩
    ⟨⟨f c, fun hmem ↦ M.property.2 <| by
      have hmem' := (mem_biUnion_sectorUnmatchedEquiv_symm hT r f (c := c)
        (v := ⟨c.val, hT.self_mem_sectorFinset r c.val⟩)).mpr hmem
      have hinv : (sectorUnmatchedEquiv hT r).symm f = ⟨M.val, M.property.1⟩ :=
        (sectorUnmatchedEquiv hT r).left_inv ⟨M.val, M.property.1⟩
      change c.val ∈ ((sectorUnmatchedEquiv hT r).symm f).val.val.biUnion Sym2.toFinset at hmem'
      rw [hinv] at hmem'
      exact hmem'⟩,
      fun c' ↦ f ⟨c'.val, Finset.mem_of_mem_erase c'.property⟩⟩
  invFun p :=
    let g : (c' : hT.childrenFinset r r) →
        (T.induce (hT.sectorFinset r c'.val : Set V)).matchingFinsets :=
      fun c' ↦ if h : c' = c then h ▸ p.1.val else p.2 ⟨c'.val, Finset.mem_erase.mpr
        ⟨fun h' ↦ h (Subtype.ext h'), c'.property⟩⟩
    ⟨((sectorUnmatchedEquiv hT r).symm g).val,
      ((sectorUnmatchedEquiv hT r).symm g).property,
      fun hmem ↦ p.1.property (by
        have h := (mem_biUnion_sectorUnmatchedEquiv_symm hT r g (c := c)
          (v := ⟨c.val, hT.self_mem_sectorFinset r c.val⟩)).mp hmem
        have hg : g c = p.1.val := dite_eq_left rfl
        rwa [hg] at h)⟩
  left_inv M := Subtype.ext <| by
    have hinv := congrArg (fun x ↦ x.val)
        ((sectorUnmatchedEquiv hT r).left_inv ⟨M.val, M.property.1⟩)
    refine Eq.trans (congrArg (fun fn ↦ ((sectorUnmatchedEquiv hT r).symm fn).val)
      (funext fun c' ↦ ?_)) hinv
    by_cases h : c' = c
    · subst h; exact dite_eq_left rfl
    · exact dite_eq_right h
  right_inv p := by
    let g : (c' : hT.childrenFinset r r) →
        (T.induce (hT.sectorFinset r c'.val : Set V)).matchingFinsets :=
      fun c' ↦ if h : c' = c then h ▸ p.1.val else p.2 ⟨c'.val, Finset.mem_erase.mpr
        ⟨fun h' ↦ h (Subtype.ext h'), c'.property⟩⟩
    refine Prod.ext (Subtype.ext ?_) (funext fun c' ↦ ?_)
    · have hr := congrFun ((sectorUnmatchedEquiv hT r).right_inv g) c
      exact hr.trans (dite_eq_left rfl)
    · have hr := congrFun ((sectorUnmatchedEquiv hT r).right_inv g)
        ⟨c'.val, Finset.mem_of_mem_erase c'.property⟩
      have hne : (⟨c'.val, Finset.mem_of_mem_erase c'.property⟩ : hT.childrenFinset r r) ≠ c :=
        fun h ↦ (Finset.ne_of_mem_erase c'.property) (congrArg Subtype.val h)
      exact hr.trans (dite_eq_right hne)

private def eraseChildEquiv {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) (r : V) (c : hT.childrenFinset r r) :
    ↥((hT.childrenFinset r r).erase c.val) ≃
      ↑(Finset.univ.erase c : Finset ↥(hT.childrenFinset r r)) where
  toFun c' := ⟨⟨c'.val, Finset.mem_of_mem_erase c'.property⟩,
    Finset.mem_erase.mpr
      ⟨fun h ↦ Finset.ne_of_mem_erase c'.property (congrArg Subtype.val h), Finset.mem_univ _⟩⟩
  invFun c' := ⟨c'.val.val, Finset.mem_erase.mpr
    ⟨fun h ↦ (Finset.ne_of_mem_erase c'.property) (Subtype.ext h), c'.val.property⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (Subtype.ext rfl)

private lemma sum_matchedRoot_eq {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (r : V) :
    ∑ M ∈ T.matchingFinsets.filter (fun M ↦ r ∈ M.biUnion Sym2.toFinset),
        (Polynomial.C (Polynomial.X : Polynomial ℤ) * (Polynomial.X - 1)) ^ M.card *
          ∏ v ∈ Finset.univ \ M.biUnion Sym2.toFinset,
            Polynomial.C (1 + Polynomial.C (if v = r then (T.degree v : ℤ)
              else (T.degree v : ℤ) - 1) * Polynomial.X) =
      ∑ c ∈ hT.childrenFinset r r,
        (Polynomial.C (Polynomial.X : Polynomial ℤ) * (Polynomial.X - 1)) *
          (T.induce (hT.sectorFinset r c : Set V)).rootedTreeFPoly
            ⟨c, hT.self_mem_sectorFinset r c⟩ *
          ∏ c' ∈ (hT.childrenFinset r r).erase c,
            (T.induce (hT.sectorFinset r c' : Set V)).rootedTreeSPoly
              ⟨c', hT.self_mem_sectorFinset r c'⟩ := by
  classical
  have hex_edge : ∀ M ∈ T.matchingFinsets.filter (fun M ↦ r ∈ M.biUnion Sym2.toFinset),
      ∃! c ∈ hT.childrenFinset r r, s(r, c) ∈ M := fun M hM ↦ by
    rw [Finset.mem_filter, mem_matchingFinsets] at hM
    obtain ⟨e, heM, hre⟩ := Finset.mem_biUnion.mp hM.2
    induction e using Sym2.ind with | _ a b =>
    have hadj : T.Adj a b := hM.1.1 heM
    have hrc : ∃ c, T.Adj r c ∧ s(r, c) ∈ M := by
      rcases Sym2.mem_iff.mp (Sym2.mem_toFinset.mp hre) with rfl | rfl
      · exact ⟨b, hadj, heM⟩
      · exact ⟨a, hadj.symm, by rwa [Sym2.eq_swap]⟩
    obtain ⟨c, hrc_adj, hrc_mem⟩ := hrc
    have hc_ch : c ∈ hT.childrenFinset r r := by
      rw [hT.childrenFinset_root_eq_neighborFinset, mem_neighborFinset]; exact hrc_adj
    refine ⟨c, ⟨hc_ch, hrc_mem⟩, fun c' ⟨_, hc'_mem⟩ ↦ ?_⟩
    by_contra hne
    have hdisj := hM.1.2 hc'_mem hrc_mem (by
      intro h
      rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hne h2
      · exact hrc_adj.ne h1)
    dsimp only at hdisj
    have hr1 : r ∈ (s(r, c') : Set V) := by simp
    exact Set.disjoint_left.mp hdisj hr1 (by simp)
  have heq1 :
      ∑ M ∈ T.matchingFinsets.filter (fun M ↦ r ∈ M.biUnion Sym2.toFinset),
          (Polynomial.C (Polynomial.X : Polynomial ℤ) * (Polynomial.X - 1)) ^ M.card *
            ∏ v ∈ Finset.univ \ M.biUnion Sym2.toFinset,
              Polynomial.C (1 + Polynomial.C (if v = r then (T.degree v : ℤ)
                else (T.degree v : ℤ) - 1) * Polynomial.X) =
        ∑ c ∈ hT.childrenFinset r r,
          ∑ M ∈ T.matchingFinsets.filter (fun M ↦ s(r, c) ∈ M),
            (Polynomial.C (Polynomial.X : Polynomial ℤ) * (Polynomial.X - 1)) ^ M.card *
              ∏ v ∈ Finset.univ \ M.biUnion Sym2.toFinset,
                Polynomial.C (1 + Polynomial.C ((T.degree v : ℤ) - 1) * Polynomial.X) := by
    have hbij_biUnion :
        T.matchingFinsets.filter (fun M ↦ r ∈ M.biUnion Sym2.toFinset) =
          (hT.childrenFinset r r).biUnion
            (fun c ↦ T.matchingFinsets.filter (fun M ↦ s(r, c) ∈ M)) := by
      ext M
      simp only [Finset.mem_filter, Finset.mem_biUnion]
      constructor
      · intro hM
        obtain ⟨c, ⟨hc, hmem⟩, -⟩ :=
          hex_edge M (Finset.mem_filter.mpr ⟨hM.1, Finset.mem_biUnion.mpr hM.2⟩)
        exact ⟨c, hc, hM.1, hmem⟩
      · rintro ⟨c, _, hM, hmem⟩
        exact ⟨hM, ⟨s(r, c), hmem, by simp⟩⟩
    rw [hbij_biUnion, Finset.sum_biUnion (fun c₁ hc₁ c₂ hc₂ hne ↦ by
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro M h₁ h₂
      rw [Finset.mem_filter] at h₁ h₂
      obtain ⟨_, _, huniq⟩ := hex_edge M (Finset.mem_filter.mpr ⟨h₁.1, Finset.mem_biUnion.mpr
        ⟨s(r, c₁), h₁.2, by simp⟩⟩)
      exact hne ((huniq c₁ ⟨hc₁, h₁.2⟩).trans (huniq c₂ ⟨hc₂, h₂.2⟩).symm))]
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun M hM ↦ congrArg _ <|
      Finset.prod_congr rfl fun v hv ↦ by
        rw [Finset.mem_filter] at hM; rw [Finset.mem_sdiff] at hv
        have hr_mem : r ∈ M.biUnion Sym2.toFinset :=
          Finset.mem_biUnion.mpr ⟨s(r, c), hM.2, by simp⟩
        rw [ite_eq_right (fun (h : v = r) ↦ hv.2 (h ▸ hr_mem))]
  rw [heq1]
  simp_rw [← Finset.sum_coe_sort (hT.childrenFinset r r)]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hrc : hT.IsChild r r c.val := (hT.mem_childrenFinset_iff).mp c.property
  have hbij :
      (∑ M ∈ T.matchingFinsets.filter (fun M ↦ s(r, c.val) ∈ M),
          (Polynomial.C (Polynomial.X : Polynomial ℤ) * (Polynomial.X - 1)) ^ M.card *
            ∏ v ∈ Finset.univ \ M.biUnion Sym2.toFinset,
              Polynomial.C (1 + Polynomial.C ((T.degree v : ℤ) - 1) * Polynomial.X)) =
        ∑ M ∈ T.matchingFinsets.filter (fun M ↦ r ∉ M.biUnion Sym2.toFinset ∧
            c.val ∉ M.biUnion Sym2.toFinset),
          (Polynomial.C (Polynomial.X : Polynomial ℤ) * (Polynomial.X - 1)) *
            ((Polynomial.C (Polynomial.X : Polynomial ℤ) * (Polynomial.X - 1)) ^ M.card *
              ∏ v ∈ (Finset.univ \ M.biUnion Sym2.toFinset).erase r |>.erase c.val,
                Polynomial.C (1 + Polynomial.C ((T.degree v : ℤ) - 1) * Polynomial.X)) := by
    refine Finset.sum_bij (fun M _ ↦ M.erase s(r, c.val)) (fun M hM ↦ ?_)
      (fun M₁ hM₁ M₂ hM₂ h ↦ by
        rw [Finset.mem_filter] at hM₁ hM₂
        rw [← Finset.insert_erase hM₁.2, ← Finset.insert_erase hM₂.2, h])
      (fun M' hM' ↦ ?_) (fun M hM ↦ ?_)
    · rw [Finset.mem_filter] at hM
      have hMset := (T.mem_matchingFinsets M).mp hM.1
      refine Finset.mem_filter.mpr ⟨(T.mem_matchingFinsets _).mpr
        ⟨(Finset.coe_subset.mpr (Finset.erase_subset _ _)).trans hMset.1,
          hMset.2.mono (Finset.erase_subset _ _)⟩, ?_, ?_⟩
      · intro hre
        obtain ⟨e, he, hmem⟩ := Finset.mem_biUnion.mp hre
        have hdisj := hMset.2 (Finset.mem_of_mem_erase he) hM.2 (Finset.ne_of_mem_erase he)
        dsimp only at hdisj
        have hre' : r ∈ (e : Set V) := Sym2.mem_toFinset.mp hmem
        exact Set.disjoint_left.mp hdisj hre' (by simp)
      · intro hce
        obtain ⟨e, he, hmem⟩ := Finset.mem_biUnion.mp hce
        have hdisj := hMset.2 (Finset.mem_of_mem_erase he) hM.2 (Finset.ne_of_mem_erase he)
        dsimp only at hdisj
        have hce' : c.val ∈ (e : Set V) := Sym2.mem_toFinset.mp hmem
        exact Set.disjoint_left.mp hdisj hce' (by simp)
    · rw [Finset.mem_filter] at hM'
      have hM'set := (T.mem_matchingFinsets M').mp hM'.1
      have hnot : s(r, c.val) ∉ M' := fun h ↦ hM'.2.1 (Finset.mem_biUnion.mpr ⟨_, h, by simp⟩)
      refine ⟨insert s(r, c.val) M', Finset.mem_filter.mpr ⟨(T.mem_matchingFinsets _).mpr ⟨?_, ?_⟩,
          Finset.mem_insert_self _ _⟩, Finset.erase_insert hnot⟩
      · intro e he
        rcases Finset.mem_insert.mp he with rfl | he
        · exact hrc.adj
        · exact hM'set.1 he
      · rw [Finset.coe_insert, Set.pairwise_insert]
        refine ⟨hM'set.2, fun e he _ ↦ ?_⟩
        have hdisj : Disjoint (s(r, c.val) : Set V) (e : Set V) :=
          Set.disjoint_left.mpr fun x hx hxe ↦ by
            rcases Sym2.mem_iff.mp hx with rfl | rfl
            · exact hM'.2.1 (Finset.mem_biUnion.mpr ⟨e, he, Sym2.mem_toFinset.mpr hxe⟩)
            · exact hM'.2.2 (Finset.mem_biUnion.mpr ⟨e, he, Sym2.mem_toFinset.mpr hxe⟩)
        exact ⟨hdisj, hdisj.symm⟩
    · rw [Finset.mem_filter] at hM
      have hcard : M.card = (M.erase s(r, c.val)).card + 1 :=
        (Finset.card_erase_add_one hM.2).symm
      have hsdiff : Finset.univ \ M.biUnion Sym2.toFinset =
          ((Finset.univ \ (M.erase s(r, c.val)).biUnion Sym2.toFinset).erase r).erase c.val := by
        ext v
        simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_erase, Finset.mem_biUnion,
          Sym2.mem_toFinset, true_and, not_exists, not_and, ne_eq]
        constructor
        · intro hv
          refine ⟨fun h ↦ hv s(r, c.val) hM.2 (by simp [h]),
            ⟨fun h ↦ hv s(r, c.val) hM.2 (by simp [h]), fun e he hve ↦
              hv e he.2 hve⟩⟩
        · rintro ⟨hvc, hvr, hv⟩ e he hve
          rcases eq_or_ne e s(r, c.val) with rfl | hne
          · rcases Sym2.mem_iff.mp hve with h | h <;> [exact hvr h; exact hvc h]
          · exact hv e ⟨hne, he⟩ hve
      rw [hcard, pow_succ', hsdiff, mul_assoc]
  rw [hbij, ← Finset.mul_sum]
  conv_rhs => rw [mul_assoc]
  congr 1
  rw [rootedTreeFPoly_def, ← Finset.prod_coe_sort ((hT.childrenFinset r r).erase c.val)]
  simp_rw [rootedTreeSPoly_def]
  rw [← Finset.sum_coe_sort ((T.induce (hT.sectorFinset r c.val : Set V)).matchingFinsets.filter
    (fun M ↦ ⟨c.val, hT.self_mem_sectorFinset r c.val⟩ ∉ M.biUnion Sym2.toFinset))]
  let E1 : {M : (T.induce (hT.sectorFinset r c.val : Set V)).matchingFinsets //
        ⟨c.val, hT.self_mem_sectorFinset r c.val⟩ ∉ M.val.biUnion Sym2.toFinset} ≃
      ↑((T.induce (hT.sectorFinset r c.val : Set V)).matchingFinsets.filter fun M ↦
        ⟨c.val, hT.self_mem_sectorFinset r c.val⟩ ∉ M.biUnion Sym2.toFinset) :=
    ⟨fun M ↦ ⟨M.val.val, Finset.mem_filter.mpr ⟨M.val.property, M.property⟩⟩,
     fun M ↦ ⟨⟨M.val, (Finset.mem_filter.mp M.property).1⟩, (Finset.mem_filter.mp M.property).2⟩,
     fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [← Equiv.sum_comp E1]
  simp_rw [← Finset.sum_coe_sort
    (T.induce (hT.sectorFinset r _ : Set V)).matchingFinsets]
  rw [Fintype.prod_sum, Finset.sum_mul_sum]
  rw [← Finset.sum_coe_sort (T.matchingFinsets.filter (fun M ↦ r ∉ M.biUnion Sym2.toFinset ∧
    c.val ∉ M.biUnion Sym2.toFinset))]
  let E0 : {M : T.matchingFinsets //
        r ∉ M.val.biUnion Sym2.toFinset ∧ c.val ∉ M.val.biUnion Sym2.toFinset} ≃
      ↑(T.matchingFinsets.filter fun M ↦
        r ∉ M.biUnion Sym2.toFinset ∧ c.val ∉ M.biUnion Sym2.toFinset) :=
    ⟨fun M ↦ ⟨M.val.val, Finset.mem_filter.mpr ⟨M.val.property, M.property⟩⟩,
     fun M ↦ ⟨⟨M.val, (Finset.mem_filter.mp M.property).1⟩, (Finset.mem_filter.mp M.property).2⟩,
     fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [← Equiv.sum_comp E0, ← Equiv.sum_comp (sectorAvoidChildEquiv hT r c).symm,
    Fintype.sum_prod_type]
  refine Fintype.sum_congr _ _ fun M_c ↦ Fintype.sum_congr _ _ fun f' ↦ ?_
  let g : (c' : hT.childrenFinset r r) →
      (T.induce (hT.sectorFinset r c'.val : Set V)).matchingFinsets :=
    fun c' ↦ if h : c' = c then h ▸ M_c.val else f' ⟨c'.val, Finset.mem_erase.mpr
      ⟨fun h' ↦ h (Subtype.ext h'), c'.property⟩⟩
  have hEsym_val : ((sectorAvoidChildEquiv hT r c).symm (M_c, f')).val.val =
      ((sectorUnmatchedEquiv hT r).symm g).val.val := rfl
  have hcard_g : ((sectorAvoidChildEquiv hT r c).symm (M_c, f')).val.val.card =
      M_c.val.val.card + ∑ c' : (hT.childrenFinset r r).erase c.val, (f' c').val.card := by
    rw [hEsym_val, card_sectorUnmatchedEquiv_symm]
    change (∑ c' ∈ Finset.univ, (g c').val.card) = _
    rw [← Finset.add_sum_erase Finset.univ (fun c' ↦ (g c').val.card) (Finset.mem_univ c)]
    congr 1
    · exact congrArg (fun m ↦ m.val.card) (dite_eq_left rfl : g c = M_c.val)
    · rw [← Finset.sum_coe_sort (Finset.univ.erase c),
        ← Equiv.sum_comp (eraseChildEquiv hT r c).symm]
      refine Fintype.sum_congr _ _ fun c' ↦ ?_
      have hne : c'.val ≠ c := Finset.ne_of_mem_erase c'.property
      have hg : g c'.val = f' ((eraseChildEquiv hT r c).symm c') := dite_eq_right hne
      rw [hg]; rfl
  have hprod_g := prod_sdiff_sectorUnmatchedEquiv_symm hT r g
  have hfactor_c :
      ∏ v ∈ (Finset.univ \
          ((sectorUnmatchedEquiv hT r).symm g).val.val.biUnion Sym2.toFinset).erase r,
          Polynomial.C (1 + Polynomial.C ((T.degree v : ℤ) - 1) * Polynomial.X) =
        Polynomial.C (1 + Polynomial.C ((T.degree c.val : ℤ) - 1) * Polynomial.X) *
          ∏ v ∈ ((Finset.univ \ ((sectorUnmatchedEquiv hT r).symm g).val.val.biUnion
            Sym2.toFinset).erase r).erase c.val,
            Polynomial.C (1 + Polynomial.C ((T.degree v : ℤ) - 1) * Polynomial.X) := by
    refine (Finset.mul_prod_erase _ _ ?_).symm
    exact Finset.mem_erase.mpr ⟨hrc.ne.symm, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
      fun hmem ↦ M_c.property (by
        have h := (mem_biUnion_sectorUnmatchedEquiv_symm hT r g (c := c)
          (v := ⟨c.val, hT.self_mem_sectorFinset r c.val⟩)).mp hmem
        have hg : g c = M_c.val := dite_eq_left rfl
        rwa [hg] at h)⟩⟩
  have hprod_rhs :
      (∏ v ∈ Finset.univ \ M_c.val.val.biUnion Sym2.toFinset,
          Polynomial.C (1 + Polynomial.C (if v.val = c.val then
            ((T.induce (hT.sectorFinset r c.val : Set V)).degree v : ℤ)
            else ((T.induce (hT.sectorFinset r c.val : Set V)).degree v : ℤ) - 1) *
              Polynomial.X)) =
        Polynomial.C (1 + Polynomial.C ((T.degree c.val : ℤ) - 1) * Polynomial.X) *
          ∏ v ∈ (Finset.univ \ M_c.val.val.biUnion Sym2.toFinset).erase
              ⟨c.val, hT.self_mem_sectorFinset r c.val⟩,
            Polynomial.C (1 + Polynomial.C (((T.induce (hT.sectorFinset r c.val : Set V)).degree v :
              ℤ) - 1) * Polynomial.X) := by
    have hc0 : ⟨c.val, hT.self_mem_sectorFinset r c.val⟩ ∈
        Finset.univ \ M_c.val.val.biUnion Sym2.toFinset :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, M_c.property⟩
    rw [← Finset.mul_prod_erase _ _ hc0, ite_eq_left rfl,
      ← degree_induce_sectorFinset_root hT hrc]
    congr 1
    · simp
    · refine Finset.prod_congr rfl fun v hv ↦ ?_
      rw [ite_eq_right (fun h ↦ Finset.ne_of_mem_erase hv (Subtype.ext h))]
  have hc_domain :
      Polynomial.C (1 + Polynomial.C ((T.degree c.val : ℤ) - 1) * Polynomial.X) ≠ 0 :=
    Polynomial.C_ne_zero.mpr (fun h ↦ by
      have := congrArg (fun p : Polynomial ℤ ↦ p.coeff 0) h; simp at this)
  have hprod_g' :
      Polynomial.C (1 + Polynomial.C ((T.degree c.val : ℤ) - 1) * Polynomial.X) *
          ∏ v ∈ ((Finset.univ \ ((sectorUnmatchedEquiv hT r).symm g).val.val.biUnion
            Sym2.toFinset).erase r).erase c.val,
            Polynomial.C (1 + Polynomial.C ((T.degree v : ℤ) - 1) * Polynomial.X) =
        Polynomial.C (1 + Polynomial.C ((T.degree c.val : ℤ) - 1) * Polynomial.X) *
          ((∏ v ∈ (Finset.univ \ M_c.val.val.biUnion Sym2.toFinset).erase
              ⟨c.val, hT.self_mem_sectorFinset r c.val⟩,
              Polynomial.C (1 +
                  Polynomial.C (((T.induce (hT.sectorFinset r c.val : Set V)).degree v :
                ℤ) - 1) * Polynomial.X)) *
            ∏ c' : (hT.childrenFinset r r).erase c.val,
              ∏ v ∈ Finset.univ \ (f' c').val.biUnion Sym2.toFinset,
                Polynomial.C (1 + Polynomial.C (if v =
                    ⟨c'.val, hT.self_mem_sectorFinset r c'.val⟩ then
                  ((T.induce (hT.sectorFinset r c'.val : Set V)).degree v : ℤ)
                  else ((T.induce (hT.sectorFinset r c'.val : Set V)).degree v : ℤ) - 1) *
                    Polynomial.X)) := by
    rw [← hfactor_c, hprod_g]
    change (∏ c' ∈ Finset.univ, _) = _
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c)]
    have hg0 : g c = M_c.val := dite_eq_left rfl
    rw [hg0, hprod_rhs, mul_assoc]
    congr 2
    rw [← Finset.prod_coe_sort (Finset.univ.erase c),
      ← Equiv.prod_comp (eraseChildEquiv hT r c)]
    refine Fintype.prod_congr _ _ fun c' ↦ ?_
    have hne : (⟨c'.val, Finset.mem_of_mem_erase c'.property⟩ : hT.childrenFinset r r) ≠ c :=
      fun h ↦ (Finset.ne_of_mem_erase c'.property) (congrArg Subtype.val h)
    have hg : g ⟨c'.val, Finset.mem_of_mem_erase c'.property⟩ = f' c' := dite_eq_right hne
    have hsub :
        (∏ v ∈ Finset.univ \
            (g ⟨c'.val, Finset.mem_of_mem_erase c'.property⟩).val.biUnion Sym2.toFinset,
            Polynomial.C (1 + Polynomial.C (if v.val = c'.val then
              ((T.induce (hT.sectorFinset r c'.val : Set V)).degree v : ℤ)
              else ((T.induce (hT.sectorFinset r c'.val : Set V)).degree v : ℤ) - 1) *
                Polynomial.X)) =
          ∏ v ∈ Finset.univ \ (f' c').val.biUnion Sym2.toFinset,
            Polynomial.C (1 + Polynomial.C (if v.val = c'.val then
              ((T.induce (hT.sectorFinset r c'.val : Set V)).degree v : ℤ)
              else ((T.induce (hT.sectorFinset r c'.val : Set V)).degree v : ℤ) - 1) *
                Polynomial.X) :=
      congrArg (fun m : (T.induce (hT.sectorFinset r c'.val : Set V)).matchingFinsets ↦
        ∏ v ∈ Finset.univ \ m.val.biUnion Sym2.toFinset,
          Polynomial.C (1 + Polynomial.C (if v.val = c'.val then
            ((T.induce (hT.sectorFinset r c'.val : Set V)).degree v : ℤ)
            else ((T.induce (hT.sectorFinset r c'.val : Set V)).degree v : ℤ) - 1) *
              Polynomial.X)) hg
    refine hsub.trans (Finset.prod_congr rfl fun v _ ↦ ?_)
    by_cases hv : v.val = c'.val
    · rw [ite_eq_left hv, ite_eq_left (Subtype.ext hv)]
    · rw [ite_eq_right hv, ite_eq_right (fun h ↦ hv (congrArg Subtype.val h))]
  have hsdiff_eq :
      ∏ v ∈ ((Finset.univ \ ((sectorAvoidChildEquiv hT r c).symm (M_c, f')).val.val.biUnion
          Sym2.toFinset).erase r).erase c.val,
          Polynomial.C (1 + Polynomial.C ((T.degree v : ℤ) - 1) * Polynomial.X) =
        (∏ v ∈ (Finset.univ \ M_c.val.val.biUnion Sym2.toFinset).erase
              ⟨c.val, hT.self_mem_sectorFinset r c.val⟩,
            Polynomial.C (1 + Polynomial.C (((T.induce (hT.sectorFinset r c.val : Set V)).degree v :
              ℤ) - 1) * Polynomial.X)) *
          ∏ c' : (hT.childrenFinset r r).erase c.val,
            ∏ v ∈ Finset.univ \ (f' c').val.biUnion Sym2.toFinset,
              Polynomial.C (1 + Polynomial.C (if v =
                  ⟨c'.val, hT.self_mem_sectorFinset r c'.val⟩ then
                ((T.induce (hT.sectorFinset r c'.val : Set V)).degree v : ℤ)
                else ((T.induce (hT.sectorFinset r c'.val : Set V)).degree v : ℤ) - 1) *
                  Polynomial.X) :=
    mul_left_cancel₀ hc_domain (hEsym_val ▸ hprod_g')
  change (Polynomial.C (Polynomial.X : Polynomial ℤ) * (Polynomial.X - 1)) ^
      ((sectorAvoidChildEquiv hT r c).symm (M_c, f')).val.val.card *
    ∏ v ∈ ((Finset.univ \ ((sectorAvoidChildEquiv hT r c).symm (M_c, f')).val.val.biUnion
        Sym2.toFinset).erase r).erase c.val,
      Polynomial.C (1 + Polynomial.C ((T.degree v : ℤ) - 1) * Polynomial.X) = _
  dsimp only [E1, Equiv.coe_fn_mk]
  rw [hcard_g, pow_add, ← Finset.prod_pow_eq_pow_sum, hsdiff_eq, Finset.prod_mul_distrib]
  ring

private lemma rootedTree_dp_strong {n : ℕ} :
    ∀ (V : Type*) [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]
      (hT : T.IsTree) (r : V), Fintype.card V = n →
      (T.rootedTreeSPoly r = T.rootedTreeFPoly r +
          (Polynomial.C (Polynomial.X : Polynomial ℤ) * Polynomial.X) * hT.rootedTreeGPoly r) ∧
        GenPolyNonneg (T.rootedTreeFPoly r) ∧
        GenPolyNonneg (hT.rootedTreeGPoly r) ∧
        GenPolyNonneg (T.rootedTreeSPoly r) := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V _ _ T _ hT r hn
  have hF_eq : T.rootedTreeFPoly r = ∏ c ∈ hT.childrenFinset r r,
      (T.induce (hT.sectorFinset r c : Set V)).rootedTreeSPoly
        ⟨c, hT.self_mem_sectorFinset r c⟩ :=
    hT.rootedTreeFPoly_eq_prod r
  have hih : ∀ c ∈ hT.childrenFinset r r,
      let Tc := T.induce (hT.sectorFinset r c : Set V)
      let hTc := hT.isTree_induce_sectorFinset r c
      let c0 : (hT.sectorFinset r c : Set V) := ⟨c, hT.self_mem_sectorFinset r c⟩
      (Tc.rootedTreeSPoly c0 = Tc.rootedTreeFPoly c0 +
          (Polynomial.C (Polynomial.X : Polynomial ℤ) * Polynomial.X) * hTc.rootedTreeGPoly c0) ∧
        GenPolyNonneg (Tc.rootedTreeFPoly c0) ∧
        GenPolyNonneg (hTc.rootedTreeGPoly c0) ∧
        GenPolyNonneg (Tc.rootedTreeSPoly c0) := fun c hc ↦
    ih (Fintype.card (hT.sectorFinset r c : Set V))
      (hn ▸ hT.card_sectorFinset_lt (hT.mem_childrenFinset_iff.mp hc))
      (hT.sectorFinset r c : Set V) (hT.isTree_induce_sectorFinset r c)
      ⟨c, hT.self_mem_sectorFinset r c⟩ rfl
  have hF_nonneg : GenPolyNonneg (T.rootedTreeFPoly r) := by
    rw [hF_eq]
    exact genPolyNonneg_prod _ _ fun c hc ↦ (hih c hc).2.2.2
  have hG_nonneg : GenPolyNonneg (hT.rootedTreeGPoly r) := by
    rw [IsTree.rootedTreeGPoly_def]
    refine genPolyNonneg_sum _ _ fun c _ ↦ genPolyNonneg_mul
      (genPolyNonneg_add (hih c.val c.property).2.1
        (genPolyNonneg_mul genPolyNonneg_C_X (hih c.val c.property).2.2.1))
      (genPolyNonneg_prod _ _ fun c' hc' ↦ (hih c' (Finset.mem_of_mem_erase hc')).2.2.2)
  have hS_eq : T.rootedTreeSPoly r = T.rootedTreeFPoly r +
      (Polynomial.C (Polynomial.X : Polynomial ℤ) * Polynomial.X) * hT.rootedTreeGPoly r := by
    rw [rootedTreeSPoly_def,
      ← Finset.sum_filter_add_sum_filter_not T.matchingFinsets
        (fun M ↦ r ∉ M.biUnion Sym2.toFinset)]
    simp_rw [not_not]
    have hunmatch :
        ∑ M ∈ T.matchingFinsets.filter (fun M ↦ r ∉ M.biUnion Sym2.toFinset),
            (Polynomial.C (Polynomial.X : Polynomial ℤ) * (Polynomial.X - 1)) ^ M.card *
              ∏ v ∈ Finset.univ \ M.biUnion Sym2.toFinset,
                Polynomial.C (1 + Polynomial.C (if v = r then (T.degree v : ℤ)
                  else (T.degree v : ℤ) - 1) * Polynomial.X) =
          T.rootedTreeFPoly r +
            ((hT.childrenFinset r r).card : Polynomial (Polynomial ℤ)) *
              (Polynomial.C (Polynomial.X : Polynomial ℤ) * T.rootedTreeFPoly r) := by
      rw [rootedTreeFPoly_def, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun M hM ↦ ?_
      have hr : r ∈ Finset.univ \ M.biUnion Sym2.toFinset :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hM).2⟩
      rw [← Finset.mul_prod_erase _ _ hr, ite_eq_left rfl,
        show ∏ v ∈ (Finset.univ \ M.biUnion Sym2.toFinset).erase r,
            Polynomial.C (1 + Polynomial.C (if v = r then (T.degree v : ℤ)
              else (T.degree v : ℤ) - 1) * Polynomial.X) =
          ∏ v ∈ (Finset.univ \ M.biUnion Sym2.toFinset).erase r,
            Polynomial.C (1 + Polynomial.C ((T.degree v : ℤ) - 1) * Polynomial.X) by
          exact Finset.prod_congr rfl fun v hv ↦ by rw [ite_eq_right (Finset.ne_of_mem_erase hv)]]
      have hcard_deg : ((hT.childrenFinset r r).card : Polynomial (Polynomial ℤ)) =
          Polynomial.C ((T.degree r : ℤ) : Polynomial ℤ) := by
        rw [hT.childrenFinset_root_eq_neighborFinset, card_neighborFinset_eq_degree]
        simp
      have hlin : Polynomial.C (1 + Polynomial.C (T.degree r : ℤ) * Polynomial.X) =
          1 + Polynomial.C ((T.degree r : ℤ) : Polynomial ℤ) *
            Polynomial.C (Polynomial.X : Polynomial ℤ) := by
        simp
      rw [hcard_deg, hlin]; ring
    have hmatch := sum_matchedRoot_eq hT r
    have hdeg_split :
        ((hT.childrenFinset r r).card : Polynomial (Polynomial ℤ)) *
            (Polynomial.C (Polynomial.X : Polynomial ℤ) * T.rootedTreeFPoly r) =
          ∑ c ∈ hT.childrenFinset r r,
            Polynomial.C (Polynomial.X : Polynomial ℤ) *
              (T.induce (hT.sectorFinset r c : Set V)).rootedTreeSPoly
                ⟨c, hT.self_mem_sectorFinset r c⟩ *
              ∏ c' ∈ (hT.childrenFinset r r).erase c,
                (T.induce (hT.sectorFinset r c' : Set V)).rootedTreeSPoly
                  ⟨c', hT.self_mem_sectorFinset r c'⟩ := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      rw [Nat.cast_one, one_mul, hF_eq, ← Finset.mul_prod_erase (hT.childrenFinset r r) _ hc]
      ring
    rw [hunmatch, hmatch, add_assoc]
    congr 1
    rw [hdeg_split, IsTree.rootedTreeGPoly_def, ← Finset.sum_attach (hT.childrenFinset r r),
      ← Finset.sum_attach (hT.childrenFinset r r), Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hS_c := (hih c.val c.property).1
    rw [hS_c]; ring
  have hS_nonneg : GenPolyNonneg (T.rootedTreeSPoly r) := by
    rw [hS_eq]
    exact genPolyNonneg_add hF_nonneg (genPolyNonneg_mul genPolyNonneg_C_X_mul_X hG_nonneg)
  exact ⟨hS_eq, hF_nonneg, hG_nonneg, hS_nonneg⟩

/-- Exact rooted-tree DP identity $S(T, r) = F(T, r) + t y \, G(T, r)$. -/
theorem IsTree.rootedTreeSPoly_eq_add {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (r : V) :
    T.rootedTreeSPoly r = T.rootedTreeFPoly r +
      (Polynomial.C (Polynomial.X : Polynomial ℤ) * Polynomial.X) * hT.rootedTreeGPoly r :=
  (rootedTree_dp_strong V hT r rfl).1

/-- Every bivariate coefficient $[y^{d_1} t^{d_2}] F(T, r)$ is nonnegative. -/
theorem IsTree.coeff_rootedTreeFPoly_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (r : V) (d₁ d₂ : ℕ) :
    0 ≤ ((T.rootedTreeFPoly r).coeff d₁).coeff d₂ :=
  (rootedTree_dp_strong V hT r rfl).2.1 d₁ d₂

/-- Every bivariate coefficient $[y^{d_1} t^{d_2}] G(T, r)$ is nonnegative. -/
theorem IsTree.coeff_rootedTreeGPoly_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (r : V) (d₁ d₂ : ℕ) :
    0 ≤ ((hT.rootedTreeGPoly r).coeff d₁).coeff d₂ :=
  (rootedTree_dp_strong V hT r rfl).2.2.1 d₁ d₂

/-- Every bivariate coefficient $[y^{d_1} t^{d_2}] S(T, r)$ is nonnegative. -/
theorem IsTree.coeff_rootedTreeSPoly_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (r : V) (d₁ d₂ : ℕ) :
    0 ≤ ((T.rootedTreeSPoly r).coeff d₁).coeff d₂ :=
  (rootedTree_dp_strong V hT r rfl).2.2.2 d₁ d₂

end ChildDecomposition

end SimpleGraph
