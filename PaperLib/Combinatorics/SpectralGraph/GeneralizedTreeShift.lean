/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Caterpillar.Basic
public import PaperLib.Combinatorics.SpectralGraph.QLaplacianTree
public import PaperLib.Combinatorics.SpectralGraph.SpectralOperations
public import Mathlib.Logic.Relation

import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Generalized Tree Shift and the $\mathrm{GTS}_n$ Poset

This module establishes the nonnegativity of tree $q$-Laplacian immanant polynomials together with
Csikvári's generalized tree shift (`GTS`) and the $\mathrm{GTS}_n$ poset on finite trees:

1. **Tree $q$-Laplacian constant term and coefficient nonnegativity**:
   $a_0^T(t) = 1 - t$ (`SimpleGraph.IsTree.qLaplacianPoly_zero`), existence of leaves in
   nontrivial finite trees (`SimpleGraph.IsTree.exists_isLeaf`), the leaf-pruning DP identity
   (`SimpleGraph.IsTree.qLaplacianGenPoly_eq_induce_add_of_isLeaf`), nonnegativity of all
   coefficients of $a_i^T(t)$ for $i \ge 1$ (`SimpleGraph.IsTree.coeff_qLaplacianPoly_nonneg`,
   `SimpleGraph.IsTree.qLaplacianPoly_eval_sq_nonneg`), and rooted isomorphism invariance of
   `F`, `S`, and `G` (`SimpleGraph.Iso.rootedTreeFPoly_eq`,
   `SimpleGraph.Iso.rootedTreeSPoly_eq`, `SimpleGraph.Iso.rootedTreeGPoly_eq`).
2. **Generalized tree shift (`SimpleGraph.IsTree.genTreeShift`)**:
   definition of `IsTree.genTreeShift` via `SimpleGraph.rotateEdges`, `GTS` pairs
   `IsTree.IsGenTreeShiftPair`, tree preservation (`IsTree.isTree_genTreeShift`), leaf behavior
   for non-leaves (`IsTree.leafFinset_genTreeShift_of_not_isLeaf`,
   `IsTree.card_leafFinset_genTreeShift_of_not_isLeaf`,
   `IsTree.not_nonempty_iso_genTreeShift_of_not_isLeaf`), and the leaf-shift path-reversal
   isomorphism (`IsTree.nonempty_iso_genTreeShift_of_isLeaf`).
3. **The $\mathrm{GTS}_n$ poset**:
   isomorphism invariance of `IsGenTreeShiftPair` and `genTreeShift`, covering relation
   `SimpleGraph.GenTreeShiftCovers`, preorder/partial-order up to isomorphism
   `SimpleGraph.GenTreeShiftLE` (reflexivity, transitivity, isomorphism invariance, leaf-count
   monotonicity, antisymmetry up to graph isomorphism, and cover sharpness).

For the Nagar–Sivasubramanian (2019, Lemma 23) bivariate difference formula and monotonicity under
`GTS`, see `PaperLib.Combinatorics.SpectralGraph.TreeShiftMonotonicity`.

## References

* Arbind Kumar Lal, Mukesh Kumar Nagar, Sivaramakrishnan Sivasubramanian, *Inequalities among
  two rowed immanants of the $q$-Laplacian of Trees and Odd height peaks in generalized Dyck
  paths*, arXiv:2307.15985 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators

namespace SimpleGraph

/-! ### 1. Constant Term, Leaf-Pruning DP, and Coefficient Nonnegativity -/

section TreeNonnegativity

private def GenPolyNonneg (P : Polynomial (Polynomial ℤ)) : Prop :=
  ∀ d₁ d₂ : ℕ, 0 ≤ (P.coeff d₁).coeff d₂

private lemma genPolyNonneg_add {P Q : Polynomial (Polynomial ℤ)} (hP : GenPolyNonneg P)
    (hQ : GenPolyNonneg Q) : GenPolyNonneg (P + Q) := fun d₁ d₂ ↦ by
  rw [Polynomial.coeff_add, Polynomial.coeff_add]
  exact add_nonneg (hP d₁ d₂) (hQ d₁ d₂)

private lemma genPolyNonneg_mul {P Q : Polynomial (Polynomial ℤ)} (hP : GenPolyNonneg P)
    (hQ : GenPolyNonneg Q) : GenPolyNonneg (P * Q) := fun d₁ d₂ ↦ by
  rw [Polynomial.coeff_mul, Polynomial.finsetSum_coeff]
  refine Finset.sum_nonneg fun ij _ ↦ ?_
  rw [Polynomial.coeff_mul]
  exact Finset.sum_nonneg fun kl _ ↦ mul_nonneg (hP ij.1 kl.1) (hQ ij.2 kl.2)

private lemma genPolyNonneg_one : GenPolyNonneg (1 : Polynomial (Polynomial ℤ)) :=
  fun d₁ d₂ ↦ by
    rcases d₁ with _ | d₁ <;> rcases d₂ with _ | d₂ <;> simp [Polynomial.coeff_one]

private lemma genPolyNonneg_C_X : GenPolyNonneg (Polynomial.C (Polynomial.X : Polynomial ℤ)) :=
  fun d₁ d₂ ↦ by
    rcases d₁ with _ | d₁
    · simp only [Polynomial.coeff_C_zero, Polynomial.coeff_X]
      split_ifs <;> norm_num
    · simp

private lemma genPolyNonneg_C_X_mul_X :
    GenPolyNonneg (Polynomial.C (Polynomial.X : Polynomial ℤ) * Polynomial.X) := by
  refine genPolyNonneg_mul genPolyNonneg_C_X fun d₁ d₂ ↦ ?_
  rw [Polynomial.coeff_X]
  split_ifs
  · rw [Polynomial.coeff_one]
    split_ifs <;> norm_num
  · simp

private lemma rootedTreeF_S_coeff_zero_aux :
    ∀ n : ℕ, ∀ (V : Type*) [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj],
      T.IsTree → ∀ (r : V), Fintype.card V = n →
      (T.rootedTreeFPoly r).coeff 0 = 1 ∧ (T.rootedTreeSPoly r).coeff 0 = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V _ _ T _ hT r hn
  have hF : (T.rootedTreeFPoly r).coeff 0 = 1 := by
    rw [hT.rootedTreeFPoly_eq_prod r, Polynomial.coeff_zero_eq_eval_zero,
      ← Polynomial.coe_evalRingHom, map_prod, Finset.prod_eq_one]
    intro c hc
    have hrc : hT.IsChild r r c := (hT.mem_childrenFinset_iff).mp hc
    rw [Polynomial.coe_evalRingHom, ← Polynomial.coeff_zero_eq_eval_zero]
    exact (ih _ (hn ▸ hT.card_sectorFinset_lt hrc) _ (hT.isTree_induce_sectorFinset r c)
      ⟨c, hT.self_mem_sectorFinset r c⟩ rfl).2
  have hS : (T.rootedTreeSPoly r).coeff 0 = 1 := by
    rw [hT.rootedTreeSPoly_eq_add r, Polynomial.coeff_add, hF]
    have hmul : ((Polynomial.C (Polynomial.X : Polynomial ℤ) * Polynomial.X) *
        hT.rootedTreeGPoly r).coeff 0 = 0 := by
      rw [mul_right_comm, Polynomial.coeff_mul_X_zero]
    rw [hmul, add_zero]
  exact ⟨hF, hS⟩

/-- In any finite tree `T` with root `r`, the constant $y^0$-coefficient of $F(T, r)$ is `1`. -/
theorem IsTree.coeff_zero_rootedTreeFPoly {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (r : V) :
    (T.rootedTreeFPoly r).coeff 0 = 1 :=
  (rootedTreeF_S_coeff_zero_aux (Fintype.card V) V hT r rfl).1

/-- In any finite tree `T` with root `r`, the constant $y^0$-coefficient of $S(T, r)$ is `1`. -/
theorem IsTree.coeff_zero_rootedTreeSPoly {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (r : V) :
    (T.rootedTreeSPoly r).coeff 0 = 1 :=
  (rootedTreeF_S_coeff_zero_aux (Fintype.card V) V hT r rfl).2

/-- For every finite tree `T`, the $0$-th $q$-Laplacian polynomial is $a_0^T(t) = 1 - t$. -/
theorem IsTree.qLaplacianPoly_zero {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) :
    T.qLaplacianPoly 0 = 1 - Polynomial.X := by
  obtain ⟨r⟩ := hT.connected.nonempty
  rw [← T.coeff_qLaplacianGenPoly 0, T.qLaplacianGenPoly_eq_rootedTreeSPoly_sub r,
    Polynomial.coeff_sub, hT.coeff_zero_rootedTreeSPoly r, Polynomial.coeff_C_mul,
    hT.coeff_zero_rootedTreeFPoly r, mul_one]

/-- Every finite tree on a nontrivial vertex type has at least one leaf. -/
theorem IsTree.exists_isLeaf {V : Type*} [Finite V] [Nontrivial V] {T : SimpleGraph V}
    (hT : T.IsTree) : ∃ r : V, T.IsLeaf r := by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨r, hr⟩ := hT.exists_degree_le_one
  obtain ⟨w, hw⟩ := exists_ne r
  obtain ⟨p⟩ := hT.connected r w
  have hpos : 0 < T.degree r := by
    cases p with
    | nil => exact absurd rfl hw
    | @cons _ c _ hrc _ =>
      rw [← card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨c, (mem_neighborFinset T r c).mpr hrc⟩
  exact ⟨r, isLeaf_iff_degree_eq_one.mpr (by omega)⟩

/-- At a leaf `r` with neighbor `c`, the root children finset `hT.childrenFinset r r` is `{c}`. -/
theorem IsTree.childrenFinset_of_isLeaf {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {r c : V}
    (hr : T.IsLeaf r) (hrc : T.Adj r c) :
    hT.childrenFinset r r = {c} := by
  classical
  rw [hT.childrenFinset_root_eq_neighborFinset]
  ext w
  simp only [mem_neighborFinset, Finset.mem_singleton]
  exact ⟨fun h ↦ hr.eq_of_adj h hrc, fun h ↦ h ▸ hrc⟩

/-- At a leaf `r` with neighbor `c`, the sector finset `hT.sectorFinset r c` is
`Finset.univ.erase r`. -/
theorem IsTree.sectorFinset_of_isLeaf {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) {r c : V} (hr : T.IsLeaf r) (hrc : T.Adj r c) :
    hT.sectorFinset r c = Finset.univ.erase r := by
  ext v
  simp only [IsTree.mem_sectorFinset_iff, Finset.mem_erase, Finset.mem_univ, and_true]
  constructor
  · intro hv hvr
    subst hvr
    rw [hT.isAncestor_root_iff] at hv
    exact hrc.ne hv.symm
  · intro hvr
    obtain ⟨c', ⟨hc', hv'⟩, -⟩ := (hT.mem_sector_ne_iff_existsUnique_child (o := r) (u := r)
      (v := v)).mp ⟨hT.isAncestor_root r v, hvr⟩
    exact hr.eq_of_adj hc'.adj hrc ▸ hv'

/-- **Leaf-pruning DP identity**: if `r` is a leaf of a finite tree `T` with unique neighbor `c`
and `T_c` is the subtree induced on `V \ {r}` rooted at `c`, then
$P_T(y) = P_{T_c}(y) + t y \, F(T_c, c)$. -/
theorem IsTree.qLaplacianGenPoly_eq_induce_add_of_isLeaf {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {r c : V}
    (hr : T.IsLeaf r) (hrc : T.Adj r c) :
    T.qLaplacianGenPoly =
      (T.induce (hT.sectorFinset r c : Set V)).qLaplacianGenPoly +
        (Polynomial.C (Polynomial.X : Polynomial ℤ) * Polynomial.X) *
          (T.induce (hT.sectorFinset r c : Set V)).rootedTreeFPoly
            ⟨c, hT.self_mem_sectorFinset r c⟩ := by
  set Tc := T.induce (hT.sectorFinset r c : Set V)
  set hTc : Tc.IsTree := hT.isTree_induce_sectorFinset r c
  set c0 : (hT.sectorFinset r c : Set V) := ⟨c, hT.self_mem_sectorFinset r c⟩
  have hch : hT.childrenFinset r r = {c} := hT.childrenFinset_of_isLeaf hr hrc
  have hF : T.rootedTreeFPoly r = Tc.rootedTreeSPoly c0 := by
    rw [hT.rootedTreeFPoly_eq_prod r, hch, Finset.prod_singleton]
  have hG : hT.rootedTreeGPoly r =
      Tc.rootedTreeFPoly c0 +
        Polynomial.C (Polynomial.X : Polynomial ℤ) * hTc.rootedTreeGPoly c0 := by
    rw [IsTree.rootedTreeGPoly_def]
    have hsum :
        (∑ x ∈ (hT.childrenFinset r r).attach,
            let Tx := T.induce (hT.sectorFinset r x.val : Set V)
            let hTx : Tx.IsTree := hT.isTree_induce_sectorFinset r x.val
            let x0 : (hT.sectorFinset r x.val : Set V) := ⟨x.val, hT.self_mem_sectorFinset r x.val⟩
            (Tx.rootedTreeFPoly x0 +
                Polynomial.C (Polynomial.X : Polynomial ℤ) * hTx.rootedTreeGPoly x0) *
              ∏ c' ∈ (hT.childrenFinset r r).erase x.val,
                (T.induce (hT.sectorFinset r c' : Set V)).rootedTreeSPoly
                  ⟨c', hT.self_mem_sectorFinset r c'⟩) =
          ∑ x ∈ hT.childrenFinset r r,
            let Tx := T.induce (hT.sectorFinset r x : Set V)
            let hTx : Tx.IsTree := hT.isTree_induce_sectorFinset r x
            let x0 : (hT.sectorFinset r x : Set V) := ⟨x, hT.self_mem_sectorFinset r x⟩
            (Tx.rootedTreeFPoly x0 +
                Polynomial.C (Polynomial.X : Polynomial ℤ) * hTx.rootedTreeGPoly x0) *
              ∏ c' ∈ (hT.childrenFinset r r).erase x,
                (T.induce (hT.sectorFinset r c' : Set V)).rootedTreeSPoly
                  ⟨c', hT.self_mem_sectorFinset r c'⟩ :=
      Finset.sum_attach (hT.childrenFinset r r) fun x ↦
        let Tx := T.induce (hT.sectorFinset r x : Set V)
        let hTx : Tx.IsTree := hT.isTree_induce_sectorFinset r x
        let x0 : (hT.sectorFinset r x : Set V) := ⟨x, hT.self_mem_sectorFinset r x⟩
        (Tx.rootedTreeFPoly x0 +
            Polynomial.C (Polynomial.X : Polynomial ℤ) * hTx.rootedTreeGPoly x0) *
          ∏ c' ∈ (hT.childrenFinset r r).erase x,
            (T.induce (hT.sectorFinset r c' : Set V)).rootedTreeSPoly
              ⟨c', hT.self_mem_sectorFinset r c'⟩
    rw [hsum, hch, Finset.sum_singleton]
    simp only [Finset.erase_singleton, Finset.prod_empty, mul_one]
    rfl
  have hS : T.rootedTreeSPoly r =
      Tc.rootedTreeSPoly c0 +
        (Polynomial.C (Polynomial.X : Polynomial ℤ) * Polynomial.X) *
          (Tc.rootedTreeFPoly c0 +
            Polynomial.C (Polynomial.X : Polynomial ℤ) * hTc.rootedTreeGPoly c0) := by
    rw [hT.rootedTreeSPoly_eq_add r, hF, hG]
  have hTcS := hTc.rootedTreeSPoly_eq_add c0
  have hPc := Tc.qLaplacianGenPoly_eq_rootedTreeSPoly_sub c0
  rw [T.qLaplacianGenPoly_eq_rootedTreeSPoly_sub r, hS, hF, hPc, hTcS]
  ring

private lemma coeff_qLaplacianPoly_nonneg_aux :
    ∀ n : ℕ, ∀ (V : Type*) [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj],
      T.IsTree → Fintype.card V = n → ∀ {i : ℕ}, 1 ≤ i → ∀ d : ℕ,
      0 ≤ (T.qLaplacianPoly i).coeff d := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V _ _ T _ hT hn i hi d
  rcases subsingleton_or_nontrivial V with hss | hnt
  · have hlt : Fintype.card V / 2 < i := by
      have hc : Fintype.card V ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr hss
      omega
    rw [T.qLaplacianPoly_eq_zero_of_lt hlt, Polynomial.coeff_zero]
  · obtain ⟨r, hr⟩ := hT.exists_isLeaf
    have hr' := hr
    obtain ⟨c, hrc, -⟩ := hr'
    have hid := hT.qLaplacianGenPoly_eq_induce_add_of_isLeaf hr hrc
    have hcoeff := congrArg (fun p : Polynomial (Polynomial ℤ) ↦ p.coeff i) hid
    rcases i with _ | j
    · omega
    · simp only [coeff_qLaplacianGenPoly, Polynomial.coeff_add] at hcoeff
      have hterm :
          ((Polynomial.C (Polynomial.X : Polynomial ℤ) * Polynomial.X) *
              (T.induce (hT.sectorFinset r c : Set V)).rootedTreeFPoly
                ⟨c, hT.self_mem_sectorFinset r c⟩).coeff (j + 1) =
            Polynomial.X *
              ((T.induce (hT.sectorFinset r c : Set V)).rootedTreeFPoly
                ⟨c, hT.self_mem_sectorFinset r c⟩).coeff j := by
        rw [mul_right_comm, Polynomial.coeff_mul_X, Polynomial.coeff_C_mul]
      rw [hterm] at hcoeff
      rw [hcoeff, Polynomial.coeff_add]
      have hrc_child : hT.IsChild r r c := by
        rw [← hT.mem_childrenFinset_iff, hT.childrenFinset_of_isLeaf hr hrc]
        exact Finset.mem_singleton_self c
      have h1 : 0 ≤ ((T.induce (hT.sectorFinset r c : Set V)).qLaplacianPoly (j + 1)).coeff d :=
        ih _ (hn ▸ hT.card_sectorFinset_lt hrc_child) _ (hT.isTree_induce_sectorFinset r c) rfl
          (Nat.succ_pos j) d
      have h2 :
          0 ≤ (Polynomial.X *
            ((T.induce (hT.sectorFinset r c : Set V)).rootedTreeFPoly
              ⟨c, hT.self_mem_sectorFinset r c⟩).coeff j).coeff d := by
        rcases d with _ | k
        · simp
        · rw [mul_comm, Polynomial.coeff_mul_X]
          exact (hT.isTree_induce_sectorFinset r c).coeff_rootedTreeFPoly_nonneg
            ⟨c, hT.self_mem_sectorFinset r c⟩ j k
      exact add_nonneg h1 h2

/-- For every finite tree `T` and every index `i ≥ 1`, all coefficients of the $q$-Laplacian
polynomial $a_i^T(t)$ are nonnegative integers. -/
theorem IsTree.coeff_qLaplacianPoly_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {i : ℕ} (hi : 1 ≤ i) (d : ℕ) :
    0 ≤ (T.qLaplacianPoly i).coeff d :=
  coeff_qLaplacianPoly_nonneg_aux (Fintype.card V) V hT rfl hi d

/-- For every finite tree `T`, `i ≥ 1`, and `q : ℝ`, evaluating $a_i^T(q^2)$ yields a nonnegative
real number. -/
theorem IsTree.qLaplacianPoly_eval_sq_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {i : ℕ} (hi : 1 ≤ i) (q : ℝ) :
    0 ≤ Polynomial.eval (q ^ 2) ((T.qLaplacianPoly i).map (Int.castRingHom ℝ)) := by
  rw [Polynomial.eval_eq_sum_range]
  refine Finset.sum_nonneg fun d _ ↦ mul_nonneg ?_ (pow_nonneg (sq_nonneg q) d)
  rw [Polynomial.coeff_map, eq_intCast]
  exact_mod_cast hT.coeff_qLaplacianPoly_nonneg hi d

/-- Rooted graph isomorphism invariance of `SimpleGraph.rootedTreeFPoly`. -/
theorem Iso.rootedTreeFPoly_eq {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj]
    [DecidableRel H.Adj] (e : G ≃g H) (r : V) :
    G.rootedTreeFPoly r = H.rootedTreeFPoly (e r) := by
  classical
  rw [rootedTreeFPoly_def, rootedTreeFPoly_def]
  refine Finset.sum_bij (fun M _ ↦ M.map e.toEquiv.toEmbedding.sym2Map)
    (fun M hM ↦ ?_) (fun _ _ _ _ h ↦ Finset.map_injective _ h) (fun N hN ↦ ?_)
    (fun M _ ↦ ?_)
  · rw [Finset.mem_filter, mem_matchingFinsets] at hM ⊢
    refine ⟨((isEdgeMatching_iff_isMatchingSet _ _ _).mp
      ((e.isEdgeMatching_map_iff M).mpr ⟨hM.1, rfl⟩)).1, fun hmem ↦ hM.2 ?_⟩
    obtain ⟨e', he', hr⟩ := Finset.mem_biUnion.mp hmem
    obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_map.mp he'
    induction e₀ using Sym2.ind with | _ a b =>
    simp only [Function.Embedding.sym2Map_apply, Sym2.map_mk, Sym2.mem_toFinset,
      Sym2.mem_iff] at hr
    refine Finset.mem_biUnion.mpr ⟨s(a, b), he₀, Sym2.mem_toFinset.mpr ?_⟩
    rcases hr with h | h <;> simp [e.injective h]
  · rw [Finset.mem_filter, mem_matchingFinsets] at hN
    refine ⟨N.map e.symm.toEquiv.toEmbedding.sym2Map, Finset.mem_filter.mpr
      ⟨(mem_matchingFinsets (G := G) _).mpr ((isEdgeMatching_iff_isMatchingSet _ _ _).mp
        ((e.symm.isEdgeMatching_map_iff N).mpr ⟨hN.1, rfl⟩)).1, fun hmem ↦ hN.2 ?_⟩, ?_⟩
    · obtain ⟨e', he', hr⟩ := Finset.mem_biUnion.mp hmem
      obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_map.mp he'
      induction e₀ using Sym2.ind with | _ a b =>
      simp only [Function.Embedding.sym2Map_apply, Sym2.map_mk, Sym2.mem_toFinset,
        Sym2.mem_iff] at hr
      refine Finset.mem_biUnion.mpr ⟨s(a, b), he₀, Sym2.mem_toFinset.mpr ?_⟩
      rcases hr with h | h
      · exact Sym2.mem_iff.mpr (Or.inl (e.symm_apply_eq.mp h.symm).symm)
      · exact Sym2.mem_iff.mpr (Or.inr (e.symm_apply_eq.mp h.symm).symm)
    · rw [Finset.map_map]; ext x; simp [Sym2.map_map]
  · rw [Finset.card_map]
    congr 1
    refine Finset.prod_bij (fun v _ ↦ e v) (fun v hv ↦ ?_) (fun _ _ _ _ h ↦ e.injective h)
      (fun w hw ↦ ⟨e.symm w, ?_, e.apply_symm_apply w⟩) (fun v _ ↦ by rw [e.degree_eq v])
    · simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_biUnion,
        Finset.mem_map, Sym2.mem_toFinset, true_and, not_exists, not_and] at hv ⊢
      refine ⟨e.injective.ne hv.1, ?_⟩
      rintro _ ⟨M', hM', rfl⟩ hmem
      induction M' using Sym2.ind with | _ a b =>
      simp only [Function.Embedding.sym2Map_apply, Sym2.map_mk, Sym2.mem_iff] at hmem
      exact hv.2 s(a, b) hM' (by rcases hmem with h | h <;> simp [e.injective h])
    · simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_biUnion,
        Finset.mem_map, Sym2.mem_toFinset, true_and, not_exists, not_and] at hw ⊢
      refine ⟨fun h ↦ hw.1 (e.symm_apply_eq.mp h), fun M' hM' hmem ↦ ?_⟩
      exact hw.2 (e.toEquiv.toEmbedding.sym2Map M') ⟨M', hM', rfl⟩
        (by
          rw [Function.Embedding.sym2Map_apply, Sym2.mem_map]
          exact ⟨e.symm w, hmem, e.apply_symm_apply w⟩)

/-- Rooted graph isomorphism invariance of `SimpleGraph.rootedTreeSPoly`. -/
theorem Iso.rootedTreeSPoly_eq {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj]
    [DecidableRel H.Adj] (e : G ≃g H) (r : V) :
    G.rootedTreeSPoly r = H.rootedTreeSPoly (e r) := by
  have h1 := G.qLaplacianGenPoly_eq_rootedTreeSPoly_sub r
  have h2 := H.qLaplacianGenPoly_eq_rootedTreeSPoly_sub (e r)
  have hP := e.qLaplacianGenPoly_eq
  have hF := e.rootedTreeFPoly_eq r
  rw [h1, h2, hF] at hP
  exact sub_left_inj.mp hP

/-- Rooted graph isomorphism invariance of `SimpleGraph.IsTree.rootedTreeGPoly`. -/
theorem Iso.rootedTreeGPoly_eq {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] {T₁ : SimpleGraph V} {T₂ : SimpleGraph W} [DecidableRel T₁.Adj]
    [DecidableRel T₂.Adj] (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree) (e : T₁ ≃g T₂) (r : V) :
    hT₁.rootedTreeGPoly r = hT₂.rootedTreeGPoly (e r) := by
  have h1 := hT₁.rootedTreeSPoly_eq_add r
  have h2 := hT₂.rootedTreeSPoly_eq_add (e r)
  have hS := e.rootedTreeSPoly_eq r
  have hF := e.rootedTreeFPoly_eq r
  rw [h1, h2, hF] at hS
  have hmul := add_left_cancel hS
  have hne : (Polynomial.C (Polynomial.X : Polynomial ℤ) * Polynomial.X :
      Polynomial (Polynomial ℤ)) ≠ 0 := by
    intro h0
    have := congrArg (fun p : Polynomial (Polynomial ℤ) ↦ (p.coeff 1).coeff 1) h0
    simp at this
  exact mul_left_cancel₀ hne hmul

end TreeNonnegativity

/-! ### 2. Csikvári's Generalized Tree Shift (`GTS`) and the `GTS_n` Poset -/

section GeneralizedTreeShiftSection

/-- Csikvári's **generalized tree shift** `hT.genTreeShift u v`: rotates all edges incident
to `v` other than the edge to `hT.treeParent u v` onto `u`. -/
noncomputable def IsTree.genTreeShift {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (u v : V) : SimpleGraph V :=
  T.rotateEdges u v (T.neighborSet v \ {hT.treeParent u v})

/-- Definitional unfolding of `SimpleGraph.IsTree.genTreeShift`. -/
theorem IsTree.genTreeShift_def {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (u v : V) :
    hT.genTreeShift u v = T.rotateEdges u v (T.neighborSet v \ {hT.treeParent u v}) := by
  rw [IsTree.genTreeShift]

/-- Adjacency characterization for `SimpleGraph.IsTree.genTreeShift`. -/
@[simp, grind =]
theorem IsTree.genTreeShift_adj {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (u v x y : V) :
    (hT.genTreeShift u v).Adj x y ↔
      (T.Adj x y ∧
        ¬ ((x = v ∧ y ∈ T.neighborSet v \ {hT.treeParent u v} ∧
              T.Adj v y ∧ y ≠ u ∧ ¬ T.Adj u y) ∨
           (y = v ∧ x ∈ T.neighborSet v \ {hT.treeParent u v} ∧
              T.Adj v x ∧ x ≠ u ∧ ¬ T.Adj u x))) ∨
      (x = u ∧ y ∈ T.neighborSet v \ {hT.treeParent u v} ∧ T.Adj v y ∧ y ≠ u ∧ ¬ T.Adj u y) ∨
      (y = u ∧ x ∈ T.neighborSet v \ {hT.treeParent u v} ∧ T.Adj v x ∧ x ≠ u ∧ ¬ T.Adj u x) := by
  rw [genTreeShift_def, rotateEdges_adj]

/-- Applying the generalized tree shift with `u = v` leaves `T` unchanged. -/
@[simp]
theorem IsTree.genTreeShift_self {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (u : V) :
    hT.genTreeShift u u = T :=
  T.rotateEdges_self u _

private lemma mem_neighborSet_sdiff_treeParent {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {u v w : V} (hne : u ≠ v) (hw : w ∈ T.neighborSet v \ {hT.treeParent u v}) :
    hT.IsChild u v w ∧ w ≠ u ∧ ¬ T.Adj u w := by
  rcases (hT.adj_iff_isChild_or_isChild (o := u)).mp hw.1 with hchild | hpar
  · have hlen := (hT.isChild_iff_adj_and_dist_eq.mp hchild).2
    have hwu : w ≠ u := by rintro rfl; simp at hlen
    have hnuw : ¬ T.Adj u w := fun hadj ↦ by
      rw [dist_eq_one_iff_adj.mpr hadj] at hlen
      have := hT.connected.pos_dist_of_ne hne
      omega
    exact ⟨hchild, hwu, hnuw⟩
  · exact absurd ((hT.treeParent_eq_iff hne.symm).mpr hpar).symm hw.2

/-- If `v` is a leaf of `T`, then `hT.genTreeShift u v = T`. -/
theorem IsTree.genTreeShift_eq_self_of_isLeaf {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (u : V) {v : V} (hv : T.IsLeaf v) :
    hT.genTreeShift u v = T := by
  by_cases huv : u = v
  · subst huv; simp
  · have hempty : T.neighborSet v \ {hT.treeParent u v} = ∅ :=
      Set.sdiff_eq_empty.mpr fun w hw ↦
        hv.eq_of_adj hw (hT.adj_treeParent (Ne.symm huv)).symm
    rw [genTreeShift_def, hempty, rotateEdges_empty]

/-- For `u ≠ v`, the neighbor set of `v` in `hT.genTreeShift u v` is `{hT.treeParent u v}`. -/
theorem IsTree.genTreeShift_neighborSet_v {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} (hne : u ≠ v) :
    (hT.genTreeShift u v).neighborSet v = {hT.treeParent u v} := by
  rw [genTreeShift_def, rotateEdges_neighborSet_v]
  have hsub : T.neighborSet v \ {hT.treeParent u v} ⊆
      T.neighborSet v \ insert u (T.neighborSet u) := fun w hw ↦ by
    have h := mem_neighborSet_sdiff_treeParent hT hne hw
    exact ⟨hw.1, fun hm ↦ hm.elim h.2.1 h.2.2⟩
  rw [Set.inter_eq_left.mpr hsub]
  ext w
  simp only [Set.mem_sdiff, mem_neighborSet, Set.mem_singleton_iff, not_and, not_not]
  constructor
  · rintro ⟨hvw, hmem⟩
    exact hmem hvw
  · rintro rfl
    exact ⟨(hT.adj_treeParent hne.symm).symm, fun _ ↦ rfl⟩

/-- For `u ≠ v`, the neighbor set of `u` in `hT.genTreeShift u v` is
`T.neighborSet u ∪ (T.neighborSet v \ {hT.treeParent u v})`. -/
theorem IsTree.genTreeShift_neighborSet_u {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} (hne : u ≠ v) :
    (hT.genTreeShift u v).neighborSet u =
      T.neighborSet u ∪ (T.neighborSet v \ {hT.treeParent u v}) := by
  rw [genTreeShift_def, rotateEdges_neighborSet_u]
  have hsub : T.neighborSet v \ {hT.treeParent u v} ⊆
      T.neighborSet v \ insert u (T.neighborSet u) := fun w hw ↦ by
    have h := mem_neighborSet_sdiff_treeParent hT hne hw
    exact ⟨hw.1, fun hm ↦ hm.elim h.2.1 h.2.2⟩
  rw [Set.inter_eq_left.mpr hsub]

/-- For `u ≠ v`, `v` is a leaf of `hT.genTreeShift u v`. -/
theorem IsTree.isLeaf_genTreeShift_right {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} (hne : u ≠ v) :
    (hT.genTreeShift u v).IsLeaf v :=
  isLeaf_iff_exists_neighborSet_eq_singleton.mpr
    ⟨hT.treeParent u v, hT.genTreeShift_neighborSet_v hne⟩

private def walkMapAvoid {V : Type*} {G H : SimpleGraph V} (v : V)
    (hadj : ∀ {x y : V}, x ≠ v → y ≠ v → G.Adj x y → H.Adj x y) :
    ∀ {a b : V} (p : G.Walk a b), v ∉ p.support → H.Walk a b
  | _, _, .nil, _ => .nil
  | _, _, .cons hxy p, hv =>
    .cons (hadj (fun h ↦ hv (h ▸ List.mem_cons_self))
      (fun h ↦ hv (List.mem_cons_of_mem _ (h ▸ p.start_mem_support))) hxy)
      (walkMapAvoid v hadj p (fun h ↦ hv (List.mem_cons_of_mem _ h)))

private lemma not_reachable_of_cut {V : Type*} {G : SimpleGraph V} {A : Set V} {a b : V}
    (ha : a ∈ A) (hb : b ∉ A) (hcut : ∀ x y, G.Adj x y → x ∈ A → y ∉ A → False) :
    ¬ G.Reachable a b := by
  rintro ⟨p⟩
  suffices ∀ {x y : V}, G.Walk x y → x ∈ A → y ∈ A from hb (this p ha)
  intro x y q
  induction q with
  | nil => exact id
  | @cons x z y hxz _ ih =>
    intro hx
    exact ih (by_contra fun hz ↦ hcut x z hxz hx hz)

private lemma adj_of_mem_sector_notMem_sector {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {o b x y : V} (hbo : b ≠ o) (hadj : T.Adj x y) (hx : x ∈ hT.sector o b)
    (hy : y ∉ hT.sector o b) :
    x = b ∧ y = hT.treeParent o b := by
  rcases (hT.adj_iff_isChild_or_isChild (o := o)).mp hadj with hxy | hyx
  · exact absurd (hT.isAncestor_trans hx hxy.isAncestor) hy
  · have hxne : x ≠ o := by
      rintro rfl
      rw [hT.mem_sector_iff, hT.isAncestor_root_iff] at hx
      exact hbo hx
    have hpar : y = hT.treeParent o x := ((hT.treeParent_eq_iff hxne).mpr hyx).symm
    rcases (hT.isAncestor_iff_eq_or_isAncestor_treeParent hxne).mp hx with rfl | hanc
    · exact ⟨rfl, hpar⟩
    · exact absurd (hpar ▸ hanc) hy

/-- The generalized tree shift `hT.genTreeShift u v` of a tree `T` is again a tree. -/
theorem IsTree.isTree_genTreeShift {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (u v : V) : (hT.genTreeShift u v).IsTree := by
  have : Nonempty V := hT.connected.nonempty
  by_cases huv : u = v
  · subst huv; simpa using hT
  · set T' := hT.genTreeShift u v
    have hadj_nv : ∀ {x y : V}, x ≠ v → y ≠ v → T.Adj x y → T'.Adj x y := fun {x y} hx hy hxy ↦
      (hT.genTreeShift_adj u v x y).mpr (Or.inl ⟨hxy, fun h ↦ h.elim (fun h1 ↦ hx h1.1)
        (fun h2 ↦ hy h2.1)⟩)
    have hreach : ∀ x : V, T'.Reachable u x := fun x ↦ by
      by_cases hxv : x = v
      · subst hxv
        have hp : hT.treeParent u x ∉ hT.sector u x :=
          fun hm ↦ (hT.isChild_treeParent (Ne.symm huv)).ne
            (hT.isAncestor_antisymm (hT.treeParent_isAncestor (Ne.symm huv)) hm)
        have hwalk : T'.Walk u (hT.treeParent u x) :=
          walkMapAvoid x hadj_nv (hT.uniquePath u (hT.treeParent u x)) fun hm ↦
            hp (hT.isAncestor_trans hm (hT.isAncestor_refl _ _))
        have hadj_pv : T'.Adj (hT.treeParent u x) x := by
          rw [T'.adj_comm, ← mem_neighborSet, hT.genTreeShift_neighborSet_v huv]
          exact Set.mem_singleton _
        exact ⟨hwalk.concat hadj_pv⟩
      · by_cases hxsec : x ∈ hT.sector u v
        · obtain ⟨w, ⟨hvw, hxw⟩, -⟩ :=
            (hT.mem_sector_ne_iff_existsUnique_child (o := u) (u := v) (v := x)).mp ⟨hxsec, hxv⟩
          have hwS : w ∈ T.neighborSet v \ {hT.treeParent u v} :=
            ⟨hvw.adj, fun hw ↦ by
              have hlen1 := hvw.vertexLength_eq
              have hlen2 := (hT.isChild_treeParent (Ne.symm huv)).vertexLength_eq
              rw [hw] at hlen1
              omega⟩
          have hadj_uw : T'.Adj u w := by
            rw [← mem_neighborSet, hT.genTreeShift_neighborSet_u huv]
            exact Or.inr hwS
          have hwalk : T'.Walk w x :=
            walkMapAvoid v hadj_nv (hT.uniquePath w x) fun hv ↦ by
              have h1 : T.dist u w + T.dist w x = T.dist u x :=
                hT.isAncestor_iff_dist_add_dist_eq.mp hxw
              have h2 : T.dist w v + T.dist v x = T.dist w x :=
                hT.dist_add_dist_eq_of_mem_uniquePath_support hv
              have h3 : T.dist u x ≤ T.dist u v + T.dist v x := hT.connected.dist_triangle
              have h4 : T.dist u w = T.dist u v + 1 :=
                (hT.isChild_iff_adj_and_dist_eq.mp hvw).2
              have h5 : T.dist w v = 1 := dist_eq_one_iff_adj.mpr hvw.adj.symm
              omega
          exact (Adj.reachable hadj_uw).trans ⟨hwalk⟩
        · have hwalk : T'.Walk u x :=
            walkMapAvoid v hadj_nv (hT.uniquePath u x) fun hv ↦ hxsec hv
          exact ⟨hwalk⟩
    have hconn : T'.Connected := ⟨fun a b ↦ (hreach a).symm.trans (hreach b)⟩
    refine ⟨hconn, isAcyclic_iff_forall_adj_isBridge.mpr fun a b hab ↦ ?_⟩
    by_cases hav : a = v
    · exact isBridge_iff.mpr (not_reachable_of_cut (A := {a}) (a := a) (b := b) rfl
        (hab.ne.symm) fun x y hxy hx hy ↦ by
          obtain ⟨hxy', hne⟩ := deleteEdges_adj.mp hxy
          subst hx
          have hxb : y = b := by
            have hy1 : y ∈ T'.neighborSet v := hav ▸ hxy'
            have hb1 : b ∈ T'.neighborSet v := hav ▸ hab
            rw [hT.genTreeShift_neighborSet_v huv] at hy1 hb1
            exact hy1.trans hb1.symm
          subst hxb; exact hne rfl)
    · by_cases hbv : b = v
      · rw [Sym2.eq_swap]
        exact isBridge_iff.mpr (not_reachable_of_cut (A := {b}) (a := b) (b := a) rfl
          (hab.ne) fun x y hxy hx hy ↦ by
            obtain ⟨hxy', hne⟩ := deleteEdges_adj.mp hxy
            subst hx
            have hxa : y = a := by
              have hy1 : y ∈ T'.neighborSet v := hbv ▸ hxy'
              have ha1 : a ∈ T'.neighborSet v := hbv ▸ hab.symm
              rw [hT.genTreeShift_neighborSet_v huv] at hy1 ha1
              exact hy1.trans ha1.symm
            subst hxa; exact hne rfl)
      · have hrot_bridge : ∀ {w : V}, w ∈ T.neighborSet v \ {hT.treeParent u v} →
            T'.IsBridge s(u, w) := fun {w} hw ↦ by
          have hchild := (mem_neighborSet_sdiff_treeParent hT huv hw).1
          have hwu := (mem_neighborSet_sdiff_treeParent hT huv hw).2.1
          rw [Sym2.eq_swap]
          refine isBridge_iff.mpr (not_reachable_of_cut (A := hT.sector u w) (a := w) (b := u)
            (hT.self_mem_sector u w) (fun hm ↦ hwu (hT.isAncestor_root_iff.mp hm))
            fun x y hxy hx hy ↦ ?_)
          obtain ⟨hxy', hne⟩ := deleteEdges_adj.mp hxy
          have hxv : x ≠ v := fun h ↦ hT.notMem_sector_of_isChild hchild (h ▸ hx)
          have hyv : y ≠ v := by
            intro hy_v
            have hx1 : x ∈ T'.neighborSet v := hy_v ▸ hxy'.symm
            rw [hT.genTreeShift_neighborSet_v huv] at hx1
            have h1 := hT.vertexLength_le_of_isAncestor hx
            have h2 := hchild.vertexLength_eq
            have h3 := (hT.isChild_treeParent (Ne.symm huv)).vertexLength_eq
            rw [hx1] at h1
            omega
          rcases (hT.genTreeShift_adj u v x y).mp hxy' with ⟨htxy, _⟩ |
              ⟨rfl, _, _, _, _⟩ | ⟨hyu, hyS, _, _, _⟩
          · obtain ⟨rfl, rfl⟩ := adj_of_mem_sector_notMem_sector hT hwu htxy hx hy
            exact hyv (hT.isAncestor_treeParent_of_isChild hchild)
          · exact hwu (hT.isAncestor_root_iff.mp hx)
          · have hcy := (mem_neighborSet_sdiff_treeParent hT huv hyS).1
            have hyw : x = w := by
              by_contra hne_xw
              exact Set.disjoint_left.mp (hT.disjoint_sector_of_isChild_ne hcy hchild hne_xw)
                (hT.self_mem_sector u x) hx
            rw [hyw, hyu] at hne
            exact hne (Set.mem_singleton_iff.mpr rfl)
        have hold_bridge : ∀ {a₀ b₀ : V}, hT.IsChild u a₀ b₀ → a₀ ≠ v → b₀ ≠ v →
            T'.IsBridge s(a₀, b₀) := fun {a₀ b₀} hchild ha₀v hb₀v ↦ by
          rw [Sym2.eq_swap]
          by_cases hvsec : v ∈ hT.sector u b₀
          · refine isBridge_iff.mpr (not_reachable_of_cut
              (A := hT.sector u b₀ \ (hT.sector u v \ {v})) (a := b₀) (b := a₀)
              ⟨hT.self_mem_sector u b₀, fun hm ↦ hb₀v (hT.isAncestor_antisymm hvsec hm.1)⟩
              (fun hm ↦ hT.notMem_sector_of_isChild hchild hm.1) fun x y hxy hx hy ↦ ?_)
            obtain ⟨hxy', hne⟩ := deleteEdges_adj.mp hxy
            have hxu : x ≠ u := fun h ↦
              hchild.ne_root (hT.isAncestor_root_iff.mp (h ▸ hx.1))
            have hx_nS : x ∉ T.neighborSet v \ {hT.treeParent u v} := fun hS ↦
              hx.2 ⟨(mem_neighborSet_sdiff_treeParent hT huv hS).1.isAncestor,
                (mem_neighborSet_sdiff_treeParent hT huv hS).1.ne.symm⟩
            by_cases hxv : x = v
            · have hy1 : y ∈ T'.neighborSet v := hxv ▸ hxy'
              rw [hT.genTreeShift_neighborSet_v huv] at hy1
              have hy_sec : y ∈ hT.sector u b₀ := by
                rcases (hT.isAncestor_iff_eq_or_isAncestor_treeParent (Ne.symm huv)).mp hvsec with
                    rfl | hanc
                · exact absurd rfl hb₀v
                · exact hy1 ▸ hanc
              have hy_nSv : y ∉ hT.sector u v := by
                rw [hy1]
                exact fun hm ↦ (hT.isChild_treeParent (Ne.symm huv)).ne
                  (hT.isAncestor_antisymm (hT.treeParent_isAncestor (Ne.symm huv)) hm)
              exact hy ⟨hy_sec, fun hm ↦ hy_nSv hm.1⟩
            · have hTxy : T.Adj x y := by
                rcases (hT.genTreeShift_adj u v x y).mp hxy' with ⟨htxy, _⟩ |
                    ⟨hx_u, _, _, _, _⟩ | ⟨_, hx_S, _, _, _⟩
                · exact htxy
                · exact absurd hx_u hxu
                · exact absurd hx_S hx_nS
              have hyn : y ∉ hT.sector u b₀ := by
                intro hyb
                have hyv_in : y ∈ hT.sector u v ∧ y ≠ v := by
                  by_contra hnot
                  exact hy ⟨hyb, hnot⟩
                have hyne : y ≠ u := fun h ↦
                  (Ne.symm huv) (hT.isAncestor_root_iff.mp (h ▸ hyv_in.1))
                rcases (hT.adj_iff_isChild_or_isChild (o := u)).mp hTxy with hxy_c | hyx_c
                · have hxv_in : x ∈ hT.sector u v := by
                    rcases (hT.isAncestor_iff_eq_or_isAncestor_treeParent hyne).mp hyv_in.1 with
                        rfl | hanc
                    · exact absurd rfl hyv_in.2
                    · rwa [← (hT.treeParent_eq_iff hyne).mpr hxy_c]
                  exact hx.2 ⟨hxv_in, hxv⟩
                · have hx_in : x ∈ hT.sector u v :=
                    hT.isAncestor_trans hyv_in.1 hyx_c.isAncestor
                  exact hx.2 ⟨hx_in, hxv⟩
              obtain ⟨rfl, rfl⟩ := adj_of_mem_sector_notMem_sector hT hchild.ne_root hTxy hx.1 hyn
              rw [hT.isAncestor_treeParent_of_isChild hchild] at hne
              exact hne (Set.mem_singleton_iff.mpr rfl)
          · refine isBridge_iff.mpr (not_reachable_of_cut (A := hT.sector u b₀) (a := b₀) (b := a₀)
              (hT.self_mem_sector u b₀) (hT.notMem_sector_of_isChild hchild)
              fun x y hxy hx hy ↦ ?_)
            obtain ⟨hxy', hne⟩ := deleteEdges_adj.mp hxy
            have hxu : x ≠ u := fun h ↦
              hchild.ne_root (hT.isAncestor_root_iff.mp (h ▸ hx))
            have hx_nS : x ∉ T.neighborSet v \ {hT.treeParent u v} := fun hS ↦ by
              have hvx := (mem_neighborSet_sdiff_treeParent hT huv hS).1
              have hxv : x ≠ u := hvx.ne_root
              rcases (hT.isAncestor_iff_eq_or_isAncestor_treeParent hxv).mp hx with rfl | hanc
              · exact ha₀v (hT.isAncestor_treeParent_of_isChild hvx ▸
                  hT.isAncestor_treeParent_of_isChild hchild).symm
              · rw [hT.isAncestor_treeParent_of_isChild hvx] at hanc
                exact hvsec hanc
            have hTxy : T.Adj x y := by
              rcases (hT.genTreeShift_adj u v x y).mp hxy' with ⟨htxy, _⟩ |
                  ⟨hx_u, _, _, _, _⟩ | ⟨_, hx_S, _, _, _⟩
              · exact htxy
              · exact absurd hx_u hxu
              · exact absurd hx_S hx_nS
            obtain ⟨rfl, rfl⟩ := adj_of_mem_sector_notMem_sector hT hchild.ne_root hTxy hx hy
            rw [hT.isAncestor_treeParent_of_isChild hchild] at hne
            exact hne (Set.mem_singleton_iff.mpr rfl)
        rcases (hT.genTreeShift_adj u v a b).mp hab with ⟨htab, _⟩ | ⟨rfl, hbS, _, _, _⟩ |
            ⟨rfl, haS, _, _, _⟩
        · rcases (hT.adj_iff_isChild_or_isChild (o := u)).mp htab with h1 | h2
          · exact hold_bridge h1 hav hbv
          · rw [Sym2.eq_swap]; exact hold_bridge h2 hbv hav
        · exact hrot_bridge hbS
        · rw [Sym2.eq_swap]; exact hrot_bridge haS

/-- A pair `(u, v)` is a **generalized tree shift (`GTS`) pair** in a locally finite tree `T`
if `u ≠ v` and every internal vertex on the unique `u–v` path has degree `2` in `T`. -/
def IsTree.IsGenTreeShiftPair {V : Type*} {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) (u v : V) : Prop :=
  u ≠ v ∧ ∀ x ∈ (hT.uniquePath u v).support, x ≠ u → x ≠ v → T.degree x = 2

/-- Definitional unfolding of `SimpleGraph.IsTree.IsGenTreeShiftPair`. -/
theorem IsTree.isGenTreeShiftPair_def {V : Type*} {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) (u v : V) :
    hT.IsGenTreeShiftPair u v =
      (u ≠ v ∧ ∀ x ∈ (hT.uniquePath u v).support, x ≠ u → x ≠ v → T.degree x = 2) := by
  rw [IsTree.IsGenTreeShiftPair]

/-- Symmetry of `SimpleGraph.IsTree.IsGenTreeShiftPair`. -/
theorem IsTree.isGenTreeShiftPair_symm {V : Type*} {T : SimpleGraph V} [T.LocallyFinite]
    {hT : T.IsTree} {u v : V} (huv : hT.IsGenTreeShiftPair u v) :
    hT.IsGenTreeShiftPair v u := by
  refine ⟨huv.1.symm, fun x hx hxv hxu ↦ huv.2 x ?_ hxu hxv⟩
  rwa [← hT.uniquePath_reverse u v, Walk.support_reverse, List.mem_reverse] at hx

private lemma isLeaf_genTreeShift_iff_of_ne {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {u v w : V} (hne : u ≠ v) (hwu : w ≠ u) (hwv : w ≠ v) :
    (hT.genTreeShift u v).IsLeaf w ↔ T.IsLeaf w := by
  set T' := hT.genTreeShift u v
  by_cases hwS : w ∈ T.neighborSet v \ {hT.treeParent u v}
  · have hnuw : ¬ T.Adj w u := fun h ↦
      (mem_neighborSet_sdiff_treeParent hT hne hwS).2.2 h.symm
    have hT'wu : T'.Adj w u := by
      rw [T'.adj_comm, ← mem_neighborSet, hT.genTreeShift_neighborSet_u hne]
      exact Or.inr hwS
    have hother : ∀ y : V, y ≠ u → y ≠ v → (T'.Adj w y ↔ T.Adj w y) := fun y hyu hyv ↦ by
      simp only [T', IsTree.genTreeShift_adj, hwv, hwu, hyv, hyu, false_and, or_self,
        not_false_eq_true, and_true, or_false]
    constructor
    · intro hl
      refine ⟨v, hwS.1.symm, fun y hy ↦ ?_⟩
      by_contra hyv
      have hyu : y ≠ u := fun h ↦ hnuw (h ▸ hy)
      have hT'wy : T'.Adj w y := (hother y hyu hyv).mpr hy
      exact hyu (hl.eq_of_adj hT'wy hT'wu)
    · intro hl
      refine ⟨u, hT'wu, fun y hy ↦ ?_⟩
      by_contra hyu
      have hyv : y ≠ v := fun h ↦ by
        have hwv' : w ∈ T'.neighborSet v := h ▸ hy.symm
        rw [hT.genTreeShift_neighborSet_v hne] at hwv'
        exact hwS.2 hwv'
      have hTwy : T.Adj w y := (hother y hyu hyv).mp hy
      exact hwS.1.symm |> fun hwv ↦ hyv (hl.eq_of_adj hTwy hwv)
  · have hadj_eq : ∀ y : V, T'.Adj w y ↔ T.Adj w y := fun y ↦ by
      by_cases hyu : y = u
      · subst hyu
        rw [T'.adj_comm, T.adj_comm, ← mem_neighborSet, ← mem_neighborSet,
          hT.genTreeShift_neighborSet_u hne]
        exact ⟨fun h ↦ h.resolve_right hwS, Or.inl⟩
      · by_cases hyv : y = v
        · subst hyv
          rw [T'.adj_comm, ← mem_neighborSet, hT.genTreeShift_neighborSet_v hne]
          constructor
          · rintro rfl; exact (hT.adj_treeParent hne.symm)
          · intro hvw
            by_contra hnot
            exact hwS ⟨hvw.symm, hnot⟩
        · simp only [T', IsTree.genTreeShift_adj, hwv, hwu, hyv, hyu, false_and, or_self,
            not_false_eq_true, and_true, or_false]
    simp only [isLeaf_iff, hadj_eq]

private lemma not_isLeaf_genTreeShift_left {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} (hne : u ≠ v) (hu : ¬ T.IsLeaf u) :
    ¬ (hT.genTreeShift u v).IsLeaf u := by
  intro hl
  apply hu
  have hsub : T.neighborSet u ⊆ (hT.genTreeShift u v).neighborSet u := by
    rw [hT.genTreeShift_neighborSet_u hne]; exact Set.subset_union_left
  obtain ⟨p⟩ := hT.connected u v
  cases p with
  | nil => exact absurd rfl hne
  | @cons _ w _ huw _ =>
    exact ⟨w, huw, fun y hy ↦ hl.subsingleton_neighborSet (hsub hy) (hsub huw)⟩

/-- If `u ≠ v` and neither `u` nor `v` is a leaf of `T`, then `v ∉ T.leafFinset` and
`(hT.genTreeShift u v).leafFinset = insert v T.leafFinset`. -/
theorem IsTree.leafFinset_genTreeShift_of_not_isLeaf {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) {u v : V} (hne : u ≠ v)
    (hu : ¬ T.IsLeaf u) (hv : ¬ T.IsLeaf v) :
    (hT.genTreeShift u v).leafFinset = insert v T.leafFinset ∧ v ∉ T.leafFinset := by
  refine ⟨?_, fun h ↦ hv (mem_leafFinset.mp h)⟩
  ext w
  simp only [mem_leafFinset, Finset.mem_insert]
  by_cases hwv : w = v
  · rw [hwv]
    exact iff_of_true (hT.isLeaf_genTreeShift_right hne) (Or.inl rfl)
  · by_cases hwu : w = u
    · rw [hwu]
      refine iff_of_false (not_isLeaf_genTreeShift_left hT hne hu) ?_
      rintro (huv | hl)
      · exact hne huv
      · exact hu hl
    · rw [isLeaf_genTreeShift_iff_of_ne hT hne hwu hwv]
      simp [hwv]

/-- When `u ≠ v` and neither `u` nor `v` is a leaf of `T`, `hT.genTreeShift u v` has strictly
one more leaf than `T`. -/
theorem IsTree.card_leafFinset_genTreeShift_of_not_isLeaf {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {u v : V} (hne : u ≠ v)
    (hu : ¬ T.IsLeaf u) (hv : ¬ T.IsLeaf v) :
    (hT.genTreeShift u v).leafFinset.card = T.leafFinset.card + 1 := by
  classical
  obtain ⟨hins, hnot⟩ := hT.leafFinset_genTreeShift_of_not_isLeaf hne hu hv
  rw [hins, Finset.card_insert_of_notMem hnot]

/-- When `u ≠ v` and neither `u` nor `v` is a leaf of `T`, `hT.genTreeShift u v` is not
isomorphic to `T`. -/
theorem IsTree.not_nonempty_iso_genTreeShift_of_not_isLeaf {V : Type*} [Finite V]
    {T : SimpleGraph V} (hT : T.IsTree) {u v : V} (hne : u ≠ v)
    (hu : ¬ T.IsLeaf u) (hv : ¬ T.IsLeaf v) :
    ¬ Nonempty (T ≃g hT.genTreeShift u v) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rintro ⟨e⟩
  have hcard : T.leafFinset.card = (hT.genTreeShift u v).leafFinset.card := by
    rw [card_leafFinset_eq_ncard_leafSet, card_leafFinset_eq_ncard_leafSet,
      ← e.image_leafSet, Set.ncard_image_of_injective _ e.injective]
  have hinc := hT.card_leafFinset_genTreeShift_of_not_isLeaf hne hu hv
  omega

/-- If `(u, v)` is a `GTS` pair and `u` is a leaf of `T`, then reversing the path between `u` and
`v` yields an isomorphism `T ≃g hT.genTreeShift u v`. -/
theorem IsTree.nonempty_iso_genTreeShift_of_isLeaf {V : Type*} {T : SimpleGraph V}
    [T.LocallyFinite] (hT : T.IsTree) {u v : V} (huv : hT.IsGenTreeShiftPair u v)
    (hu : T.IsLeaf u) :
    Nonempty (T ≃g hT.genTreeShift u v) := by
  classical
  set p := hT.uniquePath u v
  set k := T.dist u v
  have hk_len : p.length = k := hT.uniquePath_length_eq_dist u v
  have hk_pos : 0 < k := hT.connected.pos_dist_of_ne huv.1
  have hnodup : p.support.Nodup := (hT.uniquePath_isPath u v).support_nodup
  have hsupp_len : p.support.length = k + 1 := by rw [Walk.length_support, hk_len]
  have hget_mem : ∀ i : ℕ, (p.getVert i) ∈ p.support := fun i ↦
    Walk.getVert_mem_support p i
  have hidx_get : ∀ {i : ℕ}, i ≤ k → p.support.idxOf (p.getVert i) = i := fun {i} hi ↦ by
    have hi' : i < p.support.length := by omega
    have heq : p.getVert i = p.support[i] := by
      simpa [List.get_eq_getElem] using congrFun p.getVert_comp_val_eq_get_support ⟨i, hi'⟩
    rw [heq]
    exact List.Nodup.idxOf_getElem hnodup i hi'
  have hget_inj : ∀ {i j : ℕ}, i ≤ k → j ≤ k → p.getVert i = p.getVert j → i = j :=
    fun hi hj h ↦ by
      have := congrArg p.support.idxOf h
      rwa [hidx_get hi, hidx_get hj] at this
  let f : V → V := fun w ↦ if h : w ∈ p.support then p.getVert (k - p.support.idxOf w) else w
  have hf_get : ∀ {i : ℕ}, i ≤ k → f (p.getVert i) = p.getVert (k - i) := fun {i} hi ↦ by
    dsimp only [f]
    rw [dite_eq_left (hget_mem i), hidx_get hi]
  have hf_out : ∀ {w : V}, w ∉ p.support → f w = w := fun hw ↦ dite_eq_right hw
  have hf_invol : ∀ w : V, f (f w) = w := fun w ↦ by
    by_cases hw : w ∈ p.support
    · have hi : p.support.idxOf w ≤ k := by
        have := List.idxOf_lt_length_of_mem hw; omega
      have hidx_w : p.getVert (p.support.idxOf w) = w := p.getVert_support_idxOf hw
      have hfw : f w = p.getVert (k - p.support.idxOf w) := dite_eq_left hw
      rw [hfw, hf_get (by omega), show k - (k - p.support.idxOf w) = p.support.idxOf w by
        omega, hidx_w]
    · rw [hf_out hw, hf_out hw]
  have hp0 : p.getVert 0 = u := p.getVert_zero
  have hpk : p.getVert k = v := by rw [← hk_len]; exact p.getVert_length
  have hpar : hT.treeParent u v = p.getVert (k - 1) := by
    rw [hT.treeParent_eq_iff huv.1.symm, hT.isChild_iff_adj_and_dist_eq]
    have hadj : T.Adj (p.getVert (k - 1)) v := by
      simpa [show k - 1 + 1 = k by omega, hpk] using
        p.adj_getVert_succ (by omega : k - 1 < p.length)
    have hdist : T.dist u (p.getVert (k - 1)) = k - 1 := by
      have hsum := hT.dist_add_dist_eq_of_mem_uniquePath_support (hget_mem (k - 1))
      have h1 : T.dist (p.getVert (k - 1)) v = 1 := dist_eq_one_iff_adj.mpr hadj
      omega
    exact ⟨hadj, by omega⟩
  have hnbr_u : T.neighborSet u = {p.getVert 1} := by
    have hu1 : T.Adj u (p.getVert 1) := by
      simpa [hp0] using p.adj_getVert_succ (by omega : 0 < p.length)
    ext w
    simp only [mem_neighborSet, Set.mem_singleton_iff]
    exact ⟨fun hw ↦ hu.eq_of_adj hw hu1, fun h ↦ h ▸ hu1⟩
  have hnbr_mid : ∀ {i : ℕ}, 0 < i → i < k →
      T.neighborSet (p.getVert i) = {p.getVert (i - 1), p.getVert (i + 1)} := fun {i} hi0 hik ↦ by
    have hdeg : T.degree (p.getVert i) = 2 := huv.2 (p.getVert i) (hget_mem i)
      (fun h ↦ by have := hget_inj (by omega) (by omega) (h.trans hp0.symm); omega)
      (fun h ↦ by have := hget_inj (by omega) (by omega) (h.trans hpk.symm); omega)
    have hadj1 : T.Adj (p.getVert i) (p.getVert (i - 1)) := by
      simpa [show i - 1 + 1 = i by omega] using
        (p.adj_getVert_succ (by omega : i - 1 < p.length)).symm
    have hadj2 : T.Adj (p.getVert i) (p.getVert (i + 1)) :=
      p.adj_getVert_succ (by omega : i < p.length)
    have hne12 : p.getVert (i - 1) ≠ p.getVert (i + 1) := fun h ↦ by
      have := hget_inj (by omega) (by omega) h; omega
    have hsub : ({p.getVert (i - 1), p.getVert (i + 1)} : Finset V) ⊆
        T.neighborFinset (p.getVert i) := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton, mem_neighborFinset] at hz ⊢
      rcases hz with rfl | rfl <;> assumption
    have hcard : ({p.getVert (i - 1), p.getVert (i + 1)} : Finset V).card =
        (T.neighborFinset (p.getVert i)).card := by
      rw [Finset.card_pair hne12, card_neighborFinset_eq_degree, hdeg]
    have hfin := Finset.eq_of_subset_of_card_le hsub hcard.ge
    ext z
    have := Finset.ext_iff.mp hfin z
    simpa [mem_neighborSet, mem_neighborFinset] using this.symm
  have hT'_adj_supp : ∀ {i : ℕ}, i < k →
      (hT.genTreeShift u v).Adj (p.getVert i) (p.getVert (i + 1)) := fun {i} hi ↦ by
    have hadj : T.Adj (p.getVert i) (p.getVert (i + 1)) :=
      p.adj_getVert_succ (by omega : i < p.length)
    by_cases hi1 : i + 1 = k
    · have hik1 : i = k - 1 := by omega
      subst hik1
      rw [show k - 1 + 1 = k by omega, hpk, (hT.genTreeShift u v).adj_comm,
        ← mem_neighborSet, hT.genTreeShift_neighborSet_v huv.1, hpar]
      simp
    · have hne1 : p.getVert i ≠ v := fun h ↦ by
        have := hget_inj (by omega) (by omega) (h.trans hpk.symm); omega
      have hne2 : p.getVert (i + 1) ≠ v := fun h ↦ by
        have := hget_inj (by omega) (by omega) (h.trans hpk.symm); omega
      exact (hT.genTreeShift_adj u v _ _).mpr (Or.inl ⟨hadj, fun h ↦ h.elim
        (fun h1 ↦ hne1 h1.1) (fun h2 ↦ hne2 h2.1)⟩)
  have hmap : ∀ a b : V, T.Adj a b → (hT.genTreeShift u v).Adj (f a) (f b) := fun a b hab ↦ by
    by_cases ha : a ∈ p.support <;> by_cases hb : b ∈ p.support
    · obtain ⟨i, hi, rfl⟩ : ∃ i ≤ k, p.getVert i = a :=
        ⟨p.support.idxOf a, by have := List.idxOf_lt_length_of_mem ha; omega,
          p.getVert_support_idxOf ha⟩
      obtain ⟨j, hj, rfl⟩ : ∃ j ≤ k, p.getVert j = b :=
        ⟨p.support.idxOf b, by have := List.idxOf_lt_length_of_mem hb; omega,
          p.getVert_support_idxOf hb⟩
      rw [hf_get hi, hf_get hj]
      have hdiff : i + 1 = j ∨ j + 1 = i := by
        rcases eq_or_lt_of_le hi with rfl | hik
        · rcases eq_or_lt_of_le hj with rfl | hjk
          · exact absurd hab (T.loopless.irrefl _)
          · by_cases hj0 : j = 0
            · subst hj0
              have hmem : p.getVert k ∈ T.neighborSet u := by simpa [hp0] using hab.symm
              rw [hnbr_u, Set.mem_singleton_iff] at hmem
              have := hget_inj (by omega) (by omega) hmem
              omega
            · have hmem : p.getVert k ∈ T.neighborSet (p.getVert j) := hab.symm
              rw [hnbr_mid (Nat.pos_of_ne_zero hj0) hjk] at hmem
              rcases hmem with h1 | h2
              · have := hget_inj (by omega) (by omega) h1; omega
              · have := hget_inj (by omega) (by omega) h2; omega
        · by_cases hi0 : i = 0
          · subst hi0
            have hmem : p.getVert j ∈ T.neighborSet u := by simpa [hp0] using hab
            rw [hnbr_u, Set.mem_singleton_iff] at hmem
            have := hget_inj (by omega) (by omega) hmem
            omega
          · have hmem : p.getVert j ∈ T.neighborSet (p.getVert i) := hab
            rw [hnbr_mid (Nat.pos_of_ne_zero hi0) hik] at hmem
            rcases hmem with h1 | h2
            · have := hget_inj (by omega) (by omega) h1; omega
            · have := hget_inj (by omega) (by omega) h2; omega
      rcases hdiff with rfl | rfl
      · rw [show k - i = (k - (i + 1)) + 1 by omega]
        exact (hT'_adj_supp (by omega : k - (i + 1) < k)).symm
      · rw [show k - j = (k - (j + 1)) + 1 by omega]
        exact hT'_adj_supp (by omega : k - (j + 1) < k)
    · obtain ⟨i, hi, rfl⟩ : ∃ i ≤ k, p.getVert i = a :=
        ⟨p.support.idxOf a, by have := List.idxOf_lt_length_of_mem ha; omega,
          p.getVert_support_idxOf ha⟩
      have hik : i = k := by
        by_contra hne_ik
        have hik_lt : i < k := lt_of_le_of_ne hi hne_ik
        by_cases hi0 : i = 0
        · subst hi0
          have hmem : b ∈ T.neighborSet u := by simpa [hp0] using hab
          rw [hnbr_u, Set.mem_singleton_iff] at hmem
          exact hb (hmem ▸ hget_mem 1)
        · have hmem : b ∈ T.neighborSet (p.getVert i) := hab
          rw [hnbr_mid (Nat.pos_of_ne_zero hi0) hik_lt] at hmem
          rcases hmem with rfl | rfl <;> exact hb (hget_mem _)
      subst hik
      rw [hf_get le_rfl, hf_out hb, Nat.sub_self, hp0, ← mem_neighborSet,
        hT.genTreeShift_neighborSet_u huv.1]
      refine Or.inr ⟨by simpa [hpk] using hab, fun h ↦ hb ?_⟩
      rw [h, hpar]
      exact hget_mem (k - 1)
    · obtain ⟨j, hj, rfl⟩ : ∃ j ≤ k, p.getVert j = b :=
        ⟨p.support.idxOf b, by have := List.idxOf_lt_length_of_mem hb; omega,
          p.getVert_support_idxOf hb⟩
      have hjk : j = k := by
        by_contra hne_jk
        have hjk_lt : j < k := lt_of_le_of_ne hj hne_jk
        by_cases hj0 : j = 0
        · subst hj0
          have hmem : a ∈ T.neighborSet u := by simpa [hp0] using hab.symm
          rw [hnbr_u, Set.mem_singleton_iff] at hmem
          exact ha (hmem ▸ hget_mem 1)
        · have hmem : a ∈ T.neighborSet (p.getVert j) := hab.symm
          rw [hnbr_mid (Nat.pos_of_ne_zero hj0) hjk_lt] at hmem
          rcases hmem with rfl | rfl <;> exact ha (hget_mem _)
      subst hjk
      rw [hf_out ha, hf_get le_rfl, Nat.sub_self, hp0, (hT.genTreeShift u v).adj_comm,
        ← mem_neighborSet, hT.genTreeShift_neighborSet_u huv.1]
      refine Or.inr ⟨by simpa [hpk] using hab.symm, fun h ↦ ha ?_⟩
      rw [h, hpar]
      exact hget_mem (k - 1)
    · rw [hf_out ha, hf_out hb]
      have hau : a ≠ u := fun h ↦ ha (h ▸ p.start_mem_support)
      have hav : a ≠ v := fun h ↦ ha (h ▸ p.end_mem_support)
      have hbu : b ≠ u := fun h ↦ hb (h ▸ p.start_mem_support)
      have hbv : b ≠ v := fun h ↦ hb (h ▸ p.end_mem_support)
      exact (hT.genTreeShift_adj u v a b).mpr (Or.inl ⟨hab, fun h ↦ h.elim
        (fun h1 ↦ hav h1.1) (fun h2 ↦ hbv h2.1)⟩)
  have hS_not_mem : ∀ {w : V},
      w ∈ T.neighborSet v \ {hT.treeParent u v} → w ∉ p.support := by
    intro w hw hwp
    rcases (hT.adj_iff_isChild_or_isChild (o := u)).mp hw.1 with hc | hp
    · have h1 := (hT.isChild_iff_adj_and_dist_eq.mp hc).2
      have h2 := hT.dist_add_dist_eq_of_mem_uniquePath_support hwp
      omega
    · exact hw.2 ((hT.treeParent_eq_iff huv.1.symm).mpr hp).symm
  have hrev_fwd : ∀ x y : V, (hT.genTreeShift u v).Adj x y → T.Adj (f x) (f y) := by
    intro x y hxy
    have helper : ∀ a b : V, a = u → b ∈ T.neighborSet v \ {hT.treeParent u v} →
        T.Adj (f a) (f b) := by
      rintro a b rfl hbS
      rw [← hp0, hf_get (Nat.zero_le k), Nat.sub_zero, hpk, hf_out (hS_not_mem hbS)]
      exact hbS.1
    rcases (hT.genTreeShift_adj u v x y).mp hxy with ⟨htxy, hndel⟩ |
        ⟨hx_u, hyS, _, _, _⟩ | ⟨hy_u, hxS, _, _, _⟩
    · have hv_left : ∀ a b : V, T.Adj a b →
          ¬ (a = v ∧ b ∈ T.neighborSet v \ {hT.treeParent u v} ∧
              T.Adj v b ∧ b ≠ u ∧ ¬ T.Adj u b) →
          a = v → b = hT.treeParent u v := by
        intro a b hab hno hav
        rw [hav] at hab
        by_contra hne_p
        have hbS : b ∈ T.neighborSet v \ {hT.treeParent u v} := ⟨hab, hne_p⟩
        have hb_prop := mem_neighborSet_sdiff_treeParent hT huv.1 hbS
        exact hno ⟨hav, hbS, hab, hb_prop.2.1, hb_prop.2.2⟩
      have hx_not_v : x = v → y ∈ p.support := fun hxv ↦ by
        rw [hv_left x y htxy (fun h ↦ hndel (Or.inl h)) hxv, hpar]
        exact hget_mem (k - 1)
      have hy_not_v : y = v → x ∈ p.support := fun hyv ↦ by
        rw [hv_left y x htxy.symm (fun h ↦ hndel (Or.inr h)) hyv, hpar]
        exact hget_mem (k - 1)
      by_cases hx : x ∈ p.support <;> by_cases hy : y ∈ p.support
      · obtain ⟨i, hi, rfl⟩ : ∃ i ≤ k, p.getVert i = x :=
          ⟨p.support.idxOf x, by have := List.idxOf_lt_length_of_mem hx; omega,
            p.getVert_support_idxOf hx⟩
        obtain ⟨j, hj, rfl⟩ : ∃ j ≤ k, p.getVert j = y :=
          ⟨p.support.idxOf y, by have := List.idxOf_lt_length_of_mem hy; omega,
            p.getVert_support_idxOf hy⟩
        rw [hf_get hi, hf_get hj]
        have hdiff : i + 1 = j ∨ j + 1 = i := by
          rcases eq_or_lt_of_le hi with rfl | hik
          · rcases eq_or_lt_of_le hj with rfl | hjk
            · exact absurd htxy (T.loopless.irrefl _)
            · by_cases hj0 : j = 0
              · subst hj0
                have hmem : p.getVert k ∈ T.neighborSet u := by simpa [hp0] using htxy.symm
                rw [hnbr_u, Set.mem_singleton_iff] at hmem
                have := hget_inj (by omega) (by omega) hmem; omega
              · have hmem : p.getVert k ∈ T.neighborSet (p.getVert j) := htxy.symm
                rw [hnbr_mid (Nat.pos_of_ne_zero hj0) hjk] at hmem
                rcases hmem with h1 | h2
                · have := hget_inj (by omega) (by omega) h1; omega
                · have := hget_inj (by omega) (by omega) h2; omega
          · by_cases hi0 : i = 0
            · subst hi0
              have hmem : p.getVert j ∈ T.neighborSet u := by simpa [hp0] using htxy
              rw [hnbr_u, Set.mem_singleton_iff] at hmem
              have := hget_inj (by omega) (by omega) hmem; omega
            · have hmem : p.getVert j ∈ T.neighborSet (p.getVert i) := htxy
              rw [hnbr_mid (Nat.pos_of_ne_zero hi0) hik] at hmem
              rcases hmem with h1 | h2
              · have := hget_inj (by omega) (by omega) h1; omega
              · have := hget_inj (by omega) (by omega) h2; omega
        rcases hdiff with rfl | rfl
        · rw [show k - i = (k - (i + 1)) + 1 by omega]
          exact (p.adj_getVert_succ (by omega : k - (i + 1) < p.length)).symm
        · rw [show k - j = (k - (j + 1)) + 1 by omega]
          exact p.adj_getVert_succ (by omega : k - (j + 1) < p.length)
      · exfalso
        obtain ⟨i, hi, rfl⟩ : ∃ i ≤ k, p.getVert i = x :=
          ⟨p.support.idxOf x, by have := List.idxOf_lt_length_of_mem hx; omega,
            p.getVert_support_idxOf hx⟩
        rcases eq_or_lt_of_le hi with rfl | hik
        · exact hy (hx_not_v hpk)
        · by_cases hi0 : i = 0
          · subst hi0
            have hmem : y ∈ T.neighborSet u := by simpa [hp0] using htxy
            rw [hnbr_u, Set.mem_singleton_iff] at hmem
            exact hy (hmem ▸ hget_mem 1)
          · have hmem : y ∈ T.neighborSet (p.getVert i) := htxy
            rw [hnbr_mid (Nat.pos_of_ne_zero hi0) hik] at hmem
            rcases hmem with rfl | rfl <;> exact hy (hget_mem _)
      · exfalso
        obtain ⟨j, hj, rfl⟩ : ∃ j ≤ k, p.getVert j = y :=
          ⟨p.support.idxOf y, by have := List.idxOf_lt_length_of_mem hy; omega,
            p.getVert_support_idxOf hy⟩
        rcases eq_or_lt_of_le hj with rfl | hjk
        · exact hx (hy_not_v hpk)
        · by_cases hj0 : j = 0
          · subst hj0
            have hmem : x ∈ T.neighborSet u := by simpa [hp0] using htxy.symm
            rw [hnbr_u, Set.mem_singleton_iff] at hmem
            exact hx (hmem ▸ hget_mem 1)
          · have hmem : x ∈ T.neighborSet (p.getVert j) := htxy.symm
            rw [hnbr_mid (Nat.pos_of_ne_zero hj0) hjk] at hmem
            rcases hmem with rfl | rfl <;> exact hx (hget_mem _)
      · rw [hf_out hx, hf_out hy]; exact htxy
    · exact helper x y hx_u hyS
    · exact (helper y x hy_u hxS).symm
  have hrev : ∀ a b : V, (hT.genTreeShift u v).Adj (f a) (f b) → T.Adj a b := fun a b hab ↦ by
    simpa [hf_invol] using hrev_fwd (f a) (f b) hab
  exact ⟨{ toFun := f, invFun := f, left_inv := hf_invol, right_inv := hf_invol
           map_rel_iff' := fun {a b} ↦ ⟨hrev a b, hmap a b⟩ }⟩

end GeneralizedTreeShiftSection

/-! ### 3. The $\mathrm{GTS}_n$ Poset -/

section GTSPosetSection

/-- Graph isomorphism preserves `IsTree.treeParent`. -/
theorem Iso.treeParent_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.IsTree) (hH : H.IsTree) (e : G ≃g H) (o v : V) :
    e (hG.treeParent o v) = hH.treeParent (e o) (e v) := by
  by_cases hvo : v = o
  · subst hvo; simp
  · have hne : e v ≠ e o := e.injective.ne hvo
    symm
    rw [hH.treeParent_eq_iff hne, hH.isChild_iff_adj_and_dist_eq]
    have hc := hG.isChild_iff_adj_and_dist_eq.mp (hG.isChild_treeParent hvo)
    refine ⟨e.map_adj_iff.mpr hc.1, ?_⟩
    rw [e.dist_eq, e.dist_eq, hc.2]

private lemma iso_uniquePath_map {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.IsTree) (hH : H.IsTree) (e : G ≃g H) (u v : V) :
    (hG.uniquePath u v).map e.toHom = hH.uniquePath (e u) (e v) :=
  hH.uniquePath_eq_of_isPath ((hG.uniquePath_isPath u v).map e.injective)

/-- Graph isomorphism invariance of `IsTree.IsGenTreeShiftPair`. -/
theorem Iso.isGenTreeShiftPair_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    [G.LocallyFinite] [H.LocallyFinite] (hG : G.IsTree) (hH : H.IsTree) (e : G ≃g H)
    (u v : V) :
    hG.IsGenTreeShiftPair u v ↔ hH.IsGenTreeShiftPair (e u) (e v) := by
  rw [IsTree.isGenTreeShiftPair_def, IsTree.isGenTreeShiftPair_def]
  have hsupp : (hH.uniquePath (e u) (e v)).support =
      (hG.uniquePath u v).support.map e := by
    rw [← iso_uniquePath_map hG hH e u v, Walk.support_map]
    rfl
  constructor
  · rintro ⟨hne, hdeg⟩
    refine ⟨e.injective.ne hne, fun y hy hyu hyv ↦ ?_⟩
    rw [hsupp, List.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    rw [e.degree_eq x]
    exact hdeg x hx (fun h ↦ hyu (by rw [h])) (fun h ↦ hyv (by rw [h]))
  · rintro ⟨hne, hdeg⟩
    refine ⟨fun h ↦ hne (congrArg e h), fun x hx hxu hxv ↦ ?_⟩
    rw [← e.degree_eq x]
    exact hdeg (e x) (hsupp ▸ List.mem_map.mpr ⟨x, hx, rfl⟩)
      (e.injective.ne hxu) (e.injective.ne hxv)

/-- Graph isomorphism induces an isomorphism between generalized tree shifts. -/
def Iso.genTreeShift {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.IsTree) (hH : H.IsTree) (e : G ≃g H) (u v : V) :
    hG.genTreeShift u v ≃g hH.genTreeShift (e u) (e v) where
  toEquiv := e.toEquiv
  map_rel_iff' {a b} := by
    simp only [RelIso.coe_fn_toEquiv, IsTree.genTreeShift_adj,
      Set.mem_sdiff, mem_neighborSet, Set.mem_singleton_iff, e.map_adj_iff,
      e.injective.eq_iff, ne_eq, ← Iso.treeParent_eq hG hH e u v]

private lemma isGenTreeShiftPair_congr_locallyFinite {V : Type*} {T : SimpleGraph V}
    (inst1 inst2 : T.LocallyFinite) (hT : T.IsTree) (u v : V) :
    @IsTree.IsGenTreeShiftPair V T inst1 hT u v ↔
      @IsTree.IsGenTreeShiftPair V T inst2 hT u v := by
  have : inst1 = inst2 := Subsingleton.elim _ _
  subst this
  rfl

/-- Covering relation of Csikvári's **generalized tree shift poset** $\mathrm{GTS}_n$ on trees on
`V`: `GenTreeShiftCovers T₁ T₂` holds when `T₁` is a tree, `(u, v)` is a `GTS` pair of non-leaves
in `T₁`, and `T₂` is isomorphic to `hT₁.genTreeShift u v`. -/
def GenTreeShiftCovers {V : Type*} [Fintype V] (T₁ T₂ : SimpleGraph V) : Prop := by
  classical
  exact ∃ (hT₁ : T₁.IsTree) (u v : V),
    hT₁.IsGenTreeShiftPair u v ∧ ¬ T₁.IsLeaf u ∧ ¬ T₁.IsLeaf v ∧
      Nonempty (T₂ ≃g hT₁.genTreeShift u v)

/-- Unfolding of `SimpleGraph.GenTreeShiftCovers` with any `[T₁.LocallyFinite]` instance. -/
theorem genTreeShiftCovers_def {V : Type*} [Fintype V] (T₁ T₂ : SimpleGraph V)
    [T₁.LocallyFinite] :
    GenTreeShiftCovers T₁ T₂ ↔
      ∃ (hT₁ : T₁.IsTree) (u v : V),
        hT₁.IsGenTreeShiftPair u v ∧ ¬ T₁.IsLeaf u ∧ ¬ T₁.IsLeaf v ∧
          Nonempty (T₂ ≃g hT₁.genTreeShift u v) := by
  classical
  rw [GenTreeShiftCovers]
  constructor <;> rintro ⟨hT₁, u, v, hp, hu, hv, he⟩ <;> exact ⟨hT₁, u, v,
    (isGenTreeShiftPair_congr_locallyFinite _ _ hT₁ u v).mp hp, hu, hv, he⟩

/-- Introducing `GenTreeShiftCovers T (hT.genTreeShift u v)` directly from a `GTS` pair of
non-leaves `(u, v)`. -/
theorem IsTree.genTreeShiftCovers_genTreeShift {V : Type*} [Fintype V] {T : SimpleGraph V}
    [T.LocallyFinite] (hT : T.IsTree) {u v : V} (huv : hT.IsGenTreeShiftPair u v)
    (hu : ¬ T.IsLeaf u) (hv : ¬ T.IsLeaf v) :
    GenTreeShiftCovers T (hT.genTreeShift u v) :=
  (genTreeShiftCovers_def T (hT.genTreeShift u v)).mpr ⟨hT, u, v, huv, hu, hv, ⟨Iso.refl⟩⟩

/-- If `GenTreeShiftCovers T₁ T₂`, then `T₁` is a tree. -/
theorem GenTreeShiftCovers.isTree_left {V : Type*} [Fintype V] {T₁ T₂ : SimpleGraph V}
    (h : GenTreeShiftCovers T₁ T₂) : T₁.IsTree := by
  classical
  exact ((genTreeShiftCovers_def T₁ T₂).mp h).1

/-- If `GenTreeShiftCovers T₁ T₂`, then `T₂` is a tree. -/
theorem GenTreeShiftCovers.isTree_right {V : Type*} [Fintype V] {T₁ T₂ : SimpleGraph V}
    (h : GenTreeShiftCovers T₁ T₂) : T₂.IsTree := by
  classical
  obtain ⟨hT₁, u, v, _, _, _, ⟨e⟩⟩ := (genTreeShiftCovers_def T₁ T₂).mp h
  exact e.symm.isTree_iff.mp (hT₁.isTree_genTreeShift u v)

/-- Every covering step `GenTreeShiftCovers T₁ T₂` strictly increases the leaf count by `1`. -/
theorem GenTreeShiftCovers.card_leafFinset {V : Type*} [Fintype V] {T₁ T₂ : SimpleGraph V}
    (h : GenTreeShiftCovers T₁ T₂) :
    T₂.leafFinset.card = T₁.leafFinset.card + 1 := by
  classical
  obtain ⟨hT₁, u, v, huv, hu, hv, ⟨e⟩⟩ := (genTreeShiftCovers_def T₁ T₂).mp h
  have hcard : T₂.leafFinset.card = (hT₁.genTreeShift u v).leafFinset.card := by
    rw [card_leafFinset_eq_ncard_leafSet, card_leafFinset_eq_ncard_leafSet,
      ← e.image_leafSet, Set.ncard_image_of_injective _ e.injective]
  rw [hcard, hT₁.card_leafFinset_genTreeShift_of_not_isLeaf huv.1 hu hv]

/-- No covering step `GenTreeShiftCovers T₁ T₂` admits an isomorphism `T₁ ≃g T₂`. -/
theorem GenTreeShiftCovers.not_nonempty_iso {V : Type*} [Fintype V] {T₁ T₂ : SimpleGraph V}
    (h : GenTreeShiftCovers T₁ T₂) : ¬ Nonempty (T₁ ≃g T₂) := by
  rintro ⟨e⟩
  have hcard : T₁.leafFinset.card = T₂.leafFinset.card := by
    rw [card_leafFinset_eq_ncard_leafSet, card_leafFinset_eq_ncard_leafSet,
      ← e.image_leafSet, Set.ncard_image_of_injective _ e.injective]
  have hstep := h.card_leafFinset
  omega

/-- Left isomorphism invariance of `GenTreeShiftCovers`. -/
theorem GenTreeShiftCovers.iso_left {V : Type*} [Fintype V] {T₁' T₁ T₂ : SimpleGraph V}
    (e : T₁' ≃g T₁) (h : GenTreeShiftCovers T₁ T₂) :
    GenTreeShiftCovers T₁' T₂ := by
  classical
  obtain ⟨hT₁, u, v, huv, hu, hv, ⟨f⟩⟩ := (genTreeShiftCovers_def T₁ T₂).mp h
  have hT₁' : T₁'.IsTree := e.symm.isTree_iff.mp hT₁
  have hpair : hT₁'.IsGenTreeShiftPair (e.symm u) (e.symm v) :=
    (Iso.isGenTreeShiftPair_iff hT₁' hT₁ e (e.symm u) (e.symm v)).mpr (by simpa using huv)
  have hu' : ¬ T₁'.IsLeaf (e.symm u) := fun hl ↦ hu ((e.symm.isLeaf_iff u).mpr hl)
  have hv' : ¬ T₁'.IsLeaf (e.symm v) := fun hl ↦ hv ((e.symm.isLeaf_iff v).mpr hl)
  have hiso : T₂ ≃g hT₁'.genTreeShift (e.symm u) (e.symm v) :=
    f.trans ((Iso.genTreeShift hT₁ hT₁' e.symm u v).trans (by
      simpa using (Iso.refl : hT₁'.genTreeShift (e.symm u) (e.symm v) ≃g _)))
  exact (genTreeShiftCovers_def T₁' T₂).mpr ⟨hT₁', e.symm u, e.symm v, hpair, hu', hv', ⟨hiso⟩⟩

/-- Right isomorphism invariance of `GenTreeShiftCovers`. -/
theorem GenTreeShiftCovers.iso_right {V : Type*} [Fintype V] {T₁ T₂ T₂' : SimpleGraph V}
    (h : GenTreeShiftCovers T₁ T₂) (e : T₂ ≃g T₂') :
    GenTreeShiftCovers T₁ T₂' := by
  classical
  obtain ⟨hT₁, u, v, huv, hu, hv, ⟨f⟩⟩ := (genTreeShiftCovers_def T₁ T₂).mp h
  exact (genTreeShiftCovers_def T₁ T₂').mpr ⟨hT₁, u, v, huv, hu, hv, ⟨e.symm.trans f⟩⟩

/-- The **generalized tree shift partial order** $\mathrm{GTS}_n$ up to graph isomorphism:
`GenTreeShiftLE T₁ T₂` holds iff `T₁ ≃g T₂` or `T₂` is reachable from `T₁` by a nonempty chain of
`GenTreeShiftCovers` steps. -/
def GenTreeShiftLE {V : Type*} [Fintype V] (T₁ T₂ : SimpleGraph V) : Prop :=
  Nonempty (T₁ ≃g T₂) ∨ Relation.TransGen GenTreeShiftCovers T₁ T₂

/-- Definitional unfolding of `SimpleGraph.GenTreeShiftLE`. -/
theorem genTreeShiftLE_def {V : Type*} [Fintype V] (T₁ T₂ : SimpleGraph V) :
    GenTreeShiftLE T₁ T₂ =
      (Nonempty (T₁ ≃g T₂) ∨ Relation.TransGen GenTreeShiftCovers T₁ T₂) := by
  rw [GenTreeShiftLE]

/-- Reflexivity of `SimpleGraph.GenTreeShiftLE`. -/
theorem GenTreeShiftLE.refl {V : Type*} [Fintype V] (T : SimpleGraph V) :
    GenTreeShiftLE T T :=
  Or.inl ⟨Iso.refl⟩

/-- Inclusion of `GenTreeShiftCovers` into `GenTreeShiftLE`. -/
theorem GenTreeShiftLE.of_covers {V : Type*} [Fintype V] {T₁ T₂ : SimpleGraph V}
    (h : GenTreeShiftCovers T₁ T₂) : GenTreeShiftLE T₁ T₂ :=
  Or.inr (.single h)

private lemma transGen_genTreeShiftCovers_iso_left {V : Type*} [Fintype V]
    {T₁' T₁ T₂ : SimpleGraph V} (e : T₁' ≃g T₁) (h : Relation.TransGen GenTreeShiftCovers T₁ T₂) :
    Relation.TransGen GenTreeShiftCovers T₁' T₂ := by
  induction h using Relation.TransGen.head_induction_on with
  | single hc => exact .single (hc.iso_left e)
  | @head a b hstep hrest _ => exact .head (hstep.iso_left e) hrest

private lemma transGen_genTreeShiftCovers_iso_right {V : Type*} [Fintype V]
    {T₁ T₂ T₂' : SimpleGraph V} (h : Relation.TransGen GenTreeShiftCovers T₁ T₂) (e : T₂ ≃g T₂') :
    Relation.TransGen GenTreeShiftCovers T₁ T₂' := by
  induction h with
  | single hc => exact .single (hc.iso_right e)
  | @tail a b hrest hc _ => exact .tail hrest (hc.iso_right e)

/-- Transitivity of `SimpleGraph.GenTreeShiftLE`. -/
theorem GenTreeShiftLE.trans {V : Type*} [Fintype V] {T₁ T₂ T₃ : SimpleGraph V}
    (h₁₂ : GenTreeShiftLE T₁ T₂) (h₂₃ : GenTreeShiftLE T₂ T₃) :
    GenTreeShiftLE T₁ T₃ := by
  rcases h₁₂ with ⟨⟨e₁₂⟩⟩ | h₁₂ <;> rcases h₂₃ with ⟨⟨e₂₃⟩⟩ | h₂₃
  · exact Or.inl ⟨e₁₂.trans e₂₃⟩
  · exact Or.inr (transGen_genTreeShiftCovers_iso_left e₁₂ h₂₃)
  · exact Or.inr (transGen_genTreeShiftCovers_iso_right h₁₂ e₂₃)
  · exact Or.inr (h₁₂.trans h₂₃)

/-- Left isomorphism invariance of `SimpleGraph.GenTreeShiftLE`. -/
theorem GenTreeShiftLE.iso_left {V : Type*} [Fintype V] {T₁' T₁ T₂ : SimpleGraph V}
    (e : T₁' ≃g T₁) (h : GenTreeShiftLE T₁ T₂) : GenTreeShiftLE T₁' T₂ :=
  GenTreeShiftLE.trans (Or.inl ⟨e⟩) h

/-- Right isomorphism invariance of `SimpleGraph.GenTreeShiftLE`. -/
theorem GenTreeShiftLE.iso_right {V : Type*} [Fintype V] {T₁ T₂ T₂' : SimpleGraph V}
    (h : GenTreeShiftLE T₁ T₂) (e : T₂ ≃g T₂') : GenTreeShiftLE T₁ T₂' :=
  GenTreeShiftLE.trans h (Or.inl ⟨e⟩)

/-- If `GenTreeShiftLE T₁ T₂`, then `T₁.IsTree ↔ T₂.IsTree`. -/
theorem GenTreeShiftLE.isTree_iff {V : Type*} [Fintype V] {T₁ T₂ : SimpleGraph V}
    (h : GenTreeShiftLE T₁ T₂) : T₁.IsTree ↔ T₂.IsTree := by
  rcases h with ⟨⟨e⟩⟩ | htr
  · exact e.isTree_iff
  · induction htr with
    | single hc => exact ⟨fun _ ↦ hc.isTree_right, fun _ ↦ hc.isTree_left⟩
    | tail _ hc ih => exact ⟨fun _ ↦ hc.isTree_right, fun _ ↦ ih.mpr hc.isTree_left⟩

/-- Every `GenTreeShiftLE T₁ T₂` relation preserves or increases the leaf count. -/
theorem GenTreeShiftLE.card_leafFinset_le {V : Type*} [Fintype V] {T₁ T₂ : SimpleGraph V}
    (h : GenTreeShiftLE T₁ T₂) : T₁.leafFinset.card ≤ T₂.leafFinset.card := by
  rcases h with ⟨⟨e⟩⟩ | htr
  · rw [card_leafFinset_eq_ncard_leafSet, card_leafFinset_eq_ncard_leafSet,
      ← e.image_leafSet, Set.ncard_image_of_injective _ e.injective]
  · induction htr with
    | single hc => rw [hc.card_leafFinset]; omega
    | tail _ hc ih => rw [hc.card_leafFinset]; omega

/-- Any non-isomorphic `GenTreeShiftLE T₁ T₂` relation strictly increases the leaf count. -/
theorem GenTreeShiftLE.card_leafFinset_lt_of_not_iso {V : Type*} [Fintype V]
    {T₁ T₂ : SimpleGraph V} (h : GenTreeShiftLE T₁ T₂) (hnot : ¬ Nonempty (T₁ ≃g T₂)) :
    T₁.leafFinset.card < T₂.leafFinset.card := by
  rcases h with hIso | htr
  · exact absurd hIso hnot
  · induction htr with
    | single hc => rw [hc.card_leafFinset]; omega
    | tail _ hc ih =>
      have hc_le : ∀ {A B : SimpleGraph V},
          Relation.TransGen GenTreeShiftCovers A B → A.leafFinset.card < B.leafFinset.card := by
        intro A B hab
        induction hab with
        | single h1 => rw [h1.card_leafFinset]; omega
        | tail _ h1 ih1 => rw [h1.card_leafFinset]; omega
      exact lt_trans (hc_le ‹_›) (by rw [hc.card_leafFinset]; omega)

/-- Antisymmetry of `SimpleGraph.GenTreeShiftLE` up to graph isomorphism. -/
theorem GenTreeShiftLE.antisymm {V : Type*} [Fintype V] {T₁ T₂ : SimpleGraph V}
    (h₁₂ : GenTreeShiftLE T₁ T₂) (h₂₁ : GenTreeShiftLE T₂ T₁) :
    Nonempty (T₁ ≃g T₂) := by
  by_contra hnot
  have h1 : T₁.leafFinset.card < T₂.leafFinset.card := h₁₂.card_leafFinset_lt_of_not_iso hnot
  have h2 : T₂.leafFinset.card ≤ T₁.leafFinset.card := h₂₁.card_leafFinset_le
  omega

/-- Cover sharpness in $\mathrm{GTS}_n$: if `GenTreeShiftCovers T₁ T₂`, there is no tree `T'`
strictly between `T₁` and `T₂` up to graph isomorphism. -/
theorem GenTreeShiftCovers.no_strict_between {V : Type*} [Fintype V] {T₁ T₂ : SimpleGraph V}
    (h : GenTreeShiftCovers T₁ T₂) :
    ¬ ∃ T' : SimpleGraph V,
      GenTreeShiftLE T₁ T' ∧ GenTreeShiftLE T' T₂ ∧
        ¬ Nonempty (T₁ ≃g T') ∧ ¬ Nonempty (T' ≃g T₂) := by
  rintro ⟨T', h1, h2, hni1, hni2⟩
  have hlt1 := h1.card_leafFinset_lt_of_not_iso hni1
  have hlt2 := h2.card_leafFinset_lt_of_not_iso hni2
  have hstep := h.card_leafFinset
  omega

end GTSPosetSection

end SimpleGraph


