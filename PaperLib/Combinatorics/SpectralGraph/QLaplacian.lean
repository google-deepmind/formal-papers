/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.MatchingEnumeration.Basic
public import PaperLib.RepresentationTheory.Symmetric.HookCharacter
public import PaperLib.RepresentationTheory.SymmetricGroup.Immanant
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Data.Nat.Choose.Sum
import TauCeti.GroupTheory.Perm.Partition

/-!
# The $q$-Laplacian, Matching Polynomials, and Tree Immanant Expansion

This module develops the $q$-Laplacian matrix $L_q(G)$ of a finite simple graph, canonical
two-cycle involutions in $\mathfrak{S}_n$, matching and binomial-inverted $q$-Laplacian
polynomials, and the tree matching expansion of $\mathrm{Imm}^\mu(L_q(T))$:

1. **The $q$-Laplacian (`SimpleGraph.qLaplacian`)**: $L_q(G) = I + q^2(D(G) - I) - q A(G)$,
   specializing to $L(G)$ at $q = 1$ and $I$ at $q = 0$, together with ring-homomorphism and
   graph-isomorphism compatibility.
2. **Canonical involutions (`Equiv.Perm.twoCyclePerm`, `Equiv.Perm.twoCyclePartition`)**: canonical
   product of $j$ disjoint $2$-cycles in $\mathfrak{S}_n$ ($2j \le n$), cycle type $(2^j)$, sign
   $(-1)^j$, partition type $(2^j, 1^{n-2j})$, and Specht character conjugation invariance.
3. **Matching and $q$-Laplacian polynomials (`SimpleGraph.matchingCoeffPoly`,
   `SimpleGraph.qLaplacianPoly`, `SimpleGraph.qLaplacianGenPoly`)**: matching-permutation
   bijection `SimpleGraph.matchingFinsetsEquivMatchingPerms`, $m_j^G(t)$,
   $a_i^G(t) = \sum_{j=i}^{\lfloor n/2 \rfloor} (-1)^{j-i} \binom{j}{i} m_j^G(t)$,
   binomial inversion, bivariate generating polynomial $P_G(y)$, and isomorphism invariance.
4. **Tree immanant expansion (`SimpleGraph.IsTree.spechtImmanant_qLaplacian_eq`)**: proof that
   graph-compatible permutations on acyclic graphs are matching involutions, expanding
   $\mathrm{Imm}^\mu(L_q(T))$ in $a_i^T(q^2)$ and $\chi^\mu(\pi_j)$.

## References

* Arbind Kumar Lal, Mukesh Kumar Nagar, Sivaramakrishnan Sivasubramanian, *Inequalities among
  two rowed immanants of the $q$-Laplacian of Trees and Odd height peaks in generalized Dyck
  paths*, arXiv:2307.15985 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators Matrix

/-! ### 1. The $q$-Laplacian Matrix -/

namespace SimpleGraph

section QLaplacian

variable {V W R S : Type*} [Fintype V] [DecidableEq V] [CommRing R]

/-- The $q$-Laplacian matrix $L_q(G) = I + q^2 (D(G) - I) - q A(G)$ of a finite simple graph `G`
over a commutative ring `R`. -/
def qLaplacian (G : SimpleGraph V) [DecidableRel G.Adj] (q : R) : Matrix V V R :=
  1 + q ^ 2 • (G.degMatrix R - 1) - q • G.adjMatrix R

/-- Definitional unfolding of `SimpleGraph.qLaplacian`. -/
theorem qLaplacian_def (G : SimpleGraph V) [DecidableRel G.Adj] (q : R) :
    G.qLaplacian q = 1 + q ^ 2 • (G.degMatrix R - 1) - q • G.adjMatrix R := (rfl)

@[simp]
theorem qLaplacian_apply_same (G : SimpleGraph V) [DecidableRel G.Adj] (q : R) (i : V) :
    G.qLaplacian q i i = 1 + ((G.degree i : R) - 1) * q ^ 2 := by
  simp [qLaplacian_def, degMatrix, adjMatrix, mul_comm]

@[simp]
theorem qLaplacian_apply_of_ne (G : SimpleGraph V) [DecidableRel G.Adj] (q : R) {i j : V}
    (hij : i ≠ j) :
    G.qLaplacian q i j = if G.Adj i j then -q else 0 := by
  simp [qLaplacian_def, degMatrix, adjMatrix, hij, Matrix.one_apply_ne hij]
  split_ifs <;> ring

/-- The $q$-Laplacian matrix is symmetric. -/
theorem isSymm_qLaplacian (G : SimpleGraph V) [DecidableRel G.Adj] (q : R) :
    (G.qLaplacian q).IsSymm := by
  ext i j
  rcases eq_or_ne i j with rfl | hij
  · rfl
  · simp [hij, hij.symm, G.adj_comm]

@[simp]
theorem qLaplacian_one (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.qLaplacian (1 : R) = G.lapMatrix R := by
  rw [qLaplacian_def, lapMatrix]
  simp [one_smul]

@[simp]
theorem qLaplacian_zero (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.qLaplacian (0 : R) = 1 := by
  rw [qLaplacian_def]
  simp

/-- Applying a ring homomorphism entrywise to `G.qLaplacian q` yields `G.qLaplacian (f q)`. -/
theorem map_qLaplacian [CommRing S] (G : SimpleGraph V) [DecidableRel G.Adj] (f : R →+* S)
    (q : R) :
    (G.qLaplacian q).map f = G.qLaplacian (f q) := by
  ext i j
  rcases eq_or_ne i j with rfl | hij
  · simp
  · simp [hij, apply_ite f]

/-- Graph isomorphism compatibility for `SimpleGraph.qLaplacian`. -/
theorem Iso.submatrix_qLaplacian [Fintype W] [DecidableEq W] {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (q : R) :
    (H.qLaplacian q).submatrix e e = G.qLaplacian q := by
  ext i j
  rcases eq_or_ne i j with rfl | hij
  · simp [e.degree_eq i]
  · simp [hij, e.injective.ne hij, e.map_adj_iff]

end QLaplacian

end SimpleGraph

/-! ### 2. Canonical Two-Cycle Involutions in $\mathfrak{S}_n$ -/

namespace Equiv.Perm

private def twoCycleSwapList (n j : ℕ) : List (Equiv.Perm (Fin n)) :=
  (List.range j).map fun t ↦
    if h : 2 * t + 1 < n then Equiv.swap ⟨2 * t, by omega⟩ ⟨2 * t + 1, h⟩ else 1

/-- Canonical involution in `Equiv.Perm (Fin n)` consisting of `j` disjoint $2$-cycles
`(2 * t, 2 * t + 1)` for `t < j` when `2 * j ≤ n`, and `1` when `n < 2 * j`. -/
def twoCyclePerm (n j : ℕ) : Equiv.Perm (Fin n) :=
  if 2 * j ≤ n then (twoCycleSwapList n j).prod else 1

/-- Definitional unfolding of `Equiv.Perm.twoCyclePerm`. -/
theorem twoCyclePerm_def (n j : ℕ) :
    twoCyclePerm n j =
      if 2 * j ≤ n then
        ((List.range j).map fun t ↦
          if h : 2 * t + 1 < n then Equiv.swap ⟨2 * t, by omega⟩ ⟨2 * t + 1, h⟩
          else (1 : Equiv.Perm (Fin n))).prod
      else 1 := (rfl)

@[simp]
theorem twoCyclePerm_eq_one_of_lt {n j : ℕ} (h : n < 2 * j) : twoCyclePerm n j = 1 := by
  rw [twoCyclePerm_def, ite_eq_right (not_le.mpr h)]

@[simp]
theorem twoCyclePerm_zero (n : ℕ) : twoCyclePerm n 0 = 1 := by
  simp [twoCyclePerm_def]

private theorem twoCycleSwapList_isCycle {n j : ℕ} (hjn : 2 * j ≤ n) {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ twoCycleSwapList n j) : σ.IsCycle := by
  simp only [twoCycleSwapList, List.mem_map, List.mem_range] at hσ
  obtain ⟨t, ht, rfl⟩ := hσ
  have htn : 2 * t + 1 < n := by omega
  rw [dite_eq_left htn]
  exact isCycle_swap (by simp [Fin.ext_iff])

private theorem twoCycleSwapList_pairwise_disjoint {n j : ℕ} (hjn : 2 * j ≤ n) :
    (twoCycleSwapList n j).Pairwise Disjoint := by
  rw [twoCycleSwapList, List.pairwise_map]
  refine List.Pairwise.imp_of_mem (R := (· < ·)) (fun {t₁ t₂} ht₁ ht₂ hlt ↦ ?_)
    (by
      rw [List.pairwise_iff_getElem]
      intro i₁ i₂ _ _ hi
      simp [hi])
  rw [List.mem_range] at ht₁ ht₂
  have h1 : 2 * t₁ + 1 < n := by omega
  have h2 : 2 * t₂ + 1 < n := by omega
  rw [dite_eq_left h1, dite_eq_left h2]
  intro x
  by_cases hx1 : x = ⟨2 * t₁, by omega⟩ ∨ x = ⟨2 * t₁ + 1, h1⟩
  · right
    rcases hx1 with rfl | rfl <;> apply Equiv.swap_apply_of_ne_of_ne <;>
      simp [Fin.ext_iff] <;> omega
  · left
    push Not at hx1
    exact Equiv.swap_apply_of_ne_of_ne hx1.1 hx1.2

/-- The cycle type of `twoCyclePerm n j` is `j` parts of size `2` whenever `2 * j ≤ n`. -/
theorem twoCyclePerm_cycleType {n j : ℕ} (hjn : 2 * j ≤ n) :
    (twoCyclePerm n j).cycleType = Multiset.replicate j 2 := by
  have hdef : twoCyclePerm n j = (twoCycleSwapList n j).prod := by
    change (if 2 * j ≤ n then (twoCycleSwapList n j).prod else 1) = _
    rw [ite_eq_left hjn]
  rw [hdef]
  have hct := Equiv.Perm.cycleType_eq (twoCycleSwapList n j) rfl
    (fun σ hσ ↦ twoCycleSwapList_isCycle hjn hσ) (twoCycleSwapList_pairwise_disjoint hjn)
  rw [hct]
  have hmap : (twoCycleSwapList n j).map (Finset.card ∘ supportFinset) =
      List.replicate j 2 := by
    rw [twoCycleSwapList, List.map_map]
    refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
    simp only [List.length_map, List.length_range] at hi1
    have hin : 2 * i + 1 < n := by omega
    simp [Function.comp_def, hin]
  rw [hmap, Multiset.coe_replicate]

/-- `twoCyclePerm n j` is an involution (`(twoCyclePerm n j) ^ 2 = 1`). -/
@[simp]
theorem twoCyclePerm_sq (n j : ℕ) : twoCyclePerm n j ^ 2 = 1 := by
  by_cases hjn : 2 * j ≤ n
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rw [pow_prime_eq_one_iff, twoCyclePerm_cycleType hjn]
    intro c hc
    exact Multiset.eq_of_mem_replicate hc
  · rw [twoCyclePerm_eq_one_of_lt (not_le.mp hjn), one_pow]

/-- The sign of `twoCyclePerm n j` is `(-1)^j` whenever `2 * j ≤ n`. -/
theorem sign_twoCyclePerm {n j : ℕ} (hjn : 2 * j ≤ n) :
    Equiv.Perm.sign (twoCyclePerm n j) = (-1 : ℤˣ) ^ j := by
  have hdef : twoCyclePerm n j = (twoCycleSwapList n j).prod := by
    change (if 2 * j ≤ n then (twoCycleSwapList n j).prod else 1) = _
    rw [ite_eq_left hjn]
  rw [hdef, map_list_prod]
  have hmap : (twoCycleSwapList n j).map Equiv.Perm.sign = List.replicate j (-1) := by
    rw [twoCycleSwapList, List.map_map]
    refine List.ext_getElem (by simp) fun t ht1 ht2 ↦ ?_
    simp only [List.length_map, List.length_range] at ht1
    have htn : 2 * t + 1 < n := by omega
    simp only [Function.comp_def, List.getElem_map, List.getElem_range, List.getElem_replicate]
    rw [dite_eq_left htn]
    exact Equiv.Perm.sign_swap (by simp [Fin.ext_iff])
  rw [hmap, List.prod_replicate]

/-- Partition parts of `twoCyclePerm n j` when `2 * j ≤ n`: `j` parts of `2` and `n - 2 * j`
parts of `1`. -/
theorem twoCyclePerm_partition_parts {n j : ℕ} (hjn : 2 * j ≤ n) :
    (twoCyclePerm n j).partition.parts =
      Multiset.replicate j 2 + Multiset.replicate (n - 2 * j) 1 := by
  rw [parts_partition, twoCyclePerm_cycleType hjn]
  have hsupp : (twoCyclePerm n j).supportFinset.card = 2 * j := by
    rw [← sum_cycleType, twoCyclePerm_cycleType hjn, Multiset.sum_replicate, smul_eq_mul,
      mul_comm]
  rw [Fintype.card_fin, hsupp]

/-- The cycle-type partition in `n.Partition` associated to `twoCyclePerm n j`. -/
noncomputable def twoCyclePartition (n j : ℕ) : n.Partition :=
  (TauCeti.partitionEquivConjClasses n).symm (ConjClasses.mk (twoCyclePerm n j))

/-- Definitional unfolding of `Equiv.Perm.twoCyclePartition`. -/
theorem twoCyclePartition_def (n j : ℕ) :
    twoCyclePartition n j =
      (TauCeti.partitionEquivConjClasses n).symm (ConjClasses.mk (twoCyclePerm n j)) := (rfl)

/-- The parts of `twoCyclePartition n j` when `2 * j ≤ n`. -/
theorem twoCyclePartition_parts {n j : ℕ} (hjn : 2 * j ≤ n) :
    (twoCyclePartition n j).parts =
      Multiset.replicate j 2 + Multiset.replicate (n - 2 * j) 1 := by
  rw [twoCyclePartition_def, TauCeti.parts_partitionEquivConjClasses_symm_mk,
    twoCyclePerm_partition_parts hjn]

/-- Adjoining a fixed point to `twoCyclePartition m j` yields `twoCyclePartition (m + 1) j`
whenever `2 * j ≤ m`. -/
theorem twoCyclePartition_succ_eq_adjoinOne {m j : ℕ} (hjm : 2 * j ≤ m) :
    twoCyclePartition (m + 1) j = (twoCyclePartition m j).adjoinOne := by
  apply Nat.Partition.ext
  rw [twoCyclePartition_parts (by omega), Nat.Partition.adjoinOne_parts,
    twoCyclePartition_parts hjm]
  have hsub : m + 1 - 2 * j = (m - 2 * j) + 1 := by omega
  rw [hsub, Multiset.replicate_succ, Multiset.add_cons]

/-- Relating `TauCeti.spechtChar` at `twoCyclePerm n j` to `TauCeti.spechtCharValue` at
`twoCyclePartition n j`. -/
theorem spechtChar_twoCyclePerm_eq_value {n : ℕ} (μ : n.Partition) (j : ℕ) :
    TauCeti.spechtChar μ (twoCyclePerm n j) =
      TauCeti.spechtCharValue μ (twoCyclePartition n j) :=
  TauCeti.spechtChar_eq_value μ (twoCyclePerm n j)

/-- Any permutation `σ : Equiv.Perm V` with cycle type `Multiset.replicate j 2` transports along
any bijection `e : V ≃ Fin n` to a conjugate of `Equiv.Perm.twoCyclePerm n j`. -/
theorem isConj_permCongr_twoCyclePerm {V : Type*} [Fintype V] [DecidableEq V] {n j : ℕ}
    (e : V ≃ Fin n) {σ : Equiv.Perm V} (hct : σ.cycleType = Multiset.replicate j 2) :
    IsConj (e.permCongr σ) (twoCyclePerm n j) := by
  have hjn : 2 * j ≤ n := by
    have hsum := σ.sum_cycleType_le
    rw [hct, Multiset.sum_replicate, smul_eq_mul, mul_comm, Fintype.card_congr e,
      Fintype.card_fin] at hsum
    exact hsum
  rw [isConj_iff_cycleType_eq, cycleType_permCongr, hct, twoCyclePerm_cycleType hjn]

/-- Equal Specht character value for any permutation with cycle type `Multiset.replicate j 2`
against the canonical `twoCyclePerm n j`. -/
theorem spechtChar_eq_twoCyclePerm_of_cycleType {V : Type*} [Fintype V] [DecidableEq V] {n j : ℕ}
    (μ : n.Partition) (e : V ≃ Fin n) {σ : Equiv.Perm V}
    (hct : σ.cycleType = Multiset.replicate j 2) :
    TauCeti.spechtChar μ (e.permCongr σ) = TauCeti.spechtChar μ (twoCyclePerm n j) :=
  TauCeti.spechtChar_eq_of_partition_eq μ
    (Equiv.Perm.partition_eq_of_isConj.1 (isConj_permCongr_twoCyclePerm e hct))

end Equiv.Perm

/-! ### 3. Matching Permutations, Matching Polynomials, and $q$-Laplacian Polynomials -/

namespace SimpleGraph

section MatchingPermAndPoly

variable {V W : Type*}

/-- A permutation `σ : Equiv.Perm V` is a *matching permutation* of `G` if every vertex is either
fixed by `σ` or transposed with an adjacent partner (`G.Adj v (σ v) ∧ σ (σ v) = v`). -/
def IsMatchingPerm (G : SimpleGraph V) (σ : Equiv.Perm V) : Prop :=
  ∀ v : V, σ v = v ∨ (G.Adj v (σ v) ∧ σ (σ v) = v)

/-- Definitional unfolding of `SimpleGraph.IsMatchingPerm`. -/
theorem isMatchingPerm_def (G : SimpleGraph V) (σ : Equiv.Perm V) :
    G.IsMatchingPerm σ = ∀ v : V, σ v = v ∨ (G.Adj v (σ v) ∧ σ (σ v) = v) := (rfl)

@[simp, grind =]
theorem isMatchingPerm_iff (G : SimpleGraph V) (σ : Equiv.Perm V) :
    G.IsMatchingPerm σ ↔ ∀ v : V, σ v = v ∨ (G.Adj v (σ v) ∧ σ (σ v) = v) := Iff.rfl

theorem IsMatchingPerm.apply_apply {G : SimpleGraph V} {σ : Equiv.Perm V}
    (hσ : G.IsMatchingPerm σ) (v : V) : σ (σ v) = v := by
  rcases hσ v with hv | ⟨_, hvv⟩
  · simp [hv]
  · exact hvv

theorem IsMatchingPerm.sq_eq_one {G : SimpleGraph V} {σ : Equiv.Perm V}
    (hσ : G.IsMatchingPerm σ) : σ ^ 2 = 1 := by
  ext v; simp [sq, hσ.apply_apply]

theorem IsMatchingPerm.inv_eq {G : SimpleGraph V} {σ : Equiv.Perm V}
    (hσ : G.IsMatchingPerm σ) : σ⁻¹ = σ := by
  ext v; rw [Equiv.Perm.inv_eq_iff_eq, hσ.apply_apply]

private def edgeSwap [DecidableEq V] (e : Sym2 V) : Equiv.Perm V :=
  e.lift ⟨Equiv.swap, Equiv.swap_comm⟩

@[simp]
private lemma edgeSwap_mk [DecidableEq V] (a b : V) : edgeSwap s(a, b) = Equiv.swap a b := rfl

private lemma edgeSwap_apply_of_notMem [DecidableEq V] {e : Sym2 V} {v : V} (hv : v ∉ e) :
    edgeSwap e v = v := by
  induction e using Sym2.ind with | _ a b =>
  simp only [Sym2.mem_iff, not_or] at hv
  exact Equiv.swap_apply_of_ne_of_ne hv.1 hv.2

private lemma edgeSwap_disjoint_of_disjoint [DecidableEq V] {e₁ e₂ : Sym2 V}
    (hd : Disjoint e₁.toFinset e₂.toFinset) :
    Equiv.Perm.Disjoint (edgeSwap e₁) (edgeSwap e₂) := by
  intro x
  by_cases hx : x ∈ e₁
  · right; exact edgeSwap_apply_of_notMem fun hx2 ↦
      Finset.disjoint_left.mp hd (Sym2.mem_toFinset.mpr hx) (Sym2.mem_toFinset.mpr hx2)
  · left; exact edgeSwap_apply_of_notMem hx

section FiniteMatchings

variable [Fintype V] [DecidableEq V]

/-- The finite set of all matching permutations of a finite simple graph `G`. -/
noncomputable def matchingPerms (G : SimpleGraph V) : Finset (Equiv.Perm V) :=
  @Finset.filter _ (G.IsMatchingPerm ·) (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `SimpleGraph.matchingPerms`. -/
theorem matchingPerms_def (G : SimpleGraph V) :
    G.matchingPerms = @Finset.filter _ (G.IsMatchingPerm ·) (Classical.decPred _) Finset.univ :=
  (rfl)

@[simp, grind =]
theorem mem_matchingPerms_iff (G : SimpleGraph V) (σ : Equiv.Perm V) :
    σ ∈ G.matchingPerms ↔ G.IsMatchingPerm σ := by
  classical simp [matchingPerms_def]

omit [Fintype V] in
private lemma edgeSwap_comm_of_matching (M : Finset (Sym2 V))
    (hdisj : (M : Set (Sym2 V)).Pairwise fun e₁ e₂ ↦ Disjoint (e₁ : Set V) (e₂ : Set V)) :
    (M : Set (Sym2 V)).Pairwise (Function.onFun Commute (edgeSwap : Sym2 V → Equiv.Perm V)) :=
  fun _ he₁ _ he₂ hne ↦ (edgeSwap_disjoint_of_disjoint <|
    Finset.disjoint_left.mpr fun _ hv₁ hv₂ ↦ Set.disjoint_left.mp (hdisj he₁ he₂ hne)
      (Sym2.mem_toFinset.mp hv₁) (Sym2.mem_toFinset.mp hv₂)).commute

private noncomputable def permOfMatching (G : SimpleGraph V) (M : G.matchingFinsets) :
    Equiv.Perm V :=
  M.val.noncommProd edgeSwap
    (edgeSwap_comm_of_matching M.val ((G.mem_matchingFinsets M.val).mp M.property).2)

omit [Fintype V] in
private lemma noncommProd_edgeSwap_apply_of_notMem (S : Finset (Sym2 V))
    (hcomm : (S : Set (Sym2 V)).Pairwise
      (Function.onFun Commute (edgeSwap : Sym2 V → Equiv.Perm V)))
    {v : V} (hv : ∀ e ∈ S, v ∉ e) :
    S.noncommProd edgeSwap hcomm v = v :=
  Finset.noncommProd_induction S edgeSwap hcomm (fun σ : Equiv.Perm V ↦ σ v = v)
    (fun a b ha hb ↦ by simp [ha, hb]) rfl (fun e he ↦ edgeSwap_apply_of_notMem (hv e he))

private lemma permOfMatching_apply_of_notMem (G : SimpleGraph V) (M : G.matchingFinsets)
    {v : V} (hv : ∀ e ∈ M.val, v ∉ e) :
    permOfMatching G M v = v :=
  noncommProd_edgeSwap_apply_of_notMem M.val _ hv

private lemma permOfMatching_apply_of_mem (G : SimpleGraph V) (M : G.matchingFinsets)
    {a b : V} (hab : s(a, b) ∈ M.val) :
    permOfMatching G M a = b := by
  classical
  have hM := (G.mem_matchingFinsets M.val).mp M.property
  have hcomm := edgeSwap_comm_of_matching M.val hM.2
  have hdisj : ∀ e' ∈ M.val.erase s(a, b), a ∉ e' := fun e' he' hmem ↦ by
    obtain ⟨hne, he'M⟩ := Finset.mem_erase.mp he'
    exact Set.disjoint_left.mp (hM.2 hab he'M hne.symm) (by simp) hmem
  have hsplit : permOfMatching G M =
      (insert s(a, b) (M.val.erase s(a, b))).noncommProd edgeSwap
        (by simpa [Finset.insert_erase hab] using hcomm) := by
    rw [permOfMatching]; congr 1; exact (Finset.insert_erase hab).symm
  rw [hsplit, Finset.noncommProd_insert_of_notMem _ _ _ _ (Finset.notMem_erase _ _),
    Equiv.Perm.mul_apply, noncommProd_edgeSwap_apply_of_notMem _ _ hdisj,
    edgeSwap_mk, Equiv.swap_apply_left]

private lemma permOfMatching_mem (G : SimpleGraph V) (M : G.matchingFinsets) :
    permOfMatching G M ∈ G.matchingPerms := by
  rw [mem_matchingPerms_iff, isMatchingPerm_iff]
  have hM := (G.mem_matchingFinsets M.val).mp M.property
  intro v
  by_cases hex : ∃ e ∈ M.val, v ∈ e
  · obtain ⟨e, heM, hve⟩ := hex
    induction e using Sym2.ind with | _ a b =>
    have he_edge : G.Adj a b := hM.1 heM
    rcases Sym2.mem_iff.mp hve with rfl | rfl
    · right
      rw [permOfMatching_apply_of_mem G M heM]
      exact ⟨he_edge, permOfMatching_apply_of_mem G M (by rwa [Sym2.eq_swap])⟩
    · right
      rw [permOfMatching_apply_of_mem G M (by rwa [Sym2.eq_swap])]
      exact ⟨he_edge.symm, permOfMatching_apply_of_mem G M heM⟩
  · push Not at hex
    exact Or.inl (permOfMatching_apply_of_notMem G M hex)

private lemma permOfMatching_cycleType (G : SimpleGraph V) (M : G.matchingFinsets) :
    (permOfMatching G M).cycleType = Multiset.replicate M.val.card 2 := by
  have hM := (G.mem_matchingFinsets M.val).mp M.property
  have hdisj : (M.val : Set (Sym2 V)).Pairwise fun e₁ e₂ ↦
      Equiv.Perm.Disjoint (edgeSwap e₁) (edgeSwap e₂) :=
    fun e₁ he₁ e₂ he₂ hne ↦ edgeSwap_disjoint_of_disjoint <|
      Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ Set.disjoint_left.mp (hM.2 he₁ he₂ hne)
        (Sym2.mem_toFinset.mp hv₁) (Sym2.mem_toFinset.mp hv₂)
  rw [permOfMatching, Equiv.Perm.Disjoint.cycleType_noncommProd hdisj]
  have hterm : ∀ e ∈ M.val, (edgeSwap e).cycleType = {2} := fun e he ↦ by
    have hdiag := G.not_isDiag_of_mem_edgeSet (hM.1 he)
    induction e using Sym2.ind with | _ a b =>
    have hab : a ≠ b := hdiag
    rw [edgeSwap_mk, (Equiv.Perm.isCycle_swap hab).cycleType, Equiv.Perm.card_supportFinset_swap
        hab]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Multiset.nsmul_singleton]

private lemma permOfMatching_support (G : SimpleGraph V) (M : G.matchingFinsets) :
    (permOfMatching G M).supportFinset = M.val.biUnion Sym2.toFinset := by
  have hM := (G.mem_matchingFinsets M.val).mp M.property
  ext v
  simp only [Equiv.Perm.mem_supportFinset_iff, Finset.mem_biUnion, Sym2.mem_toFinset]
  constructor
  · intro hv
    by_contra hno
    push Not at hno
    exact hv (permOfMatching_apply_of_notMem G M hno)
  · rintro ⟨e, heM, hve⟩
    have hdiag := G.not_isDiag_of_mem_edgeSet (hM.1 heM)
    induction e using Sym2.ind with | _ a b =>
    have hab : a ≠ b := hdiag
    rcases Sym2.mem_iff.mp hve with rfl | rfl
    · rw [permOfMatching_apply_of_mem G M heM]; exact hab.symm
    · rw [permOfMatching_apply_of_mem G M (by rwa [Sym2.eq_swap])]; exact hab

private def matchingOfPerm (σ : Equiv.Perm V) : Finset (Sym2 V) :=
  σ.supportFinset.image fun v ↦ s(v, σ v)

private lemma matchingOfPerm_mem (G : SimpleGraph V) (σ : G.matchingPerms) :
    matchingOfPerm σ.val ∈ G.matchingFinsets := by
  have hσ := (G.mem_matchingPerms_iff σ.val).mp σ.property
  rw [mem_matchingFinsets, isMatchingSet_iff]
  refine ⟨?_, ?_⟩
  · intro e he
    simp only [Finset.mem_coe, matchingOfPerm, Finset.mem_image, Equiv.Perm.mem_supportFinset_iff]
        at he
    obtain ⟨v, hv, rfl⟩ := he
    rcases hσ v with hv' | ⟨hadj, _⟩
    · exact absurd hv' hv
    · exact hadj
  · intro e₁ he₁ e₂ he₂ hne
    simp only [Finset.mem_coe, matchingOfPerm, Finset.mem_image, Equiv.Perm.mem_supportFinset_iff]
        at he₁ he₂
    obtain ⟨u, _, rfl⟩ := he₁
    obtain ⟨v, _, rfl⟩ := he₂
    rw [Set.disjoint_left]
    intro w hw1 hw2
    simp only [SetLike.mem_coe, Sym2.mem_iff] at hw1 hw2
    have huw : s(w, σ.val w) = s(u, σ.val u) := by
      rcases hw1 with rfl | rfl
      · rfl
      · rw [hσ.apply_apply u, Sym2.eq_swap]
    have hvw : s(w, σ.val w) = s(v, σ.val v) := by
      rcases hw2 with rfl | rfl
      · rfl
      · rw [hσ.apply_apply v, Sym2.eq_swap]
    exact hne (huw.symm.trans hvw)

/-- Canonical bijection between matchings in `G.matchingFinsets` and matching permutations in
`G.matchingPerms`. -/
noncomputable def matchingFinsetsEquivMatchingPerms (G : SimpleGraph V) :
    G.matchingFinsets ≃ G.matchingPerms where
  toFun M := ⟨permOfMatching G M, permOfMatching_mem G M⟩
  invFun σ := ⟨matchingOfPerm σ.val, matchingOfPerm_mem G σ⟩
  left_inv M := Subtype.ext <| by
    have hM := (G.mem_matchingFinsets M.val).mp M.property
    ext e
    simp only [matchingOfPerm, Finset.mem_image, permOfMatching_support, Finset.mem_biUnion,
      Sym2.mem_toFinset]
    constructor
    · rintro ⟨v, ⟨e', he', hve'⟩, rfl⟩
      induction e' using Sym2.ind with | _ a b =>
      rcases Sym2.mem_iff.mp hve' with rfl | rfl
      · rwa [permOfMatching_apply_of_mem G M he']
      · rwa [permOfMatching_apply_of_mem G M (by rwa [Sym2.eq_swap]), Sym2.eq_swap]
    · intro he
      induction e using Sym2.ind with | _ a b =>
      refine ⟨a, ⟨s(a, b), he, by simp⟩, ?_⟩
      rw [permOfMatching_apply_of_mem G M he]
  right_inv σ := Subtype.ext <| by
    have hσ := (G.mem_matchingPerms_iff σ.val).mp σ.property
    ext v
    by_cases hv : σ.val v = v
    · refine (permOfMatching_apply_of_notMem G
        ⟨matchingOfPerm σ.val, matchingOfPerm_mem G σ⟩ ?_).trans hv.symm
      intro e he hve
      simp only [matchingOfPerm, Finset.mem_image, Equiv.Perm.mem_supportFinset_iff] at he
      obtain ⟨u, hu, rfl⟩ := he
      rcases Sym2.mem_iff.mp hve with rfl | rfl
      · exact hu hv
      · exact hu (by rw [← hv, hσ.apply_apply])
    · exact permOfMatching_apply_of_mem G ⟨matchingOfPerm σ.val, matchingOfPerm_mem G σ⟩
        (Finset.mem_image.mpr ⟨v, Equiv.Perm.mem_supportFinset_iff.mpr hv, rfl⟩)

/-- The cycle type of the matching permutation associated to `M : G.matchingFinsets` is
`M.1.card` transpositions. -/
theorem cycleType_matchingFinsetsEquivMatchingPerms (G : SimpleGraph V) (M : G.matchingFinsets) :
    (G.matchingFinsetsEquivMatchingPerms M).val.cycleType = Multiset.replicate M.val.card 2 :=
  permOfMatching_cycleType G M

/-- The support of the matching permutation associated to `M : G.matchingFinsets` is the union of
the edge endpoints of `M`. -/
theorem support_matchingFinsetsEquivMatchingPerms (G : SimpleGraph V) (M : G.matchingFinsets) :
    (G.matchingFinsetsEquivMatchingPerms M).val.supportFinset = M.val.biUnion Sym2.toFinset :=
  permOfMatching_support G M

/-- The $j$-th matching coefficient polynomial $m_j^G(t) \in \mathbb{Z}[t]$:
$t^j \sum_{M \in \mathcal{M}_j(G)} \prod_{v \notin V(M)} (1 + (\deg_G(v) - 1) t)$. -/
noncomputable def matchingCoeffPoly (G : SimpleGraph V) [DecidableRel G.Adj] (j : ℕ) :
    Polynomial ℤ :=
  Polynomial.X ^ j *
    ∑ M ∈ G.edgeMatchings j,
      ∏ v ∈ Finset.univ \ M.biUnion Sym2.toFinset,
        (1 + Polynomial.C ((G.degree v : ℤ) - 1) * Polynomial.X)

/-- Definitional unfolding of `SimpleGraph.matchingCoeffPoly`. -/
theorem matchingCoeffPoly_def (G : SimpleGraph V) [DecidableRel G.Adj] (j : ℕ) :
    G.matchingCoeffPoly j =
      Polynomial.X ^ j *
        ∑ M ∈ G.edgeMatchings j,
          ∏ v ∈ Finset.univ \ M.biUnion Sym2.toFinset,
            (1 + Polynomial.C ((G.degree v : ℤ) - 1) * Polynomial.X) := (rfl)

@[simp]
theorem matchingCoeffPoly_eq_zero_of_lt (G : SimpleGraph V) [DecidableRel G.Adj] {j : ℕ}
    (hj : Fintype.card V / 2 < j) :
    G.matchingCoeffPoly j = 0 := by
  have hem : G.edgeMatchings j = ∅ := by
    ext M
    simp only [mem_edgeMatchings_iff, Finset.notMem_empty, iff_false]
    intro hM
    have hle := ((isEdgeMatching_iff_isKMatching).mp hM).card_le
    omega
  rw [matchingCoeffPoly_def, hem, Finset.sum_empty, mul_zero]

/-- The $i$-th $q$-Laplacian polynomial $a_i^G(t) \in \mathbb{Z}[t]$:
$\sum_{j = i}^{\lfloor |V|/2 \rfloor} (-1)^{j - i} \binom{j}{i} m_j^G(t)$. -/
noncomputable def qLaplacianPoly (G : SimpleGraph V) [DecidableRel G.Adj] (i : ℕ) :
    Polynomial ℤ :=
  ∑ j ∈ Finset.Icc i (Fintype.card V / 2),
    ((-1 : ℤ) ^ (j - i) * (j.choose i : ℤ)) • G.matchingCoeffPoly j

/-- Definitional unfolding of `SimpleGraph.qLaplacianPoly`. -/
theorem qLaplacianPoly_def (G : SimpleGraph V) [DecidableRel G.Adj] (i : ℕ) :
    G.qLaplacianPoly i =
      ∑ j ∈ Finset.Icc i (Fintype.card V / 2),
        ((-1 : ℤ) ^ (j - i) * (j.choose i : ℤ)) • G.matchingCoeffPoly j := (rfl)

@[simp]
theorem qLaplacianPoly_eq_zero_of_lt (G : SimpleGraph V) [DecidableRel G.Adj] {i : ℕ}
    (hi : Fintype.card V / 2 < i) :
    G.qLaplacianPoly i = 0 := by
  rw [qLaplacianPoly_def, Finset.Icc_eq_empty (by omega), Finset.sum_empty]

private lemma sum_alternating_choose_mul_choose (k j : ℕ) :
    ∑ i ∈ Finset.range (k + 1), ((-1 : ℤ) ^ (k - i) * (k.choose i : ℤ) * (i.choose j : ℤ)) =
      if k = j then 1 else 0 := by
  by_cases hjk : j ≤ k
  · have hbi :
        ∑ i ∈ Finset.range (k + 1), ((-1 : ℤ) ^ (k - i) * (k.choose i : ℤ) * (i.choose j : ℤ)) =
          (k.choose j : ℤ) * ∑ t ∈ Finset.range (k - j + 1),
            ((-1 : ℤ) ^ t * ((k - j).choose t : ℤ)) := by
      rw [Finset.mul_sum, ← Finset.sum_subset (s₁ := Finset.Ico j (k + 1))
          (s₂ := Finset.range (k + 1))
          (fun _ hi ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2)
          (fun i hi hnot ↦ by
            rw [Finset.mem_range] at hi
            rw [Finset.mem_Ico, not_and_or, not_le, not_lt] at hnot
            rcases hnot with hij | hki
            · simp [Nat.choose_eq_zero_of_lt hij]
            · omega)]
      refine Finset.sum_bij (fun i _ ↦ k - i) (fun i hi ↦ ?_) (fun _ h₁ _ h₂ h ↦ ?_)
        (fun t ht ↦ by rw [Finset.mem_range] at ht; exact ⟨k - t,
          Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩) (fun i hi ↦ ?_)
      · rw [Finset.mem_Ico] at hi; rw [Finset.mem_range]; omega
      · rw [Finset.mem_Ico] at h₁ h₂; omega
      · rw [Finset.mem_Ico] at hi
        have hmul : (k.choose i : ℤ) * (i.choose j : ℤ) =
            (k.choose j : ℤ) * ((k - j).choose (k - i) : ℤ) := by
          exact_mod_cast (by
            rw [Nat.choose_mul (by omega), ← Nat.choose_symm (by omega : i - j ≤ k - j)]
            congr 2; omega : k.choose i * i.choose j = k.choose j * (k - j).choose (k - i))
        rw [mul_assoc, hmul]; ring
    rw [hbi, Int.alternating_sum_range_choose]
    by_cases hkj : k = j
    · subst hkj; simp
    · rw [ite_eq_right (by omega : k - j ≠ 0), mul_zero, ite_eq_right hkj]
  · rw [Finset.sum_eq_zero fun i hi ↦ by
        simp [Nat.choose_eq_zero_of_lt (by rw [Finset.mem_range] at hi; omega : i < j)],
      ite_eq_right (by omega : k ≠ j)]

/-- Binomial inversion recovering `G.matchingCoeffPoly j` from `G.qLaplacianPoly i`:
$\sum_{i = 0}^{\lfloor |V|/2 \rfloor} \binom{i}{j} a_i^G(t) = m_j^G(t)$. -/
theorem sum_choose_smul_qLaplacianPoly (G : SimpleGraph V) [DecidableRel G.Adj] (j : ℕ) :
    ∑ i ∈ Finset.range (Fintype.card V / 2 + 1),
        (i.choose j : ℤ) • G.qLaplacianPoly i =
      G.matchingCoeffPoly j := by
  set N := Fintype.card V / 2
  simp_rw [qLaplacianPoly_def, Finset.smul_sum]
  have h1 : ∀ i ∈ Finset.range (N + 1),
      ∑ k ∈ Finset.Icc i N, (i.choose j : ℤ) • (((-1 : ℤ) ^ (k - i) * (k.choose i : ℤ)) •
          G.matchingCoeffPoly k) =
        ∑ k ∈ Finset.range (N + 1),
          (if i ≤ k then ((-1 : ℤ) ^ (k - i) * (k.choose i : ℤ) * (i.choose j : ℤ)) else 0) •
            G.matchingCoeffPoly k := fun i hi ↦ by
    rw [Finset.mem_range] at hi
    simp_rw [ite_smul, zero_smul, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      show (Finset.range (N + 1)).filter (i ≤ ·) = Finset.Icc i N by
        ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega]
    refine Finset.sum_congr rfl fun k _ ↦ by rw [smul_smul]; congr 1; ring
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have hinner : ∀ k ∈ Finset.range (N + 1),
      (∑ i ∈ Finset.range (N + 1),
        (if i ≤ k then ((-1 : ℤ) ^ (k - i) * (k.choose i : ℤ) * (i.choose j : ℤ)) else 0) •
          G.matchingCoeffPoly k) =
        if k = j then G.matchingCoeffPoly j else 0 := fun k hk ↦ by
    rw [Finset.mem_range] at hk
    rw [← Finset.sum_smul, ← Finset.sum_filter,
      show (Finset.range (N + 1)).filter (· ≤ k) = Finset.range (k + 1) by
        ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega,
      sum_alternating_choose_mul_choose k j]
    split_ifs <;> simp_all
  rw [Finset.sum_congr rfl hinner]
  by_cases hj : j ∈ Finset.range (N + 1)
  · simp [hj]
  · rw [Finset.mem_range, not_lt] at hj
    rw [matchingCoeffPoly_eq_zero_of_lt G (by omega : N < j)]
    exact Finset.sum_eq_zero fun k hk ↦ ite_eq_right (by rw [Finset.mem_range] at hk; omega)

/-- The bivariate $q$-Laplacian generating polynomial
$P_G(y) = \sum_{i=0}^{\lfloor |V|/2 \rfloor} a_i^G(t)\, y^i \in (\mathbb{Z}[t])[y]$. -/
noncomputable def qLaplacianGenPoly (G : SimpleGraph V) [DecidableRel G.Adj] :
    Polynomial (Polynomial ℤ) :=
  ∑ i ∈ Finset.range (Fintype.card V / 2 + 1),
    Polynomial.C (G.qLaplacianPoly i) * Polynomial.X ^ i

/-- Definitional unfolding of `SimpleGraph.qLaplacianGenPoly`. -/
theorem qLaplacianGenPoly_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.qLaplacianGenPoly =
      ∑ i ∈ Finset.range (Fintype.card V / 2 + 1),
        Polynomial.C (G.qLaplacianPoly i) * Polynomial.X ^ i := (rfl)

@[simp]
theorem coeff_qLaplacianGenPoly (G : SimpleGraph V) [DecidableRel G.Adj] (i : ℕ) :
    G.qLaplacianGenPoly.coeff i = G.qLaplacianPoly i := by
  rw [qLaplacianGenPoly_def, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  by_cases hi : i ∈ Finset.range (Fintype.card V / 2 + 1)
  · simp [hi]
  · rw [Finset.mem_range, not_lt] at hi
    rw [qLaplacianPoly_eq_zero_of_lt G (by omega)]
    exact Finset.sum_eq_zero fun k hk ↦ ite_eq_right (by rw [Finset.mem_range] at hk; omega)

/-- Shifting `qLaplacianGenPoly G` by `y + 1` recovers the matching-coefficient generating
polynomial $\sum_{j=0}^{\lfloor |V|/2 \rfloor} m_j^G(t)\, y^j$. -/
theorem qLaplacianGenPoly_comp_add_one (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.qLaplacianGenPoly.comp (Polynomial.X + 1) =
      ∑ j ∈ Finset.range (Fintype.card V / 2 + 1),
        Polynomial.C (G.matchingCoeffPoly j) * Polynomial.X ^ j := by
  set N := Fintype.card V / 2
  rw [qLaplacianGenPoly_def, Polynomial.sum_comp]
  simp_rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]
  have hexp : ∀ i ∈ Finset.range (N + 1),
      Polynomial.C (G.qLaplacianPoly i) * (Polynomial.X + 1) ^ i =
        ∑ j ∈ Finset.range (N + 1),
          (if j ≤ i then Polynomial.C ((i.choose j : ℤ) • G.qLaplacianPoly i) *
            Polynomial.X ^ j else 0) := fun i hi ↦ by
    rw [Finset.mem_range] at hi
    rw [add_pow, Finset.mul_sum, ← Finset.sum_filter,
      show (Finset.range (N + 1)).filter (· ≤ i) = Finset.range (i + 1) by
        ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega]
    refine Finset.sum_congr rfl fun j _ ↦ by simp [zsmul_eq_mul]; ring
  rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← G.sum_choose_smul_qLaplacianPoly j, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hji : j ≤ i
  · rw [ite_eq_left hji]
  · rw [ite_eq_right hji, Nat.choose_eq_zero_of_lt (not_le.mp hji), Nat.cast_zero,
      zero_smul, map_zero, zero_mul]

/-- Evaluation form of `SimpleGraph.qLaplacianGenPoly_comp_add_one`. -/
theorem qLaplacianGenPoly_eval_add_one (G : SimpleGraph V) [DecidableRel G.Adj]
    (y : Polynomial ℤ) :
    G.qLaplacianGenPoly.eval (y + 1) =
      ∑ j ∈ Finset.range (Fintype.card V / 2 + 1), G.matchingCoeffPoly j * y ^ j := by
  have h := congrArg (Polynomial.eval y) G.qLaplacianGenPoly_comp_add_one
  rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one] at h
  rw [h, Polynomial.eval_finsetSum]
  exact Finset.sum_congr rfl fun j _ ↦ by simp

/-- Unshifted matching-set expansion of `SimpleGraph.qLaplacianGenPoly`:
$P_G(y) = \sum_{M \in \mathcal{M}(G)} (t(y - 1))^{|M|} \prod_{v \notin V(M)}
(1 + (\deg_G(v) - 1) t)$. -/
theorem qLaplacianGenPoly_eq_sum_matchingFinsets (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.qLaplacianGenPoly =
      ∑ M ∈ G.matchingFinsets,
        (Polynomial.C (Polynomial.X : Polynomial ℤ) * (Polynomial.X - 1)) ^ M.card *
          ∏ v ∈ Finset.univ \ M.biUnion Sym2.toFinset,
            Polynomial.C (1 + Polynomial.C ((G.degree v : ℤ) - 1) * Polynomial.X) := by
  have hcomp := congrArg (fun p : Polynomial (Polynomial ℤ) ↦ p.comp (Polynomial.X - 1))
    G.qLaplacianGenPoly_comp_add_one
  have hlhs : (G.qLaplacianGenPoly.comp (Polynomial.X + 1)).comp (Polynomial.X - 1) =
      G.qLaplacianGenPoly := by
    rw [Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp, Polynomial.one_comp,
      sub_add_cancel, Polynomial.comp_X]
  rw [hlhs, Polynomial.sum_comp] at hcomp
  rw [hcomp]
  simp_rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
    matchingCoeffPoly_def, map_mul, map_pow, map_sum]
  have hterm : ∀ j ∈ Finset.range (Fintype.card V / 2 + 1),
      Polynomial.C (Polynomial.X : Polynomial ℤ) ^ j *
          (∑ M ∈ G.edgeMatchings j,
            Polynomial.C (∏ v ∈ Finset.univ \ M.biUnion Sym2.toFinset,
              (1 + Polynomial.C ((G.degree v : ℤ) - 1) * Polynomial.X))) *
          (Polynomial.X - 1) ^ j =
        ∑ M ∈ G.edgeMatchings j,
          (Polynomial.C (Polynomial.X : Polynomial ℤ) * (Polynomial.X - 1)) ^ M.card *
            ∏ v ∈ Finset.univ \ M.biUnion Sym2.toFinset,
              Polynomial.C (1 + Polynomial.C ((G.degree v : ℤ) - 1) * Polynomial.X) := fun j _ ↦ by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun M hM ↦ ?_
    rw [(mem_edgeMatchings_iff.mp hM).2, mul_pow, map_prod]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_fiberwise_of_maps_to (g := Finset.card)
    (t := Finset.range (Fintype.card V / 2 + 1)) (s := G.matchingFinsets) (fun M hM ↦ by
      rw [mem_matchingFinsets] at hM
      have hle := ((isEdgeMatching_iff_isKMatching).mp
        ((isEdgeMatching_iff_isMatchingSet _ _ _).mpr ⟨hM, rfl⟩)).card_le
      rw [Finset.mem_range]; omega)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1; ext M
  simp [mem_matchingFinsets, mem_edgeMatchings_iff, isEdgeMatching_iff_isMatchingSet]

/-- Graph isomorphism invariance of `SimpleGraph.matchingCoeffPoly`. -/
theorem Iso.matchingCoeffPoly_eq [Fintype W] [DecidableEq W] {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (j : ℕ) :
    G.matchingCoeffPoly j = H.matchingCoeffPoly j := by
  rw [matchingCoeffPoly_def, matchingCoeffPoly_def]; congr 1
  refine Finset.sum_bij (fun M _ ↦ M.map e.toEquiv.toEmbedding.sym2Map)
    (fun M hM ↦ mem_edgeMatchings_iff.mpr ((e.isEdgeMatching_map_iff M).mpr
      (mem_edgeMatchings_iff.mp hM)))
    (fun _ _ _ _ h ↦ Finset.map_injective _ h)
    (fun N hN ↦ ⟨N.map e.symm.toEquiv.toEmbedding.sym2Map,
      mem_edgeMatchings_iff.mpr ((e.symm.isEdgeMatching_map_iff N).mpr
        (mem_edgeMatchings_iff.mp hN)),
      by rw [Finset.map_map]; ext x; simp [Sym2.map_map]⟩)
    (fun M _ ↦ Finset.prod_bij (fun v _ ↦ e v) (fun v hv ↦ ?_) (fun _ _ _ _ h ↦ e.injective h)
      (fun w hw ↦ ⟨e.symm w, ?_, e.apply_symm_apply w⟩) (fun v _ ↦ by rw [e.degree_eq v]))
  · simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_biUnion, Finset.mem_map,
      Sym2.mem_toFinset, true_and, not_exists, not_and] at hv ⊢
    rintro _ ⟨M', hM', rfl⟩ hmem
    induction M' using Sym2.ind with | _ a b =>
    simp only [Function.Embedding.sym2Map_apply, Sym2.map_mk, Sym2.mem_iff] at hmem
    exact hv _ hM' (by rcases hmem with h | h <;> simp [e.injective h])
  · simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_biUnion, Finset.mem_map,
      Sym2.mem_toFinset, true_and, not_exists, not_and] at hw ⊢
    intro M' hM' hmem
    exact hw (e.toEquiv.toEmbedding.sym2Map M') ⟨M', hM', rfl⟩
      (by rw [Function.Embedding.sym2Map_apply, Sym2.mem_map]; exact ⟨e.symm w, hmem, by simp⟩)

/-- Graph isomorphism invariance of `SimpleGraph.qLaplacianPoly`. -/
theorem Iso.qLaplacianPoly_eq [Fintype W] [DecidableEq W] {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (i : ℕ) :
    G.qLaplacianPoly i = H.qLaplacianPoly i := by
  rw [qLaplacianPoly_def, qLaplacianPoly_def, e.card_eq]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [e.matchingCoeffPoly_eq j]

/-- Graph isomorphism invariance of `SimpleGraph.qLaplacianGenPoly`. -/
theorem Iso.qLaplacianGenPoly_eq [Fintype W] [DecidableEq W] {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    G.qLaplacianGenPoly = H.qLaplacianGenPoly := by
  rw [qLaplacianGenPoly_def, qLaplacianGenPoly_def, e.card_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [e.qLaplacianPoly_eq i]

end FiniteMatchings

end MatchingPermAndPoly

/-! ### 4. Tree Matching Expansion of $\mathrm{Imm}^\mu(L_q(T))$ -/

section TreeImmanant

private def orbitWalk {V : Type*} {G : SimpleGraph V} (σ : Equiv.Perm V) (v : V)
    (hadj : ∀ t : ℕ, G.Adj (σ^[t] v) (σ^[t + 1] v)) :
    ∀ i m : ℕ, G.Walk (σ^[i] v) (σ^[i + m] v)
  | _, 0 => Walk.nil
  | i, m + 1 =>
    Walk.cons (hadj i)
      ((orbitWalk σ v hadj (i + 1) m).copy rfl (congrArg (σ^[·] v) (by omega)))

private lemma orbitWalk_length {V : Type*} {G : SimpleGraph V} (σ : Equiv.Perm V) (v : V)
    (hadj : ∀ t : ℕ, G.Adj (σ^[t] v) (σ^[t + 1] v)) (i m : ℕ) :
    (orbitWalk σ v hadj i m).length = m := by
  induction m generalizing i with
  | zero => rfl
  | succ m ih => rw [orbitWalk, Walk.length_cons, Walk.length_copy, ih]

private lemma orbitWalk_support {V : Type*} {G : SimpleGraph V} (σ : Equiv.Perm V) (v : V)
    (hadj : ∀ t : ℕ, G.Adj (σ^[t] v) (σ^[t + 1] v)) (i m : ℕ) :
    (orbitWalk σ v hadj i m).support = (List.range (m + 1)).map fun t ↦ σ^[i + t] v := by
  induction m generalizing i with
  | zero => simp [orbitWalk]
  | succ m ih =>
    rw [orbitWalk, Walk.support_cons, Walk.support_copy, ih]
    symm; rw [List.range_succ_eq_map, List.map_cons, List.map_map, add_zero]
    exact congrArg (_ :: ·) (List.map_congr_left fun t _ ↦ by
      rw [Function.comp_def, Nat.add_assoc, Nat.add_comm 1 t])

/-- On a finite acyclic graph `G`, every permutation `σ` satisfying
`∀ v, σ v = v ∨ G.Adj v (σ v)` is a matching permutation (`σ ^ 2 = 1`). -/
theorem IsAcyclic.isMatchingPerm_of_forall_eq_or_adj {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsAcyclic) {σ : Equiv.Perm V} (hσ : ∀ v : V, σ v = v ∨ G.Adj v (σ v)) :
    G.IsMatchingPerm σ := by
  intro v
  rcases hσ v with hv | hadj
  · exact Or.inl hv
  · refine Or.inr ⟨hadj, ?_⟩
    by_contra h2
    have hper : v ∈ Function.periodicPts σ := by
      obtain ⟨k, hkpos, hk⟩ := (isOfFinOrder_of_finite σ).exists_pow_eq_one
      exact ⟨k, hkpos, show Function.IsPeriodicPt σ k v from by
        simpa [Function.IsPeriodicPt, Function.IsFixedPt, Equiv.Perm.coe_pow] using
          congrArg (· v) hk⟩
    set k := Function.minimalPeriod σ v
    have hk_pos : 0 < k := Function.minimalPeriod_pos_of_mem_periodicPts hper
    have hk_per : σ^[k] v = v := Function.isPeriodicPt_minimalPeriod σ v
    have hk1 : k ≠ 1 := fun h ↦ hadj.ne (by simpa [h] using hk_per.symm)
    have hk2 : k ≠ 2 := fun h ↦
      h2 (by simpa [h, Function.iterate_succ_apply', Function.iterate_one] using hk_per)
    have hk3 : 3 ≤ k := by omega
    have hinj : Set.InjOn (fun t ↦ σ^[t] v) (Set.Iio k) :=
      Function.iterate_injOn_Iio_minimalPeriod
    have hstep : ∀ t : ℕ, G.Adj (σ^[t] v) (σ^[t + 1] v) := fun t ↦ by
      rw [Function.iterate_succ_apply']
      rcases hσ (σ^[t] v) with hfix | hstep
      · exfalso
        rw [← Function.iterate_succ_apply' σ t v, Function.iterate_succ_apply σ t v] at hfix
        exact hadj.ne (σ.injective.iterate t hfix).symm
      · exact hstep
    obtain ⟨m, hm⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have hm_per : σ^[1 + m] v = v := by simpa [Nat.add_comm 1 m, hm] using hk_per
    let p : G.Walk (σ v) v :=
      (orbitWalk σ v hstep 1 m).copy (congrFun (Function.iterate_one _) v) hm_per
    let w : G.Walk v v := Walk.cons hadj p
    have hp_path : w.tail.IsPath := by
      have hp : p.IsPath := by
        dsimp only [p]
        rw [Walk.isPath_copy, Walk.isPath_def, orbitWalk_support,
          List.nodup_map_iff_inj_on (List.nodup_range)]
        intro i₁ hi₁ i₂ hi₂ heq
        rw [List.mem_range] at hi₁ hi₂
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi₁) with hi1' | rfl <;>
          rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi₂) with hi2' | rfl
        · exact Nat.add_left_cancel
            (hinj (Set.mem_Iio.mpr (by omega)) (Set.mem_Iio.mpr (by omega)) heq)
        · rw [hm_per] at heq
          have h0 := hinj (Set.mem_Iio.mpr (by omega)) (Set.mem_Iio.mpr hk_pos) heq; omega
        · rw [hm_per] at heq
          have h0 := hinj (Set.mem_Iio.mpr hk_pos) (Set.mem_Iio.mpr (by omega)) heq; omega
        · rfl
      dsimp only [w]; rw [Walk.tail_cons]
      exact (Walk.isPath_copy _ _ _).mpr hp
    exact hG w (Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨hp_path, by
      dsimp only [w, p]; rw [Walk.length_cons, Walk.length_copy, orbitWalk_length]; omega⟩)

/-- Matching-polynomial expansion of `Matrix.spechtImmanant μ` on the $q$-Laplacian of a
tree `T`. -/
theorem IsTree.spechtImmanant_qLaplacian_eq_sum_matchingCoeffPoly {V R : Type*}
    [Fintype V] [DecidableEq V] [CommRing R] {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) {n : ℕ} (e : V ≃ Fin n) (μ : n.Partition) (q : R) :
    Matrix.spechtImmanant μ ((T.qLaplacian q).submatrix e.symm e.symm) =
      ∑ j ∈ Finset.range (n / 2 + 1),
        Polynomial.eval (q ^ 2) ((T.matchingCoeffPoly j).map (Int.castRingHom R)) *
          (TauCeti.spechtChar μ (Equiv.Perm.twoCyclePerm n j) : R) := by
  classical
  have hcard : Fintype.card V = n := by rw [Fintype.card_congr e, Fintype.card_fin]
  rw [Matrix.spechtImmanant_eq_sum, ← Equiv.sum_comp (Equiv.permCongr e)]
  have hreidx :
      (∑ σ : Equiv.Perm V,
        (TauCeti.spechtChar μ (e.permCongr σ) : R) *
          ∏ i : Fin n, ((T.qLaplacian q).submatrix e.symm e.symm) ((e.permCongr σ) i) i) =
        ∑ σ : Equiv.Perm V,
          (TauCeti.spechtChar μ (e.permCongr σ) : R) * ∏ v : V, T.qLaplacian q (σ v) v := by
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    congr 1; rw [← Equiv.prod_comp e.symm]
    exact Finset.prod_congr rfl fun i _ ↦ by simp [Matrix.submatrix_apply, Equiv.permCongr_apply]
  rw [hreidx]
  have hsub :
      (∑ σ : Equiv.Perm V,
        (TauCeti.spechtChar μ (e.permCongr σ) : R) * ∏ v : V, T.qLaplacian q (σ v) v) =
        ∑ σ ∈ T.matchingPerms,
          (TauCeti.spechtChar μ (e.permCongr σ) : R) * ∏ v : V, T.qLaplacian q (σ v) v := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun σ _ hnot ↦ ?_
    rw [mem_matchingPerms_iff] at hnot
    have hfail : ∃ v : V, ¬ (σ v = v ∨ T.Adj v (σ v)) := by
      by_contra hall; push Not at hall
      exact hnot (hT.isAcyclic.isMatchingPerm_of_forall_eq_or_adj hall)
    obtain ⟨v, hv⟩ := hfail
    push Not at hv
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ v) <| by
      rw [qLaplacian_apply_of_ne T q hv.1, ite_eq_right (fun hadj ↦ hv.2 hadj.symm)])
  rw [hsub, ← Finset.sum_coe_sort T.matchingPerms,
    ← Equiv.sum_comp T.matchingFinsetsEquivMatchingPerms]
  have hterm : ∀ M : T.matchingFinsets,
      (TauCeti.spechtChar μ (e.permCongr (T.matchingFinsetsEquivMatchingPerms M).val) : R) *
          ∏ v : V, T.qLaplacian q ((T.matchingFinsetsEquivMatchingPerms M).val v) v =
        (TauCeti.spechtChar μ (Equiv.Perm.twoCyclePerm n M.val.card) : R) *
          ((q ^ 2) ^ M.val.card * ∏ v ∈ Finset.univ \ M.val.biUnion Sym2.toFinset,
            (1 + ((T.degree v : R) - 1) * q ^ 2)) := fun M ↦ by
    set σ := (T.matchingFinsetsEquivMatchingPerms M).val
    have hσ := (T.mem_matchingPerms_iff σ).mp (T.matchingFinsetsEquivMatchingPerms M).property
    have hct := T.cycleType_matchingFinsetsEquivMatchingPerms M
    have hsupp := T.support_matchingFinsetsEquivMatchingPerms M
    rw [Equiv.Perm.spechtChar_eq_twoCyclePerm_of_cycleType μ e hct]
    congr 1
    rw [← Finset.prod_sdiff (f := fun v ↦ T.qLaplacian q (σ v) v)
      (Finset.subset_univ (M.val.biUnion Sym2.toFinset)), mul_comm]
    congr 1
    · have hcard_supp : (M.val.biUnion Sym2.toFinset).card = 2 * M.val.card := by
        rw [← hsupp, ← Equiv.Perm.sum_cycleType, hct, Multiset.sum_replicate, smul_eq_mul, mul_comm]
      have hprod_neg : ∏ v ∈ M.val.biUnion Sym2.toFinset, T.qLaplacian q (σ v) v =
          ∏ _v ∈ M.val.biUnion Sym2.toFinset, (-q) := Finset.prod_congr rfl fun v hv ↦ by
        rw [← hsupp, Equiv.Perm.mem_supportFinset_iff] at hv
        rcases hσ v with hfix | ⟨hadj, _⟩
        · exact absurd hfix hv
        · rw [qLaplacian_apply_of_ne T q hv, ite_eq_left hadj.symm]
      rw [hprod_neg, Finset.prod_const, hcard_supp, pow_mul, neg_sq]
    · refine Finset.prod_congr rfl fun v hv ↦ ?_
      rw [← hsupp, Finset.mem_sdiff, Equiv.Perm.mem_supportFinset_iff, not_not] at hv
      rw [hv.2, qLaplacian_apply_same]
  simp_rw [hterm]
  rw [Finset.sum_coe_sort T.matchingFinsets (fun M ↦
    (TauCeti.spechtChar μ (Equiv.Perm.twoCyclePerm n M.card) : R) *
      ((q ^ 2) ^ M.card * ∏ v ∈ Finset.univ \ M.biUnion Sym2.toFinset,
        (1 + ((T.degree v : R) - 1) * q ^ 2)))]
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card)
    (t := Finset.range (n / 2 + 1)) (s := T.matchingFinsets) (fun M hM ↦ by
      rw [mem_matchingFinsets] at hM
      have hle := ((isEdgeMatching_iff_isKMatching).mp
        ((isEdgeMatching_iff_isMatchingSet _ _ _).mpr ⟨hM, rfl⟩)).card_le
      rw [Finset.mem_range]; omega)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [matchingCoeffPoly_def, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_sum, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_finsetSum, Finset.mul_sum, Finset.sum_mul,
    show T.matchingFinsets.filter (fun M ↦ M.card = j) = T.edgeMatchings j by
      ext M
      simp only [Finset.mem_filter, mem_matchingFinsets, mem_edgeMatchings_iff,
        isEdgeMatching_iff_isMatchingSet]]
  refine Finset.sum_congr rfl fun M hM ↦ ?_
  rw [(mem_edgeMatchings_iff.mp hM).2]; simp [Polynomial.map_prod, Polynomial.eval_prod]; ring

/-- **Main tree immanant expansion**: for any tree `T`, bijection `e : V ≃ Fin n`, partition
`μ : n.Partition`, and `q : R`,
$$\mathrm{Imm}^\mu(L_q(T)) = \sum_{i = 0}^{\lfloor n / 2 \rfloor} a_i^T(q^2)
\sum_{j = 0}^i \binom{i}{j} \chi^\mu(\pi_j).$$ -/
theorem IsTree.spechtImmanant_qLaplacian_eq {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {n : ℕ} (e : V ≃ Fin n)
    (μ : n.Partition) (q : R) :
    Matrix.spechtImmanant μ ((T.qLaplacian q).submatrix e.symm e.symm) =
      ∑ i ∈ Finset.range (n / 2 + 1),
        Polynomial.eval (q ^ 2) ((T.qLaplacianPoly i).map (Int.castRingHom R)) *
          ∑ j ∈ Finset.range (i + 1),
            (i.choose j : R) * (TauCeti.spechtChar μ (Equiv.Perm.twoCyclePerm n j) : R) := by
  have hcard : Fintype.card V = n := by rw [Fintype.card_congr e, Fintype.card_fin]
  rw [hT.spechtImmanant_qLaplacian_eq_sum_matchingCoeffPoly e μ q]
  have hsub : ∀ j : ℕ,
      Polynomial.eval (q ^ 2) ((T.matchingCoeffPoly j).map (Int.castRingHom R)) =
        ∑ i ∈ Finset.range (n / 2 + 1),
          (i.choose j : R) *
            Polynomial.eval (q ^ 2) ((T.qLaplacianPoly i).map (Int.castRingHom R)) := fun j ↦ by
    have hm := congrArg (fun p : Polynomial ℤ ↦ Polynomial.eval (q ^ 2) (p.map (Int.castRingHom R)))
      (T.sum_choose_smul_qLaplacianPoly j).symm
    rw [hcard, Polynomial.map_sum, Polynomial.eval_finsetSum] at hm
    rw [hm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [zsmul_eq_mul, Polynomial.map_mul, Polynomial.map_intCast, Polynomial.eval_mul,
      Polynomial.eval_intCast, Int.cast_natCast]
  simp_rw [hsub, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  rw [Finset.mul_sum]
  symm
  refine Finset.sum_subset (Finset.range_mono (by omega : i + 1 ≤ n / 2 + 1)) ?_ |>.trans ?_
  · intro j _ hnot
    rw [Finset.mem_range, not_lt] at hnot
    rw [Nat.choose_eq_zero_of_lt hnot, Nat.cast_zero, zero_mul, mul_zero]
  · exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Specialization of `SimpleGraph.IsTree.spechtImmanant_qLaplacian_eq` to `V = Fin n`. -/
theorem IsTree.spechtImmanant_qLaplacian_eq_fin {n : ℕ} {R : Type*} [CommRing R]
    {T : SimpleGraph (Fin n)} [DecidableRel T.Adj] (hT : T.IsTree) (μ : n.Partition) (q : R) :
    Matrix.spechtImmanant μ (T.qLaplacian q) =
      ∑ i ∈ Finset.range (n / 2 + 1),
        Polynomial.eval (q ^ 2) ((T.qLaplacianPoly i).map (Int.castRingHom R)) *
          ∑ j ∈ Finset.range (i + 1),
            (i.choose j : R) * (TauCeti.spechtChar μ (Equiv.Perm.twoCyclePerm n j) : R) := by
  simpa using hT.spechtImmanant_qLaplacian_eq (Equiv.refl (Fin n)) μ q

end TreeImmanant

end SimpleGraph

