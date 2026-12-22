module

public import PaperLib.Combinatorics.Matroid.Intersection
public import PaperLib.Optimization.Combinatorial.Greedy

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Heterogeneous Matroid Unions and Componentwise Greedy Optimization

This module extends `PaperLib.Combinatorics.Matroid.Intersection` and
`Mathlib.Combinatorics.Matroid.Sum` on canonical `Matroid α` with:

- **Arbitrary `Fin m`-indexed heterogeneous matroid union** (`Matroid.finUnion` and
  `Matroid.finUnionOn`): recursive construction of the union of finitely many finite matroids
  `M : Fin m → Matroid α`, independence characterizations (`finUnion_indep_iff`,
  `finUnion_indep_iff_pairwiseDisjoint`), the Nash-Williams subset-rank formula
  (`finUnion_rk_le`, `exists_finUnion_rk_eq`, `finUnion_rk_eq_sInf`), and the disjoint-base
  criterion (`finUnion_rank_le_sum`, `finUnion_isBase_of_pairwiseDisjoint_isBase`,
  `finUnion_rank_eq_sum_iff`).
- **Finite direct sums (`Matroid.disjointSigma`)**: finiteness (`instFiniteDisjointSigma`),
  additive subset and ambient rank formulas (`disjointSigma_eRk`, `disjointSigma_eRank`,
  `disjointSigma_rk`, `disjointSigma_rank`), and componentwise greedy base optimization
  (`disjointSigma_isBase_biUnion_greedyFinsetOn`,
  `disjointSigma_sum_biUnion_greedyFinsetOn_le_sum_of_isBase`,
  `disjointSigma_sum_le_sum_biUnion_greedyFinsetOn_of_isBase`).
- **Non-vacuity witnesses**: concrete `Fin 2` and `Fin 3` witnesses for heterogeneous `finUnion`
  and componentwise greedy optimality on `disjointSigma`.

## Main declarations

- `Matroid.finUnion`, `Matroid.finUnion_zero`, `Matroid.finUnion_succ`, `Matroid.finUnion_one`,
  `Matroid.finUnion_ground`, `Matroid.instFiniteFinUnion`,
  `Matroid.finUnion_indep_iff_pairwiseDisjoint`, `Matroid.finUnion_indep_iff`,
  `Matroid.finUnion_rk_le`, `Matroid.exists_finUnion_rk_eq`, `Matroid.finUnion_rk_eq_sInf`,
  `Matroid.finUnion_rank_le_sum`, `Matroid.finUnion_isBase_of_pairwiseDisjoint_isBase`,
  `Matroid.finUnion_rank_eq_sum_iff`.
- `Matroid.finUnionOn`, `Matroid.finUnionOn_zero`, `Matroid.finUnionOn_succ`,
  `Matroid.finUnionOn_ground`, `Matroid.instFiniteFinUnionOn`,
  `Matroid.finUnionOn_indep_iff_pairwiseDisjoint`, `Matroid.finUnionOn_indep_iff`,
  `Matroid.finUnionOn_isBase_iff`, `Matroid.finUnionOn_rk_eq`, `Matroid.finUnionOn_rank_eq`,
  `Matroid.finUnionOn_isBase_of_pairwiseDisjoint_isBase`, `Matroid.finUnionOn_rank_eq_sum_iff`.
- `Matroid.instFiniteDisjointSigma`, `Matroid.instRankFiniteDisjointSigma`,
  `Matroid.disjointSigma_eRk`, `Matroid.disjointSigma_eRank`,
  `Matroid.disjointSigma_rk`, `Matroid.disjointSigma_rank`,
  `Matroid.disjointSigma_isBase_biUnion_greedyFinsetOn`,
  `Matroid.disjointSigma_sum_biUnion_greedyFinsetOn_le_sum_of_isBase`,
  `Matroid.disjointSigma_sum_le_sum_biUnion_greedyFinsetOn_of_isBase`.
- `Matroid.exists_finUnion_heterogeneous_isBase_fin_two`,
  `Matroid.exists_disjointSigma_greedy_optimal_fin_three`.

## References

* Dávid Szeszlér, *On Some Algorithmic and Structural Results on Flames*, arXiv:2502.10052
  (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set Function
open scoped BigOperators Function

namespace Matroid

/-! ### 1. Heterogeneous `Fin m`-Indexed Matroid Union -/

section FinUnion

variable {α : Type*}

private lemma iUnion_fin_succ {m : ℕ} (S : Fin (m + 1) → Set α) :
    (⋃ i : Fin (m + 1), S i) = S 0 ∪ ⋃ i : Fin m, S i.succ := by
  ext x; simp only [mem_iUnion, mem_union, Fin.exists_fin_succ]

private lemma ncard_iUnion_le_sum {m : ℕ} {S : Fin m → Set α} (hfin : ∀ i, (S i).Finite) :
    (⋃ i, S i).ncard ≤ ∑ i : Fin m, (S i).ncard := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [iUnion_fin_succ, Fin.sum_univ_succ]
    exact (ncard_union_le _ _).trans (add_le_add_right (ih fun i ↦ hfin i.succ) _)

private lemma ncard_iUnion_eq_sum_of_pairwiseDisjoint {m : ℕ} {S : Fin m → Set α}
    (hfin : ∀ i, (S i).Finite) (hdisj : Pairwise (Disjoint on S)) :
    (⋃ i, S i).ncard = ∑ i : Fin m, (S i).ncard := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hdisj₀ : Disjoint (S 0) (⋃ i : Fin m, S i.succ) :=
      disjoint_iUnion_right.mpr fun i ↦ hdisj (Fin.succ_ne_zero i).symm
    rw [iUnion_fin_succ, ncard_union_eq hdisj₀ (hfin 0) (finite_iUnion fun i ↦ hfin i.succ),
      Fin.sum_univ_succ, ih (fun i ↦ hfin i.succ)
        (fun i j hij ↦ hdisj (Fin.succ_injective _ |>.ne hij))]

private lemma rk_loopyOn_eq_zero (E X : Set α) : (loopyOn E).rk X = 0 := by
  obtain ⟨J, hJ⟩ := (loopyOn E).exists_isBasis' X
  have hJ0 : J = ∅ := loopyOn_indep_iff.mp hJ.indep
  rw [hJ.rk_eq_ncard, hJ0, ncard_empty]

/-- Arbitrary `Fin m`-indexed heterogeneous **matroid union** `Matroid.finUnion M` of finite
matroids `M : Fin m → Matroid α`, defined recursively by `finUnion M = loopyOn ∅` at `m = 0` and
`finUnion M = (M 0).matroidUnion (finUnion (fun i ↦ M i.succ))` at `m + 1`. -/
noncomputable def finUnion {m : ℕ} (M : Fin m → Matroid α) [∀ i, (M i).Finite] : Matroid α :=
  ((Nat.rec
    (motive := fun k ↦ ∀ (N : Fin k → Matroid α) [∀ i, (N i).Finite],
      { R : Matroid α // R.E = ⋃ i, (N i).E })
    (fun _ _ ↦ ⟨loopyOn ∅, by simp⟩)
    (fun _ ih N _ ↦
      let prev := ih (fun i ↦ N i.succ)
      let _ : prev.val.Finite :=
        ⟨by rw [prev.property]; exact finite_iUnion fun i ↦ (N i.succ).ground_finite⟩
      ⟨(N 0).matroidUnion prev.val, by
        rw [matroidUnion_ground, prev.property, ← iUnion_fin_succ (fun i ↦ (N i).E)]⟩)
    m) M).val

/-- Ground set of `Matroid.finUnion M`. -/
@[simp, grind =] theorem finUnion_ground {m : ℕ} (M : Fin m → Matroid α) [∀ i, (M i).Finite] :
    (finUnion M).E = ⋃ i, (M i).E :=
  ((Nat.rec
    (motive := fun k ↦ ∀ (N : Fin k → Matroid α) [∀ i, (N i).Finite],
      { R : Matroid α // R.E = ⋃ i, (N i).E })
    (fun _ _ ↦ ⟨loopyOn ∅, by simp⟩)
    (fun _ ih N _ ↦
      let prev := ih (fun i ↦ N i.succ)
      let _ : prev.val.Finite :=
        ⟨by rw [prev.property]; exact finite_iUnion fun i ↦ (N i.succ).ground_finite⟩
      ⟨(N 0).matroidUnion prev.val, by
        rw [matroidUnion_ground, prev.property, ← iUnion_fin_succ (fun i ↦ (N i).E)]⟩)
    m) M).property

/-- Every `Fin m`-indexed heterogeneous matroid union of finite matroids is finite. -/
instance instFiniteFinUnion {m : ℕ} (M : Fin m → Matroid α) [∀ i, (M i).Finite] :
    (finUnion M).Finite :=
  ⟨by rw [finUnion_ground]; exact finite_iUnion fun i ↦ (M i).ground_finite⟩

/-- The `0`-fold heterogeneous matroid union is `loopyOn ∅`. -/
@[simp, grind =] theorem finUnion_zero (M : Fin 0 → Matroid α) [∀ i, (M i).Finite] :
    finUnion M = loopyOn ∅ := rfl

/-- Step equation for `Matroid.finUnion` on `Fin (m + 1)`. -/
@[simp, grind =] theorem finUnion_succ {m : ℕ} (M : Fin (m + 1) → Matroid α) [∀ i, (M i).Finite] :
    finUnion M = (M 0).matroidUnion (finUnion (fun i ↦ M i.succ)) := rfl

/-- Pairwise-disjoint independence characterization of `Matroid.finUnion M`: `I` is independent in
`finUnion M` if and only if `I = ⋃ i, Is i` for pairwise disjoint sets `Is i` with
`(M i).Indep (Is i)`. -/
theorem finUnion_indep_iff_pairwiseDisjoint {m : ℕ} (M : Fin m → Matroid α) [∀ i, (M i).Finite]
    {I : Set α} :
    (finUnion M).Indep I ↔
      ∃ Is : Fin m → Set α,
        (∀ i, (M i).Indep (Is i)) ∧ Pairwise (Disjoint on Is) ∧ I = ⋃ i, Is i := by
  induction m generalizing I with
  | zero =>
    simp only [finUnion_zero, loopyOn_indep_iff, iUnion_of_empty]
    exact ⟨fun h ↦ ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, h⟩, fun ⟨_, _, _, h⟩ ↦ h⟩
  | succ m ih =>
    rw [finUnion_succ, matroidUnion_indep_iff_disjoint]
    constructor
    · rintro ⟨I₀, J, hI₀, hJ, hdisj₀, rfl⟩
      obtain ⟨Is, hIs, hdisj, rfl⟩ := (ih (fun i ↦ M i.succ)).mp hJ
      refine ⟨Fin.cons I₀ Is, Fin.cons hI₀ hIs, fun i j ↦ ?_, ?_⟩
      · refine Fin.cases (Fin.cases (fun h ↦ (h rfl).elim)
            fun j' _ ↦ hdisj₀.mono_right (subset_iUnion Is j'))
          (fun i' ↦ Fin.cases (fun _ ↦ (hdisj₀.mono_right (subset_iUnion Is i')).symm)
            fun j' hij' ↦ hdisj fun h ↦ hij' (congr_arg Fin.succ h)) i j
      · rw [iUnion_fin_succ]; simp
    · rintro ⟨Is, hIs, hdisj, rfl⟩
      refine ⟨Is 0, ⋃ i : Fin m, Is i.succ, hIs 0,
        (ih (fun i ↦ M i.succ)).mpr ⟨fun i ↦ Is i.succ, fun i ↦ hIs i.succ,
          fun i j hij ↦ hdisj (Fin.succ_injective _ |>.ne hij), rfl⟩,
        disjoint_iUnion_right.mpr fun i ↦ hdisj (Fin.succ_ne_zero i).symm, iUnion_fin_succ Is⟩

/-- Independence characterization of `Matroid.finUnion M`: `I` is independent in `finUnion M` if
and only if `I = ⋃ i, Is i` with `(M i).Indep (Is i)` for every `i`. -/
@[simp, grind =] theorem finUnion_indep_iff {m : ℕ} (M : Fin m → Matroid α) [∀ i, (M i).Finite]
    {I : Set α} :
    (finUnion M).Indep I ↔ ∃ Is : Fin m → Set α, (∀ i, (M i).Indep (Is i)) ∧ I = ⋃ i, Is i := by
  refine ⟨fun h ↦ let ⟨Is, hIs, _, hEq⟩ := (finUnion_indep_iff_pairwiseDisjoint M).mp h
    ⟨Is, hIs, hEq⟩, ?_⟩
  induction m generalizing I with
  | zero => rintro ⟨_, _, rfl⟩; simp
  | succ m ih =>
    rintro ⟨Is, hIs, rfl⟩
    rw [finUnion_succ, matroidUnion_indep_iff]
    exact ⟨Is 0, ⋃ i : Fin m, Is i.succ, hIs 0,
      ih (fun i ↦ M i.succ) ⟨fun i ↦ Is i.succ, fun i ↦ hIs i.succ, rfl⟩, iUnion_fin_succ Is⟩

/-- The `1`-element heterogeneous matroid union of `M : Fin 1 → Matroid α` coincides with `M 0`. -/
theorem finUnion_one (M : Fin 1 → Matroid α) [∀ i, (M i).Finite] : finUnion M = M 0 := by
  refine ext_indep (by simp) fun I _ ↦ ?_
  rw [finUnion_indep_iff]
  refine ⟨fun ⟨Is, hIs, h⟩ ↦ ?_, fun hI ↦ ⟨fun _ ↦ I, fun i ↦ by fin_cases i; exact hI, ?_⟩⟩
  · have hi : (⋃ i : Fin 1, Is i) = Is 0 := by ext x; simp
    rw [h, hi]; exact hIs 0
  · ext x; simp only [mem_iUnion]; exact ⟨fun hx ↦ ⟨0, hx⟩, fun ⟨_, hx⟩ ↦ hx⟩

/-- **Nash-Williams upper bound** for the subset rank of `Matroid.finUnion M`. -/
theorem finUnion_rk_le {m : ℕ} (M : Fin m → Matroid α) [∀ i, (M i).Finite] {X A : Set α}
    (hA : A ⊆ X ∩ ⋃ i, (M i).E) :
    (finUnion M).rk X ≤ (∑ i : Fin m, (M i).rk A) + ((X ∩ ⋃ i, (M i).E) \ A).ncard := by
  induction m generalizing X A with
  | zero =>
    rw [finUnion_zero, rk_loopyOn_eq_zero]; exact Nat.zero_le _
  | succ m ih =>
    rw [finUnion_succ, Fin.sum_univ_succ]
    have hE_eq : (M 0).E ∪ (finUnion (fun i ↦ M i.succ)).E = ⋃ i : Fin (m + 1), (M i).E := by
      rw [finUnion_ground, ← iUnion_fin_succ (fun i ↦ (M i).E)]
    have hle := matroidUnion_rk_le (M 0) (finUnion (fun i ↦ M i.succ)) X A (hE_eq.symm ▸ hA)
    rw [hE_eq] at hle
    let E' : Set α := ⋃ i : Fin m, (M i.succ).E
    have h_ih := ih (fun i ↦ M i.succ) (X := A) (A := A ∩ E') Subset.rfl
    have hrk_tail : (finUnion (fun i ↦ M i.succ)).rk A ≤ ∑ i : Fin m, (M i.succ).rk A := by
      rw [Set.sdiff_self, ncard_empty, add_zero] at h_ih
      exact h_ih.trans (Finset.sum_le_sum fun i _ ↦ (M i.succ).rk_mono inter_subset_left)
    omega

/-- **Nash-Williams attainment theorem** for the subset rank of `Matroid.finUnion M`. -/
theorem exists_finUnion_rk_eq {m : ℕ} (M : Fin m → Matroid α) [∀ i, (M i).Finite] (X : Set α) :
    ∃ A ⊆ X ∩ ⋃ i, (M i).E,
      (finUnion M).rk X = (∑ i : Fin m, (M i).rk A) + ((X ∩ ⋃ i, (M i).E) \ A).ncard := by
  induction m generalizing X with
  | zero =>
    refine ⟨X ∩ ⋃ i : Fin 0, (M i).E, Subset.rfl, ?_⟩
    rw [finUnion_zero, rk_loopyOn_eq_zero, Set.sdiff_self, ncard_empty]
    simp
  | succ m ih =>
    rw [finUnion_succ]
    have hE_eq : (M 0).E ∪ (finUnion (fun i ↦ M i.succ)).E = ⋃ i : Fin (m + 1), (M i).E := by
      rw [finUnion_ground, ← iUnion_fin_succ (fun i ↦ (M i).E)]
    obtain ⟨B, hB, hBeq⟩ := exists_matroidUnion_rk_eq (M 0) (finUnion (fun i ↦ M i.succ)) X
    rw [hE_eq] at hB hBeq
    obtain ⟨A, hAB, hAeq⟩ := ih (fun i ↦ M i.succ) B
    let E' : Set α := ⋃ i : Fin m, (M i.succ).E
    let A' : Set α := A ∪ (B \ E')
    have hA'B : A' ⊆ B := union_subset (hAB.trans inter_subset_left) sdiff_subset
    have hA'X : A' ⊆ X ∩ ⋃ i : Fin (m + 1), (M i).E := hA'B.trans hB
    refine ⟨A', hA'X, le_antisymm (finUnion_succ M ▸ finUnion_rk_le M hA'X) ?_⟩
    rw [Fin.sum_univ_succ]
    have hrk0 : (M 0).rk A' ≤ (M 0).rk B := (M 0).rk_mono hA'B
    have hrk_tail : ∀ i : Fin m, (M i.succ).rk A' = (M i.succ).rk A := fun i ↦ by
      rw [← (M i.succ).rk_inter_ground A', ← (M i.succ).rk_inter_ground A]
      congr 1
      ext z
      simp only [A', E', mem_inter_iff, mem_union, mem_sdiff, mem_iUnion]
      exact ⟨fun ⟨h, hz⟩ ↦ ⟨h.elim id fun h' ↦ (h'.2 ⟨i, hz⟩).elim, hz⟩,
        fun ⟨hzA, hz⟩ ↦ ⟨Or.inl hzA, hz⟩⟩
    have hsum_tail : ∑ i : Fin m, (M i.succ).rk A' = ∑ i : Fin m, (M i.succ).rk A :=
      Finset.sum_congr rfl fun i _ ↦ hrk_tail i
    have hE_fin : (⋃ i : Fin (m + 1), (M i).E).Finite :=
      finite_iUnion fun i ↦ (M i).ground_finite
    have hB_fin : B.Finite := hE_fin.subset (hB.trans inter_subset_right)
    have hX_fin : (X ∩ ⋃ i : Fin (m + 1), (M i).E).Finite := hE_fin.subset inter_subset_right
    have hsdiff_union : ((B ∩ E') \ A) ∪ ((X ∩ ⋃ i : Fin (m + 1), (M i).E) \ B) =
        (X ∩ ⋃ i : Fin (m + 1), (M i).E) \ A' := by
      ext z
      simp only [A', E', mem_union, mem_sdiff, mem_inter_iff]
      refine ⟨fun h ↦ h.elim
          (fun ⟨⟨hzB, hzE'⟩, hzA⟩ ↦ ⟨hB hzB, fun h' ↦ h'.elim hzA fun h'' ↦ h''.2 hzE'⟩)
          (fun ⟨hzX, hzB⟩ ↦ ⟨hzX, fun h' ↦ hzB (hA'B h')⟩),
        fun ⟨hzX, hzA'⟩ ↦ ?_⟩
      by_cases hzB : z ∈ B
      · by_cases hzE' : z ∈ ⋃ i : Fin m, (M i.succ).E
        · exact Or.inl ⟨⟨hzB, hzE'⟩, fun hzA ↦ hzA' (Or.inl hzA)⟩
        · exact (hzA' (Or.inr ⟨hzB, hzE'⟩)).elim
      · exact Or.inr ⟨hzX, hzB⟩
    have hdisj : Disjoint ((B ∩ E') \ A) ((X ∩ ⋃ i : Fin (m + 1), (M i).E) \ B) :=
      disjoint_left.mpr fun z hz₁ hz₂ ↦ hz₂.2 hz₁.1.1
    have hcard_eq : ((B ∩ ⋃ i : Fin m, (M i.succ).E) \ A).ncard +
        ((X ∩ ⋃ i : Fin (m + 1), (M i).E) \ B).ncard =
        ((X ∩ ⋃ i : Fin (m + 1), (M i).E) \ A').ncard := by
      change ((B ∩ E') \ A).ncard + ((X ∩ ⋃ i : Fin (m + 1), (M i).E) \ B).ncard = _
      rw [← ncard_union_eq hdisj (hB_fin.inter_of_left E').sdiff hX_fin.sdiff, hsdiff_union]
    omega

/-- **Nash-Williams subset-rank formula (`sInf` form)** for `Matroid.finUnion M`. -/
theorem finUnion_rk_eq_sInf {m : ℕ} (M : Fin m → Matroid α) [∀ i, (M i).Finite] (X : Set α) :
    (finUnion M).rk X =
      sInf ((fun A ↦ (∑ i : Fin m, (M i).rk A) + ((X ∩ ⋃ i, (M i).E) \ A).ncard) ''
        {A | A ⊆ X ∩ ⋃ i, (M i).E}) := by
  let S : Set ℕ :=
    (fun A ↦ (∑ i : Fin m, (M i).rk A) + ((X ∩ ⋃ i, (M i).E) \ A).ncard) ''
      {A | A ⊆ X ∩ ⋃ i, (M i).E}
  obtain ⟨A₁, hA₁, hA₁eq⟩ := Nat.sInf_mem (⟨_, ∅, empty_subset _, rfl⟩ : S.Nonempty)
  obtain ⟨A₂, hA₂, hA₂eq⟩ := exists_finUnion_rk_eq M X
  exact le_antisymm ((finUnion_rk_le M hA₁).trans_eq hA₁eq)
    ((Nat.sInf_le (s := S) ⟨A₂, hA₂, rfl⟩).trans_eq hA₂eq.symm)

/-- Subadditivity of ambient rank for `Matroid.finUnion M`:
`(finUnion M).rank ≤ ∑ i, (M i).rank`. -/
theorem finUnion_rank_le_sum {m : ℕ} (M : Fin m → Matroid α) [∀ i, (M i).Finite] :
    (finUnion M).rank ≤ ∑ i : Fin m, (M i).rank := by
  obtain ⟨B, hB⟩ := (finUnion M).exists_isBase
  obtain ⟨Is, hIs, rfl⟩ := (finUnion_indep_iff M).mp hB.indep
  rw [← hB.ncard_eq_rank]
  exact (ncard_iUnion_le_sum fun i ↦ (hIs i).finite).trans
    (Finset.sum_le_sum fun i _ ↦ (hIs i).rk_eq_ncard ▸ (M i).rk_le_rank (Is i))

/-- **Disjoint-bases union criterion**: if `Bs : Fin m → Set α` is a pairwise disjoint family of
bases of `M i`, then `⋃ i, Bs i` is a base of `finUnion M`. -/
theorem finUnion_isBase_of_pairwiseDisjoint_isBase {m : ℕ} (M : Fin m → Matroid α)
    [∀ i, (M i).Finite] {Bs : Fin m → Set α} (hBs : ∀ i, (M i).IsBase (Bs i))
    (hdisj : Pairwise (Disjoint on Bs)) : (finUnion M).IsBase (⋃ i, Bs i) := by
  have hind : (finUnion M).Indep (⋃ i, Bs i) :=
    (finUnion_indep_iff_pairwiseDisjoint M).mpr ⟨Bs, fun i ↦ (hBs i).indep, hdisj, rfl⟩
  obtain ⟨B, hB, hsub⟩ := hind.exists_isBase_superset
  have hcard_eq : (⋃ i, Bs i).ncard = ∑ i : Fin m, (M i).rank := by
    rw [ncard_iUnion_eq_sum_of_pairwiseDisjoint (fun i ↦ (hBs i).finite) hdisj]
    exact Finset.sum_congr rfl fun i _ ↦ (hBs i).ncard_eq_rank
  have hle : B.ncard ≤ (⋃ i, Bs i).ncard := by
    rw [hB.ncard_eq_rank, hcard_eq]; exact finUnion_rank_le_sum M
  exact (eq_of_subset_of_ncard_le hsub hle hB.finite) ▸ hB

/-- Rank equality characterization for `Matroid.finUnion M`: `(finUnion M).rank = ∑ i, (M i).rank`
if and only if the matroids `M i` admit pairwise disjoint bases. -/
theorem finUnion_rank_eq_sum_iff {m : ℕ} (M : Fin m → Matroid α) [∀ i, (M i).Finite] :
    (finUnion M).rank = ∑ i : Fin m, (M i).rank ↔
      ∃ Bs : Fin m → Set α, (∀ i, (M i).IsBase (Bs i)) ∧ Pairwise (Disjoint on Bs) := by
  constructor
  · intro heq
    obtain ⟨B, hB⟩ := (finUnion M).exists_isBase
    obtain ⟨Is, hIs, hdisj, rfl⟩ := (finUnion_indep_iff_pairwiseDisjoint M).mp hB.indep
    have hsum_eq : ∑ i : Fin m, (Is i).ncard = ∑ i : Fin m, (M i).rank := by
      rw [← ncard_iUnion_eq_sum_of_pairwiseDisjoint (fun i ↦ (hIs i).finite) hdisj,
        hB.ncard_eq_rank, heq]
    have hle : ∀ i ∈ (Finset.univ : Finset (Fin m)), (Is i).ncard ≤ (M i).rank := fun i _ ↦
      (hIs i).rk_eq_ncard ▸ (M i).rk_le_rank (Is i)
    have hcard_i : ∀ i : Fin m, (Is i).ncard = (M i).rank := fun i ↦
      (Finset.sum_eq_sum_iff_of_le hle).mp hsum_eq i (Finset.mem_univ i)
    refine ⟨Is, fun i ↦ ?_, hdisj⟩
    obtain ⟨B', hB', hsub⟩ := (hIs i).exists_isBase_superset
    exact (eq_of_subset_of_ncard_le hsub (by rw [hB'.ncard_eq_rank, hcard_i i]) hB'.finite) ▸ hB'
  · rintro ⟨Bs, hBs, hdisj⟩
    have hbase := finUnion_isBase_of_pairwiseDisjoint_isBase M hBs hdisj
    rw [← hbase.ncard_eq_rank,
      ncard_iUnion_eq_sum_of_pairwiseDisjoint (fun i ↦ (hBs i).finite) hdisj]
    exact Finset.sum_congr rfl fun i _ ↦ (hBs i).ncard_eq_rank

/-- Ambient-ground-set variant of `Matroid.finUnion`: the union of `M : Fin m → Matroid α` on a
fixed finite ground set `E`, starting at `loopyOn E` when `m = 0` so the ground set equals
`E ∪ ⋃ i, (M i).E` (and equals `E` whenever `∀ i, (M i).E ⊆ E`). -/
noncomputable def finUnionOn (E : Set α) (hE : E.Finite) {m : ℕ} (M : Fin m → Matroid α)
    [∀ i, (M i).Finite] : Matroid α :=
  let _ : (loopyOn E).Finite := ⟨hE⟩
  (loopyOn E).matroidUnion (finUnion M)

/-- The `0`-fold union `finUnionOn E hE M` is `loopyOn E`. -/
@[simp, grind =] theorem finUnionOn_zero (E : Set α) (hE : E.Finite) (M : Fin 0 → Matroid α)
    [∀ i, (M i).Finite] : finUnionOn E hE M = loopyOn E := by
  let _ : (loopyOn E).Finite := ⟨hE⟩
  refine ext_indep ?_ fun I _ ↦ ?_
  · change ((loopyOn E).matroidUnion (finUnion M)).E = E
    rw [matroidUnion_ground, loopyOn_ground, finUnion_ground, iUnion_of_empty, union_empty]
  · change ((loopyOn E).matroidUnion (finUnion M)).Indep I ↔ (loopyOn E).Indep I
    rw [matroidUnion_indep_iff, loopyOn_indep_iff]
    refine ⟨fun ⟨_, I₂, h₁, h₂, h⟩ ↦ ?_, fun hI ↦ ⟨∅, ∅, loopyOn_indep_iff.mpr rfl,
      by simp [finUnion_zero], by simp [hI]⟩⟩
    rw [loopyOn_indep_iff] at h₁
    rw [finUnion_zero, loopyOn_indep_iff] at h₂
    simp [h, h₁, h₂]

/-- Ground set of `finUnionOn E hE M` when every `(M i).E ⊆ E`. -/
@[simp, grind =] theorem finUnionOn_ground {E : Set α} (hE : E.Finite) {m : ℕ}
    (M : Fin m → Matroid α) [∀ i, (M i).Finite] (hME : ∀ i, (M i).E ⊆ E) :
    (finUnionOn E hE M).E = E := by
  let _ : (loopyOn E).Finite := ⟨hE⟩
  change ((loopyOn E).matroidUnion (finUnion M)).E = E
  rw [matroidUnion_ground, loopyOn_ground, finUnion_ground,
    union_eq_self_of_subset_right (iUnion_subset hME)]

/-- Every `finUnionOn E hE M` is a finite matroid. -/
instance instFiniteFinUnionOn (E : Set α) (hE : E.Finite) {m : ℕ} (M : Fin m → Matroid α)
    [∀ i, (M i).Finite] : (finUnionOn E hE M).Finite := by
  let _ : (loopyOn E).Finite := ⟨hE⟩
  exact instFiniteMatroidUnion (loopyOn E) (finUnion M)

/-- Step equation for `finUnionOn E hE M` on `Fin (m + 1)`. -/
theorem finUnionOn_succ (E : Set α) (hE : E.Finite) {m : ℕ} (M : Fin (m + 1) → Matroid α)
    [∀ i, (M i).Finite] :
    finUnionOn E hE M = (M 0).matroidUnion (finUnionOn E hE (fun i ↦ M i.succ)) := by
  let _ : (loopyOn E).Finite := ⟨hE⟩
  refine ext_indep ?_ fun I _ ↦ ?_
  · change ((loopyOn E).matroidUnion (finUnion M)).E =
      ((M 0).matroidUnion ((loopyOn E).matroidUnion (finUnion (fun i ↦ M i.succ)))).E
    simp only [matroidUnion_ground, loopyOn_ground, finUnion_ground,
      iUnion_fin_succ (fun i ↦ (M i).E)]
    rw [union_left_comm]
  · change ((loopyOn E).matroidUnion (finUnion M)).Indep I ↔
      ((M 0).matroidUnion ((loopyOn E).matroidUnion (finUnion (fun i ↦ M i.succ)))).Indep I
    simp only [matroidUnion_indep_iff, loopyOn_indep_iff, finUnion_succ]
    constructor
    · rintro ⟨_, _, rfl, ⟨I₀, J, hI₀, hJ, rfl⟩, rfl⟩
      exact ⟨I₀, J, hI₀, ⟨∅, J, rfl, hJ, by simp⟩, by simp⟩
    · rintro ⟨I₀, _, hI₀, ⟨_, J, rfl, hJ, rfl⟩, rfl⟩
      exact ⟨∅, I₀ ∪ J, rfl, ⟨I₀, J, hI₀, hJ, rfl⟩, by simp⟩

/-- Pairwise-disjoint independence characterization of `finUnionOn E hE M`. -/
theorem finUnionOn_indep_iff_pairwiseDisjoint (E : Set α) (hE : E.Finite) {m : ℕ}
    (M : Fin m → Matroid α) [∀ i, (M i).Finite] {I : Set α} :
    (finUnionOn E hE M).Indep I ↔
      ∃ Is : Fin m → Set α,
        (∀ i, (M i).Indep (Is i)) ∧ Pairwise (Disjoint on Is) ∧ I = ⋃ i, Is i := by
  let _ : (loopyOn E).Finite := ⟨hE⟩
  change ((loopyOn E).matroidUnion (finUnion M)).Indep I ↔ _
  rw [matroidUnion_indep_iff]
  constructor
  · rintro ⟨_, I₂, hI₁, hI₂, rfl⟩
    rw [loopyOn_indep_iff] at hI₁
    rw [hI₁, empty_union]
    exact (finUnion_indep_iff_pairwiseDisjoint M).mp hI₂
  · intro h
    exact ⟨∅, I, loopyOn_indep_iff.mpr rfl, (finUnion_indep_iff_pairwiseDisjoint M).mpr h, by simp⟩

/-- Independence characterization of `finUnionOn E hE M`. -/
@[simp, grind =] theorem finUnionOn_indep_iff (E : Set α) (hE : E.Finite) {m : ℕ}
    (M : Fin m → Matroid α) [∀ i, (M i).Finite] {I : Set α} :
    (finUnionOn E hE M).Indep I ↔
      ∃ Is : Fin m → Set α, (∀ i, (M i).Indep (Is i)) ∧ I = ⋃ i, Is i := by
  rw [finUnionOn_indep_iff_pairwiseDisjoint, ← finUnion_indep_iff_pairwiseDisjoint,
    finUnion_indep_iff]

/-- Adding loops outside `⋃ i, (M i).E` does not change subset rank:
`(finUnionOn E hE M).rk X = (finUnion M).rk X`. -/
@[simp] theorem finUnionOn_rk_eq (E : Set α) (hE : E.Finite) {m : ℕ} (M : Fin m → Matroid α)
    [∀ i, (M i).Finite] (X : Set α) :
    (finUnionOn E hE M).rk X = (finUnion M).rk X := by
  have hind : ∀ I, (finUnionOn E hE M).Indep I ↔ (finUnion M).Indep I := fun I ↦ by
    rw [finUnionOn_indep_iff, finUnion_indep_iff]
  obtain ⟨B₁, hB₁⟩ := (finUnionOn E hE M).exists_isBasis' X
  obtain ⟨B₂, hB₂⟩ := (finUnion M).exists_isBasis' X
  have hB₁_ind : (finUnion M).Indep B₁ := (hind B₁).mp hB₁.indep
  have hB₂_ind : (finUnionOn E hE M).Indep B₂ := (hind B₂).mpr hB₂.indep
  rw [hB₁.rk_eq_ncard, hB₂.rk_eq_ncard]
  exact le_antisymm
    (hB₁_ind.rk_eq_ncard ▸ hB₂.rk_eq_ncard ▸ (finUnion M).rk_mono hB₁.subset)
    (hB₂_ind.rk_eq_ncard ▸ hB₁.rk_eq_ncard ▸ (finUnionOn E hE M).rk_mono hB₂.subset)

/-- Ambient rank of `finUnionOn E hE M` equals `(finUnion M).rank`. -/
@[simp] theorem finUnionOn_rank_eq (E : Set α) (hE : E.Finite) {m : ℕ} (M : Fin m → Matroid α)
    [∀ i, (M i).Finite] : (finUnionOn E hE M).rank = (finUnion M).rank := by
  rw [← rk_ground, finUnionOn_rk_eq]
  have hsub : (finUnion M).E ⊆ (finUnionOn E hE M).E := by
    let _ : (loopyOn E).Finite := ⟨hE⟩
    change (finUnion M).E ⊆ ((loopyOn E).matroidUnion (finUnion M)).E
    rw [matroidUnion_ground]
    exact subset_union_right
  rw [← (finUnion M).rk_inter_ground, inter_eq_self_of_subset_right hsub, rk_ground]

/-- Bases of `finUnionOn E hE M` coincide with bases of `finUnion M` (adding loop elements does
not alter maximal independent sets). -/
@[simp] theorem finUnionOn_isBase_iff (E : Set α) (hE : E.Finite) {m : ℕ} (M : Fin m → Matroid α)
    [∀ i, (M i).Finite] {B : Set α} :
    (finUnionOn E hE M).IsBase B ↔ (finUnion M).IsBase B := by
  have hind : (finUnionOn E hE M).Indep = (finUnion M).Indep :=
    funext fun _ ↦ propext (by rw [finUnionOn_indep_iff, finUnion_indep_iff])
  rw [isBase_iff_maximal_indep, isBase_iff_maximal_indep, hind]

/-- **Disjoint-bases union criterion for `finUnionOn`**: if `Bs : Fin m → Set α` is a pairwise
disjoint family of bases of `M i`, then `⋃ i, Bs i` is a base of `finUnionOn E hE M`. -/
theorem finUnionOn_isBase_of_pairwiseDisjoint_isBase (E : Set α) (hE : E.Finite) {m : ℕ}
    (M : Fin m → Matroid α) [∀ i, (M i).Finite] {Bs : Fin m → Set α}
    (hBs : ∀ i, (M i).IsBase (Bs i)) (hdisj : Pairwise (Disjoint on Bs)) :
    (finUnionOn E hE M).IsBase (⋃ i, Bs i) :=
  (finUnionOn_isBase_iff E hE M).mpr (finUnion_isBase_of_pairwiseDisjoint_isBase M hBs hdisj)

/-- Rank equality characterization for `finUnionOn`:
`(finUnionOn E hE M).rank = ∑ i, (M i).rank` iff the matroids `M i` admit pairwise disjoint
bases. -/
theorem finUnionOn_rank_eq_sum_iff (E : Set α) (hE : E.Finite) {m : ℕ} (M : Fin m → Matroid α)
    [∀ i, (M i).Finite] :
    (finUnionOn E hE M).rank = ∑ i : Fin m, (M i).rank ↔
      ∃ Bs : Fin m → Set α, (∀ i, (M i).IsBase (Bs i)) ∧ Pairwise (Disjoint on Bs) := by
  rw [finUnionOn_rank_eq, finUnion_rank_eq_sum_iff]

end FinUnion

/-! ### 2. Finite Direct Sums (`Matroid.disjointSigma`): Rank and Componentwise Greedy Bases -/

section DisjointSigma

variable {α ι : Type*}

private lemma sum_enat_lt_top_of_forall {s : Finset ι} {f : ι → ℕ∞}
    (hf : ∀ i ∈ s, f i < ⊤) : ∑ i ∈ s, f i < ⊤ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.sum_insert has]
    exact ENat.add_lt_top.mpr ⟨hf a (Finset.mem_insert_self a s),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)⟩

/-- Every finite-indexed direct sum `Matroid.disjointSigma` of finite matroids is finite. -/
instance instFiniteDisjointSigma [Finite ι] (M : ι → Matroid α) [∀ i, (M i).Finite]
    (hdisj : Pairwise (Disjoint on fun i ↦ (M i).E)) :
    (Matroid.disjointSigma M hdisj).Finite :=
  ⟨by rw [disjointSigma_ground_eq]; exact finite_iUnion fun i ↦ (M i).ground_finite⟩

private lemma disjointSigma_isBasis_iUnion {M : ι → Matroid α}
    (hdisj : Pairwise (Disjoint on fun i ↦ (M i).E)) {X : Set α} {Is : ι → Set α}
    (hIs : ∀ i, (M i).IsBasis (Is i) (X ∩ (M i).E)) :
    (Matroid.disjointSigma M hdisj).IsBasis (⋃ i, Is i) (X ∩ ⋃ i, (M i).E) := by
  rw [disjointSigma_isBasis_iff]
  have hsubE : ∀ i, Is i ⊆ (M i).E := fun i ↦ (hIs i).indep.subset_ground
  have hinter_Is : ∀ i, (⋃ j, Is j) ∩ (M i).E = Is i := fun i ↦ by
    ext x
    simp only [mem_inter_iff, mem_iUnion]
    refine ⟨fun ⟨⟨j, hxj⟩, hxi⟩ ↦ ?_, fun hxi ↦ ⟨⟨i, hxi⟩, hsubE i hxi⟩⟩
    obtain rfl : j = i := by
      by_contra hne
      exact disjoint_left.mp (hdisj hne) (hsubE j hxj) hxi
    exact hxj
  have hinter_X : ∀ i, (X ∩ ⋃ j, (M j).E) ∩ (M i).E = X ∩ (M i).E := fun i ↦ by
    rw [inter_assoc, inter_eq_self_of_subset_right (subset_iUnion (fun j ↦ (M j).E) i)]
  refine ⟨fun i ↦ by rw [hinter_Is i, hinter_X i]; exact hIs i, ?_, inter_subset_right⟩
  exact iUnion_subset fun i ↦ subset_inter ((hIs i).subset.trans inter_subset_left)
    ((hsubE i).trans (subset_iUnion (fun j ↦ (M j).E) i))

/-- Additivity of extended subset rank `eRk` across a finite-indexed `Matroid.disjointSigma`. -/
@[simp] theorem disjointSigma_eRk [Fintype ι] (M : ι → Matroid α)
    (hdisj : Pairwise (Disjoint on fun i ↦ (M i).E)) (X : Set α) :
    (Matroid.disjointSigma M hdisj).eRk X = ∑ i : ι, (M i).eRk X := by
  classical
  choose Is hIs using fun i ↦ (M i).exists_isBasis (X ∩ (M i).E)
  have hB := disjointSigma_isBasis_iUnion hdisj hIs
  have hpw : Pairwise (Disjoint on Is) := fun i j hij ↦
    (hdisj hij).mono (hIs i).indep.subset_ground (hIs j).indep.subset_ground
  have hencard : (⋃ i : ι, Is i).encard = ∑ i : ι, (Is i).encard := by
    have hstep : ∀ s : Finset ι, (⋃ i ∈ s, Is i).encard = ∑ i ∈ s, (Is i).encard := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s has ih =>
        rw [Finset.set_biUnion_insert, Finset.sum_insert has, encard_union_eq ?_, ih]
        exact disjoint_iUnion₂_right.mpr fun j hjs ↦
          hpw (fun h ↦ has (h ▸ hjs))
    simpa only [Finset.mem_univ, iUnion_true] using hstep Finset.univ
  rw [← (Matroid.disjointSigma M hdisj).eRk_inter_ground X, disjointSigma_ground_eq,
    ← hB.encard_eq_eRk, hencard]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [(hIs i).encard_eq_eRk, eRk_inter_ground]

/-- Additivity of extended matroid rank `eRank` across a finite-indexed `Matroid.disjointSigma`. -/
@[simp] theorem disjointSigma_eRank [Fintype ι] (M : ι → Matroid α)
    (hdisj : Pairwise (Disjoint on fun i ↦ (M i).E)) :
    (Matroid.disjointSigma M hdisj).eRank = ∑ i : ι, (M i).eRank := by
  rw [eRank_def, disjointSigma_ground_eq, disjointSigma_eRk]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← (M i).eRk_inter_ground,
    inter_eq_self_of_subset_right (subset_iUnion (fun j ↦ (M j).E) i), eRk_ground]

/-- Every finite-indexed `Matroid.disjointSigma` of finite-rank matroids has finite rank. -/
instance instRankFiniteDisjointSigma [Finite ι] (M : ι → Matroid α) [∀ i, RankFinite (M i)]
    (hdisj : Pairwise (Disjoint on fun i ↦ (M i).E)) :
    RankFinite (Matroid.disjointSigma M hdisj) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  rw [← eRank_ne_top_iff, disjointSigma_eRank]
  exact (sum_enat_lt_top_of_forall fun i _ ↦
    lt_top_iff_ne_top.mpr ((M i).eRank_ne_top_iff.mpr inferInstance)).ne

/-- Additivity of natural-number subset rank `rk` across a finite-indexed `Matroid.disjointSigma`
when each component has finite rank on `X`. -/
theorem disjointSigma_rk [Fintype ι] (M : ι → Matroid α)
    (hdisj : Pairwise (Disjoint on fun i ↦ (M i).E)) {X : Set α}
    (hX : ∀ i, (M i).IsRkFinite X) :
    (Matroid.disjointSigma M hdisj).rk X = ∑ i : ι, (M i).rk X := by
  have hXsum : (Matroid.disjointSigma M hdisj).IsRkFinite X := eRk_lt_top_iff.mp <| by
    rw [disjointSigma_eRk]; exact sum_enat_lt_top_of_forall fun i _ ↦ (hX i).eRk_lt_top
  rw [← Nat.cast_inj (R := ℕ∞), Nat.cast_sum, cast_rk_eq hXsum, disjointSigma_eRk]
  exact Finset.sum_congr rfl fun i _ ↦ (cast_rk_eq (hX i)).symm

/-- Additivity of natural-number ambient rank `rank` across a finite-indexed `Matroid.disjointSigma`
of finite-rank matroids. -/
theorem disjointSigma_rank [Fintype ι] (M : ι → Matroid α) [∀ i, RankFinite (M i)]
    (hdisj : Pairwise (Disjoint on fun i ↦ (M i).E)) :
    (Matroid.disjointSigma M hdisj).rank = ∑ i : ι, (M i).rank := by
  rw [← rk_ground, disjointSigma_ground_eq,
    disjointSigma_rk M hdisj fun i ↦ (M i).isRkFinite_set _]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← (M i).rk_inter_ground,
    inter_eq_self_of_subset_right (subset_iUnion (fun j ↦ (M j).E) i), rk_ground]

/-- Componentwise greedy selection on a finite direct sum `Matroid.disjointSigma M hdisj`:
taking the union of `(M i).greedyFinsetOn (U i) (τ i)` over `i : ι` produces a base of
`Matroid.disjointSigma M hdisj`. -/
theorem disjointSigma_isBase_biUnion_greedyFinsetOn [Fintype ι] [DecidableEq α]
    (M : ι → Matroid α) (hdisj : Pairwise (Disjoint on fun i ↦ (M i).E))
    (U : ι → Finset α) (hME : ∀ i, (M i).E ⊆ (U i : Set α))
    (n : ι → ℕ) (τ : ∀ i, Fin (n i) ≃ ↥(U i)) :
    (Matroid.disjointSigma M hdisj).IsBase
      ((Finset.univ.biUnion (fun i ↦ (M i).greedyFinsetOn (U i) (τ i)) : Finset α) : Set α) := by
  have hBi : ∀ i, (M i).IsBase (((M i).greedyFinsetOn (U i) (τ i) : Finset α) : Set α) :=
    fun i ↦ isBase_greedyFinsetOn (hME i) (τ i)
  rw [disjointSigma_isBase_iff, Finset.coe_biUnion, Finset.coe_univ]
  have hiUnion_eq : (⋃ i ∈ (Set.univ : Set ι),
      ((M i).greedyFinsetOn (U i) (τ i) : Set α)) =
      ⋃ i : ι, ((M i).greedyFinsetOn (U i) (τ i) : Set α) := by simp
  rw [hiUnion_eq]
  refine ⟨fun i ↦ ?_, iUnion_subset fun i ↦
    (hBi i).subset_ground.trans (subset_iUnion (fun j ↦ (M j).E) i)⟩
  have hinter : (⋃ j : ι, ((M j).greedyFinsetOn (U j) (τ j) : Set α)) ∩ (M i).E =
      ((M i).greedyFinsetOn (U i) (τ i) : Set α) := by
    ext x
    simp only [mem_inter_iff, mem_iUnion]
    refine ⟨fun ⟨⟨j, hxj⟩, hxi⟩ ↦ ?_, fun hxi ↦ ⟨⟨i, hxi⟩, (hBi i).subset_ground hxi⟩⟩
    obtain rfl : j = i := by
      by_contra hne
      exact disjoint_left.mp (hdisj hne) ((hBi j).subset_ground hxj) hxi
    exact hxj
  rw [hinter]
  exact hBi i

private lemma disjointSigma_sum_base_eq_sum_filter [Fintype ι] {K : Type*}
    [AddCommMonoid K] {M : ι → Matroid α} (hdisj : Pairwise (Disjoint on fun i ↦ (M i).E))
    (w : α → K) {B : Finset α} (hB : (Matroid.disjointSigma M hdisj).IsBase (B : Set α)) :
    ∃ (Bi : ι → Finset α),
      (∀ i, (M i).IsBase (Bi i : Set α)) ∧
      ∑ e ∈ B, w e = ∑ i : ι, ∑ e ∈ Bi i, w e := by
  classical
  let Bi : ι → Finset α := fun i ↦ B.filter (fun e ↦ e ∈ (M i).E)
  have hBi_coe : ∀ i, (Bi i : Set α) = (B : Set α) ∩ (M i).E := fun i ↦ by
    ext x; simp [Bi]
  have hB_iff := disjointSigma_isBase_iff.mp hB
  have hBi_base : ∀ i, (M i).IsBase (Bi i : Set α) := fun i ↦ by
    rw [hBi_coe i]; exact hB_iff.1 i
  have hB_eq : B = Finset.univ.biUnion Bi := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Bi, Finset.mem_filter]
    refine ⟨fun hxB ↦ ?_, fun ⟨_, hxB, _⟩ ↦ hxB⟩
    obtain ⟨i, hxi⟩ := mem_iUnion.mp (hB_iff.2 hxB)
    exact ⟨i, hxB, hxi⟩
  have hBi_disj : Set.PairwiseDisjoint (Finset.univ : Finset ι) Bi := fun i _ j _ hij ↦
    Finset.disjoint_left.mpr fun x hxi hxj ↦
      disjoint_left.mp (hdisj hij) (Finset.mem_filter.mp hxi).2 (Finset.mem_filter.mp hxj).2
  refine ⟨Bi, hBi_base, ?_⟩
  conv_lhs => rw [hB_eq]
  exact Finset.sum_biUnion hBi_disj

/-- **Componentwise Minimum-Weight Base Greedy Theorem** for `Matroid.disjointSigma`:
for any finite-indexed direct sum `Matroid.disjointSigma M hdisj`, finite covers `M i.E ⊆ U i`,
weights `w : α → K`, and componentwise nondecreasing enumerations `τ i : Fin (n i) ≃ ↥(U i)`,
the disjoint union `Finset.univ.biUnion (fun i ↦ (M i).greedyFinsetOn (U i) (τ i))` minimizes
`∑ e ∈ B, w e` over all finite bases `B` of `Matroid.disjointSigma M hdisj`. -/
theorem disjointSigma_sum_biUnion_greedyFinsetOn_le_sum_of_isBase [Fintype ι] [DecidableEq α]
    {K : Type*} [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K]
    (M : ι → Matroid α) (hdisj : Pairwise (Disjoint on fun i ↦ (M i).E))
    (U : ι → Finset α) (hME : ∀ i, (M i).E ⊆ (U i : Set α))
    {w : α → K} {n : ι → ℕ} {τ : ∀ i, Fin (n i) ≃ ↥(U i)}
    (hwτ : ∀ i, Monotone (fun j ↦ w (τ i j))) {B : Finset α}
    (hB : (Matroid.disjointSigma M hdisj).IsBase (B : Set α)) :
    ∑ e ∈ Finset.univ.biUnion (fun i ↦ (M i).greedyFinsetOn (U i) (τ i)), w e ≤ ∑ e ∈ B, w e := by
  have hG_disj : Set.PairwiseDisjoint (Finset.univ : Finset ι)
      (fun i ↦ (M i).greedyFinsetOn (U i) (τ i)) := fun i _ j _ hij ↦
    Finset.disjoint_left.mpr fun x hxi hxj ↦
      disjoint_left.mp (hdisj hij)
        ((isBase_greedyFinsetOn (hME i) (τ i)).subset_ground hxi)
        ((isBase_greedyFinsetOn (hME j) (τ j)).subset_ground hxj)
  obtain ⟨Bi, hBi_base, hsum_B⟩ := disjointSigma_sum_base_eq_sum_filter hdisj w hB
  rw [Finset.sum_biUnion hG_disj, hsum_B]
  exact Finset.sum_le_sum fun i _ ↦
    sum_greedyFinsetOn_le_sum_of_isBase (hME i) (hwτ i) (hBi_base i)

/-- **Componentwise Maximum-Weight Base Greedy Theorem** for `Matroid.disjointSigma`:
for componentwise nonincreasing enumerations `σ i : Fin (n i) ≃ ↥(U i)`, the disjoint union
`Finset.univ.biUnion (fun i ↦ (M i).greedyFinsetOn (U i) (σ i))` maximizes `∑ e ∈ B, w e`
over all finite bases `B` of `Matroid.disjointSigma M hdisj`. -/
theorem disjointSigma_sum_le_sum_biUnion_greedyFinsetOn_of_isBase [Fintype ι] [DecidableEq α]
    {K : Type*} [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K]
    (M : ι → Matroid α) (hdisj : Pairwise (Disjoint on fun i ↦ (M i).E))
    (U : ι → Finset α) (hME : ∀ i, (M i).E ⊆ (U i : Set α))
    {w : α → K} {n : ι → ℕ} {σ : ∀ i, Fin (n i) ≃ ↥(U i)}
    (hwσ : ∀ i, Antitone (fun j ↦ w (σ i j))) {B : Finset α}
    (hB : (Matroid.disjointSigma M hdisj).IsBase (B : Set α)) :
    ∑ e ∈ B, w e ≤ ∑ e ∈ Finset.univ.biUnion (fun i ↦ (M i).greedyFinsetOn (U i) (σ i)), w e := by
  have hneg := disjointSigma_sum_biUnion_greedyFinsetOn_le_sum_of_isBase M hdisj U hME
    (w := fun e ↦ -w e) (fun i _ _ hij ↦ neg_le_neg (hwσ i hij)) hB
  simp only [Finset.sum_neg_distrib] at hneg
  exact neg_le_neg_iff.mp hneg

end DisjointSigma

/-! ### 3. Non-Vacuity Witnesses on `Fin 2` and `Fin 3` -/

section Witnesses

/-- Non-vacuity witness for heterogeneous `Matroid.finUnion` on `Fin 2`: taking two distinct
matroids on `Fin 2` (a free matroid on `{0}` and a rank-`1` uniform matroid on `Set.univ`) yields
disjoint bases `{0}` and `{1}` whose union `Set.univ` is a base of `finUnion M` of rank `2`. -/
theorem exists_finUnion_heterogeneous_isBase_fin_two :
    ∃ (M : Fin 2 → Matroid (Fin 2)) (_ : ∀ i, (M i).Finite) (Bs : Fin 2 → Set (Fin 2)),
      M 0 ≠ M 1 ∧ (∀ i, (M i).IsBase (Bs i)) ∧ Pairwise (Disjoint on Bs) ∧
        (finUnion M).IsBase (⋃ i, Bs i) ∧ (finUnion M).rank = 2 := by
  let M : Fin 2 → Matroid (Fin 2) := ![freeOn {0}, unifOn Set.univ 1]
  have hfin : ∀ i, (M i).Finite := fun i ↦ by fin_cases i <;> exact ⟨Set.toFinite _⟩
  let Bs : Fin 2 → Set (Fin 2) := ![{0}, {1}]
  have hne : M 0 ≠ M 1 := fun h ↦ by
    have hE := congrArg Matroid.E h
    have h1 : (1 : Fin 2) ∈ (M 1).E := Set.mem_univ 1
    rw [← hE] at h1
    exact absurd h1 (by simp [M])
  have hBs : ∀ i, (M i).IsBase (Bs i) := fun i ↦ by
    fin_cases i
    · simp [M, Bs]
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, M, Bs]
      rw [unifOn_isBase_iff_of_le (by simp)]
      exact ⟨Set.subset_univ _, encard_singleton 1⟩
  have hdisj : Pairwise (Disjoint on Bs) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact disjoint_singleton.mpr (by decide)
    · exact disjoint_singleton.mpr (by decide)
    · exact (hij rfl).elim
  have hbase := finUnion_isBase_of_pairwiseDisjoint_isBase M hBs hdisj
  have hrk : (finUnion M).rank = 2 := by
    rw [(finUnion_rank_eq_sum_iff M).mpr ⟨Bs, hBs, hdisj⟩, Fin.sum_univ_two]
    have hr0 : (M 0).rank = 1 := by
      rw [← (hBs 0).ncard_eq_rank]; simp [Bs]
    have hr1 : (M 1).rank = 1 := by
      rw [← (hBs 1).ncard_eq_rank]; simp [Bs]
    omega
  exact ⟨M, hfin, Bs, hne, hBs, hdisj, hbase, hrk⟩

/-- Non-vacuity witness for componentwise minimum-weight greedy optimality on
`Matroid.disjointSigma` over `Fin 3`: a `Fin 2`-indexed direct sum of `U_1({0, 1})` and
`U_1({2})` with weights `![1, 5, 2]` has rank `2`, componentwise greedy base `{0, 2}`, and
optimal weight `3`. -/
theorem exists_disjointSigma_greedy_optimal_fin_three :
    ∃ (M : Fin 2 → Matroid (Fin 3)) (hdisj : Pairwise (Disjoint on fun i ↦ (M i).E))
      (U : Fin 2 → Finset (Fin 3)) (w : Fin 3 → ℤ) (n : Fin 2 → ℕ)
      (τ : ∀ i, Fin (n i) ≃ ↥(U i)),
      (∀ i, (M i).E ⊆ (U i : Set (Fin 3))) ∧
      (∀ i, Monotone (fun j ↦ w (τ i j))) ∧
      (Matroid.disjointSigma M hdisj).rank = 2 ∧
      (Matroid.disjointSigma M hdisj).IsBase
        ((Finset.univ.biUnion (fun i ↦ (M i).greedyFinsetOn (U i) (τ i)) : Finset (Fin 3)) :
          Set (Fin 3)) ∧
      (∑ e ∈ Finset.univ.biUnion (fun i ↦ (M i).greedyFinsetOn (U i) (τ i)), w e = 3) ∧
      ∀ B : Finset (Fin 3), (Matroid.disjointSigma M hdisj).IsBase (B : Set (Fin 3)) →
        ∑ e ∈ Finset.univ.biUnion (fun i ↦ (M i).greedyFinsetOn (U i) (τ i)), w e ≤
          ∑ e ∈ B, w e := by
  let U : Fin 2 → Finset (Fin 3) := ![{0, 1}, {2}]
  let M : Fin 2 → Matroid (Fin 3) := fun i ↦ unifOn (U i : Set (Fin 3)) 1
  have hdisj : Pairwise (Disjoint on fun i ↦ (M i).E) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
        simp only [M, U, unifOn_ground, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
          Matrix.cons_val_one, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
          mem_singleton_iff] at hx₁ hx₂
        omega
    · exact Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
        simp only [M, U, unifOn_ground, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
          Matrix.cons_val_one, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
          mem_singleton_iff] at hx₁ hx₂
        omega
    · exact (hij rfl).elim
  have hME : ∀ i, (M i).E ⊆ (U i : Set (Fin 3)) := fun i ↦ by simp [M]
  let w : Fin 3 → ℤ := ![1, 5, 2]
  let n : Fin 2 → ℕ := ![2, 1]
  let τ₀ : Fin 2 ≃ ↥(U 0) :=
    { toFun := fun j ↦ if j = 0 then ⟨0, by simp [U]⟩ else ⟨1, by simp [U]⟩
      invFun := fun x ↦ if x.val = 0 then 0 else 1
      left_inv := fun j ↦ by fin_cases j <;> rfl
      right_inv := fun ⟨x, hx⟩ ↦ by
        simp only [U, Matrix.cons_val_zero, Finset.mem_insert,
          Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> rfl }
  let τ₁ : Fin 1 ≃ ↥(U 1) :=
    { toFun := fun _ ↦ ⟨2, by simp [U]⟩
      invFun := fun _ ↦ 0
      left_inv := fun j ↦ by fin_cases j; rfl
      right_inv := fun ⟨x, hx⟩ ↦ by
        simp only [U, Matrix.cons_val_one, Matrix.cons_val_zero,
          Finset.mem_singleton] at hx
        subst hx; rfl }
  let τ : ∀ i : Fin 2, Fin (n i) ≃ ↥(U i) :=
    Fin.cases τ₀ (Fin.cases τ₁ (fun i ↦ Fin.elim0 i))
  have hwτ : ∀ i, Monotone (fun j ↦ w (τ i j)) := fun i ↦ by
    fin_cases i
    · intro a b hab
      fin_cases a <;> fin_cases b
      · exact le_rfl
      · change w 0 ≤ w 1; decide
      · exact absurd hab (by decide)
      · exact le_rfl
    · intro a b _
      fin_cases a; fin_cases b; exact le_rfl
  have hB0 : (M 0).IsBase ({0} : Set (Fin 3)) := by
    rw [unifOn_isBase_iff_of_le]
    · exact ⟨by simp [U], encard_singleton 0⟩
    · have : ((U 0 : Set (Fin 3))).encard = 2 := by
        simp [U, encard_pair (by decide : (0 : Fin 3) ≠ 1)]
      rw [this]; exact one_le_two
  have hB1 : (M 1).IsBase ({2} : Set (Fin 3)) := by
    rw [unifOn_isBase_iff_of_le]
    · exact ⟨by simp [U], encard_singleton 2⟩
    · simp [U]
  have hrk : (Matroid.disjointSigma M hdisj).rank = 2 := by
    rw [disjointSigma_rank M hdisj, Fin.sum_univ_two, ← hB0.ncard_eq_rank, ← hB1.ncard_eq_rank,
      ncard_singleton, ncard_singleton]
  have hbase := disjointSigma_isBase_biUnion_greedyFinsetOn M hdisj U hME n τ
  have hopt := fun (B : Finset (Fin 3))
      (hB : (Matroid.disjointSigma M hdisj).IsBase (B : Set (Fin 3))) ↦
    disjointSigma_sum_biUnion_greedyFinsetOn_le_sum_of_isBase M hdisj U hME hwτ hB
  have hval : ∑ e ∈ Finset.univ.biUnion (fun i ↦ (M i).greedyFinsetOn (U i) (τ i)), w e = 3 := by
    have h02_base :
        (Matroid.disjointSigma M hdisj).IsBase (({0, 2} : Finset (Fin 3)) : Set (Fin 3)) := by
      rw [disjointSigma_isBase_iff]
      refine ⟨fun i ↦ ?_, ?_⟩
      · fin_cases i
        · dsimp only
          have hcap : ({0, 2} : Set (Fin 3)) ∩ (M 0).E = {0} := by
            ext x; simp [M, U]; omega
          simpa [hcap] using hB0
        · dsimp only
          have hcap : ({0, 2} : Set (Fin 3)) ∩ (M 1).E = {2} := by
            ext x; simp [M, U]
          simpa [hcap] using hB1
      · intro x hx
        simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hx
        rcases hx with rfl | rfl
        · exact mem_iUnion.mpr ⟨0, by simp [M, U]⟩
        · exact mem_iUnion.mpr ⟨1, by simp [M, U]⟩
    have hle3 : ∑ e ∈ Finset.univ.biUnion (fun i ↦ (M i).greedyFinsetOn (U i) (τ i)), w e ≤ 3 :=
      (hopt {0, 2} h02_base).trans_eq (by decide)
    have hge3 : 3 ≤ ∑ e ∈ Finset.univ.biUnion (fun i ↦ (M i).greedyFinsetOn (U i) (τ i)), w e := by
      obtain ⟨Bi, hBi_base, hsum_eq⟩ := disjointSigma_sum_base_eq_sum_filter hdisj w hbase
      rw [hsum_eq, Fin.sum_univ_two]
      have hnonneg : ∀ y : Fin 3, 0 ≤ w y := fun y ↦ by fin_cases y <;> decide
      have hB0_ge : 1 ≤ ∑ e ∈ Bi 0, w e := by
        have hc : (Bi 0).card = 1 := by
          rw [← ncard_coe_finset, (hBi_base 0).ncard_eq_rank, ← hB0.ncard_eq_rank, ncard_singleton]
        obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (Bi 0).card)
        have hwx : 1 ≤ w x := by fin_cases x <;> decide
        exact hwx.trans (Finset.single_le_sum (fun y _ ↦ hnonneg y) hx)
      have hB1_ge : 2 ≤ ∑ e ∈ Bi 1, w e := by
        have hsub : (Bi 1 : Set (Fin 3)) ⊆ {2} := by simpa [M, U] using (hBi_base 1).subset_ground
        have hc : (Bi 1).card = 1 := by
          rw [← ncard_coe_finset, (hBi_base 1).ncard_eq_rank, ← hB1.ncard_eq_rank, ncard_singleton]
        obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (Bi 1).card)
        have hx2 : x = 2 := mem_singleton_iff.mp (hsub hx)
        exact (show (2 : ℤ) ≤ w 2 by decide).trans
          (Finset.single_le_sum (fun y _ ↦ hnonneg y) (hx2 ▸ hx))
      omega
    omega
  exact ⟨M, hdisj, U, w, n, τ, hME, hwτ, hrk, hbase, hval, hopt⟩

end Witnesses

end Matroid
