/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.Matrix.DoublyStochasticArray
public import Mathlib.LinearAlgebra.Matrix.Permanent
public import TauCeti.Data.Matrix.TotalSupport

import PaperLib.Combinatorics.Hall.Permutation

/-!
# Indecomposable Matrices, Tie Points, and Permanental Minors

This module develops partly decomposable, fully indecomposable, and nearly decomposable square
matrices, Hartfiel's characterization of full indecomposability via bipartite connectivity and
total support, single-entry erasure and augmentation-erasure tie points, zero-pattern faces of the
Birkhoff polytope, row-indexed permanent formulas and `(n + 1) × (n + 1)` permanental minors, and
sharpness and non-vacuity witnesses.

## Main declarations

* `Matrix.IsPartlyDecomposable`, `Matrix.isPartlyDecomposable_def`,
  `Matrix.isPartlyDecomposable_fin_iff`, `Matrix.isPartlyDecomposable_congr`,
  `Matrix.isPartlyDecomposable_transpose_iff`, `Matrix.isPartlyDecomposable_reindex_iff`:
  partly decomposable square matrices and invariance under zero-pattern equivalence, transposition,
  and simultaneous reindexing.
* `Matrix.IsFullyIndecomposable`, `Matrix.isFullyIndecomposable_def`,
  `Matrix.not_isFullyIndecomposable_iff`, `Matrix.isFullyIndecomposable_congr`,
  `Matrix.isFullyIndecomposable_transpose_iff`, `Matrix.isFullyIndecomposable_reindex_iff`:
  fully indecomposable square matrices.
* `Matrix.eraseEntry`, `Matrix.eraseEntry_def`, `Matrix.eraseEntry_apply`,
  `Matrix.eraseEntry_apply_self`, `Matrix.eraseEntry_apply_of_ne`,
  `Matrix.IsNearlyDecomposable`, `Matrix.isNearlyDecomposable_def`,
  `Matrix.isNearlyDecomposable_iff_of_nonneg`, `Matrix.isNearlyDecomposable_congr`:
  single-entry erasure and nearly decomposable square matrices.
* `Matrix.isFullyIndecomposable_iff_connected_and_hasTotalSupport`,
  `Matrix.isPartlyDecomposable_of_not_hasTotalSupport`,
  `Matrix.hasTotalSupport_of_finset_perm`,
  `Matrix.not_hasTotalSupport_eraseEntry_of_witness`:
  Hartfiel's characterization of full indecomposability via `Matrix.supportGraph` connectivity and
  `Matrix.HasTotalSupport`, together with finite-permutation total-support criteria and forced-edge
  erasure obstructions.
* `Matrix.augmentEraseEntry`, `Matrix.augmentEraseEntry_def`, `Matrix.augmentEraseEntry_apply`,
  `Matrix.entrySupport_augmentEraseEntry`, `Matrix.IsTiePoint`, `Matrix.isTiePoint_def`,
  `Matrix.isTiePoint_iff_of_nonneg`, `Matrix.not_isTiePoint_iff`, `Matrix.isTiePoint_congr`:
  augmentation-erasure matrices and Hartfiel tie points.
* `Matrix.doublyStochasticFace`, `Matrix.doublyStochasticFace_def`,
  `Matrix.mem_doublyStochasticFace_iff`, `Matrix.convex_doublyStochasticFace`,
  `Matrix.two_le_card_of_mem_doublyStochasticFace`, `Matrix.zeroComplement`,
  `Matrix.zeroComplement_def`, `Matrix.mem_zeroComplement_iff`,
  `Matrix.zeroComplement_eq_compl_entrySupport`, `Matrix.submatrixSuccAbove`,
  `Matrix.submatrixSuccAbove_def`, `Matrix.submatrixSuccAbove_apply`,
  `Matrix.permanent_eq_sum_prod_row`, `Matrix.permanent_eq_sum_of_support_subset`,
  `Matrix.permanent_updateRow_single_one`, `Matrix.permanent_succ_row`:
  zero-pattern faces of `doublyStochastic`, zero complements, `(n + 1) × (n + 1)` row-column
  deletion submatrices, row-indexed permanent formulas, and Laplace-type permanental expansion.
* `Matrix.fin1_zero_isFullyIndecomposable_and_not_hasTotalSupport`,
  `Matrix.fin2AllOnes`, `Matrix.isNearlyDecomposable_fin2AllOnes`,
  `Matrix.fin3BidiagCycle`, `Matrix.isNearlyDecomposable_fin3BidiagCycle`,
  `Matrix.isTiePoint_fin3BidiagCycle_zero_two`:
  `Fin 1` sharpness witness for `2 ≤ Fintype.card ι` and `Fin 2` / `Fin 3` nearly decomposable and
  tie-point witnesses.

## References

* Yair Lavi, *A Counterexample to the Foregger–Sinkhorn Tie-Point Conjecture*, arXiv:2608.13025
  (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Matrix

/-! ### 1. Partly decomposable, fully indecomposable, and nearly decomposable matrices -/

section Decomposable

/-- A square matrix `A : Matrix ι ι R` is *partly decomposable* if there exist nonempty row and
column subsets `S, T : Finset ι` with `S.card + T.card = Fintype.card ι` on which `A` vanishes
identically. -/
def IsPartlyDecomposable {ι R : Type*} [Fintype ι] [Zero R] (A : Matrix ι ι R) : Prop :=
  ∃ S T : Finset ι, S.Nonempty ∧ T.Nonempty ∧ S.card + T.card = Fintype.card ι ∧
    ∀ i ∈ S, ∀ j ∈ T, A i j = 0

theorem isPartlyDecomposable_def {ι R : Type*} [Fintype ι] [Zero R] (A : Matrix ι ι R) :
    A.IsPartlyDecomposable ↔
      ∃ S T : Finset ι, S.Nonempty ∧ T.Nonempty ∧ S.card + T.card = Fintype.card ι ∧
        ∀ i ∈ S, ∀ j ∈ T, A i j = 0 := Iff.rfl

/-- On `Fin n`, `A.IsPartlyDecomposable` holds if and only if `A` has an `s × (n - s)` zero
submatrix with `1 ≤ s` and `s < n`. -/
theorem isPartlyDecomposable_fin_iff {n : ℕ} {R : Type*} [Zero R] {A : Matrix (Fin n) (Fin n) R} :
    A.IsPartlyDecomposable ↔
      ∃ s : ℕ, 1 ≤ s ∧ s < n ∧ ∃ S T : Finset (Fin n),
        S.card = s ∧ T.card = n - s ∧ ∀ i ∈ S, ∀ j ∈ T, A i j = 0 := by
  rw [isPartlyDecomposable_def, Fintype.card_fin]
  constructor
  · rintro ⟨S, T, hS, hT, hcard, hzero⟩
    have hs1 : 1 ≤ S.card := hS.card_pos
    have ht1 : 1 ≤ T.card := hT.card_pos
    exact ⟨S.card, hs1, by omega, S, T, rfl, by omega, hzero⟩
  · rintro ⟨s, hs1, hsn, S, T, hScard, hTcard, hzero⟩
    refine ⟨S, T, Finset.card_pos.mp (by omega), Finset.card_pos.mp (by omega), by omega, hzero⟩

/-- `Matrix.IsPartlyDecomposable` depends only on the zero pattern of the matrix. -/
theorem isPartlyDecomposable_congr {ι R S : Type*} [Fintype ι] [Zero R] [Zero S]
    {A : Matrix ι ι R} {B : Matrix ι ι S} (h : ∀ i j, A i j = 0 ↔ B i j = 0) :
    A.IsPartlyDecomposable ↔ B.IsPartlyDecomposable := by
  simp only [isPartlyDecomposable_def, h]

/-- Transposing a square matrix preserves `Matrix.IsPartlyDecomposable`. -/
theorem isPartlyDecomposable_transpose_iff {ι R : Type*} [Fintype ι] [Zero R]
    {A : Matrix ι ι R} : Aᵀ.IsPartlyDecomposable ↔ A.IsPartlyDecomposable := by
  rw [isPartlyDecomposable_def, isPartlyDecomposable_def]
  constructor
  · rintro ⟨S, T, hS, hT, hcard, hzero⟩
    exact ⟨T, S, hT, hS, by omega, fun i hi j hj ↦ hzero j hj i hi⟩
  · rintro ⟨S, T, hS, hT, hcard, hzero⟩
    exact ⟨T, S, hT, hS, by omega, fun i hi j hj ↦ hzero j hj i hi⟩

/-- Simultaneous row and column reindexing along equivalences preserves
`Matrix.IsPartlyDecomposable`. -/
theorem isPartlyDecomposable_reindex_iff {ι κ R : Type*} [Fintype ι] [Fintype κ] [Zero R]
    (e₁ e₂ : ι ≃ κ) {A : Matrix ι ι R} :
    (A.reindex e₁ e₂).IsPartlyDecomposable ↔ A.IsPartlyDecomposable := by
  rw [isPartlyDecomposable_def, isPartlyDecomposable_def]
  have hcard_eq : Fintype.card κ = Fintype.card ι := Fintype.card_congr e₁.symm
  constructor
  · rintro ⟨S, T, hS, hT, hcard, hzero⟩
    refine ⟨S.map e₁.symm.toEmbedding, T.map e₂.symm.toEmbedding, hS.map, hT.map, ?_, ?_⟩
    · simpa [hcard_eq] using hcard
    · intro i hi j hj
      rcases Finset.mem_map.mp hi with ⟨i', hi', rfl⟩
      rcases Finset.mem_map.mp hj with ⟨j', hj', rfl⟩
      exact hzero i' hi' j' hj'
  · rintro ⟨S, T, hS, hT, hcard, hzero⟩
    refine ⟨S.map e₁.toEmbedding, T.map e₂.toEmbedding, hS.map, hT.map, ?_, ?_⟩
    · simpa [hcard_eq] using hcard
    · intro i' hi' j' hj'
      rcases Finset.mem_map.mp hi' with ⟨i, hi, rfl⟩
      rcases Finset.mem_map.mp hj' with ⟨j, hj, rfl⟩
      simpa using hzero i hi j hj

/-- A square matrix `A : Matrix ι ι R` is *fully indecomposable* if it is not partly
decomposable. -/
def IsFullyIndecomposable {ι R : Type*} [Fintype ι] [Zero R] (A : Matrix ι ι R) : Prop :=
  ¬ A.IsPartlyDecomposable

theorem isFullyIndecomposable_def {ι R : Type*} [Fintype ι] [Zero R] (A : Matrix ι ι R) :
    A.IsFullyIndecomposable ↔ ¬ A.IsPartlyDecomposable := Iff.rfl

@[simp, grind =]
theorem not_isFullyIndecomposable_iff {ι R : Type*} [Fintype ι] [Zero R] {A : Matrix ι ι R} :
    ¬ A.IsFullyIndecomposable ↔ A.IsPartlyDecomposable :=
  not_not

/-- `Matrix.IsFullyIndecomposable` depends only on the zero pattern of the matrix. -/
theorem isFullyIndecomposable_congr {ι R S : Type*} [Fintype ι] [Zero R] [Zero S]
    {A : Matrix ι ι R} {B : Matrix ι ι S} (h : ∀ i j, A i j = 0 ↔ B i j = 0) :
    A.IsFullyIndecomposable ↔ B.IsFullyIndecomposable :=
  not_congr (isPartlyDecomposable_congr h)

/-- Transposing a square matrix preserves `Matrix.IsFullyIndecomposable`. -/
theorem isFullyIndecomposable_transpose_iff {ι R : Type*} [Fintype ι] [Zero R]
    {A : Matrix ι ι R} : Aᵀ.IsFullyIndecomposable ↔ A.IsFullyIndecomposable :=
  not_congr isPartlyDecomposable_transpose_iff

/-- Simultaneous row and column reindexing along equivalences preserves
`Matrix.IsFullyIndecomposable`. -/
theorem isFullyIndecomposable_reindex_iff {ι κ R : Type*} [Fintype ι] [Fintype κ] [Zero R]
    (e₁ e₂ : ι ≃ κ) {A : Matrix ι ι R} :
    (A.reindex e₁ e₂).IsFullyIndecomposable ↔ A.IsFullyIndecomposable :=
  not_congr (isPartlyDecomposable_reindex_iff e₁ e₂)

/-- The matrix obtained from `A` by replacing the `(i, j)`-entry with `0` and leaving all other
entries unchanged. -/
def eraseEntry {ι κ R : Type*} [DecidableEq ι] [DecidableEq κ] [Zero R]
    (A : Matrix ι κ R) (i : ι) (j : κ) : Matrix ι κ R :=
  Matrix.of fun r c ↦ if r = i ∧ c = j then 0 else A r c

theorem eraseEntry_def {ι κ R : Type*} [DecidableEq ι] [DecidableEq κ] [Zero R]
    (A : Matrix ι κ R) (i : ι) (j : κ) :
    A.eraseEntry i j = Matrix.of fun r c ↦ if r = i ∧ c = j then 0 else A r c := rfl

@[simp, grind =]
theorem eraseEntry_apply {ι κ R : Type*} [DecidableEq ι] [DecidableEq κ] [Zero R]
    (A : Matrix ι κ R) (i r : ι) (j c : κ) :
    A.eraseEntry i j r c = if r = i ∧ c = j then 0 else A r c := rfl

theorem eraseEntry_apply_self {ι κ R : Type*} [DecidableEq ι] [DecidableEq κ] [Zero R]
    (A : Matrix ι κ R) (i : ι) (j : κ) :
    A.eraseEntry i j i j = 0 := by
  simp

theorem eraseEntry_apply_of_ne {ι κ R : Type*} [DecidableEq ι] [DecidableEq κ] [Zero R]
    (A : Matrix ι κ R) {i r : ι} {j c : κ} (h : ¬ (r = i ∧ c = j)) :
    A.eraseEntry i j r c = A r c := by
  simp [h]

/-- A square matrix `A` is *nearly decomposable* if `A` is fully indecomposable and erasing any
single nonzero entry produces a partly decomposable matrix. -/
def IsNearlyDecomposable {ι R : Type*} [Fintype ι] [DecidableEq ι] [Zero R]
    (A : Matrix ι ι R) : Prop :=
  A.IsFullyIndecomposable ∧ ∀ i j, A i j ≠ 0 → (A.eraseEntry i j).IsPartlyDecomposable

theorem isNearlyDecomposable_def {ι R : Type*} [Fintype ι] [DecidableEq ι] [Zero R]
    (A : Matrix ι ι R) :
    A.IsNearlyDecomposable ↔
      A.IsFullyIndecomposable ∧ ∀ i j, A i j ≠ 0 → (A.eraseEntry i j).IsPartlyDecomposable :=
  Iff.rfl

/-- For an entrywise nonnegative matrix `A`, `A.IsNearlyDecomposable` is equivalent to full
indecomposability together with partial decomposability after erasing any strictly positive
entry. -/
theorem isNearlyDecomposable_iff_of_nonneg {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [Zero R] [PartialOrder R] {A : Matrix ι ι R} (hA : ∀ i j, 0 ≤ A i j) :
    A.IsNearlyDecomposable ↔
      A.IsFullyIndecomposable ∧ ∀ i j, 0 < A i j → (A.eraseEntry i j).IsPartlyDecomposable := by
  rw [isNearlyDecomposable_def]
  refine and_congr_right fun _ ↦ forall₂_congr fun i j ↦ imp_congr_left ?_
  exact ⟨fun hne ↦ lt_of_le_of_ne (hA i j) (Ne.symm hne), ne_of_gt⟩

/-- `Matrix.IsNearlyDecomposable` depends only on the zero pattern of the matrix. -/
theorem isNearlyDecomposable_congr {ι R S : Type*} [Fintype ι] [DecidableEq ι] [Zero R] [Zero S]
    {A : Matrix ι ι R} {B : Matrix ι ι S} (h : ∀ i j, A i j = 0 ↔ B i j = 0) :
    A.IsNearlyDecomposable ↔ B.IsNearlyDecomposable := by
  rw [isNearlyDecomposable_def, isNearlyDecomposable_def, isFullyIndecomposable_congr h]
  refine and_congr_right fun _ ↦ forall₂_congr fun i j ↦ ?_
  have herase : ∀ r c, A.eraseEntry i j r c = 0 ↔ B.eraseEntry i j r c = 0 := fun r c ↦ by
    by_cases hrc : r = i ∧ c = j <;> simp [hrc, h r c]
  exact imp_congr (not_congr (h i j)) (isPartlyDecomposable_congr herase)

end Decomposable

/-! ### 2. Hartfiel's characterization and single-edge deletion lemmas -/

section Hartfiel

private lemma hasTotalSupport_of_isFullyIndecomposable {ι R : Type*} [Fintype ι] [Zero R]
    {A : Matrix ι ι R} (hn : 2 ≤ Fintype.card ι) (hA : A.IsFullyIndecomposable) :
    A.HasTotalSupport := by
  classical
  rw [hasTotalSupport_iff]
  have hne0 : A ≠ 0 := by
    intro h0
    obtain ⟨i₀⟩ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    have hcompl_ne : ({i₀}ᶜ : Finset ι).Nonempty := by
      rw [← Finset.card_pos, Finset.card_compl, Finset.card_singleton]
      omega
    refine hA ⟨{i₀}, {i₀}ᶜ, Finset.singleton_nonempty i₀, hcompl_ne, ?_, ?_⟩
    · rw [Finset.card_compl, Finset.card_singleton]; omega
    · intro i _ j _; simp [h0]
  refine ⟨hne0, fun i₀ j₀ hij₀ ↦ ?_⟩
  let t : ι → Finset ι := fun i ↦ Finset.univ.filter fun j ↦ A i j ≠ 0
  have hmem₀ : j₀ ∈ t i₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hij₀⟩
  have hhall : ∀ S : Finset ι, i₀ ∉ S → S.card ≤ ((S.biUnion t).erase j₀).card := by
    intro S hi₀S
    by_contra! hlt
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hSlt : S.card < Fintype.card ι := by
      have hsub : S ⊂ Finset.univ :=
        Finset.ssubset_iff_of_subset (Finset.subset_univ S) |>.mpr ⟨i₀, Finset.mem_univ i₀, hi₀S⟩
      simpa using Finset.card_lt_card hsub
    let U : Finset ι := insert j₀ (S.biUnion t)
    have hUcard : U.card ≤ S.card := by
      by_cases hj₀ : j₀ ∈ S.biUnion t
      · have hUeq : U = S.biUnion t := Finset.insert_eq_of_mem hj₀
        have herase : ((S.biUnion t).erase j₀).card + 1 = (S.biUnion t).card :=
          Finset.card_erase_add_one hj₀
        rw [hUeq]; omega
      · have herase : (S.biUnion t).erase j₀ = S.biUnion t := Finset.erase_eq_of_notMem hj₀
        rw [herase] at hlt
        rw [Finset.card_insert_of_notMem hj₀]; omega
    have hUcompl : Fintype.card ι - S.card ≤ Uᶜ.card := by
      rw [Finset.card_compl]; omega
    obtain ⟨T, hTU, hTcard⟩ := Finset.exists_subset_card_eq hUcompl
    have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
    refine hA ⟨S, T, hSne, hTne, by omega, fun i hi j hj ↦ ?_⟩
    by_contra hnij
    have hjU : j ∈ U := Finset.mem_insert_of_mem
      (Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hnij⟩⟩)
    exact Finset.mem_compl.mp (hTU hj) hjU
  obtain ⟨σ, hσ₀, hσ⟩ := (Equiv.Perm.exists_apply_eq_of_hall_iff t i₀ j₀).mp ⟨hmem₀, hhall⟩
  exact ⟨σ, hσ₀, fun k ↦ (Finset.mem_filter.mp (hσ k)).2⟩

private lemma connected_supportGraph_of_isFullyIndecomposable {ι R : Type*} [Fintype ι] [Zero R]
    {A : Matrix ι ι R} (hn : 2 ≤ Fintype.card ι) (hA : A.IsFullyIndecomposable)
    (hts : A.HasTotalSupport) :
    A.supportGraph.Connected := by
  classical
  obtain ⟨hne0, hts_perm⟩ := hasTotalSupport_iff.mp hts
  obtain ⟨i₀⟩ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨i₁, j₁, hij₁⟩ : ∃ i j, A i j ≠ 0 := by
    by_contra! hzero
    exact hne0 (Matrix.ext hzero)
  obtain ⟨σ, -, hσ⟩ := hts_perm i₁ j₁ hij₁
  let Rset : Finset ι := Finset.univ.filter fun i ↦ A.supportGraph.Reachable (.inl i₀) (.inl i)
  let Cset : Finset ι := Finset.univ.filter fun j ↦ A.supportGraph.Reachable (.inl i₀) (.inr j)
  have hi₀R : i₀ ∈ Rset := Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, .rfl⟩
  have hRC_equiv : ∀ i : ι, i ∈ Rset ↔ σ i ∈ Cset := fun i ↦ by
    simp only [Rset, Cset, Finset.mem_filter, Finset.mem_univ, true_and]
    have hadj : A.supportGraph.Adj (.inl i) (.inr (σ i)) :=
      (supportGraph_adj_inl_inr A i (σ i)).mpr (hσ i)
    exact ⟨fun hr ↦ hr.trans hadj.reachable, fun hc ↦ hc.trans hadj.symm.reachable⟩
  have hC_eq_image : Cset = Rset.image σ := by
    ext j
    refine ⟨fun hj ↦ Finset.mem_image.mpr ⟨σ.symm j, ?_, σ.apply_symm_apply j⟩, fun hj ↦ ?_⟩
    · rw [hRC_equiv]; simpa using hj
    · rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
      exact (hRC_equiv i).mp hi
  have hcard_RC : Rset.card = Cset.card := by
    rw [hC_eq_image, Finset.card_image_of_injective Rset σ.injective]
  have hC_univ : Cset = Finset.univ := by
    by_contra hne
    have hTne : Csetᶜ.Nonempty := by
      by_contra hTe
      rw [Finset.not_nonempty_iff_eq_empty, Finset.compl_eq_empty_iff] at hTe
      exact hne hTe
    refine hA ⟨Rset, Csetᶜ, ⟨i₀, hi₀R⟩, hTne, ?_, fun i hi j hj ↦ ?_⟩
    · rw [hcard_RC, Finset.card_compl]
      exact Nat.add_sub_of_le (Finset.card_le_univ Cset)
    · by_contra hnij
      have hr_i : A.supportGraph.Reachable (.inl i₀) (.inl i) := (Finset.mem_filter.mp hi).2
      have hadj : A.supportGraph.Adj (.inl i) (.inr j) :=
        (supportGraph_adj_inl_inr A i j).mpr hnij
      have hjC : j ∈ Cset :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, hr_i.trans hadj.reachable⟩
      exact Finset.mem_compl.mp hj hjC
  have hR_univ : Rset = Finset.univ := by
    ext i
    simp only [Finset.mem_univ, iff_true]
    rw [hRC_equiv, hC_univ]
    exact Finset.mem_univ _
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨.inl i₀, ?_⟩
  rintro (i | j)
  · have hiR : i ∈ Rset := by rw [hR_univ]; exact Finset.mem_univ i
    exact (Finset.mem_filter.mp hiR).2
  · have hjC : j ∈ Cset := by rw [hC_univ]; exact Finset.mem_univ j
    exact (Finset.mem_filter.mp hjC).2

/-- **Hartfiel's characterization of fully indecomposable matrices** (Hartfiel, *Proc. Amer. Math.
Soc.* 27 (1971), 222–228): for any finite index type `ι` with `2 ≤ Fintype.card ι`, a square matrix
`A : Matrix ι ι R` is fully indecomposable if and only if its bipartite support graph
`A.supportGraph` is connected and `A` has total support. -/
theorem isFullyIndecomposable_iff_connected_and_hasTotalSupport {ι R : Type*} [Fintype ι]
    [Zero R] {A : Matrix ι ι R} (hn : 2 ≤ Fintype.card ι) :
    A.IsFullyIndecomposable ↔ A.supportGraph.Connected ∧ A.HasTotalSupport := by
  classical
  constructor
  · intro hA
    have hts := hasTotalSupport_of_isFullyIndecomposable hn hA
    exact ⟨connected_supportGraph_of_isFullyIndecomposable hn hA hts, hts⟩
  · rintro ⟨hconn, hts⟩ ⟨S, T, ⟨s₀, hs₀⟩, ⟨t₀, ht₀⟩, hcard, hzero⟩
    have hScard_eq : S.card = Tᶜ.card := by
      rw [Finset.card_compl]
      have hle : T.card ≤ Fintype.card ι := Finset.card_le_univ T
      omega
    have hcross : ∀ i' ∈ Sᶜ, ∀ j' ∈ Tᶜ, A i' j' = 0 := by
      intro i' hi' j' hj'
      by_contra hnij
      obtain ⟨τ, hτij, hτ⟩ := (hasTotalSupport_iff.mp hts).2 i' j' hnij
      have himg_sub : S.image τ ⊆ Tᶜ := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨s, hs, rfl⟩
        exact Finset.mem_compl.mpr fun hmemT ↦ hτ s (hzero s hs (τ s) hmemT)
      have himg_eq : S.image τ = Tᶜ :=
        Finset.eq_of_subset_of_card_le himg_sub
          (by rw [Finset.card_image_of_injective S τ.injective, hScard_eq])
      have hj'_img : τ i' ∈ S.image τ := by rwa [himg_eq, hτij]
      rcases Finset.mem_image.mp hj'_img with ⟨s, hs, hs_eq⟩
      have hsi' : s = i' := τ.injective hs_eq
      exact Finset.mem_compl.mp hi' (hsi' ▸ hs)
    let U : Set (ι ⊕ ι) := {v | match v with | .inl i => i ∈ S | .inr j => j ∈ Tᶜ}
    have hclosed : ∀ u v : ι ⊕ ι, u ∈ U → A.supportGraph.Adj u v → v ∈ U := by
      rintro (i | j) (i' | j') hu hadj
      · exact (supportGraph_not_adj_inl_inl A i i' hadj).elim
      · have hnij : A i j' ≠ 0 := (supportGraph_adj_inl_inr A i j').mp hadj
        exact Finset.mem_compl.mpr fun hj'T ↦ hnij (hzero i hu j' hj'T)
      · have hnij : A i' j ≠ 0 := (supportGraph_adj_inr_inl A j i').mp hadj
        by_contra hi'S
        exact hnij (hcross i' (Finset.mem_compl.mpr hi'S) j hu)
      · exact (supportGraph_not_adj_inr_inr A j j' hadj).elim
    have hwalk_U : ∀ {u v : ι ⊕ ι}, A.supportGraph.Walk u v → u ∈ U → v ∈ U := by
      intro u v w hu
      induction w with
      | nil => exact hu
      | cons hadj w' ih => exact ih (hclosed _ _ hu hadj)
    obtain ⟨w⟩ := hconn.preconnected (.inl s₀) (.inr t₀)
    have ht₀U : (.inr t₀ : ι ⊕ ι) ∈ U := hwalk_U w hs₀
    exact Finset.mem_compl.mp ht₀U ht₀

/-- Any square matrix of order `2 ≤ Fintype.card ι` without total support is partly
decomposable. -/
theorem isPartlyDecomposable_of_not_hasTotalSupport {ι R : Type*} [Fintype ι] [Zero R]
    {A : Matrix ι ι R} (hn : 2 ≤ Fintype.card ι) (h : ¬ A.HasTotalSupport) :
    A.IsPartlyDecomposable := by
  classical
  rw [← not_isFullyIndecomposable_iff,
    isFullyIndecomposable_iff_connected_and_hasTotalSupport hn]
  exact fun hboth ↦ h hboth.2

/-- A square matrix `A` on a nonempty index type `ι` has total support whenever a nonempty finite
set `M` of supporting permutations covers every nonzero entry of `A`. -/
theorem hasTotalSupport_of_finset_perm {ι R : Type*} [Nonempty ι] [Zero R] {A : Matrix ι ι R}
    (M : Finset (Equiv.Perm ι)) (hM_ne : M.Nonempty)
    (hM_supp : ∀ σ ∈ M, ∀ k, A k (σ k) ≠ 0)
    (hM_cover : ∀ i j, A i j ≠ 0 → ∃ σ ∈ M, σ i = j) :
    A.HasTotalSupport := by
  rw [hasTotalSupport_iff]
  refine ⟨?_, fun i j hij ↦ ?_⟩
  · intro hA0
    rcases hM_ne with ⟨σ₀, hσ₀⟩
    obtain ⟨k₀⟩ := ‹Nonempty ι›
    exact hM_supp σ₀ hσ₀ k₀ (by simp [hA0])
  · rcases hM_cover i j hij with ⟨σ, hσM, hσij⟩
    exact ⟨σ, hσij, hM_supp σ hσM⟩

/-- If every supporting permutation of `A` passing through a nonzero entry `f ≠ e` is forced to
pass through `e`, then erasing `e` destroys total support. -/
theorem not_hasTotalSupport_eraseEntry_of_witness {ι R : Type*} [DecidableEq ι] [Zero R]
    {A : Matrix ι ι R} {e f : ι × ι} (hef : f ≠ e) (hf : A f.1 f.2 ≠ 0)
    (hforced : ∀ σ : Equiv.Perm ι, (∀ k, A k (σ k) ≠ 0) → σ f.1 = f.2 → σ e.1 = e.2) :
    ¬ (A.eraseEntry e.1 e.2).HasTotalSupport := by
  intro hts
  have hf_ne : ¬ (f.1 = e.1 ∧ f.2 = e.2) := by
    rintro ⟨h1, h2⟩
    exact hef (Prod.ext h1 h2)
  have hf_erase : (A.eraseEntry e.1 e.2) f.1 f.2 ≠ 0 := by
    rwa [eraseEntry_apply_of_ne A hf_ne]
  obtain ⟨σ, hσf, hσ_supp⟩ := (hasTotalSupport_iff.mp hts).2 f.1 f.2 hf_erase
  have hσA : ∀ k, A k (σ k) ≠ 0 := fun k ↦ by
    have hk := hσ_supp k
    by_cases hke : k = e.1 ∧ σ k = e.2
    · rcases hke with ⟨rfl, hσke⟩
      rw [hσke, eraseEntry_apply_self] at hk
      exact (hk rfl).elim
    · rwa [eraseEntry_apply_of_ne A hke] at hk
  have hσe : σ e.1 = e.2 := hforced σ hσA hσf
  have he0 : (A.eraseEntry e.1 e.2) e.1 (σ e.1) = 0 := by
    rw [hσe, eraseEntry_apply_self]
  exact hσ_supp e.1 he0

end Hartfiel

/-! ### 3. Tie points (Hartfiel 1971, p. 224) -/

section TiePoints

/-- The matrix obtained from `A` by erasing entry `e` (setting it to `0`) and, if `g ≠ e`, setting
entry `g` to `1`. When `g = e`, entry `e` is set to `0`. -/
def augmentEraseEntry {ι R : Type*} [DecidableEq ι] [Zero R] [One R]
    (A : Matrix ι ι R) (g e : ι × ι) : Matrix ι ι R :=
  Matrix.of fun r c ↦ if (r, c) = e then 0 else if (r, c) = g then 1 else A r c

theorem augmentEraseEntry_def {ι R : Type*} [DecidableEq ι] [Zero R] [One R]
    (A : Matrix ι ι R) (g e : ι × ι) :
    A.augmentEraseEntry g e =
      Matrix.of fun r c ↦ if (r, c) = e then 0 else if (r, c) = g then 1 else A r c := rfl

@[simp, grind =]
theorem augmentEraseEntry_apply {ι R : Type*} [DecidableEq ι] [Zero R] [One R]
    (A : Matrix ι ι R) (g e : ι × ι) (r c : ι) :
    A.augmentEraseEntry g e r c =
      if (r, c) = e then 0 else if (r, c) = g then 1 else A r c := rfl

/-- When `(1 : R) ≠ 0`, the entry support of `A.augmentEraseEntry g e` is
`insert g A.entrySupport \ {e}`. -/
theorem entrySupport_augmentEraseEntry {ι R : Type*} [DecidableEq ι] [Zero R] [One R]
    [NeZero (1 : R)] (A : Matrix ι ι R) (g e : ι × ι) :
    (A.augmentEraseEntry g e).entrySupport = insert g A.entrySupport \ {e} := by
  ext p
  rcases p with ⟨r, c⟩
  by_cases hpe : (r, c) = e
  · subst hpe; simp
  · by_cases hpg : (r, c) = g
    · subst hpg; simp [hpe]
    · simp [hpe, hpg]

/-- A pair `g : ι × ι` is a *tie point* of `A` (Hartfiel 1971, p. 224) if for every nonzero entry
`e` of `A`, augmenting `A` at `g` and erasing `e` yields a partly decomposable matrix. -/
def IsTiePoint {ι R : Type*} [Fintype ι] [DecidableEq ι] [Zero R] [One R]
    (A : Matrix ι ι R) (g : ι × ι) : Prop :=
  ∀ e : ι × ι, A e.1 e.2 ≠ 0 → (A.augmentEraseEntry g e).IsPartlyDecomposable

theorem isTiePoint_def {ι R : Type*} [Fintype ι] [DecidableEq ι] [Zero R] [One R]
    (A : Matrix ι ι R) (g : ι × ι) :
    A.IsTiePoint g ↔
      ∀ e : ι × ι, A e.1 e.2 ≠ 0 → (A.augmentEraseEntry g e).IsPartlyDecomposable := Iff.rfl

/-- For an entrywise nonnegative matrix `A`, `A.IsTiePoint g` is equivalent to testing only
strictly positive entries `e` of `A`. -/
theorem isTiePoint_iff_of_nonneg {ι R : Type*} [Fintype ι] [DecidableEq ι] [Zero R] [One R]
    [PartialOrder R] {A : Matrix ι ι R} (hA : ∀ i j, 0 ≤ A i j) (g : ι × ι) :
    A.IsTiePoint g ↔
      ∀ e : ι × ι, 0 < A e.1 e.2 → (A.augmentEraseEntry g e).IsPartlyDecomposable := by
  rw [isTiePoint_def]
  refine forall_congr' fun e ↦ imp_congr_left ?_
  exact ⟨fun hne ↦ lt_of_le_of_ne (hA e.1 e.2) (Ne.symm hne), ne_of_gt⟩

/-- A pair `g` fails to be a tie point of `A` if and only if some nonzero entry `e` of `A` keeps
`A.augmentEraseEntry g e` fully indecomposable. -/
theorem not_isTiePoint_iff {ι R : Type*} [Fintype ι] [DecidableEq ι] [Zero R] [One R]
    {A : Matrix ι ι R} {g : ι × ι} :
    ¬ A.IsTiePoint g ↔
      ∃ e : ι × ι, A e.1 e.2 ≠ 0 ∧ (A.augmentEraseEntry g e).IsFullyIndecomposable := by
  rw [isTiePoint_def]
  push Not
  rfl

/-- When `1 ≠ 0` in both `R` and `S`, `Matrix.IsTiePoint` depends only on the zero pattern of the
matrix. -/
theorem isTiePoint_congr {ι R S : Type*} [Fintype ι] [DecidableEq ι] [Zero R] [One R]
    [Zero S] [One S] [NeZero (1 : R)] [NeZero (1 : S)] {A : Matrix ι ι R} {B : Matrix ι ι S}
    (h : ∀ i j, A i j = 0 ↔ B i j = 0) {g : ι × ι} :
    A.IsTiePoint g ↔ B.IsTiePoint g := by
  rw [isTiePoint_def, isTiePoint_def]
  refine forall_congr' fun e ↦ ?_
  have haug : ∀ r c, A.augmentEraseEntry g e r c = 0 ↔ B.augmentEraseEntry g e r c = 0 :=
    fun r c ↦ by
      by_cases hre : (r, c) = e
      · subst hre; simp
      · by_cases hrg : (r, c) = g
        · subst hrg; simp
        · simp [hre, hrg, h r c]
  exact imp_congr (not_congr (h e.1 e.2)) (isPartlyDecomposable_congr haug)

end TiePoints

/-! ### 4. Doubly stochastic faces and permanental minors -/

section DoublyStochasticFacesAndMinors

/-- The face of the Birkhoff polytope `doublyStochastic R n` cut out by forcing all entries in
`Z : Set (n × n)` to vanish. -/
def doublyStochasticFace (R n : Type*) [Fintype n] [DecidableEq n] [Semiring R] [PartialOrder R]
    [IsOrderedRing R] (Z : Set (n × n)) : Set (Matrix n n R) :=
  {A ∈ (doublyStochastic R n : Set (Matrix n n R)) | ∀ p ∈ Z, A p.1 p.2 = 0}

theorem doublyStochasticFace_def (R n : Type*) [Fintype n] [DecidableEq n] [Semiring R]
    [PartialOrder R] [IsOrderedRing R] (Z : Set (n × n)) :
    doublyStochasticFace R n Z =
      {A ∈ (doublyStochastic R n : Set (Matrix n n R)) | ∀ p ∈ Z, A p.1 p.2 = 0} := rfl

@[simp, grind =]
theorem mem_doublyStochasticFace_iff {R n : Type*} [Fintype n] [DecidableEq n] [Semiring R]
    [PartialOrder R] [IsOrderedRing R] {Z : Set (n × n)} {A : Matrix n n R} :
    A ∈ doublyStochasticFace R n Z ↔ A ∈ doublyStochastic R n ∧ ∀ p ∈ Z, A p.1 p.2 = 0 := Iff.rfl

/-- Every zero-pattern face `doublyStochasticFace R n Z` is convex. -/
theorem convex_doublyStochasticFace {R n : Type*} [Fintype n] [DecidableEq n] [Semiring R]
    [PartialOrder R] [IsOrderedRing R] (Z : Set (n × n)) :
    Convex R (doublyStochasticFace R n Z) := by
  intro A hA B hB a b ha hb hab
  rw [mem_doublyStochasticFace_iff] at hA hB ⊢
  refine ⟨convex_doublyStochastic hA.1 hB.1 ha hb hab, fun p hp ↦ ?_⟩
  simp [hA.2 p hp, hB.2 p hp]

/-- If a doubly stochastic matrix over a nontrivial ordered semiring vanishes at at least one
prescribed position `p ∈ Z`, then the index type `n` has at least two elements. -/
theorem two_le_card_of_mem_doublyStochasticFace {R n : Type*} [Fintype n] [DecidableEq n]
    [Semiring R] [PartialOrder R] [IsOrderedRing R] [Nontrivial R]
    {Z : Set (n × n)} {A : Matrix n n R} {p : n × n}
    (hA : A ∈ doublyStochasticFace R n Z) (hp : p ∈ Z) :
    2 ≤ Fintype.card n := by
  by_contra! hlt
  have hsub : Subsingleton n := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  have hrow := sum_row_of_mem_doublyStochastic hA.1 p.1
  have hsum0 : ∑ j : n, A p.1 j = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [Subsingleton.elim j p.2]
    exact hA.2 p hp
  rw [hsum0] at hrow
  exact zero_ne_one hrow

/-- The set of index pairs `(i, j)` where `D` vanishes. -/
def zeroComplement {m n R : Type*} [Zero R] (D : Matrix m n R) : Set (m × n) :=
  {p | D p.1 p.2 = 0}

theorem zeroComplement_def {m n R : Type*} [Zero R] (D : Matrix m n R) :
    D.zeroComplement = {p | D p.1 p.2 = 0} := rfl

@[simp, grind =]
theorem mem_zeroComplement_iff {m n R : Type*} [Zero R] (D : Matrix m n R) (p : m × n) :
    p ∈ D.zeroComplement ↔ D p.1 p.2 = 0 := Iff.rfl

/-- `Matrix.zeroComplement D` is the set-theoretic complement of `Matrix.entrySupport D`. -/
theorem zeroComplement_eq_compl_entrySupport {m n R : Type*} [Zero R] (D : Matrix m n R) :
    D.zeroComplement = D.entrySupportᶜ := by
  ext p
  simp [mem_entrySupport]

/-- The `n × n` submatrix of `A : Matrix (Fin (n + 1)) (Fin (n + 1)) R` obtained by deleting row
`i` and column `j` via `Fin.succAbove`. -/
def submatrixSuccAbove {n : ℕ} {R : Type*} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (i j : Fin (n + 1)) : Matrix (Fin n) (Fin n) R :=
  A.submatrix i.succAbove j.succAbove

theorem submatrixSuccAbove_def {n : ℕ} {R : Type*} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (i j : Fin (n + 1)) :
    A.submatrixSuccAbove i j = A.submatrix i.succAbove j.succAbove := rfl

@[simp, grind =]
theorem submatrixSuccAbove_apply {n : ℕ} {R : Type*} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (i j : Fin (n + 1)) (r c : Fin n) :
    A.submatrixSuccAbove i j r c = A (i.succAbove r) (j.succAbove c) := rfl

/-- Row-indexed expansion of the permanent: `M.permanent = ∑ σ : Equiv.Perm n, ∏ i, M i (σ i)`. -/
theorem permanent_eq_sum_prod_row {n R : Type*} [DecidableEq n] [Fintype n] [CommSemiring R]
    (M : Matrix n n R) :
    M.permanent = ∑ σ : Equiv.Perm n, ∏ i, M i (σ i) := by
  rw [← permanent_transpose]
  rfl

/-- If every permutation diagonal of nonzero entries of `M` belongs to `s : Finset (Equiv.Perm n)`,
then `M.permanent` equals the sum of `∏ i, M i (σ i)` restricted to `σ ∈ s`. -/
theorem permanent_eq_sum_of_support_subset {n R : Type*} [DecidableEq n] [Fintype n]
    [CommSemiring R] {M : Matrix n n R} {s : Finset (Equiv.Perm n)}
    (hs : ∀ σ : Equiv.Perm n, (∀ i, M i (σ i) ≠ 0) → σ ∈ s) :
    M.permanent = ∑ σ ∈ s, ∏ i, M i (σ i) := by
  rw [permanent_eq_sum_prod_row]
  refine (Finset.sum_subset (Finset.subset_univ s) fun σ _ hnot ↦ ?_).symm
  have hex : ∃ i, M i (σ i) = 0 := by
    by_contra! hall
    exact hnot (hs σ hall)
  rcases hex with ⟨i, hi⟩
  exact Finset.prod_eq_zero (Finset.mem_univ i) hi

private lemma permanent_succ_column_zero {n : ℕ} {R : Type*} [CommSemiring R]
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    A.permanent = ∑ i : Fin (n + 1), A i 0 * (A.submatrixSuccAbove i 0).permanent := by
  rw [Matrix.permanent, Finset.univ_perm_fin_succ, ← Finset.univ_product_univ]
  simp only [Finset.sum_map, Equiv.toEmbedding_apply, Finset.sum_product, submatrixSuccAbove_def]
  refine Finset.sum_congr rfl fun i _ ↦ Fin.cases ?_ (fun i ↦ ?_) i
  · simp only [Fin.prod_univ_succ, Matrix.permanent, Finset.mul_sum,
      Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.decomposeFin_symm_apply_succ,
      Fin.succAbove_zero, Equiv.swap_self, Equiv.coe_refl, id_eq, submatrix_apply]
  · rw [← permanent_permute_cols i.cycleRange, Matrix.permanent, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp only [Fin.prod_univ_succ, Equiv.Perm.decomposeFin_symm_apply_zero,
      Equiv.Perm.decomposeFin_symm_apply_succ, Fin.succAbove_cycleRange, Fin.succAbove_zero,
      submatrix_apply, id_eq]

private lemma permanent_succ_row_zero {n : ℕ} {R : Type*} [CommSemiring R]
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    A.permanent = ∑ j : Fin (n + 1), A 0 j * (A.submatrixSuccAbove 0 j).permanent := by
  rw [← permanent_transpose A, permanent_succ_column_zero]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← permanent_transpose]
  rfl

/-- Laplace-type expansion of `Matrix.permanent` along row `i`. -/
theorem permanent_succ_row' {n : ℕ} {R : Type*} [CommSemiring R]
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (i : Fin (n + 1)) :
    A.permanent = ∑ j : Fin (n + 1), A i j * (A.submatrixSuccAbove i j).permanent := by
  rw [← permanent_permute_cols i.cycleRange.symm, permanent_succ_row_zero]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h0 : (A.submatrix i.cycleRange.symm id) 0 j = A i j := by simp
  have hsub : (A.submatrix i.cycleRange.symm id).submatrixSuccAbove 0 j =
      A.submatrixSuccAbove i j := by
    ext r c
    simp
  rw [h0, hsub]

/-- Replacing row `i` of `A` by the standard basis vector `Pi.single j 1` evaluates the permanent
to the `(i, j)` permanental minor `(A.submatrixSuccAbove i j).permanent`. -/
theorem permanent_updateRow_single_one {n : ℕ} {R : Type*} [CommSemiring R]
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (i j : Fin (n + 1)) :
    (A.updateRow i (Pi.single j 1)).permanent = (A.submatrixSuccAbove i j).permanent := by
  rw [permanent_succ_row' (A.updateRow i (Pi.single j 1)) i]
  rw [Finset.sum_eq_single j]
  · have hsub : (A.updateRow i (Pi.single j 1)).submatrixSuccAbove i j =
        A.submatrixSuccAbove i j := by
      ext r c
      simp [Fin.succAbove_ne]
    simp [hsub]
  · intro k _ hkj
    simp [Pi.single_eq_of_ne hkj]
  · intro hj
    exact (hj (Finset.mem_univ j)).elim

end DoublyStochasticFacesAndMinors

/-! ### 5. Benchmark and sharpness witnesses -/

section Witnesses

/-- **Sharpness of `2 ≤ Fintype.card ι` in Hartfiel's theorem**: on `Fin 1`, the `1 × 1` zero
matrix over `ℚ` is vacuously fully indecomposable (since no `1 ≤ s < 1` exists) yet fails to have
total support. -/
theorem fin1_zero_isFullyIndecomposable_and_not_hasTotalSupport :
    (0 : Matrix (Fin 1) (Fin 1) ℚ).IsFullyIndecomposable ∧
      ¬ (0 : Matrix (Fin 1) (Fin 1) ℚ).HasTotalSupport := by
  refine ⟨?_, not_hasTotalSupport_zero⟩
  rw [isFullyIndecomposable_def, isPartlyDecomposable_fin_iff]
  rintro ⟨s, hs1, hslt, -⟩
  omega

/-- The `2 × 2` all-ones matrix over `ℚ`. -/
def fin2AllOnes : Matrix (Fin 2) (Fin 2) ℚ :=
  Matrix.of fun _ _ ↦ 1

/-- The `2 × 2` all-ones matrix over `ℚ` is nearly decomposable. -/
theorem isNearlyDecomposable_fin2AllOnes : fin2AllOnes.IsNearlyDecomposable := by
  rw [isNearlyDecomposable_def]
  refine ⟨?_, fun i j _ ↦ ?_⟩
  · rw [isFullyIndecomposable_def, isPartlyDecomposable_fin_iff]
    rintro ⟨s, hs1, hslt, S, T, hScard, hTcard, hzero⟩
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
    have h0 := hzero i hi j hj
    simp [fin2AllOnes] at h0
  · refine ⟨{i}, {j}, Finset.singleton_nonempty i, Finset.singleton_nonempty j, by simp, ?_⟩
    intro r hr c hc
    rw [Finset.mem_singleton.mp hr, Finset.mem_singleton.mp hc, eraseEntry_apply_self]

private lemma card_pair_add_one_fin3 (i : Fin 3) : ({i, i + 1} : Finset (Fin 3)).card = 2 := by
  fin_cases i <;> decide

private lemma card_pair_sub_one_fin3 (j : Fin 3) : ({j, j - 1} : Finset (Fin 3)).card = 2 := by
  fin_cases j <;> decide

/-- The `3 × 3` cyclic bidiagonal `(0, 1)`-matrix over `ℚ` with ones on the main diagonal and
cyclic superdiagonal `j = i + 1`. -/
def fin3BidiagCycle : Matrix (Fin 3) (Fin 3) ℚ :=
  Matrix.of fun i j ↦ if j = i ∨ j = i + 1 then 1 else 0

/-- The `3 × 3` cyclic bidiagonal matrix `Matrix.fin3BidiagCycle` is nearly decomposable. -/
theorem isNearlyDecomposable_fin3BidiagCycle : fin3BidiagCycle.IsNearlyDecomposable := by
  rw [isNearlyDecomposable_def]
  refine ⟨?_, fun i j hij ↦ ?_⟩
  · rw [isFullyIndecomposable_def, isPartlyDecomposable_fin_iff]
    rintro ⟨s, hs1, hslt, S, T, hScard, hTcard, hzero⟩
    have hs_cases : s = 1 ∨ s = 2 := by omega
    rcases hs_cases with rfl | rfl
    · obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      let P : Finset (Fin 3) := {i₀, i₀ + 1}
      have hsub : T ⊆ Pᶜ := by
        intro j hj
        rw [Finset.mem_compl]
        intro hjP
        rcases Finset.mem_insert.mp hjP with hji | hj1
        · have h0 := hzero i₀ hi₀ j hj
          rw [hji] at h0; simp [fin3BidiagCycle] at h0
        · have hji1 : j = i₀ + 1 := Finset.mem_singleton.mp hj1
          have h0 := hzero i₀ hi₀ j hj
          rw [hji1] at h0; simp [fin3BidiagCycle] at h0
      have hle := Finset.card_le_card hsub
      have hpair : P.card = 2 := card_pair_add_one_fin3 i₀
      rw [Finset.card_compl, Fintype.card_fin, hpair] at hle
      omega
    · obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
      let P : Finset (Fin 3) := {j₀, j₀ - 1}
      have hsub : S ⊆ Pᶜ := by
        intro i hi
        rw [Finset.mem_compl]
        intro hiP
        rcases Finset.mem_insert.mp hiP with hij | hi1
        · have h0 := hzero i hi j₀ hj₀
          rw [hij] at h0; simp [fin3BidiagCycle] at h0
        · have hij1 : i = j₀ - 1 := Finset.mem_singleton.mp hi1
          have h0 := hzero i hi j₀ hj₀
          rw [hij1] at h0; simp [fin3BidiagCycle] at h0
      have hle := Finset.card_le_card hsub
      have hpair : P.card = 2 := card_pair_sub_one_fin3 j₀
      rw [Finset.card_compl, Fintype.card_fin, hpair] at hle
      omega
  · fin_cases i <;> fin_cases j
    · refine ⟨{0}, {0, 2}, by decide, by decide, by decide, ?_⟩
      intro r hr c hc; fin_cases r <;> fin_cases c <;> simp_all [fin3BidiagCycle]
    · refine ⟨{0}, {1, 2}, by decide, by decide, by decide, ?_⟩
      intro r hr c hc; fin_cases r <;> fin_cases c <;> simp_all [fin3BidiagCycle]
    · simp [fin3BidiagCycle] at hij
    · simp [fin3BidiagCycle] at hij
    · refine ⟨{1}, {0, 1}, by decide, by decide, by decide, ?_⟩
      intro r hr c hc; fin_cases r <;> fin_cases c <;> simp_all [fin3BidiagCycle]
    · refine ⟨{1}, {0, 2}, by decide, by decide, by decide, ?_⟩
      intro r hr c hc; fin_cases r <;> fin_cases c <;> simp_all [fin3BidiagCycle]
    · refine ⟨{2}, {0, 1}, by decide, by decide, by decide, ?_⟩
      intro r hr c hc; fin_cases r <;> fin_cases c <;> simp_all [fin3BidiagCycle]
    · simp [fin3BidiagCycle] at hij
    · refine ⟨{2}, {1, 2}, by decide, by decide, by decide, ?_⟩
      intro r hr c hc; fin_cases r <;> fin_cases c <;> simp_all [fin3BidiagCycle]

/-- The zero position `(0, 2)` is a genuine tie point of `Matrix.fin3BidiagCycle`: for every
nonzero entry `e` of `fin3BidiagCycle`, augmenting `(0, 2)` and erasing `e` produces a partly
decomposable `3 × 3` matrix. -/
theorem isTiePoint_fin3BidiagCycle_zero_two : fin3BidiagCycle.IsTiePoint (0, 2) := by
  rw [isTiePoint_def]
  rintro ⟨i, j⟩ hij
  fin_cases i <;> fin_cases j
  · refine ⟨{0, 1}, {0}, by decide, by decide, by decide, ?_⟩
    intro r hr c hc; fin_cases r <;> fin_cases c <;> simp_all [fin3BidiagCycle]
  · refine ⟨{0, 2}, {1}, by decide, by decide, by decide, ?_⟩
    intro r hr c hc; fin_cases r <;> fin_cases c <;> simp_all [fin3BidiagCycle]
  · simp [fin3BidiagCycle] at hij
  · simp [fin3BidiagCycle] at hij
  · refine ⟨{1}, {0, 1}, by decide, by decide, by decide, ?_⟩
    intro r hr c hc; fin_cases r <;> fin_cases c <;> simp_all [fin3BidiagCycle]
  · refine ⟨{1}, {0, 2}, by decide, by decide, by decide, ?_⟩
    intro r hr c hc; fin_cases r <;> fin_cases c <;> simp_all [fin3BidiagCycle]
  · refine ⟨{2}, {0, 1}, by decide, by decide, by decide, ?_⟩
    intro r hr c hc; fin_cases r <;> fin_cases c <;> simp_all [fin3BidiagCycle]
  · simp [fin3BidiagCycle] at hij
  · refine ⟨{2}, {1, 2}, by decide, by decide, by decide, ?_⟩
    intro r hr c hc; fin_cases r <;> fin_cases c <;> simp_all [fin3BidiagCycle]

end Witnesses

end Matrix
