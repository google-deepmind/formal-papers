/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Coding.ReedSolomon
public import PaperLib.InformationTheory.Coding.TensorCode

/-!
# Tensor Product Erasure Peeling and Two-Dimensional Reed–Solomon Product Codes

This module builds on the tensor-product linear code infrastructure in
`PaperLib.InformationTheory.Coding.TensorCode` and the Reed–Solomon evaluation codes in
`PaperLib.InformationTheory.Coding.ReedSolomon` to develop erasure recovery, iterative
row–column peeling, and two-dimensional Reed–Solomon product codes, proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Tensor-product nontriviality and erasure threshold**: characterizes `tensorProduct C₁ C₂ ≠ ⊥`
   over commutative semirings without zero divisors (`CodingTheory.tensorProduct_ne_bot_iff`),
   proves unique erasure recovery below `d(C₁) * d(C₂)`
   (`CodingTheory.injective_restrict_tensorProduct_of_ncard_compl_lt`), and constructs a sharp
   `d(C₁) * d(C₂)`-erasure non-injectivity witness
   (`CodingTheory.exists_erasure_finset_not_injective_restrict_tensorProduct`).
2. **Combinatorial stalled-set bound and single-step slice peeling**: proves that every nonempty
   finite erasure set `E` with `E.card < d₁ * d₂` admits either a column index `i` with
   `0 < (E.filter fun p ↦ p.1 = i).card < d₂` or a row index `j` with
   `0 < (E.filter fun p ↦ p.2 = j).card < d₁`
   (`CodingTheory.exists_peelable_row_or_col_of_card_lt`), and proves single-step uniqueness along
   column slices (`CodingTheory.colSlice_eq_of_eq_outside_of_card_filter_lt`) and row slices
   (`CodingTheory.rowSlice_eq_of_eq_outside_of_card_filter_lt`), matching the conventions
   `colSlice A i j = A (i, j)` (fixed `i`, varying `j`, in `C₂`) and `rowSlice A j i = A (i, j)`
   (fixed `j`, varying `i`, in `C₁`).
3. **Two-dimensional Reed–Solomon product codes**: defines
   `CodingTheory.reedSolomonProductCode α₁ α₂ k₁ k₂` as
   `tensorProduct (reedSolomonCode α₁ k₁) (reedSolomonCode α₂ k₂)`, exports its membership,
   outer-product, nontriviality, dimension, minimum-distance, and erasure-recovery API, and
   certifies the concrete `[16, 4, 9]_5` benchmark over `ZMod 5`.

## Main definitions

* `CodingTheory.reedSolomonProductCode`: two-dimensional Reed–Solomon product code
  `tensorProduct (reedSolomonCode α₁ k₁) (reedSolomonCode α₂ k₂)` on `ι₁ × ι₂`.

## Main results

* `CodingTheory.tensorProduct_ne_bot_iff`: nontriviality equivalence for tensor product codes over
  commutative semirings without zero divisors.
* `CodingTheory.injective_restrict_tensorProduct_of_ncard_compl_lt`: unique erasure recovery below
  `d(C₁) * d(C₂)`.
* `CodingTheory.exists_erasure_finset_not_injective_restrict_tensorProduct`: sharpness witness at
  `d(C₁) * d(C₂)` erasures.
* `CodingTheory.exists_peelable_row_or_col_of_card_lt`: stalled-set bound for iterative slice
  peeling below `d₁ * d₂` erasures.
* `CodingTheory.colSlice_eq_of_eq_outside_of_card_filter_lt`,
  `CodingTheory.rowSlice_eq_of_eq_outside_of_card_filter_lt`: single-step uniqueness for column and
  row slices under `< d(C₂)` and `< d(C₁)` erasures.
* `CodingTheory.reedSolomonProductCode_def`,
  `CodingTheory.outerProduct_mem_reedSolomonProductCode`,
  `CodingTheory.mem_reedSolomonProductCode`, `CodingTheory.finrank_reedSolomonProductCode`,
  `CodingTheory.reedSolomonProductCode_ne_bot`,
  `CodingTheory.hammingMinDist_reedSolomonProductCode`,
  `CodingTheory.injective_restrict_reedSolomonProductCode`,
  `CodingTheory.exists_erasure_finset_not_injective_reedSolomonProductCode`: membership,
  outer-product closure, nontriviality, exact dimension `k₁ * k₂`, exact minimum distance
  `(n₁ - k₁ + 1) * (n₂ - k₂ + 1)`, and erasure threshold for Reed–Solomon product codes.
* `CodingTheory.finrank_reedSolomonProductCode_fin_four_zmod_five`,
  `CodingTheory.hammingMinDist_reedSolomonProductCode_fin_four_zmod_five`: concrete
  `[16, 4, 9]_5` benchmark over `ZMod 5`.

## References

* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland
  Mathematical Library 16, North-Holland, Amsterdam, 1977, Chapter 18, §2, ISBN 0-444-85193-3.
* S. Lin and D. J. Costello, *Error Control Coding*, 2nd ed., Pearson Prentice Hall, 2004,
  ISBN 978-0-13-042672-7.
* Paolo Santini, Giulia Rafaiani, Massimo Battaglioni, Franco Chiaraluce, Marco Baldi,
  *Optimization of a Reed-Solomon code-based protocol against blockchain data availability
  attacks*, arXiv:2201.08261 (2022) (source licensed under CC BY 4.0).

## Tags

tensor product code, Reed-Solomon product code, erasure peeling, minimum Hamming distance,
error-correcting code
-/

public section

noncomputable section

namespace CodingTheory

open TauCeti TauCeti.LinearCode PaperLib.InformationTheory.TensorCode

/-! ### 1. Tensor-product nontriviality and erasure threshold -/

section TensorErasure

/-- Over a commutative semiring without zero divisors, `tensorProduct C₁ C₂` is nonzero if and
only if both `C₁` and `C₂` are nonzero. -/
theorem tensorProduct_ne_bot_iff {R ι₁ ι₂ : Type*} [CommSemiring R] [NoZeroDivisors R]
    {C₁ : LinearCode R ι₁} {C₂ : LinearCode R ι₂} :
    tensorProduct C₁ C₂ ≠ ⊥ ↔ C₁ ≠ ⊥ ∧ C₂ ≠ ⊥ := by
  constructor
  · intro h
    refine ⟨fun h₁ ↦ h (by rw [h₁, tensorProduct_bot_left]),
      fun h₂ ↦ h (by rw [h₂, tensorProduct_bot_right])⟩
  · rintro ⟨h₁, h₂⟩
    obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff _).mp h₁
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).mp h₂
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hu0
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hv0
    refine (Submodule.ne_bot_iff _).mpr
      ⟨outerProduct u v, outerProduct_mem_tensorProduct hu hv, ?_⟩
    exact Function.ne_iff.mpr
      ⟨(i₀, j₀), by rw [Pi.zero_apply, outerProduct_apply]; exact mul_ne_zero hi₀ hj₀⟩

/-- Unique erasure recovery below `d(C₁) * d(C₂)`: whenever fewer than `d(C₁) * d(C₂)`
coordinates outside `S ⊆ ι₁ × ι₂` are erased, coordinate restriction to `S` is injective on
`tensorProduct C₁ C₂`. -/
theorem injective_restrict_tensorProduct_of_ncard_compl_lt
    {F ι₁ ι₂ : Type*} [Field F] [Fintype ι₁] [Fintype ι₂] [DecidableEq F]
    {C₁ : LinearCode F ι₁} {C₂ : LinearCode F ι₂} (hC₁ : C₁ ≠ ⊥) (hC₂ : C₂ ≠ ⊥)
    {S : Set (ι₁ × ι₂)}
    (hS : Sᶜ.ncard <
      Set.hammingMinDist (C₁ : Set (ι₁ → F)) * Set.hammingMinDist (C₂ : Set (ι₂ → F))) :
    Function.Injective (fun x : tensorProduct C₁ C₂ ↦ fun p : S ↦ x.val p.val) := by
  rw [← hammingMinDist_tensorProduct hC₁ hC₂] at hS
  exact Set.injective_restrict_of_ncard_compl_lt_hammingMinDist hS

/-- Sharpness of the `d(C₁) * d(C₂)` erasure threshold: for any nonzero linear codes `C₁` and
`C₂` over a field `F`, there exists an erasure set `E : Finset (ι₁ × ι₂)` of cardinality
`d(C₁) * d(C₂)` such that restriction to the surviving coordinates `(E : Set (ι₁ × ι₂))ᶜ` fails
to be injective on `tensorProduct C₁ C₂`. -/
theorem exists_erasure_finset_not_injective_restrict_tensorProduct
    {F ι₁ ι₂ : Type*} [Field F] [Fintype ι₁] [Fintype ι₂] [DecidableEq F]
    {C₁ : LinearCode F ι₁} {C₂ : LinearCode F ι₂} (hC₁ : C₁ ≠ ⊥) (hC₂ : C₂ ≠ ⊥) :
    ∃ E : Finset (ι₁ × ι₂),
      E.card =
        Set.hammingMinDist (C₁ : Set (ι₁ → F)) * Set.hammingMinDist (C₂ : Set (ι₂ → F)) ∧
      ¬ Function.Injective
        (fun x : tensorProduct C₁ C₂ ↦ fun p : ↥((E : Set (ι₁ × ι₂))ᶜ) ↦ x.val p.val) := by
  have hprod : tensorProduct C₁ C₂ ≠ ⊥ := tensorProduct_ne_bot_iff.mpr ⟨hC₁, hC₂⟩
  have hprod_add : (tensorProduct C₁ C₂).toAddSubgroup ≠ ⊥ :=
    fun h ↦ hprod (Submodule.toAddSubgroup_injective h)
  obtain ⟨x, hx, hx0, hx_wt⟩ := Set.exists_hammingNorm_eq_hammingMinDist hprod_add
  rw [Submodule.mem_toAddSubgroup] at hx
  rw [Submodule.coe_toAddSubgroup, hammingMinDist_tensorProduct hC₁ hC₂] at hx_wt
  refine ⟨Finset.univ.filter fun p : ι₁ × ι₂ ↦ x p ≠ 0, hx_wt, fun hinj ↦ hx0 ?_⟩
  have heq : (⟨x, hx⟩ : tensorProduct C₁ C₂) = 0 := by
    apply hinj
    ext ⟨p, hp⟩
    simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
      true_and, not_not] at hp
    exact hp
  exact congrArg Subtype.val heq

end TensorErasure

/-! ### 2. Combinatorial stalled-set bound and single-step slice peeling -/

section Peeling

/-- Iterative slice-peeling stalled-set bound: every nonempty finite erasure pattern
`E : Finset (ι₁ × ι₂)` with `E.card < d₁ * d₂` admits either a first-coordinate slice `p.1 = i`
(corresponding to `colSlice`) with `0 < card < d₂` or a second-coordinate slice `p.2 = j`
(corresponding to `rowSlice`) with `0 < card < d₁`. -/
theorem exists_peelable_row_or_col_of_card_lt {ι₁ ι₂ : Type*} [DecidableEq ι₁] [DecidableEq ι₂]
    {E : Finset (ι₁ × ι₂)} (hE : E.Nonempty) {d₁ d₂ : ℕ} (hcard : E.card < d₁ * d₂) :
    (∃ i : ι₁, 0 < (E.filter fun p ↦ p.1 = i).card ∧ (E.filter fun p ↦ p.1 = i).card < d₂) ∨
      (∃ j : ι₂, 0 < (E.filter fun p ↦ p.2 = j).card ∧
        (E.filter fun p ↦ p.2 = j).card < d₁) := by
  by_contra h
  push Not at h
  rcases h with ⟨hcol, hrow⟩
  obtain ⟨⟨i₀, j₀⟩, hp₀⟩ := hE
  let C₀ : Finset (ι₁ × ι₂) := E.filter fun p ↦ p.1 = i₀
  have hC₀_pos : 0 < C₀.card :=
    Finset.card_pos.mpr ⟨(i₀, j₀), Finset.mem_filter.mpr ⟨hp₀, rfl⟩⟩
  have hC₀_ge : d₂ ≤ C₀.card := hcol i₀ hC₀_pos
  let J : Finset ι₂ := C₀.image Prod.snd
  have hJ_card : J.card = C₀.card := by
    refine Finset.card_image_of_injOn fun p₁ hp₁ p₂ hp₂ hp12 ↦ ?_
    have h1 : p₁.1 = i₀ := (Finset.mem_filter.mp hp₁).2
    have h2 : p₂.1 = i₀ := (Finset.mem_filter.mp hp₂).2
    exact Prod.ext (h1.trans h2.symm) hp12
  have hrow_ge : ∀ j ∈ J, d₁ ≤ (E.filter fun p ↦ p.2 = j).card := by
    intro j hj
    obtain ⟨p, hpC, rfl⟩ := Finset.mem_image.mp hj
    have hpE : p ∈ E := (Finset.mem_filter.mp hpC).1
    exact hrow p.2 (Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hpE, rfl⟩⟩)
  let U : Finset (ι₁ × ι₂) := J.biUnion fun j ↦ E.filter fun p ↦ p.2 = j
  have hU_sub : U ⊆ E := Finset.biUnion_subset.mpr fun _ _ ↦ Finset.filter_subset _ E
  have hU_card : U.card = ∑ j ∈ J, (E.filter fun p ↦ p.2 = j).card := by
    refine Finset.card_biUnion fun j₁ _ j₂ _ hj ↦ Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ ?_
    exact hj ((Finset.mem_filter.mp hp₁).2.symm.trans (Finset.mem_filter.mp hp₂).2)
  have hge : d₁ * d₂ ≤ E.card := by
    calc d₁ * d₂ = d₂ * d₁ := Nat.mul_comm _ _
      _ ≤ J.card * d₁ := by rw [hJ_card]; exact Nat.mul_le_mul_right _ hC₀_ge
      _ = ∑ _j ∈ J, d₁ := (Finset.sum_const_nat fun _ _ ↦ rfl).symm
      _ ≤ ∑ j ∈ J, (E.filter fun p ↦ p.2 = j).card := Finset.sum_le_sum hrow_ge
      _ = U.card := hU_card.symm
      _ ≤ E.card := Finset.card_le_card hU_sub
  omega

private lemma eq_of_map_filter_lt_hammingMinDist {R ι κ : Type*} [Semiring R] [Fintype κ]
    [DecidableEq R] {C : LinearCode R κ} {S : Finset ι} {f g : κ → R} (hf : f ∈ C) (hg : g ∈ C)
    (emb : κ ↪ ι) (hmap : ∀ k : κ, f k ≠ g k → emb k ∈ S)
    (hS : S.card < Set.hammingMinDist (C : Set (κ → R))) :
    f = g := by
  by_contra hne
  have hmin : Set.hammingMinDist (C : Set (κ → R)) ≤ hammingDist f g :=
    Set.hammingMinDist_le hf hg hne
  have hsub : (Finset.univ.filter fun k : κ ↦ f k ≠ g k).map emb ⊆ S := by
    intro p hp
    rw [Finset.mem_map] at hp
    obtain ⟨k, hk, rfl⟩ := hp
    exact hmap k (Finset.mem_filter.mp hk).2
  have hle : hammingDist f g ≤ S.card := by
    change (Finset.univ.filter fun k : κ ↦ f k ≠ g k).card ≤ S.card
    rw [← Finset.card_map emb]
    exact Finset.card_le_card hsub
  omega

/-- Single-step column-slice peeling uniqueness: if two tensor codewords
`x, y ∈ tensorProduct C₁ C₂` agree outside an erasure set `E : Finset (ι₁ × ι₂)` and the `i`-th
column slice (`p.1 = i`) contains fewer than `d(C₂)` erasures, then
`colSlice x i = colSlice y i`. -/
theorem colSlice_eq_of_eq_outside_of_card_filter_lt
    {R ι₁ ι₂ : Type*} [CommSemiring R] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq R]
    {C₁ : LinearCode R ι₁} {C₂ : LinearCode R ι₂}
    {E : Finset (ι₁ × ι₂)} {x y : ι₁ × ι₂ → R}
    (hx : x ∈ tensorProduct C₁ C₂) (hy : y ∈ tensorProduct C₁ C₂)
    (heq : ∀ p ∉ E, x p = y p) {i : ι₁}
    (hi : (E.filter fun p ↦ p.1 = i).card < Set.hammingMinDist (C₂ : Set (ι₂ → R))) :
    colSlice x i = colSlice y i := by
  let colEmb : ι₂ ↪ ι₁ × ι₂ := ⟨fun j ↦ (i, j), fun _ _ h ↦ (Prod.mk.inj h).2⟩
  refine eq_of_map_filter_lt_hammingMinDist
    (colSlice_mem_of_mem_tensorProduct hx i) (colSlice_mem_of_mem_tensorProduct hy i)
    colEmb (fun j hj ↦ Finset.mem_filter.mpr ⟨?_, rfl⟩) hi
  by_contra hnotE
  exact hj (heq (i, j) hnotE)

/-- Single-step row-slice peeling uniqueness: if two tensor codewords `x, y ∈ tensorProduct C₁ C₂`
agree outside an erasure set `E : Finset (ι₁ × ι₂)` and the `j`-th row slice (`p.2 = j`) contains
fewer than `d(C₁)` erasures, then `rowSlice x j = rowSlice y j`. -/
theorem rowSlice_eq_of_eq_outside_of_card_filter_lt
    {R ι₁ ι₂ : Type*} [CommSemiring R] [Fintype ι₁] [DecidableEq ι₂] [DecidableEq R]
    {C₁ : LinearCode R ι₁} {C₂ : LinearCode R ι₂}
    {E : Finset (ι₁ × ι₂)} {x y : ι₁ × ι₂ → R}
    (hx : x ∈ tensorProduct C₁ C₂) (hy : y ∈ tensorProduct C₁ C₂)
    (heq : ∀ p ∉ E, x p = y p) {j : ι₂}
    (hj : (E.filter fun p ↦ p.2 = j).card < Set.hammingMinDist (C₁ : Set (ι₁ → R))) :
    rowSlice x j = rowSlice y j := by
  let rowEmb : ι₁ ↪ ι₁ × ι₂ := ⟨fun i ↦ (i, j), fun _ _ h ↦ (Prod.mk.inj h).1⟩
  refine eq_of_map_filter_lt_hammingMinDist
    (rowSlice_mem_of_mem_tensorProduct hx j) (rowSlice_mem_of_mem_tensorProduct hy j)
    rowEmb (fun i hi ↦ Finset.mem_filter.mpr ⟨?_, rfl⟩) hj
  by_contra hnotE
  exact hi (heq (i, j) hnotE)

end Peeling

/-! ### 3. Two-dimensional Reed–Solomon product codes and `[16, 4, 9]_5` witnesses -/

section ReedSolomonProduct

section General

variable {F ι₁ ι₂ : Type*} [Field F]

/-- The two-dimensional Reed–Solomon product code `reedSolomonProductCode α₁ α₂ k₁ k₂` on
`ι₁ × ι₂`, defined as the tensor product `tensorProduct (reedSolomonCode α₁ k₁)
(reedSolomonCode α₂ k₂)`. -/
def reedSolomonProductCode (α₁ : ι₁ → F) (α₂ : ι₂ → F) (k₁ k₂ : ℕ) :
    LinearCode F (ι₁ × ι₂) :=
  tensorProduct (reedSolomonCode α₁ k₁) (reedSolomonCode α₂ k₂)

/-- Defining equation for `CodingTheory.reedSolomonProductCode`. -/
theorem reedSolomonProductCode_def (α₁ : ι₁ → F) (α₂ : ι₂ → F) (k₁ k₂ : ℕ) :
    reedSolomonProductCode α₁ α₂ k₁ k₂ =
      tensorProduct (reedSolomonCode α₁ k₁) (reedSolomonCode α₂ k₂) := by
  rfl

/-- Every outer product `outerProduct u v` of `u ∈ reedSolomonCode α₁ k₁` and
`v ∈ reedSolomonCode α₂ k₂` belongs to `reedSolomonProductCode α₁ α₂ k₁ k₂`. -/
theorem outerProduct_mem_reedSolomonProductCode {α₁ : ι₁ → F} {α₂ : ι₂ → F} {k₁ k₂ : ℕ}
    {u : ι₁ → F} {v : ι₂ → F}
    (hu : u ∈ reedSolomonCode α₁ k₁) (hv : v ∈ reedSolomonCode α₂ k₂) :
    outerProduct u v ∈ reedSolomonProductCode α₁ α₂ k₁ k₂ :=
  outerProduct_mem_tensorProduct hu hv

/-- For finite coordinate types `ι₁` and `ι₂`, an array `x : ι₁ × ι₂ → F` belongs to
`reedSolomonProductCode α₁ α₂ k₁ k₂` if and only if every row slice `rowSlice x j` belongs to
`reedSolomonCode α₁ k₁` and every column slice `colSlice x i` belongs to
`reedSolomonCode α₂ k₂`. -/
theorem mem_reedSolomonProductCode [Finite ι₁] [Finite ι₂]
    {α₁ : ι₁ → F} {α₂ : ι₂ → F} {k₁ k₂ : ℕ} {x : ι₁ × ι₂ → F} :
    x ∈ reedSolomonProductCode α₁ α₂ k₁ k₂ ↔
      (∀ j : ι₂, rowSlice x j ∈ reedSolomonCode α₁ k₁) ∧
        (∀ i : ι₁, colSlice x i ∈ reedSolomonCode α₂ k₂) :=
  mem_tensorProduct_iff

/-- When `α₁` and `α₂` are injective with `k₁ ≤ Fintype.card ι₁` and `k₂ ≤ Fintype.card ι₂`,
`reedSolomonProductCode α₁ α₂ k₁ k₂` has exact dimension `k₁ * k₂`. -/
theorem finrank_reedSolomonProductCode [Fintype ι₁] [Fintype ι₂]
    {α₁ : ι₁ → F} {α₂ : ι₂ → F}
    (hα₁ : Function.Injective α₁) (hα₂ : Function.Injective α₂)
    {k₁ k₂ : ℕ} (hk₁ : k₁ ≤ Fintype.card ι₁) (hk₂ : k₂ ≤ Fintype.card ι₂) :
    Module.finrank F (reedSolomonProductCode α₁ α₂ k₁ k₂) = k₁ * k₂ := by
  rw [reedSolomonProductCode_def, finrank_tensorProduct,
    finrank_reedSolomonCode hα₁ hk₁, finrank_reedSolomonCode hα₂ hk₂]

private lemma reedSolomonCode_ne_bot {ι : Type*} [Fintype ι]
    {α : ι → F} (hα : Function.Injective α) {k : ℕ}
    (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card ι) :
    reedSolomonCode α k ≠ ⊥ := by
  rw [reedSolomonCode_def]
  exact grsCode_ne_bot hα 1 hk1 hk

/-- For `1 ≤ k₁ ≤ Fintype.card ι₁` and `1 ≤ k₂ ≤ Fintype.card ι₂` on injective evaluation loci,
`reedSolomonProductCode α₁ α₂ k₁ k₂` is nonzero. -/
theorem reedSolomonProductCode_ne_bot [Fintype ι₁] [Fintype ι₂]
    {α₁ : ι₁ → F} {α₂ : ι₂ → F}
    (hα₁ : Function.Injective α₁) (hα₂ : Function.Injective α₂)
    {k₁ k₂ : ℕ} (hk₁_pos : 1 ≤ k₁) (hk₁ : k₁ ≤ Fintype.card ι₁)
    (hk₂_pos : 1 ≤ k₂) (hk₂ : k₂ ≤ Fintype.card ι₂) :
    reedSolomonProductCode α₁ α₂ k₁ k₂ ≠ ⊥ := by
  rw [reedSolomonProductCode_def, tensorProduct_ne_bot_iff]
  exact ⟨reedSolomonCode_ne_bot hα₁ hk₁_pos hk₁, reedSolomonCode_ne_bot hα₂ hk₂_pos hk₂⟩

/-- When `1 ≤ k₁ ≤ Fintype.card ι₁` and `1 ≤ k₂ ≤ Fintype.card ι₂` on injective evaluation loci,
`reedSolomonProductCode α₁ α₂ k₁ k₂` has exact minimum Hamming distance
`(Fintype.card ι₁ - k₁ + 1) * (Fintype.card ι₂ - k₂ + 1)`. -/
theorem hammingMinDist_reedSolomonProductCode [Fintype ι₁] [Fintype ι₂] [DecidableEq F]
    {α₁ : ι₁ → F} {α₂ : ι₂ → F}
    (hα₁ : Function.Injective α₁) (hα₂ : Function.Injective α₂)
    {k₁ k₂ : ℕ} (hk₁_pos : 1 ≤ k₁) (hk₁ : k₁ ≤ Fintype.card ι₁)
    (hk₂_pos : 1 ≤ k₂) (hk₂ : k₂ ≤ Fintype.card ι₂) :
    Set.hammingMinDist (reedSolomonProductCode α₁ α₂ k₁ k₂ : Set (ι₁ × ι₂ → F)) =
      (Fintype.card ι₁ - k₁ + 1) * (Fintype.card ι₂ - k₂ + 1) := by
  rw [reedSolomonProductCode_def,
    hammingMinDist_tensorProduct
      (reedSolomonCode_ne_bot hα₁ hk₁_pos hk₁) (reedSolomonCode_ne_bot hα₂ hk₂_pos hk₂),
    hammingMinDist_reedSolomonCode hα₁ hk₁_pos hk₁,
    hammingMinDist_reedSolomonCode hα₂ hk₂_pos hk₂]

/-- Unique erasure recovery for `reedSolomonProductCode α₁ α₂ k₁ k₂` from any surviving coordinate
set `S ⊆ ι₁ × ι₂` whose complement has cardinality strictly less than
`(Fintype.card ι₁ - k₁ + 1) * (Fintype.card ι₂ - k₂ + 1)`. -/
theorem injective_restrict_reedSolomonProductCode [Fintype ι₁] [Fintype ι₂]
    {α₁ : ι₁ → F} {α₂ : ι₂ → F}
    (hα₁ : Function.Injective α₁) (hα₂ : Function.Injective α₂)
    {k₁ k₂ : ℕ} (hk₁_pos : 1 ≤ k₁) (hk₁ : k₁ ≤ Fintype.card ι₁)
    (hk₂_pos : 1 ≤ k₂) (hk₂ : k₂ ≤ Fintype.card ι₂)
    {S : Set (ι₁ × ι₂)}
    (hS : Sᶜ.ncard < (Fintype.card ι₁ - k₁ + 1) * (Fintype.card ι₂ - k₂ + 1)) :
    Function.Injective
      (fun x : reedSolomonProductCode α₁ α₂ k₁ k₂ ↦ fun p : S ↦ x.val p.val) := by
  classical
  refine injective_restrict_tensorProduct_of_ncard_compl_lt
    (reedSolomonCode_ne_bot hα₁ hk₁_pos hk₁) (reedSolomonCode_ne_bot hα₂ hk₂_pos hk₂) ?_
  rwa [hammingMinDist_reedSolomonCode hα₁ hk₁_pos hk₁,
    hammingMinDist_reedSolomonCode hα₂ hk₂_pos hk₂]

/-- Sharpness of the erasure threshold for `reedSolomonProductCode α₁ α₂ k₁ k₂`: there exists an
erasure set `E : Finset (ι₁ × ι₂)` of cardinality
`(Fintype.card ι₁ - k₁ + 1) * (Fintype.card ι₂ - k₂ + 1)` on whose complement codeword restriction
is not injective. -/
theorem exists_erasure_finset_not_injective_reedSolomonProductCode
    [Fintype ι₁] [Fintype ι₂]
    {α₁ : ι₁ → F} {α₂ : ι₂ → F}
    (hα₁ : Function.Injective α₁) (hα₂ : Function.Injective α₂)
    {k₁ k₂ : ℕ} (hk₁_pos : 1 ≤ k₁) (hk₁ : k₁ ≤ Fintype.card ι₁)
    (hk₂_pos : 1 ≤ k₂) (hk₂ : k₂ ≤ Fintype.card ι₂) :
    ∃ E : Finset (ι₁ × ι₂),
      E.card = (Fintype.card ι₁ - k₁ + 1) * (Fintype.card ι₂ - k₂ + 1) ∧
      ¬ Function.Injective
        (fun x : reedSolomonProductCode α₁ α₂ k₁ k₂ ↦
          fun p : ↥((E : Set (ι₁ × ι₂))ᶜ) ↦ x.val p.val) := by
  classical
  obtain ⟨E, hcard, hnot⟩ := exists_erasure_finset_not_injective_restrict_tensorProduct
    (reedSolomonCode_ne_bot hα₁ hk₁_pos hk₁) (reedSolomonCode_ne_bot hα₂ hk₂_pos hk₂)
  rw [hammingMinDist_reedSolomonCode hα₁ hk₁_pos hk₁,
    hammingMinDist_reedSolomonCode hα₂ hk₂_pos hk₂] at hcard
  exact ⟨E, hcard, hnot⟩

end General

section ConcreteBenchmark

/-- Local primality fact for `5`, synthesizing `Field (ZMod 5)` in the concrete benchmarks below
without exporting a global instance. -/
local instance instFactPrimeFiveRSProduct : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

private lemma injective_cast_fin_four_zmod_five :
    Function.Injective (fun i : Fin 4 ↦ (i.val : ZMod 5)) := by
  intro i j hij
  have hval := congrArg ZMod.val hij
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
  exact Fin.ext hval

/-- Concrete non-degenerate `[16, 4, 9]_5` benchmark: the `4 × 4` two-dimensional Reed–Solomon
product code over `ZMod 5` with degree bounds `k₁ = k₂ = 2` has exact dimension `4`. -/
theorem finrank_reedSolomonProductCode_fin_four_zmod_five :
    Module.finrank (ZMod 5)
      (reedSolomonProductCode (fun i : Fin 4 ↦ (i.val : ZMod 5))
        (fun j : Fin 4 ↦ (j.val : ZMod 5)) 2 2) = 4 := by
  rw [finrank_reedSolomonProductCode injective_cast_fin_four_zmod_five
    injective_cast_fin_four_zmod_five (by rw [Fintype.card_fin]; omega)
    (by rw [Fintype.card_fin]; omega)]

/-- Concrete non-degenerate `[16, 4, 9]_5` benchmark: the `4 × 4` two-dimensional Reed–Solomon
product code over `ZMod 5` with degree bounds `k₁ = k₂ = 2` has exact minimum Hamming distance
`9`. -/
theorem hammingMinDist_reedSolomonProductCode_fin_four_zmod_five :
    Set.hammingMinDist
      (reedSolomonProductCode (fun i : Fin 4 ↦ (i.val : ZMod 5))
        (fun j : Fin 4 ↦ (j.val : ZMod 5)) 2 2 : Set (Fin 4 × Fin 4 → ZMod 5)) = 9 := by
  rw [hammingMinDist_reedSolomonProductCode injective_cast_fin_four_zmod_five
    injective_cast_fin_four_zmod_five (by omega) (by rw [Fintype.card_fin]; omega)
    (by omega) (by rw [Fintype.card_fin]; omega), Fintype.card_fin]

end ConcreteBenchmark

end ReedSolomonProduct

end CodingTheory
