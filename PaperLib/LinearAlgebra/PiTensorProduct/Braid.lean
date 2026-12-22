module

public import PaperLib.LinearAlgebra.PiTensorProduct.Contraction
public import PaperLib.LinearAlgebra.Projectivization.Frame
public import TauCeti.LinearAlgebra.PiTensorProduct.Sigma

import TauCeti.LinearAlgebra.Projectivization.Basic

/-!
# Compositions, Subset and Block Insertions, and Braided Tensor Equivalences

This module develops block-reordering combinatorics on Mathlib's canonical `Composition m`,
subset and sigma-block insertion linear equivalences on indexed tensor products, reflexive predual
and index-transport linear equivalences, and braided tensor product equivalences together with their
action on projective slot annihilator subspaces:

1. Block-reordering equivalence `Composition.EquivUpToReordering` directly on `Composition m`,
   double-indexed slot fibers (`Composition.SlotIndex`, `Composition.jSlots`,
   `Composition.ComplSlotIndex`), slot and fiber bijections (`Composition.reorderSlotEquiv`,
   `Composition.reorderComplSlotEquiv`, `Composition.blockFiberEquiv`,
   `Composition.blockEquivOfSlotEquiv`), block-size multisets `Composition.blocksMultiset`,
   characterizations via `Multiset` equality and `Nat.Partition.ofComposition`, and separating
   nontriviality witnesses.
2. Subset insertion equivalences `PiTensorProduct.subsetInsertEquiv`, sigma-block splitting
   equivalences `PiTensorProduct.sigmaBlockSplitEquiv`, and sigma-block insertion equivalences
   `PiTensorProduct.blockInsertEquiv`, together with pure-tensor formulas and compatibility with
   `TauCeti`'s `PiTensorProduct.sigmaEquiv`.
3. Index-transport equivalences `LinearEquiv.castIndex`, reflexive predual equivalences
   `Module.predualEquiv`, projective-space submodule transport `Projectivization.submodule_mapEquiv`
   for `Projectivization.mapEquiv` (reusing `TauCeti`'s `Projectivization.submodule_map`), and
   braided tensor product equivalences `PiTensorProduct.braidCongr` with groupoid functoriality and
   compatibility with `PiTensorProduct.annihilatorSubspace`.

## Main declarations

- `Composition.ext_iff_blocksFun`, `Composition.blocksFun_eq_of_length_eq_one`,
  `Composition.EquivUpToReordering`, `Composition.equivUpToReordering_iff`,
  `Composition.EquivUpToReordering.refl`, `Composition.EquivUpToReordering.symm`,
  `Composition.EquivUpToReordering.trans`, `Composition.EquivUpToReordering.length_eq`,
  `Composition.EquivUpToReordering.sum_eq`: block-wise extensionality and block-reordering
  equivalence on `Composition`.
- `Composition.SlotIndex`, `Composition.card_slotIndex`, `Composition.jSlots`,
  `Composition.mem_jSlots_iff`, `Composition.ComplSlotIndex`, `Composition.reorderSlotEquiv`,
  `Composition.reorderComplSlotEquiv`, `Composition.blockFiberEquiv`,
  `Composition.blockEquivOfSlotEquiv`, `Composition.blockEquivOfSlotEquiv_apply_fst`,
  `Composition.blockEquivOfSlotEquiv_symm_apply_fst`,
  `Composition.equivUpToReordering_of_slotEquiv`: double-indexed slot types and fiber descent.
- `Composition.blocksMultiset`, `Composition.blocksMultiset_def`,
  `Composition.blocksMultiset_eq_map`, `Composition.pos_of_mem_blocksMultiset`,
  `Composition.sum_blocksMultiset`, `Composition.count_blocksMultiset`,
  `Composition.equivUpToReordering_iff_blocksMultiset_eq`,
  `Composition.equivUpToReordering_iff_ofComposition_eq`,
  `Composition.ones_length_ne_one`, `Composition.not_equivUpToReordering_single_ones`,
  `Composition.exists_ne_and_equivUpToReordering`: block-size multisets, `Nat.Partition`
  characterization, and non-vacuity/non-tautology witnesses.
- `PiTensorProduct.subsetInsertEquiv`, `PiTensorProduct.subsetInsertEquiv_def`,
  `PiTensorProduct.subsetInsertEquiv_symm_tprod`, `PiTensorProduct.subsetInsertEquiv_tmul_tprod`,
  `PiTensorProduct.sigmaBlockSplitEquiv`, `PiTensorProduct.blockInsertEquiv`,
  `PiTensorProduct.blockInsertEquiv_def`, `PiTensorProduct.blockInsertEquiv_symm_tprod`,
  `PiTensorProduct.blockInsertEquiv_tmul_tprod`, `PiTensorProduct.blockInsertEquiv_self_tmul_tprod`,
  `PiTensorProduct.blockInsertEquiv_symm_sigmaEquiv_tprod`,
  `PiTensorProduct.sigmaEquiv_trans_blockInsertEquiv_symm`: subset and block insertion
  equivalences and their `PiTensorProduct.sigmaEquiv` compatibility.
- `LinearEquiv.castIndex`, `Module.predualEquiv`, `Module.predualEquiv_def`,
  `Projectivization.submodule_mapEquiv`,
  `PiTensorProduct.mem_dualAnnihilator_mapEquiv_predualEquiv_iff`,
  `PiTensorProduct.braidCongr`, `PiTensorProduct.braidCongr_def`,
  `PiTensorProduct.apply_castIndex_symm_apply`, `PiTensorProduct.braidCongr_refl`,
  `PiTensorProduct.braidCongr_trans`, `PiTensorProduct.braidCongr_symm`,
  `PiTensorProduct.map_braidCongr_annihilatorSubspace`: index transport, reflexive preduals,
  projective line submodule transport, and braided tensor equivalences.
-/

@[expose] public section

open scoped TensorProduct LinearAlgebra.Projectivization

/-! ### Block-reordering combinatorics on `Composition` -/

namespace Composition

/-- Two compositions `P₁, P₂ : Composition m` are equal if and only if they have the same number of
blocks `length` and identical block sizes `blocksFun` at corresponding indices. -/
theorem ext_iff_blocksFun {m : ℕ} {P₁ P₂ : Composition m} :
    P₁ = P₂ ↔ ∃ h : P₁.length = P₂.length,
      ∀ j : Fin P₁.length, P₁.blocksFun j = P₂.blocksFun (finCongr h j) := by
  refine ⟨fun h ↦ ⟨congrArg length h, fun j ↦ by subst h; rfl⟩, ?_⟩
  rintro ⟨h, hb⟩
  apply Composition.ext
  exact List.ext_get h fun i hi₁ _ ↦ hb ⟨i, hi₁⟩

/-- If a composition `P : Composition m` has a single block (`P.length = 1`), then its unique block
has size `m`. -/
theorem blocksFun_eq_of_length_eq_one {m : ℕ} {P : Composition m} (hP : P.length = 1)
    (j : Fin P.length) :
    P.blocksFun j = m := by
  have hsub : Subsingleton (Fin P.length) := Fin.subsingleton_iff_le_one.mpr (by rw [hP])
  have hsum := P.sum_blocksFun
  rwa [Fintype.sum_subsingleton _ j] at hsum

/-- Two ordered compositions `P : Composition m` and `Q : Composition m'` are equivalent up to block
reordering if there is a bijection `e : Fin P.length ≃ Fin Q.length` preserving block sizes
`Q.blocksFun (e j) = P.blocksFun j`. -/
def EquivUpToReordering {m m' : ℕ} (P : Composition m) (Q : Composition m') : Prop :=
  ∃ e : Fin P.length ≃ Fin Q.length, ∀ j, Q.blocksFun (e j) = P.blocksFun j

/-- Logical characterization of `Composition.EquivUpToReordering`. -/
@[grind =]
theorem equivUpToReordering_iff {m m' : ℕ} (P : Composition m) (Q : Composition m') :
    P.EquivUpToReordering Q ↔
      ∃ e : Fin P.length ≃ Fin Q.length, ∀ j, Q.blocksFun (e j) = P.blocksFun j :=
  Iff.rfl

/-- Reflexivity of `Composition.EquivUpToReordering`. -/
@[refl]
theorem EquivUpToReordering.refl {m : ℕ} (P : Composition m) :
    P.EquivUpToReordering P :=
  ⟨Equiv.refl _, fun _ ↦ rfl⟩

/-- Symmetry of `Composition.EquivUpToReordering`. -/
@[symm]
theorem EquivUpToReordering.symm {m m' : ℕ} {P : Composition m} {Q : Composition m'}
    (h : P.EquivUpToReordering Q) :
    Q.EquivUpToReordering P := by
  rcases h with ⟨e, he⟩
  refine ⟨e.symm, fun j ↦ ?_⟩
  simpa using (he (e.symm j)).symm

/-- Transitivity of `Composition.EquivUpToReordering`. -/
@[trans]
theorem EquivUpToReordering.trans {m m' m'' : ℕ} {P : Composition m} {Q : Composition m'}
    {S : Composition m''} (h₁ : P.EquivUpToReordering Q) (h₂ : Q.EquivUpToReordering S) :
    P.EquivUpToReordering S := by
  rcases h₁ with ⟨e₁, he₁⟩
  rcases h₂ with ⟨e₂, he₂⟩
  exact ⟨e₁.trans e₂, fun j ↦ by rw [Equiv.trans_apply, he₂, he₁]⟩

/-- Compositions equivalent up to block reordering have the same number of blocks. -/
theorem EquivUpToReordering.length_eq {m m' : ℕ} {P : Composition m} {Q : Composition m'}
    (h : P.EquivUpToReordering Q) :
    P.length = Q.length := by
  rcases h with ⟨e, -⟩
  simpa using Fintype.card_congr e

/-- Compositions equivalent up to block reordering have the same total sum `m = m'`. -/
theorem EquivUpToReordering.sum_eq {m m' : ℕ} {P : Composition m} {Q : Composition m'}
    (h : P.EquivUpToReordering Q) :
    m = m' := by
  rcases h with ⟨e, he⟩
  rw [← P.sum_blocksFun, ← Q.sum_blocksFun, ← Equiv.sum_comp e]
  exact Finset.sum_congr rfl fun j _ ↦ (he j).symm

/-- Double-indexed slot type `Σ j : Fin P.length, Fin (P.blocksFun j)` associated to a composition
`P : Composition m`. -/
abbrev SlotIndex {m : ℕ} (P : Composition m) : Type :=
  Σ j : Fin P.length, Fin (P.blocksFun j)

/-- The cardinality of `P.SlotIndex` equals `m` via `P.blocksFinEquiv`. -/
theorem card_slotIndex {m : ℕ} (P : Composition m) :
    Fintype.card P.SlotIndex = m := by
  rw [Fintype.card_congr P.blocksFinEquiv, Fintype.card_fin]

/-- Fiber of `P.SlotIndex` over block index `j : Fin P.length`. -/
def jSlots {m : ℕ} (P : Composition m) (j : Fin P.length) : Set P.SlotIndex :=
  {p : P.SlotIndex | p.1 = j}

/-- Membership in `Composition.jSlots`. -/
@[simp, grind =]
theorem mem_jSlots_iff {m : ℕ} (P : Composition m) (j : Fin P.length) (p : P.SlotIndex) :
    p ∈ P.jSlots j ↔ p.1 = j :=
  Iff.rfl

/-- Complementary slot type indexing all pairs `(r, q)` with `r ≠ j`. -/
abbrev ComplSlotIndex {m : ℕ} (P : Composition m) (j : Fin P.length) : Type :=
  Σ r : ({j}ᶜ : Set (Fin P.length)), Fin (P.blocksFun r.val)

/-- Slot bijection `Q.SlotIndex ≃ P.SlotIndex` induced by a block-size-preserving bijection
`e : Fin Q.length ≃ Fin P.length`. -/
def reorderSlotEquiv {m m' : ℕ} {P : Composition m} {Q : Composition m'}
    (e : Fin Q.length ≃ Fin P.length) (he : ∀ j, P.blocksFun (e j) = Q.blocksFun j) :
    Q.SlotIndex ≃ P.SlotIndex :=
  Equiv.sigmaCongr e fun j ↦ finCongr (he j).symm

/-- Evaluation of `Composition.reorderSlotEquiv` on `⟨j, q⟩`. -/
@[simp, grind =]
theorem reorderSlotEquiv_apply {m m' : ℕ} {P : Composition m} {Q : Composition m'}
    (e : Fin Q.length ≃ Fin P.length) (he : ∀ j, P.blocksFun (e j) = Q.blocksFun j)
    (j : Fin Q.length) (q : Fin (Q.blocksFun j)) :
    reorderSlotEquiv e he ⟨j, q⟩ = ⟨e j, finCongr (he j).symm q⟩ :=
  rfl

/-- Complementary slot bijection `Q.ComplSlotIndex j ≃ P.ComplSlotIndex (e j)` induced by a block
reordering `(e, he)`. -/
def reorderComplSlotEquiv {m m' : ℕ} {P : Composition m} {Q : Composition m'}
    (e : Fin Q.length ≃ Fin P.length) (he : ∀ j, P.blocksFun (e j) = Q.blocksFun j)
    (j : Fin Q.length) :
    Q.ComplSlotIndex j ≃ P.ComplSlotIndex (e j) :=
  Equiv.sigmaCongr (e.subtypeEquiv fun _ ↦ by simp) fun r ↦ finCongr (he r.val).symm

/-- Evaluation of `Composition.reorderComplSlotEquiv` on `⟨r, q⟩`. -/
@[simp, grind =]
theorem reorderComplSlotEquiv_apply {m m' : ℕ} {P : Composition m} {Q : Composition m'}
    (e : Fin Q.length ≃ Fin P.length) (he : ∀ j, P.blocksFun (e j) = Q.blocksFun j)
    (j : Fin Q.length) (r : ({j}ᶜ : Set (Fin Q.length))) (q : Fin (Q.blocksFun r.val)) :
    reorderComplSlotEquiv e he j ⟨r, q⟩ =
      ⟨(e.subtypeEquiv fun _ ↦ by simp) r, finCongr (he r.val).symm q⟩ :=
  rfl

/-- Canonical bijection between `Fin (P.blocksFun i)` and the `i`-th fiber
`{p : P.SlotIndex // p.1 = i}`. -/
def blockFiberEquiv {m : ℕ} (P : Composition m) (i : Fin P.length) :
    Fin (P.blocksFun i) ≃ {p : P.SlotIndex // p.1 = i} where
  toFun r := ⟨⟨i, r⟩, rfl⟩
  invFun p := p.property ▸ p.val.2
  left_inv _ := rfl
  right_inv := by rintro ⟨⟨_, _⟩, rfl⟩; rfl

/-- Evaluation of `Composition.blockFiberEquiv` on `r : Fin (P.blocksFun i)`. -/
@[simp, grind =]
theorem blockFiberEquiv_apply {m : ℕ} (P : Composition m) (i : Fin P.length)
    (r : Fin (P.blocksFun i)) :
    P.blockFiberEquiv i r = ⟨⟨i, r⟩, rfl⟩ :=
  rfl

/-- Evaluation of `(P.blockFiberEquiv i).symm` on `⟨⟨i, r⟩, rfl⟩`. -/
@[simp, grind =]
theorem blockFiberEquiv_symm_apply {m : ℕ} (P : Composition m) (i : Fin P.length)
    (r : Fin (P.blocksFun i)) :
    (P.blockFiberEquiv i).symm ⟨⟨i, r⟩, rfl⟩ = r :=
  rfl

/-- Any slot equivalence `σ : Q.SlotIndex ≃ P.SlotIndex` that preserves and reflects the block
projection `p ↦ p.1` descends to a bijection of block index types `Fin Q.length ≃ Fin P.length`. -/
def blockEquivOfSlotEquiv {m m' : ℕ} {P : Composition m} {Q : Composition m'}
    (σ : Q.SlotIndex ≃ P.SlotIndex)
    (hσ : ∀ q q' : Q.SlotIndex, (σ q).1 = (σ q').1 ↔ q.1 = q'.1) :
    Fin Q.length ≃ Fin P.length where
  toFun j := (σ ⟨j, ⟨0, Q.one_le_blocksFun j⟩⟩).1
  invFun i := (σ.symm ⟨i, ⟨0, P.one_le_blocksFun i⟩⟩).1
  left_inv j := by
    let q₀ : Q.SlotIndex := ⟨j, ⟨0, Q.one_le_blocksFun j⟩⟩
    let p₀ : P.SlotIndex := ⟨(σ q₀).1, ⟨0, P.one_le_blocksFun (σ q₀).1⟩⟩
    have hp : (σ (σ.symm p₀)).1 = (σ q₀).1 := by rw [σ.apply_symm_apply]
    exact (hσ (σ.symm p₀) q₀).mp hp
  right_inv i := by
    let p₀ : P.SlotIndex := ⟨i, ⟨0, P.one_le_blocksFun i⟩⟩
    let q₀ : Q.SlotIndex := ⟨(σ.symm p₀).1, ⟨0, Q.one_le_blocksFun (σ.symm p₀).1⟩⟩
    have hp := (hσ (σ.symm p₀) q₀).mpr rfl
    rw [σ.apply_symm_apply] at hp
    exact hp.symm

/-- Evaluation of `Composition.blockEquivOfSlotEquiv` on a block index `j : Fin Q.length`. -/
@[simp, grind =]
theorem blockEquivOfSlotEquiv_apply {m m' : ℕ} {P : Composition m} {Q : Composition m'}
    (σ : Q.SlotIndex ≃ P.SlotIndex)
    (hσ : ∀ q q' : Q.SlotIndex, (σ q).1 = (σ q').1 ↔ q.1 = q'.1) (j : Fin Q.length) :
    blockEquivOfSlotEquiv σ hσ j = (σ ⟨j, ⟨0, Q.one_le_blocksFun j⟩⟩).1 :=
  rfl

/-- Evaluation of `(Composition.blockEquivOfSlotEquiv σ hσ).symm` on `i : Fin P.length`. -/
@[simp, grind =]
theorem blockEquivOfSlotEquiv_symm_apply {m m' : ℕ} {P : Composition m} {Q : Composition m'}
    (σ : Q.SlotIndex ≃ P.SlotIndex)
    (hσ : ∀ q q' : Q.SlotIndex, (σ q).1 = (σ q').1 ↔ q.1 = q'.1) (i : Fin P.length) :
    (blockEquivOfSlotEquiv σ hσ).symm i = (σ.symm ⟨i, ⟨0, P.one_le_blocksFun i⟩⟩).1 :=
  rfl

/-- `Composition.blockEquivOfSlotEquiv` intertwines the first projection `q ↦ q.1` with `σ`. -/
theorem blockEquivOfSlotEquiv_apply_fst {m m' : ℕ} {P : Composition m} {Q : Composition m'}
    (σ : Q.SlotIndex ≃ P.SlotIndex)
    (hσ : ∀ q q' : Q.SlotIndex, (σ q).1 = (σ q').1 ↔ q.1 = q'.1) (q : Q.SlotIndex) :
    blockEquivOfSlotEquiv σ hσ q.1 = (σ q).1 :=
  (hσ ⟨q.1, ⟨0, Q.one_le_blocksFun q.1⟩⟩ q).mpr rfl

/-- `(Composition.blockEquivOfSlotEquiv σ hσ).symm` intertwines `p ↦ p.1` with `σ.symm`. -/
theorem blockEquivOfSlotEquiv_symm_apply_fst {m m' : ℕ} {P : Composition m} {Q : Composition m'}
    (σ : Q.SlotIndex ≃ P.SlotIndex)
    (hσ : ∀ q q' : Q.SlotIndex, (σ q).1 = (σ q').1 ↔ q.1 = q'.1) (p : P.SlotIndex) :
    (blockEquivOfSlotEquiv σ hσ).symm p.1 = (σ.symm p).1 := by
  apply (blockEquivOfSlotEquiv σ hσ).injective
  rw [Equiv.apply_symm_apply, blockEquivOfSlotEquiv_apply_fst, Equiv.apply_symm_apply]

/-- Any slot equivalence `σ : Q.SlotIndex ≃ P.SlotIndex` preserving and reflecting block fibers
implies `Q.EquivUpToReordering P`. -/
theorem equivUpToReordering_of_slotEquiv {m m' : ℕ} {P : Composition m} {Q : Composition m'}
    (σ : Q.SlotIndex ≃ P.SlotIndex)
    (hσ : ∀ q q' : Q.SlotIndex, (σ q).1 = (σ q').1 ↔ q.1 = q'.1) :
    Q.EquivUpToReordering P := by
  let e := blockEquivOfSlotEquiv σ hσ
  refine ⟨e, fun j ↦ ?_⟩
  have hfiber : {q : Q.SlotIndex // q.1 = j} ≃ {p : P.SlotIndex // p.1 = e j} :=
    σ.subtypeEquiv fun q ↦ by
      rw [← e.injective.eq_iff, blockEquivOfSlotEquiv_apply_fst, eq_comm]
  have hcard := Fintype.card_congr
    ((Q.blockFiberEquiv j).trans (hfiber.trans (P.blockFiberEquiv (e j)).symm))
  simpa using hcard.symm

/-- Multiset of block sizes of `P : Composition m`, defined as the parts multiset of
`Nat.Partition.ofComposition m P`. -/
def blocksMultiset {m : ℕ} (P : Composition m) : Multiset ℕ :=
  (Nat.Partition.ofComposition m P).parts

/-- Unfolding identity for `Composition.blocksMultiset`. -/
theorem blocksMultiset_def {m : ℕ} (P : Composition m) :
    P.blocksMultiset = (Nat.Partition.ofComposition m P).parts :=
  rfl

/-- `P.blocksMultiset` equals the multiset image of `P.blocksFun` over `Finset.univ`. -/
theorem blocksMultiset_eq_map {m : ℕ} (P : Composition m) :
    P.blocksMultiset = (Finset.univ : Finset (Fin P.length)).val.map P.blocksFun := by
  rw [blocksMultiset, Nat.Partition.ofComposition_parts, ← P.ofFn_blocksFun,
    List.ofFn_eq_map, Fin.univ_def, Multiset.map_coe]

/-- Every block size in `P.blocksMultiset` is strictly positive. -/
theorem pos_of_mem_blocksMultiset {m : ℕ} (P : Composition m) {d : ℕ}
    (hd : d ∈ P.blocksMultiset) :
    0 < d :=
  (Nat.Partition.ofComposition m P).parts_pos hd

/-- The sum of `P.blocksMultiset` equals `m`. -/
@[simp]
theorem sum_blocksMultiset {m : ℕ} (P : Composition m) :
    P.blocksMultiset.sum = m :=
  (Nat.Partition.ofComposition m P).parts_sum

/-- Multiplicity of `d : ℕ` in `P.blocksMultiset` as the cardinality of
`{i // P.blocksFun i = d}`. -/
theorem count_blocksMultiset {m : ℕ} (P : Composition m) (d : ℕ) :
    Multiset.count d P.blocksMultiset = Fintype.card {i : Fin P.length // P.blocksFun i = d} := by
  rw [blocksMultiset_eq_map, Multiset.count_map, Fintype.card_subtype]
  congr 1
  ext i
  simp [eq_comm]

/-- Two compositions `P : Composition m` and `Q : Composition m'` are equivalent up to block
reordering if and only if their block-size multisets coincide. -/
theorem equivUpToReordering_iff_blocksMultiset_eq {m m' : ℕ}
    {P : Composition m} {Q : Composition m'} :
    P.EquivUpToReordering Q ↔ P.blocksMultiset = Q.blocksMultiset := by
  refine ⟨fun ⟨e, he⟩ ↦ Multiset.ext.mpr fun d ↦ ?_, fun h ↦ ?_⟩
  · rw [P.count_blocksMultiset d, Q.count_blocksMultiset d]
    exact Fintype.card_congr (e.subtypeEquiv fun i ↦ by rw [he])
  · have hcard (d : ℕ) :
        Fintype.card {i : Fin P.length // P.blocksFun i = d} =
          Fintype.card {j : Fin Q.length // Q.blocksFun j = d} := by
      rw [← P.count_blocksMultiset d, ← Q.count_blocksMultiset d, h]
    let ef (d : ℕ) := Fintype.equivOfCardEq (hcard d)
    exact ⟨Equiv.ofFiberEquiv ef, Equiv.ofFiberEquiv_map ef⟩

/-- Two compositions `P, Q : Composition m` of the same integer `m` are equivalent up to block
reordering if and only if they induce the same unordered partition under
`Nat.Partition.ofComposition m`. -/
theorem equivUpToReordering_iff_ofComposition_eq {m : ℕ} {P Q : Composition m} :
    P.EquivUpToReordering Q ↔
      Nat.Partition.ofComposition m P = Nat.Partition.ofComposition m Q := by
  rw [equivUpToReordering_iff_blocksMultiset_eq, Nat.Partition.ext_iff, blocksMultiset,
    blocksMultiset]

/-- For `2 ≤ m`, the all-ones composition `Composition.ones m` does not have a single block. -/
theorem ones_length_ne_one {m : ℕ} (hm : 2 ≤ m) :
    (ones m).length ≠ 1 := by
  rw [ones_length]
  omega

/-- Non-tautology witness: for `2 ≤ m`, the single-block composition `Composition.single m` and the
all-ones composition `Composition.ones m` are not equivalent up to block reordering. -/
theorem not_equivUpToReordering_single_ones {m : ℕ} (hm : 2 ≤ m) :
    ¬ (single m (by omega)).EquivUpToReordering (ones m) := by
  intro h
  have hlen := h.length_eq
  rw [single_length, ones_length] at hlen
  omega

/-- Non-vacuity witness on `Composition 3`: the distinct ordered compositions `[1, 2]` and `[2, 1]`
of `3` are unequal yet equivalent up to block reordering. -/
theorem exists_ne_and_equivUpToReordering :
    ∃ P Q : Composition 3, P ≠ Q ∧ P.EquivUpToReordering Q := by
  let P : Composition 3 := ⟨[1, 2], by simp, rfl⟩
  let Q : Composition 3 := ⟨[2, 1], by simp, rfl⟩
  refine ⟨P, Q, fun h ↦ by simpa [P, Q] using congrArg Composition.blocks h, ?_⟩
  exact ⟨Equiv.swap 0 1, by decide⟩

end Composition

/-! ### Subset insertion, block splitting, and block insertion equivalences -/

section BlockInsertion

namespace PiTensorProduct

variable (R : Type*) [CommSemiring R]

/-- For a decidable subset of slots `S : Set ι`, the subset insertion `R`-linear equivalence
`(⨂[R] i : S, M i) ⊗[R] (⨂[R] i : (Sᶜ : Set ι), M i) ≃ₗ[R] ⨂[R] i : ι, M i`. -/
noncomputable def subsetInsertEquiv {ι : Type*} (M : ι → Type*)
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    (S : Set ι) [DecidablePred (· ∈ S)] :
    (⨂[R] i : S, M i) ⊗[R] (⨂[R] i : (Sᶜ : Set ι), M i) ≃ₗ[R] ⨂[R] i : ι, M i :=
  (tmulEquivDep R (fun x : S ⊕ (Sᶜ : Set ι) ↦ M (Equiv.Set.sumCompl S x))).trans
    (reindex R M (Equiv.Set.sumCompl S).symm).symm

/-- Unfolding identity for `PiTensorProduct.subsetInsertEquiv`. -/
theorem subsetInsertEquiv_def {ι : Type*} (M : ι → Type*)
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    (S : Set ι) [DecidablePred (· ∈ S)] :
    subsetInsertEquiv R M S =
      (tmulEquivDep R (fun x : S ⊕ (Sᶜ : Set ι) ↦ M (Equiv.Set.sumCompl S x))).trans
        (reindex R M (Equiv.Set.sumCompl S).symm).symm :=
  rfl

variable {R}

/-- Action of `(PiTensorProduct.subsetInsertEquiv R M S).symm` on a pure tensor `⨂ₜ[R] i, m i`. -/
@[simp, grind =]
theorem subsetInsertEquiv_symm_tprod {ι : Type*} {M : ι → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    (S : Set ι) [DecidablePred (· ∈ S)] (m : ∀ i, M i) :
    (subsetInsertEquiv R M S).symm (⨂ₜ[R] i, m i) =
      (⨂ₜ[R] i : S, m i) ⊗ₜ[R] (⨂ₜ[R] i : (Sᶜ : Set ι), m i) := by
  have h1 : (reindex R M (Equiv.Set.sumCompl S).symm) (⨂ₜ[R] i, m i) =
      ⨂ₜ[R] x : S ⊕ (Sᶜ : Set ι), m (Equiv.Set.sumCompl S x) :=
    reindex_tprod (Equiv.Set.sumCompl S).symm m
  have h2 := tmulEquivDep_symm_apply R (fun x : S ⊕ (Sᶜ : Set ι) ↦ M (Equiv.Set.sumCompl S x))
    (fun x ↦ m (Equiv.Set.sumCompl S x))
  exact (congrArg
    (tmulEquivDep R (fun x : S ⊕ (Sᶜ : Set ι) ↦ M (Equiv.Set.sumCompl S x))).symm h1).trans h2

/-- Action of `PiTensorProduct.subsetInsertEquiv` on a tensor product of pure tensors. -/
@[simp, grind =]
theorem subsetInsertEquiv_tmul_tprod {ι : Type*} {M : ι → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    (S : Set ι) [DecidablePred (· ∈ S)]
    (a : ∀ i : S, M i) (b : ∀ i : (Sᶜ : Set ι), M i) :
    subsetInsertEquiv R M S ((⨂ₜ[R] i, a i) ⊗ₜ[R] (⨂ₜ[R] i, b i)) =
      ⨂ₜ[R] i, (if hi : i ∈ S then a ⟨i, hi⟩ else b ⟨i, hi⟩) := by
  apply (subsetInsertEquiv R M S).symm.injective
  rw [LinearEquiv.symm_apply_apply, subsetInsertEquiv_symm_tprod]
  congr 1
  · congr 1
    funext ⟨i, hi⟩
    simp [hi]
  · congr 1
    funext ⟨i, hi⟩
    have hi' : i ∉ S := hi
    simp [hi']

/-- Bijection splitting a dependent sum `Σ r : κ, δ r` into the `j`-block `δ j` and the
complementary blocks `Σ r : ({j}ᶜ : Set κ), δ r.1`. -/
def sigmaBlockSplitEquiv {κ : Type*} [DecidableEq κ] (δ : κ → Type*) (j : κ) :
    (Σ r : κ, δ r) ≃ δ j ⊕ (Σ r : ({j}ᶜ : Set κ), δ r.val) where
  toFun p :=
    if h : p.1 = j then .inl (h ▸ p.2)
    else .inr ⟨⟨p.1, Set.mem_compl_singleton_iff.mpr h⟩, p.2⟩
  invFun
    | .inl i => ⟨j, i⟩
    | .inr p => ⟨p.1.val, p.2⟩
  left_inv := by
    rintro ⟨r, i⟩
    by_cases h : r = j
    · subst h
      simp
    · simp [h]
  right_inv x := by
    rcases x with i | ⟨⟨r, hr⟩, i⟩
    · simp
    · have hr' : r ≠ j := Set.mem_compl_singleton_iff.mp hr
      simp [hr']

/-- Evaluation of `PiTensorProduct.sigmaBlockSplitEquiv` at the distinguished block `⟨j, i⟩`. -/
@[simp, grind =]
theorem sigmaBlockSplitEquiv_apply_self {κ : Type*} [DecidableEq κ] (δ : κ → Type*) (j : κ)
    (i : δ j) :
    sigmaBlockSplitEquiv δ j ⟨j, i⟩ = .inl i := by
  simp [sigmaBlockSplitEquiv]

/-- Evaluation of `PiTensorProduct.sigmaBlockSplitEquiv` at `⟨r, i⟩` with `r ≠ j`. -/
@[simp, grind =]
theorem sigmaBlockSplitEquiv_apply_of_ne {κ : Type*} [DecidableEq κ] (δ : κ → Type*) (j : κ)
    {r : κ} (hr : r ≠ j) (i : δ r) :
    sigmaBlockSplitEquiv δ j ⟨r, i⟩ =
      .inr ⟨⟨r, Set.mem_compl_singleton_iff.mpr hr⟩, i⟩ := by
  simp [sigmaBlockSplitEquiv, hr]

/-- Evaluation of `(PiTensorProduct.sigmaBlockSplitEquiv δ j).symm` on `Sum.inl i`. -/
@[simp, grind =]
theorem sigmaBlockSplitEquiv_symm_inl {κ : Type*} [DecidableEq κ] (δ : κ → Type*) (j : κ)
    (i : δ j) :
    (sigmaBlockSplitEquiv δ j).symm (.inl i) = ⟨j, i⟩ :=
  rfl

/-- Evaluation of `(PiTensorProduct.sigmaBlockSplitEquiv δ j).symm` on `Sum.inr p`. -/
@[simp, grind =]
theorem sigmaBlockSplitEquiv_symm_inr {κ : Type*} [DecidableEq κ] (δ : κ → Type*) (j : κ)
    (p : Σ r : ({j}ᶜ : Set κ), δ r.val) :
    (sigmaBlockSplitEquiv δ j).symm (.inr p) = ⟨p.1.val, p.2⟩ :=
  rfl

variable (R) in
/-- Block insertion `R`-linear equivalence inserting the `j`-block tensor product
`⨂[R] i : δ j, W ⟨j, i⟩` into the complementary sigma-indexed tensor product. -/
noncomputable def blockInsertEquiv {κ : Type*} [DecidableEq κ] {δ : κ → Type*}
    (W : (Σ r : κ, δ r) → Type*) [∀ p, AddCommMonoid (W p)] [∀ p, Module R (W p)] (j : κ) :
    (⨂[R] i : δ j, W ⟨j, i⟩) ⊗[R]
      (⨂[R] p : (Σ r : ({j}ᶜ : Set κ), δ r.val), W ⟨p.1.val, p.2⟩) ≃ₗ[R]
      ⨂[R] p : (Σ r : κ, δ r), W p :=
  (tmulEquivDep R (fun x ↦ W ((sigmaBlockSplitEquiv δ j).symm x))).trans
    (reindex R W (sigmaBlockSplitEquiv δ j)).symm

variable (R) in
/-- Unfolding identity for `PiTensorProduct.blockInsertEquiv`. -/
theorem blockInsertEquiv_def {κ : Type*} [DecidableEq κ] {δ : κ → Type*}
    (W : (Σ r : κ, δ r) → Type*) [∀ p, AddCommMonoid (W p)] [∀ p, Module R (W p)] (j : κ) :
    blockInsertEquiv R W j =
      (tmulEquivDep R (fun x ↦ W ((sigmaBlockSplitEquiv δ j).symm x))).trans
        (reindex R W (sigmaBlockSplitEquiv δ j)).symm :=
  rfl

/-- Action of `(PiTensorProduct.blockInsertEquiv R W j).symm` on a pure tensor `⨂ₜ[R] p, w p`. -/
@[simp, grind =]
theorem blockInsertEquiv_symm_tprod {κ : Type*} [DecidableEq κ] {δ : κ → Type*}
    {W : (Σ r : κ, δ r) → Type*} [∀ p, AddCommMonoid (W p)] [∀ p, Module R (W p)]
    (j : κ) (w : ∀ p : (Σ r : κ, δ r), W p) :
    (blockInsertEquiv R W j).symm (⨂ₜ[R] p, w p) =
      (⨂ₜ[R] i : δ j, w ⟨j, i⟩) ⊗ₜ[R]
        (⨂ₜ[R] p : (Σ r : ({j}ᶜ : Set κ), δ r.val), w ⟨p.1.val, p.2⟩) := by
  have h1 : (reindex R W (sigmaBlockSplitEquiv δ j)) (⨂ₜ[R] p, w p) =
      ⨂ₜ[R] x, w ((sigmaBlockSplitEquiv δ j).symm x) :=
    reindex_tprod (sigmaBlockSplitEquiv δ j) w
  have h2 := tmulEquivDep_symm_apply R (fun x ↦ W ((sigmaBlockSplitEquiv δ j).symm x))
    (fun x ↦ w ((sigmaBlockSplitEquiv δ j).symm x))
  exact (congrArg
    (tmulEquivDep R (fun x ↦ W ((sigmaBlockSplitEquiv δ j).symm x))).symm h1).trans h2

/-- Action of `PiTensorProduct.blockInsertEquiv` on a tensor product of pure tensors on the
`j`-block and the complementary blocks. -/
@[simp, grind =]
theorem blockInsertEquiv_tmul_tprod {κ : Type*} [DecidableEq κ] {δ : κ → Type*}
    {W : (Σ r : κ, δ r) → Type*} [∀ p, AddCommMonoid (W p)] [∀ p, Module R (W p)]
    (j : κ) (a : ∀ i : δ j, W ⟨j, i⟩)
    (b : ∀ p : (Σ r : ({j}ᶜ : Set κ), δ r.val), W ⟨p.1.val, p.2⟩) :
    blockInsertEquiv R W j ((⨂ₜ[R] i : δ j, a i) ⊗ₜ[R] (⨂ₜ[R] p, b p)) =
      ⨂ₜ[R] p,
        (if h : p.1 = j then
          Eq.ndrec (motive := fun r ↦ ∀ i : δ r, W ⟨r, i⟩) a h.symm p.2
        else b ⟨⟨p.1, Set.mem_compl_singleton_iff.mpr h⟩, p.2⟩) := by
  apply (blockInsertEquiv R W j).symm.injective
  rw [LinearEquiv.symm_apply_apply, blockInsertEquiv_symm_tprod]
  congr 1
  · congr 1
    funext i
    simp
  · congr 1
    funext ⟨⟨r, hr⟩, i⟩
    have hr' : r ≠ j := Set.mem_compl_singleton_iff.mp hr
    simp [hr']

/-- Re-inserting the `j`-block pure tensor of `w` into the complementary pure tensor recovers
`⨂ₜ[R] p, w p`. -/
theorem blockInsertEquiv_self_tmul_tprod {κ : Type*} [DecidableEq κ] {δ : κ → Type*}
    {W : (Σ r : κ, δ r) → Type*} [∀ p, AddCommMonoid (W p)] [∀ p, Module R (W p)]
    (j : κ) (w : ∀ p : (Σ r : κ, δ r), W p) :
    blockInsertEquiv R W j
      ((⨂ₜ[R] i : δ j, w ⟨j, i⟩) ⊗ₜ[R]
        (⨂ₜ[R] p : (Σ r : ({j}ᶜ : Set κ), δ r.val), w ⟨p.1.val, p.2⟩)) =
      ⨂ₜ[R] p, w p := by
  rw [← blockInsertEquiv_symm_tprod j w, LinearEquiv.apply_symm_apply]

/-- Pure-tensor compatibility between `PiTensorProduct.blockInsertEquiv` and `TauCeti`'s
`PiTensorProduct.sigmaEquiv` over a finite outer index type `κ`. -/
theorem blockInsertEquiv_symm_sigmaEquiv_tprod {κ : Type*} [Finite κ] [DecidableEq κ]
    {δ : κ → Type*} {W : (Σ r : κ, δ r) → Type*}
    [∀ p, AddCommMonoid (W p)] [∀ p, Module R (W p)]
    (j : κ) (w : ∀ (r : κ) (i : δ r), W ⟨r, i⟩) :
    (blockInsertEquiv R W j).symm
        (sigmaEquiv (R := R) (M := fun r i ↦ W ⟨r, i⟩) (tprod R fun r ↦ tprod R (w r))) =
      (tprod R (w j)) ⊗ₜ[R]
        sigmaEquiv (R := R) (M := fun (r : ({j}ᶜ : Set κ)) (i : δ r.val) ↦ W ⟨r.val, i⟩)
          (tprod R fun r : ({j}ᶜ : Set κ) ↦ tprod R (w r.val)) := by
  rw [sigmaEquiv_tprod, blockInsertEquiv_symm_tprod, sigmaEquiv_tprod]

/-- Equivalence-level compatibility between `PiTensorProduct.blockInsertEquiv`,
`PiTensorProduct.singleSlotInsertEquiv`, and `TauCeti`'s `PiTensorProduct.sigmaEquiv` over a finite
outer index type `κ`. -/
theorem sigmaEquiv_trans_blockInsertEquiv_symm {κ : Type*} [Finite κ] [DecidableEq κ]
    {δ : κ → Type*} {W : (Σ r : κ, δ r) → Type*}
    [∀ p, AddCommMonoid (W p)] [∀ p, Module R (W p)] (j : κ) :
    (sigmaEquiv (R := R) (M := fun r i ↦ W ⟨r, i⟩)).trans (blockInsertEquiv R W j).symm =
      (singleSlotInsertEquiv R (fun r : κ ↦ ⨂[R] i : δ r, W ⟨r, i⟩) j).symm.trans
        (LinearEquiv.lTensor (⨂[R] i : δ j, W ⟨j, i⟩)
          (sigmaEquiv (R := R) (M := fun (r : ({j}ᶜ : Set κ)) (i : δ r.val) ↦ W ⟨r.val, i⟩))) := by
  apply LinearEquiv.toLinearMap_injective
  refine ext_sigma_tprod fun w ↦ ?_
  simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
    blockInsertEquiv_symm_sigmaEquiv_tprod, singleSlotInsertEquiv_symm_tprod,
    LinearEquiv.lTensor_tmul]

end PiTensorProduct

end BlockInsertion

/-! ### Index transport, reflexive preduals, projectivizations, and braided equivalences -/

section CastIndex

namespace LinearEquiv

variable (R : Type*) [Semiring R] {ι : Type*} (M : ι → Type*)
variable [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]

/-- `R`-linear equivalence `M i ≃ₗ[R] M j` induced by an index equality `i = j`. -/
def castIndex {i j : ι} (h : i = j) : M i ≃ₗ[R] M j :=
  h ▸ LinearEquiv.refl R (M i)

variable {R M}

/-- `LinearEquiv.castIndex` at reflexivity is `LinearEquiv.refl`. -/
@[simp]
theorem castIndex_rfl (i : ι) :
    castIndex R M (rfl : i = i) = LinearEquiv.refl R (M i) :=
  rfl

/-- Applying `LinearEquiv.castIndex R M h` casts along `congrArg M h`. -/
@[simp, grind =]
theorem castIndex_apply {i j : ι} (h : i = j) (x : M i) :
    castIndex R M h x = cast (congrArg M h) x := by
  subst h
  rfl

/-- Symmetry of `LinearEquiv.castIndex` reverses the index equality. -/
@[simp]
theorem castIndex_symm {i j : ι} (h : i = j) :
    (castIndex R M h).symm = castIndex R M h.symm := by
  subst h
  rfl

/-- Transitivity of `LinearEquiv.castIndex` composes index equalities. -/
@[simp]
theorem castIndex_trans {i j k : ι} (h₁ : i = j) (h₂ : j = k) :
    (castIndex R M h₁).trans (castIndex R M h₂) = castIndex R M (h₁.trans h₂) := by
  subst h₁
  subst h₂
  rfl

end LinearEquiv

end CastIndex

section ReflexivePredual

namespace Module

variable {R V W : Type*} [CommSemiring R]
variable [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]

/-- For a linear equivalence `ϕ : Module.Dual R V ≃ₗ[R] Module.Dual R W` between duals of reflexive
`R`-modules, the induced predual linear equivalence `W ≃ₗ[R] V` whose transpose is `ϕ`. -/
noncomputable def predualEquiv [IsReflexive R V] [IsReflexive R W]
    (ϕ : Module.Dual R V ≃ₗ[R] Module.Dual R W) :
    W ≃ₗ[R] V :=
  (Module.evalEquiv R W).trans (ϕ.dualMap.trans (Module.evalEquiv R V).symm)

/-- Unfolding identity for `Module.predualEquiv`. -/
theorem predualEquiv_def [IsReflexive R V] [IsReflexive R W]
    (ϕ : Module.Dual R V ≃ₗ[R] Module.Dual R W) :
    predualEquiv ϕ =
      (Module.evalEquiv R W).trans (ϕ.dualMap.trans (Module.evalEquiv R V).symm) :=
  rfl

/-- Evaluating `α : Module.Dual R V` on `Module.predualEquiv ϕ w` equals `ϕ α w`. -/
@[simp, grind =]
theorem apply_predualEquiv [IsReflexive R V] [IsReflexive R W]
    (ϕ : Module.Dual R V ≃ₗ[R] Module.Dual R W) (α : Module.Dual R V) (w : W) :
    α (predualEquiv ϕ w) = ϕ α w := by
  simp [predualEquiv]

/-- Evaluating `ϕ.symm β` on `v : V` equals `β ((Module.predualEquiv ϕ).symm v)`. -/
@[simp, grind =]
theorem symm_apply_predualEquiv_symm [IsReflexive R V] [IsReflexive R W]
    (ϕ : Module.Dual R V ≃ₗ[R] Module.Dual R W) (β : Module.Dual R W) (v : V) :
    (ϕ.symm β) v = β ((predualEquiv ϕ).symm v) := by
  have h := apply_predualEquiv ϕ (ϕ.symm β) ((predualEquiv ϕ).symm v)
  simpa using h

end Module

end ReflexivePredual

section BraidedTensorEquiv

namespace Projectivization

/-- The line submodule of `Projectivization.mapEquiv e ℓ` equals `ℓ.submodule.map e.toLinearMap`
via `Projectivization.submodule_map`. -/
theorem submodule_mapEquiv {K V W : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (e : W ≃ₗ[K] V) (ℓ : ℙ K W) :
    (Projectivization.mapEquiv e ℓ).submodule = Submodule.map e.toLinearMap ℓ.submodule :=
  Projectivization.submodule_map e.toLinearMap e.injective ℓ

end Projectivization

namespace PiTensorProduct

/-- Compatibility of `Module.predualEquiv` with dual annihilators of projective lines. -/
theorem mem_dualAnnihilator_mapEquiv_predualEquiv_iff {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [Module.IsReflexive K V] [Module.IsReflexive K W]
    (ϕ : Module.Dual K V ≃ₗ[K] Module.Dual K W) (ℓ : ℙ K W) (α : Module.Dual K V) :
    α ∈ (Projectivization.mapEquiv (Module.predualEquiv ϕ) ℓ).submodule.dualAnnihilator ↔
      ϕ α ∈ ℓ.submodule.dualAnnihilator := by
  rw [Projectivization.submodule_mapEquiv, Submodule.mem_dualAnnihilator,
    Submodule.mem_dualAnnihilator]
  refine ⟨fun h w hw ↦ ?_, fun h v hv ↦ ?_⟩
  · rw [← Module.apply_predualEquiv]
    exact h (Module.predualEquiv ϕ w) (Submodule.mem_map_of_mem hw)
  · rcases Submodule.mem_map.mp hv with ⟨w, hw, rfl⟩
    rw [LinearEquiv.coe_toLinearMap, Module.apply_predualEquiv]
    exact h w hw

variable (R : Type*) [CommSemiring R]
variable {ι₁ ι₂ ι₃ : Type*}
variable (M : ι₁ → Type*) [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
variable (N : ι₂ → Type*) [∀ j, AddCommMonoid (N j)] [∀ j, Module R (N j)]
variable (P : ι₃ → Type*) [∀ k, AddCommMonoid (P k)] [∀ k, Module R (P k)]

/-- Braided tensor product `R`-linear equivalence
`(⨂[R] i : ι₁, M i) ≃ₗ[R] ⨂[R] j : ι₂, N j` combining slot reindexing along `σ.symm` with
slotwise `R`-linear equivalences `ϕ : ∀ j : ι₂, M (σ j) ≃ₗ[R] N j`. -/
noncomputable def braidCongr (σ : ι₂ ≃ ι₁) (ϕ : ∀ j : ι₂, M (σ j) ≃ₗ[R] N j) :
    (⨂[R] i : ι₁, M i) ≃ₗ[R] ⨂[R] j : ι₂, N j :=
  (reindex R M σ.symm).trans (congr ϕ)

/-- Unfolding identity for `PiTensorProduct.braidCongr`. -/
theorem braidCongr_def (σ : ι₂ ≃ ι₁) (ϕ : ∀ j : ι₂, M (σ j) ≃ₗ[R] N j) :
    braidCongr R M N σ ϕ = (reindex R M σ.symm).trans (congr ϕ) :=
  rfl

variable {R M N P}

/-- Action of `PiTensorProduct.braidCongr` on a pure tensor `⨂ₜ[R] i, m i`. -/
@[simp, grind =]
theorem braidCongr_tprod (σ : ι₂ ≃ ι₁) (ϕ : ∀ j : ι₂, M (σ j) ≃ₗ[R] N j) (m : ∀ i : ι₁, M i) :
    braidCongr R M N σ ϕ (⨂ₜ[R] i, m i) = ⨂ₜ[R] j, ϕ j (m (σ j)) := by
  rw [braidCongr, LinearEquiv.trans_apply, reindex_tprod, congr_tprod]
  rfl

/-- Round-trip evaluation of `ϕ` and `LinearEquiv.castIndex` along `σ`. -/
theorem apply_castIndex_symm_apply (σ : ι₂ ≃ ι₁) (ϕ : ∀ j : ι₂, M (σ j) ≃ₗ[R] N j)
    (n : ∀ j : ι₂, N j) (j : ι₂) :
    ϕ j (LinearEquiv.castIndex R M (σ.apply_symm_apply (σ j))
      ((ϕ (σ.symm (σ j))).symm (n (σ.symm (σ j))))) = n j := by
  have h : ∀ (j' : ι₂) (hj' : j' = j) (hσ : σ j' = σ j),
      ϕ j (LinearEquiv.castIndex R M hσ ((ϕ j').symm (n j'))) = n j := by
    intro j' hj' hσ
    subst hj'
    have hσ' : hσ = rfl := Subsingleton.elim _ _
    rw [hσ', LinearEquiv.castIndex_rfl, LinearEquiv.refl_apply, LinearEquiv.apply_symm_apply]
  exact h (σ.symm (σ j)) (σ.symm_apply_apply j) (σ.apply_symm_apply (σ j))

/-- Action of `(PiTensorProduct.braidCongr R M N σ ϕ).symm` on a pure tensor `⨂ₜ[R] j, n j`. -/
@[simp, grind =]
theorem braidCongr_symm_tprod (σ : ι₂ ≃ ι₁) (ϕ : ∀ j : ι₂, M (σ j) ≃ₗ[R] N j)
    (n : ∀ j : ι₂, N j) :
    (braidCongr R M N σ ϕ).symm (⨂ₜ[R] j, n j) =
      ⨂ₜ[R] i, LinearEquiv.castIndex R M (σ.apply_symm_apply i)
        ((ϕ (σ.symm i)).symm (n (σ.symm i))) := by
  apply (braidCongr R M N σ ϕ).injective
  rw [LinearEquiv.apply_symm_apply, braidCongr_tprod]
  congr 1
  funext j
  exact (apply_castIndex_symm_apply σ ϕ n j).symm

/-- Identity braided tensor product equivalence for `Equiv.refl` and `LinearEquiv.refl`. -/
@[simp]
theorem braidCongr_refl :
    braidCongr R M M (Equiv.refl ι₁) (fun i ↦ LinearEquiv.refl R (M i)) =
      LinearEquiv.refl R (⨂[R] i : ι₁, M i) := by
  apply LinearEquiv.toLinearMap_injective
  ext m
  simp only [LinearEquiv.coe_toLinearMap, LinearMap.compMultilinearMap_apply,
    LinearEquiv.refl_apply]
  exact braidCongr_tprod (Equiv.refl ι₁) (fun x ↦ LinearEquiv.refl R (M x)) m

/-- Composition of two `PiTensorProduct.braidCongr` equivalences. -/
theorem braidCongr_trans (σ₁ : ι₂ ≃ ι₁) (ϕ₁ : ∀ j : ι₂, M (σ₁ j) ≃ₗ[R] N j)
    (σ₂ : ι₃ ≃ ι₂) (ϕ₂ : ∀ k : ι₃, N (σ₂ k) ≃ₗ[R] P k) :
    (braidCongr R M N σ₁ ϕ₁).trans (braidCongr R N P σ₂ ϕ₂) =
      braidCongr R M P (σ₂.trans σ₁) (fun k ↦ (ϕ₁ (σ₂ k)).trans (ϕ₂ k)) := by
  apply LinearEquiv.toLinearMap_injective
  ext m
  simp only [LinearEquiv.coe_toLinearMap, LinearMap.compMultilinearMap_apply,
    LinearEquiv.trans_apply]
  rw [braidCongr_tprod σ₁ ϕ₁ m, braidCongr_tprod σ₂ ϕ₂]
  exact (braidCongr_tprod (σ₂.trans σ₁) (fun k ↦ (ϕ₁ (σ₂ k)).trans (ϕ₂ k)) m).symm

/-- Inverse of `PiTensorProduct.braidCongr` expressed as a `PiTensorProduct.braidCongr`. -/
theorem braidCongr_symm (σ : ι₂ ≃ ι₁) (ϕ : ∀ j : ι₂, M (σ j) ≃ₗ[R] N j) :
    (braidCongr R M N σ ϕ).symm =
      braidCongr R N M σ.symm
        (fun i ↦ (ϕ (σ.symm i)).symm.trans (LinearEquiv.castIndex R M (σ.apply_symm_apply i))) := by
  apply LinearEquiv.toLinearMap_injective
  ext n
  simp

/-- Compatibility of `PiTensorProduct.braidCongr` on dual tensor products of reflexive vector
spaces with `PiTensorProduct.annihilatorSubspace`. -/
theorem map_braidCongr_annihilatorSubspace {K : Type*} [Field K]
    [DecidableEq ι₁] [DecidableEq ι₂]
    {V : ι₁ → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    [∀ i, Module.IsReflexive K (V i)]
    {W : ι₂ → Type*} [∀ j, AddCommGroup (W j)] [∀ j, Module K (W j)]
    [∀ j, Module.IsReflexive K (W j)]
    (σ : ι₂ ≃ ι₁) (ϕ : ∀ j : ι₂, Module.Dual K (V (σ j)) ≃ₗ[K] Module.Dual K (W j))
    (j : ι₂) (ℓ : ℙ K (W j)) :
    Submodule.map
      (braidCongr K (fun i ↦ Module.Dual K (V i)) (fun r ↦ Module.Dual K (W r)) σ ϕ).toLinearMap
      (annihilatorSubspace K V (σ j)
        (Projectivization.mapEquiv (Module.predualEquiv (ϕ j)) ℓ)) =
      annihilatorSubspace K W j ℓ := by
  rw [annihilatorSubspace_eq_span (σ j), annihilatorSubspace_eq_span j, Submodule.map_span]
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨_, ⟨f, hfj, rfl⟩, rfl⟩
    rw [LinearEquiv.coe_toLinearMap, braidCongr_tprod]
    refine Submodule.subset_span ⟨fun r ↦ ϕ r (f (σ r)), ?_, rfl⟩
    rwa [← mem_dualAnnihilator_mapEquiv_predualEquiv_iff]
  · rintro _ ⟨g, hgj, rfl⟩
    let f : ∀ i : ι₁, Module.Dual K (V i) :=
      fun i ↦ LinearEquiv.castIndex K (fun r ↦ Module.Dual K (V r)) (σ.apply_symm_apply i)
        ((ϕ (σ.symm i)).symm (g (σ.symm i)))
    have hf : ∀ r : ι₂, ϕ r (f (σ r)) = g r :=
      fun r ↦ apply_castIndex_symm_apply
        (M := fun r ↦ Module.Dual K (V r)) (N := fun r ↦ Module.Dual K (W r)) σ ϕ g r
    refine Submodule.subset_span ⟨⨂ₜ[K] i, f i, ⟨f, ?_, rfl⟩, ?_⟩
    · rw [mem_dualAnnihilator_mapEquiv_predualEquiv_iff, hf j]
      exact hgj
    · rw [LinearEquiv.coe_toLinearMap, braidCongr_tprod]
      congr 1
      funext r
      exact hf r

end PiTensorProduct

end BraidedTensorEquiv
