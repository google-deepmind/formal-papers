module

public import PaperLib.Combinatorics.ParkingFunction.OutcomeFiber
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Parking Sequences and Spatial Order Permutations

This module develops the canonical theory of **parking sequences** for cars of varying positive
lengths `y : Fin n → ℕ` on a one-way street of total length `m = ∑ i, y i` (Ehrenborg and Happ,
2016, *Parking Cars of Different Sizes*, Amer. Math. Monthly 123(10): 1045–1048), proved under
standard Lean axioms.

Each car `i : Fin n` has length `y i` and preferred starting spot `x i : Fin (∑ k, y k)`. In
sequential order `i = 0, 1, …, n - 1`, car `i` probes forward from `x i` to the first unoccupied
spot `p ≥ x i`; it succeeds if `p + y i ≤ ∑ k, y k` and the contiguous spot block
`carSpots p (y i) = [p, p + y i)` is disjoint from all spots already occupied by earlier cars,
and otherwise fails (`none`) due to overflow or collision. When all cars succeed and have positive
lengths (`IsParkingSequence y x`), the occupied blocks partition `Fin (∑ i, y i)` and induce a
unique left-to-right spatial order permutation `parkingSeqOrderPerm hx : Equiv.Perm (Fin n)`
characterized by
`(parkingSeqOutcome y x (σ j)).map Fin.val = some (∑ k ∈ Finset.Iio j, y (σ k))`.

## Main declarations

* **Contiguous spot blocks and disjoint-block layout permutation**:
  `Combinatorics.carSpots`, `Combinatorics.carSpots_def`, `Combinatorics.mem_carSpots`,
  `Combinatorics.card_carSpots_of_add_le`, `Combinatorics.mem_carSpots_self`,
  `Combinatorics.disjoint_carSpots_of_le`, `Combinatorics.injective_of_disjoint_carSpots`,
  `Combinatorics.biUnion_carSpots_eq_univ`, `Combinatorics.disjointBlocksPerm`,
  `Combinatorics.disjointBlocksPerm_strictMono`,
  `Combinatorics.disjointBlocksPerm_eq_iff_strictMono`,
  `Combinatorics.val_apply_disjointBlocksPerm`, `Combinatorics.disjointBlocksPerm_eq_iff`.
* **Single-step and sequential parking sequence simulation**:
  `Combinatorics.parkingSeqSpot?`, `Combinatorics.parkingSeqSpot?_def`,
  `Combinatorics.parkingSeqSpot?_eq_some_iff`, `Combinatorics.parkingSeqSpot?_eq_some_iff_full`,
  `Combinatorics.parkingSeqSpot?_eq_none_iff`, `Combinatorics.le_of_parkingSeqSpot?_eq_some`,
  `Combinatorics.add_le_of_parkingSeqSpot?_eq_some`,
  `Combinatorics.disjoint_of_parkingSeqSpot?_eq_some`, `Combinatorics.parkingSeqOccupiedPrefix`,
  `Combinatorics.parkingSeqOccupiedPrefix_zero`, `Combinatorics.parkingSeqOccupiedPrefix_succ`,
  `Combinatorics.parkingSeqOccupiedBefore`, `Combinatorics.parkingSeqOccupiedBefore_def`,
  `Combinatorics.parkingSeqOutcome`, `Combinatorics.parkingSeqOutcome_def`,
  `Combinatorics.mem_parkingSeqOccupiedBefore`,
  `Combinatorics.parkingSeqOccupiedBefore_eq_biUnion`,
  `Combinatorics.parkingSeqOutcome_eq_some_iff`,
  `Combinatorics.le_of_parkingSeqOutcome_eq_some`,
  `Combinatorics.add_le_of_parkingSeqOutcome_eq_some`,
  `Combinatorics.disjoint_carSpots_of_parkingSeqOutcome_eq_some`,
  `Combinatorics.pairwise_disjoint_carSpots_of_eq_some`.
* **Parking sequence predicate, finset, and spatial order permutation**:
  `Combinatorics.IsParkingSequence`, `Combinatorics.isParkingSequence_def`,
  `Combinatorics.isParkingSequence_iff`, `Combinatorics.IsParkingSequence.pos`,
  `Combinatorics.IsParkingSequence.isSome`, `Combinatorics.instDecidablePredIsParkingSequence`,
  `Combinatorics.parkingSequences`, `Combinatorics.parkingSequences_def`,
  `Combinatorics.mem_parkingSequences`, `Combinatorics.sum_Iio_lt_sum`,
  `Combinatorics.parkingSeqOrderPerm`, `Combinatorics.parkingSeqOrderPerm_strictMono`,
  `Combinatorics.parkingSeqOutcome_apply_parkingSeqOrderPerm`,
  `Combinatorics.parkingSeqOrderPerm_eq_iff`,
  `Combinatorics.parkingSeqOccupiedBefore_eq_biUnion_orderPerm`.
* **Unit-length specialization and concrete witnesses**:
  `Combinatorics.castUnitPref`, `Combinatorics.castUnitPref_def`,
  `Combinatorics.castUnitPref_apply`, `Combinatorics.uncastUnitPref`,
  `Combinatorics.uncastUnitPref_def`, `Combinatorics.uncastUnitPref_apply`,
  `Combinatorics.castUnitPref_uncastUnitPref`, `Combinatorics.uncastUnitPref_castUnitPref`,
  `Combinatorics.unitPrefEquiv`, `Combinatorics.unitPrefEquiv_apply`,
  `Combinatorics.unitPrefEquiv_symm_apply`, `Combinatorics.isParkingSequence_constOne_iff`,
  `Combinatorics.parkingSeqOrderPerm_constOne_symm`,
  `Combinatorics.isParkingSequence_witness_fin3`,
  `Combinatorics.mem_parkingSequences_witness_fin3`,
  `Combinatorics.parkingSeqOutcome_witness_fin3`,
  `Combinatorics.parkingSeqOrderPerm_witness_fin3`,
  `Combinatorics.not_isParkingSequence_collision_fin3`,
  `Combinatorics.notMem_parkingSequences_collision_fin3`,
  `Combinatorics.parkingSeqOutcome_collision_fin3`.

## References

* Spencer J. Franks, Pamela E. Harris, Kimberly Harry, Jan Kretschmann, Megan Vance, *Counting
  Parking Sequences and Parking Assortments Through Permutations*, arXiv:2301.10830 (2023)
  (source licensed under CC BY 4.0).
-/

public section

namespace Combinatorics

/-! ### Contiguous spot blocks and disjoint-block layout permutation -/

section DisjointBlocks

/-- The contiguous block of `len` spots `[p, p + len)` inside `Fin m`. -/
def carSpots {m : ℕ} (p : Fin m) (len : ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun s : Fin m ↦ p.val ≤ s.val ∧ s.val < p.val + len

/-- Definitional unfolding of `Combinatorics.carSpots`. -/
theorem carSpots_def {m : ℕ} (p : Fin m) (len : ℕ) :
    carSpots p len = Finset.univ.filter fun s : Fin m ↦ p.val ≤ s.val ∧ s.val < p.val + len := by
  rfl

/-- Membership characterization for `Combinatorics.carSpots`. -/
@[simp, grind =]
theorem mem_carSpots {m : ℕ} {p : Fin m} {len : ℕ} {s : Fin m} :
    s ∈ carSpots p len ↔ p.val ≤ s.val ∧ s.val < p.val + len := by
  simp [carSpots_def]

/-- When `p.1 + len ≤ m`, `carSpots p len` contains exactly `len` spots. -/
theorem card_carSpots_of_add_le {m : ℕ} {p : Fin m} {len : ℕ} (h : p.val + len ≤ m) :
    (carSpots p len).card = len := by
  have hbij : (carSpots p len).card = (Finset.Ico p.val (p.val + len)).card := by
    refine Finset.card_bij (fun s _ ↦ s.val)
      (fun s hs ↦ by
        obtain ⟨h₁, h₂⟩ := mem_carSpots.mp hs
        exact Finset.mem_Ico.mpr ⟨h₁, h₂⟩)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun k hk ↦ by
        obtain ⟨h₁, h₂⟩ := Finset.mem_Ico.mp hk
        exact ⟨⟨k, lt_of_lt_of_le h₂ h⟩, mem_carSpots.mpr ⟨h₁, h₂⟩, rfl⟩)
  rw [hbij, Nat.card_Ico, Nat.add_sub_cancel_left]

/-- Every positive-length block `carSpots p len` contains its starting spot `p`. -/
theorem mem_carSpots_self {m : ℕ} {p : Fin m} {len : ℕ} (hlen : 0 < len) :
    p ∈ carSpots p len :=
  mem_carSpots.mpr ⟨le_rfl, Nat.lt_add_of_pos_right hlen⟩

/-- Two blocks `carSpots p₁ len₁` and `carSpots p₂ len₂` are disjoint whenever
`p₁.1 + len₁ ≤ p₂.1`. -/
theorem disjoint_carSpots_of_le {m : ℕ} {p₁ p₂ : Fin m} {len₁ len₂ : ℕ}
    (h : p₁.val + len₁ ≤ p₂.val) : Disjoint (carSpots p₁ len₁) (carSpots p₂ len₂) :=
  Finset.disjoint_left.mpr fun s hs₁ hs₂ ↦ by
    rw [mem_carSpots] at hs₁ hs₂
    omega

/-- Pairwise disjoint positive-length blocks have pairwise distinct starting spots. -/
theorem injective_of_disjoint_carSpots {n m : ℕ} {y : Fin n → ℕ} (hy : ∀ i, 0 < y i)
    {spot : Fin n → Fin m}
    (hdisj : Pairwise fun i j ↦ Disjoint (carSpots (spot i) (y i)) (carSpots (spot j) (y j))) :
    Function.Injective spot := by
  intro i j hij
  by_contra hne
  have hmem : spot i ∈ carSpots (spot i) (y i) := mem_carSpots_self (hy i)
  have hmem' : spot i ∈ carSpots (spot j) (y j) := hij ▸ mem_carSpots_self (hy j)
  exact Finset.disjoint_left.mp (hdisj hne) hmem hmem'

/-- Pairwise disjoint blocks of lengths `y i` with `∑ i, y i = m` and `spot i + y i ≤ m`
partition the entire street `Finset.univ : Finset (Fin m)`. -/
theorem biUnion_carSpots_eq_univ {n m : ℕ} {y : Fin n → ℕ} (hm : m = ∑ i, y i)
    {spot : Fin n → Fin m} (hbd : ∀ i, (spot i).val + y i ≤ m)
    (hdisj : Pairwise fun i j ↦ Disjoint (carSpots (spot i) (y i)) (carSpots (spot j) (y j))) :
    Finset.univ.biUnion (fun i : Fin n ↦ carSpots (spot i) (y i)) = Finset.univ := by
  refine Finset.eq_univ_of_card _ ?_
  rw [Finset.card_biUnion (fun i _ j _ hij ↦ hdisj hij)]
  have hsum : ∑ i : Fin n, (carSpots (spot i) (y i)).card = ∑ i : Fin n, y i :=
    Finset.sum_congr rfl fun i _ ↦ card_carSpots_of_add_le (hbd i)
  rw [hsum, ← hm, Fintype.card_fin]

private lemma iio_castSucc {k : ℕ} (r : Fin k) :
    Finset.Iio r.castSucc = (Finset.Iio r).map Fin.castSuccEmb := by
  ext t
  cases t using Fin.lastCases with
  | cast t₀ => simp [Fin.castSucc_lt_castSucc_iff]
  | last => simp

private lemma iio_last (k : ℕ) :
    Finset.Iio (Fin.last k) = Finset.univ.map Fin.castSuccEmb := by
  ext t
  cases t using Fin.lastCases with
  | cast t₀ => simp
  | last => simp

private lemma exists_lt_sum_mem_Ico {k : ℕ} (g : Fin k → ℕ) {a : ℕ}
    (ha : a < ∑ r : Fin k, g r) :
    ∃ r : Fin k, ∑ t ∈ Finset.Iio r, g t ≤ a ∧ a < (∑ t ∈ Finset.Iio r, g t) + g r := by
  induction k with
  | zero => simp at ha
  | succ k ih =>
    rw [Fin.sum_univ_castSucc] at ha
    by_cases hak : a < ∑ r : Fin k, g r.castSucc
    · obtain ⟨r, hr₁, hr₂⟩ := ih (fun r ↦ g r.castSucc) hak
      have hsub : ∑ t ∈ Finset.Iio r.castSucc, g t = ∑ t ∈ Finset.Iio r, g t.castSucc := by
        rw [iio_castSucc, Finset.sum_map]
        rfl
      refine ⟨r.castSucc, ?_, ?_⟩
      · rw [hsub]
        exact hr₁
      · rw [hsub]
        exact hr₂
    · have hlast : ∑ t ∈ Finset.Iio (Fin.last k), g t = ∑ r : Fin k, g r.castSucc := by
        rw [iio_last, Finset.sum_map]
        rfl
      refine ⟨Fin.last k, ?_, ?_⟩
      · rw [hlast]
        exact le_of_not_gt hak
      · rw [hlast]
        exact ha

private lemma blockOwner_filter_nonempty {n m : ℕ} {y : Fin n → ℕ} (hm : m = ∑ i, y i)
    {spot : Fin n → Fin m} (hbd : ∀ i, (spot i).val + y i ≤ m)
    (hdisj : Pairwise fun i j ↦ Disjoint (carSpots (spot i) (y i)) (carSpots (spot j) (y j)))
    (s : Fin m) :
    (Finset.univ.filter fun i : Fin n ↦ s ∈ carSpots (spot i) (y i)).Nonempty := by
  have huniv := biUnion_carSpots_eq_univ hm hbd hdisj
  have hs : s ∈ Finset.univ.biUnion (fun i : Fin n ↦ carSpots (spot i) (y i)) := by
    rw [huniv]
    exact Finset.mem_univ s
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hs
  exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩

private def blockOwner {n m : ℕ} {y : Fin n → ℕ} (hm : m = ∑ i, y i)
    {spot : Fin n → Fin m} (hbd : ∀ i, (spot i).val + y i ≤ m)
    (hdisj : Pairwise fun i j ↦ Disjoint (carSpots (spot i) (y i)) (carSpots (spot j) (y j)))
    (s : Fin m) : Fin n :=
  (Finset.univ.filter fun i : Fin n ↦ s ∈ carSpots (spot i) (y i)).min'
    (blockOwner_filter_nonempty hm hbd hdisj s)

private lemma blockOwner_mem {n m : ℕ} {y : Fin n → ℕ} (hm : m = ∑ i, y i)
    {spot : Fin n → Fin m} (hbd : ∀ i, (spot i).val + y i ≤ m)
    (hdisj : Pairwise fun i j ↦ Disjoint (carSpots (spot i) (y i)) (carSpots (spot j) (y j)))
    (s : Fin m) :
    s ∈ carSpots (spot (blockOwner hm hbd hdisj s)) (y (blockOwner hm hbd hdisj s)) :=
  (Finset.mem_filter.mp (Finset.min'_mem _ (blockOwner_filter_nonempty hm hbd hdisj s))).2

private def disjointBlocksWalk {n m : ℕ} (y : Fin n → ℕ) (hy : ∀ i, 0 < y i) (hm : m = ∑ i, y i)
    (spot : Fin n → Fin m) (hbd : ∀ i, (spot i).val + y i ≤ m)
    (hdisj : Pairwise fun i j ↦ Disjoint (carSpots (spot i) (y i)) (carSpots (spot j) (y j))) :
    (k : ℕ) → k ≤ n →
      { f : Fin k → Fin n //
        Function.Injective f ∧ ∀ r : Fin k, (spot (f r)).val = ∑ t ∈ Finset.Iio r, y (f t) }
  | 0, _ => ⟨Fin.elim0, fun r ↦ Fin.elim0 r, fun r ↦ Fin.elim0 r⟩
  | k + 1, hk => by
    let prev := disjointBlocksWalk y hy hm spot hbd hdisj k (Nat.le_of_succ_le hk)
    let f := prev.val
    have hf_inj := prev.property.1
    have hf_sum := prev.property.2
    let pos : ℕ := ∑ r : Fin k, y (f r)
    have hpos_lt : pos < m := by
      let img := Finset.univ.image f
      have hcard_img : img.card = k := by
        rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
      have hne_compl : (Finset.univ \ img).Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h
        have hc := Finset.card_le_card h
        rw [Finset.card_univ, Fintype.card_fin, hcard_img] at hc
        omega
      obtain ⟨i₀, hi₀⟩ := hne_compl
      have hi₀_not : i₀ ∉ img := (Finset.mem_sdiff.mp hi₀).2
      have hsum_img : pos = ∑ i ∈ img, y i :=
        (Finset.sum_image fun _ _ _ _ h ↦ hf_inj h).symm
      have hle_tot : ∑ i ∈ img, y i + y i₀ ≤ ∑ i : Fin n, y i := by
        rw [add_comm, ← Finset.sum_insert hi₀_not]
        exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      have hpos_i₀ : 0 < y i₀ := hy i₀
      omega
    let s₀ : Fin m := ⟨pos, hpos_lt⟩
    let i_next : Fin n := blockOwner hm hbd hdisj s₀
    have hs₀_mem : s₀ ∈ carSpots (spot i_next) (y i_next) := blockOwner_mem hm hbd hdisj s₀
    obtain ⟨hstart_le, hpos_lt_end⟩ := mem_carSpots.mp hs₀_mem
    have hi_next_fresh : ∀ r : Fin k, i_next ≠ f r := by
      intro r heq
      have hsum_r : (spot (f r)).val + y (f r) ≤ pos := by
        rw [hf_sum r, add_comm]
        have hnot : r ∉ Finset.Iio r := by simp
        rw [← Finset.sum_insert (f := fun t ↦ y (f t)) hnot]
        exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      rw [← heq] at hsum_r
      exact not_le_of_gt hpos_lt_end hsum_r
    have hstart_eq : (spot i_next).val = pos := by
      refine le_antisymm hstart_le ?_
      by_contra hlt
      have hlt' : (spot i_next).val < ∑ r : Fin k, y (f r) := lt_of_not_ge hlt
      obtain ⟨r, hr₁, hr₂⟩ := exists_lt_sum_mem_Ico (fun r ↦ y (f r)) hlt'
      have hmem_r : spot i_next ∈ carSpots (spot (f r)) (y (f r)) := by
        rw [mem_carSpots, hf_sum r]
        exact ⟨hr₁, hr₂⟩
      have hmem_self : spot i_next ∈ carSpots (spot i_next) (y i_next) :=
        mem_carSpots_self (hy i_next)
      exact Finset.disjoint_left.mp (hdisj (hi_next_fresh r)) hmem_self hmem_r
    refine ⟨Fin.snoc f i_next, ?_, ?_⟩
    · intro a b hab
      cases a using Fin.lastCases with
      | cast a₀ =>
        cases b using Fin.lastCases with
        | cast b₀ =>
          simp only [Fin.snoc_castSucc] at hab
          exact congrArg Fin.castSucc (hf_inj hab)
        | last =>
          simp only [Fin.snoc_castSucc, Fin.snoc_last] at hab
          exact absurd hab.symm (hi_next_fresh a₀)
      | last =>
        cases b using Fin.lastCases with
        | cast b₀ =>
          simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab
          exact absurd hab (hi_next_fresh b₀)
        | last => rfl
    · intro r
      cases r using Fin.lastCases with
      | cast r₀ =>
        simp only [Fin.snoc_castSucc]
        rw [iio_castSucc, Finset.sum_map]
        simp only [Fin.coe_castSuccEmb, Fin.snoc_castSucc]
        exact hf_sum r₀
      | last =>
        simp only [Fin.snoc_last, hstart_eq]
        rw [iio_last, Finset.sum_map]
        simp [pos]

private lemma disjointBlocksWalk_filter_nonempty {n m : ℕ} (y : Fin n → ℕ) (hy : ∀ i, 0 < y i)
    (hm : m = ∑ i, y i) (spot : Fin n → Fin m) (hbd : ∀ i, (spot i).val + y i ≤ m)
    (hdisj : Pairwise fun i j ↦ Disjoint (carSpots (spot i) (y i)) (carSpots (spot j) (y j)))
    (i : Fin n) :
    (Finset.univ.filter fun j : Fin n ↦
      (disjointBlocksWalk y hy hm spot hbd hdisj n le_rfl).val j = i).Nonempty := by
  let w := disjointBlocksWalk y hy hm spot hbd hdisj n le_rfl
  have hcard : (Finset.univ.image w.val).card = n := by
    rw [Finset.card_image_of_injective _ w.property.1, Finset.card_univ, Fintype.card_fin]
  have huniv : Finset.univ.image w.val = Finset.univ :=
    Finset.eq_univ_of_card _ (by simpa using hcard)
  have hi : i ∈ Finset.univ.image w.val := by
    rw [huniv]
    exact Finset.mem_univ i
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hi
  exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩

/-- The unique permutation `σ : Equiv.Perm (Fin n)` ordering a collection of pairwise disjoint
positive-length contiguous spot blocks from left to right (`StrictMono fun j ↦ spot (σ j)`). -/
def disjointBlocksPerm {n m : ℕ} (y : Fin n → ℕ) (hy : ∀ i, 0 < y i) (hm : m = ∑ i, y i)
    (spot : Fin n → Fin m) (hbd : ∀ i, (spot i).val + y i ≤ m)
    (hdisj : Pairwise fun i j ↦ Disjoint (carSpots (spot i) (y i)) (carSpots (spot j) (y j))) :
    Equiv.Perm (Fin n) where
  toFun := (disjointBlocksWalk y hy hm spot hbd hdisj n le_rfl).val
  invFun i :=
    (Finset.univ.filter fun j : Fin n ↦
      (disjointBlocksWalk y hy hm spot hbd hdisj n le_rfl).val j = i).min'
      (disjointBlocksWalk_filter_nonempty y hy hm spot hbd hdisj i)
  left_inv j := by
    let w := disjointBlocksWalk y hy hm spot hbd hdisj n le_rfl
    have hmem := Finset.min'_mem _
      (disjointBlocksWalk_filter_nonempty y hy hm spot hbd hdisj (w.val j))
    exact w.property.1 (Finset.mem_filter.mp hmem).2
  right_inv i := by
    have hmem := Finset.min'_mem _
      (disjointBlocksWalk_filter_nonempty y hy hm spot hbd hdisj i)
    exact (Finset.mem_filter.mp hmem).2

private lemma disjointBlocksPerm_apply {n m : ℕ} (y : Fin n → ℕ) (hy : ∀ i, 0 < y i)
    (hm : m = ∑ i, y i) (spot : Fin n → Fin m) (hbd : ∀ i, (spot i).val + y i ≤ m)
    (hdisj : Pairwise fun i j ↦ Disjoint (carSpots (spot i) (y i)) (carSpots (spot j) (y j)))
    (j : Fin n) :
    disjointBlocksPerm y hy hm spot hbd hdisj j =
      (disjointBlocksWalk y hy hm spot hbd hdisj n le_rfl).val j := by
  rfl

/-- Each block's starting spot under `disjointBlocksPerm` equals the cumulative length of all
preceding blocks. -/
theorem val_apply_disjointBlocksPerm {n m : ℕ} (y : Fin n → ℕ) (hy : ∀ i, 0 < y i)
    (hm : m = ∑ i, y i) (spot : Fin n → Fin m) (hbd : ∀ i, (spot i).val + y i ≤ m)
    (hdisj : Pairwise fun i j ↦ Disjoint (carSpots (spot i) (y i)) (carSpots (spot j) (y j)))
    (j : Fin n) :
    (spot (disjointBlocksPerm y hy hm spot hbd hdisj j)).val =
      ∑ k ∈ Finset.Iio j, y (disjointBlocksPerm y hy hm spot hbd hdisj k) := by
  simp only [disjointBlocksPerm_apply]
  exact (disjointBlocksWalk y hy hm spot hbd hdisj n le_rfl).property.2 j

private lemma strictMono_of_val_eq_sum_Iio {n m : ℕ} {y : Fin n → ℕ} (hy : ∀ i, 0 < y i)
    {spot : Fin n → Fin m} {π : Equiv.Perm (Fin n)}
    (hsum : ∀ j : Fin n, (spot (π j)).val = ∑ k ∈ Finset.Iio j, y (π k)) :
    StrictMono fun j ↦ spot (π j) := by
  intro j₁ j₂ hlt
  rw [Fin.lt_def, hsum j₁, hsum j₂]
  have hsub : insert j₁ (Finset.Iio j₁) ⊆ Finset.Iio j₂ := by
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk'
    · exact Finset.mem_Iio.mpr hlt
    · exact Finset.mem_Iio.mpr (lt_trans (Finset.mem_Iio.mp hk') hlt)
  have hnot : j₁ ∉ Finset.Iio j₁ := by simp
  have hle : ∑ k ∈ Finset.Iio j₁, y (π k) + y (π j₁) ≤ ∑ k ∈ Finset.Iio j₂, y (π k) := by
    rw [add_comm, ← Finset.sum_insert (f := fun k ↦ y (π k)) hnot]
    exact Finset.sum_le_sum_of_subset hsub
  have hpos : 0 < y (π j₁) := hy (π j₁)
  omega

/-- `disjointBlocksPerm` orders the block starting spots strictly increasingly. -/
theorem disjointBlocksPerm_strictMono {n m : ℕ} (y : Fin n → ℕ) (hy : ∀ i, 0 < y i)
    (hm : m = ∑ i, y i) (spot : Fin n → Fin m) (hbd : ∀ i, (spot i).val + y i ≤ m)
    (hdisj : Pairwise fun i j ↦ Disjoint (carSpots (spot i) (y i)) (carSpots (spot j) (y j))) :
    StrictMono fun j ↦ spot (disjointBlocksPerm y hy hm spot hbd hdisj j) :=
  strictMono_of_val_eq_sum_Iio hy (val_apply_disjointBlocksPerm y hy hm spot hbd hdisj)

/-- `disjointBlocksPerm ... = π` if and only if `j ↦ spot (π j)` is strictly monotone. -/
theorem disjointBlocksPerm_eq_iff_strictMono {n m : ℕ} (y : Fin n → ℕ) (hy : ∀ i, 0 < y i)
    (hm : m = ∑ i, y i) (spot : Fin n → Fin m) (hbd : ∀ i, (spot i).val + y i ≤ m)
    (hdisj : Pairwise fun i j ↦ Disjoint (carSpots (spot i) (y i)) (carSpots (spot j) (y j)))
    (π : Equiv.Perm (Fin n)) :
    disjointBlocksPerm y hy hm spot hbd hdisj = π ↔ StrictMono fun j ↦ spot (π j) := by
  constructor
  · rintro rfl
    exact disjointBlocksPerm_strictMono y hy hm spot hbd hdisj
  · intro hstrict
    have hmono₁ : Monotone (spot ∘ disjointBlocksPerm y hy hm spot hbd hdisj) :=
      (disjointBlocksPerm_strictMono y hy hm spot hbd hdisj).monotone
    have hmono₂ : Monotone (spot ∘ π) := hstrict.monotone
    have hcomp := Tuple.unique_monotone hmono₁ hmono₂
    have hinj : Function.Injective spot := injective_of_disjoint_carSpots hy hdisj
    ext j
    exact congrArg Fin.val (hinj (congrFun hcomp j))

/-- `disjointBlocksPerm ... = π` if and only if every `(spot (π j)).1` equals the cumulative
length `∑ k ∈ Finset.Iio j, y (π k)`. -/
theorem disjointBlocksPerm_eq_iff {n m : ℕ} (y : Fin n → ℕ) (hy : ∀ i, 0 < y i)
    (hm : m = ∑ i, y i) (spot : Fin n → Fin m) (hbd : ∀ i, (spot i).val + y i ≤ m)
    (hdisj : Pairwise fun i j ↦ Disjoint (carSpots (spot i) (y i)) (carSpots (spot j) (y j)))
    (π : Equiv.Perm (Fin n)) :
    disjointBlocksPerm y hy hm spot hbd hdisj = π ↔
      ∀ j : Fin n, (spot (π j)).val = ∑ k ∈ Finset.Iio j, y (π k) := by
  constructor
  · rintro rfl j
    exact val_apply_disjointBlocksPerm y hy hm spot hbd hdisj j
  · intro hsum
    exact (disjointBlocksPerm_eq_iff_strictMono y hy hm spot hbd hdisj π).mpr
      (strictMono_of_val_eq_sum_Iio hy hsum)

end DisjointBlocks

/-! ### Parking sequence single-step rule -/

section SingleStep

/-- Single-step parking rule for a car of length `len` preferring `pref : Fin m` given occupied
spots `occ : Finset (Fin m)`: probes forward from `pref` to `firstAvailableSpot occ pref`; if
this returns `some p` with `p.1 + len ≤ m` and `Disjoint (carSpots p len) occ`, returns `some p`,
and otherwise returns `none`. -/
def parkingSeqSpot? {m : ℕ} (occ : Finset (Fin m)) (len : ℕ) (pref : Fin m) :
    Option (Fin m) :=
  (firstAvailableSpot occ pref).bind fun p ↦
    if p.val + len ≤ m ∧ ∀ s ∈ carSpots p len, s ∉ occ then some p else none

/-- Definitional unfolding of `Combinatorics.parkingSeqSpot?`. -/
theorem parkingSeqSpot?_def {m : ℕ} (occ : Finset (Fin m)) (len : ℕ) (pref : Fin m) :
    parkingSeqSpot? occ len pref =
      (firstAvailableSpot occ pref).bind fun p ↦
        if p.val + len ≤ m ∧ ∀ s ∈ carSpots p len, s ∉ occ then some p else none := by
  rfl

/-- `parkingSeqSpot? occ len pref = some p` if and only if `firstAvailableSpot occ pref = some p`,
`p.1 + len ≤ m`, and `carSpots p len` is disjoint from `occ`. -/
theorem parkingSeqSpot?_eq_some_iff {m : ℕ} {occ : Finset (Fin m)} {len : ℕ} {pref p : Fin m} :
    parkingSeqSpot? occ len pref = some p ↔
      firstAvailableSpot occ pref = some p ∧ p.val + len ≤ m ∧ Disjoint (carSpots p len) occ := by
  rw [parkingSeqSpot?_def, Finset.disjoint_left]
  cases h : firstAvailableSpot occ pref with
  | none =>
    simp
  | some q =>
    simp only [Option.bind_some]
    split_ifs with hcond
    · simp only [Option.some.injEq]
      constructor
      · rintro rfl
        exact ⟨rfl, hcond⟩
      · rintro ⟨hq, _⟩
        exact hq
    · simp only [false_iff, Option.some.injEq]
      rintro ⟨rfl, h1, h2⟩
      exact hcond ⟨h1, h2⟩

/-- Full characterization of `parkingSeqSpot? occ len pref = some p` unfolding
`firstAvailableSpot_eq_some_iff`. -/
theorem parkingSeqSpot?_eq_some_iff_full {m : ℕ} {occ : Finset (Fin m)} {len : ℕ}
    {pref p : Fin m} :
    parkingSeqSpot? occ len pref = some p ↔
      pref ≤ p ∧ p ∉ occ ∧ (∀ s : Fin m, pref ≤ s → s < p → s ∈ occ) ∧
        p.val + len ≤ m ∧ Disjoint (carSpots p len) occ := by
  rw [parkingSeqSpot?_eq_some_iff, firstAvailableSpot_eq_some_iff, and_assoc, and_assoc]

/-- `parkingSeqSpot? occ len pref = none` if and only if either `firstAvailableSpot occ pref`
is `none` or the first available spot fails bounds or disjointness. -/
theorem parkingSeqSpot?_eq_none_iff {m : ℕ} {occ : Finset (Fin m)} {len : ℕ} {pref : Fin m} :
    parkingSeqSpot? occ len pref = none ↔
      firstAvailableSpot occ pref = none ∨
        ∃ p : Fin m, firstAvailableSpot occ pref = some p ∧
          ¬ (p.val + len ≤ m ∧ Disjoint (carSpots p len) occ) := by
  cases h : firstAvailableSpot occ pref with
  | none =>
    simp [parkingSeqSpot?_def, h]
  | some p =>
    simp only [parkingSeqSpot?_def, h, Option.bind_some, Finset.disjoint_left]
    split_ifs with hcond
    · simp only [Option.some.injEq, exists_eq_left', false_iff, not_or, not_false_eq_true,
        not_not, true_and]
      exact hcond
    · simp only [true_iff]
      exact Or.inr ⟨p, rfl, hcond⟩

/-- Any spot returned by `parkingSeqSpot? occ len pref` is at least `pref`. -/
theorem le_of_parkingSeqSpot?_eq_some {m : ℕ} {occ : Finset (Fin m)} {len : ℕ} {pref p : Fin m}
    (h : parkingSeqSpot? occ len pref = some p) : pref ≤ p :=
  le_of_firstAvailableSpot_eq_some (parkingSeqSpot?_eq_some_iff.mp h).1

/-- Any spot returned by `parkingSeqSpot? occ len pref` satisfies `p.1 + len ≤ m`. -/
theorem add_le_of_parkingSeqSpot?_eq_some {m : ℕ} {occ : Finset (Fin m)} {len : ℕ}
    {pref p : Fin m} (h : parkingSeqSpot? occ len pref = some p) : p.val + len ≤ m :=
  (parkingSeqSpot?_eq_some_iff.mp h).2.1

/-- The block `carSpots p len` placed by `parkingSeqSpot? occ len pref = some p` is disjoint from
`occ`. -/
theorem disjoint_of_parkingSeqSpot?_eq_some {m : ℕ} {occ : Finset (Fin m)} {len : ℕ}
    {pref p : Fin m} (h : parkingSeqSpot? occ len pref = some p) :
    Disjoint (carSpots p len) occ :=
  (parkingSeqSpot?_eq_some_iff.mp h).2.2

end SingleStep

/-! ### Sequential parking sequence simulation -/

section SequentialSimulation

/-- Set of spots occupied after the first `t` cars (`0 ≤ t`) have sequentially attempted to park
with car lengths `y : Fin n → ℕ` and preferences `x : Fin n → Fin (∑ i, y i)`. -/
def parkingSeqOccupiedPrefix {n : ℕ} (y : Fin n → ℕ) (x : Fin n → Fin (∑ i, y i)) :
    ℕ → Finset (Fin (∑ i, y i))
  | 0 => ∅
  | t + 1 =>
    if ht : t < n then
      parkingSeqOccupiedPrefix y x t ∪
        (parkingSeqSpot? (parkingSeqOccupiedPrefix y x t) (y ⟨t, ht⟩) (x ⟨t, ht⟩)).elim ∅
          fun p ↦ carSpots p (y ⟨t, ht⟩)
    else
      parkingSeqOccupiedPrefix y x t

/-- Base case of `Combinatorics.parkingSeqOccupiedPrefix` at `t = 0`. -/
@[simp, grind =]
theorem parkingSeqOccupiedPrefix_zero {n : ℕ} (y : Fin n → ℕ) (x : Fin n → Fin (∑ i, y i)) :
    parkingSeqOccupiedPrefix y x 0 = ∅ := by
  rfl

/-- Recursive step of `Combinatorics.parkingSeqOccupiedPrefix` at `t + 1`. -/
theorem parkingSeqOccupiedPrefix_succ {n : ℕ} (y : Fin n → ℕ) (x : Fin n → Fin (∑ i, y i))
    (t : ℕ) :
    parkingSeqOccupiedPrefix y x (t + 1) =
      if ht : t < n then
        parkingSeqOccupiedPrefix y x t ∪
          (parkingSeqSpot? (parkingSeqOccupiedPrefix y x t) (y ⟨t, ht⟩) (x ⟨t, ht⟩)).elim ∅
            fun p ↦ carSpots p (y ⟨t, ht⟩)
      else
        parkingSeqOccupiedPrefix y x t := by
  rfl

/-- The finset of spots already occupied by cars `k < i` before car `i` attempts to park. -/
def parkingSeqOccupiedBefore {n : ℕ} (y : Fin n → ℕ) (x : Fin n → Fin (∑ i, y i)) (i : Fin n) :
    Finset (Fin (∑ i, y i)) :=
  parkingSeqOccupiedPrefix y x i.val

/-- Definitional unfolding of `Combinatorics.parkingSeqOccupiedBefore`. -/
theorem parkingSeqOccupiedBefore_def {n : ℕ} (y : Fin n → ℕ) (x : Fin n → Fin (∑ i, y i))
    (i : Fin n) :
    parkingSeqOccupiedBefore y x i = parkingSeqOccupiedPrefix y x i.val := by
  rfl

/-- Sequential parking outcome for car `i : Fin n` with car lengths `y` and preferences `x`. -/
def parkingSeqOutcome {n : ℕ} (y : Fin n → ℕ) (x : Fin n → Fin (∑ i, y i)) (i : Fin n) :
    Option (Fin (∑ i, y i)) :=
  parkingSeqSpot? (parkingSeqOccupiedBefore y x i) (y i) (x i)

/-- Definitional unfolding of `Combinatorics.parkingSeqOutcome`. -/
theorem parkingSeqOutcome_def {n : ℕ} (y : Fin n → ℕ) (x : Fin n → Fin (∑ i, y i)) (i : Fin n) :
    parkingSeqOutcome y x i = parkingSeqSpot? (parkingSeqOccupiedBefore y x i) (y i) (x i) := by
  rfl

private lemma mem_option_elim_carSpots {n : ℕ} (y : Fin n → ℕ) {k : Fin n}
    {o : Option (Fin (∑ i, y i))} {s : Fin (∑ i, y i)} :
    s ∈ o.elim (∅ : Finset (Fin (∑ i, y i))) (fun p ↦ carSpots p (y k)) ↔
      ∃ p : Fin (∑ i, y i), o = some p ∧ s ∈ carSpots p (y k) := by
  cases o with
  | none => simp
  | some q =>
    simp only [Option.elim_some, Option.some.injEq]
    exact ⟨fun hs ↦ ⟨q, rfl, hs⟩, fun ⟨p, hp, hs⟩ ↦ hp ▸ hs⟩

private lemma mem_parkingSeqOccupiedPrefix_of_le {n : ℕ} (y : Fin n → ℕ)
    (x : Fin n → Fin (∑ i, y i)) {t : ℕ} (ht : t ≤ n) {s : Fin (∑ i, y i)} :
    s ∈ parkingSeqOccupiedPrefix y x t ↔
      ∃ k : Fin n, k.val < t ∧ ∃ p : Fin (∑ i, y i),
        parkingSeqOutcome y x k = some p ∧ s ∈ carSpots p (y k) := by
  induction t with
  | zero =>
    simp
  | succ t ih =>
    have htm : t < n := Nat.lt_of_succ_le ht
    rw [parkingSeqOccupiedPrefix_succ]
    simp only [htm, ↓reduceDIte, Finset.mem_union, ih (le_of_lt htm)]
    have hstep :
        parkingSeqSpot? (parkingSeqOccupiedPrefix y x t) (y ⟨t, htm⟩) (x ⟨t, htm⟩) =
          parkingSeqOutcome y x ⟨t, htm⟩ := by
      rfl
    rw [hstep, mem_option_elim_carSpots]
    constructor
    · rintro (⟨k, hkt, p, hkp, hsp⟩ | ⟨p, htp, hsp⟩)
      · exact ⟨k, Nat.lt_succ_of_lt hkt, p, hkp, hsp⟩
      · exact ⟨⟨t, htm⟩, Nat.lt_succ_self t, p, htp, hsp⟩
    · rintro ⟨k, hkt, p, hkp, hsp⟩
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hkt) with hlt | heq
      · exact Or.inl ⟨k, hlt, p, hkp, hsp⟩
      · have hkeq : k = ⟨t, htm⟩ := Fin.ext heq
        subst hkeq
        exact Or.inr ⟨p, hkp, hsp⟩

/-- A spot `s` lies in `parkingSeqOccupiedBefore y x i` if and only if some earlier car `k < i`
parked at a spot `p` whose block `carSpots p (y k)` contains `s`. -/
@[simp, grind =]
theorem mem_parkingSeqOccupiedBefore {n : ℕ} {y : Fin n → ℕ} {x : Fin n → Fin (∑ i, y i)}
    {i : Fin n} {s : Fin (∑ i, y i)} :
    s ∈ parkingSeqOccupiedBefore y x i ↔
      ∃ k : Fin n, k < i ∧ ∃ p : Fin (∑ i, y i),
        parkingSeqOutcome y x k = some p ∧ s ∈ carSpots p (y k) :=
  mem_parkingSeqOccupiedPrefix_of_le y x (le_of_lt i.isLt)

/-- `parkingSeqOccupiedBefore y x i` is the union of the spot blocks occupied by cars `k < i`. -/
theorem parkingSeqOccupiedBefore_eq_biUnion {n : ℕ} (y : Fin n → ℕ)
    (x : Fin n → Fin (∑ i, y i)) (i : Fin n) :
    parkingSeqOccupiedBefore y x i =
      (Finset.Iio i).biUnion fun k ↦
        (parkingSeqOutcome y x k).elim ∅ fun p ↦ carSpots p (y k) := by
  ext s
  simp only [mem_parkingSeqOccupiedBefore, Finset.mem_biUnion, Finset.mem_Iio,
    mem_option_elim_carSpots]

/-- Pointwise characterization of `parkingSeqOutcome y x i = some p`. -/
theorem parkingSeqOutcome_eq_some_iff {n : ℕ} {y : Fin n → ℕ} {x : Fin n → Fin (∑ i, y i)}
    {i : Fin n} {p : Fin (∑ i, y i)} :
    parkingSeqOutcome y x i = some p ↔
      x i ≤ p ∧ p ∉ parkingSeqOccupiedBefore y x i ∧
        (∀ s : Fin (∑ i, y i), x i ≤ s → s < p → s ∈ parkingSeqOccupiedBefore y x i) ∧
        p.val + y i ≤ ∑ j, y j ∧ Disjoint (carSpots p (y i)) (parkingSeqOccupiedBefore y x i) := by
  rw [parkingSeqOutcome_def, parkingSeqSpot?_eq_some_iff_full]

/-- If car `i` parks at spot `p`, then `x i ≤ p`. -/
theorem le_of_parkingSeqOutcome_eq_some {n : ℕ} {y : Fin n → ℕ} {x : Fin n → Fin (∑ i, y i)}
    {i : Fin n} {p : Fin (∑ i, y i)} (h : parkingSeqOutcome y x i = some p) : x i ≤ p :=
  (parkingSeqOutcome_eq_some_iff.mp h).1

/-- If car `i` parks at spot `p`, then `p.1 + y i ≤ ∑ j, y j`. -/
theorem add_le_of_parkingSeqOutcome_eq_some {n : ℕ} {y : Fin n → ℕ} {x : Fin n → Fin (∑ i, y i)}
    {i : Fin n} {p : Fin (∑ i, y i)} (h : parkingSeqOutcome y x i = some p) :
    p.val + y i ≤ ∑ j, y j :=
  (parkingSeqOutcome_eq_some_iff.mp h).2.2.2.1

/-- If car `i` parks at spot `p`, then its block `carSpots p (y i)` is disjoint from
`parkingSeqOccupiedBefore y x i`. -/
theorem disjoint_carSpots_of_parkingSeqOutcome_eq_some {n : ℕ} {y : Fin n → ℕ}
    {x : Fin n → Fin (∑ i, y i)} {i : Fin n} {p : Fin (∑ i, y i)}
    (h : parkingSeqOutcome y x i = some p) :
    Disjoint (carSpots p (y i)) (parkingSeqOccupiedBefore y x i) :=
  (parkingSeqOutcome_eq_some_iff.mp h).2.2.2.2

/-- Distinct cars that successfully park occupy pairwise disjoint spot blocks. -/
theorem pairwise_disjoint_carSpots_of_eq_some {n : ℕ} {y : Fin n → ℕ}
    {x : Fin n → Fin (∑ i, y i)} {i j : Fin n} {pᵢ pⱼ : Fin (∑ i, y i)} (hij : i ≠ j)
    (hi : parkingSeqOutcome y x i = some pᵢ) (hj : parkingSeqOutcome y x j = some pⱼ) :
    Disjoint (carSpots pᵢ (y i)) (carSpots pⱼ (y j)) := by
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · have hsub : carSpots pᵢ (y i) ⊆ parkingSeqOccupiedBefore y x j := fun s hs ↦
      mem_parkingSeqOccupiedBefore.mpr ⟨i, hlt, pᵢ, hi, hs⟩
    exact (Finset.disjoint_of_subset_right hsub
      (disjoint_carSpots_of_parkingSeqOutcome_eq_some hj)).symm
  · exact absurd rfl hij
  · have hsub : carSpots pⱼ (y j) ⊆ parkingSeqOccupiedBefore y x i := fun s hs ↦
      mem_parkingSeqOccupiedBefore.mpr ⟨j, hgt, pⱼ, hj, hs⟩
    exact Finset.disjoint_of_subset_right hsub
      (disjoint_carSpots_of_parkingSeqOutcome_eq_some hi)

end SequentialSimulation

/-! ### Parking sequence predicate, finset, and spatial order permutation -/

section OrderPermutation

/-- A preference tuple `x : Fin n → Fin (∑ i, y i)` is a *parking sequence* for car lengths
`y : Fin n → ℕ` if every car has positive length (`0 < y i`) and succeeds in parking under
`parkingSeqOutcome y x`. -/
def IsParkingSequence {n : ℕ} (y : Fin n → ℕ) (x : Fin n → Fin (∑ i, y i)) : Prop :=
  (∀ i : Fin n, 0 < y i) ∧ ∀ i : Fin n, (parkingSeqOutcome y x i).isSome

/-- Definitional unfolding of `Combinatorics.IsParkingSequence`. -/
theorem isParkingSequence_def {n : ℕ} (y : Fin n → ℕ) (x : Fin n → Fin (∑ i, y i)) :
    IsParkingSequence y x =
      ((∀ i : Fin n, 0 < y i) ∧ ∀ i : Fin n, (parkingSeqOutcome y x i).isSome) := by
  rfl

/-- Characterization of `Combinatorics.IsParkingSequence`. -/
theorem isParkingSequence_iff {n : ℕ} {y : Fin n → ℕ} {x : Fin n → Fin (∑ i, y i)} :
    IsParkingSequence y x ↔
      (∀ i : Fin n, 0 < y i) ∧ ∀ i : Fin n, (parkingSeqOutcome y x i).isSome := by
  rfl

/-- Positivity of car lengths extracted from `Combinatorics.IsParkingSequence`. -/
theorem IsParkingSequence.pos {n : ℕ} {y : Fin n → ℕ} {x : Fin n → Fin (∑ i, y i)}
    (hx : IsParkingSequence y x) (i : Fin n) : 0 < y i :=
  (isParkingSequence_iff.mp hx).1 i

/-- Successful parking of every car extracted from `Combinatorics.IsParkingSequence`. -/
theorem IsParkingSequence.isSome {n : ℕ} {y : Fin n → ℕ} {x : Fin n → Fin (∑ i, y i)}
    (hx : IsParkingSequence y x) (i : Fin n) : (parkingSeqOutcome y x i).isSome :=
  (isParkingSequence_iff.mp hx).2 i

/-- Decidability instance for `Combinatorics.IsParkingSequence`. -/
instance instDecidablePredIsParkingSequence {n : ℕ} (y : Fin n → ℕ) :
    DecidablePred (IsParkingSequence y) :=
  fun x ↦ decidable_of_iff
    ((∀ i : Fin n, 0 < y i) ∧ ∀ i : Fin n, (parkingSeqOutcome y x i).isSome)
    isParkingSequence_iff.symm

/-- The finset of all parking sequences for car lengths `y : Fin n → ℕ`. -/
def parkingSequences {n : ℕ} (y : Fin n → ℕ) : Finset (Fin n → Fin (∑ i, y i)) :=
  Finset.univ.filter (IsParkingSequence y)

/-- Definitional unfolding of `Combinatorics.parkingSequences`. -/
theorem parkingSequences_def {n : ℕ} (y : Fin n → ℕ) :
    parkingSequences y = Finset.univ.filter (IsParkingSequence y) := by
  rfl

/-- Membership characterization for `Combinatorics.parkingSequences`. -/
@[simp, grind =]
theorem mem_parkingSequences {n : ℕ} {y : Fin n → ℕ} {x : Fin n → Fin (∑ i, y i)} :
    x ∈ parkingSequences y ↔ IsParkingSequence y x := by
  simp [parkingSequences_def]

/-- For positive car lengths `y : Fin n → ℕ` and any permutation `σ : Equiv.Perm (Fin n)`, the
cumulative length `∑ r ∈ Finset.Iio j, y (σ r)` is strictly less than `∑ i, y i`. -/
theorem sum_Iio_lt_sum {n : ℕ} {y : Fin n → ℕ} (hy : ∀ i, 0 < y i)
    (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    ∑ r ∈ Finset.Iio j, y (σ r) < ∑ i, y i := by
  have hle : ∑ r ∈ Finset.Iio j, y (σ r) + y (σ j) ≤ ∑ r : Fin n, y (σ r) := by
    have hnot : j ∉ Finset.Iio j := by simp
    rw [add_comm, ← Finset.sum_insert (f := fun r ↦ y (σ r)) hnot]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  rw [Equiv.sum_comp σ y] at hle
  have hpos : 0 < y (σ j) := hy (σ j)
  omega

private lemma pairwise_carSpots_of_isParkingSequence {n : ℕ} {y : Fin n → ℕ}
    {x : Fin n → Fin (∑ i, y i)} (hx : IsParkingSequence y x) :
    Pairwise fun i j ↦
      Disjoint (carSpots ((parkingSeqOutcome y x i).get (hx.isSome i)) (y i))
        (carSpots ((parkingSeqOutcome y x j).get (hx.isSome j)) (y j)) :=
  fun _ _ hij ↦ pairwise_disjoint_carSpots_of_eq_some hij
    (Option.some_get _).symm (Option.some_get _).symm

/-- The unique spatial order permutation `σ : Equiv.Perm (Fin n)` of a parking sequence
`x : Fin n → Fin (∑ i, y i)`: `σ j` is the index of the `j`-th car from left to right along the
street. -/
def parkingSeqOrderPerm {n : ℕ} {y : Fin n → ℕ} {x : Fin n → Fin (∑ i, y i)}
    (hx : IsParkingSequence y x) : Equiv.Perm (Fin n) :=
  disjointBlocksPerm y hx.pos rfl
    (fun i ↦ (parkingSeqOutcome y x i).get (hx.isSome i))
    (fun i ↦ add_le_of_parkingSeqOutcome_eq_some (Option.some_get (hx.isSome i)).symm)
    (pairwise_carSpots_of_isParkingSequence hx)

private lemma parkingSeqOrderPerm_def {n : ℕ} {y : Fin n → ℕ} {x : Fin n → Fin (∑ i, y i)}
    (hx : IsParkingSequence y x) :
    parkingSeqOrderPerm hx =
      disjointBlocksPerm y hx.pos rfl
        (fun i ↦ (parkingSeqOutcome y x i).get (hx.isSome i))
        (fun i ↦ add_le_of_parkingSeqOutcome_eq_some (Option.some_get (hx.isSome i)).symm)
        (pairwise_carSpots_of_isParkingSequence hx) := by
  rfl

/-- `parkingSeqOrderPerm hx` orders the final parking positions strictly increasingly from left to
right. -/
theorem parkingSeqOrderPerm_strictMono {n : ℕ} {y : Fin n → ℕ} {x : Fin n → Fin (∑ i, y i)}
    (hx : IsParkingSequence y x) :
    StrictMono fun j ↦
      (parkingSeqOutcome y x (parkingSeqOrderPerm hx j)).get
        (hx.isSome (parkingSeqOrderPerm hx j)) :=
  disjointBlocksPerm_strictMono y hx.pos rfl
    (fun i ↦ (parkingSeqOutcome y x i).get (hx.isSome i))
    (fun i ↦ add_le_of_parkingSeqOutcome_eq_some (Option.some_get (hx.isSome i)).symm)
    (pairwise_carSpots_of_isParkingSequence hx)

/-- Under `σ = parkingSeqOrderPerm hx`, car `σ j` parks at the cumulative length
`∑ k ∈ Finset.Iio j, y (σ k)`. -/
theorem parkingSeqOutcome_apply_parkingSeqOrderPerm {n : ℕ} {y : Fin n → ℕ}
    {x : Fin n → Fin (∑ i, y i)} (hx : IsParkingSequence y x) (j : Fin n) :
    (parkingSeqOutcome y x (parkingSeqOrderPerm hx j)).map Fin.val =
      some (∑ k ∈ Finset.Iio j, y (parkingSeqOrderPerm hx k)) := by
  have hval := val_apply_disjointBlocksPerm y hx.pos rfl
    (fun i ↦ (parkingSeqOutcome y x i).get (hx.isSome i))
    (fun i ↦ add_le_of_parkingSeqOutcome_eq_some (Option.some_get (hx.isSome i)).symm)
    (pairwise_carSpots_of_isParkingSequence hx)
    j
  rw [← parkingSeqOrderPerm_def hx] at hval
  have hget :
      parkingSeqOutcome y x (parkingSeqOrderPerm hx j) =
        some ((parkingSeqOutcome y x (parkingSeqOrderPerm hx j)).get
          (hx.isSome (parkingSeqOrderPerm hx j))) :=
    (Option.some_get _).symm
  rw [hget, Option.map_some]
  exact congrArg some hval

/-- Uniqueness characterization of `parkingSeqOrderPerm hx`: `parkingSeqOrderPerm hx = σ` if and
only if each car `σ j` parks at `∑ k ∈ Finset.Iio j, y (σ k)`. -/
theorem parkingSeqOrderPerm_eq_iff {n : ℕ} {y : Fin n → ℕ} {x : Fin n → Fin (∑ i, y i)}
    (hx : IsParkingSequence y x) (σ : Equiv.Perm (Fin n)) :
    parkingSeqOrderPerm hx = σ ↔
      ∀ j : Fin n,
        (parkingSeqOutcome y x (σ j)).map Fin.val = some (∑ k ∈ Finset.Iio j, y (σ k)) := by
  rw [parkingSeqOrderPerm_def hx, disjointBlocksPerm_eq_iff]
  refine forall_congr' fun j ↦ ?_
  have hget :
      parkingSeqOutcome y x (σ j) =
        some ((parkingSeqOutcome y x (σ j)).get (hx.isSome (σ j))) :=
    (Option.some_get _).symm
  conv_rhs => rw [hget, Option.map_some, Option.some.injEq]

/-- For a parking sequence `x`, the spots occupied before car `i` are the disjoint union of the
blocks `carSpots` of all spatial positions `j` with `parkingSeqOrderPerm hx j < i`. -/
theorem parkingSeqOccupiedBefore_eq_biUnion_orderPerm {n : ℕ} {y : Fin n → ℕ}
    {x : Fin n → Fin (∑ i, y i)} (hx : IsParkingSequence y x) (i : Fin n) :
    parkingSeqOccupiedBefore y x i =
      (Finset.univ.filter fun j : Fin n ↦ parkingSeqOrderPerm hx j < i).biUnion fun j ↦
        carSpots
          ⟨∑ r ∈ Finset.Iio j, y (parkingSeqOrderPerm hx r),
            sum_Iio_lt_sum hx.pos (parkingSeqOrderPerm hx) j⟩
          (y (parkingSeqOrderPerm hx j)) := by
  let σ := parkingSeqOrderPerm hx
  rw [parkingSeqOccupiedBefore_eq_biUnion]
  ext s
  simp only [Finset.mem_biUnion, Finset.mem_Iio, Finset.mem_filter, Finset.mem_univ, true_and,
    mem_option_elim_carSpots]
  constructor
  · rintro ⟨k, hki, p, hkp, hsp⟩
    refine ⟨σ.symm k, by simpa [σ] using hki, ?_⟩
    have hval := parkingSeqOutcome_apply_parkingSeqOrderPerm hx (σ.symm k)
    have hσk : σ (σ.symm k) = k := σ.apply_symm_apply k
    have hkp' : parkingSeqOutcome y x (σ (σ.symm k)) = some p := by
      simpa only [hσk] using hkp
    rw [hkp', Option.map_some, Option.some.injEq] at hval
    have hp_eq :
        p = ⟨∑ r ∈ Finset.Iio (σ.symm k), y (σ r), sum_Iio_lt_sum hx.pos σ (σ.symm k)⟩ :=
      Fin.ext hval
    rw [hσk]
    exact hp_eq ▸ hsp
  · rintro ⟨j, hji, hs⟩
    let p : Fin (∑ r, y r) :=
      ⟨∑ r ∈ Finset.Iio j, y (σ r), sum_Iio_lt_sum hx.pos σ j⟩
    have hget :
        parkingSeqOutcome y x (σ j) =
          some ((parkingSeqOutcome y x (σ j)).get (hx.isSome _)) :=
      (Option.some_get _).symm
    have hval := parkingSeqOutcome_apply_parkingSeqOrderPerm hx j
    rw [hget, Option.map_some, Option.some.injEq] at hval
    have hpeq : (parkingSeqOutcome y x (σ j)).get (hx.isSome _) = p := Fin.ext hval
    exact ⟨σ j, hji, p, hpeq ▸ hget, hs⟩

end OrderPermutation

/-! ### Unit-length specialization and concrete witnesses -/

section UnitLength

/-- Canonical cast from unit-length parking sequence preferences `Fin n → Fin (∑ _ : Fin n, 1)`
to classical preferences `Fin n → Fin n`. -/
def castUnitPref {n : ℕ} (x : Fin n → Fin (∑ _ : Fin n, 1)) : Fin n → Fin n :=
  fun i ↦ Fin.cast (by simp) (x i)

/-- Definitional unfolding of `Combinatorics.castUnitPref`. -/
theorem castUnitPref_def {n : ℕ} (x : Fin n → Fin (∑ _ : Fin n, 1)) :
    castUnitPref x = fun i ↦ Fin.cast (by simp) (x i) := by
  rfl

/-- Pointwise evaluation of `Combinatorics.castUnitPref`. -/
@[simp, grind =]
theorem castUnitPref_apply {n : ℕ} (x : Fin n → Fin (∑ _ : Fin n, 1)) (i : Fin n) :
    castUnitPref x i = Fin.cast (by simp) (x i) := by
  rfl

/-- Inverse cast from classical preferences `Fin n → Fin n` to unit-length parking sequence
preferences `Fin n → Fin (∑ _ : Fin n, 1)`. -/
def uncastUnitPref {n : ℕ} (x : Fin n → Fin n) : Fin n → Fin (∑ _ : Fin n, 1) :=
  fun i ↦ Fin.cast (by simp) (x i)

/-- Definitional unfolding of `Combinatorics.uncastUnitPref`. -/
theorem uncastUnitPref_def {n : ℕ} (x : Fin n → Fin n) :
    uncastUnitPref x = fun i ↦ Fin.cast (by simp) (x i) := by
  rfl

/-- Pointwise evaluation of `Combinatorics.uncastUnitPref`. -/
@[simp, grind =]
theorem uncastUnitPref_apply {n : ℕ} (x : Fin n → Fin n) (i : Fin n) :
    uncastUnitPref x i = Fin.cast (by simp) (x i) := by
  rfl

/-- Round-trip identity `castUnitPref (uncastUnitPref x) = x`. -/
@[simp, grind =]
theorem castUnitPref_uncastUnitPref {n : ℕ} (x : Fin n → Fin n) :
    castUnitPref (uncastUnitPref x) = x := by
  ext i
  simp

/-- Round-trip identity `uncastUnitPref (castUnitPref x) = x`. -/
@[simp, grind =]
theorem uncastUnitPref_castUnitPref {n : ℕ} (x : Fin n → Fin (∑ _ : Fin n, 1)) :
    uncastUnitPref (castUnitPref x) = x := by
  ext i
  simp

/-- Equivalence between unit-length parking sequence preferences and classical preferences. -/
def unitPrefEquiv (n : ℕ) : (Fin n → Fin (∑ _ : Fin n, 1)) ≃ (Fin n → Fin n) where
  toFun := castUnitPref
  invFun := uncastUnitPref
  left_inv := uncastUnitPref_castUnitPref
  right_inv := castUnitPref_uncastUnitPref

/-- Forward evaluation of `Combinatorics.unitPrefEquiv`. -/
@[simp, grind =]
theorem unitPrefEquiv_apply {n : ℕ} (x : Fin n → Fin (∑ _ : Fin n, 1)) :
    unitPrefEquiv n x = castUnitPref x := by
  rfl

/-- Inverse evaluation of `Combinatorics.unitPrefEquiv`. -/
@[simp, grind =]
theorem unitPrefEquiv_symm_apply {n : ℕ} (x : Fin n → Fin n) :
    (unitPrefEquiv n).symm x = uncastUnitPref x := by
  rfl

private lemma carSpots_one {m : ℕ} (p : Fin m) : carSpots p 1 = {p} := by
  ext s
  simp only [mem_carSpots, Finset.mem_singleton, Fin.ext_iff]
  omega

private lemma parkingSeqSpot?_one {m : ℕ} (occ : Finset (Fin m)) (pref : Fin m) :
    parkingSeqSpot? occ 1 pref = firstAvailableSpot occ pref := by
  cases h : firstAvailableSpot occ pref with
  | none =>
    rw [parkingSeqSpot?_def, h, Option.bind_none]
  | some p =>
    rw [parkingSeqSpot?_eq_some_iff]
    exact ⟨h, p.isLt, by
      rw [carSpots_one, Finset.disjoint_singleton_left]
      exact notMem_of_firstAvailableSpot_eq_some h⟩

private lemma firstAvailableSpot_cast {m n : ℕ} (hmn : m = n) (occ : Finset (Fin m))
    (pref : Fin m) :
    (firstAvailableSpot occ pref).map (Fin.cast hmn) =
      firstAvailableSpot (occ.map (Fin.castOrderIso hmn).toEquiv.toEmbedding)
        (Fin.cast hmn pref) := by
  subst hmn
  simp

private lemma parkingSeqOutcome_constOne_aux {n : ℕ}
    (x : Fin n → Fin (∑ _ : Fin n, 1)) :
    ∀ t : ℕ, ∀ ht : t < n,
      (parkingSeqOutcome (fun _ : Fin n ↦ 1) x ⟨t, ht⟩).map (Fin.cast (by simp)) =
        classicalOutcome (castUnitPref x) ⟨t, ht⟩ := by
  have hsum : (∑ _ : Fin n, 1) = n := by simp
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro ht
    let i : Fin n := ⟨t, ht⟩
    have hocc :
        classicalOccupiedBefore (castUnitPref x) i =
          (parkingSeqOccupiedBefore (fun _ : Fin n ↦ 1) x i).map
            (Fin.castOrderIso hsum).toEquiv.toEmbedding := by
      ext p
      simp only [mem_classicalOccupiedBefore, Finset.mem_map, mem_parkingSeqOccupiedBefore,
        RelIso.coe_fn_toEquiv, Function.Embedding.coeFn_mk, Fin.castOrderIso_apply]
      constructor
      · rintro ⟨k, hkt, hkp⟩
        have hih := ih k.val hkt k.isLt
        rw [← hih] at hkp
        obtain ⟨q, hkq, rfl⟩ := Option.map_eq_some_iff.mp hkp
        exact ⟨q, ⟨k, hkt, q, hkq, mem_carSpots_self Nat.zero_lt_one⟩, rfl⟩
      · rintro ⟨s, ⟨k, hkt, q, hkq, hsq⟩, rfl⟩
        rw [carSpots_one, Finset.mem_singleton] at hsq
        subst hsq
        have hih := ih k.val hkt k.isLt
        refine ⟨k, hkt, ?_⟩
        rw [← hih, hkq, Option.map_some]
    rw [parkingSeqOutcome_def, parkingSeqSpot?_one, classicalOutcome_eq_firstAvailableSpot, hocc]
    have hfas := firstAvailableSpot_cast hsum
      (parkingSeqOccupiedBefore (fun _ : Fin n ↦ 1) x i) (x i)
    simpa [castUnitPref_apply] using hfas

private lemma parkingSeqOutcome_constOne {n : ℕ}
    (x : Fin n → Fin (∑ _ : Fin n, 1)) (i : Fin n) :
    (parkingSeqOutcome (fun _ : Fin n ↦ 1) x i).map (Fin.cast (by simp)) =
      classicalOutcome (castUnitPref x) i :=
  parkingSeqOutcome_constOne_aux x i.val i.isLt

/-- For unit car lengths `y = fun _ ↦ 1`, `x` is a parking sequence if and only if
`castUnitPref x` is a classical parking function. -/
theorem isParkingSequence_constOne_iff {n : ℕ} (x : Fin n → Fin (∑ _ : Fin n, 1)) :
    IsParkingSequence (fun _ : Fin n ↦ 1) x ↔ IsParkingFunction (castUnitPref x) := by
  rw [isParkingSequence_iff, ← forall_classicalOutcome_isSome_iff_isParkingFunction]
  simp only [Nat.zero_lt_one, implies_true, true_and]
  refine forall_congr' fun i ↦ ?_
  rw [← parkingSeqOutcome_constOne x i, Option.isSome_map]

/-- For unit car lengths `y = fun _ ↦ 1`, the inverse of the spatial order permutation
`parkingSeqOrderPerm hx` equals the classical outcome permutation
`parkingOutcomePerm (castUnitPref x) hx'`. -/
theorem parkingSeqOrderPerm_constOne_symm {n : ℕ} {x : Fin n → Fin (∑ _ : Fin n, 1)}
    (hx : IsParkingSequence (fun _ : Fin n ↦ 1) x) :
    (parkingSeqOrderPerm hx).symm =
      parkingOutcomePerm (castUnitPref x) ((isParkingSequence_constOne_iff x).mp hx) := by
  let hx' : IsParkingFunction (castUnitPref x) := (isParkingSequence_constOne_iff x).mp hx
  let π : Equiv.Perm (Fin n) := parkingOutcomePerm (castUnitPref x) hx'
  suffices h : parkingSeqOrderPerm hx = π.symm by
    rw [h, Equiv.symm_symm]
  refine (parkingSeqOrderPerm_eq_iff hx π.symm).mpr fun j ↦ ?_
  have hco := classicalOutcome_parkingOutcomePerm_symm (castUnitPref x) hx' j
  have hout := parkingSeqOutcome_constOne x (π.symm j)
  rw [hco] at hout
  cases hps : parkingSeqOutcome (fun _ : Fin n ↦ 1) x (π.symm j) with
  | none =>
    simp [hps] at hout
  | some p =>
    rw [hps, Option.map_some, Option.some.injEq] at hout
    have hpval : p.val = j.val := congrArg Fin.val hout
    simp [hpval, Fin.card_Iio]

/-- Positive witness on `Fin 3` with car lengths `y = ![1, 2, 1]`: `(2, 0, 1)` is a parking
sequence. -/
theorem isParkingSequence_witness_fin3 :
    IsParkingSequence (![1, 2, 1] : Fin 3 → ℕ)
      ![⟨2, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩] := by
  decide

/-- Membership witness in `parkingSequences ![1, 2, 1]` for `(2, 0, 1)`. -/
theorem mem_parkingSequences_witness_fin3 :
    (![⟨2, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩] :
        Fin 3 → Fin (∑ i : Fin 3, ![1, 2, 1] i)) ∈
      parkingSequences (![1, 2, 1] : Fin 3 → ℕ) :=
  mem_parkingSequences.mpr isParkingSequence_witness_fin3

/-- Exact outcome spots for `y = ![1, 2, 1]` and preference tuple `(2, 0, 1)`:
`![some 2, some 0, some 3]`. -/
theorem parkingSeqOutcome_witness_fin3 :
    parkingSeqOutcome (![1, 2, 1] : Fin 3 → ℕ)
        ![⟨2, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩] =
      ![some ⟨2, by decide⟩, some ⟨0, by decide⟩, some ⟨3, by decide⟩] := by
  funext i
  fin_cases i <;> decide

/-- Left-to-right spatial order permutation for `y = ![1, 2, 1]` and `(2, 0, 1)`: `![1, 0, 2]`. -/
theorem parkingSeqOrderPerm_witness_fin3 :
    (fun j : Fin 3 ↦ parkingSeqOrderPerm isParkingSequence_witness_fin3 j) = ![1, 0, 2] := by
  have hperm :
      parkingSeqOrderPerm isParkingSequence_witness_fin3 = Equiv.swap 0 1 := by
    refine (parkingSeqOrderPerm_eq_iff isParkingSequence_witness_fin3 (Equiv.swap 0 1)).mpr ?_
    intro j
    fin_cases j <;> decide
  funext j
  rw [hperm]
  fin_cases j <;> decide

/-- Collision non-witness on `Fin 3` with car lengths `y = ![1, 2, 1]`: `(1, 0, 0)` fails
because car `0` takes spot `1`, causing car `1` (length `2` at spot `0`) to collide. -/
theorem not_isParkingSequence_collision_fin3 :
    ¬ IsParkingSequence (![1, 2, 1] : Fin 3 → ℕ)
      ![⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩] := by
  decide

/-- Non-membership witness in `parkingSequences ![1, 2, 1]` for `(1, 0, 0)`. -/
theorem notMem_parkingSequences_collision_fin3 :
    (![⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩] :
        Fin 3 → Fin (∑ i : Fin 3, ![1, 2, 1] i)) ∉
      parkingSequences (![1, 2, 1] : Fin 3 → ℕ) :=
  fun h ↦ not_isParkingSequence_collision_fin3 (mem_parkingSequences.mp h)

/-- Exact outcome on `Fin 3` for the collision tuple `(1, 0, 0)` with `y = ![1, 2, 1]`:
car `0` parks at `1`, car `1` fails (`none`) by collision, and car `2` subsequently takes `0`. -/
theorem parkingSeqOutcome_collision_fin3 :
    parkingSeqOutcome (![1, 2, 1] : Fin 3 → ℕ)
        ![⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩] =
      ![some ⟨1, by decide⟩, none, some ⟨0, by decide⟩] := by
  funext i
  fin_cases i <;> decide

end UnitLength

end Combinatorics
