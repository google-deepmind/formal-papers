module

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Finsupp.Multiset

import TauCeti.Combinatorics.Enumerative.Partition.Basic
import TauCeti.Combinatorics.Enumerative.Partition.Small

/-!
# Partitions with Designated Summands

Enumerative foundations of partitions with designated summands (`PD(n)`), partitions into odd
parts with designated summands (`PDO(n)`), and `ℓ`-regular partitions with designated summands
(`PD_ℓ(n)`) directly on Mathlib's canonical `Nat.Partition n`.

A partition with designated summands of `n` is modeled as a pair `(p, d)` where
`p : Nat.Partition n` and `d : ℕ →₀ ℕ` selects, for each distinct part size `a ∈ p.parts`, a
designated occurrence index `1 ≤ d a ≤ p.parts.count a` (and takes value `0` outside `p.parts`).
Consequently, the fiber over each underlying partition `p` has cardinality
`∏ a ∈ p.parts.toFinset, p.parts.count a`.

## Main declarations

- `Nat.Partition.IsDesignatedPartition`, `Nat.Partition.designatedChoiceEmb`,
  `Nat.Partition.designatedChoices`, `Nat.Partition.designatedPartitions`,
  `Nat.Partition.designatedPartitionCount`, `Nat.Partition.filter_designatedPartitions_fst`,
  `Nat.Partition.card_filter_designatedPartitions_fst`,
  `Nat.Partition.designatedPartitionCount_eq_sum_prod_count`,
  `Nat.Partition.designatedPartitionCount_eq_sum_toFinsupp_prod`,
  `Nat.Partition.designatedPartitionCount_pos`,
  `Nat.Partition.max_one_le_designatedPartitionCount`:
  core specification, finite choice space, fiberwise multiplicity-product formulas, and lower
  bounds for `PD(n)`.
- `Nat.Partition.IsOddDesignatedPartition`, `Nat.Partition.oddDesignatedPartitions`,
  `Nat.Partition.oddDesignatedPartitionCount`,
  `Nat.Partition.oddDesignatedPartitionCount_eq_sum_odds_prod_count`,
  `Nat.Partition.oddDesignatedPartitionCount_eq_sum_toFinsupp_prod`,
  `Nat.Partition.oddDesignatedPartitionCount_le_designatedPartitionCount`,
  `Nat.Partition.oddDesignatedPartitionCount_pos`,
  `Nat.Partition.max_one_le_oddDesignatedPartitionCount`:
  odd-part designated partitions `PDO(n)`.
- `Nat.Partition.IsRegularDesignatedPartition`, `Nat.Partition.regularDesignatedPartitions`,
  `Nat.Partition.regularDesignatedPartitionCount`,
  `Nat.Partition.regularDesignatedPartitionCount_eq_sum_prod_count`,
  `Nat.Partition.regularDesignatedPartitionCount_eq_sum_toFinsupp_prod`,
  `Nat.Partition.isRegularDesignatedPartition_two_iff`,
  `Nat.Partition.regularDesignatedPartitions_two`,
  `Nat.Partition.regularDesignatedPartitionCount_two`,
  `Nat.Partition.regularDesignatedPartitionCount_zero_right`,
  `Nat.Partition.regularDesignatedPartitionCount_zero_left`,
  `Nat.Partition.regularDesignatedPartitionCount_one_left`,
  `Nat.Partition.regularDesignatedPartitionCount_le_designatedPartitionCount`:
  `ℓ`-regular designated partitions `PD_ℓ(n)` and specialization `PD_2(n) = PDO(n)`.
- `Nat.Partition.designatedPartitionCount_zero`, `Nat.Partition.designatedPartitionCount_one`,
  `Nat.Partition.designatedPartitionCount_two`, `Nat.Partition.designatedPartitionCount_three`,
  `Nat.Partition.designatedPartitionCount_four`,
  `Nat.Partition.oddDesignatedPartitionCount_zero`,
  `Nat.Partition.oddDesignatedPartitionCount_one`,
  `Nat.Partition.oddDesignatedPartitionCount_two`,
  `Nat.Partition.oddDesignatedPartitionCount_three`,
  `Nat.Partition.oddDesignatedPartitionCount_four`,
  `Nat.Partition.oddDesignatedPartitionCount_eight`,
  `Nat.Partition.oddDesignatedPartitionCount_four_lt_designatedPartitionCount_four`,
  `Nat.Partition.exists_isDesignatedPartition_and_not_odd_four`,
  `Nat.Partition.exists_isDesignatedPartition_and_not_four`,
  `Nat.Partition.exists_isRegularDesignatedPartition_and_not_four`:
  small exact evaluations and separation witnesses.

## References

* Shane Chern, James A. Sellers, *An infinite family of internal congruences modulo powers of 2
  for partitions into odd parts with designated summands*, arXiv:2308.04348 (2023) (source
  licensed under CC BY 4.0).
-/

public section

namespace Nat.Partition

/-! ### Private Multiset, Finsupp, and Sorted-List Helpers -/

private def ofList (n : ℕ) (l : List ℕ) (hl : ∀ a ∈ l, 0 < a) (hs : l.sum = n) :
    Nat.Partition n where
  parts := l
  parts_pos ha := hl _ (Multiset.mem_coe.mp ha)
  parts_sum := (Multiset.sum_coe l).trans hs

private theorem ofList_mem_odds {n : ℕ} {l : List ℕ} (hl : ∀ a ∈ l, 0 < a) (hs : l.sum = n)
    (ho : ∀ a ∈ l, ¬ Even a) : ofList n l hl hs ∈ odds n := by
  rw [odds, restricted, Finset.mem_filter]
  exact ⟨Finset.mem_univ _, fun a ha ↦ ho a (Multiset.mem_coe.mp ha)⟩

private theorem sort_coe_of_pairwise {l : List ℕ} (h : l.Pairwise (· ≥ ·)) :
    (l : Multiset ℕ).sort (· ≥ ·) = l :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ by omega)
    (Multiset.pairwise_sort _ _) h (Multiset.coe_eq_coe.mp (Multiset.sort_eq (l : Multiset ℕ) _))

private theorem exists_odds_sort_eq {n : ℕ} (l : List ℕ)
    (hl : ∀ a ∈ l, 0 < a) (hs : l.sum = n) (hpw : l.Pairwise (· ≥ ·))
    (ho : ∀ a ∈ l, ¬ Even a) :
    ∃ p ∈ odds n, p.parts.sort (· ≥ ·) = l :=
  ⟨ofList n l hl hs, ofList_mem_odds hl hs ho, sort_coe_of_pairwise hpw⟩

private theorem prod_count_eq_prod_sort {n : ℕ} (p : Nat.Partition n) :
    ∏ a ∈ p.parts.toFinset, p.parts.count a =
      ∏ a ∈ (p.parts.sort (· ≥ ·)).toFinset, (p.parts.sort (· ≥ ·)).count a := by
  have hfin : p.parts.toFinset = (p.parts.sort (· ≥ ·)).toFinset := by
    ext a
    simp [Multiset.mem_sort]
  rw [hfin]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  have hcoe : (p.parts.sort (· ≥ ·) : Multiset ℕ) = p.parts := Multiset.sort_eq p.parts (· ≥ ·)
  conv_lhs => rw [← hcoe]
  rw [Multiset.coe_count]

private theorem sum_prod_count_eq_sum_image_sort {n : ℕ} (s : Finset (Nat.Partition n)) :
    ∑ p ∈ s, ∏ a ∈ p.parts.toFinset, p.parts.count a =
      ∑ w ∈ s.image (fun p ↦ p.parts.sort (· ≥ ·)), ∏ a ∈ w.toFinset, w.count a := by
  rw [Finset.sum_image fun _ _ _ _ h ↦ sort_parts_injective h]
  exact Finset.sum_congr rfl fun p _ ↦ prod_count_eq_prod_sort p

private theorem ones_mem_odds (n : ℕ) : TauCeti.Nat.Partition.ones n ∈ odds n := by
  simp only [odds, restricted, Finset.mem_filter, Finset.mem_univ, true_and,
    TauCeti.Nat.Partition.ones_parts, Multiset.mem_replicate]
  rintro a ⟨_, rfl⟩
  decide

private theorem prod_count_ones {n : ℕ} (hn : 1 ≤ n) :
    ∏ a ∈ (TauCeti.Nat.Partition.ones n).parts.toFinset,
      (TauCeti.Nat.Partition.ones n).parts.count a = n := by
  have hne : n ≠ 0 := by omega
  have hfin : (TauCeti.Nat.Partition.ones n).parts.toFinset = {1} := by
    rw [TauCeti.Nat.Partition.ones_parts]
    ext a
    simp [hne]
  rw [hfin, Finset.prod_singleton, TauCeti.Nat.Partition.ones_parts, Multiset.count_replicate]
  simp

private theorem sum_restricted_prod_count_eq_sum_toFinsupp_prod (n : ℕ)
    (P : ℕ → Prop) [DecidablePred P] :
    ∑ p ∈ restricted n P, ∏ a ∈ p.parts.toFinset, p.parts.count a =
      ∑ p : Nat.Partition n, p.parts.toFinsupp.prod (fun i c ↦ if P i then c else 0) := by
  rw [restricted, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finsupp.prod, Multiset.toFinsupp_support]
  simp_rw [Multiset.toFinsupp_apply]
  split_ifs with hp
  · refine Finset.prod_congr rfl fun a ha ↦ ?_
    simp [hp a (Multiset.mem_toFinset.mp ha)]
  · push Not at hp
    obtain ⟨a, ha, hna⟩ := hp
    symm
    refine Finset.prod_eq_zero (Multiset.mem_toFinset.mpr ha) ?_
    simp [hna]

/-! ### Partitions with Designated Summands (`PD(n)`) -/

/-- A pair `(p, d)` is a partition of `n` with designated summands if `d : ℕ →₀ ℕ` assigns to
each distinct part `a ∈ p.parts` a designated occurrence index `1 ≤ d a ≤ p.parts.count a` (and `0`
outside `p.parts`). -/
@[expose] def IsDesignatedPartition {n : ℕ} (p : Nat.Partition n) (d : ℕ →₀ ℕ) : Prop :=
  d.support = p.parts.toFinset ∧ ∀ a, d a ≤ p.parts.count a

theorem IsDesignatedPartition_def {n : ℕ} (p : Nat.Partition n) (d : ℕ →₀ ℕ) :
    IsDesignatedPartition p d ↔ d.support = p.parts.toFinset ∧ ∀ a, d a ≤ p.parts.count a :=
  Iff.rfl

@[simp, grind =]
theorem isDesignatedPartition_iff {n : ℕ} {p : Nat.Partition n} {d : ℕ →₀ ℕ} :
    IsDesignatedPartition p d ↔ d.support = p.parts.toFinset ∧ ∀ a, d a ≤ p.parts.count a :=
  Iff.rfl

/-- Decidability of `Nat.Partition.IsDesignatedPartition`. -/
instance instDecidableIsDesignatedPartition {n : ℕ} (p : Nat.Partition n) (d : ℕ →₀ ℕ) :
    Decidable (IsDesignatedPartition p d) :=
  decidable_of_iff
    (d.support = p.parts.toFinset ∧ ∀ a ∈ d.support, d a ≤ p.parts.count a) <| by
    rw [isDesignatedPartition_iff]
    refine and_congr_right fun _ ↦ ⟨fun h a ↦ ?_, fun h a _ ↦ h a⟩
    by_cases ha : a ∈ d.support
    · exact h a ha
    · rw [Finsupp.notMem_support_iff.mp ha]
      exact Nat.zero_le _

/-- Every part `a ∈ p.parts` receives a positive designation index `1 ≤ d a`. -/
theorem IsDesignatedPartition.one_le {n : ℕ} {p : Nat.Partition n} {d : ℕ →₀ ℕ} {a : ℕ}
    (h : IsDesignatedPartition p d) (ha : a ∈ p.parts) : 1 ≤ d a := by
  have hsupp : a ∈ d.support := h.1 ▸ Multiset.mem_toFinset.mpr ha
  exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hsupp)

/-- Every designation index satisfies `d a ≤ p.parts.count a`. -/
theorem IsDesignatedPartition.le_count {n : ℕ} {p : Nat.Partition n} {d : ℕ →₀ ℕ}
    (h : IsDesignatedPartition p d) (a : ℕ) : d a ≤ p.parts.count a :=
  h.2 a

/-- Non-occurring values `a ∉ p.parts` have designation index `d a = 0`. -/
theorem IsDesignatedPartition.apply_eq_zero_of_notMem {n : ℕ} {p : Nat.Partition n} {d : ℕ →₀ ℕ}
    {a : ℕ} (h : IsDesignatedPartition p d) (ha : a ∉ p.parts) : d a = 0 := by
  have hnot : a ∉ d.support := by
    rw [h.1, Multiset.mem_toFinset]
    exact ha
  exact Finsupp.notMem_support_iff.mp hnot

/-- Elementwise characterization of `IsDesignatedPartition p d` in terms of
`1 ≤ d a ≤ p.parts.count a` on `p.parts` and vanishing outside `p.parts`. -/
theorem isDesignatedPartition_iff_forall {n : ℕ} {p : Nat.Partition n} {d : ℕ →₀ ℕ} :
    IsDesignatedPartition p d ↔
      ∀ a, (a ∈ p.parts → 1 ≤ d a ∧ d a ≤ p.parts.count a) ∧ (a ∉ p.parts → d a = 0) := by
  constructor
  · intro h a
    exact ⟨fun ha ↦ ⟨h.one_le ha, h.2 a⟩, fun ha ↦ h.apply_eq_zero_of_notMem ha⟩
  · intro h
    refine ⟨?_, fun a ↦ ?_⟩
    · ext a
      rw [Finsupp.mem_support_iff, Multiset.mem_toFinset]
      exact ⟨fun hne ↦ by_contra fun hnot ↦ hne ((h a).2 hnot),
        fun ha ↦ Nat.ne_of_gt ((h a).1 ha).1⟩
    · by_cases ha : a ∈ p.parts
      · exact ((h a).1 ha).2
      · rw [(h a).2 ha]
        exact Nat.zero_le _

/-- Injectively embeds partial choice functions on `p.parts.toFinset` into `ℕ →₀ ℕ`. -/
@[expose] noncomputable def designatedChoiceEmb {n : ℕ} (p : Nat.Partition n) :
    (∀ a ∈ p.parts.toFinset, ℕ) ↪ (ℕ →₀ ℕ) where
  toFun f := Finsupp.onFinset p.parts.toFinset
    (fun a ↦ if ha : a ∈ p.parts.toFinset then f a ha else 0)
    (fun _ ha ↦ by_contra fun hnot ↦ by simp [hnot] at ha)
  inj' _ _ h := funext fun a ↦ funext fun ha ↦ by
    have hfa := DFunLike.congr_fun h a
    simp only [Finsupp.onFinset_apply] at hfa
    split_ifs at hfa
    exact hfa

@[simp]
theorem designatedChoiceEmb_apply {n : ℕ} (p : Nat.Partition n)
    (f : ∀ a ∈ p.parts.toFinset, ℕ) (a : ℕ) :
    designatedChoiceEmb p f a = if ha : a ∈ p.parts.toFinset then f a ha else 0 :=
  rfl

/-- The finite set of all valid designation functions `d : ℕ →₀ ℕ` above a fixed partition `p`. -/
@[expose] noncomputable def designatedChoices {n : ℕ} (p : Nat.Partition n) : Finset (ℕ →₀ ℕ) :=
  (p.parts.toFinset.pi (fun a ↦ Finset.Icc 1 (p.parts.count a))).map (designatedChoiceEmb p)

theorem designatedChoices_def {n : ℕ} (p : Nat.Partition n) :
    designatedChoices p =
      (p.parts.toFinset.pi (fun a ↦ Finset.Icc 1 (p.parts.count a))).map
        (designatedChoiceEmb p) :=
  rfl

@[simp, grind =]
theorem mem_designatedChoices {n : ℕ} {p : Nat.Partition n} {d : ℕ →₀ ℕ} :
    d ∈ designatedChoices p ↔ IsDesignatedPartition p d := by
  rw [designatedChoices_def, Finset.mem_map]
  constructor
  · rintro ⟨f, hf, rfl⟩
    rw [Finset.mem_pi] at hf
    rw [isDesignatedPartition_iff_forall]
    intro a
    rw [designatedChoiceEmb_apply]
    constructor
    · intro ha
      have ha' : a ∈ p.parts.toFinset := Multiset.mem_toFinset.mpr ha
      split_ifs
      exact Finset.mem_Icc.mp (hf a ha')
    · intro ha
      have ha' : a ∉ p.parts.toFinset := mt Multiset.mem_toFinset.mp ha
      split_ifs
      rfl
  · intro hd
    refine ⟨fun a _ ↦ d a, Finset.mem_pi.mpr fun a ha ↦ Finset.mem_Icc.mpr ?_, ?_⟩
    · exact ⟨hd.one_le (Multiset.mem_toFinset.mp ha), hd.2 a⟩
    · ext a
      rw [designatedChoiceEmb_apply]
      split_ifs with ha
      · rfl
      · exact (hd.apply_eq_zero_of_notMem (mt Multiset.mem_toFinset.mpr ha)).symm

@[simp, grind =]
theorem card_designatedChoices {n : ℕ} (p : Nat.Partition n) :
    (designatedChoices p).card = ∏ a ∈ p.parts.toFinset, p.parts.count a := by
  rw [designatedChoices_def, Finset.card_map]
  change (p.parts.toFinset.pi (fun a ↦ Finset.Icc 1 (p.parts.count a))).val.card = _
  rw [Finset.pi_val, Multiset.card_pi, Finset.prod_eq_multiset_prod]
  congr 1
  refine Multiset.map_congr rfl fun a _ ↦ ?_
  change (Finset.Icc 1 (p.parts.count a)).card = p.parts.count a
  rw [Nat.card_Icc, Nat.add_sub_cancel]

/-- The finite set of all partitions of `n` with designated summands. -/
@[expose] noncomputable def designatedPartitions (n : ℕ) :
    Finset (Nat.Partition n × (ℕ →₀ ℕ)) :=
  ((Finset.univ : Finset (Nat.Partition n)).sigma fun p ↦ designatedChoices p).map
    ⟨fun x ↦ (x.1, x.2), fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; rfl⟩

theorem designatedPartitions_def (n : ℕ) :
    designatedPartitions n =
      ((Finset.univ : Finset (Nat.Partition n)).sigma fun p ↦ designatedChoices p).map
        ⟨fun x ↦ (x.1, x.2), fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; rfl⟩ :=
  rfl

@[simp, grind =]
theorem mem_designatedPartitions {n : ℕ} {x : Nat.Partition n × (ℕ →₀ ℕ)} :
    x ∈ designatedPartitions n ↔ IsDesignatedPartition x.1 x.2 := by
  rw [designatedPartitions_def, Finset.mem_map]
  constructor
  · rintro ⟨⟨p, d⟩, hmem, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, mem_designatedChoices] at hmem
    exact hmem
  · intro hx
    exact ⟨⟨x.1, x.2⟩, by simpa [Finset.mem_sigma, mem_designatedChoices] using hx, rfl⟩

/-- The counting function `PD(n)` of partitions of `n` with designated summands. -/
@[expose] noncomputable def designatedPartitionCount (n : ℕ) : ℕ :=
  (designatedPartitions n).card

theorem designatedPartitionCount_def (n : ℕ) :
    designatedPartitionCount n = (designatedPartitions n).card :=
  rfl

/-! ### Fiber and Multiplicity-Product Formulas -/

private theorem filter_designatedPartitions_fst_mem {n : ℕ} (s : Finset (Nat.Partition n)) :
    (designatedPartitions n).filter (fun x ↦ x.1 ∈ s) =
      (s.sigma fun p ↦ designatedChoices p).map
        ⟨fun x ↦ (x.1, x.2), fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; rfl⟩ := by
  ext ⟨p, d⟩
  simp only [Finset.mem_filter, mem_designatedPartitions, Finset.mem_map, Finset.mem_sigma,
    mem_designatedChoices]
  constructor
  · rintro ⟨hd, hp⟩
    exact ⟨⟨p, d⟩, ⟨hp, hd⟩, rfl⟩
  · rintro ⟨⟨q, e⟩, ⟨hq, he⟩, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact ⟨he, hq⟩

private theorem card_filter_designatedPartitions_fst_mem {n : ℕ} (s : Finset (Nat.Partition n)) :
    ((designatedPartitions n).filter (fun x ↦ x.1 ∈ s)).card =
      ∑ p ∈ s, ∏ a ∈ p.parts.toFinset, p.parts.count a := by
  rw [filter_designatedPartitions_fst_mem, Finset.card_map, Finset.card_sigma]
  exact Finset.sum_congr rfl fun p _ ↦ card_designatedChoices p

/-- Exact description of the fiber above `p : Nat.Partition n` inside `designatedPartitions n`. -/
theorem filter_designatedPartitions_fst {n : ℕ} (p : Nat.Partition n) :
    (designatedPartitions n).filter (fun x ↦ x.1 = p) =
      (designatedChoices p).map
        ⟨Prod.mk p, fun _ _ h ↦ (Prod.mk.inj h).2⟩ := by
  ext ⟨q, d⟩
  simp only [Finset.mem_filter, mem_designatedPartitions, Finset.mem_map, mem_designatedChoices]
  constructor
  · rintro ⟨hd, rfl⟩
    exact ⟨d, hd, rfl⟩
  · rintro ⟨d', hd', h⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact ⟨hd', rfl⟩

/-- The fiber of `designatedPartitions n` over a fixed partition `p : Nat.Partition n` has
cardinality `∏ a ∈ p.parts.toFinset, p.parts.count a`. -/
theorem card_filter_designatedPartitions_fst {n : ℕ} (p : Nat.Partition n) :
    ((designatedPartitions n).filter (fun x ↦ x.1 = p)).card =
      ∏ a ∈ p.parts.toFinset, p.parts.count a := by
  rw [filter_designatedPartitions_fst, Finset.card_map, card_designatedChoices]

/-- Multiplicity-product formula expressing `PD(n)` as the sum over all `p : Nat.Partition n` of
`∏ a ∈ p.parts.toFinset, p.parts.count a`. -/
theorem designatedPartitionCount_eq_sum_prod_count (n : ℕ) :
    designatedPartitionCount n =
      ∑ p : Nat.Partition n, ∏ a ∈ p.parts.toFinset, p.parts.count a := by
  rw [designatedPartitionCount_def, designatedPartitions_def, Finset.card_map, Finset.card_sigma]
  exact Finset.sum_congr rfl fun p _ ↦ card_designatedChoices p

/-- Finsupp-product formula expressing `PD(n)` as
`∑ p : Nat.Partition n, p.parts.toFinsupp.prod (fun _ c ↦ c)`. -/
theorem designatedPartitionCount_eq_sum_toFinsupp_prod (n : ℕ) :
    designatedPartitionCount n =
      ∑ p : Nat.Partition n, p.parts.toFinsupp.prod (fun _ c ↦ c) := by
  rw [designatedPartitionCount_eq_sum_prod_count]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finsupp.prod, Multiset.toFinsupp_support]
  simp_rw [Multiset.toFinsupp_apply]

/-- Lower bound `max 1 n ≤ designatedPartitionCount n` for all `n : ℕ`. -/
theorem max_one_le_designatedPartitionCount (n : ℕ) :
    max 1 n ≤ designatedPartitionCount n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [designatedPartitionCount_eq_sum_prod_count]
    simp
  · have hle : n ≤ designatedPartitionCount n := by
      rw [designatedPartitionCount_eq_sum_prod_count]
      calc
        n = ∏ a ∈ (TauCeti.Nat.Partition.ones n).parts.toFinset,
              (TauCeti.Nat.Partition.ones n).parts.count a := (prod_count_ones hn).symm
        _ ≤ ∑ p : Nat.Partition n, ∏ a ∈ p.parts.toFinset, p.parts.count a :=
          Finset.single_le_sum
            (f := fun p : Nat.Partition n ↦ ∏ a ∈ p.parts.toFinset, p.parts.count a)
            (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_univ (TauCeti.Nat.Partition.ones n))
    omega

/-- Positivity of `designatedPartitionCount n` for every `n : ℕ`. -/
theorem designatedPartitionCount_pos (n : ℕ) : 0 < designatedPartitionCount n :=
  Nat.lt_of_lt_of_le (by omega) (max_one_le_designatedPartitionCount n)

/-! ### Odd-Part (`PDO(n)`) and `ℓ`-Regular (`PD_ℓ(n)`) Designated Partitions -/

/-- A pair `(p, d)` is a partition of `n` into odd parts with designated summands if `p ∈ odds n`
and `IsDesignatedPartition p d`. -/
@[expose] def IsOddDesignatedPartition {n : ℕ} (p : Nat.Partition n) (d : ℕ →₀ ℕ) : Prop :=
  p ∈ odds n ∧ IsDesignatedPartition p d

theorem IsOddDesignatedPartition_def {n : ℕ} (p : Nat.Partition n) (d : ℕ →₀ ℕ) :
    IsOddDesignatedPartition p d ↔ p ∈ odds n ∧ IsDesignatedPartition p d :=
  Iff.rfl

@[simp, grind =]
theorem isOddDesignatedPartition_iff {n : ℕ} {p : Nat.Partition n} {d : ℕ →₀ ℕ} :
    IsOddDesignatedPartition p d ↔ p ∈ odds n ∧ IsDesignatedPartition p d :=
  Iff.rfl

/-- Decidability of `Nat.Partition.IsOddDesignatedPartition`. -/
instance instDecidableIsOddDesignatedPartition {n : ℕ} (p : Nat.Partition n) (d : ℕ →₀ ℕ) :
    Decidable (IsOddDesignatedPartition p d) :=
  inferInstanceAs (Decidable (p ∈ odds n ∧ IsDesignatedPartition p d))

/-- The finite set of all partitions of `n` into odd parts with designated summands. -/
@[expose] noncomputable def oddDesignatedPartitions (n : ℕ) :
    Finset (Nat.Partition n × (ℕ →₀ ℕ)) :=
  (designatedPartitions n).filter (fun x ↦ x.1 ∈ odds n)

theorem oddDesignatedPartitions_def (n : ℕ) :
    oddDesignatedPartitions n = (designatedPartitions n).filter (fun x ↦ x.1 ∈ odds n) :=
  rfl

@[simp, grind =]
theorem mem_oddDesignatedPartitions {n : ℕ} {x : Nat.Partition n × (ℕ →₀ ℕ)} :
    x ∈ oddDesignatedPartitions n ↔ IsOddDesignatedPartition x.1 x.2 := by
  rw [oddDesignatedPartitions_def, Finset.mem_filter, mem_designatedPartitions,
    isOddDesignatedPartition_iff, and_comm]

/-- The counting function `PDO(n)` of partitions of `n` into odd parts with designated summands. -/
@[expose] noncomputable def oddDesignatedPartitionCount (n : ℕ) : ℕ :=
  (oddDesignatedPartitions n).card

theorem oddDesignatedPartitionCount_def (n : ℕ) :
    oddDesignatedPartitionCount n = (oddDesignatedPartitions n).card :=
  rfl

/-- Multiplicity-product formula expressing `PDO(n)` as the sum over `p ∈ odds n` of
`∏ a ∈ p.parts.toFinset, p.parts.count a`. -/
theorem oddDesignatedPartitionCount_eq_sum_odds_prod_count (n : ℕ) :
    oddDesignatedPartitionCount n =
      ∑ p ∈ odds n, ∏ a ∈ p.parts.toFinset, p.parts.count a := by
  rw [oddDesignatedPartitionCount_def, oddDesignatedPartitions_def,
    card_filter_designatedPartitions_fst_mem]

/-- Finsupp-product formula expressing `PDO(n)` as
`∑ p : Nat.Partition n, p.parts.toFinsupp.prod (fun i c ↦ if ¬ Even i then c else 0)`. -/
theorem oddDesignatedPartitionCount_eq_sum_toFinsupp_prod (n : ℕ) :
    oddDesignatedPartitionCount n =
      ∑ p : Nat.Partition n, p.parts.toFinsupp.prod (fun i c ↦ if ¬ Even i then c else 0) := by
  rw [oddDesignatedPartitionCount_eq_sum_odds_prod_count, odds]
  exact sum_restricted_prod_count_eq_sum_toFinsupp_prod n (¬ Even ·)

/-- A pair `(p, d)` is an `ℓ`-regular partition of `n` with designated summands if no part of `p`
is divisible by `ℓ` and `IsDesignatedPartition p d`. -/
@[expose] def IsRegularDesignatedPartition (ℓ : ℕ) {n : ℕ} (p : Nat.Partition n)
    (d : ℕ →₀ ℕ) : Prop :=
  (∀ a ∈ p.parts, ¬ ℓ ∣ a) ∧ IsDesignatedPartition p d

theorem IsRegularDesignatedPartition_def (ℓ : ℕ) {n : ℕ} (p : Nat.Partition n) (d : ℕ →₀ ℕ) :
    IsRegularDesignatedPartition ℓ p d ↔
      (∀ a ∈ p.parts, ¬ ℓ ∣ a) ∧ IsDesignatedPartition p d :=
  Iff.rfl

@[simp, grind =]
theorem isRegularDesignatedPartition_iff {ℓ n : ℕ} {p : Nat.Partition n} {d : ℕ →₀ ℕ} :
    IsRegularDesignatedPartition ℓ p d ↔
      (∀ a ∈ p.parts, ¬ ℓ ∣ a) ∧ IsDesignatedPartition p d :=
  Iff.rfl

/-- Decidability of `Nat.Partition.IsRegularDesignatedPartition`. -/
instance instDecidableIsRegularDesignatedPartition (ℓ : ℕ) {n : ℕ} (p : Nat.Partition n)
    (d : ℕ →₀ ℕ) : Decidable (IsRegularDesignatedPartition ℓ p d) :=
  inferInstanceAs (Decidable ((∀ a ∈ p.parts, ¬ ℓ ∣ a) ∧ IsDesignatedPartition p d))

/-- The finite set of all `ℓ`-regular partitions of `n` with designated summands. -/
@[expose] noncomputable def regularDesignatedPartitions (ℓ n : ℕ) :
    Finset (Nat.Partition n × (ℕ →₀ ℕ)) :=
  (designatedPartitions n).filter (fun x ↦ x.1 ∈ restricted n (fun a ↦ ¬ ℓ ∣ a))

theorem regularDesignatedPartitions_def (ℓ n : ℕ) :
    regularDesignatedPartitions ℓ n =
      (designatedPartitions n).filter (fun x ↦ x.1 ∈ restricted n (fun a ↦ ¬ ℓ ∣ a)) :=
  rfl

@[simp, grind =]
theorem mem_regularDesignatedPartitions {ℓ n : ℕ} {x : Nat.Partition n × (ℕ →₀ ℕ)} :
    x ∈ regularDesignatedPartitions ℓ n ↔ IsRegularDesignatedPartition ℓ x.1 x.2 := by
  rw [regularDesignatedPartitions_def, Finset.mem_filter, mem_designatedPartitions,
    isRegularDesignatedPartition_iff, and_comm]
  simp [restricted]

/-- The counting function `PD_ℓ(n)` of `ℓ`-regular partitions of `n` with designated summands. -/
@[expose] noncomputable def regularDesignatedPartitionCount (ℓ n : ℕ) : ℕ :=
  (regularDesignatedPartitions ℓ n).card

theorem regularDesignatedPartitionCount_def (ℓ n : ℕ) :
    regularDesignatedPartitionCount ℓ n = (regularDesignatedPartitions ℓ n).card :=
  rfl

/-- Multiplicity-product formula expressing `PD_ℓ(n)` as the sum over `ℓ`-regular partitions
`p ∈ restricted n (fun a ↦ ¬ ℓ ∣ a)` of `∏ a ∈ p.parts.toFinset, p.parts.count a`. -/
theorem regularDesignatedPartitionCount_eq_sum_prod_count (ℓ n : ℕ) :
    regularDesignatedPartitionCount ℓ n =
      ∑ p ∈ restricted n (fun a ↦ ¬ ℓ ∣ a), ∏ a ∈ p.parts.toFinset, p.parts.count a := by
  rw [regularDesignatedPartitionCount_def, regularDesignatedPartitions_def,
    card_filter_designatedPartitions_fst_mem]

/-- Finsupp-product formula expressing `PD_ℓ(n)` as
`∑ p : Nat.Partition n, p.parts.toFinsupp.prod (fun i c ↦ if ¬ ℓ ∣ i then c else 0)`. -/
theorem regularDesignatedPartitionCount_eq_sum_toFinsupp_prod (ℓ n : ℕ) :
    regularDesignatedPartitionCount ℓ n =
      ∑ p : Nat.Partition n, p.parts.toFinsupp.prod (fun i c ↦ if ¬ ℓ ∣ i then c else 0) := by
  rw [regularDesignatedPartitionCount_eq_sum_prod_count]
  exact sum_restricted_prod_count_eq_sum_toFinsupp_prod n (fun a ↦ ¬ ℓ ∣ a)

/-- `2`-regular partitions with designated summands coincide with odd designated partitions. -/
@[simp 1100, grind =]
theorem isRegularDesignatedPartition_two_iff {n : ℕ} {p : Nat.Partition n} {d : ℕ →₀ ℕ} :
    IsRegularDesignatedPartition 2 p d ↔ IsOddDesignatedPartition p d := by
  simp only [isRegularDesignatedPartition_iff, isOddDesignatedPartition_iff, odds, restricted,
    Finset.mem_filter, Finset.mem_univ, true_and, even_iff_two_dvd]

/-- The finset `regularDesignatedPartitions 2 n` equals `oddDesignatedPartitions n`. -/
@[simp, grind =]
theorem regularDesignatedPartitions_two (n : ℕ) :
    regularDesignatedPartitions 2 n = oddDesignatedPartitions n := by
  ext x
  simp only [mem_regularDesignatedPartitions, mem_oddDesignatedPartitions,
    isRegularDesignatedPartition_two_iff]

/-- The `2`-regular designated partition count equals `oddDesignatedPartitionCount n`. -/
@[simp, grind =]
theorem regularDesignatedPartitionCount_two (n : ℕ) :
    regularDesignatedPartitionCount 2 n = oddDesignatedPartitionCount n := by
  rw [regularDesignatedPartitionCount_def, regularDesignatedPartitions_two,
    oddDesignatedPartitionCount_def]

@[simp]
theorem regularDesignatedPartitionCount_zero_right (ℓ : ℕ) :
    regularDesignatedPartitionCount ℓ 0 = 1 := by
  rw [regularDesignatedPartitionCount_eq_sum_prod_count,
    show restricted 0 (fun a ↦ ¬ ℓ ∣ a) = {default} by
      ext p; simp [restricted, Subsingleton.elim p default]]
  simp

@[simp]
theorem regularDesignatedPartitionCount_zero_left (n : ℕ) :
    regularDesignatedPartitionCount 0 n = designatedPartitionCount n := by
  rw [regularDesignatedPartitionCount_eq_sum_prod_count, designatedPartitionCount_eq_sum_prod_count,
    show restricted n (fun a ↦ ¬ 0 ∣ a) = Finset.univ by
      ext p
      simp only [restricted, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, zero_dvd_iff]
      exact fun a ha ↦ (p.parts_pos ha).ne']

@[simp]
theorem regularDesignatedPartitionCount_one_left (n : ℕ) :
    regularDesignatedPartitionCount 1 n = if n = 0 then 1 else 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · simp only [hn.ne', ↓reduceIte, regularDesignatedPartitionCount_eq_sum_prod_count]
    have hemp : restricted n (fun a ↦ ¬ 1 ∣ a) = ∅ := by
      ext p
      simp only [restricted, Finset.mem_filter, Finset.mem_univ, true_and, one_dvd,
        not_true_eq_false, Finset.notMem_empty, iff_false, not_forall, not_false_eq_true,
        exists_prop, and_true]
      by_contra hnone
      have hp0 : p.parts = 0 := Multiset.eq_zero_iff_forall_notMem.mpr fun a ha ↦ hnone ⟨a, ha⟩
      have hs := p.parts_sum
      rw [hp0, Multiset.sum_zero] at hs
      omega
    rw [hemp, Finset.sum_empty]

/-- Every odd designated partition is a designated partition, so `PDO(n) ≤ PD(n)`. -/
theorem oddDesignatedPartitionCount_le_designatedPartitionCount (n : ℕ) :
    oddDesignatedPartitionCount n ≤ designatedPartitionCount n := by
  rw [oddDesignatedPartitionCount_def, oddDesignatedPartitions_def, designatedPartitionCount_def]
  exact Finset.card_filter_le _ _

/-- Every `ℓ`-regular designated partition is a designated partition, so `PD_ℓ(n) ≤ PD(n)`. -/
theorem regularDesignatedPartitionCount_le_designatedPartitionCount (ℓ n : ℕ) :
    regularDesignatedPartitionCount ℓ n ≤ designatedPartitionCount n := by
  rw [regularDesignatedPartitionCount_def, regularDesignatedPartitions_def,
    designatedPartitionCount_def]
  exact Finset.card_filter_le _ _

/-- Lower bound `max 1 n ≤ oddDesignatedPartitionCount n` for all `n : ℕ`. -/
theorem max_one_le_oddDesignatedPartitionCount (n : ℕ) :
    max 1 n ≤ oddDesignatedPartitionCount n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [oddDesignatedPartitionCount_eq_sum_odds_prod_count,
      show odds 0 = {default} by ext p; simp [odds, restricted, Subsingleton.elim p default]]
    simp
  · have hle : n ≤ oddDesignatedPartitionCount n := by
      rw [oddDesignatedPartitionCount_eq_sum_odds_prod_count]
      calc
        n = ∏ a ∈ (TauCeti.Nat.Partition.ones n).parts.toFinset,
              (TauCeti.Nat.Partition.ones n).parts.count a := (prod_count_ones hn).symm
        _ ≤ ∑ p ∈ odds n, ∏ a ∈ p.parts.toFinset, p.parts.count a :=
          Finset.single_le_sum
            (f := fun p : Nat.Partition n ↦ ∏ a ∈ p.parts.toFinset, p.parts.count a)
            (fun _ _ ↦ Nat.zero_le _) (ones_mem_odds n)
    omega

/-- Positivity of `oddDesignatedPartitionCount n` for every `n : ℕ`. -/
theorem oddDesignatedPartitionCount_pos (n : ℕ) : 0 < oddDesignatedPartitionCount n :=
  Nat.lt_of_lt_of_le (by omega) (max_one_le_oddDesignatedPartitionCount n)

/-! ### Small Exact Evaluations and Separation Witnesses -/

@[simp]
theorem designatedPartitionCount_zero : designatedPartitionCount 0 = 1 := by
  rw [designatedPartitionCount_eq_sum_prod_count]
  simp

@[simp]
theorem designatedPartitionCount_one : designatedPartitionCount 1 = 1 := by
  rw [designatedPartitionCount_eq_sum_prod_count]
  simp

private theorem image_sort_parts_two :
    (Finset.univ : Finset (Nat.Partition 2)).image (fun p ↦ p.parts.sort (· ≥ ·)) =
      {[2], [1, 1]} := by
  ext w
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨p, rfl⟩
    have hs := Multiset.pairwise_sort p.parts (· ≥ ·)
    have hp : ∀ x ∈ p.parts.sort (· ≥ ·), 0 < x := fun _ hx ↦ p.parts_pos (by simpa using hx)
    have hsum : (p.parts.sort (· ≥ ·)).sum = 2 := sum_sort_parts p
    generalize p.parts.sort (· ≥ ·) = l at hs hp hsum ⊢
    rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩ <;> simp_all <;> omega
  · rintro (rfl | rfl) <;> exact ⟨ofList 2 _ (by decide) rfl, sort_coe_of_pairwise (by decide)⟩

private theorem image_sort_parts_three :
    (Finset.univ : Finset (Nat.Partition 3)).image (fun p ↦ p.parts.sort (· ≥ ·)) =
      {[3], [2, 1], [1, 1, 1]} := by
  ext w
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨p, rfl⟩
    have hs := Multiset.pairwise_sort p.parts (· ≥ ·)
    have hp : ∀ x ∈ p.parts.sort (· ≥ ·), 0 < x := fun _ hx ↦ p.parts_pos (by simpa using hx)
    have hsum : (p.parts.sort (· ≥ ·)).sum = 3 := sum_sort_parts p
    generalize p.parts.sort (· ≥ ·) = l at hs hp hsum ⊢
    rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, t⟩⟩⟩⟩ <;> simp_all <;> omega
  · rintro (rfl | rfl | rfl) <;>
      exact ⟨ofList 3 _ (by decide) rfl, sort_coe_of_pairwise (by decide)⟩

private theorem image_sort_parts_four :
    (Finset.univ : Finset (Nat.Partition 4)).image (fun p ↦ p.parts.sort (· ≥ ·)) =
      {[4], [3, 1], [2, 2], [2, 1, 1], [1, 1, 1, 1]} := by
  ext w
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun ⟨p, hp⟩ ↦ hp ▸ sort_parts_four p, ?_⟩
  rintro (rfl | rfl | rfl | rfl | rfl) <;>
    exact ⟨ofList 4 _ (by decide) rfl, sort_coe_of_pairwise (by decide)⟩

private theorem image_sort_odds_eight :
    (odds 8).image (fun p ↦ p.parts.sort (· ≥ ·)) =
      {[7, 1], [5, 3], [5, 1, 1, 1], [3, 3, 1, 1], [3, 1, 1, 1, 1, 1],
        [1, 1, 1, 1, 1, 1, 1, 1]} := by
  ext w
  simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨p, hp, rfl⟩
    have hs := Multiset.pairwise_sort p.parts (· ≥ ·)
    have hp_pos : ∀ x ∈ p.parts.sort (· ≥ ·), 0 < x :=
      fun _ hx ↦ p.parts_pos (by simpa using hx)
    have ho : ∀ x ∈ p.parts.sort (· ≥ ·), x % 2 = 1 := by
      intro x hx
      simp only [odds, restricted, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact Nat.odd_iff.mp (Nat.not_even_iff_odd.mp (hp x (by simpa using hx)))
    have hsum : (p.parts.sort (· ≥ ·)).sum = 8 := sum_sort_parts p
    generalize p.parts.sort (· ≥ ·) = l at hs hp_pos ho hsum ⊢
    rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | ⟨g, _ | ⟨h, _ | ⟨i, t⟩⟩⟩⟩⟩⟩⟩⟩⟩
    all_goals simp_all
    all_goals omega
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;>
      exact exists_odds_sort_eq _ (by decide) rfl (by decide) (by decide)

/-- Exact evaluation `PD(2) = 3`. -/
theorem designatedPartitionCount_two : designatedPartitionCount 2 = 3 := by
  rw [designatedPartitionCount_eq_sum_prod_count, sum_prod_count_eq_sum_image_sort,
    image_sort_parts_two]
  decide

/-- Exact evaluation `PD(3) = 5`. -/
theorem designatedPartitionCount_three : designatedPartitionCount 3 = 5 := by
  rw [designatedPartitionCount_eq_sum_prod_count, sum_prod_count_eq_sum_image_sort,
    image_sort_parts_three]
  decide

/-- Exact evaluation `PD(4) = 10`. -/
theorem designatedPartitionCount_four : designatedPartitionCount 4 = 10 := by
  rw [designatedPartitionCount_eq_sum_prod_count, sum_prod_count_eq_sum_image_sort,
    image_sort_parts_four]
  decide

@[simp]
theorem oddDesignatedPartitionCount_zero : oddDesignatedPartitionCount 0 = 1 := by
  rw [oddDesignatedPartitionCount_eq_sum_odds_prod_count,
    show odds 0 = {default} by ext p; simp [odds, restricted, Subsingleton.elim p default]]
  simp

@[simp]
theorem oddDesignatedPartitionCount_one : oddDesignatedPartitionCount 1 = 1 := by
  rw [oddDesignatedPartitionCount_eq_sum_odds_prod_count,
    show odds 1 = {default} by ext p; simp [odds, restricted, Subsingleton.elim p default]]
  simp

/-- Exact evaluation `PDO(2) = 2`. -/
theorem oddDesignatedPartitionCount_two : oddDesignatedPartitionCount 2 = 2 := by
  rw [oddDesignatedPartitionCount_eq_sum_odds_prod_count, sum_prod_count_eq_sum_image_sort]
  have himg : (odds 2).image (fun p ↦ p.parts.sort (· ≥ ·)) = {[1, 1]} := by
    ext w
    simp only [Finset.mem_image, Finset.mem_singleton]
    refine ⟨fun ⟨p, hp, h⟩ ↦ ?_, fun h ↦ h ▸ ⟨ofList 2 [1, 1] (by decide) rfl,
      by simp [odds, restricted, ofList], sort_coe_of_pairwise (by decide)⟩⟩
    have hw : p.parts.sort (· ≥ ·) ∈ ({[2], [1, 1]} : Finset (List ℕ)) :=
      image_sort_parts_two ▸ Finset.mem_image_of_mem _ (Finset.mem_univ p)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with h2 | h11
    · exfalso
      have hm : (2 : ℕ) ∈ p.parts := by rw [← Multiset.mem_sort (· ≥ ·), h2]; simp
      simp only [odds, restricted, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact hp 2 hm (by decide)
    · exact h.symm.trans h11
  rw [himg]
  decide

/-- Exact evaluation `PDO(3) = 4`. -/
theorem oddDesignatedPartitionCount_three : oddDesignatedPartitionCount 3 = 4 := by
  rw [oddDesignatedPartitionCount_eq_sum_odds_prod_count, sum_prod_count_eq_sum_image_sort]
  have himg : (odds 3).image (fun p ↦ p.parts.sort (· ≥ ·)) = {[3], [1, 1, 1]} := by
    ext w
    simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨p, hp, rfl⟩
      have hw : p.parts.sort (· ≥ ·) ∈ ({[3], [2, 1], [1, 1, 1]} : Finset (List ℕ)) :=
        image_sort_parts_three ▸ Finset.mem_image_of_mem _ (Finset.mem_univ p)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with h3 | h21 | h111
      · exact Or.inl h3
      · exfalso
        have hm : (2 : ℕ) ∈ p.parts := by rw [← Multiset.mem_sort (· ≥ ·), h21]; simp
        simp only [odds, restricted, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact hp 2 hm (by decide)
      · exact Or.inr h111
    · rintro (rfl | rfl) <;>
        exact exists_odds_sort_eq _ (by decide) rfl (by decide) (by decide)
  rw [himg]
  decide

/-- Exact evaluation `PDO(4) = 5`. -/
theorem oddDesignatedPartitionCount_four : oddDesignatedPartitionCount 4 = 5 := by
  rw [oddDesignatedPartitionCount_eq_sum_odds_prod_count, sum_prod_count_eq_sum_image_sort]
  have himg : (odds 4).image (fun p ↦ p.parts.sort (· ≥ ·)) = {[3, 1], [1, 1, 1, 1]} := by
    ext w
    simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨p, hp, rfl⟩
      have h4 := sort_parts_four p
      simp only [odds, restricted, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rcases h4 with h4 | h31 | h22 | h211 | h1111
      · exfalso
        have hm : (4 : ℕ) ∈ p.parts := by rw [← Multiset.mem_sort (· ≥ ·), h4]; simp
        exact hp 4 hm (by decide)
      · exact Or.inl h31
      · exfalso
        have hm : (2 : ℕ) ∈ p.parts := by rw [← Multiset.mem_sort (· ≥ ·), h22]; simp
        exact hp 2 hm (by decide)
      · exfalso
        have hm : (2 : ℕ) ∈ p.parts := by rw [← Multiset.mem_sort (· ≥ ·), h211]; simp
        exact hp 2 hm (by decide)
      · exact Or.inr h1111
    · rintro (rfl | rfl) <;>
        exact exists_odds_sort_eq _ (by decide) rfl (by decide) (by decide)
  rw [himg]
  decide

/-- Exact evaluation `PDO(8) = 22`. -/
theorem oddDesignatedPartitionCount_eight : oddDesignatedPartitionCount 8 = 22 := by
  rw [oddDesignatedPartitionCount_eq_sum_odds_prod_count, sum_prod_count_eq_sum_image_sort,
    image_sort_odds_eight]
  decide

/-- Strict separation `PDO(4) < PD(4)` (`5 < 10`). -/
theorem oddDesignatedPartitionCount_four_lt_designatedPartitionCount_four :
    oddDesignatedPartitionCount 4 < designatedPartitionCount 4 := by
  rw [oddDesignatedPartitionCount_four, designatedPartitionCount_four]
  decide

private theorem isDesignatedPartition_indiscrete {n : ℕ} (hn : n ≠ 0) :
    IsDesignatedPartition (indiscrete n) (Finsupp.single n 1) := by
  rw [isDesignatedPartition_iff_forall]
  intro a
  rw [indiscrete_parts hn, Multiset.mem_singleton, Multiset.count_singleton]
  refine ⟨?_, fun hne ↦ by simp [Ne.symm hne]⟩
  rintro rfl
  simp

/-- Concrete separation witness at `n = 4`: the partition `(4)` with its unique part designated
lies in `PD(4)` but not in `PDO(4)`. -/
theorem exists_isDesignatedPartition_and_not_odd_four :
    ∃ x : Nat.Partition 4 × (ℕ →₀ ℕ),
      IsDesignatedPartition x.1 x.2 ∧ ¬ IsOddDesignatedPartition x.1 x.2 := by
  refine ⟨(indiscrete 4, Finsupp.single 4 1),
    isDesignatedPartition_indiscrete (by decide), ?_⟩
  intro h
  have h4 := h.1
  simp only [odds, restricted, Finset.mem_filter, Finset.mem_univ, true_and] at h4
  exact h4 4 (by simp) (by decide)

/-- Non-vacuity and non-tautology witness for `IsDesignatedPartition` at `n = 4`. -/
theorem exists_isDesignatedPartition_and_not_four :
    (∃ x : Nat.Partition 4 × (ℕ →₀ ℕ), IsDesignatedPartition x.1 x.2) ∧
      (∃ x : Nat.Partition 4 × (ℕ →₀ ℕ), ¬ IsDesignatedPartition x.1 x.2) := by
  refine ⟨⟨(indiscrete 4, Finsupp.single 4 1), isDesignatedPartition_indiscrete (by decide)⟩,
    ⟨(indiscrete 4, 0), ?_⟩⟩
  intro h
  have h1 := h.one_le (a := 4) (by simp)
  simp at h1

/-- Non-vacuity and non-tautology witness for `IsRegularDesignatedPartition 3` at `n = 4`. -/
theorem exists_isRegularDesignatedPartition_and_not_four :
    (∃ x : Nat.Partition 4 × (ℕ →₀ ℕ), IsRegularDesignatedPartition 3 x.1 x.2) ∧
      (∃ x : Nat.Partition 4 × (ℕ →₀ ℕ), ¬ IsRegularDesignatedPartition 3 x.1 x.2) := by
  refine ⟨⟨(indiscrete 4, Finsupp.single 4 1), ?_⟩,
    ⟨(ofList 4 [3, 1] (by decide) rfl, Finsupp.single 3 1 + Finsupp.single 1 1), ?_⟩⟩
  · rw [isRegularDesignatedPartition_iff]
    refine ⟨?_, isDesignatedPartition_indiscrete (by decide)⟩
    intro a ha
    rw [indiscrete_parts (by decide : (4 : ℕ) ≠ 0), Multiset.mem_singleton] at ha
    subst ha
    decide
  · intro h
    have hnd := (isRegularDesignatedPartition_iff.mp h).1 3 (by simp [ofList])
    exact hnd (by decide)

end Nat.Partition
