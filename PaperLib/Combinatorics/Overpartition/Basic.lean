module

public import Mathlib.Combinatorics.Enumerative.Partition.Basic

import Mathlib.Combinatorics.Enumerative.Partition.Glaisher
import TauCeti.Combinatorics.Enumerative.Partition.Basic
import TauCeti.Combinatorics.Enumerative.Partition.Small

/-!
# Overpartitions and Parity-Restricted Partitions

Enumerative foundations of overpartitions (`\overline{p}(n)`), overpartitions into odd parts
(`\overline{p}_o(n)`), partitions with odd or even parts distinct (`\mathrm{pod}(n)`,
`\mathrm{ped}(n)`), partitions with parts `≢ 2 (mod 4)` (`P_2(n)`), and bipartitions into distinct
parts (`\overline{q}(n)`) directly on Mathlib's canonical `Nat.Partition n`.

## Main declarations

- `Nat.Partition.IsOverpartition`, `Nat.Partition.overpartitions`,
  `Nat.Partition.overpartitionCount`, `Nat.Partition.overpartitionsEquiv`,
  `Nat.Partition.overpartitionCount_eq_sum_distincts_mul_partition`,
  `Nat.Partition.overpartitionCount_eq_sum_antidiagonal`,
  `Nat.Partition.overpartitionCount_eq_sum_two_pow`, `Nat.Partition.even_overpartitionCount_of_pos`
- `Nat.Partition.IsOddOverpartition`, `Nat.Partition.oddOverpartitions`,
  `Nat.Partition.oddOverpartitionCount`, `Nat.Partition.oddOverpartitionsEquiv`,
  `Nat.Partition.oddOverpartitionCount_eq_sum_oddDistincts_mul_odds`,
  `Nat.Partition.oddOverpartitionCount_eq_sum_distincts_mul_oddDistincts`,
  `Nat.Partition.oddOverpartitionCount_eq_sum_antidiagonal`,
  `Nat.Partition.oddOverpartitionCount_eq_sum_antidiagonal_distincts`,
  `Nat.Partition.oddOverpartitionCount_eq_sum_two_pow`,
  `Nat.Partition.even_oddOverpartitionCount_of_pos`,
  `Nat.Partition.oddOverpartitionCount_mod_two_of_pos`
- `Nat.Partition.IsOddDistinctPart`, `Nat.Partition.oddDistinctParts`, `Nat.Partition.podCount`,
  `Nat.Partition.oddDistinctPartsEquiv`, `Nat.Partition.podCount_eq_sum_antidiagonal`
- `Nat.Partition.IsEvenDistinctPart`, `Nat.Partition.evenDistinctParts`, `Nat.Partition.pedCount`,
  `Nat.Partition.evenDistinctPartsEquiv`, `Nat.Partition.pedCount_eq_sum_antidiagonal`
- `Nat.Partition.notTwoModFour`, `Nat.Partition.notTwoModFourCount`,
  `Nat.Partition.distinctBipartitions`, `Nat.Partition.distinctBipartitionCount`,
  `Nat.Partition.distinctBipartitionCount_eq_sum_range`,
  `Nat.Partition.distinctBipartitionCount_eq_sum_antidiagonal`, `Nat.Partition.card_partition_five`

## References

* Hartosh Singh Bal, Gaurav Bhatnagar, *Stanley--Elder--Fine theorems for colored partitions*,
  arXiv:2102.03486 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace Nat.Partition

/-! ### Private Multiset and Parity-Splitting Helpers -/

private theorem val_le_parts_of_subset {n : ℕ} {p : Nat.Partition n} {S : Finset ℕ}
    (hS : S ⊆ p.parts.toFinset) : S.val ≤ p.parts :=
  (Multiset.le_iff_subset S.nodup).mpr fun _ ha ↦ Multiset.mem_toFinset.mp (hS ha)

private theorem sum_sub_add_of_le {s t : Multiset ℕ} (h : t ≤ s) : (s - t).sum + t.sum = s.sum := by
  rw [← Multiset.sum_add, Multiset.sub_add_cancel h]

private theorem even_two_pow_toFinset_card {n : ℕ} (hn : 0 < n) (p : Nat.Partition n) :
    Even (2 ^ p.parts.toFinset.card) := by
  have hpos : 0 < p.parts.toFinset.card := by
    by_contra h
    have hzero : p.parts.toFinset = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_not_pos h)
    have hempty : p.parts = 0 := Multiset.eq_zero_iff_forall_notMem.mpr fun a ha ↦
      Finset.notMem_empty a (hzero ▸ Multiset.mem_toFinset.mpr ha)
    have hsum := p.parts_sum; rw [hempty, Multiset.sum_zero] at hsum; omega
  refine ⟨2 ^ (p.parts.toFinset.card - 1), ?_⟩
  have h1 : p.parts.toFinset.card = (p.parts.toFinset.card - 1) + 1 := by omega
  conv_lhs => rw [h1, pow_succ, mul_two]

private theorem even_sum_filter_even (s : Multiset ℕ) : Even (s.filter Even).sum := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    by_cases ha : Even a
    · rw [Multiset.filter_cons_of_pos s ha, Multiset.sum_cons]; exact ha.add ih
    · rw [Multiset.filter_cons_of_neg s ha]; exact ih

private theorem map_two_mul_div_two_of_even {s : Multiset ℕ} (h : ∀ a ∈ s, Even a) :
    (s.map (· / 2)).map (2 * ·) = s := by
  rw [Multiset.map_map]; conv_rhs => rw [← Multiset.map_id s]
  refine Multiset.map_congr rfl fun a ha ↦ ?_; obtain ⟨k, rfl⟩ := h a ha; dsimp; omega

private theorem sum_map_div_two_of_even {s : Multiset ℕ} (h : ∀ a ∈ s, Even a) :
    (s.map (· / 2)).sum = s.sum / 2 := by
  have h1 : (Multiset.map (fun i ↦ 2 * i) (s.map (· / 2))).sum =
      2 * (Multiset.map (fun i ↦ i) (s.map (· / 2))).sum := Multiset.sum_map_mul_left
  rw [Multiset.map_id', map_two_mul_div_two_of_even h] at h1; omega

private theorem sum_subtype_even_eq_antidiagonal (n : ℕ) (f g : ℕ → ℕ) :
    ∑ k : {k : Fin (n + 1) // Even (n - k.val)}, f k.val.val * g ((n - k.val.val) / 2) =
      ∑ x ∈ Finset.antidiagonal n, f x.1 * (if Even x.2 then g (x.2 / 2) else 0) := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b ↦ f a * (if Even b then g (b / 2) else 0)),
    ← Fin.sum_univ_eq_sum_range (fun k ↦ f k * (if Even (n - k) then g ((n - k) / 2) else 0))]
  have hite :
      ∑ k : Fin (n + 1), f k.val * (if Even (n - k.val) then g ((n - k.val) / 2) else 0) =
        ∑ k : Fin (n + 1), if Even (n - k.val) then f k.val * g ((n - k.val) / 2) else 0 :=
    Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp
  rw [hite, ← Finset.sum_filter]
  exact (Finset.sum_subtype (Finset.univ.filter fun k : Fin (n + 1) ↦ Even (n - k.val))
    (fun _ ↦ by simp) (fun k ↦ f k.val * g ((n - k.val) / 2))).symm

private theorem filter_not_even_add_two_mul {d q : Multiset ℕ} (hd : ∀ a ∈ d, ¬ Even a) :
    (d + q.map (2 * ·)).filter (¬ Even ·) = d := by
  rw [Multiset.filter_add, Multiset.filter_eq_self.mpr hd, Multiset.filter_eq_nil.mpr, add_zero]
  intro a ha; obtain ⟨b, _, rfl⟩ := Multiset.mem_map.mp ha; simp

private theorem filter_even_add_two_mul {d q : Multiset ℕ} (hd : ∀ a ∈ d, ¬ Even a) :
    (d + q.map (2 * ·)).filter Even = q.map (2 * ·) := by
  rw [Multiset.filter_add, Multiset.filter_eq_nil.mpr hd, zero_add, Multiset.filter_eq_self.mpr]
  intro a ha; obtain ⟨b, _, rfl⟩ := Multiset.mem_map.mp ha; exact even_two_mul b

private theorem map_div_two_map_two_mul (q : Multiset ℕ) : (q.map (2 * ·)).map (· / 2) = q := by
  rw [Multiset.map_map]; conv_rhs => rw [← Multiset.map_id q]
  refine Multiset.map_congr rfl fun b _ ↦ ?_; dsimp; omega

private theorem sigma_sub_left_ext {α : Type*} {f g : α → ℕ}
    {P : ∀ a, Nat.Partition (f a) → Prop}
    {x y : Σ a : α, {p : Nat.Partition (f a) // P a p} × Nat.Partition (g a)}
    (h1 : x.1 = y.1) (h2 : x.2.1.val.parts = y.2.1.val.parts) (h3 : x.2.2.parts = y.2.2.parts) :
    x = y := by
  obtain ⟨a₁, ⟨p₁, _⟩, q₁⟩ := x; obtain ⟨a₂, ⟨p₂, _⟩, q₂⟩ := y
  dsimp at h1 h2 h3; subst h1
  exact congrArg (Sigma.mk a₁) (Prod.ext (Subtype.ext (Partition.ext h2)) (Partition.ext h3))

private theorem sigma_sub_both_ext {α : Type*} {f g : α → ℕ}
    {P : ∀ a, Nat.Partition (f a) → Prop} {Q : ∀ a, Nat.Partition (g a) → Prop}
    {x y : Σ a : α, {p : Nat.Partition (f a) // P a p} × {q : Nat.Partition (g a) // Q a q}}
    (h1 : x.1 = y.1) (h2 : x.2.1.val.parts = y.2.1.val.parts) (h3 : x.2.2.val.parts =
      y.2.2.val.parts) :
    x = y := by
  obtain ⟨a₁, ⟨p₁, _⟩, ⟨q₁, _⟩⟩ := x; obtain ⟨a₂, ⟨p₂, _⟩, ⟨q₂, _⟩⟩ := y
  dsimp at h1 h2 h3; subst h1
  exact congrArg (Sigma.mk a₁)
    (Prod.ext (Subtype.ext (Partition.ext h2)) (Subtype.ext (Partition.ext h3)))

private def paritySplitEquiv (n : ℕ) :
    Nat.Partition n ≃
      Σ k : {k : Fin (n + 1) // Even (n - k.val)},
        {o // o ∈ odds k.val.val} × Nat.Partition ((n - k.val.val) / 2) where
  toFun p :=
    let oParts := p.parts.filter (¬ Even ·); let eParts := p.parts.filter Even
    have hsum : oParts.sum + eParts.sum = n := by
      rw [← Multiset.sum_add, add_comm, Multiset.filter_add_not, p.parts_sum]
    let k : {k : Fin (n + 1) // Even (n - k.val)} :=
      ⟨⟨oParts.sum, Nat.lt_succ_of_le (by omega)⟩, by
        have : n - oParts.sum = eParts.sum := by omega
        rw [this]; exact even_sum_filter_even p.parts⟩
    ⟨k, ⟨⟨oParts, fun hi ↦ p.parts_pos (Multiset.mem_of_mem_filter hi), rfl⟩, by
      simp only [odds, restricted, Finset.mem_filter, Finset.mem_univ, true_and]
      exact fun a ha ↦ (Multiset.mem_filter.mp ha).2⟩,
      ⟨eParts.map (· / 2), fun ha ↦ by
        obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp ha
        have hbpos := p.parts_pos (Multiset.mem_of_mem_filter hb)
        obtain ⟨m, rfl⟩ := (Multiset.mem_filter.mp hb).2; omega,
        by
          have hsub : n - k.val.val = eParts.sum := by change n - oParts.sum = eParts.sum; omega
          rw [hsub]; exact sum_map_div_two_of_even fun a ha ↦ (Multiset.mem_filter.mp ha).2⟩⟩
  invFun y :=
    have hk_le : y.1.val.val ≤ n := Nat.lt_succ_iff.mp y.1.val.isLt
    have hmul_div : 2 * ((n - y.1.val.val) / 2) = n - y.1.val.val := by
      obtain ⟨m, hm⟩ := y.1.property; omega
    ⟨y.2.1.val.parts + y.2.2.parts.map (2 * ·), fun ha ↦ by
      rcases Multiset.mem_add.mp ha with ha | ha
      · exact y.2.1.val.parts_pos ha
      · obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp ha; have := y.2.2.parts_pos hb; omega,
      by
        have h1 : (Multiset.map (fun i ↦ 2 * i) y.2.2.parts).sum =
            2 * (Multiset.map (fun i ↦ i) y.2.2.parts).sum := Multiset.sum_map_mul_left
        rw [Multiset.map_id'] at h1
        rw [Multiset.sum_add, y.2.1.val.parts_sum, h1, y.2.2.parts_sum, hmul_div,
          Nat.add_sub_of_le hk_le]⟩
  left_inv p := Partition.ext (by
    dsimp; rw [map_two_mul_div_two_of_even fun a ha ↦ (Multiset.mem_filter.mp ha).2,
      add_comm, Multiset.filter_add_not])
  right_inv y := by
    obtain ⟨⟨k, hk⟩, ⟨o, ho⟩, q⟩ := y
    have ho_odd : ∀ a ∈ o.parts, ¬ Even a := by simpa [odds, restricted] using ho
    have hfilt_odd := filter_not_even_add_two_mul (q := q.parts) ho_odd
    have hfilt_even := filter_even_add_two_mul (q := q.parts) ho_odd
    refine sigma_sub_left_ext (Subtype.ext (Fin.ext ?_)) hfilt_odd ?_
    · dsimp; rw [hfilt_odd, o.parts_sum]
    · dsimp; rw [hfilt_even, map_div_two_map_two_mul]

private def ofList (n : ℕ) (l : List ℕ) (hl : ∀ a ∈ l, 0 < a) (hs : l.sum = n) :
    Nat.Partition n where
  parts := l
  parts_pos ha := hl _ (Multiset.mem_coe.mp ha)
  parts_sum := (Multiset.sum_coe l).trans hs

private theorem sort_coe_of_pairwise {l : List ℕ} (h : l.Pairwise (· ≥ ·)) :
    (l : Multiset ℕ).sort (· ≥ ·) = l :=
  List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 ↦ by omega)
    (Multiset.pairwise_sort _ _) h (Multiset.coe_eq_coe.mp (Multiset.sort_eq (l : Multiset ℕ) _))

private theorem sum_two_pow_eq_sum_image_sort {n : ℕ} (s : Finset (Nat.Partition n)) :
    ∑ p ∈ s, 2 ^ p.parts.toFinset.card =
      ∑ w ∈ s.image (fun p ↦ p.parts.sort (· ≥ ·)), 2 ^ w.toFinset.card := by
  rw [Finset.sum_image fun a _ b _ h ↦ sort_parts_injective h]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hfin : p.parts.toFinset = (p.parts.sort (· ≥ ·)).toFinset := by
    ext a; simp [Multiset.mem_sort]
  rw [hfin]

/-! ### Overpartitions -/

/-- A pair `(p, S)` is an overpartition of `n` if `S ⊆ p.parts.toFinset` marks the part sizes
whose first occurrence is overlined. -/
@[expose] def IsOverpartition {n : ℕ} (p : Nat.Partition n) (S : Finset ℕ) : Prop :=
  S ⊆ p.parts.toFinset

theorem IsOverpartition_def {n : ℕ} (p : Nat.Partition n) (S : Finset ℕ) :
    IsOverpartition p S ↔ S ⊆ p.parts.toFinset := Iff.rfl

@[simp, grind =]
theorem isOverpartition_iff {n : ℕ} {p : Nat.Partition n} {S : Finset ℕ} :
    IsOverpartition p S ↔ S ⊆ p.parts.toFinset := Iff.rfl

/-- Decidability of `Nat.Partition.IsOverpartition`. -/
instance instDecidableIsOverpartition {n : ℕ} (p : Nat.Partition n) (S : Finset ℕ) :
    Decidable (IsOverpartition p S) :=
  inferInstanceAs (Decidable (S ⊆ p.parts.toFinset))

/-- The finite set of all overpartitions of `n`. -/
@[expose] def overpartitions (n : ℕ) : Finset (Nat.Partition n × Finset ℕ) :=
  ((Finset.univ : Finset (Nat.Partition n)).sigma fun p ↦ p.parts.toFinset.powerset).map
    ⟨fun x ↦ (x.1, x.2), fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; rfl⟩

theorem overpartitions_def (n : ℕ) :
    overpartitions n =
      ((Finset.univ : Finset (Nat.Partition n)).sigma fun p ↦ p.parts.toFinset.powerset).map
        ⟨fun x ↦ (x.1, x.2), fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; rfl⟩ :=
  rfl

@[simp, grind =]
theorem mem_overpartitions {n : ℕ} {x : Nat.Partition n × Finset ℕ} :
    x ∈ overpartitions n ↔ IsOverpartition x.1 x.2 := by
  rw [overpartitions_def, Finset.mem_map]
  constructor
  · rintro ⟨⟨p, S⟩, hmem, rfl⟩
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_powerset] at hmem; exact hmem
  · intro hx
    exact ⟨⟨x.1, x.2⟩, by simpa [Finset.mem_sigma, Finset.mem_powerset] using hx, rfl⟩

/-- The overpartition counting function `\overline{p}(n)`. -/
@[expose] def overpartitionCount (n : ℕ) : ℕ := (overpartitions n).card

theorem overpartitionCount_def (n : ℕ) : overpartitionCount n = (overpartitions n).card := rfl

/-- Canonical bijection splitting an overpartition `(p, S)` of `n` into the distinct partition
formed by `S` (summing to `k ≤ n`) and the remaining unrestricted partition `p.parts - S.val`. -/
def overpartitionsEquiv (n : ℕ) :
    {x // x ∈ overpartitions n} ≃
      Σ k : Fin (n + 1), {p // p ∈ distincts k.val} × Nat.Partition (n - k.val) where
  toFun x :=
    have hS : x.val.2 ⊆ x.val.1.parts.toFinset := mem_overpartitions.mp x.property
    have hle : x.val.2.val ≤ x.val.1.parts := val_le_parts_of_subset hS
    have hadd := sum_sub_add_of_le hle
    let k : Fin (n + 1) := ⟨x.val.2.val.sum, Nat.lt_succ_of_le (by
      have := x.val.1.parts_sum; omega)⟩
    let d : Nat.Partition k.val :=
      ⟨x.val.2.val, fun hi ↦ x.val.1.parts_pos (Multiset.mem_toFinset.mp (hS hi)), rfl⟩
    let q : Nat.Partition (n - k.val) :=
      ⟨x.val.1.parts - x.val.2.val,
        fun hi ↦ x.val.1.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) hi),
        by change (x.val.1.parts - x.val.2.val).sum = n - x.val.2.val.sum
           have := x.val.1.parts_sum; omega⟩
    ⟨k, ⟨d, by simp [distincts, d, x.val.2.nodup]⟩, q⟩
  invFun y :=
    have hk : y.1.val ≤ n := Nat.lt_succ_iff.mp y.1.isLt
    let p : Nat.Partition n :=
      ⟨y.2.1.val.parts + y.2.2.parts,
        fun hi ↦ (Multiset.mem_add.mp hi).elim y.2.1.val.parts_pos y.2.2.parts_pos,
        by rw [Multiset.sum_add, y.2.1.val.parts_sum, y.2.2.parts_sum, Nat.add_sub_of_le hk]⟩
    ⟨(p, y.2.1.val.parts.toFinset), by
      rw [mem_overpartitions, isOverpartition_iff]
      intro a ha; rw [Multiset.mem_toFinset] at ha ⊢; exact Multiset.mem_add.mpr (Or.inl ha)⟩
  left_inv x := by
    obtain ⟨⟨p, S⟩, hx⟩ := x
    have hle := val_le_parts_of_subset (mem_overpartitions.mp hx)
    refine Subtype.ext (Prod.ext (Partition.ext ?_) ?_)
    · dsimp; rw [add_comm, Multiset.sub_add_cancel hle]
    · dsimp; ext a; simp
  right_inv y := by
    obtain ⟨k, ⟨d, hd⟩, q⟩ := y
    have hnodup : d.parts.Nodup := by
      simp only [distincts, Finset.mem_filter, Finset.mem_univ, true_and] at hd; exact hd
    have hdedup : d.parts.dedup = d.parts := Multiset.dedup_eq_self.mpr hnodup
    refine sigma_sub_left_ext (Fin.ext ?_) ?_ ?_
    · dsimp; rw [hdedup, d.parts_sum]
    · dsimp; exact hdedup
    · dsimp; rw [hdedup, add_tsub_cancel_left]

@[simp]
theorem overpartitionsEquiv_apply_fst_val (n : ℕ) (x : {x // x ∈ overpartitions n}) :
    (overpartitionsEquiv n x).1.val = x.val.2.sum id := by
  dsimp [overpartitionsEquiv]; change x.val.2.val.sum =
    (x.val.2.val.map id).sum; rw [Multiset.map_id]

@[simp]
theorem overpartitionsEquiv_apply_snd_fst_parts (n : ℕ) (x : {x // x ∈ overpartitions n}) :
    (overpartitionsEquiv n x).2.1.val.parts = x.val.2.val := by dsimp [overpartitionsEquiv]

@[simp]
theorem overpartitionsEquiv_apply_snd_snd_parts (n : ℕ) (x : {x // x ∈ overpartitions n}) :
    (overpartitionsEquiv n x).2.2.parts = x.val.1.parts - x.val.2.val := by
      dsimp [overpartitionsEquiv]

@[simp]
theorem overpartitionsEquiv_symm_apply_fst_parts (n : ℕ)
    (y : Σ k : Fin (n + 1), {p // p ∈ distincts k.val} × Nat.Partition (n - k.val)) :
    ((overpartitionsEquiv n).symm y).val.1.parts = y.2.1.val.parts + y.2.2.parts := by
  dsimp [overpartitionsEquiv]

@[simp]
theorem overpartitionsEquiv_symm_apply_snd (n : ℕ)
    (y : Σ k : Fin (n + 1), {p // p ∈ distincts k.val} × Nat.Partition (n - k.val)) :
    ((overpartitionsEquiv n).symm y).val.2 = y.2.1.val.parts.toFinset := by
      dsimp [overpartitionsEquiv]

/-- Cauchy convolution formula for `\overline{p}(n)` over `Finset.range (n + 1)`. -/
theorem overpartitionCount_eq_sum_distincts_mul_partition (n : ℕ) :
    overpartitionCount n =
      ∑ k ∈ Finset.range (n + 1), (distincts k).card * Fintype.card (Nat.Partition (n - k)) := by
  rw [overpartitionCount_def, ← Fintype.card_coe, Fintype.card_congr (overpartitionsEquiv n),
    Fintype.card_sigma]
  simp only [Fintype.card_prod, Fintype.card_coe]
  exact Fin.sum_univ_eq_sum_range
    (fun k ↦ (distincts k).card * Fintype.card (Nat.Partition (n - k))) (n + 1)

/-- Cauchy convolution formula for `\overline{p}(n)` in antidiagonal form. -/
theorem overpartitionCount_eq_sum_antidiagonal (n : ℕ) :
    overpartitionCount n =
      ∑ x ∈ Finset.antidiagonal n, (distincts x.1).card * Fintype.card (Nat.Partition x.2) := by
  rw [overpartitionCount_eq_sum_distincts_mul_partition,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ (distincts a).card * Fintype.card (Nat.Partition b))]

/-- Fiberwise formula expressing `\overline{p}(n)` as `∑ p, 2 ^ p.parts.toFinset.card`. -/
theorem overpartitionCount_eq_sum_two_pow (n : ℕ) :
    overpartitionCount n = ∑ p : Nat.Partition n, 2 ^ p.parts.toFinset.card := by
  rw [overpartitionCount_def, overpartitions_def, Finset.card_map, Finset.card_sigma]
  exact Finset.sum_congr rfl fun p _ ↦ Finset.card_powerset _

/-- For every positive integer `n`, the overpartition count `\overline{p}(n)` is even. -/
theorem even_overpartitionCount_of_pos {n : ℕ} (hn : 0 < n) : Even (overpartitionCount n) := by
  rw [overpartitionCount_eq_sum_two_pow]
  exact Finset.even_sum _ fun p _ ↦ even_two_pow_toFinset_card hn p

/-! ### Overpartitions into Odd Parts -/

/-- A pair `(p, S)` is an odd overpartition of `n` if `p ∈ odds n` and `S ⊆ p.parts.toFinset`. -/
@[expose] def IsOddOverpartition {n : ℕ} (p : Nat.Partition n) (S : Finset ℕ) : Prop :=
  p ∈ odds n ∧ S ⊆ p.parts.toFinset

theorem IsOddOverpartition_def {n : ℕ} (p : Nat.Partition n) (S : Finset ℕ) :
    IsOddOverpartition p S ↔ p ∈ odds n ∧ S ⊆ p.parts.toFinset := Iff.rfl

@[simp, grind =]
theorem isOddOverpartition_iff {n : ℕ} {p : Nat.Partition n} {S : Finset ℕ} :
    IsOddOverpartition p S ↔ p ∈ odds n ∧ S ⊆ p.parts.toFinset := Iff.rfl

/-- Decidability of `Nat.Partition.IsOddOverpartition`. -/
instance instDecidableIsOddOverpartition {n : ℕ} (p : Nat.Partition n) (S : Finset ℕ) :
    Decidable (IsOddOverpartition p S) :=
  inferInstanceAs (Decidable (p ∈ odds n ∧ S ⊆ p.parts.toFinset))

/-- The finite set of all overpartitions of `n` into odd parts. -/
@[expose] def oddOverpartitions (n : ℕ) : Finset (Nat.Partition n × Finset ℕ) :=
  ((odds n).sigma fun p ↦ p.parts.toFinset.powerset).map
    ⟨fun x ↦ (x.1, x.2), fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; rfl⟩

theorem oddOverpartitions_def (n : ℕ) :
    oddOverpartitions n =
      ((odds n).sigma fun p ↦ p.parts.toFinset.powerset).map
        ⟨fun x ↦ (x.1, x.2), fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; rfl⟩ :=
  rfl

@[simp, grind =]
theorem mem_oddOverpartitions {n : ℕ} {x : Nat.Partition n × Finset ℕ} :
    x ∈ oddOverpartitions n ↔ IsOddOverpartition x.1 x.2 := by
  rw [oddOverpartitions_def, Finset.mem_map]
  constructor
  · rintro ⟨⟨p, S⟩, hmem, rfl⟩
    simp only [Finset.mem_sigma, Finset.mem_powerset] at hmem; exact hmem
  · intro hx
    exact ⟨⟨x.1, x.2⟩, by simpa [Finset.mem_sigma, Finset.mem_powerset] using hx, rfl⟩

/-- The counting function `\overline{p}_o(n)` of overpartitions of `n` into odd parts. -/
@[expose] def oddOverpartitionCount (n : ℕ) : ℕ := (oddOverpartitions n).card

theorem oddOverpartitionCount_def (n : ℕ) :
    oddOverpartitionCount n = (oddOverpartitions n).card := rfl

/-- Canonical bijection splitting an odd overpartition `(p, S)` of `n` into a partition of `k` into
distinct odd parts and a partition of `n - k` into odd parts. -/
def oddOverpartitionsEquiv (n : ℕ) :
    {x // x ∈ oddOverpartitions n} ≃
      Σ k : Fin (n + 1), {p // p ∈ oddDistincts k.val} × {q // q ∈ odds (n - k.val)} where
  toFun x :=
    have hx := mem_oddOverpartitions.mp x.property
    have hodd : ∀ a ∈ x.val.1.parts, ¬ Even a := by simpa [odds, restricted] using hx.1
    have hle : x.val.2.val ≤ x.val.1.parts := val_le_parts_of_subset hx.2
    have hadd := sum_sub_add_of_le hle
    let k : Fin (n + 1) := ⟨x.val.2.val.sum, Nat.lt_succ_of_le (by
      have := x.val.1.parts_sum; omega)⟩
    let d : Nat.Partition k.val :=
      ⟨x.val.2.val, fun hi ↦ x.val.1.parts_pos (Multiset.mem_toFinset.mp (hx.2 hi)), rfl⟩
    let q : Nat.Partition (n - k.val) :=
      ⟨x.val.1.parts - x.val.2.val,
        fun hi ↦ x.val.1.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) hi),
        by change (x.val.1.parts - x.val.2.val).sum = n - x.val.2.val.sum
           have := x.val.1.parts_sum; omega⟩
    ⟨k, ⟨d, Finset.mem_inter.mpr ⟨by
        simp only [odds, restricted, Finset.mem_filter, Finset.mem_univ, true_and]
        exact fun a ha ↦ hodd a (Multiset.mem_toFinset.mp (hx.2 ha)),
        by simp [distincts, d, x.val.2.nodup]⟩⟩,
      ⟨q, by
        simp only [odds, restricted, Finset.mem_filter, Finset.mem_univ, true_and]
        exact fun a ha ↦ hodd a (Multiset.mem_of_le (Multiset.sub_le_self _ _) ha)⟩⟩
  invFun y :=
    have hk : y.1.val ≤ n := Nat.lt_succ_iff.mp y.1.isLt
    have hd_odd : ∀ a ∈ y.2.1.val.parts, ¬ Even a := by
      simpa [odds, restricted] using (Finset.mem_inter.mp y.2.1.property).1
    have hq_odd : ∀ a ∈ y.2.2.val.parts, ¬ Even a := by
      simpa [odds, restricted] using y.2.2.property
    let p : Nat.Partition n :=
      ⟨y.2.1.val.parts + y.2.2.val.parts,
        fun hi ↦ (Multiset.mem_add.mp hi).elim y.2.1.val.parts_pos y.2.2.val.parts_pos,
        by rw [Multiset.sum_add, y.2.1.val.parts_sum, y.2.2.val.parts_sum, Nat.add_sub_of_le hk]⟩
    ⟨(p, y.2.1.val.parts.toFinset), mem_oddOverpartitions.mpr ⟨by
      simp only [odds, restricted, Finset.mem_filter, Finset.mem_univ, true_and]
      exact fun a ha ↦ (Multiset.mem_add.mp ha).elim (hd_odd a) (hq_odd a),
      fun a ha ↦ Multiset.mem_toFinset.mpr
        (Multiset.mem_add.mpr (Or.inl (Multiset.mem_toFinset.mp ha)))⟩⟩
  left_inv x := by
    obtain ⟨⟨p, S⟩, hx⟩ := x
    have hle := val_le_parts_of_subset (mem_oddOverpartitions.mp hx).2
    refine Subtype.ext (Prod.ext (Partition.ext ?_) ?_)
    · dsimp; rw [add_comm, Multiset.sub_add_cancel hle]
    · dsimp; ext a; simp
  right_inv y := by
    obtain ⟨k, ⟨d, hd⟩, ⟨q, hq⟩⟩ := y
    have hnodup : d.parts.Nodup := by
      have h := (Finset.mem_inter.mp hd).2
      simp only [distincts, Finset.mem_filter, Finset.mem_univ, true_and] at h; exact h
    have hdedup : d.parts.dedup = d.parts := Multiset.dedup_eq_self.mpr hnodup
    refine sigma_sub_both_ext (Fin.ext ?_) ?_ ?_
    · dsimp; rw [hdedup, d.parts_sum]
    · dsimp; exact hdedup
    · dsimp; rw [hdedup, add_tsub_cancel_left]

@[simp]
theorem oddOverpartitionsEquiv_apply_fst_val (n : ℕ) (x : {x // x ∈ oddOverpartitions n}) :
    (oddOverpartitionsEquiv n x).1.val = x.val.2.sum id := by
  dsimp [oddOverpartitionsEquiv]
  change x.val.2.val.sum = (x.val.2.val.map id).sum; rw [Multiset.map_id]

@[simp]
theorem oddOverpartitionsEquiv_apply_snd_fst_parts (n : ℕ) (x : {x // x ∈ oddOverpartitions n}) :
    (oddOverpartitionsEquiv n x).2.1.val.parts = x.val.2.val := by dsimp [oddOverpartitionsEquiv]

@[simp]
theorem oddOverpartitionsEquiv_apply_snd_snd_parts (n : ℕ) (x : {x // x ∈ oddOverpartitions n}) :
    (oddOverpartitionsEquiv n x).2.2.val.parts = x.val.1.parts - x.val.2.val := by
  dsimp [oddOverpartitionsEquiv]

@[simp]
theorem oddOverpartitionsEquiv_symm_apply_fst_parts (n : ℕ)
    (y : Σ k : Fin (n + 1), {p // p ∈ oddDistincts k.val} × {q // q ∈ odds (n - k.val)}) :
    ((oddOverpartitionsEquiv n).symm y).val.1.parts = y.2.1.val.parts + y.2.2.val.parts := by
  dsimp [oddOverpartitionsEquiv]

@[simp]
theorem oddOverpartitionsEquiv_symm_apply_snd (n : ℕ)
    (y : Σ k : Fin (n + 1), {p // p ∈ oddDistincts k.val} × {q // q ∈ odds (n - k.val)}) :
    ((oddOverpartitionsEquiv n).symm y).val.2 = y.2.1.val.parts.toFinset := by
  dsimp [oddOverpartitionsEquiv]

/-- Cauchy convolution formula expressing `\overline{p}_o(n)` via `oddDistincts` and `odds`. -/
theorem oddOverpartitionCount_eq_sum_oddDistincts_mul_odds (n : ℕ) :
    oddOverpartitionCount n =
      ∑ k ∈ Finset.range (n + 1), (oddDistincts k).card * (odds (n - k)).card := by
  rw [oddOverpartitionCount_def, ← Fintype.card_coe, Fintype.card_congr (oddOverpartitionsEquiv n),
    Fintype.card_sigma]
  simp only [Fintype.card_prod, Fintype.card_coe]
  exact Fin.sum_univ_eq_sum_range (fun k ↦ (oddDistincts k).card * (odds (n - k)).card) (n + 1)

/-- Antidiagonal convolution formula for `\overline{p}_o(n)` via `oddDistincts` and `odds`. -/
theorem oddOverpartitionCount_eq_sum_antidiagonal (n : ℕ) :
    oddOverpartitionCount n =
      ∑ x ∈ Finset.antidiagonal n, (oddDistincts x.1).card * (odds x.2).card := by
  rw [oddOverpartitionCount_eq_sum_oddDistincts_mul_odds,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ (oddDistincts a).card * (odds b).card)]

/-- Antidiagonal convolution formula for `\overline{p}_o(n)` via `distincts` and `oddDistincts`,
obtained from Euler's partition theorem (`card_odds_eq_card_distincts`). -/
theorem oddOverpartitionCount_eq_sum_antidiagonal_distincts (n : ℕ) :
    oddOverpartitionCount n =
      ∑ x ∈ Finset.antidiagonal n, (distincts x.1).card * (oddDistincts x.2).card := by
  rw [oddOverpartitionCount_eq_sum_antidiagonal, ← Finset.Nat.sum_antidiagonal_swap]
  refine Finset.sum_congr rfl fun ⟨a, b⟩ _ ↦ ?_
  simp only [Prod.fst_swap, Prod.snd_swap]; rw [card_odds_eq_card_distincts, mul_comm]

/-- Cauchy convolution formula expressing `\overline{p}_o(n)` via `distincts` and `oddDistincts`. -/
theorem oddOverpartitionCount_eq_sum_distincts_mul_oddDistincts (n : ℕ) :
    oddOverpartitionCount n =
      ∑ k ∈ Finset.range (n + 1), (distincts k).card * (oddDistincts (n - k)).card := by
  rw [oddOverpartitionCount_eq_sum_antidiagonal_distincts,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ (distincts a).card * (oddDistincts b).card)]

/-- Fiberwise formula expressing `\overline{p}_o(n)` as `∑ p ∈ odds n, 2 ^ p.parts.toFinset.card`.
-/
theorem oddOverpartitionCount_eq_sum_two_pow (n : ℕ) :
    oddOverpartitionCount n = ∑ p ∈ odds n, 2 ^ p.parts.toFinset.card := by
  rw [oddOverpartitionCount_def, oddOverpartitions_def, Finset.card_map, Finset.card_sigma]
  exact Finset.sum_congr rfl fun p _ ↦ Finset.card_powerset _

/-- For every positive integer `n`, the odd overpartition count `\overline{p}_o(n)` is even. -/
theorem even_oddOverpartitionCount_of_pos {n : ℕ} (hn : 0 < n) :
    Even (oddOverpartitionCount n) := by
  rw [oddOverpartitionCount_eq_sum_two_pow]
  exact Finset.even_sum _ fun p _ ↦ even_two_pow_toFinset_card hn p

/-- For every positive integer `n`, `\overline{p}_o(n) % 2 = 0`. -/
theorem oddOverpartitionCount_mod_two_of_pos {n : ℕ} (hn : 0 < n) :
    oddOverpartitionCount n % 2 = 0 :=
  Nat.even_iff.mp (even_oddOverpartitionCount_of_pos hn)

/-! ### Partitions with Odd Parts Distinct (`pod`) -/

/-- A partition `p` satisfies `IsOddDistinctPart` if every odd part occurs at most once. -/
@[expose] def IsOddDistinctPart {n : ℕ} (p : Nat.Partition n) : Prop :=
  ∀ a ∈ p.parts, Odd a → p.parts.count a ≤ 1

theorem IsOddDistinctPart_def {n : ℕ} (p : Nat.Partition n) :
    IsOddDistinctPart p ↔ ∀ a ∈ p.parts, Odd a → p.parts.count a ≤ 1 := Iff.rfl

@[simp, grind =]
theorem isOddDistinctPart_iff {n : ℕ} {p : Nat.Partition n} :
    IsOddDistinctPart p ↔ ∀ a ∈ p.parts, Odd a → p.parts.count a ≤ 1 := Iff.rfl

/-- Decidability of `Nat.Partition.IsOddDistinctPart`. -/
instance instDecidableIsOddDistinctPart {n : ℕ} (p : Nat.Partition n) :
    Decidable (IsOddDistinctPart p) :=
  inferInstanceAs (Decidable (∀ a ∈ p.parts, Odd a → p.parts.count a ≤ 1))

/-- The finite set of partitions of `n` in which odd parts are distinct. -/
@[expose] def oddDistinctParts (n : ℕ) : Finset (Nat.Partition n) :=
  Finset.univ.filter IsOddDistinctPart

theorem oddDistinctParts_def (n : ℕ) :
    oddDistinctParts n = Finset.univ.filter IsOddDistinctPart := rfl

@[simp, grind =]
theorem mem_oddDistinctParts {n : ℕ} {p : Nat.Partition n} :
    p ∈ oddDistinctParts n ↔ IsOddDistinctPart p := by simp [oddDistinctParts_def]

/-- The counting function `\mathrm{pod}(n)` of partitions of `n` with odd parts distinct. -/
@[expose] def podCount (n : ℕ) : ℕ := (oddDistinctParts n).card

theorem podCount_def (n : ℕ) : podCount n = (oddDistinctParts n).card := rfl

/-- Canonical bijection splitting a partition of `n` with odd parts distinct into its distinct odd
parts (summing to `k` with `n - k` even) and the halving of its even parts. -/
def oddDistinctPartsEquiv (n : ℕ) :
    {p // p ∈ oddDistinctParts n} ≃
      Σ k : {k : Fin (n + 1) // Even (n - k.val)},
        {d // d ∈ oddDistincts k.val.val} × Nat.Partition ((n - k.val.val) / 2) where
  toFun x :=
    let y := paritySplitEquiv n x.val
    have hp := mem_oddDistinctParts.mp x.property
    ⟨y.1, ⟨y.2.1.val, Finset.mem_inter.mpr ⟨y.2.1.property, by
      simp only [distincts, Finset.mem_filter, Finset.mem_univ, true_and,
        Multiset.nodup_iff_count_le_one]
      intro a
      by_cases ha : a ∈ x.val.parts.filter (¬ Even ·)
      · exact (Multiset.count_le_of_le a (Multiset.filter_le _ x.val.parts)).trans
          (hp a (Multiset.mem_of_mem_filter ha)
            (Nat.not_even_iff_odd.mp (Multiset.mem_filter.mp ha).2))
      · exact (Multiset.count_eq_zero_of_notMem ha).trans_le (Nat.zero_le 1)⟩⟩, y.2.2⟩
  invFun y :=
    have hd_nodup : y.2.1.val.parts.Nodup := by
      have h := (Finset.mem_inter.mp y.2.1.property).2
      simp only [distincts, Finset.mem_filter, Finset.mem_univ, true_and] at h; exact h
    ⟨(paritySplitEquiv n).symm ⟨y.1, ⟨y.2.1.val, (Finset.mem_inter.mp y.2.1.property).1⟩, y.2.2⟩, by
      rw [mem_oddDistinctParts, isOddDistinctPart_iff]
      intro a _ ha_odd
      have hnot : a ∉ y.2.2.parts.map (2 * ·) := by
        rw [Multiset.mem_map]; rintro ⟨b, _, rfl⟩
        exact (Nat.not_even_iff_odd.mpr ha_odd) (even_two_mul b)
      change (y.2.1.val.parts + y.2.2.parts.map (2 * ·)).count a ≤ 1
      rw [Multiset.count_add, Multiset.count_eq_zero_of_notMem hnot, add_zero]
      exact Multiset.nodup_iff_count_le_one.mp hd_nodup a⟩
  left_inv x := Subtype.ext ((paritySplitEquiv n).left_inv x.val)
  right_inv y := by
    obtain ⟨⟨k, hk⟩, ⟨d, hd⟩, q⟩ := y
    have hd_odd : ∀ a ∈ d.parts, ¬ Even a := by
      simpa [odds, restricted] using (Finset.mem_inter.mp hd).1
    have hfilt_odd := filter_not_even_add_two_mul (q := q.parts) hd_odd
    have hfilt_even := filter_even_add_two_mul (q := q.parts) hd_odd
    refine sigma_sub_left_ext (Subtype.ext (Fin.ext ?_)) hfilt_odd ?_
    · change ((d.parts + q.parts.map (2 * ·)).filter (¬ Even ·)).sum = k.val
      rw [hfilt_odd, d.parts_sum]
    · change ((d.parts + q.parts.map (2 * ·)).filter Even).map (· / 2) = q.parts
      rw [hfilt_even, map_div_two_map_two_mul]

@[simp]
theorem oddDistinctPartsEquiv_apply_fst_val (n : ℕ) (x : {p // p ∈ oddDistinctParts n}) :
    (oddDistinctPartsEquiv n x).1.val.val = (x.val.parts.filter (¬ Even ·)).sum := by
  dsimp [oddDistinctPartsEquiv, paritySplitEquiv]; rfl

@[simp]
theorem oddDistinctPartsEquiv_apply_snd_fst_parts (n : ℕ) (x : {p // p ∈ oddDistinctParts n}) :
    (oddDistinctPartsEquiv n x).2.1.val.parts = x.val.parts.filter (¬ Even ·) := by
  dsimp [oddDistinctPartsEquiv, paritySplitEquiv]; rfl

@[simp]
theorem oddDistinctPartsEquiv_apply_snd_snd_parts (n : ℕ) (x : {p // p ∈ oddDistinctParts n}) :
    (oddDistinctPartsEquiv n x).2.2.parts = (x.val.parts.filter Even).map (· / 2) := by
  dsimp [oddDistinctPartsEquiv, paritySplitEquiv]; rfl

@[simp]
theorem oddDistinctPartsEquiv_symm_apply_parts (n : ℕ)
    (y : Σ k : {k : Fin (n + 1) // Even (n - k.val)},
      {d // d ∈ oddDistincts k.val.val} × Nat.Partition ((n - k.val.val) / 2)) :
    ((oddDistinctPartsEquiv n).symm y).val.parts = y.2.1.val.parts + y.2.2.parts.map (2 * ·) := by
  dsimp [oddDistinctPartsEquiv, paritySplitEquiv]; rfl

/-- Antidiagonal convolution formula for `\mathrm{pod}(n)`. -/
theorem podCount_eq_sum_antidiagonal (n : ℕ) :
    podCount n =
      ∑ x ∈ Finset.antidiagonal n,
        (oddDistincts x.1).card *
          (if Even x.2 then Fintype.card (Nat.Partition (x.2 / 2)) else 0) := by
  rw [podCount_def, ← Fintype.card_coe, Fintype.card_congr (oddDistinctPartsEquiv n),
    Fintype.card_sigma]
  simp only [Fintype.card_prod, Fintype.card_coe]
  exact sum_subtype_even_eq_antidiagonal n (fun a ↦ (oddDistincts a).card)
    (fun m ↦ Fintype.card (Nat.Partition m))

/-! ### Partitions with Even Parts Distinct (`ped`) -/

/-- A partition `p` satisfies `IsEvenDistinctPart` if every even part occurs at most once. -/
@[expose] def IsEvenDistinctPart {n : ℕ} (p : Nat.Partition n) : Prop :=
  ∀ a ∈ p.parts, Even a → p.parts.count a ≤ 1

theorem IsEvenDistinctPart_def {n : ℕ} (p : Nat.Partition n) :
    IsEvenDistinctPart p ↔ ∀ a ∈ p.parts, Even a → p.parts.count a ≤ 1 := Iff.rfl

@[simp, grind =]
theorem isEvenDistinctPart_iff {n : ℕ} {p : Nat.Partition n} :
    IsEvenDistinctPart p ↔ ∀ a ∈ p.parts, Even a → p.parts.count a ≤ 1 := Iff.rfl

/-- Decidability of `Nat.Partition.IsEvenDistinctPart`. -/
instance instDecidableIsEvenDistinctPart {n : ℕ} (p : Nat.Partition n) :
    Decidable (IsEvenDistinctPart p) :=
  inferInstanceAs (Decidable (∀ a ∈ p.parts, Even a → p.parts.count a ≤ 1))

/-- The finite set of partitions of `n` in which even parts are distinct. -/
@[expose] def evenDistinctParts (n : ℕ) : Finset (Nat.Partition n) :=
  Finset.univ.filter IsEvenDistinctPart

theorem evenDistinctParts_def (n : ℕ) :
    evenDistinctParts n = Finset.univ.filter IsEvenDistinctPart := rfl

@[simp, grind =]
theorem mem_evenDistinctParts {n : ℕ} {p : Nat.Partition n} :
    p ∈ evenDistinctParts n ↔ IsEvenDistinctPart p := by simp [evenDistinctParts_def]

/-- The counting function `\mathrm{ped}(n)` of partitions of `n` with even parts distinct. -/
@[expose] def pedCount (n : ℕ) : ℕ := (evenDistinctParts n).card

theorem pedCount_def (n : ℕ) : pedCount n = (evenDistinctParts n).card := rfl

/-- Canonical bijection splitting a partition of `n` with even parts distinct into its odd parts
(summing to `k` with `n - k` even) and the halving of its distinct even parts. -/
def evenDistinctPartsEquiv (n : ℕ) :
    {p // p ∈ evenDistinctParts n} ≃
      Σ k : {k : Fin (n + 1) // Even (n - k.val)},
        {o // o ∈ odds k.val.val} × {d // d ∈ distincts ((n - k.val.val) / 2)} where
  toFun x :=
    let y := paritySplitEquiv n x.val
    have hp := mem_evenDistinctParts.mp x.property
    have heParts_nodup : (x.val.parts.filter Even).Nodup := by
      rw [Multiset.nodup_iff_count_le_one]; intro a
      by_cases ha : a ∈ x.val.parts.filter Even
      · exact (Multiset.count_le_of_le a (Multiset.filter_le Even x.val.parts)).trans
          (hp a (Multiset.mem_of_mem_filter ha) (Multiset.mem_filter.mp ha).2)
      · exact (Multiset.count_eq_zero_of_notMem ha).trans_le (Nat.zero_le 1)
    ⟨y.1, y.2.1, ⟨y.2.2, by
      simp only [distincts, Finset.mem_filter, Finset.mem_univ, true_and]
      refine Multiset.Nodup.map_on (fun a ha b hb hab ↦ ?_) heParts_nodup
      obtain ⟨m₁, rfl⟩ := (Multiset.mem_filter.mp ha).2
      obtain ⟨m₂, rfl⟩ := (Multiset.mem_filter.mp hb).2; omega⟩⟩
  invFun y :=
    have ho_odd : ∀ a ∈ y.2.1.val.parts, ¬ Even a := by
      simpa [odds, restricted] using y.2.1.property
    have hd_nodup : y.2.2.val.parts.Nodup := by
      have h := y.2.2.property
      simp only [distincts, Finset.mem_filter, Finset.mem_univ, true_and] at h; exact h
    ⟨(paritySplitEquiv n).symm ⟨y.1, y.2.1, y.2.2.val⟩, by
      rw [mem_evenDistinctParts, isEvenDistinctPart_iff]
      intro a _ ha_even
      have hnot : a ∉ y.2.1.val.parts := fun ha ↦ ho_odd a ha ha_even
      change (y.2.1.val.parts + y.2.2.val.parts.map (2 * ·)).count a ≤ 1
      rw [Multiset.count_add, Multiset.count_eq_zero_of_notMem hnot, zero_add]
      exact Multiset.nodup_iff_count_le_one.mp (hd_nodup.map fun _ _ h ↦ by omega) a⟩
  left_inv x := Subtype.ext ((paritySplitEquiv n).left_inv x.val)
  right_inv y := by
    obtain ⟨⟨k, hk⟩, ⟨o, ho⟩, ⟨d, hd⟩⟩ := y
    have ho_odd : ∀ a ∈ o.parts, ¬ Even a := by simpa [odds, restricted] using ho
    have hfilt_odd := filter_not_even_add_two_mul (q := d.parts) ho_odd
    have hfilt_even := filter_even_add_two_mul (q := d.parts) ho_odd
    refine sigma_sub_both_ext (Subtype.ext (Fin.ext ?_)) hfilt_odd ?_
    · change ((o.parts + d.parts.map (2 * ·)).filter (¬ Even ·)).sum = k.val
      rw [hfilt_odd, o.parts_sum]
    · change ((o.parts + d.parts.map (2 * ·)).filter Even).map (· / 2) = d.parts
      rw [hfilt_even, map_div_two_map_two_mul]

@[simp]
theorem evenDistinctPartsEquiv_apply_fst_val (n : ℕ) (x : {p // p ∈ evenDistinctParts n}) :
    (evenDistinctPartsEquiv n x).1.val.val = (x.val.parts.filter (¬ Even ·)).sum := by
  dsimp [evenDistinctPartsEquiv, paritySplitEquiv]; rfl

@[simp]
theorem evenDistinctPartsEquiv_apply_snd_fst_parts (n : ℕ) (x : {p // p ∈ evenDistinctParts n}) :
    (evenDistinctPartsEquiv n x).2.1.val.parts = x.val.parts.filter (¬ Even ·) := by
  dsimp [evenDistinctPartsEquiv, paritySplitEquiv]; rfl

@[simp]
theorem evenDistinctPartsEquiv_apply_snd_snd_parts (n : ℕ) (x : {p // p ∈ evenDistinctParts n}) :
    (evenDistinctPartsEquiv n x).2.2.val.parts = (x.val.parts.filter Even).map (· / 2) := by
  dsimp [evenDistinctPartsEquiv, paritySplitEquiv]; rfl

@[simp]
theorem evenDistinctPartsEquiv_symm_apply_parts (n : ℕ)
    (y : Σ k : {k : Fin (n + 1) // Even (n - k.val)},
      {o // o ∈ odds k.val.val} × {d // d ∈ distincts ((n - k.val.val) / 2)}) :
    ((evenDistinctPartsEquiv n).symm y).val.parts =
      y.2.1.val.parts + y.2.2.val.parts.map (2 * ·) := by
  dsimp [evenDistinctPartsEquiv, paritySplitEquiv]; rfl

/-- Antidiagonal convolution formula for `\mathrm{ped}(n)`. -/
theorem pedCount_eq_sum_antidiagonal (n : ℕ) :
    pedCount n =
      ∑ x ∈ Finset.antidiagonal n,
        (odds x.1).card * (if Even x.2 then (distincts (x.2 / 2)).card else 0) := by
  rw [pedCount_def, ← Fintype.card_coe, Fintype.card_congr (evenDistinctPartsEquiv n),
    Fintype.card_sigma]
  simp only [Fintype.card_prod, Fintype.card_coe]
  exact sum_subtype_even_eq_antidiagonal n (fun a ↦ (odds a).card) (fun m ↦ (distincts m).card)

/-! ### Partitions with Parts `≢ 2 (mod 4)` and Distinct Bipartitions -/

/-- The finite set of partitions of `n` having no part congruent to `2` modulo `4`. -/
@[expose] def notTwoModFour (n : ℕ) : Finset (Nat.Partition n) :=
  restricted n (fun a ↦ a % 4 ≠ 2)

theorem notTwoModFour_def (n : ℕ) : notTwoModFour n = restricted n (fun a ↦ a % 4 ≠ 2) := rfl

@[simp, grind =]
theorem mem_notTwoModFour {n : ℕ} {p : Nat.Partition n} :
    p ∈ notTwoModFour n ↔ ∀ a ∈ p.parts, a % 4 ≠ 2 := by simp [notTwoModFour_def, restricted]

/-- The counting function `P_2(n)` of partitions of `n` with parts `≢ 2 (mod 4)`. -/
@[expose] def notTwoModFourCount (n : ℕ) : ℕ := (notTwoModFour n).card

theorem notTwoModFourCount_def (n : ℕ) : notTwoModFourCount n = (notTwoModFour n).card := rfl

/-- The finite set of bipartitions of `n` into distinct parts. -/
@[expose] def distinctBipartitions (n : ℕ) :
    Finset ((k : Fin (n + 1)) × Nat.Partition k.val × Nat.Partition (n - k.val)) :=
  (Finset.univ : Finset (Fin (n + 1))).sigma fun k ↦ distincts k.val ×ˢ distincts (n - k.val)

theorem distinctBipartitions_def (n : ℕ) :
    distinctBipartitions n =
      (Finset.univ : Finset (Fin (n + 1))).sigma fun k ↦ distincts k.val ×ˢ distincts (n - k.val) :=
  rfl

@[simp, grind =]
theorem mem_distinctBipartitions {n : ℕ}
    {x : (k : Fin (n + 1)) × Nat.Partition k.val × Nat.Partition (n - k.val)} :
    x ∈ distinctBipartitions n ↔ x.2.1 ∈ distincts x.1.val ∧ x.2.2 ∈ distincts (n - x.1.val) := by
  simp [distinctBipartitions_def]

/-- The counting function `\overline{q}(n)` of bipartitions of `n` into distinct parts. -/
@[expose] def distinctBipartitionCount (n : ℕ) : ℕ := (distinctBipartitions n).card

theorem distinctBipartitionCount_def (n : ℕ) :
    distinctBipartitionCount n = (distinctBipartitions n).card := rfl

/-- Convolution formula for `\overline{q}(n)` over `Finset.range (n + 1)`. -/
theorem distinctBipartitionCount_eq_sum_range (n : ℕ) :
    distinctBipartitionCount n =
      ∑ k ∈ Finset.range (n + 1), (distincts k).card * (distincts (n - k)).card := by
  rw [distinctBipartitionCount_def, distinctBipartitions_def, Finset.card_sigma]
  simp only [Finset.card_product]
  exact Fin.sum_univ_eq_sum_range (fun k ↦ (distincts k).card * (distincts (n - k)).card) (n + 1)

/-- Convolution formula for `\overline{q}(n)` in antidiagonal form. -/
theorem distinctBipartitionCount_eq_sum_antidiagonal (n : ℕ) :
    distinctBipartitionCount n =
      ∑ x ∈ Finset.antidiagonal n, (distincts x.1).card * (distincts x.2).card := by
  rw [distinctBipartitionCount_eq_sum_range,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ (distincts a).card * (distincts b).card)]

/-! ### Non-Vacuity Witnesses and Small Exact Evaluations -/

/-- Non-vacuity and non-tautology witness for `IsOverpartition` at `n = 4`. -/
theorem exists_isOverpartition_and_not_four :
    (∃ p : Nat.Partition 4, ∃ S : Finset ℕ, IsOverpartition p S) ∧
      (∃ p : Nat.Partition 4, ∃ S : Finset ℕ, ¬ IsOverpartition p S) := by
  refine ⟨⟨indiscrete 4, {4}, ?_⟩, ⟨indiscrete 4, {1}, ?_⟩⟩ <;> simp

/-- Non-vacuity and non-tautology witness for `IsOddOverpartition` at `n = 3`. -/
theorem exists_isOddOverpartition_and_not_three :
    (∃ p : Nat.Partition 3, ∃ S : Finset ℕ, IsOddOverpartition p S) ∧
      (∃ p : Nat.Partition 3, ∃ S : Finset ℕ, ¬ IsOddOverpartition p S) := by
  refine ⟨⟨indiscrete 3, {3}, ?_⟩, ⟨ofList 3 [2, 1] (by decide) rfl, ∅, ?_⟩⟩
  · simp only [isOddOverpartition_iff, odds, restricted, Finset.mem_filter, Finset.mem_univ,
      true_and, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, indiscrete_parts,
      Multiset.mem_singleton, forall_eq, Multiset.toFinset_singleton, Finset.Subset.refl,
      and_true]
    decide
  · simp [odds, restricted, ofList]

/-- Non-vacuity and non-tautology witness for `IsOddDistinctPart` at `n = 4`. -/
theorem exists_isOddDistinctPart_and_not_four :
    (∃ p : Nat.Partition 4, IsOddDistinctPart p) ∧
      (∃ p : Nat.Partition 4, ¬ IsOddDistinctPart p) := by
  refine ⟨⟨indiscrete 4, fun a ha ho ↦ ?_⟩, ⟨ofList 4 [2, 1, 1] (by decide) rfl, fun h ↦ ?_⟩⟩
  · simp only [indiscrete_parts (by decide : (4 : ℕ) ≠ 0), Multiset.mem_singleton] at ha
    subst ha; exact absurd ho (by decide)
  · have hcnt := h 1 (by simp [ofList]) (by decide)
    have hval : (ofList 4 [2, 1, 1] (by decide) rfl).parts.count 1 = 2 := by
      change Multiset.count 1 (↑[2, 1, 1] : Multiset ℕ) = 2; decide
    omega

/-- Non-vacuity and non-tautology witness for `IsEvenDistinctPart` at `n = 4`. -/
theorem exists_isEvenDistinctPart_and_not_four :
    (∃ p : Nat.Partition 4, IsEvenDistinctPart p) ∧
      (∃ p : Nat.Partition 4, ¬ IsEvenDistinctPart p) := by
  refine ⟨⟨indiscrete 4, fun a ha _ ↦ ?_⟩, ⟨ofList 4 [2, 2] (by decide) rfl, fun h ↦ ?_⟩⟩
  · simp only [indiscrete_parts (by decide : (4 : ℕ) ≠ 0), Multiset.mem_singleton] at ha
    subst ha; simp
  · have hcnt := h 2 (by simp [ofList]) (by decide)
    have hval : (ofList 4 [2, 2] (by decide) rfl).parts.count 2 = 2 := by
      change Multiset.count 2 (↑[2, 2] : Multiset ℕ) = 2; decide
    omega

/-- Non-vacuity and non-tautology witness for `notTwoModFour` at `n = 4`. -/
theorem exists_mem_notTwoModFour_and_not_four :
    (∃ p : Nat.Partition 4, p ∈ notTwoModFour 4) ∧
      (∃ p : Nat.Partition 4, p ∉ notTwoModFour 4) := by
  refine ⟨⟨indiscrete 4, ?_⟩, ⟨ofList 4 [2, 2] (by decide) rfl, ?_⟩⟩ <;> simp [ofList]

@[simp]
theorem overpartitionCount_zero : overpartitionCount 0 = 1 := by
  rw [overpartitionCount_eq_sum_two_pow]; simp

@[simp]
theorem overpartitionCount_one : overpartitionCount 1 = 2 := by
  rw [overpartitionCount_eq_sum_two_pow]; simp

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

/-- Exact evaluation `\overline{p}(2) = 4`. -/
theorem overpartitionCount_two : overpartitionCount 2 = 4 := by
  rw [overpartitionCount_eq_sum_two_pow, sum_two_pow_eq_sum_image_sort, image_sort_parts_two]
  decide

/-- Exact evaluation `\overline{p}(3) = 8`. -/
theorem overpartitionCount_three : overpartitionCount 3 = 8 := by
  rw [overpartitionCount_eq_sum_two_pow, sum_two_pow_eq_sum_image_sort, image_sort_parts_three]
  decide

@[simp]
theorem oddOverpartitionCount_zero : oddOverpartitionCount 0 = 1 := by
  rw [oddOverpartitionCount_eq_sum_two_pow,
    show odds 0 = {default} by ext p; simp [odds, restricted, Subsingleton.elim p default]]; simp

@[simp]
theorem oddOverpartitionCount_one : oddOverpartitionCount 1 = 2 := by
  rw [oddOverpartitionCount_eq_sum_two_pow,
    show odds 1 = {default} by ext p; simp [odds, restricted, Subsingleton.elim p default]]; simp

/-- Exact evaluation `\overline{p}_o(2) = 2`. -/
theorem oddOverpartitionCount_two : oddOverpartitionCount 2 = 2 := by
  rw [oddOverpartitionCount_eq_sum_two_pow, sum_two_pow_eq_sum_image_sort]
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
  rw [himg]; decide

@[simp]
theorem podCount_zero : podCount 0 = 1 := by
  rw [podCount_def,
    show oddDistinctParts 0 = {default} by ext p; simp [Subsingleton.elim p default],
    Finset.card_singleton]

@[simp]
theorem pedCount_zero : pedCount 0 = 1 := by
  rw [pedCount_def,
    show evenDistinctParts 0 = {default} by ext p; simp [Subsingleton.elim p default],
    Finset.card_singleton]

@[simp]
theorem notTwoModFourCount_zero : notTwoModFourCount 0 = 1 := by
  rw [notTwoModFourCount_def,
    show notTwoModFour 0 = {default} by ext p; simp [Subsingleton.elim p default],
    Finset.card_singleton]

@[simp]
theorem distinctBipartitionCount_zero : distinctBipartitionCount 0 = 1 := by
  rw [distinctBipartitionCount_eq_sum_range]
  have hd : distincts 0 = {default} := by ext p; simp [distincts, Subsingleton.elim p default]
  simp [hd]

/-- Exact evaluation of the partition number `p(5) = 7`. -/
theorem card_partition_five : Fintype.card (Nat.Partition 5) = 7 := by
  rw [← Finset.card_univ,
    ← Finset.card_image_of_injective Finset.univ (sort_parts_injective (n := 5))]
  have himg :
      (Finset.univ : Finset (Nat.Partition 5)).image (fun μ ↦ μ.parts.sort (· ≥ ·)) =
        {[5], [4, 1], [3, 2], [3, 1, 1], [2, 2, 1], [2, 1, 1, 1], [1, 1, 1, 1, 1]} := by
    ext w
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun ⟨μ, hμ⟩ ↦ hμ ▸ sort_parts_five μ, ?_⟩
    rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
      exact ⟨ofList 5 _ (by decide) rfl, sort_coe_of_pairwise (by decide)⟩
  rw [himg]; decide

end Nat.Partition
