module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Order.Defs.Unbundled

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Deterministic Top-k Selection, Polyhedral Cone Convexity, and Perturbation Stability

This module develops canonical deterministic Top-`k` selection on real vectors `x : Fin n → ℝ`
for `k : ℕ`:

- `Order.topKRel`: the tie-broken descending comparison relation on `Fin n` (`x j < x i`, or
  `x j = x i` and `i ≤ j`), together with its decidable linear order instances.
- `Order.topKFinset` and `Order.topKIndicator`: the selected index finset obtained by sorting
  `Finset.univ` under `Order.topKRel x` and taking the first `k` indices, together with its
  `{0, 1}`-valued indicator vector.
- Complete structural API: cardinality (`Order.card_topKFinset`), indicator bounds and unit-sum
  conservation (`Order.topKIndicator_mem_zero_one`, `Order.sum_topKIndicator`), boundary cases
  `k = 0` and `k = n` (`Order.topKFinset_zero`, `Order.topKFinset_self`), optimality across the
  selection cut (`Order.topKRel_of_mem_of_notMem`, `Order.le_of_mem_topKFinset_of_notMem`), exact
  cut characterization (`Order.topKFinset_eq_iff`), and strict-margin sufficiency
  (`Order.topKFinset_eq_of_strict_margin`, `Order.topKIndicator_eq_of_strict_margin`).
- Polyhedral geometry, stability, and equivariance: unconditional convexity of every Top-`k`
  selection fiber `Order.convex_setOf_topKFinset_eq` (including tie boundaries), convexity of
  strict-margin cones (`Order.convex_setOf_strict_topK`), `ℓ¹`-pair and `ℓ∞`-margin perturbation
  stability (`Order.topKFinset_eq_of_abs_sub_lt`, `Order.topKFinset_eq_of_margin_of_abs_sub_lt`),
  and permutation equivariance (`Order.topKFinset_perm`).

## Main declarations

- `Order.topKRel`, `Order.topKRel_def`, `Order.topKRel_iff`
- `Order.topKFinset`, `Order.topKIndicator`, `Order.topKIndicator_def`, `Order.topKIndicator_apply`
- `Order.card_topKFinset`, `Order.topKIndicator_mem_zero_one`, `Order.topKIndicator_nonneg`,
  `Order.topKIndicator_le_one`, `Order.topKIndicator_eq_one_iff`,
  `Order.topKIndicator_eq_zero_iff`, `Order.sum_topKIndicator`
- `Order.topKFinset_zero`, `Order.topKFinset_self`
- `Order.topKRel_of_mem_of_notMem`, `Order.le_of_mem_topKFinset_of_notMem`
- `Order.topKFinset_eq_iff`, `Order.topKFinset_eq_of_strict_margin`,
  `Order.topKIndicator_eq_of_strict_margin`
- `Order.convex_setOf_topKFinset_eq`, `Order.convex_setOf_strict_topK`,
  `Order.setOf_strict_topK_subset_setOf_topKFinset_eq`
- `Order.topKFinset_eq_of_abs_sub_lt`, `Order.topKFinset_eq_of_margin_of_abs_sub_lt`,
  `Order.topKFinset_perm`, `Order.topKIndicator_perm`

## References

* Sugandha Sharma, Sarthak Chandra, Ila R. Fiete, *Content Addressable Memory Without
  Catastrophic Forgetting by Heteroassociation with a Fixed Scaffold*, arXiv:2202.00159 (2022)
  (source licensed under CC BY 4.0).
-/

namespace Order

section Relation

/-- Tie-broken Top-`k` comparison relation on `Fin n` induced by `x : Fin n → ℝ`: index `i`
precedes `j` (`topKRel x i j`) iff `x j < x i`, or `x j = x i` and `i ≤ j`. -/
@[expose]
public def topKRel {n : ℕ} (x : Fin n → ℝ) (i j : Fin n) : Prop :=
  x j < x i ∨ (x j = x i ∧ i ≤ j)

/-- Definitional unfolding of `topKRel`. -/
public theorem topKRel_def {n : ℕ} (x : Fin n → ℝ) :
    topKRel x = fun i j ↦ x j < x i ∨ (x j = x i ∧ i ≤ j) :=
  rfl

/-- Characterization of `topKRel x i j` in terms of coordinate inequalities and index ties. -/
@[simp, grind =]
public theorem topKRel_iff {n : ℕ} (x : Fin n → ℝ) (i j : Fin n) :
    topKRel x i j ↔ x j < x i ∨ (x j = x i ∧ i ≤ j) :=
  Iff.rfl

/-- Classical decidability of `topKRel x`. -/
public noncomputable instance instDecidableRelTopKRel {n : ℕ} (x : Fin n → ℝ) :
    DecidableRel (topKRel x) :=
  fun _ _ ↦ Classical.propDecidable _

/-- Reflexivity of `topKRel x`. -/
public instance instStdReflTopKRel {n : ℕ} (x : Fin n → ℝ) : Std.Refl (topKRel x) where
  refl _ := Or.inr ⟨rfl, le_rfl⟩

/-- Transitivity of `topKRel x`. -/
public instance instIsTransTopKRel {n : ℕ} (x : Fin n → ℝ) : IsTrans (Fin n) (topKRel x) where
  trans _ _ _ hab hbc := by
    rcases hab with hab | ⟨hab, hab_le⟩ <;> rcases hbc with hbc | ⟨hbc, hbc_le⟩
    · exact Or.inl (lt_trans hbc hab)
    · exact Or.inl (hbc ▸ hab)
    · exact Or.inl (hab ▸ hbc)
    · exact Or.inr ⟨hbc.trans hab, le_trans hab_le hbc_le⟩

/-- Antisymmetry of `topKRel x`. -/
public instance instStdAntisymmTopKRel {n : ℕ} (x : Fin n → ℝ) : Std.Antisymm (topKRel x) where
  antisymm _ _ hab hba := by
    rcases hab with hab | ⟨hab, hab_le⟩ <;> rcases hba with hba | ⟨hba, hba_le⟩
    · exact absurd (lt_trans hab hba) (lt_irrefl _)
    · exact absurd (hba ▸ hab) (lt_irrefl _)
    · exact absurd (hab ▸ hba) (lt_irrefl _)
    · exact le_antisymm hab_le hba_le

/-- Totality of `topKRel x`. -/
public instance instStdTotalTopKRel {n : ℕ} (x : Fin n → ℝ) : Std.Total (topKRel x) where
  total a b := by
    rcases lt_trichotomy (x b) (x a) with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases le_total a b with hab | hba
      · exact Or.inl (Or.inr ⟨h, hab⟩)
      · exact Or.inr (Or.inr ⟨h.symm, hba⟩)
    · exact Or.inr (Or.inl h)

/-- Unbundled linear order instance for `topKRel x` on `Fin n`. -/
public instance instIsLinearOrderTopKRel {n : ℕ} (x : Fin n → ℝ) :
    IsLinearOrder (Fin n) (topKRel x) where

/-- Weak monotonicity of scores under `topKRel x`. -/
public theorem le_of_topKRel {n : ℕ} {x : Fin n → ℝ} {i j : Fin n} (h : topKRel x i j) :
    x j ≤ x i := by
  rcases h with h | ⟨h, _⟩
  · exact le_of_lt h
  · exact le_of_eq h

/-- Preservation of `topKRel` under convex combinations of score vectors. -/
public theorem topKRel_convex_comb {n : ℕ} {x y : Fin n → ℝ} {i j : Fin n}
    (hx : topKRel x i j) (hy : topKRel y i j)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    topKRel (a • x + b • y) i j := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1
    simpa using hy
  · rcases hx with hx_lt | ⟨hx_eq, hij⟩
    · have h1 : a * x j < a * x i := mul_lt_mul_of_pos_left hx_lt ha_pos
      have h2 : b * y j ≤ b * y i := mul_le_mul_of_nonneg_left (le_of_topKRel hy) hb
      exact Or.inl (by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith)
    · rcases hy with hy_lt | ⟨hy_eq, _⟩
      · rcases eq_or_lt_of_le hb with rfl | hb_pos
        · exact Or.inr ⟨by simp [hx_eq], hij⟩
        · have h1 : a * x j = a * x i := by rw [hx_eq]
          have h2 : b * y j < b * y i := mul_lt_mul_of_pos_left hy_lt hb_pos
          exact Or.inl (by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith)
      · exact Or.inr ⟨by simp [hx_eq, hy_eq], hij⟩

end Relation

section Selection

/-- Deterministic Top-`k` index finset of `x : Fin n → ℝ`, obtained by sorting `Finset.univ`
under `topKRel x` and taking the leading `k` indices. -/
noncomputable def topKFinset {n : ℕ} (k : ℕ) (x : Fin n → ℝ) : Finset (Fin n) :=
  (((Finset.univ : Finset (Fin n)).sort (topKRel x)).take k).toFinset

/-- Definitional unfolding of `topKFinset`. -/
theorem topKFinset_def {n : ℕ} (k : ℕ) (x : Fin n → ℝ) :
    topKFinset k x =
      (((Finset.univ : Finset (Fin n)).sort (topKRel x)).take k).toFinset :=
  rfl

/-- Indicator vector `Fin n → ℝ` of `topKFinset k x`, taking `1` on selected indices and `0`
elsewhere. -/
noncomputable def topKIndicator {n : ℕ} (k : ℕ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ if i ∈ topKFinset k x then 1 else 0

/-- Definitional unfolding of `topKIndicator`. -/
theorem topKIndicator_def {n : ℕ} (k : ℕ) (x : Fin n → ℝ) :
    topKIndicator k x = fun i ↦ if i ∈ topKFinset k x then 1 else 0 :=
  rfl

/-- Pointwise evaluation of `topKIndicator`. -/
@[simp, grind =]
theorem topKIndicator_apply {n : ℕ} (k : ℕ) (x : Fin n → ℝ) (i : Fin n) :
    topKIndicator k x i = if i ∈ topKFinset k x then 1 else 0 :=
  rfl

/-- Membership characterization of `topKFinset k x` via the `k`-prefix of the sorted list. -/
theorem mem_topKFinset_iff {n : ℕ} (k : ℕ) (x : Fin n → ℝ) (i : Fin n) :
    i ∈ topKFinset k x ↔
      i ∈ ((Finset.univ : Finset (Fin n)).sort (topKRel x)).take k :=
  List.mem_toFinset

/-- For `k ≤ n`, the deterministic Top-`k` finset has exact cardinality `k`. -/
@[simp]
theorem card_topKFinset {n k : ℕ} (hk : k ≤ n) (x : Fin n → ℝ) :
    (topKFinset k x).card = k := by
  have hnodup : (((Finset.univ : Finset (Fin n)).sort (topKRel x)).take k).Nodup :=
    ((Finset.univ.sort_nodup (topKRel x)).sublist (List.take_sublist _ _))
  rw [topKFinset, List.toFinset_card_of_nodup hnodup, List.length_take, Finset.length_sort,
    Finset.card_univ, Fintype.card_fin, Nat.min_eq_left hk]

/-- Every coordinate of `topKIndicator k x` equals `0` or `1`. -/
theorem topKIndicator_mem_zero_one {n : ℕ} (k : ℕ) (x : Fin n → ℝ) (i : Fin n) :
    topKIndicator k x i = 0 ∨ topKIndicator k x i = 1 := by
  by_cases h : i ∈ topKFinset k x <;> simp [h]

/-- Every coordinate of `topKIndicator k x` is nonnegative. -/
theorem topKIndicator_nonneg {n : ℕ} (k : ℕ) (x : Fin n → ℝ) (i : Fin n) :
    0 ≤ topKIndicator k x i := by
  by_cases h : i ∈ topKFinset k x <;> simp [h]

/-- Every coordinate of `topKIndicator k x` is at most `1`. -/
theorem topKIndicator_le_one {n : ℕ} (k : ℕ) (x : Fin n → ℝ) (i : Fin n) :
    topKIndicator k x i ≤ 1 := by
  by_cases h : i ∈ topKFinset k x <;> simp [h]

/-- An entry of `topKIndicator k x` equals `1` iff the index belongs to `topKFinset k x`. -/
theorem topKIndicator_eq_one_iff {n : ℕ} (k : ℕ) (x : Fin n → ℝ) (i : Fin n) :
    topKIndicator k x i = 1 ↔ i ∈ topKFinset k x := by
  by_cases h : i ∈ topKFinset k x <;> simp [h]

/-- An entry of `topKIndicator k x` equals `0` iff the index lies outside `topKFinset k x`. -/
theorem topKIndicator_eq_zero_iff {n : ℕ} (k : ℕ) (x : Fin n → ℝ) (i : Fin n) :
    topKIndicator k x i = 0 ↔ i ∉ topKFinset k x := by
  by_cases h : i ∈ topKFinset k x <;> simp [h]

/-- For `k ≤ n`, the entries of `topKIndicator k x` sum to `k`. -/
theorem sum_topKIndicator {n k : ℕ} (hk : k ≤ n) (x : Fin n → ℝ) :
    ∑ i : Fin n, topKIndicator k x i = k := by
  simp [topKIndicator_apply, card_topKFinset hk]

/-- For `k = 0`, `topKFinset` is empty. -/
@[simp]
theorem topKFinset_zero {n : ℕ} (x : Fin n → ℝ) :
    topKFinset 0 x = ∅ := by
  simp [topKFinset]

/-- For `k = n`, `topKFinset` is `Finset.univ`. -/
@[simp]
theorem topKFinset_self {n : ℕ} (x : Fin n → ℝ) :
    topKFinset n x = Finset.univ := by
  apply Finset.eq_univ_of_card
  rw [card_topKFinset (le_refl n), Fintype.card_fin]

/-- Every selected index precedes every unselected index under `topKRel x`. -/
theorem topKRel_of_mem_of_notMem {n k : ℕ} {x : Fin n → ℝ} {i j : Fin n}
    (hi : i ∈ topKFinset k x) (hj : j ∉ topKFinset k x) :
    topKRel x i j := by
  set l := (Finset.univ : Finset (Fin n)).sort (topKRel x)
  have hi_take : i ∈ l.take k := (mem_topKFinset_iff k x i).mp hi
  have hj_not_take : j ∉ l.take k := fun h ↦ hj ((mem_topKFinset_iff k x j).mpr h)
  obtain ⟨a, ha_len, rfl⟩ := List.getElem_of_mem hi_take
  have ha_k : a < k := lt_of_lt_of_le ha_len (List.length_take_le _ _)
  have ha_l : a < l.length := lt_of_lt_of_le ha_len (List.length_take_le' _ _)
  have hj_l : j ∈ l := (Finset.mem_sort (topKRel x)).mpr (Finset.mem_univ j)
  obtain ⟨b, hb_l, rfl⟩ := List.getElem_of_mem hj_l
  have hb_ge_k : k ≤ b := by
    by_contra! hb_lt_k
    have hb_take : b < (l.take k).length := by
      rw [List.length_take]
      exact lt_min hb_lt_k hb_l
    have hmem : (l.take k)[b] ∈ l.take k := List.getElem_mem hb_take
    rw [List.getElem_take] at hmem
    exact hj_not_take hmem
  have hab : a < b := lt_of_lt_of_le ha_k hb_ge_k
  rw [List.getElem_take]
  exact (List.pairwise_iff_getElem.mp (Finset.univ.pairwise_sort (topKRel x))) a b ha_l hb_l hab

/-- Every selected index has score at least that of every unselected index. -/
theorem le_of_mem_topKFinset_of_notMem {n k : ℕ} {x : Fin n → ℝ} {i j : Fin n}
    (hi : i ∈ topKFinset k x) (hj : j ∉ topKFinset k x) :
    x j ≤ x i :=
  le_of_topKRel (topKRel_of_mem_of_notMem hi hj)

/-- Cut characterization: a `k`-element subset `S` equals `topKFinset k x` iff every element of
`S` precedes every element outside `S` under `topKRel x`. -/
theorem topKFinset_eq_iff {n k : ℕ} (x : Fin n → ℝ) (S : Finset (Fin n))
    (hS : S.card = k) :
    topKFinset k x = S ↔ ∀ i ∈ S, ∀ j ∉ S, topKRel x i j := by
  have hk : k ≤ n := hS ▸ S.card_le_univ.trans_eq (Fintype.card_fin n)
  constructor
  · rintro rfl
    exact fun i hi j hj ↦ topKRel_of_mem_of_notMem hi hj
  · intro h
    have hcard : (topKFinset k x).card = S.card := (card_topKFinset hk x).trans hS.symm
    apply Finset.eq_of_subset_of_card_le _ hcard.symm.le
    intro i hiT
    by_contra hiS
    have hnsub : ¬ (S ⊆ topKFinset k x) := fun hST ↦
      hiS (Finset.eq_of_subset_of_card_le hST hcard.le ▸ hiT)
    obtain ⟨j, hjS, hjT⟩ := Finset.not_subset.mp hnsub
    have hij : topKRel x i j := topKRel_of_mem_of_notMem hiT hjT
    have hji : topKRel x j i := h j hjS i hiS
    exact hjT ((antisymm hij hji) ▸ hiT)

/-- Strict-margin sufficiency: if `S.card = k` and every element of `S` has strictly larger score
than every element outside `S`, then `topKFinset k x = S`. -/
theorem topKFinset_eq_of_strict_margin {n k : ℕ} (x : Fin n → ℝ)
    (S : Finset (Fin n)) (hS : S.card = k) (h : ∀ i ∈ S, ∀ j ∉ S, x j < x i) :
    topKFinset k x = S :=
  (topKFinset_eq_iff x S hS).mpr fun i hi j hj ↦ Or.inl (h i hi j hj)

/-- Indicator form of strict-margin sufficiency. -/
theorem topKIndicator_eq_of_strict_margin {n k : ℕ} (x : Fin n → ℝ)
    (S : Finset (Fin n)) (hS : S.card = k) (h : ∀ i ∈ S, ∀ j ∉ S, x j < x i) :
    topKIndicator k x = fun i ↦ if i ∈ S then 1 else 0 := by
  ext i
  rw [topKIndicator_apply, topKFinset_eq_of_strict_margin x S hS h]

end Selection

section ConvexityAndStability

/-- Unconditional polyhedral cone convexity: for every `k : ℕ` and `S : Finset (Fin n)`, the fiber
`{ x : Fin n → ℝ | topKFinset k x = S }` is convex, including along tie boundaries. -/
theorem convex_setOf_topKFinset_eq {n : ℕ} (k : ℕ) (S : Finset (Fin n)) :
    Convex ℝ { x : Fin n → ℝ | topKFinset k x = S } := by
  by_cases hk : k ≤ n
  · by_cases hS : S.card = k
    · intro x hx y hy a b ha hb hab
      change topKFinset k x = S at hx
      change topKFinset k y = S at hy
      change topKFinset k (a • x + b • y) = S
      rw [topKFinset_eq_iff _ S hS]
      intro i hi j hj
      exact topKRel_convex_comb
        ((topKFinset_eq_iff x S hS).mp hx i hi j hj)
        ((topKFinset_eq_iff y S hS).mp hy i hi j hj)
        ha hb hab
    · have hempty : { x : Fin n → ℝ | topKFinset k x = S } = ∅ := by
        ext x
        simp only [Set.mem_empty_iff_false, iff_false]
        intro hx
        exact hS (hx ▸ card_topKFinset hk x)
      rw [hempty]
      exact convex_empty
  · have huniv : ∀ x : Fin n → ℝ, topKFinset k x = Finset.univ := by
      intro x
      have hlen : ((Finset.univ : Finset (Fin n)).sort (topKRel x)).length ≤ k := by
        rw [Finset.length_sort, Finset.card_univ, Fintype.card_fin]
        omega
      rw [topKFinset, List.take_of_length_le hlen]
      ext i
      simp
    by_cases hS : S = Finset.univ
    · subst hS
      convert convex_univ using 1
      ext x
      simp [huniv x]
    · convert convex_empty using 1
      ext x
      simp [huniv x, Ne.symm hS]

/-- Convexity of the open strict-margin cone `{ x : Fin n → ℝ | ∀ i ∈ S, ∀ j ∉ S, x j < x i }`. -/
theorem convex_setOf_strict_topK {n : ℕ} (S : Finset (Fin n)) :
    Convex ℝ { x : Fin n → ℝ | ∀ i ∈ S, ∀ j ∉ S, x j < x i } := by
  intro x hx y hy a b ha hb hab i hi j hj
  have hxi : x j < x i := hx i hi j hj
  have hyi : y j < y i := hy i hi j hj
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1
    simpa using hyi
  · have h1 : a * x j < a * x i := mul_lt_mul_of_pos_left hxi ha_pos
    have h2 : b * y j ≤ b * y i := mul_le_mul_of_nonneg_left (le_of_lt hyi) hb
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith

/-- Inclusion of the strict-margin cone into the selection fiber whenever `S.card = k`. -/
theorem setOf_strict_topK_subset_setOf_topKFinset_eq {n k : ℕ}
    (S : Finset (Fin n)) (hS : S.card = k) :
    { x : Fin n → ℝ | ∀ i ∈ S, ∀ j ∉ S, x j < x i } ⊆
      { x : Fin n → ℝ | topKFinset k x = S } :=
  fun x hx ↦ topKFinset_eq_of_strict_margin x S hS hx

/-- Pairwise `ℓ¹` perturbation stability: if `S.card = k` and
`|y i - x i| + |y j - x j| < x i - x j` for all `i ∈ S` and `j ∉ S`, then `topKFinset k y = S`. -/
theorem topKFinset_eq_of_abs_sub_lt {n k : ℕ} (x y : Fin n → ℝ)
    (S : Finset (Fin n)) (hS : S.card = k)
    (h : ∀ i ∈ S, ∀ j ∉ S, |y i - x i| + |y j - x j| < x i - x j) :
    topKFinset k y = S := by
  apply topKFinset_eq_of_strict_margin y S hS
  intro i hi j hj
  have hij := h i hi j hj
  have h1 : -(y i - x i) ≤ |y i - x i| := neg_le_abs (y i - x i)
  have h2 : y j - x j ≤ |y j - x j| := le_abs_self (y j - x j)
  linarith

/-- Uniform `ℓ∞` margin perturbation stability: if `S.card = k`, `x j + 2 * ε ≤ x i` across the cut
`(i ∈ S, j ∉ S)`, and `|y i - x i| < ε` coordinatewise, then `topKFinset k y = S`. -/
theorem topKFinset_eq_of_margin_of_abs_sub_lt {n k : ℕ} (x y : Fin n → ℝ)
    (S : Finset (Fin n)) (hS : S.card = k) (ε : ℝ)
    (hmargin : ∀ i ∈ S, ∀ j ∉ S, x j + 2 * ε ≤ x i)
    (hpert : ∀ i : Fin n, |y i - x i| < ε) :
    topKFinset k y = S := by
  apply topKFinset_eq_of_abs_sub_lt x y S hS
  intro i hi j hj
  have hmi := hmargin i hi j hj
  have hpi := hpert i
  have hpj := hpert j
  linarith

/-- Permutation equivariance of `topKFinset` on strict-margin vectors. -/
theorem topKFinset_perm {n k : ℕ} (x : Fin n → ℝ) (S : Finset (Fin n))
    (hS : S.card = k) (σ : Equiv.Perm (Fin n))
    (h : ∀ i ∈ S, ∀ j ∉ S, x j < x i) :
    topKFinset k (x ∘ ⇑σ⁻¹) = S.map σ.toEmbedding := by
  apply topKFinset_eq_of_strict_margin (x ∘ ⇑σ⁻¹) (S.map σ.toEmbedding) (by simp [hS])
  intro i' hi' j' hj'
  obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hi'
  have hj_not : σ⁻¹ j' ∉ S := fun hmem ↦
    hj' (Finset.mem_map.mpr ⟨σ⁻¹ j', hmem, by simp⟩)
  simpa using h i hi (σ⁻¹ j') hj_not

/-- Permutation equivariance of `topKIndicator` on strict-margin vectors. -/
theorem topKIndicator_perm {n k : ℕ} (x : Fin n → ℝ) (S : Finset (Fin n))
    (hS : S.card = k) (σ : Equiv.Perm (Fin n))
    (h : ∀ i ∈ S, ∀ j ∉ S, x j < x i) :
    topKIndicator k (x ∘ ⇑σ⁻¹) = topKIndicator k x ∘ ⇑σ⁻¹ := by
  ext i
  simp only [topKIndicator_apply, topKFinset_perm x S hS σ h, Function.comp_apply,
    topKFinset_eq_of_strict_margin x S hS h, Finset.mem_map_equiv]
  rfl

end ConvexityAndStability

section Witnesses

/-- Concrete strict-margin witness on `Fin 4 → ℝ` (`k = 2`): `![1, 4, 2, 3]` selects `{1, 3}`. -/
theorem topKFinset_witness_strict :
    topKFinset 2 (![1, 4, 2, 3] : Fin 4 → ℝ) = {1, 3} := by
  apply topKFinset_eq_of_strict_margin _ _ (by decide)
  intro i hi j hj
  fin_cases i <;> fin_cases j <;> simp_all <;> norm_num

/-- Concrete indicator witness on `Fin 4 → ℝ` (`k = 2`) for `![1, 4, 2, 3]`. -/
theorem topKIndicator_witness_strict :
    topKIndicator 2 (![1, 4, 2, 3] : Fin 4 → ℝ) = ![0, 1, 0, 1] := by
  ext i
  rw [topKIndicator_apply, topKFinset_witness_strict]
  fin_cases i <;> simp

/-- Concrete tie-breaking witness on `Fin 4 → ℝ` (`k = 2`): `![2, 5, 2, 2]` breaks the three-way
tie at score `2` across indices `0, 2, 3` in favor of index `0`, selecting `{0, 1}`. -/
theorem topKFinset_witness_tie :
    topKFinset 2 (![2, 5, 2, 2] : Fin 4 → ℝ) = {0, 1} := by
  rw [topKFinset_eq_iff _ _ (by decide)]
  intro i hi j hj
  fin_cases i <;> fin_cases j <;> simp_all <;> norm_num

/-- Concrete all-tie witness on `Fin 4 → ℝ` (`k = 2`): `![3, 3, 3, 3]` selects `{0, 1}`. -/
theorem topKFinset_witness_all_tie :
    topKFinset 2 (![3, 3, 3, 3] : Fin 4 → ℝ) = {0, 1} := by
  rw [topKFinset_eq_iff _ _ (by decide)]
  intro i hi j hj
  fin_cases i <;> fin_cases j <;> simp_all

/-- Concrete convex combination witness on `Fin 4 → ℝ` (`k = 2`) combining the tie-boundary vector
`![2, 5, 2, 2]` with the strict-margin vector `![4, 3, 1, 0]` in the fiber of `{0, 1}`. -/
theorem topKFinset_witness_convex_comb :
    topKFinset 2
      ((1 / 2 : ℝ) • (![2, 5, 2, 2] : Fin 4 → ℝ) +
        (1 / 2 : ℝ) • (![4, 3, 1, 0] : Fin 4 → ℝ)) = {0, 1} := by
  have h1 : (![2, 5, 2, 2] : Fin 4 → ℝ) ∈
      { x : Fin 4 → ℝ | topKFinset 2 x = {0, 1} } :=
    topKFinset_witness_tie
  have h2 : (![4, 3, 1, 0] : Fin 4 → ℝ) ∈
      { x : Fin 4 → ℝ | topKFinset 2 x = {0, 1} } := by
    apply topKFinset_eq_of_strict_margin _ _ (by decide)
    intro i hi j hj
    fin_cases i <;> fin_cases j <;> simp_all
  exact convex_setOf_topKFinset_eq 2 {0, 1} h1 h2
    (by norm_num) (by norm_num) (by norm_num)

/-- Concrete boundary-to-boundary convex combination witness on `Fin 4 → ℝ` (`k = 2`) combining
two distinct tie-boundary vectors `![2, 5, 2, 2]` and `![3, 3, 3, 3]` in the fiber of `{0, 1}`. -/
theorem topKFinset_witness_boundary_convex_comb {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) :
    topKFinset 2
      (a • (![2, 5, 2, 2] : Fin 4 → ℝ) + b • (![3, 3, 3, 3] : Fin 4 → ℝ)) = {0, 1} :=
  convex_setOf_topKFinset_eq 2 {0, 1}
    topKFinset_witness_tie topKFinset_witness_all_tie ha hb hab

/-- Concrete perturbation stability witness on `Fin 4 → ℝ` (`k = 2`): perturbing `![1, 4, 2, 3]`
by `1 / 4` per coordinate preserves the Top-`2` set `{1, 3}`. -/
theorem topKFinset_witness_perturbation :
    topKFinset 2
      (![5 / 4, 15 / 4, 9 / 4, 13 / 4] : Fin 4 → ℝ) = {1, 3} := by
  apply topKFinset_eq_of_abs_sub_lt (![1, 4, 2, 3] : Fin 4 → ℝ) _ {1, 3} (by decide)
  intro i hi j hj
  fin_cases i <;> fin_cases j <;> simp_all <;> norm_num

/-- Concrete permutation equivariance witness on `Fin 4 → ℝ` (`k = 2`): applying `Equiv.swap 0 1`
maps the Top-`2` set `{1, 3}` of `![1, 4, 2, 3]` to `{0, 3}`. -/
theorem topKFinset_witness_perm :
    topKFinset 2
      ((![1, 4, 2, 3] : Fin 4 → ℝ) ∘ ⇑(Equiv.swap (0 : Fin 4) 1)⁻¹) = {0, 3} := by
  rw [topKFinset_perm (![1, 4, 2, 3] : Fin 4 → ℝ) {1, 3}
    (by decide) (Equiv.swap (0 : Fin 4) 1)]
  · ext i
    fin_cases i <;> decide
  · intro i hi j hj
    fin_cases i <;> fin_cases j <;> simp_all <;> norm_num

end Witnesses

end Order
