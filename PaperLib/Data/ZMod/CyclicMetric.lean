module

public import Mathlib.Data.ZMod.ValMinAbs

/-!
# Cyclic (Lee) Metric and Cyclic Span on `ZMod n`

This module develops the intrinsic cyclic (Lee) distance `ZMod.cyclicDist` on residue rings
`ZMod n` and the cyclic span `ZMod.cyclicSpan` of finite subsets `X : Finset (ZMod n)` modulo
nonzero integers `n`.

For `i, j : ZMod n`, `ZMod.cyclicDist i j` is defined as `(i - j).valMinAbs.natAbs`, which
specializes to `(i - j).natAbs` when `n = 0` (`ZMod 0 = ℤ`) and to `min (i - j).val (j - i).val`
when `n ≠ 0`, making `ZMod.cyclicDist` a symmetric, translation- and negation-invariant metric
bounded above by `n / 2`.

For `[NeZero n]` and `X : Finset (ZMod n)`, `ZMod.cyclicSpan X` is the minimal `t < n` such that
`X` lies in a cyclic arc `{x + 0, x + 1, ..., x + t}` of length `t`, computed directly as the
minimum of a decidable filtered `Finset.range n` without classical choice.

## Main declarations

- `ZMod.cyclicDist`, `ZMod.cyclicDist_def`, `ZMod.cyclicDist_self`, `ZMod.cyclicDist_comm`,
  `ZMod.cyclicDist_eq_zero_iff`, `ZMod.cyclicDist_pos_iff`,
  `ZMod.cyclicDist_eq_iff_sub_eq_or_neg`, `ZMod.cyclicDist_triangle`,
  `ZMod.cyclicDist_add_right`, `ZMod.cyclicDist_add_left`, `ZMod.cyclicDist_sub_right`,
  `ZMod.cyclicDist_sub_left`, `ZMod.cyclicDist_neg_neg`:
  the cyclic (Lee) distance on `ZMod n`, its metric axioms, and translation/negation symmetries.
- `ZMod.cyclicDist_le_half`, `ZMod.cyclicDist_lt`, `ZMod.cyclicDist_eq_min_val`,
  `ZMod.cyclicDist_lt_iff`, `ZMod.cyclicDist_le_iff`, `ZMod.cyclicDist_natCast_eq_min`,
  `ZMod.cyclicDist_add_natCast_right`, `ZMod.le_cyclicDist_add_natCast`:
  residue-representative formulas, upper bounds, and cyclic-arc lower bounds for nonzero moduli.
- `ZMod.cyclicSpan`, `ZMod.cyclicSpan_def`, `ZMod.cyclicSpan_lt`, `ZMod.cyclicSpan_le_iff`,
  `ZMod.cyclicSpan_lt_iff`, `ZMod.cyclicSpan_empty`, `ZMod.cyclicSpan_singleton`,
  `ZMod.cyclicSpan_pair`, `ZMod.cyclicSpan_mono`, `ZMod.card_sub_one_le_cyclicSpan`,
  `ZMod.cyclicSpan_eq_zero_iff`, `ZMod.cyclicSpan_eq_zero_iff_card_le_one`,
  `ZMod.cyclicSpan_univ`, `ZMod.cyclicSpan_image_add_left`, `ZMod.cyclicSpan_image_add_right`,
  `ZMod.cyclicSpan_image_neg`: computable cyclic span of finite subsets `X : Finset (ZMod n)`,
  containment characterizations, cardinality lower bound, and translation/negation invariance.
- `ZMod.cyclicMetric_six_witness`: concrete cyclic-distance and cyclic-span witnesses on the
  nontrivial residue ring `ZMod 6`.

## References

* Simon R. Blackburn, *Permutations that separate close elements*, arXiv:2207.09806 (2022)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace ZMod

section CyclicDist

/-- The cyclic (Lee) distance between `i, j : ZMod n`, defined as `(i - j).valMinAbs.natAbs`. -/
def cyclicDist {n : ℕ} (i j : ZMod n) : ℕ :=
  (i - j).valMinAbs.natAbs

/-- Unfolding identity for `ZMod.cyclicDist`. -/
theorem cyclicDist_def {n : ℕ} (i j : ZMod n) :
    cyclicDist i j = (i - j).valMinAbs.natAbs :=
  rfl

/-- The cyclic distance from an element to itself is zero. -/
@[simp, grind =]
theorem cyclicDist_self {n : ℕ} (i : ZMod n) : cyclicDist i i = 0 := by
  simp [cyclicDist]

/-- Symmetry of the cyclic distance on `ZMod n`. -/
theorem cyclicDist_comm {n : ℕ} (i j : ZMod n) : cyclicDist i j = cyclicDist j i := by
  rw [cyclicDist, cyclicDist, ← neg_sub j i, ZMod.natAbs_valMinAbs_neg]

/-- The cyclic distance between `i` and `j` vanishes if and only if `i = j`. -/
@[simp]
theorem cyclicDist_eq_zero_iff {n : ℕ} (i j : ZMod n) : cyclicDist i j = 0 ↔ i = j := by
  rw [cyclicDist, Int.natAbs_eq_zero, ZMod.valMinAbs_eq_zero, sub_eq_zero]

/-- The cyclic distance between `i` and `j` is positive if and only if `i ≠ j`. -/
theorem cyclicDist_pos_iff {n : ℕ} (i j : ZMod n) : 0 < cyclicDist i j ↔ i ≠ j := by
  rw [Nat.pos_iff_ne_zero, ne_eq, cyclicDist_eq_zero_iff]

/-- Equality of cyclic distances `cyclicDist i j = cyclicDist a b` holds if and only if
`i - j = a - b` or `i - j = -(a - b)`. -/
theorem cyclicDist_eq_iff_sub_eq_or_neg {n : ℕ} (i j a b : ZMod n) :
    cyclicDist i j = cyclicDist a b ↔ i - j = a - b ∨ i - j = -(a - b) :=
  ZMod.natAbs_valMinAbs_eq_natAbs_valMinAbs

/-- Triangle inequality for the cyclic distance on `ZMod n`. -/
theorem cyclicDist_triangle {n : ℕ} (i j k : ZMod n) :
    cyclicDist i k ≤ cyclicDist i j + cyclicDist j k := by
  rw [cyclicDist, cyclicDist, cyclicDist, ← sub_add_sub_cancel i j k]
  exact (ZMod.natAbs_valMinAbs_add_le (i - j) (j - k)).trans (Int.natAbs_add_le _ _)

/-- Right translation invariance of the cyclic distance on `ZMod n`. -/
@[simp]
theorem cyclicDist_add_right {n : ℕ} (i j c : ZMod n) :
    cyclicDist (i + c) (j + c) = cyclicDist i j := by
  rw [cyclicDist, cyclicDist, add_sub_add_right_eq_sub]

/-- Left translation invariance of the cyclic distance on `ZMod n`. -/
@[simp]
theorem cyclicDist_add_left {n : ℕ} (c i j : ZMod n) :
    cyclicDist (c + i) (c + j) = cyclicDist i j := by
  rw [cyclicDist, cyclicDist, add_sub_add_left_eq_sub]

/-- Right subtraction invariance of the cyclic distance on `ZMod n`. -/
@[simp]
theorem cyclicDist_sub_right {n : ℕ} (i j c : ZMod n) :
    cyclicDist (i - c) (j - c) = cyclicDist i j := by
  rw [cyclicDist, cyclicDist, sub_sub_sub_cancel_right]

/-- Left subtraction invariance of the cyclic distance on `ZMod n`. -/
@[simp]
theorem cyclicDist_sub_left {n : ℕ} (c i j : ZMod n) :
    cyclicDist (c - i) (c - j) = cyclicDist i j := by
  rw [← cyclicDist_comm, cyclicDist, cyclicDist, sub_sub_sub_cancel_left]

/-- Negation invariance of the cyclic distance on `ZMod n`. -/
@[simp]
theorem cyclicDist_neg_neg {n : ℕ} (i j : ZMod n) :
    cyclicDist (-i) (-j) = cyclicDist i j := by
  rw [← cyclicDist_comm, cyclicDist, cyclicDist, neg_sub_neg]

/-- For nonzero `n`, the cyclic distance on `ZMod n` is bounded above by `n / 2`. -/
theorem cyclicDist_le_half {n : ℕ} [NeZero n] (i j : ZMod n) : cyclicDist i j ≤ n / 2 :=
  ZMod.natAbs_valMinAbs_le (i - j)

/-- For nonzero `n`, the cyclic distance on `ZMod n` is strictly less than `n`. -/
theorem cyclicDist_lt {n : ℕ} [NeZero n] (i j : ZMod n) : cyclicDist i j < n :=
  (cyclicDist_le_half i j).trans_lt (Nat.div_lt_self (NeZero.pos n) Nat.one_lt_two)

/-- For nonzero `n`, `cyclicDist i j` equals `min (i - j).val (j - i).val`. -/
theorem cyclicDist_eq_min_val {n : ℕ} [NeZero n] (i j : ZMod n) :
    cyclicDist i j = min (i - j).val (j - i).val := by
  rw [cyclicDist, ZMod.valMinAbs_natAbs_eq_min, show j - i = -(i - j) from (neg_sub i j).symm,
    ZMod.neg_val]
  split_ifs with h
  · simp [h]
  · rfl

/-- For nonzero `n`, `cyclicDist i j < s` holds if and only if `(i - j).val < s` or
`(j - i).val < s`. -/
theorem cyclicDist_lt_iff {n : ℕ} [NeZero n] (i j : ZMod n) (s : ℕ) :
    cyclicDist i j < s ↔ (i - j).val < s ∨ (j - i).val < s := by
  rw [cyclicDist_eq_min_val, min_lt_iff]

/-- For nonzero `n`, `cyclicDist i j ≤ s` holds if and only if `(i - j).val ≤ s` or
`(j - i).val ≤ s`. -/
theorem cyclicDist_le_iff {n : ℕ} [NeZero n] (i j : ZMod n) (s : ℕ) :
    cyclicDist i j ≤ s ↔ (i - j).val ≤ s ∨ (j - i).val ≤ s := by
  rw [cyclicDist_eq_min_val, min_le_iff]

/-- For `δ < n`, the cyclic distance from `(δ : ZMod n)` to `0` equals `min δ (n - δ)`. -/
theorem cyclicDist_natCast_eq_min {n δ : ℕ} (hδ : δ < n) :
    cyclicDist (δ : ZMod n) 0 = min δ (n - δ) := by
  have : NeZero n := ⟨by omega⟩
  rw [cyclicDist, sub_zero, ZMod.valMinAbs_natAbs_eq_min, ZMod.val_natCast_of_lt hδ]

/-- For `δ < n` and `x : ZMod n`, `cyclicDist (x + (δ : ZMod n)) x = min δ (n - δ)`. -/
theorem cyclicDist_add_natCast_right {n : ℕ} (x : ZMod n) {δ : ℕ} (hδ : δ < n) :
    cyclicDist (x + (δ : ZMod n)) x = min δ (n - δ) := by
  rw [← cyclicDist_sub_right _ _ x, add_sub_cancel_left, sub_self, cyclicDist_natCast_eq_min hδ]

/-- Arc lower bound: if `s ≤ δ` and `δ ≤ n - s`, then `s ≤ cyclicDist (x + (δ : ZMod n)) x`. -/
theorem le_cyclicDist_add_natCast {n : ℕ} (x : ZMod n) {s δ : ℕ}
    (hlo : s ≤ δ) (hhi : δ ≤ n - s) : s ≤ cyclicDist (x + (δ : ZMod n)) x := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · exact Nat.zero_le _
  · rw [cyclicDist_add_natCast_right x (by omega)]
    exact le_min hlo (by omega)

end CyclicDist

section CyclicSpan

/-- For nonzero `n` and `X : Finset (ZMod n)`, the cyclic span `cyclicSpan X` is the minimal
`t < n` such that `X` is contained in a cyclic arc `{x, x + 1, ..., x + t}` of length `t`. -/
def cyclicSpan {n : ℕ} [NeZero n] (X : Finset (ZMod n)) : ℕ :=
  ((Finset.range n).filter fun t ↦ ∃ x : ZMod n, ∀ y ∈ X, (y - x).val ≤ t).min'
    ⟨n - 1, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.sub_lt (NeZero.pos n) Nat.zero_lt_one),
        0, fun y _ ↦ by rw [sub_zero]; exact Nat.le_pred_of_lt y.val_lt⟩⟩

/-- Unfolding identity for `ZMod.cyclicSpan`. -/
theorem cyclicSpan_def {n : ℕ} [NeZero n] (X : Finset (ZMod n)) :
    cyclicSpan X =
      ((Finset.range n).filter fun t ↦ ∃ x : ZMod n, ∀ y ∈ X, (y - x).val ≤ t).min'
        ⟨n - 1, Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (Nat.sub_lt (NeZero.pos n) Nat.zero_lt_one),
            0, fun y _ ↦ by rw [sub_zero]; exact Nat.le_pred_of_lt y.val_lt⟩⟩ :=
  rfl

private lemma cyclicSpan_mem_filter {n : ℕ} [NeZero n] (X : Finset (ZMod n)) :
    cyclicSpan X ∈ (Finset.range n).filter fun t ↦ ∃ x : ZMod n, ∀ y ∈ X, (y - x).val ≤ t :=
  Finset.min'_mem
    ((Finset.range n).filter fun t ↦ ∃ x : ZMod n, ∀ y ∈ X, (y - x).val ≤ t)
    ⟨n - 1, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.sub_lt (NeZero.pos n) Nat.zero_lt_one),
        0, fun y _ ↦ by rw [sub_zero]; exact Nat.le_pred_of_lt y.val_lt⟩⟩

/-- For nonzero `n`, the cyclic span of any `X : Finset (ZMod n)` is strictly less than `n`. -/
theorem cyclicSpan_lt {n : ℕ} [NeZero n] {X : Finset (ZMod n)} : cyclicSpan X < n :=
  Finset.mem_range.mp (Finset.mem_filter.mp (cyclicSpan_mem_filter X)).1

/-- Containment characterization of `cyclicSpan`: `cyclicSpan X ≤ t` holds if and only if
some `x : ZMod n` satisfies `(y - x).val ≤ t` for all `y ∈ X`. -/
theorem cyclicSpan_le_iff {n : ℕ} [NeZero n] {X : Finset (ZMod n)} {t : ℕ} :
    cyclicSpan X ≤ t ↔ ∃ x : ZMod n, ∀ y ∈ X, (y - x).val ≤ t := by
  constructor
  · intro ht
    rcases (Finset.mem_filter.mp (cyclicSpan_mem_filter X)).2 with ⟨x, hx⟩
    exact ⟨x, fun y hy ↦ (hx y hy).trans ht⟩
  · intro hx
    by_cases htn : t < n
    · exact Finset.min'_le _ t (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr htn, hx⟩)
    · exact (cyclicSpan_lt.trans_le (Nat.le_of_not_lt htn)).le

/-- Strict arc characterization of `cyclicSpan`: for `0 < s`, `cyclicSpan X < s` holds if and
only if some `x : ZMod n` satisfies `(y - x).val < s` for all `y ∈ X`. -/
theorem cyclicSpan_lt_iff {n : ℕ} [NeZero n] {X : Finset (ZMod n)} {s : ℕ} (hs : 0 < s) :
    cyclicSpan X < s ↔ ∃ x : ZMod n, ∀ y ∈ X, (y - x).val < s := by
  have hle : ∀ m : ℕ, m < s ↔ m ≤ s - 1 := fun m ↦ Nat.lt_iff_le_pred hs
  simp only [hle]
  exact cyclicSpan_le_iff

/-- The cyclic span of the empty finset is zero. -/
@[simp, grind =]
theorem cyclicSpan_empty {n : ℕ} [NeZero n] : cyclicSpan (∅ : Finset (ZMod n)) = 0 :=
  Nat.eq_zero_of_le_zero (cyclicSpan_le_iff.mpr ⟨0, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩)

/-- The cyclic span of a singleton `{a}` is zero. -/
@[simp, grind =]
theorem cyclicSpan_singleton {n : ℕ} [NeZero n] (a : ZMod n) :
    cyclicSpan ({a} : Finset (ZMod n)) = 0 :=
  Nat.eq_zero_of_le_zero (cyclicSpan_le_iff.mpr ⟨a, by simp⟩)

/-- The cyclic span of a pair `{a, b}` equals the cyclic distance `cyclicDist a b`. -/
@[simp]
theorem cyclicSpan_pair {n : ℕ} [NeZero n] (a b : ZMod n) :
    cyclicSpan ({a, b} : Finset (ZMod n)) = cyclicDist a b := by
  apply le_antisymm
  · rw [cyclicSpan_le_iff, cyclicDist_eq_min_val]
    rcases le_total (a - b).val (b - a).val with h | h
    · refine ⟨b, fun y hy ↦ ?_⟩
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact le_min le_rfl h
      · rw [Finset.mem_singleton.mp hy', sub_self, ZMod.val_zero]
        exact Nat.zero_le _
    · refine ⟨a, fun y hy ↦ ?_⟩
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · rw [sub_self, ZMod.val_zero]
        exact Nat.zero_le _
      · rw [Finset.mem_singleton.mp hy']
        exact le_min h le_rfl
  · obtain ⟨x, hx⟩ := cyclicSpan_le_iff.mp (le_refl (cyclicSpan ({a, b} : Finset (ZMod n))))
    have ha : (a - x).val ≤ cyclicSpan ({a, b} : Finset (ZMod n)) :=
      hx a (Finset.mem_insert_self a {b})
    have hb : (b - x).val ≤ cyclicSpan ({a, b} : Finset (ZMod n)) :=
      hx b (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    rw [cyclicDist_le_iff]
    rcases le_total (b - x).val (a - x).val with hba | hab
    · left
      rw [← sub_sub_sub_cancel_right a b x, ZMod.val_sub hba]
      exact (Nat.sub_le _ _).trans ha
    · right
      rw [← sub_sub_sub_cancel_right b a x, ZMod.val_sub hab]
      exact (Nat.sub_le _ _).trans hb

/-- Monotonicity of `cyclicSpan` under subset inclusion. -/
theorem cyclicSpan_mono {n : ℕ} [NeZero n] {X Y : Finset (ZMod n)} (h : X ⊆ Y) :
    cyclicSpan X ≤ cyclicSpan Y := by
  obtain ⟨x, hx⟩ := cyclicSpan_le_iff.mp (le_refl (cyclicSpan Y))
  exact cyclicSpan_le_iff.mpr ⟨x, fun y hy ↦ hx y (h hy)⟩

/-- Cardinality lower bound: every finite subset `X : Finset (ZMod n)` satisfies
`X.card - 1 ≤ cyclicSpan X`. -/
theorem card_sub_one_le_cyclicSpan {n : ℕ} [NeZero n] (X : Finset (ZMod n)) :
    X.card - 1 ≤ cyclicSpan X := by
  obtain ⟨x, hx⟩ := cyclicSpan_le_iff.mp (le_refl (cyclicSpan X))
  have hinj : Function.Injective (fun y : ZMod n ↦ (y - x).val) := by
    intro y₁ y₂ hy
    have hcast : ((y₁ - x).val : ZMod n) = ((y₂ - x).val : ZMod n) := congrArg Nat.cast hy
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hcast
    exact sub_left_inj.mp hcast
  have hsub : X.image (fun y : ZMod n ↦ (y - x).val) ⊆ Finset.range (cyclicSpan X + 1) := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨y, hy, rfl⟩
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hx y hy))
  have hcard : X.card ≤ cyclicSpan X + 1 := by
    calc
      X.card = (X.image (fun y : ZMod n ↦ (y - x).val)).card :=
        (Finset.card_image_of_injective X hinj).symm
      _ ≤ (Finset.range (cyclicSpan X + 1)).card := Finset.card_le_card hsub
      _ = cyclicSpan X + 1 := Finset.card_range _
  exact Nat.sub_le_of_le_add hcard

/-- Characterization of zero cyclic span: `cyclicSpan X = 0` holds if and only if all elements
of `X` coincide with some `x : ZMod n`. -/
theorem cyclicSpan_eq_zero_iff {n : ℕ} [NeZero n] {X : Finset (ZMod n)} :
    cyclicSpan X = 0 ↔ ∃ x : ZMod n, ∀ y ∈ X, y = x := by
  rw [← Nat.le_zero, cyclicSpan_le_iff]
  refine exists_congr fun x ↦ forall₂_congr fun y _ ↦ ?_
  rw [Nat.le_zero, ZMod.val_eq_zero, sub_eq_zero]

/-- Cardinality characterization of zero cyclic span: `cyclicSpan X = 0` holds if and only if
`X.card ≤ 1`. -/
theorem cyclicSpan_eq_zero_iff_card_le_one {n : ℕ} [NeZero n] {X : Finset (ZMod n)} :
    cyclicSpan X = 0 ↔ X.card ≤ 1 := by
  constructor
  · intro h0
    have hcard := card_sub_one_le_cyclicSpan X
    rw [h0] at hcard
    exact Nat.le_of_sub_eq_zero (Nat.le_zero.mp hcard)
  · intro hcard
    rcases Finset.card_le_one_iff_subset_singleton.mp hcard with ⟨a, ha⟩
    exact Nat.eq_zero_of_le_zero ((cyclicSpan_mono ha).trans (cyclicSpan_singleton a).le)

/-- The cyclic span of `Finset.univ : Finset (ZMod n)` equals `n - 1`. -/
@[simp]
theorem cyclicSpan_univ {n : ℕ} [NeZero n] :
    cyclicSpan (Finset.univ : Finset (ZMod n)) = n - 1 := by
  refine le_antisymm (Nat.le_pred_of_lt cyclicSpan_lt) ?_
  have hcard := card_sub_one_le_cyclicSpan (Finset.univ : Finset (ZMod n))
  simpa using hcard

/-- Right translation invariance of `cyclicSpan` on `ZMod n`. -/
theorem cyclicSpan_image_add_right {n : ℕ} [NeZero n] (c : ZMod n) (X : Finset (ZMod n)) :
    cyclicSpan (X.image (· + c)) = cyclicSpan X := by
  apply le_antisymm
  · obtain ⟨x, hx⟩ := cyclicSpan_le_iff.mp (le_refl (cyclicSpan X))
    refine cyclicSpan_le_iff.mpr ⟨x + c, fun z hz ↦ ?_⟩
    rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
    simpa [add_sub_add_right_eq_sub] using hx y hy
  · obtain ⟨x, hx⟩ := cyclicSpan_le_iff.mp (le_refl (cyclicSpan (X.image (· + c))))
    refine cyclicSpan_le_iff.mpr ⟨x - c, fun y hy ↦ ?_⟩
    simpa [sub_sub_eq_add_sub, add_comm c] using
      hx (y + c) (Finset.mem_image_of_mem _ hy)

/-- Left translation invariance of `cyclicSpan` on `ZMod n`. -/
theorem cyclicSpan_image_add_left {n : ℕ} [NeZero n] (c : ZMod n) (X : Finset (ZMod n)) :
    cyclicSpan (X.image (c + ·)) = cyclicSpan X := by
  have hfun : (fun x : ZMod n ↦ c + x) = (fun x : ZMod n ↦ x + c) := by
    ext x
    exact add_comm c x
  rw [hfun, cyclicSpan_image_add_right]

private theorem cyclicSpan_image_neg_le {n : ℕ} [NeZero n] (X : Finset (ZMod n)) :
    cyclicSpan (X.image (-·)) ≤ cyclicSpan X := by
  set t := cyclicSpan X
  have ht : t < n := cyclicSpan_lt
  obtain ⟨x, hx⟩ := cyclicSpan_le_iff.mp (le_refl t)
  refine cyclicSpan_le_iff.mpr ⟨-(x + (t : ZMod n)), fun z hz ↦ ?_⟩
  rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
  have hsub : -y - -(x + (t : ZMod n)) = (t : ZMod n) - (y - x) := by
    calc
      -y - -(x + (t : ZMod n)) = -y + (x + (t : ZMod n)) := sub_neg_eq_add _ _
      _ = (t : ZMod n) + (x - y) := by
        rw [add_comm x (t : ZMod n), add_left_comm, add_comm (-y) x, sub_eq_add_neg]
      _ = (t : ZMod n) - (y - x) := by rw [← neg_sub y x, ← sub_eq_add_neg]
  have hle : (y - x).val ≤ (t : ZMod n).val := by
    rw [ZMod.val_natCast_of_lt ht]
    exact hx y hy
  rw [hsub, ZMod.val_sub hle, ZMod.val_natCast_of_lt ht]
  exact Nat.sub_le t (y - x).val

/-- Negation invariance of `cyclicSpan` on `ZMod n`. -/
@[simp]
theorem cyclicSpan_image_neg {n : ℕ} [NeZero n] (X : Finset (ZMod n)) :
    cyclicSpan (X.image (-·)) = cyclicSpan X := by
  refine le_antisymm (cyclicSpan_image_neg_le X) ?_
  simpa [Finset.image_image, Function.comp_def] using
    cyclicSpan_image_neg_le (X.image (-·))

end CyclicSpan

section Witnesses

/-- Concrete cyclic-distance and cyclic-span witnesses on the nontrivial residue ring `ZMod 6`,
including sharpness of the half-modulus bound and positive/negative span comparisons. -/
theorem cyclicMetric_six_witness :
    Nontrivial (ZMod 6) ∧
      cyclicDist (1 : ZMod 6) 5 = 2 ∧
      cyclicDist (0 : ZMod 6) 3 = 3 ∧
      cyclicDist (1 : ZMod 6) 3 < 3 ∧
      ¬ cyclicDist (0 : ZMod 6) 3 < 3 ∧
      cyclicSpan ({1, 2, 5} : Finset (ZMod 6)) = 3 ∧
      cyclicSpan ({0, 1, 2} : Finset (ZMod 6)) = 2 := by
  have hnt : Nontrivial (ZMod 6) :=
    have : Fact (1 < 6) := ⟨by decide⟩
    inferInstance
  refine ⟨hnt, by decide, by decide, by decide, by decide, by decide, by decide⟩

end Witnesses

end ZMod
