module

public import PaperLib.Combinatorics.Words.OverlapFree
public import PaperLib.Combinatorics.Words.Period
public import PaperLib.Combinatorics.Words.SquareFree
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Subadditive
public import Mathlib.Computability.Language

import Mathlib.SetTheory.Cardinal.Finite

/-!
# Fractional Powers, Factorial Language Growth, and Power-Free Thresholds

This module develops fractional powers and power-free words on `List α`, factorial languages and
Fekete growth rates on `Language α`, canonical power-free and tail-bounded growth rates, the
window-distinctness upper bound, and the open asymptotic growth conjectures of Shur and Rosenfeld,
all proved under standard Lean axioms:

1. **Fractional powers and repetition avoidance (`List`)**:
   `List.IsFractionalPower`, its equivalence with `List.HasBoundedPeriod`
   (`List.isFractionalPower_iff_hasBoundedPeriod`), repetition tail `List.repetitionTail`,
   $\beta$-free and $\beta^+$-free words (`List.IsPowerFreeWord`, `List.IsStrictPowerFreeWord`),
   $t$-tail-bounded variants (`List.IsBoundedTailPowerFreeWord`,
   `List.IsBoundedTailStrictPowerFreeWord`), exact bridges to `List.IsSquareFree` and
   `List.IsOverlapFreeWord`, closure under factors, reversal, and injective maps, monotonicity, and
   concrete binary and English witnesses.
2. **Factorial languages and Fekete's lemma (`Language`)**:
   `Language.IsFactorial`, length-$n$ word counts `Language.countOfLength`, exponential growth rate
   `Language.growthRate`, submultiplicativity (`Language.IsFactorial.countOfLength_add_le_mul`),
   Fekete convergence (`Language.IsFactorial.tendsto_growthRate`,
   `Language.IsFactorial.growthRate_eq_sInf`), step-ratio lower bounds, and eventual geometric upper
   bounds.
3. **Power-free growth rates, window distinctness, and conjectures (`Language`)**:
   `Language.powerFree`, `Language.strictPowerFree`, `Language.boundedTailPowerFree`,
   `Language.boundedTailStrictPowerFree`, growth rates (`Language.powerFreeGrowthRate`,
   `Language.strictPowerFreeGrowthRate`, `Language.boundedTailPowerFreeGrowthRate`,
   `Language.boundedTailStrictPowerFreeGrowthRate`), alphabet-cardinality invariance (including
   `{1, ..., k}`), monotonicity, `Language.powerFreeGrowthRate_le_sub`, square-free benchmarks, and
   `Language.ShurPowerFreeGrowthConjecture` / `Language.RosenfeldBoundedTailGrowthConjecture`.

## Main declarations

- `List.IsFractionalPower`, `List.isFractionalPower_iff_hasBoundedPeriod`, `List.repetitionTail`,
  `List.IsPowerFreeWord`, `List.IsStrictPowerFreeWord`, `List.IsBoundedTailPowerFreeWord`,
  `List.IsBoundedTailStrictPowerFreeWord`.
- `List.isPowerFreeWord_two_iff_isSquareFree`,
  `List.isStrictPowerFreeWord_two_iff_isOverlapFreeWord`.
- `Language.IsFactorial`, `Language.countOfLength`, `Language.growthRate`,
  `Language.IsFactorial.countOfLength_add_le_mul`, `Language.IsFactorial.tendsto_growthRate`,
  `Language.IsFactorial.growthRate_eq_sInf`, `Language.IsFactorial.le_growthRate_of_ratio_ge`,
  `Language.IsFactorial.growthRate_le_of_eventually_le_mul_pow`.
- `Language.powerFree`, `Language.strictPowerFree`, `Language.boundedTailPowerFree`,
  `Language.boundedTailStrictPowerFree`, `Language.powerFreeGrowthRate`,
  `Language.strictPowerFreeGrowthRate`, `Language.boundedTailPowerFreeGrowthRate`,
  `Language.boundedTailStrictPowerFreeGrowthRate`, `Language.powerFreeGrowthRate_le_sub`.
- `Language.ShurPowerFreeGrowthConjecture`, `Language.RosenfeldBoundedTailGrowthConjecture`.
-/

@[expose] public section

open Filter
open scoped Topology

namespace List

/-! ### 1. Fractional Powers, Repetition Tails, and Power-Free Words -/

section FractionalPowerBasic

variable {α β : Type*}

/-- A finite word `w : List α` is a fractional power of period `p` if `w = x^m ++ y` with
`x ≠ []`, `x.length = p`, `1 ≤ m`, and `y <+: x`. -/
def IsFractionalPower (w : List α) (p : ℕ) : Prop :=
  ∃ (x y : List α) (m : ℕ), x ≠ [] ∧ x.length = p ∧ 1 ≤ m ∧ y <+: x ∧
    w = (List.replicate m x).flatten ++ y

lemma isFractionalPower_def (w : List α) (p : ℕ) : IsFractionalPower w p =
    (∃ (x y : List α) (m : ℕ), x ≠ [] ∧ x.length = p ∧ 1 ≤ m ∧ y <+: x ∧
      w = (List.replicate m x).flatten ++ y) := rfl

@[simp, grind =] lemma isFractionalPower_iff {w : List α} {p : ℕ} : IsFractionalPower w p ↔
    ∃ (x y : List α) (m : ℕ), x ≠ [] ∧ x.length = p ∧ 1 ≤ m ∧ y <+: x ∧
      w = (List.replicate m x).flatten ++ y := Iff.rfl

private lemma length_flatten_replicate (m : ℕ) (x : List α) :
    ((List.replicate m x).flatten).length = m * x.length := by
  simp only [length_flatten, map_replicate, sum_replicate, smul_eq_mul]

private lemma hasBoundedPeriod_replicate_flatten_append {x y : List α} {m : ℕ}
    (hx : x ≠ []) (hm : 1 ≤ m) (hy : y <+: x) :
    HasBoundedPeriod ((List.replicate m x).flatten ++ y) x.length := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm; obtain ⟨z, hxz⟩ := hy
  have hflat1 : (List.replicate (k + 1) x).flatten = x ++ (List.replicate k x).flatten := by
    simp only [replicate_succ, flatten_cons]
  have hflat2 : (List.replicate (k + 1) x).flatten = (List.replicate k x).flatten ++ x := by
    simp only [replicate_succ', flatten_append, flatten_cons, flatten_nil, append_nil]
  rw [hasBoundedPeriod_iff_take_eq_drop]
  refine ⟨length_pos_of_ne_nil hx, by rw [length_append, hflat1, length_append]; omega, ?_⟩
  have hdrop : ((List.replicate (k + 1) x).flatten ++ y).drop x.length =
      (List.replicate k x).flatten ++ y := by rw [hflat1, append_assoc, drop_left]
  have hlen_sub : ((List.replicate (k + 1) x).flatten ++ y).length - x.length =
      (List.replicate k x).flatten.length + y.length := by
    rw [length_append, hflat1, length_append]; omega
  have hsub : (List.replicate k x).flatten.length + y.length -
      (List.replicate k x).flatten.length = y.length := Nat.add_sub_cancel_left _ _
  have htake : ((List.replicate (k + 1) x).flatten ++ y).take
      ((List.replicate k x).flatten.length + y.length) = (List.replicate k x).flatten ++ y := by
    rw [hflat2, append_assoc, take_append, take_of_length_le (Nat.le_add_right _ _), hsub,
      ← hxz, append_assoc, take_left]
  rw [hlen_sub, htake, hdrop]

/-- A finite word `w` is a fractional power of period `p` iff `HasBoundedPeriod w p`. -/
theorem isFractionalPower_iff_hasBoundedPeriod {w : List α} {p : ℕ} :
    IsFractionalPower w p ↔ HasBoundedPeriod w p := by
  constructor
  · rintro ⟨x, y, m, hx, rfl, hm, hy, rfl⟩; exact hasBoundedPeriod_replicate_flatten_append hx hm hy
  · intro h
    have hp := h.pos; have hle := h.le_length
    let x := w.take p
    have hx_len : x.length = p := length_take_of_le hle
    have hx_ne : x ≠ [] := ne_nil_of_length_pos (hx_len ▸ hp)
    let m := w.length / p; let r := w.length % p
    have hm : 1 ≤ m := Nat.div_pos hle hp
    have hr : r < p := Nat.mod_lt _ hp
    let y := x.take r
    have hy_pref : y <+: x := take_prefix r x
    have hy_len : y.length = r := length_take_of_le (hr.le.trans_eq hx_len.symm)
    let w' := (List.replicate m x).flatten ++ y
    have hw'_frac : IsFractionalPower w' p := ⟨x, y, m, hx_ne, hx_len, hm, hy_pref, rfl⟩
    have hw'_per : HasBoundedPeriod w' p :=
      hx_len ▸ hasBoundedPeriod_replicate_flatten_append hx_ne hm hy_pref
    have hw'_len : w'.length = w.length := by
      simp only [w', length_append, length_flatten_replicate, hx_len, hy_len, m, r]
      exact Nat.div_add_mod' w.length p
    have hw'_take : w'.take p = w.take p := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hm; dsimp only [w']
      rw [hk, replicate_succ, flatten_cons, append_assoc, ← hx_len, take_left, hx_len]
    exact (HasBoundedPeriod.eq_of_take_eq hw'_per h hw'_len hw'_take) ▸ hw'_frac

lemma IsFractionalPower.pos {w : List α} {p : ℕ} (h : IsFractionalPower w p) : 0 < p :=
  (isFractionalPower_iff_hasBoundedPeriod.mp h).pos

lemma IsFractionalPower.le_length {w : List α} {p : ℕ} (h : IsFractionalPower w p) :
    p ≤ w.length := (isFractionalPower_iff_hasBoundedPeriod.mp h).le_length

lemma IsFractionalPower.ne_nil {w : List α} {p : ℕ} (h : IsFractionalPower w p) : w ≠ [] :=
  ne_nil_of_length_pos (h.pos.trans_le h.le_length)

lemma not_isFractionalPower_nil (p : ℕ) : ¬ IsFractionalPower ([] : List α) p :=
  fun h ↦ h.ne_nil rfl

lemma isFractionalPower_length {w : List α} (hw : w ≠ []) : IsFractionalPower w w.length :=
  isFractionalPower_iff_hasBoundedPeriod.mpr (hasBoundedPeriod_length (length_pos_of_ne_nil hw))

instance instDecidableIsFractionalPower [DecidableEq α] (w : List α) (p : ℕ) :
    Decidable (IsFractionalPower w p) :=
  decidable_of_iff _ isFractionalPower_iff_hasBoundedPeriod.symm

/-- The repetition tail `w.drop p` of a word `w` with respect to period `p`. -/
def repetitionTail (w : List α) (p : ℕ) : List α := w.drop p

lemma repetitionTail_def (w : List α) (p : ℕ) : repetitionTail w p = w.drop p := rfl

@[simp, grind =] lemma length_repetitionTail (w : List α) (p : ℕ) :
    (repetitionTail w p).length = w.length - p := length_drop

/-- A finite word `w` is `β`-free (`List.IsPowerFreeWord β w`) if no factor `u` of `w` is a
fractional power of period `p` with `|u| / p ≥ β`. -/
def IsPowerFreeWord (β : ℝ) (w : List α) : Prop :=
  ∀ u : List α, u <:+: w → ∀ p : ℕ, IsFractionalPower u p → ¬ (β ≤ (u.length : ℝ) / (p : ℝ))

lemma isPowerFreeWord_def (β : ℝ) (w : List α) : IsPowerFreeWord β w =
    (∀ u : List α, u <:+: w → ∀ p : ℕ, IsFractionalPower u p →
      ¬ (β ≤ (u.length : ℝ) / (p : ℝ))) := rfl

@[simp, grind =] lemma isPowerFreeWord_iff {β : ℝ} {w : List α} : IsPowerFreeWord β w ↔
    ∀ u : List α, u <:+: w → ∀ p : ℕ, IsFractionalPower u p →
      ¬ (β ≤ (u.length : ℝ) / (p : ℝ)) := Iff.rfl

/-- A finite word `w` is `β^+`-free (`List.IsStrictPowerFreeWord β w`) if no factor `u` of `w`
is a fractional power of period `p` with `|u| / p > β`. -/
def IsStrictPowerFreeWord (β : ℝ) (w : List α) : Prop :=
  ∀ u : List α, u <:+: w → ∀ p : ℕ, IsFractionalPower u p → ¬ (β < (u.length : ℝ) / (p : ℝ))

lemma isStrictPowerFreeWord_def (β : ℝ) (w : List α) : IsStrictPowerFreeWord β w =
    (∀ u : List α, u <:+: w → ∀ p : ℕ, IsFractionalPower u p →
      ¬ (β < (u.length : ℝ) / (p : ℝ))) := rfl

@[simp, grind =] lemma isStrictPowerFreeWord_iff {β : ℝ} {w : List α} :
    IsStrictPowerFreeWord β w ↔ ∀ u : List α, u <:+: w → ∀ p : ℕ, IsFractionalPower u p →
      ¬ (β < (u.length : ℝ) / (p : ℝ)) := Iff.rfl

/-- A finite word `w` is `t`-tail-bounded `β`-free if no factor `u` of `w` is a fractional power
of period `p` with repetition tail length `≤ t` and `|u| / p ≥ β`. -/
def IsBoundedTailPowerFreeWord (t : ℕ) (β : ℝ) (w : List α) : Prop :=
  ∀ u : List α, u <:+: w → ∀ p : ℕ, IsFractionalPower u p →
    (repetitionTail u p).length ≤ t → ¬ (β ≤ (u.length : ℝ) / (p : ℝ))

lemma isBoundedTailPowerFreeWord_def (t : ℕ) (β : ℝ) (w : List α) :
    IsBoundedTailPowerFreeWord t β w = (∀ u : List α, u <:+: w → ∀ p : ℕ, IsFractionalPower u p →
      (repetitionTail u p).length ≤ t → ¬ (β ≤ (u.length : ℝ) / (p : ℝ))) := rfl

@[simp, grind =] lemma isBoundedTailPowerFreeWord_iff {t : ℕ} {β : ℝ} {w : List α} :
    IsBoundedTailPowerFreeWord t β w ↔ ∀ u : List α, u <:+: w → ∀ p : ℕ, IsFractionalPower u p →
      (repetitionTail u p).length ≤ t → ¬ (β ≤ (u.length : ℝ) / (p : ℝ)) := Iff.rfl

/-- A finite word `w` is `t`-tail-bounded `β^+`-free if no factor `u` of `w` is a fractional power
of period `p` with repetition tail length `≤ t` and `|u| / p > β`. -/
def IsBoundedTailStrictPowerFreeWord (t : ℕ) (β : ℝ) (w : List α) : Prop :=
  ∀ u : List α, u <:+: w → ∀ p : ℕ, IsFractionalPower u p →
    (repetitionTail u p).length ≤ t → ¬ (β < (u.length : ℝ) / (p : ℝ))

lemma isBoundedTailStrictPowerFreeWord_def (t : ℕ) (β : ℝ) (w : List α) :
    IsBoundedTailStrictPowerFreeWord t β w = (∀ u : List α, u <:+: w → ∀ p : ℕ,
      IsFractionalPower u p → (repetitionTail u p).length ≤ t →
      ¬ (β < (u.length : ℝ) / (p : ℝ))) := rfl

@[simp, grind =] lemma isBoundedTailStrictPowerFreeWord_iff {t : ℕ} {β : ℝ} {w : List α} :
    IsBoundedTailStrictPowerFreeWord t β w ↔ ∀ u : List α, u <:+: w → ∀ p : ℕ,
      IsFractionalPower u p → (repetitionTail u p).length ≤ t →
      ¬ (β < (u.length : ℝ) / (p : ℝ)) := Iff.rfl

theorem isPowerFreeWord_iff_hasBoundedPeriod {β : ℝ} {w : List α} : IsPowerFreeWord β w ↔
    ∀ u : List α, u <:+: w → ∀ p : ℕ, HasBoundedPeriod u p → ¬ (β ≤ (u.length : ℝ) / (p : ℝ)) := by
  simp only [isPowerFreeWord_iff, isFractionalPower_iff_hasBoundedPeriod]

theorem isStrictPowerFreeWord_iff_hasBoundedPeriod {β : ℝ} {w : List α} :
    IsStrictPowerFreeWord β w ↔
      ∀ u : List α, u <:+: w → ∀ p : ℕ, HasBoundedPeriod u p →
        ¬ (β < (u.length : ℝ) / (p : ℝ)) := by
  simp only [isStrictPowerFreeWord_iff, isFractionalPower_iff_hasBoundedPeriod]

theorem isBoundedTailPowerFreeWord_iff_hasBoundedPeriod {t : ℕ} {β : ℝ} {w : List α} :
    IsBoundedTailPowerFreeWord t β w ↔ ∀ u : List α, u <:+: w → ∀ p : ℕ, HasBoundedPeriod u p →
      u.length - p ≤ t → ¬ (β ≤ (u.length : ℝ) / (p : ℝ)) := by
  simp only [isBoundedTailPowerFreeWord_iff, isFractionalPower_iff_hasBoundedPeriod,
    length_repetitionTail]

theorem isBoundedTailStrictPowerFreeWord_iff_hasBoundedPeriod {t : ℕ} {β : ℝ} {w : List α} :
    IsBoundedTailStrictPowerFreeWord t β w ↔ ∀ u : List α, u <:+: w → ∀ p : ℕ,
      HasBoundedPeriod u p → u.length - p ≤ t → ¬ (β < (u.length : ℝ) / (p : ℝ)) := by
  simp only [isBoundedTailStrictPowerFreeWord_iff, isFractionalPower_iff_hasBoundedPeriod,
    length_repetitionTail]

private lemma nat_div_sub_one_le_div_iff {n a b : ℕ} (hn : 1 < n) (hb : 0 < b) :
    (n : ℝ) / ((n : ℝ) - 1) ≤ (a : ℝ) / (b : ℝ) ↔ n * b ≤ (n - 1) * a := by
  have hsub : (n : ℝ) - 1 = ((n - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (Nat.le_of_lt hn), Nat.cast_one]
  rw [hsub, div_le_div_iff₀ (by exact_mod_cast Nat.sub_pos_of_lt hn) (by exact_mod_cast hb),
    mul_comm (a : ℝ)]
  norm_cast

private lemma nat_div_sub_one_lt_div_iff {n a b : ℕ} (hn : 1 < n) (hb : 0 < b) :
    (n : ℝ) / ((n : ℝ) - 1) < (a : ℝ) / (b : ℝ) ↔ n * b < (n - 1) * a := by
  have hsub : (n : ℝ) - 1 = ((n - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (Nat.le_of_lt hn), Nat.cast_one]
  rw [hsub, div_lt_div_iff₀ (by exact_mod_cast Nat.sub_pos_of_lt hn) (by exact_mod_cast hb),
    mul_comm (a : ℝ)]
  norm_cast

/-- Natural-number cross-multiplied characterization of `(n / (n - 1))`-free words (`1 < n`). -/
theorem isPowerFreeWord_nat_div_iff {n : ℕ} (hn : 1 < n) {w : List α} :
    IsPowerFreeWord ((n : ℝ) / ((n : ℝ) - 1)) w ↔
      ∀ u : List α, u <:+: w → ∀ p : ℕ, HasBoundedPeriod u p → ¬ (n * p ≤ (n - 1) * u.length) := by
  rw [isPowerFreeWord_iff_hasBoundedPeriod]
  exact ⟨fun h u hu p hp ↦ (nat_div_sub_one_le_div_iff hn hp.pos).not.mp (h u hu p hp),
    fun h u hu p hp ↦ (nat_div_sub_one_le_div_iff hn hp.pos).not.mpr (h u hu p hp)⟩

/-- Natural-number cross-multiplied characterization of `(n / (n - 1))^+`-free words (`1 < n`). -/
theorem isStrictPowerFreeWord_nat_div_iff {n : ℕ} (hn : 1 < n) {w : List α} :
    IsStrictPowerFreeWord ((n : ℝ) / ((n : ℝ) - 1)) w ↔
      ∀ u : List α, u <:+: w → ∀ p : ℕ, HasBoundedPeriod u p → ¬ (n * p < (n - 1) * u.length) := by
  rw [isStrictPowerFreeWord_iff_hasBoundedPeriod]
  exact ⟨fun h u hu p hp ↦ (nat_div_sub_one_lt_div_iff hn hp.pos).not.mp (h u hu p hp),
    fun h u hu p hp ↦ (nat_div_sub_one_lt_div_iff hn hp.pos).not.mpr (h u hu p hp)⟩

/-- Natural-number cross-multiplied characterization of `t`-tail-bounded `(n / (n - 1))`-free
words (`1 < n`). -/
theorem isBoundedTailPowerFreeWord_nat_div_iff {t n : ℕ} (hn : 1 < n) {w : List α} :
    IsBoundedTailPowerFreeWord t ((n : ℝ) / ((n : ℝ) - 1)) w ↔
      ∀ u : List α, u <:+: w → ∀ p : ℕ, HasBoundedPeriod u p → u.length - p ≤ t →
        ¬ (n * p ≤ (n - 1) * u.length) := by
  rw [isBoundedTailPowerFreeWord_iff_hasBoundedPeriod]
  exact ⟨fun h u hu p hp ht ↦ (nat_div_sub_one_le_div_iff hn hp.pos).not.mp (h u hu p hp ht),
    fun h u hu p hp ht ↦ (nat_div_sub_one_le_div_iff hn hp.pos).not.mpr (h u hu p hp ht)⟩

/-- Natural-number cross-multiplied characterization of `t`-tail-bounded `(n / (n - 1))^+`-free
words (`1 < n`). -/
theorem isBoundedTailStrictPowerFreeWord_nat_div_iff {t n : ℕ} (hn : 1 < n) {w : List α} :
    IsBoundedTailStrictPowerFreeWord t ((n : ℝ) / ((n : ℝ) - 1)) w ↔
      ∀ u : List α, u <:+: w → ∀ p : ℕ, HasBoundedPeriod u p → u.length - p ≤ t →
        ¬ (n * p < (n - 1) * u.length) := by
  rw [isBoundedTailStrictPowerFreeWord_iff_hasBoundedPeriod]
  exact ⟨fun h u hu p hp ht ↦ (nat_div_sub_one_lt_div_iff hn hp.pos).not.mp (h u hu p hp ht),
    fun h u hu p hp ht ↦ (nat_div_sub_one_lt_div_iff hn hp.pos).not.mpr (h u hu p hp ht)⟩

/-- A finite word `w` is `2`-free iff it is square-free (`List.IsSquareFree w`). -/
theorem isPowerFreeWord_two_iff_isSquareFree {w : List α} :
    IsPowerFreeWord 2 w ↔ IsSquareFree w := by
  have htwo : (2 : ℝ) = ((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) - 1) := by norm_num
  rw [htwo, isPowerFreeWord_nat_div_iff (by omega : 1 < 2)]
  simp only [Nat.reduceSub, Nat.one_mul]
  constructor
  · intro h x hx hinf
    have hper : HasBoundedPeriod (x ++ x) x.length := by
      rw [hasBoundedPeriod_iff_take_eq_drop]
      refine ⟨length_pos_of_ne_nil hx, by rw [length_append]; omega, ?_⟩
      rw [length_append, show x.length + x.length - x.length = x.length by omega, take_left,
        drop_left]
    exact h (x ++ x) hinf x.length hper (by rw [length_append]; omega)
  · intro h u hu p hp h2p
    have htd := (hasBoundedPeriod_iff_take_eq_drop.mp (hp.take (by omega : p ≤ 2 * p))).2.2
    have htake_len : (u.take (2 * p)).length = 2 * p := length_take_of_le h2p
    rw [htake_len, show 2 * p - p = p by omega, take_take, Nat.min_eq_left (by omega)] at htd
    have hsq : u.take p ++ u.take p = u.take (2 * p) := by
      conv_rhs => rw [← take_append_drop p (u.take (2 * p)), ← htd, take_take,
        Nat.min_eq_left (by omega)]
    have hne : u.take p ≠ [] := ne_nil_of_length_pos (by
      rw [length_take_of_le hp.le_length]; exact hp.pos)
    exact h (u.take p) hne (hsq ▸ (take_prefix (2 * p) u).isInfix.trans hu)

/-- A finite word `w` is `2^+`-free iff it is overlap-free (`List.IsOverlapFreeWord w`). -/
theorem isStrictPowerFreeWord_two_iff_isOverlapFreeWord {w : List α} :
    IsStrictPowerFreeWord 2 w ↔ IsOverlapFreeWord w := by
  have htwo : (2 : ℝ) = ((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) - 1) := by norm_num
  rw [htwo, isStrictPowerFreeWord_nat_div_iff (by omega : 1 < 2)]
  simp only [Nat.reduceSub, Nat.one_mul, isOverlapFreeWord_iff]
  constructor
  · rintro h v hv ⟨a, x, rfl⟩
    let p := ([a] ++ x).length
    have hp_eq : p = x.length + 1 := by simp only [p, length_append, length_singleton]; omega
    have hv_len : ([a] ++ x ++ [a] ++ x ++ [a]).length = 2 * p + 1 := by
      simp only [length_append, length_cons, length_nil] at *; omega
    have hv_per : HasBoundedPeriod ([a] ++ x ++ [a] ++ x ++ [a]) p := by
      rw [hasBoundedPeriod_iff_take_eq_drop]
      refine ⟨by omega, by omega, ?_⟩
      rw [hv_len, show 2 * p + 1 - p = p + 1 by omega]
      have hlen1 : ([a] ++ x ++ [a]).length = p + 1 := by
        simp only [length_append, length_cons, length_nil] at *; omega
      have hL : ([a] ++ x ++ [a] ++ x ++ [a]).take (p + 1) = [a] ++ x ++ [a] := by
        rw [show [a] ++ x ++ [a] ++ x ++ [a] = ([a] ++ x ++ [a]) ++ (x ++ [a]) by
          simp only [append_assoc], ← hlen1, take_left]
      have hR : ([a] ++ x ++ [a] ++ x ++ [a]).drop p = [a] ++ x ++ [a] := by
        rw [show [a] ++ x ++ [a] ++ x ++ [a] = ([a] ++ x) ++ ([a] ++ x ++ [a]) by
          simp only [append_assoc]]
        exact drop_left
      exact hL.trans hR.symm
    exact h _ hv p hv_per (by omega)
  · intro h u hu p hp hlt
    let v := u.take (2 * p + 1)
    have hv_len : v.length = 2 * p + 1 := length_take_of_le (by omega)
    have hv_td := (hasBoundedPeriod_iff_take_eq_drop.mp (hp.take (by omega : p ≤ 2 * p + 1))).2.2
    have hv_ov : IsWordOverlap v := isWordOverlap_iff_take_eq_drop.mpr
      ⟨by have := hp.pos; omega, by omega, by
        rwa [show (v.length + 1) / 2 = v.length - p by rw [hv_len]; omega,
          show v.length / 2 = p by rw [hv_len]; omega]⟩
    exact h v ((take_prefix _ _).isInfix.trans hu) hv_ov

/-! ### 2. Structural Closure, Invariance, and Monotonicity -/

lemma isPowerFreeWord_nil (β : ℝ) : IsPowerFreeWord β ([] : List α) := fun _ hu p hp ↦
  absurd (infix_nil.mp hu ▸ hp) (not_isFractionalPower_nil p)

lemma isStrictPowerFreeWord_nil (β : ℝ) : IsStrictPowerFreeWord β ([] : List α) :=
  fun _ hu p hp ↦ absurd (infix_nil.mp hu ▸ hp) (not_isFractionalPower_nil p)

lemma isBoundedTailPowerFreeWord_nil (t : ℕ) (β : ℝ) :
    IsBoundedTailPowerFreeWord t β ([] : List α) := fun _ hu p hp _ ↦
  absurd (infix_nil.mp hu ▸ hp) (not_isFractionalPower_nil p)

lemma isBoundedTailStrictPowerFreeWord_nil (t : ℕ) (β : ℝ) :
    IsBoundedTailStrictPowerFreeWord t β ([] : List α) := fun _ hu p hp _ ↦
  absurd (infix_nil.mp hu ▸ hp) (not_isFractionalPower_nil p)

lemma isPowerFreeWord_singleton {β : ℝ} (hβ : 1 < β) (a : α) : IsPowerFreeWord β [a] := by
  intro u hu p hp hle
  have hlen := hu.length_le; have hpos := hp.pos; have hplen := hp.le_length
  have hu1 : u.length = 1 := by simp only [length_singleton] at hlen; omega
  have hp1 : p = 1 := by omega
  rw [hu1, hp1, Nat.cast_one, div_one] at hle; linarith

lemma isStrictPowerFreeWord_singleton {β : ℝ} (hβ : 1 ≤ β) (a : α) :
    IsStrictPowerFreeWord β [a] := by
  intro u hu p hp hlt
  have hlen := hu.length_le; have hpos := hp.pos; have hplen := hp.le_length
  have hu1 : u.length = 1 := by simp only [length_singleton] at hlen; omega
  have hp1 : p = 1 := by omega
  rw [hu1, hp1, Nat.cast_one, div_one] at hlt; linarith

lemma IsPowerFreeWord.of_infix {β : ℝ} {u w : List α} (hw : IsPowerFreeWord β w)
    (h : u <:+: w) : IsPowerFreeWord β u := fun v hv ↦ hw v (hv.trans h)

lemma IsPowerFreeWord.of_prefix {β : ℝ} {u w : List α} (hw : IsPowerFreeWord β w)
    (h : u <+: w) : IsPowerFreeWord β u := hw.of_infix h.isInfix

lemma IsPowerFreeWord.of_suffix {β : ℝ} {u w : List α} (hw : IsPowerFreeWord β w)
    (h : u <:+ w) : IsPowerFreeWord β u := hw.of_infix h.isInfix

lemma IsStrictPowerFreeWord.of_infix {β : ℝ} {u w : List α} (hw : IsStrictPowerFreeWord β w)
    (h : u <:+: w) : IsStrictPowerFreeWord β u := fun v hv ↦ hw v (hv.trans h)

lemma IsStrictPowerFreeWord.of_prefix {β : ℝ} {u w : List α} (hw : IsStrictPowerFreeWord β w)
    (h : u <+: w) : IsStrictPowerFreeWord β u := hw.of_infix h.isInfix

lemma IsStrictPowerFreeWord.of_suffix {β : ℝ} {u w : List α} (hw : IsStrictPowerFreeWord β w)
    (h : u <:+ w) : IsStrictPowerFreeWord β u := hw.of_infix h.isInfix

lemma IsBoundedTailPowerFreeWord.of_infix {t : ℕ} {β : ℝ} {u w : List α}
    (hw : IsBoundedTailPowerFreeWord t β w) (h : u <:+: w) :
    IsBoundedTailPowerFreeWord t β u := fun v hv ↦ hw v (hv.trans h)

lemma IsBoundedTailPowerFreeWord.of_prefix {t : ℕ} {β : ℝ} {u w : List α}
    (hw : IsBoundedTailPowerFreeWord t β w) (h : u <+: w) :
    IsBoundedTailPowerFreeWord t β u := hw.of_infix h.isInfix

lemma IsBoundedTailPowerFreeWord.of_suffix {t : ℕ} {β : ℝ} {u w : List α}
    (hw : IsBoundedTailPowerFreeWord t β w) (h : u <:+ w) :
    IsBoundedTailPowerFreeWord t β u := hw.of_infix h.isInfix

lemma IsBoundedTailStrictPowerFreeWord.of_infix {t : ℕ} {β : ℝ} {u w : List α}
    (hw : IsBoundedTailStrictPowerFreeWord t β w) (h : u <:+: w) :
    IsBoundedTailStrictPowerFreeWord t β u := fun v hv ↦ hw v (hv.trans h)

lemma IsBoundedTailStrictPowerFreeWord.of_prefix {t : ℕ} {β : ℝ} {u w : List α}
    (hw : IsBoundedTailStrictPowerFreeWord t β w) (h : u <+: w) :
    IsBoundedTailStrictPowerFreeWord t β u := hw.of_infix h.isInfix

lemma IsBoundedTailStrictPowerFreeWord.of_suffix {t : ℕ} {β : ℝ} {u w : List α}
    (hw : IsBoundedTailStrictPowerFreeWord t β w) (h : u <:+ w) :
    IsBoundedTailStrictPowerFreeWord t β u := hw.of_infix h.isInfix

private lemma isFractionalPower_reverse_iff {u : List α} {p : ℕ} :
    IsFractionalPower u.reverse p ↔ IsFractionalPower u p := by
  simp only [isFractionalPower_iff_hasBoundedPeriod]
  exact ⟨fun h ↦ by simpa only [reverse_reverse] using h.reverse, HasBoundedPeriod.reverse⟩

lemma IsPowerFreeWord.reverse {β : ℝ} {w : List α} (hw : IsPowerFreeWord β w) :
    IsPowerFreeWord β w.reverse := fun u hu p hp ↦ by
  simpa only [length_reverse] using hw u.reverse
    (by simpa only [reverse_reverse] using reverse_infix.mpr hu) p
    (isFractionalPower_reverse_iff.mpr hp)

lemma isPowerFreeWord_reverse_iff {β : ℝ} {w : List α} :
    IsPowerFreeWord β w.reverse ↔ IsPowerFreeWord β w :=
  ⟨fun h ↦ by simpa only [reverse_reverse] using h.reverse, IsPowerFreeWord.reverse⟩

lemma IsStrictPowerFreeWord.reverse {β : ℝ} {w : List α} (hw : IsStrictPowerFreeWord β w) :
    IsStrictPowerFreeWord β w.reverse := fun u hu p hp ↦ by
  simpa only [length_reverse] using hw u.reverse
    (by simpa only [reverse_reverse] using reverse_infix.mpr hu) p
    (isFractionalPower_reverse_iff.mpr hp)

lemma isStrictPowerFreeWord_reverse_iff {β : ℝ} {w : List α} :
    IsStrictPowerFreeWord β w.reverse ↔ IsStrictPowerFreeWord β w :=
  ⟨fun h ↦ by simpa only [reverse_reverse] using h.reverse, IsStrictPowerFreeWord.reverse⟩

lemma IsBoundedTailPowerFreeWord.reverse {t : ℕ} {β : ℝ} {w : List α}
    (hw : IsBoundedTailPowerFreeWord t β w) : IsBoundedTailPowerFreeWord t β w.reverse :=
  fun u hu p hp ht ↦ by
    simpa only [length_reverse] using hw u.reverse
      (by simpa only [reverse_reverse] using reverse_infix.mpr hu) p
      (isFractionalPower_reverse_iff.mpr hp)
      (by simpa only [length_repetitionTail, length_reverse] using ht)

lemma isBoundedTailPowerFreeWord_reverse_iff {t : ℕ} {β : ℝ} {w : List α} :
    IsBoundedTailPowerFreeWord t β w.reverse ↔ IsBoundedTailPowerFreeWord t β w :=
  ⟨fun h ↦ by simpa only [reverse_reverse] using h.reverse, IsBoundedTailPowerFreeWord.reverse⟩

lemma IsBoundedTailStrictPowerFreeWord.reverse {t : ℕ} {β : ℝ} {w : List α}
    (hw : IsBoundedTailStrictPowerFreeWord t β w) :
    IsBoundedTailStrictPowerFreeWord t β w.reverse := fun u hu p hp ht ↦ by
  simpa only [length_reverse] using hw u.reverse
    (by simpa only [reverse_reverse] using reverse_infix.mpr hu) p
    (isFractionalPower_reverse_iff.mpr hp)
    (by simpa only [length_repetitionTail, length_reverse] using ht)

lemma isBoundedTailStrictPowerFreeWord_reverse_iff {t : ℕ} {β : ℝ} {w : List α} :
    IsBoundedTailStrictPowerFreeWord t β w.reverse ↔ IsBoundedTailStrictPowerFreeWord t β w :=
  ⟨fun h ↦ by simpa only [reverse_reverse] using h.reverse,
    IsBoundedTailStrictPowerFreeWord.reverse⟩

private lemma hasBoundedPeriod_map_iff_of_injective {f : α → β} (hf : Function.Injective f)
    {u : List α} {p : ℕ} : HasBoundedPeriod (u.map f) p ↔ HasBoundedPeriod u p := by
  simp only [hasBoundedPeriod_iff_getElem, length_map, getElem_map]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun i hi ↦ hf (h3 i hi)⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun i hi ↦ congrArg f (h3 i hi)⟩⟩

private lemma isFractionalPower_map_iff_of_injective {f : α → β} (hf : Function.Injective f)
    {u : List α} {p : ℕ} : IsFractionalPower (u.map f) p ↔ IsFractionalPower u p := by
  simp only [isFractionalPower_iff_hasBoundedPeriod, hasBoundedPeriod_map_iff_of_injective hf]

theorem isPowerFreeWord_map_iff_of_injective {f : α → β} (hf : Function.Injective f)
    {γ : ℝ} {w : List α} : IsPowerFreeWord γ (w.map f) ↔ IsPowerFreeWord γ w := by
  refine ⟨fun h u hu p hp ↦ ?_, fun h u hu p hp ↦ ?_⟩
  · simpa only [length_map] using h (u.map f) (infix_map_iff.mpr ⟨u, hu, rfl⟩) p
      ((isFractionalPower_map_iff_of_injective hf).mpr hp)
  · obtain ⟨v, hvw, rfl⟩ := infix_map_iff.mp hu
    simpa only [length_map] using h v hvw p ((isFractionalPower_map_iff_of_injective hf).mp hp)

theorem isStrictPowerFreeWord_map_iff_of_injective {f : α → β} (hf : Function.Injective f)
    {γ : ℝ} {w : List α} : IsStrictPowerFreeWord γ (w.map f) ↔ IsStrictPowerFreeWord γ w := by
  refine ⟨fun h u hu p hp ↦ ?_, fun h u hu p hp ↦ ?_⟩
  · simpa only [length_map] using h (u.map f) (infix_map_iff.mpr ⟨u, hu, rfl⟩) p
      ((isFractionalPower_map_iff_of_injective hf).mpr hp)
  · obtain ⟨v, hvw, rfl⟩ := infix_map_iff.mp hu
    simpa only [length_map] using h v hvw p ((isFractionalPower_map_iff_of_injective hf).mp hp)

theorem isBoundedTailPowerFreeWord_map_iff_of_injective {f : α → β} (hf : Function.Injective f)
    {t : ℕ} {γ : ℝ} {w : List α} :
    IsBoundedTailPowerFreeWord t γ (w.map f) ↔ IsBoundedTailPowerFreeWord t γ w := by
  refine ⟨fun h u hu p hp ht ↦ ?_, fun h u hu p hp ht ↦ ?_⟩
  · simpa only [length_map] using h (u.map f) (infix_map_iff.mpr ⟨u, hu, rfl⟩) p
      ((isFractionalPower_map_iff_of_injective hf).mpr hp)
      (by simpa only [length_repetitionTail, length_map] using ht)
  · obtain ⟨v, hvw, rfl⟩ := infix_map_iff.mp hu
    simpa only [length_map] using h v hvw p ((isFractionalPower_map_iff_of_injective hf).mp hp)
      (by simpa only [length_repetitionTail, length_map] using ht)

theorem isBoundedTailStrictPowerFreeWord_map_iff_of_injective {f : α → β}
    (hf : Function.Injective f) {t : ℕ} {γ : ℝ} {w : List α} :
    IsBoundedTailStrictPowerFreeWord t γ (w.map f) ↔ IsBoundedTailStrictPowerFreeWord t γ w := by
  refine ⟨fun h u hu p hp ht ↦ ?_, fun h u hu p hp ht ↦ ?_⟩
  · simpa only [length_map] using h (u.map f) (infix_map_iff.mpr ⟨u, hu, rfl⟩) p
      ((isFractionalPower_map_iff_of_injective hf).mpr hp)
      (by simpa only [length_repetitionTail, length_map] using ht)
  · obtain ⟨v, hvw, rfl⟩ := infix_map_iff.mp hu
    simpa only [length_map] using h v hvw p ((isFractionalPower_map_iff_of_injective hf).mp hp)
      (by simpa only [length_repetitionTail, length_map] using ht)

lemma IsPowerFreeWord.mono {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂) {w : List α}
    (hw : IsPowerFreeWord β₁ w) : IsPowerFreeWord β₂ w :=
  fun u hu p hp hle ↦ hw u hu p hp (hβ.trans hle)

lemma IsStrictPowerFreeWord.mono {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂) {w : List α}
    (hw : IsStrictPowerFreeWord β₁ w) : IsStrictPowerFreeWord β₂ w :=
  fun u hu p hp hlt ↦ hw u hu p hp (hβ.trans_lt hlt)

lemma IsPowerFreeWord.isStrictPowerFreeWord {β : ℝ} {w : List α}
    (hw : IsPowerFreeWord β w) : IsStrictPowerFreeWord β w :=
  fun u hu p hp hlt ↦ hw u hu p hp hlt.le

lemma IsStrictPowerFreeWord.isPowerFreeWord_of_lt {β₁ β₂ : ℝ} (hβ : β₁ < β₂) {w : List α}
    (hw : IsStrictPowerFreeWord β₁ w) : IsPowerFreeWord β₂ w :=
  fun u hu p hp hle ↦ hw u hu p hp (hβ.trans_le hle)

lemma IsPowerFreeWord.isBoundedTailPowerFreeWord {β : ℝ} {w : List α}
    (hw : IsPowerFreeWord β w) (t : ℕ) : IsBoundedTailPowerFreeWord t β w :=
  fun u hu p hp _ ↦ hw u hu p hp

lemma IsStrictPowerFreeWord.isBoundedTailStrictPowerFreeWord {β : ℝ} {w : List α}
    (hw : IsStrictPowerFreeWord β w) (t : ℕ) : IsBoundedTailStrictPowerFreeWord t β w :=
  fun u hu p hp _ ↦ hw u hu p hp

lemma IsBoundedTailPowerFreeWord.mono {t₁ t₂ : ℕ} {β₁ β₂ : ℝ} (ht : t₂ ≤ t₁) (hβ : β₁ ≤ β₂)
    {w : List α} (hw : IsBoundedTailPowerFreeWord t₁ β₁ w) : IsBoundedTailPowerFreeWord t₂ β₂ w :=
  fun u hu p hp htu hle ↦ hw u hu p hp (htu.trans ht) (hβ.trans hle)

lemma IsBoundedTailStrictPowerFreeWord.mono {t₁ t₂ : ℕ} {β₁ β₂ : ℝ} (ht : t₂ ≤ t₁) (hβ : β₁ ≤ β₂)
    {w : List α} (hw : IsBoundedTailStrictPowerFreeWord t₁ β₁ w) :
    IsBoundedTailStrictPowerFreeWord t₂ β₂ w :=
  fun u hu p hp htu hlt ↦ hw u hu p hp (htu.trans ht) (hβ.trans_lt hlt)

lemma IsBoundedTailPowerFreeWord.isBoundedTailStrictPowerFreeWord {t : ℕ} {β : ℝ} {w : List α}
    (hw : IsBoundedTailPowerFreeWord t β w) : IsBoundedTailStrictPowerFreeWord t β w :=
  fun u hu p hp ht hlt ↦ hw u hu p hp ht hlt.le

lemma IsBoundedTailStrictPowerFreeWord.isBoundedTailPowerFreeWord_of_lt {t : ℕ} {β₁ β₂ : ℝ}
    (hβ : β₁ < β₂) {w : List α} (hw : IsBoundedTailStrictPowerFreeWord t β₁ w) :
    IsBoundedTailPowerFreeWord t β₂ w :=
  fun u hu p hp ht hle ↦ hw u hu p hp ht (hβ.trans_le hle)

/-! ### 3. Concrete Fractional-Power and Power-Free Witnesses -/

private lemma isStrictPowerFreeWord_nat_div_iff_bounded {n : ℕ} (hn : 1 < n) {w : List α} :
    IsStrictPowerFreeWord ((n : ℝ) / ((n : ℝ) - 1)) w ↔
      ∀ t ∈ w.tails, ∀ u ∈ t.inits, ∀ p ∈ List.range (u.length + 1),
        HasBoundedPeriod u p → ¬ (n * p < (n - 1) * u.length) := by
  rw [isStrictPowerFreeWord_nat_div_iff hn]
  exact ⟨fun h t ht u hu p _ hp ↦ h u (infix_iff_mem_tails_inits.mpr ⟨t, ht, hu⟩) p hp,
    fun h u hu p hp ↦ by
      rcases infix_iff_mem_tails_inits.mp hu with ⟨t, ht, hut⟩
      exact h t ht u hut p (mem_range.mpr (Nat.lt_succ_of_le hp.le_length)) hp⟩

/-- Positive witness: `[0, 1, 0]` over `Fin 2` is `(3 / 2)^+`-free. -/
lemma isStrictPowerFreeWord_three_halves_zero_one_zero :
    IsStrictPowerFreeWord (3 / 2 : ℝ) ([0, 1, 0] : List (Fin 2)) := by
  have h32 : (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) / (((3 : ℕ) : ℝ) - 1) := by norm_num
  rw [h32, isStrictPowerFreeWord_nat_div_iff_bounded (by omega : 1 < 3)]; decide

/-- Negative witness: `[0, 1, 0]` over `Fin 2` is not `(3 / 2)`-free. -/
lemma not_isPowerFreeWord_three_halves_zero_one_zero :
    ¬ IsPowerFreeWord (3 / 2 : ℝ) ([0, 1, 0] : List (Fin 2)) := fun h ↦ by
  refine h [0, 1, 0] (infix_refl _) 2
    (isFractionalPower_iff_hasBoundedPeriod.mpr hasBoundedPeriod_zero_one_zero_two) ?_; norm_num

/-- Positive fractional-power witness: `"hotshots".toList` is a fractional power of period `4`. -/
lemma isFractionalPower_hotshots : IsFractionalPower "hotshots".toList 4 :=
  ⟨"hots".toList, [], 2, by decide, rfl, by decide, nil_prefix, rfl⟩

/-- Negative `2`-free witness: `"hotshots".toList` is not `2`-free. -/
lemma not_isPowerFreeWord_two_hotshots : ¬ IsPowerFreeWord 2 "hotshots".toList := fun h ↦ by
  refine h "hotshots".toList (infix_refl _) 4 isFractionalPower_hotshots ?_; norm_num

/-- Positive `2`-free witness: `"minimize".toList` is `2`-free (square-free). -/
lemma isPowerFreeWord_two_minimize : IsPowerFreeWord 2 "minimize".toList :=
  isPowerFreeWord_two_iff_isSquareFree.mpr (by decide)

end FractionalPowerBasic

end List

namespace Language

/-! ### 4. Factorial Languages, Word Counts, and Fekete Growth Rates -/

section FactorialLanguage

variable {α β : Type*}

/-- A language `L : Language α` is factorial if `w ∈ L` and `u <:+: w` imply `u ∈ L`. -/
def IsFactorial (L : Language α) : Prop := ∀ ⦃u w : List α⦄, w ∈ L → u <:+: w → u ∈ L

lemma isFactorial_def (L : Language α) :
    IsFactorial L = (∀ ⦃u w : List α⦄, w ∈ L → u <:+: w → u ∈ L) := rfl

@[simp, grind =] lemma isFactorial_iff {L : Language α} :
    IsFactorial L ↔ ∀ ⦃u w : List α⦄, w ∈ L → u <:+: w → u ∈ L := Iff.rfl

lemma IsFactorial.mem_of_prefix {L : Language α} (hL : L.IsFactorial) {u w : List α}
    (hu : u <+: w) (hw : w ∈ L) : u ∈ L := hL hw hu.isInfix

lemma IsFactorial.mem_of_suffix {L : Language α} (hL : L.IsFactorial) {u w : List α}
    (hu : u <:+ w) (hw : w ∈ L) : u ∈ L := hL hw hu.isInfix

lemma IsFactorial.nil_mem_of_mem {L : Language α} (hL : L.IsFactorial) {w : List α}
    (hw : w ∈ L) : [] ∈ L := hL hw List.nil_infix

lemma IsFactorial.map {L : Language α} (hL : L.IsFactorial) (f : α → β) :
    (L.map f).IsFactorial := by
  rintro u _ ⟨w, hw, rfl⟩ hu; obtain ⟨v, hvw, rfl⟩ := List.infix_map_iff.mp hu
  exact ⟨v, hL hw hvw, rfl⟩

/-- The number `c_L(n)` of words of length `n` in `L : Language α`. -/
noncomputable def countOfLength (L : Language α) (n : ℕ) : ℕ :=
  Nat.card { w : List α // w ∈ L ∧ w.length = n }

lemma countOfLength_def (L : Language α) (n : ℕ) :
    L.countOfLength n = Nat.card { w : List α // w ∈ L ∧ w.length = n } := rfl

/-- Bijection between `(Fin n → α)` and length-`n` words over `α`. -/
def equivFunFinLengthEq (α : Type*) (n : ℕ) : (Fin n → α) ≃ { w : List α // w.length = n } where
  toFun g := ⟨List.ofFn g, List.length_ofFn⟩
  invFun w i := w.val[i.val]'(w.property.symm ▸ i.isLt)
  left_inv g := by ext i; simp only [List.getElem_ofFn, Fin.eta]
  right_inv w := Subtype.ext (List.ext_getElem (by simp [w.property]) (fun i hi _ ↦ by simp))

lemma finite_length_eq (α : Type*) [Finite α] (n : ℕ) :
    Finite { w : List α // w.length = n } :=
  Finite.of_equiv (Fin n → α) (equivFunFinLengthEq α n)

lemma finite_mem_and_length_eq [Finite α] (L : Language α) (n : ℕ) :
    Finite { w : List α // w ∈ L ∧ w.length = n } :=
  have : Finite { w : List α // w.length = n } := finite_length_eq α n
  Finite.of_injective
    (fun x : { w : List α // w ∈ L ∧ w.length = n } ↦
      (⟨x.val, x.property.2⟩ : { w : List α // w.length = n }))
    (fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Subtype.ext (Subtype.mk.inj h))

theorem countOfLength_le_card_pow [Fintype α] (L : Language α) (n : ℕ) :
    L.countOfLength n ≤ Fintype.card α ^ n := by
  have : Finite { w : List α // w.length = n } := finite_length_eq α n
  calc L.countOfLength n ≤ Nat.card { w : List α // w.length = n } :=
        Nat.card_le_card_of_injective
          (fun x : { w : List α // w ∈ L ∧ w.length = n } ↦
            (⟨x.val, x.property.2⟩ : { w : List α // w.length = n }))
          (fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Subtype.ext (Subtype.mk.inj h))
    _ = Nat.card (Fin n → α) := Nat.card_congr (equivFunFinLengthEq α n).symm
    _ = Fintype.card (Fin n → α) := Nat.card_eq_fintype_card
    _ = Fintype.card α ^ n := by rw [Fintype.card_fun, Fintype.card_fin]

lemma countOfLength_zero_of_nil_mem {L : Language α} (h : [] ∈ L) :
    L.countOfLength 0 = 1 := by
  have : Subsingleton { w : List α // w ∈ L ∧ w.length = 0 } :=
    ⟨fun ⟨a, _, ha⟩ ⟨b, _, hb⟩ ↦ Subtype.ext
      ((List.length_eq_zero_iff.mp ha).trans (List.length_eq_zero_iff.mp hb).symm)⟩
  have : Nonempty { w : List α // w ∈ L ∧ w.length = 0 } := ⟨⟨[], h, rfl⟩⟩
  exact Nat.card_unique

lemma countOfLength_mono [Finite α] {L₁ L₂ : Language α} (h : L₁ ≤ L₂) (n : ℕ) :
    L₁.countOfLength n ≤ L₂.countOfLength n := by
  have : Finite { w : List α // w ∈ L₂ ∧ w.length = n } := finite_mem_and_length_eq L₂ n
  exact Nat.card_le_card_of_injective
    (fun x : { w : List α // w ∈ L₁ ∧ w.length = n } ↦
      (⟨x.val, h x.property.1, x.property.2⟩ : { w : List α // w ∈ L₂ ∧ w.length = n }))
    (fun ⟨_, _⟩ ⟨_, _⟩ hx ↦ Subtype.ext (Subtype.mk.inj hx))

/-- Invariance of `Language.countOfLength` under an alphabet bijection `e : α ≃ β`. -/
theorem countOfLength_map_equiv (e : α ≃ β) (L : Language α) (n : ℕ) :
    (L.map e).countOfLength n = L.countOfLength n := by
  refine Nat.card_congr
    { toFun := fun ⟨u, hu, hlen⟩ ↦ ⟨u.map e.symm, by
        rcases hu with ⟨w, hw, rfl⟩
        have heq : (w.map e).map e.symm = w := by simp [List.map_map, Function.comp_def]
        rw [heq]; exact hw, by simp [hlen]⟩
      invFun := fun ⟨w, hw, hlen⟩ ↦ ⟨w.map e, ⟨w, hw, rfl⟩, by simp [hlen]⟩
      left_inv := fun ⟨u, _, _⟩ ↦ Subtype.ext (by simp [List.map_map, Function.comp_def])
      right_inv := fun ⟨w, _, _⟩ ↦ Subtype.ext (by simp [List.map_map, Function.comp_def]) }

/-- Finset-cardinality bridge linking `Language.countOfLength` to `List.wordsOfLength α n`. -/
theorem countOfLength_eq_card_filter_wordsOfLength [Fintype α] [DecidableEq α]
    (L : Language α) [DecidablePred (· ∈ L)] (n : ℕ) :
    L.countOfLength n = ((List.wordsOfLength α n).filter (· ∈ L)).card := by
  let e : ↥((List.wordsOfLength α n).filter (· ∈ L)) ≃
      { w : List α // w ∈ L ∧ w.length = n } :=
    { toFun := fun ⟨w, hw⟩ ↦ by
        rw [Finset.mem_filter, List.mem_wordsOfLength] at hw; exact ⟨w, hw.2, hw.1⟩
      invFun := fun ⟨w, hwL, hwn⟩ ↦
        ⟨w, Finset.mem_filter.mpr ⟨List.mem_wordsOfLength.mpr hwn, hwL⟩⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [countOfLength_def, ← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- The exponential growth rate `lim_{n → ∞} c_L(n)^(1/n)` of a language `L : Language α`. -/
noncomputable def growthRate (L : Language α) : ℝ :=
  Filter.limUnder Filter.atTop (fun n : ℕ ↦ (L.countOfLength n : ℝ) ^ (n : ℝ)⁻¹)

lemma growthRate_def (L : Language α) : L.growthRate =
    Filter.limUnder Filter.atTop (fun n : ℕ ↦ (L.countOfLength n : ℝ) ^ (n : ℝ)⁻¹) := rfl

theorem growthRate_map_equiv (e : α ≃ β) (L : Language α) :
    (L.map e).growthRate = L.growthRate := by simp only [growthRate_def, countOfLength_map_equiv]

/-- Submultiplicativity for factorial languages over a finite alphabet. -/
theorem IsFactorial.countOfLength_add_le_mul [Finite α] {L : Language α} (hL : L.IsFactorial)
    (m n : ℕ) : L.countOfLength (m + n) ≤ L.countOfLength m * L.countOfLength n := by
  have : Finite { w : List α // w ∈ L ∧ w.length = m } := finite_mem_and_length_eq L m
  have : Finite { w : List α // w ∈ L ∧ w.length = n } := finite_mem_and_length_eq L n
  let split : { w : List α // w ∈ L ∧ w.length = m + n } →
      { u : List α // u ∈ L ∧ u.length = m } × { v : List α // v ∈ L ∧ v.length = n } :=
    fun ⟨w, hwL, hwlen⟩ ↦
      (⟨w.take m, hL.mem_of_prefix (List.take_prefix m w) hwL, List.length_take_of_le (by omega)⟩,
        ⟨w.drop m, hL.mem_of_suffix (List.drop_suffix m w) hwL,
          by simp only [List.length_drop, hwlen]; omega⟩)
  have hinj : Function.Injective split := by
    rintro ⟨w₁, _, _⟩ ⟨w₂, _, _⟩ heq
    have h1 : w₁.take m = w₂.take m := congrArg (fun p ↦ p.1.val) heq
    have h2 : w₁.drop m = w₂.drop m := congrArg (fun p ↦ p.2.val) heq
    apply Subtype.ext; dsimp only
    rw [← List.take_append_drop m w₁, ← List.take_append_drop m w₂, h1, h2]
  simpa only [countOfLength_def, Nat.card_prod] using Nat.card_le_card_of_injective split hinj

theorem IsFactorial.submultiplicative_countOfLength [Finite α] {L : Language α}
    (hL : L.IsFactorial) : Submultiplicative (fun n : ℕ ↦ (L.countOfLength n : ℝ)) := by
  intro m n; dsimp only; exact_mod_cast hL.countOfLength_add_le_mul m n

/-- **Fekete convergence for factorial languages**: `c_L(n)^(1/n) → L.growthRate` as `n → ∞`. -/
theorem IsFactorial.tendsto_growthRate [Finite α] {L : Language α} (hL : L.IsFactorial) :
    Tendsto (fun n : ℕ ↦ (L.countOfLength n : ℝ) ^ (n : ℝ)⁻¹) atTop (𝓝 L.growthRate) := by
  have ht := hL.submultiplicative_countOfLength.tendsto_lim (fun _ ↦ Nat.cast_nonneg _)
  rwa [growthRate_def, ht.limUnder_eq]

theorem IsFactorial.growthRate_eq_sInf [Finite α] {L : Language α} (hL : L.IsFactorial) :
    L.growthRate = sInf ((fun n : ℕ ↦ (L.countOfLength n : ℝ) ^ (n : ℝ)⁻¹) '' Set.Ici 1) := by
  have ht := hL.submultiplicative_countOfLength.tendsto_lim (fun _ ↦ Nat.cast_nonneg _)
  rw [growthRate_def, ht.limUnder_eq, Submultiplicative.lim]

theorem IsFactorial.growthRate_le_rpow [Finite α] {L : Language α} (hL : L.IsFactorial)
    {n : ℕ} (hn : n ≠ 0) : L.growthRate ≤ (L.countOfLength n : ℝ) ^ (n : ℝ)⁻¹ := by
  rw [hL.growthRate_eq_sInf]
  exact hL.submultiplicative_countOfLength.lim_le_rpow (fun _ ↦ Nat.cast_nonneg _) hn

theorem IsFactorial.growthRate_nonneg [Finite α] {L : Language α} (hL : L.IsFactorial) :
    0 ≤ L.growthRate :=
  ge_of_tendsto hL.tendsto_growthRate
    (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem IsFactorial.growthRate_mono [Finite α] {L₁ L₂ : Language α}
    (hL₁ : L₁.IsFactorial) (hL₂ : L₂.IsFactorial) (hsub : L₁ ≤ L₂) :
    L₁.growthRate ≤ L₂.growthRate := by
  refine le_of_tendsto_of_tendsto hL₁.tendsto_growthRate hL₂.tendsto_growthRate ?_
  filter_upwards with n
  exact Real.rpow_le_rpow (Nat.cast_nonneg _)
    (by exact_mod_cast countOfLength_mono hsub n) (inv_nonneg.mpr (Nat.cast_nonneg n))

/-- Step-ratio lower bound on `L.growthRate` for a nonempty factorial language. -/
theorem IsFactorial.le_growthRate_of_ratio_ge [Finite α] {L : Language α} (hL : L.IsFactorial)
    (hnil : [] ∈ L) {x : ℝ} (hx : 0 ≤ x)
    (hstep : ∀ i : ℕ, x * (L.countOfLength i : ℝ) ≤ (L.countOfLength (i + 1) : ℝ)) :
    x ≤ L.growthRate := by
  have hpow : ∀ n : ℕ, x ^ n ≤ (L.countOfLength n : ℝ) := fun n ↦ by
    induction n with
    | zero => rw [pow_zero, countOfLength_zero_of_nil_mem hnil, Nat.cast_one]
    | succ i ih => rw [pow_succ']; exact (mul_le_mul_of_nonneg_left ih hx).trans (hstep i)
  refine ge_of_tendsto hL.tendsto_growthRate ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  calc x = (x ^ n) ^ (n : ℝ)⁻¹ := by
        rw [← Real.rpow_natCast x n, ← Real.rpow_mul hx, mul_inv_cancel₀ hn0, Real.rpow_one]
    _ ≤ (L.countOfLength n : ℝ) ^ (n : ℝ)⁻¹ :=
        Real.rpow_le_rpow (pow_nonneg hx n) (hpow n) (inv_nonneg.mpr (Nat.cast_nonneg n))

/-- Eventual geometric upper bound on `L.growthRate`. -/
theorem IsFactorial.growthRate_le_of_eventually_le_mul_pow [Finite α] {L : Language α}
    (hL : L.IsFactorial) {C B : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hev : ∀ᶠ m : ℕ in atTop, (L.countOfLength m : ℝ) ≤ C * B ^ m) : L.growthRate ≤ B := by
  rcases eq_or_lt_of_le hC with rfl | hC_pos
  · refine le_of_tendsto hL.tendsto_growthRate ?_
    filter_upwards [hev, eventually_ge_atTop 1] with m hm hm1
    have hcm0 : (L.countOfLength m : ℝ) = 0 :=
      le_antisymm (by simpa only [zero_mul] using hm) (Nat.cast_nonneg _)
    rw [hcm0, Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega)))]; exact hB
  rcases eq_or_lt_of_le hB with rfl | hB_pos
  · refine le_of_tendsto hL.tendsto_growthRate ?_
    filter_upwards [hev, eventually_ge_atTop 1] with m hm hm1
    have hcm0 : (L.countOfLength m : ℝ) = 0 :=
      le_antisymm (by simpa only [zero_pow (by omega : m ≠ 0), mul_zero] using hm)
        (Nat.cast_nonneg _)
    rw [hcm0, Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega)))]
  have hlimC : Tendsto (fun m : ℕ ↦ C ^ (m : ℝ)⁻¹) atTop (𝓝 1) := by
    have h0 := ((Real.continuous_const_rpow hC_pos.ne').tendsto 0).comp
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    simpa only [Function.comp_def, Real.rpow_zero] using h0
  refine le_of_tendsto_of_tendsto hL.tendsto_growthRate
    (by simpa only [one_mul] using hlimC.mul tendsto_const_nhds) ?_
  filter_upwards [hev, eventually_ge_atTop 1] with m hm hm1
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  calc (L.countOfLength m : ℝ) ^ (m : ℝ)⁻¹ ≤ (C * B ^ m) ^ (m : ℝ)⁻¹ :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hm (inv_nonneg.mpr (Nat.cast_nonneg m))
    _ = C ^ (m : ℝ)⁻¹ * (B ^ m) ^ (m : ℝ)⁻¹ := Real.mul_rpow hC (pow_nonneg hB m)
    _ = C ^ (m : ℝ)⁻¹ * B := by
        congr 1
        rw [← Real.rpow_natCast B m, ← Real.rpow_mul hB, mul_inv_cancel₀ hm0, Real.rpow_one]

theorem IsFactorial.growthRate_le_card [Fintype α] {L : Language α} (hL : L.IsFactorial) :
    L.growthRate ≤ Fintype.card α :=
  hL.growthRate_le_of_eventually_le_mul_pow zero_le_one (Nat.cast_nonneg _)
    (Eventually.of_forall fun m ↦ by rw [one_mul]; exact_mod_cast L.countOfLength_le_card_pow m)

end FactorialLanguage

/-! ### 5. Power-Free Languages, Canonical Growth Rates, and Window Distinctness -/

section PowerFreeLanguages

variable {α β : Type*}

/-- The language of `γ`-free finite words over `α`. -/
def powerFree (α : Type*) (γ : ℝ) : Language α := { w | List.IsPowerFreeWord γ w }

lemma powerFree_def (α : Type*) (γ : ℝ) :
    powerFree α γ = { w | List.IsPowerFreeWord γ w } := rfl

@[simp, grind =] lemma mem_powerFree_iff {γ : ℝ} {w : List α} :
    w ∈ powerFree α γ ↔ List.IsPowerFreeWord γ w := Iff.rfl

/-- The language of `γ^+`-free finite words over `α`. -/
def strictPowerFree (α : Type*) (γ : ℝ) : Language α := { w | List.IsStrictPowerFreeWord γ w }

lemma strictPowerFree_def (α : Type*) (γ : ℝ) :
    strictPowerFree α γ = { w | List.IsStrictPowerFreeWord γ w } := rfl

@[simp, grind =] lemma mem_strictPowerFree_iff {γ : ℝ} {w : List α} :
    w ∈ strictPowerFree α γ ↔ List.IsStrictPowerFreeWord γ w := Iff.rfl

/-- The language of `t`-tail-bounded `γ`-free finite words over `α`. -/
def boundedTailPowerFree (α : Type*) (t : ℕ) (γ : ℝ) : Language α :=
  { w | List.IsBoundedTailPowerFreeWord t γ w }

lemma boundedTailPowerFree_def (α : Type*) (t : ℕ) (γ : ℝ) :
    boundedTailPowerFree α t γ = { w | List.IsBoundedTailPowerFreeWord t γ w } := rfl

@[simp, grind =] lemma mem_boundedTailPowerFree_iff {t : ℕ} {γ : ℝ} {w : List α} :
    w ∈ boundedTailPowerFree α t γ ↔ List.IsBoundedTailPowerFreeWord t γ w := Iff.rfl

/-- The language of `t`-tail-bounded `γ^+`-free finite words over `α`. -/
def boundedTailStrictPowerFree (α : Type*) (t : ℕ) (γ : ℝ) : Language α :=
  { w | List.IsBoundedTailStrictPowerFreeWord t γ w }

lemma boundedTailStrictPowerFree_def (α : Type*) (t : ℕ) (γ : ℝ) :
    boundedTailStrictPowerFree α t γ = { w | List.IsBoundedTailStrictPowerFreeWord t γ w } := rfl

@[simp, grind =] lemma mem_boundedTailStrictPowerFree_iff {t : ℕ} {γ : ℝ} {w : List α} :
    w ∈ boundedTailStrictPowerFree α t γ ↔ List.IsBoundedTailStrictPowerFreeWord t γ w := Iff.rfl

lemma isFactorial_powerFree (α : Type*) (γ : ℝ) : (powerFree α γ).IsFactorial :=
  fun _ _ hw hu ↦ hw.of_infix hu

lemma isFactorial_strictPowerFree (α : Type*) (γ : ℝ) : (strictPowerFree α γ).IsFactorial :=
  fun _ _ hw hu ↦ hw.of_infix hu

lemma isFactorial_boundedTailPowerFree (α : Type*) (t : ℕ) (γ : ℝ) :
    (boundedTailPowerFree α t γ).IsFactorial := fun _ _ hw hu ↦ hw.of_infix hu

lemma isFactorial_boundedTailStrictPowerFree (α : Type*) (t : ℕ) (γ : ℝ) :
    (boundedTailStrictPowerFree α t γ).IsFactorial := fun _ _ hw hu ↦ hw.of_infix hu

lemma nil_mem_powerFree (α : Type*) (γ : ℝ) : [] ∈ powerFree α γ := List.isPowerFreeWord_nil γ

lemma nil_mem_strictPowerFree (α : Type*) (γ : ℝ) : [] ∈ strictPowerFree α γ :=
  List.isStrictPowerFreeWord_nil γ

lemma nil_mem_boundedTailPowerFree (α : Type*) (t : ℕ) (γ : ℝ) :
    [] ∈ boundedTailPowerFree α t γ := List.isBoundedTailPowerFreeWord_nil t γ

lemma nil_mem_boundedTailStrictPowerFree (α : Type*) (t : ℕ) (γ : ℝ) :
    [] ∈ boundedTailStrictPowerFree α t γ := List.isBoundedTailStrictPowerFreeWord_nil t γ

/-- Canonical exponential growth rate `α(k, γ)` of `γ`-free words over `k` letters. -/
noncomputable def powerFreeGrowthRate (k : ℕ) (γ : ℝ) : ℝ := (powerFree (Fin k) γ).growthRate

lemma powerFreeGrowthRate_def (k : ℕ) (γ : ℝ) :
    powerFreeGrowthRate k γ = (powerFree (Fin k) γ).growthRate := rfl

/-- Canonical exponential growth rate `α(k, γ^+)` of `γ^+`-free words over `k` letters. -/
noncomputable def strictPowerFreeGrowthRate (k : ℕ) (γ : ℝ) : ℝ :=
  (strictPowerFree (Fin k) γ).growthRate

lemma strictPowerFreeGrowthRate_def (k : ℕ) (γ : ℝ) :
    strictPowerFreeGrowthRate k γ = (strictPowerFree (Fin k) γ).growthRate := rfl

/-- Canonical growth rate `α'_t(k, γ)` of `t`-tail-bounded `γ`-free words over `k` letters. -/
noncomputable def boundedTailPowerFreeGrowthRate (k t : ℕ) (γ : ℝ) : ℝ :=
  (boundedTailPowerFree (Fin k) t γ).growthRate

lemma boundedTailPowerFreeGrowthRate_def (k t : ℕ) (γ : ℝ) :
    boundedTailPowerFreeGrowthRate k t γ = (boundedTailPowerFree (Fin k) t γ).growthRate := rfl

/-- Canonical growth rate `α'_t(k, γ^+)` of `t`-tail-bounded `γ^+`-free words over `k` letters. -/
noncomputable def boundedTailStrictPowerFreeGrowthRate (k t : ℕ) (γ : ℝ) : ℝ :=
  (boundedTailStrictPowerFree (Fin k) t γ).growthRate

lemma boundedTailStrictPowerFreeGrowthRate_def (k t : ℕ) (γ : ℝ) :
    boundedTailStrictPowerFreeGrowthRate k t γ =
      (boundedTailStrictPowerFree (Fin k) t γ).growthRate := rfl

lemma powerFreeGrowthRate_nonneg (k : ℕ) (γ : ℝ) : 0 ≤ powerFreeGrowthRate k γ :=
  (isFactorial_powerFree (Fin k) γ).growthRate_nonneg

lemma strictPowerFreeGrowthRate_nonneg (k : ℕ) (γ : ℝ) : 0 ≤ strictPowerFreeGrowthRate k γ :=
  (isFactorial_strictPowerFree (Fin k) γ).growthRate_nonneg

lemma boundedTailPowerFreeGrowthRate_nonneg (k t : ℕ) (γ : ℝ) :
    0 ≤ boundedTailPowerFreeGrowthRate k t γ :=
  (isFactorial_boundedTailPowerFree (Fin k) t γ).growthRate_nonneg

lemma boundedTailStrictPowerFreeGrowthRate_nonneg (k t : ℕ) (γ : ℝ) :
    0 ≤ boundedTailStrictPowerFreeGrowthRate k t γ :=
  (isFactorial_boundedTailStrictPowerFree (Fin k) t γ).growthRate_nonneg

lemma powerFree_map_equiv (e : α ≃ β) (γ : ℝ) : (powerFree α γ).map e = powerFree β γ := by
  ext u
  exact ⟨fun ⟨w, hw, h⟩ ↦ h ▸ (List.isPowerFreeWord_map_iff_of_injective e.injective).mpr hw,
    fun hu ↦ ⟨u.map e.symm, (List.isPowerFreeWord_map_iff_of_injective e.symm.injective).mpr hu,
      by simp [List.map_map, Function.comp_def]⟩⟩

lemma strictPowerFree_map_equiv (e : α ≃ β) (γ : ℝ) :
    (strictPowerFree α γ).map e = strictPowerFree β γ := by
  ext u
  exact ⟨fun ⟨w, hw, h⟩ ↦ h ▸ (List.isStrictPowerFreeWord_map_iff_of_injective e.injective).mpr hw,
    fun hu ↦ ⟨u.map e.symm,
      (List.isStrictPowerFreeWord_map_iff_of_injective e.symm.injective).mpr hu,
      by simp [List.map_map, Function.comp_def]⟩⟩

lemma boundedTailPowerFree_map_equiv (e : α ≃ β) (t : ℕ) (γ : ℝ) :
    (boundedTailPowerFree α t γ).map e = boundedTailPowerFree β t γ := by
  ext u
  exact ⟨fun ⟨w, hw, h⟩ ↦
      h ▸ (List.isBoundedTailPowerFreeWord_map_iff_of_injective e.injective).mpr hw,
    fun hu ↦ ⟨u.map e.symm,
      (List.isBoundedTailPowerFreeWord_map_iff_of_injective e.symm.injective).mpr hu,
      by simp [List.map_map, Function.comp_def]⟩⟩

lemma boundedTailStrictPowerFree_map_equiv (e : α ≃ β) (t : ℕ) (γ : ℝ) :
    (boundedTailStrictPowerFree α t γ).map e = boundedTailStrictPowerFree β t γ := by
  ext u
  exact ⟨fun ⟨w, hw, h⟩ ↦
      h ▸ (List.isBoundedTailStrictPowerFreeWord_map_iff_of_injective e.injective).mpr hw,
    fun hu ↦ ⟨u.map e.symm,
      (List.isBoundedTailStrictPowerFreeWord_map_iff_of_injective e.symm.injective).mpr hu,
      by simp [List.map_map, Function.comp_def]⟩⟩

theorem powerFree_countOfLength_eq_of_card_eq [Fintype α] {k : ℕ} (hk : Fintype.card α = k)
    (γ : ℝ) (n : ℕ) : (powerFree α γ).countOfLength n = (powerFree (Fin k) γ).countOfLength n := by
  let e := Fintype.equivFinOfCardEq hk
  rw [← powerFree_map_equiv e γ, countOfLength_map_equiv e]

theorem powerFree_growthRate_eq_of_card_eq [Fintype α] {k : ℕ} (hk : Fintype.card α = k)
    (γ : ℝ) : (powerFree α γ).growthRate = powerFreeGrowthRate k γ := by
  let e := Fintype.equivFinOfCardEq hk
  rw [powerFreeGrowthRate_def, ← powerFree_map_equiv e γ, growthRate_map_equiv e]

theorem strictPowerFree_countOfLength_eq_of_card_eq [Fintype α] {k : ℕ} (hk : Fintype.card α = k)
    (γ : ℝ) (n : ℕ) :
    (strictPowerFree α γ).countOfLength n = (strictPowerFree (Fin k) γ).countOfLength n := by
  let e := Fintype.equivFinOfCardEq hk
  rw [← strictPowerFree_map_equiv e γ, countOfLength_map_equiv e]

theorem strictPowerFree_growthRate_eq_of_card_eq [Fintype α] {k : ℕ} (hk : Fintype.card α = k)
    (γ : ℝ) : (strictPowerFree α γ).growthRate = strictPowerFreeGrowthRate k γ := by
  let e := Fintype.equivFinOfCardEq hk
  rw [strictPowerFreeGrowthRate_def, ← strictPowerFree_map_equiv e γ, growthRate_map_equiv e]

theorem boundedTailPowerFree_countOfLength_eq_of_card_eq [Fintype α] {k : ℕ}
    (hk : Fintype.card α = k) (t : ℕ) (γ : ℝ) (n : ℕ) :
    (boundedTailPowerFree α t γ).countOfLength n =
      (boundedTailPowerFree (Fin k) t γ).countOfLength n := by
  let e := Fintype.equivFinOfCardEq hk
  rw [← boundedTailPowerFree_map_equiv e t γ, countOfLength_map_equiv e]

theorem boundedTailPowerFree_growthRate_eq_of_card_eq [Fintype α] {k : ℕ}
    (hk : Fintype.card α = k) (t : ℕ) (γ : ℝ) :
    (boundedTailPowerFree α t γ).growthRate = boundedTailPowerFreeGrowthRate k t γ := by
  let e := Fintype.equivFinOfCardEq hk
  rw [boundedTailPowerFreeGrowthRate_def, ← boundedTailPowerFree_map_equiv e t γ,
    growthRate_map_equiv e]

theorem boundedTailStrictPowerFree_countOfLength_eq_of_card_eq [Fintype α] {k : ℕ}
    (hk : Fintype.card α = k) (t : ℕ) (γ : ℝ) (n : ℕ) :
    (boundedTailStrictPowerFree α t γ).countOfLength n =
      (boundedTailStrictPowerFree (Fin k) t γ).countOfLength n := by
  let e := Fintype.equivFinOfCardEq hk
  rw [← boundedTailStrictPowerFree_map_equiv e t γ, countOfLength_map_equiv e]

theorem boundedTailStrictPowerFree_growthRate_eq_of_card_eq [Fintype α] {k : ℕ}
    (hk : Fintype.card α = k) (t : ℕ) (γ : ℝ) :
    (boundedTailStrictPowerFree α t γ).growthRate = boundedTailStrictPowerFreeGrowthRate k t γ := by
  let e := Fintype.equivFinOfCardEq hk
  rw [boundedTailStrictPowerFreeGrowthRate_def, ← boundedTailStrictPowerFree_map_equiv e t γ,
    growthRate_map_equiv e]

private lemma card_coe_finset_Icc_one (k : ℕ) : Fintype.card ↥(Finset.Icc 1 k) = k := by
  rw [Fintype.card_coe, Nat.card_Icc]; omega

theorem powerFree_countOfLength_Icc (k : ℕ) (γ : ℝ) (n : ℕ) :
    (powerFree ↥(Finset.Icc 1 k) γ).countOfLength n = (powerFree (Fin k) γ).countOfLength n :=
  powerFree_countOfLength_eq_of_card_eq (card_coe_finset_Icc_one k) γ n

theorem powerFree_growthRate_Icc (k : ℕ) (γ : ℝ) :
    (powerFree ↥(Finset.Icc 1 k) γ).growthRate = powerFreeGrowthRate k γ :=
  powerFree_growthRate_eq_of_card_eq (card_coe_finset_Icc_one k) γ

theorem strictPowerFree_growthRate_Icc (k : ℕ) (γ : ℝ) :
    (strictPowerFree ↥(Finset.Icc 1 k) γ).growthRate = strictPowerFreeGrowthRate k γ :=
  strictPowerFree_growthRate_eq_of_card_eq (card_coe_finset_Icc_one k) γ

theorem boundedTailPowerFree_growthRate_Icc (k t : ℕ) (γ : ℝ) :
    (boundedTailPowerFree ↥(Finset.Icc 1 k) t γ).growthRate =
      boundedTailPowerFreeGrowthRate k t γ :=
  boundedTailPowerFree_growthRate_eq_of_card_eq (card_coe_finset_Icc_one k) t γ

theorem boundedTailStrictPowerFree_growthRate_Icc (k t : ℕ) (γ : ℝ) :
    (boundedTailStrictPowerFree ↥(Finset.Icc 1 k) t γ).growthRate =
      boundedTailStrictPowerFreeGrowthRate k t γ :=
  boundedTailStrictPowerFree_growthRate_eq_of_card_eq (card_coe_finset_Icc_one k) t γ

theorem powerFreeGrowthRate_mono_right {k : ℕ} {γ₁ γ₂ : ℝ} (hγ : γ₁ ≤ γ₂) :
    powerFreeGrowthRate k γ₁ ≤ powerFreeGrowthRate k γ₂ :=
  (isFactorial_powerFree (Fin k) γ₁).growthRate_mono (isFactorial_powerFree (Fin k) γ₂)
    fun _ hw ↦ hw.mono hγ

theorem strictPowerFreeGrowthRate_mono_right {k : ℕ} {γ₁ γ₂ : ℝ} (hγ : γ₁ ≤ γ₂) :
    strictPowerFreeGrowthRate k γ₁ ≤ strictPowerFreeGrowthRate k γ₂ :=
  (isFactorial_strictPowerFree (Fin k) γ₁).growthRate_mono
    (isFactorial_strictPowerFree (Fin k) γ₂) fun _ hw ↦ hw.mono hγ

theorem powerFreeGrowthRate_le_strictPowerFreeGrowthRate (k : ℕ) (γ : ℝ) :
    powerFreeGrowthRate k γ ≤ strictPowerFreeGrowthRate k γ :=
  (isFactorial_powerFree (Fin k) γ).growthRate_mono (isFactorial_strictPowerFree (Fin k) γ)
    fun _ hw ↦ hw.isStrictPowerFreeWord

theorem strictPowerFreeGrowthRate_le_powerFreeGrowthRate_of_lt {k : ℕ} {γ₁ γ₂ : ℝ}
    (hγ : γ₁ < γ₂) : strictPowerFreeGrowthRate k γ₁ ≤ powerFreeGrowthRate k γ₂ :=
  (isFactorial_strictPowerFree (Fin k) γ₁).growthRate_mono (isFactorial_powerFree (Fin k) γ₂)
    fun _ hw ↦ hw.isPowerFreeWord_of_lt hγ

theorem powerFreeGrowthRate_le_boundedTailPowerFreeGrowthRate (k t : ℕ) (γ : ℝ) :
    powerFreeGrowthRate k γ ≤ boundedTailPowerFreeGrowthRate k t γ :=
  (isFactorial_powerFree (Fin k) γ).growthRate_mono
    (isFactorial_boundedTailPowerFree (Fin k) t γ) fun _ hw ↦ hw.isBoundedTailPowerFreeWord t

theorem strictPowerFreeGrowthRate_le_boundedTailStrictPowerFreeGrowthRate (k t : ℕ) (γ : ℝ) :
    strictPowerFreeGrowthRate k γ ≤ boundedTailStrictPowerFreeGrowthRate k t γ :=
  (isFactorial_strictPowerFree (Fin k) γ).growthRate_mono
    (isFactorial_boundedTailStrictPowerFree (Fin k) t γ)
    fun _ hw ↦ hw.isBoundedTailStrictPowerFreeWord t

theorem boundedTailPowerFreeGrowthRate_antitone_tail {k t₁ t₂ : ℕ} {γ : ℝ} (ht : t₂ ≤ t₁) :
    boundedTailPowerFreeGrowthRate k t₁ γ ≤ boundedTailPowerFreeGrowthRate k t₂ γ :=
  (isFactorial_boundedTailPowerFree (Fin k) t₁ γ).growthRate_mono
    (isFactorial_boundedTailPowerFree (Fin k) t₂ γ) fun _ hw ↦ hw.mono ht le_rfl

theorem boundedTailStrictPowerFreeGrowthRate_antitone_tail {k t₁ t₂ : ℕ} {γ : ℝ}
    (ht : t₂ ≤ t₁) :
    boundedTailStrictPowerFreeGrowthRate k t₁ γ ≤ boundedTailStrictPowerFreeGrowthRate k t₂ γ :=
  (isFactorial_boundedTailStrictPowerFree (Fin k) t₁ γ).growthRate_mono
    (isFactorial_boundedTailStrictPowerFree (Fin k) t₂ γ) fun _ hw ↦ hw.mono ht le_rfl

theorem boundedTailPowerFreeGrowthRate_mono_right {k t : ℕ} {γ₁ γ₂ : ℝ} (hγ : γ₁ ≤ γ₂) :
    boundedTailPowerFreeGrowthRate k t γ₁ ≤ boundedTailPowerFreeGrowthRate k t γ₂ :=
  (isFactorial_boundedTailPowerFree (Fin k) t γ₁).growthRate_mono
    (isFactorial_boundedTailPowerFree (Fin k) t γ₂) fun _ hw ↦ hw.mono le_rfl hγ

theorem boundedTailStrictPowerFreeGrowthRate_mono_right {k t : ℕ} {γ₁ γ₂ : ℝ} (hγ : γ₁ ≤ γ₂) :
    boundedTailStrictPowerFreeGrowthRate k t γ₁ ≤
      boundedTailStrictPowerFreeGrowthRate k t γ₂ :=
  (isFactorial_boundedTailStrictPowerFree (Fin k) t γ₁).growthRate_mono
    (isFactorial_boundedTailStrictPowerFree (Fin k) t γ₂) fun _ hw ↦ hw.mono le_rfl hγ

theorem boundedTailPowerFreeGrowthRate_le_boundedTailStrictPowerFreeGrowthRate
    (k t : ℕ) (γ : ℝ) :
    boundedTailPowerFreeGrowthRate k t γ ≤ boundedTailStrictPowerFreeGrowthRate k t γ :=
  (isFactorial_boundedTailPowerFree (Fin k) t γ).growthRate_mono
    (isFactorial_boundedTailStrictPowerFree (Fin k) t γ)
    fun _ hw ↦ hw.isBoundedTailStrictPowerFreeWord

theorem boundedTailStrictPowerFreeGrowthRate_le_boundedTailPowerFreeGrowthRate_of_lt
    {k t : ℕ} {γ₁ γ₂ : ℝ} (hγ : γ₁ < γ₂) :
    boundedTailStrictPowerFreeGrowthRate k t γ₁ ≤ boundedTailPowerFreeGrowthRate k t γ₂ :=
  (isFactorial_boundedTailStrictPowerFree (Fin k) t γ₁).growthRate_mono
    (isFactorial_boundedTailPowerFree (Fin k) t γ₂)
    fun _ hw ↦ hw.isBoundedTailPowerFreeWord_of_lt hγ

private lemma window_distinct_of_isPowerFreeWord_nat_div {n : ℕ} (hn : 2 ≤ n)
    {w : List α} (hw : List.IsPowerFreeWord ((n : ℝ) / ((n : ℝ) - 1)) w)
    {i j : ℕ} (hij : i < j) (hj : j < w.length) (hdist : j - i ≤ n - 1) :
    w[i]'(hij.trans hj) ≠ w[j]'hj := by
  intro heq
  let p := j - i
  let u := (w.drop i).take (p + 1)
  have hu_inf : u <:+: w := (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix
  have hu_len : u.length = p + 1 := List.length_take_of_le (by rw [List.length_drop]; omega)
  have hu_per : List.HasBoundedPeriod u p := by
    rw [List.hasBoundedPeriod_iff_getElem]
    refine ⟨Nat.sub_pos_of_lt hij, by omega, fun r hr ↦ ?_⟩
    have hr0 : r = 0 := by omega
    subst hr0; simp only [u, Nat.zero_add, List.getElem_take, List.getElem_drop]
    simpa only [Nat.add_zero, show i + p = j by omega] using heq
  have hcross := (List.isPowerFreeWord_nat_div_iff (by omega : 1 < n)).mp hw u hu_inf p hu_per
  have hle : n * p ≤ (n - 1) * u.length := by
    calc n * p = (n - 1 + 1) * p := by rw [Nat.sub_add_cancel (by omega)]
      _ = (n - 1) * p + p := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ (n - 1) * p + (n - 1) := Nat.add_le_add_left hdist _
      _ = (n - 1) * u.length := by rw [hu_len, Nat.mul_add, Nat.mul_one]
  exact hcross hle

/-- **Window-distinctness upper bound**: for integers `k ≥ n ≥ 2`,
`α(k, n / (n - 1)) ≤ k + 1 - n`. -/
theorem powerFreeGrowthRate_le_sub {n k : ℕ} (hn : 2 ≤ n) (hkn : n ≤ k) :
    powerFreeGrowthRate k ((n : ℝ) / ((n : ℝ) - 1)) ≤ (k : ℝ) + 1 - (n : ℝ) := by
  let γ : ℝ := (n : ℝ) / ((n : ℝ) - 1)
  let L := powerFree (Fin k) γ
  have hL : L.IsFactorial := isFactorial_powerFree (Fin k) γ
  have hstep : ∀ m : ℕ, n - 1 ≤ m →
      L.countOfLength (m + 1) ≤ (k + 1 - n) * L.countOfLength m := by
    intro m hm
    let suff (u : List (Fin k)) : List (Fin k) := u.drop (m - (n - 1))
    let allowed (u : List (Fin k)) : Finset (Fin k) := Finset.univ \ (suff u).toFinset
    have hcard : ∀ u : { u : List (Fin k) // u ∈ L ∧ u.length = m },
        (allowed u.val).card = k + 1 - n := by
      intro ⟨u, huL, hulen⟩
      have hsuff_nodup : (suff u).Nodup := by
        rw [List.nodup_iff_injective_getElem]
        intro ⟨a, ha⟩ ⟨b, hb⟩ hab; by_contra hne
        have hne_val : a ≠ b := fun h ↦ hne (Fin.ext h)
        simp only [suff, List.getElem_drop, List.length_drop, hulen] at ha hb hab
        rcases lt_or_gt_of_ne hne_val with hlt | hgt
        · exact window_distinct_of_isPowerFreeWord_nat_div hn huL
            (by omega : m - (n - 1) + a < m - (n - 1) + b) (by omega) (by omega) hab
        · exact window_distinct_of_isPowerFreeWord_nat_div hn huL
            (by omega : m - (n - 1) + b < m - (n - 1) + a) (by omega) (by omega) hab.symm
      dsimp only [allowed]
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        List.toFinset_card_of_nodup hsuff_nodup, List.length_drop, hulen]
      omega
    let mkPre (w : { w : List (Fin k) // w ∈ L ∧ w.length = m + 1 }) :
        { u : List (Fin k) // u ∈ L ∧ u.length = m } :=
      ⟨w.val.dropLast, hL.mem_of_prefix (List.dropLast_prefix w.val) w.property.1,
        by rw [List.length_dropLast, w.property.2, Nat.add_sub_cancel]⟩
    let phi (w : { w : List (Fin k) // w ∈ L ∧ w.length = m + 1 }) :
        Σ u : { u : List (Fin k) // u ∈ L ∧ u.length = m }, ↥(allowed u.val) :=
      let u := mkPre w
      let c := w.val.getLast (List.ne_nil_of_length_pos (by rw [w.property.2]; omega))
      have hc_not_mem : c ∉ suff u.val := by
        intro hc; rcases List.mem_iff_getElem.mp hc with ⟨r, hr_len, hr_eq⟩
        have hw_ne : w.val ≠ [] := List.ne_nil_of_length_pos (by rw [w.property.2]; omega)
        have hsplit : w.val = u.val ++ [c] := (List.dropLast_append_getLast hw_ne).symm
        have hr_lt : r < n - 1 := by
            simp only [suff, List.length_drop, u.property.2] at hr_len; omega
        have hw_i : w.val[m - (n - 1) + r]'(by rw [w.property.2]; omega) = c := by
          have h1 : (suff u.val)[r]'hr_len = u.val[m - (n - 1) + r]'(by rw [u.property.2]; omega) :=
            List.getElem_drop
          have h2 : w.val[m - (n - 1) + r]'(by rw [w.property.2]; omega) =
              u.val[m - (n - 1) + r]'(by rw [u.property.2]; omega) := by
            conv_lhs => simp only [hsplit]
            rw [List.getElem_append_left (by rw [u.property.2]; omega)]
          exact h2.trans (h1.symm.trans hr_eq)
        have hw_m : w.val[m]'(by rw [w.property.2]; omega) = c := by
          simpa only [c, show w.val.length - 1 = m by rw [w.property.2, Nat.add_sub_cancel]] using
            (List.getLast_eq_getElem hw_ne).symm
        exact window_distinct_of_isPowerFreeWord_nat_div hn w.property.1
          (by omega : m - (n - 1) + r < m) (by rw [w.property.2]; omega) (by omega)
          (hw_i.trans hw_m.symm)
      ⟨u, ⟨c, Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ c, by simpa only [List.mem_toFinset] using hc_not_mem⟩⟩⟩
    have hphi_inj : Function.Injective phi := by
      rintro ⟨w₁, hw₁L, hw₁len⟩ ⟨w₂, hw₂L, hw₂len⟩ heq
      have hw₁_ne : w₁ ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hw₂_ne : w₂ ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hdrop_eq : w₁.dropLast = w₂.dropLast :=
        congrArg (fun x : Σ u : { u : List (Fin k) // u ∈ L ∧ u.length = m },
          ↥(allowed u.val) ↦ x.1.val) heq
      have hlast_eq : w₁.getLast hw₁_ne = w₂.getLast hw₂_ne :=
        congrArg (fun x : Σ u : { u : List (Fin k) // u ∈ L ∧ u.length = m },
          ↥(allowed u.val) ↦ (x.2 : Fin k)) heq
      exact Subtype.ext ((List.dropLast_append_getLast hw₁_ne).symm.trans
        ((congrArg₂ (· ++ [·]) hdrop_eq hlast_eq).trans (List.dropLast_append_getLast hw₂_ne)))
    let eSig : (Σ u : { u : List (Fin k) // u ∈ L ∧ u.length = m }, ↥(allowed u.val)) ≃
        { u : List (Fin k) // u ∈ L ∧ u.length = m } × Fin (k + 1 - n) :=
      (Equiv.sigmaCongrRight fun u ↦
        Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hcard u)).trans
        (Equiv.sigmaEquivProd _ _)
    have : Finite { u : List (Fin k) // u ∈ L ∧ u.length = m } := finite_mem_and_length_eq L m
    have hle := Nat.card_le_card_of_injective (eSig ∘ phi) (eSig.injective.comp hphi_inj)
    rw [Nat.card_prod, Nat.card_fin, mul_comm] at hle
    exact hle
  have hpow : ∀ d : ℕ, L.countOfLength ((n - 1) + d) ≤
      L.countOfLength (n - 1) * (k + 1 - n) ^ d := fun d ↦ by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← Nat.add_assoc, pow_succ, ← Nat.mul_assoc]
      calc L.countOfLength ((n - 1) + d + 1)
          ≤ (k + 1 - n) * L.countOfLength ((n - 1) + d) := hstep _ (Nat.le_add_right _ _)
        _ ≤ (k + 1 - n) * (L.countOfLength (n - 1) * (k + 1 - n) ^ d) :=
            Nat.mul_le_mul_left _ ih
        _ = L.countOfLength (n - 1) * (k + 1 - n) ^ d * (k + 1 - n) := by ring
  have hev : ∀ᶠ m : ℕ in atTop,
      (L.countOfLength m : ℝ) ≤ (L.countOfLength (n - 1) : ℝ) * ((k + 1 - n : ℕ) : ℝ) ^ m := by
    filter_upwards [eventually_ge_atTop (n - 1)] with m hm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    exact_mod_cast (hpow d).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by omega : 1 ≤ k + 1 - n) (Nat.le_add_left d (n - 1))))
  have hcast : ((k + 1 - n : ℕ) : ℝ) = (k : ℝ) + 1 - (n : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
  rw [powerFreeGrowthRate_def]
  have hbound := hL.growthRate_le_of_eventually_le_mul_pow
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) hev
  exact hbound.trans_eq hcast

/-- Binary square-free growth rate vanishes: `α(2, 2) = 0`. -/
theorem powerFreeGrowthRate_two_two : powerFreeGrowthRate 2 2 = 0 := by
  have hle : powerFreeGrowthRate 2 2 ≤ 0 := by
    refine (isFactorial_powerFree (Fin 2) 2).growthRate_le_of_eventually_le_mul_pow
      zero_le_one le_rfl ?_
    filter_upwards [eventually_ge_atTop 4] with m hm
    have h0 : (powerFree (Fin 2) 2).countOfLength m = 0 := by
      have : IsEmpty { w : List (Fin 2) // w ∈ powerFree (Fin 2) 2 ∧ w.length = m } :=
        ⟨fun ⟨w, hw, hlen⟩ ↦ by
          have h3 := List.length_le_three_of_isSquareFree_fin_two
            (List.isPowerFreeWord_two_iff_isSquareFree.mp ((mem_powerFree_iff).mp hw))
          omega⟩
      rw [countOfLength_def, Nat.card_of_isEmpty]
    simp [h0]
  exact le_antisymm hle (powerFreeGrowthRate_nonneg 2 2)

/-- Ternary square-free growth rate satisfies `1 ≤ α(3, 2)`. -/
theorem one_le_powerFreeGrowthRate_three_two : 1 ≤ powerFreeGrowthRate 3 2 := by
  refine ge_of_tendsto (isFactorial_powerFree (Fin 3) 2).tendsto_growthRate ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hmem : List.infPrefix List.ternarySquareFreeInf m ∈ powerFree (Fin 3) 2 :=
    (mem_powerFree_iff).mpr <| List.isPowerFreeWord_two_iff_isSquareFree.mpr <|
      (InfiniteWord.isSquareFree_iff_forall_infPrefix.mp List.isSquareFree_ternarySquareFreeInf) m
  have hpos : 0 < (powerFree (Fin 3) 2).countOfLength m := by
    have hfin : Finite { w : List (Fin 3) // w ∈ powerFree (Fin 3) 2 ∧ w.length = m } :=
      finite_mem_and_length_eq _ m
    rw [countOfLength_def, Nat.card_pos_iff]
    exact ⟨⟨⟨List.infPrefix List.ternarySquareFreeInf m, hmem, List.length_infPrefix _ m⟩⟩, hfin⟩
  exact Real.one_le_rpow (by exact_mod_cast hpos) (inv_nonneg.mpr (Nat.cast_nonneg m))

/-- Ternary square-free growth rate upper bound `α(3, 2) ≤ 2`. -/
theorem powerFreeGrowthRate_three_two_le_two : powerFreeGrowthRate 3 2 ≤ 2 := by
  have h := powerFreeGrowthRate_le_sub (n := 2) (k := 3) (by omega) (by omega)
  norm_num at h ⊢; exact h

end PowerFreeLanguages

/-! ### 6. Open Conjectures on Asymptotic Power-Free Growth Rates -/

section OpenConjectures

/-- **Shur's Power-Free Growth Conjecture**:
For every integer `n ≥ 3`,
`α(k, n / (n - 1)) = k + 1 - n - (n - 1) / k + O(1 / k^2)` and
`α(k, (n / (n - 1))^+) = k + 2 - n - (n - 1) / k + O(1 / k^2)` as `k → ∞`.

References:
- A. M. Shur, *Growth Properties of Power-Free Languages*, Comput. Sci. Rev. 6(5–6),
  187–208 (2012).
- A. M. Shur, *Growth of Power-Free Languages over Large Alphabets*, Theory Comput. Syst. 54,
  224–243 (2014). -/
def ShurPowerFreeGrowthConjecture : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    ((fun k : ℕ ↦ powerFreeGrowthRate k ((n : ℝ) / ((n : ℝ) - 1)) -
        ((k : ℝ) + 1 - (n : ℝ) - ((n : ℝ) - 1) / (k : ℝ))) =O[Filter.atTop]
      (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) ^ 2)) ∧
    ((fun k : ℕ ↦ strictPowerFreeGrowthRate k ((n : ℝ) / ((n : ℝ) - 1)) -
        ((k : ℝ) + 2 - (n : ℝ) - ((n : ℝ) - 1) / (k : ℝ))) =O[Filter.atTop]
      (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) ^ 2))

lemma shurPowerFreeGrowthConjecture_def :
    ShurPowerFreeGrowthConjecture =
      (∀ n : ℕ, 3 ≤ n →
        ((fun k : ℕ ↦ powerFreeGrowthRate k ((n : ℝ) / ((n : ℝ) - 1)) -
            ((k : ℝ) + 1 - (n : ℝ) - ((n : ℝ) - 1) / (k : ℝ))) =O[Filter.atTop]
          (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) ^ 2)) ∧
        ((fun k : ℕ ↦ strictPowerFreeGrowthRate k ((n : ℝ) / ((n : ℝ) - 1)) -
            ((k : ℝ) + 2 - (n : ℝ) - ((n : ℝ) - 1) / (k : ℝ))) =O[Filter.atTop]
          (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) ^ 2))) := rfl

@[simp, grind =] lemma shurPowerFreeGrowthConjecture_iff :
    ShurPowerFreeGrowthConjecture ↔
      ∀ n : ℕ, 3 ≤ n →
        ((fun k : ℕ ↦ powerFreeGrowthRate k ((n : ℝ) / ((n : ℝ) - 1)) -
            ((k : ℝ) + 1 - (n : ℝ) - ((n : ℝ) - 1) / (k : ℝ))) =O[Filter.atTop]
          (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) ^ 2)) ∧
        ((fun k : ℕ ↦ strictPowerFreeGrowthRate k ((n : ℝ) / ((n : ℝ) - 1)) -
            ((k : ℝ) + 2 - (n : ℝ) - ((n : ℝ) - 1) / (k : ℝ))) =O[Filter.atTop]
          (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) ^ 2)) := Iff.rfl

/-- **Rosenfeld's 2-Tail-Bounded Power-Free Growth Conjecture**:
For every integer `n ≥ 2`, restricting forbidden `(n / (n - 1))`-powers and `(n / (n - 1))^+`-powers
to repetition tail length at most `2` gives
`α'_2(k, n / (n - 1)) = k + 1 - n - (n - 1) / k + O(1 / k^2)` and
`α'_2(k, (n / (n - 1))^+) = k + 2 - n - (n - 1) / k + O(1 / k^2)` as `k → ∞`.

References:
- M. Rosenfeld, *Lower-bounds on the growth of power-free languages over large alphabets*,
  arXiv:2008.05192 (2020).
- A. M. Shur, *Growth of Power-Free Languages over Large Alphabets*, Theory Comput. Syst. 54,
  Section 5, 224–243 (2014). -/
def RosenfeldBoundedTailGrowthConjecture : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    ((fun k : ℕ ↦ boundedTailPowerFreeGrowthRate k 2 ((n : ℝ) / ((n : ℝ) - 1)) -
        ((k : ℝ) + 1 - (n : ℝ) - ((n : ℝ) - 1) / (k : ℝ))) =O[Filter.atTop]
      (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) ^ 2)) ∧
    ((fun k : ℕ ↦ boundedTailStrictPowerFreeGrowthRate k 2 ((n : ℝ) / ((n : ℝ) - 1)) -
        ((k : ℝ) + 2 - (n : ℝ) - ((n : ℝ) - 1) / (k : ℝ))) =O[Filter.atTop]
      (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) ^ 2))

lemma rosenfeldBoundedTailGrowthConjecture_def :
    RosenfeldBoundedTailGrowthConjecture =
      (∀ n : ℕ, 2 ≤ n →
        ((fun k : ℕ ↦ boundedTailPowerFreeGrowthRate k 2 ((n : ℝ) / ((n : ℝ) - 1)) -
            ((k : ℝ) + 1 - (n : ℝ) - ((n : ℝ) - 1) / (k : ℝ))) =O[Filter.atTop]
          (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) ^ 2)) ∧
        ((fun k : ℕ ↦ boundedTailStrictPowerFreeGrowthRate k 2 ((n : ℝ) / ((n : ℝ) - 1)) -
            ((k : ℝ) + 2 - (n : ℝ) - ((n : ℝ) - 1) / (k : ℝ))) =O[Filter.atTop]
          (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) ^ 2))) := rfl

@[simp, grind =] lemma rosenfeldBoundedTailGrowthConjecture_iff :
    RosenfeldBoundedTailGrowthConjecture ↔
      ∀ n : ℕ, 2 ≤ n →
        ((fun k : ℕ ↦ boundedTailPowerFreeGrowthRate k 2 ((n : ℝ) / ((n : ℝ) - 1)) -
            ((k : ℝ) + 1 - (n : ℝ) - ((n : ℝ) - 1) / (k : ℝ))) =O[Filter.atTop]
          (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) ^ 2)) ∧
        ((fun k : ℕ ↦ boundedTailStrictPowerFreeGrowthRate k 2 ((n : ℝ) / ((n : ℝ) - 1)) -
            ((k : ℝ) + 2 - (n : ℝ) - ((n : ℝ) - 1) / (k : ℝ))) =O[Filter.atTop]
          (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) ^ 2)) := Iff.rfl

end OpenConjectures

end Language
