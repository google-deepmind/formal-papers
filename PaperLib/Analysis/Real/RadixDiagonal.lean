module

public import PaperLib.Analysis.Real.RadixExpansion

/-!
# Signed Radix Representations, Rational Truncations, and Cantor Diagonalization

This module builds on `PaperLib.Analysis.Real.RadixExpansion` to establish the full-line signed
base-`b` radix bijection `ℤ × ProperDigits b ≃ ℝ`, full-line Euler–Lagrange periodicity, rational
interval digit bracketing, convergent base-`b` rational truncations and the resulting proof that
`ℚ` is not a complete metric space, Cantor's `+1 (mod b)` second diagonalization theorem across
all bases `b ≥ 3` with sharpness failure at `b = 2`, proper interior `(0, 1)` diagonalization, and
concrete bracketing and diagonalization witnesses.

## Main declarations

* `Real.digits_zero`, `Real.eq_floor_add_ofDigits_digits_fract`,
  `Real.eq_floor_add_tsum_digits_fract`, `Real.intProdProperDigitsEquiv`,
  `Real.surjective_int_add_ofDigits`: full-line signed base-`b` radix representation.
* `Real.isEventuallyPeriodicDigits_digits_fract_iff_rat`,
  `Real.irrational_iff_not_isEventuallyPeriodicDigits_digits_fract`: full-line Euler–Lagrange
  periodicity criterion for rationality and irrationality.
* `Real.digits_fract_eq_of_bounds_le`, `Real.digits_fract_eq_of_bounds`: identification of greedy
  fractional base-`b` digits from rational interval bounds.
* `Real.radixTruncRat`, `Real.radixTruncRat_mono`, `Real.radixTruncRat_le`,
  `Real.sub_radixTruncRat_lt`, `Real.radixTruncRat_eq_of_bounds`, `Real.tendsto_radixTruncRat`,
  `Real.cauchySeq_radixTruncRat`, `Real.not_tendsto_radixTruncRat_of_irrational`,
  `Real.not_completeSpace_rat`: base-`b` rational truncations and metric incompleteness of `ℚ`.
* `Real.cantorShiftDigit`, `Real.cantorShiftDigits`, `Real.cantorShiftReal`,
  `Real.cantorShiftReal_mem_Icc`, `Real.cantorShiftReal_notMem_range`,
  `Real.exists_cantorShiftReal_two_mem_range_Ico`, `Real.exists_cantorShiftReal_two_mem_range`:
  Cantor's `+1 (mod b)` second diagonal theorem for all `b ≥ 3` and sharpness counterexample at
  `b = 2`.
* `Real.cantorInteriorDigits`, `Real.isProperDigits_cantorInteriorDigits`,
  `Real.cantorInteriorReal`, `Real.cantorInteriorReal_mem_Ioo`,
  `Real.cantorInteriorReal_notMem_range`, `Real.not_surjective_nat_Ioo_zero_one`,
  `Real.not_surjective_nat_Icc_zero_one`, `Real.not_surjective_nat_real`: proper interior `(0, 1)`
  diagonalization and uncountability corollaries.
* `Real.digits_fract_sqrt_two_ten_zero`, `Real.digits_fract_sqrt_two_ten_one`,
  `Real.digits_fract_sqrt_two_ten_two`, `Real.radixTruncRat_ten_sqrt_two_three`,
  `Real.cantorShiftReal_const_zero`: explicit bracketing and closed-form diagonal witnesses.
-/

@[expose] public section

namespace Real

/-! ### Full-line signed radix representation and digit bracketing -/

section FullLineRadix

/-- Every base-`b` greedy digit of `0` is `0`. -/
@[simp]
theorem digits_zero {b : ℕ} [NeZero b] (n : ℕ) : digits (0 : ℝ) b n = 0 := by
  simp [digits]

/-- Full-line base-`b` radix decomposition (`b > 1`): every real number equals its integer floor
plus the radix series value of the greedy base-`b` digits of its fractional part. -/
theorem eq_floor_add_ofDigits_digits_fract {b : ℕ} [NeZero b] (hb : 1 < b) (x : ℝ) :
    x = (⌊x⌋ : ℝ) + ofDigits (digits (Int.fract x) b) := by
  rw [ofDigits_digits hb ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩, Int.floor_add_fract]

/-- Full-line base-`b` radix series expansion (`b > 1`): every real number equals its integer floor
plus the convergent infinite series of the greedy base-`b` digits of its fractional part. -/
theorem eq_floor_add_tsum_digits_fract {b : ℕ} [NeZero b] (hb : 1 < b) (x : ℝ) :
    x = (⌊x⌋ : ℝ) + ∑' n : ℕ, (digits (Int.fract x) b n : ℝ) / (b : ℝ) ^ (n + 1) := by
  conv_lhs => rw [eq_floor_add_ofDigits_digits_fract hb x, ofDigits]
  simp only [ofDigitsTerm, div_eq_mul_inv]

/-- Canonical bijection between `ℤ × ProperDigits b` and `ℝ` for any base `b > 1`, pairing an
integer part `z : ℤ` with a proper fractional base-`b` digit sequence via
`(z, a) ↦ (z : ℝ) + Real.ofDigits a.1`. -/
noncomputable def intProdProperDigitsEquiv {b : ℕ} [NeZero b] (hb : 1 < b) :
    ℤ × {a : ℕ → Fin b // IsProperDigits a} ≃ ℝ where
  toFun p := (p.1 : ℝ) + (properDigitsEquivIco hb p.2 : ℝ)
  invFun x :=
    (⌊x⌋, (properDigitsEquivIco hb).symm ⟨Int.fract x, Int.fract_nonneg x, Int.fract_lt_one x⟩)
  left_inv p := by
    have hmem : ofDigits p.2.val ∈ Set.Ico (0 : ℝ) 1 := p.2.property.ofDigits_mem_Ico hb
    have hfloor : ⌊(p.1 : ℝ) + ofDigits p.2.val⌋ = p.1 := by
      rw [Int.floor_intCast_add, Int.floor_eq_zero_iff.mpr hmem, add_zero]
    have hfract : Int.fract ((p.1 : ℝ) + ofDigits p.2.val) = ofDigits p.2.val := by
      rw [Int.fract_intCast_add, Int.fract_eq_self.mpr hmem]
    refine Prod.ext hfloor ?_
    refine Subtype.ext ?_
    simp only [properDigitsEquivIco_apply, properDigitsEquivIco_symm_apply, hfract,
      digits_ofDigits_of_isProperDigits hb p.2.property]
  right_inv x := by
    simp only [properDigitsEquivIco_apply, properDigitsEquivIco_symm_apply,
      ofDigits_digits hb ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩, Int.floor_add_fract]

/-- Definitional expansion of `Real.intProdProperDigitsEquiv`. -/
theorem intProdProperDigitsEquiv_def {b : ℕ} [NeZero b] (hb : 1 < b) :
    intProdProperDigitsEquiv hb =
      { toFun := fun p ↦ (p.1 : ℝ) + (properDigitsEquivIco hb p.2 : ℝ)
        invFun := fun x ↦
          (⌊x⌋, (properDigitsEquivIco hb).symm
            ⟨Int.fract x, Int.fract_nonneg x, Int.fract_lt_one x⟩)
        left_inv := (intProdProperDigitsEquiv hb).left_inv
        right_inv := (intProdProperDigitsEquiv hb).right_inv } :=
  rfl

/-- Forward application of `Real.intProdProperDigitsEquiv` evaluates to
`(p.1 : ℝ) + ofDigits p.2.val`. -/
@[simp, grind =]
theorem intProdProperDigitsEquiv_apply {b : ℕ} [NeZero b] (hb : 1 < b)
    (p : ℤ × {a : ℕ → Fin b // IsProperDigits a}) :
    intProdProperDigitsEquiv hb p = (p.1 : ℝ) + ofDigits p.2.val :=
  rfl

/-- The integer component of `(Real.intProdProperDigitsEquiv hb).symm x` is `⌊x⌋`. -/
@[simp, grind =]
theorem intProdProperDigitsEquiv_symm_apply_fst {b : ℕ} [NeZero b] (hb : 1 < b) (x : ℝ) :
    ((intProdProperDigitsEquiv hb).symm x).1 = ⌊x⌋ :=
  rfl

/-- The digit-sequence component of `(Real.intProdProperDigitsEquiv hb).symm x` is
`Real.digits (Int.fract x) b`. -/
@[simp, grind =]
theorem intProdProperDigitsEquiv_symm_apply_snd {b : ℕ} [NeZero b] (hb : 1 < b) (x : ℝ) :
    (((intProdProperDigitsEquiv hb).symm x).2 : ℕ → Fin b) = digits (Int.fract x) b :=
  rfl

/-- Surjectivity of signed base-`b` radix evaluation `(z, a) ↦ (z : ℝ) + Real.ofDigits a` onto `ℝ`
for every base `b > 1`. -/
theorem surjective_int_add_ofDigits {b : ℕ} (hb : 1 < b) :
    Function.Surjective (fun p : ℤ × (ℕ → Fin b) ↦ (p.1 : ℝ) + ofDigits p.2) := by
  have : NeZero b := ⟨by omega⟩
  intro x
  exact ⟨(⌊x⌋, digits (Int.fract x) b), (eq_floor_add_ofDigits_digits_fract hb x).symm⟩

/-- **Full-line Euler–Lagrange radix periodicity theorem**: for every base `b > 1` and every real
number `x : ℝ`, the greedy base-`b` digit sequence `Real.digits (Int.fract x) b` is eventually
periodic if and only if `x` is rational. -/
theorem isEventuallyPeriodicDigits_digits_fract_iff_rat {b : ℕ} [NeZero b] (hb : 1 < b) (x : ℝ) :
    IsEventuallyPeriodicDigits (digits (Int.fract x) b) ↔ ∃ q : ℚ, (q : ℝ) = x := by
  rw [isEventuallyPeriodicDigits_digits_iff_rat hb ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩]
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨q + (⌊x⌋ : ℚ), ?_⟩
    push_cast
    rw [hq, add_comm, Int.floor_add_fract]
  · rintro ⟨q, hq⟩
    refine ⟨q - (⌊x⌋ : ℚ), ?_⟩
    push_cast
    rw [hq, Int.fract]

/-- Full-line irrationality characterization: for every base `b > 1` and every `x : ℝ`, `x` is
irrational if and only if `Real.digits (Int.fract x) b` is not eventually periodic. -/
theorem irrational_iff_not_isEventuallyPeriodicDigits_digits_fract {b : ℕ} [NeZero b] (hb : 1 < b)
    (x : ℝ) :
    Irrational x ↔ ¬ IsEventuallyPeriodicDigits (digits (Int.fract x) b) := by
  rw [Irrational, Set.mem_range, isEventuallyPeriodicDigits_digits_fract_iff_rat hb]

private lemma floor_eq_of_radix_bounds {b : ℕ} [NeZero b] {x : ℝ} {z : ℤ} {m n : ℕ}
    (hm : m < b ^ (n + 1))
    (hlo : (z : ℝ) + (m : ℝ) / (b : ℝ) ^ (n + 1) ≤ x)
    (hhi : x < (z : ℝ) + ((m + 1 : ℕ) : ℝ) / (b : ℝ) ^ (n + 1)) :
    ⌊x⌋ = z := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast NeZero.pos b
  have hpow_pos : (0 : ℝ) < (b : ℝ) ^ (n + 1) := pow_pos hb_pos _
  have h1 : (z : ℝ) ≤ x := by
    have hnonneg : (0 : ℝ) ≤ (m : ℝ) / (b : ℝ) ^ (n + 1) := by positivity
    linarith
  have h2 : x < (z : ℝ) + 1 := by
    have hdiv_le : ((m + 1 : ℕ) : ℝ) / (b : ℝ) ^ (n + 1) ≤ 1 := by
      rw [div_le_one hpow_pos]
      exact_mod_cast (show m + 1 ≤ b ^ (n + 1) by omega)
    linarith
  exact Int.floor_eq_iff.mpr ⟨h1, h2⟩

private lemma natFloor_fract_mul_pow_eq_of_bounds {b : ℕ} [NeZero b] {x : ℝ} {z : ℤ} {m n k : ℕ}
    (hk : k ≤ n) (hm : m < b ^ (n + 1))
    (hlo : (z : ℝ) + (m : ℝ) / (b : ℝ) ^ (n + 1) ≤ x)
    (hhi : x < (z : ℝ) + ((m + 1 : ℕ) : ℝ) / (b : ℝ) ^ (n + 1)) :
    ⌊Int.fract x * (b : ℝ) ^ (k + 1)⌋₊ = m / b ^ (n - k) := by
  have hb_pos : 0 < b := NeZero.pos b
  have hbR_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb_pos
  have hD_pos : 0 < b ^ (n - k) := Nat.pow_pos hb_pos
  have hDR_pos : (0 : ℝ) < (b ^ (n - k) : ℕ) := by exact_mod_cast hD_pos
  have hfloor : ⌊x⌋ = z := floor_eq_of_radix_bounds hm hlo hhi
  have hfract_lo : (m : ℝ) / (b : ℝ) ^ (n + 1) ≤ Int.fract x := by
    rw [Int.fract, hfloor]; linarith
  have hfract_hi : Int.fract x < ((m + 1 : ℕ) : ℝ) / (b : ℝ) ^ (n + 1) := by
    rw [Int.fract, hfloor]; linarith
  have hexp : (b : ℝ) ^ (n + 1) = (b : ℝ) ^ (k + 1) * ((b ^ (n - k) : ℕ) : ℝ) := by
    push_cast
    rw [← pow_add, show k + 1 + (n - k) = n + 1 by omega]
  have hpow_ne : (b : ℝ) ^ (k + 1) ≠ 0 := by positivity
  have hmul_lo : (m : ℝ) / ((b ^ (n - k) : ℕ) : ℝ) ≤ Int.fract x * (b : ℝ) ^ (k + 1) := by
    have h := mul_le_mul_of_nonneg_right hfract_lo (by positivity : (0 : ℝ) ≤ (b : ℝ) ^ (k + 1))
    rw [hexp, div_mul_eq_mul_div, mul_comm (m : ℝ), mul_div_mul_left _ _ hpow_ne] at h
    exact h
  have hmul_hi : Int.fract x * (b : ℝ) ^ (k + 1) < ((m + 1 : ℕ) : ℝ) / ((b ^ (n - k) : ℕ) : ℝ) := by
    have h := mul_lt_mul_of_pos_right hfract_hi (by positivity : (0 : ℝ) < (b : ℝ) ^ (k + 1))
    rw [hexp, div_mul_eq_mul_div, mul_comm ((m + 1 : ℕ) : ℝ), mul_div_mul_left _ _ hpow_ne] at h
    exact h
  have hdiv_le : b ^ (n - k) * (m / b ^ (n - k)) ≤ m := Nat.mul_div_le m (b ^ (n - k))
  have hlt_div_succ : m + 1 ≤ b ^ (n - k) * (m / b ^ (n - k) + 1) := by
    have := Nat.lt_mul_div_succ m hD_pos
    omega
  rw [Nat.floor_eq_iff (mul_nonneg (Int.fract_nonneg x) (by positivity))]
  refine ⟨?_, ?_⟩
  · have hq_le : ((m / b ^ (n - k) : ℕ) : ℝ) ≤ (m : ℝ) / ((b ^ (n - k) : ℕ) : ℝ) := by
      rw [le_div_iff₀ hDR_pos, mul_comm]
      exact_mod_cast hdiv_le
    exact hq_le.trans hmul_lo
  · have hq_lt : ((m + 1 : ℕ) : ℝ) / ((b ^ (n - k) : ℕ) : ℝ) ≤
        ((m / b ^ (n - k) : ℕ) : ℝ) + 1 := by
      rw [div_le_iff₀ hDR_pos, mul_comm]
      exact_mod_cast hlt_div_succ
    exact hmul_hi.trans_le hq_lt

/-- Prefix digit bracketing: if `z + m / b ^ (n + 1) ≤ x < z + (m + 1) / b ^ (n + 1)` with
`m < b ^ (n + 1)`, then every base-`b` fractional digit `k ≤ n` of `x` is determined by
`digits (Int.fract x) b k = Fin.ofNat b (m / b ^ (n - k))`. -/
theorem digits_fract_eq_of_bounds_le {b : ℕ} [NeZero b] {x : ℝ} {z : ℤ} {m n k : ℕ}
    (hk : k ≤ n) (hm : m < b ^ (n + 1))
    (hlo : (z : ℝ) + (m : ℝ) / (b : ℝ) ^ (n + 1) ≤ x)
    (hhi : x < (z : ℝ) + ((m + 1 : ℕ) : ℝ) / (b : ℝ) ^ (n + 1)) :
    digits (Int.fract x) b k = Fin.ofNat b (m / b ^ (n - k)) := by
  simp only [digits, natFloor_fract_mul_pow_eq_of_bounds hk hm hlo hhi]

/-- Single-digit bracketing: if `z + m / b ^ (n + 1) ≤ x < z + (m + 1) / b ^ (n + 1)` with
`m < b ^ (n + 1)`, then `digits (Int.fract x) b n = Fin.ofNat b m`. -/
theorem digits_fract_eq_of_bounds {b : ℕ} [NeZero b] {x : ℝ} {z : ℤ} {m n : ℕ}
    (hm : m < b ^ (n + 1))
    (hlo : (z : ℝ) + (m : ℝ) / (b : ℝ) ^ (n + 1) ≤ x)
    (hhi : x < (z : ℝ) + ((m + 1 : ℕ) : ℝ) / (b : ℝ) ^ (n + 1)) :
    digits (Int.fract x) b n = Fin.ofNat b m := by
  simpa using digits_fract_eq_of_bounds_le le_rfl hm hlo hhi

end FullLineRadix

/-! ### Base-`b` rational truncations and incompleteness of `ℚ` -/

section RadixTruncations

/-- The `n`-th base-`b` rational truncation of a real number `x : ℝ`, retaining its integer floor
and the first `n` base-`b` fractional digits. -/
noncomputable def radixTruncRat (b : ℕ) [NeZero b] (x : ℝ) (n : ℕ) : ℚ :=
  (⌊x⌋ : ℚ) + ∑ k ∈ Finset.range n, (digits (Int.fract x) b k : ℚ) / (b : ℚ) ^ (k + 1)

/-- Definitional expansion of `Real.radixTruncRat`. -/
theorem radixTruncRat_def (b : ℕ) [NeZero b] (x : ℝ) (n : ℕ) :
    radixTruncRat b x n =
      (⌊x⌋ : ℚ) + ∑ k ∈ Finset.range n, (digits (Int.fract x) b k : ℚ) / (b : ℚ) ^ (k + 1) :=
  rfl

/-- At `n = 0`, `Real.radixTruncRat b x 0` equals `(⌊x⌋ : ℚ)`. -/
@[simp, grind =]
theorem radixTruncRat_zero (b : ℕ) [NeZero b] (x : ℝ) :
    radixTruncRat b x 0 = (⌊x⌋ : ℚ) := by
  simp [radixTruncRat]

/-- Step recurrence for `Real.radixTruncRat`. -/
theorem radixTruncRat_succ (b : ℕ) [NeZero b] (x : ℝ) (n : ℕ) :
    radixTruncRat b x (n + 1) =
      radixTruncRat b x n + (digits (Int.fract x) b n : ℚ) / (b : ℚ) ^ (n + 1) := by
  simp only [radixTruncRat, Finset.sum_range_succ, add_assoc]

/-- Real cast of `Real.radixTruncRat b x n` in terms of `Real.ofDigitsTerm`. -/
theorem ratCast_radixTruncRat (b : ℕ) [NeZero b] (x : ℝ) (n : ℕ) :
    (radixTruncRat b x n : ℝ) =
      (⌊x⌋ : ℝ) + ∑ k ∈ Finset.range n, ofDigitsTerm (digits (Int.fract x) b) k := by
  simp only [radixTruncRat, ofDigitsTerm, div_eq_mul_inv]
  push_cast
  rfl

/-- Closed floor formula for `Real.radixTruncRat`: the `n`-th base-`b` rational truncation equals
`⌊x⌋ + ⌊b ^ n * Int.fract x⌋₊ / b ^ n`. -/
theorem radixTruncRat_eq_floor_add_div (b : ℕ) [NeZero b] (x : ℝ) (n : ℕ) :
    radixTruncRat b x n =
      (⌊x⌋ : ℚ) + (⌊(b : ℝ) ^ n * Int.fract x⌋₊ : ℚ) / (b : ℚ) ^ n := by
  apply Rat.cast_injective (α := ℝ)
  have hpow_ne : (b : ℝ) ^ n ≠ 0 := by
    have : (b : ℝ) ≠ 0 := mod_cast NeZero.ne b
    exact pow_ne_zero n this
  have hsum := ofDigits_digits_sum_eq (b := b) ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩ n
  rw [ratCast_radixTruncRat]
  push_cast
  congr 1
  exact (eq_div_iff hpow_ne).mpr (by rw [mul_comm]; exact hsum)

/-- Exact evaluation of `Real.radixTruncRat` from a rational bracketing interval of width
`b ^ (-(n + 1))`. -/
theorem radixTruncRat_eq_of_bounds {b : ℕ} [NeZero b] {x : ℝ} {z : ℤ} {m n : ℕ}
    (hm : m < b ^ (n + 1))
    (hlo : (z : ℝ) + (m : ℝ) / (b : ℝ) ^ (n + 1) ≤ x)
    (hhi : x < (z : ℝ) + ((m + 1 : ℕ) : ℝ) / (b : ℝ) ^ (n + 1)) :
    radixTruncRat b x (n + 1) = (z : ℚ) + (m : ℚ) / (b : ℚ) ^ (n + 1) := by
  rw [radixTruncRat_eq_floor_add_div, floor_eq_of_radix_bounds hm hlo hhi, mul_comm]
  have hfl := natFloor_fract_mul_pow_eq_of_bounds le_rfl hm hlo hhi
  simp only [Nat.sub_self, pow_zero, Nat.div_one] at hfl
  rw [hfl]

/-- For every base `b ≥ 1` and `x : ℝ`, the rational truncations `Real.radixTruncRat b x` form a
monotone nondecreasing sequence in `ℚ`. -/
theorem radixTruncRat_mono {b : ℕ} [NeZero b] (x : ℝ) :
    Monotone (radixTruncRat b x) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  rw [radixTruncRat_succ]
  have hnonneg : (0 : ℚ) ≤ (digits (Int.fract x) b n : ℚ) / (b : ℚ) ^ (n + 1) := by positivity
  linarith

/-- Every base-`b` rational truncation `Real.radixTruncRat b x n` is bounded above by `x`. -/
theorem radixTruncRat_le {b : ℕ} [NeZero b] (x : ℝ) (n : ℕ) :
    (radixTruncRat b x n : ℝ) ≤ x := by
  rw [ratCast_radixTruncRat]
  have hle := sum_ofDigitsTerm_digits_le (b := b) ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩ n
  linarith [Int.floor_add_fract x]

/-- Sharp truncation error bound: `x - Real.radixTruncRat b x n < ((b : ℝ) ^ n)⁻¹`. -/
theorem sub_radixTruncRat_lt {b : ℕ} [NeZero b] (x : ℝ) (n : ℕ) :
    x - (radixTruncRat b x n : ℝ) < ((b : ℝ) ^ n)⁻¹ := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast NeZero.pos b
  have hpow_pos : (0 : ℝ) < (b : ℝ) ^ n := pow_pos hb_pos n
  have hsum := ofDigits_digits_sum_eq (b := b) ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩ n
  have hlt := Nat.lt_floor_add_one ((b : ℝ) ^ n * Int.fract x)
  rw [← hsum] at hlt
  have hdiv : Int.fract x <
      (∑ i ∈ Finset.range n, ofDigitsTerm (digits (Int.fract x) b) i) + ((b : ℝ) ^ n)⁻¹ := by
    rw [← mul_lt_mul_iff_right₀ hpow_pos, mul_add, mul_inv_cancel₀ hpow_pos.ne']
    exact hlt
  rw [ratCast_radixTruncRat]
  linarith [Int.floor_add_fract x]

/-- Convergence of the base-`b` rational truncations to `x` in `ℝ` for every base `b > 1`. -/
theorem tendsto_radixTruncRat {b : ℕ} [NeZero b] (hb : 1 < b) (x : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ (radixTruncRat b x n : ℝ)) Filter.atTop (nhds x) := by
  have hlow : Filter.Tendsto (fun n : ℕ ↦ x - ((b : ℝ) ^ n)⁻¹) Filter.atTop (nhds x) := by
    have hinv : Filter.Tendsto (fun n : ℕ ↦ ((b : ℝ)⁻¹) ^ n) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (inv_lt_one_of_one_lt₀ (by exact_mod_cast hb))
    simpa [inv_pow] using tendsto_const_nhds.sub hinv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
    (fun n ↦ ?_) (fun n ↦ radixTruncRat_le x n)
  linarith [sub_radixTruncRat_lt (b := b) x n]

/-- For every base `b > 1` and every `x : ℝ`, `Real.radixTruncRat b x` is a Cauchy sequence in `ℚ`.
-/
theorem cauchySeq_radixTruncRat {b : ℕ} [NeZero b] (hb : 1 < b) (x : ℝ) :
    CauchySeq (radixTruncRat b x) := by
  have h : CauchySeq (fun n : ℕ ↦ (radixTruncRat b x n : ℝ)) :=
    (tendsto_radixTruncRat hb x).cauchySeq
  simpa only [Metric.cauchySeq_iff, Rat.dist_cast] using h

/-- For any base `b > 1` and any irrational real number `x`, the rational Cauchy sequence
`Real.radixTruncRat b x` does not converge to any limit in `ℚ`. -/
theorem not_tendsto_radixTruncRat_of_irrational {b : ℕ} [NeZero b] (hb : 1 < b) {x : ℝ}
    (hx : Irrational x) :
    ¬ ∃ q : ℚ, Filter.Tendsto (radixTruncRat b x) Filter.atTop (nhds q) := by
  rintro ⟨q, hq⟩
  have h1 : Filter.Tendsto (fun n ↦ (radixTruncRat b x n : ℝ)) Filter.atTop (nhds (q : ℝ)) :=
    (Rat.continuous_coe_real.tendsto q).comp hq
  have h2 : Filter.Tendsto (fun n ↦ (radixTruncRat b x n : ℝ)) Filter.atTop (nhds x) :=
    tendsto_radixTruncRat hb x
  exact hx ⟨q, tendsto_nhds_unique h1 h2⟩

/-- **Incompleteness of `ℚ`**: the rational numbers are not a complete metric space, witnessed by
the base-`2` rational truncations of `√2`. -/
theorem not_completeSpace_rat : ¬ CompleteSpace ℚ := fun _ ↦
  not_tendsto_radixTruncRat_of_irrational one_lt_two irrational_sqrt_two
    (cauchySeq_tendsto_of_complete (cauchySeq_radixTruncRat one_lt_two (Real.sqrt 2)))

end RadixTruncations

/-! ### Cantor's `+1 (mod b)` second diagonalization and sharpness at `b = 2` -/

section CantorShiftDiagonal

/-- Cyclic `+1 (mod b)` digit shift on `Fin b`. -/
def cantorShiftDigit {b : ℕ} [NeZero b] (d : Fin b) : Fin b :=
  ⟨(d.val + 1) % b, Nat.mod_lt _ (NeZero.pos b)⟩

/-- Definitional expansion of `Real.cantorShiftDigit`. -/
theorem cantorShiftDigit_def {b : ℕ} [NeZero b] (d : Fin b) :
    cantorShiftDigit d = ⟨(d.val + 1) % b, Nat.mod_lt _ (NeZero.pos b)⟩ :=
  rfl

/-- Natural-number value of `Real.cantorShiftDigit d`. -/
@[simp, grind =]
theorem val_cantorShiftDigit {b : ℕ} [NeZero b] (d : Fin b) :
    (cantorShiftDigit d : ℕ) = (d.val + 1) % b :=
  rfl

/-- In any base `b > 1`, `Real.cantorShiftDigit` has no fixed points. -/
theorem cantorShiftDigit_ne_self {b : ℕ} [NeZero b] (hb : 1 < b) (d : Fin b) :
    cantorShiftDigit d ≠ d := by
  intro heq
  have hval : (d.val + 1) % b = d.val := congrArg Fin.val heq
  have hd : d.val < b := d.isLt
  by_cases hlt : d.val + 1 < b
  · rw [Nat.mod_eq_of_lt hlt] at hval; omega
  · have heqb : d.val + 1 = b := by omega
    rw [heqb, Nat.mod_self] at hval
    omega

/-- In any base `b > 1`, shifting digit `0` yields digit `1`. -/
theorem val_cantorShiftDigit_zero {b : ℕ} [NeZero b] (hb : 1 < b) :
    (cantorShiftDigit (0 : Fin b) : ℕ) = 1 := by
  simp [Nat.mod_eq_of_lt hb]

/-- In any base `b ≥ 1`, `(Real.cantorShiftDigit d : ℕ) = 0` if and only if `d` is the maximal
digit `b - 1`. -/
theorem val_cantorShiftDigit_eq_zero_iff {b : ℕ} [NeZero b] (d : Fin b) :
    (cantorShiftDigit d : ℕ) = 0 ↔ d.val + 1 = b := by
  have hd : d.val < b := d.isLt
  simp only [val_cantorShiftDigit]
  constructor
  · intro h
    by_contra hne
    rw [Nat.mod_eq_of_lt (by omega)] at h
    omega
  · intro h
    rw [h, Nat.mod_self]

/-- In any base `b > 1`, `(Real.cantorShiftDigit d : ℕ) + 1 = b` if and only if `d.val + 2 = b`. -/
theorem val_cantorShiftDigit_add_one_eq_iff {b : ℕ} [NeZero b] (hb : 1 < b) (d : Fin b) :
    (cantorShiftDigit d : ℕ) + 1 = b ↔ d.val + 2 = b := by
  have hd : d.val < b := d.isLt
  simp only [val_cantorShiftDigit]
  constructor
  · intro h
    by_cases hlt : d.val + 1 < b
    · rw [Nat.mod_eq_of_lt hlt] at h; omega
    · have heqb : d.val + 1 = b := by omega
      rw [heqb, Nat.mod_self] at h; omega
  · intro h
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

/-- Cantor's `+1 (mod b)` diagonal digit sequence associated with an enumeration `f : ℕ → ℝ`. -/
noncomputable def cantorShiftDigits (b : ℕ) [NeZero b] (f : ℕ → ℝ) (n : ℕ) : Fin b :=
  cantorShiftDigit (digits (Int.fract (f n)) b n)

/-- Definitional expansion of `Real.cantorShiftDigits`. -/
theorem cantorShiftDigits_def (b : ℕ) [NeZero b] (f : ℕ → ℝ) :
    cantorShiftDigits b f = fun n ↦ cantorShiftDigit (digits (Int.fract (f n)) b n) :=
  rfl

/-- Pointwise formula for `Real.cantorShiftDigits`. -/
@[simp, grind =]
theorem cantorShiftDigits_apply (b : ℕ) [NeZero b] (f : ℕ → ℝ) (n : ℕ) :
    cantorShiftDigits b f n = cantorShiftDigit (digits (Int.fract (f n)) b n) :=
  rfl

/-- For `b > 1`, the `n`-th digit of `Real.cantorShiftDigits b f` differs from the `n`-th greedy
fractional digit of `f n`. -/
theorem cantorShiftDigits_ne_digits_fract {b : ℕ} [NeZero b] (hb : 1 < b) (f : ℕ → ℝ) (n : ℕ) :
    cantorShiftDigits b f n ≠ digits (Int.fract (f n)) b n :=
  cantorShiftDigit_ne_self hb _

/-- Cantor's `+1 (mod b)` diagonal real number `Real.ofDigits (Real.cantorShiftDigits b f)`. -/
noncomputable def cantorShiftReal (b : ℕ) [NeZero b] (f : ℕ → ℝ) : ℝ :=
  ofDigits (cantorShiftDigits b f)

/-- Definitional expansion of `Real.cantorShiftReal`. -/
theorem cantorShiftReal_def (b : ℕ) [NeZero b] (f : ℕ → ℝ) :
    cantorShiftReal b f = ofDigits (cantorShiftDigits b f) :=
  rfl

/-- `Real.cantorShiftReal b f` always lies in the closed unit interval `[0, 1]`. -/
theorem cantorShiftReal_mem_Icc (b : ℕ) [NeZero b] (f : ℕ → ℝ) :
    cantorShiftReal b f ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨ofDigits_nonneg _, ofDigits_le_one _⟩

/-- **Cantor's `+1 (mod b)` second diagonal theorem**: for every base `b ≥ 3` and every sequence
`f : ℕ → ℝ`, the diagonal real number `Real.cantorShiftReal b f` does not lie in `Set.range f`.
-/
theorem cantorShiftReal_notMem_range {b : ℕ} [NeZero b] (hb : 3 ≤ b) (f : ℕ → ℝ) :
    cantorShiftReal b f ∉ Set.range f := by
  have hb1 : 1 < b := by omega
  rintro ⟨n, hn⟩
  set x : ℝ := cantorShiftReal b f
  have hx_nonneg : 0 ≤ x := ofDigits_nonneg _
  have hx_le : x ≤ 1 := ofDigits_le_one _
  rcases lt_or_eq_of_le hx_le with hlt | h1
  · have hmem : x ∈ Set.Ico (0 : ℝ) 1 := ⟨hx_nonneg, hlt⟩
    have hfract : Int.fract (f n) = x := by rw [hn, Int.fract_eq_self.mpr hmem]
    have hof : ofDigits (cantorShiftDigits b f) = ofDigits (digits (Int.fract (f n)) b) := by
      rw [hfract, ofDigits_digits hb1 hmem]; rfl
    have hprop : IsProperDigits (digits (Int.fract (f n)) b) := by
      rw [hfract]; exact isProperDigits_digits hb1 hmem
    rcases (ofDigits_eq_ofDigits_iff hb1).mp hof with hseq | ⟨k, hpre, hsplit | hsplit⟩
    · exact cantorShiftDigits_ne_digits_fract hb1 f n (congrFun hseq n)
    · rcases hsplit with ⟨hk_eq, ha_full, hd_zero⟩
      rcases lt_trichotomy n k with hnk | rfl | hkn
      · exact cantorShiftDigits_ne_digits_fract hb1 f n (hpre n hnk)
      · have hdig_lt : (digits (Int.fract (f n)) b n : ℕ) < b :=
          (digits (Int.fract (f n)) b n).isLt
        simp only [cantorShiftDigits_apply, val_cantorShiftDigit] at hk_eq
        by_cases hstep : (digits (Int.fract (f n)) b n : ℕ) + 1 < b
        · rw [Nat.mod_eq_of_lt hstep] at hk_eq; omega
        · have heqb : (digits (Int.fract (f n)) b n : ℕ) + 1 = b := by omega
          rw [heqb, Nat.mod_self] at hk_eq
          omega
      · have hzero : (digits (Int.fract (f n)) b n : ℕ) = 0 := hd_zero n hkn
        have hfull : (cantorShiftDigits b f n : ℕ) + 1 = b := ha_full n hkn
        rw [cantorShiftDigits_apply, val_cantorShiftDigit, hzero, zero_add,
          Nat.mod_eq_of_lt hb1] at hfull
        omega
    · rcases hsplit with ⟨_, hd_full, _⟩
      obtain ⟨m, hm_ge, hm_lt⟩ := hprop (k + 1)
      have := hd_full m (by omega)
      omega
  · have hfract : Int.fract (f n) = 0 := by rw [hn, h1, Int.fract_one]
    have hall : (cantorShiftDigits b f n : ℕ) + 1 = b :=
      (ofDigits_eq_one_iff hb1).mp h1 n
    rw [cantorShiftDigits_apply, hfract, digits_zero, val_cantorShiftDigit_zero hb1] at hall
    omega

/-- **Sharpness of `3 ≤ b` even inside `[0, 1)`**: in base `b = 2`, there exists a sequence
`f : ℕ → ℝ` with all values in `[0, 1)` such that `Real.cantorShiftReal 2 f ∈ Set.range f`,
witnessed by `f 0 = 1 / 2` and `f (n + 1) = 0` (yielding the improper binary expansion
`(0, 1, 1, …)` of `1 / 2 = f 0`). -/
theorem exists_cantorShiftReal_two_mem_range_Ico :
    ∃ f : ℕ → ℝ, (∀ n, f n ∈ Set.Ico (0 : ℝ) 1) ∧ cantorShiftReal 2 f ∈ Set.range f := by
  let f : ℕ → ℝ := fun n ↦ if n = 0 then (1 / 2 : ℝ) else 0
  have hf_mem : ∀ n, f n ∈ Set.Ico (0 : ℝ) 1 := fun n ↦ by
    dsimp [f]
    split_ifs <;> constructor <;> norm_num
  have hdig_half : digits (1 / 2 : ℝ) 2 = halfProperDigits := by
    rw [← ofDigits_halfProperDigits]
    exact digits_ofDigits_of_isProperDigits one_lt_two isProperDigits_halfProperDigits
  have hshift : cantorShiftDigits 2 f = halfImproperDigits := by
    ext n
    cases n with
    | zero =>
      have hfract : Int.fract (f 0) = (1 / 2 : ℝ) := by
        dsimp [f]
        exact Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩
      rw [cantorShiftDigits_apply, hfract, hdig_half]
      simp
    | succ n =>
      have hfract : Int.fract (f (n + 1)) = 0 := by simp [f]
      simp [cantorShiftDigits_apply, hfract]
  refine ⟨f, hf_mem, 0, ?_⟩
  simp only [cantorShiftReal_def, hshift, ofDigits_halfImproperDigits, f, ↓reduceIte]

/-- **Sharpness of `3 ≤ b`**: in base `b = 2`, the `+1 (mod 2)` diagonal construction fails to
escape `Set.range f` for some `f : ℕ → ℝ`. -/
theorem exists_cantorShiftReal_two_mem_range :
    ∃ f : ℕ → ℝ, cantorShiftReal 2 f ∈ Set.range f :=
  let ⟨f, _, hmem⟩ := exists_cantorShiftReal_two_mem_range_Ico
  ⟨f, hmem⟩

end CantorShiftDiagonal

/-! ### Interior `(0, 1)` diagonalization and uncountability corollaries -/

section CantorInteriorDiagonal

/-- Proper interior `(0, 1)` diagonal digit sequence for any base `b ≥ 3` and any `f : ℕ → ℝ`:
at index `0` it chooses `2` if the `0`-th fractional digit of `f 0` is `1` and `1` otherwise; at
index `n + 1` it chooses `0` if the `(n + 1)`-st fractional digit of `f (n + 1)` is `1` and `1`
otherwise. -/
noncomputable def cantorInteriorDigits (b : ℕ) [NeZero b] (hb : 3 ≤ b) (f : ℕ → ℝ) :
    ℕ → Fin b
  | 0 =>
      if (digits (Int.fract (f 0)) b 0 : ℕ) = 1 then ⟨2, by omega⟩ else ⟨1, by omega⟩
  | n + 1 =>
      if (digits (Int.fract (f (n + 1))) b (n + 1) : ℕ) = 1 then ⟨0, by omega⟩ else ⟨1, by omega⟩

/-- Definitional expansion of `Real.cantorInteriorDigits` at index `0`. -/
@[simp, grind =]
theorem cantorInteriorDigits_zero {b : ℕ} [NeZero b] (hb : 3 ≤ b) (f : ℕ → ℝ) :
    cantorInteriorDigits b hb f 0 =
      if (digits (Int.fract (f 0)) b 0 : ℕ) = 1 then ⟨2, by omega⟩ else ⟨1, by omega⟩ :=
  rfl

/-- Definitional expansion of `Real.cantorInteriorDigits` at successor indices `n + 1`. -/
@[simp, grind =]
theorem cantorInteriorDigits_succ {b : ℕ} [NeZero b] (hb : 3 ≤ b) (f : ℕ → ℝ) (n : ℕ) :
    cantorInteriorDigits b hb f (n + 1) =
      if (digits (Int.fract (f (n + 1))) b (n + 1) : ℕ) = 1 then ⟨0, by omega⟩ else ⟨1, by omega⟩ :=
  rfl

/-- Definitional equation for `Real.cantorInteriorDigits`. -/
theorem cantorInteriorDigits_def {b : ℕ} [NeZero b] (hb : 3 ≤ b) (f : ℕ → ℝ) (n : ℕ) :
    cantorInteriorDigits b hb f n =
      match n with
      | 0 => if (digits (Int.fract (f 0)) b 0 : ℕ) = 1 then ⟨2, by omega⟩ else ⟨1, by omega⟩
      | k + 1 =>
          if (digits (Int.fract (f (k + 1))) b (k + 1) : ℕ) = 1 then ⟨0, by omega⟩
          else ⟨1, by omega⟩ := by
  cases n <;> rfl

/-- At every index `n`, `Real.cantorInteriorDigits b hb f n` differs from the `n`-th greedy
fractional digit of `f n`. -/
theorem cantorInteriorDigits_ne_digits_fract {b : ℕ} [NeZero b] (hb : 3 ≤ b) (f : ℕ → ℝ) (n : ℕ) :
    cantorInteriorDigits b hb f n ≠ digits (Int.fract (f n)) b n := by
  intro heq
  have hval := congrArg Fin.val heq
  cases n with
  | zero =>
    simp only [cantorInteriorDigits_zero] at hval
    split_ifs at hval with h <;> dsimp at hval <;> omega
  | succ n =>
    simp only [cantorInteriorDigits_succ] at hval
    split_ifs at hval with h <;> dsimp at hval <;> omega

/-- For every base `b ≥ 3` and every `f : ℕ → ℝ`, `Real.cantorInteriorDigits b hb f` is proper
(every digit after index `0` is `0` or `1`, both strictly below `b - 1`). -/
theorem isProperDigits_cantorInteriorDigits {b : ℕ} [NeZero b] (hb : 3 ≤ b) (f : ℕ → ℝ) :
    IsProperDigits (cantorInteriorDigits b hb f) := fun N ↦ by
  refine ⟨N + 1, by omega, ?_⟩
  simp only [cantorInteriorDigits_succ]
  split_ifs <;> dsimp <;> omega

/-- Proper interior `(0, 1)` diagonal real number associated with `f : ℕ → ℝ` in base `b ≥ 3`. -/
noncomputable def cantorInteriorReal (b : ℕ) [NeZero b] (hb : 3 ≤ b) (f : ℕ → ℝ) : ℝ :=
  ofDigits (cantorInteriorDigits b hb f)

/-- Definitional expansion of `Real.cantorInteriorReal`. -/
theorem cantorInteriorReal_def {b : ℕ} [NeZero b] (hb : 3 ≤ b) (f : ℕ → ℝ) :
    cantorInteriorReal b hb f = ofDigits (cantorInteriorDigits b hb f) :=
  rfl

/-- For every base `b ≥ 3` and every `f : ℕ → ℝ`, `Real.cantorInteriorReal b hb f` lies strictly
inside the open unit interval `(0, 1)`. -/
theorem cantorInteriorReal_mem_Ioo {b : ℕ} [NeZero b] (hb : 3 ≤ b) (f : ℕ → ℝ) :
    cantorInteriorReal b hb f ∈ Set.Ioo (0 : ℝ) 1 := by
  have hb1 : 1 < b := by omega
  have hico : cantorInteriorReal b hb f ∈ Set.Ico (0 : ℝ) 1 :=
    (isProperDigits_cantorInteriorDigits hb f).ofDigits_mem_Ico hb1
  refine ⟨lt_of_le_of_ne hico.1 ?_, hico.2⟩
  intro hzero
  have hd0 : (cantorInteriorDigits b hb f 0 : ℕ) = 0 :=
    ofDigits_eq_zero_iff.mp hzero.symm 0
  simp only [cantorInteriorDigits_zero] at hd0
  split_ifs at hd0

/-- **Interior `(0, 1)` Cantor diagonal theorem**: for every base `b ≥ 3` and every `f : ℕ → ℝ`,
`Real.cantorInteriorReal b hb f` avoids `Set.range f`. -/
theorem cantorInteriorReal_notMem_range {b : ℕ} [NeZero b] (hb : 3 ≤ b) (f : ℕ → ℝ) :
    cantorInteriorReal b hb f ∉ Set.range f := by
  have hb1 : 1 < b := by omega
  rintro ⟨n, hn⟩
  have hmem : cantorInteriorReal b hb f ∈ Set.Ioo (0 : ℝ) 1 :=
    cantorInteriorReal_mem_Ioo hb f
  have hfract : Int.fract (f n) = ofDigits (cantorInteriorDigits b hb f) := by
    rw [hn, Int.fract_eq_self.mpr ⟨hmem.1.le, hmem.2⟩, cantorInteriorReal_def]
  have hdig : digits (Int.fract (f n)) b = cantorInteriorDigits b hb f := by
    rw [hfract]
    exact digits_ofDigits_of_isProperDigits hb1 (isProperDigits_cantorInteriorDigits hb f)
  exact cantorInteriorDigits_ne_digits_fract hb f n (congrFun hdig n).symm

/-- There is no surjection from `ℕ` onto the open unit interval `Set.Ioo (0 : ℝ) 1`. -/
theorem not_surjective_nat_Ioo_zero_one :
    ¬ ∃ f : ℕ → Set.Ioo (0 : ℝ) 1, Function.Surjective f := by
  rintro ⟨f, hf⟩
  let g : ℕ → ℝ := fun n ↦ (f n).val
  have hmem : cantorInteriorReal 3 le_rfl g ∈ Set.Ioo (0 : ℝ) 1 :=
    cantorInteriorReal_mem_Ioo le_rfl g
  obtain ⟨n, hn⟩ := hf ⟨cantorInteriorReal 3 le_rfl g, hmem⟩
  exact cantorInteriorReal_notMem_range le_rfl g ⟨n, congrArg Subtype.val hn⟩

/-- There is no surjection from `ℕ` onto the closed unit interval `Set.Icc (0 : ℝ) 1`. -/
theorem not_surjective_nat_Icc_zero_one :
    ¬ ∃ f : ℕ → Set.Icc (0 : ℝ) 1, Function.Surjective f := by
  rintro ⟨f, hf⟩
  let g : ℕ → ℝ := fun n ↦ (f n).val
  have hmem : cantorShiftReal 3 g ∈ Set.Icc (0 : ℝ) 1 := cantorShiftReal_mem_Icc 3 g
  obtain ⟨n, hn⟩ := hf ⟨cantorShiftReal 3 g, hmem⟩
  exact cantorShiftReal_notMem_range le_rfl g ⟨n, congrArg Subtype.val hn⟩

/-- There is no surjection from `ℕ` onto `ℝ`. -/
theorem not_surjective_nat_real :
    ¬ ∃ f : ℕ → ℝ, Function.Surjective f := by
  rintro ⟨f, hf⟩
  exact cantorShiftReal_notMem_range le_rfl f (hf (cantorShiftReal 3 f))

end CantorInteriorDiagonal

/-! ### Concrete bracketing and diagonalization witnesses -/

section Witnesses

private lemma sqrt_two_decimal_bounds :
    ((1 : ℤ) : ℝ) + (414 : ℕ) / (10 : ℝ) ^ (2 + 1) ≤ Real.sqrt 2 ∧
      Real.sqrt 2 < ((1 : ℤ) : ℝ) + ((414 + 1 : ℕ) : ℝ) / (10 : ℝ) ^ (2 + 1) := by
  constructor
  · rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  · rw [Real.sqrt_lt' (by norm_num)]
    norm_num

/-- First fractional decimal digit of `√2` is `4`. -/
theorem digits_fract_sqrt_two_ten_zero :
    digits (Int.fract (Real.sqrt 2)) 10 0 = 4 := by
  have h := digits_fract_eq_of_bounds_le (b := 10) (k := 0) (n := 2) (z := 1) (m := 414)
    (by omega) (by norm_num) sqrt_two_decimal_bounds.1 sqrt_two_decimal_bounds.2
  simpa using h

/-- Second fractional decimal digit of `√2` is `1`. -/
theorem digits_fract_sqrt_two_ten_one :
    digits (Int.fract (Real.sqrt 2)) 10 1 = 1 := by
  have h := digits_fract_eq_of_bounds_le (b := 10) (k := 1) (n := 2) (z := 1) (m := 414)
    (by omega) (by norm_num) sqrt_two_decimal_bounds.1 sqrt_two_decimal_bounds.2
  simpa using h

/-- Third fractional decimal digit of `√2` is `4`. -/
theorem digits_fract_sqrt_two_ten_two :
    digits (Int.fract (Real.sqrt 2)) 10 2 = 4 := by
  have h := digits_fract_eq_of_bounds_le (b := 10) (k := 2) (n := 2) (z := 1) (m := 414)
    (by omega) (by norm_num) sqrt_two_decimal_bounds.1 sqrt_two_decimal_bounds.2
  simpa using h

/-- The three-digit base-`10` rational truncation of `√2` is `1414 / 1000`. -/
theorem radixTruncRat_ten_sqrt_two_three :
    radixTruncRat 10 (Real.sqrt 2) 3 = 1414 / 1000 := by
  have h := radixTruncRat_eq_of_bounds (b := 10) (n := 2) (z := 1) (m := 414)
    (by norm_num) sqrt_two_decimal_bounds.1 sqrt_two_decimal_bounds.2
  rw [h]
  norm_num

/-- Explicit closed-form evaluation of `Real.cantorShiftReal` on the constant zero sequence:
in every base `b > 1`, shifting all `0`s gives the constant `1` digit sequence with value
`1 / (b - 1)`. -/
theorem cantorShiftReal_const_zero {b : ℕ} [NeZero b] (hb : 1 < b) :
    cantorShiftReal b (fun _ ↦ (0 : ℝ)) = ((b : ℝ) - 1)⁻¹ := by
  have hper : Function.Periodic (cantorShiftDigits b (fun _ ↦ (0 : ℝ))) 1 := fun n ↦ by
    simp [cantorShiftDigits_apply]
  have heq := ofDigits_eq_div_of_periodic hb Nat.zero_lt_one hper
  rw [cantorShiftReal_def, heq, Finset.sum_range_one]
  simp only [cantorShiftDigits_apply, Int.fract_zero, digits_zero, val_cantorShiftDigit_zero hb,
    Nat.cast_one, Nat.sub_self, pow_zero, mul_one, pow_one, one_div]

end Witnesses

end Real
