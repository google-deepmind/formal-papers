module

public import PaperLib.NumberTheory.ArithmeticFunction.NormalOrder
public import PaperLib.NumberTheory.QuadraticForm.BinaryRepresentation.DivisorSum
public import Mathlib.NumberTheory.SumTwoSquares

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Sums of Two Squares: Representation Counts, Gauss Circle Bound, and Relative Density

Foundational arithmetic, analytic, and relative-density infrastructure for integers representable
as sums of two squares in `namespace Nat`:

1. **Predicate, counting functions, and canonical enumeration**: `Nat.IsSumTwoSq`,
   `Nat.sumTwoSqSet`, `Nat.sumTwoSqCount`, `Nat.sumTwoSqCountZero`, and `Nat.sumTwoSqEnum`,
   with the prime-factorization criterion and gap bound `s_{j + 1} - s_j ≤ 2 ⌊√s_j⌋ + 1`.
2. **Representation count `r₂`, prime-$1$-mod-$4$ counter `ω₁`, and multiplicity factor**:
   `Nat.r2`, `Nat.r2Quarter`, `Nat.omegaOne`, and `Nat.r2Factor`, with Jacobi's product formula
   `r₂(n) = 4 ∏_{p ∣ n, p ≡ 1 (4)} (v_p(n) + 1)` and coprime multiplicativity of `r₂ / 4`.
3. **Elementary Gauss circle theorem and summation corollaries**: the $O(\sqrt{x})$ lattice-point
   error bound `|∑_{n ≤ x} r₂(n) - π x| ≤ π (√2 √x + 1/2)` via unit-square tiling in `ℂ` and
   `Complex.volume_closedBall`, yielding linear, logarithmic, and Dirichlet-tail bounds.
4. **Second moment of `r₂`**: `∑_{1 ≤ n ≤ x} r₂(n)^2 ≤ C x log x` for `x ≥ 2`, via the pointwise
   divisor-convolution inequality `a(n)^2 ≤ (a * a)(n)` for `a = r₂ / 4`.
5. **Relative density on `Set ℕ`**: `Nat.HasZeroDensityIn`, `Nat.HasFullDensityIn`, closure
   properties, non-vacuity witnesses, countable diagonalization, and a dyadic block criterion.

## Main declarations

- `Nat.IsSumTwoSq`, `Nat.sumTwoSqSet`, `Nat.sumTwoSqCount`, `Nat.sumTwoSqCountZero`,
  `Nat.sumTwoSqEnum`, `Nat.isSumTwoSq_iff_factorization`, `Nat.infinite_sumTwoSqSet`,
  `Nat.sumTwoSqEnum_gap_le`.
- `Nat.r2`, `Nat.r2Quarter`, `Nat.omegaOne`, `Nat.r2Factor`, `Nat.r2_eq_card_int_sq_add_sq`,
  `Nat.r2_eq_ncard_int_sq_add_sq`, `Nat.r2_pos_iff`, `Nat.r2_eq_zero_iff`,
  `Nat.r2_eq_four_mul_prod_primeFactors`, `Nat.four_mul_r2Quarter`,
  `Nat.r2Quarter_mul_of_coprime`, `Nat.r2Quarter_prime_pow`, `Nat.r2Factor_eq_prod`,
  `Nat.one_le_r2Factor_of_isSumTwoSq`.
- `Nat.abs_sum_r2_sub_pi_mul_le`, `Nat.exists_abs_sum_r2_sub_pi_mul_le`,
  `Nat.exists_sum_r2_le`, `Nat.exists_sum_r2_div_le`, `Nat.summable_r2_div_rpow`,
  `Nat.exists_tsum_r2_div_rpow_tail_le`.
- `Nat.r2Quarter_sq_le_sum_divisors`, `Nat.exists_sum_r2_sq_le`.
- `Nat.HasZeroDensityIn`, `Nat.HasFullDensityIn`, `Nat.hasFullDensityIn_iff_tendsto_one`,
  `Nat.exists_hasZeroDensityIn_of_countable`, `Nat.exists_hasFullDensityIn_of_countable`,
  `Nat.hasZeroDensityIn_of_dyadic`.

## References

* Jonathan P. Keating, Henrik Ueberschaer, *Multifractal eigenfunctions for a singular quantum
  billiard*, arXiv:2103.13448 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Finset MeasureTheory
open scoped ArithmeticFunction.zeta ArithmeticFunction.omega Topology

namespace Nat

/-! ### Section 1: Sum-of-two-squares predicate, counting functions, and enumeration -/

section SumTwoSq

/-- A natural number `n` is a sum of two squares if `n = x ^ 2 + y ^ 2` for some `x, y : ℕ`. -/
def IsSumTwoSq (n : ℕ) : Prop := ∃ x y : ℕ, n = x ^ 2 + y ^ 2

lemma isSumTwoSq_def (n : ℕ) : IsSumTwoSq n = (∃ x y : ℕ, n = x ^ 2 + y ^ 2) := rfl
lemma isSumTwoSq_iff {n : ℕ} : IsSumTwoSq n ↔ ∃ x y : ℕ, n = x ^ 2 + y ^ 2 := Iff.rfl

/-- Computable decidability of `Nat.IsSumTwoSq` via bounded search `x, y ≤ n`. -/
instance instDecidableIsSumTwoSq (n : ℕ) : Decidable (IsSumTwoSq n) :=
  decidable_of_iff (∃ x ∈ range (n + 1), ∃ y ∈ range (n + 1), n = x ^ 2 + y ^ 2)
    ⟨fun ⟨x, _, y, _, h⟩ ↦ ⟨x, y, h⟩, fun ⟨x, y, h⟩ ↦
      ⟨x, mem_range.mpr (by nlinarith), y, mem_range.mpr (by nlinarith), h⟩⟩

/-- A natural number `n` is a sum of two squares iff every prime factor `p ≡ 3 (mod 4)` of `n`
occurs with even exponent in `n.factorization`. -/
theorem isSumTwoSq_iff_factorization {n : ℕ} :
    IsSumTwoSq n ↔ ∀ p ∈ n.primeFactors, p % 4 = 3 → Even (n.factorization p) := by
  rw [isSumTwoSq_iff, Nat.eq_sq_add_sq_iff]
  refine forall₂_congr fun p hp ↦ imp_congr_right fun _ ↦ ?_
  rw [Nat.factorization_def n (Nat.prime_of_mem_primeFactors hp), padicValNat_def]

@[simp] lemma isSumTwoSq_zero : IsSumTwoSq 0 := ⟨0, 0, rfl⟩
@[simp] lemma isSumTwoSq_one : IsSumTwoSq 1 := ⟨1, 0, rfl⟩
@[simp] lemma isSumTwoSq_two : IsSumTwoSq 2 := ⟨1, 1, rfl⟩
@[simp] lemma isSumTwoSq_sq (x : ℕ) : IsSumTwoSq (x ^ 2) := ⟨x, 0, by ring⟩
@[simp] lemma not_isSumTwoSq_three : ¬ IsSumTwoSq 3 := by decide
/-- Sums of two natural squares are closed under multiplication. -/
theorem isSumTwoSq_mul {m n : ℕ} (hm : IsSumTwoSq m) (hn : IsSumTwoSq n) : IsSumTwoSq (m * n) := by
  rcases hm with ⟨x, y, hxy⟩; rcases hn with ⟨u, v, huv⟩; exact Nat.sq_add_sq_mul hxy huv
/-- Non-vacuity witness: there exists a natural number that is a sum of two squares. -/
theorem exists_isSumTwoSq : ∃ n : ℕ, IsSumTwoSq n := ⟨5, 1, 2, by norm_num⟩
/-- Non-tautology witness: there exists a natural number that is not a sum of two squares. -/
theorem exists_not_isSumTwoSq : ∃ n : ℕ, ¬ IsSumTwoSq n := ⟨3, not_isSumTwoSq_three⟩
/-- The set of natural numbers representable as a sum of two squares. -/
def sumTwoSqSet : Set ℕ := {n | IsSumTwoSq n}
lemma sumTwoSqSet_def : sumTwoSqSet = {n | IsSumTwoSq n} := rfl
@[simp, grind =] lemma mem_sumTwoSqSet {n : ℕ} : n ∈ sumTwoSqSet ↔ IsSumTwoSq n := Iff.rfl
/-- There are infinitely many natural numbers representable as sums of two squares. -/
theorem infinite_sumTwoSqSet : sumTwoSqSet.Infinite :=
  Set.infinite_of_injective_forall_mem (Nat.pow_left_injective two_ne_zero) isSumTwoSq_sq
/-- Counting function `B(x) = #{1 ≤ n ≤ ⌊x⌋ : IsSumTwoSq n}` of positive sums of two squares. -/
noncomputable def sumTwoSqCount (x : ℝ) : ℕ := ((Icc 1 ⌊x⌋₊).filter IsSumTwoSq).card
lemma sumTwoSqCount_def (x : ℝ) : sumTwoSqCount x = ((Icc 1 ⌊x⌋₊).filter IsSumTwoSq).card := rfl
/-- `Nat.sumTwoSqCount` is monotone in `x : ℝ`. -/
theorem sumTwoSqCount_mono : Monotone sumTwoSqCount := fun _ _ hxy ↦
  card_le_card (filter_subset_filter _ (Icc_subset_Icc_right (Nat.floor_mono hxy)))
/-- For `x < 1`, there are no positive sums of two squares up to `x`. -/
theorem sumTwoSqCount_of_lt_one {x : ℝ} (hx : x < 1) : sumTwoSqCount x = 0 := by
  simp [sumTwoSqCount_def, Nat.floor_eq_zero.mpr hx]
/-- Zero-inclusive counting function `B₀(x) = #{0 ≤ n ≤ ⌊x⌋ : IsSumTwoSq n}`. -/
noncomputable def sumTwoSqCountZero (x : ℝ) : ℕ := ((Icc 0 ⌊x⌋₊).filter IsSumTwoSq).card
lemma sumTwoSqCountZero_def (x : ℝ) :
    sumTwoSqCountZero x = ((Icc 0 ⌊x⌋₊).filter IsSumTwoSq).card := rfl
/-- `sumTwoSqCountZero x` exceeds `sumTwoSqCount x` by `1` for every `x : ℝ`. -/
theorem sumTwoSqCountZero_eq_sumTwoSqCount_add_one (x : ℝ) :
    sumTwoSqCountZero x = sumTwoSqCount x + 1 := by
  rw [sumTwoSqCountZero_def, sumTwoSqCount_def,
    show Icc 0 ⌊x⌋₊ = insert 0 (Icc 1 ⌊x⌋₊) by ext n; simp only [mem_Icc, mem_insert]; omega,
    filter_insert, ite_eq_left isSumTwoSq_zero, card_insert_of_notMem (by simp)]
/-- The strictly increasing enumeration `s₀ < s₁ < s₂ < …` of all sums of two squares. -/
noncomputable def sumTwoSqEnum : ℕ → ℕ := Nat.nth IsSumTwoSq
lemma sumTwoSqEnum_def : sumTwoSqEnum = Nat.nth IsSumTwoSq := rfl
/-- `Nat.sumTwoSqEnum` is strictly increasing. -/
theorem sumTwoSqEnum_strictMono : StrictMono sumTwoSqEnum := Nat.nth_strictMono infinite_sumTwoSqSet
/-- Every value `Nat.sumTwoSqEnum j` is a sum of two squares. -/
theorem isSumTwoSq_sumTwoSqEnum (j : ℕ) : IsSumTwoSq (sumTwoSqEnum j) :=
  Nat.nth_mem_of_infinite infinite_sumTwoSqSet j
@[simp, grind =] lemma sumTwoSqEnum_zero : sumTwoSqEnum 0 = 0 :=
  Nat.nth_zero_of_zero isSumTwoSq_zero
@[simp, grind =] lemma sumTwoSqEnum_one : sumTwoSqEnum 1 = 1 := by
  have hc : Nat.count IsSumTwoSq 1 = 1 := by rw [Nat.count_eq_card_filter_range]; decide
  simpa [sumTwoSqEnum_def, hc] using Nat.nth_count isSumTwoSq_one
@[simp, grind =] lemma sumTwoSqEnum_two : sumTwoSqEnum 2 = 2 := by
  have hc : Nat.count IsSumTwoSq 2 = 2 := by rw [Nat.count_eq_card_filter_range]; decide
  simpa [sumTwoSqEnum_def, hc] using Nat.nth_count isSumTwoSq_two
@[simp, grind =] lemma sumTwoSqEnum_three : sumTwoSqEnum 3 = 4 := by
  have h4 : IsSumTwoSq 4 := ⟨2, 0, by norm_num⟩
  have hc : Nat.count IsSumTwoSq 4 = 3 := by rw [Nat.count_eq_card_filter_range]; decide
  simpa [sumTwoSqEnum_def, hc] using Nat.nth_count h4
@[simp, grind =] lemma sumTwoSqEnum_four : sumTwoSqEnum 4 = 5 := by
  have h5 : IsSumTwoSq 5 := ⟨1, 2, by norm_num⟩
  have hc : Nat.count IsSumTwoSq 5 = 4 := by rw [Nat.count_eq_card_filter_range]; decide
  simpa [sumTwoSqEnum_def, hc] using Nat.nth_count h5
/-- `Nat.sumTwoSqEnum` surjects onto all natural numbers that are sums of two squares. -/
theorem sumTwoSqEnum_surj : ∀ n, IsSumTwoSq n → ∃ j, sumTwoSqEnum j = n :=
  fun n hn ↦ ⟨Nat.count IsSumTwoSq n, Nat.nth_count hn⟩
/-- Consecutive sums of two squares satisfy `s_{j + 1} - s_j ≤ 2 ⌊√s_j⌋ + 1`. -/
theorem sumTwoSqEnum_gap_le (j : ℕ) :
    sumTwoSqEnum (j + 1) - sumTwoSqEnum j ≤ 2 * Nat.sqrt (sumTwoSqEnum j) + 1 := by
  set n := sumTwoSqEnum j; set k := Nat.sqrt n
  have hle : k ^ 2 ≤ n := by simpa [sq] using Nat.sqrt_le n
  have hlt : n < (k + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt n
  have hnext : sumTwoSqEnum (j + 1) ≤ (k + 1) ^ 2 :=
    (Nat.nth_add_one_le_iff infinite_sumTwoSqSet (isSumTwoSq_sq (k + 1))).mpr hlt
  have hsq : (k + 1) ^ 2 = k ^ 2 + (2 * k + 1) := by ring
  omega

end SumTwoSq

/-! ### Section 2: Representation count `r₂`, `r2Quarter`, `omegaOne`, and `r2Factor` -/

section ReprCount

private abbrev sumSqForm : TauCeti.BinaryQuadraticForm ℤ := ⟨1, 0, 1⟩
private lemma sumSqForm_a_pos : 0 < sumSqForm.a := by decide
private lemma sumSqForm_discrim_neg : sumSqForm.discrim < 0 := by
  norm_num [sumSqForm, TauCeti.BinaryQuadraticForm.discrim_def, _root_.discrim]
private lemma sumSqForm_eval (x y : ℤ) : sumSqForm.eval x y = x ^ 2 + y ^ 2 := by
  simp [sumSqForm, TauCeti.BinaryQuadraticForm.eval_def]
/-- The number `r₂(n)` of ordered integer representations `n = a ^ 2 + b ^ 2` with `a, b ∈ ℤ`. -/
def r2 (n : ℕ) : ℕ := (⟨1, 0, 1⟩ : TauCeti.BinaryQuadraticForm ℤ).reprCount n
lemma r2_def (n : ℕ) : r2 n = (⟨1, 0, 1⟩ : TauCeti.BinaryQuadraticForm ℤ).reprCount n := rfl
@[simp, grind =] lemma r2_zero : r2 0 = 1 := TauCeti.BinaryQuadraticForm.reprCount_zero_right _
@[simp, grind =] lemma r2_one : r2 1 = 4 := by
  have h := TauCeti.BinaryQuadraticForm.reprCount_mk_one_zero_one (n := 1) le_rfl
  rw [Nat.divisors_one, sum_singleton, Nat.cast_one, TauCeti.kroneckerSym_one_right, mul_one] at h
  rw [r2_def]; omega
@[simp, grind =] lemma r2_three : r2 3 = 0 :=
  TauCeti.BinaryQuadraticForm.reprCount_mk_one_zero_one_five_and_three.2
@[simp, grind =] lemma r2_five : r2 5 = 8 :=
  TauCeti.BinaryQuadraticForm.reprCount_mk_one_zero_one_five_and_three.1
/-- Explicit finite-box characterization of `r₂(n)` over `[-n, n]²`. -/
theorem r2_eq_card_int_sq_add_sq (n : ℕ) :
    r2 n = ((Icc (-(n : ℤ)) (n : ℤ) ×ˢ Icc (-(n : ℤ)) (n : ℤ)).filter
      (fun p ↦ p.1 ^ 2 + p.2 ^ 2 = (n : ℤ))).card := by
  rw [r2_def, TauCeti.BinaryQuadraticForm.reprCount_def]; congr 1; ext ⟨a, b⟩
  simp only [TauCeti.BinaryQuadraticForm.mem_reprShell,
    TauCeti.BinaryQuadraticForm.mem_searchBox, TauCeti.BinaryQuadraticForm.reprBound_mk,
    mem_filter, mem_product, mem_Icc, abs_le]
  rw [sumSqForm_eval]; norm_num

/-- Set-cardinality characterization `r₂(n) = #{(a, b) ∈ ℤ × ℤ : a ^ 2 + b ^ 2 = n}`. -/
theorem r2_eq_ncard_int_sq_add_sq (n : ℕ) :
    r2 n = {p : ℤ × ℤ | p.1 ^ 2 + p.2 ^ 2 = (n : ℤ)}.ncard := by
  have hcoe : ((sumSqForm.reprShell n : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) =
      {p : ℤ × ℤ | p.1 ^ 2 + p.2 ^ 2 = (n : ℤ)} := by
    ext ⟨a, b⟩
    rw [mem_coe, TauCeti.BinaryQuadraticForm.mem_reprShell_iff_of_posDef
      sumSqForm_a_pos sumSqForm_discrim_neg, sumSqForm_eval]
    rfl
  rw [r2_def, TauCeti.BinaryQuadraticForm.reprCount_def, ← Set.ncard_coe_finset, hcoe]
/-- A natural number has `0 < r₂(n)` if and only if it is a sum of two squares. -/
theorem r2_pos_iff {n : ℕ} : 0 < r2 n ↔ IsSumTwoSq n := by
  rw [r2_def, TauCeti.BinaryQuadraticForm.reprCount_pos_iff_of_posDef
    sumSqForm_a_pos sumSqForm_discrim_neg, isSumTwoSq_iff]
  constructor
  · rintro ⟨a, b, hab⟩; rw [sumSqForm_eval] at hab
    refine ⟨a.natAbs, b.natAbs, ?_⟩; zify; simpa only [sq_abs] using hab.symm
  · rintro ⟨x, y, rfl⟩; exact ⟨(x : ℤ), (y : ℤ), by rw [sumSqForm_eval]; push_cast; rfl⟩
/-- A natural number has `r₂(n) = 0` if and only if it is not a sum of two squares. -/
theorem r2_eq_zero_iff {n : ℕ} : r2 n = 0 ↔ ¬ IsSumTwoSq n := by
  rw [← r2_pos_iff, Nat.pos_iff_ne_zero, not_not]
/-- Quarter representation count `a(n) = r₂(n) / 4` (multiplicative on positive integers). -/
def r2Quarter (n : ℕ) : ℕ := r2 n / 4
lemma r2Quarter_def (n : ℕ) : r2Quarter n = r2 n / 4 := rfl
@[simp, grind =] lemma r2Quarter_zero : r2Quarter 0 = 0 := by simp [r2Quarter_def]
@[simp, grind =] lemma r2Quarter_one : r2Quarter 1 = 1 := by simp [r2Quarter_def]
/-- For every positive natural number `n`, `4 * r2Quarter n = r2 n`. -/
theorem four_mul_r2Quarter {n : ℕ} (hn : n ≠ 0) : 4 * r2Quarter n = r2 n := by
  have h := TauCeti.BinaryQuadraticForm.reprCount_mk_one_zero_one (Nat.one_le_iff_ne_zero.mpr hn)
  rw [r2Quarter_def, r2_def]; omega
private lemma r2Quarter_cast_eq_sum_divisors {n : ℕ} (hn : n ≠ 0) :
    (r2Quarter n : ℤ) = ∑ d ∈ n.divisors, TauCeti.kroneckerSym (-4) d := by
  have h := TauCeti.BinaryQuadraticForm.reprCount_mk_one_zero_one (Nat.one_le_iff_ne_zero.mpr hn)
  have h4 := four_mul_r2Quarter hn; rw [r2_def] at h4; omega
private def kroneckerNegFourArith : ArithmeticFunction ℤ where
  toFun n := TauCeti.kroneckerSym (-4) n
  map_zero' := by simp [TauCeti.kroneckerSym_zero_right]
private lemma isMultiplicative_kroneckerNegFour_mul_zeta :
    (kroneckerNegFourArith * (ζ : ArithmeticFunction ℤ)).IsMultiplicative := by
  have hmul : kroneckerNegFourArith.IsMultiplicative :=
    ⟨by simp [kroneckerNegFourArith], fun {_ _} _ ↦ by
      simp [kroneckerNegFourArith, Nat.cast_mul,
        TauCeti.kroneckerSym_mul_right_of_ne_neg_one (by decide : (-4 : ℤ) ≠ -1)]⟩
  exact hmul.mul ArithmeticFunction.isMultiplicative_zeta.natCast
/-- Coprime multiplicativity of `r2Quarter` on positive integers. -/
theorem r2Quarter_mul_of_coprime {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hcop : m.Coprime n) :
    r2Quarter (m * n) = r2Quarter m * r2Quarter n := by
  have hF (k : ℕ) : (kroneckerNegFourArith * (ζ : ArithmeticFunction ℤ)) k =
      ∑ d ∈ k.divisors, TauCeti.kroneckerSym (-4) d := by
    rw [ArithmeticFunction.coe_mul_zeta_apply]; rfl
  have hZ : (r2Quarter (m * n) : ℤ) = (r2Quarter m : ℤ) * (r2Quarter n : ℤ) := by
    rw [r2Quarter_cast_eq_sum_divisors (mul_ne_zero hm hn),
      r2Quarter_cast_eq_sum_divisors hm, r2Quarter_cast_eq_sum_divisors hn, ← hF, ← hF, ← hF]
    exact isMultiplicative_kroneckerNegFour_mul_zeta.map_mul_of_coprime hcop
  exact_mod_cast hZ
private lemma kroneckerSym_neg_four_prime {p : ℕ} (hp : p.Prime) :
    TauCeti.kroneckerSym (-4) p = if p = 2 then 0 else if p % 4 = 1 then 1 else -1 := by
  by_cases hp2 : p = 2
  · subst hp2; rw [ite_eq_left rfl, Nat.cast_ofNat, TauCeti.kroneckerSym_two_right,
      ZMod.χ₈_int_eq_if_mod_eight]; decide
  · rw [ite_eq_right hp2]
    have hodd : Odd p := hp.odd_of_ne_two hp2
    have hcop2 : Int.gcd 2 p = 1 := by
      rw [show (2 : ℤ) = (2 : ℕ) by rfl, Int.gcd_natCast_natCast]
      exact Nat.prime_two.coprime_iff_not_dvd.mpr fun hd ↦
        hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd).symm
    have h2sq : jacobiSym (2 ^ 2) p = 1 := by
      rw [jacobiSym.pow_left]
      have hne : jacobiSym 2 p ≠ 0 := fun h0 ↦ (jacobiSym.eq_zero_iff.mp h0).2 hcop2
      rcases jacobiSym.trichotomy 2 p with h | h | h
      · exact absurd h hne
      · simp [h]
      · simp [h]
    rw [TauCeti.kroneckerSym_eq_jacobiSym (-4) hodd, show (-4 : ℤ) = (-1) * 2 ^ 2 by norm_num,
      jacobiSym.mul_left, jacobiSym.at_neg_one hodd, h2sq, mul_one]
    have hmod : p % 4 = 1 ∨ p % 4 = 3 := by have := Nat.odd_iff.mp hodd; omega
    rcases hmod with h1 | h3
    · rw [ite_eq_left h1, ZMod.χ₄_nat_one_mod_four h1]
    · rw [ite_eq_right (by omega), ZMod.χ₄_nat_three_mod_four h3]
private lemma sum_neg_one_pow_range (k : ℕ) :
    ∑ i ∈ range (k + 1), (-1 : ℤ) ^ i = if Even k then 1 else 0 := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih]
    by_cases hm : Even m
    · have hne : ¬ Even (m + 1) := by rwa [Nat.even_add_one, not_not]
      rw [ite_eq_left hm, ite_eq_right hne, Odd.neg_one_pow (Nat.not_even_iff_odd.mp hne)]; norm_num
    · have hev : Even (m + 1) := Nat.even_add_one.mpr hm
      rw [ite_eq_right hm, ite_eq_left hev, Even.neg_one_pow hev, zero_add]
/-- Exact prime-power evaluation of `r2Quarter (p ^ k)` for every prime `p` and exponent `k`. -/
theorem r2Quarter_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    r2Quarter (p ^ k) =
      if p = 2 then 1 else if p % 4 = 1 then k + 1 else if Even k then 1 else 0 := by
  have hcast : (r2Quarter (p ^ k) : ℤ) =
      ∑ i ∈ range (k + 1), TauCeti.kroneckerSym (-4) p ^ i := by
    rw [r2Quarter_cast_eq_sum_divisors (pow_ne_zero k hp.ne_zero), Nat.sum_divisors_prime_pow hp]
    exact sum_congr rfl fun i _ ↦ by rw [Nat.cast_pow, TauCeti.kroneckerSym_pow_right]
  rw [kroneckerSym_neg_four_prime hp] at hcast
  by_cases hp2 : p = 2
  · rw [ite_eq_left hp2] at hcast ⊢
    have hsum0 : ∑ i ∈ range (k + 1), (0 : ℤ) ^ i = 1 := by
      rw [sum_eq_single 0 (fun _ _ hi ↦ zero_pow hi)
        (fun h ↦ absurd (mem_range.mpr (Nat.succ_pos k)) h), pow_zero]
    rw [hsum0] at hcast; exact_mod_cast hcast
  · rw [ite_eq_right hp2] at hcast ⊢
    by_cases hp1 : p % 4 = 1
    · rw [ite_eq_left hp1] at hcast ⊢
      simp only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] at hcast
      exact_mod_cast hcast
    · rw [ite_eq_right hp1, sum_neg_one_pow_range] at hcast
      rw [ite_eq_right hp1]; split_ifs at hcast ⊢ <;> exact_mod_cast hcast
@[simp, grind =] lemma r2Quarter_two_pow (k : ℕ) : r2Quarter (2 ^ k) = 1 := by
  simp [r2Quarter_prime_pow Nat.prime_two k]
/-- At powers of a prime `p ≡ 1 (mod 4)`, `r2Quarter (p ^ k) = k + 1`. -/
theorem r2Quarter_prime_pow_of_mod_four_eq_one {p : ℕ} (hp : p.Prime) (hp1 : p % 4 = 1) (k : ℕ) :
    r2Quarter (p ^ k) = k + 1 := by
  rw [r2Quarter_prime_pow hp k, ite_eq_right (by omega), ite_eq_left hp1]
/-- At powers of a prime `p ≡ 3 (mod 4)`, `r2Quarter (p ^ k)` is `1` for even `k` and `0` for
odd `k`. -/
theorem r2Quarter_prime_pow_of_mod_four_eq_three {p : ℕ} (hp : p.Prime) (hp3 : p % 4 = 3)
    (k : ℕ) : r2Quarter (p ^ k) = if Even k then 1 else 0 := by
  rw [r2Quarter_prime_pow hp k, ite_eq_right (by omega), ite_eq_right (by omega)]
/-- **Jacobi's Euler-type product formula for `r₂`**: for every positive sum of two squares `n`,
`r₂(n) = 4 * ∏ p ∈ n.primeFactors with p % 4 = 1, (n.factorization p + 1)`. -/
theorem r2_eq_four_mul_prod_primeFactors {n : ℕ} (hn : n ≠ 0) (h : IsSumTwoSq n) :
    r2 n = 4 * ∏ p ∈ n.primeFactors with p % 4 = 1, (n.factorization p + 1) := by
  rw [← four_mul_r2Quarter hn]; congr 1
  have hmul : r2Quarter n = n.factorization.prod fun p k ↦ r2Quarter (p ^ k) :=
    Nat.multiplicative_factorization r2Quarter
      (fun a b hcop ↦ by
        rcases eq_or_ne a 0 with rfl | ha; · simp
        rcases eq_or_ne b 0 with rfl | hb; · simp
        exact r2Quarter_mul_of_coprime ha hb hcop)
      r2Quarter_one hn
  rw [hmul, Finsupp.prod, Nat.support_factorization, ← prod_filter_mul_prod_filter_not
    n.primeFactors (fun p ↦ p % 4 = 1)]
  have hother : ∏ p ∈ n.primeFactors with ¬ p % 4 = 1, r2Quarter (p ^ n.factorization p) = 1 := by
    refine prod_eq_one fun p hp ↦ ?_
    rcases mem_filter.mp hp with ⟨hp_mem, hp_ne1⟩
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    rw [r2Quarter_prime_pow hpr]
    by_cases hp2 : p = 2
    · rw [ite_eq_left hp2]
    · rw [ite_eq_right hp2, ite_eq_right hp_ne1]
      have hp3 : p % 4 = 3 := by have := Nat.odd_iff.mp (hpr.odd_of_ne_two hp2); omega
      rw [ite_eq_left (isSumTwoSq_iff_factorization.mp h p hp_mem hp3)]
  rw [hother, mul_one]
  refine prod_congr rfl fun p hp ↦ ?_
  rcases mem_filter.mp hp with ⟨hp_mem, hp1⟩
  exact r2Quarter_prime_pow_of_mod_four_eq_one (Nat.prime_of_mem_primeFactors hp_mem) hp1 _

/-- The number `ω₁(n)` of distinct prime factors of `n` congruent to `1` modulo `4`. -/
noncomputable def omegaOne (n : ℕ) : ℕ :=
  ArithmeticFunction.cardDistinctFactorsIn {p : ℕ | p % 4 = 1} n
lemma omegaOne_def (n : ℕ) :
    omegaOne n = ArithmeticFunction.cardDistinctFactorsIn {p : ℕ | p % 4 = 1} n := rfl
@[simp, grind =] lemma omegaOne_zero : omegaOne 0 = 0 :=
  ArithmeticFunction.cardDistinctFactorsIn_apply_zero _
@[simp, grind =] lemma omegaOne_one : omegaOne 1 = 0 :=
  ArithmeticFunction.cardDistinctFactorsIn_apply_one _
/-- Express `omegaOne n` as the cardinality of `{p ∈ n.primeFactors | p % 4 = 1}`. -/
theorem omegaOne_eq_card_filter (n : ℕ) :
    omegaOne n = (n.primeFactors.filter (fun p ↦ p % 4 = 1)).card :=
  ArithmeticFunction.cardDistinctFactorsIn_eq_card_filter {p : ℕ | p % 4 = 1} n
/-- Evaluation of `omegaOne` at a prime `p`. -/
theorem omegaOne_prime {p : ℕ} (hp : p.Prime) : omegaOne p = if p % 4 = 1 then 1 else 0 := by
  rw [omegaOne_def, ArithmeticFunction.cardDistinctFactorsIn_apply_prime hp, Set.indicator_apply]
  simp
/-- Evaluation of `omegaOne` at a positive prime power `p ^ k`. -/
theorem omegaOne_prime_pow {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) :
    omegaOne (p ^ k) = if p % 4 = 1 then 1 else 0 := by
  rw [omegaOne_def, ArithmeticFunction.cardDistinctFactorsIn_apply_prime_pow hp hk,
    Set.indicator_apply]
  simp
/-- Coprime additivity of `omegaOne`. -/
theorem omegaOne_mul_of_coprime {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hmn : m.Coprime n) :
    omegaOne (m * n) = omegaOne m + omegaOne n :=
  ArithmeticFunction.cardDistinctFactorsIn_mul_of_coprime _ hm hn hmn
/-- Upper bound `omegaOne n ≤ ω(n)`. -/
theorem omegaOne_le_cardDistinctFactors (n : ℕ) : omegaOne n ≤ ω n :=
  ArithmeticFunction.cardDistinctFactorsIn_le_cardDistinctFactors _ n
/-- The squareful multiplicity factor `r₂(n) / (4 · 2^{ω₁(n)})`. -/
noncomputable def r2Factor (n : ℕ) : ℝ := (r2 n : ℝ) / (4 * (2 : ℝ) ^ omegaOne n)
lemma r2Factor_def (n : ℕ) : r2Factor n = (r2 n : ℝ) / (4 * (2 : ℝ) ^ omegaOne n) := rfl
/-- Product representation `r2Factor n = ∏_{p ∣ n, p ≡ 1 (4)} ((v_p(n) + 1) / 2)` for every
positive sum of two squares `n`. -/
theorem r2Factor_eq_prod {n : ℕ} (hn : n ≠ 0) (h : IsSumTwoSq n) :
    r2Factor n = ∏ p ∈ n.primeFactors with p % 4 = 1, ((n.factorization p + 1 : ℝ) / 2) := by
  rw [r2Factor_def, r2_eq_four_mul_prod_primeFactors hn h, omegaOne_eq_card_filter]
  push_cast
  rw [mul_div_mul_left _ _ (by norm_num : (4 : ℝ) ≠ 0), prod_div_distrib, prod_const]
/-- For every positive sum of two squares `n`, `1 ≤ r2Factor n`. -/
theorem one_le_r2Factor_of_isSumTwoSq {n : ℕ} (hn : n ≠ 0) (h : IsSumTwoSq n) :
    1 ≤ r2Factor n := by
  rw [r2Factor_eq_prod hn h]
  refine Finset.one_le_prod₀ fun p hp ↦ ?_
  have hmem : p ∈ n.primeFactors := (mem_filter.mp hp).1
  have hpos : 1 ≤ n.factorization p :=
    (Nat.Prime.dvd_iff_one_le_factorization (Nat.prime_of_mem_primeFactors hmem) hn).mp
      (Nat.dvd_of_mem_primeFactors hmem)
  have hposR : (1 : ℝ) ≤ (n.factorization p : ℝ) := by exact_mod_cast hpos
  linarith
/-- Factorization identity `(r₂(n) : ℝ) = 4 * 2^{ω₁(n)} * r2Factor n` for all `n : ℕ`. -/
theorem r2_eq_four_mul_two_pow_omegaOne_mul_r2Factor (n : ℕ) :
    (r2 n : ℝ) = 4 * (2 : ℝ) ^ omegaOne n * r2Factor n := by
  rw [r2Factor_def, mul_div_cancel₀ _ (by positivity)]

end ReprCount

/-! ### Section 3: Elementary Gauss Circle Theorem and Summation Corollaries -/

section GaussCircle

private lemma sum_r2_eq_card_lattice_disk {x : ℝ} (hx : 0 ≤ x) :
    ∃ S : Finset (ℤ × ℤ), (∑ n ∈ Icc 0 ⌊x⌋₊, r2 n) = S.card ∧
      ∀ p : ℤ × ℤ, p ∈ S ↔ ‖(p.1 : ℂ) + (p.2 : ℂ) * Complex.I‖ ≤ Real.sqrt x := by
  let S : Finset (ℤ × ℤ) := (Icc 0 ⌊x⌋₊).biUnion fun n ↦ sumSqForm.reprShell n
  refine ⟨S, ?_, ?_⟩
  · have hdisj : ((Icc 0 ⌊x⌋₊ : Set ℕ).PairwiseDisjoint fun n ↦ sumSqForm.reprShell n) := by
      intro m _ n _ hmn
      change Disjoint (sumSqForm.reprShell m) (sumSqForm.reprShell n)
      rw [disjoint_left]; intro v hvm hvn
      have hm := (TauCeti.BinaryQuadraticForm.mem_reprShell_iff_of_posDef
        sumSqForm_a_pos sumSqForm_discrim_neg).mp hvm
      have hn := (TauCeti.BinaryQuadraticForm.mem_reprShell_iff_of_posDef
        sumSqForm_a_pos sumSqForm_discrim_neg).mp hvn
      exact hmn (Int.ofNat.inj (hm.symm.trans hn))
    rw [card_biUnion hdisj]
    exact sum_congr rfl fun n _ ↦ by rw [r2_def, TauCeti.BinaryQuadraticForm.reprCount_def]
  · intro ⟨a, b⟩
    have hnorm : ‖(a : ℂ) + (b : ℂ) * Complex.I‖ ^ 2 = (a : ℝ) ^ 2 + (b : ℝ) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
    rw [← sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg x), hnorm, Real.sq_sqrt hx]
    simp only [S, mem_biUnion, mem_Icc, zero_le, true_and,
      TauCeti.BinaryQuadraticForm.mem_reprShell_iff_of_posDef
        sumSqForm_a_pos sumSqForm_discrim_neg, sumSqForm_eval]
    constructor
    · rintro ⟨n, hn, hab⟩
      have habR : (a : ℝ) ^ 2 + (b : ℝ) ^ 2 = (n : ℝ) := by exact_mod_cast hab
      rw [habR]; exact (Nat.le_floor_iff hx).mp hn
    · intro hab
      have hnn : 0 ≤ a ^ 2 + b ^ 2 := by positivity
      refine ⟨(a ^ 2 + b ^ 2).toNat, ?_, (Int.toNat_of_nonneg hnn).symm⟩
      rw [Nat.le_floor_iff hx]
      have hcast : (((a ^ 2 + b ^ 2).toNat : ℕ) : ℝ) = (a : ℝ) ^ 2 + (b : ℝ) ^ 2 := by
        exact_mod_cast Int.toNat_of_nonneg hnn
      rwa [hcast]

/-- **Explicit elementary Gauss circle theorem**: for every `x ≥ 0`,
`|∑_{n = 0}^{⌊x⌋} r₂(n) - π x| ≤ π (√2 √x + 1/2)`. -/
theorem abs_sum_r2_sub_pi_mul_le {x : ℝ} (hx : 0 ≤ x) :
    |(∑ n ∈ Icc 0 ⌊x⌋₊, (r2 n : ℝ)) - Real.pi * x| ≤
      Real.pi * (Real.sqrt 2 * Real.sqrt x + 1 / 2) := by
  obtain ⟨S, hScard, hSmem⟩ := sum_r2_eq_card_lattice_disk hx
  have hsum : (∑ n ∈ Icc 0 ⌊x⌋₊, (r2 n : ℝ)) = (S.card : ℝ) := by exact_mod_cast hScard
  rw [hsum]
  set R : ℝ := Real.sqrt x; have hR0 : 0 ≤ R := Real.sqrt_nonneg x
  have hRsq : R ^ 2 = x := Real.sq_sqrt hx
  set δ : ℝ := Real.sqrt 2 / 2; have hδ0 : 0 ≤ δ := by positivity
  have hδsq : δ ^ 2 = 1 / 2 := by
    dsimp only [δ]; rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  let Q₀ : Set ℂ :=
    Complex.equivRealProdCLM ⁻¹' (Set.Ico (-(1 / 2 : ℝ)) (1 / 2) ×ˢ Set.Ico (-(1 / 2 : ℝ)) (1 / 2))
  have hQ₀_meas : MeasurableSet Q₀ :=
    (measurableSet_Ico.prod measurableSet_Ico).preimage
      Complex.equivRealProdCLM.continuous.measurable
  have hQ₀_vol : volume Q₀ = 1 := by
    have hpre : volume Q₀ =
        volume (Set.Ico (-(1 / 2 : ℝ)) (1 / 2) ×ˢ Set.Ico (-(1 / 2 : ℝ)) (1 / 2)) := by
      simpa [Q₀, Complex.measurableEquivRealProd] using
        Complex.volume_preserving_equiv_real_prod.measure_preimage
          (measurableSet_Ico.prod measurableSet_Ico).nullMeasurableSet
    rw [hpre, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico]; norm_num
  let c : ℤ × ℤ → ℂ := fun p ↦ (p.1 : ℂ) + (p.2 : ℂ) * Complex.I
  let cell : ℤ × ℤ → Set ℂ := fun p ↦ (fun z ↦ (-c p) + z) ⁻¹' Q₀
  have hcell_mem (p : ℤ × ℤ) (z : ℂ) : z ∈ cell p ↔
      (-(1 / 2 : ℝ) ≤ z.re - p.1 ∧ z.re - p.1 < 1 / 2) ∧
      (-(1 / 2 : ℝ) ≤ z.im - p.2 ∧ z.im - p.2 < 1 / 2) := by
    have hre : (-c p + z).re = z.re - p.1 := by simp [c]; ring
    have him : (-c p + z).im = z.im - p.2 := by simp [c]; ring
    simp only [cell, Q₀, Set.mem_preimage, Set.mem_prod, Set.mem_Ico,
      Complex.equivRealProdCLM_apply, hre, him]
  have hcell_norm (p : ℤ × ℤ) {z : ℂ} (hz : z ∈ cell p) : ‖z - c p‖ ≤ δ := by
    rcases (hcell_mem p z).mp hz with ⟨⟨hre1, hre2⟩, ⟨him1, him2⟩⟩
    have hre_sq : (z - c p).re ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      rw [show (z - c p).re = z.re - p.1 by simp [c]]; nlinarith
    have him_sq : (z - c p).im ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      rw [show (z - c p).im = z.im - p.2 by simp [c]]; nlinarith
    have hnsq : ‖z - c p‖ ^ 2 ≤ δ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq, hδsq]; linarith
    exact (sq_le_sq₀ (norm_nonneg _) hδ0).mp hnsq
  have hcell_disj : Pairwise fun p q ↦ Disjoint (cell p) (cell q) := by
    intro p q hpq; rw [Set.disjoint_left]; intro z hzp hzq
    rcases (hcell_mem p z).mp hzp with ⟨⟨hp1, hp2⟩, ⟨hp3, hp4⟩⟩
    rcases (hcell_mem q z).mp hzq with ⟨⟨hq1, hq2⟩, ⟨hq3, hq4⟩⟩
    have h1 : p.1 - q.1 < 1 := by exact_mod_cast (by linarith : (p.1 : ℝ) - (q.1 : ℝ) < 1)
    have h2 : q.1 - p.1 < 1 := by exact_mod_cast (by linarith : (q.1 : ℝ) - (p.1 : ℝ) < 1)
    have h3 : p.2 - q.2 < 1 := by exact_mod_cast (by linarith : (p.2 : ℝ) - (q.2 : ℝ) < 1)
    have h4 : q.2 - p.2 < 1 := by exact_mod_cast (by linarith : (q.2 : ℝ) - (p.2 : ℝ) < 1)
    exact hpq (Prod.ext (by omega) (by omega))
  have hvol_union : volume (⋃ p ∈ S, cell p) = (S.card : ENNReal) := by
    rw [measure_biUnion_finset (fun _ _ _ _ h ↦ hcell_disj h)
      (fun p _ ↦ hQ₀_meas.preimage (measurable_const_add _)),
      sum_congr rfl (fun p _ ↦ by rw [MeasureTheory.measure_preimage_add, hQ₀_vol]),
      sum_const, nsmul_eq_mul, mul_one]
  have hupper : (S.card : ℝ) ≤ Real.pi * (R + δ) ^ 2 := by
    have hsub : (⋃ p ∈ S, cell p) ⊆ Metric.closedBall (0 : ℂ) (R + δ) := fun z hz ↦ by
      rcases Set.mem_iUnion₂.mp hz with ⟨p, hp, hzp⟩; rw [Metric.mem_closedBall, dist_zero_right]
      have htri : ‖z‖ ≤ ‖c p‖ + ‖z - c p‖ := by simpa using norm_add_le (c p) (z - c p)
      linarith [(hSmem p).mp hp, hcell_norm p hzp]
    have hmeas := measure_mono (μ := volume) hsub
    rw [hvol_union, Complex.volume_closedBall] at hmeas
    simpa [ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ R + δ), mul_comm Real.pi] using
      ENNReal.toReal_mono (by finiteness) hmeas
  have hlower : Real.pi * x - Real.pi * (Real.sqrt 2 * R + 1 / 2) ≤ (S.card : ℝ) := by
    by_cases hRδ : δ ≤ R
    · have hsub : Metric.closedBall (0 : ℂ) (R - δ) ⊆ ⋃ p ∈ S, cell p := fun z hz ↦ by
        rw [Metric.mem_closedBall, dist_zero_right] at hz
        let p : ℤ × ℤ := (⌊z.re + 1 / 2⌋, ⌊z.im + 1 / 2⌋)
        have hzp : z ∈ cell p := by
          rw [hcell_mem]
          have hr1 : (p.1 : ℝ) ≤ z.re + 1 / 2 := Int.floor_le (z.re + 1 / 2)
          have hr2 : z.re + 1 / 2 < (p.1 : ℝ) + 1 := Int.lt_floor_add_one (z.re + 1 / 2)
          have hi1 : (p.2 : ℝ) ≤ z.im + 1 / 2 := Int.floor_le (z.im + 1 / 2)
          have hi2 : z.im + 1 / 2 < (p.2 : ℝ) + 1 := Int.lt_floor_add_one (z.im + 1 / 2)
          exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
        have hpS : p ∈ S := by
          rw [hSmem]; have htri : ‖c p‖ ≤ ‖z‖ + ‖z - c p‖ := by simpa using norm_sub_le z (z - c p)
          linarith [hcell_norm p hzp]
        exact Set.mem_iUnion₂.mpr ⟨p, hpS, hzp⟩
      have hmeas := measure_mono (μ := volume) hsub
      rw [hvol_union, Complex.volume_closedBall] at hmeas
      have hge : Real.pi * (R - δ) ^ 2 ≤ (S.card : ℝ) := by
        simpa [ENNReal.toReal_mul, ENNReal.toReal_pow,
          ENNReal.toReal_ofReal (sub_nonneg.mpr hRδ), mul_comm Real.pi] using
          ENNReal.toReal_mono (by finiteness) hmeas
      have hexp : Real.pi * (R - δ) ^ 2 = Real.pi * x - Real.pi * (Real.sqrt 2 * R - 1 / 2) := by
        have h2δ : 2 * δ = Real.sqrt 2 := by dsimp only [δ]; ring
        calc Real.pi * (R - δ) ^ 2 = Real.pi * (R ^ 2 - (2 * δ) * R + δ ^ 2) := by ring
          _ = Real.pi * x - Real.pi * (Real.sqrt 2 * R - 1 / 2) := by rw [hRsq, h2δ, hδsq]; ring
      nlinarith [Real.pi_pos]
    · have hx_le : x ≤ 1 / 2 := by
        have : R ^ 2 ≤ δ ^ 2 := (sq_le_sq₀ hR0 hδ0).mpr (not_le.mp hRδ).le; linarith [hRsq, hδsq]
      have h1 := mul_le_mul_of_nonneg_left hx_le Real.pi_pos.le
      have h2 := mul_le_mul_of_nonneg_left
        (show (1 / 2 : ℝ) ≤ Real.sqrt 2 * R + 1 / 2 by
          linarith [mul_nonneg (Real.sqrt_nonneg 2) hR0]) Real.pi_pos.le
      linarith [Nat.cast_nonneg (α := ℝ) S.card]
  have hexp_up : Real.pi * (R + δ) ^ 2 = Real.pi * x + Real.pi * (Real.sqrt 2 * R + 1 / 2) := by
    have h2δ : 2 * δ = Real.sqrt 2 := by dsimp only [δ]; ring
    calc Real.pi * (R + δ) ^ 2 = Real.pi * (R ^ 2 + (2 * δ) * R + δ ^ 2) := by ring
      _ = Real.pi * x + Real.pi * (Real.sqrt 2 * R + 1 / 2) := by rw [hRsq, h2δ, hδsq]; ring
  rw [abs_le]; constructor <;> linarith
/-- **Elementary Gauss circle theorem** ($O(\sqrt{x})$ error): there exists `C > 0` such that
`|∑_{n = 0}^{⌊x⌋} r₂(n) - π x| ≤ C (√x + 1)` for all `x ≥ 0`. -/
theorem exists_abs_sum_r2_sub_pi_mul_le :
    ∃ C > 0, ∀ x : ℝ, 0 ≤ x →
      |(∑ n ∈ Icc 0 ⌊x⌋₊, (r2 n : ℝ)) - Real.pi * x| ≤ C * (Real.sqrt x + 1) := by
  refine ⟨2 * Real.pi, by positivity, fun x hx ↦ ?_⟩
  have hsq2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hstep : Real.sqrt 2 * Real.sqrt x + 1 / 2 ≤ 2 * (Real.sqrt x + 1) := by
    nlinarith [Real.sqrt_nonneg x]
  calc |(∑ n ∈ Icc 0 ⌊x⌋₊, (r2 n : ℝ)) - Real.pi * x|
      ≤ Real.pi * (Real.sqrt 2 * Real.sqrt x + 1 / 2) := abs_sum_r2_sub_pi_mul_le hx
    _ ≤ Real.pi * (2 * (Real.sqrt x + 1)) := mul_le_mul_of_nonneg_left hstep Real.pi_pos.le
    _ = (2 * Real.pi) * (Real.sqrt x + 1) := by ring
/-- Linear upper bound on partial sums of `r₂`: `∃ C > 0, ∀ x ≥ 1, ∑_{0 ≤ n ≤ x} r₂(n) ≤ C x`. -/
theorem exists_sum_r2_le :
    ∃ C > 0, ∀ x : ℝ, 1 ≤ x → ∑ n ∈ Icc 0 ⌊x⌋₊, (r2 n : ℝ) ≤ C * x := by
  obtain ⟨C₀, hC₀, hbound⟩ := exists_abs_sum_r2_sub_pi_mul_le
  refine ⟨Real.pi + 2 * C₀, by positivity, fun x hx ↦ ?_⟩
  have h := (abs_le.mp (hbound x (by linarith))).2
  have hsq : Real.sqrt x ≤ x := by rw [Real.sqrt_le_left (by linarith)]; nlinarith
  nlinarith

private lemma sum_Icc_mul_eq_abel (a f : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ Icc 1 N, a n * f n =
      (∑ k ∈ Icc 1 N, a k) * f N +
      ∑ n ∈ Icc 1 (N - 1), (∑ k ∈ Icc 1 n, a k) * (f n - f (n + 1)) := by
  induction N with
  | zero => simp
  | succ m ih =>
    rcases eq_or_ne m 0 with rfl | hm; · simp
    have hIcc : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
      ext k; simp only [mem_Icc, mem_insert]; omega
    have hIcc' : Icc 1 m = insert m (Icc 1 (m - 1)) := by
      ext k; simp only [mem_Icc, mem_insert]; omega
    have hnot1 : m + 1 ∉ Icc 1 m := by simp
    have hnot2 : m ∉ Icc 1 (m - 1) := by simp; omega
    have h1 : ∑ n ∈ Icc 1 (m + 1), a n * f n = a (m + 1) * f (m + 1) + ∑ n ∈ Icc 1 m, a n * f n :=
      by rw [hIcc, sum_insert hnot1]
    have h2 : ∑ k ∈ Icc 1 (m + 1), a k = a (m + 1) + ∑ k ∈ Icc 1 m, a k :=
      by rw [hIcc, sum_insert hnot1]
    have h3 : ∑ n ∈ Icc 1 (m + 1 - 1), (∑ k ∈ Icc 1 n, a k) * (f n - f (n + 1)) =
        (∑ k ∈ Icc 1 m, a k) * (f m - f (m + 1)) +
        ∑ n ∈ Icc 1 (m - 1), (∑ k ∈ Icc 1 n, a k) * (f n - f (n + 1)) := by
      rw [show m + 1 - 1 = m by omega, hIcc', sum_insert hnot2, ← hIcc']
    rw [h1, ih, h2, h3]; ring

/-- Logarithmic upper bound: `∃ C > 0, ∀ x ≥ 2, ∑_{1 ≤ n ≤ x} r₂(n) / n ≤ C log x`. -/
theorem exists_sum_r2_div_le :
    ∃ C > 0, ∀ x : ℝ, 2 ≤ x → ∑ n ∈ Icc 1 ⌊x⌋₊, (r2 n : ℝ) / (n : ℝ) ≤ C * Real.log x := by
  obtain ⟨C₁, hC₁, hlin⟩ := exists_sum_r2_le
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨C₁ * (1 / Real.log 2 + 1), by positivity, fun x hx ↦ ?_⟩
  set N := ⌊x⌋₊
  have hN2 : 2 ≤ N := (Nat.le_floor_iff (by linarith)).mpr (by norm_num; linarith)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hpart (k : ℕ) (hk : 1 ≤ k) : ∑ j ∈ Icc 1 k, (r2 j : ℝ) ≤ C₁ * (k : ℝ) := by
    have hsub : Icc 1 k ⊆ Icc 0 ⌊(k : ℝ)⌋₊ := by
      rw [Nat.floor_natCast]; exact Icc_subset_Icc_left (Nat.zero_le 1)
    exact (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
      (hlin (k : ℝ) (by exact_mod_cast hk))
  have hlhs : ∑ n ∈ Icc 1 N, (r2 n : ℝ) / (n : ℝ) = ∑ n ∈ Icc 1 N, (r2 n : ℝ) * (1 / (n : ℝ)) :=
    sum_congr rfl fun _ _ ↦ by rw [mul_one_div]
  rw [hlhs, sum_Icc_mul_eq_abel]
  have hterm1 : (∑ k ∈ Icc 1 N, (r2 k : ℝ)) * (1 / (N : ℝ)) ≤ C₁ := by
    calc (∑ k ∈ Icc 1 N, (r2 k : ℝ)) * (1 / (N : ℝ))
        ≤ (C₁ * (N : ℝ)) * (1 / (N : ℝ)) :=
          mul_le_mul_of_nonneg_right (hpart N (by omega)) (by positivity)
      _ = C₁ := by field_simp [hNpos.ne']
  have hterm2 : ∑ n ∈ Icc 1 (N - 1),
      (∑ k ∈ Icc 1 n, (r2 k : ℝ)) * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)) ≤
      C₁ * Real.log (N : ℝ) := by
    have hstep (n : ℕ) (hn : n ∈ Icc 1 (N - 1)) :
        (∑ k ∈ Icc 1 n, (r2 k : ℝ)) * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)) ≤
          C₁ * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) := by
      have hn1 : 1 ≤ n := (mem_Icc.mp hn).1
      have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hn1R : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hdiff : 1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ) = 1 / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) := by
        push_cast; field_simp [hnR.ne', (by positivity : (n : ℝ) + 1 ≠ 0)]; ring
      have hlog : 1 / ((n + 1 : ℕ) : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) := by
        have hqpos : (0 : ℝ) < (n : ℝ) / ((n + 1 : ℕ) : ℝ) := _root_.div_pos hnR hn1R
        have hle := Real.log_le_sub_one_of_pos hqpos
        rw [Real.log_div hnR.ne' hn1R.ne'] at hle
        have hsub : (n : ℝ) / ((n + 1 : ℕ) : ℝ) - 1 = -(1 / ((n + 1 : ℕ) : ℝ)) := by
          push_cast; field_simp [(by positivity : (n : ℝ) + 1 ≠ 0)]; ring
        linarith
      calc (∑ k ∈ Icc 1 n, (r2 k : ℝ)) * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ))
          = (∑ k ∈ Icc 1 n, (r2 k : ℝ)) * (1 / ((n : ℝ) * ((n + 1 : ℕ) : ℝ))) := by rw [hdiff]
        _ ≤ (C₁ * (n : ℝ)) * (1 / ((n : ℝ) * ((n + 1 : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_right (hpart n hn1) (by positivity)
        _ = C₁ * (1 / ((n + 1 : ℕ) : ℝ)) := by field_simp [hnR.ne', hn1R.ne']
        _ ≤ C₁ * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog hC₁.le
    have htele : ∀ m : ℕ, 1 ≤ m →
        ∑ n ∈ Icc 1 (m - 1), (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) =
          Real.log (m : ℝ) - Real.log (1 : ℝ) := by
      intro m hm; induction m with
      | zero => omega
      | succ k ihk =>
        rcases eq_or_ne k 0 with rfl | hk0; · simp
        have hI : Icc 1 k = insert k (Icc 1 (k - 1)) := by
          ext j; simp only [mem_Icc, mem_insert]; omega
        rw [show k + 1 - 1 = k by omega, hI, sum_insert (by simp; omega), ihk (by omega)]; ring
    calc _ ≤ ∑ n ∈ Icc 1 (N - 1), C₁ * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) :=
          sum_le_sum hstep
      _ = C₁ * ∑ n ∈ Icc 1 (N - 1), (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) := by
          rw [← mul_sum]
      _ = C₁ * Real.log (N : ℝ) := by rw [htele N (by omega), Real.log_one, sub_zero]
  have hlogN : Real.log (N : ℝ) ≤ Real.log x := Real.log_le_log hNpos (Nat.floor_le (by linarith))
  have h1_le : 1 ≤ Real.log x / Real.log 2 :=
    (one_le_div hlog2).mpr (Real.log_le_log (by norm_num) hx)
  have hC1_le : C₁ ≤ C₁ * (1 / Real.log 2) * Real.log x := by
    have : C₁ * 1 ≤ C₁ * (Real.log x / Real.log 2) := mul_le_mul_of_nonneg_left h1_le hC₁.le
    linarith [show C₁ * (Real.log x / Real.log 2) = C₁ * (1 / Real.log 2) * Real.log x by ring]
  nlinarith

private lemma sum_Ioc_r2_div_rpow_le {C₁ s : ℝ} (hC₁ : 0 < C₁) (hs : 1 < s)
    (hlin : ∀ y : ℝ, 1 ≤ y → ∑ n ∈ Icc 0 ⌊y⌋₊, (r2 n : ℝ) ≤ C₁ * y) {M : ℕ} (hM : 1 ≤ M) (K : ℕ) :
    ∑ n ∈ Ioc M (2 ^ K * M), (r2 n : ℝ) / (n : ℝ) ^ s ≤
      (2 * C₁ / (1 - (2 : ℝ) ^ (1 - s))) * (M : ℝ) ^ (1 - s) := by
  set r : ℝ := (2 : ℝ) ^ (1 - s)
  have hr_pos : 0 < r := by positivity
  have hr_lt : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have h1mr : 0 < 1 - r := sub_pos.mpr hr_lt
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hsplit : ∑ n ∈ Ioc M (2 ^ K * M), (r2 n : ℝ) / (n : ℝ) ^ s =
      ∑ k ∈ range K, ∑ n ∈ Ioc (2 ^ k * M) (2 ^ (k + 1) * M), (r2 n : ℝ) / (n : ℝ) ^ s := by
    induction K with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, ← ih]
      have hU : Ioc M (2 ^ (k + 1) * M) =
          Ioc M (2 ^ k * M) ∪ Ioc (2 ^ k * M) (2 ^ (k + 1) * M) := by
        ext n; simp only [mem_Ioc, mem_union]
        have h1 : M ≤ 2 ^ k * M := Nat.le_mul_of_pos_left M (by positivity)
        have h2 : 2 ^ k * M ≤ 2 ^ (k + 1) * M :=
          Nat.mul_le_mul_right M (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k))
        omega
      have hdisj : Disjoint (Ioc M (2 ^ k * M)) (Ioc (2 ^ k * M) (2 ^ (k + 1) * M)) := by
        rw [disjoint_left]; intro n h1 h2; simp only [mem_Ioc] at h1 h2; omega
      rw [hU, sum_union hdisj]
  rw [hsplit]
  have hblock (k : ℕ) :
      ∑ n ∈ Ioc (2 ^ k * M) (2 ^ (k + 1) * M), (r2 n : ℝ) / (n : ℝ) ^ s ≤
        (2 * C₁) * (M : ℝ) ^ (1 - s) * r ^ k := by
    have ha_pos : (0 : ℝ) < ((2 ^ k * M : ℕ) : ℝ) := by positivity
    have hterm : ∑ n ∈ Ioc (2 ^ k * M) (2 ^ (k + 1) * M), (r2 n : ℝ) / (n : ℝ) ^ s ≤
        ∑ n ∈ Ioc (2 ^ k * M) (2 ^ (k + 1) * M), (r2 n : ℝ) / ((2 ^ k * M : ℕ) : ℝ) ^ s := by
      refine sum_le_sum fun n hn ↦
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) ?_
      exact Real.rpow_le_rpow ha_pos.le (by exact_mod_cast (mem_Ioc.mp hn).1.le) (by linarith)
    have hsub : Ioc (2 ^ k * M) (2 ^ (k + 1) * M) ⊆ Icc 0 ⌊((2 ^ (k + 1) * M : ℕ) : ℝ)⌋₊ := by
      rw [Nat.floor_natCast]; intro n hn; simp only [mem_Ioc] at hn
      simp only [mem_Icc, zero_le, true_and]; exact hn.2
    have hge1 : (1 : ℝ) ≤ ((2 ^ (k + 1) * M : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos (by positivity : 0 < 2 ^ (k + 1)) (by omega : 0 < M)
    have hsum_le : ∑ n ∈ Ioc (2 ^ k * M) (2 ^ (k + 1) * M), (r2 n : ℝ) ≤
        C₁ * ((2 ^ (k + 1) * M : ℕ) : ℝ) :=
      (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans (hlin _ hge1)
    calc _ ≤ (∑ n ∈ Ioc (2 ^ k * M) (2 ^ (k + 1) * M), (r2 n : ℝ)) /
            ((2 ^ k * M : ℕ) : ℝ) ^ s := by rw [sum_div]; exact hterm
      _ ≤ (C₁ * ((2 ^ (k + 1) * M : ℕ) : ℝ)) / ((2 ^ k * M : ℕ) : ℝ) ^ s :=
          div_le_div_of_nonneg_right hsum_le (by positivity)
      _ = (2 * C₁) * (M : ℝ) ^ (1 - s) * r ^ k := by
          push_cast
          rw [Real.mul_rpow (by positivity) hMpos.le, ← Real.rpow_natCast (2 : ℝ) k,
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_sub hMpos, Real.rpow_one,
            pow_succ, ← Real.rpow_natCast (2 : ℝ) k]
          have hrk : r ^ k = (2 : ℝ) ^ ((k : ℝ) - (k : ℝ) * s) := by
            dsimp only [r]; rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; ring
          rw [hrk, Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
          field_simp [(by positivity : (M : ℝ) ^ s ≠ 0),
            (by positivity : (2 : ℝ) ^ ((k : ℝ) * s) ≠ 0)]
  calc _ ≤ ∑ k ∈ range K, (2 * C₁) * (M : ℝ) ^ (1 - s) * r ^ k := sum_le_sum fun k _ ↦ hblock k
    _ = (2 * C₁) * (M : ℝ) ^ (1 - s) * ∑ k ∈ range K, r ^ k := by rw [← mul_sum]
    _ ≤ (2 * C₁) * (M : ℝ) ^ (1 - s) * (1 / (1 - r)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [geom_sum_eq hr_lt.ne, show (r ^ K - 1) / (r - 1) = (1 - r ^ K) / (1 - r) by
          field_simp [sub_ne_zero.mpr hr_lt.ne, h1mr.ne']; ring]
        exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr_pos.le K]) h1mr.le
    _ = (2 * C₁ / (1 - r)) * (M : ℝ) ^ (1 - s) := by ring

/-- For every `s > 1`, the Dirichlet series `∑ r₂(n) / n ^ s` is summable. -/
theorem summable_r2_div_rpow {s : ℝ} (hs : 1 < s) :
    Summable fun n : ℕ ↦ (r2 n : ℝ) / (n : ℝ) ^ s := by
  obtain ⟨C₁, hC₁, hlin⟩ := exists_sum_r2_le; set r : ℝ := (2 : ℝ) ^ (1 - s)
  have hr_lt : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have h1mr : 0 < 1 - r := sub_pos.mpr hr_lt
  refine summable_of_sum_range_le (c := 4 + 2 * C₁ / (1 - r))
    (fun n ↦ div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) s)) fun N ↦ ?_
  have hsub : range N ⊆ {0, 1} ∪ Ioc 1 (2 ^ N * 1) := by
    intro n hn; rw [mem_range] at hn; simp only [mem_union, mem_insert, mem_singleton, mem_Ioc]
    by_cases h0 : n = 0; · exact Or.inl (Or.inl h0)
    by_cases h1 : n = 1; · exact Or.inl (Or.inr h1)
    right; exact ⟨by omega, by rw [mul_one]; exact hn.le.trans Nat.lt_two_pow_self.le⟩
  have hle : ∑ n ∈ range N, (r2 n : ℝ) / (n : ℝ) ^ s ≤
      ∑ n ∈ ({0, 1} : Finset ℕ) ∪ Ioc 1 (2 ^ N * 1), (r2 n : ℝ) / (n : ℝ) ^ s :=
    sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
      div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) s)
  have hdisj : Disjoint ({0, 1} : Finset ℕ) (Ioc 1 (2 ^ N * 1)) := by
    rw [disjoint_left]; intro _ h1 h2; simp only [mem_insert, mem_singleton] at h1
    simp only [mem_Ioc] at h2; omega
  rw [sum_union hdisj, sum_pair (by decide : (0 : ℕ) ≠ 1)] at hle
  have h0 : (r2 0 : ℝ) / ((0 : ℕ) : ℝ) ^ s = 0 := by simp [Real.zero_rpow (by linarith : s ≠ 0)]
  have h1 : (r2 1 : ℝ) / ((1 : ℕ) : ℝ) ^ s = 4 := by simp
  have htail := sum_Ioc_r2_div_rpow_le hC₁ hs hlin (M := 1) le_rfl N
  simp only [Nat.cast_one, Real.one_rpow, mul_one] at htail
  have hle' : ∑ n ∈ range N, (r2 n : ℝ) / (n : ℝ) ^ s ≤
      4 + ∑ x ∈ Ioc 1 (2 ^ N), (r2 x : ℝ) / (x : ℝ) ^ s := by
    simpa only [h0, h1, zero_add, mul_one] using hle
  linarith [show ∑ x ∈ Ioc 1 (2 ^ N), (r2 x : ℝ) / (x : ℝ) ^ s ≤ 2 * C₁ / (1 - r) from htail]
/-- Quantitative Dirichlet tail bound: for every `s > 1`, there exists `C > 0` such that
`∑'_{n > x} r₂(n) / n ^ s ≤ C x ^ (1 - s)` for all `x ≥ 1`. -/
theorem exists_tsum_r2_div_rpow_tail_le {s : ℝ} (hs : 1 < s) :
    ∃ C > 0, ∀ x : ℝ, 1 ≤ x →
      (∑' n : ℕ, if x < (n : ℝ) then (r2 n : ℝ) / (n : ℝ) ^ s else 0) ≤ C * x ^ (1 - s) := by
  obtain ⟨C₁, hC₁, hlin⟩ := exists_sum_r2_le; set r : ℝ := (2 : ℝ) ^ (1 - s)
  have hr_lt : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have h1mr : 0 < 1 - r := sub_pos.mpr hr_lt
  refine ⟨(2 : ℝ) ^ s * C₁ / (1 - r), by positivity, fun x hx ↦ ?_⟩
  set M : ℕ := ⌊x⌋₊
  have hM1 : 1 ≤ M := (Nat.le_floor_iff (by linarith)).mpr (by norm_num; linarith)
  have hMx : x / 2 ≤ (M : ℝ) := by
    have : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM1
    linarith [Nat.lt_floor_add_one x]
  have hrpow_M : (M : ℝ) ^ (1 - s) ≤ (2 : ℝ) ^ (s - 1) * x ^ (1 - s) := by
    calc (M : ℝ) ^ (1 - s) ≤ (x / 2) ^ (1 - s) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hMx (by linarith)
      _ = x ^ (1 - s) / (2 : ℝ) ^ (1 - s) := Real.div_rpow (by linarith) (by norm_num) _
      _ = (2 : ℝ) ^ (s - 1) * x ^ (1 - s) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
            show -(1 - s) = s - 1 by ring, mul_comm]
  have hbound_C : (2 * C₁ / (1 - r)) * (M : ℝ) ^ (1 - s) ≤
      ((2 : ℝ) ^ s * C₁ / (1 - r)) * x ^ (1 - s) := by
    calc (2 * C₁ / (1 - r)) * (M : ℝ) ^ (1 - s)
        ≤ (2 * C₁ / (1 - r)) * ((2 : ℝ) ^ (s - 1) * x ^ (1 - s)) :=
          mul_le_mul_of_nonneg_left hrpow_M (by positivity)
      _ = ((2 : ℝ) * (2 : ℝ) ^ (s - 1) * C₁ / (1 - r)) * x ^ (1 - s) := by ring
      _ = ((2 : ℝ) ^ s * C₁ / (1 - r)) * x ^ (1 - s) := by
          rw [show (2 : ℝ) * (2 : ℝ) ^ (s - 1) = (2 : ℝ) ^ (1 + (s - 1)) by
            rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]]; ring_nf
  have hnn : ∀ n : ℕ, 0 ≤ (if x < (n : ℝ) then (r2 n : ℝ) / (n : ℝ) ^ s else 0) := fun n ↦ by
    split_ifs <;> positivity
  refine (Real.tsum_le_of_sum_range_le hnn fun N ↦ ?_).trans hbound_C
  have hfilt : ∑ n ∈ range N, (if x < (n : ℝ) then (r2 n : ℝ) / (n : ℝ) ^ s else 0) ≤
      ∑ n ∈ Ioc M (2 ^ N * M), (r2 n : ℝ) / (n : ℝ) ^ s := by
    rw [← sum_filter]
    refine sum_le_sum_of_subset_of_nonneg (fun n hn ↦ ?_) fun _ _ _ ↦ by positivity
    rcases mem_filter.mp hn with ⟨hnN, hxn⟩; rw [mem_range] at hnN; rw [mem_Ioc]
    exact ⟨(Nat.floor_lt (by linarith)).mpr hxn,
      hnN.le.trans (Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ (by omega)))⟩
  exact hfilt.trans (sum_Ioc_r2_div_rpow_le hC₁ hs hlin hM1 N)

end GaussCircle

/-! ### Section 4: Second Moment of `r₂` -/

section SecondMoment

private def r2QuarterArith : ArithmeticFunction ℕ where
  toFun := r2Quarter
  map_zero' := r2Quarter_zero

private lemma isMultiplicative_r2QuarterArith : r2QuarterArith.IsMultiplicative :=
  ArithmeticFunction.IsMultiplicative.iff_ne_zero.mpr
    ⟨r2Quarter_one, fun hm hn hcop ↦ r2Quarter_mul_of_coprime hm hn hcop⟩

/-- Pointwise divisor-convolution bound `a(n)^2 ≤ ∑_{d ∣ n} a(d) a(n / d)` for `a = r2Quarter`. -/
theorem r2Quarter_sq_le_sum_divisors (n : ℕ) :
    r2Quarter n ^ 2 ≤ ∑ d ∈ n.divisors, r2Quarter d * r2Quarter (n / d) := by
  rcases eq_or_ne n 0 with rfl | hn; · simp
  let f : ArithmeticFunction ℕ := ⟨fun m ↦ r2Quarter m ^ 2, by simp⟩
  let g : ArithmeticFunction ℕ := r2QuarterArith * r2QuarterArith
  have hf_mul : f.IsMultiplicative :=
    ArithmeticFunction.IsMultiplicative.iff_ne_zero.mpr
      ⟨by simp [f], fun hm hn' hcop ↦ by
        simp only [f, ArithmeticFunction.coe_mk, r2Quarter_mul_of_coprime hm hn' hcop, mul_pow]⟩
  have hg_mul : g.IsMultiplicative :=
    isMultiplicative_r2QuarterArith.mul isMultiplicative_r2QuarterArith
  have hg_apply (m : ℕ) : g m = ∑ d ∈ m.divisors, r2Quarter d * r2Quarter (m / d) := by
    change (r2QuarterArith * r2QuarterArith) m = _
    rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (f := fun x y ↦
      r2QuarterArith x * r2QuarterArith y)]; rfl
  have hfn : f n = r2Quarter n ^ 2 := rfl
  rw [← hg_apply n, ← hfn,
    ArithmeticFunction.IsMultiplicative.multiplicative_factorization f hf_mul hn,
    ArithmeticFunction.IsMultiplicative.multiplicative_factorization g hg_mul hn,
    Finsupp.prod, Finsupp.prod]
  refine Finset.prod_le_prod fun p hp ↦ ?_
  have hpr : p.Prime := Nat.prime_of_mem_primeFactors (Nat.support_factorization n ▸ hp)
  set k := n.factorization p
  rw [hg_apply (p ^ k), Nat.sum_divisors_prime_pow hpr]
  change r2Quarter (p ^ k) ^ 2 ≤
    ∑ i ∈ range (k + 1), r2Quarter (p ^ i) * r2Quarter (p ^ k / p ^ i)
  have hdiv (i : ℕ) (hi : i ∈ range (k + 1)) : p ^ k / p ^ i = p ^ (k - i) :=
    Nat.pow_div (Nat.lt_succ_iff.mp (mem_range.mp hi)) hpr.pos
  rw [sum_congr rfl fun i hi ↦ by rw [hdiv i hi]]
  by_cases hp2 : p = 2
  · subst hp2; rw [r2Quarter_two_pow, one_pow]
    exact le_trans (by simp [r2Quarter_two_pow])
      (single_le_sum (f := fun i ↦ r2Quarter (2 ^ i) * r2Quarter (2 ^ (k - i)))
        (fun _ _ ↦ Nat.zero_le _) (mem_range.mpr (Nat.succ_pos k)))
  · by_cases hp1 : p % 4 = 1
    · rw [r2Quarter_prime_pow_of_mod_four_eq_one hpr hp1]
      calc (k + 1) ^ 2 = ∑ _i ∈ range (k + 1), (k + 1) := by
            rw [sum_const, card_range, smul_eq_mul, sq]
        _ ≤ ∑ i ∈ range (k + 1), r2Quarter (p ^ i) * r2Quarter (p ^ (k - i)) := by
            refine sum_le_sum fun i hi ↦ ?_
            have hik : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
            rw [r2Quarter_prime_pow_of_mod_four_eq_one hpr hp1,
              r2Quarter_prime_pow_of_mod_four_eq_one hpr hp1]
            have hadd : i + (k - i) = k := Nat.add_sub_of_le hik
            zify [hik]
            nlinarith
    · have hp3 : p % 4 = 3 := by have := Nat.odd_iff.mp (hpr.odd_of_ne_two hp2); omega
      rw [r2Quarter_prime_pow_of_mod_four_eq_three hpr hp3]
      split_ifs with hk
      · rw [one_pow]
        have hterm0 : 1 = r2Quarter (p ^ 0) * r2Quarter (p ^ (k - 0)) := by
          rw [pow_zero, Nat.sub_zero, r2Quarter_one, one_mul,
            r2Quarter_prime_pow_of_mod_four_eq_three hpr hp3, ite_eq_left hk]
        exact hterm0.le.trans (single_le_sum
          (f := fun i ↦ r2Quarter (p ^ i) * r2Quarter (p ^ (k - i)))
          (fun _ _ ↦ Nat.zero_le _) (mem_range.mpr (Nat.succ_pos k)))
      · exact Nat.zero_le _

/-- **Second moment of `r₂`**: there exists `C > 0` such that
`∑_{n = 1}^{⌊x⌋} r₂(n)^2 ≤ C x log x` for all `x ≥ 2`. -/
theorem exists_sum_r2_sq_le :
    ∃ C > 0, ∀ x : ℝ, 2 ≤ x → ∑ n ∈ Icc 1 ⌊x⌋₊, ((r2 n : ℝ) ^ 2) ≤ C * x * Real.log x := by
  obtain ⟨C₁, hC₁, hlin⟩ := exists_sum_r2_le
  obtain ⟨C₂, hC₂, hlog⟩ := exists_sum_r2_div_le
  refine ⟨C₁ * C₂, by positivity, fun x hx ↦ ?_⟩
  set N := ⌊x⌋₊
  have hpt (n : ℕ) (hn : n ∈ Icc 1 N) :
      (r2 n : ℝ) ^ 2 ≤ ∑ d ∈ n.divisors, (r2 d : ℝ) * (r2 (n / d) : ℝ) := by
    have hn0 : n ≠ 0 := by have := (mem_Icc.mp hn).1; omega
    have hnat : r2 n ^ 2 ≤ ∑ d ∈ n.divisors, r2 d * r2 (n / d) := by
      calc r2 n ^ 2 = (4 * r2Quarter n) ^ 2 := by rw [four_mul_r2Quarter hn0]
        _ = 16 * r2Quarter n ^ 2 := by ring
        _ ≤ 16 * ∑ d ∈ n.divisors, r2Quarter d * r2Quarter (n / d) :=
            Nat.mul_le_mul_left 16 (r2Quarter_sq_le_sum_divisors n)
        _ = ∑ d ∈ n.divisors, 16 * (r2Quarter d * r2Quarter (n / d)) := by rw [mul_sum]
        _ = ∑ d ∈ n.divisors, r2 d * r2 (n / d) := by
            refine sum_congr rfl fun d hd ↦ ?_
            have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
            have hq0 : n / d ≠ 0 :=
              (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) (Nat.dvd_of_mem_divisors hd))
                (Nat.pos_of_ne_zero hd0)).ne'
            calc 16 * (r2Quarter d * r2Quarter (n / d))
                = (4 * r2Quarter d) * (4 * r2Quarter (n / d)) := by ring
              _ = r2 d * r2 (n / d) := by rw [four_mul_r2Quarter hd0, four_mul_r2Quarter hq0]
    exact_mod_cast hnat
  have hswap : ∑ n ∈ Icc 1 N, ∑ d ∈ n.divisors, (r2 d : ℝ) * (r2 (n / d) : ℝ) =
      ∑ d ∈ Icc 1 N, (r2 d : ℝ) * ∑ m ∈ Icc 1 (N / d), (r2 m : ℝ) := by
    rw [sum_sigma', sum_congr rfl fun _ _ ↦ mul_sum _ _ _, sum_sigma']
    refine sum_nbij' (fun p ↦ ⟨p.2, p.1 / p.2⟩) (fun q ↦ ⟨q.1 * q.2, q.1⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨n, d⟩ hnd; simp only [mem_sigma, mem_Icc, Nat.mem_divisors] at hnd ⊢
      rcases hnd with ⟨⟨hn1, hnN⟩, ⟨hdvd, _⟩⟩
      have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdvd (by omega)
      have hdn : d ≤ n := Nat.le_of_dvd (by omega) hdvd
      exact ⟨⟨hd0, hdn.trans hnN⟩, Nat.div_pos hdn hd0, Nat.div_le_div_right hnN⟩
    · rintro ⟨d, m⟩ hdm; simp only [mem_sigma, mem_Icc, Nat.mem_divisors] at hdm ⊢
      rcases hdm with ⟨⟨hd1, _⟩, ⟨hm1, hmle⟩⟩
      have hdmN : d * m ≤ N := by
        have h := (Nat.le_div_iff_mul_le hd1).mp hmle; rwa [mul_comm] at h
      exact ⟨⟨Nat.mul_pos hd1 hm1, hdmN⟩, dvd_mul_right d m, (Nat.mul_pos hd1 hm1).ne'⟩
    · rintro ⟨n, d⟩ hnd; simp only [mem_sigma, mem_Icc, Nat.mem_divisors] at hnd
      exact Sigma.ext (Nat.mul_div_cancel' hnd.2.1) (heq_of_eq rfl)
    · rintro ⟨d, m⟩ hdm; simp only [mem_sigma, mem_Icc] at hdm
      exact Sigma.ext rfl (heq_of_eq (Nat.mul_div_cancel_left m hdm.1.1))
    · rintro ⟨_, _⟩ _; rfl
  calc ∑ n ∈ Icc 1 N, (r2 n : ℝ) ^ 2
      ≤ ∑ n ∈ Icc 1 N, ∑ d ∈ n.divisors, (r2 d : ℝ) * (r2 (n / d) : ℝ) := sum_le_sum hpt
    _ = ∑ d ∈ Icc 1 N, (r2 d : ℝ) * ∑ m ∈ Icc 1 (N / d), (r2 m : ℝ) := hswap
    _ ≤ ∑ d ∈ Icc 1 N, (r2 d : ℝ) * (C₁ * (x / (d : ℝ))) := by
        refine sum_le_sum fun d hd ↦ mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        rcases mem_Icc.mp hd with ⟨hd1, hdN⟩
        have hsub : Icc 1 (N / d) ⊆ Icc 0 ⌊((N / d : ℕ) : ℝ)⌋₊ := by
          rw [Nat.floor_natCast]; exact Icc_subset_Icc_left (Nat.zero_le 1)
        have hlin_q : ∑ m ∈ Icc 1 (N / d), (r2 m : ℝ) ≤ C₁ * ((N / d : ℕ) : ℝ) :=
          (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
            (hlin _ (by exact_mod_cast Nat.div_pos hdN hd1))
        have hqx : ((N / d : ℕ) : ℝ) ≤ x / (d : ℝ) := by
          rw [le_div_iff₀ (by exact_mod_cast (by omega : 0 < d) : (0 : ℝ) < (d : ℝ))]
          exact (by exact_mod_cast Nat.div_mul_le_self N d :
            ((N / d : ℕ) : ℝ) * (d : ℝ) ≤ (N : ℝ)).trans (Nat.floor_le (by linarith))
        exact hlin_q.trans (mul_le_mul_of_nonneg_left hqx hC₁.le)
    _ = C₁ * x * ∑ d ∈ Icc 1 N, (r2 d : ℝ) / (d : ℝ) := by
        rw [mul_sum]; refine sum_congr rfl fun _ _ ↦ by ring
    _ ≤ C₁ * x * (C₂ * Real.log x) := mul_le_mul_of_nonneg_left (hlog x hx) (by positivity)
    _ = C₁ * C₂ * x * Real.log x := by ring

end SecondMoment

/-! ### Section 5: Relative Density on `Set ℕ`, Countable Diagonalization, and Dyadic Criterion -/

section RelativeDensity

/-- `B` has zero relative density in `A` if
`#(B ∩ A ∩ [1, ⌊x⌋]) / #(A ∩ [1, ⌊x⌋]) → 0` as `x → ∞`. -/
def HasZeroDensityIn (B A : Set ℕ) : Prop :=
  Tendsto (fun x : ℝ ↦
    ((@Finset.filter ℕ (fun n ↦ n ∈ B ∧ n ∈ A) (Classical.decPred _) (Icc 1 ⌊x⌋₊)).card : ℝ) /
    ((@Finset.filter ℕ (fun n ↦ n ∈ A) (Classical.decPred _) (Icc 1 ⌊x⌋₊)).card : ℝ))
    atTop (nhds 0)
lemma hasZeroDensityIn_def (B A : Set ℕ) : HasZeroDensityIn B A =
    Tendsto (fun x : ℝ ↦
      ((@Finset.filter ℕ (fun n ↦ n ∈ B ∧ n ∈ A) (Classical.decPred _) (Icc 1 ⌊x⌋₊)).card : ℝ) /
      ((@Finset.filter ℕ (fun n ↦ n ∈ A) (Classical.decPred _) (Icc 1 ⌊x⌋₊)).card : ℝ))
      atTop (nhds 0) := rfl
/-- Characterization of `HasZeroDensityIn B A` with arbitrary decidability instances. -/
theorem hasZeroDensityIn_iff_filter (B A : Set ℕ) [DecidablePred (· ∈ B)] [DecidablePred (· ∈ A)] :
    HasZeroDensityIn B A ↔ Tendsto (fun x : ℝ ↦
      (((Icc 1 ⌊x⌋₊).filter (fun n ↦ n ∈ B ∧ n ∈ A)).card : ℝ) /
      (((Icc 1 ⌊x⌋₊).filter (fun n ↦ n ∈ A)).card : ℝ)) atTop (nhds 0) := by
  rw [hasZeroDensityIn_def]
  exact tendsto_congr fun _ ↦ by
    congr 2 <;> exact congrArg Finset.card (filter_congr_decidable _ _ _)
/-- `S` has full relative density (`1`) in `A` if `S ⊆ A` and `A \ S` has zero relative density
in `A`. -/
def HasFullDensityIn (S A : Set ℕ) : Prop := S ⊆ A ∧ HasZeroDensityIn (A \ S) A
lemma hasFullDensityIn_def (S A : Set ℕ) :
    HasFullDensityIn S A = (S ⊆ A ∧ HasZeroDensityIn (A \ S) A) := rfl
private lemma tendsto_card_filter_Icc_atTop_of_infinite {A : Set ℕ} [DecidablePred (· ∈ A)]
    (hA : A.Infinite) :
    Tendsto (fun x : ℝ ↦ (((Icc 1 ⌊x⌋₊).filter (· ∈ A)).card : ℝ)) atTop atTop := by
  rw [tendsto_atTop_atTop]; intro b; set m : ℕ := ⌈max b 0⌉₊
  obtain ⟨F, hFA, hFcard⟩ := (hA.sdiff (Set.finite_singleton 0)).exists_subset_card_eq m
  refine ⟨((F.sup id : ℕ) : ℝ), fun x hx ↦ ?_⟩
  have hsub : F ⊆ (Icc 1 ⌊x⌋₊).filter (· ∈ A) := by
    intro n hn; have hnA0 : n ∈ A \ {0} := hFA hn
    have hn1 : 1 ≤ n := by have : n ≠ 0 := hnA0.2; omega
    have hfl : F.sup id ≤ ⌊x⌋₊ := (Nat.le_floor_iff ((Nat.cast_nonneg _).trans hx)).mpr hx
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hn1, (le_sup (f := id) hn).trans hfl⟩, hnA0.1⟩
  have hle : (m : ℝ) ≤ (((Icc 1 ⌊x⌋₊).filter (· ∈ A)).card : ℝ) := by
    rw [← hFcard]; exact_mod_cast card_le_card hsub
  exact (le_max_left b 0).trans ((Nat.le_ceil (max b 0)).trans hle)
@[simp] lemma hasZeroDensityIn_empty (A : Set ℕ) : HasZeroDensityIn ∅ A := by
  classical
  rw [hasZeroDensityIn_iff_filter]; simp
/-- Every finite set `B` has zero relative density in any infinite set `A ⊆ ℕ`. -/
theorem hasZeroDensityIn_of_finite {B A : Set ℕ} (hA : A.Infinite) (hB : B.Finite) :
    HasZeroDensityIn B A := by
  classical
  rw [hasZeroDensityIn_iff_filter]
  have hlim : Tendsto
      (fun x : ℝ ↦ (hB.toFinset.card : ℝ) / (((Icc 1 ⌊x⌋₊).filter (· ∈ A)).card : ℝ))
      atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_card_filter_Icc_atTop_of_infinite hA)
  refine squeeze_zero (fun _ ↦ by positivity) (fun x ↦ ?_) hlim
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast card_le_card (show (Icc 1 ⌊x⌋₊).filter (fun n ↦ n ∈ B ∧ n ∈ A) ⊆ hB.toFinset
    from fun _ hn ↦ hB.mem_toFinset.mpr (mem_filter.mp hn).2.1)
/-- Monotonicity of `HasZeroDensityIn`. -/
theorem hasZeroDensityIn_mono {B₁ B₂ A : Set ℕ} (hsub : B₁ ⊆ B₂) (h₂ : HasZeroDensityIn B₂ A) :
    HasZeroDensityIn B₁ A := by
  classical
  rw [hasZeroDensityIn_iff_filter] at h₂ ⊢
  refine squeeze_zero (fun _ ↦ by positivity) (fun x ↦ ?_) h₂
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast card_le_card fun _ hn ↦ by
    rcases mem_filter.mp hn with ⟨hI, h1, hA⟩; exact mem_filter.mpr ⟨hI, hsub h1, hA⟩
/-- Finite unions preserve relative zero density. -/
theorem hasZeroDensityIn_union {B₁ B₂ A : Set ℕ} (h₁ : HasZeroDensityIn B₁ A)
    (h₂ : HasZeroDensityIn B₂ A) : HasZeroDensityIn (B₁ ∪ B₂) A := by
  classical
  rw [hasZeroDensityIn_iff_filter] at h₁ h₂ ⊢
  refine squeeze_zero (fun _ ↦ by positivity) (fun x ↦ ?_) (by simpa using h₁.add h₂)
  rw [← add_div]; refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hsub : (Icc 1 ⌊x⌋₊).filter (fun n ↦ n ∈ B₁ ∪ B₂ ∧ n ∈ A) ⊆
      (Icc 1 ⌊x⌋₊).filter (fun n ↦ n ∈ B₁ ∧ n ∈ A) ∪
      (Icc 1 ⌊x⌋₊).filter (fun n ↦ n ∈ B₂ ∧ n ∈ A) := by
    intro _ hn; rcases mem_filter.mp hn with ⟨hI, hB, hA⟩
    rcases hB with hB1 | hB2
    · exact mem_union_left _ (mem_filter.mpr ⟨hI, hB1, hA⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hI, hB2, hA⟩)
  exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
@[simp] lemma hasFullDensityIn_self (A : Set ℕ) : HasFullDensityIn A A :=
  ⟨Set.Subset.rfl, by rw [Set.sdiff_self]; exact hasZeroDensityIn_empty A⟩
/-- Finite intersections preserve full relative density. -/
theorem hasFullDensityIn_inter {S₁ S₂ A : Set ℕ} (h₁ : HasFullDensityIn S₁ A)
    (h₂ : HasFullDensityIn S₂ A) : HasFullDensityIn (S₁ ∩ S₂) A := by
  refine ⟨Set.inter_subset_left.trans h₁.1, ?_⟩
  rw [Set.sdiff_inter]; exact hasZeroDensityIn_union h₁.2 h₂.2

/-- For an infinite set `A` and `S ⊆ A`, `HasFullDensityIn S A` holds iff
`#(S ∩ [1, ⌊x⌋]) / #(A ∩ [1, ⌊x⌋]) → 1` as `x → ∞`. -/
theorem hasFullDensityIn_iff_tendsto_one {S A : Set ℕ} [DecidablePred (· ∈ S)]
    [DecidablePred (· ∈ A)] (hA : A.Infinite) (hSA : S ⊆ A) :
    HasFullDensityIn S A ↔
      Tendsto
        (fun x : ℝ ↦
          (((Icc 1 ⌊x⌋₊).filter (· ∈ S)).card : ℝ) / (((Icc 1 ⌊x⌋₊).filter (· ∈ A)).card : ℝ))
        atTop (nhds 1) := by
  classical
  rw [hasFullDensityIn_def, and_iff_right hSA, hasZeroDensityIn_iff_filter]
  have hev_pos : ∀ᶠ x : ℝ in atTop, 0 < (((Icc 1 ⌊x⌋₊).filter (· ∈ A)).card : ℝ) :=
    (tendsto_atTop.mp (tendsto_card_filter_Icc_atTop_of_infinite hA) 1).mono fun _ hx ↦ by linarith
  have hsum_eq (x : ℝ) :
      (((Icc 1 ⌊x⌋₊).filter (· ∈ S)).card : ℝ) +
      (((Icc 1 ⌊x⌋₊).filter (fun n ↦ n ∈ A \ S ∧ n ∈ A)).card : ℝ) =
      (((Icc 1 ⌊x⌋₊).filter (· ∈ A)).card : ℝ) := by
    have hdisj : Disjoint ((Icc 1 ⌊x⌋₊).filter (· ∈ S))
        ((Icc 1 ⌊x⌋₊).filter (fun n ↦ n ∈ A \ S ∧ n ∈ A)) := by
      rw [disjoint_left]; intro _ h1 h2; exact (mem_filter.mp h2).2.1.2 (mem_filter.mp h1).2
    have hunion : (Icc 1 ⌊x⌋₊).filter (· ∈ S) ∪
        (Icc 1 ⌊x⌋₊).filter (fun n ↦ n ∈ A \ S ∧ n ∈ A) = (Icc 1 ⌊x⌋₊).filter (· ∈ A) := by
      ext n; simp only [mem_union, mem_filter, Set.mem_sdiff]
      constructor
      · rintro (⟨hI, hnS⟩ | ⟨hI, ⟨hnA, _⟩, _⟩); · exact ⟨hI, hSA hnS⟩
        exact ⟨hI, hnA⟩
      · rintro ⟨hI, hnA⟩; by_cases hnS : n ∈ S
        · exact Or.inl ⟨hI, hnS⟩
        · exact Or.inr ⟨hI, ⟨hnA, hnS⟩, hnA⟩
    exact_mod_cast (by rw [← card_union_of_disjoint hdisj, hunion] :
      ((Icc 1 ⌊x⌋₊).filter (· ∈ S)).card +
      ((Icc 1 ⌊x⌋₊).filter (fun n ↦ n ∈ A \ S ∧ n ∈ A)).card = ((Icc 1 ⌊x⌋₊).filter (· ∈ A)).card)
  have hev_eq :
      (fun x : ℝ ↦ (((Icc 1 ⌊x⌋₊).filter (· ∈ S)).card : ℝ) /
        (((Icc 1 ⌊x⌋₊).filter (· ∈ A)).card : ℝ)) =ᶠ[atTop]
      (fun x : ℝ ↦ 1 - (((Icc 1 ⌊x⌋₊).filter (fun n ↦ n ∈ A \ S ∧ n ∈ A)).card : ℝ) /
        (((Icc 1 ⌊x⌋₊).filter (· ∈ A)).card : ℝ)) := by
    filter_upwards [hev_pos] with x hx; have hs := hsum_eq x; field_simp [hx.ne']; linarith
  constructor
  · intro h0; refine Tendsto.congr' hev_eq.symm ?_
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
  · intro h1; have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub h1
    rw [sub_self] at hsub; exact hsub.congr' (hev_eq.mono fun _ hx ↦ by linarith)

/-- No infinite set has zero relative density in itself. -/
theorem not_hasZeroDensityIn_self {A : Set ℕ} (hA : A.Infinite) : ¬ HasZeroDensityIn A A := by
  classical
  rw [hasZeroDensityIn_iff_filter]; intro h0
  have hev_pos : ∀ᶠ x : ℝ in atTop, 0 < (((Icc 1 ⌊x⌋₊).filter (· ∈ A)).card : ℝ) :=
    (tendsto_atTop.mp (tendsto_card_filter_Icc_atTop_of_infinite hA) 1).mono fun _ hx ↦ by linarith
  have h1 : Tendsto (fun x : ℝ ↦
      (((Icc 1 ⌊x⌋₊).filter (fun n ↦ n ∈ A ∧ n ∈ A)).card : ℝ) /
      (((Icc 1 ⌊x⌋₊).filter (fun n ↦ n ∈ A)).card : ℝ)) atTop (nhds 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev_pos] with x hx
    rw [show (Icc 1 ⌊x⌋₊).filter (fun n ↦ n ∈ A ∧ n ∈ A) = (Icc 1 ⌊x⌋₊).filter (· ∈ A) by
      ext n; simp, div_self hx.ne']
  have := tendsto_nhds_unique h0 h1; norm_num at this

/-- Positive witness: there exist infinite sets `B, A ⊆ ℕ` with `HasZeroDensityIn B A`. -/
theorem exists_hasZeroDensityIn :
    ∃ B A : Set ℕ, A.Infinite ∧ B.Infinite ∧ HasZeroDensityIn B A := by
  classical
  refine ⟨{n : ℕ | ∃ k : ℕ, n = k ^ 2}, Set.univ, Set.infinite_univ,
    Set.infinite_of_injective_forall_mem (Nat.pow_left_injective two_ne_zero)
      (fun k ↦ ⟨k, rfl⟩), ?_⟩
  rw [hasZeroDensityIn_iff_filter]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_
    (tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop :
      Tendsto (fun x : ℝ ↦ Real.sqrt 2 / Real.sqrt x) atTop (nhds 0))
  filter_upwards [eventually_ge_atTop (4 : ℝ)] with x hx
  set N := ⌊x⌋₊
  have hN1 : 1 ≤ N := (Nat.le_floor_iff (by linarith)).mpr (by norm_num; linarith)
  have hden : (((Icc 1 N).filter (fun n ↦ n ∈ (Set.univ : Set ℕ))).card : ℝ) = (N : ℝ) := by
    simp [Nat.card_Icc]
  have hsub : (Icc 1 N).filter
      (fun n ↦ n ∈ {m : ℕ | ∃ k : ℕ, m = k ^ 2} ∧ n ∈ (Set.univ : Set ℕ)) ⊆
      (Icc 1 (Nat.sqrt N)).image (fun k ↦ k ^ 2) := by
    intro _ hn; rcases mem_filter.mp hn with ⟨hI, ⟨k, rfl⟩, _⟩
    rcases mem_Icc.mp hI with ⟨hk1, hkN⟩
    have hkpos : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with rfl | hpos
      · simp at hk1
      · exact hpos
    exact mem_image.mpr ⟨k, mem_Icc.mpr ⟨hkpos, Nat.le_sqrt.mpr (by simpa [sq] using hkN)⟩, rfl⟩
  have hcard : ((Icc 1 N).filter
      (fun n ↦ n ∈ {m : ℕ | ∃ k : ℕ, m = k ^ 2} ∧ n ∈ (Set.univ : Set ℕ))).card ≤ Nat.sqrt N :=
    ((card_le_card hsub).trans Finset.card_image_le).trans_eq (by simp [Nat.card_Icc])
  have hnum : (((Icc 1 N).filter
      (fun n ↦ n ∈ {m : ℕ | ∃ k : ℕ, m = k ^ 2} ∧ n ∈ (Set.univ : Set ℕ))).card : ℝ) ≤
      Real.sqrt (N : ℝ) := by
    refine ((Nat.cast_le (α := ℝ)).mpr hcard).trans ?_
    rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    exact_mod_cast (by simpa [sq] using Nat.sqrt_le N : Nat.sqrt N ^ 2 ≤ N)
  rw [hden]
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hNx : x / 2 ≤ (N : ℝ) := by linarith [Nat.lt_floor_add_one x]
  have hratio : Real.sqrt (N : ℝ) / (N : ℝ) = 1 / Real.sqrt (N : ℝ) := by
    have hne : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hNpos).ne'
    field_simp [hNpos.ne', hne]; nlinarith [Real.mul_self_sqrt hNpos.le]
  calc _ ≤ Real.sqrt (N : ℝ) / (N : ℝ) := div_le_div_of_nonneg_right hnum hNpos.le
    _ = 1 / Real.sqrt (N : ℝ) := hratio
    _ ≤ 1 / Real.sqrt (x / 2) :=
        one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_le_sqrt hNx)
    _ = Real.sqrt 2 / Real.sqrt x := by rw [Real.sqrt_div (by linarith), one_div_div]

/-- Negative witness: there exist sets `B, A ⊆ ℕ` with `A` infinite and `¬ HasZeroDensityIn B A`.
-/
theorem exists_not_hasZeroDensityIn : ∃ B A : Set ℕ, A.Infinite ∧ ¬ HasZeroDensityIn B A :=
  ⟨sumTwoSqSet, sumTwoSqSet, infinite_sumTwoSqSet, not_hasZeroDensityIn_self infinite_sumTwoSqSet⟩

/-- **Countable diagonalization for zero relative density**: given a countable family `E k` of
sets of relative density `0` in `A`, there exists a single set `E_all` of relative density `0` in
`A` containing each `E k` up to finitely many exceptions. -/
theorem exists_hasZeroDensityIn_of_countable {A : Set ℕ} {E : ℕ → Set ℕ}
    (hE : ∀ k, HasZeroDensityIn (E k) A) :
    ∃ E_all : Set ℕ, HasZeroDensityIn E_all A ∧ ∀ k, (E k \ E_all).Finite := by
  classical
  let U : ℕ → Set ℕ := fun k ↦ ⋃ i ≤ k, E i
  have hU_mono : Monotone U := fun _ _ hab _ hn ↦ by
    rcases Set.mem_iUnion₂.mp hn with ⟨i, hia, hni⟩
    exact Set.mem_iUnion₂.mpr ⟨i, hia.trans hab, hni⟩
  have hU_zero : ∀ k, HasZeroDensityIn (U k) A := by
    intro k; induction k with
    | zero => rw [show U 0 = E 0 by ext n; simp [U]]; exact hE 0
    | succ k ih =>
      have hUs : U (k + 1) = U k ∪ E (k + 1) := by
        ext n; simp only [U, Set.mem_iUnion, Set.mem_union, exists_prop]
        constructor
        · rintro ⟨i, hi, hni⟩; rcases Nat.of_le_succ hi with hle | rfl
          · exact Or.inl ⟨i, hle, hni⟩
          · exact Or.inr hni
        · rintro (⟨i, hi, hni⟩ | hn); · exact ⟨i, hi.trans (Nat.le_succ k), hni⟩
          exact ⟨k + 1, le_rfl, hn⟩
      rw [hUs]; exact hasZeroDensityIn_union ih (hE (k + 1))
  have hthresh : ∀ k : ℕ, ∃ M : ℕ, ∀ x : ℝ, (M : ℝ) ≤ x →
      (((Icc 1 ⌊x⌋₊).filter (fun n ↦ n ∈ U k ∧ n ∈ A)).card : ℝ) /
      (((Icc 1 ⌊x⌋₊).filter (fun n ↦ n ∈ A)).card : ℝ) < 1 / ((k : ℝ) + 1) := by
    intro k
    rcases Metric.tendsto_atTop.mp ((hasZeroDensityIn_iff_filter (U k) A).mp (hU_zero k))
      (1 / ((k : ℝ) + 1)) (by positivity) with ⟨X, hX⟩
    refine ⟨⌈max X 0⌉₊, fun x hx ↦ ?_⟩
    have hdist := hX x ((le_max_left X 0).trans ((Nat.le_ceil _).trans hx))
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
  let step : ℕ → ℕ := fun k ↦ Classical.choose (hthresh k)
  have hstep := fun k ↦ Classical.choose_spec (hthresh k)
  let N : ℕ → ℕ := Nat.rec (step 0) (fun k prev ↦ max (prev + 1) (step (k + 1)))
  have hN_strict : StrictMono N := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self (N k)) (le_max_left _ _)
  have hstep_le_N : ∀ k, step k ≤ N k := fun k ↦ by cases k with
    | zero => exact le_rfl
    | succ _ => exact le_max_right _ _
  let E_all : Set ℕ := ⋃ j : ℕ, U j ∩ Set.Ici (N j)
  refine ⟨E_all, ?_, ?_⟩
  · rw [hasZeroDensityIn_iff_filter, Metric.tendsto_atTop]; intro ε hε
    obtain ⟨M₀, hM₀⟩ := exists_nat_one_div_lt hε
    refine ⟨Nat.cast (N M₀), fun x hx ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    have hex_gt : ∃ j : ℕ, x < Nat.cast (N j) := by
      refine ⟨⌊max x 0⌋₊ + 1, ?_⟩
      have h1 : x < ((⌊max x 0⌋₊ + 1 : ℕ) : ℝ) :=
        (le_max_left x 0).trans_lt (by simpa using Nat.lt_floor_add_one (max x 0))
      exact h1.trans_le (Nat.cast_le.mpr (hN_strict.id_le _))
    set j₀ : ℕ := Nat.find hex_gt
    have hj₀_gt : x < Nat.cast (N j₀) := Nat.find_spec hex_gt
    have hj₀_pos : 0 < j₀ := by
      by_contra h0; have hj0 : j₀ = 0 := by omega
      have hle : (Nat.cast (N 0) : ℝ) ≤ Nat.cast (N M₀) :=
        Nat.cast_le.mpr (hN_strict.monotone (Nat.zero_le M₀))
      rw [hj0] at hj₀_gt; linarith
    set m : ℕ := j₀ - 1
    have hjm : m + 1 = j₀ := by omega
    have hm_le : (Nat.cast (N m) : ℝ) ≤ x := by
      by_contra hlt; exact Nat.find_min hex_gt (by omega : m < j₀) (not_le.mp hlt)
    have hM₀_le_m : M₀ ≤ m := by
      by_contra hlt
      have hNj : (Nat.cast (N j₀) : ℝ) ≤ Nat.cast (N M₀) :=
        Nat.cast_le.mpr (hN_strict.monotone (by omega))
      linarith
    have hsub : (Icc 1 ⌊x⌋₊).filter (fun n ↦ n ∈ E_all ∧ n ∈ A) ⊆
        (Icc 1 ⌊x⌋₊).filter (fun n ↦ n ∈ U m ∧ n ∈ A) := by
      intro n hn; rcases mem_filter.mp hn with ⟨hI, hEall, hA⟩
      rcases Set.mem_iUnion.mp hEall with ⟨j, hjU, hjN⟩
      have hnx : (n : ℝ) ≤ x :=
        (by exact_mod_cast (mem_Icc.mp hI).2 : (n : ℝ) ≤ (⌊x⌋₊ : ℝ)).trans
          (Nat.floor_le ((Nat.cast_nonneg (N m)).trans hm_le))
      have hNj_lt : N j < N (m + 1) := by
        have h1 : (Nat.cast (N j) : ℝ) < Nat.cast (N (m + 1)) := by
          rw [hjm]
          exact ((Nat.cast_le.mpr hjN : (Nat.cast (N j) : ℝ) ≤ (n : ℝ)).trans hnx).trans_lt hj₀_gt
        exact Nat.cast_lt.mp h1
      have hjm_le : j ≤ m := Nat.lt_succ_iff.mp (hN_strict.lt_iff_lt.mp hNj_lt)
      exact mem_filter.mpr ⟨hI, hU_mono hjm_le hjU, hA⟩
    have hle_ratio :
        (((Icc 1 ⌊x⌋₊).filter (fun n ↦ n ∈ E_all ∧ n ∈ A)).card : ℝ) /
        (((Icc 1 ⌊x⌋₊).filter (fun n ↦ n ∈ A)).card : ℝ) ≤
        (((Icc 1 ⌊x⌋₊).filter (fun n ↦ n ∈ U m ∧ n ∈ A)).card : ℝ) /
        (((Icc 1 ⌊x⌋₊).filter (fun n ↦ n ∈ A)).card : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast card_le_card hsub) (Nat.cast_nonneg _)
    have hlt_m := hstep m x ((Nat.cast_le.mpr (hstep_le_N m)).trans hm_le)
    have hinv : 1 / ((m : ℝ) + 1) ≤ 1 / ((M₀ : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hM₀_le_m)
    linarith
  · intro k; refine (Set.finite_Iio (N k)).subset fun n hn ↦ ?_; change n < N k
    exact lt_of_not_ge fun hge ↦
      hn.2 (Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion₂.mpr ⟨k, le_rfl, hn.1⟩, hge⟩)
/-- **Countable diagonalization for full relative density**: given a countable family `S k` of
sets of full relative density in `A`, there exists `S_all` of full relative density in `A`
contained in each `S k` up to finitely many exceptions. -/
theorem exists_hasFullDensityIn_of_countable {A : Set ℕ} {S : ℕ → Set ℕ}
    (hS : ∀ k, HasFullDensityIn (S k) A) :
    ∃ S_all : Set ℕ, HasFullDensityIn S_all A ∧ ∀ k, (S_all \ S k).Finite := by
  obtain ⟨E_all, hE_zero, hE_fin⟩ :=
    exists_hasZeroDensityIn_of_countable (A := A) (E := fun k ↦ A \ S k) fun k ↦ (hS k).2
  refine ⟨A \ E_all, ⟨Set.sdiff_subset, ?_⟩, fun k ↦ ?_⟩
  · refine hasZeroDensityIn_mono ?_ hE_zero
    intro n hn; exact Classical.byContradiction fun hne ↦ hn.2 ⟨hn.1, hne⟩
  · rw [show (A \ E_all) \ S k = (A \ S k) \ E_all by ext n; simp only [Set.mem_sdiff]; tauto]
    exact hE_fin k
private lemma sqrt_nat_le_two_pow_sub_half (K : ℕ) :
    Real.sqrt (K : ℝ) ≤ (2 : ℝ) ^ (K - K / 2) := by
  set r := K - K / 2; rw [Real.sqrt_le_left (by positivity)]
  have hnat : K ≤ (2 ^ r) ^ 2 := by
    calc K ≤ 2 ^ K := Nat.lt_two_pow_self.le
      _ ≤ 2 ^ (2 * r) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = (2 ^ r) ^ 2 := by rw [mul_comm, pow_mul]
  exact_mod_cast hnat

private lemma sum_two_pow_div_sqrt_le (K : ℕ) (hK : 1 ≤ K) :
    ∑ k ∈ Icc 1 K, (2 : ℝ) ^ k / Real.sqrt (k : ℝ) ≤ 6 * ((2 : ℝ) ^ K / Real.sqrt (K : ℝ)) := by
  set M := K / 2; set r := K - M
  have hsplit : Icc 1 K = Icc 1 M ∪ Icc (M + 1) K := by
    ext k; simp only [mem_Icc, mem_union]; omega
  have hdisj : Disjoint (Icc 1 M) (Icc (M + 1) K) := by
    rw [disjoint_left]; intro _ h1 h2; simp only [mem_Icc] at h1 h2; omega
  rw [hsplit, sum_union hdisj]
  have hgeom (m : ℕ) : ∑ k ∈ range (m + 1), (2 : ℝ) ^ k = (2 : ℝ) ^ (m + 1) - 1 := by
    rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]; norm_num
  have hKpos : (0 : ℝ) < Real.sqrt (K : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < K))
  have hpart1 : ∑ k ∈ Icc 1 M, (2 : ℝ) ^ k / Real.sqrt (k : ℝ) ≤
      2 * ((2 : ℝ) ^ K / Real.sqrt (K : ℝ)) := by
    have hle1 : ∑ k ∈ Icc 1 M, (2 : ℝ) ^ k / Real.sqrt (k : ℝ) ≤
        ∑ k ∈ range (M + 1), (2 : ℝ) ^ k := by
      refine (sum_le_sum fun k hk ↦ ?_).trans (sum_le_sum_of_subset_of_nonneg
        (fun _ hk ↦ mem_range.mpr (by have := (mem_Icc.mp hk).2; omega)) fun _ _ _ ↦ by positivity)
      have hk1 : (1 : ℝ) ≤ Real.sqrt (k : ℝ) := by
        rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)]
        have : 1 ≤ k := (mem_Icc.mp hk).1; exact_mod_cast (by omega : 1 ^ 2 ≤ k)
      exact _root_.div_le_self (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k) hk1
    rw [hgeom M] at hle1
    have h2K : (2 : ℝ) ^ (M + 1) * Real.sqrt (K : ℝ) ≤ 2 * (2 : ℝ) ^ K := by
      calc (2 : ℝ) ^ (M + 1) * Real.sqrt (K : ℝ) ≤ (2 : ℝ) ^ (M + 1) * (2 : ℝ) ^ r :=
            mul_le_mul_of_nonneg_left (sqrt_nat_le_two_pow_sub_half K) (by positivity)
        _ = 2 * ((2 : ℝ) ^ M * (2 : ℝ) ^ r) := by rw [pow_succ]; ring
        _ = 2 * (2 : ℝ) ^ K := by rw [← pow_add, show M + r = K by omega]
    linarith [(le_div_iff₀ hKpos).mpr h2K |>.trans_eq (mul_div_assoc' _ _ _).symm]
  have hpart2 : ∑ k ∈ Icc (M + 1) K, (2 : ℝ) ^ k / Real.sqrt (k : ℝ) ≤
      4 * ((2 : ℝ) ^ K / Real.sqrt (K : ℝ)) := by
    have hstep : ∑ k ∈ Icc (M + 1) K, (2 : ℝ) ^ k / Real.sqrt (k : ℝ) ≤
        ∑ k ∈ Icc (M + 1) K, (2 : ℝ) ^ k * (Real.sqrt 2 / Real.sqrt (K : ℝ)) := by
      refine sum_le_sum fun k hk ↦ ?_
      have hk1 : M + 1 ≤ k := (mem_Icc.mp hk).1
      have hsq : Real.sqrt (K : ℝ) ≤ Real.sqrt 2 * Real.sqrt (k : ℝ) := by
        rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
        exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : K ≤ 2 * k))
      have hkpos : (0 : ℝ) < Real.sqrt (k : ℝ) :=
        Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < k))
      rw [div_eq_mul_inv]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [inv_eq_one_div, div_le_div_iff₀ hkpos hKpos, one_mul]; linarith
    have hle2 : ∑ k ∈ Icc (M + 1) K, (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (K + 1) := by
      have hsub : Icc (M + 1) K ⊆ range (K + 1) := fun _ hk ↦
        mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hk).2)
      linarith [(sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans_eq (hgeom K)]
    have hsq2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    calc _ ≤ (∑ k ∈ Icc (M + 1) K, (2 : ℝ) ^ k) * (Real.sqrt 2 / Real.sqrt (K : ℝ)) := by
          rw [sum_mul]; exact hstep
      _ ≤ (2 : ℝ) ^ (K + 1) * (2 / Real.sqrt (K : ℝ)) :=
          (mul_le_mul_of_nonneg_right hle2 (by positivity)).trans
            (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsq2 hKpos.le) (by positivity))
      _ = 4 * ((2 : ℝ) ^ K / Real.sqrt (K : ℝ)) := by rw [pow_succ]; ring
  linarith
private lemma dyadic_ratio_lt {num den C₀ c ε T : ℝ} {M₁ : ℕ}
    (hc : 0 < c) (hC₀ : 0 ≤ C₀) (hT : 0 < T) (hden_ge : (c / Real.sqrt 2) * T ≤ den)
    (hnum_le : num ≤ C₀ + 6 * (c * ε / (12 * Real.sqrt 2)) * T)
    (hT_inv : 1 / T ≤ 1 / (M₁ : ℝ)) (hC₀_lt : (C₀ * Real.sqrt 2 / c) / (M₁ : ℝ) < ε / 2)
    (hε : 0 < ε) : num / den < ε := by
  have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hden_pos : 0 < (c / Real.sqrt 2) * T := by positivity
  have hrhs_nn : 0 ≤ C₀ + 6 * (c * ε / (12 * Real.sqrt 2)) * T := by positivity
  have h1 : num / den ≤ (C₀ + 6 * (c * ε / (12 * Real.sqrt 2)) * T) / ((c / Real.sqrt 2) * T) :=
    (div_le_div_of_nonneg_right hnum_le (hden_pos.le.trans hden_ge)).trans
      (div_le_div_of_nonneg_left hrhs_nn hden_pos hden_ge)
  have h2 : (C₀ + 6 * (c * ε / (12 * Real.sqrt 2)) * T) / ((c / Real.sqrt 2) * T) =
      (C₀ * Real.sqrt 2 / c) * (1 / T) + ε / 2 := by
    field_simp [hc.ne', hsq2.ne', hT.ne']; ring
  have h3 : (C₀ * Real.sqrt 2 / c) * (1 / T) ≤ (C₀ * Real.sqrt 2 / c) / (M₁ : ℝ) :=
    (mul_le_mul_of_nonneg_left hT_inv (by positivity)).trans_eq (mul_one_div _ _)
  linarith
/-- **Dyadic block criterion for relative density zero**: if `A` has Landau-scale counting lower
bound `#(A ∩ [1, ⌊x⌋]) ≥ c x / √(log x)` eventually and `B k ⊆ A ∩ [2 ^ k, 2 ^ (k + 1))`
satisfies `#(B k) = o(2 ^ k / √k)`, then `⋃ k, B k` has relative density `0` in `A`. -/
theorem hasZeroDensityIn_of_dyadic {A : Set ℕ} {B : ℕ → Set ℕ}
    [DecidablePred (· ∈ A)] [∀ k, DecidablePred (· ∈ B k)]
    (hA : ∃ c > 0, ∀ᶠ x : ℝ in atTop,
      c * x / Real.sqrt (Real.log x) ≤ (((Icc 1 ⌊x⌋₊).filter (· ∈ A)).card : ℝ))
    (hB_sub : ∀ k, B k ⊆ {n ∈ A | 2 ^ k ≤ n ∧ n < 2 ^ (k + 1)})
    (hB_tendsto : Tendsto (fun k : ℕ ↦
      (((Ico (2 ^ k) (2 ^ (k + 1))).filter (· ∈ B k)).card : ℝ) /
      ((2 : ℝ) ^ k / Real.sqrt (k : ℝ))) atTop (nhds 0)) :
    HasZeroDensityIn (⋃ k, B k) A := by
  classical
  rw [hasZeroDensityIn_iff_filter, Metric.tendsto_atTop]
  rcases hA with ⟨c, hc, hA_ev⟩; rcases eventually_atTop.mp hA_ev with ⟨X₁, hX₁⟩
  have hlog2_lt : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]; linarith [Real.exp_one_gt_d9]
  intro ε hε; set δ : ℝ := c * ε / (12 * Real.sqrt 2); have hδ : 0 < δ := by positivity
  rcases Metric.tendsto_atTop.mp hB_tendsto δ hδ with ⟨K₀', hK₀'⟩; set K₀ : ℕ := max K₀' 1
  have hK₀ : ∀ k, K₀ ≤ k →
      (((Ico (2 ^ k) (2 ^ (k + 1))).filter (· ∈ B k)).card : ℝ) ≤
        δ * ((2 : ℝ) ^ k / Real.sqrt (k : ℝ)) := by
    intro k hk; have hdist := hK₀' k ((le_max_left K₀' 1).trans hk)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
    have hk1 : 1 ≤ k := (le_max_right K₀' 1).trans hk
    have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    exact ((div_lt_iff₀ (_root_.div_pos (pow_pos (by norm_num : (0 : ℝ) < 2) k)
      (Real.sqrt_pos.mpr hkR))).mp hdist).le
  set C₀ : ℝ := ∑ k ∈ range K₀, (((Ico (2 ^ k) (2 ^ (k + 1))).filter (· ∈ B k)).card : ℝ)
  have hC₀_nonneg : 0 ≤ C₀ := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  obtain ⟨M₁', hM₁'⟩ := exists_nat_gt (2 * (C₀ * Real.sqrt 2 / c) / ε); set M₁ : ℕ := max M₁' 1
  have hM₁_pos : (0 : ℝ) < (M₁ : ℝ) := by exact_mod_cast (by omega : 0 < M₁)
  have hC₀_bound : (C₀ * Real.sqrt 2 / c) / (M₁ : ℝ) < ε / 2 := by
    have hlt : 2 * (C₀ * Real.sqrt 2 / c) / ε < (M₁ : ℝ) :=
      hM₁'.trans_le (by exact_mod_cast le_max_left M₁' 1)
    rw [div_lt_iff₀ hM₁_pos]; linarith [(div_lt_iff₀ hε).mp hlt]
  set K_min : ℕ := max K₀ (2 * M₁)
  refine ⟨max (max X₁ 4) ((2 : ℝ) ^ K_min), fun x hx ↦ ?_⟩
  have hxX₁ : X₁ ≤ x := (le_max_left X₁ 4).trans ((le_max_left _ _).trans hx)
  have hx4 : 4 ≤ x := (le_max_right X₁ 4).trans ((le_max_left _ _).trans hx)
  have hx2K : (2 : ℝ) ^ K_min ≤ x := (le_max_right _ _).trans hx
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  set N := ⌊x⌋₊
  have hN4 : 4 ≤ N := (Nat.le_floor_iff (by linarith)).mpr (by norm_num; linarith)
  have hN0 : N ≠ 0 := by omega
  set K := Nat.log 2 N
  have hK_ge_min : K_min ≤ K := (Nat.le_log_iff_pow_le (by norm_num) hN0).mpr
    ((Nat.le_floor_iff (by linarith)).mpr (by exact_mod_cast hx2K))
  have hK_ge_K₀ : K₀ ≤ K := (le_max_left K₀ (2 * M₁)).trans hK_ge_min
  have hK_ge_2M : 2 * M₁ ≤ K := (le_max_right K₀ (2 * M₁)).trans hK_ge_min
  have hK1 : 1 ≤ K := (le_max_right K₀' 1).trans hK_ge_K₀
  have h2K_le_x : (2 : ℝ) ^ K ≤ x :=
    (by exact_mod_cast Nat.pow_log_le_self 2 hN0 : (2 : ℝ) ^ K ≤ (N : ℝ)).trans
      (Nat.floor_le (by linarith))
  have hx_lt_2K1 : x < (2 : ℝ) ^ (K + 1) := by
    have h2 : (N : ℝ) + 1 ≤ (2 : ℝ) ^ (K + 1) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.lt_pow_succ_log_self (by norm_num) N)
    linarith [Nat.lt_floor_add_one x]
  have hsqrt_logx_le : Real.sqrt (Real.log x) ≤ Real.sqrt 2 * Real.sqrt (K : ℝ) := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; refine Real.sqrt_le_sqrt ?_
    have h1 := Real.log_le_log (by linarith) hx_lt_2K1.le; rw [Real.log_pow] at h1
    have hK1_le : ((K + 1 : ℕ) : ℝ) ≤ 2 * (K : ℝ) := by exact_mod_cast (by omega : K + 1 ≤ 2 * K)
    nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  set T : ℝ := (2 : ℝ) ^ K / Real.sqrt (K : ℝ)
  have hT_pos : 0 < T := _root_.div_pos (pow_pos (by norm_num : (0 : ℝ) < 2) K)
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega)))
  set den : ℝ := (((Icc 1 N).filter (· ∈ A)).card : ℝ)
  set num : ℝ := (((Icc 1 N).filter (fun n ↦ n ∈ (⋃ k, B k) ∧ n ∈ A)).card : ℝ)
  have hden_ge : (c / Real.sqrt 2) * T ≤ den := by
    have hA_x : c * x / Real.sqrt (Real.log x) ≤ den := hX₁ x hxX₁
    have hdiv_ge : c * (2 : ℝ) ^ K / (Real.sqrt 2 * Real.sqrt (K : ℝ)) ≤
        c * x / Real.sqrt (Real.log x) :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2K_le_x hc.le) (by positivity)).trans
        (div_le_div_of_nonneg_left (by positivity)
          (Real.sqrt_pos.mpr (Real.log_pos (by linarith))) hsqrt_logx_le)
    linarith [show (c / Real.sqrt 2) * T = c * (2 : ℝ) ^ K / (Real.sqrt 2 * Real.sqrt (K : ℝ)) by
      dsimp only [T]; ring]
  have hnum_le : num ≤ C₀ + 6 * δ * T := by
    have hnum_sub : (Icc 1 N).filter (fun n ↦ n ∈ (⋃ k, B k) ∧ n ∈ A) ⊆
        (range (K + 1)).biUnion (fun k ↦ (Ico (2 ^ k) (2 ^ (k + 1))).filter (· ∈ B k)) := by
      intro n hn; rcases mem_filter.mp hn with ⟨hI, hU, _⟩
      rcases Set.mem_iUnion.mp hU with ⟨k, hnk⟩; rcases hB_sub k hnk with ⟨_, h2k, hk2⟩
      have hk_le : k ≤ K := by
        by_contra hgt
        have hge : 2 ^ (K + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
        have hnN : n ≤ N := (mem_Icc.mp hI).2
        have hNlt : N < 2 ^ (K + 1) := Nat.lt_pow_succ_log_self (by norm_num) N; omega
      exact mem_biUnion.mpr ⟨k, mem_range.mpr (Nat.lt_succ_of_le hk_le),
        mem_filter.mpr ⟨mem_Ico.mpr ⟨h2k, hk2⟩, hnk⟩⟩
    have hcard_biUnion : num ≤
        ∑ k ∈ range (K + 1), (((Ico (2 ^ k) (2 ^ (k + 1))).filter (· ∈ B k)).card : ℝ) := by
      simpa only [Nat.cast_sum] using
        (Nat.cast_le (α := ℝ)).mpr ((card_le_card hnum_sub).trans card_biUnion_le)
    have hsplit : range (K + 1) = range K₀ ∪ Icc K₀ K := by
      ext k; simp only [mem_range, mem_union, mem_Icc]; omega
    have hdisj : Disjoint (range K₀) (Icc K₀ K) := by
      rw [disjoint_left]; intro _ h1 h2
      simp only [mem_range] at h1; simp only [mem_Icc] at h2; omega
    rw [hsplit, sum_union hdisj] at hcard_biUnion
    have h1 : ∑ k ∈ Icc K₀ K, (((Ico (2 ^ k) (2 ^ (k + 1))).filter (· ∈ B k)).card : ℝ) ≤
        δ * ∑ k ∈ Icc K₀ K, (2 : ℝ) ^ k / Real.sqrt (k : ℝ) := by
      rw [mul_sum]; exact sum_le_sum fun k hk ↦ hK₀ k (mem_Icc.mp hk).1
    have h2 := (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_left (le_max_right K₀' 1))
      fun _ _ _ ↦ by positivity).trans (sum_two_pow_div_sqrt_le K hK1)
    linarith [h1.trans (mul_le_mul_of_nonneg_left h2 hδ.le)]
  have hT_inv : 1 / T ≤ 1 / (M₁ : ℝ) := by
    have hM_le : (M₁ : ℝ) ≤ (2 : ℝ) ^ (K / 2) := by
      exact_mod_cast (show M₁ ≤ K / 2 by omega).trans Nat.lt_two_pow_self.le
    have hprod : Real.sqrt (K : ℝ) * (M₁ : ℝ) ≤ (2 : ℝ) ^ K := by
      calc Real.sqrt (K : ℝ) * (M₁ : ℝ)
          ≤ (2 : ℝ) ^ (K - K / 2) * (2 : ℝ) ^ (K / 2) :=
            mul_le_mul (sqrt_nat_le_two_pow_sub_half K) hM_le hM₁_pos.le (by positivity)
        _ = (2 : ℝ) ^ K := by rw [← pow_add, show K - K / 2 + K / 2 = K by omega]
    rw [show 1 / T = Real.sqrt (K : ℝ) / (2 : ℝ) ^ K by dsimp only [T]; rw [one_div_div],
      div_le_div_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 2) K) hM₁_pos, one_mul]
    exact hprod
  exact dyadic_ratio_lt hc hC₀_nonneg hT_pos hden_ge hnum_le hT_inv hC₀_bound hε

end RelativeDensity

end Nat
