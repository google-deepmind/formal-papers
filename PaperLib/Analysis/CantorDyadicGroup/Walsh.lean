module

public import PaperLib.Analysis.CantorDyadicGroup.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Data.Nat.Bitwise
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Paley–Walsh Characters, Dirichlet Kernels, and Measure Convolution on the Cantor Dyadic Group

This file constructs the Paley–Walsh character system `(walsh k)_{k ∈ ℕ}` on the Cantor dyadic
group `CantorDyadicGroup` (`∏_{n ∈ ℕ} (ℤ / 2ℤ)`), establishes its multiplicative character and
bitwise exclusive-or identities, characterizes `dyadicSubgroup n`-coset-constant functions
(`IsCosetConst`), proves dyadic shell sign splitting and `L²(haar)` orthonormality together with
the localized dyadic Dirichlet kernel and exact finite Walsh inversion on coset-constant functions,
and develops Walsh–Fourier–Stieltjes coefficients (`measureWalshCoeff`) and finite-sum measure
convolution, multiplier, and quadratic energy identities for finite Borel measures.

## Main declarations

* `CantorDyadicGroup.walsh`: the `k`-th Paley–Walsh character
  `walsh k x = (-1) ^ (∑ i ≤ log₂ k, ((k / 2 ^ i) % 2) * (x i).val)`, together with arbitrary
  binary-prefix evaluations `walsh_eq_neg_one_pow_sum_of_lt_two_pow`,
  `walsh_eq_neg_one_pow_sum_of_eq_sum_two_pow`, and character identities `walsh_add`, `walsh_sub`,
  `walsh_xor`, `walsh_mul_self`, `walsh_sq`, and `abs_walsh`.
* `CantorDyadicGroup.IsCosetConst`: functions constant on level-`n` dyadic cosets `dyadicCoset n x`,
  closed under algebraic operations and implying local constancy, continuity, measurability, and
  integrability under any finite Borel measure, with `isCosetConst_walsh`,
  `walsh_eq_one_of_mem_dyadicFirstCoset`, `walsh_eq_neg_one_of_mem_dyadicSecondCoset`, and
  `setIntegral_dyadicCoset_walsh_eq_zero`.
* `CantorDyadicGroup.integral_walsh`, `CantorDyadicGroup.integral_walsh_mul_walsh`,
  `CantorDyadicGroup.sum_range_two_pow_walsh`, `CantorDyadicGroup.sum_range_two_pow_walsh_mul`:
  Haar expectation, `L²(haar)` orthonormality, and localized dyadic Dirichlet kernel formulas.
* `CantorDyadicGroup.walshCoeff`, `CantorDyadicGroup.IsCosetConst.walshCoeff_eq_zero`,
  `CantorDyadicGroup.IsCosetConst.eq_sum_walshCoeff_mul_walsh`: Walsh–Fourier coefficients with
  respect to `haar`, high-frequency vanishing for `k ≥ 2 ^ n`, and exact finite Walsh inversion on
  `IsCosetConst n` functions.
* `CantorDyadicGroup.measureWalshCoeff`, `CantorDyadicGroup.IsCosetConst.isCosetConst_conv_measure`,
  `CantorDyadicGroup.IsCosetConst.integral_sub_eq_sum_walsh`,
  `CantorDyadicGroup.IsCosetConst.walshCoeff_conv_measure`,
  `CantorDyadicGroup.IsCosetConst.double_integral_sub_eq_sum_walsh`: Walsh–Fourier–Stieltjes
  coefficients of finite Borel measures and the pointwise convolution expansion, multiplier
  formula, and bilinear quadratic energy identity.

## References

* Valentin Skvortsov, *Analogues of $s$-potential and $s$-energy of mass distribution on Cantor
  dyadic group and their relation to Hausdorff dimension*, arXiv:2509.12054 (2025) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace CantorDyadicGroup

/-! ### 1. Binary Digits, Bitwise Exclusive-Or, and Paley–Walsh Characters
(
 ) -/

private theorem zmod2_eq_zero_or_one : ∀ a : ZMod 2, a = 0 ∨ a = 1
  | ⟨0, _⟩ => .inl rfl
  | ⟨1, _⟩ => .inr rfl
  | ⟨n + 2, h⟩ => by change n + 2 < 2 at h; omega

private theorem div_two_pow_mod_two_eq_ite_testBit (k i : ℕ) :
    (k / 2 ^ i) % 2 = if k.testBit i then 1 else 0 := by
  induction i generalizing k with
  | zero =>
    rw [pow_zero, Nat.div_one, Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [h]
  | succ j ih =>
    rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.testBit_succ]
    exact ih (k / 2)

private theorem div_two_pow_mod_two_eq_zero_of_lt {k i : ℕ} (hk : k < 2 ^ i) :
    (k / 2 ^ i) % 2 = 0 := by
  rw [Nat.div_eq_zero_iff.mpr (.inr hk), Nat.zero_mod]

private theorem xor_eq_zero_iff {j k : ℕ} : j ^^^ k = 0 ↔ j = k := by
  refine ⟨fun h ↦ Nat.eq_of_testBit_eq fun i ↦ ?_, fun h ↦ ?_⟩
  · have hi := congrArg (fun m ↦ m.testBit i) h
    simp only [Nat.testBit_xor, Nat.zero_testBit, bne_eq_false_iff_eq] at hi
    exact hi
  · subst h
    exact Nat.eq_of_testBit_eq fun i ↦ by simp

private theorem sum_mul_two_pow_lt {m : ℕ} {d : ℕ → ℕ} (hd : ∀ i < m, d i ≤ 1) :
    (∑ i ∈ Finset.range m, d i * 2 ^ i) < 2 ^ m := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have h1 : ∑ i ∈ Finset.range n, d i * 2 ^ i < 2 ^ n := ih fun i hi ↦ hd i (Nat.lt_succ_of_lt hi)
    have h2 : d n * 2 ^ n ≤ 1 * 2 ^ n :=
      Nat.mul_le_mul_right (2 ^ n) (hd n (Nat.lt_succ_self n))
    omega

private theorem div_two_pow_mod_two_of_eq_sum {m : ℕ} {d : ℕ → ℕ}
    (hd : ∀ i < m, d i ≤ 1) {j : ℕ} (hj : j < m) :
    ((∑ i ∈ Finset.range m, d i * 2 ^ i) / 2 ^ j) % 2 = d j := by
  have hsplit : m = j + (m - j) := (Nat.add_sub_of_le hj.le).symm
  rw [hsplit, Finset.sum_range_add]
  have hlow : (∑ i ∈ Finset.range j, d i * 2 ^ i) < 2 ^ j :=
    sum_mul_two_pow_lt fun i hi ↦ hd i (hi.trans hj)
  have hrem_pos : m - j = (m - j - 1) + 1 := by omega
  have hhigh : ∑ r ∈ Finset.range (m - j), d (j + r) * 2 ^ (j + r) =
      (d j + 2 * ∑ r ∈ Finset.range (m - j - 1), d (j + (r + 1)) * 2 ^ r) * 2 ^ j := by
    calc
      ∑ r ∈ Finset.range (m - j), d (j + r) * 2 ^ (j + r) =
          (∑ r ∈ Finset.range (m - j), d (j + r) * 2 ^ r) * 2 ^ j := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [pow_add]
        ring
      _ = (d j + 2 * ∑ r ∈ Finset.range (m - j - 1), d (j + (r + 1)) * 2 ^ r) * 2 ^ j := by
        congr 1
        rw [hrem_pos, Finset.sum_range_succ', pow_zero, mul_one, add_comm, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        ring
  rw [hhigh, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlow, zero_add]
  have hdj : d j ≤ 1 := hd j hj
  omega

private theorem neg_one_pow_mul_val_add (c : ℕ) (a b : ZMod 2) :
    (-1 : ℝ) ^ (c * (a + b).val) = (-1 : ℝ) ^ (c * a.val) * (-1 : ℝ) ^ (c * b.val) := by
  have hv0 : (0 : ZMod 2).val = 0 := rfl
  have hv1 : (1 : ZMod 2).val = 1 := rfl
  have hv11 : ((1 : ZMod 2) + 1).val = 0 := rfl
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl
  · simp [hv0]
  · simp [hv0, hv1]
  · simp [hv0, hv1]
  · rw [hv11, hv1, mul_zero, pow_zero, mul_one, ← mul_pow]
    norm_num

private theorem neg_one_pow_ite_bne_mul (b₁ b₂ : Bool) (v : ℕ) :
    (-1 : ℝ) ^ ((if bne b₁ b₂ then 1 else 0) * v) =
      (-1 : ℝ) ^ ((if b₁ then 1 else 0) * v) * (-1 : ℝ) ^ ((if b₂ then 1 else 0) * v) := by
  cases b₁ <;> cases b₂
  · simp
  · simp
  · simp
  · simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, zero_mul, pow_zero, one_mul,
      ← mul_pow]
    norm_num

/-- The `k`-th Paley–Walsh character `w_k(x) = (-1) ^ (∑ i ≤ log₂ k, k_i * x_i)` on
`CantorDyadicGroup`, where `k_i = (k / 2 ^ i) % 2` is the `i`-th binary digit of `k`. -/
def walsh (k : ℕ) (x : CantorDyadicGroup) : ℝ :=
  (-1 : ℝ) ^ (∑ i ∈ Finset.range (Nat.log 2 k + 1), ((k / 2 ^ i) % 2) * (x i).val)

theorem walsh_def (k : ℕ) (x : CantorDyadicGroup) :
    walsh k x =
      (-1 : ℝ) ^ (∑ i ∈ Finset.range (Nat.log 2 k + 1), ((k / 2 ^ i) % 2) * (x i).val) := rfl

/-- For any `m` with `k < 2 ^ m`, `walsh k x` is given by summing binary-digit products over
`Finset.range m`. -/
theorem walsh_eq_neg_one_pow_sum_of_lt_two_pow {k m : ℕ} (hk : k < 2 ^ m)
    (x : CantorDyadicGroup) :
    walsh k x = (-1 : ℝ) ^ (∑ i ∈ Finset.range m, ((k / 2 ^ i) % 2) * (x i).val) := by
  rw [walsh_def]
  congr 1
  let N := max (Nat.log 2 k + 1) m
  have hlog : k < 2 ^ (Nat.log 2 k + 1) := Nat.lt_pow_succ_log_self (by decide) k
  have hsub₁ : ∑ i ∈ Finset.range (Nat.log 2 k + 1), ((k / 2 ^ i) % 2) * (x i).val =
      ∑ i ∈ Finset.range N, ((k / 2 ^ i) % 2) * (x i).val := by
    refine Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun i _ hi ↦ ?_
    have hge : Nat.log 2 k + 1 ≤ i := not_lt.mp (mt Finset.mem_range.mpr hi)
    rw [div_two_pow_mod_two_eq_zero_of_lt
      (hlog.trans_le (Nat.pow_le_pow_right (by decide) hge)), zero_mul]
  have hsub₂ : ∑ i ∈ Finset.range m, ((k / 2 ^ i) % 2) * (x i).val =
      ∑ i ∈ Finset.range N, ((k / 2 ^ i) % 2) * (x i).val := by
    refine Finset.sum_subset (Finset.range_mono (le_max_right _ _)) fun i _ hi ↦ ?_
    have hge : m ≤ i := not_lt.mp (mt Finset.mem_range.mpr hi)
    rw [div_two_pow_mod_two_eq_zero_of_lt
      (hk.trans_le (Nat.pow_le_pow_right (by decide) hge)), zero_mul]
  exact hsub₁.trans hsub₂.symm

/-- Product representation of `walsh k x` over `Finset.range m` whenever `k < 2 ^ m`. -/
theorem walsh_eq_prod_of_lt_two_pow {k m : ℕ} (hk : k < 2 ^ m) (x : CantorDyadicGroup) :
    walsh k x = ∏ i ∈ Finset.range m, (-1 : ℝ) ^ (((k / 2 ^ i) % 2) * (x i).val) := by
  rw [walsh_eq_neg_one_pow_sum_of_lt_two_pow hk x, Finset.prod_pow_eq_pow_sum]

/-- Explicit dyadic-digit evaluation of `walsh k x`: if
`k = ∑ i ∈ Finset.range (m + 1), d i * 2 ^ i` with `d i ∈ {0, 1}` for all `i ≤ m`, then
`walsh k x = (-1) ^ (∑ i ∈ Finset.range (m + 1), d i * (x i).val)`. -/
theorem walsh_eq_neg_one_pow_sum_of_eq_sum_two_pow {k m : ℕ} {d : ℕ → ℕ}
    (hk : k = ∑ i ∈ Finset.range (m + 1), d i * 2 ^ i)
    (hd : ∀ i ≤ m, d i = 0 ∨ d i = 1) (x : CantorDyadicGroup) :
    walsh k x = (-1 : ℝ) ^ (∑ i ∈ Finset.range (m + 1), d i * (x i).val) := by
  have hd_le : ∀ i < m + 1, d i ≤ 1 := fun i hi ↦ by
    rcases hd i (Nat.le_of_lt_succ hi) with h | h <;> omega
  have hlt : k < 2 ^ (m + 1) := hk ▸ sum_mul_two_pow_lt hd_le
  rw [walsh_eq_neg_one_pow_sum_of_lt_two_pow hlt x]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [hk, div_two_pow_mod_two_of_eq_sum hd_le (Finset.mem_range.mp hi)]

@[simp, grind =]
theorem walsh_zero (x : CantorDyadicGroup) : walsh 0 x = 1 := by
  rw [walsh_eq_neg_one_pow_sum_of_lt_two_pow (m := 0) (by decide) x]
  simp

@[simp, grind =]
theorem walsh_apply_zero (k : ℕ) : walsh k 0 = 1 := by
  simp [walsh_def]

/-- The `i`-th Rademacher function `walsh (2 ^ i)` evaluates to `(-1) ^ (x i).val`. -/
@[simp]
theorem walsh_two_pow (i : ℕ) (x : CantorDyadicGroup) :
    walsh (2 ^ i) x = (-1 : ℝ) ^ (x i).val := by
  have hsum : 2 ^ i = ∑ j ∈ Finset.range (i + 1), (if j = i then 1 else 0) * 2 ^ j := by
    simp
  rw [walsh_eq_neg_one_pow_sum_of_eq_sum_two_pow hsum
    (fun j _ ↦ by split_ifs <;> simp) x]
  simp

/-- Every Paley–Walsh character `walsh k` is a homomorphism from `(CantorDyadicGroup, +)` to
`(ℝ, *)`. -/
theorem walsh_add (k : ℕ) (x y : CantorDyadicGroup) :
    walsh k (x + y) = walsh k x * walsh k y := by
  have hk : k < 2 ^ (Nat.log 2 k + 1) := Nat.lt_pow_succ_log_self (by decide) k
  rw [walsh_eq_prod_of_lt_two_pow hk (x + y), walsh_eq_prod_of_lt_two_pow hk x,
    walsh_eq_prod_of_lt_two_pow hk y, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [add_apply]
  exact neg_one_pow_mul_val_add _ (x i) (y i)

/-- Negation invariance of `walsh k` on `CantorDyadicGroup`. -/
theorem walsh_neg (k : ℕ) (x : CantorDyadicGroup) : walsh k (-x) = walsh k x := by
  rw [neg_eq_self]

/-- Subtraction law `walsh k (x - y) = walsh k x * walsh k y` on `CantorDyadicGroup`. -/
theorem walsh_sub (k : ℕ) (x y : CantorDyadicGroup) :
    walsh k (x - y) = walsh k x * walsh k y := by
  rw [sub_eq_add, walsh_add]

/-- Bitwise exclusive-or on indices translates into pointwise multiplication of Paley–Walsh
characters: `walsh (j ^^^ k) x = walsh j x * walsh k x`. -/
theorem walsh_xor (j k : ℕ) (x : CantorDyadicGroup) :
    walsh (j ^^^ k) x = walsh j x * walsh k x := by
  let M := max (Nat.log 2 j + 1) (Nat.log 2 k + 1)
  have hj : j < 2 ^ M := (Nat.lt_pow_succ_log_self (by decide) j).trans_le
    (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
  have hk : k < 2 ^ M := (Nat.lt_pow_succ_log_self (by decide) k).trans_le
    (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  have hxor : j ^^^ k < 2 ^ M := Nat.xor_lt_two_pow hj hk
  rw [walsh_eq_prod_of_lt_two_pow hxor x, walsh_eq_prod_of_lt_two_pow hj x,
    walsh_eq_prod_of_lt_two_pow hk x, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [div_two_pow_mod_two_eq_ite_testBit, Nat.testBit_xor]
  exact neg_one_pow_ite_bne_mul (j.testBit i) (k.testBit i) (x i).val

@[simp, grind =]
theorem walsh_mul_self (k : ℕ) (x : CantorDyadicGroup) : walsh k x * walsh k x = 1 := by
  rw [← walsh_add, add_self, walsh_apply_zero]

@[simp, grind =]
theorem walsh_sq (k : ℕ) (x : CantorDyadicGroup) : walsh k x ^ 2 = 1 := by
  rw [sq, walsh_mul_self]

/-- Every value `walsh k x` equals either `1` or `-1`. -/
theorem walsh_eq_one_or_neg_one (k : ℕ) (x : CantorDyadicGroup) :
    walsh k x = 1 ∨ walsh k x = -1 :=
  sq_eq_one_iff.mp (walsh_sq k x)

@[simp, grind =]
theorem abs_walsh (k : ℕ) (x : CantorDyadicGroup) : |walsh k x| = 1 := by
  rcases walsh_eq_one_or_neg_one k x with h | h <;> simp [h]

/-- Every Paley–Walsh character has pointwise norm `1`. -/
theorem norm_walsh (k : ℕ) (x : CantorDyadicGroup) : ‖walsh k x‖ = 1 := by
  rw [Real.norm_eq_abs, abs_walsh]

/-! ### 2. Coset Constancy, Regularity, and Dyadic Shell Sign Splitting
-/

/-- Membership in `dyadicSubgroup n` is decidable, since it checks finitely many coordinates
`i < n` in `ZMod 2`. -/
instance instDecidablePredMemDyadicSubgroup (n : ℕ) :
    DecidablePred (· ∈ dyadicSubgroup n) :=
  fun _ ↦ decidable_of_iff' _ mem_dyadicSubgroup_iff

/-- Membership in `dyadicCoset n a` is decidable, since it checks finitely many coordinates
`i < n` in `ZMod 2`. -/
instance instDecidablePredMemDyadicCoset (n : ℕ) (a : CantorDyadicGroup) :
    DecidablePred (· ∈ dyadicCoset n a) :=
  fun _ ↦ decidable_of_iff' _ mem_dyadicCoset_iff

/-- A function `f : CantorDyadicGroup → ℝ` is constant on level-`n` dyadic cosets (`G_n`-coset
constant) if `f y = f x` whenever `y ∈ dyadicCoset n x`. -/
def IsCosetConst (n : ℕ) (f : CantorDyadicGroup → ℝ) : Prop :=
  ∀ ⦃x y : CantorDyadicGroup⦄, y ∈ dyadicCoset n x → f y = f x

theorem isCosetConst_def (n : ℕ) (f : CantorDyadicGroup → ℝ) :
    IsCosetConst n f = ∀ ⦃x y : CantorDyadicGroup⦄, y ∈ dyadicCoset n x → f y = f x := rfl

theorem isCosetConst_iff {n : ℕ} {f : CantorDyadicGroup → ℝ} :
    IsCosetConst n f ↔ ∀ ⦃x y : CantorDyadicGroup⦄, y ∈ dyadicCoset n x → f y = f x := Iff.rfl

/-- Characterization of `IsCosetConst n f` by translation invariance under `dyadicSubgroup n`. -/
theorem isCosetConst_iff_add_dyadicSubgroup {n : ℕ} {f : CantorDyadicGroup → ℝ} :
    IsCosetConst n f ↔
      ∀ (x : CantorDyadicGroup) ⦃h : CantorDyadicGroup⦄,
        h ∈ dyadicSubgroup n → f (x + h) = f x := by
  rw [isCosetConst_iff]
  constructor
  · intro hf x h hh
    apply hf
    rw [mem_dyadicCoset_iff]
    intro i hi
    simp [mem_dyadicSubgroup_iff.mp hh i hi]
  · intro hf x y hy
    have hh : y - x ∈ dyadicSubgroup n := by
      rw [mem_dyadicSubgroup_iff]
      intro i hi
      simp [mem_dyadicCoset_iff.mp hy i hi]
    simpa [add_sub_cancel] using hf x hh

/-- Monotonicity of `IsCosetConst` along the decreasing coset filtration: if `m ≤ n`, any
`m`-coset-constant function is also `n`-coset-constant. -/
theorem IsCosetConst.mono {m n : ℕ} {f : CantorDyadicGroup → ℝ}
    (hf : IsCosetConst m f) (hmn : m ≤ n) : IsCosetConst n f :=
  fun x _ hy ↦ hf (dyadicCoset_antitone x hmn hy)

/-- Constant functions are `n`-coset-constant for every `n : ℕ`. -/
@[simp]
theorem isCosetConst_const (n : ℕ) (c : ℝ) : IsCosetConst n (fun _ ↦ c) :=
  fun _ _ _ ↦ rfl

/-- Negation preserves `IsCosetConst n`. -/
theorem IsCosetConst.neg {n : ℕ} {f : CantorDyadicGroup → ℝ} (hf : IsCosetConst n f) :
    IsCosetConst n (fun x ↦ -f x) :=
  fun _ _ hy ↦ congrArg Neg.neg (hf hy)

/-- Pointwise addition preserves `IsCosetConst n`. -/
theorem IsCosetConst.add {n : ℕ} {f g : CantorDyadicGroup → ℝ}
    (hf : IsCosetConst n f) (hg : IsCosetConst n g) :
    IsCosetConst n (fun x ↦ f x + g x) :=
  fun _ _ hy ↦ congrArg₂ (· + ·) (hf hy) (hg hy)

/-- Pointwise subtraction preserves `IsCosetConst n`. -/
theorem IsCosetConst.sub {n : ℕ} {f g : CantorDyadicGroup → ℝ}
    (hf : IsCosetConst n f) (hg : IsCosetConst n g) :
    IsCosetConst n (fun x ↦ f x - g x) :=
  fun _ _ hy ↦ congrArg₂ (· - ·) (hf hy) (hg hy)

/-- Pointwise multiplication preserves `IsCosetConst n`. -/
theorem IsCosetConst.mul {n : ℕ} {f g : CantorDyadicGroup → ℝ}
    (hf : IsCosetConst n f) (hg : IsCosetConst n g) :
    IsCosetConst n (fun x ↦ f x * g x) :=
  fun _ _ hy ↦ congrArg₂ (· * ·) (hf hy) (hg hy)

/-- Pointwise scalar multiplication preserves `IsCosetConst n`. -/
theorem IsCosetConst.smul {𝕜 : Type*} [SMul 𝕜 ℝ] {n : ℕ} {f : CantorDyadicGroup → ℝ}
    (hf : IsCosetConst n f) (c : 𝕜) :
    IsCosetConst n (fun x ↦ c • f x) :=
  fun _ _ hy ↦ congrArg (c • ·) (hf hy)

/-- Finite sums preserve `IsCosetConst n`. -/
theorem IsCosetConst.finset_sum {ι : Type*} {n : ℕ} {f : ι → CantorDyadicGroup → ℝ}
    (s : Finset ι) (hf : ∀ i ∈ s, IsCosetConst n (f i)) :
    IsCosetConst n (fun x ↦ ∑ i ∈ s, f i x) :=
  fun _ _ hy ↦ Finset.sum_congr rfl fun i hi ↦ hf i hi hy

/-- The indicator function `(dyadicCoset j a).indicator 1` is `n`-coset-constant whenever
`j ≤ n`. -/
theorem isCosetConst_indicator_dyadicCoset {j n : ℕ} (hjn : j ≤ n) (a : CantorDyadicGroup) :
    IsCosetConst n ((dyadicCoset j a).indicator 1) := by
  refine IsCosetConst.mono (fun x y hy ↦ ?_) hjn
  have hmem : y ∈ dyadicCoset j a ↔ x ∈ dyadicCoset j a := by
    simp only [mem_dyadicCoset_iff] at hy ⊢
    exact ⟨fun h i hi ↦ (hy i hi).symm.trans (h i hi),
      fun h i hi ↦ (hy i hi).trans (h i hi)⟩
  by_cases hx : x ∈ dyadicCoset j a <;> simp [hx, hmem]

/-- The indicator function `(dyadicSubgroup j : Set CantorDyadicGroup).indicator 1` is
`n`-coset-constant whenever `j ≤ n`. -/
theorem isCosetConst_indicator_dyadicSubgroup {j n : ℕ} (hjn : j ≤ n) :
    IsCosetConst n ((dyadicSubgroup j : Set CantorDyadicGroup).indicator 1) := by
  rw [← dyadicCoset_zero_right]
  exact isCosetConst_indicator_dyadicCoset hjn 0

/-- Every `n`-coset-constant function on `CantorDyadicGroup` is locally constant. -/
theorem IsCosetConst.isLocallyConstant {n : ℕ} {f : CantorDyadicGroup → ℝ}
    (hf : IsCosetConst n f) : IsLocallyConstant f := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  exact Filter.eventually_of_mem
    ((isOpen_dyadicCoset n x).mem_nhds (self_mem_dyadicCoset n x))
    fun y hy ↦ hf hy

/-- Every `n`-coset-constant function on `CantorDyadicGroup` is continuous. -/
theorem IsCosetConst.continuous {n : ℕ} {f : CantorDyadicGroup → ℝ}
    (hf : IsCosetConst n f) : Continuous f :=
  hf.isLocallyConstant.continuous

/-- Every `n`-coset-constant function on `CantorDyadicGroup` is Borel measurable. -/
theorem IsCosetConst.measurable {n : ℕ} {f : CantorDyadicGroup → ℝ}
    (hf : IsCosetConst n f) : Measurable f :=
  hf.continuous.measurable

/-- Every `n`-coset-constant function on `CantorDyadicGroup` is integrable with respect to any
finite Borel measure `μ`. -/
theorem IsCosetConst.integrable {n : ℕ} {f : CantorDyadicGroup → ℝ}
    (hf : IsCosetConst n f) {μ : Measure CantorDyadicGroup} [IsFiniteMeasure μ] :
    Integrable f μ :=
  hf.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- For `k < 2 ^ n`, the Paley–Walsh character `walsh k` is constant on cosets of
`dyadicSubgroup n`. -/
theorem isCosetConst_walsh {k n : ℕ} (hk : k < 2 ^ n) : IsCosetConst n (walsh k) := by
  intro x y hy
  rw [walsh_eq_neg_one_pow_sum_of_lt_two_pow hk y, walsh_eq_neg_one_pow_sum_of_lt_two_pow hk x]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [mem_dyadicCoset_iff.mp hy i (Finset.mem_range.mp hi)]

/-- Every Paley–Walsh character `walsh k` is locally constant. -/
theorem isLocallyConstant_walsh (k : ℕ) : IsLocallyConstant (walsh k) :=
  (isCosetConst_walsh (Nat.lt_pow_succ_log_self (by decide) k)).isLocallyConstant

/-- Every Paley–Walsh character `walsh k` is continuous. -/
@[fun_prop]
theorem continuous_walsh (k : ℕ) : Continuous (walsh k) :=
  (isCosetConst_walsh (Nat.lt_pow_succ_log_self (by decide) k)).continuous

/-- Every Paley–Walsh character `walsh k` is Borel measurable. -/
@[fun_prop]
theorem measurable_walsh (k : ℕ) : Measurable (walsh k) :=
  (continuous_walsh k).measurable

/-- Every Paley–Walsh character `walsh k` is integrable with respect to any finite Borel measure
`μ` on `CantorDyadicGroup`. -/
theorem integrable_walsh (k : ℕ) {μ : Measure CantorDyadicGroup} [IsFiniteMeasure μ] :
    Integrable (walsh k) μ :=
  (isCosetConst_walsh (Nat.lt_pow_succ_log_self (by decide) k)).integrable

/-- On the first coset `dyadicFirstCoset n = dyadicSubgroup n`, every `walsh k` with `k < 2 ^ n`
takes the constant value `1`. -/
theorem walsh_eq_one_of_mem_dyadicFirstCoset {k n : ℕ} (hk : k < 2 ^ n)
    {x : CantorDyadicGroup} (hx : x ∈ dyadicFirstCoset n) : walsh k x = 1 := by
  have hmem : x ∈ dyadicCoset n 0 := by
    rw [dyadicCoset_zero_right, ← dyadicFirstCoset_def]
    exact hx
  rw [isCosetConst_walsh hk hmem, walsh_apply_zero]

/-- On the dyadic shell `dyadicSecondCoset n` (`1 ≤ n`), every `walsh k` in the dyadic block
`2 ^ (n - 1) ≤ k < 2 ^ n` takes the constant value `-1`. -/
theorem walsh_eq_neg_one_of_mem_dyadicSecondCoset {n k : ℕ} (hn : 1 ≤ n)
    (hk_lo : 2 ^ (n - 1) ≤ k) (hk_hi : k < 2 ^ n)
    {x : CantorDyadicGroup} (hx : x ∈ dyadicSecondCoset n) : walsh k x = -1 := by
  obtain ⟨hx₀, hx₁⟩ := (mem_dyadicSecondCoset_iff hn).mp hx
  have hn_eq : (n - 1) + 1 = n := Nat.sub_add_cancel hn
  rw [walsh_eq_neg_one_pow_sum_of_lt_two_pow hk_hi x, ← hn_eq, Finset.sum_range_succ]
  have hsum₀ : ∑ i ∈ Finset.range (n - 1), ((k / 2 ^ i) % 2) * (x i).val = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [hx₀ i (Finset.mem_range.mp hi)]
      rfl
  have hk_top : (k / 2 ^ (n - 1)) % 2 = 1 := by
    have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by conv_lhs => rw [← hn_eq, pow_succ']
    have hdiv : k / 2 ^ (n - 1) = 1 := by
      apply le_antisymm
      · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by positivity)).mpr (hpow ▸ hk_hi))
      · exact (Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa using hk_lo)
    rw [hdiv]
  have hv₁ : (1 : ZMod 2).val = 1 := rfl
  rw [hsum₀, zero_add, hk_top, hx₁, hv₁, mul_one, pow_one]

/-- For `1 ≤ n` and `2 ^ (n - 1) ≤ k < 2 ^ n`, `walsh k` has zero Haar integral over the filtration
subgroup `dyadicSubgroup (n - 1)`. -/
theorem setIntegral_dyadicSubgroup_walsh_eq_zero {n k : ℕ} (hn : 1 ≤ n)
    (hk_lo : 2 ^ (n - 1) ≤ k) (hk_hi : k < 2 ^ n) :
    ∫ x in (dyadicSubgroup (n - 1) : Set CantorDyadicGroup), walsh k x ∂haar = 0 := by
  have hn_eq : (n - 1) + 1 = n := Nat.sub_add_cancel hn
  have hdisj : Disjoint (dyadicFirstCoset n) (dyadicSecondCoset n) := by
    simpa [hn_eq] using disjoint_dyadicFirstCoset_dyadicSecondCoset (n - 1)
  have hunion : (dyadicSubgroup (n - 1) : Set CantorDyadicGroup) =
      dyadicFirstCoset n ∪ dyadicSecondCoset n := by
    rw [← dyadicFirstCoset_def, dyadicFirstCoset_eq_union (n - 1), hn_eq]
  have hmeas₂ : MeasurableSet (dyadicSecondCoset n) := by
    rw [dyadicSecondCoset_eq_dyadicEnumCoset hn, dyadicEnumCoset_eq_dyadicCoset]
    exact measurableSet_dyadicCoset n _
  rw [hunion, setIntegral_union hdisj hmeas₂ (integrable_walsh k).integrableOn
    (integrable_walsh k).integrableOn]
  have hint₁ : ∫ x in dyadicFirstCoset n, walsh k x ∂haar = (2 : ℝ)⁻¹ ^ n := by
    rw [setIntegral_congr_fun (dyadicFirstCoset_def n ▸ measurableSet_dyadicSubgroup n)
      fun x hx ↦ walsh_eq_one_of_mem_dyadicFirstCoset hk_hi hx]
    simp [haarReal_dyadicFirstCoset]
  have hint₂ : ∫ x in dyadicSecondCoset n, walsh k x ∂haar = -((2 : ℝ)⁻¹ ^ n) := by
    rw [setIntegral_congr_fun hmeas₂
      fun x hx ↦ walsh_eq_neg_one_of_mem_dyadicSecondCoset hn hk_lo hk_hi hx]
    simp [haarReal_dyadicSecondCoset hn]
  rw [hint₁, hint₂, add_neg_cancel]

/-- For `1 ≤ n`, `2 ^ (n - 1) ≤ k < 2 ^ n`, and any `a : CantorDyadicGroup`, `walsh k` has zero
Haar integral over the coset `dyadicCoset (n - 1) a`. -/
theorem setIntegral_dyadicCoset_walsh_eq_zero {n k : ℕ} (hn : 1 ≤ n)
    (hk_lo : 2 ^ (n - 1) ≤ k) (hk_hi : k < 2 ^ n) (a : CantorDyadicGroup) :
    ∫ x in dyadicCoset (n - 1) a, walsh k x ∂haar = 0 := by
  rw [← integral_indicator (measurableSet_dyadicCoset (n - 1) a),
    ← integral_add_right_eq_self (fun x ↦ (dyadicCoset (n - 1) a).indicator (walsh k) x) a]
  have hind : (fun x ↦ (dyadicCoset (n - 1) a).indicator (walsh k) (x + a)) =
      fun x ↦ walsh k a *
        (dyadicSubgroup (n - 1) : Set CantorDyadicGroup).indicator (walsh k) x := by
    funext x
    have hmem : x + a ∈ dyadicCoset (n - 1) a ↔
        x ∈ (dyadicSubgroup (n - 1) : Set CantorDyadicGroup) := by
      simp [mem_dyadicCoset_iff, mem_dyadicSubgroup_iff]
    by_cases hx : x ∈ (dyadicSubgroup (n - 1) : Set CantorDyadicGroup)
    · rw [Set.indicator_of_mem (hmem.mpr hx), Set.indicator_of_mem hx, walsh_add, mul_comm]
    · rw [Set.indicator_of_notMem (mt hmem.mp hx), Set.indicator_of_notMem hx, mul_zero]
  rw [hind, integral_const_mul, integral_indicator (measurableSet_dyadicSubgroup (n - 1)),
    setIntegral_dyadicSubgroup_walsh_eq_zero hn hk_lo hk_hi, mul_zero]

/-! ### 3. Orthonormality, Dyadic Dirichlet Kernel, and Finite Walsh Inversion
-/

private theorem integral_eq_sum_setIntegral_dyadicEnumCoset (m : ℕ)
    {f : CantorDyadicGroup → ℝ} (hf : Integrable f haar) :
    ∫ x, f x ∂haar = ∑ j : Fin (2 ^ m), ∫ x in dyadicEnumCoset m j, f x ∂haar := by
  have hunion : (⋃ j ∈ (Finset.univ : Finset (Fin (2 ^ m))), dyadicEnumCoset m j) = Set.univ := by
    simpa using iUnion_dyadicEnumCoset m
  rw [← setIntegral_univ, ← hunion, integral_biUnion_finset Finset.univ
    (fun j _ ↦ dyadicEnumCoset_eq_dyadicCoset m j ▸ measurableSet_dyadicCoset m _)
    (fun j _ k _ hjk ↦ pairwise_disjoint_dyadicEnumCoset m hjk)
    (fun _ _ ↦ hf.integrableOn)]

/-- The Haar expectation `∫ x, walsh k x ∂haar` equals `1` at `k = 0` and `0` for `k ≠ 0`. -/
theorem integral_walsh (k : ℕ) :
    ∫ x, walsh k x ∂haar = if k = 0 then 1 else 0 := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · simp only [hk0, ↓reduceIte]
    let n := Nat.log 2 k + 1
    have hn : 1 ≤ n := Nat.le_add_left 1 _
    have hk_lo : 2 ^ (n - 1) ≤ k := Nat.pow_log_le_self 2 hk0
    have hk_hi : k < 2 ^ n := Nat.lt_pow_succ_log_self (by decide) k
    rw [integral_eq_sum_setIntegral_dyadicEnumCoset (n - 1) (integrable_walsh k)]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [dyadicEnumCoset_eq_dyadicCoset]
    exact setIntegral_dyadicCoset_walsh_eq_zero hn hk_lo hk_hi _

/-- `L²(haar)` orthonormality of the Paley–Walsh system: `∫ x, walsh j x * walsh k x ∂haar`
equals `1` if `j = k` and `0` otherwise. -/
theorem integral_walsh_mul_walsh (j k : ℕ) :
    ∫ x, walsh j x * walsh k x ∂haar = if j = k then 1 else 0 := by
  simp_rw [← walsh_xor, integral_walsh, xor_eq_zero_iff]

private theorem walsh_two_pow_add_of_lt {m k : ℕ} (hk : k < 2 ^ m) (x : CantorDyadicGroup) :
    walsh (2 ^ m + k) x = (-1 : ℝ) ^ (x m).val * walsh k x := by
  have hlt : 2 ^ m + k < 2 ^ (m + 1) := by
    have : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
    omega
  rw [walsh_eq_neg_one_pow_sum_of_lt_two_pow hlt x,
    walsh_eq_neg_one_pow_sum_of_lt_two_pow hk x, Finset.sum_range_succ]
  have hlow : ∑ i ∈ Finset.range m, (((2 ^ m + k) / 2 ^ i) % 2) * (x i).val =
      ∑ i ∈ Finset.range m, ((k / 2 ^ i) % 2) * (x i).val := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have him : i < m := Finset.mem_range.mp hi
    have hpow : 2 ^ m = (2 * 2 ^ (m - 1 - i)) * 2 ^ i := by
      rw [mul_assoc, ← pow_add, ← pow_succ']
      congr 1
      omega
    rw [add_comm (2 ^ m) k, hpow, Nat.add_mul_div_right _ _ (by positivity)]
    congr 1
    omega
  have htop : ((2 ^ m + k) / 2 ^ m) % 2 = 1 := by
    have hdiv : (2 ^ m + k) / 2 ^ m = 1 := by
      have h1 : 2 ^ m + k = k + 1 * 2 ^ m := by ring
      rw [h1, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hk, zero_add]
    rw [hdiv]
  rw [hlow, htop, one_mul, pow_add, mul_comm]

/-- Dyadic Dirichlet kernel identity at the origin: the sum of the first `2 ^ n` Paley–Walsh
characters equals `2 ^ n` on `dyadicSubgroup n` and `0` elsewhere. -/
theorem sum_range_two_pow_walsh (n : ℕ) (x : CantorDyadicGroup) :
    ∑ k ∈ Finset.range (2 ^ n), walsh k x =
      if x ∈ dyadicSubgroup n then (2 : ℝ) ^ n else 0 := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
    rw [hpow, Finset.sum_range_add]
    have hsecond : ∑ k ∈ Finset.range (2 ^ m), walsh (2 ^ m + k) x =
        (-1 : ℝ) ^ (x m).val * ∑ k ∈ Finset.range (2 ^ m), walsh k x := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k hk ↦ walsh_two_pow_add_of_lt (Finset.mem_range.mp hk) x
    rw [hsecond, ih]
    rcases zmod2_eq_zero_or_one (x m) with hxm | hxm
    · have hv0 : (0 : ZMod 2).val = 0 := rfl
      have hmem : x ∈ dyadicSubgroup (m + 1) ↔ x ∈ dyadicSubgroup m := by
        simp only [mem_dyadicSubgroup_iff]
        exact ⟨fun h i hi ↦ h i (Nat.lt_succ_of_lt hi), fun h i hi ↦
          (eq_or_lt_of_le (Nat.le_of_lt_succ hi)).elim (fun heq ↦ heq ▸ hxm) (h i)⟩
      rw [hxm, hv0, pow_zero, one_mul]
      simp only [hmem]
      split_ifs <;> ring
    · have hv1 : (1 : ZMod 2).val = 1 := rfl
      have hnot : x ∉ dyadicSubgroup (m + 1) := fun h ↦ by
        have h0 := mem_dyadicSubgroup_iff.mp h m (Nat.lt_succ_self m)
        exact (by decide : (1 : ZMod 2) ≠ 0) (hxm ▸ h0)
      simp only [hxm, hv1, pow_one, hnot, ↓reduceIte]
      ring

/-- Translated dyadic Dirichlet kernel identity: `∑_{k < 2^n} walsh k a * walsh k x` equals
`2 ^ n` on `dyadicCoset n a` and `0` elsewhere. -/
theorem sum_range_two_pow_walsh_mul (n : ℕ) (a x : CantorDyadicGroup) :
    ∑ k ∈ Finset.range (2 ^ n), walsh k a * walsh k x =
      if x ∈ dyadicCoset n a then (2 : ℝ) ^ n else 0 := by
  have hterm : ∀ k, walsh k a * walsh k x = walsh k (x - a) := fun k ↦ by
    rw [mul_comm, ← walsh_sub]
  have hmem : x - a ∈ dyadicSubgroup n ↔ x ∈ dyadicCoset n a := by
    simp [mem_dyadicSubgroup_iff, mem_dyadicCoset_iff, sub_eq_zero]
  simp only [hterm, sum_range_two_pow_walsh, hmem]

/-- The `k`-th Walsh–Fourier coefficient `∫ x, f x * walsh k x ∂haar` of `f : CantorDyadicGroup → ℝ`
with respect to the normalized Haar probability measure `haar`. -/
noncomputable def walshCoeff (f : CantorDyadicGroup → ℝ) (k : ℕ) : ℝ :=
  ∫ x, f x * walsh k x ∂haar

theorem walshCoeff_def (f : CantorDyadicGroup → ℝ) (k : ℕ) :
    walshCoeff f k = ∫ x, f x * walsh k x ∂haar := rfl

/-- `walshCoeff` depends only on the `haar`-almost-everywhere equivalence class of `f`. -/
theorem walshCoeff_congr_ae {f g : CantorDyadicGroup → ℝ} (h : f =ᵐ[haar] g) (k : ℕ) :
    walshCoeff f k = walshCoeff g k :=
  integral_congr_ae (h.mono fun _ hx ↦ by dsimp only; rw [hx])

@[simp, grind =]
theorem walshCoeff_zero (k : ℕ) : walshCoeff 0 k = 0 := by
  simp [walshCoeff_def]

private theorem integrable_mul_walsh {f : CantorDyadicGroup → ℝ} (hf : Integrable f haar)
    (k : ℕ) : Integrable (fun x ↦ f x * walsh k x) haar := by
  simpa [mul_comm] using hf.bdd_mul (c := 1) (measurable_walsh k).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ by simp)

/-- Linearity of `walshCoeff` under addition of `haar`-integrable functions. -/
theorem walshCoeff_add {f g : CantorDyadicGroup → ℝ} (hf : Integrable f haar)
    (hg : Integrable g haar) (k : ℕ) :
    walshCoeff (fun x ↦ f x + g x) k = walshCoeff f k + walshCoeff g k := by
  simp_rw [walshCoeff_def, add_mul]
  exact integral_add (integrable_mul_walsh hf k) (integrable_mul_walsh hg k)

/-- Linearity of `walshCoeff` under subtraction of `haar`-integrable functions. -/
theorem walshCoeff_sub {f g : CantorDyadicGroup → ℝ} (hf : Integrable f haar)
    (hg : Integrable g haar) (k : ℕ) :
    walshCoeff (fun x ↦ f x - g x) k = walshCoeff f k - walshCoeff g k := by
  simp_rw [walshCoeff_def, sub_mul]
  exact integral_sub (integrable_mul_walsh hf k) (integrable_mul_walsh hg k)

/-- Homogeneity of `walshCoeff` under constant multiplication. -/
theorem walshCoeff_const_mul (c : ℝ) (f : CantorDyadicGroup → ℝ) (k : ℕ) :
    walshCoeff (fun x ↦ c * f x) k = c * walshCoeff f k := by
  simp_rw [walshCoeff_def, mul_assoc, integral_const_mul]

/-- Linearity of `walshCoeff` over finite sums of `haar`-integrable functions. -/
theorem walshCoeff_finset_sum {ι : Type*} (s : Finset ι) {f : ι → CantorDyadicGroup → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) haar) (k : ℕ) :
    walshCoeff (fun x ↦ ∑ i ∈ s, f i x) k = ∑ i ∈ s, walshCoeff (f i) k := by
  simp_rw [walshCoeff_def, Finset.sum_mul]
  exact integral_finsetSum s fun i hi ↦ integrable_mul_walsh (hf i hi) k

@[simp]
theorem walshCoeff_walsh (j k : ℕ) : walshCoeff (walsh j) k = if j = k then 1 else 0 := by
  rw [walshCoeff_def, integral_walsh_mul_walsh]

@[simp]
theorem walshCoeff_const (c : ℝ) (k : ℕ) :
    walshCoeff (fun _ ↦ c) k = if k = 0 then c else 0 := by
  have h1 : (fun _ : CantorDyadicGroup ↦ c) = fun x ↦ c * (fun _ ↦ (1 : ℝ)) x := by ext; simp
  rw [h1, walshCoeff_const_mul, walshCoeff_def]
  simp [integral_walsh]

/-- High-frequency vanishing: if `f` is constant on cosets of `dyadicSubgroup n`, then
`walshCoeff f k = 0` for every `k ≥ 2 ^ n`. -/
theorem IsCosetConst.walshCoeff_eq_zero {n k : ℕ} {f : CantorDyadicGroup → ℝ}
    (hf : IsCosetConst n f) (hk : 2 ^ n ≤ k) : walshCoeff f k = 0 := by
  have hk0 : k ≠ 0 := by
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    omega
  let m := Nat.log 2 k + 1
  have hm : 1 ≤ m := Nat.le_add_left 1 _
  have hk_lo : 2 ^ (m - 1) ≤ k := Nat.pow_log_le_self 2 hk0
  have hk_hi : k < 2 ^ m := Nat.lt_pow_succ_log_self (by decide) k
  have hnm : n < m := (Nat.pow_lt_pow_iff_right (by decide)).mp (hk.trans_lt hk_hi)
  have hf_m : IsCosetConst (m - 1) f := hf.mono (by omega)
  rw [walshCoeff_def,
    integral_eq_sum_setIntegral_dyadicEnumCoset (m - 1) (integrable_mul_walsh hf.integrable k)]
  refine Finset.sum_eq_zero fun q _ ↦ ?_
  rw [dyadicEnumCoset_eq_dyadicCoset]
  let a := dyadicEnumRep (m - 1) q
  have hcongr : ∫ x in dyadicCoset (m - 1) a, f x * walsh k x ∂haar =
      ∫ x in dyadicCoset (m - 1) a, f a * walsh k x ∂haar :=
    setIntegral_congr_fun (measurableSet_dyadicCoset (m - 1) a) fun x hx ↦ by
      rw [hf_m hx]
  rw [hcongr, integral_const_mul, setIntegral_dyadicCoset_walsh_eq_zero hm hk_lo hk_hi a, mul_zero]

/-- Walsh–Fourier coefficients of the subgroup indicator
`(dyadicSubgroup j : Set CantorDyadicGroup).indicator 1`. -/
theorem walshCoeff_indicator_dyadicSubgroup (j k : ℕ) :
    walshCoeff ((dyadicSubgroup j : Set CantorDyadicGroup).indicator 1) k =
      if k < 2 ^ j then (2 : ℝ)⁻¹ ^ j else 0 := by
  split_ifs with hkj
  · rw [walshCoeff_def]
    have hind : (fun x ↦ (dyadicSubgroup j : Set CantorDyadicGroup).indicator 1 x * walsh k x) =
        (dyadicSubgroup j : Set CantorDyadicGroup).indicator (walsh k) := by
      funext x
      by_cases hx : x ∈ (dyadicSubgroup j : Set CantorDyadicGroup) <;> simp [hx]
    rw [hind, integral_indicator (measurableSet_dyadicSubgroup j), ← dyadicFirstCoset_def,
      setIntegral_congr_fun (dyadicFirstCoset_def j ▸ measurableSet_dyadicSubgroup j)
        fun x hx ↦ walsh_eq_one_of_mem_dyadicFirstCoset hkj hx]
    simp [haarReal_dyadicFirstCoset]
  · exact (isCosetConst_indicator_dyadicSubgroup le_rfl).walshCoeff_eq_zero (not_lt.mp hkj)

/-- Exact finite Walsh inversion: every `IsCosetConst n` function `f` equals its partial
Walsh–Fourier expansion of order `2 ^ n`. -/
theorem IsCosetConst.eq_sum_walshCoeff_mul_walsh {n : ℕ} {f : CantorDyadicGroup → ℝ}
    (hf : IsCosetConst n f) (x : CantorDyadicGroup) :
    f x = ∑ k ∈ Finset.range (2 ^ n), walshCoeff f k * walsh k x := by
  symm
  calc
    ∑ k ∈ Finset.range (2 ^ n), walshCoeff f k * walsh k x =
        ∑ k ∈ Finset.range (2 ^ n), ∫ y, f y * (walsh k x * walsh k y) ∂haar := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [walshCoeff_def, ← integral_mul_const]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      ring
    _ = ∫ y, (∑ k ∈ Finset.range (2 ^ n), f y * (walsh k x * walsh k y)) ∂haar := by
      rw [← integral_finsetSum]
      intro k _
      have hrew : (fun y ↦ f y * (walsh k x * walsh k y)) =
          fun y ↦ walsh k x * (f y * walsh k y) := funext fun y ↦ by ring
      rw [hrew]
      exact (integrable_mul_walsh hf.integrable k).const_mul _
    _ = ∫ y, f y * (∑ k ∈ Finset.range (2 ^ n), walsh k x * walsh k y) ∂haar := by
      simp_rw [← Finset.mul_sum]
    _ = ∫ y, (dyadicCoset n x).indicator (fun y ↦ (2 : ℝ) ^ n * f y) y ∂haar := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      dsimp only
      rw [sum_range_two_pow_walsh_mul]
      by_cases hy : y ∈ dyadicCoset n x <;> simp [hy, mul_comm]
    _ = ∫ y in dyadicCoset n x, (2 : ℝ) ^ n * f y ∂haar :=
      integral_indicator (measurableSet_dyadicCoset n x)
    _ = ∫ _y in dyadicCoset n x, (2 : ℝ) ^ n * f x ∂haar :=
      setIntegral_congr_fun (measurableSet_dyadicCoset n x) fun y hy ↦ by rw [hf hy]
    _ = haar.real (dyadicCoset n x) * ((2 : ℝ) ^ n * f x) := by simp
    _ = f x := by
      rw [haarReal_dyadicCoset, ← mul_assoc, inv_pow, inv_mul_cancel₀ (by positivity), one_mul]

/-! ### 4. Walsh–Fourier–Stieltjes Coefficients and Measure Convolution
-/

/-- The `k`-th Walsh–Fourier–Stieltjes coefficient `∫ x, walsh k x ∂μ` of a Borel measure `μ` on
`CantorDyadicGroup`. -/
noncomputable def measureWalshCoeff (μ : Measure CantorDyadicGroup) (k : ℕ) : ℝ :=
  ∫ x, walsh k x ∂μ

theorem measureWalshCoeff_def (μ : Measure CantorDyadicGroup) (k : ℕ) :
    measureWalshCoeff μ k = ∫ x, walsh k x ∂μ := rfl

@[simp]
theorem measureWalshCoeff_zero_measure (k : ℕ) : measureWalshCoeff 0 k = 0 := by
  simp [measureWalshCoeff_def]

/-- At frequency `0`, `measureWalshCoeff μ 0` equals `μ.real Set.univ`. -/
@[simp]
theorem measureWalshCoeff_zero_right (μ : Measure CantorDyadicGroup) :
    measureWalshCoeff μ 0 = μ.real Set.univ := by
  simp [measureWalshCoeff_def]

/-- Uniform bound `|measureWalshCoeff μ k| ≤ μ.real Set.univ` for any finite Borel measure `μ`. -/
theorem abs_measureWalshCoeff_le (μ : Measure CantorDyadicGroup) [IsFiniteMeasure μ] (k : ℕ) :
    |measureWalshCoeff μ k| ≤ μ.real Set.univ := by
  simpa [measureWalshCoeff_def, Real.norm_eq_abs] using
    norm_integral_le_of_norm_le_const (f := walsh k) (μ := μ) (C := 1)
      (Filter.Eventually.of_forall fun x ↦ by simp)

@[simp]
theorem measureWalshCoeff_haar (k : ℕ) :
    measureWalshCoeff haar k = if k = 0 then 1 else 0 := by
  rw [measureWalshCoeff_def, integral_walsh]

@[simp]
theorem measureWalshCoeff_dirac (a : CantorDyadicGroup) (k : ℕ) :
    measureWalshCoeff (Measure.dirac a) k = walsh k a := by
  rw [measureWalshCoeff_def, integral_dirac]

/-- Additivity of `measureWalshCoeff` with respect to finite Borel measures `μ` and `ν`. -/
theorem measureWalshCoeff_add (μ ν : Measure CantorDyadicGroup)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (k : ℕ) :
    measureWalshCoeff (μ + ν) k = measureWalshCoeff μ k + measureWalshCoeff ν k := by
  rw [measureWalshCoeff_def, measureWalshCoeff_def, measureWalshCoeff_def]
  exact integral_add_measure (integrable_walsh k) (integrable_walsh k)

/-- Nonnegative scalar homogeneity of `measureWalshCoeff`. -/
theorem measureWalshCoeff_smul (c : ℝ≥0) (μ : Measure CantorDyadicGroup) (k : ℕ) :
    measureWalshCoeff (c • μ) k = (c : ℝ) * measureWalshCoeff μ k := by
  rw [measureWalshCoeff_def, measureWalshCoeff_def, integral_smul_nnreal_measure,
    NNReal.smul_def, smul_eq_mul]

/-- For `IsCosetConst n P` and fixed `x`, the translated kernel `y ↦ P (x - y)` is also
`n`-coset-constant. -/
theorem IsCosetConst.sub_left {n : ℕ} {P : CantorDyadicGroup → ℝ}
    (hP : IsCosetConst n P) (x : CantorDyadicGroup) :
    IsCosetConst n (fun y ↦ P (x - y)) := by
  intro y₁ y₂ hy
  apply hP
  rw [mem_dyadicCoset_iff] at hy ⊢
  intro i hi
  simp [hy i hi]

section MeasureConvolution

variable {n : ℕ} {P : CantorDyadicGroup → ℝ} {μ : Measure CantorDyadicGroup} [IsFiniteMeasure μ]

/-- Pointwise Walsh expansion of the function-measure convolution `∫ y, P (x - y) ∂μ` for an
`n`-coset-constant kernel `P` and a finite Borel measure `μ`. -/
theorem IsCosetConst.integral_sub_eq_sum_walsh (hP : IsCosetConst n P)
    (x : CantorDyadicGroup) :
    ∫ y, P (x - y) ∂μ =
      ∑ k ∈ Finset.range (2 ^ n), walshCoeff P k * measureWalshCoeff μ k * walsh k x := by
  have hexp : (fun y ↦ P (x - y)) =
      fun y ↦ ∑ k ∈ Finset.range (2 ^ n),
        (walshCoeff P k * walsh k x) * walsh k y := funext fun y ↦ by
    rw [hP.eq_sum_walshCoeff_mul_walsh (x - y)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [walsh_sub]
    ring
  rw [hexp, integral_finsetSum _ fun k _ ↦ (integrable_walsh k).const_mul _]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul, ← measureWalshCoeff_def]
  ring

/-- The function-measure convolution `x ↦ ∫ y, P (x - y) ∂μ` of an `n`-coset-constant kernel `P`
against a finite Borel measure `μ` is `n`-coset-constant. -/
theorem IsCosetConst.isCosetConst_conv_measure (hP : IsCosetConst n P) :
    IsCosetConst n (fun x ↦ ∫ y, P (x - y) ∂μ) := by
  have hexp : (fun x ↦ ∫ y, P (x - y) ∂μ) =
      fun x ↦ ∑ k ∈ Finset.range (2 ^ n),
        (walshCoeff P k * measureWalshCoeff μ k) • walsh k x :=
    funext fun x ↦ by simp_rw [smul_eq_mul, hP.integral_sub_eq_sum_walsh x]
  rw [hexp]
  exact IsCosetConst.finset_sum _ fun k hk ↦
    (isCosetConst_walsh (Finset.mem_range.mp hk)).smul _

/-- Walsh–Fourier multiplier formula for function-measure convolution:
`walshCoeff (fun x ↦ ∫ y, P (x - y) ∂μ) k = walshCoeff P k * measureWalshCoeff μ k` for all
`k : ℕ`. -/
theorem IsCosetConst.walshCoeff_conv_measure (hP : IsCosetConst n P) (k : ℕ) :
    walshCoeff (fun x ↦ ∫ y, P (x - y) ∂μ) k = walshCoeff P k * measureWalshCoeff μ k := by
  have hexp : (fun x ↦ ∫ y, P (x - y) ∂μ) =
      fun x ↦ ∑ j ∈ Finset.range (2 ^ n),
        (walshCoeff P j * measureWalshCoeff μ j) * walsh j x :=
    funext hP.integral_sub_eq_sum_walsh
  rw [hexp, walshCoeff_finset_sum _ fun j _ ↦ (integrable_walsh j).const_mul _]
  simp_rw [walshCoeff_const_mul, walshCoeff_walsh, mul_ite, mul_one, mul_zero]
  rcases lt_or_ge k (2 ^ n) with hkn | hkn
  · simp [Finset.mem_range.mpr hkn]
  · have hnot : k ∉ Finset.range (2 ^ n) := mt Finset.mem_range.mp (not_lt.mpr hkn)
    simp [hnot, hP.walshCoeff_eq_zero hkn]

/-- Bilinear quadratic energy identity for an `n`-coset-constant kernel `P` and a finite Borel
measure `μ`, expressing `∫ x, (∫ y, P (x - y) ∂μ) ∂μ` as
`∑ k ∈ Finset.range (2 ^ n), walshCoeff P k * measureWalshCoeff μ k ^ 2`. -/
theorem IsCosetConst.double_integral_sub_eq_sum_walsh (hP : IsCosetConst n P) :
    ∫ x, (∫ y, P (x - y) ∂μ) ∂μ =
      ∑ k ∈ Finset.range (2 ^ n), walshCoeff P k * measureWalshCoeff μ k ^ 2 := by
  simp_rw [hP.integral_sub_eq_sum_walsh]
  rw [integral_finsetSum _ fun k _ ↦ (integrable_walsh k).const_mul _]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul, ← measureWalshCoeff_def]
  ring

end MeasureConvolution

end CantorDyadicGroup
