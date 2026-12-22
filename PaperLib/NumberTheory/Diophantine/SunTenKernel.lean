module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.ModEq
public import PaperLib.NumberTheory.Diophantine.KroneckerMasking

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.NumberTheory.Pell
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Arithmetic Kernels for Sun's 10-Unknown Diophantine Theorem

Provides the elementary arithmetic and binary-masking lemmas used to prove
`PaperLib.REPred.sun_fixedVar_ten_int_nonzero` under standard Lean axioms:

1. **Sun's single-variable nonnegativity characterization**: for `g : ℤ`, `0 ≤ g` holds if and
   only if there exists `z : ℤ` with `z ≠ 0` such that `(8 * g + 6) * z ^ 2 + 1` is a square.
2. **Binary weight, Legendre–Kummer central binomial valuation, and sign-safe 3-block encoding**:
   exact 2-adic valuation `(Nat.centralBinom n).factorization 2 = bitWeight n` and the
   sign-safe 3-block integer `N₀` encoding `Odd (A.choose B)` via `bitWeight N₀ = L`.
3. **`H₁`-free Kronecker masking**: eliminates the quotient variable `H₁` from
   `KroneckerMasking` by encoding the zero-digit condition on `convSeries P a x` via a
   second binary mask `M_F`.

## References

- Z.-W. Sun, *Further results on Hilbert's tenth problem*, Sci. China Math. **64** (2021),
  no. 2, 281–306, DOI: `10.1007/s11425-020-1813-5`.
- E. E. Kummer, *Über die Ergänzungssätze zu den allgemeinen Reciprocitätsgesetzen*,
  J. Reine Angew. Math. **44** (1852), 93–146.
* Yuchen Ding, Junfeng Li, *An AI Proof of 18-Variable Undecidability for Diophantine Equations
  over $\mathbb Z[i]$*, arXiv:2606.12776 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.SunTenKernel

open KroneckerMasking

/-! ### 1. Sun's Single-Variable Nonnegativity Characterization -/

/-- No integer of the form `8 * g + 6` is a square in `ℤ` (since `8 * g + 6 ≡ 2 [ZMOD 4]`). -/
theorem not_isSquare_eight_mul_add_six (g : ℤ) : ¬ IsSquare (8 * g + 6) := by
  rintro ⟨r, hr⟩
  have hmod : (r * r) % 4 = 0 ∨ (r * r) % 4 = 1 := by
    have hr4 : r % 4 = 0 ∨ r % 4 = 1 ∨ r % 4 = 2 ∨ r % 4 = 3 := by omega
    rcases hr4 with h | h | h | h <;>
      simp [Int.mul_emod, h]
  have h6 : (8 * g + 6) % 4 = 2 := by omega
  omega

/-- **Sun's single-variable nonnegativity characterization**: an integer `g : ℤ` is nonnegative
if and only if there exists a nonzero integer `z : ℤ` such that `(8 * g + 6) * z ^ 2 + 1` is a
square in `ℤ`. -/
theorem nonneg_iff_exists_nonzero_isSquare_eight_mul_add_six (g : ℤ) :
    0 ≤ g ↔ ∃ z : ℤ, z ≠ 0 ∧ IsSquare ((8 * g + 6) * z ^ 2 + 1) := by
  constructor
  · intro hg
    have hd_pos : 0 < 8 * g + 6 := by omega
    have hd_nsq : ¬ IsSquare (8 * g + 6) := not_isSquare_eight_mul_add_six g
    obtain ⟨sol, -, hy_pos⟩ := Pell.Solution₁.exists_pos_of_not_isSquare hd_pos hd_nsq
    refine ⟨sol.y, ne_of_gt hy_pos, sol.x, ?_⟩
    have hprop := sol.prop
    linarith
  · rintro ⟨z, hz, ⟨x, hx⟩⟩
    by_contra hlt
    push Not at hlt
    have hneg : 8 * g + 6 ≤ -2 := by omega
    have hz2 : 1 ≤ z ^ 2 := by
      have h1 : 1 ≤ |z| := Int.one_le_abs hz
      nlinarith [sq_abs z]
    have hx2 : 0 ≤ x * x := mul_self_nonneg x
    nlinarith

/-! ### 2. Binary Weight, Kummer Central-Binomial Valuation, and Sign-Safe 3-Block Encoding -/

/-- Binary Hamming weight (popcount) of a natural number. -/
def bitWeight : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    have : (n + 1) / 2 < n + 1 := Nat.div_lt_self (Nat.succ_pos n) (by decide)
    bitWeight ((n + 1) / 2) + (n + 1) % 2

@[simp]
theorem bitWeight_zero : bitWeight 0 = 0 := by
  rw [bitWeight]

theorem bitWeight_eq (n : ℕ) : bitWeight n = bitWeight (n / 2) + n % 2 := by
  cases n with
  | zero => simp
  | succ k => rw [bitWeight]

theorem bitWeight_two_mul (n : ℕ) : bitWeight (2 * n) = bitWeight n := by
  rw [bitWeight_eq]
  simp

theorem bitWeight_two_mul_add_one (n : ℕ) : bitWeight (2 * n + 1) = bitWeight n + 1 := by
  rw [bitWeight_eq]
  have hdiv : (2 * n + 1) / 2 = n := by omega
  have hmod : (2 * n + 1) % 2 = 1 := by omega
  rw [hdiv, hmod]

theorem bitWeight_four_mul (n : ℕ) : bitWeight (4 * n) = bitWeight n := by
  rw [show 4 * n = 2 * (2 * n) by ring, bitWeight_two_mul, bitWeight_two_mul]

theorem bitWeight_four_mul_add_two (n : ℕ) : bitWeight (4 * n + 2) = bitWeight n + 1 := by
  rw [show 4 * n + 2 = 2 * (2 * n + 1) by ring, bitWeight_two_mul, bitWeight_two_mul_add_one]

/-- Fundamental carry identity relating `bitWeight (n + 1)` and `(n + 1).factorization 2`. -/
theorem bitWeight_succ_add_factorization_two (n : ℕ) :
    bitWeight (n + 1) + (n + 1).factorization 2 = bitWeight n + 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [← two_mul]
      have hodd : (2 * k + 1).factorization 2 = 0 :=
        Nat.factorization_eq_zero_of_not_dvd (by omega)
      rw [bitWeight_two_mul_add_one, bitWeight_two_mul, hodd, add_zero]
    · have h2 : 2 * k + 1 + 1 = 2 * (k + 1) := by ring
      rw [h2, bitWeight_two_mul, bitWeight_two_mul_add_one,
        Nat.factorization_mul (by decide) (Nat.succ_ne_zero k), add_apply,
        Nat.Prime.factorization_self Nat.prime_two]
      have hih := ih k (by omega)
      simp only [Nat.succ_eq_add_one] at hih ⊢
      omega

/-- **Legendre's formula at `p = 2`**: `(n!).factorization 2 + bitWeight n = n`. -/
theorem factorization_factorial_two_add_bitWeight (n : ℕ) :
    n.factorial.factorization 2 + bitWeight n = n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ,
      Nat.factorization_mul (Nat.succ_ne_zero k) (Nat.factorial_ne_zero k), add_apply]
    simp only [Nat.succ_eq_add_one]
    have hstep := bitWeight_succ_add_factorization_two k
    omega

/-- **Kummer's theorem at `p = 2` for binomial coefficients**:
`(m.choose k).factorization 2 + bitWeight m = bitWeight k + bitWeight (m - k)` for `k ≤ m`. -/
theorem factorization_choose_two_add_bitWeight {m k : ℕ} (hk : k ≤ m) :
    (m.choose k).factorization 2 + bitWeight m = bitWeight k + bitWeight (m - k) := by
  have hmul : m.choose k * k.factorial * (m - k).factorial = m.factorial :=
    Nat.choose_mul_factorial_mul_factorial hk
  have hc_ne : m.choose k ≠ 0 := Nat.ne_of_gt (Nat.choose_pos hk)
  have hfac := congrArg (fun x : ℕ ↦ x.factorization 2) hmul
  rw [Nat.factorization_mul (mul_ne_zero hc_ne (Nat.factorial_ne_zero k))
      (Nat.factorial_ne_zero (m - k)),
    Nat.factorization_mul hc_ne (Nat.factorial_ne_zero k)] at hfac
  simp only [add_apply] at hfac
  have hm := factorization_factorial_two_add_bitWeight m
  have hk' := factorization_factorial_two_add_bitWeight k
  have hmk := factorization_factorial_two_add_bitWeight (m - k)
  omega

/-- Exact 2-adic valuation of the central binomial coefficient:
`(Nat.centralBinom n).factorization 2 = bitWeight n`. -/
theorem factorization_centralBinom_two (n : ℕ) :
    (Nat.centralBinom n).factorization 2 = bitWeight n := by
  rw [Nat.centralBinom_eq_two_mul_choose]
  have h := factorization_choose_two_add_bitWeight (m := 2 * n) (k := n) (by omega)
  rw [show 2 * n - n = n by omega, bitWeight_two_mul] at h
  omega

/-- Exact 2-adic divisibility characterization for `Nat.centralBinom n`:
`2 ^ L ∣ Nat.centralBinom n ↔ L ≤ bitWeight n`. -/
theorem two_pow_dvd_centralBinom_iff (L n : ℕ) :
    2 ^ L ∣ Nat.centralBinom n ↔ L ≤ bitWeight n := by
  rw [Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (Nat.centralBinom_ne_zero n),
    factorization_centralBinom_two]

/-- `Nat.centralBinom n ≡ 2 ^ L [MOD 2 ^ (L + 1)]` holds if and only if `bitWeight n = L`. -/
theorem centralBinom_modEq_two_pow_iff (L n : ℕ) :
    Nat.centralBinom n ≡ 2 ^ L [MOD 2 ^ (L + 1)] ↔ bitWeight n = L := by
  have hdiv : 2 ^ L ∣ Nat.centralBinom n ↔ L ≤ bitWeight n := two_pow_dvd_centralBinom_iff L n
  have hdiv1 : 2 ^ (L + 1) ∣ Nat.centralBinom n ↔ L + 1 ≤ bitWeight n :=
    two_pow_dvd_centralBinom_iff (L + 1) n
  constructor
  · intro hmod
    have h2L : 2 ^ L ∣ Nat.centralBinom n := by
      have h1 : 2 ^ L ∣ 2 ^ (L + 1) := pow_dvd_pow 2 (Nat.le_succ L)
      have h2 : Nat.centralBinom n % 2 ^ L = (2 ^ L) % 2 ^ L := by
        have := hmod.of_dvd h1
        exact this
      rw [Nat.mod_self] at h2
      exact Nat.dvd_of_mod_eq_zero h2
    have hnot : ¬ 2 ^ (L + 1) ∣ Nat.centralBinom n := by
      intro hd
      have hmod0 : Nat.centralBinom n % 2 ^ (L + 1) = 0 := Nat.mod_eq_zero_of_dvd hd
      have hmod' : (2 ^ L) % 2 ^ (L + 1) = 2 ^ L := Nat.mod_eq_of_lt
        (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self L))
      have heq : 0 = 2 ^ L := by rw [← hmod0, hmod, hmod']
      exact (pow_ne_zero L (by decide)) heq.symm
    have hle := hdiv.mp h2L
    have hlt := mt hdiv1.mpr hnot
    omega
  · intro hbw
    have h2L : 2 ^ L ∣ Nat.centralBinom n := hdiv.mpr (le_of_eq hbw.symm)
    have hnot : ¬ 2 ^ (L + 1) ∣ Nat.centralBinom n := mt hdiv1.mp (by omega)
    rcases h2L with ⟨q, hq⟩
    have hq_odd : q % 2 = 1 := by
      by_contra hne
      have hq2 : 2 ∣ q := Nat.dvd_of_mod_eq_zero (by omega)
      rcases hq2 with ⟨r, rfl⟩
      apply hnot
      refine ⟨r, ?_⟩
      rw [hq, pow_succ]
      ring
    rw [Nat.ModEq, hq, pow_succ]
    have h1 : (2 ^ L * q) % (2 ^ L * 2) = 2 ^ L * (q % 2) := Nat.mul_mod_mul_left _ _ _
    have h2 : (2 ^ L) % (2 ^ L * 2) = 2 ^ L :=
      Nat.mod_eq_of_lt (by have : 0 < 2 ^ L := pow_pos (by decide) L; omega)
    rw [h1, hq_odd, mul_one, h2]

/-- Subadditivity of `bitWeight`: `bitWeight (u + v) ≤ bitWeight u + bitWeight v`. -/
theorem bitWeight_add_le (u v : ℕ) : bitWeight (u + v) ≤ bitWeight u + bitWeight v := by
  have h := factorization_choose_two_add_bitWeight (m := u + v) (k := u) (Nat.le_add_right u v)
  rw [Nat.add_sub_cancel_left] at h
  omega

/-- Parity of `m.choose k` via `bitWeight`: for `k ≤ m`, `Odd (m.choose k)` iff
`bitWeight k + bitWeight (m - k) = bitWeight m`. -/
theorem odd_choose_iff_bitWeight {m k : ℕ} (hk : k ≤ m) :
    Odd (m.choose k) ↔ bitWeight k + bitWeight (m - k) = bitWeight m := by
  have h := factorization_choose_two_add_bitWeight hk
  have hc_ne : m.choose k ≠ 0 := Nat.ne_of_gt (Nat.choose_pos hk)
  rw [Nat.odd_iff]
  constructor
  · intro hodd
    have h0 : (m.choose k).factorization 2 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (by omega)
    omega
  · intro heq
    have h0 : (m.choose k).factorization 2 = 0 := by omega
    have hndvd : ¬ 2 ∣ m.choose k := by
      intro hd
      have h1 : 1 ≤ (m.choose k).factorization 2 :=
        (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two hc_ne).mp hd
      omega
    omega

/-- `bitWeight` of a base-`2 ^ L` decomposition `r + 2 ^ L * q` with `r < 2 ^ L`. -/
theorem bitWeight_add_two_pow_mul (L r q : ℕ) (hr : r < 2 ^ L) :
    bitWeight (r + 2 ^ L * q) = bitWeight r + bitWeight q := by
  induction L generalizing r q with
  | zero =>
    have hr0 : r = 0 := by simpa using hr
    subst hr0
    simp
  | succ L ih =>
    have h2 : 2 ^ (L + 1) * q = 2 * (2 ^ L * q) := by ring
    have hr' : r / 2 < 2 ^ L := by
      have : 2 ^ (L + 1) = 2 * 2 ^ L := by ring
      omega
    have hdiv : (r + 2 ^ (L + 1) * q) / 2 = r / 2 + 2 ^ L * q := by
      rw [h2, Nat.add_mul_div_left _ _ (by decide)]
    have hmod : (r + 2 ^ (L + 1) * q) % 2 = r % 2 := by
      rw [h2, Nat.add_mul_mod_self_left]
    rw [bitWeight_eq (r + 2 ^ (L + 1) * q), hdiv, hmod, ih (r / 2) q hr', bitWeight_eq r]
    ring

/-- `bitWeight (2 ^ L - 1) = L`. -/
theorem bitWeight_two_pow_sub_one (L : ℕ) : bitWeight (2 ^ L - 1) = L := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hpos : 1 ≤ 2 ^ L := Nat.one_le_pow L 2 (by decide)
    have h : 2 ^ (L + 1) - 1 = 2 * (2 ^ L - 1) + 1 := by
      rw [pow_succ]
      omega
    rw [h, bitWeight_two_mul_add_one, ih]

/-- If `u < 2 ^ L`, `v < 2 ^ L`, and `2 ^ L ≤ u + v`, then there is a carry, so
`bitWeight (u + v) < bitWeight u + bitWeight v`. -/
theorem bitWeight_add_lt_of_ge_two_pow (L : ℕ) :
    ∀ {u v : ℕ}, u < 2 ^ L → v < 2 ^ L → 2 ^ L ≤ u + v →
      bitWeight (u + v) < bitWeight u + bitWeight v := by
  induction L with
  | zero =>
    intro u v hu hv huv
    simp only [pow_zero] at hu hv huv
    omega
  | succ L ih =>
    intro u v hu hv huv
    have h2 : 2 ^ (L + 1) = 2 * 2 ^ L := by ring
    have hu' : u / 2 < 2 ^ L := by omega
    have hv' : v / 2 < 2 ^ L := by omega
    have hbu := Nat.mod_two_eq_zero_or_one u
    have hbv := Nat.mod_two_eq_zero_or_one v
    rcases hbu with hu0 | hu1 <;> rcases hbv with hv0 | hv1
    · have huv_ge : 2 ^ L ≤ u / 2 + v / 2 := by omega
      have hdiv : (u + v) / 2 = u / 2 + v / 2 := by omega
      have hmod : (u + v) % 2 = 0 := by omega
      rw [bitWeight_eq (u + v), hdiv, hmod, bitWeight_eq u, bitWeight_eq v, hu0, hv0]
      have := ih hu' hv' huv_ge
      omega
    · have huv_ge : 2 ^ L ≤ u / 2 + v / 2 := by omega
      have hdiv : (u + v) / 2 = u / 2 + v / 2 := by omega
      have hmod : (u + v) % 2 = 1 := by omega
      rw [bitWeight_eq (u + v), hdiv, hmod, bitWeight_eq u, bitWeight_eq v, hu0, hv1]
      have := ih hu' hv' huv_ge
      omega
    · have huv_ge : 2 ^ L ≤ u / 2 + v / 2 := by omega
      have hdiv : (u + v) / 2 = u / 2 + v / 2 := by omega
      have hmod : (u + v) % 2 = 1 := by omega
      rw [bitWeight_eq (u + v), hdiv, hmod, bitWeight_eq u, bitWeight_eq v, hu1, hv0]
      have := ih hu' hv' huv_ge
      omega
    · have hdiv : (u + v) / 2 = u / 2 + v / 2 + 1 := by omega
      have hmod : (u + v) % 2 = 0 := by omega
      rw [bitWeight_eq (u + v), hdiv, hmod, bitWeight_eq u, bitWeight_eq v, hu1, hv1]
      have h1 : bitWeight (u / 2 + v / 2 + 1) ≤ bitWeight (u / 2 + v / 2) + bitWeight 1 :=
        bitWeight_add_le _ 1
      have h2' : bitWeight (u / 2 + v / 2) ≤ bitWeight (u / 2) + bitWeight (v / 2) :=
        bitWeight_add_le _ _
      have hb1 : bitWeight 1 = 1 := by rw [bitWeight_eq]; simp
      omega

/-- Three digits `d₀, d₁, d₂ < 2 ^ L` whose sum is `2 ^ (L + 1) - 2` always satisfy
`L < bitWeight d₀ + bitWeight d₁ + bitWeight d₂`. -/
theorem lt_bitWeight_three_digits {L d₀ d₁ d₂ : ℕ} (hL : 1 ≤ L)
    (hd₀ : d₀ < 2 ^ L) (hd₁ : d₁ < 2 ^ L) (hd₂ : d₂ < 2 ^ L)
    (hsum : d₀ + d₁ + d₂ = 2 ^ (L + 1) - 2) :
    L < bitWeight d₀ + bitWeight d₁ + bitWeight d₂ := by
  have hpow : 2 ≤ 2 ^ L := by
    calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) hL
  have hbw_sum : bitWeight (d₀ + d₁ + d₂) = L := by
    rw [hsum]
    have h : 2 ^ (L + 1) - 2 = 2 * (2 ^ L - 1) := by
      rw [pow_succ]
      omega
    rw [h, bitWeight_two_mul, bitWeight_two_pow_sub_one]
  have hsum_ge : 2 ^ L ≤ d₀ + d₁ + d₂ := by
    rw [hsum, pow_succ]
    omega
  by_cases h01 : 2 ^ L ≤ d₀ + d₁
  · have hlt := bitWeight_add_lt_of_ge_two_pow L hd₀ hd₁ h01
    have hle := bitWeight_add_le (d₀ + d₁) d₂
    omega
  · push Not at h01
    have hlt := bitWeight_add_lt_of_ge_two_pow L h01 hd₂ hsum_ge
    have hle := bitWeight_add_le d₀ d₁
    omega

/-- **Sign-safe 3-block encoding of `Odd (A.choose B)` via `bitWeight`**:
Let `P = 2 ^ L` (`L ≥ 4`), `0 ≤ A < P / 2`, and `|B| < P / 2` (`B : ℤ`).
Define `N₀ : ℤ := B + P * (A - B) + P ^ 2 * (P - 1 - A)`.
Then `16 < N₀` unconditionally, and `bitWeight N₀.toNat = L` if and only if
`0 ≤ B`, `B.toNat ≤ A`, and `Odd (A.choose B.toNat)`. -/
theorem signSafe_threeBlock_bitWeight_iff {L A : ℕ} {B : ℤ}
    (hL : 4 ≤ L) (hA : 2 * A < 2 ^ L) (hB : 2 * |B| < (2 ^ L : ℤ)) :
    16 < B + (2 ^ L : ℤ) * ((A : ℤ) - B) + (2 ^ L : ℤ) ^ 2 * ((2 ^ L : ℤ) - 1 - (A : ℤ)) ∧
    (bitWeight (B + (2 ^ L : ℤ) * ((A : ℤ) - B) +
      (2 ^ L : ℤ) ^ 2 * ((2 ^ L : ℤ) - 1 - (A : ℤ))).toNat = L ↔
        0 ≤ B ∧ B.toNat ≤ A ∧ Odd (A.choose B.toNat)) := by
  set P : ℕ := 2 ^ L with hP_def
  have hP16 : 16 ≤ P := by
    calc 16 = 2 ^ 4 := by norm_num
    _ ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) hL
  set N₀ : ℤ := B + (P : ℤ) * ((A : ℤ) - B) + (P : ℤ) ^ 2 * ((P : ℤ) - 1 - (A : ℤ))
  have hB_lo : -(P : ℤ) < 2 * B := by linarith [neg_abs_le B]
  have hB_hi : 2 * B < (P : ℤ) := by linarith [le_abs_self B]
  have hA_z : 2 * (A : ℤ) < (P : ℤ) := by exact_mod_cast hA
  have hN₀_gt : 16 < N₀ := by
    have hP_z : (16 : ℤ) ≤ (P : ℤ) := by exact_mod_cast hP16
    have h2 : -(P : ℤ) < (A : ℤ) - B := by omega
    have h3 : -(P : ℤ) < B := by omega
    have h4 : (P : ℤ) ^ 2 * ((P : ℤ) - 1 - (A : ℤ)) ≥ (P : ℤ) ^ 2 * 7 := by
      have : (7 : ℤ) ≤ (P : ℤ) - 1 - (A : ℤ) := by omega
      nlinarith
    nlinarith
  have hN₀_eq : B + (2 ^ L : ℤ) * ((A : ℤ) - B) +
      (2 ^ L : ℤ) ^ 2 * ((2 ^ L : ℤ) - 1 - (A : ℤ)) = N₀ := by
    simp only [N₀, P]
    push_cast
    rfl
  rw [hN₀_eq]
  refine ⟨hN₀_gt, ?_⟩
  have hN₀_nn : 0 ≤ N₀ := by omega
  have h3dig : ∀ d₀ d₁ d₂ : ℕ, d₀ < P → d₁ < P → d₂ < P →
      N₀ = (d₀ : ℤ) + (P : ℤ) * (d₁ : ℤ) + (P : ℤ) ^ 2 * (d₂ : ℤ) →
      bitWeight N₀.toNat = bitWeight d₀ + bitWeight d₁ + bitWeight d₂ := by
    intro d₀ d₁ d₂ hd₀ hd₁ hd₂ heq
    have hnat : N₀.toNat = d₀ + P * (d₁ + P * d₂) := by
      have hcast : (N₀.toNat : ℤ) = ((d₀ + P * (d₁ + P * d₂) : ℕ) : ℤ) := by
        rw [Int.toNat_of_nonneg hN₀_nn, heq]
        push_cast
        ring
      exact Int.ofNat.inj hcast
    rw [hnat, hP_def, bitWeight_add_two_pow_mul L d₀ (d₁ + 2 ^ L * d₂) hd₀,
      bitWeight_add_two_pow_mul L d₁ d₂ hd₁, add_assoc]
  by_cases hB0 : 0 ≤ B
  · set b : ℕ := B.toNat
    have hb_eq : (b : ℤ) = B := Int.toNat_of_nonneg hB0
    have hb_lt : 2 * b < P := by omega
    by_cases hba : b ≤ A
    · have hd₀ : b < P := by omega
      have hd₁ : A - b < P := by omega
      have hd₂ : P - 1 - A < P := by omega
      have hrepr : N₀ = (b : ℤ) + (P : ℤ) * ((A - b : ℕ) : ℤ) +
          (P : ℤ) ^ 2 * ((P - 1 - A : ℕ) : ℤ) := by
        simp only [N₀]
        rw [← hb_eq, Nat.cast_sub hba, Nat.cast_sub (show A ≤ P - 1 by omega),
          Nat.cast_sub (show 1 ≤ P by omega), Nat.cast_one]
      have hbw := h3dig b (A - b) (P - 1 - A) hd₀ hd₁ hd₂ hrepr
      have hcomp : bitWeight A + bitWeight (P - 1 - A) = L := by
        have hodd : Odd ((2 ^ L - 1).choose A) :=
          (odd_choose_two_pow_sub_one_iff L A).mpr (by omega)
        have h := (odd_choose_iff_bitWeight (m := 2 ^ L - 1) (k := A) (by omega)).mp hodd
        rw [bitWeight_two_pow_sub_one] at h
        exact h
      have hle_ab : bitWeight A ≤ bitWeight b + bitWeight (A - b) := by
        have h := bitWeight_add_le b (A - b)
        rwa [Nat.add_sub_of_le hba] at h
      rw [hbw]
      constructor
      · intro hEq
        refine ⟨hB0, hba, (odd_choose_iff_bitWeight hba).mpr (by omega)⟩
      · rintro ⟨-, -, hodd⟩
        have hEq := (odd_choose_iff_bitWeight hba).mp hodd
        omega
    · push Not at hba
      have hd₀ : b < P := by omega
      have hd₁ : P + A - b < P := by omega
      have hd₂ : P - 2 - A < P := by omega
      have hrepr : N₀ = (b : ℤ) + (P : ℤ) * ((P + A - b : ℕ) : ℤ) +
          (P : ℤ) ^ 2 * ((P - 2 - A : ℕ) : ℤ) := by
        simp only [N₀]
        rw [← hb_eq, Nat.cast_sub (show b ≤ P + A by omega), Nat.cast_add,
          Nat.cast_sub (show A ≤ P - 2 by omega), Nat.cast_sub (show 2 ≤ P by omega)]
        push_cast
        ring
      have hbw := h3dig b (P + A - b) (P - 2 - A) hd₀ hd₁ hd₂ hrepr
      have hsum : b + (P + A - b) + (P - 2 - A) = 2 ^ (L + 1) - 2 := by
        rw [pow_succ, ← hP_def]
        omega
      have hlt := lt_bitWeight_three_digits (by omega) hd₀ hd₁ hd₂ hsum
      rw [hbw]
      constructor
      · intro hEq; omega
      · rintro ⟨-, hle, -⟩; omega
  · push Not at hB0
    set m : ℕ := (-B).toNat
    have hm_pos : 1 ≤ m := by omega
    have hm_eq : (m : ℤ) = -B := Int.toNat_of_nonneg (by omega)
    have hm_lt : 2 * m < P := by omega
    have hd₀ : P - m < P := by omega
    have hd₁ : A + m - 1 < P := by omega
    have hd₂ : P - 1 - A < P := by omega
    have hrepr : N₀ = ((P - m : ℕ) : ℤ) + (P : ℤ) * ((A + m - 1 : ℕ) : ℤ) +
        (P : ℤ) ^ 2 * ((P - 1 - A : ℕ) : ℤ) := by
      simp only [N₀]
      have hB_eq : B = -(m : ℤ) := by omega
      rw [hB_eq, Nat.cast_sub (show m ≤ P by omega),
        Nat.cast_sub (show 1 ≤ A + m by omega), Nat.cast_add,
        Nat.cast_sub (show A ≤ P - 1 by omega), Nat.cast_sub (show 1 ≤ P by omega)]
      push_cast
      ring
    have hbw := h3dig (P - m) (A + m - 1) (P - 1 - A) hd₀ hd₁ hd₂ hrepr
    have hsum : (P - m) + (A + m - 1) + (P - 1 - A) = 2 ^ (L + 1) - 2 := by
      rw [pow_succ, ← hP_def]
      omega
    have hlt := lt_bitWeight_three_digits (by omega) hd₀ hd₁ hd₂ hsum
    rw [hbw]
    constructor
    · intro hEq; omega
    · rintro ⟨hnn, -, -⟩; omega

/-- Bit extraction for a base-`2 ^ K` decomposition `a + 2 ^ K * b` with `a < 2 ^ K`. -/
private lemma testBit_add_two_pow_mul (K a b i : ℕ) (ha : a < 2 ^ K) :
    (a + 2 ^ K * b).testBit i = if i < K then a.testBit i else b.testBit (i - K) := by
  induction K generalizing a b i with
  | zero =>
    have ha0 : a = 0 := by simpa using ha
    subst ha0
    simp
  | succ K ih =>
    have h2 : 2 ^ (K + 1) * b = 2 * (2 ^ K * b) := by ring
    cases i with
    | zero =>
      simp only [Nat.testBit_zero, Nat.zero_lt_succ, ↓reduceIte]
      rw [h2, Nat.add_mul_mod_self_left]
    | succ i' =>
      have ha' : a / 2 < 2 ^ K := by
        have : 2 ^ (K + 1) = 2 * 2 ^ K := by ring
        omega
      have hdiv : (a + 2 ^ (K + 1) * b) / 2 = a / 2 + 2 ^ K * b := by
        rw [h2, Nat.add_mul_div_left _ _ (by decide)]
      rw [Nat.testBit_succ, hdiv, ih (a / 2) b i' ha', Nat.testBit_succ]
      by_cases hi : i' < K
      · simp [hi, Nat.succ_lt_succ hi]
      · have hnot : ¬ i' + 1 < K + 1 := by omega
        simp [hi, hnot]

/-- Splitting a combined two-block binomial parity
`Odd ((M₁ + 2 ^ K * M₂).choose (W₁ + 2 ^ K * W₂))` when `M₁ < 2 ^ K` and `W₁ < 2 ^ K`. -/
theorem odd_choose_twoBlock_iff {K M₁ M₂ W₁ W₂ : ℕ}
    (hM₁ : M₁ < 2 ^ K) (hW₁ : W₁ < 2 ^ K) :
    Odd ((M₁ + 2 ^ K * M₂).choose (W₁ + 2 ^ K * W₂)) ↔
      Odd (M₁.choose W₁) ∧ Odd (M₂.choose W₂) := by
  rw [odd_choose_iff_testBit_imp, odd_choose_iff_testBit_imp, odd_choose_iff_testBit_imp]
  constructor
  · intro h
    constructor
    · intro i hi
      have h' := h i
      rw [testBit_add_two_pow_mul K W₁ W₂ i hW₁, testBit_add_two_pow_mul K M₁ M₂ i hM₁] at h'
      by_cases hiK : i < K
      · simp only [hiK, ↓reduceIte] at h'
        exact h' hi
      · exfalso
        have h0 : W₁.testBit i = false := Nat.testBit_eq_false_of_lt
          (lt_of_lt_of_le hW₁ (Nat.pow_le_pow_right (by decide) (by omega)))
        rw [hi] at h0
        exact Bool.noConfusion h0
    · intro i hi
      have h' := h (i + K)
      rw [testBit_add_two_pow_mul K W₁ W₂ (i + K) hW₁,
        testBit_add_two_pow_mul K M₁ M₂ (i + K) hM₁] at h'
      have hnot : ¬ i + K < K := by omega
      simp only [hnot, ↓reduceIte, Nat.add_sub_cancel] at h'
      exact h' hi
  · rintro ⟨h1, h2⟩ i hi
    rw [testBit_add_two_pow_mul K W₁ W₂ i hW₁] at hi
    rw [testBit_add_two_pow_mul K M₁ M₂ i hM₁]
    split_ifs at hi ⊢ with hiK
    · exact h1 i hi
    · exact h2 (i - K) hi

/-! ### 3. `H₁`-Free Kronecker Masking -/

/-- Binary mask `M_F(Q, N_K) = (Q ^ (2 * N_K + 3) - 1) - (Q - 1) * Q ^ N_K`, which has all binary
bits equal to `1` in `[0, (2 * N_K + 3) * q)` except a zero block of width `q` at digit `N_K`. -/
def zeroDigitMask (Q N_K : ℕ) : ℕ :=
  (Q ^ (2 * N_K + 3) - 1) - (Q - 1) * Q ^ N_K

/-- Upper bound `zeroDigitMask Q N_K < Q ^ (2 * N_K + 3)` for `1 ≤ Q`. -/
theorem zeroDigitMask_lt {Q N_K : ℕ} (hQ : 1 ≤ Q) :
    zeroDigitMask Q N_K < Q ^ (2 * N_K + 3) := by
  unfold zeroDigitMask
  have h1 : 1 ≤ Q ^ (2 * N_K + 3) := Nat.one_le_pow _ _ hQ
  omega

/-- Exact integer cast formula for `zeroDigitMask Q N_K` when `1 ≤ Q`. -/
theorem zeroDigitMask_cast_int {Q N_K : ℕ} (hQ : 1 ≤ Q) :
    (zeroDigitMask Q N_K : ℤ) =
      ((Q : ℤ) ^ (2 * N_K + 3) - 1) - ((Q : ℤ) - 1) * (Q : ℤ) ^ N_K := by
  unfold zeroDigitMask
  have h1 : 1 ≤ Q ^ (2 * N_K + 3) := Nat.one_le_pow _ _ hQ
  have h2 : (Q - 1) * Q ^ N_K ≤ Q ^ (2 * N_K + 3) - 1 := by
    have h3 : Q * Q ^ N_K ≤ Q ^ (2 * N_K + 3) := by
      rw [← pow_succ']; exact Nat.pow_le_pow_right hQ (by omega)
    have h4 : 1 ≤ Q ^ N_K := Nat.one_le_pow _ _ hQ
    have h5 : (Q - 1) * Q ^ N_K + Q ^ N_K = Q * Q ^ N_K := by
      rw [← add_one_mul, Nat.sub_add_cancel hQ]
    omega
  rw [Nat.cast_sub h2, Nat.cast_sub h1, Nat.cast_mul, Nat.cast_sub hQ]
  push_cast; ring

/-- When `Q = 2 ^ q` (`q ≥ 1`), `Odd ((zeroDigitMask Q N_K).choose F)` holds if and only if
`F < Q ^ (2 * N_K + 3)` and the `N_K`-th base-`Q` digit of `F` is `0`. -/
theorem odd_choose_zeroDigitMask_iff {q N_K F : ℕ} (hq : 1 ≤ q) :
    Odd ((zeroDigitMask (2 ^ q) N_K).choose F) ↔
      F < (2 ^ q) ^ (2 * N_K + 3) ∧ (F / (2 ^ q) ^ N_K) % (2 ^ q) = 0 := by
  set Q : ℕ := 2 ^ q
  have hQ_pos : 0 < Q := pow_pos (by decide) q
  have hQ_pow : ∀ k : ℕ, Q ^ k = 2 ^ (q * k) := fun k ↦ by simp only [Q, ← pow_mul]
  have hM_eq : zeroDigitMask Q N_K =
      (2 ^ (q * N_K) - 1) + 2 ^ (q * N_K) * (0 + 2 ^ q * (2 ^ (q * (N_K + 2)) - 1)) := by
    unfold zeroDigitMask
    rw [hQ_pow, hQ_pow, zero_add, ← mul_assoc, ← pow_add,
      show q * N_K + q = q * (N_K + 1) by ring]
    have h1 : 1 ≤ 2 ^ (q * N_K) := Nat.one_le_pow _ 2 (by decide)
    have h2 : 1 ≤ 2 ^ (q * (N_K + 2)) := Nat.one_le_pow _ 2 (by decide)
    have h4 : (Q - 1) * 2 ^ (q * N_K) = 2 ^ (q * (N_K + 1)) - 2 ^ (q * N_K) := by
      have : Q * 2 ^ (q * N_K) = 2 ^ (q * (N_K + 1)) := by
        rw [show q * (N_K + 1) = q + q * N_K by ring, pow_add]
      rw [Nat.sub_mul, one_mul, this]
    have h5 : 2 ^ (q * (N_K + 1)) * 2 ^ (q * (N_K + 2)) = 2 ^ (q * (2 * N_K + 3)) := by
      rw [← pow_add]; congr 1; ring
    rw [h4, Nat.mul_sub_left_distrib, mul_one, h5]
    have h6 : 2 ^ (q * N_K) ≤ 2 ^ (q * (N_K + 1)) :=
      Nat.pow_le_pow_right (by decide) (by nlinarith)
    have h7 : 2 ^ (q * (N_K + 1)) ≤ 2 ^ (q * (2 * N_K + 3)) :=
      Nat.pow_le_pow_right (by decide) (by nlinarith)
    omega
  set r₀ : ℕ := F % 2 ^ (q * N_K)
  set dN : ℕ := (F / 2 ^ (q * N_K)) % 2 ^ q
  set hi : ℕ := F / 2 ^ (q * (N_K + 1))
  have hr₀_lt : r₀ < 2 ^ (q * N_K) := Nat.mod_lt F (pow_pos (by decide) _)
  have hdN_lt : dN < 2 ^ q := Nat.mod_lt _ (pow_pos (by decide) _)
  have hF_split : F = r₀ + 2 ^ (q * N_K) * (dN + 2 ^ q * hi) := by
    have h1 : F = r₀ + 2 ^ (q * N_K) * (F / 2 ^ (q * N_K)) := by
      rw [add_comm]; exact (Nat.div_add_mod F (2 ^ (q * N_K))).symm
    have h2 : F / 2 ^ (q * N_K) = dN + 2 ^ q * ((F / 2 ^ (q * N_K)) / 2 ^ q) := by
      rw [add_comm]; exact (Nat.div_add_mod _ (2 ^ q)).symm
    have h3 : (F / 2 ^ (q * N_K)) / 2 ^ q = hi := by
      rw [Nat.div_div_eq_div_mul, ← pow_add, show q * N_K + q = q * (N_K + 1) by ring]
    rw [h3] at h2; rw [h1, h2]
  have hlt1 : 2 ^ (q * N_K) - 1 < 2 ^ (q * N_K) := Nat.sub_lt (pow_pos (by decide) _) (by decide)
  have h0lt : 0 < 2 ^ q := pow_pos (by decide) q
  have hlhs : Odd ((zeroDigitMask Q N_K).choose F) ↔ dN = 0 ∧ hi < 2 ^ (q * (N_K + 2)) := by
    conv_lhs => rw [hM_eq, hF_split]
    rw [odd_choose_twoBlock_iff hlt1 hr₀_lt,
      odd_choose_two_pow_sub_one_iff (q * N_K) r₀,
      odd_choose_twoBlock_iff h0lt hdN_lt,
      odd_choose_two_pow_sub_one_iff (q * (N_K + 2)) hi]
    have h0_iff : Odd ((0 : ℕ).choose dN) ↔ dN = 0 := by cases dN <;> simp
    rw [h0_iff]
    simp [hr₀_lt]
  have hmul : 2 ^ (q * (N_K + 1)) * 2 ^ (q * (N_K + 2)) = 2 ^ (q * (2 * N_K + 3)) := by
    rw [← pow_add]; congr 1; ring
  have hhi_iff : hi < 2 ^ (q * (N_K + 2)) ↔ F < (2 ^ q) ^ (2 * N_K + 3) := by
    rw [hQ_pow, ← hmul]
    constructor
    · intro hhi
      have hdm := Nat.div_add_mod F (2 ^ (q * (N_K + 1)))
      have hpos : 0 < 2 ^ (q * (N_K + 1)) := pow_pos (by decide : 0 < 2) (q * (N_K + 1))
      have hmod_lt := Nat.mod_lt F hpos
      have hge : F / 2 ^ (q * (N_K + 1)) + 1 ≤ 2 ^ (q * (N_K + 2)) := hhi
      nlinarith only [hdm, hmod_lt, hge, hpos]
    · intro hF_lt
      exact Nat.div_lt_of_lt_mul hF_lt
  rw [hlhs, hhi_iff, hQ_pow N_K]
  exact and_comm

/-! ### 4. Self-Contained Radix Mask and Kronecker Convolution Bounds -/

/-- Target Kronecker exponent `(d + 1) ^ m`. -/
def sunTarget (d m : ℕ) : ℕ := (d + 1) ^ m

/-- At arity `0`, `sunTarget d 0 = 1`. -/
@[simp] theorem sunTarget_zero_right (d : ℕ) : sunTarget d 0 = 1 := by simp [sunTarget]

/-- Positivity of `sunTarget d m`. -/
theorem sunTarget_pos (d m : ℕ) : 0 < sunTarget d m := Nat.pow_pos (Nat.succ_pos d)

/-- Every Kronecker weight `kroneckerWeight d j` is strictly below `sunTarget d m` when `1 ≤ d`. -/
theorem kroneckerWeight_lt_sunTarget {d m : ℕ} (hd : 1 ≤ d) (j : Fin m) :
    kroneckerWeight d j < sunTarget d m := by
  rw [kroneckerWeight_apply]
  exact Nat.pow_lt_pow_right (by omega : 1 < d + 1) j.isLt

/-- Base-`(d + 1)` Kronecker multi-index `∑ j : Fin m, μ j * kroneckerWeight d j`. -/
private def sunIndex {m : ℕ} (d : ℕ) (μ : Fin m → ℕ) : ℕ :=
  ∑ j : Fin m, μ j * kroneckerWeight d j

private lemma sunIndex_lt_target {m d : ℕ} {μ : Fin m → ℕ} (hμ : ∀ j : Fin m, μ j ≤ d) :
    sunIndex d μ < sunTarget d m := by
  induction m with
  | zero => simp [sunIndex, sunTarget]
  | succ m ih =>
    have hsplit : sunIndex d μ =
        μ 0 + (d + 1) * sunIndex d (fun j : Fin m ↦ μ j.succ) := by
      simp only [sunIndex, Fin.sum_univ_succ, kroneckerWeight_apply, Fin.val_zero, pow_zero,
        mul_one, Fin.val_succ, pow_succ', Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hrec := ih (μ := fun j : Fin m ↦ μ j.succ) fun j ↦ hμ j.succ
    have ht : sunTarget d (m + 1) = (d + 1) * sunTarget d m := by
      simp only [sunTarget, pow_succ']
    have h0 := hμ 0
    rw [hsplit, ht]; nlinarith

private lemma sunIndex_inj {m d : ℕ} {μ₁ μ₂ : Fin m → ℕ}
    (h₁ : ∀ j : Fin m, μ₁ j ≤ d) (h₂ : ∀ j : Fin m, μ₂ j ≤ d)
    (heq : sunIndex d μ₁ = sunIndex d μ₂) : μ₁ = μ₂ := by
  induction m with
  | zero => funext j; exact Fin.elim0 j
  | succ m ih =>
    have hsplit : ∀ μ : Fin (m + 1) → ℕ,
        sunIndex d μ = μ 0 + (d + 1) * sunIndex d (fun j : Fin m ↦ μ j.succ) := fun μ ↦ by
      simp only [sunIndex, Fin.sum_univ_succ, kroneckerWeight_apply, Fin.val_zero, pow_zero,
        mul_one, Fin.val_succ, pow_succ', Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsplit μ₁, hsplit μ₂] at heq
    have h0 : μ₁ 0 = μ₂ 0 := by
      have hmod := congrArg (· % (d + 1)) heq
      simp only [Nat.add_mul_mod_self_left] at hmod
      rwa [Nat.mod_eq_of_lt (by have := h₁ 0; omega),
        Nat.mod_eq_of_lt (by have := h₂ 0; omega)] at hmod
    have htail : sunIndex d (fun j : Fin m ↦ μ₁ j.succ) =
        sunIndex d (fun j : Fin m ↦ μ₂ j.succ) := by
      have : (d + 1) * sunIndex d (fun j : Fin m ↦ μ₁ j.succ) =
          (d + 1) * sunIndex d (fun j : Fin m ↦ μ₂ j.succ) := by omega
      exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos d) this
    have hsucc := ih (fun j ↦ h₁ j.succ) (fun j ↦ h₂ j.succ) htail
    funext j
    exact Fin.cases h0 (fun k ↦ congrFun hsucc k) j

/-- Guard-band radix mask `∑ j : Fin m, (U - 1) * (U ^ (d + 3)) ^ kroneckerWeight d j`. -/
def sunRadixMask (d m U : ℕ) : ℕ :=
  ∑ j : Fin m, (U - 1) * (U ^ (d + 3)) ^ kroneckerWeight d j

/-- At arity `0`, `sunRadixMask` vanishes. -/
@[simp] theorem sunRadixMask_zero_arity (d U : ℕ) : sunRadixMask d 0 U = 0 := by
  simp [sunRadixMask]

/-- Univariate polynomial evaluating to `sunRadixMask P.totalDegree m U` at `![(U : ℤ)]`. -/
noncomputable def sunMaskPoly {m : ℕ} (P : MvPolynomial (Fin 1 ⊕ Fin m) ℤ) :
    MvPolynomial (Fin 1) ℤ :=
  ∑ j : Fin m, (MvPolynomial.X 0 - 1) *
    ((MvPolynomial.X 0) ^ (P.totalDegree + 3)) ^ kroneckerWeight P.totalDegree j

/-- Evaluation of `sunMaskPoly P` at `![(U : ℤ)]` for `1 ≤ U`. -/
theorem eval_sunMaskPoly {m : ℕ} (P : MvPolynomial (Fin 1 ⊕ Fin m) ℤ) {U : ℕ} (hU : 1 ≤ U) :
    MvPolynomial.eval ![(U : ℤ)] (sunMaskPoly P) = (sunRadixMask P.totalDegree m U : ℤ) := by
  unfold sunMaskPoly sunRadixMask
  rw [map_sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Nat.cast_mul, Int.ofNat_sub hU]
  simp

/-- Strict upper bound `sunRadixMask d m U < (U ^ (d + 3)) ^ sunTarget d m` for
`1 ≤ d` and `4 ≤ U`. -/
theorem sunRadixMask_lt_pow {m d U : ℕ} (hd : 1 ≤ d) (hU : 4 ≤ U) :
    sunRadixMask d m U < (U ^ (d + 3)) ^ sunTarget d m := by
  set Q : ℕ := U ^ (d + 3)
  set N : ℕ := sunTarget d m
  have hU_le_Q : U ≤ Q :=
    le_trans (le_of_eq (pow_one U).symm) (Nat.pow_le_pow_right (by omega) (by omega))
  have hQ2 : 2 ≤ Q := by omega
  have hgeom : ∀ k : ℕ, ∑ r ∈ Finset.range k, (Q - 1) * Q ^ r + 1 = Q ^ k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, pow_succ']
      have hQ1 : 1 ≤ Q := by omega
      have hmul : (Q - 1) * Q ^ k + Q ^ k = Q * Q ^ k := by
        rw [← add_one_mul, Nat.sub_add_cancel hQ1]
      omega
  have hsub : Finset.univ.image (kroneckerWeight (m := m) d) ⊆ Finset.range N := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨j, -, rfl⟩
    rw [Finset.mem_range, kroneckerWeight_apply]
    exact Nat.pow_lt_pow_right (by omega) j.isLt
  have hle : sunRadixMask d m U ≤ ∑ r ∈ Finset.range N, (Q - 1) * Q ^ r := by
    calc sunRadixMask d m U
        = ∑ j : Fin m, (U - 1) * Q ^ kroneckerWeight d j := rfl
      _ ≤ ∑ j : Fin m, (Q - 1) * Q ^ kroneckerWeight d j :=
          Finset.sum_le_sum fun j _ ↦ Nat.mul_le_mul_right _ (Nat.sub_le_sub_right hU_le_Q 1)
      _ = ∑ r ∈ Finset.univ.image (kroneckerWeight (m := m) d), (Q - 1) * Q ^ r :=
          (Finset.sum_image (f := fun r ↦ (Q - 1) * Q ^ r)
            (fun _ _ _ _ h ↦ (strictMono_kroneckerWeight hd).injective h)).symm
      _ ≤ ∑ r ∈ Finset.range N, (Q - 1) * Q ^ r :=
          Finset.sum_le_sum_of_subset hsub
  have hg := hgeom N
  omega

/-- At powers of two `U = 2 ^ s`, `sunRadixMask` coincides with `radixMask`. -/
theorem sunRadixMask_two_pow_eq {m d s : ℕ} (hd : 1 ≤ d) :
    sunRadixMask d m (2 ^ s) = radixMask d m (2 ^ s) := by
  have hself : Odd ((radixMask d m (2 ^ s)).choose (radixMask d m (2 ^ s))) := by
    rw [Nat.choose_self]; exact odd_one
  obtain ⟨x, hx, hsum⟩ := (odd_choose_radixMask_iff hd).mp hself
  have hle1 : radixMask d m (2 ^ s) ≤ sunRadixMask d m (2 ^ s) := by
    rw [hsum]
    exact Finset.sum_le_sum fun j _ ↦ Nat.mul_le_mul_right _ (by have := hx j; omega)
  have hodd2 : Odd ((radixMask d m (2 ^ s)).choose (sunRadixMask d m (2 ^ s))) :=
    (odd_choose_radixMask_iff hd).mpr
      ⟨fun _ ↦ 2 ^ s - 1, fun _ ↦ Nat.sub_lt (pow_pos (by decide) s) one_pos, rfl⟩
  exact le_antisymm (odd_choose_le hodd2) hle1

/-- Univariate dual Kronecker kernel polynomial built directly from `P.support`. -/
noncomputable def sunDualKernel {m : ℕ} (P : MvPolynomial (Fin 1 ⊕ Fin m) ℤ) (a : ℤ) :
    Polynomial ℤ :=
  ∑ c ∈ P.support,
    Polynomial.C (P.coeff c * (multinomCofactor P.totalDegree (fun j ↦ c (Sum.inr j)) : ℤ) *
      a ^ c (Sum.inl 0)) *
      Polynomial.X ^
        (sunTarget P.totalDegree m - sunIndex P.totalDegree (fun j ↦ c (Sum.inr j)))

/-- Formal Kronecker convolution series pairing `sunDualKernel P a` with the `x`-radix power. -/
noncomputable def sunConvSeries {m : ℕ} (P : MvPolynomial (Fin 1 ⊕ Fin m) ℤ) (a : ℤ)
    (x : Fin m → ℤ) : Polynomial ℤ :=
  sunDualKernel P a *
    (1 + ∑ j : Fin m, Polynomial.C (x j) *
      Polynomial.X ^ kroneckerWeight P.totalDegree j) ^ P.totalDegree

/-- Three-variable polynomial evaluating `sunConvSeries P a x` at packed `W₀` and `Q = U ^ (d + 3)`
without an auxiliary quotient variable `H₁`. -/
noncomputable def sunConvPoly {m : ℕ} (P : MvPolynomial (Fin 1 ⊕ Fin m) ℤ) :
    MvPolynomial (Fin 3) ℤ :=
  (∑ c ∈ P.support,
    MvPolynomial.C (P.coeff c * (multinomCofactor P.totalDegree (fun j ↦ c (Sum.inr j)) : ℤ)) *
      (MvPolynomial.X 0) ^ c (Sum.inl 0) *
      ((MvPolynomial.X 1) ^ (P.totalDegree + 3)) ^
        (sunTarget P.totalDegree m - sunIndex P.totalDegree (fun j ↦ c (Sum.inr j)))) *
    (1 + MvPolynomial.X 2) ^ P.totalDegree

/-- Evaluation of `sunConvPoly P` on a base-`Q` packed coordinate sum. -/
theorem eval_sunConvPoly_packed {m : ℕ} (P : MvPolynomial (Fin 1 ⊕ Fin m) ℤ)
    (a U_int : ℤ) (x : Fin m → ℤ) :
    MvPolynomial.eval
        ![a, U_int,
          ∑ j : Fin m, x j * (U_int ^ (P.totalDegree + 3)) ^ kroneckerWeight P.totalDegree j]
        (sunConvPoly P) =
      (sunConvSeries P a x).eval (U_int ^ (P.totalDegree + 3)) := by
  unfold sunConvPoly sunConvSeries sunDualKernel
  rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one,
    ← Polynomial.coe_evalRingHom (U_int ^ (P.totalDegree + 3)), map_sum, map_sum]
  simp only [Polynomial.coe_evalRingHom, map_mul, map_pow, map_add, map_one, map_sum,
    MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    Polynomial.eval_C, Polynomial.eval_X]
  have hv2 : (![a, U_int,
      ∑ j : Fin m, x j * (U_int ^ (P.totalDegree + 3)) ^ kroneckerWeight P.totalDegree j] :
      Fin 3 → ℤ) 2 =
      ∑ j : Fin m, x j * (U_int ^ (P.totalDegree + 3)) ^ kroneckerWeight P.totalDegree j := rfl
  rw [hv2]

/-- Explicit univariate bound polynomial controlling the radix threshold for `sunConvSeries P`. -/
noncomputable def sunRadixBoundPoly {m : ℕ} (P : MvPolynomial (Fin 1 ⊕ Fin m) ℤ) :
    MvPolynomial (Fin 1) ℤ :=
  MvPolynomial.C
    (8 * (1 + ∑ c ∈ P.support, |P.coeff c|) * (P.totalDegree.factorial : ℤ) *
      ((m : ℤ) + 1) ^ P.totalDegree) *
    ((MvPolynomial.X 0) ^ 2 + 1) ^ P.totalDegree

private lemma eval_sunRadixBoundPoly_eq {m : ℕ} (P : MvPolynomial (Fin 1 ⊕ Fin m) ℤ) (a : ℤ) :
    MvPolynomial.eval ![a] (sunRadixBoundPoly P) =
      8 * (1 + ∑ c ∈ P.support, |P.coeff c|) * (P.totalDegree.factorial : ℤ) *
        ((m : ℤ) + 1) ^ P.totalDegree * (a ^ 2 + 1) ^ P.totalDegree := by
  simp [sunRadixBoundPoly]

private lemma eight_le_eval_sunRadixBoundPoly {m : ℕ} (P : MvPolynomial (Fin 1 ⊕ Fin m) ℤ)
    (a : ℤ) : 8 ≤ MvPolynomial.eval ![a] (sunRadixBoundPoly P) := by
  rw [eval_sunRadixBoundPoly_eq]
  have h1 : (1 : ℤ) ≤ 1 + ∑ c ∈ P.support, |P.coeff c| := by
    have : (0 : ℤ) ≤ ∑ c ∈ P.support, |P.coeff c| :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  have h2 : (1 : ℤ) ≤ (P.totalDegree.factorial : ℤ) := by
    exact_mod_cast Nat.factorial_pos P.totalDegree
  have h3 : (1 : ℤ) ≤ ((m : ℤ) + 1) ^ P.totalDegree := one_le_pow₀ (by omega)
  have h4 : (1 : ℤ) ≤ (a ^ 2 + 1) ^ P.totalDegree := one_le_pow₀ (by nlinarith [sq_nonneg a])
  have h12 : (1 : ℤ) ≤ (1 + ∑ c ∈ P.support, |P.coeff c|) * (P.totalDegree.factorial : ℤ) := by
    nlinarith
  have h123 : (1 : ℤ) ≤ (1 + ∑ c ∈ P.support, |P.coeff c|) * (P.totalDegree.factorial : ℤ) *
      ((m : ℤ) + 1) ^ P.totalDegree := by nlinarith
  nlinarith

/-- Lower bound `2 ≤ eval ![a] (sunRadixBoundPoly P)` for every `a : ℤ`. -/
theorem two_le_eval_sunRadixBoundPoly {m : ℕ} (P : MvPolynomial (Fin 1 ⊕ Fin m) ℤ) (a : ℤ) :
    2 ≤ MvPolynomial.eval ![a] (sunRadixBoundPoly P) :=
  le_trans (by decide : (2 : ℤ) ≤ 8) (eight_le_eval_sunRadixBoundPoly P a)

private lemma poly_coeff_sum {ι : Type*} (s : Finset ι) (F : ι → Polynomial ℤ) (n : ℕ) :
    (∑ i ∈ s, F i).coeff n = ∑ i ∈ s, (F i).coeff n :=
  map_sum (AddMonoidHom.mk' (fun p : Polynomial ℤ ↦ p.coeff n)
    (fun p q ↦ Polynomial.coeff_add p q n)) F s

private lemma prod_C_mul_X_pow {m : ℕ} (d : ℕ) (x : Fin m → ℤ) (ν : Fin m → ℕ) :
    (∏ j : Fin m, (Polynomial.C (x j) * Polynomial.X ^ kroneckerWeight d j) ^ ν j) =
      Polynomial.C (∏ j : Fin m, x j ^ ν j) * Polynomial.X ^ sunIndex d ν := by
  have h1 : ∀ j : Fin m,
      (Polynomial.C (x j) * Polynomial.X ^ kroneckerWeight d j) ^ ν j =
        Polynomial.C (x j ^ ν j) * Polynomial.X ^ (ν j * kroneckerWeight d j) := fun j ↦ by
    rw [mul_pow, ← map_pow, ← pow_mul, mul_comm (kroneckerWeight d j) (ν j)]
  simp_rw [h1, Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum]
  rfl

private lemma support_sum_le_totalDegree {m : ℕ} (P : MvPolynomial (Fin 1 ⊕ Fin m) ℤ)
    {c : (Fin 1 ⊕ Fin m) →₀ ℕ} (hc : c ∈ P.support) :
    c (Sum.inl 0) + ∑ j : Fin m, c (Sum.inr j) ≤ P.totalDegree := by
  have hle : c.sum (fun _ k ↦ k) ≤ P.totalDegree := MvPolynomial.le_totalDegree hc
  have hsum : c.sum (fun _ k ↦ k) = c (Sum.inl 0) + ∑ j : Fin m, c (Sum.inr j) := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fintype.sum_sum_type, Fin.sum_univ_one]
  omega

/-- Middle-coefficient extraction: `(sunConvSeries P a x).coeff N = d! * P(a, x)`. -/
theorem coeff_target_sunConvSeries {m : ℕ} (P : MvPolynomial (Fin 1 ⊕ Fin m) ℤ)
    (a : ℤ) (x : Fin m → ℤ) :
    (sunConvSeries P a x).coeff (sunTarget P.totalDegree m) =
      (P.totalDegree.factorial : ℤ) * MvPolynomial.eval (Sum.elim ![a] x) P := by
  set d : ℕ := P.totalDegree
  set N : ℕ := sunTarget d m
  set F : Finset (Fin m → ℕ) :=
    (Fintype.piFinset fun _ : Fin m ↦ Finset.range (d + 1)).filter
      fun ν : Fin m → ℕ ↦ (∑ j : Fin m, ν j) ≤ d
  have hpow : (1 + ∑ j : Fin m, Polynomial.C (x j) * Polynomial.X ^ kroneckerWeight d j) ^ d =
      ∑ ν ∈ F, Polynomial.C ((multinomWeight d ν : ℤ) * ∏ j : Fin m, x j ^ ν j) *
        Polynomial.X ^ sunIndex d ν := by
    rw [one_add_sum_pow_eq (R := Polynomial ℤ) d _]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [prod_C_mul_X_pow, show ((multinomWeight d ν : ℕ) : Polynomial ℤ) =
        Polynomial.C (multinomWeight d ν : ℤ) by simp, ← mul_assoc, ← map_mul]
  unfold sunConvSeries sunDualKernel
  rw [hpow, Finset.sum_mul, poly_coeff_sum]
  rw [MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  set μ : Fin m → ℕ := fun j ↦ c (Sum.inr j)
  have hsum_le : c (Sum.inl 0) + ∑ j : Fin m, μ j ≤ d := support_sum_le_totalDegree P hc
  have hμ_le : (∑ j : Fin m, μ j) ≤ d := by omega
  have hμ_mem : μ ∈ F := by
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_range.mpr ?_, hμ_le⟩
    have hj : μ j ≤ ∑ k : Fin m, μ k :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
    omega
  have hμ_lt : sunIndex d μ < N :=
    sunIndex_lt_target fun j ↦
      le_trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)) hμ_le
  rw [Finset.mul_sum, poly_coeff_sum, Finset.sum_eq_single μ]
  · rw [mul_mul_mul_comm, ← map_mul, ← pow_add,
      Nat.sub_add_cancel (le_of_lt hμ_lt), Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self,
      mul_one]
    have hfac : (multinomCofactor d μ : ℤ) * (multinomWeight d μ : ℤ) = (d.factorial : ℤ) := by
      exact_mod_cast (mul_comm _ _).trans (multinomWeight_mul_cofactor hμ_le)
    have hprod : (∏ i : Fin 1 ⊕ Fin m, Sum.elim ![a] x i ^ c i) =
        a ^ c (Sum.inl 0) * ∏ j : Fin m, x j ^ μ j := by
      rw [Fintype.prod_sum_type, Fin.prod_univ_one]
      rfl
    rw [hprod]
    calc P.coeff c * (multinomCofactor d μ : ℤ) * a ^ c (Sum.inl 0) *
            ((multinomWeight d μ : ℤ) * ∏ j : Fin m, x j ^ μ j)
        = ((multinomCofactor d μ : ℤ) * (multinomWeight d μ : ℤ)) *
            (P.coeff c * (a ^ c (Sum.inl 0) * ∏ j : Fin m, x j ^ μ j)) := by ring
      _ = (d.factorial : ℤ) * (P.coeff c * (a ^ c (Sum.inl 0) * ∏ j : Fin m, x j ^ μ j)) := by
          rw [hfac]
  · intro ν hν hne
    rw [mul_mul_mul_comm, ← map_mul, ← pow_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    have hν_le : (∑ j : Fin m, ν j) ≤ d := (Finset.mem_filter.mp hν).2
    have hidx_ne : sunIndex d ν ≠ sunIndex d μ := fun heq ↦
      hne (sunIndex_inj
        (fun j ↦ le_trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j))
          hν_le)
        (fun j ↦ le_trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j))
          hμ_le) heq)
    split_ifs with h
    · exact absurd h (by dsimp only [d, N] at hμ_lt hidx_ne ⊢; omega)
    · ring
  · intro hnot; exact absurd hμ_mem hnot

private noncomputable def sunPolyL1 (f : Polynomial ℤ) : ℤ := ∑ i ∈ f.support, |f.coeff i|

private lemma sunPolyL1_nonneg (f : Polynomial ℤ) : 0 ≤ sunPolyL1 f :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

private lemma abs_coeff_le_sunPolyL1 (f : Polynomial ℤ) (r : ℕ) :
    |f.coeff r| ≤ sunPolyL1 f := by
  by_cases hr : r ∈ f.support
  · exact Finset.single_le_sum (f := fun i ↦ |f.coeff i|) (fun _ _ ↦ abs_nonneg _) hr
  · rw [Polynomial.notMem_support_iff.mp hr, abs_zero]; exact sunPolyL1_nonneg f

private lemma sunPolyL1_C_mul_X_pow (c : ℤ) (k : ℕ) :
    sunPolyL1 (Polynomial.C c * Polynomial.X ^ k) ≤ |c| := by
  by_cases hc : c = 0
  · simp [sunPolyL1, hc]
  · have hsupp : (Polynomial.C c * Polynomial.X ^ k).support ⊆ {k} := by
      intro i hi
      rw [Polynomial.mem_support_iff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hi
      rw [Finset.mem_singleton]
      by_contra hne; exact hi (by simp [hne])
    calc sunPolyL1 (Polynomial.C c * Polynomial.X ^ k)
        ≤ ∑ i ∈ ({k} : Finset ℕ), |(Polynomial.C c * Polynomial.X ^ k).coeff i| :=
          Finset.sum_le_sum_of_subset_of_nonneg hsupp fun _ _ _ ↦ abs_nonneg _
      _ = |c| := by simp

private lemma sunPolyL1_add_le (f g : Polynomial ℤ) :
    sunPolyL1 (f + g) ≤ sunPolyL1 f + sunPolyL1 g := by
  have hsub : (f + g).support ⊆ f.support ∪ g.support := Polynomial.support_add
  calc sunPolyL1 (f + g)
      ≤ ∑ i ∈ f.support ∪ g.support, |(f + g).coeff i| :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ abs_nonneg _
    _ ≤ ∑ i ∈ f.support ∪ g.support, (|f.coeff i| + |g.coeff i|) :=
        Finset.sum_le_sum fun i _ ↦ by rw [Polynomial.coeff_add]; exact abs_add_le _ _
    _ = (∑ i ∈ f.support ∪ g.support, |f.coeff i|) + ∑ i ∈ f.support ∪ g.support, |g.coeff i| :=
        Finset.sum_add_distrib
    _ = sunPolyL1 f + sunPolyL1 g := by
        congr 1
        · exact (Finset.sum_subset Finset.subset_union_left fun i _ hi ↦ by
            rw [Polynomial.notMem_support_iff.mp hi, abs_zero]).symm
        · exact (Finset.sum_subset Finset.subset_union_right fun i _ hi ↦ by
            rw [Polynomial.notMem_support_iff.mp hi, abs_zero]).symm

private lemma sunPolyL1_sum_le {ι : Type*} (s : Finset ι) (F : ι → Polynomial ℤ) :
    sunPolyL1 (∑ i ∈ s, F i) ≤ ∑ i ∈ s, sunPolyL1 (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sunPolyL1]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact le_trans (sunPolyL1_add_le _ _) (add_le_add (le_refl _) ih)

private lemma sunPolyL1_mul_le (f g : Polynomial ℤ) :
    sunPolyL1 (f * g) ≤ sunPolyL1 f * sunPolyL1 g := by
  have hf : f = ∑ i ∈ f.support, Polynomial.C (f.coeff i) * Polynomial.X ^ i := by
    conv_lhs => rw [Polynomial.as_sum_support_C_mul_X_pow f]
  have hg : g = ∑ j ∈ g.support, Polynomial.C (g.coeff j) * Polynomial.X ^ j := by
    conv_lhs => rw [Polynomial.as_sum_support_C_mul_X_pow g]
  conv_lhs => rw [hf, hg, Finset.sum_mul]
  calc sunPolyL1 (∑ i ∈ f.support, Polynomial.C (f.coeff i) * Polynomial.X ^ i *
            ∑ j ∈ g.support, Polynomial.C (g.coeff j) * Polynomial.X ^ j)
      ≤ ∑ i ∈ f.support, sunPolyL1 (Polynomial.C (f.coeff i) * Polynomial.X ^ i *
            ∑ j ∈ g.support, Polynomial.C (g.coeff j) * Polynomial.X ^ j) :=
        sunPolyL1_sum_le _ _
    _ ≤ ∑ i ∈ f.support, |f.coeff i| * sunPolyL1 g := Finset.sum_le_sum fun i _ ↦ by
        rw [Finset.mul_sum]
        calc sunPolyL1 (∑ j ∈ g.support,
                Polynomial.C (f.coeff i) * Polynomial.X ^ i *
                  (Polynomial.C (g.coeff j) * Polynomial.X ^ j))
            ≤ ∑ j ∈ g.support, sunPolyL1 (Polynomial.C (f.coeff i) * Polynomial.X ^ i *
                (Polynomial.C (g.coeff j) * Polynomial.X ^ j)) := sunPolyL1_sum_le _ _
          _ ≤ ∑ j ∈ g.support, |f.coeff i| * |g.coeff j| := Finset.sum_le_sum fun j _ ↦ by
              have hterm : Polynomial.C (f.coeff i) * Polynomial.X ^ i *
                  (Polynomial.C (g.coeff j) * Polynomial.X ^ j) =
                  Polynomial.C (f.coeff i * g.coeff j) * Polynomial.X ^ (i + j) := by
                rw [map_mul, pow_add]; ring
              rw [hterm, ← abs_mul]
              exact sunPolyL1_C_mul_X_pow _ _
          _ = |f.coeff i| * sunPolyL1 g := (Finset.mul_sum _ _ _).symm
    _ = sunPolyL1 f * sunPolyL1 g := (Finset.sum_mul _ _ _).symm

private lemma sunPolyL1_pow_le (f : Polynomial ℤ) :
    ∀ k : ℕ, sunPolyL1 (f ^ k) ≤ (sunPolyL1 f) ^ k
  | 0 => by
    have : (1 : Polynomial ℤ) = Polynomial.C 1 * Polynomial.X ^ 0 := by simp
    rw [pow_zero, pow_zero, this]
    simpa using sunPolyL1_C_mul_X_pow 1 0
  | k + 1 => by
    rw [pow_succ, pow_succ]
    exact le_trans (sunPolyL1_mul_le _ _)
      (mul_le_mul_of_nonneg_right (sunPolyL1_pow_le f k) (sunPolyL1_nonneg f))

private lemma sunPolyL1_convSeries_mul_eight_le {m : ℕ}
    (P : MvPolynomial (Fin 1 ⊕ Fin m) ℤ) (a : ℤ)
    {U : ℕ} (hU : 1 ≤ U) {x : Fin m → ℤ} (hx : ∀ j : Fin m, |x j| ≤ (U : ℤ)) :
    8 * sunPolyL1 (sunConvSeries P a x) ≤
      MvPolynomial.eval ![a] (sunRadixBoundPoly P) * (U : ℤ) ^ P.totalDegree := by
  set d : ℕ := P.totalDegree
  have hker : sunPolyL1 (sunDualKernel P a) ≤
      (∑ c ∈ P.support, |P.coeff c|) * (d.factorial : ℤ) * (a ^ 2 + 1) ^ d := by
    unfold sunDualKernel
    calc sunPolyL1 (∑ c ∈ P.support, _)
        ≤ ∑ c ∈ P.support,
            |P.coeff c * (multinomCofactor d (fun j ↦ c (Sum.inr j)) : ℤ) * a ^ c (Sum.inl 0)| :=
          le_trans (sunPolyL1_sum_le _ _)
            (Finset.sum_le_sum fun c _ ↦ sunPolyL1_C_mul_X_pow _ _)
      _ ≤ ∑ c ∈ P.support, |P.coeff c| * (d.factorial : ℤ) * (a ^ 2 + 1) ^ d := by
          refine Finset.sum_le_sum fun c hc ↦ ?_
          have hsum_le := support_sum_le_totalDegree P hc
          have hμ_le : (∑ j : Fin m, c (Sum.inr j)) ≤ d := by omega
          have hcof : (multinomCofactor d (fun j ↦ c (Sum.inr j)) : ℤ) ≤ (d.factorial : ℤ) := by
            have hmul := multinomWeight_mul_cofactor hμ_le
            have hpos : 0 < multinomWeight d (fun j ↦ c (Sum.inr j)) := by
              by_contra h0
              have : multinomWeight d (fun j ↦ c (Sum.inr j)) = 0 := by omega
              rw [this, zero_mul] at hmul
              exact Nat.factorial_ne_zero d hmul.symm
            exact_mod_cast le_trans (Nat.le_mul_of_pos_left _ hpos) (le_of_eq hmul)
          have ha_le : |a| ^ c (Sum.inl 0) ≤ (a ^ 2 + 1) ^ d := by
            have ha1 : |a| ≤ a ^ 2 + 1 := by
              rcases le_or_gt 0 a with h | h
              · rw [abs_of_nonneg h]; nlinarith
              · rw [abs_of_neg h]; nlinarith
            calc |a| ^ c (Sum.inl 0) ≤ (a ^ 2 + 1) ^ c (Sum.inl 0) :=
                  pow_le_pow_left₀ (abs_nonneg _) ha1 _
              _ ≤ (a ^ 2 + 1) ^ d := pow_le_pow_right₀ (by nlinarith [sq_nonneg a]) (by omega)
          rw [abs_mul, abs_mul, abs_pow,
            abs_of_nonneg (a := (multinomCofactor d (fun j ↦ c (Sum.inr j)) : ℤ))
              (Nat.cast_nonneg _)]
          have h1 : |P.coeff c| * (multinomCofactor d (fun j ↦ c (Sum.inr j)) : ℤ) ≤
              |P.coeff c| * (d.factorial : ℤ) :=
            mul_le_mul_of_nonneg_left hcof (abs_nonneg _)
          exact mul_le_mul h1 ha_le (pow_nonneg (abs_nonneg _) _) (by positivity)
      _ = (∑ c ∈ P.support, |P.coeff c|) * (d.factorial : ℤ) * (a ^ 2 + 1) ^ d := by
          rw [← Finset.sum_mul, ← Finset.sum_mul]
  have hbase : sunPolyL1 (1 + ∑ j : Fin m, Polynomial.C (x j) *
        Polynomial.X ^ kroneckerWeight d j) ≤ ((m : ℤ) + 1) * (U : ℤ) := by
    have h1 : sunPolyL1 (1 : Polynomial ℤ) ≤ 1 := by
      have : (1 : Polynomial ℤ) = Polynomial.C 1 * Polynomial.X ^ 0 := by simp
      rw [this]; simpa using sunPolyL1_C_mul_X_pow 1 0
    have h2 : sunPolyL1 (∑ j : Fin m, Polynomial.C (x j) *
        Polynomial.X ^ kroneckerWeight d j) ≤ (m : ℤ) * (U : ℤ) := by
      calc sunPolyL1 (∑ j : Fin m, Polynomial.C (x j) * Polynomial.X ^ kroneckerWeight d j)
          ≤ ∑ j : Fin m, |x j| := le_trans (sunPolyL1_sum_le _ _)
              (Finset.sum_le_sum fun j _ ↦ sunPolyL1_C_mul_X_pow _ _)
        _ ≤ ∑ _j : Fin m, (U : ℤ) := Finset.sum_le_sum fun j _ ↦ hx j
        _ = (m : ℤ) * (U : ℤ) := by simp
    have hU1 : (1 : ℤ) ≤ (U : ℤ) := by exact_mod_cast hU
    linarith [sunPolyL1_add_le (1 : Polynomial ℤ)
      (∑ j : Fin m, Polynomial.C (x j) * Polynomial.X ^ kroneckerWeight d j)]
  have hpow : sunPolyL1 ((1 + ∑ j : Fin m, Polynomial.C (x j) *
        Polynomial.X ^ kroneckerWeight d j) ^ d) ≤ ((m : ℤ) + 1) ^ d * (U : ℤ) ^ d := by
    rw [← mul_pow]
    exact le_trans (sunPolyL1_pow_le _ d) (pow_le_pow_left₀ (sunPolyL1_nonneg _) hbase d)
  have hconv : sunPolyL1 (sunConvSeries P a x) ≤
      (∑ c ∈ P.support, |P.coeff c|) * (d.factorial : ℤ) * (a ^ 2 + 1) ^ d *
        (((m : ℤ) + 1) ^ d * (U : ℤ) ^ d) :=
    le_trans (sunPolyL1_mul_le _ _)
      (mul_le_mul hker hpow (sunPolyL1_nonneg _) (by positivity))
  rw [eval_sunRadixBoundPoly_eq]
  have hnonneg : (0 : ℤ) ≤ (d.factorial : ℤ) * ((m : ℤ) + 1) ^ d *
      (a ^ 2 + 1) ^ d * (U : ℤ) ^ d := by positivity
  nlinarith only [hconv, hnonneg]

private lemma coeff_sunConvSeries_eq_zero_of_ge {m : ℕ}
    (P : MvPolynomial (Fin 1 ⊕ Fin m) ℤ) (a : ℤ) (x : Fin m → ℤ)
    {r : ℕ} (hr : 2 * sunTarget P.totalDegree m ≤ r) :
    (sunConvSeries P a x).coeff r = 0 := by
  set d := P.totalDegree; set N := sunTarget d m
  have hker : ∀ u, N < u → (sunDualKernel P a).coeff u = 0 := fun u hu ↦ by
    unfold sunDualKernel; rw [poly_coeff_sum]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    have hne : u ≠ sunTarget P.totalDegree m -
        sunIndex P.totalDegree (fun j ↦ c (Sum.inr j)) := by
      change u ≠ N - sunIndex d (fun j ↦ c (Sum.inr j)); omega
    simp [hne]
  have hpow : ∀ v, N ≤ v →
      ((1 + ∑ j : Fin m, Polynomial.C (x j) *
        Polynomial.X ^ kroneckerWeight d j) ^ d).coeff v = 0 := by
    intro v hv
    rw [one_add_sum_pow_eq (R := Polynomial ℤ) d _, poly_coeff_sum]
    refine Finset.sum_eq_zero fun ν hν ↦ ?_
    have hlt : sunIndex d ν < N := sunIndex_lt_target fun j ↦
      le_trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j))
        (Finset.mem_filter.mp hν).2
    rw [prod_C_mul_X_pow, show ((multinomWeight d ν : ℕ) : Polynomial ℤ) =
        Polynomial.C (multinomWeight d ν : ℤ) by simp, ← mul_assoc, ← Polynomial.C_mul,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    simp [show v ≠ sunIndex d ν by omega]
  unfold sunConvSeries; rw [Polynomial.coeff_mul]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  have := Finset.mem_antidiagonal.mp hp
  by_cases h1 : N < p.1
  · rw [hker p.1 h1, zero_mul]
  · rw [hpow p.2 (by omega), mul_zero]

/-- Splitting `(sunConvSeries P a x).eval Q` at `N = sunTarget P.totalDegree m` with uniform
bounds on `Low`, `High`, and `(sunConvSeries P a x).coeff N`. -/
theorem sunConvSeries_eval_split {m : ℕ} (P : MvPolynomial (Fin 1 ⊕ Fin m) ℤ) (a : ℤ)
    {U : ℕ} (hbound : MvPolynomial.eval ![a] (sunRadixBoundPoly P) ≤ (U : ℤ))
    {x : Fin m → ℤ} (hx : ∀ j : Fin m, |x j| ≤ (U : ℤ)) :
    let d := P.totalDegree; let N := sunTarget d m; let Q : ℤ := (U : ℤ) ^ (d + 3)
    ∃ Low High : ℤ,
      (sunConvSeries P a x).eval Q =
        Low + (sunConvSeries P a x).coeff N * Q ^ N + High * Q ^ (N + 1) ∧
      8 * |Low| ≤ Q ^ N ∧ 8 * |High| ≤ Q ^ N ∧ 8 * |(sunConvSeries P a x).coeff N| ≤ Q := by
  intro d N Q; set f : Polynomial ℤ := sunConvSeries P a x
  have h8U : (8 : ℤ) ≤ U := le_trans (eight_le_eval_sunRadixBoundPoly P a) hbound
  have hU1 : 1 ≤ U := by exact_mod_cast le_trans (by decide : (1 : ℤ) ≤ 8) h8U
  have hQ8 : 8 ≤ Q :=
    le_trans (by simpa using h8U) (pow_le_pow_right₀ (by linarith) (by omega : 1 ≤ d + 3))
  have hQ0 : 0 ≤ Q := by linarith
  have h8B : 8 * sunPolyL1 f ≤ Q := calc
    8 * sunPolyL1 f ≤ MvPolynomial.eval ![a] (sunRadixBoundPoly P) * (U : ℤ) ^ d :=
      sunPolyL1_convSeries_mul_eight_le P a hU1 hx
    _ ≤ (U : ℤ) * (U : ℤ) ^ d := mul_le_mul_of_nonneg_right hbound (by positivity)
    _ = (U : ℤ) ^ (d + 1) := by ring
    _ ≤ Q := pow_le_pow_right₀ (by linarith) (by omega)
  set s_low := f.support.filter (· < N); set s_ge := f.support.filter (fun r ↦ ¬ r < N)
  set s_mid := s_ge.filter (· = N); set s_high := s_ge.filter (fun r ↦ ¬ r = N)
  set Low : ℤ := ∑ r ∈ s_low, f.coeff r * Q ^ r
  set High : ℤ := ∑ r ∈ s_high, f.coeff r * Q ^ (r - (N + 1))
  have hQN : Q ^ N = Q * Q ^ (N - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (sunTarget_pos d m)]
  have hnn : 0 ≤ Q ^ (N - 1) := pow_nonneg hQ0 _
  refine ⟨Low, High, ?_, ?_, ?_, by linarith [abs_coeff_le_sunPolyL1 f N]⟩
  · rw [Polynomial.eval_eq_sum, Polynomial.sum_def,
      ← Finset.sum_filter_add_sum_filter_not f.support (· < N),
      ← Finset.sum_filter_add_sum_filter_not s_ge (· = N)]
    have hmid : (∑ r ∈ s_mid, f.coeff r * Q ^ r) = f.coeff N * Q ^ N := by
      rw [Finset.sum_filter, Finset.sum_ite_eq' s_ge N]; split_ifs with h
      · rfl
      · rw [Polynomial.notMem_support_iff.mp fun hm ↦
          h (Finset.mem_filter.mpr ⟨hm, by omega⟩), zero_mul]
    have hhi : (∑ r ∈ s_high, f.coeff r * Q ^ r) = High * Q ^ (N + 1) := by
      simp only [High, Finset.sum_mul]; refine Finset.sum_congr rfl fun r hr ↦ ?_
      have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2
      have h2 := (Finset.mem_filter.mp hr).2
      rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]
    change Low + ((∑ r ∈ s_mid, f.coeff r * Q ^ r) + ∑ r ∈ s_high, f.coeff r * Q ^ r) = _
    rw [hmid, hhi, add_assoc]
  · have hL : |Low| ≤ sunPolyL1 f * Q ^ (N - 1) := calc
      |Low| ≤ ∑ r ∈ s_low, |f.coeff r * Q ^ r| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ r ∈ s_low, |f.coeff r| * Q ^ (N - 1) := Finset.sum_le_sum fun r hr ↦ by
          rw [abs_mul, abs_of_nonneg (pow_nonneg hQ0 r)]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith)
            (by have := (Finset.mem_filter.mp hr).2; omega)) (abs_nonneg _)
      _ ≤ ∑ r ∈ f.support, |f.coeff r| * Q ^ (N - 1) := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset _ _) fun _ _ _ ↦ mul_nonneg (abs_nonneg _) hnn
      _ = sunPolyL1 f * Q ^ (N - 1) := (Finset.sum_mul _ _ _).symm
    rw [hQN]; nlinarith
  · have hH : |High| ≤ sunPolyL1 f * Q ^ (N - 1) := calc
      |High| ≤ ∑ r ∈ s_high, |f.coeff r * Q ^ (r - (N + 1))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ r ∈ s_high, |f.coeff r| * Q ^ (N - 1) := Finset.sum_le_sum fun r hr ↦ by
          have hs := (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1
          have hlt : r < 2 * N := by
            by_contra hge
            exact (Polynomial.mem_support_iff.mp hs)
              (coeff_sunConvSeries_eq_zero_of_ge P a x (by change 2 * N ≤ r; omega))
          rw [abs_mul, abs_of_nonneg (pow_nonneg hQ0 _)]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ (by linarith) (by omega)) (abs_nonneg _)
      _ ≤ ∑ r ∈ f.support, |f.coeff r| * Q ^ (N - 1) := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.Subset.trans (Finset.filter_subset _ _) (Finset.filter_subset _ _))
          fun _ _ _ ↦ mul_nonneg (abs_nonneg _) hnn
      _ = sunPolyL1 f * Q ^ (N - 1) := (Finset.sum_mul _ _ _).symm
    rw [hQN]; nlinarith

/-- **`H₁`-free Kronecker masking theorem**: when `U = 2 ^ s` (`s ≥ 2`),
`eval ![a] (sunRadixBoundPoly P) ≤ U`, and `x : Fin m → ℕ` satisfies `x j < U`, the shifted integer
`F := (sunConvSeries P a x).eval Q + Q ^ N / 2 + Q ^ (2 * N + 2)` satisfies
`0 ≤ F < Q ^ (2 * N + 3)`, and `Odd ((zeroDigitMask Q N).choose F.toNat)` holds if and only if
`MvPolynomial.eval (Sum.elim ![a] (fun j ↦ (x j : ℤ))) P = 0`. -/
theorem odd_choose_zeroDigitMask_convSeries_iff {m : ℕ}
    (P : MvPolynomial (Fin 1 ⊕ Fin m) ℤ) (a : ℤ) {s : ℕ} (hs : 2 ≤ s)
    (hU_bound : MvPolynomial.eval ![a] (sunRadixBoundPoly P) ≤ (2 ^ s : ℤ))
    (x : Fin m → ℕ) (hx : ∀ j : Fin m, x j < 2 ^ s) :
    let d := P.totalDegree
    let N := sunTarget d m
    let Q : ℕ := (2 ^ s) ^ (d + 3)
    let F : ℤ := (sunConvSeries P a (fun j ↦ (x j : ℤ))).eval (Q : ℤ) +
      ((Q ^ N / 2 : ℕ) : ℤ) + (Q : ℤ) ^ (2 * N + 2)
    0 ≤ F ∧ F < (Q : ℤ) ^ (2 * N + 3) ∧
      (Odd ((zeroDigitMask Q N).choose F.toNat) ↔
        MvPolynomial.eval (Sum.elim ![a] (fun j ↦ (x j : ℤ))) P = 0) := by
  intro d N Q F
  set U : ℕ := 2 ^ s
  have hU4 : 4 ≤ U := by
    calc 4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) hs
  have hN1 : 1 ≤ N := sunTarget_pos d m
  have hQ_eq : Q = 2 ^ (s * (d + 3)) := by simp only [Q, ← pow_mul]
  have hQ_ge : 4 ≤ Q := by
    calc 4 ≤ U := hU4
    _ = U ^ 1 := (pow_one U).symm
    _ ≤ U ^ (d + 3) := Nat.pow_le_pow_right (by omega) (by omega)
  have hQ_z : (4 : ℤ) ≤ (Q : ℤ) := by exact_mod_cast hQ_ge
  have hQN_even : 2 ∣ Q ^ N := by
    rw [hQ_eq, ← pow_mul]
    exact dvd_pow_self 2 (by positivity)
  have hQN_half : 2 * ((Q ^ N / 2 : ℕ) : ℤ) = (Q : ℤ) ^ N := by
    have : 2 * (Q ^ N / 2) = Q ^ N := Nat.mul_div_cancel' hQN_even
    exact_mod_cast this
  have hx_abs : ∀ j : Fin m, |(x j : ℤ)| ≤ (U : ℤ) := fun j ↦ by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast le_of_lt (hx j)
  have hU_bound' : MvPolynomial.eval ![a] (sunRadixBoundPoly P) ≤ (U : ℤ) := by
    simpa [U] using hU_bound
  obtain ⟨Low, High, hsplit, h8Low, h8High, h8cN⟩ :=
    sunConvSeries_eval_split P a hU_bound' hx_abs
  have hQ_cast : ((U : ℤ) ^ (d + 3)) = (Q : ℤ) := by simp [Q, U]
  rw [hQ_cast] at hsplit h8Low h8High h8cN
  change 8 * |Low| ≤ (Q : ℤ) ^ N at h8Low
  change 8 * |High| ≤ (Q : ℤ) ^ N at h8High
  set cN : ℤ := (sunConvSeries P a (fun j ↦ (x j : ℤ))).coeff N
  have hQN_pos : (0 : ℤ) < (Q : ℤ) ^ N := by positivity
  have hLow_pos : 0 ≤ Low + ((Q ^ N / 2 : ℕ) : ℤ) := by
    linarith only [neg_abs_le Low, h8Low, hQN_half, hQN_pos]
  have hLow_lt : Low + ((Q ^ N / 2 : ℕ) : ℤ) < (Q : ℤ) ^ N := by
    linarith only [le_abs_self Low, h8Low, hQN_half, hQN_pos]
  have hHigh_pos : 0 < High + (Q : ℤ) ^ (N + 1) := by
    have h1 : (Q : ℤ) ^ N ≤ (Q : ℤ) ^ (N + 1) := by
      rw [pow_succ]; nlinarith only [hQ_z, hQN_pos]
    linarith only [neg_abs_le High, h8High, h1, hQN_pos]
  have hHigh_lt : High + (Q : ℤ) ^ (N + 1) < (Q : ℤ) ^ (N + 2) := by
    have h1 : (Q : ℤ) ^ (N + 1) = (Q : ℤ) * (Q : ℤ) ^ N := by rw [pow_succ']
    have h2 : (Q : ℤ) ^ (N + 2) = (Q : ℤ) * (Q : ℤ) ^ (N + 1) := by rw [pow_succ']
    have hq1 : (Q : ℤ) ^ N ≤ (Q : ℤ) ^ (N + 1) := by nlinarith only [h1, hQ_z, hQN_pos]
    have hgap : 3 * (Q : ℤ) ^ N ≤ (Q : ℤ) ^ (N + 2) - (Q : ℤ) ^ (N + 1) := by
      nlinarith only [h2, hQ_z, hq1, hQN_pos]
    have h3 := le_abs_self High
    linarith only [hgap, h3, h8High, hQN_pos]
  have hF_decomp : F = (Low + ((Q ^ N / 2 : ℕ) : ℤ)) +
      (cN + (High + (Q : ℤ) ^ (N + 1)) * (Q : ℤ)) * (Q : ℤ) ^ N := by
    simp only [F]
    rw [hsplit]
    have hpow : (Q : ℤ) ^ (2 * N + 2) = (Q : ℤ) ^ (N + 1) * (Q : ℤ) ^ (N + 1) := by
      rw [← pow_add]; congr 1; ring
    have hpow1 : (Q : ℤ) ^ (N + 1) = (Q : ℤ) * (Q : ℤ) ^ N := by rw [pow_succ']
    change Low + cN * (Q : ℤ) ^ N + High * (Q : ℤ) ^ (N + 1) +
      ((Q ^ N / 2 : ℕ) : ℤ) + (Q : ℤ) ^ (2 * N + 2) = _
    rw [hpow, hpow1]; ring
  have hquot_nn : 0 ≤ cN + (High + (Q : ℤ) ^ (N + 1)) * (Q : ℤ) := by
    have h1 : (Q : ℤ) ≤ (High + (Q : ℤ) ^ (N + 1)) * (Q : ℤ) := by
      nlinarith only [hHigh_pos, hQ_z]
    linarith only [neg_abs_le cN, h8cN, h1, hQ_z]
  have hquot_lt : cN + (High + (Q : ℤ) ^ (N + 1)) * (Q : ℤ) < (Q : ℤ) ^ (N + 3) := by
    have h1 : (Q : ℤ) ^ (N + 3) = (Q : ℤ) ^ (N + 2) * (Q : ℤ) := by rw [pow_succ]
    have h2 : High + (Q : ℤ) ^ (N + 1) ≤ (Q : ℤ) ^ (N + 2) - 1 := by omega
    have h3 := le_abs_self cN
    nlinarith only [h1, h2, h3, h8cN, hQ_z]
  have hF_nn : 0 ≤ F := by
    rw [hF_decomp]
    nlinarith only [hLow_pos, hquot_nn, hQN_pos]
  have hF_lt : F < (Q : ℤ) ^ (2 * N + 3) := by
    rw [hF_decomp]
    have h1 : (Q : ℤ) ^ (2 * N + 3) = (Q : ℤ) ^ (N + 3) * (Q : ℤ) ^ N := by
      rw [← pow_add]; congr 1; ring
    have h2 : cN + (High + (Q : ℤ) ^ (N + 1)) * (Q : ℤ) ≤ (Q : ℤ) ^ (N + 3) - 1 := by omega
    nlinarith only [h1, h2, hLow_lt, hQN_pos]
  refine ⟨hF_nn, hF_lt, ?_⟩
  have hF_nat_lt : F.toNat < Q ^ (2 * N + 3) := by
    have : (F.toNat : ℤ) < ((Q ^ (2 * N + 3) : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg hF_nn]; exact_mod_cast hF_lt
    exact_mod_cast this
  have hq1 : 1 ≤ s * (d + 3) := by nlinarith only [hs]
  rw [hQ_eq, odd_choose_zeroDigitMask_iff hq1]
  rw [← hQ_eq]
  simp only [hF_nat_lt, true_and]
  have hdiv_eq : ((F.toNat / Q ^ N : ℕ) : ℤ) = cN + (High + (Q : ℤ) ^ (N + 1)) * (Q : ℤ) := by
    have hdiv_z : F / (Q : ℤ) ^ N = cN + (High + (Q : ℤ) ^ (N + 1)) * (Q : ℤ) := by
      rw [hF_decomp, Int.add_mul_ediv_right _ _ (by positivity),
        Int.ediv_eq_zero_of_lt hLow_pos hLow_lt, zero_add]
    rw [← hdiv_z, ← Int.toNat_of_nonneg hF_nn]
    exact_mod_cast rfl
  have hmod_iff : (F.toNat / Q ^ N) % Q = 0 ↔ cN = 0 := by
    constructor
    · intro hmod0
      have hdvd : (Q : ℤ) ∣ cN + (High + (Q : ℤ) ^ (N + 1)) * (Q : ℤ) := by
        rw [← hdiv_eq]; exact_mod_cast Nat.dvd_of_mod_eq_zero hmod0
      have hdvd_cN : (Q : ℤ) ∣ cN := (Int.dvd_add_left (dvd_mul_left (Q : ℤ) _)).mp hdvd
      by_contra hne
      have hge : (Q : ℤ) ≤ |cN| := by
        rcases hdvd_cN with ⟨k, hk⟩
        have hk_ne : k ≠ 0 := fun hk0 ↦ hne (by simp [hk, hk0])
        have hk1 : 1 ≤ |k| := Int.one_le_abs hk_ne
        rw [hk, abs_mul, abs_of_pos (by omega)]
        nlinarith only [hk1, hQ_z]
      linarith only [hge, h8cN, hQ_z]
    · intro hc0
      have hdvd : (Q : ℤ) ∣ ((F.toNat / Q ^ N : ℕ) : ℤ) := by
        rw [hdiv_eq, hc0, zero_add]; exact dvd_mul_left (Q : ℤ) _
      exact Nat.mod_eq_zero_of_dvd (Int.ofNat_dvd.mp hdvd)
  rw [hmod_iff]
  have htarget := coeff_target_sunConvSeries P a (fun j ↦ (x j : ℤ))
  change cN = (d.factorial : ℤ) * MvPolynomial.eval (Sum.elim ![a] (fun j ↦ (x j : ℤ))) P
    at htarget
  rw [htarget]
  have hfac_ne : (d.factorial : ℤ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero d
  exact ⟨fun h ↦ (mul_eq_zero.mp h).resolve_left hfac_ne, fun h ↦ by simp [h]⟩

end PaperLib.SunTenKernel
