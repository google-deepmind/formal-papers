module

public import PaperLib.InformationTheory.Coding.Cazac.Basic

import TauCeti.Data.ZMod.Count
import TauCeti.Data.ZMod.FinEquiv

/-!
# Zadoff–Chu and Generalized Chirp-Like CAZAC Sequences on `ZMod N`

Discrete quadratic phase chirps yield explicit constant-amplitude zero-autocorrelation (CAZAC)
sequences of every positive length $N \ge 1$ on $\mathbb{Z}/N\mathbb{Z}$ (`ZMod N`).
Building on `PaperLib.InformationTheory.Coding.Cazac.Basic`, this module develops:

1. **Half-turn and full-turn twiddle characters**:
   `PaperLib.ZMod.twiddleHalf` ($W_N^{m/2} = e^{-\pi i m / N}$) and `PaperLib.ZMod.twiddle`
   ($W_N^m = e^{-2\pi i m / N} = W_N^{(2m)/2}$), their exponential representations, character
   homomorphicity, conjugation, unit norm, modular congruence invariance, and kernel divisibility
   criteria modulo $2N$ and $N$.
2. **Zadoff–Chu sequences and the Chu–Popović theorem**:
   `PaperLib.ZMod.zadoffChu` ($x_{N,u,q}(k) = W_N^{u(k + (N \bmod 2) + 2q)k / 2}$),
   representative-free evaluation `PaperLib.ZMod.zadoffChu_intCast` across all integer lifts
   $k \in \mathbb{Z}$, frequency modulation factorization in $q$
   (`PaperLib.ZMod.zadoffChu_eq_twiddle_mul`), central reflection symmetry at $q = 0$ for both even
   and odd lengths (`PaperLib.ZMod.zadoffChu_neg_of_even`,
   `PaperLib.ZMod.zadoffChu_neg_one_sub_of_odd`), the exact lag-ratio formula
   (`PaperLib.ZMod.zadoffChu_intCast_mul_star_add`,
   `PaperLib.ZMod.zadoffChu_mul_star_add_intCast`, `PaperLib.ZMod.zadoffChu_mul_star_add`), and
   `PaperLib.ZMod.isCazac_zadoffChu` whenever $\gcd(u, N) = 1$.
3. **Generalized Chirp-Like (GCL) sequences and Popović's construction**:
   `PaperLib.ZMod.gclSeq` ($y = w \cdot x$), shared-carrier periodic cross-correlation
   factorization (`PaperLib.ZMod.periodicCrossCorr_gclSeq_zadoffChu_intCast`,
   `PaperLib.ZMod.periodicCrossCorr_gclSeq_zadoffChu_eq_zero_of_not_dvd`,
   `PaperLib.ZMod.periodicCrossCorr_gclSeq_zadoffChu_mul`), and Popović's theorem
   (`PaperLib.ZMod.isCazac_gclSeq_zadoffChu`, `PaperLib.ZMod.isCazac_gclSeq_zadoffChu_of_eq`) that
   modulating a coprime-root Zadoff–Chu sequence of length $N = s m^2$ by any constant-amplitude
   $m$-periodic sequence $w$ produces a CAZAC sequence.

## Main declarations

* `PaperLib.ZMod.twiddleHalf`, `PaperLib.ZMod.twiddle`: half-turn ($W_N^{m/2}$) and full-turn
  ($W_N^m$) complex twiddle characters.
* `PaperLib.ZMod.zadoffChu`, `PaperLib.ZMod.zadoffChu_intCast`: Zadoff–Chu sequence on `ZMod N` and
  its representative-free integer evaluation formula.
* `PaperLib.ZMod.zadoffChu_eq_twiddle_mul`, `PaperLib.ZMod.zadoffChu_neg_of_even`,
  `PaperLib.ZMod.zadoffChu_neg_one_sub_of_odd`, `PaperLib.ZMod.zadoffChu_intCast_mul_star_add`,
  `PaperLib.ZMod.isCazac_zadoffChu`: frequency-shift factorization, central symmetries, lag-ratio
  identity, and the Chu–Popović CAZAC theorem.
* `PaperLib.ZMod.gclSeq`, `PaperLib.ZMod.periodicCrossCorr_gclSeq_zadoffChu_intCast`,
  `PaperLib.ZMod.periodicCrossCorr_gclSeq_zadoffChu_eq_zero_of_not_dvd`,
  `PaperLib.ZMod.periodicCrossCorr_gclSeq_zadoffChu_mul`,
  `PaperLib.ZMod.isCazac_gclSeq_zadoffChu`, `PaperLib.ZMod.isCazac_gclSeq_zadoffChu_of_eq`:
  Generalized Chirp-Like sequences, cross-correlation reductions, and Popović's CAZAC theorem.

## References

* Fredrik Berggren, Branislav M. Popovic, *Permutation Polynomial Interleaved Zadoff-Chu
  Sequences*, arXiv:2306.15945 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators

namespace PaperLib.ZMod

open _root_.ZMod

/-! ### Private Arithmetic and Character Helpers -/

section PrivateHelpers

private lemma isUnit_intCast_of_gcd_eq_one {N : ℕ} {u : ℤ} (hu : Int.gcd u N = 1) :
    IsUnit (u : ZMod N) := by
  have hbez := Int.gcd_eq_gcd_ab u N
  rw [hu, Nat.cast_one] at hbez
  have hcast : ((1 : ℤ) : ZMod N) = ((u * Int.gcdA u N + ↑N * Int.gcdB u N : ℤ) : ZMod N) :=
    congrArg Int.cast hbez
  push_cast at hcast
  rw [ZMod.natCast_self, zero_mul, add_zero] at hcast
  exact IsUnit.of_mul_eq_one (Int.gcdA u N : ZMod N) hcast.symm

private lemma star_stdAddChar_apply {M : ℕ} [NeZero M] (a : ZMod M) :
    star (stdAddChar a) = stdAddChar (-a) := by
  have hnorm : ‖stdAddChar a‖ = 1 := (stdAddChar (N := M)).norm_apply a
  have hne : stdAddChar a ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hnorm
    exact zero_ne_one hnorm
  have hmul_star : stdAddChar a * star (stdAddChar a) = 1 := by
    change stdAddChar a * starRingEnd ℂ (stdAddChar a) = 1
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
    simp
  apply mul_left_cancel₀ hne
  rw [hmul_star, ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]

private lemma dvd_of_dvd_mul_left_of_gcd_eq_one {N : ℕ} {u d a : ℤ}
    (hu : Int.gcd u N = 1) (ha : a ∣ (N : ℤ)) (hdvd : a ∣ u * d) : a ∣ d := by
  rcases ha with ⟨q, hq⟩
  have hbez := Int.gcd_eq_gcd_ab u N
  rw [hu, Nat.cast_one] at hbez
  have hd_eq : d = u * d * Int.gcdA u N + a * (q * d * Int.gcdB u N) := by
    calc d = d * 1 := (mul_one d).symm
      _ = d * (u * Int.gcdA u N + (N : ℤ) * Int.gcdB u N) := by rw [← hbez]
      _ = d * (u * Int.gcdA u N + (a * q) * Int.gcdB u N) := by rw [hq]
      _ = u * d * Int.gcdA u N + a * (q * d * Int.gcdB u N) := by ring
  rw [hd_eq]
  exact dvd_add (dvd_mul_of_dvd_left hdvd _) (dvd_mul_right a _)

end PrivateHelpers

/-! ### Half-Turn and Full-Turn Twiddle Characters -/

section Twiddle

/-- Half-turn complex twiddle factor $W_N^{m/2} = e^{-\pi i m / N}$, realized via the standard
additive character on `ZMod (2 * N)`. -/
noncomputable def twiddleHalf (N : ℕ) [NeZero N] (m : ℤ) : ℂ :=
  stdAddChar (N := 2 * N) (-(m : ZMod (2 * N)))

/-- Definitional formula for `ZMod.twiddleHalf` in terms of `ZMod.stdAddChar` on `ZMod (2 * N)`. -/
theorem twiddleHalf_def (N : ℕ) [NeZero N] (m : ℤ) :
    twiddleHalf N m = stdAddChar (N := 2 * N) (-(m : ZMod (2 * N))) := by rfl

/-- Complex exponential representation $W_N^{m/2} = \exp(-\pi i m / N)$ of `ZMod.twiddleHalf`. -/
theorem twiddleHalf_eq_exp (N : ℕ) [NeZero N] (m : ℤ) :
    twiddleHalf N m = Complex.exp (-Real.pi * Complex.I * (m : ℂ) / (N : ℂ)) := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [twiddleHalf_def, ← Int.cast_neg, stdAddChar_coe]
  congr 1
  push_cast
  field_simp

/-- At exponent `0`, `ZMod.twiddleHalf` evaluates to `1`. -/
@[simp, grind =]
theorem twiddleHalf_zero (N : ℕ) [NeZero N] : twiddleHalf N 0 = 1 := by
  rw [twiddleHalf_def, Int.cast_zero, neg_zero, AddChar.map_zero_eq_one]

/-- Additive-to-multiplicative homomorphism law $W_N^{(m_1 + m_2)/2} = W_N^{m_1/2}\,W_N^{m_2/2}$. -/
theorem twiddleHalf_add (N : ℕ) [NeZero N] (m₁ m₂ : ℤ) :
    twiddleHalf N (m₁ + m₂) = twiddleHalf N m₁ * twiddleHalf N m₂ := by
  rw [twiddleHalf_def, twiddleHalf_def, twiddleHalf_def, Int.cast_add, neg_add,
    AddChar.map_add_eq_mul]

/-- Complex conjugation negates the exponent of `ZMod.twiddleHalf`:
$\overline{W_N^{m/2}} = W_N^{-m/2}$. -/
theorem star_twiddleHalf (N : ℕ) [NeZero N] (m : ℤ) :
    star (twiddleHalf N m) = twiddleHalf N (-m) := by
  rw [twiddleHalf_def, twiddleHalf_def, star_stdAddChar_apply, Int.cast_neg]

/-- Every value of `ZMod.twiddleHalf` has unit complex norm. -/
@[simp]
theorem norm_twiddleHalf (N : ℕ) [NeZero N] (m : ℤ) : ‖twiddleHalf N m‖ = 1 := by
  rw [twiddleHalf_def]
  exact (stdAddChar (N := 2 * N)).norm_apply _

/-- Unit-circle inverse identity $W_N^{m/2}\,\overline{W_N^{m/2}} = 1$. -/
theorem twiddleHalf_mul_star_self (N : ℕ) [NeZero N] (m : ℤ) :
    twiddleHalf N m * star (twiddleHalf N m) = 1 := by
  rw [star_twiddleHalf, ← twiddleHalf_add, add_neg_cancel, twiddleHalf_zero]

/-- Congruence of integer exponents modulo $2N$ preserves `ZMod.twiddleHalf`. -/
theorem twiddleHalf_congr_mod {N : ℕ} [NeZero N] {m₁ m₂ : ℤ}
    (h : m₁ ≡ m₂ [ZMOD (2 * N : ℤ)]) : twiddleHalf N m₁ = twiddleHalf N m₂ := by
  have hcast : ((2 * N : ℕ) : ℤ) = (2 * N : ℤ) := by push_cast; rfl
  have hm : (m₁ : ZMod (2 * N)) = (m₂ : ZMod (2 * N)) :=
    (ZMod.intCast_eq_intCast_iff m₁ m₂ (2 * N)).mpr (hcast.symm ▸ h)
  rw [twiddleHalf_def, twiddleHalf_def, hm]

/-- `twiddleHalf N m = 1` if and only if $2N \mid m$. -/
theorem twiddleHalf_eq_one_iff (N : ℕ) [NeZero N] (m : ℤ) :
    twiddleHalf N m = 1 ↔ (2 * (N : ℤ)) ∣ m := by
  rw [twiddleHalf_def, ← AddChar.map_zero_eq_one (stdAddChar (N := 2 * N)),
    injective_stdAddChar.eq_iff, neg_eq_zero, ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rfl

/-- Periodicity of `ZMod.twiddleHalf` under shifts by $2N$. -/
theorem twiddleHalf_add_two_mul_natCast (N : ℕ) [NeZero N] (m : ℤ) :
    twiddleHalf N (m + 2 * (N : ℤ)) = twiddleHalf N m := by
  rw [twiddleHalf_add, (twiddleHalf_eq_one_iff N (2 * (N : ℤ))).mpr (dvd_refl _), mul_one]

/-- Full-turn complex twiddle factor $W_N^m = e^{-2\pi i m / N}$, realized via `ZMod.stdAddChar` on
`ZMod N`. -/
noncomputable def twiddle (N : ℕ) [NeZero N] (m : ℤ) : ℂ :=
  stdAddChar (N := N) (-(m : ZMod N))

/-- Definitional formula for `ZMod.twiddle` in terms of `ZMod.stdAddChar` on `ZMod N`. -/
theorem twiddle_def (N : ℕ) [NeZero N] (m : ℤ) :
    twiddle N m = stdAddChar (N := N) (-(m : ZMod N)) := by rfl

/-- Complex exponential representation $W_N^m = \exp(-2\pi i m / N)$ of `ZMod.twiddle`. -/
theorem twiddle_eq_exp (N : ℕ) [NeZero N] (m : ℤ) :
    twiddle N m = Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) / (N : ℂ)) := by
  rw [twiddle_def, ← Int.cast_neg, stdAddChar_coe]
  congr 1
  push_cast
  ring

/-- Doubling the exponent in `ZMod.twiddleHalf` recovers `ZMod.twiddle`:
$W_N^{(2m)/2} = W_N^m$. -/
theorem twiddleHalf_two_mul (N : ℕ) [NeZero N] (m : ℤ) :
    twiddleHalf N (2 * m) = twiddle N m := by
  rw [twiddleHalf_eq_exp, twiddle_eq_exp]
  congr 1
  push_cast
  ring

/-- At exponent `0`, `ZMod.twiddle` evaluates to `1`. -/
@[simp, grind =]
theorem twiddle_zero (N : ℕ) [NeZero N] : twiddle N 0 = 1 := by
  rw [twiddle_def, Int.cast_zero, neg_zero, AddChar.map_zero_eq_one]

/-- Additive-to-multiplicative homomorphism law $W_N^{m_1 + m_2} = W_N^{m_1}\,W_N^{m_2}$. -/
theorem twiddle_add (N : ℕ) [NeZero N] (m₁ m₂ : ℤ) :
    twiddle N (m₁ + m₂) = twiddle N m₁ * twiddle N m₂ := by
  rw [twiddle_def, twiddle_def, twiddle_def, Int.cast_add, neg_add, AddChar.map_add_eq_mul]

/-- Complex conjugation negates the exponent of `ZMod.twiddle`:
$\overline{W_N^m} = W_N^{-m}$. -/
theorem star_twiddle (N : ℕ) [NeZero N] (m : ℤ) :
    star (twiddle N m) = twiddle N (-m) := by
  rw [twiddle_def, twiddle_def, star_stdAddChar_apply, Int.cast_neg]

/-- Every value of `ZMod.twiddle` has unit complex norm. -/
@[simp]
theorem norm_twiddle (N : ℕ) [NeZero N] (m : ℤ) : ‖twiddle N m‖ = 1 := by
  rw [twiddle_def]
  exact (stdAddChar (N := N)).norm_apply _

/-- Congruence of integer exponents modulo $N$ preserves `ZMod.twiddle`. -/
theorem twiddle_congr_mod {N : ℕ} [NeZero N] {m₁ m₂ : ℤ}
    (h : m₁ ≡ m₂ [ZMOD (N : ℤ)]) : twiddle N m₁ = twiddle N m₂ := by
  have hm : (m₁ : ZMod N) = (m₂ : ZMod N) := (ZMod.intCast_eq_intCast_iff m₁ m₂ N).mpr h
  rw [twiddle_def, twiddle_def, hm]

/-- `twiddle N m = 1` if and only if $N \mid m$. -/
theorem twiddle_eq_one_iff (N : ℕ) [NeZero N] (m : ℤ) :
    twiddle N m = 1 ↔ (N : ℤ) ∣ m := by
  rw [twiddle_def, ← AddChar.map_zero_eq_one (stdAddChar (N := N)),
    injective_stdAddChar.eq_iff, neg_eq_zero, ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- Periodicity of `ZMod.twiddle` under shifts by $N$. -/
theorem twiddle_add_natCast (N : ℕ) [NeZero N] (m : ℤ) :
    twiddle N (m + (N : ℤ)) = twiddle N m := by
  rw [twiddle_add, (twiddle_eq_one_iff N (N : ℤ)).mpr (dvd_refl _), mul_one]

/-- Bridge from negated `ZMod.twiddle` to `ZMod.stdAddChar`:
$W_N^{-m} = e^{2\pi i m / N} = e_N(m + N\mathbb{Z})$. -/
theorem twiddle_neg_eq_stdAddChar (N : ℕ) [NeZero N] (m : ℤ) :
    twiddle N (-m) = stdAddChar (m : ZMod N) := by
  rw [twiddle_def, Int.cast_neg, neg_neg]

end Twiddle

/-! ### Zadoff–Chu Sequences and the Chu–Popović Theorem -/

section ZadoffChu

/-- Zadoff–Chu sequence $x_{N, u, q} \colon \mathbb{Z}/N\mathbb{Z} \to \mathbb{C}$ of length $N$,
root index $u \in \mathbb{Z}$, and shift parameter $q \in \mathbb{Z}$, defined by
$x_{N, u, q}(k) = W_N^{u(k + (N \bmod 2) + 2q)k / 2}$. -/
noncomputable def zadoffChu (N : ℕ) [NeZero N] (u q : ℤ) (k : ZMod N) : ℂ :=
  twiddleHalf N (u * ((k.val : ℤ) + (N % 2 : ℕ) + 2 * q) * (k.val : ℤ))

/-- Function-level definitional formula for `ZMod.zadoffChu`. -/
theorem zadoffChu_def (N : ℕ) [NeZero N] (u q : ℤ) :
    zadoffChu N u q = fun k : ZMod N ↦
      twiddleHalf N (u * ((k.val : ℤ) + (N % 2 : ℕ) + 2 * q) * (k.val : ℤ)) := by rfl

private lemma zadoffChu_phase_shift_natCast (N : ℕ) [NeZero N] (u q k : ℤ) :
    twiddleHalf N (u * ((k + (N : ℤ)) + (N % 2 : ℕ) + 2 * q) * (k + (N : ℤ))) =
      twiddleHalf N (u * (k + (N % 2 : ℕ) + 2 * q) * k) := by
  have heven : ∃ r : ℤ, (N : ℤ) + ((N % 2 : ℕ) : ℤ) = 2 * r := ⟨((N + N % 2) / 2 : ℕ), by omega⟩
  rcases heven with ⟨r, hr⟩
  refine twiddleHalf_congr_mod ?_
  rw [Int.modEq_iff_dvd]
  refine ⟨-(u * (k + q + r)), ?_⟩
  calc u * (k + ↑(N % 2) + 2 * q) * k - u * (k + ↑N + ↑(N % 2) + 2 * q) * (k + ↑N)
      = -(u * ↑N * (2 * (k + q) + (↑N + ↑(N % 2)))) := by ring
    _ = -(u * ↑N * (2 * (k + q) + 2 * r)) := by rw [hr]
    _ = 2 * (N : ℤ) * -(u * (k + q + r)) := by ring

private lemma zadoffChu_phase_add_mul_natCast (N : ℕ) [NeZero N] (u q k t : ℤ) :
    twiddleHalf N (u * ((k + (N : ℤ) * t) + (N % 2 : ℕ) + 2 * q) * (k + (N : ℤ) * t)) =
      twiddleHalf N (u * (k + (N % 2 : ℕ) + 2 * q) * k) := by
  induction t using Int.induction_on with
  | zero => simp
  | succ i ih =>
    have hstep : k + (N : ℤ) * ((i : ℤ) + 1) = (k + (N : ℤ) * (i : ℤ)) + (N : ℤ) := by ring
    rw [hstep, zadoffChu_phase_shift_natCast, ih]
  | pred i ih =>
    have hstep : k + (N : ℤ) * (-(i : ℤ) - 1) + (N : ℤ) = k + (N : ℤ) * (-(i : ℤ)) := by ring
    rw [← zadoffChu_phase_shift_natCast N u q (k + (N : ℤ) * (-(i : ℤ) - 1)), hstep, ih]

/-- Representative-free evaluation of `ZMod.zadoffChu` on any integer cast `(k : ZMod N)`: shifting
$k$ by any integer multiple of $N$ changes $u(k + (N \bmod 2) + 2q)k$ by an integer multiple of
$2N$. -/
@[simp, grind =]
theorem zadoffChu_intCast (N : ℕ) [NeZero N] (u q k : ℤ) :
    zadoffChu N u q (k : ZMod N) =
      twiddleHalf N (u * (k + (N % 2 : ℕ) + 2 * q) * k) := by
  let k₀ : ℤ := ((k : ZMod N).val : ℤ)
  have hk_cast : (k₀ : ZMod N) = (k : ZMod N) := by simp [k₀]
  have hdvd : (N : ℤ) ∣ k - k₀ :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub k₀ k N).mp hk_cast
  rcases hdvd with ⟨t, ht⟩
  have hk : k = k₀ + (N : ℤ) * t := eq_add_of_sub_eq' ht
  conv_rhs => rw [hk, zadoffChu_phase_add_mul_natCast]
  rfl

/-- Representative-free evaluation of `ZMod.zadoffChu` on any natural-number cast `(k : ZMod N)`. -/
@[simp]
theorem zadoffChu_natCast (N : ℕ) [NeZero N] (u q : ℤ) (k : ℕ) :
    zadoffChu N u q (k : ZMod N) =
      twiddleHalf N (u * ((k : ℤ) + (N % 2 : ℕ) + 2 * q) * (k : ℤ)) := by
  simpa using zadoffChu_intCast N u q (k : ℤ)

/-- At index `0`, `ZMod.zadoffChu` evaluates to `1`. -/
@[simp]
theorem zadoffChu_zero (N : ℕ) [NeZero N] (u q : ℤ) : zadoffChu N u q 0 = 1 := by
  simpa using zadoffChu_intCast N u q 0

/-- Complex exponential formula for `ZMod.zadoffChu` on an integer representative `k : ℤ`. -/
theorem zadoffChu_intCast_eq_exp (N : ℕ) [NeZero N] (u q k : ℤ) :
    zadoffChu N u q (k : ZMod N) =
      Complex.exp (-Real.pi * Complex.I *
        ((u : ℂ) * ((k : ℂ) + (N % 2 : ℕ) + 2 * (q : ℂ)) * (k : ℂ)) / (N : ℂ)) := by
  rw [zadoffChu_intCast, twiddleHalf_eq_exp]
  congr 2
  simp only [Int.cast_mul, Int.cast_add, Int.cast_natCast, Int.cast_ofNat]

/-- Complex exponential formula for `ZMod.zadoffChu` on a natural representative `k : ℕ`. -/
theorem zadoffChu_natCast_eq_exp (N : ℕ) [NeZero N] (u q : ℤ) (k : ℕ) :
    zadoffChu N u q (k : ZMod N) =
      Complex.exp (-Real.pi * Complex.I *
        ((u : ℂ) * ((k : ℂ) + (N % 2 : ℕ) + 2 * (q : ℂ)) * (k : ℂ)) / (N : ℂ)) := by
  simpa using zadoffChu_intCast_eq_exp N u q (k : ℤ)

/-- Every entry of `ZMod.zadoffChu` has unit modulus. -/
theorem norm_zadoffChu (N : ℕ) [NeZero N] (u q : ℤ) (k : ZMod N) :
    ‖zadoffChu N u q k‖ = 1 := by
  rw [zadoffChu_def]
  exact norm_twiddleHalf N _

/-- Every Zadoff–Chu sequence has constant unit amplitude on `ZMod N`. -/
theorem isConstantAmplitude_zadoffChu (N : ℕ) [NeZero N] (u q : ℤ) :
    IsConstantAmplitude (zadoffChu N u q) :=
  isConstantAmplitude_iff.mpr (norm_zadoffChu N u q)

/-- Frequency-modulation factorization of `ZMod.zadoffChu` in the shift parameter `q` on integer
casts: $x_{N, u, q}(k) = W_N^{u q k}\,x_{N, u, 0}(k)$. -/
theorem zadoffChu_intCast_eq_twiddle_mul (N : ℕ) [NeZero N] (u q k : ℤ) :
    zadoffChu N u q (k : ZMod N) = twiddle N (u * q * k) * zadoffChu N u 0 (k : ZMod N) := by
  rw [zadoffChu_intCast, zadoffChu_intCast, ← twiddleHalf_two_mul, ← twiddleHalf_add]
  congr 1
  ring

/-- Pointwise frequency-modulation factorization of `ZMod.zadoffChu` in the shift parameter `q`. -/
theorem zadoffChu_eq_twiddle_mul (N : ℕ) [NeZero N] (u q : ℤ) (k : ZMod N) :
    zadoffChu N u q k = twiddle N (u * q * (k.val : ℤ)) * zadoffChu N u 0 k := by
  simpa using zadoffChu_intCast_eq_twiddle_mul N u q (k.val : ℤ)

/-- Representative-free frequency-modulation factorization of `ZMod.zadoffChu` in the shift
parameter `q` in terms of `ZMod.stdAddChar`:
$x_{N, u, q}(k) = e_N(-u q k)\,x_{N, u, 0}(k)$. -/
theorem zadoffChu_eq_stdAddChar_mul (N : ℕ) [NeZero N] (u q : ℤ) (k : ZMod N) :
    zadoffChu N u q k = stdAddChar (-((u : ZMod N) * (q : ZMod N) * k)) * zadoffChu N u 0 k := by
  rw [zadoffChu_eq_twiddle_mul, twiddle_def]
  congr 2
  push_cast
  simp

/-- Central even reflection symmetry $x_{N, u, 0}(-k) = x_{N, u, 0}(k)$ for even length $N$ at
$q = 0$. -/
theorem zadoffChu_neg_of_even (N : ℕ) [NeZero N] (hN : Even N) (u : ℤ) (k : ZMod N) :
    zadoffChu N u 0 (-k) = zadoffChu N u 0 k := by
  have hk : k = ((k.val : ℤ) : ZMod N) := by simp
  have hmod : N % 2 = 0 := Nat.even_iff.mp hN
  rw [hk, ← Int.cast_neg, zadoffChu_intCast, zadoffChu_intCast, hmod]
  congr 1
  ring

/-- Shifted central reflection symmetry $x_{N, u, 0}(-1 - k) = x_{N, u, 0}(k)$ for odd length $N$ at
$q = 0$. -/
theorem zadoffChu_neg_one_sub_of_odd (N : ℕ) [NeZero N] (hN : Odd N) (u : ℤ) (k : ZMod N) :
    zadoffChu N u 0 (-1 - k) = zadoffChu N u 0 k := by
  have hk : k = ((k.val : ℤ) : ZMod N) := by simp
  have hsub : (-1 : ZMod N) - ((k.val : ℤ) : ZMod N) = ((-1 - (k.val : ℤ) : ℤ) : ZMod N) := by
    push_cast
    rfl
  have hmod : N % 2 = 1 := Nat.odd_iff.mp hN
  rw [hk, hsub, zadoffChu_intCast, zadoffChu_intCast, hmod]
  congr 1
  push_cast
  ring

/-- Exact lag-ratio identity for `ZMod.zadoffChu` on integer representatives $k, d \in \mathbb{Z}$:
$x_{N,u,q}(k)\,\overline{x_{N,u,q}(k + d)} = W_N^{-u(d + (N \bmod 2) + 2q)d/2}\,W_N^{-u d k}$. -/
theorem zadoffChu_intCast_mul_star_add (N : ℕ) [NeZero N] (u q k d : ℤ) :
    zadoffChu N u q (k : ZMod N) * star (zadoffChu N u q ((k + d : ℤ) : ZMod N)) =
      twiddleHalf N (-u * (d + (N % 2 : ℕ) + 2 * q) * d) * twiddle N (-(u * d * k)) := by
  rw [zadoffChu_intCast, zadoffChu_intCast, star_twiddleHalf, ← twiddleHalf_two_mul,
    ← twiddleHalf_add, ← twiddleHalf_add]
  congr 1
  ring

/-- Representative-free lag-ratio identity for `k : ZMod N` and integer lag `d : ℤ` in terms of
`ZMod.stdAddChar`. -/
theorem zadoffChu_mul_star_add_intCast (N : ℕ) [NeZero N] (u q : ℤ) (k : ZMod N) (d : ℤ) :
    zadoffChu N u q k * star (zadoffChu N u q (k + (d : ZMod N))) =
      twiddleHalf N (-u * (d + (N % 2 : ℕ) + 2 * q) * d) *
        stdAddChar (((u * d : ℤ) : ZMod N) * k) := by
  have hk : k = ((k.val : ℤ) : ZMod N) := by simp
  have hkd : k + (d : ZMod N) = (((k.val : ℤ) + d : ℤ) : ZMod N) := by
    push_cast
    simp
  rw [hkd]
  nth_rw 1 [hk]
  rw [zadoffChu_intCast_mul_star_add, twiddle_neg_eq_stdAddChar]
  congr 2
  push_cast
  simp

/-- Pointwise lag-ratio identity for `ZMod.zadoffChu` on `k, d : ZMod N`. -/
theorem zadoffChu_mul_star_add (N : ℕ) [NeZero N] (u q : ℤ) (k d : ZMod N) :
    zadoffChu N u q k * star (zadoffChu N u q (k + d)) =
      star (zadoffChu N u q d) * stdAddChar ((u : ZMod N) * d * k) := by
  have hd : d = ((d.val : ℤ) : ZMod N) := by simp
  conv_lhs => rw [hd]
  rw [zadoffChu_mul_star_add_intCast]
  have hstar : twiddleHalf N (-u * ((d.val : ℤ) + (N % 2 : ℕ) + 2 * q) * (d.val : ℤ)) =
      star (zadoffChu N u q d) := by
    rw [zadoffChu_def, star_twiddleHalf]
    congr 1
    ring
  rw [hstar]
  congr 2
  push_cast
  simp

/-- Periodic autocorrelation formula for `ZMod.zadoffChu` at arbitrary root index `u : ℤ`:
$\theta_{x_{N,u,q}}(d) = \overline{x_{N,u,q}(d)} \sum_{k \in \mathbb{Z}/N\mathbb{Z}} e_N(u d k)$. -/
theorem periodicAutoCorr_zadoffChu (N : ℕ) [NeZero N] (u q : ℤ) (d : ZMod N) :
    periodicAutoCorr (zadoffChu N u q) d =
      star (zadoffChu N u q d) * ∑ k : ZMod N, stdAddChar ((u : ZMod N) * d * k) := by
  rw [periodicAutoCorr_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact zadoffChu_mul_star_add N u q k d

/-- **Chu–Popović theorem**: whenever $\gcd(u, N) = 1$, the Zadoff–Chu sequence `zadoffChu N u q` is
a CAZAC sequence on `ZMod N`. -/
theorem isCazac_zadoffChu {N : ℕ} [NeZero N] {u : ℤ} (hu : Int.gcd u N = 1) (q : ℤ) :
    IsCazac (zadoffChu N u q) := by
  refine isCazac_iff.mpr ⟨isConstantAmplitude_zadoffChu N u q, isZeroAutoCorr_iff.mpr ?_⟩
  have hu_unit : IsUnit (u : ZMod N) := isUnit_intCast_of_gcd_eq_one hu
  intro d hd
  rw [periodicAutoCorr_zadoffChu]
  have hud_ne : (u : ZMod N) * d ≠ 0 :=
    (Units.mul_right_eq_zero hu_unit.unit).not.mpr hd
  have hsum : ∑ k : ZMod N, stdAddChar ((u : ZMod N) * d * k) = 0 :=
    AddChar.sum_eq_zero_of_ne_one (isPrimitive_stdAddChar N hud_ne)
  rw [hsum, mul_zero]

end ZadoffChu

/-! ### Generalized Chirp-Like (GCL) Sequences and Popović's Theorem -/

section Gcl

/-- Generalized Chirp-Like (GCL) sequence `(gclSeq w x) k = w k * x k` formed by pointwise
modulating a carrier sequence `x : ZMod N → ℂ` by `w : ZMod N → ℂ`. -/
def gclSeq {N : ℕ} (w x : ZMod N → ℂ) (k : ZMod N) : ℂ :=
  w k * x k

/-- Function-level definitional formula for `ZMod.gclSeq`. -/
theorem gclSeq_def {N : ℕ} (w x : ZMod N → ℂ) :
    gclSeq w x = fun k : ZMod N ↦ w k * x k := by rfl

/-- Pointwise evaluation formula for `ZMod.gclSeq`. -/
@[simp, grind =]
theorem gclSeq_apply {N : ℕ} (w x : ZMod N → ℂ) (k : ZMod N) :
    gclSeq w x k = w k * x k := by rfl

/-- Pointwise product of two constant-amplitude sequences has constant unit amplitude. -/
theorem IsConstantAmplitude.gclSeq {N : ℕ} {w x : ZMod N → ℂ}
    (hw : IsConstantAmplitude w) (hx : IsConstantAmplitude x) :
    IsConstantAmplitude (ZMod.gclSeq w x) := by
  rw [isConstantAmplitude_iff]
  intro k
  rw [gclSeq_apply, norm_mul, hw.norm_eq_one k, hx.norm_eq_one k, one_mul]

/-- Shared-carrier periodic cross-correlation factorization for two GCL sequences over the same
Zadoff–Chu sequence at an integer lag `d : ℤ`. -/
theorem periodicCrossCorr_gclSeq_zadoffChu_intCast (N : ℕ) [NeZero N] (u q : ℤ)
    (w₁ w₂ : ZMod N → ℂ) (d : ℤ) :
    periodicCrossCorr (gclSeq w₁ (zadoffChu N u q)) (gclSeq w₂ (zadoffChu N u q)) (d : ZMod N) =
      twiddleHalf N (-u * (d + (N % 2 : ℕ) + 2 * q) * d) *
        ∑ k : ZMod N,
          w₁ k * star (w₂ (k + (d : ZMod N))) * twiddle N (-(u * d * (k.val : ℤ))) := by
  rw [periodicCrossCorr_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hzc := zadoffChu_mul_star_add_intCast N u q k d
  have htw : twiddle N (-(u * d * (k.val : ℤ))) = stdAddChar (((u * d : ℤ) : ZMod N) * k) := by
    rw [twiddle_neg_eq_stdAddChar]
    congr 1
    push_cast
    simp
  rw [gclSeq_apply, gclSeq_apply, star_mul, htw]
  linear_combination (w₁ k * star (w₂ (k + (d : ZMod N)))) * hzc

/-- Shared-carrier periodic cross-correlation factorization for two GCL sequences over the same
Zadoff–Chu sequence at cyclic lag `d : ZMod N`. -/
theorem periodicCrossCorr_gclSeq_zadoffChu (N : ℕ) [NeZero N] (u q : ℤ)
    (w₁ w₂ : ZMod N → ℂ) (d : ZMod N) :
    periodicCrossCorr (gclSeq w₁ (zadoffChu N u q)) (gclSeq w₂ (zadoffChu N u q)) d =
      star (zadoffChu N u q d) *
        ∑ k : ZMod N, w₁ k * star (w₂ (k + d)) * stdAddChar ((u : ZMod N) * d * k) := by
  rw [periodicCrossCorr_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hzc := zadoffChu_mul_star_add N u q k d
  rw [gclSeq_apply, gclSeq_apply, star_mul]
  linear_combination (w₁ k * star (w₂ (k + d))) * hzc

private lemma periodic_add_intCast_mul {N m : ℕ} {w : ZMod N → ℂ}
    (hw : ∀ k : ZMod N, w (k + (m : ZMod N)) = w k) (k : ZMod N) (t : ℤ) :
    w (k + (t : ZMod N) * (m : ZMod N)) = w k := by
  induction t using Int.induction_on with
  | zero => simp
  | succ i ih =>
    have hstep : k + (((i : ℤ) + 1 : ℤ) : ZMod N) * (m : ZMod N) =
        (k + ((i : ℤ) : ZMod N) * (m : ZMod N)) + (m : ZMod N) := by
      push_cast
      ring
    rw [hstep, hw, ih]
  | pred i ih =>
    have hstep : (k + ((-(i : ℤ) - 1 : ℤ) : ZMod N) * (m : ZMod N)) + (m : ZMod N) =
        k + ((-(i : ℤ) : ℤ) : ZMod N) * (m : ZMod N) := by
      push_cast
      ring
    rw [← hw (k + ((-(i : ℤ) - 1 : ℤ) : ZMod N) * (m : ZMod N)), hstep, ih]

private lemma periodic_eq_mod_val {N m : ℕ} [NeZero N] {w : ZMod N → ℂ}
    (hw : ∀ k : ZMod N, w (k + (m : ZMod N)) = w k) (k : ZMod N) :
    w k = w (((k.val : ZMod m).val : ℕ) : ZMod N) := by
  have hmod : (k.val : ZMod m).val = k.val % m := ZMod.val_natCast m k.val
  have hdiv : k.val = (k.val : ZMod m).val + (k.val / m) * m := by
    rw [hmod, mul_comm]
    exact (Nat.mod_add_div k.val m).symm
  have hk : k = (((k.val : ZMod m).val : ℕ) : ZMod N) +
      (((k.val / m : ℕ) : ℤ) : ZMod N) * (m : ZMod N) := by
    calc k = ((k.val : ℕ) : ZMod N) := (ZMod.natCast_zmod_val k).symm
      _ = ((((k.val : ZMod m).val + (k.val / m) * m : ℕ)) : ZMod N) := by rw [← hdiv]
      _ = (((k.val : ZMod m).val : ℕ) : ZMod N) +
            (((k.val / m : ℕ) : ℤ) : ZMod N) * (m : ZMod N) := by
            simp only [Nat.cast_add, Nat.cast_mul, Int.cast_natCast]
  conv_lhs => rw [hk]
  exact periodic_add_intCast_mul hw _ _

/-- Off-grid vanishing of shared-carrier GCL cross-correlation: when $N = s m^2$, $\gcd(u, N) = 1$,
and $w_1, w_2$ are $m$-periodic on `ZMod (s * m ^ 2)`, their GCL cross-correlation vanishes at every
integer lag $d$ not divisible by $s m$. -/
theorem periodicCrossCorr_gclSeq_zadoffChu_eq_zero_of_not_dvd {s m : ℕ} [NeZero s] [NeZero m]
    {u : ℤ} (hu : Int.gcd u (s * m ^ 2) = 1) (q : ℤ) {w₁ w₂ : ZMod (s * m ^ 2) → ℂ}
    (hw₁ : ∀ k : ZMod (s * m ^ 2), w₁ (k + (m : ZMod (s * m ^ 2))) = w₁ k)
    (hw₂ : ∀ k : ZMod (s * m ^ 2), w₂ (k + (m : ZMod (s * m ^ 2))) = w₂ k)
    {d : ℤ} (hd : ¬ ((s * m : ℕ) : ℤ) ∣ d) :
    periodicCrossCorr (gclSeq w₁ (zadoffChu (s * m ^ 2) u q))
        (gclSeq w₂ (zadoffChu (s * m ^ 2) u q)) (d : ZMod (s * m ^ 2)) = 0 := by
  rw [periodicCrossCorr_gclSeq_zadoffChu]
  let T : ZMod (s * m ^ 2) → ℂ := fun k ↦
    w₁ k * star (w₂ (k + (d : ZMod (s * m ^ 2)))) *
      stdAddChar ((u : ZMod (s * m ^ 2)) * (d : ZMod (s * m ^ 2)) * k)
  let ζ : ℂ := stdAddChar ((u : ZMod (s * m ^ 2)) * (d : ZMod (s * m ^ 2)) * (m : ZMod (s * m ^ 2)))
  have hshift : ∑ k : ZMod (s * m ^ 2), T k = ζ * ∑ k : ZMod (s * m ^ 2), T k := by
    rw [Finset.mul_sum]
    refine (Fintype.sum_equiv (Equiv.addRight (m : ZMod (s * m ^ 2))) _ _ fun k ↦ ?_).symm
    change ζ * T k = T (k + (m : ZMod (s * m ^ 2)))
    have hw₂_shift : w₂ (k + (m : ZMod (s * m ^ 2)) + (d : ZMod (s * m ^ 2))) =
        w₂ (k + (d : ZMod (s * m ^ 2))) := by
      have hcomm : k + (m : ZMod (s * m ^ 2)) + (d : ZMod (s * m ^ 2)) =
          (k + (d : ZMod (s * m ^ 2))) + (m : ZMod (s * m ^ 2)) := by abel
      rw [hcomm, hw₂]
    dsimp only [T, ζ]
    rw [hw₁ k, hw₂_shift]
    have hchar : stdAddChar ((u : ZMod (s * m ^ 2)) * (d : ZMod (s * m ^ 2)) *
          (k + (m : ZMod (s * m ^ 2)))) =
        stdAddChar ((u : ZMod (s * m ^ 2)) * (d : ZMod (s * m ^ 2)) * (m : ZMod (s * m ^ 2))) *
          stdAddChar ((u : ZMod (s * m ^ 2)) * (d : ZMod (s * m ^ 2)) * k) := by
      rw [← AddChar.map_add_eq_mul]
      congr 1
      ring
    rw [hchar]
    ring
  have hζ_ne : ζ ≠ 1 := by
    intro hζ
    dsimp only [ζ] at hζ
    rw [← AddChar.map_zero_eq_one (stdAddChar (N := s * m ^ 2)),
      injective_stdAddChar.eq_iff] at hζ
    have hcast : ((u * d * (m : ℤ) : ℤ) : ZMod (s * m ^ 2)) = 0 := by
      push_cast
      exact hζ
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hcast
    have hfac : ((s * m ^ 2 : ℕ) : ℤ) = ((s * m : ℕ) : ℤ) * (m : ℤ) := by
      push_cast
      ring
    rw [hfac] at hcast
    have hm_ne : (m : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
    have hdvd_ud : ((s * m : ℕ) : ℤ) ∣ u * d := (mul_dvd_mul_iff_right hm_ne).mp hcast
    have hsm_dvd_N : ((s * m : ℕ) : ℤ) ∣ ((s * m ^ 2 : ℕ) : ℤ) := ⟨m, hfac⟩
    exact hd (dvd_of_dvd_mul_left_of_gcd_eq_one hu hsm_dvd_N hdvd_ud)
  have hzero : (1 - ζ) * ∑ k : ZMod (s * m ^ 2), T k = 0 := by
    rw [sub_mul, one_mul, ← hshift, sub_self]
  have hsum_zero : ∑ k : ZMod (s * m ^ 2), T k = 0 :=
    (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hζ_ne.symm)
  change star (zadoffChu (s * m ^ 2) u q (d : ZMod (s * m ^ 2))) *
      (∑ k : ZMod (s * m ^ 2), T k) = 0
  rw [hsum_zero, mul_zero]

/-- On-grid reduction of shared-carrier GCL cross-correlation at multiples $d = \ell s m$ when
$N = s m^2$ and $w_1, w_2$ are $m$-periodic:
$\theta_{y_1, y_2}(\ell s m) = s m\,W_N^{-u(\ell s m + (N \bmod 2) + 2q)(\ell s m)/2}
\sum_{r = 0}^{m - 1} w_1(r)\,\overline{w_2(r)}\,W_m^{-u \ell r}$. -/
theorem periodicCrossCorr_gclSeq_zadoffChu_mul {s m : ℕ} [NeZero s] [NeZero m]
    (u q ℓ : ℤ) {w₁ w₂ : ZMod (s * m ^ 2) → ℂ}
    (hw₁ : ∀ k : ZMod (s * m ^ 2), w₁ (k + (m : ZMod (s * m ^ 2))) = w₁ k)
    (hw₂ : ∀ k : ZMod (s * m ^ 2), w₂ (k + (m : ZMod (s * m ^ 2))) = w₂ k) :
    periodicCrossCorr (gclSeq w₁ (zadoffChu (s * m ^ 2) u q))
        (gclSeq w₂ (zadoffChu (s * m ^ 2) u q))
        ((ℓ * (s * m : ℕ) : ℤ) : ZMod (s * m ^ 2)) =
      (s * m : ℂ) *
        twiddleHalf (s * m ^ 2)
          (-u * (ℓ * (s * m : ℕ) + ((s * m ^ 2) % 2 : ℕ) + 2 * q) * (ℓ * (s * m : ℕ))) *
        ∑ r ∈ Finset.range m,
          w₁ (r : ZMod (s * m ^ 2)) * star (w₂ (r : ZMod (s * m ^ 2))) *
            twiddle m (-(u * ℓ * (r : ℤ))) := by
  rw [periodicCrossCorr_gclSeq_zadoffChu_intCast]
  have hdvd : m ∣ s * m ^ 2 := ⟨s * m, by ring⟩
  have hdiv : (s * m ^ 2) / m = s * m := by
    have hm_pos : 0 < m := NeZero.pos m
    have heq : s * m ^ 2 = (s * m) * m := by ring
    rw [heq, Nat.mul_div_cancel _ hm_pos]
  let F : ℕ → ℂ := fun r ↦
    w₁ (r : ZMod (s * m ^ 2)) * star (w₂ (r : ZMod (s * m ^ 2))) *
      twiddle m (-(u * ℓ * (r : ℤ)))
  have hterm : ∀ k : ZMod (s * m ^ 2),
      w₁ k * star (w₂ (k + ((ℓ * (s * m : ℕ) : ℤ) : ZMod (s * m ^ 2)))) *
          twiddle (s * m ^ 2) (-(u * (ℓ * (s * m : ℕ)) * (k.val : ℤ))) =
        F (k.val : ZMod m).val := by
    intro k
    have hw₁_k : w₁ k = w₁ (((k.val : ZMod m).val : ℕ) : ZMod (s * m ^ 2)) :=
      periodic_eq_mod_val hw₁ k
    have hw₂_shift : w₂ (k + ((ℓ * (s * m : ℕ) : ℤ) : ZMod (s * m ^ 2))) = w₂ k := by
      have hmul : ((ℓ * (s * m : ℕ) : ℤ) : ZMod (s * m ^ 2)) =
          ((ℓ * (s : ℤ) : ℤ) : ZMod (s * m ^ 2)) * (m : ZMod (s * m ^ 2)) := by
        push_cast
        ring
      rw [hmul, periodic_add_intCast_mul hw₂]
    have hw₂_k : w₂ k = w₂ (((k.val : ZMod m).val : ℕ) : ZMod (s * m ^ 2)) :=
      periodic_eq_mod_val hw₂ k
    have htw : twiddle (s * m ^ 2) (-(u * (ℓ * (s * m : ℕ)) * (k.val : ℤ))) =
        twiddle m (-(u * ℓ * ((k.val : ZMod m).val : ℤ))) := by
      have hs_ne : (s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne s)
      have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
      have hscale : twiddle (s * m ^ 2) (-(u * (ℓ * (s * m : ℕ)) * (k.val : ℤ))) =
          twiddle m (-(u * ℓ * (k.val : ℤ))) := by
        rw [twiddle_eq_exp, twiddle_eq_exp]
        congr 1
        push_cast
        field_simp
      rw [hscale]
      refine twiddle_congr_mod ((ZMod.intCast_eq_intCast_iff _ _ m).mp ?_)
      push_cast
      simp
    dsimp only [F]
    rw [hw₁_k, hw₂_shift, hw₂_k, htw]
  have hsum : (∑ k : ZMod (s * m ^ 2),
        w₁ k * star (w₂ (k + ((ℓ * (s * m : ℕ) : ℤ) : ZMod (s * m ^ 2)))) *
          twiddle (s * m ^ 2) (-(u * (ℓ * (s * m : ℕ)) * (k.val : ℤ)))) =
      (s * m : ℂ) * ∑ r ∈ Finset.range m, F r := by
    calc (∑ k : ZMod (s * m ^ 2),
          w₁ k * star (w₂ (k + ((ℓ * (s * m : ℕ) : ℤ) : ZMod (s * m ^ 2)))) *
            twiddle (s * m ^ 2) (-(u * (ℓ * (s * m : ℕ)) * (k.val : ℤ))))
        = ∑ k : ZMod (s * m ^ 2), F (k.val : ZMod m).val :=
            Finset.sum_congr rfl fun k _ ↦ hterm k
      _ = ((s * m ^ 2) / m) • ∑ y : ZMod m, F y.val :=
            ZMod.sum_comp_natCast_val hdvd (fun y : ZMod m ↦ F y.val)
      _ = (s * m) • ∑ r ∈ Finset.range m, F r := by
            rw [hdiv, ZMod.sum_val_eq_sum_range]
      _ = (s * m : ℂ) * ∑ r ∈ Finset.range m, F r := by
            rw [nsmul_eq_mul, Nat.cast_mul]
  rw [hsum]
  dsimp only [F]
  ring

/-- **Popović's Generalized Chirp-Like (GCL) theorem**: for positive integers $s, m \ge 1$ with
$N = s m^2$, any root index $u \in \mathbb{Z}$ satisfying $\gcd(u, s m^2) = 1$, any shift $q \in
\mathbb{Z}$, and any constant-amplitude $m$-periodic sequence $w \colon \mathbb{Z}/N\mathbb{Z} \to
\mathbb{C}$, the GCL sequence `gclSeq w (zadoffChu (s * m ^ 2) u q)` is CAZAC. -/
theorem isCazac_gclSeq_zadoffChu {s m : ℕ} [NeZero s] [NeZero m] {u : ℤ}
    (hu : Int.gcd u (s * m ^ 2) = 1) (q : ℤ) {w : ZMod (s * m ^ 2) → ℂ}
    (hw_ca : IsConstantAmplitude w)
    (hw_per : ∀ k : ZMod (s * m ^ 2), w (k + (m : ZMod (s * m ^ 2))) = w k) :
    IsCazac (gclSeq w (zadoffChu (s * m ^ 2) u q)) := by
  refine isCazac_iff.mpr
    ⟨hw_ca.gclSeq (isConstantAmplitude_zadoffChu (s * m ^ 2) u q), isZeroAutoCorr_iff.mpr ?_⟩
  intro d hd
  have hd_cast : d = ((d.val : ℤ) : ZMod (s * m ^ 2)) := by simp
  by_cases hdvd : ((s * m : ℕ) : ℤ) ∣ (d.val : ℤ)
  · rcases hdvd with ⟨ℓ, hℓ⟩
    have hd_mul : d = ((ℓ * (s * m : ℕ) : ℤ) : ZMod (s * m ^ 2)) := by
      rw [hd_cast, hℓ]
      congr 1
      ring
    rw [periodicAutoCorr_apply, hd_mul,
      periodicCrossCorr_gclSeq_zadoffChu_mul u q ℓ hw_per hw_per]
    have hinner : (∑ r ∈ Finset.range m,
          w (r : ZMod (s * m ^ 2)) * star (w (r : ZMod (s * m ^ 2))) *
            twiddle m (-(u * ℓ * (r : ℤ)))) =
        ∑ y : ZMod m, stdAddChar (N := m) (((u * ℓ : ℤ) : ZMod m) * y) := by
      rw [← ZMod.sum_val_eq_sum_range]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [hw_ca.mul_star (y.val : ZMod (s * m ^ 2)), one_mul, twiddle_neg_eq_stdAddChar]
      congr 1
      push_cast
      simp
    have hul_ne : ((u * ℓ : ℤ) : ZMod m) ≠ 0 := by
      intro hul0
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hul0
      have hm_dvd_N : (m : ℤ) ∣ ((s * m ^ 2 : ℕ) : ℤ) := ⟨s * m, by push_cast; ring⟩
      have hm_dvd_l : (m : ℤ) ∣ ℓ := dvd_of_dvd_mul_left_of_gcd_eq_one hu hm_dvd_N hul0
      rcases hm_dvd_l with ⟨t, rfl⟩
      apply hd
      rw [hd_mul]
      have hzero : ((m * t * (s * m : ℕ) : ℤ) : ZMod (s * m ^ 2)) = 0 := by
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact ⟨t, by push_cast; ring⟩
      exact hzero
    have hchar_zero : ∑ y : ZMod m, stdAddChar (N := m) (((u * ℓ : ℤ) : ZMod m) * y) = 0 :=
      AddChar.sum_eq_zero_of_ne_one (isPrimitive_stdAddChar m hul_ne)
    rw [hinner, hchar_zero, mul_zero]
  · rw [periodicAutoCorr_apply, hd_cast]
    exact periodicCrossCorr_gclSeq_zadoffChu_eq_zero_of_not_dvd hu q hw_per hw_per hdvd

/-- Length-parameterized form of Popović's GCL theorem taking an explicit factorization hypothesis
`hN : N = s * m ^ 2` with `0 < s` and `0 < m`. -/
theorem isCazac_gclSeq_zadoffChu_of_eq {N s m : ℕ} [NeZero N] (hN : N = s * m ^ 2)
    (hs : 0 < s) (hm : 0 < m) {u : ℤ} (hu : Int.gcd u N = 1) (q : ℤ) {w : ZMod N → ℂ}
    (hw_ca : IsConstantAmplitude w) (hw_per : ∀ k : ZMod N, w (k + (m : ZMod N)) = w k) :
    IsCazac (gclSeq w (zadoffChu N u q)) := by
  subst hN
  exact @isCazac_gclSeq_zadoffChu s m ⟨hs.ne'⟩ ⟨hm.ne'⟩ u hu q w hw_ca hw_per

end Gcl

end PaperLib.ZMod
