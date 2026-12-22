module

public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse
public import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevAlgebraic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring

/-!
# Convolved Chebyshev Polynomials of the Second Kind

This module develops the theory of the `s`-fold convolved Chebyshev polynomials of the second
kind `U_n^{(s)}(x)` and their sign-twisted generalizations `\overline{U}_n^{(s)}(x)` with
parameter `ε`, defined over an arbitrary commutative ring `R` via explicit binomial expansions in
powers of `2 * X`.

## Main declarations

* Definitions and explicit expansions: `Polynomial.Chebyshev.signedConvolvedU`,
  `Polynomial.Chebyshev.signedConvolvedU_two_mul`,
  `Polynomial.Chebyshev.signedConvolvedU_two_mul_add_one`,
  `Polynomial.Chebyshev.signedConvolvedU_zero`, `Polynomial.Chebyshev.signedConvolvedU_one`,
  `Polynomial.Chebyshev.map_signedConvolvedU`, `Polynomial.Chebyshev.convolvedU`,
  `Polynomial.Chebyshev.convolvedU_def`, `Polynomial.Chebyshev.convolvedU_two_mul`,
  `Polynomial.Chebyshev.convolvedU_two_mul_add_one`, `Polynomial.Chebyshev.convolvedU_zero`,
  `Polynomial.Chebyshev.convolvedU_one`, `Polynomial.Chebyshev.map_convolvedU`.
* Three-term recurrence and parameter-stepping identities:
  `Polynomial.Chebyshev.signedConvolvedU_zero_add_two`,
  `Polynomial.Chebyshev.signedConvolvedU_step`, `Polynomial.Chebyshev.convolvedU_step`.
* Parameter-raising derivative identities:
  `Polynomial.Chebyshev.derivative_signedConvolvedU_zero`,
  `Polynomial.Chebyshev.derivative_signedConvolvedU_succ`,
  `Polynomial.Chebyshev.derivative_convolvedU_zero`,
  `Polynomial.Chebyshev.derivative_convolvedU_succ`,
  `Polynomial.Chebyshev.derivative_series_signedConvolvedU`,
  `Polynomial.Chebyshev.derivative_series_convolvedU`.
* Formal power-series generating functions and inverses:
  `Polynomial.Chebyshev.signedConvolvedU_generating_mul`,
  `Polynomial.Chebyshev.signedConvolvedU_generating_eval_mul`,
  `Polynomial.Chebyshev.ringInverse_signedConvolvedU_denom`,
  `Polynomial.Chebyshev.ringInverse_signedConvolvedU_eval_denom`,
  `Polynomial.Chebyshev.inv_signedConvolvedU_eval_denom`,
  `Polynomial.Chebyshev.convolvedU_generating_mul`.
* Classical specialization: `Polynomial.Chebyshev.convolvedU_zero_eq_U`,
  `Polynomial.Chebyshev.U_two_mul_nat`, `Polynomial.Chebyshev.U_two_mul_add_one_nat`.

## References

* Helmut Prodinger, *Fibonacci numbers along residue classes and convolutions*, arXiv:2603.15718
  (2026) (source licensed under CC BY 4.0).
-/

namespace Polynomial.Chebyshev

open Polynomial PowerSeries Finset

public section

/-! ### Definitions and Explicit Binomial Expansions -/

/-- The signed `s`-fold convolved Chebyshev polynomial of the second kind
`\overline{U}_n^{(s)}(x)` over a commutative ring `R` with parameter `ε : R`, defined by its
explicit binomial expansion in powers of `2 * X`. -/
@[expose] noncomputable def signedConvolvedU (R : Type*) [CommRing R] (ε : R) (s n : ℕ) : R[X] :=
  if Even n then
    ∑ k ∈ range (n / 2 + 1),
      Polynomial.C (ε ^ (n / 2 - k) * ((n / 2 + k + s).choose (2 * k + s) : R) *
        ((2 * k + s).choose s : R) * (2 : R) ^ (2 * k)) * Polynomial.X ^ (2 * k)
  else
    ∑ k ∈ range (n / 2 + 1),
      Polynomial.C (ε ^ (n / 2 - k) * ((n / 2 + k + s + 1).choose (2 * k + s + 1) : R) *
        ((2 * k + s + 1).choose s : R) * (2 : R) ^ (2 * k + 1)) * Polynomial.X ^ (2 * k + 1)

/-- Explicit binomial expansion of `\overline{U}_{2m}^{(s)}(x)` at even indices. -/
theorem signedConvolvedU_two_mul (R : Type*) [CommRing R] (ε : R) (s m : ℕ) :
    signedConvolvedU R ε s (2 * m) =
      ∑ k ∈ range (m + 1),
        Polynomial.C (ε ^ (m - k) * ((m + k + s).choose (2 * k + s) : R) *
          ((2 * k + s).choose s : R) * (2 : R) ^ (2 * k)) * Polynomial.X ^ (2 * k) := by
  have hev : Even (2 * m) := even_two_mul m
  have hdiv : 2 * m / 2 = m := Nat.mul_div_right m (by decide)
  simp [signedConvolvedU, hev, hdiv]

/-- Explicit binomial expansion of `\overline{U}_{2m+1}^{(s)}(x)` at odd indices. -/
theorem signedConvolvedU_two_mul_add_one (R : Type*) [CommRing R] (ε : R) (s m : ℕ) :
    signedConvolvedU R ε s (2 * m + 1) =
      ∑ k ∈ range (m + 1),
        Polynomial.C (ε ^ (m - k) * ((m + k + s + 1).choose (2 * k + s + 1) : R) *
          ((2 * k + s + 1).choose s : R) * (2 : R) ^ (2 * k + 1)) * Polynomial.X ^ (2 * k + 1) := by
  have hodd : ¬Even (2 * m + 1) := Nat.not_even_two_mul_add_one m
  have hdiv : (2 * m + 1) / 2 = m := by omega
  simp [signedConvolvedU, hodd, hdiv]

/-- Base value `\overline{U}_0^{(s)}(x) = 1`. -/
@[simp]
theorem signedConvolvedU_zero (R : Type*) [CommRing R] (ε : R) (s : ℕ) :
    signedConvolvedU R ε s 0 = 1 := by
  simpa using signedConvolvedU_two_mul R ε s 0

/-- Linear value `\overline{U}_1^{(s)}(x) = 2 (s + 1) X`. -/
@[simp]
theorem signedConvolvedU_one (R : Type*) [CommRing R] (ε : R) (s : ℕ) :
    signedConvolvedU R ε s 1 = Polynomial.C (2 * ((s + 1 : ℕ) : R)) * Polynomial.X := by
  have h1 := signedConvolvedU_two_mul_add_one R ε s 0
  have hch : (s + 1).choose s = s + 1 := by
    have hs := Nat.choose_symm (by omega : s ≤ s + 1)
    rw [show s + 1 - s = 1 by omega, Nat.choose_one_right] at hs
    exact hs.symm
  simp only [mul_zero, zero_add, range_one, sum_singleton, Nat.sub_self, pow_zero, one_mul,
    Nat.choose_self, Nat.cast_one, pow_one, hch] at h1
  rw [h1]
  congr 2
  push_cast
  ring

/-- Base-change compatibility of `signedConvolvedU` along ring homomorphisms `f : R →+* S`. -/
@[simp]
theorem map_signedConvolvedU {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (ε : R) (s n : ℕ) :
    (signedConvolvedU R ε s n).map f = signedConvolvedU S (f ε) s n := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · simp only [signedConvolvedU_two_mul, Polynomial.map_sum, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X, Polynomial.map_natCast,
      Polynomial.map_ofNat, map_mul, map_pow, map_natCast, map_ofNat]
  · simp only [signedConvolvedU_two_mul_add_one, Polynomial.map_sum, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X, Polynomial.map_natCast,
      Polynomial.map_ofNat, map_mul, map_pow, map_natCast, map_ofNat]

/-- The `s`-fold convolved Chebyshev polynomial of the second kind `U_n^{(s)}(x)`, obtained from
`signedConvolvedU` by specializing `ε = -1`. -/
@[expose] noncomputable def convolvedU (R : Type*) [CommRing R] (s n : ℕ) : R[X] :=
  signedConvolvedU R (-1) s n

/-- Unfolding lemma for `convolvedU`. -/
theorem convolvedU_def (R : Type*) [CommRing R] (s n : ℕ) :
    convolvedU R s n = signedConvolvedU R (-1) s n := rfl

/-- Explicit binomial expansion of `U_{2m}^{(s)}(x)` at even indices. -/
theorem convolvedU_two_mul (R : Type*) [CommRing R] (s m : ℕ) :
    convolvedU R s (2 * m) =
      ∑ k ∈ range (m + 1),
        Polynomial.C ((-1 : R) ^ (m - k) * ((m + k + s).choose (2 * k + s) : R) *
          ((2 * k + s).choose s : R) * (2 : R) ^ (2 * k)) * Polynomial.X ^ (2 * k) :=
  signedConvolvedU_two_mul R (-1) s m

/-- Explicit binomial expansion of `U_{2m+1}^{(s)}(x)` at odd indices. -/
theorem convolvedU_two_mul_add_one (R : Type*) [CommRing R] (s m : ℕ) :
    convolvedU R s (2 * m + 1) =
      ∑ k ∈ range (m + 1),
        Polynomial.C ((-1 : R) ^ (m - k) * ((m + k + s + 1).choose (2 * k + s + 1) : R) *
          ((2 * k + s + 1).choose s : R) * (2 : R) ^ (2 * k + 1)) * Polynomial.X ^ (2 * k + 1) :=
  signedConvolvedU_two_mul_add_one R (-1) s m

/-- Base value `U_0^{(s)}(x) = 1`. -/
@[simp]
theorem convolvedU_zero (R : Type*) [CommRing R] (s : ℕ) :
    convolvedU R s 0 = 1 :=
  signedConvolvedU_zero R (-1) s

/-- Linear value `U_1^{(s)}(x) = 2 (s + 1) X`. -/
@[simp]
theorem convolvedU_one (R : Type*) [CommRing R] (s : ℕ) :
    convolvedU R s 1 = Polynomial.C (2 * ((s + 1 : ℕ) : R)) * Polynomial.X :=
  signedConvolvedU_one R (-1) s

/-- Base-change compatibility of `convolvedU` along ring homomorphisms `f : R →+* S`. -/
@[simp]
theorem map_convolvedU {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (s n : ℕ) :
    (convolvedU R s n).map f = convolvedU S s n := by
  simp [convolvedU]

/-! ### Private Coefficient Extraction and Combinatorial Helpers -/

private lemma choose_cast_zero_of_lt (R : Type*) [Semiring R] {a b : ℕ} (h : a < b) :
    (a.choose b : R) = 0 := by
  simpa using congrArg (Nat.cast (R := R)) (Nat.choose_eq_zero_of_lt h)

private lemma choose_cast_succ_succ (R : Type*) [Semiring R] (a b : ℕ) :
    ((a + 1).choose (b + 1) : R) = (a.choose b : R) + (a.choose (b + 1) : R) := by
  simpa using congrArg (Nat.cast (R := R)) (Nat.choose_succ_succ a b)

private lemma coeff_finset_sum {ι R : Type*} [Semiring R] (s : Finset ι)
    (g : ι → R[X]) (n : ℕ) :
    (∑ i ∈ s, g i).coeff n = ∑ i ∈ s, (g i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha _ => simp [Finset.sum_insert ha]

private lemma coeff_signedConvolvedU_two_mul_even (R : Type*) [CommRing R] (ε : R) (s m k : ℕ) :
    (signedConvolvedU R ε s (2 * m)).coeff (2 * k) =
      ε ^ (m - k) * ((m + k + s).choose (2 * k + s) : R) *
        ((2 * k + s).choose s : R) * (2 : R) ^ (2 * k) := by
  rw [signedConvolvedU_two_mul, coeff_finset_sum]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hk : k ∈ range (m + 1)
  · rw [sum_eq_single k]
    · simp
    · intro b _ hne; simp [hne.symm]
    · intro hnot; exact absurd hk hnot
  · have hkm : m + 1 ≤ k := Nat.not_lt.mp (by simpa [mem_range] using hk)
    rw [sum_eq_zero]
    · simp [choose_cast_zero_of_lt R (by omega : m + k + s < 2 * k + s)]
    · intro b hb
      have hbk : b ≠ k := fun h ↦ hk (h ▸ hb)
      simp [hbk.symm]

private lemma coeff_signedConvolvedU_two_mul_odd (R : Type*) [CommRing R] (ε : R) (s m k : ℕ) :
    (signedConvolvedU R ε s (2 * m)).coeff (2 * k + 1) = 0 := by
  rw [signedConvolvedU_two_mul, coeff_finset_sum]
  refine sum_eq_zero fun b _ ↦ ?_
  simp only [Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff]
  intro h; omega

private lemma coeff_signedConvolvedU_two_mul_add_one_odd (R : Type*) [CommRing R] (ε : R)
    (s m k : ℕ) :
    (signedConvolvedU R ε s (2 * m + 1)).coeff (2 * k + 1) =
      ε ^ (m - k) * ((m + k + s + 1).choose (2 * k + s + 1) : R) *
        ((2 * k + s + 1).choose s : R) * (2 : R) ^ (2 * k + 1) := by
  rw [signedConvolvedU_two_mul_add_one, coeff_finset_sum]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hk : k ∈ range (m + 1)
  · rw [sum_eq_single k]
    · simp
    · intro b _ hne; simp [hne.symm]
    · intro hnot; exact absurd hk hnot
  · have hkm : m + 1 ≤ k := Nat.not_lt.mp (by simpa [mem_range] using hk)
    rw [sum_eq_zero]
    · simp [choose_cast_zero_of_lt R (by omega : m + k + s + 1 < 2 * k + s + 1)]
    · intro b hb
      have hbk : b ≠ k := fun h ↦ hk (h ▸ hb)
      simp [hbk.symm]

private lemma coeff_signedConvolvedU_two_mul_add_one_even (R : Type*) [CommRing R] (ε : R)
    (s m k : ℕ) :
    (signedConvolvedU R ε s (2 * m + 1)).coeff (2 * k) = 0 := by
  rw [signedConvolvedU_two_mul_add_one, coeff_finset_sum]
  refine sum_eq_zero fun b _ ↦ ?_
  simp only [Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff]
  intro h; omega

private lemma choose_mul_choose_add_one_eq (a s : ℕ) :
    (a + s + 1).choose (s + 1) * (s + 1) = (a + s + 1).choose s * (a + 1) := by
  have h1 := Nat.choose_succ_right_eq (a + s + 1) s
  simpa [show a + s + 1 - s = a + 1 by omega] using h1

private lemma coeff_two_mul_X_mul (R : Type*) [CommRing R] (p : R[X]) (i : ℕ) :
    (2 * Polynomial.X * p).coeff (i + 1) = 2 * p.coeff i := by
  rw [mul_assoc, ← C_ofNat, Polynomial.coeff_C_mul, coeff_X_mul]

private lemma coeff_two_mul_X_mul_zero (R : Type*) [CommRing R] (p : R[X]) :
    (2 * Polynomial.X * p).coeff 0 = 0 := by
  rw [mul_assoc, ← C_ofNat, Polynomial.coeff_C_mul, coeff_X_mul_zero, mul_zero]

/-! ### Three-Term Recurrence and Parameter-Stepping Identities -/

/-- Three-term recurrence for the base family `\overline{U}_n^{(0)}(x)`:
`\overline{U}_{n+2}^{(0)}(x) =
  2x\,\overline{U}_{n+1}^{(0)}(x) + \varepsilon\,\overline{U}_n^{(0)}(x)`. -/
theorem signedConvolvedU_zero_add_two (R : Type*) [CommRing R] (ε : R) (n : ℕ) :
    signedConvolvedU R ε 0 (n + 2) =
      2 * Polynomial.X * signedConvolvedU R ε 0 (n + 1) +
        Polynomial.C ε * signedConvolvedU R ε 0 n := by
  ext j
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩ <;> rcases Nat.even_or_odd' j with ⟨k, rfl | rfl⟩
  · have hidx : 2 * m + 2 = 2 * (m + 1) := by omega
    rcases k with _ | k
    · rw [hidx, coeff_add, coeff_two_mul_X_mul_zero, zero_add, Polynomial.coeff_C_mul,
        coeff_signedConvolvedU_two_mul_even, coeff_signedConvolvedU_two_mul_even]
      simp only [mul_zero, Nat.sub_zero, Nat.add_zero, Nat.choose_zero_right, Nat.cast_one,
        mul_one, pow_zero, pow_succ]
      ring
    · have h2k : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [hidx, coeff_signedConvolvedU_two_mul_even, coeff_add, h2k, coeff_two_mul_X_mul,
        coeff_signedConvolvedU_two_mul_add_one_odd, ← h2k, Polynomial.coeff_C_mul,
        coeff_signedConvolvedU_two_mul_even]
      simp only [Nat.add_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
      by_cases hkm : k ≤ m
      · have hsub1 : m + 1 - (k + 1) = m - k := by omega
        have hch : ((m + 1 + (k + 1)).choose (2 * (k + 1)) : R) =
            ((m + k + 1).choose (2 * k + 1) : R) + ((m + (k + 1)).choose (2 * (k + 1)) : R) := by
          have hp := choose_cast_succ_succ R (m + k + 1) (2 * k + 1)
          have he1 : m + k + 1 + 1 = m + 1 + (k + 1) := by omega
          have he2 : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
          have he3 : m + k + 1 = m + (k + 1) := by omega
          rwa [he1, he2, he3] at hp
        have hpow : (2 : R) ^ (2 * (k + 1)) = 2 * (2 : R) ^ (2 * k + 1) := by
          rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ]; ring
        by_cases hkm_lt : k < m
        · have hsub2 : m - k = (m - (k + 1)) + 1 := by omega
          rw [hsub1, hsub2, pow_succ ε, hch, hpow]; ring
        · have hkeq : k = m := by omega
          subst k
          rw [hsub1, hch, choose_cast_zero_of_lt R (by omega : m + (m + 1) < 2 * (m + 1)),
            add_zero, hpow]
          ring
      · simp [choose_cast_zero_of_lt R (by omega : m + 1 + (k + 1) < 2 * (k + 1)),
          choose_cast_zero_of_lt R (by omega : m + k + 1 < 2 * k + 1),
          choose_cast_zero_of_lt R (by omega : m + (k + 1) < 2 * (k + 1))]
  · rw [show 2 * m + 2 = 2 * (m + 1) by omega, coeff_signedConvolvedU_two_mul_odd, coeff_add,
      coeff_two_mul_X_mul, coeff_signedConvolvedU_two_mul_add_one_even, Polynomial.coeff_C_mul,
      coeff_signedConvolvedU_two_mul_odd]
    ring
  · have hidx1 : 2 * m + 1 + 2 = 2 * (m + 1) + 1 := by omega
    have hidx2 : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
    rcases k with _ | k
    · rw [hidx1, hidx2, coeff_add, coeff_two_mul_X_mul_zero, zero_add, Polynomial.coeff_C_mul,
        coeff_signedConvolvedU_two_mul_add_one_even,
        coeff_signedConvolvedU_two_mul_add_one_even]
      ring
    · have h2k : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [hidx1, hidx2, coeff_signedConvolvedU_two_mul_add_one_even, coeff_add, h2k,
        coeff_two_mul_X_mul, coeff_signedConvolvedU_two_mul_odd, ← h2k, Polynomial.coeff_C_mul,
        coeff_signedConvolvedU_two_mul_add_one_even]
      ring
  · have hidx1 : 2 * m + 1 + 2 = 2 * (m + 1) + 1 := by omega
    have hidx2 : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
    rw [hidx1, hidx2, coeff_signedConvolvedU_two_mul_add_one_odd, coeff_add, coeff_two_mul_X_mul,
      coeff_signedConvolvedU_two_mul_even, Polynomial.coeff_C_mul,
      coeff_signedConvolvedU_two_mul_add_one_odd]
    simp only [Nat.add_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
    by_cases hkm : k ≤ m + 1
    · have hch : ((m + 1 + k + 1).choose (2 * k + 1) : R) =
          ((m + 1 + k).choose (2 * k) : R) + ((m + k + 1).choose (2 * k + 1) : R) := by
        have hp := choose_cast_succ_succ R (m + 1 + k) (2 * k)
        conv_rhs at hp => arg 2; rw [show m + 1 + k = m + k + 1 by omega]
        exact hp
      have hpow : (2 : R) ^ (2 * k + 1) = 2 * (2 : R) ^ (2 * k) := by ring
      by_cases hk_top : k = m + 1
      · subst hk_top
        rw [hch, choose_cast_zero_of_lt R (by omega : m + (m + 1) + 1 < 2 * (m + 1) + 1),
          add_zero, hpow]
        ring
      · rw [show m + 1 - k = (m - k) + 1 by omega, pow_succ, hch, hpow]; ring
    · simp [choose_cast_zero_of_lt R (by omega : m + 1 + k + 1 < 2 * k + 1),
        choose_cast_zero_of_lt R (by omega : m + 1 + k < 2 * k),
        choose_cast_zero_of_lt R (by omega : m + k + 1 < 2 * k + 1)]

/-- Convolution parameter-stepping relation for `\overline{U}_n^{(s)}(x)`:
`\overline{U}_{n+2}^{(s+1)}(x) - 2x\,\overline{U}_{n+1}^{(s+1)}(x) -
\varepsilon\,\overline{U}_n^{(s+1)}(x) = \overline{U}_{n+2}^{(s)}(x)`. -/
theorem signedConvolvedU_step (R : Type*) [CommRing R] (ε : R) (s n : ℕ) :
    signedConvolvedU R ε (s + 1) (n + 2) -
      2 * Polynomial.X * signedConvolvedU R ε (s + 1) (n + 1) -
      Polynomial.C ε * signedConvolvedU R ε (s + 1) n =
    signedConvolvedU R ε s (n + 2) := by
  ext j
  have hpascal (a b c : ℕ) :
      ((a + 1).choose (b + 1) * (b + 1).choose (c + 1) -
        a.choose b * b.choose (c + 1) -
        a.choose (b + 1) * (b + 1).choose (c + 1) : R) =
      (a.choose b * b.choose c : R) := by
    rw [choose_cast_succ_succ R a b, choose_cast_succ_succ R b c]; ring
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩ <;> rcases Nat.even_or_odd' j with ⟨k, rfl | rfl⟩
  · have hidx : 2 * m + 2 = 2 * (m + 1) := by omega
    rcases k with _ | k
    · rw [hidx, coeff_sub, coeff_sub, coeff_two_mul_X_mul_zero, sub_zero, Polynomial.coeff_C_mul,
        coeff_signedConvolvedU_two_mul_even, coeff_signedConvolvedU_two_mul_even,
        coeff_signedConvolvedU_two_mul_even]
      simp only [mul_zero, Nat.sub_zero, Nat.add_zero, Nat.zero_add, pow_zero, mul_one]
      have he1 : m + 1 + (s + 1) = (s + 1 + m) + 1 := by omega
      have he2 : m + (s + 1) = s + 1 + m := by omega
      have he3 : m + 1 + s = s + 1 + m := by omega
      rw [he1, he2, he3, choose_cast_succ_succ R (s + 1 + m) s]
      simp only [Nat.choose_self, Nat.cast_one, mul_one, pow_succ]
      ring
    · have h2k : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [hidx, coeff_sub, coeff_sub, coeff_signedConvolvedU_two_mul_even, h2k,
        coeff_two_mul_X_mul, coeff_signedConvolvedU_two_mul_add_one_odd, ← h2k,
        Polynomial.coeff_C_mul, coeff_signedConvolvedU_two_mul_even,
        coeff_signedConvolvedU_two_mul_even]
      by_cases hkm : k ≤ m
      · have hsub1 : m + 1 - (k + 1) = m - k := by omega
        have he1 : m + 1 + (k + 1) + (s + 1) = m + k + s + 1 + 1 + 1 := by omega
        have he2 : 2 * (k + 1) + (s + 1) = 2 * k + s + 1 + 1 + 1 := by omega
        have he3 : m + k + (s + 1) + 1 = m + k + s + 1 + 1 := by omega
        have he4 : 2 * k + (s + 1) + 1 = 2 * k + s + 1 + 1 := by omega
        have he5 : m + (k + 1) + (s + 1) = m + k + s + 1 + 1 := by omega
        have he6 : m + 1 + (k + 1) + s = m + k + s + 1 + 1 := by omega
        have he7 : 2 * (k + 1) + s = 2 * k + s + 1 + 1 := by omega
        have hpow : (2 : R) ^ (2 * (k + 1)) = 2 * (2 : R) ^ (2 * k + 1) := by
          rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ]; ring
        have hp := hpascal (m + k + s + 1 + 1) (2 * k + s + 1 + 1) s
        by_cases hkm_lt : k < m
        · have hε : ε ^ (m - k) = ε * ε ^ (m - (k + 1)) := by
            rw [show m - k = (m - (k + 1)) + 1 by omega, pow_succ]; ring
          rw [hsub1, hε, he1, he2, he3, he4, he5, he6, he7, hpow]
          linear_combination (norm := ring)
            2 * ε * ε ^ (m - (k + 1)) * (2 : R) ^ (2 * k + 1) * hp
        · have hkeq : k = m := by omega
          subst k
          have hz3 := choose_cast_zero_of_lt R
            (by omega : m + (m + 1) + (s + 1) < 2 * (m + 1) + (s + 1))
          have hz3' := choose_cast_zero_of_lt R
            (by omega : m + m + s + 1 + 1 < 2 * m + s + 1 + 1 + 1)
          rw [hz3, mul_zero, zero_mul, zero_mul, mul_zero, sub_zero, hsub1, he1, he2, he3, he4,
            he6, he7, hpow]
          rw [hz3', zero_mul, sub_zero] at hp
          linear_combination (norm := ring) 2 * ε ^ (m - m) * (2 : R) ^ (2 * m + 1) * hp
      · simp [choose_cast_zero_of_lt R (by omega : m + 1 + (k + 1) + (s + 1) < 2 * (k + 1) + (s +
        1)),
          choose_cast_zero_of_lt R (by omega : m + k + (s + 1) + 1 < 2 * k + (s + 1) + 1),
          choose_cast_zero_of_lt R (by omega : m + (k + 1) + (s + 1) < 2 * (k + 1) + (s + 1)),
          choose_cast_zero_of_lt R (by omega : m + 1 + (k + 1) + s < 2 * (k + 1) + s)]
  · rw [show 2 * m + 2 = 2 * (m + 1) by omega, coeff_sub, coeff_sub,
      coeff_signedConvolvedU_two_mul_odd, coeff_two_mul_X_mul,
      coeff_signedConvolvedU_two_mul_add_one_even, Polynomial.coeff_C_mul,
      coeff_signedConvolvedU_two_mul_odd, coeff_signedConvolvedU_two_mul_odd]
    ring
  · have hidx1 : 2 * m + 1 + 2 = 2 * (m + 1) + 1 := by omega
    have hidx2 : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
    rcases k with _ | k
    · rw [hidx1, hidx2, coeff_sub, coeff_sub, coeff_two_mul_X_mul_zero, sub_zero,
        Polynomial.coeff_C_mul, coeff_signedConvolvedU_two_mul_add_one_even,
        coeff_signedConvolvedU_two_mul_add_one_even,
        coeff_signedConvolvedU_two_mul_add_one_even]
      ring
    · have h2k : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [hidx1, hidx2, coeff_sub, coeff_sub, coeff_signedConvolvedU_two_mul_add_one_even,
        h2k, coeff_two_mul_X_mul, coeff_signedConvolvedU_two_mul_odd, ← h2k,
        Polynomial.coeff_C_mul, coeff_signedConvolvedU_two_mul_add_one_even,
        coeff_signedConvolvedU_two_mul_add_one_even]
      ring
  · have hidx1 : 2 * m + 1 + 2 = 2 * (m + 1) + 1 := by omega
    have hidx2 : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
    rw [hidx1, hidx2, coeff_sub, coeff_sub, coeff_signedConvolvedU_two_mul_add_one_odd,
      coeff_two_mul_X_mul, coeff_signedConvolvedU_two_mul_even, Polynomial.coeff_C_mul,
      coeff_signedConvolvedU_two_mul_add_one_odd,
      coeff_signedConvolvedU_two_mul_add_one_odd]
    by_cases hkm : k ≤ m + 1
    · have he1 : m + 1 + k + (s + 1) + 1 = m + 1 + k + s + 1 + 1 := by omega
      have he2 : 2 * k + (s + 1) + 1 = 2 * k + s + 1 + 1 := by omega
      have he3 : m + k + (s + 1) + 1 = m + 1 + k + s + 1 := by omega
      have he4 : m + 1 + k + (s + 1) = m + 1 + k + s + 1 := by omega
      have he5 : 2 * k + (s + 1) = 2 * k + s + 1 := by omega
      have hpow : (2 : R) ^ (2 * k + 1) = 2 * (2 : R) ^ (2 * k) := by ring
      have hp := hpascal (m + 1 + k + s + 1) (2 * k + s + 1) s
      rw [he1, he2, he3, he4, he5, hpow]
      by_cases hk_top : k = m + 1
      · subst hk_top
        have hz : ((m + 1 + (m + 1) + s + 1 + 1).choose (2 * (m + 1) + s + 1 + 1) : R) = 1 := by
          rw [show m + 1 + (m + 1) + s + 1 + 1 =
            2 * (m + 1) + s + 1 + 1 by simp only [Nat.mul_add]; omega,
            Nat.choose_self, Nat.cast_one]
        have hz0 := choose_cast_zero_of_lt R
          (by simp only [Nat.mul_add]; omega : m + 1 + (m + 1) + s + 1 < 2 * (m + 1) + s + 1 + 1)
        rw [hz, hz0, Nat.sub_self, pow_zero]
        rw [hz, hz0] at hp
        linear_combination (norm := ring) 2 * (2 : R) ^ (2 * (m + 1)) * hp
      · have hε : ε ^ (m + 1 - k) = ε * ε ^ (m - k) := by
          rw [show m + 1 - k = (m - k) + 1 by omega, pow_succ]; ring
        rw [hε]
        linear_combination (norm := ring) 2 * ε * ε ^ (m - k) * (2 : R) ^ (2 * k) * hp
    · simp [choose_cast_zero_of_lt R (by omega : m + 1 + k + (s + 1) + 1 < 2 * k + (s + 1) + 1),
        choose_cast_zero_of_lt R (by omega : m + 1 + k + (s + 1) < 2 * k + (s + 1)),
        choose_cast_zero_of_lt R (by omega : m + k + (s + 1) + 1 < 2 * k + (s + 1) + 1),
        choose_cast_zero_of_lt R (by omega : m + 1 + k + s + 1 < 2 * k + s + 1)]

/-- Convolution parameter-stepping relation for `U_n^{(s)}(x)`:
`U_{n+2}^{(s+1)}(x) - 2x\,U_{n+1}^{(s+1)}(x) + U_n^{(s+1)}(x) = U_{n+2}^{(s)}(x)`. -/
theorem convolvedU_step (R : Type*) [CommRing R] (s n : ℕ) :
    convolvedU R (s + 1) (n + 2) -
      2 * Polynomial.X * convolvedU R (s + 1) (n + 1) +
      convolvedU R (s + 1) n =
    convolvedU R s (n + 2) := by
  have h := signedConvolvedU_step R (-1) s n
  simpa [convolvedU, sub_eq_add_neg] using h

/-! ### Parameter-Raising Derivative Identities -/

/-- Derivative of the zero-degree signed convolved Chebyshev polynomial. -/
theorem derivative_signedConvolvedU_zero (R : Type*) [CommRing R] (ε : R) (s : ℕ) :
    Polynomial.derivative (signedConvolvedU R ε s 0) = 0 := by
  simp

/-- Derivative parameter-raising identity
`\frac{d}{dx} \overline{U}_{n+1}^{(s)}(x) = 2(s + 1) \overline{U}_n^{(s+1)}(x)`. -/
theorem derivative_signedConvolvedU_succ (R : Type*) [CommRing R] (ε : R) (s n : ℕ) :
    Polynomial.derivative (signedConvolvedU R ε s (n + 1)) =
      Polynomial.C (2 * ((s + 1 : ℕ) : R)) * signedConvolvedU R ε (s + 1) n := by
  ext j
  simp only [coeff_derivative, Polynomial.coeff_C_mul]
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩ <;> rcases Nat.even_or_odd' j with ⟨k, rfl | rfl⟩
  · rw [coeff_signedConvolvedU_two_mul_add_one_odd, coeff_signedConvolvedU_two_mul_even]
    have hch : (((2 * k + s + 1).choose s * (2 * k + 1) : ℕ) : R) =
        (((2 * k + s + 1).choose (s + 1) * (s + 1) : ℕ) : R) := by
      simpa using congrArg (Nat.cast (R := R)) (choose_mul_choose_add_one_eq (2 * k) s).symm
    push_cast at hch ⊢
    have hpow : (2 : R) ^ (2 * k + 1) = 2 * (2 : R) ^ (2 * k) := by ring
    have he1 : m + k + (s + 1) = m + k + s + 1 := by omega
    have he2 : 2 * k + (s + 1) = 2 * k + s + 1 := by omega
    calc
      ε ^ (m - k) * ((m + k + s + 1).choose (2 * k + s + 1) : R) *
          ((2 * k + s + 1).choose s : R) * (2 : R) ^ (2 * k + 1) * (2 * (k : R) + 1)
        = ε ^ (m - k) * ((m + k + s + 1).choose (2 * k + s + 1) : R) *
            (((2 * k + s + 1).choose s : R) * (2 * (k : R) + 1)) * (2 * (2 : R) ^ (2 * k)) := by
          rw [hpow]; ring
      _ = 2 * ((s : R) + 1) * (ε ^ (m - k) * ((m + k + (s + 1)).choose (2 * k + (s + 1)) : R) *
            ((2 * k + (s + 1)).choose (s + 1) : R) * (2 : R) ^ (2 * k)) := by
          rw [hch, he1, he2]; ring
  · rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega,
      coeff_signedConvolvedU_two_mul_add_one_even, coeff_signedConvolvedU_two_mul_odd]
    ring
  · rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega,
      coeff_signedConvolvedU_two_mul_odd, coeff_signedConvolvedU_two_mul_add_one_even]
    ring
  · have hidx1 : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
    have hidx2 : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
    rw [hidx1, hidx2, coeff_signedConvolvedU_two_mul_even,
      coeff_signedConvolvedU_two_mul_add_one_odd]
    by_cases hkm : k ≤ m
    · have hsub : m + 1 - (k + 1) = m - k := by omega
      have hidx3 : m + 1 + (k + 1) + s = m + k + (s + 1) + 1 := by omega
      have hidx4 : 2 * (k + 1) + s = 2 * k + (s + 1) + 1 := by omega
      have hch : (((2 * (k + 1) + s).choose s * (2 * (k + 1)) : ℕ) : R) =
          (((2 * k + (s + 1) + 1).choose (s + 1) * (s + 1) : ℕ) : R) := by
        have h' := choose_mul_choose_add_one_eq (2 * k + 1) s
        have he1 : 2 * (k + 1) + s = (2 * k + 1) + s + 1 := by omega
        have he2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
        have he3 : 2 * k + (s + 1) + 1 = (2 * k + 1) + s + 1 := by omega
        rw [he1, he2, he3]
        simpa using congrArg (Nat.cast (R := R)) h'.symm
      rw [hsub, hidx3, hidx4]
      push_cast at hch ⊢
      have hpow : (2 : R) ^ (2 * (k + 1)) = 2 * (2 : R) ^ (2 * k + 1) := by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ]; ring
      calc
        ε ^ (m - k) * ((m + k + (s + 1) + 1).choose (2 * k + (s + 1) + 1) : R) *
            ((2 * k + (s + 1) + 1).choose s : R) * (2 : R) ^ (2 * (k + 1)) *
            ((2 * (k : R) + 1) + 1)
          = ε ^ (m - k) * ((m + k + (s + 1) + 1).choose (2 * k + (s + 1) + 1) : R) *
              (((2 * (k + 1) + s).choose s : R) * (2 * ((k : R) + 1))) *
              (2 * (2 : R) ^ (2 * k + 1)) := by
            rw [hidx4, hpow]; ring
        _ = 2 * ((s : R) + 1) *
              (ε ^ (m - k) * ((m + k + (s + 1) + 1).choose (2 * k + (s + 1) + 1) : R) *
                ((2 * k + (s + 1) + 1).choose (s + 1) : R) * (2 : R) ^ (2 * k + 1)) := by
            rw [hch]; ring
    · simp [choose_cast_zero_of_lt R (by omega : m + 1 + (k + 1) + s < 2 * (k + 1) + s),
        choose_cast_zero_of_lt R (by omega : m + k + (s + 1) + 1 < 2 * k + (s + 1) + 1)]

/-- Derivative of the zero-degree convolved Chebyshev polynomial. -/
theorem derivative_convolvedU_zero (R : Type*) [CommRing R] (s : ℕ) :
    Polynomial.derivative (convolvedU R s 0) = 0 := by
  simp

/-- Derivative parameter-raising identity for `convolvedU`:
`\frac{d}{dx} U_{n+1}^{(s)}(x) = 2(s + 1) U_n^{(s+1)}(x)`. -/
theorem derivative_convolvedU_succ (R : Type*) [CommRing R] (s n : ℕ) :
    Polynomial.derivative (convolvedU R s (n + 1)) =
      Polynomial.C (2 * ((s + 1 : ℕ) : R)) * convolvedU R (s + 1) n :=
  derivative_signedConvolvedU_succ R (-1) s n

/-- Coefficientwise differentiation of the generating series of `\overline{U}_n^{(s)}(X)`:
`\sum_{n \ge 0} \frac{d}{dX}\overline{U}_n^{(s)}(X)\, T^n =
2(s + 1) T \sum_{n \ge 0} \overline{U}_n^{(s+1)}(X)\, T^n`. -/
theorem derivative_series_signedConvolvedU (R : Type*) [CommRing R] (ε : R) (s : ℕ) :
    PowerSeries.mk (fun n : ℕ ↦ Polynomial.derivative (signedConvolvedU R ε s n)) =
      PowerSeries.C (Polynomial.C (2 * ((s + 1 : ℕ) : R))) * PowerSeries.X *
        PowerSeries.mk (fun n : ℕ ↦ signedConvolvedU R ε (s + 1) n) := by
  apply PowerSeries.ext
  intro n
  rcases n with _ | n
  · rw [PowerSeries.coeff_mk, derivative_signedConvolvedU_zero,
      mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul, mul_zero]
  · rw [PowerSeries.coeff_mk, derivative_signedConvolvedU_succ,
      mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]

/-- Coefficientwise differentiation of the generating series of `U_n^{(s)}(X)`:
`\sum_{n \ge 0} \frac{d}{dX} U_n^{(s)}(X)\, T^n =
2(s + 1) T \sum_{n \ge 0} U_n^{(s+1)}(X)\, T^n`. -/
theorem derivative_series_convolvedU (R : Type*) [CommRing R] (s : ℕ) :
    PowerSeries.mk (fun n : ℕ ↦ Polynomial.derivative (convolvedU R s n)) =
      PowerSeries.C (Polynomial.C (2 * ((s + 1 : ℕ) : R))) * PowerSeries.X *
        PowerSeries.mk (fun n : ℕ ↦ convolvedU R (s + 1) n) :=
  derivative_series_signedConvolvedU R (-1) s

/-! ### Formal Power-Series Generating Functions and Inverses -/

private lemma ringInverse_eq_of_mul_eq_one {A : Type*} [CommRing A] {a b : A} (h : a * b = 1) :
    Ring.inverse a = b :=
  Ring.inverse_unit ⟨a, b, h, by rw [mul_comm]; exact h⟩

/-- Generating function identity for `\overline{U}_n^{(s)}(X)` in `(R[X])⟦T⟧`:
`(1 - 2 X T - ε T^2)^{s + 1} \sum_{n \ge 0} \overline{U}_n^{(s)}(X) T^n = 1`. -/
theorem signedConvolvedU_generating_mul (R : Type*) [CommRing R] (ε : R) (s : ℕ) :
    (1 - PowerSeries.C (2 * Polynomial.X) * PowerSeries.X -
        PowerSeries.C (Polynomial.C ε) * PowerSeries.X ^ 2) ^ (s + 1) *
      PowerSeries.mk (fun n : ℕ ↦ signedConvolvedU R ε s n) = 1 := by
  set D : PowerSeries R[X] :=
    1 - PowerSeries.C (2 * Polynomial.X) * PowerSeries.X -
      PowerSeries.C (Polynomial.C ε) * PowerSeries.X ^ 2
  have hD_mul (G : PowerSeries R[X]) (n : ℕ) :
      PowerSeries.coeff (n + 2) (D * G) =
        PowerSeries.coeff (n + 2) G - 2 * Polynomial.X * PowerSeries.coeff (n + 1) G -
          Polynomial.C ε * PowerSeries.coeff n G := by
    have hD : D = 1 - PowerSeries.C (2 * Polynomial.X) * PowerSeries.X -
        PowerSeries.C (Polynomial.C ε) * PowerSeries.X ^ 2 := rfl
    rw [hD, sub_mul, sub_mul, one_mul, mul_assoc, mul_assoc, map_sub, map_sub,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_C_mul, sq, mul_assoc PowerSeries.X,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul]
  have hD0 (G : PowerSeries R[X]) : PowerSeries.coeff 0 (D * G) = PowerSeries.coeff 0 G := by
    have hD : D = 1 - PowerSeries.C (2 * Polynomial.X) * PowerSeries.X -
        PowerSeries.C (Polynomial.C ε) * PowerSeries.X ^ 2 := rfl
    rw [hD, sub_mul, sub_mul, one_mul, mul_assoc, mul_assoc, map_sub, map_sub,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul,
      PowerSeries.coeff_C_mul, sq, mul_assoc PowerSeries.X, PowerSeries.coeff_zero_X_mul]
    simp
  have hD1 (G : PowerSeries R[X]) :
      PowerSeries.coeff 1 (D * G) =
        PowerSeries.coeff 1 G - 2 * Polynomial.X * PowerSeries.coeff 0 G := by
    have hD : D = 1 - PowerSeries.C (2 * Polynomial.X) * PowerSeries.X -
        PowerSeries.C (Polynomial.C ε) * PowerSeries.X ^ 2 := rfl
    rw [hD, sub_mul, sub_mul, one_mul, mul_assoc, mul_assoc, map_sub, map_sub,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_C_mul, sq, mul_assoc PowerSeries.X,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_X_mul]
    simp
  induction s with
  | zero =>
    rw [pow_one]
    apply PowerSeries.ext
    intro n
    rcases n with _ | _ | n
    · rw [hD0]; simp
    · rw [hD1]; simp [← C_ofNat]
    · rw [hD_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
        PowerSeries.coeff_one, ite_eq_right (by omega : n + 2 ≠ 0),
        signedConvolvedU_zero_add_two]
      ring
  | succ s ih =>
    rw [pow_succ, mul_assoc]
    suffices hstep :
        D * PowerSeries.mk (fun n : ℕ ↦ signedConvolvedU R ε (s + 1) n) =
          PowerSeries.mk (fun n : ℕ ↦ signedConvolvedU R ε s n) by
      rw [hstep, ih]
    apply PowerSeries.ext
    intro n
    rcases n with _ | _ | n
    · rw [hD0]; simp
    · rw [hD1, PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
        signedConvolvedU_one, signedConvolvedU_zero, signedConvolvedU_one, mul_one,
        ← C_ofNat 2, ← sub_mul, ← Polynomial.C_sub]
      congr 2
      push_cast
      ring
    · rw [hD_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
        PowerSeries.coeff_mk]
      exact signedConvolvedU_step R ε s n

/-- Evaluated generating function identity in `R⟦T⟧`:
`(1 - 2 x T - ε T^2)^{s + 1} \sum_{n \ge 0} \overline{U}_n^{(s)}(x) T^n = 1`. -/
theorem signedConvolvedU_generating_eval_mul (R : Type*) [CommRing R] (ε x : R) (s : ℕ) :
    (1 - PowerSeries.C (2 * x) * PowerSeries.X - PowerSeries.C ε * PowerSeries.X ^ 2) ^ (s + 1) *
      PowerSeries.mk (fun n : ℕ ↦ (signedConvolvedU R ε s n).eval x) = 1 := by
  have hev := congrArg (PowerSeries.map (Polynomial.evalRingHom x))
    (signedConvolvedU_generating_mul R ε s)
  have hmap :
      PowerSeries.map (Polynomial.evalRingHom x)
        (PowerSeries.mk (fun n : ℕ ↦ signedConvolvedU R ε s n)) =
      PowerSeries.mk (fun n : ℕ ↦ (signedConvolvedU R ε s n).eval x) := by
    apply PowerSeries.ext
    intro n
    simp
  simp only [map_mul, map_pow, map_sub, map_one, PowerSeries.map_C, PowerSeries.map_X, hmap,
    Polynomial.coe_evalRingHom, Polynomial.eval_ofNat, Polynomial.eval_X,
    Polynomial.eval_C] at hev
  simpa only [← map_mul PowerSeries.C] using hev

/-- `Ring.inverse` formulation of the polynomial generating function identity in `(R[X])⟦T⟧`. -/
theorem ringInverse_signedConvolvedU_denom (R : Type*) [CommRing R] (ε : R) (s : ℕ) :
    Ring.inverse
        ((1 - PowerSeries.C (2 * Polynomial.X) * PowerSeries.X -
          PowerSeries.C (Polynomial.C ε) * PowerSeries.X ^ 2) ^ (s + 1)) =
      PowerSeries.mk (fun n : ℕ ↦ signedConvolvedU R ε s n) :=
  ringInverse_eq_of_mul_eq_one (signedConvolvedU_generating_mul R ε s)

/-- `Ring.inverse` formulation of the evaluated generating function identity in `R⟦T⟧`. -/
theorem ringInverse_signedConvolvedU_eval_denom (R : Type*) [CommRing R] (ε x : R) (s : ℕ) :
    Ring.inverse
        ((1 - PowerSeries.C (2 * x) * PowerSeries.X - PowerSeries.C ε * PowerSeries.X ^ 2) ^
          (s + 1)) =
      PowerSeries.mk (fun n : ℕ ↦ (signedConvolvedU R ε s n).eval x) :=
  ringInverse_eq_of_mul_eq_one (signedConvolvedU_generating_eval_mul R ε x s)

/-- Field power-series inverse identity in `K⟦T⟧`:
`((1 - 2 x T - ε T^2)^{s + 1})⁻¹ = \sum_{n \ge 0} \overline{U}_n^{(s)}(x) T^n`. -/
theorem inv_signedConvolvedU_eval_denom {K : Type*} [Field K] (ε x : K) (s : ℕ) :
    ((1 - PowerSeries.C (2 * x) * PowerSeries.X - PowerSeries.C ε * PowerSeries.X ^ 2) ^
        (s + 1))⁻¹ =
      PowerSeries.mk (fun n : ℕ ↦ (signedConvolvedU K ε s n).eval x) := by
  have hc : PowerSeries.constantCoeff
      ((1 - PowerSeries.C (2 * x) * PowerSeries.X - PowerSeries.C ε * PowerSeries.X ^ 2) ^
        (s + 1)) ≠ 0 := by
    simp [pow_two]
  rw [PowerSeries.inv_eq_iff_mul_eq_one hc, mul_comm]
  exact signedConvolvedU_generating_eval_mul K ε x s

/-- Generating function identity for `U_n^{(s)}(X)` in `(R[X])⟦T⟧`:
`(1 - 2 X T + T^2)^{s + 1} \sum_{n \ge 0} U_n^{(s)}(X) T^n = 1`. -/
theorem convolvedU_generating_mul (R : Type*) [CommRing R] (s : ℕ) :
    (1 - PowerSeries.C (2 * Polynomial.X) * PowerSeries.X + PowerSeries.X ^ 2) ^ (s + 1) *
      PowerSeries.mk (fun n : ℕ ↦ convolvedU R s n) = 1 := by
  have h := signedConvolvedU_generating_mul R (-1) s
  simpa [convolvedU, sub_eq_add_neg] using h

/-! ### Classical Chebyshev Specialization -/

/-- Identification of `convolvedU R 0 n` with Mathlib's `Polynomial.Chebyshev.U R n`. -/
theorem convolvedU_zero_eq_U (R : Type*) [CommRing R] (n : ℕ) :
    convolvedU R 0 n = Polynomial.Chebyshev.U R n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp [← C_ofNat]
  | more n ih0 ih1 =>
    have hrec := signedConvolvedU_zero_add_two R (-1) n
    rw [convolvedU_def, hrec, ← convolvedU_def, ← convolvedU_def,
      ih0, ih1, show ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 by omega,
      show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by omega, Polynomial.Chebyshev.U_add_two]
    simp [sub_eq_add_neg]

/-- Explicit binomial expansion for `Polynomial.Chebyshev.U R (2 * n)` at even indices. -/
theorem U_two_mul_nat (R : Type*) [CommRing R] (n : ℕ) :
    Polynomial.Chebyshev.U R (2 * n) =
      ∑ k ∈ range (n + 1),
        Polynomial.C ((-1 : R) ^ (n - k) * ((n + k).choose (2 * k) : R) * (2 : R) ^ (2 * k)) *
          Polynomial.X ^ (2 * k) := by
  rw [← Nat.cast_two, ← Nat.cast_mul, ← convolvedU_zero_eq_U, convolvedU_two_mul]
  simp

/-- Explicit binomial expansion for `Polynomial.Chebyshev.U R (2 * n + 1)` at odd indices. -/
theorem U_two_mul_add_one_nat (R : Type*) [CommRing R] (n : ℕ) :
    Polynomial.Chebyshev.U R (2 * n + 1) =
      ∑ k ∈ range (n + 1),
        Polynomial.C ((-1 : R) ^ (n - k) * ((n + k + 1).choose (2 * k + 1) : R) *
          (2 : R) ^ (2 * k + 1)) * Polynomial.X ^ (2 * k + 1) := by
  rw [← Nat.cast_two, ← Nat.cast_one, ← Nat.cast_mul, ← Nat.cast_add,
    ← convolvedU_zero_eq_U, convolvedU_two_mul_add_one]
  simp

end

end Polynomial.Chebyshev
