module

public import PaperLib.Algebra.LinearRecurrence.Lucas
public import PaperLib.FieldTheory.Finite.IrreducibleCount
public import PaperLib.NumberTheory.FibonacciPolynomial.Basic
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.Div

/-!
# Divisibility and Characteristic-Two Identities for Fibonacci Polynomials

This module establishes the general divisibility theory of the Fibonacci polynomials
`Polynomial.fibonacciPoly R n` over commutative rings and fields, derives closed-form square
identities for $F_{2^k \pm 1}(X)$ over commutative rings of characteristic $2$, and proves
non-coprimality theorems for self-conjugate translates $F_n(X + 1)$ over $\mathbb{F}_2$.

Over any commutative ring $R$, identifying `fibonacciPoly R n` with the Lucas sequence
`LinearRecurrence.lucasU X (-1) n` yields the Cassini--Simson identity
$F_{n+1}(X)^2 - F_{n+2}(X) F_n(X) = (-1)^n$, coprimality of consecutive Fibonacci polynomials,
the addition law $F_{m+n+1}(X) = F_{m+1}(X) F_{n+1}(X) + F_m(X) F_n(X)$, divisibility along
multiples, and exact characterization of the rank of apparition of an irreducible polynomial
over a field.

Over a commutative ring $R$ of characteristic $2$, the Frobenius-like duplication formulas
$F_{2n}(X) = X F_n(X)^2$ and $F_{2n+1}(X) = F_n(X)^2 + F_{n+1}(X)^2$ imply that
$F_{2^k}(X) = X^{2^k - 1}$ while $F_{2^k - 1}(X)$ and $F_{2^k + 1}(X)$ are exact squares of the
sparse polynomials `fibHalfSub R k` and `fibHalfAdd R k` whose product telescopes to
$X^{2^k - 1} + 1$. Over $\mathbb{F}_2 = \mathrm{ZMod}\ 2$, this yields the irreducible-factor
square product formula for $F_{2^k + 1}(X) F_{2^k - 1}(X)$ and shows that polynomials of odd
degree cannot be self-conjugate under $X \mapsto X + 1$, forcing nontrivial common factors among
translates of $F_{2^k \pm 1}(X)$.

## Main declarations

* `Polynomial.fibonacciPoly_eq_lucasU`, `Polynomial.fibonacciPoly_sq_sub_mul`,
  `Polynomial.isCoprime_fibonacciPoly_succ`, `Polynomial.fibonacciPoly_add_one`,
  `Polynomial.fibonacciPoly_dvd_fibonacciPoly_mul`, `Polynomial.fibonacciPoly_dvd_of_dvd`,
  `Polynomial.fibonacciPoly_dvd_iff_dvd_of_irreducible`: general commutative-ring and field
  divisibility theory for Fibonacci polynomials.
* `Polynomial.fibonacciPoly_two_mul_charTwo`, `Polynomial.fibonacciPoly_two_mul_add_one`,
  `Polynomial.fibonacciPoly_two_pow_charTwo`, `Polynomial.fibHalfSub`, `Polynomial.fibHalfAdd`,
  `Polynomial.monic_fibHalfSub`, `Polynomial.natDegree_fibHalfSub`, `Polynomial.monic_fibHalfAdd`,
  `Polynomial.natDegree_fibHalfAdd`, `Polynomial.fibonacciPoly_two_pow_sub_one_eq_sq`,
  `Polynomial.fibonacciPoly_two_pow_add_one_eq_sq`, `Polynomial.fibHalfAdd_mul_fibHalfSub`,
  `Polynomial.fibonacciPoly_two_pow_add_mul_sub`: characteristic-two square identities and
  telescoping product formula.
* `Polynomial.fibonacciPoly_two_pow_add_mul_sub_eq_prod_irreducibles`,
  `Polynomial.IsSelfConjugate`, `Polynomial.isSelfConjugate_iff`,
  `Polynomial.comp_X_add_one_involutive`,
  `Polynomial.not_isSelfConjugate_of_odd_natDegree_charTwo`,
  `Polynomial.not_isUnit_gcd_fibonacciPoly_two_pow_sub_one`,
  `Polynomial.not_isUnit_gcd_fibonacciPoly_five`,
  `Polynomial.not_isUnit_gcd_fibonacciPoly_two_pow_add_one`,
  `Polynomial.not_isUnit_gcd_fibonacciPoly_two_pow_sub_one_add_one`: $\mathbb{F}_2$ divisor
  factorization, self-conjugacy obstruction, and non-unit $\gcd$ theorems.

## References

* William F. Klostermeyer, *Prime Nullspace Matrices and Even Dominating Sets*, arXiv:2610.31475
  (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Polynomial

/-! ### General commutative-ring and field divisibility identities -/

section CommRing

variable (R : Type*) [CommRing R]

/-- Over any commutative ring `R`, `fibonacciPoly R n` coincides with the Lucas sequence
`LinearRecurrence.lucasU X (-1) n` in `R[X]`. -/
theorem fibonacciPoly_eq_lucasU (n : ℕ) :
    fibonacciPoly R n = LinearRecurrence.lucasU X (-1) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    rw [fibonacciPoly_add_two, LinearRecurrence.lucasU_add_two, ih0, ih1, neg_one_mul,
      sub_neg_eq_add]

/-- **Cassini--Simson identity for Fibonacci polynomials.** Over any commutative ring `R`,
`F_{n + 1}(X) ^ 2 - F_{n + 2}(X) * F_n(X) = (-1) ^ n`. -/
theorem fibonacciPoly_sq_sub_mul (n : ℕ) :
    fibonacciPoly R (n + 1) ^ 2 - fibonacciPoly R (n + 2) * fibonacciPoly R n = (-1) ^ n := by
  simpa only [fibonacciPoly_eq_lucasU] using LinearRecurrence.lucasU_sq_sub_mul (X : R[X]) (-1) n

/-- Consecutive Fibonacci polynomials `F_{n + 1}(X)` and `F_n(X)` are coprime over any
commutative ring `R`. -/
theorem isCoprime_fibonacciPoly_succ (n : ℕ) :
    IsCoprime (fibonacciPoly R (n + 1)) (fibonacciPoly R n) := by
  refine ⟨(-1 : R[X]) ^ n * fibonacciPoly R (n + 1),
    -((-1 : R[X]) ^ n * fibonacciPoly R (n + 2)), ?_⟩
  have hcass := fibonacciPoly_sq_sub_mul R n
  calc
    (-1 : R[X]) ^ n * fibonacciPoly R (n + 1) * fibonacciPoly R (n + 1) +
        -((-1 : R[X]) ^ n * fibonacciPoly R (n + 2)) * fibonacciPoly R n
      = (-1 : R[X]) ^ n *
          (fibonacciPoly R (n + 1) ^ 2 - fibonacciPoly R (n + 2) * fibonacciPoly R n) := by
        ring
    _ = (-1 : R[X]) ^ n * (-1 : R[X]) ^ n := by rw [hcass]
    _ = ((-1 : R[X]) * (-1 : R[X])) ^ n := (mul_pow (-1) (-1) n).symm
    _ = 1 := by simp

/-- **Addition law for Fibonacci polynomials.** Over any commutative ring `R`,
`F_{m + n + 1}(X) = F_{m + 1}(X) * F_{n + 1}(X) + F_m(X) * F_n(X)`. -/
theorem fibonacciPoly_add_one (m n : ℕ) :
    fibonacciPoly R (m + n + 1) =
      fibonacciPoly R (m + 1) * fibonacciPoly R (n + 1) +
        fibonacciPoly R m * fibonacciPoly R n := by
  simp only [fibonacciPoly_eq_lucasU]
  rw [LinearRecurrence.lucasU_add_one]
  ring

/-- Over any commutative ring `R`, `F_m(X)` divides `F_{m * k}(X)` for all `m, k : ℕ`. -/
theorem fibonacciPoly_dvd_fibonacciPoly_mul (m k : ℕ) :
    fibonacciPoly R m ∣ fibonacciPoly R (m * k) := by
  simpa only [fibonacciPoly_eq_lucasU] using
    LinearRecurrence.lucasU_dvd_lucasU_mul (X : R[X]) (-1) m k

/-- Over any commutative ring `R`, `m ∣ n` implies `F_m(X) ∣ F_n(X)`. -/
theorem fibonacciPoly_dvd_of_dvd {m n : ℕ} (h : m ∣ n) :
    fibonacciPoly R m ∣ fibonacciPoly R n := by
  rcases h with ⟨k, rfl⟩
  exact fibonacciPoly_dvd_fibonacciPoly_mul R m k

/-- Sparse square-root polynomial `1 + ∑ j ∈ Finset.Ico 1 k, X ^ (2 ^ (k - 1) - 2 ^ (j - 1))`
whose square equals `F_{2 ^ k - 1}(X)` in characteristic `2`. -/
noncomputable def fibHalfSub (k : ℕ) : R[X] :=
  1 + ∑ j ∈ Finset.Ico 1 k, X ^ (2 ^ (k - 1) - 2 ^ (j - 1))

/-- Unfolding identity for `fibHalfSub`. -/
theorem fibHalfSub_def (k : ℕ) :
    fibHalfSub R k = 1 + ∑ j ∈ Finset.Ico 1 k, X ^ (2 ^ (k - 1) - 2 ^ (j - 1)) :=
  rfl

/-- Sparse square-root polynomial `X ^ (2 ^ (k - 1)) + fibHalfSub R k` whose square equals
`F_{2 ^ k + 1}(X)` in characteristic `2`. -/
noncomputable def fibHalfAdd (k : ℕ) : R[X] :=
  X ^ (2 ^ (k - 1)) + fibHalfSub R k

/-- Unfolding identity for `fibHalfAdd`. -/
theorem fibHalfAdd_def (k : ℕ) :
    fibHalfAdd R k = X ^ (2 ^ (k - 1)) + fibHalfSub R k :=
  rfl

/-- At index `0`, `fibHalfSub R 0 = 1`. -/
@[simp]
theorem fibHalfSub_zero : fibHalfSub R 0 = 1 := by
  simp [fibHalfSub_def]

/-- At index `1`, `fibHalfSub R 1 = 1`. -/
@[simp]
theorem fibHalfSub_one : fibHalfSub R 1 = 1 := by
  simp [fibHalfSub_def]

/-- At index `1`, `fibHalfAdd R 1 = X + 1`. -/
@[simp]
theorem fibHalfAdd_one : fibHalfAdd R 1 = X + 1 := by
  simp [fibHalfAdd_def]

/-- Over any commutative ring `R`, `F_{2 * n + 1}(X) = F_n(X) ^ 2 + F_{n + 1}(X) ^ 2`. -/
theorem fibonacciPoly_two_mul_add_one (n : ℕ) :
    fibonacciPoly R (2 * n + 1) = fibonacciPoly R n ^ 2 + fibonacciPoly R (n + 1) ^ 2 := by
  have hidx : 2 * n + 1 = n + n + 1 := by omega
  rw [hidx, fibonacciPoly_add_one]
  ring

private lemma fibHalfSub_succ_eq_one_add_mul {k : ℕ} (hk : 1 ≤ k) :
    fibHalfSub R (k + 1) = 1 + X ^ (2 ^ (k - 1)) * fibHalfSub R k := by
  rw [fibHalfSub_def, Nat.add_sub_cancel, Finset.sum_Ico_succ_top hk]
  have hk1 : 2 ^ k = 2 * 2 ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']
  have htop : 2 ^ k - 2 ^ (k - 1) = 2 ^ (k - 1) := by omega
  rw [htop, fibHalfSub_def, mul_add, mul_one, Finset.mul_sum]
  have hsum :
      ∑ j ∈ Finset.Ico 1 k, (X : R[X]) ^ (2 ^ k - 2 ^ (j - 1)) =
        ∑ j ∈ Finset.Ico 1 k,
          (X : R[X]) ^ (2 ^ (k - 1)) * (X : R[X]) ^ (2 ^ (k - 1) - 2 ^ (j - 1)) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Ico] at hj
    rw [← pow_add]
    congr 1
    have hle' : 2 ^ (j - 1) ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  rw [hsum]
  ring

end CommRing

/-- Over any field `K`, if `p ∈ K[X]` is irreducible and `m₀ > 0` is the least positive index with
`p ∣ F_{m₀}(X)` (its rank of apparition), then `p ∣ F_n(X)` if and only if `m₀ ∣ n`. -/
theorem fibonacciPoly_dvd_iff_dvd_of_irreducible {K : Type*} [Field K] {p : K[X]}
    (hp : Irreducible p) {m₀ : ℕ} (hm₀_pos : 0 < m₀) (hm₀ : p ∣ fibonacciPoly K m₀)
    (hmin : ∀ m, 0 < m → m < m₀ → ¬ p ∣ fibonacciPoly K m) (n : ℕ) :
    p ∣ fibonacciPoly K n ↔ m₀ ∣ n := by
  refine ⟨fun hn ↦ ?_, fun hdiv ↦ hm₀.trans (fibonacciPoly_dvd_of_dvd K hdiv)⟩
  rw [Nat.dvd_iff_mod_eq_zero]
  by_contra hr
  have hr_pos : 0 < n % m₀ := Nat.pos_of_ne_zero hr
  have hr_lt : n % m₀ < m₀ := Nat.mod_lt n hm₀_pos
  have hdiv_mod : m₀ * (n / m₀) + n % m₀ = n := Nat.div_add_mod n m₀
  cases hq : n / m₀ with
  | zero =>
    have hnr : n = n % m₀ := by simpa [hq] using hdiv_mod.symm
    exact hmin (n % m₀) hr_pos hr_lt (hnr ▸ hn)
  | succ k =>
    set M := m₀ * (k + 1)
    have hM_def : M = m₀ * (k + 1) := rfl
    have hM_pos : 0 < M := Nat.mul_pos hm₀_pos (Nat.succ_pos k)
    have hM_sub : (M - 1) + 1 = M := Nat.sub_add_cancel hM_pos
    rw [hq, ← hM_def, ← hM_sub] at hdiv_mod
    have hn_eq : (M - 1) + n % m₀ + 1 = n := by omega
    have hadd := fibonacciPoly_add_one K (M - 1) (n % m₀)
    rw [hn_eq, hM_sub] at hadd
    have hpM : p ∣ fibonacciPoly K M :=
      hm₀.trans (fibonacciPoly_dvd_fibonacciPoly_mul K m₀ (k + 1))
    have hprod : p ∣ fibonacciPoly K (M - 1) * fibonacciPoly K (n % m₀) := by
      have hsub_eq : fibonacciPoly K (M - 1) * fibonacciPoly K (n % m₀) =
          fibonacciPoly K n - fibonacciPoly K M * fibonacciPoly K (n % m₀ + 1) := by
        rw [hadd]
        ring
      rw [hsub_eq]
      exact dvd_sub hn (dvd_mul_of_dvd_left hpM _)
    rcases hp.prime.dvd_mul.mp hprod with hpM1 | hpr
    · have hcop : IsCoprime (fibonacciPoly K M) (fibonacciPoly K (M - 1)) := by
        simpa only [hM_sub] using isCoprime_fibonacciPoly_succ K (M - 1)
      exact hp.not_isUnit (hcop.isUnit_of_dvd' hpM hpM1)
    · exact hmin (n % m₀) hr_pos hr_lt hpr

/-! ### Characteristic-two Fibonacci polynomial identities -/

section CharTwo

variable (R : Type*) [CommRing R] [CharP R 2]

private lemma two_eq_zero_poly : (2 : R[X]) = 0 := by
  simpa only [map_ofNat, Nat.cast_ofNat, map_zero] using congrArg C (CharP.cast_eq_zero R 2)

private lemma add_self_eq_zero_poly (f : R[X]) : f + f = 0 := by
  rw [← two_mul, two_eq_zero_poly, zero_mul]

private lemma add_sq_charTwo (f g : R[X]) : (f + g) ^ 2 = f ^ 2 + g ^ 2 := by
  calc
    (f + g) ^ 2 = f ^ 2 + (2 : R[X]) * (f * g) + g ^ 2 := by ring
    _ = f ^ 2 + g ^ 2 := by rw [two_eq_zero_poly, zero_mul, add_zero]

private lemma sum_sq_charTwo {ι : Type*} (s : Finset ι) (f : ι → R[X]) :
    (∑ i ∈ s, f i) ^ 2 = ∑ i ∈ s, f i ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, add_sq_charTwo, ih, Finset.sum_insert ha]

/-- Over a commutative ring `R` of characteristic `2`, `F_{2 * n}(X) = X * F_n(X) ^ 2`. -/
theorem fibonacciPoly_two_mul_charTwo (n : ℕ) :
    fibonacciPoly R (2 * n) = X * fibonacciPoly R n ^ 2 := by
  cases n with
  | zero => simp
  | succ m =>
    have hidx : 2 * (m + 1) = m + (m + 1) + 1 := by omega
    rw [hidx, fibonacciPoly_add_one, fibonacciPoly_add_two]
    calc
      fibonacciPoly R (m + 1) * (X * fibonacciPoly R (m + 1) + fibonacciPoly R m) +
          fibonacciPoly R m * fibonacciPoly R (m + 1)
        = X * fibonacciPoly R (m + 1) ^ 2 +
            (fibonacciPoly R m * fibonacciPoly R (m + 1) +
              fibonacciPoly R m * fibonacciPoly R (m + 1)) := by ring
      _ = X * fibonacciPoly R (m + 1) ^ 2 := by
          rw [add_self_eq_zero_poly, add_zero]

/-- Over a commutative ring `R` of characteristic `2`, `F_{2 ^ k}(X) = X ^ (2 ^ k - 1)` for
every `k ≥ 1`. -/
theorem fibonacciPoly_two_pow_charTwo {k : ℕ} (hk : 1 ≤ k) :
    fibonacciPoly R (2 ^ k) = X ^ (2 ^ k - 1) := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [pow_one, fibonacciPoly_two]
    simp
  | succ k hk ih =>
    rw [pow_succ', fibonacciPoly_two_mul_charTwo, ih, ← pow_mul, ← pow_succ']
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hexp : (2 ^ k - 1) * 2 + 1 = 2 * 2 ^ k - 1 := by omega
    rw [hexp]

private lemma fibHalfSub_succ_eq_add_sq {k : ℕ} (hk : 1 ≤ k) :
    fibHalfSub R (k + 1) = X ^ (2 ^ k - 1) + fibHalfSub R k ^ 2 := by
  rw [fibHalfSub_def, Nat.add_sub_cancel]
  have hlt : 1 < k + 1 := by omega
  rw [Finset.sum_eq_sum_Ico_succ_bot hlt, Nat.sub_self, pow_zero]
  have hshift :
      ∑ j ∈ Finset.Ico 2 (k + 1), (X : R[X]) ^ (2 ^ k - 2 ^ (j - 1)) =
        ∑ i ∈ Finset.Ico 1 k, (X : R[X]) ^ (2 ^ k - 2 ^ i) := by
    refine Finset.sum_nbij' (fun j ↦ j - 1) (fun i ↦ i + 1) ?_ ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_Ico] at hj ⊢
      omega
    · intro i hi
      rw [Finset.mem_Ico] at hi ⊢
      omega
    · intro j hj
      rw [Finset.mem_Ico] at hj
      omega
    · intro i _
      omega
    · intro j _
      rfl
  rw [hshift]
  have hsq :
      ∑ i ∈ Finset.Ico 1 k, (X : R[X]) ^ (2 ^ k - 2 ^ i) =
        (∑ i ∈ Finset.Ico 1 k, (X : R[X]) ^ (2 ^ (k - 1) - 2 ^ (i - 1))) ^ 2 := by
    rw [sum_sq_charTwo]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Ico] at hi
    rw [← pow_mul]
    congr 1
    have hk1 : 2 ^ k = 2 * 2 ^ (k - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']
    have hi1 : 2 ^ i = 2 * 2 ^ (i - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hi.1, pow_succ']
    have hle : 2 ^ (i - 1) ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  rw [hsq, fibHalfSub_def, add_sq_charTwo, one_pow]
  ring

/-- Over a commutative ring `R` of characteristic `2`, `F_{2 ^ k - 1}(X) = fibHalfSub R k ^ 2`
for every `k ≥ 1`. -/
theorem fibonacciPoly_two_pow_sub_one_eq_sq {k : ℕ} (hk : 1 ≤ k) :
    fibonacciPoly R (2 ^ k - 1) = fibHalfSub R k ^ 2 := by
  induction k, hk using Nat.le_induction with
  | base =>
    simp
  | succ k hk ih =>
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hexp : 2 ^ (k + 1) - 1 = 2 * (2 ^ k - 1) + 1 := by
      rw [pow_succ']
      omega
    have hsucc : (2 ^ k - 1) + 1 = 2 ^ k := Nat.sub_add_cancel hpow
    rw [hexp, fibonacciPoly_two_mul_add_one, hsucc, ih,
      fibonacciPoly_two_pow_charTwo R hk, fibHalfSub_succ_eq_add_sq R hk, add_sq_charTwo, add_comm]

/-- Over a commutative ring `R` of characteristic `2`, `F_{2 ^ k + 1}(X) = fibHalfAdd R k ^ 2`
for every `k ≥ 1`. -/
theorem fibonacciPoly_two_pow_add_one_eq_sq {k : ℕ} (hk : 1 ≤ k) :
    fibonacciPoly R (2 ^ k + 1) = fibHalfAdd R k ^ 2 := by
  have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hexp : 2 ^ k + 1 = (2 ^ k - 1) + 2 := by omega
  have hsucc : (2 ^ k - 1) + 1 = 2 ^ k := Nat.sub_add_cancel hpow
  rw [hexp, fibonacciPoly_add_two, hsucc, fibonacciPoly_two_pow_charTwo R hk,
    fibonacciPoly_two_pow_sub_one_eq_sq R hk, fibHalfAdd_def, add_sq_charTwo]
  have hx : (X : R[X]) * X ^ (2 ^ k - 1) = (X ^ (2 ^ (k - 1))) ^ 2 := by
    rw [← pow_succ', ← pow_mul]
    congr 1
    conv_rhs => rw [mul_comm, ← pow_succ', Nat.sub_add_cancel hk]
    omega
  rw [hx]

/-- Telescoping identity `fibHalfAdd R k * fibHalfSub R k = X ^ (2 ^ k - 1) + 1` over a
commutative ring `R` of characteristic `2` for every `k ≥ 1`. -/
theorem fibHalfAdd_mul_fibHalfSub {k : ℕ} (hk : 1 ≤ k) :
    fibHalfAdd R k * fibHalfSub R k = X ^ (2 ^ k - 1) + 1 := by
  have h1 := fibHalfSub_succ_eq_add_sq R hk
  have h2 := fibHalfSub_succ_eq_one_add_mul R hk
  have heq : 1 + X ^ (2 ^ (k - 1)) * fibHalfSub R k = X ^ (2 ^ k - 1) + fibHalfSub R k ^ 2 :=
    h2.symm.trans h1
  rw [fibHalfAdd_def, add_mul, ← sq]
  calc
    X ^ (2 ^ (k - 1)) * fibHalfSub R k + fibHalfSub R k ^ 2
      = (1 + X ^ (2 ^ (k - 1)) * fibHalfSub R k) + (1 + fibHalfSub R k ^ 2) := by
          have hsub1 : (1 : R[X]) + X ^ (2 ^ (k - 1)) * fibHalfSub R k +
              (1 + fibHalfSub R k ^ 2) =
              X ^ (2 ^ (k - 1)) * fibHalfSub R k + fibHalfSub R k ^ 2 + (1 + 1) := by ring
          rw [hsub1, add_self_eq_zero_poly, add_zero]
    _ = (X ^ (2 ^ k - 1) + fibHalfSub R k ^ 2) + (1 + fibHalfSub R k ^ 2) := by rw [heq]
    _ = X ^ (2 ^ k - 1) + 1 + (fibHalfSub R k ^ 2 + fibHalfSub R k ^ 2) := by ring
    _ = X ^ (2 ^ k - 1) + 1 := by rw [add_self_eq_zero_poly, add_zero]

/-- Product identity `F_{2 ^ k + 1}(X) * F_{2 ^ k - 1}(X) = (X ^ (2 ^ k - 1) + 1) ^ 2` over a
commutative ring `R` of characteristic `2` for every `k ≥ 1`. -/
theorem fibonacciPoly_two_pow_add_mul_sub {k : ℕ} (hk : 1 ≤ k) :
    fibonacciPoly R (2 ^ k + 1) * fibonacciPoly R (2 ^ k - 1) = (X ^ (2 ^ k - 1) + 1) ^ 2 := by
  rw [fibonacciPoly_two_pow_add_one_eq_sq R hk, fibonacciPoly_two_pow_sub_one_eq_sq R hk,
    ← mul_pow, fibHalfAdd_mul_fibHalfSub R hk]

end CharTwo

/-! ### Finite-field $\mathbb{F}_2$ factorization, self-conjugacy, and non-coprimality -/

section GF2

/-- Over `ZMod 2`, `F_{2 ^ k + 1}(X) * F_{2 ^ k - 1}(X)` equals the square of the product of all
monic irreducible polynomials over `ZMod 2` other than `X` whose degree divides `k`. -/
theorem fibonacciPoly_two_pow_add_mul_sub_eq_prod_irreducibles {k : ℕ} (hk : 1 ≤ k) :
    fibonacciPoly (ZMod 2) (2 ^ k + 1) * fibonacciPoly (ZMod 2) (2 ^ k - 1) =
      (∏ d ∈ k.divisors,
        ∏ f ∈ (if d = 1 then (monicIrreduciblesFinset (ZMod 2) 1).erase X
          else monicIrreduciblesFinset (ZMod 2) d), f) ^ 2 := by
  rw [fibonacciPoly_two_pow_add_mul_sub (ZMod 2) hk]
  congr 1
  have hfac := X_pow_natCard_pow_sub_X_eq_prod (ZMod 2) hk
  have hcard : Nat.card (ZMod 2) = 2 := by simp
  rw [hcard] at hfac
  have h1mem : 1 ∈ k.divisors := Nat.one_mem_divisors.mpr (by omega)
  have hXmem : (X : (ZMod 2)[X]) ∈ monicIrreduciblesFinset (ZMod 2) 1 :=
    mem_monicIrreduciblesFinset.mpr ⟨monic_X, irreducible_X, natDegree_X⟩
  have hprod :
      (∏ d ∈ k.divisors, ∏ f ∈ monicIrreduciblesFinset (ZMod 2) d, f) =
        X * ∏ d ∈ k.divisors,
          ∏ f ∈ (if d = 1 then (monicIrreduciblesFinset (ZMod 2) 1).erase X
            else monicIrreduciblesFinset (ZMod 2) d), f := by
    rw [← Finset.mul_prod_erase k.divisors (fun d ↦ ∏ f ∈ monicIrreduciblesFinset (ZMod 2) d, f)
      h1mem]
    have hrhs :
        (∏ d ∈ k.divisors,
          ∏ f ∈ (if d = 1 then (monicIrreduciblesFinset (ZMod 2) 1).erase X
            else monicIrreduciblesFinset (ZMod 2) d), f) =
          (∏ f ∈ (monicIrreduciblesFinset (ZMod 2) 1).erase X, f) *
            ∏ d ∈ k.divisors.erase 1, ∏ f ∈ monicIrreduciblesFinset (ZMod 2) d, f := by
      rw [← Finset.mul_prod_erase k.divisors _ h1mem]
      split_ifs with h1
      · congr 1
        refine Finset.prod_congr rfl fun d hd ↦ ?_
        split_ifs with hd1
        · exact absurd hd1 (Finset.ne_of_mem_erase hd)
        · rfl
      · exact absurd rfl h1
    rw [hrhs, ← mul_assoc, Finset.mul_prod_erase (monicIrreduciblesFinset (ZMod 2) 1)
      (fun f ↦ f) hXmem]
  have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hlhs : (X : (ZMod 2)[X]) ^ 2 ^ k - X = X * (X ^ (2 ^ k - 1) + 1) := by
    have h2 : (X : (ZMod 2)[X]) ^ 2 ^ k = X * X ^ (2 ^ k - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hpow]
    rw [h2, sub_eq_add_neg, CharTwo.neg_eq, mul_add, mul_one]
  rw [hlhs, hprod] at hfac
  exact mul_left_cancel₀ X_ne_zero hfac

/-- A polynomial `p ∈ R[X]` is *self-conjugate* if `p.comp (X + 1) = p`. -/
def IsSelfConjugate {R : Type*} [Semiring R] (p : R[X]) : Prop :=
  p.comp (X + 1) = p

/-- Unfolding characterization of `IsSelfConjugate`. -/
theorem isSelfConjugate_def {R : Type*} [Semiring R] (p : R[X]) :
    IsSelfConjugate p ↔ p.comp (X + 1) = p :=
  Iff.rfl

/-- Simplification characterization of `IsSelfConjugate`. -/
@[simp, grind =]
theorem isSelfConjugate_iff {R : Type*} [Semiring R] (p : R[X]) :
    IsSelfConjugate p ↔ p.comp (X + 1) = p :=
  Iff.rfl

/-- Constant polynomials are self-conjugate. -/
theorem isSelfConjugate_C {R : Type*} [Semiring R] (c : R) :
    IsSelfConjugate (C c) := by
  simp

/-- The constant polynomial `1` is self-conjugate. -/
theorem isSelfConjugate_one {R : Type*} [Semiring R] :
    IsSelfConjugate (1 : R[X]) := by
  simp

/-- Sums of self-conjugate polynomials are self-conjugate. -/
theorem IsSelfConjugate.add {R : Type*} [Semiring R] {p q : R[X]}
    (hp : IsSelfConjugate p) (hq : IsSelfConjugate q) :
    IsSelfConjugate (p + q) := by
  rw [isSelfConjugate_iff, add_comp, hp, hq]

/-- Products of self-conjugate polynomials are self-conjugate. -/
theorem IsSelfConjugate.mul {R : Type*} [CommSemiring R] {p q : R[X]}
    (hp : IsSelfConjugate p) (hq : IsSelfConjugate q) :
    IsSelfConjugate (p * q) := by
  rw [isSelfConjugate_iff, mul_comp, hp, hq]

/-- Powers of self-conjugate polynomials are self-conjugate. -/
theorem IsSelfConjugate.pow {R : Type*} [CommSemiring R] {p : R[X]}
    (hp : IsSelfConjugate p) (n : ℕ) :
    IsSelfConjugate (p ^ n) := by
  rw [isSelfConjugate_iff, pow_comp, hp]

/-- Over a nontrivial commutative ring `R` of characteristic `2`, no polynomial of odd natural
degree is self-conjugate. -/
theorem not_isSelfConjugate_of_odd_natDegree_charTwo {R : Type*} [CommRing R] [CharP R 2]
    [Nontrivial R] {p : R[X]} (hp : Odd p.natDegree) :
    ¬ IsSelfConjugate p := by
  rw [isSelfConjugate_iff]
  intro hcomp
  obtain ⟨m, hm⟩ := hp
  set d := p.natDegree
  have hd_pos : 1 ≤ d := by omega
  have hd1 : d + 1 = (d - 1) + 1 + 1 := by omega
  have hcomp_sum : p.comp (X + 1) =
      ∑ i ∈ Finset.range (d + 1), C (p.coeff i) * (X + 1) ^ i := by
    rw [comp_eq_sum_left, sum_def]
    refine Finset.sum_subset (fun i hi ↦ ?_) (fun i _ hi ↦ ?_)
    · exact Finset.mem_range.mpr (Nat.lt_succ_of_le (le_natDegree_of_mem_supp i hi))
    · simp [notMem_support_iff.mp hi]
  have hsplit :
      (∑ i ∈ Finset.range (d + 1), C (p.coeff i) * (X + 1) ^ i) =
        (∑ i ∈ Finset.range (d - 1), C (p.coeff i) * (X + 1) ^ i) +
          C (p.coeff (d - 1)) * (X + 1) ^ (d - 1) +
          C (p.coeff d) * (X + 1) ^ d := by
    rw [hd1, Finset.sum_range_succ, Finset.sum_range_succ]
    have hsub1 : (d - 1) + 1 = d := by omega
    rw [hsub1]
  have hcoeff :=
    congrArg (fun f : R[X] ↦ f.coeff (d - 1)) (hcomp.symm.trans (hcomp_sum.trans hsplit))
  have hlow : (∑ i ∈ Finset.range (d - 1), C (p.coeff i) * (X + 1) ^ i).coeff (d - 1) = 0 := by
    rw [finsetSum_coeff]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    refine coeff_eq_zero_of_natDegree_lt ?_
    have hdeg_le : (C (p.coeff i) * (X + 1) ^ i).natDegree ≤ i := by
      calc
        (C (p.coeff i) * (X + 1) ^ i).natDegree
          ≤ (C (p.coeff i)).natDegree + ((X + 1) ^ i).natDegree := natDegree_mul_le
        _ = 0 + ((X + 1) ^ i).natDegree := by rw [natDegree_C]
        _ ≤ i := by
          rw [zero_add]
          calc
            ((X + 1) ^ i).natDegree ≤ i * (X + 1 : R[X]).natDegree := natDegree_pow_le
            _ = i * 1 := by simp
            _ = i := mul_one i
    omega
  have hmid : (C (p.coeff (d - 1)) * (X + 1) ^ (d - 1)).coeff (d - 1) = p.coeff (d - 1) := by
    rw [coeff_C_mul]
    have hX1 : (X + C (1 : R)).Monic := monic_X_add_C (1 : R)
    have hmon : ((X + C (1 : R)) ^ (d - 1)).Monic := hX1.pow (d - 1)
    have hdeg : ((X + C (1 : R)) ^ (d - 1)).natDegree = d - 1 := by
      rw [hX1.natDegree_pow, natDegree_X_add_C, mul_one]
    have hlead1 : ((X + C (1 : R)) ^ (d - 1)).coeff (d - 1) = (1 : R) := by
      calc
        ((X + C (1 : R)) ^ (d - 1)).coeff (d - 1)
          = ((X + C (1 : R)) ^ (d - 1)).coeff ((X + C (1 : R)) ^ (d - 1)).natDegree := by rw [hdeg]
        _ = (1 : R) := hmon.leadingCoeff
    have hC1 : (X + 1 : R[X]) = X + C 1 := by simp only [map_one]
    rw [hC1, hlead1, mul_one]
  have htop : (C (p.coeff d) * (X + 1) ^ d).coeff (d - 1) = p.coeff d := by
    rw [coeff_C_mul]
    have hexp : (X + 1 : R[X]) ^ d =
        ∑ j ∈ Finset.range (d + 1), C (d.choose j : R) * X ^ j := by
      rw [add_pow]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [one_pow, mul_one, mul_comm, C_eq_natCast]
    rw [hexp, finsetSum_coeff]
    simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single (d - 1)]
    · have hch : d.choose (d - 1) = d := by
        rw [← Nat.choose_symm (by omega : d - 1 ≤ d), Nat.sub_sub_self (by omega),
          Nat.choose_one_right]
      rw [ite_eq_left rfl, hch, hm]
      have h2 : (2 : R) = 0 := CharP.cast_eq_zero R 2
      have hcast : ((2 * m + 1 : ℕ) : R) = 1 := by
        push_cast
        rw [h2, zero_mul, zero_add]
      rw [hcast, mul_one]
    · intro j _ hne
      exact ite_eq_right hne.symm
    · intro hnot
      exfalso
      apply hnot
      rw [Finset.mem_range]
      omega
  rw [coeff_add, coeff_add, hlow, zero_add, hmid, htop] at hcoeff
  have hp0 : p ≠ 0 := by
    intro hzero
    have hd0 : d = 0 := by simp [d, hzero]
    omega
  have hlead0 : p.leadingCoeff = 0 := by
    rw [leadingCoeff]
    calc
      p.coeff d = p.coeff d + p.coeff (d - 1) - p.coeff (d - 1) := by ring
      _ = p.coeff (d - 1) - p.coeff (d - 1) := by rw [add_comm, ← hcoeff]
      _ = 0 := sub_self _
  exact hp0 (leadingCoeff_eq_zero.mp hlead0)

private lemma isCoprime_of_isUnit_gcd {E : Type*} [EuclideanDomain E] [DecidableEq E] {u v : E}
    (h : IsUnit (EuclideanDomain.gcd u v)) : IsCoprime u v := by
  obtain ⟨w, hw⟩ := h
  refine ⟨EuclideanDomain.gcdA u v * ↑w⁻¹, EuclideanDomain.gcdB u v * ↑w⁻¹, ?_⟩
  calc
    EuclideanDomain.gcdA u v * ↑w⁻¹ * u + EuclideanDomain.gcdB u v * ↑w⁻¹ * v
      = (u * EuclideanDomain.gcdA u v + v * EuclideanDomain.gcdB u v) * ↑w⁻¹ := by ring
    _ = EuclideanDomain.gcd u v * ↑w⁻¹ := by rw [← EuclideanDomain.gcd_eq_gcd_ab]
    _ = ↑w * ↑w⁻¹ := by rw [← hw]
    _ = 1 := Units.mul_inv w

private lemma isUnit_gcd_of_isCoprime {E : Type*} [EuclideanDomain E] [DecidableEq E] {u v : E}
    (h : IsCoprime u v) : IsUnit (EuclideanDomain.gcd u v) := by
  obtain ⟨a, b, hab⟩ := h
  refine isUnit_of_dvd_one ?_
  rw [← hab]
  exact dvd_add
    (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_left u v) a)
    (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_right u v) b)

private lemma isCoprime_of_dvd {R : Type*} [CommRing R] {u u' v v' : R}
    (h : IsCoprime u' v') (hu : u ∣ u') (hv : v ∣ v') : IsCoprime u v := by
  obtain ⟨a, b, hab⟩ := h
  obtain ⟨c, rfl⟩ := hu
  obtain ⟨d, rfl⟩ := hv
  exact ⟨a * c, b * d, by linear_combination hab⟩

private lemma not_isUnit_gcd_of_not_isCoprime_sq {K : Type*} [Field K] [DecidableEq K]
    {u v : K[X]} (h : ¬ IsCoprime (u.comp (X + 1)) v) :
    ¬ IsUnit (EuclideanDomain.gcd ((u ^ 2).comp (X + 1)) (v ^ 2)) := by
  intro hg
  obtain ⟨a, b, hab⟩ := isCoprime_of_isUnit_gcd hg
  rw [pow_comp] at hab
  exact h ⟨a * u.comp (X + 1), b * v, by linear_combination hab⟩

private lemma monic_and_natDegree_fibHalfSub {R : Type*} [CommRing R] [Nontrivial R]
    {k : ℕ} (hk : 1 ≤ k) :
    (fibHalfSub R k).Monic ∧ (fibHalfSub R k).natDegree = 2 ^ (k - 1) - 1 := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · simp
  · rw [fibHalfSub_def, Finset.sum_eq_sum_Ico_succ_bot hk2, Nat.sub_self, pow_zero]
    have hre :
        (1 : R[X]) +
          (X ^ (2 ^ (k - 1) - 1) +
            ∑ j ∈ Finset.Ico 2 k, X ^ (2 ^ (k - 1) - 2 ^ (j - 1))) =
          X ^ (2 ^ (k - 1) - 1) +
            (1 + ∑ j ∈ Finset.Ico 2 k, X ^ (2 ^ (k - 1) - 2 ^ (j - 1))) := by
      ring
    rw [hre]
    have hsub1 : k - 1 = (k - 2) + 1 := by omega
    have hk1 : 2 ^ (k - 1) = 2 * 2 ^ (k - 2) := by rw [hsub1, pow_succ']
    have h2 : 2 ≤ 2 ^ (k - 1) := by
      simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 1 ≤ k - 1)
    have hpos : 0 < 2 ^ (k - 1) - 1 := by omega
    have hnat1 : (1 : R[X]).natDegree < 2 ^ (k - 1) - 1 := by
      rw [natDegree_one]
      exact hpos
    have hnat2 :
        (∑ j ∈ Finset.Ico 2 k, (X : R[X]) ^ (2 ^ (k - 1) - 2 ^ (j - 1))).natDegree <
          2 ^ (k - 1) - 1 := by
      refine lt_of_le_of_lt (natDegree_sum_le _ _) ((Finset.sup_lt_iff hpos).2 fun j hj ↦ ?_)
      rw [Finset.mem_Ico] at hj
      dsimp only [Function.comp_apply]
      rw [natDegree_X_pow]
      have h2j : 2 ≤ 2 ^ (j - 1) := by
        simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 1 ≤ j - 1)
      have hle : 2 ^ (j - 1) ≤ 2 ^ (k - 1) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hnat_lt :
        ((1 : R[X]) + ∑ j ∈ Finset.Ico 2 k, X ^ (2 ^ (k - 1) - 2 ^ (j - 1))).natDegree <
          2 ^ (k - 1) - 1 :=
      lt_of_le_of_lt (natDegree_add_le _ _) (max_lt hnat1 hnat2)
    have hdeg_lt :
        ((1 : R[X]) +
          ∑ j ∈ Finset.Ico 2 k, X ^ (2 ^ (k - 1) - 2 ^ (j - 1))).degree <
          (X ^ (2 ^ (k - 1) - 1) : R[X]).degree := by
      rw [degree_X_pow]
      by_cases hp :
          (1 : R[X]) + ∑ j ∈ Finset.Ico 2 k, X ^ (2 ^ (k - 1) - 2 ^ (j - 1)) = 0
      · rw [hp, degree_zero]
        exact WithBot.bot_lt_coe _
      · exact (natDegree_lt_iff_degree_lt hp).mp hnat_lt
    have hmon : (X ^ (2 ^ (k - 1) - 1) : R[X]).Monic := monic_X_pow _
    refine ⟨hmon.add_of_left hdeg_lt, ?_⟩
    rw [natDegree_add_eq_left_of_degree_lt hdeg_lt, natDegree_X_pow]

/-- Over a nontrivial commutative ring `R`, `fibHalfSub R k` is monic for every `k ≥ 1`. -/
theorem monic_fibHalfSub {R : Type*} [CommRing R] [Nontrivial R] {k : ℕ} (hk : 1 ≤ k) :
    (fibHalfSub R k).Monic :=
  (monic_and_natDegree_fibHalfSub hk).1

/-- Over a nontrivial commutative ring `R`, `fibHalfSub R k` has natural degree `2 ^ (k - 1) - 1`
for every `k ≥ 1`. -/
theorem natDegree_fibHalfSub {R : Type*} [CommRing R] [Nontrivial R]
    {k : ℕ} (hk : 1 ≤ k) :
    (fibHalfSub R k).natDegree = 2 ^ (k - 1) - 1 :=
  (monic_and_natDegree_fibHalfSub hk).2

private lemma monic_and_natDegree_fibHalfAdd {R : Type*} [CommRing R] [Nontrivial R]
    {k : ℕ} (hk : 1 ≤ k) :
    (fibHalfAdd R k).Monic ∧ (fibHalfAdd R k).natDegree = 2 ^ (k - 1) := by
  rw [fibHalfAdd_def]
  have hsub_deg : (fibHalfSub R k).natDegree = 2 ^ (k - 1) - 1 :=
    natDegree_fibHalfSub hk
  have hpow : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow
  have hlt : (fibHalfSub R k).natDegree < (X ^ (2 ^ (k - 1)) : R[X]).natDegree := by
    rw [hsub_deg, natDegree_X_pow]
    omega
  have hmon : (X ^ (2 ^ (k - 1)) : R[X]).Monic := monic_X_pow _
  refine ⟨hmon.add_of_left (degree_lt_degree hlt), ?_⟩
  rw [natDegree_add_eq_left_of_natDegree_lt hlt, natDegree_X_pow]

/-- Over a nontrivial commutative ring `R`, `fibHalfAdd R k` is monic for every `k ≥ 1`. -/
theorem monic_fibHalfAdd {R : Type*} [CommRing R] [Nontrivial R] {k : ℕ} (hk : 1 ≤ k) :
    (fibHalfAdd R k).Monic :=
  (monic_and_natDegree_fibHalfAdd hk).1

/-- Over a nontrivial commutative ring `R`, `fibHalfAdd R k` has natural degree `2 ^ (k - 1)` for
every `k ≥ 1`. -/
theorem natDegree_fibHalfAdd {R : Type*} [CommRing R] [Nontrivial R]
    {k : ℕ} (hk : 1 ≤ k) :
    (fibHalfAdd R k).natDegree = 2 ^ (k - 1) :=
  (monic_and_natDegree_fibHalfAdd hk).2

private lemma monic_comp_X_add_one {R : Type*} [CommRing R] [Nontrivial R] {p : R[X]}
    (hp : p.Monic) : (p.comp (X + 1)).Monic := by
  have hX1 : (X + C (1 : R)).Monic := monic_X_add_C (1 : R)
  have hdeg : (X + C (1 : R)).natDegree ≠ 0 := by simp
  simpa only [map_one] using hp.comp hX1 hdeg

private lemma natDegree_comp_X_add_one {R : Type*} [CommRing R] [IsDomain R] (p : R[X]) :
    (p.comp (X + 1)).natDegree = p.natDegree := by
  rw [natDegree_comp]
  have hdeg : (X + 1 : R[X]).natDegree = 1 := by
    simpa only [map_one] using natDegree_X_add_C (1 : R)
  rw [hdeg, mul_one]

private lemma eq_of_monic_dvd_of_natDegree_eq {R : Type*} [CommRing R] [IsDomain R]
    {p q : R[X]} (hp : p.Monic) (hq : q.Monic) (hdeg : p.natDegree = q.natDegree)
    (hdvd : p ∣ q) : p = q := by
  obtain ⟨c, rfl⟩ := hdvd
  have hc_mon : c.Monic := by
    have hlead : (p * c).leadingCoeff = p.leadingCoeff * c.leadingCoeff := by
      rw [leadingCoeff_mul]
    rw [hq.leadingCoeff, hp.leadingCoeff, one_mul] at hlead
    exact hlead.symm
  have hc_deg : c.natDegree = 0 := by
    have hmul_deg : (p * c).natDegree = p.natDegree + c.natDegree :=
      hp.natDegree_mul hc_mon
    omega
  have hc1 : c = 1 := by
    rw [eq_C_of_natDegree_eq_zero hc_deg, ← hc_deg, ← leadingCoeff, hc_mon.leadingCoeff, map_one]
  rw [hc1, mul_one]

/-- Over a commutative ring `R` of characteristic `2`, composition with `X + 1` is an
involution on `R[X]`. -/
theorem comp_X_add_one_involutive {R : Type*} [CommRing R] [CharP R 2] (p : R[X]) :
    (p.comp (X + 1)).comp (X + 1) = p := by
  rw [comp_assoc]
  have hX : (X + 1 : R[X]).comp (X + 1) = X := by
    rw [add_comp, X_comp, one_comp, add_assoc, add_self_eq_zero_poly, add_zero]
  rw [hX, comp_X]

private lemma X_pow_two_pow_add_X_comp {R : Type*} [CommRing R] [CharP R 2] (k : ℕ) :
    ((X : R[X]) ^ 2 ^ k + X).comp (X + 1) = X ^ 2 ^ k + X := by
  have hpow : ∀ m : ℕ, (X + 1 : R[X]) ^ 2 ^ m = X ^ 2 ^ m + 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', mul_comm, pow_mul, ih, add_sq_charTwo, one_pow, ← pow_mul, mul_comm,
        ← pow_succ']
  rw [add_comp, pow_comp, X_comp, hpow k]
  calc
    X ^ 2 ^ k + 1 + (X + 1) = X ^ 2 ^ k + X + (1 + 1) := by ring
    _ = X ^ 2 ^ k + X := by rw [add_self_eq_zero_poly, add_zero]

private lemma eval_zero_fibHalfSub (R : Type*) [CommRing R] {k : ℕ} (hk : 1 ≤ k) :
    (fibHalfSub R k).eval 0 = 1 := by
  rw [fibHalfSub_def, eval_add, eval_one, eval_finsetSum]
  have hzero : ∑ j ∈ Finset.Ico 1 k, ((X : R[X]) ^ (2 ^ (k - 1) - 2 ^ (j - 1))).eval 0 = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_Ico] at hj
    rw [eval_pow, eval_X]
    have hlt : 2 ^ (j - 1) < 2 ^ (k - 1) :=
      Nat.pow_lt_pow_right (by decide) (by omega)
    exact zero_pow (by omega)
  rw [hzero, add_zero]

private lemma eval_one_fibHalfSub (R : Type*) [CommRing R] {k : ℕ} (hk : 1 ≤ k) :
    (fibHalfSub R k).eval 1 = (k : R) := by
  rw [fibHalfSub_def, eval_add, eval_one, eval_finsetSum]
  have hone : ∑ j ∈ Finset.Ico 1 k, ((X : R[X]) ^ (2 ^ (k - 1) - 2 ^ (j - 1))).eval 1 =
      ((k - 1 : ℕ) : R) := by
    simp
  rw [hone, ← Nat.cast_one, ← Nat.cast_add, Nat.add_sub_cancel' hk]

private lemma eval_zero_fibHalfAdd (R : Type*) [CommRing R] {k : ℕ} (hk : 1 ≤ k) :
    (fibHalfAdd R k).eval 0 = 1 := by
  have hne : 2 ^ (k - 1) ≠ 0 := Nat.ne_of_gt Nat.one_le_two_pow
  rw [fibHalfAdd_def, eval_add, eval_pow, eval_X, zero_pow hne, zero_add,
    eval_zero_fibHalfSub R hk]

private lemma eval_one_fibHalfAdd (R : Type*) [CommRing R] {k : ℕ} (hk : 1 ≤ k) :
    (fibHalfAdd R k).eval 1 = (1 + k : R) := by
  rw [fibHalfAdd_def, eval_add, eval_pow, eval_X, one_pow, eval_one_fibHalfSub R hk]

private lemma X_add_one_dvd_of_eval_one_eq_zero {R : Type*} [CommRing R] [CharP R 2]
    {p : R[X]} (hp : p.eval 1 = 0) : X + 1 ∣ p := by
  have hdvd : X - C (1 : R) ∣ p := dvd_iff_isRoot.mpr hp
  have hsub : X - C (1 : R) = X + 1 := by
    rw [map_one, sub_eq_add_neg, CharTwo.neg_eq]
  rwa [hsub] at hdvd

private lemma golden_relation_charTwo {R : Type*} [CommRing R] [CharP R 2]
    {k : ℕ} (hk : 1 ≤ k) :
    (X + 1) * (fibHalfAdd R k).comp (X + 1) * (fibHalfSub R k).comp (X + 1) =
      X * fibHalfAdd R k * fibHalfSub R k := by
  have hprod := fibHalfAdd_mul_fibHalfSub R hk
  have hXprod : X * (fibHalfAdd R k * fibHalfSub R k) = X ^ 2 ^ k + X := by
    rw [hprod, mul_add, mul_one, ← pow_succ', Nat.sub_add_cancel Nat.one_le_two_pow]
  have hcomp := congrArg (fun f : R[X] ↦ f.comp (X + 1)) hXprod
  rw [mul_comp, mul_comp, X_comp, X_pow_two_pow_add_X_comp, ← mul_assoc] at hcomp
  rw [hcomp, ← hXprod]
  ring

private lemma coeff_fibHalfSub_lt {R : Type*} [CommRing R] {k m : ℕ}
    (hk : 2 ≤ k) (hm : 1 ≤ m) (hmk : m < 2 ^ (k - 2)) :
    (fibHalfSub R k).coeff m = 0 := by
  rw [fibHalfSub_def, coeff_add, coeff_one]
  split_ifs with h0
  · exact absurd h0 (by omega)
  · rw [zero_add, finsetSum_coeff]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_Ico] at hj
    rw [coeff_X_pow]
    split_ifs with heq
    · have hle : 2 ^ (j - 1) ≤ 2 ^ (k - 2) := Nat.pow_le_pow_right (by decide) (by omega)
      have hsub1 : k - 1 = (k - 2) + 1 := by omega
      have hk1 : 2 ^ (k - 1) = 2 * 2 ^ (k - 2) := by rw [hsub1, pow_succ']
      omega
    · rfl

private lemma choose_two_eq_charTwo {R : Type*} [CommRing R] [CharP R 2] :
    (∀ m : ℕ, ((4 * m + 3).choose 2 : R) = 1) ∧
    (∀ m : ℕ, ((4 * m + 2).choose 2 : R) = 1) ∧
    (∀ m : ℕ, ((4 * m).choose 2 : R) = 0) := by
  have h2 : (2 : R) = 0 := CharP.cast_eq_zero R 2
  have h3 : (3 : R) = 1 := by
    calc
      (3 : R) = 2 + 1 := by norm_num
      _ = 1 := by rw [h2, zero_add]
  have h4 : (4 : R) = 0 := by
    calc
      (4 : R) = 2 * 2 := by norm_num
      _ = 0 := by rw [h2, zero_mul]
  refine ⟨fun m ↦ ?_, fun m ↦ ?_, fun m ↦ ?_⟩
  · rw [Nat.choose_two_right, show 4 * m + 3 - 1 = 4 * m + 2 by omega]
    have hdiv : (4 * m + 3) * (4 * m + 2) / 2 = (4 * m + 3) * (2 * m + 1) := by
      have heq : (4 * m + 3) * (4 * m + 2) = (4 * m + 3) * (2 * m + 1) * 2 := by ring
      rw [heq, Nat.mul_div_cancel _ two_pos]
    rw [hdiv]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, h2, h3, h4]
    ring
  · rw [Nat.choose_two_right, show 4 * m + 2 - 1 = 4 * m + 1 by omega]
    have hdiv : (4 * m + 2) * (4 * m + 1) / 2 = (2 * m + 1) * (4 * m + 1) := by
      have heq : (4 * m + 2) * (4 * m + 1) = (2 * m + 1) * (4 * m + 1) * 2 := by ring
      rw [heq, Nat.mul_div_cancel _ two_pos]
    rw [hdiv]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, h2, h4]
    ring
  · rw [Nat.choose_two_right]
    have hdiv : (4 * m) * (4 * m - 1) / 2 = 2 * (m * (4 * m - 1)) := by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp
      · have heq : (4 * m) * (4 * m - 1) = 2 * (m * (4 * m - 1)) * 2 := by
          zify [hm]
          ring
        rw [heq, Nat.mul_div_cancel _ two_pos]
    rw [hdiv]
    push_cast
    rw [h2, zero_mul]

private lemma finsetSum_comp {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι)
    (f : ι → R[X]) (q : R[X]) : (∑ i ∈ s, f i).comp q = ∑ i ∈ s, (f i).comp q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, add_comp, ih, Finset.sum_insert ha]

private lemma coeff_X_pow_comp_X_add_one (R : Type*) [CommRing R] (e m : ℕ) (hm : m ≤ e) :
    (((X : R[X]) ^ e).comp (X + 1)).coeff m = (e.choose m : R) := by
  rw [pow_comp, X_comp, add_pow, finsetSum_coeff]
  simp only [one_pow, mul_one]
  rw [Finset.sum_eq_single m]
  · rw [mul_comm, coeff_natCast_mul, coeff_X_pow, ite_eq_left rfl, mul_one]
  · intro i _ hne
    rw [mul_comm, coeff_natCast_mul, coeff_X_pow, ite_eq_right hne.symm, mul_zero]
  · intro hnot
    exfalso
    exact hnot (Finset.mem_range.mpr (by omega))

private lemma coeff_fibHalfSub_comp_one {R : Type*} [CommRing R] [CharP R 2]
    {k : ℕ} (hk : 3 ≤ k) :
    ((fibHalfSub R k).comp (X + 1)).coeff 1 = 1 := by
  rw [fibHalfSub_def, add_comp, one_comp, coeff_add, coeff_one, ite_eq_right (by decide),
    zero_add, finsetSum_comp, finsetSum_coeff]
  have h1mem : 1 ∈ Finset.Ico 1 k := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
  rw [← Finset.add_sum_erase _ _ h1mem]
  have h2 : (2 : R) = 0 := CharP.cast_eq_zero R 2
  have hpos : 2 ≤ 2 ^ (k - 1) := by
    simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 1 ≤ k - 1)
  have hsub1 : k - 1 = (k - 2) + 1 := by omega
  have hk1 : 2 ^ (k - 1) = 2 * 2 ^ (k - 2) := by rw [hsub1, pow_succ']
  have hterm1 : (((X : R[X]) ^ (2 ^ (k - 1) - 2 ^ (1 - 1))).comp (X + 1)).coeff 1 = 1 := by
    rw [coeff_X_pow_comp_X_add_one R _ 1 (by omega), Nat.choose_one_right]
    have hpos2 : 1 ≤ 2 ^ (k - 2) := Nat.one_le_two_pow
    have hexp : 2 ^ (k - 1) - 2 ^ (1 - 1) = 2 * (2 ^ (k - 2) - 1) + 1 := by omega
    rw [hexp]
    push_cast
    rw [h2, zero_mul, zero_add]
  have hrest :
      ∑ j ∈ (Finset.Ico 1 k).erase 1,
        (((X : R[X]) ^ (2 ^ (k - 1) - 2 ^ (j - 1))).comp (X + 1)).coeff 1 = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    obtain ⟨hne1, hj_mem⟩ := Finset.mem_erase.mp hj
    rw [Finset.mem_Ico] at hj_mem
    have hj_sub : j - 1 = (j - 2) + 1 := by omega
    have hj1 : 2 ^ (j - 1) = 2 * 2 ^ (j - 2) := by rw [hj_sub, pow_succ']
    have hlt : 2 ^ (j - 2) < 2 ^ (k - 2) := Nat.pow_lt_pow_right (by decide) (by omega)
    have hge1 : 1 ≤ 2 ^ (k - 1) - 2 ^ (j - 1) := by omega
    rw [coeff_X_pow_comp_X_add_one R _ 1 hge1, Nat.choose_one_right]
    have hexp : 2 ^ (k - 1) - 2 ^ (j - 1) = 2 * (2 ^ (k - 2) - 2 ^ (j - 2)) := by omega
    rw [hexp, Nat.cast_mul, Nat.cast_ofNat, h2, zero_mul]
  rw [hterm1, hrest, add_zero]

private lemma coeff_fibHalfSub_comp_two {R : Type*} [CommRing R] [CharP R 2]
    {k : ℕ} (hk : 4 ≤ k) :
    ((fibHalfSub R k).comp (X + 1)).coeff 2 = 0 := by
  rw [fibHalfSub_def, add_comp, one_comp, coeff_add, coeff_one, ite_eq_right (by decide),
    zero_add, finsetSum_comp, finsetSum_coeff]
  have h1mem : 1 ∈ Finset.Ico 1 k := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
  have h2mem : 2 ∈ (Finset.Ico 1 k).erase 1 :=
    Finset.mem_erase.mpr ⟨by decide, Finset.mem_Ico.mpr ⟨by decide, by omega⟩⟩
  rw [← Finset.add_sum_erase _ _ h1mem, ← Finset.add_sum_erase _ _ h2mem]
  have hsub2 : k - 1 = (k - 3) + 2 := by omega
  have hk2 : 2 ^ (k - 1) = 4 * 2 ^ (k - 3) := by
    rw [hsub2, pow_add]
    ring
  have hpos3 : 1 ≤ 2 ^ (k - 3) := Nat.one_le_two_pow
  obtain ⟨hc3, hc2, hc0⟩ := choose_two_eq_charTwo (R := R)
  have ht1 : (((X : R[X]) ^ (2 ^ (k - 1) - 2 ^ (1 - 1))).comp (X + 1)).coeff 2 = 1 := by
    have hexp : 2 ^ (k - 1) - 2 ^ (1 - 1) = 4 * (2 ^ (k - 3) - 1) + 3 := by omega
    rw [coeff_X_pow_comp_X_add_one R _ 2 (by omega), hexp, hc3]
  have ht2 : (((X : R[X]) ^ (2 ^ (k - 1) - 2 ^ (2 - 1))).comp (X + 1)).coeff 2 = 1 := by
    have hexp : 2 ^ (k - 1) - 2 ^ (2 - 1) = 4 * (2 ^ (k - 3) - 1) + 2 := by omega
    rw [coeff_X_pow_comp_X_add_one R _ 2 (by omega), hexp, hc2]
  have hrest :
      ∑ j ∈ ((Finset.Ico 1 k).erase 1).erase 2,
        (((X : R[X]) ^ (2 ^ (k - 1) - 2 ^ (j - 1))).comp (X + 1)).coeff 2 = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    obtain ⟨hne2, hj1⟩ := Finset.mem_erase.mp hj
    obtain ⟨hne1, hj_mem⟩ := Finset.mem_erase.mp hj1
    rw [Finset.mem_Ico] at hj_mem
    have hjsub2 : j - 1 = (j - 3) + 2 := by omega
    have hj2 : 2 ^ (j - 1) = 4 * 2 ^ (j - 3) := by
      rw [hjsub2, pow_add]
      ring
    have hle : 2 ^ (j - 3) ≤ 2 ^ (k - 3) := Nat.pow_le_pow_right (by decide) (by omega)
    have hexp : 2 ^ (k - 1) - 2 ^ (j - 1) = 4 * (2 ^ (k - 3) - 2 ^ (j - 3)) := by omega
    have hle' : 2 ^ (j - 1) ≤ 2 ^ (k - 2) := Nat.pow_le_pow_right (by decide) (by omega)
    have hksub1 : k - 1 = (k - 2) + 1 := by omega
    have hk1 : 2 ^ (k - 1) = 2 * 2 ^ (k - 2) := by rw [hksub1, pow_succ']
    have h4 : 4 ≤ 2 ^ (k - 2) := by
      simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 2 ≤ k - 2)
    have hge2 : 2 ≤ 2 ^ (k - 1) - 2 ^ (j - 1) := by omega
    rw [coeff_X_pow_comp_X_add_one R _ 2 hge2, hexp, hc0]
  have h11 : (1 : R) + 1 = 0 := by
    simpa only [one_add_one_eq_two, Nat.cast_ofNat] using CharP.cast_eq_zero R 2
  rw [ht1, ht2, hrest, add_zero, h11]

private lemma false_of_mul_comp_eq_X_pow_sub_one {k : ℕ} (hk : 4 ≤ k)
    (heq : (X + 1) * fibHalfSub (ZMod 2) k * (fibHalfSub (ZMod 2) k).comp (X + 1) =
      X ^ (2 ^ k - 1) + 1) : False := by
  set A := fibHalfSub (ZMod 2) k
  set A' := A.comp (X + 1)
  have h2 : 2 < 2 ^ (k - 2) := by
    have h4 : 4 ≤ 2 ^ (k - 2) := by
      simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 2 ≤ k - 2)
    omega
  have ha0 : A.coeff 0 = 1 := by
    rw [coeff_zero_eq_eval_zero]
    exact eval_zero_fibHalfSub (ZMod 2) (by omega : 1 ≤ k)
  have ha1 : A.coeff 1 = 0 := coeff_fibHalfSub_lt (by omega : 2 ≤ k) le_rfl (by omega)
  have ha2 : A.coeff 2 = 0 := coeff_fibHalfSub_lt (by omega : 2 ≤ k) (by decide) h2
  have ha'1 : A'.coeff 1 = 1 := coeff_fibHalfSub_comp_one (by omega : 3 ≤ k)
  have ha'2 : A'.coeff 2 = 0 := coeff_fibHalfSub_comp_two hk
  have hc := congrArg (fun f : (ZMod 2)[X] ↦ f.coeff 2) heq
  have hlhs : ((X + 1) * A * A').coeff 2 = 1 := by
    have hassoc : (X + 1) * A * A' = X * (A * A') + A * A' := by ring
    rw [hassoc, coeff_add, coeff_X_mul]
    have h1 : (A * A').coeff 1 = 1 := by
      rw [coeff_mul, Finset.Nat.sum_antidiagonal_succ]
      simp [ha0, ha1, ha'1]
    have h2' : (A * A').coeff 2 = 0 := by
      rw [coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ]
      simp [ha0, ha1, ha2, ha'1, ha'2]
    rw [h1, h2', add_zero]
  have hrhs : ((X : (ZMod 2)[X]) ^ (2 ^ k - 1) + 1).coeff 2 = 0 := by
    have h16 : 16 ≤ 2 ^ k := by
      simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hk
    rw [coeff_add, coeff_X_pow, ite_eq_right (by omega), coeff_one, ite_eq_right (by decide),
      add_zero]
  rw [hlhs, hrhs] at hc
  exact one_ne_zero hc

private lemma odd_case_relation {k : ℕ} (hk : 1 ≤ k) (hodd : Odd k) :
    ∃ C : (ZMod 2)[X],
      C.Monic ∧
      C.natDegree = 2 ^ (k - 1) - 1 ∧
      fibHalfAdd (ZMod 2) k = C * (X + 1) ∧
      (fibHalfAdd (ZMod 2) k).comp (X + 1) = C.comp (X + 1) * X ∧
      (fibHalfSub (ZMod 2) k).comp (X + 1) * C.comp (X + 1) = fibHalfSub (ZMod 2) k * C := by
  set A := fibHalfSub (ZMod 2) k
  set B := fibHalfAdd (ZMod 2) k
  have hB1 : B.eval 1 = 0 := by
    rw [eval_one_fibHalfAdd (ZMod 2) hk]
    obtain ⟨m, rfl⟩ := hodd
    have h2 : (2 : ZMod 2) = 0 := rfl
    push_cast
    rw [h2, zero_mul, zero_add]
    rfl
  obtain ⟨C, hC⟩ := X_add_one_dvd_of_eval_one_eq_zero hB1
  have hBC : B = C * (X + 1) := by rw [hC, mul_comm]
  have hX1_mon : (X + 1 : (ZMod 2)[X]).Monic := by
    simpa only [map_one] using monic_X_add_C (1 : ZMod 2)
  have hB_mon : B.Monic := monic_fibHalfAdd hk
  have hC_mon : C.Monic := by
    have hlead : B.leadingCoeff = C.leadingCoeff * (X + 1 : (ZMod 2)[X]).leadingCoeff := by
      rw [hBC, leadingCoeff_mul]
    rw [hB_mon.leadingCoeff, hX1_mon.leadingCoeff, mul_one] at hlead
    exact hlead.symm
  have hC_deg : C.natDegree = 2 ^ (k - 1) - 1 := by
    have hdeg : B.natDegree = C.natDegree + (X + 1 : (ZMod 2)[X]).natDegree := by
      rw [hBC]
      exact hC_mon.natDegree_mul hX1_mon
    have hX1_deg : (X + 1 : (ZMod 2)[X]).natDegree = 1 := by
      simpa only [map_one] using natDegree_X_add_C (1 : ZMod 2)
    rw [natDegree_fibHalfAdd hk, hX1_deg] at hdeg
    omega
  have hB_comp : B.comp (X + 1) = C.comp (X + 1) * X := by
    rw [hBC, mul_comp]
    have hX : (X + 1 : (ZMod 2)[X]).comp (X + 1) = X := by
      rw [add_comp, X_comp, one_comp, add_assoc, add_self_eq_zero_poly, add_zero]
    rw [hX]
  have hgold := golden_relation_charTwo (R := ZMod 2) hk
  change (X + 1) * B.comp (X + 1) * A.comp (X + 1) = X * B * A at hgold
  rw [hB_comp, hBC] at hgold
  have hcancel : X * (X + 1) * (A.comp (X + 1) * C.comp (X + 1)) = X * (X + 1) * (A * C) := by
    calc
      X * (X + 1) * (A.comp (X + 1) * C.comp (X + 1))
        = (X + 1) * (C.comp (X + 1) * X) * A.comp (X + 1) := by ring
      _ = X * (C * (X + 1)) * A := hgold
      _ = X * (X + 1) * (A * C) := by ring
  have hXX1 : (X : (ZMod 2)[X]) * (X + 1) ≠ 0 :=
    mul_ne_zero X_ne_zero hX1_mon.ne_zero
  exact ⟨C, hC_mon, hC_deg, hBC, hB_comp, mul_left_cancel₀ hXX1 hcancel⟩

private lemma even_case_relation {k : ℕ} (hk : 2 ≤ k) (heven : Even k) :
    ∃ D : (ZMod 2)[X],
      D.Monic ∧
      D.natDegree = 2 ^ (k - 1) - 2 ∧
      fibHalfSub (ZMod 2) k = D * (X + 1) ∧
      (fibHalfSub (ZMod 2) k).comp (X + 1) = D.comp (X + 1) * X ∧
      D.comp (X + 1) * (fibHalfAdd (ZMod 2) k).comp (X + 1) = D * fibHalfAdd (ZMod 2) k := by
  have hk1 : 1 ≤ k := by omega
  set A := fibHalfSub (ZMod 2) k
  set B := fibHalfAdd (ZMod 2) k
  have hA1 : A.eval 1 = 0 := by
    rw [eval_one_fibHalfSub (ZMod 2) hk1]
    obtain ⟨m, rfl⟩ := heven
    push_cast
    exact CharTwo.add_self_eq_zero (m : ZMod 2)
  obtain ⟨D, hD⟩ := X_add_one_dvd_of_eval_one_eq_zero hA1
  have hAD : A = D * (X + 1) := by rw [hD, mul_comm]
  have hX1_mon : (X + 1 : (ZMod 2)[X]).Monic := by
    simpa only [map_one] using monic_X_add_C (1 : ZMod 2)
  have hA_mon : A.Monic := monic_fibHalfSub hk1
  have hD_mon : D.Monic := by
    have hlead : A.leadingCoeff = D.leadingCoeff * (X + 1 : (ZMod 2)[X]).leadingCoeff := by
      rw [hAD, leadingCoeff_mul]
    rw [hA_mon.leadingCoeff, hX1_mon.leadingCoeff, mul_one] at hlead
    exact hlead.symm
  have hD_deg : D.natDegree = 2 ^ (k - 1) - 2 := by
    have hdeg : A.natDegree = D.natDegree + (X + 1 : (ZMod 2)[X]).natDegree := by
      rw [hAD]
      exact hD_mon.natDegree_mul hX1_mon
    have hX1_deg : (X + 1 : (ZMod 2)[X]).natDegree = 1 := by
      simpa only [map_one] using natDegree_X_add_C (1 : ZMod 2)
    rw [natDegree_fibHalfSub hk1, hX1_deg] at hdeg
    omega
  have hA_comp : A.comp (X + 1) = D.comp (X + 1) * X := by
    rw [hAD, mul_comp]
    have hX : (X + 1 : (ZMod 2)[X]).comp (X + 1) = X := by
      rw [add_comp, X_comp, one_comp, add_assoc, add_self_eq_zero_poly, add_zero]
    rw [hX]
  have hgold := golden_relation_charTwo (R := ZMod 2) hk1
  change (X + 1) * B.comp (X + 1) * A.comp (X + 1) = X * B * A at hgold
  rw [hA_comp, hAD] at hgold
  have hcancel : X * (X + 1) * (D.comp (X + 1) * B.comp (X + 1)) = X * (X + 1) * (D * B) := by
    calc
      X * (X + 1) * (D.comp (X + 1) * B.comp (X + 1))
        = (X + 1) * B.comp (X + 1) * (D.comp (X + 1) * X) := by ring
      _ = X * B * (D * (X + 1)) := hgold
      _ = X * (X + 1) * (D * B) := by ring
  have hXX1 : (X : (ZMod 2)[X]) * (X + 1) ≠ 0 :=
    mul_ne_zero X_ne_zero hX1_mon.ne_zero
  exact ⟨D, hD_mon, hD_deg, hAD, hA_comp, mul_left_cancel₀ hXX1 hcancel⟩

private lemma not_isCoprime_fibHalfAdd_even {k : ℕ} (hk : 2 ≤ k) (heven : Even k) :
    ¬ IsCoprime ((fibHalfAdd (ZMod 2) k).comp (X + 1)) (fibHalfAdd (ZMod 2) k) := by
  have hk1 : 1 ≤ k := by omega
  obtain ⟨D, hD_mon, hD_deg, _, _, hrel⟩ := even_case_relation hk heven
  set B := fibHalfAdd (ZMod 2) k
  intro hcop
  have hdvd : B ∣ D.comp (X + 1) :=
    hcop.symm.dvd_of_dvd_mul_right ⟨D, by rw [hrel, mul_comm]⟩
  have hD'_mon : (D.comp (X + 1)).Monic := monic_comp_X_add_one hD_mon
  have hle : B.natDegree ≤ (D.comp (X + 1)).natDegree :=
    natDegree_le_of_dvd hdvd hD'_mon.ne_zero
  rw [natDegree_fibHalfAdd hk1, natDegree_comp_X_add_one, hD_deg] at hle
  have hpow : 2 ≤ 2 ^ (k - 1) := by
    simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 1 ≤ k - 1)
  omega

/-- Over `ZMod 2`, for every `k ≥ 4`, `gcd (F_{2 ^ k - 1}(X + 1)) (F_{2 ^ k - 1}(X))` is not a
unit. -/
theorem not_isUnit_gcd_fibonacciPoly_two_pow_sub_one {k : ℕ} (hk : 4 ≤ k) :
    ¬ IsUnit (EuclideanDomain.gcd
      ((fibonacciPoly (ZMod 2) (2 ^ k - 1)).comp (X + 1))
      (fibonacciPoly (ZMod 2) (2 ^ k - 1))) := by
  have hk1 : 1 ≤ k := by omega
  rw [fibonacciPoly_two_pow_sub_one_eq_sq (ZMod 2) hk1]
  refine not_isUnit_gcd_of_not_isCoprime_sq ?_
  set A := fibHalfSub (ZMod 2) k
  set B := fibHalfAdd (ZMod 2) k
  intro hcop
  rcases Nat.even_or_odd k with heven | hodd
  · obtain ⟨D, hD_mon, hD_deg, hAD, hA_comp, hrel⟩ :=
      even_case_relation (by omega : 2 ≤ k) heven
    have hD_dvd : D ∣ A := ⟨X + 1, hAD⟩
    have hD'_dvd : D.comp (X + 1) ∣ A.comp (X + 1) := ⟨X, hA_comp⟩
    have hcopD : IsCoprime (D.comp (X + 1)) D := isCoprime_of_dvd hcop hD'_dvd hD_dvd
    have hDB' : D ∣ B.comp (X + 1) :=
      hcopD.symm.dvd_of_dvd_mul_left ⟨B, by rw [hrel]⟩
    obtain ⟨Q, hQ⟩ := hDB'
    have hB_mon : B.Monic := monic_fibHalfAdd hk1
    have hB'_mon : (B.comp (X + 1)).Monic := monic_comp_X_add_one hB_mon
    have hQ_mon : Q.Monic := by
      have hlead : (B.comp (X + 1)).leadingCoeff = D.leadingCoeff * Q.leadingCoeff := by
        rw [hQ, leadingCoeff_mul]
      rw [hB'_mon.leadingCoeff, hD_mon.leadingCoeff, one_mul] at hlead
      exact hlead.symm
    have hQ_deg : Q.natDegree = 2 := by
      have hdeg : (B.comp (X + 1)).natDegree = D.natDegree + Q.natDegree := by
        rw [hQ]
        exact hD_mon.natDegree_mul hQ_mon
      rw [natDegree_comp_X_add_one, natDegree_fibHalfAdd hk1, hD_deg] at hdeg
      have hpow : 4 ≤ 2 ^ (k - 1) := by
        simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 2 ≤ k - 1)
      omega
    have hD0 : D.eval 0 = 1 := by
      have h0 := congrArg (eval 0) hAD
      rw [eval_zero_fibHalfSub (ZMod 2) hk1, eval_mul, eval_add, eval_X, eval_one, zero_add,
        mul_one] at h0
      exact h0.symm
    have hQ0 : Q.eval 0 = 1 := by
      have h0 := congrArg (eval 0) hQ
      have hB'0 : (B.comp (X + 1)).eval 0 = 1 := by
        rw [eval_comp, eval_add, eval_X, eval_one, zero_add, eval_one_fibHalfAdd (ZMod 2) hk1]
        obtain ⟨m, rfl⟩ := heven
        push_cast
        rw [CharTwo.add_self_eq_zero (m : ZMod 2), add_zero]
      rw [hB'0, eval_mul, hD0, one_mul] at h0
      exact h0.symm
    have hQ1 : Q.eval 1 = 1 := by
      have h1 := congrArg (eval 1) hQ
      have hB'1 : (B.comp (X + 1)).eval 1 = 1 := by
        rw [eval_comp, eval_add, eval_X, eval_one, show (1 + 1 : ZMod 2) = 0 from rfl,
          eval_zero_fibHalfAdd (ZMod 2) hk1]
      rw [hB'1, eval_mul] at h1
      by_contra hne
      have hq0 : Q.eval 1 = 0 := by
        rcases hq : Q.eval 1 with ⟨_ | _ | n, hn⟩
        · rfl
        · exact absurd hq hne
        · exact absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hn)) (Nat.not_lt_zero n)
      rw [hq0, mul_zero] at h1
      exact one_ne_zero h1
    have hQ_eq : Q = X ^ 2 + X + 1 := by
      have hdecomp := as_sum_range_C_mul_X_pow' Q (Nat.lt_succ_of_le (le_of_eq hQ_deg))
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hdecomp
      have hc2 : Q.coeff 2 = 1 := by
        calc
          Q.coeff 2 = Q.coeff Q.natDegree := by rw [hQ_deg]
          _ = 1 := hQ_mon.leadingCoeff
      have hc0 : Q.coeff 0 = 1 := by
        rw [coeff_zero_eq_eval_zero]
        exact hQ0
      have hc1 : Q.coeff 1 = 1 := by
        have he1 := congrArg (eval 1) hdecomp
        simp only [eval_add, eval_C, eval_mul, eval_pow, eval_X, one_pow, mul_one] at he1
        rw [hQ1, hc0, hc2] at he1
        have h11 : (1 + 1 : ZMod 2) = 0 := rfl
        calc
          Q.coeff 1 = Q.coeff 1 + 0 := (add_zero _).symm
          _ = Q.coeff 1 + (1 + 1) := by rw [h11]
          _ = 1 + Q.coeff 1 + 1 := by ring
          _ = 1 := he1.symm
      rw [hc0, hc1, hc2] at hdecomp
      rw [hdecomp]
      simp only [map_one, one_mul, pow_zero, pow_one]
      ring
    have hB_eq : B = (X ^ 2 + X + 1) * D.comp (X + 1) := by
      have hcomp := congrArg (fun f : (ZMod 2)[X] ↦ f.comp (X + 1)) hQ
      rw [comp_X_add_one_involutive, mul_comp, hQ_eq] at hcomp
      have hcyc : ((X : (ZMod 2)[X]) ^ 2 + X + 1).comp (X + 1) = X ^ 2 + X + 1 := by
        rw [add_comp, add_comp, pow_comp, X_comp, one_comp, add_sq_charTwo, one_pow]
        have h2 : (2 : (ZMod 2)[X]) = 0 := two_eq_zero_poly (ZMod 2)
        calc
          X ^ 2 + 1 + (X + 1) + 1 = X ^ 2 + X + 1 + 2 * 1 := by ring
          _ = X ^ 2 + X + 1 := by rw [h2, zero_mul, add_zero]
      rw [hcyc, mul_comm] at hcomp
      exact hcomp
    have hprod := fibHalfAdd_mul_fibHalfSub (ZMod 2) hk1
    have hprod' : B * A = X ^ (2 ^ k - 1) + 1 := hprod
    rw [hB_eq, show A = D * (X + 1) from hAD] at hprod'
    have h2 : (2 : (ZMod 2)[X]) = 0 := two_eq_zero_poly (ZMod 2)
    set D' := D.comp (X + 1)
    have heq : (X ^ 3 + 1) * (D * D') = X ^ (2 ^ k - 1) + 1 := by
      calc
        (X ^ 3 + 1) * (D * D')
          = ((X ^ 2 + X + 1) * D') * (D * (X + 1)) -
              2 * (X ^ 2 + X) * D * D' := by ring
        _ = X ^ (2 ^ k - 1) + 1 := by rw [hprod', h2]; simp
    have hc := congrArg (fun f : (ZMod 2)[X] ↦ f.coeff 1) heq
    have hd0 : D.coeff 0 = 1 := by
      rw [coeff_zero_eq_eval_zero]
      exact hD0
    have hd1 : D.coeff 1 = 1 := by
      have h1 := congrArg (fun f : (ZMod 2)[X] ↦ f.coeff 1) hAD
      have ha1 : A.coeff 1 = 0 :=
        coeff_fibHalfSub_lt (by omega : 2 ≤ k) le_rfl (by
          have h4 : 4 ≤ 2 ^ (k - 2) := by
            simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 2 ≤ k - 2)
          omega)
      have hmul : (D * (X + 1)).coeff 1 = D.coeff 0 + D.coeff 1 := by
        rw [mul_comm D (X + 1), add_mul, one_mul, coeff_add, coeff_X_mul]
      rw [show (fibHalfSub (ZMod 2) k).coeff 1 = 0 from ha1, hmul, hd0] at h1
      calc
        D.coeff 1 = 0 + D.coeff 1 := (zero_add _).symm
        _ = (1 + 1) + D.coeff 1 := by
          have h11 : (1 + 1 : ZMod 2) = 0 := rfl
          rw [h11]
        _ = (1 + D.coeff 1) + 1 := by ring
        _ = 0 + 1 := by rw [← h1]
        _ = 1 := zero_add 1
    have hd'0 : D'.coeff 0 = 1 := by
      have h1 := congrArg (fun f : (ZMod 2)[X] ↦ f.coeff 1) hA_comp
      rw [coeff_fibHalfSub_comp_one (by omega : 3 ≤ k), mul_comm, coeff_X_mul] at h1
      exact h1.symm
    have hd'1 : D'.coeff 1 = 0 := by
      have h2' := congrArg (fun f : (ZMod 2)[X] ↦ f.coeff 2) hA_comp
      rw [coeff_fibHalfSub_comp_two hk, mul_comm, coeff_X_mul] at h2'
      exact h2'.symm
    have hlhs : ((X ^ 3 + 1) * (D * D')).coeff 1 = 1 := by
      have hre : (X ^ 3 + 1) * (D * D') = X ^ 3 * (D * D') + D * D' := by ring
      rw [hre, coeff_add, coeff_X_pow_mul']
      split_ifs with hle
      · exact absurd hle (by decide)
      · rw [zero_add, coeff_mul, Finset.Nat.sum_antidiagonal_succ]
        simp [hd0, hd1, hd'0, hd'1]
    have hrhs : ((X : (ZMod 2)[X]) ^ (2 ^ k - 1) + 1).coeff 1 = 0 := by
      have h16 : 16 ≤ 2 ^ k := by
        simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hk
      rw [coeff_add, coeff_X_pow, ite_eq_right (by omega), coeff_one, ite_eq_right (by decide),
        add_zero]
    rw [hlhs, hrhs] at hc
    exact one_ne_zero hc
  · obtain ⟨C, hC_mon, hC_deg, hBC, _, hrel⟩ := odd_case_relation hk1 hodd
    have hAdvd : A ∣ C.comp (X + 1) :=
      hcop.symm.dvd_of_dvd_mul_left ⟨C, by rw [hrel, mul_comm]⟩
    have hC'_mon : (C.comp (X + 1)).Monic := monic_comp_X_add_one hC_mon
    have hAC' : A = C.comp (X + 1) := by
      refine eq_of_monic_dvd_of_natDegree_eq (monic_fibHalfSub hk1) hC'_mon ?_ hAdvd
      rw [natDegree_fibHalfSub hk1, natDegree_comp_X_add_one, hC_deg]
    have hCA' : C = A.comp (X + 1) := by
      have hcomp := congrArg (fun f : (ZMod 2)[X] ↦ f.comp (X + 1)) hAC'
      rw [comp_X_add_one_involutive] at hcomp
      exact hcomp.symm
    have hprod := fibHalfAdd_mul_fibHalfSub (ZMod 2) hk1
    rw [hBC, hCA'] at hprod
    exact false_of_mul_comp_eq_X_pow_sub_one hk (by rw [← hprod]; ring)

/-- Over `ZMod 2`, `gcd (F_5(X + 1)) (F_5(X))` is not a unit (the `k = 2` case of
`2 ^ k + 1 = 5`). -/
theorem not_isUnit_gcd_fibonacciPoly_five :
    ¬ IsUnit (EuclideanDomain.gcd
      ((fibonacciPoly (ZMod 2) 5).comp (X + 1))
      (fibonacciPoly (ZMod 2) 5)) := by
  have h5 : (5 : ℕ) = 2 ^ 2 + 1 := by decide
  rw [h5, fibonacciPoly_two_pow_add_one_eq_sq (ZMod 2) (by decide : 1 ≤ 2)]
  exact not_isUnit_gcd_of_not_isCoprime_sq
    (not_isCoprime_fibHalfAdd_even (by decide : 2 ≤ 2) ⟨1, rfl⟩)

/-- Over `ZMod 2`, for every `k ≥ 4`, `gcd (F_{2 ^ k + 1}(X + 1)) (F_{2 ^ k + 1}(X))` is not a
unit. -/
theorem not_isUnit_gcd_fibonacciPoly_two_pow_add_one {k : ℕ} (hk : 4 ≤ k) :
    ¬ IsUnit (EuclideanDomain.gcd
      ((fibonacciPoly (ZMod 2) (2 ^ k + 1)).comp (X + 1))
      (fibonacciPoly (ZMod 2) (2 ^ k + 1))) := by
  have hk1 : 1 ≤ k := by omega
  rw [fibonacciPoly_two_pow_add_one_eq_sq (ZMod 2) hk1]
  refine not_isUnit_gcd_of_not_isCoprime_sq ?_
  rcases Nat.even_or_odd k with heven | hodd
  · exact not_isCoprime_fibHalfAdd_even (by omega : 2 ≤ k) heven
  · set A := fibHalfSub (ZMod 2) k
    set B := fibHalfAdd (ZMod 2) k
    intro hcop
    obtain ⟨C, hC_mon, hC_deg, hBC, hB_comp, hrel⟩ := odd_case_relation hk1 hodd
    have hC_dvd : C ∣ B := ⟨X + 1, hBC⟩
    have hC'_dvd : C.comp (X + 1) ∣ B.comp (X + 1) := ⟨X, hB_comp⟩
    have hcopC : IsCoprime (C.comp (X + 1)) C := isCoprime_of_dvd hcop hC'_dvd hC_dvd
    have hCA' : C ∣ A.comp (X + 1) :=
      hcopC.symm.dvd_of_dvd_mul_right ⟨A, by rw [hrel, mul_comm]⟩
    have hA'_mon : (A.comp (X + 1)).Monic := monic_comp_X_add_one (monic_fibHalfSub hk1)
    have hCA'_eq : C = A.comp (X + 1) := by
      refine eq_of_monic_dvd_of_natDegree_eq hC_mon hA'_mon ?_ hCA'
      rw [hC_deg, natDegree_comp_X_add_one, natDegree_fibHalfSub hk1]
    have hprod := fibHalfAdd_mul_fibHalfSub (ZMod 2) hk1
    rw [hBC, hCA'_eq] at hprod
    exact false_of_mul_comp_eq_X_pow_sub_one hk (by rw [← hprod]; ring)

/-- Over `ZMod 2`, for every odd `k ≥ 3`, `gcd (F_{2 ^ k - 1}(X + 1)) (F_{2 ^ k + 1}(X))` is not
a unit. -/
theorem not_isUnit_gcd_fibonacciPoly_two_pow_sub_one_add_one {k : ℕ} (hk : 3 ≤ k)
    (hodd : Odd k) :
    ¬ IsUnit (EuclideanDomain.gcd
      ((fibonacciPoly (ZMod 2) (2 ^ k - 1)).comp (X + 1))
      (fibonacciPoly (ZMod 2) (2 ^ k + 1))) := by
  have hk1 : 1 ≤ k := by omega
  rw [fibonacciPoly_two_pow_sub_one_eq_sq (ZMod 2) hk1,
    fibonacciPoly_two_pow_add_one_eq_sq (ZMod 2) hk1]
  refine not_isUnit_gcd_of_not_isCoprime_sq ?_
  set A := fibHalfSub (ZMod 2) k
  set B := fibHalfAdd (ZMod 2) k
  intro hcop
  obtain ⟨C, _, _, hBC, _, hrel⟩ := odd_case_relation hk1 hodd
  have hC_dvd : C ∣ B := ⟨X + 1, hBC⟩
  have hcopAC : IsCoprime (A.comp (X + 1)) C := isCoprime_of_dvd hcop dvd_rfl hC_dvd
  have hA'dvd : A.comp (X + 1) ∣ A :=
    hcopAC.dvd_of_dvd_mul_right ⟨C.comp (X + 1), hrel.symm⟩
  have hA_mon : A.Monic := monic_fibHalfSub hk1
  have hA'_mon : (A.comp (X + 1)).Monic := monic_comp_X_add_one hA_mon
  have hself : IsSelfConjugate A := by
    rw [isSelfConjugate_iff]
    refine eq_of_monic_dvd_of_natDegree_eq hA'_mon hA_mon ?_ hA'dvd
    rw [natDegree_comp_X_add_one]
  have hdeg_odd : Odd A.natDegree := by
    rw [natDegree_fibHalfSub hk1]
    have hk2 : 1 ≤ k - 1 := by omega
    have heven : Even (2 ^ (k - 1)) := by
      rw [← Nat.sub_add_cancel hk2, pow_succ']
      exact even_two_mul _
    obtain ⟨m, hm⟩ := heven
    have hm1 : 1 ≤ m := by
      have hpow : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow
      omega
    refine ⟨m - 1, ?_⟩
    omega
  exact not_isSelfConjugate_of_odd_natDegree_charTwo hdeg_odd hself

/-! ### Concrete benchmark witnesses over $\mathbb{F}_2$ -/

/-- Positive self-conjugacy witness: `X ^ 2 + X + 1 ∈ (ZMod 2)[X]` is invariant under
`X ↦ X + 1`. -/
example : IsSelfConjugate (X ^ 2 + X + 1 : (ZMod 2)[X]) := by
  rw [isSelfConjugate_iff, add_comp, add_comp, pow_comp, X_comp, one_comp, add_sq_charTwo,
    one_pow]
  have h2 : (2 : (ZMod 2)[X]) = 0 := two_eq_zero_poly (ZMod 2)
  calc
    X ^ 2 + 1 + (X + 1) + 1 = X ^ 2 + X + 1 + 2 * 1 := by ring
    _ = X ^ 2 + X + 1 := by rw [h2, zero_mul, add_zero]

/-- Negative self-conjugacy witness: `F_7(X) ∈ (ZMod 2)[X]` has degree `6` (even), yet is not
self-conjugate since `F_7(X) = (X ^ 3 + X ^ 2 + 1) ^ 2` while
`F_7(X + 1) = (X ^ 3 + X + 1) ^ 2`. -/
example : ¬ IsSelfConjugate (fibonacciPoly (ZMod 2) 7) := by
  have h7 : (7 : ℕ) = 2 ^ 3 - 1 := by decide
  rw [h7, fibonacciPoly_two_pow_sub_one_eq_sq (ZMod 2) (by decide : 1 ≤ 3), isSelfConjugate_iff]
  intro h
  have hc := congrArg (fun f : (ZMod 2)[X] ↦ f.coeff 2) h
  have hsub : fibHalfSub (ZMod 2) 3 = X ^ 3 + X ^ 2 + 1 := by
    rw [fibHalfSub_def]
    have hIco : Finset.Ico 1 3 = {1, 2} := by decide
    rw [hIco, Finset.sum_insert (by decide), Finset.sum_singleton]
    ring
  rw [hsub] at hc
  have h2 : (2 : (ZMod 2)[X]) = 0 := two_eq_zero_poly (ZMod 2)
  have hlhs : (((X ^ 3 + X ^ 2 + 1 : (ZMod 2)[X]) ^ 2).comp (X + 1)).coeff 2 = 1 := by
    rw [pow_comp, add_comp, add_comp, pow_comp, pow_comp, X_comp, one_comp]
    have hlin : (X + 1 : (ZMod 2)[X]) ^ 3 + (X + 1) ^ 2 + 1 = X ^ 3 + X + 1 := by
      calc
        (X + 1 : (ZMod 2)[X]) ^ 3 + (X + 1) ^ 2 + 1
          = X ^ 3 + X + 1 + 2 * (2 * X ^ 2 + 2 * X + 1) := by ring
        _ = X ^ 3 + X + 1 := by rw [h2, zero_mul, add_zero]
    have hexp : (X ^ 3 + X + 1 : (ZMod 2)[X]) ^ 2 = X ^ 6 + X ^ 2 + 1 := by
      calc
        (X ^ 3 + X + 1 : (ZMod 2)[X]) ^ 2
          = X ^ 6 + X ^ 2 + 1 + 2 * (X ^ 4 + X ^ 3 + X) := by ring
        _ = X ^ 6 + X ^ 2 + 1 := by rw [h2, zero_mul, add_zero]
    rw [hlin, hexp, coeff_add, coeff_add, coeff_X_pow, coeff_X_pow, coeff_one]
    decide
  have hrhs : ((X ^ 3 + X ^ 2 + 1 : (ZMod 2)[X]) ^ 2).coeff 2 = 0 := by
    have hexp : (X ^ 3 + X ^ 2 + 1 : (ZMod 2)[X]) ^ 2 = X ^ 6 + X ^ 4 + 1 := by
      calc
        (X ^ 3 + X ^ 2 + 1 : (ZMod 2)[X]) ^ 2
          = X ^ 6 + X ^ 4 + 1 + 2 * (X ^ 5 + X ^ 3 + X ^ 2) := by ring
        _ = X ^ 6 + X ^ 4 + 1 := by rw [h2, zero_mul, add_zero]
    rw [hexp, coeff_add, coeff_add, coeff_X_pow, coeff_X_pow, coeff_one]
    decide
  rw [hlhs, hrhs] at hc
  exact one_ne_zero hc

/-- Sharpness witness for `not_isUnit_gcd_fibonacciPoly_two_pow_sub_one`: at `k = 3`
(`2 ^ 3 - 1 = 7`), `F_7(X + 1)` and `F_7(X)` are coprime over `ZMod 2`. -/
example :
    IsUnit (EuclideanDomain.gcd
      ((fibonacciPoly (ZMod 2) (2 ^ 3 - 1)).comp (X + 1))
      (fibonacciPoly (ZMod 2) (2 ^ 3 - 1))) := by
  have hsub : fibHalfSub (ZMod 2) 3 = X ^ 3 + X ^ 2 + 1 := by
    rw [fibHalfSub_def]
    have hIco : Finset.Ico 1 3 = {1, 2} := by decide
    rw [hIco, Finset.sum_insert (by decide), Finset.sum_singleton]
    ring
  have h2 : (2 : (ZMod 2)[X]) = 0 := two_eq_zero_poly (ZMod 2)
  have hcomp : (fibHalfSub (ZMod 2) 3).comp (X + 1) = X ^ 3 + X + 1 := by
    rw [hsub, add_comp, add_comp, pow_comp, pow_comp, X_comp, one_comp]
    calc
      (X + 1 : (ZMod 2)[X]) ^ 3 + (X + 1) ^ 2 + 1
        = X ^ 3 + X + 1 + 2 * (2 * X ^ 2 + 2 * X + 1) := by ring
      _ = X ^ 3 + X + 1 := by rw [h2, zero_mul, add_zero]
  have hcop : IsCoprime (X ^ 3 + X + 1 : (ZMod 2)[X]) (X ^ 3 + X ^ 2 + 1) := by
    refine ⟨X, X + 1, ?_⟩
    calc
      X * (X ^ 3 + X + 1) + (X + 1) * (X ^ 3 + X ^ 2 + 1)
        = 1 + 2 * (X ^ 4 + X ^ 3 + X ^ 2 + X) := by ring
      _ = 1 := by rw [h2, zero_mul, add_zero]
  rw [fibonacciPoly_two_pow_sub_one_eq_sq (ZMod 2) (by decide : 1 ≤ 3), pow_comp, hcomp, hsub]
  exact isUnit_gcd_of_isCoprime (hcop.pow_left.pow_right)

/-- Non-unit gcd witness at `k = 3` (odd): `gcd (F_7(X + 1)) (F_9(X))` is not a unit over
`ZMod 2`. -/
example :
    ¬ IsUnit (EuclideanDomain.gcd
      ((fibonacciPoly (ZMod 2) (2 ^ 3 - 1)).comp (X + 1))
      (fibonacciPoly (ZMod 2) (2 ^ 3 + 1))) :=
  not_isUnit_gcd_fibonacciPoly_two_pow_sub_one_add_one (by decide : 3 ≤ 3) ⟨1, rfl⟩

end GF2

end Polynomial
