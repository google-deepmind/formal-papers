module

public import PaperLib.Combinatorics.Polymatroid.Monotonicity
public import PaperLib.Algebra.Polynomial.LefschetzPolynomial
public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.Data.Fintype.Pi

import PaperLib.RingTheory.HabiroRing.QMultinomial

/-!
# Integer-Lower-Index Gaussian $q$-Binomials, $q$-Chu–Vandermonde, and Binary-Word Inversions

This module develops foundational algebraic and combinatorial infrastructure for characteristic-free
Gaussian $q$-binomial coefficients (`QAnalogue.qBinom`, `QAnalogue.polyQBinom`):

- **Integer-lower-index Gaussian $q$-binomials** (`QAnalogue.qBinomInt`,
  `QAnalogue.polyQBinomInt`): truncation to zero on negative lower indices $k < 0$, boundary and
  homomorphism evaluations, global $q$-Pascal recurrences valid for all $n \in \mathbb{N}$ and
  $k \in \mathbb{Z}$, and unconditional complement symmetry $\binom{n}{n - k}_q = \binom{n}{k}_q$.
- **Coefficient nonnegativity and palindromicity**: nonnegativity of all integer coefficients of
  $\binom{n}{k}_X \in \mathbb{Z}[X]$, palindromicity (`PaperLib.Polynomial.IsPalindromicAt`) of
  $\binom{n}{k}_X \in R[X]$ at formal degree $k(n - k)$ over any semiring $R$ whenever $k \le n$,
  and the explicit rank-$4$ central evaluation $\binom{4}{2}_X = 1 + X + 2 X^2 + X^3 + X^4$.
- **Characteristic-free $q$-Chu–Vandermonde convolution**: both full-range and support-trimmed
  interval forms of $\binom{m + n}{r}_q = \sum_j \binom{m}{r - j}_q \binom{n}{j}_q q^{j(m + j - r)}$
  and the symmetric diagonal square expansion $\binom{b + c}{b}_q = \sum_{k = 0}^b \binom{b}{k}_q
  \binom{c}{k}_q q^{k^2}$.
- **Binary-word inversion model and upper-index monotonicity**: finite type `QAnalogue.BitWord n k`
  of binary words in $\{0, 1\}^n$ with $k$ zeros, inversion set `QAnalogue.BitWord.invSet` and
  inversion statistic `QAnalogue.BitWord.invCount`, the generating-function identity
  $\sum_{w \in \mathcal{W}_{n, k}} q^{\mathrm{inv}(w)} = \binom{n}{k}_q$, the inversion-preserving
  trailing-ones embedding `QAnalogue.BitWord.appendOnesEmb`, and coefficientwise upper-index
  monotonicity $\binom{i}{m}_X \le_{\mathrm{coeff}} \binom{i + k}{m}_X$.

## Main declarations

- `QAnalogue.qBinomInt`, `QAnalogue.polyQBinomInt`: integer-lower-index Gaussian $q$-binomial
  coefficients over a semiring and their universal polynomial specializations.
- `QAnalogue.qBinomInt_succ_left`, `QAnalogue.qBinomInt_succ_left'`,
  `QAnalogue.qBinomInt_sub_self`, `QAnalogue.polyQBinomInt_sub_self`: global $q$-Pascal recurrences
  and unconditional reflection symmetry.
- `QAnalogue.polyQBinom_coeff_nonneg`, `QAnalogue.coeff_polyQBinomInt_nonneg`,
  `QAnalogue.isPalindromicAt_polyQBinom`, `QAnalogue.polyQBinom_four_two_eq`: coefficient
  nonnegativity, formal-degree palindromicity, and explicit quartic evaluation.
- `QAnalogue.qBinom_add_Icc`, `QAnalogue.qBinom_add_range`, `QAnalogue.polyQBinom_add`,
  `QAnalogue.polyQBinom_add_range`, `QAnalogue.qBinom_add_self_left`,
  `QAnalogue.polyQBinom_add_self_left`: characteristic-free $q$-Chu–Vandermonde convolution and
  diagonal square identity.
- `QAnalogue.BitWord`, `QAnalogue.BitWord.invSet`, `QAnalogue.BitWord.invCount`,
  `QAnalogue.BitWord.sum_pow_invCount_eq_qBinom`, `QAnalogue.BitWord.appendOnesEmb`,
  `QAnalogue.BitWord.invCount_appendOnesEmb`, `QAnalogue.polyQBinom_coeffLe_add_left`,
  `QAnalogue.polyQBinomInt_coeffLe_add_left`: binary-word inversion model, trailing-ones embedding,
  and coefficientwise upper-index monotonicity.

## References

* Tewodros Amdeberhan, David Callan, *Gaussian inequality*, arXiv:2304.03395 (2023) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators Polynomial

namespace QAnalogue

/-! ### 1. Integer-Lower-Index Gaussian $q$-Binomial Coefficients -/

section QBinomIntSemiring

variable {A B : Type*} [Semiring A] [Semiring B]

/-- The integer-lower-index Gaussian $q$-binomial coefficient $\binom{n}{k}_q \in A$ for
$n \in \mathbb{N}$ and $k \in \mathbb{Z}$, equal to `QAnalogue.qBinom q n k.toNat` when $0 \le k$
and `0` when $k < 0$. -/
def qBinomInt (q : A) (n : ℕ) (k : ℤ) : A :=
  if 0 ≤ k then qBinom q n k.toNat else 0

/-- Definitional unfolding of `QAnalogue.qBinomInt`. -/
lemma qBinomInt_def (q : A) (n : ℕ) (k : ℤ) :
    qBinomInt q n k = if 0 ≤ k then qBinom q n k.toNat else 0 := rfl

/-- On natural-number lower indices, `QAnalogue.qBinomInt` agrees with `QAnalogue.qBinom`. -/
@[simp, grind =] lemma qBinomInt_natCast (q : A) (n k : ℕ) :
    qBinomInt q n (k : ℤ) = qBinom q n k := by
  simp [qBinomInt_def]

/-- Vanishing of `QAnalogue.qBinomInt` on negative lower indices $k < 0$. -/
lemma qBinomInt_of_neg (q : A) (n : ℕ) {k : ℤ} (hk : k < 0) :
    qBinomInt q n k = 0 := by
  rw [qBinomInt_def]
  split_ifs with h
  · omega
  · rfl

/-- Right-zero boundary evaluation $\binom{n}{0}_q = 1$ for `QAnalogue.qBinomInt`. -/
@[simp, grind =] lemma qBinomInt_zero_right (q : A) (n : ℕ) :
    qBinomInt q n 0 = 1 := by
  simp [qBinomInt_def]

/-- Vanishing of `QAnalogue.qBinomInt` when the lower index exceeds $n$. -/
lemma qBinomInt_eq_zero_of_gt (q : A) {n : ℕ} {k : ℤ} (hk : (n : ℤ) < k) :
    qBinomInt q n k = 0 := by
  rw [qBinomInt_def]
  split_ifs with h0
  · exact qBinom_eq_zero_of_lt q (by omega)
  · rfl

/-- Every ring homomorphism between semirings preserves `QAnalogue.qBinomInt`. -/
lemma map_qBinomInt (f : A →+* B) (q : A) (n : ℕ) (k : ℤ) :
    f (qBinomInt q n k) = qBinomInt (f q) n k := by
  rw [qBinomInt_def, qBinomInt_def]
  split_ifs <;> simp [map_qBinom]

/-- Specialization of `QAnalogue.qBinomInt` at $q = 1$ in a semiring `A`. -/
@[simp, grind =] lemma qBinomInt_one_left (n : ℕ) (k : ℤ) :
    qBinomInt (1 : A) n k = if 0 ≤ k then (Nat.choose n k.toNat : A) else 0 := by
  rw [qBinomInt_def]
  split_ifs <;> simp [qBinom_one_left]

/-- Primary global $q$-Pascal recurrence
$\binom{n + 1}{k}_q = q^{\max(k, 0)} \binom{n}{k}_q + \binom{n}{k - 1}_q$ valid unconditionally
for all $n \in \mathbb{N}$ and $k \in \mathbb{Z}$ in any semiring `A`. -/
theorem qBinomInt_succ_left (q : A) (n : ℕ) (k : ℤ) :
    qBinomInt q (n + 1) k = q ^ k.toNat * qBinomInt q n k + qBinomInt q n (k - 1) := by
  rcases lt_trichotomy k 0 with hneg | rfl | hpos
  · rw [qBinomInt_of_neg q (n + 1) hneg, qBinomInt_of_neg q n hneg,
      qBinomInt_of_neg q n (by omega : k - 1 < 0), mul_zero, add_zero]
  · simp [qBinomInt_of_neg q n (by omega : (-1 : ℤ) < 0)]
  · obtain ⟨r, rfl⟩ : ∃ r : ℕ, k = ((r + 1 : ℕ) : ℤ) := ⟨(k - 1).toNat, by omega⟩
    have hsub : ((r + 1 : ℕ) : ℤ) - 1 = (r : ℤ) := by omega
    have htoNat : ((r + 1 : ℕ) : ℤ).toNat = r + 1 := rfl
    rw [hsub, htoNat, qBinomInt_natCast, qBinomInt_natCast, qBinomInt_natCast, qBinom_succ_succ]

/-- Dual global $q$-Pascal recurrence
$\binom{n + 1}{k}_q = \binom{n}{k}_q + q^{\max(n + 1 - k, 0)} \binom{n}{k - 1}_q$ valid
unconditionally for all $n \in \mathbb{N}$ and $k \in \mathbb{Z}$ in any semiring `A`. -/
theorem qBinomInt_succ_left' (q : A) (n : ℕ) (k : ℤ) :
    qBinomInt q (n + 1) k =
      qBinomInt q n k + q ^ ((n + 1 : ℤ) - k).toNat * qBinomInt q n (k - 1) := by
  rcases lt_trichotomy k 0 with hneg | rfl | hpos
  · rw [qBinomInt_of_neg q (n + 1) hneg, qBinomInt_of_neg q n hneg,
      qBinomInt_of_neg q n (by omega : k - 1 < 0), mul_zero, add_zero]
  · simp [qBinomInt_of_neg q n (by omega : (-1 : ℤ) < 0)]
  · obtain ⟨r, rfl⟩ : ∃ r : ℕ, k = ((r + 1 : ℕ) : ℤ) := ⟨(k - 1).toNat, by omega⟩
    have hsub : ((r + 1 : ℕ) : ℤ) - 1 = (r : ℤ) := by omega
    rcases le_or_gt r n with hr | hgt
    · have hexp : ((n + 1 : ℤ) - ((r + 1 : ℕ) : ℤ)).toNat = n - r := by omega
      rw [hsub, hexp, qBinomInt_natCast, qBinomInt_natCast, qBinomInt_natCast, qBinom_succ_succ']
    · rw [hsub, qBinomInt_natCast, qBinomInt_natCast, qBinomInt_natCast,
        qBinom_eq_zero_of_lt q (by omega : n + 1 < r + 1),
        qBinom_eq_zero_of_lt q (by omega : n < r + 1),
        qBinom_eq_zero_of_lt q hgt, mul_zero, add_zero]

/-- Unconditional complement symmetry $\binom{n}{n - k}_q = \binom{n}{k}_q$ for all
$n \in \mathbb{N}$ and $k \in \mathbb{Z}$ in any semiring `A`. -/
theorem qBinomInt_sub_self (q : A) (n : ℕ) (k : ℤ) :
    qBinomInt q n ((n : ℤ) - k) = qBinomInt q n k := by
  rcases lt_or_ge k 0 with hneg | h0
  · rw [qBinomInt_eq_zero_of_gt q (by omega : (n : ℤ) < (n : ℤ) - k), qBinomInt_of_neg q n hneg]
  · rcases le_or_gt k (n : ℤ) with hle | hgt
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h0
      have hm : m ≤ n := by omega
      have hcast : (n : ℤ) - (m : ℤ) = ((n - m : ℕ) : ℤ) := by omega
      rw [hcast, qBinomInt_natCast, qBinomInt_natCast, qBinom_sub_self q hm]
    · rw [qBinomInt_of_neg q n (by omega : (n : ℤ) - k < 0), qBinomInt_eq_zero_of_gt q hgt]

end QBinomIntSemiring

/-! ### 2. Universal Integer-Lower-Index Gaussian Polynomials -/

section PolyQBinomInt

/-- The universal integer-lower-index Gaussian $q$-binomial polynomial $\binom{n}{k}_X \in R[X]$
for $n \in \mathbb{N}$ and $k \in \mathbb{Z}$ over a semiring `R`. -/
noncomputable def polyQBinomInt (R : Type*) [Semiring R] (n : ℕ) (k : ℤ) : R[X] :=
  qBinomInt (Polynomial.X : R[X]) n k

/-- Explicit unfolding of `QAnalogue.polyQBinomInt` in terms of `QAnalogue.qBinomInt`. -/
lemma polyQBinomInt_def (R : Type*) [Semiring R] (n : ℕ) (k : ℤ) :
    polyQBinomInt R n k = qBinomInt (Polynomial.X : R[X]) n k := rfl

/-- On natural-number lower indices, `QAnalogue.polyQBinomInt` agrees with
`QAnalogue.polyQBinom`. -/
@[simp, grind =] lemma polyQBinomInt_natCast (R : Type*) [Semiring R] (n k : ℕ) :
    polyQBinomInt R n (k : ℤ) = polyQBinom R n k := by
  simp [polyQBinomInt_def, polyQBinom_def]

/-- Right-zero boundary evaluation $\binom{n}{0}_X = 1$ in $R[X]$. -/
@[simp, grind =] lemma polyQBinomInt_zero_right (R : Type*) [Semiring R] (n : ℕ) :
    polyQBinomInt R n 0 = 1 := by
  simp [polyQBinomInt_def]

/-- Vanishing of `QAnalogue.polyQBinomInt` on negative lower indices $k < 0$. -/
lemma polyQBinomInt_of_neg (R : Type*) [Semiring R] (n : ℕ) {k : ℤ} (hk : k < 0) :
    polyQBinomInt R n k = 0 :=
  qBinomInt_of_neg (Polynomial.X : R[X]) n hk

/-- Vanishing of `QAnalogue.polyQBinomInt` when the lower index exceeds $n$. -/
lemma polyQBinomInt_eq_zero_of_gt (R : Type*) [Semiring R] {n : ℕ} {k : ℤ} (hk : (n : ℤ) < k) :
    polyQBinomInt R n k = 0 :=
  qBinomInt_eq_zero_of_gt (Polynomial.X : R[X]) hk

/-- Evaluating `QAnalogue.polyQBinomInt` at $q \in R$ recovers `QAnalogue.qBinomInt` over any
commutative semiring `R`. -/
@[simp, grind =] lemma eval_polyQBinomInt {R : Type*} [CommSemiring R] (q : R) (n : ℕ) (k : ℤ) :
    (polyQBinomInt R n k).eval q = qBinomInt q n k := by
  simpa [polyQBinomInt_def] using
    map_qBinomInt (Polynomial.evalRingHom q) (Polynomial.X : R[X]) n k

/-- Mapping `QAnalogue.polyQBinomInt` along a ring homomorphism $f : R \to+* S$ gives
`QAnalogue.polyQBinomInt` over `S`. -/
@[simp, grind =] lemma map_polyQBinomInt {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (n : ℕ) (k : ℤ) :
    (polyQBinomInt R n k).map f = polyQBinomInt S n k := by
  simpa [polyQBinomInt_def] using
    map_qBinomInt (Polynomial.mapRingHom f) (Polynomial.X : R[X]) n k

/-- Algebra evaluation of `QAnalogue.polyQBinomInt` at $q \in A$ recovers `QAnalogue.qBinomInt`. -/
@[simp, grind =] lemma aeval_polyQBinomInt {R A : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] (q : A) (n : ℕ) (k : ℤ) :
    Polynomial.aeval q (polyQBinomInt R n k) = qBinomInt q n k := by
  simpa [polyQBinomInt_def] using
    map_qBinomInt (Polynomial.aeval q).toRingHom (Polynomial.X : R[X]) n k

/-- Primary global $q$-Pascal recurrence for `QAnalogue.polyQBinomInt` in $R[X]$. -/
theorem polyQBinomInt_succ_left (R : Type*) [Semiring R] (n : ℕ) (k : ℤ) :
    polyQBinomInt R (n + 1) k =
      Polynomial.X ^ k.toNat * polyQBinomInt R n k + polyQBinomInt R n (k - 1) :=
  qBinomInt_succ_left (Polynomial.X : R[X]) n k

/-- Dual global $q$-Pascal recurrence for `QAnalogue.polyQBinomInt` in $R[X]$. -/
theorem polyQBinomInt_succ_left' (R : Type*) [Semiring R] (n : ℕ) (k : ℤ) :
    polyQBinomInt R (n + 1) k =
      polyQBinomInt R n k + Polynomial.X ^ ((n + 1 : ℤ) - k).toNat * polyQBinomInt R n (k - 1) :=
  qBinomInt_succ_left' (Polynomial.X : R[X]) n k

/-- Unconditional complement symmetry $\binom{n}{n - k}_X = \binom{n}{k}_X$ for all
$n \in \mathbb{N}$ and $k \in \mathbb{Z}$ in $R[X]$. -/
theorem polyQBinomInt_sub_self (R : Type*) [Semiring R] (n : ℕ) (k : ℤ) :
    polyQBinomInt R n ((n : ℤ) - k) = polyQBinomInt R n k :=
  qBinomInt_sub_self (Polynomial.X : R[X]) n k

end PolyQBinomInt

/-! ### 3. Coefficient Nonnegativity, Palindromicity, and Quartic Evaluation -/

section PalindromicAndNonneg

private lemma coeff_X_pow_mul_nonneg (r : ℕ) {p : ℤ[X]} (hp : ∀ m : ℕ, 0 ≤ p.coeff m) :
    ∀ m : ℕ, 0 ≤ (Polynomial.X ^ r * p).coeff m := by
  induction r with
  | zero =>
    intro m
    simpa using hp m
  | succ r ih =>
    intro m
    rw [pow_succ', mul_assoc]
    cases m with
    | zero => simp
    | succ m =>
      rw [Polynomial.coeff_X_mul]
      exact ih m

/-- Every integer coefficient of the Gaussian polynomial $\binom{n}{k}_X \in \mathbb{Z}[X]$ is
nonnegative. -/
theorem polyQBinom_coeff_nonneg (n k m : ℕ) :
    0 ≤ (polyQBinom ℤ n k).coeff m := by
  induction n generalizing k m with
  | zero =>
    cases k with
    | zero =>
      rw [polyQBinom_zero_right, Polynomial.coeff_one]
      split_ifs <;> omega
    | succ k =>
      simp
  | succ n ih =>
    cases k with
    | zero =>
      rw [polyQBinom_zero_right, Polynomial.coeff_one]
      split_ifs <;> omega
    | succ k =>
      rw [polyQBinom_succ_succ, Polynomial.coeff_add]
      exact add_nonneg (coeff_X_pow_mul_nonneg (k + 1) (ih (k + 1)) m) (ih k m)

/-- Every integer coefficient of the integer-lower-index Gaussian polynomial
$\binom{n}{k}_X \in \mathbb{Z}[X]$ is nonnegative for all $n \in \mathbb{N}$ and
$k \in \mathbb{Z}$. -/
theorem coeff_polyQBinomInt_nonneg (n : ℕ) (k : ℤ) (m : ℕ) :
    0 ≤ (polyQBinomInt ℤ n k).coeff m := by
  rw [polyQBinomInt_def, qBinomInt_def]
  split_ifs
  · exact polyQBinom_coeff_nonneg n k.toNat m
  · simp

private lemma coeff_X_pow_mul_of_lt {R : Type*} [Semiring R] (q : R[X]) :
    ∀ {a j : ℕ}, j < a → (Polynomial.X ^ a * q).coeff j = 0
  | 0, _, hj => absurd hj (Nat.not_lt_zero _)
  | a + 1, 0, _ => by rw [pow_succ', mul_assoc]; simp
  | a + 1, j + 1, hj => by
    rw [pow_succ', mul_assoc, Polynomial.coeff_X_mul]
    exact coeff_X_pow_mul_of_lt q (Nat.lt_of_succ_lt_succ hj)

private lemma coeff_X_pow_mul_sub_of_isPalindromicAt {a b : ℕ} {q : ℕ[X]}
    (hq : PaperLib.Polynomial.IsPalindromicAt b q) {i : ℕ} (hi : i ≤ a + b) :
    (Polynomial.X ^ a * q).coeff (a + b - i) = q.coeff i := by
  rcases le_or_gt i b with hib | hbi
  · have hidx : a + b - i = (b - i) + a := by omega
    rw [hidx, Polynomial.coeff_X_pow_mul, hq.coeff_sub hib]
  · rw [coeff_X_pow_mul_of_lt q (by omega : a + b - i < a),
      Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq.natDegree_le hbi)]

private lemma isPalindromicAt_polyQBinom_nat {n k : ℕ} (hk : k ≤ n) :
    PaperLib.Polynomial.IsPalindromicAt (k * (n - k)) (polyQBinom ℕ n k) := by
  induction n generalizing k with
  | zero =>
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
    simp
  | succ n ih =>
    cases k with
    | zero =>
      simp
    | succ r =>
      rcases eq_or_lt_of_le hk with heq | hlt
      · obtain rfl : r = n := Nat.succ.inj heq
        simp [polyQBinom_def]
      · have hr1 : r + 1 ≤ n := by omega
        have hr0 : r ≤ n := Nat.le_of_succ_le hr1
        rw [PaperLib.Polynomial.isPalindromicAt_iff_coeff]
        refine ⟨(natDegree_polyQBinom ℕ hk).le, fun i hi ↦ ?_⟩
        have hd : (r + 1) * (n + 1 - (r + 1)) = (r + 1) * (n - r) := by
          rw [Nat.succ_sub_succ]
        have hd1 : (r + 1) + (r + 1) * (n - (r + 1)) = (r + 1) * (n - r) := by
          have hsub : n - r = (n - (r + 1)) + 1 := by omega
          rw [hsub]
          ring
        rw [hd] at hi ⊢
        have hp1 := ih hr1
        have hp0 := ih hr0
        have hdual : polyQBinom ℕ (n + 1) (r + 1) =
            polyQBinom ℕ n (r + 1) + Polynomial.X ^ (n - r) * polyQBinom ℕ n r :=
          qBinom_succ_succ' (Polynomial.X : ℕ[X]) n r
        have hterm1 :
            (Polynomial.X ^ (r + 1) * polyQBinom ℕ n (r + 1)).coeff ((r + 1) * (n - r) - i) =
              (polyQBinom ℕ n (r + 1)).coeff i := by
          rw [← hd1]
          exact coeff_X_pow_mul_sub_of_isPalindromicAt hp1 (hd1.symm ▸ hi)
        have hterm0 :
            (polyQBinom ℕ n r).coeff ((r + 1) * (n - r) - i) =
              (Polynomial.X ^ (n - r) * polyQBinom ℕ n r).coeff i := by
          have hd0 : (n - r) + r * (n - r) = (r + 1) * (n - r) := by ring
          have hi' : (r + 1) * (n - r) - i ≤ (n - r) + r * (n - r) := by omega
          have hrev := coeff_X_pow_mul_sub_of_isPalindromicAt hp0 hi'
          have hidx : (n - r) + r * (n - r) - ((r + 1) * (n - r) - i) = i := by omega
          rw [hidx] at hrev
          exact hrev.symm
        calc
          (polyQBinom ℕ (n + 1) (r + 1)).coeff ((r + 1) * (n - r) - i)
            = (Polynomial.X ^ (r + 1) * polyQBinom ℕ n (r + 1)).coeff ((r + 1) * (n - r) - i) +
                (polyQBinom ℕ n r).coeff ((r + 1) * (n - r) - i) := by
              rw [polyQBinom_succ_succ, Polynomial.coeff_add]
          _ = (polyQBinom ℕ n (r + 1)).coeff i +
                (Polynomial.X ^ (n - r) * polyQBinom ℕ n r).coeff i := by
              rw [hterm1, hterm0]
          _ = (polyQBinom ℕ (n + 1) (r + 1)).coeff i := by
              rw [hdual, Polynomial.coeff_add]

/-- Over any semiring `R`, whenever $k \le n$, the Gaussian $q$-binomial polynomial
$\binom{n}{k}_X \in R[X]$ is palindromic at formal degree $k (n - k)$. -/
theorem isPalindromicAt_polyQBinom (R : Type*) [Semiring R] {n k : ℕ} (hk : k ≤ n) :
    PaperLib.Polynomial.IsPalindromicAt (k * (n - k)) (polyQBinom R n k) := by
  rw [← map_polyQBinom (Nat.castRingHom R) n k]
  exact (isPalindromicAt_polyQBinom_nat hk).map (Nat.castRingHom R)

/-- Explicit evaluation $\binom{4}{2}_X = 1 + X + 2 X^2 + X^3 + X^4$ in $\mathbb{Z}[X]$. -/
theorem polyQBinom_four_two_eq :
    polyQBinom ℤ 4 2 =
      1 + Polynomial.X + 2 * Polynomial.X ^ 2 + Polynomial.X ^ 3 + Polynomial.X ^ 4 := by
  rw [show (4 : ℕ) = 3 + 1 from rfl, show (2 : ℕ) = 1 + 1 from rfl, polyQBinom_succ_succ,
    show (3 : ℕ) = 2 + 1 from rfl, polyQBinom_succ_succ]
  simp only [polyQBinom_def, qBinom_self, qBinom_one_right, qInt_succ, qInt_zero]
  ring

end PalindromicAndNonneg

/-! ### 4. Characteristic-Free $q$-Chu–Vandermonde Convolution -/

section ChuVandermonde

/-- Range-indexed characteristic-free $q$-Chu–Vandermonde convolution over any commutative semiring
`A`: $\binom{m + n}{r}_q = \sum_{j = 0}^r \binom{m}{r - j}_q \binom{n}{j}_q q^{j (m + j - r)}$. -/
theorem qBinom_add_range {A : Type*} [CommSemiring A] (q : A) (m n r : ℕ) :
    qBinom q (m + n) r =
      ∑ j ∈ Finset.range (r + 1), qBinom q m (r - j) * qBinom q n j * q ^ (j * (m + j - r)) := by
  induction m generalizing r with
  | zero =>
    rw [zero_add, Finset.sum_range_succ]
    have hzero :
        ∑ j ∈ Finset.range r, qBinom q 0 (r - j) * qBinom q n j * q ^ (j * (0 + j - r)) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      have hpos : r - j = (r - 1 - j) + 1 := by omega
      rw [hpos, qBinom_zero_left_succ, zero_mul, zero_mul]
    rw [hzero, zero_add, Nat.sub_self, qBinom_zero_right, one_mul, zero_add, Nat.sub_self,
      mul_zero, pow_zero, mul_one]
  | succ m ih =>
    cases r with
    | zero => simp
    | succ s =>
      rw [Nat.succ_add, qBinom_succ_succ, ih (s + 1), ih s]
      conv_rhs => rw [Finset.sum_range_succ]
      have hsplit :
          (∑ j ∈ Finset.range (s + 1),
              qBinom q (m + 1) (s + 1 - j) * qBinom q n j * q ^ (j * (m + 1 + j - (s + 1)))) =
            (∑ j ∈ Finset.range (s + 1),
              q ^ (s + 1) *
                (qBinom q m (s + 1 - j) * qBinom q n j * q ^ (j * (m + j - (s + 1))))) +
            ∑ j ∈ Finset.range (s + 1),
              qBinom q m (s - j) * qBinom q n j * q ^ (j * (m + j - s)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        have hsub1 : s + 1 - j = (s - j) + 1 := by omega
        have hsub2 : m + 1 + j - (s + 1) = m + j - s := by omega
        rw [hsub1, qBinom_succ_succ, hsub2, add_mul, add_mul]
        congr 1
        rcases lt_or_ge m (s - j + 1) with hlt | hge
        · rw [qBinom_eq_zero_of_lt q hlt]
          ring
        · have hexp : (s - j + 1) + j * (m + j - s) = (s + 1) + j * (m + j - (s + 1)) := by
            have hm : m + j - s = (m + j - (s + 1)) + 1 := by omega
            rw [hm, mul_add, mul_one]
            omega
          calc
            q ^ (s - j + 1) * qBinom q m (s - j + 1) * qBinom q n j * q ^ (j * (m + j - s))
              = qBinom q m (s - j + 1) * qBinom q n j *
                  (q ^ (s - j + 1) * q ^ (j * (m + j - s))) := by ring
            _ = qBinom q m (s - j + 1) * qBinom q n j *
                  q ^ ((s + 1) + j * (m + j - (s + 1))) := by rw [← pow_add, hexp]
            _ = q ^ (s + 1) *
                  (qBinom q m (s - j + 1) * qBinom q n j * q ^ (j * (m + j - (s + 1)))) := by
                rw [pow_add]
                ring
      have htop :
          qBinom q (m + 1) (s + 1 - (s + 1)) * qBinom q n (s + 1) *
              q ^ ((s + 1) * (m + 1 + (s + 1) - (s + 1))) =
            q ^ (s + 1) *
              (qBinom q m (s + 1 - (s + 1)) * qBinom q n (s + 1) *
                q ^ ((s + 1) * (m + (s + 1) - (s + 1)))) := by
        simp only [Nat.sub_self, qBinom_zero_right, one_mul, Nat.add_sub_cancel]
        have hexp : (s + 1) * (m + 1) = (s + 1) + (s + 1) * m := by ring
        rw [hexp, pow_add]
        ring
      rw [hsplit, htop]
      have hcomb :
          q ^ (s + 1) *
              (∑ j ∈ Finset.range (s + 2),
                qBinom q m (s + 1 - j) * qBinom q n j * q ^ (j * (m + j - (s + 1)))) =
            (∑ j ∈ Finset.range (s + 1),
                q ^ (s + 1) *
                  (qBinom q m (s + 1 - j) * qBinom q n j * q ^ (j * (m + j - (s + 1))))) +
              q ^ (s + 1) *
                (qBinom q m (s + 1 - (s + 1)) * qBinom q n (s + 1) *
                  q ^ ((s + 1) * (m + (s + 1) - (s + 1)))) := by
        rw [Finset.sum_range_succ _ (s + 1), mul_add, Finset.mul_sum]
      rw [hcomb]
      ring

/-- Support-trimmed characteristic-free $q$-Chu–Vandermonde convolution over any commutative
semiring `A`:
$\binom{m + n}{r}_q = \sum_{j = r - m}^{\min(r, n)} \binom{m}{r - j}_q \binom{n}{j}_q
q^{j (m + j - r)}$. -/
theorem qBinom_add_Icc {A : Type*} [CommSemiring A] (q : A) (m n r : ℕ) :
    qBinom q (m + n) r =
      ∑ j ∈ Finset.Icc (r - m) (min r n),
        qBinom q m (r - j) * qBinom q n j * q ^ (j * (m + j - r)) := by
  rw [qBinom_add_range]
  symm
  refine Finset.sum_subset (fun j hj ↦ ?_) (fun j hj hnot ↦ ?_)
  · rw [Finset.mem_Icc] at hj
    rw [Finset.mem_range]
    omega
  · rw [Finset.mem_range] at hj
    rw [Finset.mem_Icc] at hnot
    rcases lt_or_ge j (r - m) with hlow | hlow
    · rw [qBinom_eq_zero_of_lt q (by omega : m < r - j), zero_mul, zero_mul]
    · rw [qBinom_eq_zero_of_lt q (by omega : n < j), mul_zero, zero_mul]

/-- Universal polynomial $q$-Chu–Vandermonde convolution in range form over any semiring `R`. -/
theorem polyQBinom_add_range (R : Type*) [Semiring R] (m n r : ℕ) :
    polyQBinom R (m + n) r =
      ∑ j ∈ Finset.range (r + 1),
        polyQBinom R m (r - j) * polyQBinom R n j * Polynomial.X ^ (j * (m + j - r)) := by
  have hN := qBinom_add_range (Polynomial.X : ℕ[X]) m n r
  simpa only [← polyQBinom_def, map_polyQBinom, Polynomial.map_sum, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X] using
    congrArg (Polynomial.map (Nat.castRingHom R)) hN

/-- Universal polynomial $q$-Chu–Vandermonde convolution in support-trimmed interval form over any
semiring `R`. -/
theorem polyQBinom_add (R : Type*) [Semiring R] (m n r : ℕ) :
    polyQBinom R (m + n) r =
      ∑ j ∈ Finset.Icc (r - m) (min r n),
        polyQBinom R m (r - j) * polyQBinom R n j * Polynomial.X ^ (j * (m + j - r)) := by
  have hN := qBinom_add_Icc (Polynomial.X : ℕ[X]) m n r
  simpa only [← polyQBinom_def, map_polyQBinom, Polynomial.map_sum, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X] using
    congrArg (Polynomial.map (Nat.castRingHom R)) hN

/-- Diagonal square specialization of the $q$-Chu–Vandermonde convolution over any commutative
semiring `A`: $\binom{b + c}{b}_q = \sum_{k = 0}^b \binom{b}{k}_q \binom{c}{k}_q q^{k^2}$. -/
theorem qBinom_add_self_left {A : Type*} [CommSemiring A] (q : A) (b c : ℕ) :
    qBinom q (b + c) b =
      ∑ k ∈ Finset.range (b + 1), qBinom q b k * qBinom q c k * q ^ (k ^ 2) := by
  rw [qBinom_add_range]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  rw [qBinom_sub_self q (by omega : k ≤ b), Nat.add_sub_cancel_left, ← sq]

/-- Universal polynomial diagonal square identity
$\binom{b + c}{b}_X = \sum_{k = 0}^b \binom{b}{k}_X \binom{c}{k}_X X^{k^2}$ in $R[X]$ over any
semiring `R`. -/
theorem polyQBinom_add_self_left (R : Type*) [Semiring R] (b c : ℕ) :
    polyQBinom R (b + c) b =
      ∑ k ∈ Finset.range (b + 1), polyQBinom R b k * polyQBinom R c k * Polynomial.X ^ (k ^ 2) := by
  have hN := qBinom_add_self_left (Polynomial.X : ℕ[X]) b c
  simpa only [← polyQBinom_def, map_polyQBinom, Polynomial.map_sum, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X] using
    congrArg (Polynomial.map (Nat.castRingHom R)) hN

end ChuVandermonde

/-! ### 5. Binary-Word Inversion Model and Upper-Index Monotonicity -/

section BitWordModel

/-- The finite type $\mathcal{W}_{n, k}$ of binary words $w : \mathrm{Fin}\, n \to \mathrm{Fin}\, 2$
having exactly $k$ zeros (and hence $n - k$ ones when $k \le n$). -/
def BitWord (n k : ℕ) : Type :=
  {w : Fin n → Fin 2 // (Finset.univ.filter fun i ↦ w i = 0).card = k}

/-- Finite-type instance on `QAnalogue.BitWord n k`. -/
instance instFintypeBitWord (n k : ℕ) : Fintype (BitWord n k) :=
  Subtype.fintype _

namespace BitWord

/-- Extensionality for `QAnalogue.BitWord`. -/
@[ext] lemma ext {n k : ℕ} {w₁ w₂ : BitWord n k} (h : ∀ i : Fin n, w₁.val i = w₂.val i) :
    w₁ = w₂ :=
  Subtype.ext (funext h)

/-- The inversion set $\mathrm{Inv}(w) = \{(u, v) \in \mathrm{Fin}\, n \times \mathrm{Fin}\, n :
u < v \wedge w(v) < w(u)\}$ of a binary word $w \in \mathcal{W}_{n, k}$. -/
def invSet {n k : ℕ} (w : BitWord n k) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p ↦ p.1 < p.2 ∧ w.val p.2 < w.val p.1

/-- Explicit unfolding of `QAnalogue.BitWord.invSet`. -/
lemma invSet_def {n k : ℕ} (w : BitWord n k) :
    w.invSet = Finset.univ.filter fun p ↦ p.1 < p.2 ∧ w.val p.2 < w.val p.1 := rfl

/-- Membership characterization for `QAnalogue.BitWord.invSet`. -/
@[simp, grind =] lemma mem_invSet {n k : ℕ} {w : BitWord n k} {p : Fin n × Fin n} :
    p ∈ w.invSet ↔ p.1 < p.2 ∧ w.val p.2 < w.val p.1 := by
  simp [invSet_def]

/-- The inversion count $\mathrm{inv}(w) = |\mathrm{Inv}(w)|$ of a binary word
$w \in \mathcal{W}_{n, k}$. -/
def invCount {n k : ℕ} (w : BitWord n k) : ℕ :=
  w.invSet.card

/-- Explicit unfolding of `QAnalogue.BitWord.invCount`. -/
lemma invCount_def {n k : ℕ} (w : BitWord n k) :
    w.invCount = w.invSet.card := rfl

private lemma fin_two_eq_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 := by
  rcases x with ⟨_ | _ | v, hv⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · omega

private lemma card_filter_split {α : Type*} (s : Finset α) (P : α → Prop) [DecidablePred P] :
    s.card = (s.filter P).card + (s.filter fun x ↦ ¬ P x).card := by
  classical
  have hunion : s = s.filter P ∪ s.filter fun x ↦ ¬ P x := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    by_cases hx : P x <;> simp [hx]
  have hdisj : Disjoint (s.filter P) (s.filter fun x ↦ ¬ P x) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦
      (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  conv_lhs => rw [hunion]
  exact Finset.card_union_of_disjoint hdisj

/-- Appending $k$ trailing ones to a binary word in $\mathcal{W}_{i, m}$ defines an injective map
$\iota_{i, k, m} : \mathcal{W}_{i, m} \hookrightarrow \mathcal{W}_{i + k, m}$. -/
def appendOnesEmb (i k m : ℕ) : BitWord i m ↪ BitWord (i + k) m where
  toFun w :=
    ⟨fun j : Fin (i + k) ↦ if h : (j : ℕ) < i then w.val ⟨j, h⟩ else 1, by
      have hcard :
          (Finset.univ.filter fun j : Fin (i + k) ↦
              (if h : (j : ℕ) < i then w.val ⟨j, h⟩ else 1) = 0).card =
            (Finset.univ.filter fun j : Fin i ↦ w.val j = 0).card := by
        refine Finset.card_bij (fun j hj ↦ ⟨j.val, ?_⟩) ?_ ?_ ?_
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          split_ifs at hj with hlt
          · exact hlt
          · exact absurd hj (by decide)
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          split_ifs at hj with hlt
          · exact hj
          · exact absurd hj (by decide)
        · intro j₁ _ j₂ _ heq
          exact Fin.ext (Fin.mk.inj heq)
        · intro u hu
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
          refine ⟨Fin.castAdd k u, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castAdd, u.isLt,
              ↓reduceDIte]
            exact hu
          · exact Fin.ext (Fin.val_castAdd k u)
      exact hcard.trans w.property⟩
  inj' w₁ w₂ heq := by
    apply ext
    intro j
    have hj := congrFun (congrArg Subtype.val heq) (Fin.castAdd k j)
    simpa [Fin.val_castAdd, j.isLt] using hj

private lemma appendOnesEmb_val {i k m : ℕ} (w : BitWord i m) (j : Fin (i + k)) :
    (appendOnesEmb i k m w).val j = if h : (j : ℕ) < i then w.val ⟨j, h⟩ else 1 := rfl

/-- On the initial prefix `Fin.castAdd k j`, `QAnalogue.BitWord.appendOnesEmb` agrees with the
original binary word. -/
@[simp, grind =] lemma appendOnesEmb_apply_castAdd {i k m : ℕ} (w : BitWord i m) (j : Fin i) :
    (appendOnesEmb i k m w).val (Fin.castAdd k j) = w.val j := by
  rw [appendOnesEmb_val]
  simp [Fin.val_castAdd, j.isLt]

/-- Appending $k$ trailing ones preserves the inversion count of every binary word. -/
@[simp, grind =] theorem invCount_appendOnesEmb {i k m : ℕ} (w : BitWord i m) :
    (appendOnesEmb i k m w).invCount = w.invCount := by
  rw [invCount_def, invCount_def]
  symm
  refine Finset.card_bij
    (fun p _ ↦ (Fin.castAdd k p.1, Fin.castAdd k p.2)) ?_ ?_ ?_
  · intro p hp
    rw [mem_invSet] at hp ⊢
    refine ⟨?_, ?_⟩
    · rw [Fin.lt_def, Fin.val_castAdd, Fin.val_castAdd]
      exact Fin.lt_def.mp hp.1
    · rw [appendOnesEmb_apply_castAdd, appendOnesEmb_apply_castAdd]
      exact hp.2
  · intro p₁ _ p₂ _ heq
    exact Prod.ext
      (Fin.castAdd_injective i k (congrArg Prod.fst heq))
      (Fin.castAdd_injective i k (congrArg Prod.snd heq))
  · intro q hq
    rw [mem_invSet] at hq
    have hq2 : (q.2 : ℕ) < i := by
      by_contra hge
      have hval2 : (appendOnesEmb i k m w).val q.2 = 1 := by simp [appendOnesEmb_val, hge]
      have hlt2 := hq.2
      rw [hval2] at hlt2
      have hbound := ((appendOnesEmb i k m w).val q.1).isLt
      simp only [Fin.lt_def, Fin.val_one] at hlt2
      omega
    have hq1 : (q.1 : ℕ) < i := lt_trans (Fin.lt_def.mp hq.1) hq2
    refine ⟨(⟨q.1, hq1⟩, ⟨q.2, hq2⟩), ?_, ?_⟩
    · rw [mem_invSet]
      refine ⟨Fin.lt_def.mpr (Fin.lt_def.mp hq.1), ?_⟩
      have hv1 : (appendOnesEmb i k m w).val q.1 = w.val ⟨q.1, hq1⟩ := by
          simp [appendOnesEmb_val, hq1]
      have hv2 : (appendOnesEmb i k m w).val q.2 = w.val ⟨q.2, hq2⟩ := by
          simp [appendOnesEmb_val, hq2]
      have hlt := hq.2
      rwa [hv1, hv2] at hlt
    · exact Prod.ext (Fin.ext (Fin.val_castAdd k _)) (Fin.ext (Fin.val_castAdd k _))

private def extendLast {n : ℕ} (u : Fin n → Fin 2) (b : Fin 2) (i : Fin (n + 1)) : Fin 2 :=
  if h : (i : ℕ) < n then u ⟨i, h⟩ else b

private def initWord {n : ℕ} (v : Fin (n + 1) → Fin 2) (j : Fin n) : Fin 2 :=
  v (Fin.castSucc j)

private lemma extendLast_castSucc {n : ℕ} (u : Fin n → Fin 2) (b : Fin 2) (j : Fin n) :
    extendLast u b (Fin.castSucc j) = u j := by
  simp [extendLast, Fin.val_castSucc, j.isLt]

private lemma extendLast_last {n : ℕ} (u : Fin n → Fin 2) (b : Fin 2) :
    extendLast u b (Fin.last n) = b := by
  simp [extendLast]

private lemma extendLast_initWord {n : ℕ} (v : Fin (n + 1) → Fin 2) (i : Fin (n + 1)) :
    extendLast (initWord v) (v (Fin.last n)) i = v i := by
  by_cases hi : (i : ℕ) < n
  · have hcast : Fin.castSucc ⟨i.val, hi⟩ = i := Fin.ext (Fin.val_castSucc _)
    simp [extendLast, hi, initWord, hcast]
  · have hval : (Fin.last n : ℕ) = n := Fin.val_last n
    have hlast : i = Fin.last n := Fin.ext (by omega)
    subst hlast
    simp [extendLast]

private lemma card_filter_zero_extendLast {n : ℕ} (u : Fin n → Fin 2) (b : Fin 2) :
    (Finset.univ.filter fun i : Fin (n + 1) ↦ extendLast u b i = 0).card =
      (if b = 0 then 1 else 0) + (Finset.univ.filter fun j : Fin n ↦ u j = 0).card := by
  let S := Finset.univ.filter fun i : Fin (n + 1) ↦ extendLast u b i = 0
  rw [card_filter_split S (fun i ↦ i = Fin.last n)]
  have h1 : (S.filter fun i ↦ i = Fin.last n).card = if b = 0 then 1 else 0 := by
    split_ifs with hb
    · have heq : S.filter (fun i ↦ i = Fin.last n) = {Fin.last n} := by
        ext i
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        refine ⟨fun h ↦ h.2, ?_⟩
        rintro rfl
        exact ⟨by simp [extendLast_last, hb], rfl⟩
      rw [heq, Finset.card_singleton]
    · have heq : S.filter (fun i ↦ i = Fin.last n) = ∅ := by
        ext i
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_and]
        intro h0 hlast
        subst hlast
        rw [extendLast_last] at h0
        exact hb h0
      rw [heq, Finset.card_empty]
  have h2 :
      (S.filter fun i ↦ ¬ i = Fin.last n).card =
        (Finset.univ.filter fun j : Fin n ↦ u j = 0).card := by
    symm
    refine Finset.card_bij (fun j _ ↦ Fin.castSucc j) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hj ⊢
      exact ⟨by rw [extendLast_castSucc, hj], Fin.castSucc_ne_last j⟩
    · intro j₁ _ j₂ _ heq
      exact Fin.castSucc_injective n heq
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hi
      have hilt : (i : ℕ) < n := by
        have hne : (i : ℕ) ≠ n := fun h ↦ hi.2 (Fin.ext h)
        omega
      refine ⟨⟨i.val, hilt⟩, ?_, Fin.ext (Fin.val_castSucc _)⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hcast : Fin.castSucc ⟨i.val, hilt⟩ = i := Fin.ext (Fin.val_castSucc _)
      rw [← extendLast_castSucc u b ⟨i.val, hilt⟩, hcast]
      exact hi.1
  rw [h1, h2]

private def snocZero {n r : ℕ} (u : BitWord n r) : BitWord (n + 1) (r + 1) :=
  ⟨extendLast u.val 0, by rw [card_filter_zero_extendLast, u.property]; simp [add_comm]⟩

private lemma snocZero_val {n r : ℕ} (u : BitWord n r) (i : Fin (n + 1)) :
    (snocZero u).val i = extendLast u.val 0 i := rfl

private lemma invCount_snocZero {n r : ℕ} (hr : r ≤ n) (u : BitWord n r) :
    (snocZero u).invCount = u.invCount + (n - r) := by
  rw [invCount_def, invCount_def,
    card_filter_split (snocZero u).invSet (fun p ↦ ¬ p.2 = Fin.last n)]
  have h1 :
      ((snocZero u).invSet.filter fun p ↦ ¬ p.2 = Fin.last n).card = u.invSet.card := by
    symm
    refine Finset.card_bij (fun q _ ↦ (Fin.castSucc q.1, Fin.castSucc q.2)) ?_ ?_ ?_
    · intro q hq
      simp only [Finset.mem_filter, mem_invSet] at hq ⊢
      refine ⟨⟨Fin.castSucc_lt_castSucc_iff.mpr hq.1, ?_⟩, Fin.castSucc_ne_last q.2⟩
      rw [snocZero_val, snocZero_val, extendLast_castSucc, extendLast_castSucc]
      exact hq.2
    · intro q₁ _ q₂ _ heq
      exact Prod.ext
        (Fin.castSucc_injective n (congrArg Prod.fst heq))
        (Fin.castSucc_injective n (congrArg Prod.snd heq))
    · intro p hp
      simp only [Finset.mem_filter, mem_invSet] at hp
      have hy : (p.2 : ℕ) < n := by
        have hne : (p.2 : ℕ) ≠ n := fun h ↦ hp.2 (Fin.ext h)
        omega
      have hx : (p.1 : ℕ) < n := lt_trans (Fin.lt_def.mp hp.1.1) hy
      refine ⟨(⟨p.1.val, hx⟩, ⟨p.2.val, hy⟩), ?_, ?_⟩
      · rw [mem_invSet]
        have hcx : Fin.castSucc ⟨p.1.val, hx⟩ = p.1 := Fin.ext (Fin.val_castSucc _)
        have hcy : Fin.castSucc ⟨p.2.val, hy⟩ = p.2 := Fin.ext (Fin.val_castSucc _)
        refine ⟨Fin.lt_def.mpr (Fin.lt_def.mp hp.1.1), ?_⟩
        have hval := hp.1.2
        rwa [snocZero_val, snocZero_val, ← hcx, ← hcy, extendLast_castSucc,
          extendLast_castSucc] at hval
      · exact Prod.ext (Fin.ext (Fin.val_castSucc _)) (Fin.ext (Fin.val_castSucc _))
  have h2 :
      ((snocZero u).invSet.filter fun p ↦ ¬¬ p.2 = Fin.last n).card = n - r := by
    have hbij :
        ((snocZero u).invSet.filter fun p ↦ ¬¬ p.2 = Fin.last n).card =
          (Finset.univ.filter fun i : Fin n ↦ ¬ u.val i = 0).card := by
      symm
      refine Finset.card_bij (fun i _ ↦ (Fin.castSucc i, Fin.last n)) ?_ ?_ ?_
      · intro i hi
        rw [Finset.mem_filter] at hi ⊢
        refine ⟨?_, not_not.mpr rfl⟩
        rw [mem_invSet]
        refine ⟨Fin.castSucc_lt_last i, ?_⟩
        rw [snocZero_val, snocZero_val, extendLast_last, extendLast_castSucc]
        rcases fin_two_eq_zero_or_one (u.val i) with h0 | h1
        · exact absurd h0 hi.2
        · rw [h1]
          decide
      · intro i₁ _ i₂ _ heq
        exact Fin.castSucc_injective n (congrArg Prod.fst heq)
      · intro p hp
        simp only [Finset.mem_filter, mem_invSet, not_not] at hp
        have hy : p.2 = Fin.last n := hp.2
        have hxlt : (p.1 : ℕ) < n := by
          have hlt := Fin.lt_def.mp hp.1.1
          rw [hy, Fin.val_last] at hlt
          exact hlt
        refine ⟨⟨p.1.val, hxlt⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hcx : Fin.castSucc ⟨p.1.val, hxlt⟩ = p.1 := Fin.ext (Fin.val_castSucc _)
          have hval := hp.1.2
          rw [snocZero_val, snocZero_val, hy, extendLast_last, ← hcx, extendLast_castSucc] at hval
          intro h0
          rw [h0] at hval
          exact lt_irrefl 0 hval
        · exact Prod.ext (Fin.ext (Fin.val_castSucc _)) hy.symm
    have hcompl := card_filter_split (Finset.univ : Finset (Fin n)) (fun i : Fin n ↦ u.val i = 0)
    rw [Finset.card_fin, u.property] at hcompl
    rw [hbij]
    omega
  rw [h1, h2]

/-- Inversion generating function of binary words: over any commutative semiring `A`,
$\sum_{w \in \mathcal{W}_{n, k}} q^{\mathrm{inv}(w)} = \binom{n}{k}_q$. -/
theorem sum_pow_invCount_eq_qBinom {A : Type*} [CommSemiring A] (q : A) (n k : ℕ) :
    ∑ w : BitWord n k, q ^ w.invCount = qBinom q n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero =>
      let w₀ : BitWord 0 0 := ⟨Fin.elim0, by simp⟩
      have huniq : (Finset.univ : Finset (BitWord 0 0)) = {w₀} := by
        ext w
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        apply ext
        intro i
        exact Fin.elim0 i
      have hinv0 : w₀.invCount = 0 := by simp [invCount_def, invSet_def]
      rw [huniq, Finset.sum_singleton, hinv0, pow_zero, qBinom_zero_right]
    | succ r =>
      have hemp : IsEmpty (BitWord 0 (r + 1)) := ⟨fun w ↦ by have := w.property; simp at this⟩
      simp
  | succ n ih =>
    rcases lt_or_ge (n + 1) k with hgt | hle
    · have hemp : IsEmpty (BitWord (n + 1) k) := ⟨fun w ↦ by
        have hle_card : (Finset.univ.filter fun i : Fin (n + 1) ↦ w.val i = 0).card ≤ n + 1 :=
          (Finset.card_filter_le _ _).trans (by rw [Finset.card_fin])
        have hw := w.property
        omega⟩
      rw [Fintype.sum_empty, qBinom_eq_zero_of_lt q hgt]
    · cases k with
      | zero =>
        let w₁ : BitWord (n + 1) 0 := ⟨fun _ ↦ 1, by simp⟩
        have huniq : (Finset.univ : Finset (BitWord (n + 1) 0)) = {w₁} := by
          ext w
          simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
          apply ext
          intro i
          have hw0 : Finset.univ.filter (fun j : Fin (n + 1) ↦ w.val j = 0) = ∅ :=
            Finset.card_eq_zero.mp w.property
          rcases fin_two_eq_zero_or_one (w.val i) with h0 | h1
          · have hmem : i ∈ Finset.univ.filter (fun j : Fin (n + 1) ↦ w.val j = 0) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ i, h0⟩
            rw [hw0] at hmem
            simp at hmem
          · exact h1
        have hinv1 : w₁.invCount = 0 := by
          rw [invCount_def, invSet_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro p _
          change ¬ (p.1 < p.2 ∧ (1 : Fin 2) < 1)
          simp
        rw [huniq, Finset.sum_singleton, hinv1, pow_zero, qBinom_zero_right]
      | succ r =>
        have hr : r ≤ n := Nat.le_of_succ_le_succ hle
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun w : BitWord (n + 1) (r + 1) ↦ w.val (Fin.last n) = 1)]
        have hsum1 :
            (∑ w ∈ Finset.univ.filter (fun w : BitWord (n + 1) (r + 1) ↦ w.val (Fin.last n) = 1),
                q ^ w.invCount) =
              ∑ u : BitWord n (r + 1), q ^ u.invCount := by
          symm
          refine Finset.sum_bij (fun u _ ↦ appendOnesEmb n 1 (r + 1) u) ?_ ?_ ?_ ?_
          · intro u _
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            rw [appendOnesEmb_val]
            simp
          · intro u₁ _ u₂ _ heq
            exact (appendOnesEmb n 1 (r + 1)).injective heq
          · intro w hw
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
            have hinit : (Finset.univ.filter fun j : Fin n ↦ initWord w.val j = 0).card =
                r + 1 := by
              have hc := card_filter_zero_extendLast (initWord w.val) (w.val (Fin.last n))
              have hfun : extendLast (initWord w.val) (w.val (Fin.last n)) = w.val :=
                funext (extendLast_initWord w.val)
              rw [hfun, w.property, hw] at hc
              simpa using hc.symm
            let u : BitWord n (r + 1) := ⟨initWord w.val, hinit⟩
            refine ⟨u, Finset.mem_univ u, ?_⟩
            apply ext
            intro i
            rw [appendOnesEmb_val]
            have hext := extendLast_initWord w.val i
            rw [hw] at hext
            exact hext
          · intro u _
            rw [invCount_appendOnesEmb]
        have hsum0 :
            (∑ w ∈ Finset.univ.filter (fun w : BitWord (n + 1) (r + 1) ↦ ¬ w.val (Fin.last n) = 1),
                q ^ w.invCount) =
              q ^ (n - r) * ∑ u : BitWord n r, q ^ u.invCount := by
          rw [Finset.mul_sum]
          symm
          refine Finset.sum_bij (fun u _ ↦ snocZero u) ?_ ?_ ?_ ?_
          · intro u _
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            rw [snocZero_val, extendLast_last]
            decide
          · intro u₁ _ u₂ _ heq
            apply ext
            intro j
            have hj := congrFun (congrArg Subtype.val heq) (Fin.castSucc j)
            simpa [snocZero_val, extendLast_castSucc] using hj
          · intro w hw
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
            have hw0 : w.val (Fin.last n) = 0 := by
              rcases fin_two_eq_zero_or_one (w.val (Fin.last n)) with h0 | h1
              · exact h0
              · exact absurd h1 hw
            have hinit : (Finset.univ.filter fun j : Fin n ↦ initWord w.val j = 0).card = r := by
              have hc := card_filter_zero_extendLast (initWord w.val) (w.val (Fin.last n))
              have hfun : extendLast (initWord w.val) (w.val (Fin.last n)) = w.val :=
                funext (extendLast_initWord w.val)
              rw [hfun, w.property, hw0] at hc
              simp only [↓reduceIte] at hc
              omega
            let u : BitWord n r := ⟨initWord w.val, hinit⟩
            refine ⟨u, Finset.mem_univ u, ?_⟩
            apply ext
            intro i
            rw [snocZero_val]
            have hext := extendLast_initWord w.val i
            rw [hw0] at hext
            exact hext
          · intro u _
            rw [invCount_snocZero hr, pow_add, mul_comm]
        rw [hsum1, hsum0, ih (r + 1), ih r, qBinom_succ_succ']

/-- Polynomial inversion generating function over any semiring `R`:
$\sum_{w \in \mathcal{W}_{n, k}} X^{\mathrm{inv}(w)} = \binom{n}{k}_X$ in $R[X]$. -/
theorem sum_X_pow_invCount_eq_polyQBinom (R : Type*) [Semiring R] (n k : ℕ) :
    (∑ w : BitWord n k, (Polynomial.X : R[X]) ^ w.invCount) = polyQBinom R n k := by
  have hN := sum_pow_invCount_eq_qBinom (Polynomial.X : ℕ[X]) n k
  simpa only [← polyQBinom_def, map_polyQBinom, Polynomial.map_sum, Polynomial.map_pow,
    Polynomial.map_X] using
    congrArg (Polynomial.map (Nat.castRingHom R)) hN

end BitWord

/-- Upper-index coefficientwise monotonicity of Gaussian polynomials in $\mathbb{Z}[X]$:
$\binom{i}{m}_X \le_{\mathrm{coeff}} \binom{i + k}{m}_X$ for all $i, k, m \in \mathbb{N}$. -/
theorem polyQBinom_coeffLe_add_left (i k m : ℕ) :
    (polyQBinom ℤ i m).CoeffLe (polyQBinom ℤ (i + k) m) := by
  rw [Polynomial.coeffLe_iff]
  intro d
  rw [← BitWord.sum_X_pow_invCount_eq_polyQBinom ℤ i m,
    ← BitWord.sum_X_pow_invCount_eq_polyQBinom ℤ (i + k) m,
    Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
  calc
    ∑ w ∈ (Finset.univ : Finset (BitWord i m)), ((Polynomial.X : ℤ[X]) ^ w.invCount).coeff d
      = ∑ w ∈ (Finset.univ : Finset (BitWord i m)),
          ((Polynomial.X : ℤ[X]) ^ (BitWord.appendOnesEmb i k m w).invCount).coeff d := by
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [BitWord.invCount_appendOnesEmb]
    _ = ∑ u ∈ (Finset.univ : Finset (BitWord i m)).map (BitWord.appendOnesEmb i k m),
          ((Polynomial.X : ℤ[X]) ^ u.invCount).coeff d :=
        (Finset.sum_map _ (BitWord.appendOnesEmb i k m)
          (fun u ↦ ((Polynomial.X : ℤ[X]) ^ u.invCount).coeff d)).symm
    _ ≤ ∑ u ∈ (Finset.univ : Finset (BitWord (i + k) m)),
          ((Polynomial.X : ℤ[X]) ^ u.invCount).coeff d := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun u _ _ ↦ ?_
        rw [Polynomial.coeff_X_pow]
        split_ifs <;> omega

/-- Upper-index coefficientwise monotonicity of integer-lower-index Gaussian polynomials in
$\mathbb{Z}[X]$: $\binom{i}{m}_X \le_{\mathrm{coeff}} \binom{i + k}{m}_X$ for all
$i, k \in \mathbb{N}$ and $m \in \mathbb{Z}$. -/
theorem polyQBinomInt_coeffLe_add_left (i k : ℕ) (m : ℤ) :
    (polyQBinomInt ℤ i m).CoeffLe (polyQBinomInt ℤ (i + k) m) := by
  rw [polyQBinomInt_def, polyQBinomInt_def, qBinomInt_def, qBinomInt_def]
  split_ifs
  · exact polyQBinom_coeffLe_add_left i k m.toNat
  · exact Polynomial.CoeffLe.refl 0

end BitWordModel

end QAnalogue
