module

public import PaperLib.NumberTheory.LehmerSequence.Defs
public import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# Balancing Numbers, Balancing-Like Sequences, and Strong Divisibility

This module develops the arithmetic and algebraic foundations of classical **balancing numbers**
`PaperLib.Nat.IsBalancingNumber`, parametric **balancing-like sequences**
`PaperLib.Int.balancingLikeSeq`, and their **companion sequences**
`PaperLib.Int.balancingCompanionSeq` (also known as Lucas-balancing-like doubled sequences).

1. **Balancing numbers (`namespace PaperLib.Nat`)**: A positive integer $B \ge 1$ is a balancing
   number if $\sum_{j=1}^{B-1} j = \sum_{k=B+1}^{R} k$ for some balancer $R \ge B$. Evaluating both
   interval sums shows that this equality holds if and only if $8 B^2 + 1 = (2 R + 1)^2$, so $B$
   is a balancing number if and only if $B \ge 1$ and $8 B^2 + 1$ is a perfect square, illustrated
   by the positive benchmarks $B \in \{1, 6, 35\}$ and negative benchmarks $B \in \{0, 2\}$.
2. **Balancing-like and companion sequences (`namespace PaperLib.Int`)**: For $A \in \mathbb{Z}$,
   the sequences $x_n = \mathrm{balancingLikeSeq}\ A\ n$ and
   $y_n = \mathrm{balancingCompanionSeq}\ A\ n$ satisfy $x_0 = 0$, $x_1 = 1$,
   $x_{n+2} = A x_{n+1} - x_n$ and $y_0 = 2$, $y_1 = A$, $y_{n+2} = A y_{n+1} - y_n$. They agree
   with `homBinaryRec A (-1) 1 n` and with evaluations of the rescaled Chebyshev polynomials
   `Polynomial.Chebyshev.S` and `Polynomial.Chebyshev.C` at $A$, specialize at $A = 2$ to
   $x_n = n$ and $y_n = 2$, and satisfy the product-to-sum formula
   $y_m y_k = y_{m+k} + y_{|m-k|}$.
3. **Algebraic identities, monotonicity, and classical specialization**: Over $\mathbb{Z}$, the
   balancing-like sequence satisfies Cassini's identity $x_{n+1}^2 - x_{n+2} x_n = 1$ (hence
   consecutive terms are coprime), the index-addition formulas
   $x_{m+n+1} = x_{m+1} x_{n+1} - x_m x_n$ and $x_{m+n} = x_m x_{n+1} - x_{m-1} x_n$ ($m \ge 1$),
   and the Pell identity $(A^2 - 4) x_n^2 + 4 = y_n^2$ (making
   $\frac{A^2 - 4}{4} x_n^2 + 1 = (y_n / 2)^2$ a rational square). For $A \ge 2$, $(x_n)_{n \ge 0}$
   is nonnegative and strictly increasing with $(A - 1) x_{n+1} < x_{n+2}$, and $y_n \ge 2$. At
   $A = 6$, $y_n$ is always even and $|x_n|$ is a classical balancing number for every $n \ge 1$.
4. **Strong divisibility**: For every $A \in \mathbb{Z}$, divisibility of indices $d \mid n$
   implies $x_d \mid x_n$, and $\gcd(x_m, x_n) = |x_{\gcd(m, n)}|$ for all $m, n \in \mathbb{N}$
   (with $\mathbb{Z}$-cast equal to $x_{\gcd(m, n)}$ whenever $A \ge 2$).

## Main definitions

* `PaperLib.Nat.IsBalancingNumber`: predicate defining classical balancing numbers via
  interval-sum balance.
* `PaperLib.Int.balancingLikeSeq`, `PaperLib.Int.balancingCompanionSeq`: integer balancing-like
  and companion recurrence sequences.

## Main results

* `PaperLib.Nat.balancing_sum_eq_iff_sq`, `PaperLib.Nat.isBalancingNumber_iff_isSquare`,
  `PaperLib.Nat.IsBalancingNumber.isSquare_eight_mul_sq_add_one`: square characterization
  $8 B^2 + 1 = (2 R + 1)^2$, together with benchmark checks `PaperLib.Nat.isBalancingNumber_one`,
  `PaperLib.Nat.isBalancingNumber_six`, `PaperLib.Nat.isBalancingNumber_thirtyFive`,
  `PaperLib.Nat.not_isBalancingNumber_zero`, and `PaperLib.Nat.not_isBalancingNumber_two`.
* `PaperLib.Int.balancingLikeSeq_eq_homBinaryRec`,
  `PaperLib.Int.balancingLikeSeq_eq_eval_chebyshev_S`,
  `PaperLib.Int.balancingCompanionSeq_eq_eval_chebyshev_C`,
  `PaperLib.Int.balancingCompanionSeq_mul`, `PaperLib.Int.balancingLikeSeq_at_two`,
  `PaperLib.Int.balancingCompanionSeq_at_two`: bridges to `homBinaryRec` and rescaled Chebyshev
  polynomials, companion product-to-sum formula, and $A = 2$ evaluations.
* `PaperLib.Int.balancingLikeSeq_sq_sub_mul`, `PaperLib.Int.isCoprime_balancingLikeSeq_succ`,
  `PaperLib.Int.balancingLikeSeq_add_add_one`, `PaperLib.Int.balancingLikeSeq_add`,
  `PaperLib.Int.pell_balancingLikeSeq`,
  `PaperLib.Int.isSquare_rat_mul_balancingLikeSeq_sq_add_one`: Cassini, coprimality, addition,
  and Pell identities.
* `PaperLib.Int.balancingLikeSeq_nonneg`, `PaperLib.Int.balancingLikeSeq_pos`,
  `PaperLib.Int.strictMono_balancingLikeSeq`, `PaperLib.Int.balancingLikeSeq_eq_zero_iff`,
  `PaperLib.Int.sub_one_mul_balancingLikeSeq_lt`, `PaperLib.Int.two_le_balancingCompanionSeq`:
  positivity, strict monotonicity, and growth bounds for $A \ge 2$.
* `PaperLib.Int.even_balancingCompanionSeq_six`,
  `PaperLib.Int.isBalancingNumber_natAbs_balancingLikeSeq_six`: bridge from $A = 6$ to classical
  balancing numbers.
* `PaperLib.Int.balancingLikeSeq_dvd_of_dvd`, `PaperLib.Int.gcd_balancingLikeSeq`,
  `PaperLib.Int.natCast_gcd_balancingLikeSeq`: index divisibility and strong divisibility.

## References

* A. Behera and G. K. Panda, *On the square roots of triangular numbers*, The Fibonacci Quarterly
  37 (1999), 98–105.
* G. K. Panda and P. K. Ray, *Cobalancing numbers and cobalancers*, Int. J. Math. Math. Sci.
  2005 (2005), 1189–1200, DOI: `10.1155/ijmms.2005.1189`.
* G. K. Panda, *Sequence balancing and cobalancing numbers*, The Fibonacci Quarterly 45 (2007),
  265–271, DOI: `10.1080/00150517.2007.12428219`.
* G. K. Panda and S. S. Rout, *A class of recurrent sequences exhibiting some exciting properties
  of balancing numbers*, World Acad. Sci. Eng. Technol. 6 (2012), 164–166.
* G. Everest, A. van der Poorten, I. Shparlinski, and T. Ward, *Recurrence Sequences*,
  Mathematical Surveys and Monographs 104, AMS, 2003, DOI: `10.1090/surv/104`.
* Bijan Kumar Patel, Prashant Tiwari, *Diophantine Equation with Balancing-like Sequences
  Associated to the Pillai-Tijdeman-type Problem*, arXiv:2105.15127 (2021) (source licensed
  under CC BY 4.0).
-/

public section

namespace PaperLib.Nat

/-! ### Classical balancing numbers -/

/-- A natural number $B$ is a **balancing number** if $B \ge 1$ and there exists a balancer
$R \ge B$ such that $\sum_{j=1}^{B-1} j = \sum_{k=B+1}^{R} k$. -/
@[expose]
def IsBalancingNumber (B : ℕ) : Prop :=
  1 ≤ B ∧ ∃ R : ℕ, B ≤ R ∧ ∑ j ∈ Finset.Icc 1 (B - 1), j = ∑ k ∈ Finset.Icc (B + 1) R, k

/-- Defining formula for `PaperLib.Nat.IsBalancingNumber`. -/
theorem isBalancingNumber_def (B : ℕ) :
    IsBalancingNumber B =
      (1 ≤ B ∧ ∃ R : ℕ, B ≤ R ∧
        ∑ j ∈ Finset.Icc 1 (B - 1), j = ∑ k ∈ Finset.Icc (B + 1) R, k) := rfl

/-- Unfolding characterization of `PaperLib.Nat.IsBalancingNumber`. -/
@[grind =]
theorem isBalancingNumber_iff (B : ℕ) :
    IsBalancingNumber B ↔
      1 ≤ B ∧ ∃ R : ℕ, B ≤ R ∧
        ∑ j ∈ Finset.Icc 1 (B - 1), j = ∑ k ∈ Finset.Icc (B + 1) R, k := Iff.rfl

private lemma two_mul_sum_Icc_one (n : ℕ) :
    2 * ∑ j ∈ Finset.Icc 1 n, j = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]
    ring

private lemma two_mul_sum_Icc_succ_left {B R : ℕ} (hBR : B ≤ R) :
    2 * ∑ k ∈ Finset.Icc (B + 1) R, k + B * (B + 1) = R * (R + 1) := by
  induction R, hBR using _root_.Nat.le_induction with
  | base => simp
  | succ R hBR ih =>
    rw [Finset.sum_Icc_succ_top (by omega), mul_add, add_right_comm, ih]
    ring

/-- For natural numbers $1 \le B \le R$, the interval-sum balance equation
$\sum_{j=1}^{B-1} j = \sum_{k=B+1}^{R} k$ holds if and only if $8 B^2 + 1 = (2 R + 1)^2$. -/
theorem balancing_sum_eq_iff_sq {B R : ℕ} (hB : 1 ≤ B) (hBR : B ≤ R) :
    ∑ j ∈ Finset.Icc 1 (B - 1), j = ∑ k ∈ Finset.Icc (B + 1) R, k ↔
      8 * B ^ 2 + 1 = (2 * R + 1) ^ 2 := by
  obtain ⟨m, rfl⟩ := _root_.Nat.exists_eq_add_of_le' hB
  have hleft := two_mul_sum_Icc_one m
  have hright := two_mul_sum_Icc_succ_left hBR
  simp only [_root_.Nat.add_sub_cancel]
  constructor <;> intro h <;> nlinarith

/-- A natural number $B$ is a balancing number if and only if $1 \le B$ and $8 B^2 + 1$ is a
perfect square in $\mathbb{N}$. -/
theorem isBalancingNumber_iff_isSquare (B : ℕ) :
    IsBalancingNumber B ↔ 1 ≤ B ∧ IsSquare (8 * B ^ 2 + 1) := by
  rw [isBalancingNumber_iff]
  refine ⟨fun ⟨hB, R, hBR, hsum⟩ ↦ ⟨hB, 2 * R + 1, ?_⟩, fun ⟨hB, r, hr⟩ ↦ ⟨hB, ?_⟩⟩
  · rw [← sq]
    exact (balancing_sum_eq_iff_sq hB hBR).mp hsum
  · have hodd : r % 2 = 1 := by
      rcases _root_.Nat.mod_two_eq_zero_or_one r with hr0 | hr1
      · exfalso
        have hmul : (r * r) % 2 = 0 := by rw [_root_.Nat.mul_mod, hr0]
        omega
      · exact hr1
    let R : ℕ := r / 2
    have hr_eq : r = 2 * R + 1 := by omega
    have hsq : 8 * B ^ 2 + 1 = (2 * R + 1) ^ 2 := by rw [hr, hr_eq, sq]
    have hBR : B ≤ R := by
      by_contra! hlt
      nlinarith
    exact ⟨R, hBR, (balancing_sum_eq_iff_sq hB hBR).mpr hsq⟩

/-- Every balancing number $B$ satisfies `IsSquare (8 * B ^ 2 + 1)`. -/
theorem IsBalancingNumber.isSquare_eight_mul_sq_add_one {B : ℕ} (hB : IsBalancingNumber B) :
    IsSquare (8 * B ^ 2 + 1) :=
  ((isBalancingNumber_iff_isSquare B).mp hB).2

/-- $1$ is a balancing number (with balancer $R = 1$). -/
theorem isBalancingNumber_one : IsBalancingNumber 1 :=
  (isBalancingNumber_iff_isSquare 1).mpr ⟨le_rfl, 3, by norm_num⟩

/-- $6$ is a balancing number (with balancer $R = 8$). -/
theorem isBalancingNumber_six : IsBalancingNumber 6 :=
  (isBalancingNumber_iff_isSquare 6).mpr ⟨by omega, 17, by norm_num⟩

/-- $35$ is a balancing number (with balancer $R = 49$). -/
theorem isBalancingNumber_thirtyFive : IsBalancingNumber 35 :=
  (isBalancingNumber_iff_isSquare 35).mpr ⟨by omega, 99, by norm_num⟩

/-- $0$ is not a balancing number because balancing numbers are positive. -/
theorem not_isBalancingNumber_zero : ¬ IsBalancingNumber 0 := by
  simp [isBalancingNumber_iff]

/-- $2$ is not a balancing number because $8 \cdot 2^2 + 1 = 33$ is not a square. -/
theorem not_isBalancingNumber_two : ¬ IsBalancingNumber 2 := by
  rw [isBalancingNumber_iff_isSquare]
  rintro ⟨-, r, hr⟩
  rcases le_or_gt r 5 with hle | hgt <;> nlinarith

end PaperLib.Nat

namespace PaperLib.Int

/-! ### Balancing-like and companion sequences -/

/-- The **balancing-like sequence** $(x_n)_{n \ge 0}$ over $\mathbb{Z}$ with integer parameter
$A \in \mathbb{Z}$, with $x_0 = 0$, $x_1 = 1$, and
$x_{n+2} = A x_{n+1} - x_n$. The executable definition advances the pair of consecutive
terms with `Nat.repeat`, whose runtime implementation is tail-recursive. -/
@[expose]
def balancingLikeSeq (A : ℤ) : ℕ → ℤ :=
  fun n ↦ (_root_.Nat.repeat (fun (p : ℤ × ℤ) ↦ (p.2, A * p.2 - p.1)) n (0, 1)).1

/-- Recurrence equation for `PaperLib.Int.balancingLikeSeq`. -/
theorem balancingLikeSeq_def (A : ℤ) (n : ℕ) :
    balancingLikeSeq A n =
      match n with
      | 0 => 0
      | 1 => 1
      | n + 2 => A * balancingLikeSeq A (n + 1) - balancingLikeSeq A n := by
  rcases n with _ | _ | n
  · change balancingLikeSeq A 0 = 0
    rfl
  · change balancingLikeSeq A 1 = 1
    rfl
  · change balancingLikeSeq A (n + 2) =
      A * balancingLikeSeq A (n + 1) - balancingLikeSeq A n
    rfl

/-- Initial value $x_0 = 0$ of `PaperLib.Int.balancingLikeSeq`. -/
@[simp, grind =]
theorem balancingLikeSeq_zero (A : ℤ) : balancingLikeSeq A 0 = 0 := rfl

/-- Initial value $x_1 = 1$ of `PaperLib.Int.balancingLikeSeq`. -/
@[simp, grind =]
theorem balancingLikeSeq_one (A : ℤ) : balancingLikeSeq A 1 = 1 := rfl

/-- Three-term recurrence $x_{n+2} = A x_{n+1} - x_n$ for `PaperLib.Int.balancingLikeSeq`. -/
@[simp, grind =]
theorem balancingLikeSeq_add_two (A : ℤ) (n : ℕ) :
    balancingLikeSeq A (n + 2) = A * balancingLikeSeq A (n + 1) - balancingLikeSeq A n := rfl

/-- Evaluation $x_2 = A$ of `PaperLib.Int.balancingLikeSeq`. -/
theorem balancingLikeSeq_two (A : ℤ) : balancingLikeSeq A 2 = A := by
  rw [show (2 : ℕ) = 0 + 2 from rfl, balancingLikeSeq_add_two, balancingLikeSeq_one,
    balancingLikeSeq_zero]
  ring

/-- Evaluation $x_3 = A^2 - 1$ of `PaperLib.Int.balancingLikeSeq`. -/
theorem balancingLikeSeq_three (A : ℤ) : balancingLikeSeq A 3 = A ^ 2 - 1 := by
  rw [show (3 : ℕ) = 1 + 2 from rfl, balancingLikeSeq_add_two, balancingLikeSeq_two,
    balancingLikeSeq_one]
  ring

/-- Evaluation $x_4 = A^3 - 2 A$ of `PaperLib.Int.balancingLikeSeq`. -/
theorem balancingLikeSeq_four (A : ℤ) : balancingLikeSeq A 4 = A ^ 3 - 2 * A := by
  rw [show (4 : ℕ) = 2 + 2 from rfl, balancingLikeSeq_add_two, balancingLikeSeq_three,
    balancingLikeSeq_two]
  ring

/-- The **balancing companion sequence** $(y_n)_{n \ge 0}$ over $\mathbb{Z}$ with integer parameter
$A \in \mathbb{Z}$, with $y_0 = 2$, $y_1 = A$, and
$y_{n+2} = A y_{n+1} - y_n$. Like `balancingLikeSeq`, this iterates the
consecutive pair with `Nat.repeat`. -/
@[expose]
def balancingCompanionSeq (A : ℤ) : ℕ → ℤ :=
  fun n ↦ (_root_.Nat.repeat (fun (p : ℤ × ℤ) ↦ (p.2, A * p.2 - p.1)) n (2, A)).1

/-- Recurrence equation for `PaperLib.Int.balancingCompanionSeq`. -/
theorem balancingCompanionSeq_def (A : ℤ) (n : ℕ) :
    balancingCompanionSeq A n =
      match n with
      | 0 => 2
      | 1 => A
      | n + 2 => A * balancingCompanionSeq A (n + 1) - balancingCompanionSeq A n := by
  rcases n with _ | _ | n
  · change balancingCompanionSeq A 0 = 2
    rfl
  · change balancingCompanionSeq A 1 = A
    rfl
  · change balancingCompanionSeq A (n + 2) =
      A * balancingCompanionSeq A (n + 1) - balancingCompanionSeq A n
    rfl

/-- Initial value $y_0 = 2$ of `PaperLib.Int.balancingCompanionSeq`. -/
@[simp, grind =]
theorem balancingCompanionSeq_zero (A : ℤ) : balancingCompanionSeq A 0 = 2 := rfl

/-- Initial value $y_1 = A$ of `PaperLib.Int.balancingCompanionSeq`. -/
@[simp, grind =]
theorem balancingCompanionSeq_one (A : ℤ) : balancingCompanionSeq A 1 = A := rfl

/-- Three-term recurrence $y_{n+2} = A y_{n+1} - y_n$ for `PaperLib.Int.balancingCompanionSeq`. -/
@[simp, grind =]
theorem balancingCompanionSeq_add_two (A : ℤ) (n : ℕ) :
    balancingCompanionSeq A (n + 2) =
      A * balancingCompanionSeq A (n + 1) - balancingCompanionSeq A n := rfl

/-- Evaluation $y_2 = A^2 - 2$ of `PaperLib.Int.balancingCompanionSeq`. -/
theorem balancingCompanionSeq_two (A : ℤ) : balancingCompanionSeq A 2 = A ^ 2 - 2 := by
  rw [show (2 : ℕ) = 0 + 2 from rfl, balancingCompanionSeq_add_two, balancingCompanionSeq_one,
    balancingCompanionSeq_zero]
  ring

/-- Evaluation $y_3 = A^3 - 3 A$ of `PaperLib.Int.balancingCompanionSeq`. -/
theorem balancingCompanionSeq_three (A : ℤ) : balancingCompanionSeq A 3 = A ^ 3 - 3 * A := by
  rw [show (3 : ℕ) = 1 + 2 from rfl, balancingCompanionSeq_add_two, balancingCompanionSeq_two,
    balancingCompanionSeq_one]
  ring

/-! ### Bridges to homogeneous binary recurrences and Chebyshev polynomials -/

/-- `PaperLib.Int.balancingLikeSeq A` coincides with the homogeneous binary recurrence
`homBinaryRec A (-1) 1`. -/
theorem balancingLikeSeq_eq_homBinaryRec (A : ℤ) (n : ℕ) :
    balancingLikeSeq A n = homBinaryRec A (-1) 1 n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    rw [balancingLikeSeq_add_two, homBinaryRec_add_two, ih0, ih1]
    ring

/-- `PaperLib.Int.balancingLikeSeq A n` equals the rescaled Chebyshev polynomial of the second kind
`Polynomial.Chebyshev.S ℤ (n - 1)` evaluated at $A$. -/
theorem balancingLikeSeq_eq_eval_chebyshev_S (A : ℤ) (n : ℕ) :
    balancingLikeSeq A n = (Polynomial.Chebyshev.S ℤ ((n : ℤ) - 1)).eval A := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    rw [balancingLikeSeq_add_two, ih0, ih1,
      show ((n + 2 : ℕ) : ℤ) - 1 = ((n : ℤ) - 1) + 2 by omega,
      show ((n + 1 : ℕ) : ℤ) - 1 = ((n : ℤ) - 1) + 1 by omega,
      Polynomial.Chebyshev.S_add_two, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X]

/-- `PaperLib.Int.balancingCompanionSeq A n` equals the rescaled Chebyshev polynomial of the
first kind `Polynomial.Chebyshev.C ℤ n` evaluated at $A$. -/
theorem balancingCompanionSeq_eq_eval_chebyshev_C (A : ℤ) (n : ℕ) :
    balancingCompanionSeq A n = (Polynomial.Chebyshev.C ℤ n).eval A := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    rw [balancingCompanionSeq_add_two, ih0, ih1,
      show ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 by omega,
      show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by omega,
      Polynomial.Chebyshev.C_add_two, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X]

/-- Product-to-sum identity $y_m y_k = y_{m+k} + y_{|m-k|}$ for
`PaperLib.Int.balancingCompanionSeq`. -/
theorem balancingCompanionSeq_mul (A : ℤ) (m k : ℕ) :
    balancingCompanionSeq A m * balancingCompanionSeq A k =
      balancingCompanionSeq A (m + k) +
        balancingCompanionSeq A (Int.natAbs ((m : ℤ) - (k : ℤ))) := by
  rw [balancingCompanionSeq_eq_eval_chebyshev_C, balancingCompanionSeq_eq_eval_chebyshev_C,
    balancingCompanionSeq_eq_eval_chebyshev_C, balancingCompanionSeq_eq_eval_chebyshev_C,
    Polynomial.Chebyshev.C_natAbs, Nat.cast_add, ← Polynomial.eval_mul, ← Polynomial.eval_add,
    Polynomial.Chebyshev.C_mul_C]

/-- At the degenerate parameter $A = 2$, `PaperLib.Int.balancingLikeSeq 2 n` equals $n$. -/
@[simp]
theorem balancingLikeSeq_at_two (n : ℕ) : balancingLikeSeq 2 n = n := by
  simp [balancingLikeSeq_eq_eval_chebyshev_S]

/-- At the degenerate parameter $A = 2$, `PaperLib.Int.balancingCompanionSeq 2 n` is
constantly $2$. -/
@[simp]
theorem balancingCompanionSeq_at_two (n : ℕ) : balancingCompanionSeq 2 n = 2 := by
  rw [balancingCompanionSeq_eq_eval_chebyshev_C, Polynomial.Chebyshev.C_eval_two]

/-! ### Algebraic identities -/

/-- Cassini-type determinant identity $x_{n+1}^2 - x_{n+2} x_n = 1$ for
`PaperLib.Int.balancingLikeSeq`. -/
theorem balancingLikeSeq_sq_sub_mul (A : ℤ) (n : ℕ) :
    balancingLikeSeq A (n + 1) ^ 2 - balancingLikeSeq A (n + 2) * balancingLikeSeq A n = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show n + 1 + 2 = (n + 1) + 2 from rfl, balancingLikeSeq_add_two A (n + 1)]
    have hrec := balancingLikeSeq_add_two A n
    linear_combination ih + balancingLikeSeq A (n + 2) * hrec

/-- Consecutive terms $x_{n+1}$ and $x_n$ of `PaperLib.Int.balancingLikeSeq` are coprime
in $\mathbb{Z}$. -/
theorem isCoprime_balancingLikeSeq_succ (A : ℤ) (n : ℕ) :
    IsCoprime (balancingLikeSeq A (n + 1)) (balancingLikeSeq A n) :=
  ⟨balancingLikeSeq A (n + 1), -balancingLikeSeq A (n + 2), by
    linear_combination balancingLikeSeq_sq_sub_mul A n⟩

/-- Shifted index-addition identity $x_{m+n+1} = x_{m+1} x_{n+1} - x_m x_n$ for
`PaperLib.Int.balancingLikeSeq`. -/
theorem balancingLikeSeq_add_add_one (A : ℤ) (m n : ℕ) :
    balancingLikeSeq A (m + n + 1) =
      balancingLikeSeq A (m + 1) * balancingLikeSeq A (n + 1) -
        balancingLikeSeq A m * balancingLikeSeq A n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [show m + 1 + 1 = m + 2 from rfl, balancingLikeSeq_add_two, balancingLikeSeq_two,
      balancingLikeSeq_one]
    ring
  | more n ih0 ih1 =>
    rw [show m + (n + 1) + 1 = m + n + 1 + 1 by omega] at ih1
    rw [show m + (n + 2) + 1 = (m + n + 1) + 2 by omega, balancingLikeSeq_add_two, ih1, ih0,
      show n + 2 + 1 = (n + 1) + 2 from rfl, balancingLikeSeq_add_two A (n + 1),
      balancingLikeSeq_add_two A n]
    ring

/-- Index-addition identity $x_{m+n} = x_m x_{n+1} - x_{m-1} x_n$ for
`PaperLib.Int.balancingLikeSeq` when $m \ge 1$. -/
theorem balancingLikeSeq_add {A : ℤ} {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    balancingLikeSeq A (m + n) =
      balancingLikeSeq A m * balancingLikeSeq A (n + 1) -
        balancingLikeSeq A (m - 1) * balancingLikeSeq A n := by
  simpa only [show m - 1 + n + 1 = m + n by omega, show m - 1 + 1 = m by omega] using
    balancingLikeSeq_add_add_one A (m - 1) n

/-- Pell identity $(A^2 - 4) x_n^2 + 4 = y_n^2$ relating `PaperLib.Int.balancingLikeSeq` and
`PaperLib.Int.balancingCompanionSeq`. -/
theorem pell_balancingLikeSeq (A : ℤ) (n : ℕ) :
    (A ^ 2 - 4) * balancingLikeSeq A n ^ 2 + 4 = balancingCompanionSeq A n ^ 2 := by
  rw [balancingLikeSeq_eq_eval_chebyshev_S, balancingCompanionSeq_eq_eval_chebyshev_C]
  have hC := congrArg (Polynomial.eval A) (Polynomial.Chebyshev.C_eq_S_sub_X_mul_S ℤ n)
  have hS := congrArg (Polynomial.eval A) (Polynomial.Chebyshev.S_sq_add_S_sq ℤ ((n : ℤ) - 1))
  rw [sub_add_cancel] at hS
  simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_one] at hC hS
  set s0 := (Polynomial.Chebyshev.S ℤ ((n : ℤ) - 1)).eval A
  set s1 := (Polynomial.Chebyshev.S ℤ (n : ℤ)).eval A
  set c1 := (Polynomial.Chebyshev.C ℤ (n : ℤ)).eval A
  linear_combination -4 * hS - (c1 + 2 * s1 - A * s0) * hC

/-- Over $\mathbb{Q}$, $\frac{A^2 - 4}{4} x_n^2 + 1$ is always a square, witnessed by $y_n / 2$. -/
theorem isSquare_rat_mul_balancingLikeSeq_sq_add_one (A : ℤ) (n : ℕ) :
    IsSquare (((A : ℚ) ^ 2 - 4) / 4 * (balancingLikeSeq A n : ℚ) ^ 2 + 1) := by
  have hpell :
      (((A ^ 2 - 4) * balancingLikeSeq A n ^ 2 + 4 : ℤ) : ℚ) =
        ((balancingCompanionSeq A n ^ 2 : ℤ) : ℚ) :=
    congrArg Int.cast (pell_balancingLikeSeq A n)
  push_cast at hpell
  refine ⟨(balancingCompanionSeq A n : ℚ) / 2, ?_⟩
  linear_combination hpell / 4

/-! ### Positivity, monotonicity, and growth bounds -/

private lemma balancingLikeSeq_nonneg_and_lt_succ {A : ℤ} (hA : 2 ≤ A) (n : ℕ) :
    0 ≤ balancingLikeSeq A n ∧ balancingLikeSeq A n < balancingLikeSeq A (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hnn : 0 ≤ balancingLikeSeq A (n + 1) := by omega
    refine ⟨hnn, ?_⟩
    rw [balancingLikeSeq_add_two]
    have hmul : 0 ≤ (A - 2) * balancingLikeSeq A (n + 1) := mul_nonneg (by omega) hnn
    linarith

/-- For $A \ge 2$, every term $x_n$ of `PaperLib.Int.balancingLikeSeq A` is nonnegative. -/
theorem balancingLikeSeq_nonneg {A : ℤ} (hA : 2 ≤ A) (n : ℕ) :
    0 ≤ balancingLikeSeq A n :=
  (balancingLikeSeq_nonneg_and_lt_succ hA n).1

/-- For $A \ge 2$, `PaperLib.Int.balancingLikeSeq A` is strictly increasing on $\mathbb{N}$. -/
theorem strictMono_balancingLikeSeq {A : ℤ} (hA : 2 ≤ A) :
    StrictMono (balancingLikeSeq A) :=
  strictMono_nat_of_lt_succ fun n ↦ (balancingLikeSeq_nonneg_and_lt_succ hA n).2

/-- For $A \ge 2$ and $n \ge 1$, the term $x_n$ of `PaperLib.Int.balancingLikeSeq A` is
strictly positive. -/
theorem balancingLikeSeq_pos {A : ℤ} (hA : 2 ≤ A) {n : ℕ} (hn : 1 ≤ n) :
    0 < balancingLikeSeq A n := by
  simpa only [balancingLikeSeq_zero] using strictMono_balancingLikeSeq hA (by omega : 0 < n)

/-- For $A \ge 2$, `PaperLib.Int.balancingLikeSeq A n` vanishes if and only if $n = 0$. -/
theorem balancingLikeSeq_eq_zero_iff {A : ℤ} (hA : 2 ≤ A) (n : ℕ) :
    balancingLikeSeq A n = 0 ↔ n = 0 := by
  rw [← balancingLikeSeq_zero A, (strictMono_balancingLikeSeq hA).injective.eq_iff]

/-- For $A \ge 2$, every step of `PaperLib.Int.balancingLikeSeq A` satisfies
$(A - 1) x_{n+1} < x_{n+2}$. -/
theorem sub_one_mul_balancingLikeSeq_lt {A : ℤ} (hA : 2 ≤ A) (n : ℕ) :
    (A - 1) * balancingLikeSeq A (n + 1) < balancingLikeSeq A (n + 2) := by
  have hlt := (balancingLikeSeq_nonneg_and_lt_succ hA n).2
  rw [balancingLikeSeq_add_two]
  linarith

private lemma two_le_balancingCompanionSeq_and_le_succ {A : ℤ} (hA : 2 ≤ A) (n : ℕ) :
    2 ≤ balancingCompanionSeq A n ∧
      balancingCompanionSeq A n ≤ balancingCompanionSeq A (n + 1) := by
  induction n with
  | zero => simp [hA]
  | succ n ih =>
    have h2 : 2 ≤ balancingCompanionSeq A (n + 1) := by omega
    refine ⟨h2, ?_⟩
    rw [balancingCompanionSeq_add_two]
    have hmul : 0 ≤ (A - 2) * balancingCompanionSeq A (n + 1) := mul_nonneg (by omega) (by omega)
    linarith

/-- For $A \ge 2$, every term $y_n$ of `PaperLib.Int.balancingCompanionSeq A` satisfies
$2 \le y_n$. -/
theorem two_le_balancingCompanionSeq {A : ℤ} (hA : 2 ≤ A) (n : ℕ) :
    2 ≤ balancingCompanionSeq A n :=
  (two_le_balancingCompanionSeq_and_le_succ hA n).1

/-! ### Specialization at $A = 6$ to classical balancing numbers -/

/-- Every term of the classical companion sequence `PaperLib.Int.balancingCompanionSeq 6`
is even. -/
theorem even_balancingCompanionSeq_six (n : ℕ) :
    Even (balancingCompanionSeq 6 n) := by
  induction n using Nat.twoStepInduction with
  | zero => exact ⟨1, rfl⟩
  | one => exact ⟨3, rfl⟩
  | more n ih0 _ =>
    obtain ⟨k, hk⟩ := ih0
    exact ⟨3 * balancingCompanionSeq 6 (n + 1) - k, by
      rw [balancingCompanionSeq_add_two, hk]
      ring⟩

/-- For every $n \ge 1$, `|(PaperLib.Int.balancingLikeSeq 6 n)|` is a classical balancing
number. -/
theorem isBalancingNumber_natAbs_balancingLikeSeq_six {n : ℕ} (hn : 1 ≤ n) :
    Nat.IsBalancingNumber (balancingLikeSeq 6 n).natAbs := by
  rw [Nat.isBalancingNumber_iff_isSquare]
  have hpos : 0 < balancingLikeSeq 6 n := balancingLikeSeq_pos (by omega) hn
  refine ⟨by omega, ?_⟩
  obtain ⟨c, hc⟩ := even_balancingCompanionSeq_six n
  have hc2 : 2 ≤ balancingCompanionSeq 6 n := two_le_balancingCompanionSeq (by omega) n
  have hpell := pell_balancingLikeSeq 6 n
  rw [hc] at hpell
  have hsq_int : 8 * balancingLikeSeq 6 n ^ 2 + 1 = c * c := by linarith
  refine ⟨c.natAbs, Int.natCast_inj.mp ?_⟩
  push_cast
  rw [abs_of_pos hpos, abs_of_nonneg (by omega)]
  exact hsq_int

/-! ### Strong divisibility -/

/-- Index divisibility $d \mid n$ implies
`PaperLib.Int.balancingLikeSeq A d ∣ PaperLib.Int.balancingLikeSeq A n` for every
$A \in \mathbb{Z}$. -/
theorem balancingLikeSeq_dvd_of_dvd (A : ℤ) {d n : ℕ} (h : d ∣ n) :
    balancingLikeSeq A d ∣ balancingLikeSeq A n := by
  obtain ⟨k, rfl⟩ := h
  induction k with
  | zero => simp
  | succ k ih =>
    rcases eq_or_ne d 0 with rfl | hd
    · simp
    · have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd
      rw [Nat.mul_succ, add_comm, balancingLikeSeq_add hd1 (d * k)]
      exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_right ih _)

private lemma gcd_balancingLikeSeq_add_right (A : ℤ) {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    Int.gcd (balancingLikeSeq A m) (balancingLikeSeq A (m + k)) =
      Int.gcd (balancingLikeSeq A m) (balancingLikeSeq A k) := by
  refine Nat.dvd_antisymm ?_ ?_
  · rw [← Int.natCast_dvd_natCast, Int.dvd_coe_gcd_iff]
    have hd_m : (Int.gcd (balancingLikeSeq A m) (balancingLikeSeq A (m + k)) : ℤ) ∣
        balancingLikeSeq A m := Int.gcd_dvd_left _ _
    have hd_mk : (Int.gcd (balancingLikeSeq A m) (balancingLikeSeq A (m + k)) : ℤ) ∣
        balancingLikeSeq A (m + k) := Int.gcd_dvd_right _ _
    refine ⟨hd_m, ?_⟩
    have hprod : (Int.gcd (balancingLikeSeq A m) (balancingLikeSeq A (m + k)) : ℤ) ∣
        balancingLikeSeq A (m - 1) * balancingLikeSeq A k := by
      have heq : balancingLikeSeq A (m - 1) * balancingLikeSeq A k =
          balancingLikeSeq A m * balancingLikeSeq A (k + 1) - balancingLikeSeq A (m + k) := by
        rw [balancingLikeSeq_add hm k]
        ring
      rw [heq]
      exact dvd_sub (dvd_mul_of_dvd_left hd_m _) hd_mk
    have hcop : IsCoprime (balancingLikeSeq A m) (balancingLikeSeq A (m - 1)) := by
      simpa only [Nat.sub_add_cancel hm] using isCoprime_balancingLikeSeq_succ A (m - 1)
    obtain ⟨u, v, huv⟩ := hcop
    have hlin : balancingLikeSeq A k =
        u * balancingLikeSeq A k * balancingLikeSeq A m +
          v * (balancingLikeSeq A (m - 1) * balancingLikeSeq A k) := by
      linear_combination -balancingLikeSeq A k * huv
    rw [hlin]
    exact dvd_add (dvd_mul_of_dvd_right hd_m _) (dvd_mul_of_dvd_right hprod _)
  · rw [← Int.natCast_dvd_natCast, Int.dvd_coe_gcd_iff]
    have hd_m : (Int.gcd (balancingLikeSeq A m) (balancingLikeSeq A k) : ℤ) ∣
        balancingLikeSeq A m := Int.gcd_dvd_left _ _
    have hd_k : (Int.gcd (balancingLikeSeq A m) (balancingLikeSeq A k) : ℤ) ∣
        balancingLikeSeq A k := Int.gcd_dvd_right _ _
    refine ⟨hd_m, ?_⟩
    rw [balancingLikeSeq_add hm k]
    exact dvd_sub (dvd_mul_of_dvd_left hd_m _) (dvd_mul_of_dvd_right hd_k _)

/-- Strong divisibility for `PaperLib.Int.balancingLikeSeq`: for every $A \in \mathbb{Z}$ and all
$m, n \in \mathbb{N}$, $\gcd(x_m, x_n) = |x_{\gcd(m, n)}|$. -/
theorem gcd_balancingLikeSeq (A : ℤ) (m n : ℕ) :
    Int.gcd (balancingLikeSeq A m) (balancingLikeSeq A n) =
      (balancingLikeSeq A (Nat.gcd m n)).natAbs := by
  suffices h : ∀ s a b : ℕ, a + b = s →
      Int.gcd (balancingLikeSeq A a) (balancingLikeSeq A b) =
        (balancingLikeSeq A (Nat.gcd a b)).natAbs from
    h (m + n) m n rfl
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro a b hab
    rcases eq_or_ne a 0 with rfl | ha0
    · simp
    · rcases eq_or_ne b 0 with rfl | hb0
      · simp
      · have ha : 1 ≤ a := Nat.one_le_iff_ne_zero.mpr ha0
        have hb : 1 ≤ b := Nat.one_le_iff_ne_zero.mpr hb0
        rcases le_total a b with hab_le | hba_le
        · have hb_eq : b = a + (b - a) := by omega
          rw [hb_eq, gcd_balancingLikeSeq_add_right A ha (b - a),
            Nat.gcd_self_add_right, ih (a + (b - a)) (by omega) a (b - a) rfl]
        · have ha_eq : a = b + (a - b) := by omega
          rw [Int.gcd_comm, Nat.gcd_comm, ha_eq, gcd_balancingLikeSeq_add_right A hb (a - b),
            Nat.gcd_self_add_right, ih (b + (a - b)) (by omega) b (a - b) rfl]

/-- For $A \ge 2$, the $\mathbb{Z}$-cast of $\gcd(x_m, x_n)$ equals $x_{\gcd(m, n)}$. -/
theorem natCast_gcd_balancingLikeSeq {A : ℤ} (hA : 2 ≤ A) (m n : ℕ) :
    (Int.gcd (balancingLikeSeq A m) (balancingLikeSeq A n) : ℤ) =
      balancingLikeSeq A (Nat.gcd m n) := by
  rw [gcd_balancingLikeSeq, Int.natAbs_of_nonneg (balancingLikeSeq_nonneg hA (Nat.gcd m n))]

end PaperLib.Int
