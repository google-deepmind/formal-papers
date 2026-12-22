module

public import PaperLib.Analysis.QCalculus.TwinNumber
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Benaoum's Noncommutative $(q, h)$-Binomial Theorem

Benaoum's $(q, h)$-binomial calculus unifies Schützenberger's $q$-binomial expansion ($h = 0$)
and the classical Touchard--falling-factorial deformation ($q = 1$) for pairs of noncommuting
algebra elements satisfying $R S = q S R + h S^2$. Together with its homogeneous two-parameter
refinement $\binom{n}{r}_{q; a, b}$ and twin-basic post-quantum $(p, q, h)$-extension
$\binom{n}{r}_{p, q, h} = \binom{n}{r}_{q / p, h}$, this module proves deformed Pascal
recurrences, twin-basic ratio-scaling formulas, operator power-commutation laws, normal-ordered
noncommutative binomial expansions, and an explicit noncommutative $3 \times 3$ rational matrix
realization. All declarations in this module are proved under standard Lean axioms.

## Main declarations

- `QCalculus.qhBinom`, `QCalculus.qhHomogBinom`: Benaoum's $(q, h)$-binomial coefficient and
  homogeneous $(q; a, b)$-binomial coefficient over commutative semirings, with deformed Pascal
  recurrences (`QCalculus.qhBinom_succ_succ`, `QCalculus.qhHomogBinom_succ_succ`), homogeneity
  (`QCalculus.qhHomogBinom_smul_params`, `QCalculus.qhHomogBinom_mul_eq_pow_mul_qhBinom`), and
  ring-homomorphism preservation (`QCalculus.map_qhBinom`, `QCalculus.map_qhHomogBinom`).
- `QCalculus.pqhBinom`: twin-basic $(p, q, h)$-binomial coefficient over fields, with homogeneous
  rescaling (`QCalculus.qhHomogBinom_eq_pow_mul_qhBinom`) and $(p, q)$-reduction identities
  (`QCalculus.pqhBinom_eq_zpow_mul_pqBinom`, `QCalculus.pqhBinom_sub_eq_zpow_mul_pqBinom`).
- `QCalculus.mul_pow_of_qcomm_sq`, `QCalculus.add_smul_pow_of_qcomm_sq`,
  `QCalculus.add_pow_of_qcomm_sq`: right-power commutation identity and normal-ordered Benaoum
  binomial expansions for $(R + a T)^n$ and $(R + S)^n$ in associative $R$-algebras.
- `QCalculus.exists_noncomm_qcomm_sq_matrix`: genuine $3 \times 3$ rational matrix pair $(R, S)$
  with $S^2 \neq 0$, $R S \neq S R$, and $R S = 2 S R + 3 S^2$, plus rational evaluations.

## References

* Lahcen Oussi, *$(p, q)$-analogues of the generalized Touchard polynomials and Stirling
  numbers*, arXiv:2106.12935 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace QCalculus

/-! ### Benaoum $(q, h)$-binomial and homogeneous $(q; a, b)$-binomial coefficients -/

section BenaoumCoeffs

variable {R S : Type*} [CommSemiring R] [CommSemiring S]

/-- Benaoum's $(q, h)$-binomial coefficient
$\binom{n}{r}_{q, h} = \binom{n}{r}_q \prod_{i = 0}^{r - 1} (1 + h [i]_q)$ in `R`. -/
def qhBinom (q h : R) (n r : ℕ) : R :=
  QAnalogue.qBinom q n r * ∏ i ∈ Finset.range r, (1 + h * QAnalogue.qInt q i)

lemma qhBinom_def (q h : R) (n r : ℕ) : qhBinom q h n r =
    QAnalogue.qBinom q n r * ∏ i ∈ Finset.range r, (1 + h * QAnalogue.qInt q i) := by rfl

@[simp, grind =] lemma qhBinom_zero_right (q h : R) (n : ℕ) : qhBinom q h n 0 = 1 := by
  simp [qhBinom_def]

@[simp, grind =] lemma qhBinom_eq_zero_of_lt (q h : R) {n r : ℕ} (hnr : n < r) :
    qhBinom q h n r = 0 := by rw [qhBinom_def, QAnalogue.qBinom_eq_zero_of_lt q hnr, zero_mul]

/-- Diagonal evaluation $\binom{n}{n}_{q, h} = \prod_{i = 0}^{n - 1} (1 + h [i]_q)$ in `R`. -/
@[grind =] theorem qhBinom_self (q h : R) (n : ℕ) :
    qhBinom q h n n = ∏ i ∈ Finset.range n, (1 + h * QAnalogue.qInt q i) := by simp [qhBinom_def]

@[simp, grind =] lemma qhBinom_one_right (q h : R) (n : ℕ) :
    qhBinom q h n 1 = QAnalogue.qInt q n := by simp [qhBinom_def]

/-- Undeformed specialization $\binom{n}{r}_{q, 0} = \binom{n}{r}_q$ at $h = 0$ in `R`. -/
@[simp, grind =] theorem qhBinom_zero_h (q : R) (n r : ℕ) :
    qhBinom q 0 n r = QAnalogue.qBinom q n r := by simp [qhBinom_def]

/-- Classical $q = 1$ Touchard--Pochhammer specialization
$\binom{n}{r}_{1, h} = \binom{n}{r} \prod_{i = 0}^{r - 1} (1 + h i)$ in `R`. -/
theorem qhBinom_one_q (h : R) (n r : ℕ) :
    qhBinom 1 h n r = (Nat.choose n r : R) * ∏ i ∈ Finset.range r, (1 + h * (i : R)) := by
  simp [qhBinom_def]

/-- Classical $(q, h) = (1, 0)$ specialization $\binom{n}{r}_{1, 0} = \binom{n}{r}$ in `R`. -/
theorem qhBinom_one_zero (n r : ℕ) : qhBinom (1 : R) 0 n r = Nat.choose n r := by simp

/-- Deformed Pascal recurrence
$\binom{n + 1}{r + 1}_{q, h} = q^{r + 1} \binom{n}{r + 1}_{q, h} +
(1 + h [r]_q) \binom{n}{r}_{q, h}$ in `R`. -/
@[grind =] theorem qhBinom_succ_succ (q h : R) (n r : ℕ) : qhBinom q h (n + 1) (r + 1) =
    q ^ (r + 1) * qhBinom q h n (r + 1) + (1 + h * QAnalogue.qInt q r) * qhBinom q h n r := by
  rw [qhBinom_def, qhBinom_def, qhBinom_def, QAnalogue.qBinom_succ_succ, Finset.prod_range_succ]
  ring

/-- Every ring homomorphism between commutative semirings preserves `QCalculus.qhBinom`. -/
theorem map_qhBinom (f : R →+* S) (q h : R) (n r : ℕ) :
    f (qhBinom q h n r) = qhBinom (f q) (f h) n r := by
  simp [qhBinom_def, QAnalogue.map_qBinom, QAnalogue.map_qInt]

/-- The homogeneous two-parameter Benaoum binomial coefficient
$\binom{n}{r}_{q; a, b} = \binom{n}{r}_q \prod_{i = 0}^{r - 1} (a + b [i]_q)$ in `R`. -/
def qhHomogBinom (q a b : R) (n r : ℕ) : R :=
  QAnalogue.qBinom q n r * ∏ i ∈ Finset.range r, (a + b * QAnalogue.qInt q i)

lemma qhHomogBinom_def (q a b : R) (n r : ℕ) : qhHomogBinom q a b n r =
    QAnalogue.qBinom q n r * ∏ i ∈ Finset.range r, (a + b * QAnalogue.qInt q i) := by rfl

@[simp, grind =] lemma qhHomogBinom_zero_right (q a b : R) (n : ℕ) :
    qhHomogBinom q a b n 0 = 1 := by simp [qhHomogBinom_def]

@[simp, grind =] lemma qhHomogBinom_eq_zero_of_lt (q a b : R) {n r : ℕ} (hnr : n < r) :
    qhHomogBinom q a b n r = 0 := by
  rw [qhHomogBinom_def, QAnalogue.qBinom_eq_zero_of_lt q hnr, zero_mul]

/-- Diagonal evaluation $\binom{n}{n}_{q; a, b} = \prod_{i = 0}^{n - 1} (a + b [i]_q)$ in `R`. -/
@[grind =] theorem qhHomogBinom_self (q a b : R) (n : ℕ) :
    qhHomogBinom q a b n n = ∏ i ∈ Finset.range n, (a + b * QAnalogue.qInt q i) := by
  simp [qhHomogBinom_def]

/-- Degree-one evaluation $\binom{n}{1}_{q; a, b} = a [n]_q$ in `R`. -/
@[grind =] theorem qhHomogBinom_one_right (q a b : R) (n : ℕ) :
    qhHomogBinom q a b n 1 = a * QAnalogue.qInt q n := by
  rw [qhHomogBinom_def, QAnalogue.qBinom_one_right, Finset.prod_range_one, QAnalogue.qInt_zero,
    mul_zero, add_zero, mul_comm]

/-- Normalization $\binom{n}{r}_{q; 1, b} = \binom{n}{r}_{q, b}$ at $a = 1$ in `R`. -/
@[simp, grind =] theorem qhHomogBinom_one_a (q b : R) (n r : ℕ) :
    qhHomogBinom q 1 b n r = qhBinom q b n r := by rfl

/-- Vanishing $\binom{n}{r}_{q; 0, b} = 0$ at $a = 0$ for every $r \neq 0$ in `R`. -/
@[simp, grind =] theorem qhHomogBinom_zero_a (q b : R) (n : ℕ) {r : ℕ} (hr : r ≠ 0) :
    qhHomogBinom q 0 b n r = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr
  rw [qhHomogBinom_def, Finset.prod_range_succ']; simp

/-- Undeformed $b = 0$ specialization $\binom{n}{r}_{q; a, 0} = a^r \binom{n}{r}_q$ in `R`. -/
theorem qhHomogBinom_zero_b (q a : R) (n r : ℕ) :
    qhHomogBinom q a 0 n r = a ^ r * QAnalogue.qBinom q n r := by
  rw [qhHomogBinom_def]; simp [mul_comm]

/-- Degree-$r$ homogeneity $\binom{n}{r}_{q; c a, c b} = c^r \binom{n}{r}_{q; a, b}$ in `R`. -/
theorem qhHomogBinom_smul_params (q c a b : R) (n r : ℕ) :
    qhHomogBinom q (c * a) (c * b) n r = c ^ r * qhHomogBinom q a b n r := by
  rw [qhHomogBinom_def, qhHomogBinom_def]
  have hprod : ∏ i ∈ Finset.range r, (c * a + c * b * QAnalogue.qInt q i) =
      c ^ r * ∏ i ∈ Finset.range r, (a + b * QAnalogue.qInt q i) := by
    calc ∏ i ∈ Finset.range r, (c * a + c * b * QAnalogue.qInt q i)
        = ∏ i ∈ Finset.range r, (c * (a + b * QAnalogue.qInt q i)) :=
          Finset.prod_congr rfl fun i _ ↦ by ring
      _ = c ^ r * ∏ i ∈ Finset.range r, (a + b * QAnalogue.qInt q i) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  rw [hprod]; ring

/-- Semiring factorization $\binom{n}{r}_{q; a, a h} = a^r \binom{n}{r}_{q, h}$ in `R`. -/
theorem qhHomogBinom_mul_eq_pow_mul_qhBinom (q a h : R) (n r : ℕ) :
    qhHomogBinom q a (a * h) n r = a ^ r * qhBinom q h n r := by
  simpa only [mul_one, qhHomogBinom_one_a] using qhHomogBinom_smul_params q a 1 h n r

/-- Homogeneous deformed Pascal recurrence
$\binom{n + 1}{r + 1}_{q; a, b} = q^{r + 1} \binom{n}{r + 1}_{q; a, b} +
(a + b [r]_q) \binom{n}{r}_{q; a, b}$ in `R`. -/
@[grind =] theorem qhHomogBinom_succ_succ (q a b : R) (n r : ℕ) :
    qhHomogBinom q a b (n + 1) (r + 1) =
      q ^ (r + 1) * qhHomogBinom q a b n (r + 1) +
        (a + b * QAnalogue.qInt q r) * qhHomogBinom q a b n r := by
  rw [qhHomogBinom_def, qhHomogBinom_def, qhHomogBinom_def, QAnalogue.qBinom_succ_succ,
    Finset.prod_range_succ]
  ring

/-- Every ring homomorphism between commutative semirings preserves `QCalculus.qhHomogBinom`. -/
theorem map_qhHomogBinom (f : R →+* S) (q a b : R) (n r : ℕ) :
    f (qhHomogBinom q a b n r) = qhHomogBinom (f q) (f a) (f b) n r := by
  simp [qhHomogBinom_def, QAnalogue.map_qBinom, QAnalogue.map_qInt]

end BenaoumCoeffs

/-! ### Twin-basic $(p, q, h)$-binomial coefficients and ratio scaling over fields -/

section BenaoumField

variable {K : Type*} [Field K]

/-- Over a field `K`, $\binom{n}{r}_{q; a, b} = a^r \binom{n}{r}_{q, b / a}$ when $a \neq 0$. -/
theorem qhHomogBinom_eq_pow_mul_qhBinom {a : K} (ha : a ≠ 0) (q b : K) (n r : ℕ) :
    qhHomogBinom q a b n r = a ^ r * qhBinom q (b / a) n r := by
  rw [← qhHomogBinom_mul_eq_pow_mul_qhBinom, mul_div_cancel₀ b ha]

/-- The post-quantum $(p, q, h)$-binomial coefficient
$\binom{n}{r}_{p, q, h} = \binom{n}{r}_{q / p, h}$ over a field `K`. -/
def pqhBinom (p q h : K) (n r : ℕ) : K := qhBinom (q / p) h n r

lemma pqhBinom_def (p q h : K) (n r : ℕ) : pqhBinom p q h n r = qhBinom (q / p) h n r := by rfl

@[simp, grind =] lemma pqhBinom_zero_right (p q h : K) (n : ℕ) : pqhBinom p q h n 0 = 1 := by
  simp [pqhBinom_def]

@[simp, grind =] lemma pqhBinom_eq_zero_of_lt (p q h : K) {n r : ℕ} (hnr : n < r) :
    pqhBinom p q h n r = 0 := by simp [pqhBinom_def, hnr]

/-- Jackson $p = 1$ specialization $\binom{n}{r}_{1, q, h} = \binom{n}{r}_{q, h}$ over `K`. -/
@[simp, grind =] theorem pqhBinom_one_left (q h : K) (n r : ℕ) :
    pqhBinom 1 q h n r = qhBinom q h n r := by simp [pqhBinom_def]

/-- Undeformed $h = 0$ specialization $\binom{n}{r}_{p, q, 0} = \binom{n}{r}_{q / p}$ over `K`. -/
@[simp, grind =] theorem pqhBinom_zero_h (p q : K) (n r : ℕ) :
    pqhBinom p q 0 n r = QAnalogue.qBinom (q / p) n r := by simp [pqhBinom_def]

/-- Equal-base $p = q \neq 0$ specialization
$\binom{n}{r}_{p, p, h} = \binom{n}{r} \prod_{i = 0}^{r - 1} (1 + h i)$ over `K`. -/
theorem pqhBinom_same_base {p : K} (hp : p ≠ 0) (h : K) (n r : ℕ) :
    pqhBinom p p h n r = (Nat.choose n r : K) * ∏ i ∈ Finset.range r, (1 + h * (i : K)) := by
  rw [pqhBinom_def, div_self hp, qhBinom_one_q]

/-- Deformed $(p, q, h)$-Pascal recurrence over a field `K`. -/
theorem pqhBinom_succ_succ (p q h : K) (n r : ℕ) :
    pqhBinom p q h (n + 1) (r + 1) =
      (q / p) ^ (r + 1) * pqhBinom p q h n (r + 1) +
        (1 + h * QAnalogue.qInt (q / p) r) * pqhBinom p q h n r := by
  rw [pqhBinom_def, pqhBinom_def, pqhBinom_def, qhBinom_succ_succ]

/-- Twin-basic reduction of $\binom{n}{r}_{p, q, h}$ in terms of Gaussian $(p, q)$-binomial
coefficients and $(p, q)$-integers over `K` when $p \neq 0$ and $r \le n$. -/
theorem pqhBinom_eq_zpow_mul_pqBinom {p : K} (hp : p ≠ 0) (q h : K) {n r : ℕ} (hr : r ≤ n) :
    pqhBinom p q h n r =
      p ^ (-(r * (n - r) : ℤ)) * pqBinom p q n r *
        ∏ j ∈ Finset.range r, (1 + h * p ^ (1 - (j : ℤ)) * pqInt p q j) := by
  rw [pqhBinom_def, qhBinom_def, qBinom_div_eq_zpow_mul_pqBinom hp q hr]
  congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [qInt_div_eq_zpow_mul_pqInt hp q j, ← mul_assoc]

/-- Complementary-index twin-basic reduction
$\binom{n}{n - k}_{p, q, h} = p^{-k (n - k)} \binom{n}{n - k}_{p, q}
\prod_{j = 0}^{n - k - 1} (1 + h p^{1 - j} [j]_{p, q})$ over `K` for $p \neq 0$ and $k \le n$. -/
theorem pqhBinom_sub_eq_zpow_mul_pqBinom {p : K} (hp : p ≠ 0) (q h : K) {n k : ℕ} (hk : k ≤ n) :
    pqhBinom p q h n (n - k) =
      p ^ (-(k * (n - k) : ℤ)) * pqBinom p q n (n - k) *
        ∏ j ∈ Finset.range (n - k), (1 + h * p ^ (1 - (j : ℤ)) * pqInt p q j) := by
  rw [pqhBinom_def, qhBinom_def, QAnalogue.qBinom_sub_self (q / p) hk,
    qBinom_div_eq_zpow_mul_pqBinom hp q hk, ← pqBinom_sub_self p q hk]
  congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [qInt_div_eq_zpow_mul_pqInt hp q j, ← mul_assoc]

end BenaoumField

/-! ### Noncommutative operator commutation and Benaoum's $(q, h)$-binomial expansion -/

section BenaoumAlgebra

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- Right-power commutation law in an associative `R`-algebra `A`: if $R T = q T R + b T^2$,
then $R T^m = q^m T^m R + b [m]_q T^{m + 1}$ for every $m \in \mathbb{N}$. -/
theorem mul_pow_of_qcomm_sq {rOp tOp : A} {q b : R}
    (hRT : rOp * tOp = q • (tOp * rOp) + b • (tOp ^ 2)) (m : ℕ) :
    rOp * tOp ^ m =
      (q ^ m) • (tOp ^ m * rOp) + (b * QAnalogue.qInt q m) • (tOp ^ (m + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc rOp * tOp ^ (m + 1)
        = (rOp * tOp ^ m) * tOp := by rw [pow_succ, ← mul_assoc]
      _ = ((q ^ m) • (tOp ^ m * rOp) +
            (b * QAnalogue.qInt q m) • (tOp ^ (m + 1))) * tOp := by rw [ih]
      _ = (q ^ m) • (tOp ^ m * (q • (tOp * rOp) + b • (tOp ^ 2))) +
            (b * QAnalogue.qInt q m) • (tOp ^ (m + 2)) := by
          rw [add_mul, smul_mul_assoc, smul_mul_assoc, mul_assoc (tOp ^ m), ← pow_succ, hRT]
      _ = (q ^ m * q) • (tOp ^ (m + 1) * rOp) +
            (q ^ m * b + b * QAnalogue.qInt q m) • (tOp ^ (m + 2)) := by
          rw [mul_add, mul_smul_comm, mul_smul_comm, smul_add, smul_smul, smul_smul,
            ← mul_assoc (tOp ^ m) tOp rOp, ← pow_succ tOp m, ← pow_add tOp m 2, add_assoc,
            ← add_smul]
      _ = (q ^ (m + 1)) • (tOp ^ (m + 1) * rOp) +
            (b * QAnalogue.qInt q (m + 1)) • (tOp ^ (m + 2)) := by
          rw [← pow_succ, QAnalogue.qInt_succ, mul_add, mul_comm (q ^ m) b, add_comm (b * q ^ m)]

private lemma add_smul_mul_normal {rOp tOp : A} {q b : R}
    (hRT : rOp * tOp = q • (tOp * rOp) + b • (tOp ^ 2)) (a c : R) (m k : ℕ) :
    (rOp + a • tOp) * (c • (tOp ^ m * rOp ^ k)) =
      (c * q ^ m) • (tOp ^ m * rOp ^ (k + 1)) +
        ((a + b * QAnalogue.qInt q m) * c) • (tOp ^ (m + 1) * rOp ^ k) := by
  calc (rOp + a • tOp) * (c • (tOp ^ m * rOp ^ k))
      = c • ((rOp * tOp ^ m) * rOp ^ k + a • (tOp ^ (m + 1) * rOp ^ k)) := by
        rw [mul_smul_comm, add_mul, ← mul_assoc rOp, smul_mul_assoc, ← mul_assoc tOp,
          ← pow_succ' tOp m]
    _ = c • ((q ^ m) • (tOp ^ m * rOp ^ (k + 1)) +
          (b * QAnalogue.qInt q m + a) • (tOp ^ (m + 1) * rOp ^ k)) := by
        rw [mul_pow_of_qcomm_sq hRT m, add_mul, smul_mul_assoc, smul_mul_assoc,
          mul_assoc (tOp ^ m) rOp, ← pow_succ' rOp k, add_assoc, ← add_smul]
    _ = (c * q ^ m) • (tOp ^ m * rOp ^ (k + 1)) +
          ((a + b * QAnalogue.qInt q m) * c) • (tOp ^ (m + 1) * rOp ^ k) := by
        rw [smul_add, smul_smul, smul_smul]; congr 2; ring

/-- Homogeneous noncommutative Benaoum binomial expansion in an associative `R`-algebra `A`: if
$R T = q T R + b T^2$, then for every $a \in R$ and $n \in \mathbb{N}$,
$(R + a T)^n = \sum_{k = 0}^n \binom{n}{n - k}_{q; a, b} T^{n - k} R^k$. -/
theorem add_smul_pow_of_qcomm_sq {rOp tOp : A} {q b : R}
    (hRT : rOp * tOp = q • (tOp * rOp) + b • (tOp ^ 2)) (a : R) (n : ℕ) :
    (rOp + a • tOp) ^ n =
      ∑ k ∈ Finset.range (n + 1), qhHomogBinom q a b n (n - k) • (tOp ^ (n - k) * rOp ^ k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ih, Finset.mul_sum]
    set P : ℕ → A := fun k ↦
      (qhHomogBinom q a b n (n - k) * q ^ (n - k)) • (tOp ^ (n - k) * rOp ^ (k + 1))
    set Q : ℕ → A := fun k ↦
      ((a + b * QAnalogue.qInt q (n - k)) * qhHomogBinom q a b n (n - k)) •
        (tOp ^ (n - k + 1) * rOp ^ k)
    set T : ℕ → A := fun k ↦
      qhHomogBinom q a b (n + 1) (n + 1 - k) • (tOp ^ (n + 1 - k) * rOp ^ k)
    have hstep : ∑ k ∈ Finset.range (n + 1),
        (rOp + a • tOp) * (qhHomogBinom q a b n (n - k) • (tOp ^ (n - k) * rOp ^ k)) =
        ∑ k ∈ Finset.range (n + 1), (P k + Q k) :=
      Finset.sum_congr rfl fun k _ ↦ add_smul_mul_normal hRT a _ (n - k) k
    rw [hstep, Finset.sum_add_distrib, Finset.sum_range_succ P n, Finset.sum_range_succ' Q n,
      Finset.sum_range_succ' T (n + 1), Finset.sum_range_succ (fun k ↦ T (k + 1)) n]
    have hPn : P n = T (n + 1) := by simp [P, T]
    have hQ0 : Q 0 = T 0 := by
      simp only [Q, T, Nat.sub_zero, pow_zero, mul_one]
      rw [qhHomogBinom_succ_succ, qhHomogBinom_eq_zero_of_lt q a b (Nat.lt_succ_self n),
        mul_zero, zero_add]
    have hmid : ∑ k ∈ Finset.range n, (P k + Q (k + 1)) = ∑ k ∈ Finset.range n, T (k + 1) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hlt : k < n := Finset.mem_range.mp hk
      set r := n - (k + 1)
      have hnk : n - k = r + 1 := by omega
      have hn1k : n + 1 - (k + 1) = r + 1 := by omega
      simp only [P, Q, T, hnk, hn1k]
      rw [mul_comm (qhHomogBinom q a b n (r + 1)) (q ^ (r + 1)), ← add_smul,
        ← qhHomogBinom_succ_succ]
    rw [hPn, hQ0, ← hmid, Finset.sum_add_distrib]; abel

/-- Benaoum's noncommutative $(q, h)$-binomial theorem in an associative `R`-algebra `A`: if
$R S = q S R + h S^2$, then $(R + S)^n = \sum_{k = 0}^n \binom{n}{n - k}_{q, h} S^{n - k} R^k$ for
every $n \in \mathbb{N}$. -/
theorem add_pow_of_qcomm_sq {rOp sOp : A} {q h : R}
    (hRS : rOp * sOp = q • (sOp * rOp) + h • (sOp ^ 2)) (n : ℕ) : (rOp + sOp) ^ n =
      ∑ k ∈ Finset.range (n + 1), qhBinom q h n (n - k) • (sOp ^ (n - k) * rOp ^ k) := by
  have h1 := add_smul_pow_of_qcomm_sq hRS (1 : R) n
  simp only [one_smul, qhHomogBinom_one_a] at h1; exact h1

/-- Schützenberger's noncommutative $q$-binomial theorem recovered at $h = 0$: if $R S = q S R$,
then $(R + S)^n = \sum_{k = 0}^n \binom{n}{n - k}_q S^{n - k} R^k$. -/
theorem add_pow_of_qcomm {rOp sOp : A} {q : R} (hRS : rOp * sOp = q • (sOp * rOp)) (n : ℕ) :
    (rOp + sOp) ^ n =
      ∑ k ∈ Finset.range (n + 1), QAnalogue.qBinom q n (n - k) • (sOp ^ (n - k) * rOp ^ k) := by
  have hRS' : rOp * sOp = q • (sOp * rOp) + (0 : R) • (sOp ^ 2) := by simp [hRS]
  simpa only [qhBinom_zero_h] using add_pow_of_qcomm_sq hRS' n

end BenaoumAlgebra

section BenaoumPQAlgebra

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

/-- Post-quantum $(p, q, h)$-binomial expansion in an associative `K`-algebra `A`: if $p \neq 0$
and $p (R S) = q (S R) + (p h) S^2$, then
$(R + S)^n = \sum_{k = 0}^n \binom{n}{n - k}_{p, q, h} S^{n - k} R^k$. -/
theorem add_pow_of_pqcomm_sq {rOp sOp : A} {p q h : K} (hp : p ≠ 0)
    (hRS : p • (rOp * sOp) = q • (sOp * rOp) + (p * h) • (sOp ^ 2)) (n : ℕ) : (rOp + sOp) ^ n =
      ∑ k ∈ Finset.range (n + 1), pqhBinom p q h n (n - k) • (sOp ^ (n - k) * rOp ^ k) := by
  have hdiv : rOp * sOp = (q / p) • (sOp * rOp) + h • (sOp ^ 2) := by
    calc rOp * sOp = p⁻¹ • (p • (rOp * sOp)) := by rw [smul_smul, inv_mul_cancel₀ hp, one_smul]
      _ = (q / p) • (sOp * rOp) + h • (sOp ^ 2) := by
          rw [hRS, smul_add, smul_smul, smul_smul, div_eq_mul_inv, mul_comm p⁻¹ q,
            inv_mul_cancel_left₀ hp]
  simpa only [pqhBinom_def] using add_pow_of_qcomm_sq hdiv n

end BenaoumPQAlgebra

/-! ### Noncommutative $3 \times 3$ rational matrix realization and concrete evaluations -/

section BenaoumRealization

private def benaoumMatR : Matrix (Fin 3) (Fin 3) ℚ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 4 | 0, 1 => 3 | 1, 1 => 2 | 2, 2 => 1 | _, _ => 0

private def benaoumMatS : Matrix (Fin 3) (Fin 3) ℚ :=
  Matrix.of fun i j ↦ match i, j with | 0, 1 => 1 | 1, 2 => 1 | _, _ => 0

/-- Non-degenerate $3 \times 3$ rational matrix realization of Benaoum's quadratic $q$-commutation
relation at $(q, h) = (2, 3)$: there exist $R, S \in \mathrm{Mat}_{3 \times 3}(\mathbb{Q})$ with
$S^2 \neq 0$, $R S \neq S R$, $R S = 2 S R + 3 S^2$, and
$(R + S)^n = \sum_{k = 0}^n \binom{n}{n - k}_{2, 3} S^{n - k} R^k$ for all $n \in \mathbb{N}$. -/
theorem exists_noncomm_qcomm_sq_matrix :
    ∃ R S : Matrix (Fin 3) (Fin 3) ℚ,
      S ^ 2 ≠ 0 ∧ R * S ≠ S * R ∧ R * S = (2 : ℚ) • (S * R) + (3 : ℚ) • (S ^ 2) ∧
        ∀ n : ℕ, (R + S) ^ n =
          ∑ k ∈ Finset.range (n + 1), qhBinom (2 : ℚ) 3 n (n - k) • (S ^ (n - k) * R ^ k) := by
  have hrel : benaoumMatR * benaoumMatS =
      (2 : ℚ) • (benaoumMatS * benaoumMatR) + (3 : ℚ) • (benaoumMatS ^ 2) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [benaoumMatR, benaoumMatS, sq, Matrix.mul_apply, Fin.sum_univ_three]
    norm_num
  refine ⟨benaoumMatR, benaoumMatS, ?_, ?_, hrel, add_pow_of_qcomm_sq hrel⟩
  · intro hS2
    have h02 : (benaoumMatS ^ 2) 0 2 = 0 := congr_arg (fun M ↦ M 0 2) hS2
    simp [benaoumMatS, sq, Matrix.mul_apply, Fin.sum_univ_three] at h02
  · intro hcomm
    have h01 : (benaoumMatR * benaoumMatS) 0 1 = (benaoumMatS * benaoumMatR) 0 1 :=
      congr_arg (fun M ↦ M 0 1) hcomm
    simp [benaoumMatR, benaoumMatS, Matrix.mul_apply, Fin.sum_univ_three] at h01

/-- Rational evaluation $\binom{2}{1}_{1 / 2, 1 / 4, h} = 3 / 2$ for all $h \in \mathbb{Q}$. -/
theorem pqhBinom_half_quarter_two_one (h : ℚ) : pqhBinom (1 / 2 : ℚ) (1 / 4) h 2 1 = 3 / 2 := by
  rw [pqhBinom_def, show (1 / 4 : ℚ) / (1 / 2) = 1 / 2 by norm_num, qhBinom_one_right,
    QAnalogue.qInt_def, Finset.sum_range_succ, Finset.sum_range_one]; norm_num

/-- Rational evaluation $\binom{2}{2}_{1 / 2, 1 / 4, h} = 1 + h$ for all $h \in \mathbb{Q}$. -/
theorem pqhBinom_half_quarter_two_two (h : ℚ) : pqhBinom (1 / 2 : ℚ) (1 / 4) h 2 2 = 1 + h := by
  rw [pqhBinom_def, show (1 / 4 : ℚ) / (1 / 2) = 1 / 2 by norm_num, qhBinom_self,
    Finset.prod_range_succ, Finset.prod_range_one, QAnalogue.qInt_zero, QAnalogue.qInt_one_right]
  ring

/-- Rational evaluation $\binom{3}{2}_{1 / 2, 1 / 4, h} = \frac{7}{4} (1 + h)$ for all
$h \in \mathbb{Q}$. -/
theorem pqhBinom_half_quarter_three_two (h : ℚ) :
    pqhBinom (1 / 2 : ℚ) (1 / 4) h 3 2 = (7 / 4) * (1 + h) := by
  rw [pqhBinom_def, show (1 / 4 : ℚ) / (1 / 2) = 1 / 2 by norm_num, qhBinom_def,
    QAnalogue.qBinom_sub_self (1 / 2 : ℚ) (by decide : 1 ≤ 3), QAnalogue.qBinom_one_right,
    QAnalogue.qInt_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    Finset.prod_range_succ, Finset.prod_range_one, QAnalogue.qInt_zero, QAnalogue.qInt_one_right]
  ring

end BenaoumRealization

end QCalculus
