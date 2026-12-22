module

public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Tactic.Ring

/-!
# Gaussian Binomial Absorption, Cauchy's Identity, Möbius Inversion, and Landsberg's Identity

This module develops multiplicative trinomial absorption, Cauchy's finite $q$-binomial product,
alternating interval orthogonality, lower and upper Gaussian Möbius poset inversion, and Landsberg's
rank-counting power identity for Gaussian $q$-binomial coefficients $\binom{n}{k}_q$ (`qBinom`):
- Trinomial absorption $\binom{i}{m}_q \binom{m}{j}_q = \binom{i}{j}_q \binom{i - j}{m - j}_q =
  \binom{i}{j}_q \binom{i - j}{i - m}_q$ over commutative semirings (`qBinom_mul_qBinom`,
  `qBinom_mul_qBinom_sub_right`) and truncation sharpness over $\mathbb{Z}$
  (`qBinom_mul_qBinom_counterexample_of_lt`).
- Cauchy's finite $q$-binomial theorem $\prod_{k=0}^{n-1} (1 + z q^k) =
  \sum_{m=0}^n z^m q^{\binom{m}{2}} \binom{n}{m}_q$ over commutative semirings
  (`prod_one_add_mul_pow_eq_sum_qBinom`), alternating vanishing at $z = -1$ over commutative rings
  (`sum_range_neg_one_pow_mul_pow_choose_two_mul_qBinom`), and upper/lower interval orthogonality
  (`sum_Icc_neg_one_pow_sub_mul_qBinom_mul_qBinom`,
  `sum_Icc_neg_one_pow_sub_low_mul_qBinom_mul_qBinom`).
- Lower and upper Gaussian Möbius inversion for $R$-module-valued (`•`) and ring-valued (`*`)
  sequences (`eq_sum_neg_one_pow_qBinom_of_eq_sum_qBinom`,
  `eq_sum_qBinom_of_eq_sum_neg_one_pow_qBinom`, `forall_le_eq_sum_qBinom_iff`,
  `forall_eq_sum_qBinom_iff`, `eq_sum_Icc_neg_one_pow_qBinom_of_eq_sum_Icc_qBinom`,
  `eq_sum_Icc_qBinom_of_eq_sum_Icc_neg_one_pow_qBinom`, `forall_le_eq_sum_Icc_qBinom_iff`, and
  `*_mul*` specializations).
- Landsberg's rank-counting power identity
  $q^{j r} = \sum_{i=0}^r \binom{j}{i}_q \binom{r}{i}_q \prod_{s=0}^{i-1} (q^i - q^s)$ over
  commutative rings (`pow_mul_eq_sum_qBinom_mul_qBinom_prod`), its $\mathbb{N}$ form for $q \ge 1$
  (`nat_pow_mul_eq_sum_qBinom_mul_qBinom_prod`), sharpness at $q = 0$
  (`nat_pow_mul_ne_sum_qBinom_mul_qBinom_prod_zero`), and concrete witnesses at $q = 2$ under
  standard Lean axioms.

## Main declarations

- `GaussianBinomial.qBinom_mul_qBinom`, `GaussianBinomial.qBinom_mul_qBinom_sub_right`,
  `GaussianBinomial.qBinom_mul_qBinom_counterexample_of_lt`: trinomial absorption identities and
  truncation sharpness.
- `GaussianBinomial.prod_one_add_mul_pow_eq_sum_qBinom`,
  `GaussianBinomial.sum_range_neg_one_pow_mul_pow_choose_two_mul_qBinom`,
  `GaussianBinomial.sum_Icc_neg_one_pow_sub_mul_qBinom_mul_qBinom`,
  `GaussianBinomial.sum_Icc_neg_one_pow_sub_low_mul_qBinom_mul_qBinom`: Cauchy's finite
  $q$-binomial theorem, alternating vanishing, and interval orthogonality.
- `GaussianBinomial.eq_sum_neg_one_pow_qBinom_of_eq_sum_qBinom`,
  `GaussianBinomial.eq_sum_qBinom_of_eq_sum_neg_one_pow_qBinom`,
  `GaussianBinomial.forall_le_eq_sum_qBinom_iff`, `GaussianBinomial.forall_eq_sum_qBinom_iff`,
  `GaussianBinomial.eq_sum_neg_one_pow_qBinom_mul_of_eq_sum_qBinom_mul`,
  `GaussianBinomial.eq_sum_qBinom_mul_of_eq_sum_neg_one_pow_qBinom_mul`,
  `GaussianBinomial.forall_le_eq_sum_qBinom_mul_iff`,
  `GaussianBinomial.forall_eq_sum_qBinom_mul_iff`: lower Gaussian Möbius inversion.
- `GaussianBinomial.eq_sum_Icc_neg_one_pow_qBinom_of_eq_sum_Icc_qBinom`,
  `GaussianBinomial.eq_sum_Icc_qBinom_of_eq_sum_Icc_neg_one_pow_qBinom`,
  `GaussianBinomial.forall_le_eq_sum_Icc_qBinom_iff`,
  `GaussianBinomial.eq_sum_Icc_neg_one_pow_qBinom_mul_of_eq_sum_Icc_qBinom_mul`,
  `GaussianBinomial.eq_sum_Icc_qBinom_mul_of_eq_sum_Icc_neg_one_pow_qBinom_mul`,
  `GaussianBinomial.forall_le_eq_sum_Icc_qBinom_mul_iff`: upper Gaussian Möbius inversion.
- `GaussianBinomial.pow_mul_eq_sum_qBinom_mul_qBinom_prod`,
  `GaussianBinomial.nat_pow_mul_eq_sum_qBinom_mul_qBinom_prod`,
  `GaussianBinomial.nat_pow_mul_ne_sum_qBinom_mul_qBinom_prod_zero`: Landsberg's power identity and
  $q = 0$ sharpness.
- `GaussianBinomial.cauchy_qBinom_two_one_three`,
  `GaussianBinomial.sum_qBinom_two_two_mul_prod_eq_sixteen`,
  `GaussianBinomial.sum_neg_one_pow_qBinom_two_inversion_witness`: concrete evaluations at $q = 2$.

## References

* Matteo Bertuzzo, Alberto Ravagnani, Eitan Yaakobi, *The DNA Coverage Depth Problem: Duality,
  Weight Distributions, and Applications*, arXiv:2603.06489 (2026) (source licensed under CC BY
  4.0).
-/

public section

namespace GaussianBinomial

/-! ### 1. Trinomial Absorption Identities and Truncation Sharpness -/

section AbsorptionCommSemiring

variable {R : Type*} [CommSemiring R]

/-- Gaussian $q$-binomial trinomial absorption over any commutative semiring $R$: for all $q \in R$
and $i, m, j \in \mathbb{N}$ satisfying $j \le m$ (under truncated natural-number subtraction),
$\binom{i}{m}_q \binom{m}{j}_q = \binom{i}{j}_q \binom{i - j}{m - j}_q$. -/
theorem qBinom_mul_qBinom (q : R) {i m j : ℕ} (hjm : j ≤ m) :
    qBinom q i m * qBinom q m j = qBinom q i j * qBinom q (i - j) (m - j) := by
  induction i generalizing m j with
  | zero =>
    cases m with
    | zero => simp [Nat.eq_zero_of_le_zero hjm]
    | succ m => cases j <;> simp
  | succ i ih =>
    cases j with
    | zero => simp
    | succ j =>
      obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      have hjm' : j ≤ m := Nat.le_of_succ_le_succ hjm
      simp only [Nat.add_sub_add_right]
      rcases Nat.eq_or_lt_of_le hjm' with rfl | hjltm
      · rw [qBinom_self, mul_one, Nat.sub_self, qBinom_zero_right, mul_one]
      · rcases lt_or_ge i (j + 1) with hij | hij
        · rw [qBinom_eq_zero_of_lt q (by omega : i + 1 < m + 1), zero_mul]
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hij) with hij' | rfl
          · rw [qBinom_eq_zero_of_lt q (Nat.succ_lt_succ hij'), zero_mul]
          · rw [Nat.sub_self, qBinom_eq_zero_of_lt q (by omega : 0 < m - i), mul_zero]
        · have h1 := ih (m := m + 1) (j := j + 1) (by omega)
          have h2 := ih (m := m) (j := j + 1) (by omega)
          have h3 := ih (m := m) (j := j) hjm'
          rw [Nat.add_sub_add_right] at h1
          have hexp : m + 1 = (j + 1) + (m - j) := by omega
          have hpas :
              q ^ (m - j) * qBinom q (i - (j + 1)) (m - j) +
                  qBinom q (i - (j + 1)) (m - (j + 1)) =
                qBinom q (i - j) (m - j) := by
            rw [show i - j = i - (j + 1) + 1 by omega,
              show m - j = m - (j + 1) + 1 by omega, ← qBinom_succ_succ]
          calc qBinom q (i + 1) (m + 1) * qBinom q (m + 1) (j + 1)
              = q ^ (m + 1) * (qBinom q i (m + 1) * qBinom q (m + 1) (j + 1)) +
                  q ^ (j + 1) * (qBinom q i m * qBinom q m (j + 1)) +
                  qBinom q i m * qBinom q m j := by
                rw [qBinom_succ_succ q i m, add_mul, mul_assoc]
                nth_rw 2 [qBinom_succ_succ q m j]
                ring
            _ = q ^ (j + 1) * qBinom q i (j + 1) *
                  (q ^ (m - j) * qBinom q (i - (j + 1)) (m - j) +
                    qBinom q (i - (j + 1)) (m - (j + 1))) +
                  qBinom q i j * qBinom q (i - j) (m - j) := by
                rw [h1, h2, h3, hexp, pow_add]; ring
            _ = qBinom q (i + 1) (j + 1) * qBinom q (i - j) (m - j) := by
                rw [hpas, qBinom_succ_succ]; ring

/-- Reflected Gaussian $q$-binomial trinomial absorption over any commutative semiring $R$: for all
$q \in R$ and $i, m, j \in \mathbb{N}$ satisfying $j \le m$ and $m \le i$,
$\binom{i}{m}_q \binom{m}{j}_q = \binom{i}{j}_q \binom{i - j}{i - m}_q$. -/
theorem qBinom_mul_qBinom_sub_right (q : R) {i m j : ℕ} (hjm : j ≤ m) (hmi : m ≤ i) :
    qBinom q i m * qBinom q m j = qBinom q i j * qBinom q (i - j) (i - m) := by
  rw [qBinom_mul_qBinom q hjm, ← qBinom_symm q (Nat.sub_le_sub_right hmi j),
    show i - j - (m - j) = i - m by omega]

end AbsorptionCommSemiring

/-- Sharpness witness for the hypothesis $j \le m$ in `GaussianBinomial.qBinom_mul_qBinom` under
truncated natural-number subtraction: at $i = 1$, $m = 0$, $j = 1$ over $\mathbb{Z}$,
$\binom{1}{0}_q \binom{0}{1}_q = 0 \ne 1 = \binom{1}{1}_q \binom{1 - 1}{0 - 1}_q$ for every
$q \in \mathbb{Z}$. -/
theorem qBinom_mul_qBinom_counterexample_of_lt (q : ℤ) :
    qBinom q 1 0 * qBinom q 0 1 ≠ qBinom q 1 1 * qBinom q (1 - 1) (0 - 1) := by
  rw [qBinom_zero_right, qBinom_zero_left_succ, qBinom_self]; simp

/-! ### 2. Cauchy's Finite $q$-Binomial Theorem and Alternating Orthogonality -/

section CauchyCommSemiring

variable {R : Type*} [CommSemiring R]

/-- Cauchy's finite $q$-binomial theorem over any commutative semiring $R$: for all $q, z \in R$ and
$n \in \mathbb{N}$,
$\prod_{k=0}^{n-1} (1 + z q^k) = \sum_{m=0}^n z^m q^{\binom{m}{2}} \binom{n}{m}_q$. -/
theorem prod_one_add_mul_pow_eq_sum_qBinom (q z : R) (n : ℕ) :
    ∏ k ∈ Finset.range n, (1 + z * q ^ k) =
      ∑ m ∈ Finset.range (n + 1), z ^ m * q ^ Nat.choose m 2 * qBinom q n m := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hc0 : Nat.choose 0 2 = 0 := rfl
    have hcn : Nat.choose (n + 1) 2 = Nat.choose n 2 + n := by
      rw [Nat.choose_succ_succ' n 1, Nat.choose_one_right, add_comm]
    have hmid :
        (∑ m ∈ Finset.range n, z ^ (m + 1) * q ^ Nat.choose (m + 1) 2 * qBinom q n (m + 1)) +
            ∑ m ∈ Finset.range n, z ^ m * q ^ Nat.choose m 2 * qBinom q n m * (z * q ^ n) =
          ∑ m ∈ Finset.range n,
            z ^ (m + 1) * q ^ Nat.choose (m + 1) 2 * qBinom q (n + 1) (m + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmn : m < n := Finset.mem_range.mp hm
      have hcm : Nat.choose m 2 + n = Nat.choose (m + 1) 2 + (n - m) := by
        have hch : Nat.choose (m + 1) 2 = Nat.choose m 2 + m := by
          rw [Nat.choose_succ_succ' m 1, Nat.choose_one_right, add_comm]
        omega
      calc z ^ (m + 1) * q ^ Nat.choose (m + 1) 2 * qBinom q n (m + 1) +
            z ^ m * q ^ Nat.choose m 2 * qBinom q n m * (z * q ^ n)
          = z ^ (m + 1) * (q ^ Nat.choose m 2 * q ^ n) * qBinom q n m +
              z ^ (m + 1) * q ^ Nat.choose (m + 1) 2 * qBinom q n (m + 1) := by
            rw [pow_succ]; ring
        _ = z ^ (m + 1) * q ^ Nat.choose (m + 1) 2 *
              (q ^ (n - m) * qBinom q n m + qBinom q n (m + 1)) := by
            rw [← pow_add, hcm, pow_add]; ring
        _ = z ^ (m + 1) * q ^ Nat.choose (m + 1) 2 * qBinom q (n + 1) (m + 1) := by
            rw [← qBinom_succ_succ_dual]
    have htop :
        z ^ n * q ^ Nat.choose n 2 * qBinom q n n * (z * q ^ n) =
          z ^ (n + 1) * q ^ Nat.choose (n + 1) 2 * qBinom q (n + 1) (n + 1) := by
      rw [qBinom_self, qBinom_self, hcn, pow_succ, pow_add]; ring
    rw [Finset.prod_range_succ, ih, mul_add, mul_one, Finset.sum_mul,
      Finset.sum_range_succ' _ n, Finset.sum_range_succ _ n,
      Finset.sum_range_succ _ (n + 1), Finset.sum_range_succ' _ n]
    simp only [hc0, pow_zero, one_mul, qBinom_zero_right]
    rw [htop, ← hmid]; ring

end CauchyCommSemiring

section OrthogonalityCommRing

variable {R : Type*} [CommRing R]

/-- Alternating Gaussian $q$-binomial vanishing identity over any commutative ring $R$:
$\sum_{m=0}^n (-1)^m q^{\binom{m}{2}} \binom{n}{m}_q$ equals $1$ if $n = 0$ and $0$ otherwise. -/
theorem sum_range_neg_one_pow_mul_pow_choose_two_mul_qBinom (q : R) (n : ℕ) :
    ∑ m ∈ Finset.range (n + 1), (-1 : R) ^ m * q ^ Nat.choose m 2 * qBinom q n m =
      if n = 0 then 1 else 0 := by
  rw [← prod_one_add_mul_pow_eq_sum_qBinom q (-1 : R) n]
  cases n with
  | zero => simp
  | succ n => rw [Finset.prod_range_succ']; simp

/-- Upper-shifted interval orthogonality of Gaussian $q$-binomial coefficients over any commutative
ring $R$: for $j \le i$,
$\sum_{m=j}^i (-1)^{i - m} q^{\binom{i - m}{2}} \binom{i}{m}_q \binom{m}{j}_q$ equals $1$ if $j = i$
and $0$ otherwise. -/
theorem sum_Icc_neg_one_pow_sub_mul_qBinom_mul_qBinom (q : R) {i j : ℕ} (hji : j ≤ i) :
    ∑ m ∈ Finset.Icc j i,
        (-1 : R) ^ (i - m) * q ^ Nat.choose (i - m) 2 * qBinom q i m * qBinom q m j =
      if j = i then 1 else 0 := by
  have hterm : ∀ m ∈ Finset.Icc j i,
      (-1 : R) ^ (i - m) * q ^ Nat.choose (i - m) 2 * qBinom q i m * qBinom q m j =
        qBinom q i j *
          ((-1 : R) ^ (i - m) * q ^ Nat.choose (i - m) 2 * qBinom q (i - j) (i - m)) := by
    intro m hm
    obtain ⟨hjm, hmi⟩ := Finset.mem_Icc.mp hm
    rw [mul_assoc (_ * _), qBinom_mul_qBinom_sub_right q hjm hmi]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hbij :
      ∑ m ∈ Finset.Icc j i,
          (-1 : R) ^ (i - m) * q ^ Nat.choose (i - m) 2 * qBinom q (i - j) (i - m) =
        ∑ k ∈ Finset.range (i - j + 1),
          (-1 : R) ^ k * q ^ Nat.choose k 2 * qBinom q (i - j) k := by
    refine Finset.sum_nbij' (fun m ↦ i - m) (fun k ↦ i - k) ?_ ?_ ?_ ?_ fun _ _ ↦ rfl
    · intro m hm; obtain ⟨hjm, hmi⟩ := Finset.mem_Icc.mp hm; exact Finset.mem_range.mpr (by omega)
    · intro k hk; have hk' := Finset.mem_range.mp hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro m hm; obtain ⟨_, hmi⟩ := Finset.mem_Icc.mp hm; omega
    · intro k hk; have hk' := Finset.mem_range.mp hk; omega
  rw [hbij, sum_range_neg_one_pow_mul_pow_choose_two_mul_qBinom]
  rcases eq_or_ne j i with rfl | hne
  · simp
  · have hsub : i - j ≠ 0 := by omega
    simp [hne, hsub]

/-- Lower-shifted interval orthogonality of Gaussian $q$-binomial coefficients over any commutative
ring $R$: for $j \le i$,
$\sum_{m=j}^i (-1)^{m - j} q^{\binom{m - j}{2}} \binom{i}{m}_q \binom{m}{j}_q$ equals $1$ if $j = i$
and $0$ otherwise. -/
theorem sum_Icc_neg_one_pow_sub_low_mul_qBinom_mul_qBinom (q : R) {i j : ℕ} (hji : j ≤ i) :
    ∑ m ∈ Finset.Icc j i,
        (-1 : R) ^ (m - j) * q ^ Nat.choose (m - j) 2 * qBinom q i m * qBinom q m j =
      if j = i then 1 else 0 := by
  have hterm : ∀ m ∈ Finset.Icc j i,
      (-1 : R) ^ (m - j) * q ^ Nat.choose (m - j) 2 * qBinom q i m * qBinom q m j =
        qBinom q i j *
          ((-1 : R) ^ (m - j) * q ^ Nat.choose (m - j) 2 * qBinom q (i - j) (m - j)) := by
    intro m hm
    obtain ⟨hjm, _⟩ := Finset.mem_Icc.mp hm
    rw [mul_assoc (_ * _), qBinom_mul_qBinom q hjm]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hbij :
      ∑ m ∈ Finset.Icc j i,
          (-1 : R) ^ (m - j) * q ^ Nat.choose (m - j) 2 * qBinom q (i - j) (m - j) =
        ∑ k ∈ Finset.range (i - j + 1),
          (-1 : R) ^ k * q ^ Nat.choose k 2 * qBinom q (i - j) k := by
    refine Finset.sum_nbij' (fun m ↦ m - j) (fun k ↦ j + k) ?_ ?_ ?_ ?_ fun _ _ ↦ rfl
    · intro m hm; obtain ⟨_, hmi⟩ := Finset.mem_Icc.mp hm; exact Finset.mem_range.mpr (by omega)
    · intro k hk; have hk' := Finset.mem_range.mp hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro m hm; obtain ⟨hjm, _⟩ := Finset.mem_Icc.mp hm; omega
    · intro _ _; omega
  rw [hbij, sum_range_neg_one_pow_mul_pow_choose_two_mul_qBinom]
  rcases eq_or_ne j i with rfl | hne
  · simp
  · have hsub : i - j ≠ 0 := by omega
    simp [hne, hsub]

end OrthogonalityCommRing

/-! ### 3. Lower and Upper Gaussian Möbius Inversion -/

private lemma sum_range_sum_range_eq_sum_range_sum_Icc {M : Type*} [AddCommMonoid M] (i : ℕ)
    (F : ℕ → ℕ → M) :
    ∑ m ∈ Finset.range (i + 1), ∑ j ∈ Finset.range (m + 1), F m j =
      ∑ j ∈ Finset.range (i + 1), ∑ m ∈ Finset.Icc j i, F m j := by
  have hl : ∀ m ∈ Finset.range (i + 1),
      ∑ j ∈ Finset.range (m + 1), F m j =
        ∑ j ∈ Finset.range (i + 1), if j ≤ m then F m j else 0 := by
    intro m hm
    have hmi : m < i + 1 := Finset.mem_range.mp hm
    have hset : Finset.range (m + 1) = (Finset.range (i + 1)).filter (fun j ↦ j ≤ m) := by
      ext j; simp only [Finset.mem_range, Finset.mem_filter]; omega
    rw [hset, Finset.sum_filter]
  have hr : ∀ j ∈ Finset.range (i + 1),
      ∑ m ∈ Finset.Icc j i, F m j =
        ∑ m ∈ Finset.range (i + 1), if j ≤ m then F m j else 0 := by
    intro j _
    have hset : Finset.Icc j i = (Finset.range (i + 1)).filter (fun m ↦ j ≤ m) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]; omega
    rw [hset, Finset.sum_filter]
  rw [Finset.sum_congr rfl hl, Finset.sum_comm, Finset.sum_congr rfl hr]

private lemma sum_Icc_sum_Icc_eq_sum_Icc_sum_Icc {M : Type*} [AddCommMonoid M] (j n : ℕ)
    (F : ℕ → ℕ → M) :
    ∑ i ∈ Finset.Icc j n, ∑ k ∈ Finset.Icc i n, F i k =
      ∑ k ∈ Finset.Icc j n, ∑ i ∈ Finset.Icc j k, F i k := by
  have hl : ∀ i ∈ Finset.Icc j n,
      ∑ k ∈ Finset.Icc i n, F i k =
        ∑ k ∈ Finset.Icc j n, if i ≤ k then F i k else 0 := by
    intro i hi
    obtain ⟨hji, _⟩ := Finset.mem_Icc.mp hi
    have hset : Finset.Icc i n = (Finset.Icc j n).filter (fun k ↦ i ≤ k) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_filter]; omega
    rw [hset, Finset.sum_filter]
  have hr : ∀ k ∈ Finset.Icc j n,
      ∑ i ∈ Finset.Icc j k, F i k =
        ∑ i ∈ Finset.Icc j n, if i ≤ k then F i k else 0 := by
    intro k hk
    obtain ⟨_, hkn⟩ := Finset.mem_Icc.mp hk
    have hset : Finset.Icc j k = (Finset.Icc j n).filter (fun i ↦ i ≤ k) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_filter]; omega
    rw [hset, Finset.sum_filter]
  rw [Finset.sum_congr rfl hl, Finset.sum_comm, Finset.sum_congr rfl hr]

section InversionModule

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Lower Gaussian Möbius inversion on an $R$-module $M$: if
$y_m = \sum_{j=0}^m \binom{m}{j}_q \cdot x_j$ for all $m \le i$, then
$x_i = \sum_{m=0}^i (-1)^{i - m} q^{\binom{i - m}{2}} \binom{i}{m}_q \cdot y_m$. -/
theorem eq_sum_neg_one_pow_qBinom_of_eq_sum_qBinom (q : R) {x y : ℕ → M} {i : ℕ}
    (hy : ∀ m ≤ i, y m = ∑ j ∈ Finset.range (m + 1), qBinom q m j • x j) :
    x i =
      ∑ m ∈ Finset.range (i + 1),
        ((-1 : R) ^ (i - m) * q ^ Nat.choose (i - m) 2 * qBinom q i m) • y m := by
  symm
  have hsub :
      ∑ m ∈ Finset.range (i + 1),
          ((-1 : R) ^ (i - m) * q ^ Nat.choose (i - m) 2 * qBinom q i m) • y m =
        ∑ m ∈ Finset.range (i + 1),
          ∑ j ∈ Finset.range (m + 1),
            ((-1 : R) ^ (i - m) * q ^ Nat.choose (i - m) 2 * qBinom q i m * qBinom q m j) •
              x j := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [hy m (Nat.le_of_lt_succ (Finset.mem_range.mp hm)), Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ smul_smul _ _ _
  rw [hsub, sum_range_sum_range_eq_sum_range_sum_Icc]
  have hinner : ∀ j ∈ Finset.range (i + 1),
      (∑ m ∈ Finset.Icc j i,
          ((-1 : R) ^ (i - m) * q ^ Nat.choose (i - m) 2 * qBinom q i m * qBinom q m j) • x j) =
        if j = i then x j else 0 := by
    intro j hj
    rw [← Finset.sum_smul,
      sum_Icc_neg_one_pow_sub_mul_qBinom_mul_qBinom q (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hinner]; simp

/-- Converse lower Gaussian Möbius inversion on an $R$-module $M$: if
$x_m = \sum_{j=0}^m (-1)^{m - j} q^{\binom{m - j}{2}} \binom{m}{j}_q \cdot y_j$ for all $m \le i$,
then $y_i = \sum_{m=0}^i \binom{i}{m}_q \cdot x_m$. -/
theorem eq_sum_qBinom_of_eq_sum_neg_one_pow_qBinom (q : R) {x y : ℕ → M} {i : ℕ}
    (hx : ∀ m ≤ i, x m =
      ∑ j ∈ Finset.range (m + 1),
        ((-1 : R) ^ (m - j) * q ^ Nat.choose (m - j) 2 * qBinom q m j) • y j) :
    y i = ∑ m ∈ Finset.range (i + 1), qBinom q i m • x m := by
  symm
  have hsub :
      ∑ m ∈ Finset.range (i + 1), qBinom q i m • x m =
        ∑ m ∈ Finset.range (i + 1),
          ∑ j ∈ Finset.range (m + 1),
            ((-1 : R) ^ (m - j) * q ^ Nat.choose (m - j) 2 * qBinom q i m * qBinom q m j) •
              y j := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [hx m (Nat.le_of_lt_succ (Finset.mem_range.mp hm)), Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul]; congr 1; ring
  rw [hsub, sum_range_sum_range_eq_sum_range_sum_Icc]
  have hinner : ∀ j ∈ Finset.range (i + 1),
      (∑ m ∈ Finset.Icc j i,
          ((-1 : R) ^ (m - j) * q ^ Nat.choose (m - j) 2 * qBinom q i m * qBinom q m j) • y j) =
        if j = i then y j else 0 := by
    intro j hj
    rw [← Finset.sum_smul, sum_Icc_neg_one_pow_sub_low_mul_qBinom_mul_qBinom q
      (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hinner]; simp

/-- Bounded bidirectional lower Gaussian Möbius inversion equivalence on an $R$-module $M$. -/
theorem forall_le_eq_sum_qBinom_iff (q : R) {x y : ℕ → M} (N : ℕ) :
    (∀ m ≤ N, y m = ∑ j ∈ Finset.range (m + 1), qBinom q m j • x j) ↔
      (∀ i ≤ N, x i =
        ∑ m ∈ Finset.range (i + 1),
          ((-1 : R) ^ (i - m) * q ^ Nat.choose (i - m) 2 * qBinom q i m) • y m) :=
  ⟨fun hy _ hi ↦ eq_sum_neg_one_pow_qBinom_of_eq_sum_qBinom q fun m hmi ↦ hy m (hmi.trans hi),
    fun hx _ hm ↦ eq_sum_qBinom_of_eq_sum_neg_one_pow_qBinom q fun j hjm ↦ hx j (hjm.trans hm)⟩

/-- Bidirectional lower Gaussian Möbius inversion equivalence for sequences in an $R$-module $M$. -/
theorem forall_eq_sum_qBinom_iff (q : R) {x y : ℕ → M} :
    (∀ m, y m = ∑ j ∈ Finset.range (m + 1), qBinom q m j • x j) ↔
      (∀ i, x i =
        ∑ m ∈ Finset.range (i + 1),
          ((-1 : R) ^ (i - m) * q ^ Nat.choose (i - m) 2 * qBinom q i m) • y m) :=
  ⟨fun hy _ ↦ eq_sum_neg_one_pow_qBinom_of_eq_sum_qBinom q fun m _ ↦ hy m,
    fun hx _ ↦ eq_sum_qBinom_of_eq_sum_neg_one_pow_qBinom q fun m _ ↦ hx m⟩

/-- Upper Gaussian Möbius inversion on an $R$-module $M$: for $j \le n$, if
$y_i = \sum_{k=i}^n \binom{k}{i}_q \cdot x_k$ for every $i \in \{j, \dots, n\}$, then
$x_j = \sum_{i=j}^n (-1)^{i - j} q^{\binom{i - j}{2}} \binom{i}{j}_q \cdot y_i$. -/
theorem eq_sum_Icc_neg_one_pow_qBinom_of_eq_sum_Icc_qBinom (q : R) {x y : ℕ → M} {n j : ℕ}
    (hjn : j ≤ n)
    (hy : ∀ i ∈ Finset.Icc j n, y i = ∑ k ∈ Finset.Icc i n, qBinom q k i • x k) :
    x j =
      ∑ i ∈ Finset.Icc j n,
        ((-1 : R) ^ (i - j) * q ^ Nat.choose (i - j) 2 * qBinom q i j) • y i := by
  symm
  have hsub :
      ∑ i ∈ Finset.Icc j n,
          ((-1 : R) ^ (i - j) * q ^ Nat.choose (i - j) 2 * qBinom q i j) • y i =
        ∑ i ∈ Finset.Icc j n,
          ∑ k ∈ Finset.Icc i n,
            ((-1 : R) ^ (i - j) * q ^ Nat.choose (i - j) 2 * qBinom q k i * qBinom q i j) •
              x k := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [hy i hi, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_smul]; congr 1; ring
  rw [hsub, sum_Icc_sum_Icc_eq_sum_Icc_sum_Icc]
  have hinner : ∀ k ∈ Finset.Icc j n,
      (∑ i ∈ Finset.Icc j k,
          ((-1 : R) ^ (i - j) * q ^ Nat.choose (i - j) 2 * qBinom q k i * qBinom q i j) • x k) =
        if j = k then x k else 0 := by
    intro k hk
    obtain ⟨hjk, _⟩ := Finset.mem_Icc.mp hk
    rw [← Finset.sum_smul, sum_Icc_neg_one_pow_sub_low_mul_qBinom_mul_qBinom q hjk]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq]; simp [hjn]

/-- Converse upper Gaussian Möbius inversion on an $R$-module $M$: for $j \le n$, if
$x_i = \sum_{k=i}^n (-1)^{k - i} q^{\binom{k - i}{2}} \binom{k}{i}_q \cdot y_k$ for every
$i \in \{j, \dots, n\}$, then $y_j = \sum_{i=j}^n \binom{i}{j}_q \cdot x_i$. -/
theorem eq_sum_Icc_qBinom_of_eq_sum_Icc_neg_one_pow_qBinom (q : R) {x y : ℕ → M} {n j : ℕ}
    (hjn : j ≤ n)
    (hx : ∀ i ∈ Finset.Icc j n, x i =
      ∑ k ∈ Finset.Icc i n,
        ((-1 : R) ^ (k - i) * q ^ Nat.choose (k - i) 2 * qBinom q k i) • y k) :
    y j = ∑ i ∈ Finset.Icc j n, qBinom q i j • x i := by
  symm
  have hsub :
      ∑ i ∈ Finset.Icc j n, qBinom q i j • x i =
        ∑ i ∈ Finset.Icc j n,
          ∑ k ∈ Finset.Icc i n,
            ((-1 : R) ^ (k - i) * q ^ Nat.choose (k - i) 2 * qBinom q k i * qBinom q i j) •
              y k := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [hx i hi, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_smul]; congr 1; ring
  rw [hsub, sum_Icc_sum_Icc_eq_sum_Icc_sum_Icc]
  have hinner : ∀ k ∈ Finset.Icc j n,
      (∑ i ∈ Finset.Icc j k,
          ((-1 : R) ^ (k - i) * q ^ Nat.choose (k - i) 2 * qBinom q k i * qBinom q i j) • y k) =
        if j = k then y k else 0 := by
    intro k hk
    obtain ⟨hjk, _⟩ := Finset.mem_Icc.mp hk
    rw [← Finset.sum_smul, sum_Icc_neg_one_pow_sub_mul_qBinom_mul_qBinom q hjk]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq]; simp [hjn]

/-- Bidirectional upper Gaussian Möbius inversion equivalence on $\{0, \dots, n\}$ for sequences in
an $R$-module $M$. -/
theorem forall_le_eq_sum_Icc_qBinom_iff (q : R) {x y : ℕ → M} (n : ℕ) :
    (∀ i ≤ n, y i = ∑ k ∈ Finset.Icc i n, qBinom q k i • x k) ↔
      (∀ j ≤ n, x j =
        ∑ i ∈ Finset.Icc j n,
          ((-1 : R) ^ (i - j) * q ^ Nat.choose (i - j) 2 * qBinom q i j) • y i) :=
  ⟨fun hy _ hj ↦ eq_sum_Icc_neg_one_pow_qBinom_of_eq_sum_Icc_qBinom q hj
      fun i hi ↦ hy i (Finset.mem_Icc.mp hi).2,
    fun hx _ hi ↦ eq_sum_Icc_qBinom_of_eq_sum_Icc_neg_one_pow_qBinom q hi
      fun k hk ↦ hx k (Finset.mem_Icc.mp hk).2⟩

end InversionModule

section InversionCommRing

variable {R : Type*} [CommRing R]

/-- Ring-valued lower Gaussian Möbius inversion over any commutative ring $R$: if
$y_m = \sum_{j=0}^m \binom{m}{j}_q x_j$ for all $m \le i$, then
$x_i = \sum_{m=0}^i (-1)^{i - m} q^{\binom{i - m}{2}} \binom{i}{m}_q y_m$. -/
theorem eq_sum_neg_one_pow_qBinom_mul_of_eq_sum_qBinom_mul (q : R) {x y : ℕ → R} {i : ℕ}
    (hy : ∀ m ≤ i, y m = ∑ j ∈ Finset.range (m + 1), qBinom q m j * x j) :
    x i =
      ∑ m ∈ Finset.range (i + 1),
        (-1 : R) ^ (i - m) * q ^ Nat.choose (i - m) 2 * qBinom q i m * y m :=
  eq_sum_neg_one_pow_qBinom_of_eq_sum_qBinom (M := R) q hy

/-- Ring-valued converse lower Gaussian Möbius inversion over any commutative ring $R$. -/
theorem eq_sum_qBinom_mul_of_eq_sum_neg_one_pow_qBinom_mul (q : R) {x y : ℕ → R} {i : ℕ}
    (hx : ∀ m ≤ i, x m =
      ∑ j ∈ Finset.range (m + 1),
        (-1 : R) ^ (m - j) * q ^ Nat.choose (m - j) 2 * qBinom q m j * y j) :
    y i = ∑ m ∈ Finset.range (i + 1), qBinom q i m * x m :=
  eq_sum_qBinom_of_eq_sum_neg_one_pow_qBinom (M := R) q hx

/-- Bounded bidirectional ring-valued lower Gaussian Möbius inversion equivalence over any
commutative ring $R$. -/
theorem forall_le_eq_sum_qBinom_mul_iff (q : R) {x y : ℕ → R} (N : ℕ) :
    (∀ m ≤ N, y m = ∑ j ∈ Finset.range (m + 1), qBinom q m j * x j) ↔
      (∀ i ≤ N, x i =
        ∑ m ∈ Finset.range (i + 1),
          (-1 : R) ^ (i - m) * q ^ Nat.choose (i - m) 2 * qBinom q i m * y m) :=
  forall_le_eq_sum_qBinom_iff (M := R) q N

/-- Bidirectional ring-valued lower Gaussian Möbius inversion equivalence over any commutative ring
$R$. -/
theorem forall_eq_sum_qBinom_mul_iff (q : R) {x y : ℕ → R} :
    (∀ m, y m = ∑ j ∈ Finset.range (m + 1), qBinom q m j * x j) ↔
      (∀ i, x i =
        ∑ m ∈ Finset.range (i + 1),
          (-1 : R) ^ (i - m) * q ^ Nat.choose (i - m) 2 * qBinom q i m * y m) :=
  forall_eq_sum_qBinom_iff (M := R) q

/-- Ring-valued upper Gaussian Möbius inversion over any commutative ring $R$: for $j \le n$, if
$y_i = \sum_{k=i}^n \binom{k}{i}_q x_k$ for every $i \in \{j, \dots, n\}$, then
$x_j = \sum_{i=j}^n (-1)^{i - j} q^{\binom{i - j}{2}} \binom{i}{j}_q y_i$. -/
theorem eq_sum_Icc_neg_one_pow_qBinom_mul_of_eq_sum_Icc_qBinom_mul (q : R) {x y : ℕ → R} {n j : ℕ}
    (hjn : j ≤ n)
    (hy : ∀ i ∈ Finset.Icc j n, y i = ∑ k ∈ Finset.Icc i n, qBinom q k i * x k) :
    x j =
      ∑ i ∈ Finset.Icc j n,
        (-1 : R) ^ (i - j) * q ^ Nat.choose (i - j) 2 * qBinom q i j * y i :=
  eq_sum_Icc_neg_one_pow_qBinom_of_eq_sum_Icc_qBinom (M := R) q hjn hy

/-- Ring-valued converse upper Gaussian Möbius inversion over any commutative ring $R$. -/
theorem eq_sum_Icc_qBinom_mul_of_eq_sum_Icc_neg_one_pow_qBinom_mul (q : R) {x y : ℕ → R} {n j : ℕ}
    (hjn : j ≤ n)
    (hx : ∀ i ∈ Finset.Icc j n, x i =
      ∑ k ∈ Finset.Icc i n,
        (-1 : R) ^ (k - i) * q ^ Nat.choose (k - i) 2 * qBinom q k i * y k) :
    y j = ∑ i ∈ Finset.Icc j n, qBinom q i j * x i :=
  eq_sum_Icc_qBinom_of_eq_sum_Icc_neg_one_pow_qBinom (M := R) q hjn hx

/-- Bidirectional ring-valued upper Gaussian Möbius inversion equivalence on $\{0, \dots, n\}$ over
any commutative ring $R$. -/
theorem forall_le_eq_sum_Icc_qBinom_mul_iff (q : R) {x y : ℕ → R} (n : ℕ) :
    (∀ i ≤ n, y i = ∑ k ∈ Finset.Icc i n, qBinom q k i * x k) ↔
      (∀ j ≤ n, x j =
        ∑ i ∈ Finset.Icc j n,
          (-1 : R) ^ (i - j) * q ^ Nat.choose (i - j) 2 * qBinom q i j * y i) :=
  forall_le_eq_sum_Icc_qBinom_iff (M := R) q n

end InversionCommRing

/-! ### 4. Landsberg's Rank-Counting Power Identity -/

section LandsbergCommRing

variable {R : Type*} [CommRing R]

private lemma prod_pow_succ_sub_pow (q : R) (k : ℕ) :
    ∏ s ∈ Finset.range (k + 1), (q ^ (k + 1) - q ^ s) =
      (q ^ (k + 1) - 1) * q ^ k * ∏ u ∈ Finset.range k, (q ^ k - q ^ u) := by
  rw [Finset.prod_range_succ', pow_zero]
  have hfac :
      ∏ u ∈ Finset.range k, (q ^ (k + 1) - q ^ (u + 1)) =
        ∏ u ∈ Finset.range k, (q * (q ^ k - q ^ u)) :=
    Finset.prod_congr rfl fun u _ ↦ by rw [pow_succ', pow_succ']; ring
  rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]; ring

private lemma landsberg_term_step (q : R) {r k : ℕ} (hk : k ≤ r) :
    q ^ k * (qBinom q r k * ∏ s ∈ Finset.range k, (q ^ k - q ^ s)) +
        qBinom q r (k + 1) * ∏ s ∈ Finset.range (k + 1), (q ^ (k + 1) - q ^ s) =
      q ^ r * (qBinom q r k * ∏ s ∈ Finset.range k, (q ^ k - q ^ s)) := by
  have hnext :
      qBinom q r (k + 1) * ∏ s ∈ Finset.range (k + 1), (q ^ (k + 1) - q ^ s) =
        (q ^ r - q ^ k) * (qBinom q r k * ∏ s ∈ Finset.range k, (q ^ k - q ^ s)) := by
    calc qBinom q r (k + 1) * ∏ s ∈ Finset.range (k + 1), (q ^ (k + 1) - q ^ s)
        = (qBinom q r (k + 1) * (q ^ (k + 1) - 1)) * q ^ k *
            ∏ s ∈ Finset.range k, (q ^ k - q ^ s) := by
          rw [prod_pow_succ_sub_pow]; ring
      _ = (q ^ k * (q ^ (r - k) - 1)) *
            (qBinom q r k * ∏ s ∈ Finset.range k, (q ^ k - q ^ s)) := by
          rw [qBinom_mul_pow_sub_one_ring]; ring
      _ = (q ^ r - q ^ k) * (qBinom q r k * ∏ s ∈ Finset.range k, (q ^ k - q ^ s)) := by
          congr 1; rw [mul_sub, mul_one, ← pow_add, show k + (r - k) = r by omega]
  rw [hnext]; ring

/-- Landsberg's rank-counting power identity over any commutative ring $R$: for all $q \in R$ and
$j, r \in \mathbb{N}$,
$q^{j r} = \sum_{i=0}^r \binom{j}{i}_q \binom{r}{i}_q \prod_{s=0}^{i-1} (q^i - q^s)$. -/
theorem pow_mul_eq_sum_qBinom_mul_qBinom_prod (q : R) (j r : ℕ) :
    q ^ (j * r) =
      ∑ i ∈ Finset.range (r + 1),
        qBinom q j i * qBinom q r i * ∏ s ∈ Finset.range i, (q ^ i - q ^ s) := by
  let T : ℕ → R := fun i ↦ qBinom q r i * ∏ s ∈ Finset.range i, (q ^ i - q ^ s)
  simp_rw [mul_assoc]
  change q ^ (j * r) = ∑ i ∈ Finset.range (r + 1), qBinom q j i * T i
  induction j with
  | zero => rw [zero_mul, pow_zero, Finset.sum_range_succ']; simp [T]
  | succ j ih =>
    have hTr : T (r + 1) = 0 := by simp [T, qBinom_eq_zero_of_lt q (Nat.lt_succ_self r)]
    have hsum1 :
        ∑ k ∈ Finset.range (r + 1), qBinom q j k * (q ^ k * T k) =
          (∑ k ∈ Finset.range r, q ^ (k + 1) * qBinom q j (k + 1) * T (k + 1)) +
            qBinom q (j + 1) 0 * T 0 := by
      rw [Finset.sum_range_succ']
      congr 1
      · exact Finset.sum_congr rfl fun k _ ↦ by ring
      · simp
    have hsum2 :
        ∑ k ∈ Finset.range (r + 1), qBinom q j k * T (k + 1) =
          ∑ k ∈ Finset.range r, qBinom q j k * T (k + 1) := by
      rw [Finset.sum_range_succ, hTr, mul_zero, add_zero]
    calc q ^ ((j + 1) * r)
        = q ^ r * q ^ (j * r) := by rw [Nat.succ_mul, add_comm, pow_add]
      _ = ∑ k ∈ Finset.range (r + 1), qBinom q j k * (q ^ r * T k) := by
          rw [ih, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ = ∑ k ∈ Finset.range (r + 1), qBinom q j k * (q ^ k * T k + T (k + 1)) :=
          Finset.sum_congr rfl fun k hk ↦ by
            rw [← landsberg_term_step q (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]
      _ = (∑ k ∈ Finset.range (r + 1), qBinom q j k * (q ^ k * T k)) +
            ∑ k ∈ Finset.range (r + 1), qBinom q j k * T (k + 1) := by
          simp only [mul_add, Finset.sum_add_distrib]
      _ = (∑ k ∈ Finset.range r, (q ^ (k + 1) * qBinom q j (k + 1) + qBinom q j k) * T (k + 1)) +
            qBinom q (j + 1) 0 * T 0 := by
          rw [hsum1, hsum2, show (∑ k ∈ Finset.range r, q ^ (k + 1) * qBinom q j (k + 1) *
              T (k + 1) + qBinom q (j + 1) 0 * T 0) + ∑ k ∈ Finset.range r, qBinom q j k *
              T (k + 1) = (∑ k ∈ Finset.range r, q ^ (k + 1) * qBinom q j (k + 1) * T (k + 1) +
              ∑ k ∈ Finset.range r, qBinom q j k * T (k + 1)) + qBinom q (j + 1) 0 * T 0 by ring,
            ← Finset.sum_add_distrib]
          congr 1; exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ = ∑ i ∈ Finset.range (r + 1), qBinom q (j + 1) i * T i := by
          rw [Finset.sum_range_succ']; simp only [qBinom_succ_succ]

end LandsbergCommRing

section LandsbergNat

/-- Landsberg's rank-counting power identity in $\mathbb{N}$ for $q \ge 1$ (under truncated
subtraction):
$q^{j r} = \sum_{i=0}^r \binom{j}{i}_q \binom{r}{i}_q \prod_{s=0}^{i-1} (q^i - q^s)$. -/
theorem nat_pow_mul_eq_sum_qBinom_mul_qBinom_prod {q : ℕ} (hq : 1 ≤ q) (j r : ℕ) :
    q ^ (j * r) =
      ∑ i ∈ Finset.range (r + 1),
        qBinom q j i * qBinom q r i * ∏ s ∈ Finset.range i, (q ^ i - q ^ s) := by
  rw [← @Nat.cast_inj ℤ, Nat.cast_pow, Nat.cast_sum]
  have hcast : ∀ n k, ((qBinom q n k : ℕ) : ℤ) = qBinom (q : ℤ) n k :=
    (Nat.castRingHom ℤ).map_qBinom q
  have hrhs : ∀ i ∈ Finset.range (r + 1),
      ((qBinom q j i * qBinom q r i * ∏ s ∈ Finset.range i, (q ^ i - q ^ s) : ℕ) : ℤ) =
        qBinom (q : ℤ) j i * qBinom (q : ℤ) r i *
          ∏ s ∈ Finset.range i, ((q : ℤ) ^ i - (q : ℤ) ^ s) := by
    intro i _
    rw [Nat.cast_mul, Nat.cast_mul, hcast, hcast, Nat.cast_prod]
    congr 1
    refine Finset.prod_congr rfl fun s hs ↦ ?_
    rw [Nat.cast_sub (Nat.pow_le_pow_right hq (Nat.le_of_lt (Finset.mem_range.mp hs))),
      Nat.cast_pow, Nat.cast_pow]
  rw [Finset.sum_congr rfl hrhs]
  exact pow_mul_eq_sum_qBinom_mul_qBinom_prod (q : ℤ) j r

/-- Sharpness witness for the hypothesis $1 \le q$ in
`GaussianBinomial.nat_pow_mul_eq_sum_qBinom_mul_qBinom_prod`: at $q = 0$, $j = 1$, $r = 1$ in
$\mathbb{N}$, truncated subtraction $0^1 - 0^0 = 0$ yields
$0^{1 \cdot 1} = 0 \ne 1 =
\sum_{i=0}^1 \binom{1}{i}_0 \binom{1}{i}_0 \prod_{s=0}^{i-1} (0^i - 0^s)$. -/
theorem nat_pow_mul_ne_sum_qBinom_mul_qBinom_prod_zero :
    (0 : ℕ) ^ (1 * 1) ≠
      ∑ i ∈ Finset.range (1 + 1),
        qBinom 0 1 i * qBinom 0 1 i * ∏ s ∈ Finset.range i, ((0 : ℕ) ^ i - 0 ^ s) := by
  decide

end LandsbergNat

/-! ### 5. Concrete Evaluations and Non-Vacuity Witnesses -/

section GaussianInversionWitnesses

/-- Concrete evaluation of Cauchy's $q$-binomial identity in $\mathbb{Z}$ at $q = 2$, $z = 1$,
$n = 3$: both $\prod_{k=0}^2 (1 + 2^k) = 2 \cdot 3 \cdot 5$ and
$\sum_{m=0}^3 2^{\binom{m}{2}} \binom{3}{m}_2 = 1 + 7 + 14 + 8$ evaluate to $30$. -/
theorem cauchy_qBinom_two_one_three :
    ∏ k ∈ Finset.range 3, (1 + (2 : ℤ) ^ k) = 30 ∧
      ∑ m ∈ Finset.range (3 + 1), (2 : ℤ) ^ Nat.choose m 2 * qBinom (2 : ℤ) 3 m = 30 := by
  decide

/-- Concrete evaluation of Landsberg's rank-counting sum in $\mathbb{N}$ at $q = 2$, $j = 2$,
$r = 2$: the strata $i = 0, 1, 2$ contribute $1 + 9 + 6 = 16 = 2^{2 \cdot 2}$. -/
theorem sum_qBinom_two_two_mul_prod_eq_sixteen :
    ∑ i ∈ Finset.range (2 + 1),
        qBinom 2 2 i * qBinom 2 2 i * (∏ s ∈ Finset.range i, (2 ^ i - 2 ^ s)) = 16 := by
  decide

/-- Concrete non-vacuity witness for lower Gaussian Möbius inversion over $\mathbb{Z}$ at $q = 2$:
applying the alternating Gaussian Möbius sum to $y_m = \sum_{j=0}^m \binom{m}{j}_2 (j + 1)$ at
$i = 2$ ($y_0 = 1$, $y_1 = 3$, $y_2 = 10$) recovers
$x_2 = 2 \cdot 1 - 3 \cdot 3 + 1 \cdot 10 = 3$. -/
theorem sum_neg_one_pow_qBinom_two_inversion_witness :
    ∑ m ∈ Finset.range (2 + 1),
        (-1 : ℤ) ^ (2 - m) * (2 : ℤ) ^ Nat.choose (2 - m) 2 * qBinom (2 : ℤ) 2 m *
          (∑ j ∈ Finset.range (m + 1), qBinom (2 : ℤ) m j * (j + 1 : ℤ)) = 3 := by
  have h :=
    eq_sum_neg_one_pow_qBinom_mul_of_eq_sum_qBinom_mul (2 : ℤ)
      (x := fun j ↦ (j + 1 : ℤ))
      (y := fun m ↦ ∑ j ∈ Finset.range (m + 1), qBinom (2 : ℤ) m j * (j + 1 : ℤ))
      (i := 2) fun _ _ ↦ rfl
  omega

end GaussianInversionWitnesses

end GaussianBinomial
