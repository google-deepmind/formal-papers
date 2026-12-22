module

public import PaperLib.Analysis.QCalculus.QBinomial
public import PaperLib.NumberTheory.QSeries.A2Bailey

import PaperLib.NumberTheory.QSeries.WarnaarSums

/-!
# Integer-Indexed Gaussian $q$-Binomial Coefficients

This module develops the integer-indexed Gaussian $q$-binomial coefficient
`QAnalogue.zBinom` extending `QAnalogue.qBinom` from $\mathbb{N} \times \mathbb{N}$ to
$\mathbb{Z} \times \mathbb{Z}$ by zero outside $\mathbb{N} \times \mathbb{N}$, together with its
boundary, symmetry, finite-support, $q$-Pascal recurrence, reciprocal-$q$-Pochhammer bridge,
uniform disk bound, and $L \to \infty$ analytic limit theory.

## Main declarations

* `QAnalogue.qBinom_zero_base`: specialization $\binom{n}{k}_0 = \mathbf{1}_{k \le n}$ at $q = 0$.
* `QAnalogue.zBinom`, `QAnalogue.zBinom_def`, `QAnalogue.zBinom_natCast`,
  `QAnalogue.zBinom_of_nonneg`, `QAnalogue.zBinom_of_neg_left`, `QAnalogue.zBinom_of_neg_right`,
  `QAnalogue.zBinom_zero_right`, `QAnalogue.zBinom_zero_left`, `QAnalogue.zBinom_self`,
  `QAnalogue.zBinom_eq_zero_of_lt`, `QAnalogue.zBinom_zero_base`, `QAnalogue.zBinom_one_left`,
  `QAnalogue.map_zBinom`: definition and algebraic evaluation API over an arbitrary semiring `A`.
* `QAnalogue.zBinom_sub_self`, `QAnalogue.zBinom_sub_self_symm`,
  `QAnalogue.zBinom_two_mul_add_sub`, `QAnalogue.zBinom_add_sub_eq_zero_of_not_mem_Icc`,
  `QAnalogue.zBinom_add_eq_zero_of_not_mem_Icc`: reflection symmetries and `Finset.Icc` support
  vanishing for $\binom{2 L + a}{L \pm j}_q$.
* `QAnalogue.zBinom_succ_left`, `QAnalogue.zBinom_succ_left'`, `QAnalogue.zBinom_succ_left_zpow`,
  `QAnalogue.zBinom_succ_left'_zpow`, `QAnalogue.zBinom_eq_qPochhammer_mul_invQPoch`:
  integer-indexed $q$-Pascal recurrences for $n \ge 0$ and the `QSeries.A2Bailey.invQPoch`
  representation over fields.
* `QAnalogue.exists_norm_zBinom_le`, `QAnalogue.tendsto_qBinom_atTop`,
  `QAnalogue.tendsto_zBinom_atTop`, `QAnalogue.tendsto_zBinom_two_mul_add_sub`,
  `QAnalogue.tendsto_zBinom_two_mul_add_add`: uniform norm bound on the open unit disk
  $\lVert q \rVert < 1$ and $L \to \infty$ limits to $(q)_j^{-1}$ and $(q; q)_\infty^{-1}$.
* `QAnalogue.zBinom_neg_witness`, `QAnalogue.zBinom_pos_witness`,
  `QAnalogue.tendsto_zBinom_witness`: concrete non-vacuity and vanishing witnesses.

## References

* Alexander Berkovich, *On the q-binomial identities involving the Legendre symbol modulo 3*,
  arXiv:2302.06017 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace QAnalogue

/-! ### Base-zero specialization and `zBinom` algebraic API -/

section ZBinomAPI

variable {A : Type*} [Semiring A]

/-- Specialization $\binom{n}{k}_0 = \mathbf{1}_{k \le n}$ of `QAnalogue.qBinom` at base $q = 0$
over any semiring `A`. -/
@[simp, grind =]
theorem qBinom_zero_base (n k : ℕ) : qBinom (0 : A) n k = if k ≤ n then 1 else 0 := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [qBinom_succ_succ, zero_pow (Nat.succ_ne_zero k), zero_mul, zero_add, ih]
      simp

/-- Integer-indexed Gaussian $q$-binomial coefficient $\binom{n}{k}_q$ over a semiring `A`:
agrees with `QAnalogue.qBinom q n.toNat k.toNat` for $0 \le n$ and $0 \le k$, and vanishes
otherwise (in particular when $n < 0$, $k < 0$, or $n < k$). -/
def zBinom (q : A) (n k : ℤ) : A :=
  if 0 ≤ n ∧ 0 ≤ k then qBinom q n.toNat k.toNat else 0

/-- Explicit piecewise unfolding of `QAnalogue.zBinom`. -/
theorem zBinom_def (q : A) (n k : ℤ) :
    zBinom q n k = if 0 ≤ n ∧ 0 ≤ k then qBinom q n.toNat k.toNat else 0 :=
  rfl

/-- On natural numbers $n, k \in \mathbb{N}$, `QAnalogue.zBinom` agrees with `QAnalogue.qBinom`. -/
@[simp, grind =]
theorem zBinom_natCast (q : A) (n k : ℕ) : zBinom q (n : ℤ) (k : ℤ) = qBinom q n k := by
  simp [zBinom_def]

/-- Evaluation of `QAnalogue.zBinom` when both integer indices are nonnegative. -/
theorem zBinom_of_nonneg (q : A) {n k : ℤ} (hn : 0 ≤ n) (hk : 0 ≤ k) :
    zBinom q n k = qBinom q n.toNat k.toNat := by
  rw [zBinom_def, ite_eq_left ⟨hn, hk⟩]

/-- Vanishing $\binom{n}{k}_q = 0$ for negative upper index $n < 0$. -/
@[simp, grind =]
theorem zBinom_of_neg_left (q : A) {n : ℤ} (hn : n < 0) (k : ℤ) : zBinom q n k = 0 := by
  rw [zBinom_def, ite_eq_right (fun h ↦ by omega)]

/-- Vanishing $\binom{n}{k}_q = 0$ for negative lower index $k < 0$. -/
@[simp, grind =]
theorem zBinom_of_neg_right (q : A) (n : ℤ) {k : ℤ} (hk : k < 0) : zBinom q n k = 0 := by
  rw [zBinom_def, ite_eq_right (fun h ↦ by omega)]

/-- Right-zero boundary evaluation $\binom{n}{0}_q = 1$ for $0 \le n$. -/
@[simp, grind =]
theorem zBinom_zero_right (q : A) {n : ℤ} (hn : 0 ≤ n) : zBinom q n 0 = 1 := by
  rw [zBinom_of_nonneg q hn le_rfl, Int.toNat_zero, qBinom_zero_right]

/-- Left-zero boundary evaluation $\binom{0}{k}_q = \delta_{k, 0}$ for all $k \in \mathbb{Z}$. -/
@[simp, grind =]
theorem zBinom_zero_left (q : A) (k : ℤ) : zBinom q 0 k = if k = 0 then 1 else 0 := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · rw [zBinom_of_neg_right q 0 hk, ite_eq_right hk.ne]
  · simp [zBinom_zero_right q le_rfl]
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = (m + 1 : ℕ) := ⟨(k - 1).toNat, by omega⟩
    rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, zBinom_natCast, qBinom_zero_left_succ,
      ite_eq_right (by omega)]

/-- Diagonal evaluation $\binom{n}{n}_q = 1$ for $0 \le n$. -/
@[simp, grind =]
theorem zBinom_self (q : A) {n : ℤ} (hn : 0 ≤ n) : zBinom q n n = 1 := by
  rw [zBinom_of_nonneg q hn hn, qBinom_self]

/-- Vanishing $\binom{n}{k}_q = 0$ whenever $n < k$ for any $n, k \in \mathbb{Z}$. -/
@[simp, grind =]
theorem zBinom_eq_zero_of_lt (q : A) {n k : ℤ} (h : n < k) : zBinom q n k = 0 := by
  by_cases hn : 0 ≤ n
  · have hk : 0 ≤ k := by omega
    rw [zBinom_of_nonneg q hn hk]
    exact qBinom_eq_zero_of_lt q (by omega)
  · exact zBinom_of_neg_left q (not_le.mp hn) k

/-- Specialization $\binom{n}{k}_0 = \mathbf{1}_{0 \le k \le n}$ at base $q = 0$ over any
semiring `A`. -/
@[simp, grind =]
theorem zBinom_zero_base (n k : ℤ) :
    zBinom (0 : A) n k = if 0 ≤ k ∧ k ≤ n then 1 else 0 := by
  by_cases hk : 0 ≤ k
  · by_cases hkn : k ≤ n
    · rw [zBinom_of_nonneg 0 (by omega) hk, qBinom_zero_base, ite_eq_left (by omega),
        ite_eq_left ⟨hk, hkn⟩]
    · rw [zBinom_eq_zero_of_lt 0 (not_le.mp hkn), ite_eq_right (by omega)]
  · rw [zBinom_of_neg_right 0 n (not_le.mp hk), ite_eq_right (by omega)]

/-- Specialization $\binom{n}{k}_1$ at base $q = 1$ over any semiring `A`. -/
@[simp, grind =]
theorem zBinom_one_left (n k : ℤ) :
    zBinom (1 : A) n k = if 0 ≤ n ∧ 0 ≤ k then (Nat.choose n.toNat k.toNat : A) else 0 := by
  rw [zBinom_def]
  split_ifs
  · exact qBinom_one_left _ _
  · rfl

/-- Every ring homomorphism between semirings preserves `QAnalogue.zBinom`. -/
theorem map_zBinom {B : Type*} [Semiring B] (f : A →+* B) (q : A) (n k : ℤ) :
    f (zBinom q n k) = zBinom (f q) n k := by
  rw [zBinom_def, zBinom_def]
  split_ifs
  · exact map_qBinom f q n.toNat k.toNat
  · exact map_zero f

end ZBinomAPI

/-! ### Reflection symmetry and finite support -/

section SymmetryAndSupport

variable {A : Type*} [Semiring A]

/-- Reflection symmetry $\binom{n}{n - k}_q = \binom{n}{k}_q$ for $0 \le k \le n$ over any
semiring `A`. -/
theorem zBinom_sub_self (q : A) {n k : ℤ} (hk : 0 ≤ k) (hkn : k ≤ n) :
    zBinom q n (n - k) = zBinom q n k := by
  rw [zBinom_of_nonneg q (by omega) (by omega), zBinom_of_nonneg q (by omega) hk,
    show (n - k).toNat = n.toNat - k.toNat by omega]
  exact qBinom_sub_self q (by omega)

/-- Unconditional reflection symmetry $\binom{n}{n - k}_q = \binom{n}{k}_q$ for $0 \le n$ and
every $k \in \mathbb{Z}$ over any semiring `A`. -/
theorem zBinom_sub_self_symm (q : A) {n : ℤ} (hn : 0 ≤ n) (k : ℤ) :
    zBinom q n (n - k) = zBinom q n k := by
  by_cases hk0 : k < 0
  · rw [zBinom_eq_zero_of_lt q (by omega), zBinom_of_neg_right q n hk0]
  · by_cases hkn : n < k
    · rw [zBinom_of_neg_right q n (by omega), zBinom_eq_zero_of_lt q hkn]
    · rw [zBinom_of_nonneg q hn (by omega), zBinom_of_nonneg q hn (by omega),
        show (n - k).toNat = n.toNat - k.toNat by omega]
      exact qBinom_sub_self q (by omega)

/-- Shifted reflection symmetry $\binom{2 L + a}{L + a - j}_q = \binom{2 L + a}{L + j}_q$ for
$L, a \in \mathbb{N}$ and $j \in \mathbb{Z}$ over any semiring `A`. -/
theorem zBinom_two_mul_add_sub (q : A) (L a : ℕ) (j : ℤ) :
    zBinom q (2 * (L : ℤ) + a) ((L : ℤ) + a - j) =
      zBinom q (2 * (L : ℤ) + a) ((L : ℤ) + j) := by
  have h := zBinom_sub_self_symm q (n := 2 * (L : ℤ) + a) (by omega) ((L : ℤ) + j)
  rwa [show 2 * (L : ℤ) + a - ((L : ℤ) + j) = (L : ℤ) + a - j by ring] at h

/-- Finite-support vanishing: $\binom{2 L + a}{L - j}_q = 0$ whenever
$j \notin [-L - a, L]$. -/
theorem zBinom_add_sub_eq_zero_of_not_mem_Icc (q : A) (L a : ℕ) {j : ℤ}
    (hj : j ∉ Finset.Icc (-(L : ℤ) - a) L) :
    zBinom q (2 * (L : ℤ) + a) ((L : ℤ) - j) = 0 := by
  rw [Finset.mem_Icc] at hj
  rcases not_and_or.mp hj with hlt | hgt
  · exact zBinom_eq_zero_of_lt q (by omega)
  · exact zBinom_of_neg_right q _ (by omega)

/-- Finite-support vanishing: $\binom{2 L + a}{L + j}_q = 0$ whenever
$j \notin [-L, L + a]$. -/
theorem zBinom_add_eq_zero_of_not_mem_Icc (q : A) (L a : ℕ) {j : ℤ}
    (hj : j ∉ Finset.Icc (-(L : ℤ)) (L + a)) :
    zBinom q (2 * (L : ℤ) + a) ((L : ℤ) + j) = 0 := by
  rw [Finset.mem_Icc] at hj
  rcases not_and_or.mp hj with hlt | hgt
  · exact zBinom_of_neg_right q _ (by omega)
  · exact zBinom_eq_zero_of_lt q (by omega)

end SymmetryAndSupport

/-! ### Recurrences and reciprocal-$q$-Pochhammer bridge -/

section RecurrenceAndBridge

/-- Primary $q$-Pascal recurrence for `QAnalogue.zBinom` over any semiring `A`: for $0 \le n$ and
every $k \in \mathbb{Z}$,
$\binom{n + 1}{k}_q = q^{\max(k, 0)} \binom{n}{k}_q + \binom{n}{k - 1}_q$. -/
theorem zBinom_succ_left {A : Type*} [Semiring A] (q : A) {n : ℤ} (hn : 0 ≤ n) (k : ℤ) :
    zBinom q (n + 1) k = q ^ k.toNat * zBinom q n k + zBinom q n (k - 1) := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · rw [zBinom_of_neg_right q (n + 1) hk, zBinom_of_neg_right q n hk,
      zBinom_of_neg_right q n (by omega), mul_zero, add_zero]
  · rw [zBinom_zero_right q (by omega), zBinom_zero_right q hn,
      zBinom_of_neg_right q n (by omega), Int.toNat_zero, pow_zero, one_mul, add_zero]
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = (m + 1 : ℕ) := ⟨(k - 1).toNat, by omega⟩
    obtain ⟨n₀, rfl⟩ : ∃ n₀ : ℕ, n = (n₀ : ℤ) := ⟨n.toNat, by omega⟩
    rw [show (n₀ : ℤ) + 1 = ((n₀ + 1 : ℕ) : ℤ) by push_cast; rfl,
      show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by push_cast; ring,
      zBinom_natCast, zBinom_natCast, zBinom_natCast, Int.toNat_natCast, qBinom_succ_succ]

/-- Dual $q$-Pascal recurrence for `QAnalogue.zBinom` over any semiring `A`: for $0 \le n$ and
every $k \in \mathbb{Z}$,
$\binom{n + 1}{k}_q = \binom{n}{k}_q + q^{\max(n + 1 - k, 0)} \binom{n}{k - 1}_q$. -/
theorem zBinom_succ_left' {A : Type*} [Semiring A] (q : A) {n : ℤ} (hn : 0 ≤ n) (k : ℤ) :
    zBinom q (n + 1) k = zBinom q n k + q ^ (n + 1 - k).toNat * zBinom q n (k - 1) := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · rw [zBinom_of_neg_right q (n + 1) hk, zBinom_of_neg_right q n hk,
      zBinom_of_neg_right q n (by omega), mul_zero, add_zero]
  · rw [zBinom_zero_right q (by omega), zBinom_zero_right q hn,
      zBinom_of_neg_right q n (by omega), mul_zero, add_zero]
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = (m + 1 : ℕ) := ⟨(k - 1).toNat, by omega⟩
    obtain ⟨n₀, rfl⟩ : ∃ n₀ : ℕ, n = (n₀ : ℤ) := ⟨n.toNat, by omega⟩
    rw [show (n₀ : ℤ) + 1 = ((n₀ + 1 : ℕ) : ℤ) by push_cast; rfl,
      show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by push_cast; ring,
      zBinom_natCast, zBinom_natCast, zBinom_natCast]
    rcases le_or_gt m n₀ with hmn | hmn
    · rw [qBinom_succ_succ',
        show (((n₀ + 1 : ℕ) : ℤ) - ((m + 1 : ℕ) : ℤ)).toNat = n₀ - m by omega]
    · rw [qBinom_eq_zero_of_lt q (by omega), qBinom_eq_zero_of_lt q (by omega),
        qBinom_eq_zero_of_lt q hmn, mul_zero, add_zero]

/-- Primary $q$-Pascal recurrence for `QAnalogue.zBinom` with integer power $q^k$ over a division
ring `K` for $0 \le n$ and every $k \in \mathbb{Z}$. -/
theorem zBinom_succ_left_zpow {K : Type*} [DivisionRing K] (q : K) {n : ℤ} (hn : 0 ≤ n)
    (k : ℤ) :
    zBinom q (n + 1) k = q ^ k * zBinom q n k + zBinom q n (k - 1) := by
  rw [zBinom_succ_left q hn k]
  by_cases hk : 0 ≤ k
  · rw [← zpow_natCast, Int.toNat_of_nonneg hk]
  · rw [zBinom_of_neg_right q n (not_le.mp hk), mul_zero, mul_zero]

/-- Dual $q$-Pascal recurrence for `QAnalogue.zBinom` with integer power $q^{n + 1 - k}$ over a
division ring `K` for $0 \le n$ and every $k \in \mathbb{Z}$. -/
theorem zBinom_succ_left'_zpow {K : Type*} [DivisionRing K] (q : K) {n : ℤ} (hn : 0 ≤ n)
    (k : ℤ) :
    zBinom q (n + 1) k = zBinom q n k + q ^ (n + 1 - k) * zBinom q n (k - 1) := by
  rw [zBinom_succ_left' q hn k]
  by_cases hk : k ≤ n + 1
  · rw [← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr hk)]
  · have hzero : zBinom q n (k - 1) = 0 := zBinom_eq_zero_of_lt q (by omega)
    rw [hzero, mul_zero, mul_zero]

/-- Reciprocal-$q$-Pochhammer representation of `QAnalogue.zBinom` over a field `K`: for
$n \in \mathbb{N}$, $k \in \mathbb{Z}$, and $q \in K$ with $1 - q^{m + 1} \ne 0$ for all
$m \in \mathbb{N}$,
$\binom{n}{k}_q = (q; q)_n \, (q)_k^{-1} \, (q)_{n - k}^{-1}$. -/
theorem zBinom_eq_qPochhammer_mul_invQPoch {K : Type*} [Field K] {q : K}
    (hq : ∀ m : ℕ, 1 - q ^ (m + 1) ≠ 0) (n : ℕ) (k : ℤ) :
    zBinom q n k =
      TauCeti.qPochhammer q q n * QSeries.A2Bailey.invQPoch q k *
        QSeries.A2Bailey.invQPoch q ((n : ℤ) - k) := by
  by_cases hk : 0 ≤ k
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = (m : ℤ) := ⟨k.toNat, (Int.toNat_of_nonneg hk).symm⟩
    rw [zBinom_natCast, QSeries.A2Bailey.qBinom_eq_qPochhammer_mul_invQPoch hq n m]
  · rw [zBinom_of_neg_right q n (not_le.mp hk),
      QSeries.A2Bailey.invQPoch_of_neg q (not_le.mp hk), mul_zero, zero_mul]

end RecurrenceAndBridge

/-! ### Uniform norm bounds and $L \to \infty$ analytic limits -/

section AnalyticBounds

/-- Uniform norm bound on `QAnalogue.zBinom q n k` on the open unit disk $\lVert q \rVert < 1$
over $\mathbb{C}$: there exists $B > 0$ such that $\lVert \binom{n}{k}_q \rVert \le B$ for all
$n, k \in \mathbb{Z}$. -/
theorem exists_norm_zBinom_le {q : ℂ} (hq : ‖q‖ < 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ n k : ℤ, ‖zBinom q n k‖ ≤ B := by
  obtain ⟨_, B, _, hB_pos, _, hbin⟩ := QSeries.WarnaarSums.exists_qPoch_qBinom_bounds hq
  refine ⟨B, hB_pos, fun n k ↦ ?_⟩
  rw [zBinom_def]
  split_ifs
  · exact hbin n.toNat k.toNat
  · rw [norm_zero]; exact hB_pos.le

end AnalyticBounds

section NormedFieldLimits

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

/-- Large-upper-index limit for `QAnalogue.qBinom`: for $\lVert q \rVert < 1$ in a complete normed
field `𝕜` and $j \in \mathbb{N}$, $\lim_{L \to \infty} \binom{L}{j}_q = (q; q)_j^{-1}$. -/
theorem tendsto_qBinom_atTop {q : 𝕜} (hq : ‖q‖ < 1) (j : ℕ) :
    Filter.Tendsto (fun L : ℕ ↦ qBinom q L j) Filter.atTop
      (nhds (TauCeti.qPochhammer q q j)⁻¹) := by
  have hPochInf_ne : TauCeti.qPochhammerInf q q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have hlim₁ : Filter.Tendsto (fun L : ℕ ↦ TauCeti.qPochhammer q q L) Filter.atTop
      (nhds (TauCeti.qPochhammerInf q q)) :=
    TauCeti.tendsto_qPochhammer hq q
  have hlim₂ : Filter.Tendsto (fun L : ℕ ↦ TauCeti.qPochhammer q q (L - j)) Filter.atTop
      (nhds (TauCeti.qPochhammerInf q q)) :=
    hlim₁.comp (Filter.tendsto_sub_atTop_nat j)
  have hratio : Filter.Tendsto
      (fun L : ℕ ↦ TauCeti.qPochhammer q q L / TauCeti.qPochhammer q q (L - j))
      Filter.atTop (nhds (TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf q q)) :=
    hlim₁.div hlim₂ hPochInf_ne
  rw [div_self hPochInf_ne] at hratio
  have hprod : Filter.Tendsto
      (fun L : ℕ ↦ (TauCeti.qPochhammer q q L / TauCeti.qPochhammer q q (L - j)) *
        (TauCeti.qPochhammer q q j)⁻¹)
      Filter.atTop (nhds (1 * (TauCeti.qPochhammer q q j)⁻¹)) :=
    hratio.mul tendsto_const_nhds
  rw [one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop j] with L hL
  rw [QCalculus.qBinom_eq_qPochhammer_div_of_norm_lt_one hq hL]
  ring

/-- Integer-indexed large-upper-index limit: for $\lVert q \rVert < 1$ in a complete normed field
`𝕜` and $j \in \mathbb{Z}$, $\lim_{L \to \infty} \binom{L}{j}_q = (q)_j^{-1}$ (vanishing for
$j < 0$). -/
theorem tendsto_zBinom_atTop {q : 𝕜} (hq : ‖q‖ < 1) (j : ℤ) :
    Filter.Tendsto (fun L : ℕ ↦ zBinom q L j) Filter.atTop
      (nhds (QSeries.A2Bailey.invQPoch q j)) := by
  by_cases hj : 0 ≤ j
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, j = (m : ℤ) := ⟨j.toNat, (Int.toNat_of_nonneg hj).symm⟩
    simpa only [zBinom_natCast, QSeries.A2Bailey.invQPoch_natCast] using tendsto_qBinom_atTop hq m
  · have hjn : j < 0 := not_le.mp hj
    simp only [zBinom_of_neg_right q _ hjn, QSeries.A2Bailey.invQPoch_of_neg q hjn]
    exact tendsto_const_nhds

/-- Central $q$-binomial limit (difference index): for $\lVert q \rVert < 1$ in a complete normed
field `𝕜` and any $a, j \in \mathbb{Z}$,
$\lim_{L \to \infty} \binom{2 L + a}{L - j}_q = (q; q)_\infty^{-1}$. -/
theorem tendsto_zBinom_two_mul_add_sub {q : 𝕜} (hq : ‖q‖ < 1) (a j : ℤ) :
    Filter.Tendsto (fun L : ℕ ↦ zBinom q (2 * (L : ℤ) + a) ((L : ℤ) - j)) Filter.atTop
      (nhds (TauCeti.qPochhammerInf q q)⁻¹) := by
  have hPochInf_ne : TauCeti.qPochhammerInf q q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have hlim_n : Filter.Tendsto (fun L : ℕ ↦ TauCeti.qPochhammer q q (2 * (L : ℤ) + a).toNat)
      Filter.atTop (nhds (TauCeti.qPochhammerInf q q)) :=
    (TauCeti.tendsto_qPochhammer hq q).comp
      (Filter.tendsto_atTop_atTop.mpr fun K ↦ ⟨K + a.natAbs, fun L hL ↦ by omega⟩)
  have hlim_k : Filter.Tendsto (fun L : ℕ ↦ TauCeti.qPochhammer q q ((L : ℤ) - j).toNat)
      Filter.atTop (nhds (TauCeti.qPochhammerInf q q)) :=
    (TauCeti.tendsto_qPochhammer hq q).comp
      (Filter.tendsto_atTop_atTop.mpr fun K ↦ ⟨K + j.natAbs, fun L hL ↦ by omega⟩)
  have hlim_nk : Filter.Tendsto
      (fun L : ℕ ↦ TauCeti.qPochhammer q q ((2 * (L : ℤ) + a).toNat - ((L : ℤ) - j).toNat))
      Filter.atTop (nhds (TauCeti.qPochhammerInf q q)) :=
    (TauCeti.tendsto_qPochhammer hq q).comp
      (Filter.tendsto_atTop_atTop.mpr fun K ↦ ⟨K + a.natAbs + j.natAbs, fun L hL ↦ by omega⟩)
  have hdiv : Filter.Tendsto
      (fun L : ℕ ↦ TauCeti.qPochhammer q q (2 * (L : ℤ) + a).toNat /
        (TauCeti.qPochhammer q q ((L : ℤ) - j).toNat *
          TauCeti.qPochhammer q q ((2 * (L : ℤ) + a).toNat - ((L : ℤ) - j).toNat)))
      Filter.atTop
      (nhds (TauCeti.qPochhammerInf q q /
        (TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf q q))) :=
    hlim_n.div (hlim_k.mul hlim_nk) (mul_ne_zero hPochInf_ne hPochInf_ne)
  rw [show TauCeti.qPochhammerInf q q /
      (TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf q q) =
      (TauCeti.qPochhammerInf q q)⁻¹ by
    rw [div_eq_mul_inv, mul_inv, ← mul_assoc, mul_inv_cancel₀ hPochInf_ne, one_mul]] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (a.natAbs + j.natAbs)] with L hL
  rw [zBinom_of_nonneg q (by omega) (by omega),
    QCalculus.qBinom_eq_qPochhammer_div_of_norm_lt_one hq (by omega)]

/-- Central $q$-binomial limit (sum index): for $\lVert q \rVert < 1$ in a complete normed field `𝕜`
and any $a, j \in \mathbb{Z}$,
$\lim_{L \to \infty} \binom{2 L + a}{L + j}_q = (q; q)_\infty^{-1}$. -/
theorem tendsto_zBinom_two_mul_add_add {q : 𝕜} (hq : ‖q‖ < 1) (a j : ℤ) :
    Filter.Tendsto (fun L : ℕ ↦ zBinom q (2 * (L : ℤ) + a) ((L : ℤ) + j)) Filter.atTop
      (nhds (TauCeti.qPochhammerInf q q)⁻¹) := by
  simpa only [sub_neg_eq_add] using tendsto_zBinom_two_mul_add_sub hq a (-j)

end NormedFieldLimits

/-! ### Concrete non-vacuity witnesses -/

section Witnesses

/-- Concrete vanishing witness for `QAnalogue.zBinom` covering negative lower index, negative
upper index, and $n < k$. -/
theorem zBinom_neg_witness :
    zBinom (2 : ℤ) 3 (-1) = 0 ∧ zBinom (2 : ℤ) (-1) 0 = 0 ∧ zBinom (2 : ℤ) 2 3 = 0 := by
  simp

/-- Concrete nonzero evaluation witness $\binom{4}{2}_2 = 35 \ne 0$ for `QAnalogue.zBinom`. -/
theorem zBinom_pos_witness :
    zBinom (2 : ℤ) 4 2 = 35 ∧ zBinom (2 : ℤ) 4 2 ≠ 0 := by
  have h : zBinom (2 : ℤ) 4 2 = 35 := by
    rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) from rfl, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl,
      zBinom_natCast]
    norm_num [qBinom_def]
  exact ⟨h, by rw [h]; norm_num⟩

/-- Concrete analytic limit witness for `QAnalogue.zBinom` at $q = 1 / 2 \in \mathbb{C}$, $a = 1$,
and $j = 1$, confirming that $(1 / 2; 1 / 2)_\infty^{-1} \ne 0$. -/
theorem tendsto_zBinom_witness :
    Filter.Tendsto (fun L : ℕ ↦ zBinom (1 / 2 : ℂ) (2 * (L : ℤ) + 1) ((L : ℤ) - 1))
      Filter.atTop (nhds (TauCeti.qPochhammerInf (1 / 2 : ℂ) (1 / 2))⁻¹) ∧
      (TauCeti.qPochhammerInf (1 / 2 : ℂ) (1 / 2))⁻¹ ≠ 0 := by
  have hq : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  exact ⟨tendsto_zBinom_two_mul_add_sub hq 1 1,
    inv_ne_zero (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq)⟩

end Witnesses

end QAnalogue
