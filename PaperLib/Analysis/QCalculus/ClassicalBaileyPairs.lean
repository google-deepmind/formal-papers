module

public import PaperLib.Analysis.QCalculus.BaileyChain
public import Mathlib.Data.Int.Interval
import PaperLib.Analysis.QCalculus.QGauss
import Mathlib.Algebra.Polynomial.Roots

/-!
# Classical Bailey Pairs

Purely algebraic Layer 3 library of seven classical Bailey pairs over arbitrary fields built on
`TauCeti.qPochhammer` and `QCalculus.IsBaileyPair`:

1. **Kronecker-delta Bailey pair** (`deltaBaileyAlpha`, `deltaBaileyBeta`, `isBaileyPair_delta`):
   general `(a, q)` with $\beta_n = \delta_{n, 0}$, proved by exact finite telescoping.
2. **Pentagonal Bailey pairs**: general-$a$ (`pentagonalBaileyAlpha`, `pentagonalBaileyBeta`,
   `isBaileyPair_pentagonal`) via `IsBaileyPair.weakBaileyStep`, plus Euler ($a = 1$) and Slater
   ($a = q$) specializations.
3. **Patkowski--Andrews Bailey pair** (`patkowskiAlpha`, `patkowskiBeta`,
   `isBaileyPair_patkowski`): relative to $(q, q)$, via telescoping and
   `QCalculus.sum_neg_one_pow_div_qPochhammer_even`.
4. **Andrews--Hickerson Bailey pair** (`andrewsHickersonAlpha`, `andrewsHickersonBeta`,
   `isBaileyPair_andrewsHickerson`): relative to $(q^2, q^2)$, via `IsBaileyPair.baseChangeB1`
   and `QCalculus.sum_qBinomial_finite`.
5. **Bringmann--Kane Bailey pair** (`bringmannKaneAlpha`, `bringmannKaneBeta`,
   `isBaileyPair_bringmannKane`): relative to $(1, q)$, via step-2 telescoping and
   `QCalculus.sum_neg_one_pow_div_qPochhammer_even`, with even/odd branch formulas.
6. **Andrews--Choi Bailey pair** (`andrewsChoiAlpha`, `andrewsChoiBeta`,
   `isBaileyPair_andrewsChoi_sq`, `isBaileyPair_andrewsChoi`): relative to $(1, q)$, proved at
   $q^2$ via `IsBaileyPair.baseChangeB2` and `QCalculus.sum_qChuVandermonde_inv_one_sub`, then
   transferred to arbitrary $q$ over any field of characteristic $\ne 2$ over $\mathbb{Z}[X]$.
7. **Non-vacuity witnesses**: `isBaileyPair_classical_rat_witness` and
   `classicalBaileyPairs_nonzero_witness` on $\mathbb{Q}$ at $q = 1 / 2$.

## Main declarations

* `QCalculus.deltaBaileyAlpha`, `QCalculus.deltaBaileyBeta`, `QCalculus.isBaileyPair_delta`,
  `QCalculus.pentagonalBaileyAlpha`, `QCalculus.pentagonalBaileyBeta`,
  `QCalculus.isBaileyPair_pentagonal`, `QCalculus.eulerPentagonalAlpha`,
  `QCalculus.eulerPentagonalBeta`, `QCalculus.isBaileyPair_eulerPentagonal`,
  `QCalculus.slaterPentagonalAlpha`, `QCalculus.slaterPentagonalBeta`,
  `QCalculus.isBaileyPair_slaterPentagonal`.
* `QCalculus.patkowskiAlpha`, `QCalculus.patkowskiAlpha_eq_zpow`, `QCalculus.patkowskiBeta`,
  `QCalculus.isBaileyPair_patkowski`, `QCalculus.andrewsHickersonAlpha`,
  `QCalculus.andrewsHickersonAlpha_eq`, `QCalculus.andrewsHickersonBeta`,
  `QCalculus.isBaileyPair_andrewsHickerson`.
* `QCalculus.bringmannKaneAlpha`, `QCalculus.bringmannKaneAlpha_two_mul`,
  `QCalculus.bringmannKaneAlpha_two_mul_add_one`, `QCalculus.bringmannKaneBeta`,
  `QCalculus.bringmannKaneBeta_eq_inv`, `QCalculus.isBaileyPair_bringmannKane`,
  `QCalculus.andrewsChoiAlpha`, `QCalculus.andrewsChoiAlpha_two_mul`,
  `QCalculus.andrewsChoiAlpha_two_mul_add_one`, `QCalculus.andrewsChoiBeta`,
  `QCalculus.isBaileyPair_andrewsChoi_sq`, `QCalculus.isBaileyPair_andrewsChoi`,
  `QCalculus.isBaileyPair_classical_rat_witness`, `QCalculus.classicalBaileyPairs_nonzero_witness`.
-/

@[expose] public section

namespace QCalculus

open TauCeti (qPochhammer qPochhammer_zero qPochhammer_one qPochhammer_succ
  qPochhammer_succ' qPochhammer_add)

section FieldTheory

private lemma two_dvd_mul_pred (n : ℕ) : 2 ∣ n * (n - 1) := by
  cases n with
  | zero => exact ⟨0, by simp⟩
  | succ k =>
    rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact ⟨(2 * j + 1) * j, by simp; ring⟩
    · exact ⟨(j + 1) * (2 * j + 1), by simp; ring⟩

private lemma mul_pred_eq_sq_sub (n : ℕ) : n ^ 2 - n = n * (n - 1) := by
  cases n with
  | zero => simp
  | succ k =>
    rw [Nat.add_sub_cancel]; have h : (k + 1) ^ 2 = (k + 1) * k + (k + 1) := by ring
    omega

private lemma add_div_two_of_dvd {a b : ℕ} (hb : 2 ∣ b) : a + b / 2 = (2 * a + b) / 2 := by
  obtain ⟨t, rfl⟩ := hb; omega

private lemma mem_Icc_neg_iff_natAbs_le {n : ℕ} {j : ℤ} :
    j ∈ Finset.Icc (-(n : ℤ)) n ↔ j.natAbs ≤ n := by simp only [Finset.mem_Icc]; omega

private lemma sum_range_shift_Icc {M : Type*} [AddCommMonoid M] {n k : ℕ} {b : ℤ}
    (hb : (n : ℤ) - k = b + 1) (f : ℕ → M) (g : ℤ → M) (hfg : ∀ s < n, f s = g ((s : ℤ) - k)) :
    (∑ s ∈ Finset.range n, f s) = ∑ j ∈ Finset.Icc (-(k : ℤ)) b, g j :=
  Finset.sum_nbij (fun s : ℕ ↦ (s : ℤ) - k)
    (fun s hs ↦ by simp only [Finset.mem_range] at hs; simp only [Finset.mem_Icc]; omega)
    (fun _ _ _ _ h ↦ by dsimp at h; omega)
    (fun j hj ↦ by
      simp only [Finset.mem_coe, Finset.mem_Icc] at hj
      exact ⟨(j + k).toNat, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp; omega⟩)
    (fun s hs ↦ hfg s (Finset.mem_range.mp hs))

variable {F : Type*} [Field F]

private lemma qPochhammer_succ_pow (q : F) (m : ℕ) :
    qPochhammer q q (m + 1) = qPochhammer q q m * (1 - q ^ (m + 1)) := by
  rw [qPochhammer_succ, ← pow_succ']

private lemma qPochhammer_mul_succ_pow (a q : F) (m : ℕ) :
    qPochhammer (a * q) q (m + 1) = qPochhammer (a * q) q m * (1 - a * q ^ (m + 1)) := by
  rw [qPochhammer_succ, mul_assoc, ← pow_succ']

private lemma qPochhammer_two_mul_self (q : F) (n : ℕ) :
    qPochhammer q q (2 * n) = qPochhammer q (q ^ 2) n * qPochhammer (q ^ 2) (q ^ 2) n := by
  simpa only [sq] using qPochhammer_two_mul q q n

private lemma one_sub_pow_two_mul (q : F) (m : ℕ) :
    1 - q ^ (2 * m) = (1 - q ^ m) * (1 + q ^ m) := by rw [mul_comm 2 m, pow_mul]; ring

private lemma one_sub_pow_succ_ne_zero {q : F} (hq : ∀ m : ℕ, qPochhammer q q m ≠ 0) (k : ℕ) :
    1 - q ^ (k + 1) ≠ 0 := right_ne_zero_of_mul (qPochhammer_succ_pow q k ▸ hq (k + 1))

private lemma one_sub_mul_pow_succ_ne_zero {a q : F}
    (ha : ∀ m : ℕ, qPochhammer (a * q) q m ≠ 0) (k : ℕ) : 1 - a * q ^ (k + 1) ≠ 0 :=
  right_ne_zero_of_mul (qPochhammer_mul_succ_pow a q k ▸ ha (k + 1))

private lemma qPochhammer_self_ne_zero_of_sq {q : F}
    (hq2 : ∀ m : ℕ, qPochhammer (q ^ 2) (q ^ 2) m ≠ 0) (m : ℕ) : qPochhammer q q m ≠ 0 :=
  left_ne_zero_of_mul (qPochhammer_sq_sq q q m ▸ hq2 m)

private lemma pow_sq_add_eq_sq_choose_two (q : F) (k : ℕ) :
    q ^ (k ^ 2 + k) = (q ^ 2) ^ (k.choose 2 + k) := by
  rw [← pow_mul, Nat.choose_two_right, mul_add, Nat.mul_div_cancel' (two_dvd_mul_pred k),
    ← mul_pred_eq_sq_sub k]
  have hk : k ≤ k ^ 2 := by nlinarith
  congr 1; omega

private lemma neg_one_pow_natAbs_sub (n m : ℕ) :
    (-1 : F) ^ ((m : ℤ) - n).natAbs = (-1 : F) ^ n * (-1 : F) ^ m := by
  have hsub : ∀ {a b : ℕ}, b ≤ a → (-1 : F) ^ (a - b) = (-1 : F) ^ a * (-1 : F) ^ b := by
    intro a b h
    have hsq : (-1 : F) ^ b * (-1 : F) ^ b = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
    calc (-1 : F) ^ (a - b)
        = ((-1 : F) ^ (a - b) * (-1 : F) ^ b) * (-1 : F) ^ b := by rw [mul_assoc, hsq, mul_one]
      _ = (-1 : F) ^ a * (-1 : F) ^ b := by rw [← pow_add, Nat.sub_add_cancel h]
  by_cases hle : m ≤ n
  · rw [show ((m : ℤ) - n).natAbs = n - m by omega, hsub hle]
  · rw [show ((m : ℤ) - n).natAbs = m - n by omega, hsub (by omega), mul_comm]

private lemma sum_Icc_neg_one_pow_natAbs_div_qPochhammer {q : F} (n : ℕ)
    (hq : qPochhammer q q (2 * n) ≠ 0) :
    (∑ j ∈ Finset.Icc (-(n : ℤ)) n,
        (-1 : F) ^ j.natAbs / (qPochhammer q q (n + j.natAbs) * qPochhammer q q (n - j.natAbs))) =
      (-1 : F) ^ n * qPochhammer q (q ^ 2) n / qPochhammer q q (2 * n) := by
  rw [mul_div_assoc, ← sum_neg_one_pow_div_qPochhammer_even hq, Finset.mul_sum]; symm
  refine sum_range_shift_Icc (n := 2 * n + 1) (k := n) (b := n) (by push_cast; ring) _ _
    fun m hm ↦ ?_
  rw [neg_one_pow_natAbs_sub n m, mul_div_assoc]
  by_cases hle : m ≤ n
  · rw [show ((m : ℤ) - n).natAbs = n - m by omega, show n + (n - m) = 2 * n - m by omega,
      show n - (n - m) = m by omega, mul_comm (qPochhammer q q (2 * n - m))]
  · rw [show ((m : ℤ) - n).natAbs = m - n by omega, show n + (m - n) = m by omega,
      show n - (m - n) = 2 * n - m by omega]

/-! ### Kronecker-delta Bailey pair -/

/-- Kronecker-delta Bailey $\alpha$-sequence relative to `(a, q)`. -/
def deltaBaileyAlpha (a q : F) (r : ℕ) : F :=
  if r = 0 then 1 else
    (-1 : F) ^ r * q ^ (r * (r - 1) / 2) * (1 - a * q ^ (2 * r)) *
      qPochhammer (a * q) q (r - 1) / qPochhammer q q r

/-- Defining formula for `QCalculus.deltaBaileyAlpha`. -/
theorem deltaBaileyAlpha_def (a q : F) (r : ℕ) :
    deltaBaileyAlpha a q r = if r = 0 then 1 else
      (-1 : F) ^ r * q ^ (r * (r - 1) / 2) * (1 - a * q ^ (2 * r)) *
        qPochhammer (a * q) q (r - 1) / qPochhammer q q r := rfl

@[simp, grind =] theorem deltaBaileyAlpha_zero (a q : F) : deltaBaileyAlpha a q 0 = 1 := by
  simp [deltaBaileyAlpha_def]

@[simp, grind =] theorem deltaBaileyAlpha_succ (a q : F) (r : ℕ) :
    deltaBaileyAlpha a q (r + 1) =
      (-1 : F) ^ (r + 1) * q ^ ((r + 1) * r / 2) * (1 - a * q ^ (2 * (r + 1))) *
        qPochhammer (a * q) q r / qPochhammer q q (r + 1) := by simp [deltaBaileyAlpha_def]

/-- Kronecker-delta Bailey $\beta$-sequence $\beta_n = \delta_{n, 0}$. -/
def deltaBaileyBeta (n : ℕ) : F := if n = 0 then 1 else 0

/-- Defining formula for `QCalculus.deltaBaileyBeta`. -/
theorem deltaBaileyBeta_def (n : ℕ) : deltaBaileyBeta (F := F) n = if n = 0 then 1 else 0 := rfl

@[simp, grind =] theorem deltaBaileyBeta_zero : deltaBaileyBeta (F := F) 0 = 1 := rfl

@[simp, grind =] theorem deltaBaileyBeta_succ (n : ℕ) : deltaBaileyBeta (F := F) (n + 1) = 0 := rfl

private lemma deltaBailey_partial_sum {a q : F}
    (hq : ∀ m : ℕ, qPochhammer q q m ≠ 0) (ha : ∀ m : ℕ, qPochhammer (a * q) q m ≠ 0)
    (n R : ℕ) (hRn : R < n) :
    (∑ r ∈ Finset.range (R + 1),
        deltaBaileyAlpha a q r / (qPochhammer (a * q) q (n + r) * qPochhammer q q (n - r))) =
      (-1 : F) ^ R * q ^ (R * (R + 1) / 2) * qPochhammer (a * q) q R /
        ((1 - q ^ n) * qPochhammer q q R * qPochhammer (a * q) q (n + R) *
          qPochhammer q q (n - 1 - R)) := by
  have hn : n = (n - 1) + 1 := by omega
  have h1qn : 1 - q ^ n ≠ 0 := by rw [hn]; exact one_sub_pow_succ_ne_zero hq (n - 1)
  induction R with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, deltaBaileyAlpha_zero,
      Nat.sub_zero, pow_zero, Nat.zero_div, qPochhammer_zero, mul_one]
    rw [hn, qPochhammer_succ_pow q (n - 1), ← hn]; field_simp [h1qn, ha n, hq (n - 1)]
  | succ R ih =>
    rw [Finset.sum_range_succ, ih (by omega), deltaBaileyAlpha_succ]
    have hsub : n - 1 - R = (n - 1 - (R + 1)) + 1 := by omega
    have h1qsub : 1 - q ^ (n - 1 - R) ≠ 0 := by
      rw [hsub]; exact one_sub_pow_succ_ne_zero hq (n - 1 - (R + 1))
    have htri : (R + 1) * (R + 1 + 1) / 2 = R * (R + 1) / 2 + (R + 1) := by
      rw [add_comm (R * (R + 1) / 2),
        add_div_two_of_dvd (by simpa [mul_comm] using two_dvd_mul_pred (R + 1))]; congr 1; ring
    have h1 : q ^ (R + 1) * q ^ (n - 1 - R) = q ^ n := by
      rw [← pow_add, show R + 1 + (n - 1 - R) = n by omega]
    have h2 : q ^ (R + 1) * q ^ (R + 1) = q ^ (2 * (R + 1)) := by
      rw [← pow_add, show R + 1 + (R + 1) = 2 * (R + 1) by omega]
    have h3 : q ^ (R + 1) * q ^ (n - 1 - R) * q ^ (R + 1) = q ^ (n + R + 1) := by
      rw [h1, ← pow_add, show n + (R + 1) = n + R + 1 by omega]
    rw [show n - (R + 1) = n - 1 - R by omega, show n + (R + 1) = (n + R) + 1 by omega,
      qPochhammer_succ_pow q R, qPochhammer_mul_succ_pow a q (n + R),
      qPochhammer_mul_succ_pow a q R, show (R + 1) * R = R * (R + 1) by ring,
      htri, pow_add q (R * (R + 1) / 2), pow_succ (-1 : F) R]
    conv_lhs => rw [hsub, qPochhammer_succ_pow q (n - 1 - (R + 1)), ← hsub]
    field_simp [h1qn, hq R, one_sub_pow_succ_ne_zero hq R, ha (n + R),
      one_sub_mul_pow_succ_ne_zero ha (n + R), hq (n - 1 - (R + 1)), h1qsub]
    rw [← h3, ← h2, ← h1]; ring

/-- Kronecker-delta Bailey pair relative to `(a, q)` over any field `F`. -/
theorem isBaileyPair_delta {a q : F}
    (hq : ∀ m : ℕ, qPochhammer q q m ≠ 0) (ha : ∀ m : ℕ, qPochhammer (a * q) q m ≠ 0) :
    IsBaileyPair a q (deltaBaileyAlpha a q) (deltaBaileyBeta (F := F)) := by
  intro n; cases n with
  | zero => simp
  | succ m =>
    rw [deltaBaileyBeta_succ, Finset.sum_range_succ,
      deltaBailey_partial_sum hq ha (m + 1) m (Nat.lt_succ_self m), deltaBaileyAlpha_succ]
    have h1a : 1 - a * q ^ (2 * (m + 1)) ≠ 0 := by
      simpa only [show 2 * (m + 1) = (2 * m + 1) + 1 by omega] using
        one_sub_mul_pow_succ_ne_zero ha (2 * m + 1)
    rw [show m + 1 - 1 - m = 0 by omega, Nat.sub_self, qPochhammer_zero, mul_one, mul_one,
      show m + 1 + (m + 1) = (m + 1 + m) + 1 by omega, qPochhammer_mul_succ_pow a q (m + 1 + m),
      show m + 1 + m + 1 = 2 * (m + 1) by omega, qPochhammer_succ_pow q m,
      show (m + 1) * m = m * (m + 1) by ring, pow_succ (-1 : F) m]
    field_simp [one_sub_pow_succ_ne_zero hq m, hq m, ha (m + 1 + m), h1a]; ring

/-! ### Pentagonal Bailey pairs (general $a$, Euler $a = 1$, and Slater $a = q$) -/

/-- General-$a$ pentagonal Bailey $\alpha$-sequence from one weak Bailey step on
`deltaBaileyAlpha`. -/
def pentagonalBaileyAlpha (a q : F) (r : ℕ) : F :=
  if r = 0 then 1 else
    (-1 : F) ^ r * a ^ r * q ^ (r * (3 * r - 1) / 2) *
      (1 - a * q ^ (2 * r)) * qPochhammer (a * q) q (r - 1) / qPochhammer q q r

/-- Defining formula for `QCalculus.pentagonalBaileyAlpha`. -/
theorem pentagonalBaileyAlpha_def (a q : F) (r : ℕ) :
    pentagonalBaileyAlpha a q r = if r = 0 then 1 else
      (-1 : F) ^ r * a ^ r * q ^ (r * (3 * r - 1) / 2) *
        (1 - a * q ^ (2 * r)) * qPochhammer (a * q) q (r - 1) / qPochhammer q q r := rfl

@[simp, grind =] theorem pentagonalBaileyAlpha_zero (a q : F) :
    pentagonalBaileyAlpha a q 0 = 1 := by simp [pentagonalBaileyAlpha_def]

@[simp, grind =] theorem pentagonalBaileyAlpha_succ (a q : F) (r : ℕ) :
    pentagonalBaileyAlpha a q (r + 1) =
      (-1 : F) ^ (r + 1) * a ^ (r + 1) * q ^ ((r + 1) * (3 * (r + 1) - 1) / 2) *
        (1 - a * q ^ (2 * (r + 1))) * qPochhammer (a * q) q r / qPochhammer q q (r + 1) := by
  simp [pentagonalBaileyAlpha_def]

/-- Pentagonal Bailey $\beta$-sequence $\beta_n = (q; q)_n^{-1}$. -/
def pentagonalBaileyBeta (q : F) (n : ℕ) : F := (qPochhammer q q n)⁻¹

/-- Defining formula for `QCalculus.pentagonalBaileyBeta`. -/
theorem pentagonalBaileyBeta_def (q : F) (n : ℕ) :
    pentagonalBaileyBeta q n = (qPochhammer q q n)⁻¹ := rfl

@[simp, grind =] theorem pentagonalBaileyBeta_zero (q : F) :
    pentagonalBaileyBeta q 0 = 1 := by simp [pentagonalBaileyBeta_def]

/-- General-$a$ pentagonal Bailey pair relative to `(a, q)` via `IsBaileyPair.weakBaileyStep`. -/
theorem isBaileyPair_pentagonal {a q : F}
    (hq : ∀ m : ℕ, qPochhammer q q m ≠ 0) (ha : ∀ m : ℕ, qPochhammer (a * q) q m ≠ 0) :
    IsBaileyPair a q (pentagonalBaileyAlpha a q) (pentagonalBaileyBeta q) := by
  refine ((isBaileyPair_delta hq ha).weakBaileyStep hq ha).congr ?_ fun n ↦ by
    rw [weakBaileyStepBeta_def, pentagonalBaileyBeta_def, Finset.sum_range_succ']
    simp [deltaBaileyBeta_def, one_div]
  intro r; cases r with
  | zero => simp
  | succ r =>
    rw [weakBaileyStepAlpha_def, deltaBaileyAlpha_succ, pentagonalBaileyAlpha_succ]
    have hexp : (r + 1) ^ 2 + (r + 1) * r / 2 = (r + 1) * (3 * (r + 1) - 1) / 2 := by
      rw [add_div_two_of_dvd (by simpa using two_dvd_mul_pred (r + 1))]
      congr 1; rw [show 3 * (r + 1) - 1 = 3 * r + 2 by omega]; ring
    rw [← hexp, pow_add]; ring

/-- Euler's pentagonal Bailey $\alpha$-sequence relative to `(1, q)`. -/
def eulerPentagonalAlpha (q : F) (r : ℕ) : F :=
  if r = 0 then 1 else (-1 : F) ^ r * q ^ (r * (3 * r - 1) / 2) * (1 + q ^ r)

/-- Defining formula for `QCalculus.eulerPentagonalAlpha`. -/
theorem eulerPentagonalAlpha_def (q : F) (r : ℕ) :
    eulerPentagonalAlpha q r =
      if r = 0 then 1 else (-1 : F) ^ r * q ^ (r * (3 * r - 1) / 2) * (1 + q ^ r) := rfl

@[simp, grind =] theorem eulerPentagonalAlpha_zero (q : F) :
    eulerPentagonalAlpha q 0 = 1 := by simp [eulerPentagonalAlpha_def]

@[simp, grind =] theorem eulerPentagonalAlpha_succ (q : F) (r : ℕ) :
    eulerPentagonalAlpha q (r + 1) =
      (-1 : F) ^ (r + 1) * q ^ ((r + 1) * (3 * (r + 1) - 1) / 2) * (1 + q ^ (r + 1)) := by
  simp [eulerPentagonalAlpha_def]

/-- Euler's pentagonal Bailey $\beta$-sequence $\beta_n = (q; q)_n^{-1}$. -/
def eulerPentagonalBeta (q : F) (n : ℕ) : F := (qPochhammer q q n)⁻¹

/-- Defining formula for `QCalculus.eulerPentagonalBeta`. -/
theorem eulerPentagonalBeta_def (q : F) (n : ℕ) :
    eulerPentagonalBeta q n = (qPochhammer q q n)⁻¹ := rfl

@[simp, grind =] theorem eulerPentagonalBeta_zero (q : F) :
    eulerPentagonalBeta q 0 = 1 := by simp [eulerPentagonalBeta_def]

/-- Euler's pentagonal Bailey pair relative to `(1, q)`, specializing `isBaileyPair_pentagonal`
at $a = 1$. -/
theorem isBaileyPair_eulerPentagonal {q : F} (hq : ∀ m : ℕ, qPochhammer q q m ≠ 0) :
    IsBaileyPair 1 q (eulerPentagonalAlpha q) (eulerPentagonalBeta q) := by
  refine (isBaileyPair_pentagonal (a := (1 : F)) hq (fun m ↦ by simpa using hq m)).congr
    ?_ (fun _ ↦ rfl)
  intro r; cases r with
  | zero => simp
  | succ r =>
    rw [pentagonalBaileyAlpha_succ, eulerPentagonalAlpha_succ, one_pow, mul_one, one_mul,
      one_mul, qPochhammer_succ_pow q r, one_sub_pow_two_mul q (r + 1)]
    field_simp [hq r, one_sub_pow_succ_ne_zero hq r]

/-- Slater's pentagonal Bailey $\alpha$-sequence relative to `(q, q)`. -/
def slaterPentagonalAlpha (q : F) (n : ℕ) : F :=
  (-1 : F) ^ n * q ^ (n * (3 * n + 1) / 2) * (1 - q ^ (2 * n + 1)) / (1 - q)

/-- Defining formula for `QCalculus.slaterPentagonalAlpha`. -/
theorem slaterPentagonalAlpha_def (q : F) (n : ℕ) :
    slaterPentagonalAlpha q n =
      (-1 : F) ^ n * q ^ (n * (3 * n + 1) / 2) * (1 - q ^ (2 * n + 1)) / (1 - q) := rfl

/-- At `n = 0`, `QCalculus.slaterPentagonalAlpha q 0 = 1` whenever `q ≠ 1`. -/
theorem slaterPentagonalAlpha_zero {q : F} (hq : q ≠ 1) : slaterPentagonalAlpha q 0 = 1 := by
  simp [slaterPentagonalAlpha_def, div_self (sub_ne_zero.mpr hq.symm)]

/-- Slater's pentagonal Bailey $\beta$-sequence $\beta_n = (q; q)_n^{-1}$. -/
def slaterPentagonalBeta (q : F) (n : ℕ) : F := (qPochhammer q q n)⁻¹

/-- Defining formula for `QCalculus.slaterPentagonalBeta`. -/
theorem slaterPentagonalBeta_def (q : F) (n : ℕ) :
    slaterPentagonalBeta q n = (qPochhammer q q n)⁻¹ := rfl

@[simp, grind =] theorem slaterPentagonalBeta_zero (q : F) :
    slaterPentagonalBeta q 0 = 1 := by simp [slaterPentagonalBeta_def]

/-- Slater's pentagonal Bailey pair relative to `(q, q)`, specializing `isBaileyPair_pentagonal`
at $a = q$. -/
theorem isBaileyPair_slaterPentagonal {q : F} (hq : ∀ m : ℕ, qPochhammer q q m ≠ 0) :
    IsBaileyPair q q (slaterPentagonalAlpha q) (slaterPentagonalBeta q) := by
  have h1q : 1 - q ≠ 0 := by simpa using hq 1
  have ha : ∀ m : ℕ, qPochhammer (q * q) q m ≠ 0 := fun m ↦
    right_ne_zero_of_mul (qPochhammer_succ' q q m ▸ hq (m + 1))
  refine (isBaileyPair_pentagonal (a := q) hq ha).congr ?_ (fun _ ↦ rfl)
  intro r; cases r with
  | zero => simp [slaterPentagonalAlpha_def, div_self h1q]
  | succ r =>
    rw [pentagonalBaileyAlpha_succ, slaterPentagonalAlpha_def, qPochhammer_succ' q q r]
    have hdvd : 2 ∣ (r + 1) * (3 * (r + 1) - 1) := by
      obtain ⟨t, ht⟩ := two_dvd_mul_pred (r + 1)
      have ht' : (r + 1) * r = 2 * t := by simpa using ht
      refine ⟨(r + 1) ^ 2 + t, ?_⟩; rw [show 3 * (r + 1) - 1 = 3 * r + 2 by omega]; nlinarith
    have hexp : (r + 1) + (r + 1) * (3 * (r + 1) - 1) / 2 = (r + 1) * (3 * (r + 1) + 1) / 2 := by
      rw [add_div_two_of_dvd hdvd]; congr 1; rw [show 3 * (r + 1) - 1 = 3 * r + 2 by omega]; ring
    have ha_sq : qPochhammer (q ^ 2) q r ≠ 0 := by simpa only [sq] using ha r
    rw [show q * q ^ (2 * (r + 1)) = q ^ (2 * (r + 1) + 1) by rw [← pow_succ'], ← hexp,
      pow_add q (r + 1), ← sq]
    field_simp [h1q, ha_sq]

/-! ### Patkowski--Andrews Bailey pair relative to $(q, q)$ -/

/-- Patkowski--Andrews Bailey $\alpha$-sequence relative to `(q, q)`. -/
def patkowskiAlpha (q : F) (n : ℕ) : F :=
  ((1 - q ^ (2 * n + 1)) / (1 - q)) *
    ∑ j ∈ Finset.Icc (-(n : ℤ)) n, (-1 : F) ^ j.natAbs * q ^ (n ^ 2 - j.natAbs ^ 2)

/-- Defining formula for `QCalculus.patkowskiAlpha`. -/
theorem patkowskiAlpha_def (q : F) (n : ℕ) :
    patkowskiAlpha q n = ((1 - q ^ (2 * n + 1)) / (1 - q)) *
      ∑ j ∈ Finset.Icc (-(n : ℤ)) n, (-1 : F) ^ j.natAbs * q ^ (n ^ 2 - j.natAbs ^ 2) := rfl

/-- At `n = 0`, `QCalculus.patkowskiAlpha q 0 = 1` whenever `q ≠ 1`. -/
theorem patkowskiAlpha_zero {q : F} (hq : q ≠ 1) : patkowskiAlpha q 0 = 1 := by
  simp [patkowskiAlpha_def, div_self (sub_ne_zero.mpr hq.symm)]

/-- Laurent-power form of `QCalculus.patkowskiAlpha` when `q ≠ 0`. -/
theorem patkowskiAlpha_eq_zpow {q : F} (hq : q ≠ 0) (n : ℕ) :
    patkowskiAlpha q n = q ^ (n ^ 2) * (1 - q ^ (2 * n + 1)) / (1 - q) *
      ∑ j ∈ Finset.Icc (-(n : ℤ)) n, (-1 : F) ^ j.natAbs * q ^ (-(j ^ 2 : ℤ)) := by
  rw [patkowskiAlpha_def, show q ^ (n ^ 2) * (1 - q ^ (2 * n + 1)) / (1 - q) =
      ((1 - q ^ (2 * n + 1)) / (1 - q)) * q ^ (n ^ 2) by ring, mul_assoc]
  congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hsq : j.natAbs ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left (mem_Icc_neg_iff_natAbs_le.mp hj) 2
  have hjz : (j ^ 2 : ℤ) = ((j.natAbs ^ 2 : ℕ) : ℤ) := by
    rw [Nat.cast_pow]; exact (Int.natAbs_sq j).symm
  have hpow : q ^ (n ^ 2) * q ^ (-(j ^ 2 : ℤ)) = q ^ (n ^ 2 - j.natAbs ^ 2) := by
    rw [hjz, ← zpow_natCast q (n ^ 2), ← zpow_add₀ hq, ← sub_eq_add_neg,
      ← Int.ofNat_sub hsq, zpow_natCast]
  rw [← hpow]; ring

/-- Patkowski--Andrews Bailey $\beta$-sequence $\beta_n = (-1)^n / (q^2; q^2)_n$. -/
def patkowskiBeta (q : F) (n : ℕ) : F := (-1 : F) ^ n / qPochhammer (q ^ 2) (q ^ 2) n

/-- Defining formula for `QCalculus.patkowskiBeta`. -/
theorem patkowskiBeta_def (q : F) (n : ℕ) :
    patkowskiBeta q n = (-1 : F) ^ n / qPochhammer (q ^ 2) (q ^ 2) n := rfl

@[simp, grind =] theorem patkowskiBeta_zero (q : F) :
    patkowskiBeta q 0 = 1 := by simp [patkowskiBeta_def]

private lemma patkowski_inner_telescope {q : F} (hq : ∀ m : ℕ, qPochhammer q q m ≠ 0)
    {n k : ℕ} (hkn : k ≤ n) :
    (∑ r ∈ Finset.Icc k n, q ^ (r ^ 2 - k ^ 2) * (1 - q ^ (2 * r + 1)) /
        (qPochhammer q q (n + r + 1) * qPochhammer q q (n - r))) =
      1 / (qPochhammer q q (n + k) * qPochhammer q q (n - k)) := by
  let T : ℕ → F := fun r ↦ q ^ (r ^ 2 - k ^ 2) / (qPochhammer q q (n + r) * qPochhammer q q (n - r))
  calc (∑ r ∈ Finset.Icc k n, q ^ (r ^ 2 - k ^ 2) * (1 - q ^ (2 * r + 1)) /
          (qPochhammer q q (n + r + 1) * qPochhammer q q (n - r)))
      = ∑ d ∈ Finset.range (n - k + 1), q ^ ((k + d) ^ 2 - k ^ 2) * (1 - q ^ (2 * (k + d) + 1)) /
          (qPochhammer q q (n + (k + d) + 1) * qPochhammer q q (n - (k + d))) := by
        symm; exact Finset.sum_nbij (fun d ↦ k + d)
          (fun d hd ↦ by simp only [Finset.mem_range] at hd; simp only [Finset.mem_Icc]; omega)
          (fun _ _ _ _ h ↦ by dsimp at h; omega)
          (fun r hr ↦ by
            simp only [Finset.mem_coe, Finset.mem_Icc] at hr
            exact ⟨r - k, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp; omega⟩)
          (fun _ _ ↦ rfl)
    _ = (∑ d ∈ Finset.range (n - k), (T (k + d) - T (k + (d + 1)))) + T (k + (n - k)) := by
        rw [Finset.sum_range_succ]; congr 1
        · refine Finset.sum_congr rfl fun d hd ↦ ?_
          have hdlt : d < n - k := Finset.mem_range.mp hd
          set r := k + d; have hsub : n - r = (n - (r + 1)) + 1 := by omega
          have hstep : q ^ ((r + 1) ^ 2 - k ^ 2) = q ^ (r ^ 2 - k ^ 2) * q ^ (2 * r + 1) := by
            rw [← pow_add, ← Nat.sub_add_comm (Nat.pow_le_pow_left (Nat.le_add_right k d) 2)]
            congr 2; ring
          have h1b : 1 - q ^ (n - r) ≠ 0 := by
            rw [hsub]; exact one_sub_pow_succ_ne_zero hq (n - (r + 1))
          dsimp only [T]
          rw [show k + (d + 1) = r + 1 by omega, show n + (r + 1) = n + r + 1 by omega, hstep,
            qPochhammer_succ_pow q (n + r), hsub, qPochhammer_succ_pow q (n - (r + 1)), ← hsub]
          field_simp [hq (n + r), one_sub_pow_succ_ne_zero hq (n + r), hq (n - (r + 1)), h1b]
          rw [← show q ^ (2 * r + 1) * q ^ (n - r) = q ^ (n + r + 1) by
            rw [← pow_add, show 2 * r + 1 + (n - r) = n + r + 1 by omega]]; ring
        · dsimp only [T]
          rw [Nat.add_sub_of_le hkn, Nat.sub_self, qPochhammer_zero, mul_one, mul_one,
            qPochhammer_succ_pow q (n + n), show n + n + 1 = 2 * n + 1 by omega]
          field_simp [hq (n + n), one_sub_pow_succ_ne_zero hq (2 * n)]
    _ = 1 / (qPochhammer q q (n + k) * qPochhammer q q (n - k)) := by
        rw [Finset.sum_range_sub' (fun d ↦ T (k + d)) (n - k)]; simp [T]

/-- Patkowski--Andrews Bailey pair relative to `(q, q)` over any field `F`. -/
theorem isBaileyPair_patkowski {q : F} (hq : ∀ m : ℕ, qPochhammer q q m ≠ 0) :
    IsBaileyPair q q (patkowskiAlpha q) (patkowskiBeta q) := by
  intro n; have h1q : 1 - q ≠ 0 := by simpa using hq 1
  have h2m := qPochhammer_two_mul_self q n; symm
  calc (∑ r ∈ Finset.range (n + 1),
          patkowskiAlpha q r / (qPochhammer (q * q) q (n + r) * qPochhammer q q (n - r)))
      = ∑ r ∈ Finset.range (n + 1), ∑ j ∈ Finset.Icc (-(n : ℤ)) n,
          if j.natAbs ≤ r then
            (-1 : F) ^ j.natAbs * (q ^ (r ^ 2 - j.natAbs ^ 2) * (1 - q ^ (2 * r + 1)) /
              (qPochhammer q q (n + r + 1) * qPochhammer q q (n - r)))
          else 0 := by
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hrn : r ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
        rw [patkowskiAlpha_def, ← Finset.sum_filter,
          show (Finset.Icc (-(n : ℤ)) n).filter (fun j : ℤ ↦ j.natAbs ≤ r) =
              Finset.Icc (-(r : ℤ)) r by
            ext j; simp only [Finset.mem_filter, Finset.mem_Icc]; omega,
          mul_div_right_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hql := qPochhammer_succ' q q (n + r)
        rw [hql]; field_simp [h1q, right_ne_zero_of_mul (hql ▸ hq (n + r + 1)), hq (n - r)]
    _ = ∑ j ∈ Finset.Icc (-(n : ℤ)) n, (-1 : F) ^ j.natAbs /
          (qPochhammer q q (n + j.natAbs) * qPochhammer q q (n - j.natAbs)) := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjle : j.natAbs ≤ n := mem_Icc_neg_iff_natAbs_le.mp hj
        rw [← Finset.sum_filter,
          show (Finset.range (n + 1)).filter (fun r : ℕ ↦ j.natAbs ≤ r) = Finset.Icc j.natAbs n by
            ext r; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega,
          ← Finset.mul_sum, patkowski_inner_telescope hq hjle]; ring
    _ = patkowskiBeta q n := by
        rw [sum_Icc_neg_one_pow_natAbs_div_qPochhammer n (hq (2 * n)), patkowskiBeta_def, h2m]
        field_simp [left_ne_zero_of_mul (h2m ▸ hq (2 * n)), right_ne_zero_of_mul (h2m ▸ hq (2 * n))]

/-! ### Andrews--Hickerson Bailey pair relative to $(q^2, q^2)$ -/

/-- Andrews--Hickerson Bailey $\alpha$-sequence relative to `(q ^ 2, q ^ 2)`. -/
def andrewsHickersonAlpha (q : F) (n : ℕ) : F :=
  (1 + q)⁻¹ * q ^ (n ^ 2 + n) * patkowskiAlpha q n

/-- Defining formula for `QCalculus.andrewsHickersonAlpha`. -/
theorem andrewsHickersonAlpha_def (q : F) (n : ℕ) :
    andrewsHickersonAlpha q n = (1 + q)⁻¹ * q ^ (n ^ 2 + n) * patkowskiAlpha q n := rfl

/-- At `n = 0`, `QCalculus.andrewsHickersonAlpha q 0 = (1 + q)⁻¹` whenever `q ≠ 1`. -/
theorem andrewsHickersonAlpha_zero {q : F} (hq : q ≠ 1) :
    andrewsHickersonAlpha q 0 = (1 + q)⁻¹ := by
  simp [andrewsHickersonAlpha_def, patkowskiAlpha_zero hq]

/-- Explicit sum formula for `QCalculus.andrewsHickersonAlpha`. -/
theorem andrewsHickersonAlpha_eq (q : F) (n : ℕ) :
    andrewsHickersonAlpha q n = ((1 - q ^ (2 * n + 1)) / (1 - q ^ 2)) *
      ∑ j ∈ Finset.Icc (-(n : ℤ)) n, (-1 : F) ^ j.natAbs * q ^ (2 * n ^ 2 + n - j.natAbs ^ 2) := by
  have hinv : (1 + q)⁻¹ * ((1 - q ^ (2 * n + 1)) / (1 - q)) =
      (1 - q ^ (2 * n + 1)) / (1 - q ^ 2) := by
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_left_comm, ← mul_inv,
      show (1 + q) * (1 - q) = 1 - q ^ 2 by ring]
  rw [andrewsHickersonAlpha_def, patkowskiAlpha_def, mul_right_comm (1 + q)⁻¹, ← mul_assoc,
    mul_assoc ((1 + q)⁻¹ * _), hinv]
  congr 1; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj2 : j.natAbs ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left (mem_Icc_neg_iff_natAbs_le.mp hj) 2
  rw [mul_assoc, ← pow_add,
    show n ^ 2 - j.natAbs ^ 2 + (n ^ 2 + n) = 2 * n ^ 2 + n - j.natAbs ^ 2 by omega]

/-- Andrews--Hickerson Bailey $\beta$-sequence $\beta_n = (-q; q)_{2n + 1}^{-1}$. -/
def andrewsHickersonBeta (q : F) (n : ℕ) : F := (qPochhammer (-q) q (2 * n + 1))⁻¹

/-- Defining formula for `QCalculus.andrewsHickersonBeta`. -/
theorem andrewsHickersonBeta_def (q : F) (n : ℕ) :
    andrewsHickersonBeta q n = (qPochhammer (-q) q (2 * n + 1))⁻¹ := rfl

@[simp, grind =] theorem andrewsHickersonBeta_zero (q : F) :
    andrewsHickersonBeta q 0 = (1 + q)⁻¹ := by simp [andrewsHickersonBeta_def]

/-- Andrews--Hickerson Bailey pair relative to `(q ^ 2, q ^ 2)` over any field `F`. -/
theorem isBaileyPair_andrewsHickerson {q : F}
    (hq2 : ∀ m : ℕ, qPochhammer (q ^ 2) (q ^ 2) m ≠ 0) :
    IsBaileyPair (q ^ 2) (q ^ 2) (andrewsHickersonAlpha q) (andrewsHickersonBeta q) := by
  have ha2 : ∀ m : ℕ, qPochhammer (q ^ 2 * q ^ 2) (q ^ 2) m ≠ 0 := fun m ↦
    right_ne_zero_of_mul (qPochhammer_succ' (q ^ 2) (q ^ 2) m ▸ hq2 (m + 1))
  refine (((isBaileyPair_patkowski (qPochhammer_self_ne_zero_of_sq hq2)).baseChangeB1 hq2 ha2).smul
    (1 + q)⁻¹).congr
    (fun r ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, baileyBaseChangeB1Alpha_def,
        andrewsHickersonAlpha_def, pow_add]; ring)
    fun n ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul, baileyBaseChangeB1Beta_def, andrewsHickersonBeta_def]
  have hsum : (∑ j ∈ Finset.range (n + 1),
      q ^ j * q ^ (j ^ 2) * patkowskiBeta q j / qPochhammer (q ^ 2) (q ^ 2) (n - j)) = 1 := by
    rw [← div_self (hq2 n), ← sum_qBinomial_finite (q ^ 2) (hq2 n)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [patkowskiBeta_def, ← pow_add, add_comm j (j ^ 2), pow_sq_add_eq_sq_choose_two, pow_add]
    ring
  rw [hsum, mul_one, ← mul_inv, ← sub_neg_eq_add, ← qPochhammer_succ']

/-! ### Bringmann--Kane Bailey pair relative to $(1, q)$ -/

/-- Bringmann--Kane Bailey $\alpha$-sequence relative to `(1, q)`. -/
def bringmannKaneAlpha (q : F) (m : ℕ) : F :=
  if m = 0 then 0 else
    (-1 : F) ^ m * (1 - q ^ (2 * m)) * ∑ s ∈ Finset.range m, q ^ (2 * s * (m - 1 - s))

/-- Defining formula for `QCalculus.bringmannKaneAlpha`. -/
theorem bringmannKaneAlpha_def (q : F) (m : ℕ) :
    bringmannKaneAlpha q m = if m = 0 then 0 else
      (-1 : F) ^ m * (1 - q ^ (2 * m)) * ∑ s ∈ Finset.range m, q ^ (2 * s * (m - 1 - s)) := rfl

@[simp, grind =] theorem bringmannKaneAlpha_zero (q : F) :
    bringmannKaneAlpha q 0 = 0 := by simp [bringmannKaneAlpha_def]

/-- Explicit even-index formula for `QCalculus.bringmannKaneAlpha` for $k \ge 1$. -/
theorem bringmannKaneAlpha_two_mul (q : F) {k : ℕ} (hk : 1 ≤ k) :
    bringmannKaneAlpha q (2 * k) = (1 - q ^ (4 * k)) * ∑ j ∈ Finset.Icc (-(k : ℤ)) (k - 1),
      q ^ (2 * (k : ℤ) ^ 2 - 2 * k - 2 * j ^ 2 - 2 * j).toNat := by
  rw [bringmannKaneAlpha_def, ite_eq_right_iff.mpr (fun h ↦ ((by omega : 2 * k ≠ 0) h).elim),
    pow_mul, neg_one_sq, one_pow, one_mul, show 2 * (2 * k) = 4 * k by ring]
  congr 1
  refine sum_range_shift_Icc (n := 2 * k) (k := k) (b := k - 1) (by push_cast; ring) _ _
    fun s hs ↦ congrArg (q ^ ·) ?_
  have hz : ((2 * s * (2 * k - 1 - s) : ℕ) : ℤ) =
      2 * (k : ℤ) ^ 2 - 2 * k - 2 * ((s : ℤ) - k) ^ 2 - 2 * ((s : ℤ) - k) := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat,
      show ((2 * k - 1 - s : ℕ) : ℤ) = 2 * (k : ℤ) - 1 - s by omega]; ring
  rw [← hz, Int.toNat_natCast]

/-- Explicit odd-index formula for `QCalculus.bringmannKaneAlpha`. -/
theorem bringmannKaneAlpha_two_mul_add_one (q : F) (k : ℕ) :
    bringmannKaneAlpha q (2 * k + 1) = -(1 - q ^ (4 * k + 2)) *
      ∑ j ∈ Finset.Icc (-(k : ℤ)) k, q ^ (2 * k ^ 2 - 2 * j.natAbs ^ 2) := by
  rw [bringmannKaneAlpha_def, ite_eq_right_iff.mpr (fun h ↦ (Nat.succ_ne_zero _ h).elim),
    pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, show 2 * (2 * k + 1) = 4 * k + 2 by ring,
    show (-1 : F) * (1 - q ^ (4 * k + 2)) = -(1 - q ^ (4 * k + 2)) by ring]
  congr 1
  refine sum_range_shift_Icc (n := 2 * k + 1) (k := k) (b := k) (by push_cast; ring) _ _
    fun s hs ↦ congrArg (q ^ ·) ?_
  have hsq : 2 * ((s : ℤ) - k).natAbs ^ 2 ≤ 2 * k ^ 2 :=
    Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by omega) 2)
  exact Int.ofNat.inj <| show ((2 * s * (2 * k + 1 - 1 - s) : ℕ) : ℤ) =
      ((2 * k ^ 2 - 2 * ((s : ℤ) - k).natAbs ^ 2 : ℕ) : ℤ) by
    rw [Nat.add_sub_cancel, Nat.cast_sub hsq]
    simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow,
      show ((2 * k - s : ℕ) : ℤ) = 2 * (k : ℤ) - s by omega, Int.natAbs_sq]; ring

/-- Bringmann--Kane Bailey $\beta$-sequence relative to `(1, q)`. -/
def bringmannKaneBeta (q : F) (n : ℕ) : F :=
  if n = 0 then 0 else
    (-1 : F) ^ n * qPochhammer q (q ^ 2) (n - 1) / qPochhammer q q (2 * n - 1)

/-- Defining formula for `QCalculus.bringmannKaneBeta`. -/
theorem bringmannKaneBeta_def (q : F) (n : ℕ) :
    bringmannKaneBeta q n = if n = 0 then 0 else
      (-1 : F) ^ n * qPochhammer q (q ^ 2) (n - 1) / qPochhammer q q (2 * n - 1) := rfl

@[simp, grind =] theorem bringmannKaneBeta_zero (q : F) :
    bringmannKaneBeta q 0 = 0 := by simp [bringmannKaneBeta_def]

/-- Simplified denominator form of `QCalculus.bringmannKaneBeta` for $n \ge 1$ whenever
$(q; q)_{2n - 1} \ne 0$. -/
theorem bringmannKaneBeta_eq_inv {q : F} {n : ℕ} (hn : 1 ≤ n)
    (hq : qPochhammer q q (2 * n - 1) ≠ 0) :
    bringmannKaneBeta q n =
      (-1 : F) ^ n / ((1 - q ^ (2 * n - 1)) * qPochhammer (q ^ 2) (q ^ 2) (n - 1)) := by
  have h2n : 2 * n - 1 = 2 * (n - 1) + 1 := by omega
  have hfac : qPochhammer q q (2 * n - 1) = qPochhammer q (q ^ 2) (n - 1) *
      qPochhammer (q ^ 2) (q ^ 2) (n - 1) * (1 - q ^ (2 * n - 1)) := by
    rw [h2n, qPochhammer_succ_pow q (2 * (n - 1)), ← h2n, qPochhammer_two_mul_self]
  rw [bringmannKaneBeta_def, ite_eq_right_iff.mpr (fun h ↦ ((by omega : n ≠ 0) h).elim), hfac]
  field_simp [left_ne_zero_of_mul (left_ne_zero_of_mul (hfac ▸ hq)),
    right_ne_zero_of_mul (left_ne_zero_of_mul (hfac ▸ hq)), right_ne_zero_of_mul (hfac ▸ hq)]

private lemma bringmannKane_inner_telescope {q : F} (hq : ∀ m : ℕ, qPochhammer q q m ≠ 0)
    {N d : ℕ} (hdN : d ≤ N) :
    (∑ r ∈ Finset.range ((N - d) / 2 + 1), q ^ (2 * r * (r + d)) *
        (1 - q ^ (2 * (2 * r + d + 1))) /
          (qPochhammer q q (N + d + 2 * r + 2) * qPochhammer q q (N - d - 2 * r))) =
      1 / ((1 - q ^ (2 * N + 1)) * qPochhammer q q (N + d) * qPochhammer q q (N - d)) := by
  set R := (N - d) / 2; have h1qN : 1 - q ^ (2 * N + 1) ≠ 0 := one_sub_pow_succ_ne_zero hq (2 * N)
  let W : ℕ → F := fun r ↦ q ^ (2 * r * (r + d)) /
    ((1 - q ^ (2 * N + 1)) * qPochhammer q q (N + d + 2 * r) * qPochhammer q q (N - d - 2 * r))
  calc (∑ r ∈ Finset.range (R + 1), q ^ (2 * r * (r + d)) * (1 - q ^ (2 * (2 * r + d + 1))) /
          (qPochhammer q q (N + d + 2 * r + 2) * qPochhammer q q (N - d - 2 * r)))
      = (∑ r ∈ Finset.range R, (W r - W (r + 1))) + W R := by
        rw [Finset.sum_range_succ]; congr 1
        · refine Finset.sum_congr rfl fun r hr ↦ ?_
          have hrR : r < R := Finset.mem_range.mp hr; have h2r : 2 * r + 2 ≤ N - d := by omega
          dsimp only [W]
          set a := N + d + 2 * r; set b := N - d - 2 * (r + 1); set m := 2 * r + d + 1
          have hpoly : (1 - q ^ (a + 1)) * (1 - q ^ (a + 2)) -
              q ^ (2 * m) * (1 - q ^ (b + 1)) * (1 - q ^ (b + 2)) =
              (1 - q ^ (2 * m)) * (1 - q ^ (2 * N + 1)) := by
            have h1 : q ^ (2 * m) * q ^ (b + 1) = q ^ (a + 1) := by
              rw [← pow_add, show 2 * m + (b + 1) = a + 1 by omega]
            have h2 : q ^ (2 * m) * q ^ (b + 2) = q ^ (a + 2) := by
              rw [← pow_add, show 2 * m + (b + 2) = a + 2 by omega]
            have h3 : q ^ (2 * m) * q ^ (b + 1) * q ^ (b + 2) = q ^ (2 * N + 1) := by
              rw [← pow_add, ← pow_add, show 2 * m + (b + 1) + (b + 2) = 2 * N + 1 by omega]
            have h4 : q ^ (a + 1) * q ^ (a + 2) = q ^ (2 * m) * q ^ (2 * N + 1) := by
              rw [← pow_add, ← pow_add, show a + 1 + (a + 2) = 2 * m + (2 * N + 1) by omega]
            calc _ = 1 - q ^ (a + 1) - q ^ (a + 2) + q ^ (a + 1) * q ^ (a + 2) - q ^ (2 * m) +
                    q ^ (2 * m) * q ^ (b + 1) + q ^ (2 * m) * q ^ (b + 2) -
                    q ^ (2 * m) * q ^ (b + 1) * q ^ (b + 2) := by ring
              _ = _ := by rw [h3, h4, h1, h2]; ring
          rw [show N + d + 2 * (r + 1) = a + 2 by omega, show N - d - 2 * r = b + 2 by omega,
            show q ^ (2 * (r + 1) * (r + 1 + d)) = q ^ (2 * r * (r + d)) * q ^ (2 * m) by
              rw [← pow_add]; congr 1; dsimp [m]; ring,
            show a + 2 = (a + 1) + 1 by omega, show b + 2 = (b + 1) + 1 by omega,
            qPochhammer_succ_pow q (a + 1), qPochhammer_succ_pow q a,
            qPochhammer_succ_pow q (b + 1), qPochhammer_succ_pow q b]
          field_simp [h1qN, hq a, one_sub_pow_succ_ne_zero hq a,
            one_sub_pow_succ_ne_zero hq (a + 1), hq b, one_sub_pow_succ_ne_zero hq b,
            one_sub_pow_succ_ne_zero hq (b + 1)]
          linear_combination -q ^ (2 * r * (r + d)) * hpoly
        · dsimp only [W]
          rcases Nat.mod_two_eq_zero_or_one (N - d) with hpar | hpar
          · rw [show N - d - 2 * R = 0 by omega, show N + d + 2 * R = 2 * N by omega,
              show 2 * (2 * R + d + 1) = 2 * N + 2 by omega, qPochhammer_zero, mul_one, mul_one,
              show 2 * N + 2 = (2 * N + 1) + 1 by omega,
              qPochhammer_succ_pow q (2 * N + 1), qPochhammer_succ_pow q (2 * N)]
            field_simp [hq (2 * N), h1qN, one_sub_pow_succ_ne_zero hq (2 * N + 1)]
          · have h5 : 2 * N = (2 * N - 1) + 1 := by omega
            have h1q2N : 1 - q ^ (2 * N) ≠ 0 := by
              rw [h5]; exact one_sub_pow_succ_ne_zero hq (2 * N - 1)
            rw [show N - d - 2 * R = 1 by omega, show 2 * (2 * R + d + 1) = 2 * N by omega,
              show N + d + 2 * R + 2 = (2 * N) + 1 by omega, show N + d + 2 * R = 2 * N - 1 by
                omega, qPochhammer_succ_pow q (2 * N), h5, qPochhammer_succ_pow q (2 * N - 1), ← h5]
            field_simp [hq (2 * N - 1), hq 1, h1qN, h1q2N]
    _ = 1 / ((1 - q ^ (2 * N + 1)) * qPochhammer q q (N + d) * qPochhammer q q (N - d)) := by
        rw [Finset.sum_range_sub' W R]; simp [W]

/-- Bringmann--Kane Bailey pair relative to `(1, q)` over any field `F`. -/
theorem isBaileyPair_bringmannKane {q : F} (hq : ∀ m : ℕ, qPochhammer q q m ≠ 0) :
    IsBaileyPair 1 q (bringmannKaneAlpha q) (bringmannKaneBeta q) := by
  intro n; cases n with
  | zero => simp
  | succ N =>
    symm
    calc (∑ m ∈ Finset.range (N + 1 + 1), bringmannKaneAlpha q m /
            (qPochhammer (1 * q) q (N + 1 + m) * qPochhammer q q (N + 1 - m)))
        = ∑ p ∈ (Finset.range (N + 1)).sigma (fun k ↦ Finset.range (k + 1)),
            (-1 : F) ^ (p.1 + 1) * (1 - q ^ (2 * (p.1 + 1))) * q ^ (2 * p.2 * (p.1 - p.2)) /
              (qPochhammer q q (N + p.1 + 2) * qPochhammer q q (N - p.1)) := by
          rw [Finset.sum_range_succ', bringmannKaneAlpha_zero, zero_div, add_zero, Finset.sum_sigma]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [bringmannKaneAlpha_def, ite_eq_right_iff.mpr (fun h ↦ (Nat.succ_ne_zero k h).elim),
            one_mul, Nat.add_sub_cancel, Nat.succ_sub_succ, show N + 1 + (k + 1) = N + k + 2 by
              omega, mul_div_right_comm, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ p ∈ (Finset.Icc (-(N : ℤ)) N).sigma (fun u ↦ Finset.range ((N - u.natAbs) / 2 + 1)),
            (-1 : F) ^ (p.1.natAbs + 1) *
              (q ^ (2 * p.2 * (p.2 + p.1.natAbs)) * (1 - q ^ (2 * (2 * p.2 + p.1.natAbs + 1))) /
                (qPochhammer q q (N + p.1.natAbs + 2 * p.2 + 2) *
                  qPochhammer q q (N - p.1.natAbs - 2 * p.2))) := by
          refine Finset.sum_nbij (fun p ↦ ⟨2 * (p.2 : ℤ) - p.1, min p.2 (p.1 - p.2)⟩)
            (fun ⟨k, s⟩ hp ↦ by
              simp only [Finset.mem_sigma, Finset.mem_range] at hp
              simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range]; omega)
            (fun ⟨k₁, s₁⟩ hp₁ ⟨k₂, s₂⟩ hp₂ heq ↦ by
              simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
              have h1 : 2 * (s₁ : ℤ) - k₁ = 2 * (s₂ : ℤ) - k₂ := congrArg Sigma.fst heq
              have h2 : min s₁ (k₁ - s₁) = min s₂ (k₂ - s₂) := by simpa using congrArg Sigma.snd heq
              have hk : k₁ = k₂ := by omega
              have hs : s₁ = s₂ := by omega
              exact Sigma.ext hk (heq_of_eq hs))
            (fun ⟨u, r⟩ hp ↦ by
              simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hp
              refine ⟨⟨2 * r + u.natAbs, if 0 ≤ u then r + u.natAbs else r⟩, ?_, ?_⟩
              · simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range]; split_ifs <;> omega
              · refine Sigma.ext ?_ (heq_of_eq ?_) <;> (dsimp; split_ifs <;> omega))
            (fun ⟨k, s⟩ hp ↦ by
              simp only [Finset.mem_sigma, Finset.mem_range] at hp; dsimp only
              set u : ℤ := 2 * (s : ℤ) - k; set r : ℕ := min s (k - s)
              have hk : k = 2 * r + u.natAbs := by omega
              have hprod : s * (k - s) = r * (r + u.natAbs) := by
                by_cases h : s ≤ k - s
                · have hr : r = s := min_eq_left h; rw [show r + u.natAbs = k - s by omega, hr]
                · have hr : r = k - s := min_eq_right (le_of_not_ge h)
                  rw [show r + u.natAbs = s by omega, hr, mul_comm]
              have hsign : (-1 : F) ^ (k + 1) = (-1 : F) ^ (u.natAbs + 1) := by
                rw [hk, show 2 * r + u.natAbs + 1 = 2 * r + (u.natAbs + 1) by omega,
                  pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
              rw [hsign, mul_assoc 2, hprod, hk,
                show N + (2 * r + u.natAbs) + 2 = N + u.natAbs + 2 * r + 2 by omega,
                show N - (2 * r + u.natAbs) = N - u.natAbs - 2 * r by omega]; ring)
      _ = -(1 - q ^ (2 * N + 1))⁻¹ * ∑ u ∈ Finset.Icc (-(N : ℤ)) N, (-1 : F) ^ u.natAbs /
            (qPochhammer q q (N + u.natAbs) * qPochhammer q q (N - u.natAbs)) := by
          rw [Finset.sum_sigma, Finset.mul_sum]; refine Finset.sum_congr rfl fun u hu ↦ ?_
          dsimp only
          rw [← Finset.mul_sum, bringmannKane_inner_telescope hq (mem_Icc_neg_iff_natAbs_le.mp hu),
            pow_succ (-1 : F) u.natAbs, one_div, mul_inv, mul_inv, div_eq_mul_inv, mul_inv]; ring
      _ = bringmannKaneBeta q (N + 1) := by
          rw [sum_Icc_neg_one_pow_natAbs_div_qPochhammer N (hq (2 * N)), bringmannKaneBeta_def,
            ite_eq_right_iff.mpr (fun h ↦ (Nat.succ_ne_zero N h).elim), Nat.succ_sub_one,
            show 2 * (N + 1) - 1 = 2 * N + 1 by omega, qPochhammer_succ_pow q (2 * N),
            pow_succ (-1 : F) N]
          field_simp [hq (2 * N), one_sub_pow_succ_ne_zero hq (2 * N)]

/-! ### Andrews--Choi Bailey pair relative to $(1, q)$ -/

/-- Andrews--Choi Bailey $\alpha$-sequence relative to `(1, q)`. -/
def andrewsChoiAlpha (q : F) (r : ℕ) : F :=
  if r = 0 then 0 else
    (-1 : F) ^ (r + 1) * ((1 - q ^ (2 * r)) / 2) *
      ∑ s ∈ Finset.range r, q ^ (r * (r - 1) / 2 + s * (r - 1 - s))

/-- Defining formula for `QCalculus.andrewsChoiAlpha`. -/
theorem andrewsChoiAlpha_def (q : F) (r : ℕ) :
    andrewsChoiAlpha q r = if r = 0 then 0 else
      (-1 : F) ^ (r + 1) * ((1 - q ^ (2 * r)) / 2) *
        ∑ s ∈ Finset.range r, q ^ (r * (r - 1) / 2 + s * (r - 1 - s)) := rfl

@[simp, grind =] theorem andrewsChoiAlpha_zero (q : F) :
    andrewsChoiAlpha q 0 = 0 := by simp [andrewsChoiAlpha_def]

/-- Explicit even-index formula for `QCalculus.andrewsChoiAlpha` for $k \ge 1$. -/
theorem andrewsChoiAlpha_two_mul (q : F) {k : ℕ} (hk : 1 ≤ k) :
    andrewsChoiAlpha q (2 * k) = -((1 - q ^ (2 * k)) * (1 + q ^ (2 * k)) / 2) *
      ∑ j ∈ Finset.Icc (-(k : ℤ)) (k - 1), q ^ (3 * (k : ℤ) ^ 2 - 2 * k - j ^ 2 - j).toNat := by
  rw [andrewsChoiAlpha_def, ite_eq_right_iff.mpr (fun h ↦ ((by omega : 2 * k ≠ 0) h).elim),
    pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, one_sub_pow_two_mul q (2 * k),
    show (-1 : F) * ((1 - q ^ (2 * k)) * (1 + q ^ (2 * k)) / 2) =
      -((1 - q ^ (2 * k)) * (1 + q ^ (2 * k)) / 2) by ring]
  congr 1
  refine sum_range_shift_Icc (n := 2 * k) (k := k) (b := k - 1) (by push_cast; ring) _ _
    fun s hs ↦ congrArg (q ^ ·) ?_
  have hz : ((2 * k * (2 * k - 1) / 2 + s * (2 * k - 1 - s) : ℕ) : ℤ) =
      3 * (k : ℤ) ^ 2 - 2 * k - ((s : ℤ) - k) ^ 2 - ((s : ℤ) - k) := by
    rw [show 2 * k * (2 * k - 1) / 2 = k * (2 * k - 1) by
      rw [mul_assoc, Nat.mul_div_cancel_left _ two_pos]]
    simp only [Nat.cast_add, Nat.cast_mul, show ((2 * k - 1 : ℕ) : ℤ) = 2 * (k : ℤ) - 1 by omega,
      show ((2 * k - 1 - s : ℕ) : ℤ) = 2 * (k : ℤ) - 1 - s by omega]; ring
  rw [← hz, Int.toNat_natCast]

/-- Explicit odd-index formula for `QCalculus.andrewsChoiAlpha`. -/
theorem andrewsChoiAlpha_two_mul_add_one (q : F) (k : ℕ) :
    andrewsChoiAlpha q (2 * k + 1) = ((1 - q ^ (2 * k + 1)) * (1 + q ^ (2 * k + 1)) / 2) *
      ∑ j ∈ Finset.Icc (-(k : ℤ)) k, q ^ (3 * k ^ 2 + k - j.natAbs ^ 2) := by
  rw [andrewsChoiAlpha_def, ite_eq_right_iff.mpr (fun h ↦ (Nat.succ_ne_zero _ h).elim),
    show 2 * k + 1 + 1 = 2 * (k + 1) by omega, pow_mul, neg_one_sq, one_pow, one_mul,
    one_sub_pow_two_mul q (2 * k + 1)]
  congr 1
  refine sum_range_shift_Icc (n := 2 * k + 1) (k := k) (b := k) (by push_cast; ring) _ _
    fun s hs ↦ congrArg (q ^ ·) ?_
  have hsq : ((s : ℤ) - k).natAbs ^ 2 ≤ 3 * k ^ 2 + k :=
    (Nat.pow_le_pow_left (by omega : ((s : ℤ) - k).natAbs ≤ k) 2).trans (by nlinarith)
  exact Int.ofNat.inj <| show (((2 * k + 1) * (2 * k + 1 - 1) / 2 +
      s * (2 * k + 1 - 1 - s) : ℕ) : ℤ) = ((3 * k ^ 2 + k - ((s : ℤ) - k).natAbs ^ 2 : ℕ) : ℤ) by
    rw [show (2 * k + 1) * (2 * k + 1 - 1) / 2 = (2 * k + 1) * k by
        rw [Nat.add_sub_cancel, mul_comm (2 * k + 1) (2 * k), mul_assoc,
          Nat.mul_div_cancel_left _ two_pos, mul_comm],
      Nat.add_sub_cancel, Nat.cast_sub hsq]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow,
      show ((2 * k - s : ℕ) : ℤ) = 2 * (k : ℤ) - s by omega, Int.natAbs_sq]; ring

/-- Andrews--Choi Bailey $\beta$-sequence relative to `(1, q)`. -/
def andrewsChoiBeta (q : F) (n : ℕ) : F :=
  if n = 0 then 0 else (qPochhammer (-1) q n * qPochhammer q (q ^ 2) n)⁻¹

/-- Defining formula for `QCalculus.andrewsChoiBeta`. -/
theorem andrewsChoiBeta_def (q : F) (n : ℕ) :
    andrewsChoiBeta q n =
      if n = 0 then 0 else (qPochhammer (-1) q n * qPochhammer q (q ^ 2) n)⁻¹ := rfl

@[simp, grind =] theorem andrewsChoiBeta_zero (q : F) :
    andrewsChoiBeta q 0 = 0 := by simp [andrewsChoiBeta_def]

/-- Squared-base Andrews--Choi Bailey pair relative to `(1, q ^ 2)` over any field `F` of
characteristic $\ne 2$. -/
theorem isBaileyPair_andrewsChoi_sq {q : F} (h2 : (2 : F) ≠ 0)
    (hq2 : ∀ m : ℕ, qPochhammer (q ^ 2) (q ^ 2) m ≠ 0) :
    IsBaileyPair 1 (q ^ 2) (andrewsChoiAlpha (q ^ 2)) (andrewsChoiBeta (q ^ 2)) := by
  have hq : ∀ m : ℕ, qPochhammer q q m ≠ 0 := qPochhammer_self_ne_zero_of_sq hq2
  have hB2 := ((isBaileyPair_bringmannKane hq).baseChangeB2 (by rwa [one_add_one_eq_two]) hq2
    (fun m ↦ by simpa using hq2 m)).neg
  rw [one_pow] at hB2; refine hB2.congr ?_ ?_
  · intro r; simp only [Pi.neg_apply, baileyBaseChangeB2Alpha_def]
    cases r with
    | zero => simp
    | succ r =>
      set m := r + 1; have hne : m ≠ 0 := Nat.succ_ne_zero r
      rw [bringmannKaneAlpha_def, ite_eq_right_iff.mpr (fun h ↦ (hne h).elim),
        andrewsChoiAlpha_def, ite_eq_right_iff.mpr (fun h ↦ (hne h).elim),
        one_pow, mul_one, one_mul, one_add_one_eq_two]
      have hfac : (1 + q ^ (2 * m)) * (1 - q ^ (2 * m)) = 1 - (q ^ 2) ^ (2 * m) := by
        rw [← pow_mul, mul_comm 2 (2 * m), pow_mul]; ring
      have hsum : q ^ (m ^ 2 - m) * (∑ s ∈ Finset.range m, q ^ (2 * s * (m - 1 - s))) =
          ∑ s ∈ Finset.range m, (q ^ 2) ^ (m * (m - 1) / 2 + s * (m - 1 - s)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [← pow_add, ← pow_mul, mul_pred_eq_sq_sub m, mul_add,
          Nat.mul_div_cancel' (two_dvd_mul_pred m)]; congr 1; ring
      rw [show -((1 + q ^ (2 * m)) / 2 * q ^ (m ^ 2 - m) *
          ((-1 : F) ^ m * (1 - q ^ (2 * m)) * ∑ s ∈ Finset.range m, q ^ (2 * s * (m - 1 - s)))) =
          (-1 : F) ^ (m + 1) * (((1 + q ^ (2 * m)) * (1 - q ^ (2 * m))) / 2) *
            (q ^ (m ^ 2 - m) * ∑ s ∈ Finset.range m, q ^ (2 * s * (m - 1 - s))) by
          rw [pow_succ (-1 : F) m]; ring, hfac, hsum]
  · intro n; simp only [Pi.neg_apply, baileyBaseChangeB2Beta_def]
    cases n with
    | zero => simp
    | succ N =>
      rw [andrewsChoiBeta_def, ite_eq_right_iff.mpr (fun h ↦ (Nat.succ_ne_zero N h).elim),
        Finset.sum_range_succ', bringmannKaneBeta_zero, mul_zero, zero_div, add_zero, ← mul_neg,
        ← Finset.sum_neg_distrib]
      have hqQ : qPochhammer q (q ^ 2) (N + 1) ≠ 0 :=
        left_ne_zero_of_mul (qPochhammer_two_mul q q (N + 1) ▸ hq (2 * (N + 1)))
      have hsum : (∑ k ∈ Finset.range (N + 1), -((1 : F) ^ (k + 1) * q ^ ((k + 1) ^ 2 - (k + 1)) *
          bringmannKaneBeta q (k + 1) / qPochhammer (q ^ 2) (q ^ 2) (N + 1 - (k + 1)))) =
          1 / qPochhammer q (q ^ 2) (N + 1) := by
        rw [← sum_qChuVandermonde_inv_one_sub (hq2 N) hqQ]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [bringmannKaneBeta_eq_inv (by omega : 1 ≤ k + 1) (hq _), Nat.add_sub_cancel,
          Nat.succ_sub_succ, one_pow, one_mul, show 2 * (k + 1) - 1 = 2 * k + 1 by omega,
          show (k + 1) ^ 2 - (k + 1) = k ^ 2 + k by
            rw [mul_pred_eq_sq_sub, Nat.add_sub_cancel]; ring,
          pow_sq_add_eq_sq_choose_two, show q ^ (2 * k + 1) = q * (q ^ 2) ^ k by
            rw [← pow_mul, show 2 * k + 1 = 1 + 2 * k by omega, pow_add, pow_one],
          pow_succ (-1 : F) k, mul_div_assoc', div_div, ← neg_div]
        congr 1 <;> ring
      rw [hsum, one_div, ← mul_inv, qPochhammer_two_mul (-1) q (N + 1), neg_one_mul, mul_assoc,
        mul_comm (qPochhammer (-q) (q ^ 2) (N + 1)), ← qPochhammer_sq_sq q (q ^ 2) (N + 1)]

private noncomputable def andrewsChoiAlphaPoly (r : ℕ) : Polynomial ℤ :=
  if r = 0 then 0 else
    (-1 : Polynomial ℤ) ^ (r + 1) * (1 - Polynomial.X ^ (2 * r)) *
      ∑ s ∈ Finset.range r, Polynomial.X ^ (r * (r - 1) / 2 + s * (r - 1 - s))

private noncomputable def andrewsChoiDiffPoly (n : ℕ) : Polynomial ℤ :=
  2 * qPochhammer Polynomial.X Polynomial.X (2 * n) * qPochhammer Polynomial.X Polynomial.X n -
    qPochhammer (-1) Polynomial.X n * qPochhammer Polynomial.X (Polynomial.X ^ 2) n *
      ∑ r ∈ Finset.range (n + 1), andrewsChoiAlphaPoly r *
        qPochhammer (Polynomial.X * Polynomial.X ^ (n + r)) Polynomial.X (n - r) *
        qPochhammer (Polynomial.X * Polynomial.X ^ (n - r)) Polynomial.X r

private lemma eval₂_andrewsChoiDiffPoly {q : F} (h2 : (2 : F) ≠ 0) (n : ℕ)
    (hq : ∀ m : ℕ, qPochhammer q q m ≠ 0) :
    Polynomial.eval₂RingHom (Int.castRingHom F) q (andrewsChoiDiffPoly n) =
      2 * qPochhammer q q (2 * n) * qPochhammer q q n *
        (1 - qPochhammer (-1) q n * qPochhammer q (q ^ 2) n *
          ∑ r ∈ Finset.range (n + 1),
            andrewsChoiAlpha q r / (qPochhammer (1 * q) q (n + r) * qPochhammer q q (n - r))) := by
  have hX : Polynomial.eval₂RingHom (Int.castRingHom F) q Polynomial.X = q := by
    simp [Polynomial.eval₂RingHom]
  have halpha : ∀ r : ℕ,
      Polynomial.eval₂RingHom (Int.castRingHom F) q (andrewsChoiAlphaPoly r) =
        2 * andrewsChoiAlpha q r := fun r ↦ by
    dsimp only [andrewsChoiAlphaPoly, andrewsChoiAlpha]
    split_ifs <;> simp only [map_zero, mul_zero, map_mul, map_pow, map_neg, map_one, map_sub,
      map_sum, hX]
    field_simp [h2]
  have hsum : (∑ r ∈ Finset.range (n + 1), 2 * andrewsChoiAlpha q r *
        qPochhammer (q * q ^ (n + r)) q (n - r) * qPochhammer (q * q ^ (n - r)) q r) =
      2 * qPochhammer q q (2 * n) * qPochhammer q q n * ∑ r ∈ Finset.range (n + 1),
        andrewsChoiAlpha q r / (qPochhammer (1 * q) q (n + r) * qPochhammer q q (n - r)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrn : r ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
    have h1 : qPochhammer q q (2 * n) =
        qPochhammer q q (n + r) * qPochhammer (q * q ^ (n + r)) q (n - r) := by
      rw [← qPochhammer_add, show n + r + (n - r) = 2 * n by omega]
    have h2' : qPochhammer q q n =
        qPochhammer q q (n - r) * qPochhammer (q * q ^ (n - r)) q r := by
      rw [← qPochhammer_add, Nat.sub_add_cancel hrn]
    rw [one_mul, h1, h2']; field_simp [hq (n + r), hq (n - r)]
  dsimp only [andrewsChoiDiffPoly]
  simp only [map_sub, map_mul, map_ofNat, map_sum, TauCeti.map_qPochhammer, map_neg, map_one,
    map_pow, hX, halpha]
  rw [hsum]; ring

private lemma andrewsChoiDiffPoly_eq_zero {n : ℕ} (hn : 1 ≤ n) : andrewsChoiDiffPoly n = 0 := by
  have hmap : (andrewsChoiDiffPoly n).map (Int.castRingHom ℚ) = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot _ (Set.infinite_of_injective_forall_mem
      (f := fun k : ℕ ↦ (1 / ((k : ℚ) + 2)) ^ 2)
      (fun k₁ k₂ h ↦ by
        have h1 : (0 : ℚ) < 1 / ((k₁ : ℚ) + 2) := by positivity
        have h2 : (0 : ℚ) < 1 / ((k₂ : ℚ) + 2) := by positivity
        have heq : (1 / ((k₁ : ℚ) + 2)) = 1 / ((k₂ : ℚ) + 2) := by
          nlinarith [sq_nonneg ((1 / ((k₁ : ℚ) + 2)) - 1 / ((k₂ : ℚ) + 2))]
        have hden : (k₁ : ℚ) + 2 = (k₂ : ℚ) + 2 := by simpa using congrArg Inv.inv heq
        exact_mod_cast add_right_cancel hden)
      fun k ↦ ?_)
    set t : ℚ := 1 / ((k : ℚ) + 2); have ht0 : (0 : ℚ) ≤ t ^ 2 := sq_nonneg t
    have ht1 : t ^ 2 < 1 := by
      have hlt : t < 1 := by dsimp [t]; rw [div_lt_one (by positivity)]; linarith
      have hnn : 0 ≤ t := by dsimp [t]; positivity
      nlinarith
    have hq2 : ∀ m : ℕ, qPochhammer (t ^ 2) (t ^ 2) m ≠ 0 := fun m ↦
      (TauCeti.qPochhammer_pos ht1 ht0 ht1.le m).ne'
    have hpair := isBaileyPair_andrewsChoi_sq (q := t) (by norm_num) hq2 n
    rw [andrewsChoiBeta_def, ite_eq_right_iff.mpr (fun h ↦ ((by omega : n ≠ 0) h).elim)] at hpair
    change Polynomial.eval (t ^ 2) ((andrewsChoiDiffPoly n).map (Int.castRingHom ℚ)) = 0
    rw [Polynomial.eval_map]
    change Polynomial.eval₂RingHom (Int.castRingHom ℚ) (t ^ 2) (andrewsChoiDiffPoly n) = 0
    rw [eval₂_andrewsChoiDiffPoly (by norm_num) n hq2, ← hpair]
    have hneg : qPochhammer (-1) (t ^ 2) n ≠ 0 :=
      (TauCeti.qPochhammer_pos (by norm_num) ht0 ht1.le n).ne'
    have hodd : qPochhammer (t ^ 2) ((t ^ 2) ^ 2) n ≠ 0 :=
      left_ne_zero_of_mul (qPochhammer_two_mul (t ^ 2) (t ^ 2) n ▸ hq2 (2 * n))
    rw [mul_inv_cancel₀ (mul_ne_zero hneg hodd), sub_self, mul_zero]
  exact Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective (by simpa using hmap)

/-- Andrews--Choi Bailey pair relative to `(1, q)` over any field `F`: whenever
$(q; q)_m \ne 0$ and $(-1; q)_m \ne 0$ for all $m$ (which ensures $\mathrm{char}(F) \ne 2$),
`(andrewsChoiAlpha q, andrewsChoiBeta q)` is a Bailey pair relative to `(1, q)`. -/
theorem isBaileyPair_andrewsChoi {q : F}
    (hq : ∀ m : ℕ, qPochhammer q q m ≠ 0) (hneg : ∀ m : ℕ, qPochhammer (-1) q m ≠ 0) :
    IsBaileyPair 1 q (andrewsChoiAlpha q) (andrewsChoiBeta q) := by
  intro n; cases n with
  | zero => simp
  | succ N =>
    set n := N + 1
    have h2 : (2 : F) ≠ 0 := by
      have h1 := hneg 1; rwa [qPochhammer_one, sub_neg_eq_add, one_add_one_eq_two] at h1
    have hodd : qPochhammer q (q ^ 2) n ≠ 0 :=
      left_ne_zero_of_mul (qPochhammer_two_mul q q n ▸ hq (2 * n))
    have hzero : Polynomial.eval₂RingHom (Int.castRingHom F) q (andrewsChoiDiffPoly n) = 0 := by
      rw [andrewsChoiDiffPoly_eq_zero (Nat.succ_pos N), map_zero]
    rw [eval₂_andrewsChoiDiffPoly h2 n hq] at hzero
    have hprod := (sub_eq_zero.mp (eq_zero_of_ne_zero_of_mul_left_eq_zero
      (mul_ne_zero (mul_ne_zero h2 (hq (2 * n))) (hq n)) hzero)).symm
    rw [andrewsChoiBeta_def, ite_eq_right_iff.mpr (fun h ↦ (Nat.succ_ne_zero N h).elim)]
    exact mul_left_cancel₀ (mul_ne_zero (hneg n) hodd)
      (by rw [mul_inv_cancel₀ (mul_ne_zero (hneg n) hodd), hprod])

end FieldTheory

/-! ### Non-vacuity and active-hypothesis witnesses -/

section Witnesses

/-- Active-hypothesis witness on `ℚ` at $q = 1 / 2$ (and $a = 1 / 2$) discharging all seven
classical Bailey pairs. -/
theorem isBaileyPair_classical_rat_witness :
    IsBaileyPair (1 / 2 : ℚ) (1 / 2)
        (deltaBaileyAlpha (1 / 2) (1 / 2)) (deltaBaileyBeta (F := ℚ)) ∧
      IsBaileyPair (1 / 2 : ℚ) (1 / 2)
        (pentagonalBaileyAlpha (1 / 2) (1 / 2)) (pentagonalBaileyBeta (1 / 2)) ∧
      IsBaileyPair 1 (1 / 2 : ℚ) (eulerPentagonalAlpha (1 / 2)) (eulerPentagonalBeta (1 / 2)) ∧
      IsBaileyPair (1 / 2 : ℚ) (1 / 2)
        (slaterPentagonalAlpha (1 / 2)) (slaterPentagonalBeta (1 / 2)) ∧
      IsBaileyPair (1 / 2 : ℚ) (1 / 2) (patkowskiAlpha (1 / 2)) (patkowskiBeta (1 / 2)) ∧
      IsBaileyPair ((1 / 2 : ℚ) ^ 2) ((1 / 2 : ℚ) ^ 2)
        (andrewsHickersonAlpha (1 / 2)) (andrewsHickersonBeta (1 / 2)) ∧
      IsBaileyPair 1 (1 / 2 : ℚ) (bringmannKaneAlpha (1 / 2)) (bringmannKaneBeta (1 / 2)) ∧
      IsBaileyPair 1 (1 / 2 : ℚ) (andrewsChoiAlpha (1 / 2)) (andrewsChoiBeta (1 / 2)) := by
  have hpos : ∀ {c d : ℚ}, c < 1 → 0 ≤ d → d ≤ 1 → ∀ m : ℕ, qPochhammer c d m ≠ 0 :=
    fun hc hd0 hd1 m ↦ (TauCeti.qPochhammer_pos hc hd0 hd1 m).ne'
  have hq := hpos (c := (1 / 2 : ℚ)) (d := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have ha := hpos (c := (1 / 2 : ℚ) * (1 / 2)) (d := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  have hq2 := hpos (c := (1 / 2 : ℚ) ^ 2) (d := (1 / 2 : ℚ) ^ 2)
    (by norm_num) (by norm_num) (by norm_num)
  have hneg := hpos (c := (-1 : ℚ)) (d := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨isBaileyPair_delta hq ha, isBaileyPair_pentagonal hq ha,
    isBaileyPair_eulerPentagonal hq, isBaileyPair_slaterPentagonal hq,
    isBaileyPair_patkowski hq, isBaileyPair_andrewsHickerson hq2,
    isBaileyPair_bringmannKane hq, isBaileyPair_andrewsChoi hq hneg⟩

/-- Concrete nontriviality witness on `ℚ` at $q = 1 / 2$ showing all seven classical
$\alpha$-sequences are nonzero at index `1`. -/
theorem classicalBaileyPairs_nonzero_witness :
    deltaBaileyAlpha (1 / 2 : ℚ) (1 / 2) 1 ≠ 0 ∧
      pentagonalBaileyAlpha (1 / 2 : ℚ) (1 / 2) 1 ≠ 0 ∧
      eulerPentagonalAlpha (1 / 2 : ℚ) 1 ≠ 0 ∧
      slaterPentagonalAlpha (1 / 2 : ℚ) 1 ≠ 0 ∧
      patkowskiAlpha (1 / 2 : ℚ) 1 ≠ 0 ∧
      andrewsHickersonAlpha (1 / 2 : ℚ) 1 ≠ 0 ∧
      bringmannKaneAlpha (1 / 2 : ℚ) 1 ≠ 0 ∧
      andrewsChoiAlpha (1 / 2 : ℚ) 1 ≠ 0 := by
  have hIcc : Finset.Icc (-1 : ℤ) 1 = {-1, 0, 1} := by decide
  exact ⟨by simp; norm_num, by simp; norm_num, by simp; norm_num,
    by simp [slaterPentagonalAlpha_def]; norm_num,
    by simp [patkowskiAlpha_def, hIcc]; norm_num,
    by simp [andrewsHickersonAlpha_def, patkowskiAlpha_def, hIcc]; norm_num,
    by simp [bringmannKaneAlpha_def]; norm_num,
    by simp [andrewsChoiAlpha_def]; norm_num⟩

end Witnesses

end QCalculus
