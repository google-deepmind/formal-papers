module

public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Rat.Cast.Order

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Arithmetic and Three-Term Bonferroni Bounds for Scattered Planes ($q \ge 4, m \ge 5$)

This module establishes the Gaussian binomial identities, Grassmannian containment ratio bounds,
and strict positivity of the three-term Bonferroni margin (`bonferroni_margin_pos`) used to prove
the existence of $1$-scattered $(m + 2)$-dimensional $F$-subspaces of $E^3$ when $q = |F| \ge 4$
and $m = [E : F] \ge 5$.

All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.Projectivization.containmentProb`: Grassmannian containment ratio for $(m + 2)$-spaces
  containing a $d$-dimensional subspace in dimension $3 m$.

## Main results

* `PaperLib.Projectivization.bonferroni_three_term`: pointwise three-term Bonferroni inequality.
* `PaperLib.Projectivization.indicator_prod_ge`: quadratic lower bound on the joint indicator.
* `PaperLib.Projectivization.bonferroni_margin_pos`: strict positivity of the normalized Bonferroni
  expectation lower bound for $q \ge 4$ and $m \ge 5$.

## References

* S. Lia, G. Longobardi, G. Marino, R. Trombetti, *Short rank-metric codes and scattered
  subspaces*, SIAM J. Discrete Math. **38** (2024), no. 4, 2578–2598,
  doi:10.1137/23m1574749.
* A. Blokhuis, M. Lavrauw, *Scattered spaces with respect to a spread in $\mathrm{PG}(n, q)$*,
  Geom. Dedicata **81** (2000), 15–31, doi:10.1023/a:1005283806897.
* Yang Xu, Haibin Kan, Guangyue Han, *$r$-Minimal Codes with Respect to Rank Metric*,
  arXiv:2408.15592 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Projectivization

/-! ### 1. Gaussian Binomial Identities and Pointwise Bonferroni Bounds -/

/-- Cast of a natural-number Gaussian binomial coefficient `qBinom q n k` to `ℚ`. -/
theorem qBinom_natCast_eq (q n k : ℕ) : ((qBinom q n k : ℕ) : ℚ) = qBinom (q : ℚ) n k :=
  RingHom.map_qBinom (Nat.castRingHom ℚ) q n k

private lemma qBinom_succ_succ_mul_pow_sub_one_rat (q : ℚ) {n k : ℕ} (hkn : k ≤ n) :
    qBinom q (n + 1) (k + 1) * (q ^ (k + 1) - 1) = qBinom q n k * (q ^ (n + 1) - 1) := by
  rw [qBinom_succ_succ, add_mul, mul_assoc, qBinom_mul_pow_sub_one_ring]
  have hexp : q ^ (k + 1) * q ^ (n - k) = q ^ (n + 1) := by
    rw [← pow_add]; congr 1; omega
  linear_combination qBinom q n k * hexp

/-- Evaluation of `qBinom q 3 1` over an arbitrary commutative semiring. -/
theorem qBinom_three_one_ring {R : Type*} [CommSemiring R] (q : R) :
    qBinom q 3 1 = q ^ 2 + q + 1 := by
  rw [qBinom_one_right, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  ring

/-- Evaluation of `qBinom q 3 2` over `ℕ`. -/
theorem qBinom_three_two_nat (q : ℕ) : qBinom q 3 2 = q ^ 2 + q + 1 := by
  rw [show (2 : ℕ) = 3 - 1 from rfl, qBinom_symm q (by omega : 1 ≤ 3), qBinom_three_one_ring]

/-- Evaluation of `qBinom q 2 1` over `ℕ`. -/
theorem qBinom_two_one_nat (q : ℕ) : qBinom q 2 1 = q + 1 := by
  rw [qBinom_one_right, Finset.sum_range_succ, Finset.sum_range_one]; ring

private lemma pow_sub_one_pos {q k : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) :
    (0 : ℚ) < (q : ℚ) ^ k - 1 := by
  have : (2 : ℚ) ≤ (q : ℚ) ^ k := by exact_mod_cast le_trans hq (Nat.le_self_pow (by omega) q)
  linarith

private lemma pow_sub_one_ne {q k : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) :
    (q : ℚ) ^ k - 1 ≠ 0 :=
  (pow_sub_one_pos hq hk).ne'

private lemma pow_sub_one_le (q : ℚ) (k : ℕ) : q ^ k - 1 ≤ q ^ k := by linarith

private lemma prod_five_pow_sub_one_nonneg {q m : ℕ} (hq : 2 ≤ q) (hm : 3 ≤ m) :
    0 ≤ ((q : ℚ) ^ (m + 2) - 1) * ((q : ℚ) ^ (m + 1) - 1) * ((q : ℚ) ^ m - 1) *
      ((q : ℚ) ^ (m - 1) - 1) * ((q : ℚ) ^ (m - 2) - 1) := by
  have hp1 : (0 : ℚ) ≤ (q : ℚ) ^ (m + 2) - 1 := (pow_sub_one_pos hq (by omega)).le
  have hp2 : (0 : ℚ) ≤ (q : ℚ) ^ (m + 1) - 1 := (pow_sub_one_pos hq (by omega)).le
  have hp3 : (0 : ℚ) ≤ (q : ℚ) ^ m - 1 := (pow_sub_one_pos hq (by omega)).le
  have hp4 : (0 : ℚ) ≤ (q : ℚ) ^ (m - 1) - 1 := (pow_sub_one_pos hq (by omega)).le
  have hp5 : (0 : ℚ) ≤ (q : ℚ) ^ (m - 2) - 1 := (pow_sub_one_pos hq (by omega)).le
  positivity

private lemma prod_five_pow_sub_one_le {q m : ℕ} (hq : 2 ≤ q) (hm : 3 ≤ m) :
    ((q : ℚ) ^ (m + 2) - 1) * ((q : ℚ) ^ (m + 1) - 1) * ((q : ℚ) ^ m - 1) *
        ((q : ℚ) ^ (m - 1) - 1) * ((q : ℚ) ^ (m - 2) - 1) ≤
      (q : ℚ) ^ (m + 2) * (q : ℚ) ^ (m + 1) * (q : ℚ) ^ m *
        (q : ℚ) ^ (m - 1) * (q : ℚ) ^ (m - 2) := by
  have : (0 : ℚ) ≤ (q : ℚ) ^ (m + 2) - 1 := (pow_sub_one_pos hq (by omega)).le
  have hp2 : (0 : ℚ) ≤ (q : ℚ) ^ (m + 1) - 1 := (pow_sub_one_pos hq (by omega)).le
  have hp3 : (0 : ℚ) ≤ (q : ℚ) ^ m - 1 := (pow_sub_one_pos hq (by omega)).le
  have hp4 : (0 : ℚ) ≤ (q : ℚ) ^ (m - 1) - 1 := (pow_sub_one_pos hq (by omega)).le
  have hp5 : (0 : ℚ) ≤ (q : ℚ) ^ (m - 2) - 1 := (pow_sub_one_pos hq (by omega)).le
  have h1 := pow_sub_one_le (q : ℚ) (m + 2)
  have h2 := pow_sub_one_le (q : ℚ) (m + 1)
  have h3 := pow_sub_one_le (q : ℚ) m
  have h4 := pow_sub_one_le (q : ℚ) (m - 1)
  have h5 := pow_sub_one_le (q : ℚ) (m - 2)
  gcongr

private lemma q_sub_one_pos {q : ℕ} (hq : 2 ≤ q) : (0 : ℚ) < (q : ℚ) - 1 := by
  have : (2 : ℚ) ≤ q := by exact_mod_cast hq
  linarith

private lemma qBinom_one_rat {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    qBinom (q : ℚ) n 1 = ((q : ℚ) ^ n - 1) / ((q : ℚ) - 1) := by
  have h := qBinom_mul_pow_sub_one_ring (q : ℚ) n 0
  simp only [Nat.zero_add, pow_one, qBinom_zero_right, Nat.sub_zero, one_mul] at h
  exact eq_div_of_mul_eq (q_sub_one_pos hq).ne' h

private lemma qBinom_three_one_pow_rat {q m : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ m) :
    qBinom ((q : ℚ) ^ m) 3 1 = ((q : ℚ) ^ (3 * m) - 1) / ((q : ℚ) ^ m - 1) := by
  have h := qBinom_mul_pow_sub_one_ring ((q : ℚ) ^ m) 3 0
  simp only [Nat.zero_add, pow_one, qBinom_zero_right, Nat.sub_zero, one_mul] at h
  rw [← pow_mul, mul_comm m 3] at h
  exact eq_div_of_mul_eq (pow_sub_one_pos hq hm).ne' h

private lemma qBinom_two_rat {q : ℕ} (hq : 2 ≤ q) (m : ℕ) :
    qBinom (q : ℚ) m 2 =
      (((q : ℚ) ^ m - 1) * ((q : ℚ) ^ (m - 1) - 1)) /
        (((q : ℚ) ^ 2 - 1) * ((q : ℚ) - 1)) := by
  have hden : ((q : ℚ) ^ 2 - 1) * ((q : ℚ) - 1) ≠ 0 :=
    (mul_pos (pow_sub_one_pos hq (by omega)) (q_sub_one_pos hq)).ne'
  have h1 := qBinom_mul_pow_sub_one_ring (q : ℚ) m 1
  have h2 := qBinom_one_rat hq m
  apply eq_div_of_mul_eq hden
  rw [← mul_assoc, h1, h2]
  field_simp [(q_sub_one_pos hq).ne']

private lemma qBinom_three_rat {q : ℕ} (hq : 2 ≤ q) (m : ℕ) :
    qBinom (q : ℚ) m 3 =
      (((q : ℚ) ^ m - 1) * ((q : ℚ) ^ (m - 1) - 1) * ((q : ℚ) ^ (m - 2) - 1)) /
        (((q : ℚ) ^ 3 - 1) * ((q : ℚ) ^ 2 - 1) * ((q : ℚ) - 1)) := by
  have hden : ((q : ℚ) ^ 3 - 1) * ((q : ℚ) ^ 2 - 1) * ((q : ℚ) - 1) ≠ 0 :=
    (mul_pos (mul_pos (pow_sub_one_pos hq (by omega)) (pow_sub_one_pos hq (by omega)))
      (q_sub_one_pos hq)).ne'
  have h3 := qBinom_mul_pow_sub_one_ring (q : ℚ) m 2
  have h2 := qBinom_two_rat hq m
  apply eq_div_of_mul_eq hden
  rw [show ((q : ℚ) ^ 3 - 1) * ((q : ℚ) ^ 2 - 1) * ((q : ℚ) - 1) =
    ((q : ℚ) ^ 3 - 1) * (((q : ℚ) ^ 2 - 1) * ((q : ℚ) - 1)) by ring, ← mul_assoc, h3]
  have hden2 : ((q : ℚ) ^ 2 - 1) * ((q : ℚ) - 1) ≠ 0 :=
    (mul_pos (pow_sub_one_pos hq (by omega)) (q_sub_one_pos hq)).ne'
  rw [h2, mul_right_comm _ ((q : ℚ) ^ (m - 2) - 1), div_mul_cancel₀ _ hden2]

/-- Pointwise three-term Bonferroni lower bound on the zero indicator of `k : ℕ`. -/
theorem bonferroni_three_term (k : ℕ) :
    (1 : ℚ) - (k : ℚ) + (k : ℚ) * ((k : ℚ) - 1) / 2 -
        (k : ℚ) * ((k : ℚ) - 1) * ((k : ℚ) - 2) / 6 ≤
      if k = 0 then 1 else 0 := by
  rcases k with _ | _ | _ | _ | k
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    push_cast
    calc
      (1 : ℚ) - (k + 1 + 1 + 1 + 1) +
            (k + 1 + 1 + 1 + 1) * (k + 1 + 1 + 1 + 1 - 1) / 2 -
          (k + 1 + 1 + 1 + 1) * (k + 1 + 1 + 1 + 1 - 1) *
            (k + 1 + 1 + 1 + 1 - 2) / 6
          = -((k + 3) * (k + 2) * (k + 1) / 6) := by ring
      _ ≤ 0 := by
          have hnn : (0 : ℚ) ≤ (k + 3) * (k + 2) * (k + 1) / 6 := by positivity
          linarith

/-- Pointwise quadratic lower bound on the joint non-zero indicator of `a, b : ℕ`. -/
theorem indicator_prod_ge (a b : ℕ) :
    (a : ℚ) * (b : ℚ) - (a : ℚ) * ((b : ℚ) * ((b : ℚ) - 1) / 2) -
        ((a : ℚ) * ((a : ℚ) - 1) / 2) * (b : ℚ) ≤
      if 1 ≤ a ∧ 1 ≤ b then (1 : ℚ) else 0 := by
  rcases a with _ | a
  · simp
  rcases b with _ | b
  · simp
  simp only [Nat.one_le_iff_ne_zero, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false,
    not_false_eq_true, and_self, ↓reduceIte]
  rcases a with _ | a
  · rcases b with _ | b
    · norm_num
    · have : (0 : ℚ) ≤ b := by positivity
      push_cast; nlinarith
  rcases b with _ | b
  · have : (0 : ℚ) ≤ a := by positivity
    push_cast; nlinarith
  · push_cast
    have hid :
        ((a : ℚ) + 1 + 1) * ((b : ℚ) + 1 + 1) -
            ((a : ℚ) + 1 + 1) * (((b : ℚ) + 1 + 1) * ((b : ℚ) + 1 + 1 - 1) / 2) -
            ((a : ℚ) + 1 + 1) * ((a : ℚ) + 1 + 1 - 1) / 2 * ((b : ℚ) + 1 + 1) =
          -(((a : ℚ) + 2) * ((b : ℚ) + 2) * ((a : ℚ) + (b : ℚ)) / 2) := by ring
    rw [hid]
    have hnn : (0 : ℚ) ≤ ((a : ℚ) + 2) * ((b : ℚ) + 2) * ((a : ℚ) + (b : ℚ)) / 2 := by positivity
    linarith

/-! ### 2. Grassmannian Containment Ratios and Rational Arithmetic Bounds -/

/-- Grassmannian containment ratio
`qBinom q (3 * m - d) (m + 2 - d) / qBinom q (3 * m) (m + 2)` in `ℚ`. -/
noncomputable def containmentProb (q m d : ℕ) : ℚ :=
  qBinom (q : ℚ) (3 * m - d) (m + 2 - d) / qBinom (q : ℚ) (3 * m) (m + 2)

/-- Express `containmentProb` as a quotient of cast natural-number `qBinom` values. -/
theorem containmentProb_eq_natCast (q m d : ℕ) :
    containmentProb q m d =
      ((qBinom q (3 * m - d) (m + 2 - d) : ℕ) : ℚ) / ((qBinom q (3 * m) (m + 2) : ℕ) : ℚ) := by
  simp only [containmentProb, qBinom_natCast_eq]

private lemma containmentProb_zero {q m : ℕ} (hm : 1 ≤ m) : containmentProb q m 0 = 1 := by
  rw [containmentProb_eq_natCast]
  simp only [Nat.sub_zero]
  exact div_self (by exact_mod_cast (Nat.qBinom_pos q (by omega : m + 2 ≤ 3 * m)).ne')

private lemma containmentProb_step {q m d : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ m) (hd : d < m + 2) :
    containmentProb q m (d + 1) =
      containmentProb q m d *
        (((q : ℚ) ^ (m + 2 - d) - 1) / ((q : ℚ) ^ (3 * m - d) - 1)) := by
  unfold containmentProb
  have hstep := qBinom_succ_succ_mul_pow_sub_one_rat (q : ℚ)
    (by omega : m + 2 - (d + 1) ≤ 3 * m - (d + 1))
  rw [show 3 * m - (d + 1) + 1 = 3 * m - d from by omega,
    show m + 2 - (d + 1) + 1 = m + 2 - d from by omega] at hstep
  have hG_ne : qBinom (q : ℚ) (3 * m) (m + 2) ≠ 0 := by
    rw [← qBinom_natCast_eq]
    exact_mod_cast (Nat.qBinom_pos q (by omega : m + 2 ≤ 3 * m)).ne'
  field_simp [(pow_sub_one_pos hq (by omega : 1 ≤ 3 * m - d)).ne', hG_ne]
  linarith [hstep]

private lemma containmentProb_two {q m : ℕ} (hq : 2 ≤ q) (hm : 5 ≤ m) :
    containmentProb q m 2 =
      (((q : ℚ) ^ (m + 2) - 1) / ((q : ℚ) ^ (3 * m) - 1)) *
      (((q : ℚ) ^ (m + 1) - 1) / ((q : ℚ) ^ (3 * m - 1) - 1)) := by
  rw [containmentProb_step hq (by omega) (by omega),
    containmentProb_step hq (by omega) (by omega), containmentProb_zero (by omega), one_mul]
  simp [show m + 2 - 1 = m + 1 from by omega]

private lemma containmentProb_four {q m : ℕ} (hq : 2 ≤ q) (hm : 5 ≤ m) :
    containmentProb q m 4 =
      (((q : ℚ) ^ (m + 2) - 1) / ((q : ℚ) ^ (3 * m) - 1)) *
      (((q : ℚ) ^ (m + 1) - 1) / ((q : ℚ) ^ (3 * m - 1) - 1)) *
      (((q : ℚ) ^ m - 1) / ((q : ℚ) ^ (3 * m - 2) - 1)) *
      (((q : ℚ) ^ (m - 1) - 1) / ((q : ℚ) ^ (3 * m - 3) - 1)) := by
  rw [containmentProb_step hq (by omega) (by omega),
    containmentProb_step hq (by omega) (by omega), containmentProb_two hq hm]
  simp [show m + 2 - 2 = m from by omega, show m + 2 - 3 = m - 1 from by omega]

private lemma containmentProb_five {q m : ℕ} (hq : 2 ≤ q) (hm : 5 ≤ m) :
    containmentProb q m 5 =
      containmentProb q m 4 * (((q : ℚ) ^ (m - 2) - 1) / ((q : ℚ) ^ (3 * m - 4) - 1)) := by
  rw [containmentProb_step hq (by omega) (by omega)]
  simp [show m + 2 - 4 = m - 2 from by omega]

private lemma containmentProb_six {q m : ℕ} (hq : 2 ≤ q) (hm : 5 ≤ m) :
    containmentProb q m 6 =
      containmentProb q m 5 * (((q : ℚ) ^ (m - 3) - 1) / ((q : ℚ) ^ (3 * m - 5) - 1)) := by
  rw [containmentProb_step hq (by omega) (by omega)]
  simp [show m + 2 - 5 = m - 3 from by omega]

private lemma pow_sub_one_div_le_pow_div {q a b : ℕ} (hq : 2 ≤ q) (hab : a ≤ b) (hb : 1 ≤ b) :
    ((q : ℚ) ^ a - 1) / ((q : ℚ) ^ b - 1) ≤ (q : ℚ) ^ a / (q : ℚ) ^ b := by
  rw [div_le_div_iff₀ (pow_sub_one_pos hq hb) (by positivity)]
  have hle : (q : ℚ) ^ a ≤ (q : ℚ) ^ b := by
    exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ q) hab
  linarith

private lemma bernoulli_list_prod :
    ∀ l : List ℚ, (∀ x ∈ l, 0 ≤ x ∧ x ≤ 1) →
      1 - l.sum ≤ (l.map fun x ↦ 1 - x).prod
  | [], _ => by simp
  | x :: xs, h => by
    have hx := h x (List.mem_cons_self ..)
    have hxs : ∀ y ∈ xs, 0 ≤ y ∧ y ≤ 1 := fun y hy ↦ h y (List.mem_cons_of_mem _ hy)
    have ih := bernoulli_list_prod xs hxs
    have hsum_nn : 0 ≤ xs.sum := List.sum_nonneg (fun y hy ↦ (hxs y hy).1)
    simp only [List.sum_cons, List.map_cons, List.prod_cons]
    calc
      1 - (x + xs.sum) ≤ (1 - x) * (1 - xs.sum) := by nlinarith
      _ ≤ (1 - x) * (xs.map fun y ↦ 1 - y).prod := mul_le_mul_of_nonneg_left ih (by linarith)

private lemma bound_S1 {q m : ℕ} (hq : 4 ≤ q) (hm : 5 ≤ m) :
    qBinom ((q : ℚ) ^ m) 3 1 * qBinom (q : ℚ) m 2 * containmentProb q m 2 ≤
      (q : ℚ) ^ 3 / (((q : ℚ) ^ 2 - 1) * ((q : ℚ) - 1)) := by
  have hq2 : 2 ≤ q := by omega
  rw [qBinom_three_one_pow_rat hq2 (by omega), qBinom_two_rat hq2 m,
    containmentProb_two hq2 hm]
  have hqden : (0 : ℚ) < ((q : ℚ) ^ 2 - 1) * ((q : ℚ) - 1) :=
    mul_pos (pow_sub_one_pos hq2 (by omega)) (q_sub_one_pos hq2)
  have hrew :
      ((q : ℚ) ^ (3 * m) - 1) / ((q : ℚ) ^ m - 1) *
        ((((q : ℚ) ^ m - 1) * ((q : ℚ) ^ (m - 1) - 1)) / (((q : ℚ) ^ 2 - 1) * ((q : ℚ) - 1))) *
        ((((q : ℚ) ^ (m + 2) - 1) / ((q : ℚ) ^ (3 * m) - 1)) *
          (((q : ℚ) ^ (m + 1) - 1) / ((q : ℚ) ^ (3 * m - 1) - 1))) =
      (((q : ℚ) ^ (m + 2) - 1) * ((q : ℚ) ^ (m + 1) - 1)) / (((q : ℚ) ^ 2 - 1) * ((q : ℚ) - 1)) *
        (((q : ℚ) ^ (m - 1) - 1) / ((q : ℚ) ^ (3 * m - 1) - 1)) := by
    field_simp [(pow_sub_one_pos hq2 (k := m) (by omega)).ne',
      (pow_sub_one_pos hq2 (k := 3 * m) (by omega)).ne',
      (pow_sub_one_pos hq2 (k := 3 * m - 1) (by omega)).ne', hqden.ne']
  rw [hrew]
  have hf := pow_sub_one_div_le_pow_div hq2 (a := m - 1) (b := 3 * m - 1) (by omega) (by omega)
  have h1 : (q : ℚ) ^ (m + 2) - 1 ≤ (q : ℚ) ^ (m + 2) := by linarith
  have h2 : (q : ℚ) ^ (m + 1) - 1 ≤ (q : ℚ) ^ (m + 1) := by linarith
  have : (0 : ℚ) ≤ (q : ℚ) ^ (m + 2) - 1 := (pow_sub_one_pos hq2 (by omega)).le
  have hp2 : (0 : ℚ) ≤ (q : ℚ) ^ (m + 1) - 1 := (pow_sub_one_pos hq2 (by omega)).le
  have hp3 : (0 : ℚ) ≤ (q : ℚ) ^ (m - 1) - 1 := (pow_sub_one_pos hq2 (by omega)).le
  have hp4 : (0 : ℚ) ≤ ((q : ℚ) ^ (m - 1) - 1) / ((q : ℚ) ^ (3 * m - 1) - 1) :=
    div_nonneg hp3 (pow_sub_one_pos hq2 (by omega)).le
  refine le_trans (?_ : _ ≤ ((q : ℚ) ^ (m + 2) * (q : ℚ) ^ (m + 1)) /
      (((q : ℚ) ^ 2 - 1) * ((q : ℚ) - 1)) * ((q : ℚ) ^ (m - 1) / (q : ℚ) ^ (3 * m - 1)))
    (le_of_eq ?_)
  · gcongr
  have hexp : (q : ℚ) ^ (m + 2) * (q : ℚ) ^ (m + 1) * (q : ℚ) ^ (m - 1) =
      (q : ℚ) ^ 3 * (q : ℚ) ^ (3 * m - 1) := by
    rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
  field_simp [hqden.ne']
  rw [hexp]

private lemma bound_T2 {q m : ℕ} (hq : 4 ≤ q) (hm : 5 ≤ m) :
    ((q : ℚ) ^ 3 / (((q : ℚ) ^ 2 - 1) * ((q : ℚ) - 1))) ^ 2 / 2 *
        (1 - 4 / (q : ℚ) ^ (m - 1)) ≤
      qBinom ((q : ℚ) ^ m) 3 1 * (qBinom ((q : ℚ) ^ m) 3 1 - 1) / 2 *
        qBinom (q : ℚ) m 2 ^ 2 * containmentProb q m 4 := by
  have hq2 : 2 ≤ q := by omega
  have hN := qBinom_three_one_pow_rat hq2 (by omega : 1 ≤ m)
  have hN1 : (q : ℚ) ^ (2 * m) ≤ qBinom ((q : ℚ) ^ m) 3 1 - 1 := by
    rw [qBinom_three_one_ring, ← pow_mul, mul_comm m 2]
    have : (0 : ℚ) ≤ (q : ℚ) ^ m := by positivity
    linarith
  have hN1_nn : (0 : ℚ) ≤ qBinom ((q : ℚ) ^ m) 3 1 - 1 := le_trans (by positivity) hN1
  rw [qBinom_two_rat hq2 m, containmentProb_four hq2 hm]
  have hqm : (0 : ℚ) < (q : ℚ) ^ m - 1 := pow_sub_one_pos hq2 (by omega)
  have hqm1 : (0 : ℚ) < (q : ℚ) ^ (m - 1) - 1 := pow_sub_one_pos hq2 (by omega)
  have hqmp1 : (0 : ℚ) < (q : ℚ) ^ (m + 1) - 1 := pow_sub_one_pos hq2 (by omega)
  have hqmp2 : (0 : ℚ) < (q : ℚ) ^ (m + 2) - 1 := pow_sub_one_pos hq2 (by omega)
  have hq3m : (0 : ℚ) < (q : ℚ) ^ (3 * m) - 1 := pow_sub_one_pos hq2 (by omega)
  have hq3m1 : (0 : ℚ) < (q : ℚ) ^ (3 * m - 1) - 1 := pow_sub_one_pos hq2 (by omega)
  have hq3m2 : (0 : ℚ) < (q : ℚ) ^ (3 * m - 2) - 1 := pow_sub_one_pos hq2 (by omega)
  have hq3m3 : (0 : ℚ) < (q : ℚ) ^ (3 * m - 3) - 1 := pow_sub_one_pos hq2 (by omega)
  have hqden : (0 : ℚ) < ((q : ℚ) ^ 2 - 1) * ((q : ℚ) - 1) :=
    mul_pos (pow_sub_one_pos hq2 (by omega)) (q_sub_one_pos hq2)
  have h7 : 1 - 4 / (q : ℚ) ^ (m - 1) ≤
      ((q : ℚ) ^ (m - 1) - 1) ^ 3 * ((q : ℚ) ^ m - 1) ^ 2 *
        ((q : ℚ) ^ (m + 1) - 1) * ((q : ℚ) ^ (m + 2) - 1) / (q : ℚ) ^ (7 * m) := by
    set a := 1 / (q : ℚ) ^ (m - 1)
    set b := 1 / (q : ℚ) ^ m
    set c := 1 / (q : ℚ) ^ (m + 1)
    set d := 1 / (q : ℚ) ^ (m + 2)
    have hmem : ∀ x ∈ ([a, a, a, b, b, c, d] : List ℚ), 0 ≤ x ∧ x ≤ 1 := by
      have h1 : ∀ k : ℕ, 0 ≤ 1 / (q : ℚ) ^ k ∧ 1 / (q : ℚ) ^ k ≤ 1 := fun k ↦
        ⟨by positivity, div_le_one_of_le₀
          (by exact_mod_cast Nat.one_le_pow k q (by omega)) (by positivity)⟩
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact h1 _
    have hbern := bernoulli_list_prod [a, a, a, b, b, c, d] hmem
    have hba : b ≤ a / 4 := by
      have hq4 : (4 : ℚ) ≤ q := by exact_mod_cast hq
      have hmul : (q : ℚ) ^ m = (q : ℚ) * (q : ℚ) ^ (m - 1) := by
        rw [← pow_succ']; congr 1; omega
      change 1 / (q : ℚ) ^ m ≤ 1 / (q : ℚ) ^ (m - 1) / 4
      rw [hmul, div_div, one_div_le_one_div (by positivity) (by positivity)]
      nlinarith [show (0 : ℚ) < (q : ℚ) ^ (m - 1) from by positivity]
    have hca : c ≤ a / 4 := le_trans (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ q) (by omega : m ≤ m + 1))) hba
    have hda : d ≤ a / 4 := le_trans (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ q) (by omega : m ≤ m + 2))) hba
    have hsum : ([a, a, a, b, b, c, d] : List ℚ).sum ≤ 4 / (q : ℚ) ^ (m - 1) := by
      simp only [List.sum_cons, List.sum_nil, add_zero]
      have h4a : 4 / (q : ℚ) ^ (m - 1) = 4 * a := by ring
      linarith
    have hprod_eq : (([a, a, a, b, b, c, d] : List ℚ).map fun x ↦ 1 - x).prod =
        ((q : ℚ) ^ (m - 1) - 1) ^ 3 * ((q : ℚ) ^ m - 1) ^ 2 *
          ((q : ℚ) ^ (m + 1) - 1) * ((q : ℚ) ^ (m + 2) - 1) / (q : ℚ) ^ (7 * m) := by
      have hexp : ((q : ℚ) ^ (m - 1)) ^ 3 * ((q : ℚ) ^ m) ^ 2 *
          (q : ℚ) ^ (m + 1) * (q : ℚ) ^ (m + 2) = (q : ℚ) ^ (7 * m) := by
        rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]; congr 1; omega
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, a, b, c, d]
      rw [← hexp]; field_simp
    linarith
  have hden_le :
      ((q : ℚ) ^ (3 * m - 1) - 1) * ((q : ℚ) ^ (3 * m - 2) - 1) *
          ((q : ℚ) ^ (3 * m - 3) - 1) ≤ (q : ℚ) ^ (9 * m - 6) := by
    have h1 : (q : ℚ) ^ (3 * m - 1) - 1 ≤ (q : ℚ) ^ (3 * m - 1) := by linarith
    have h2 : (q : ℚ) ^ (3 * m - 2) - 1 ≤ (q : ℚ) ^ (3 * m - 2) := by linarith
    have h3 : (q : ℚ) ^ (3 * m - 3) - 1 ≤ (q : ℚ) ^ (3 * m - 3) := by linarith
    have hexp : (q : ℚ) ^ (3 * m - 1) * (q : ℚ) ^ (3 * m - 2) * (q : ℚ) ^ (3 * m - 3) =
        (q : ℚ) ^ (9 * m - 6) := by rw [← pow_add, ← pow_add]; congr 1; omega
    calc _ ≤ (q : ℚ) ^ (3 * m - 1) * (q : ℚ) ^ (3 * m - 2) * (q : ℚ) ^ (3 * m - 3) := by gcongr
      _ = _ := hexp
  have hrhs_rew :
      qBinom ((q : ℚ) ^ m) 3 1 * (qBinom ((q : ℚ) ^ m) 3 1 - 1) / 2 *
        ((((q : ℚ) ^ m - 1) * ((q : ℚ) ^ (m - 1) - 1)) / (((q : ℚ) ^ 2 - 1) * ((q : ℚ) - 1))) ^ 2 *
        ((((q : ℚ) ^ (m + 2) - 1) / ((q : ℚ) ^ (3 * m) - 1)) *
          (((q : ℚ) ^ (m + 1) - 1) / ((q : ℚ) ^ (3 * m - 1) - 1)) *
          (((q : ℚ) ^ m - 1) / ((q : ℚ) ^ (3 * m - 2) - 1)) *
          (((q : ℚ) ^ (m - 1) - 1) / ((q : ℚ) ^ (3 * m - 3) - 1))) =
      (qBinom ((q : ℚ) ^ m) 3 1 - 1) *
        (((q : ℚ) ^ (m - 1) - 1) ^ 3 * ((q : ℚ) ^ m - 1) ^ 2 *
          ((q : ℚ) ^ (m + 1) - 1) * ((q : ℚ) ^ (m + 2) - 1)) /
        (2 * (((q : ℚ) ^ 2 - 1) * ((q : ℚ) - 1)) ^ 2 *
          (((q : ℚ) ^ (3 * m - 1) - 1) * ((q : ℚ) ^ (3 * m - 2) - 1) *
            ((q : ℚ) ^ (3 * m - 3) - 1))) := by
    set X := qBinom ((q : ℚ) ^ m) 3 1 - 1
    rw [hN]
    field_simp [hqm.ne', hq3m.ne', hq3m1.ne', hq3m2.ne', hq3m3.ne', hqden.ne']
  rw [hrhs_rew]
  have hmid :
      ((q : ℚ) ^ 3 / (((q : ℚ) ^ 2 - 1) * ((q : ℚ) - 1))) ^ 2 / 2 *
        (((q : ℚ) ^ (m - 1) - 1) ^ 3 * ((q : ℚ) ^ m - 1) ^ 2 *
          ((q : ℚ) ^ (m + 1) - 1) * ((q : ℚ) ^ (m + 2) - 1) / (q : ℚ) ^ (7 * m)) =
      (q : ℚ) ^ (2 * m) *
        (((q : ℚ) ^ (m - 1) - 1) ^ 3 * ((q : ℚ) ^ m - 1) ^ 2 *
          ((q : ℚ) ^ (m + 1) - 1) * ((q : ℚ) ^ (m + 2) - 1)) /
        (2 * (((q : ℚ) ^ 2 - 1) * ((q : ℚ) - 1)) ^ 2 * (q : ℚ) ^ (9 * m - 6)) := by
    have hexp : (q : ℚ) ^ (2 * m) * (q : ℚ) ^ (7 * m) =
        ((q : ℚ) ^ 3) ^ 2 * (q : ℚ) ^ (9 * m - 6) := by
      rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
    set P := ((q : ℚ) ^ (m - 1) - 1) ^ 3 * ((q : ℚ) ^ m - 1) ^ 2 *
      ((q : ℚ) ^ (m + 1) - 1) * ((q : ℚ) ^ (m + 2) - 1)
    set D := ((q : ℚ) ^ 2 - 1) * ((q : ℚ) - 1)
    have hD : D ≠ 0 := hqden.ne'
    field_simp [hD]
    linear_combination P * hexp.symm
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left h7 (by positivity)
    _ = _ := hmid
    _ ≤ _ := by gcongr

private lemma bound_S3_main {q m : ℕ} (hq : 4 ≤ q) (hm : 5 ≤ m) :
    qBinom ((q : ℚ) ^ m) 3 1 * (qBinom ((q : ℚ) ^ m) 3 1 - 1) *
        (qBinom ((q : ℚ) ^ m) 3 1 - 2) / 6 *
        qBinom (q : ℚ) m 2 ^ 3 * containmentProb q m 6 ≤
      ((q : ℚ) ^ 3 / (((q : ℚ) ^ 2 - 1) * ((q : ℚ) - 1))) ^ 3 / 6 *
        (1 - 1 / (q : ℚ) ^ (m - 3)) := by
  have hq2 : 2 ≤ q := by omega
  have hN := qBinom_three_one_pow_rat hq2 (by omega : 1 ≤ m)
  have hN1m : (qBinom ((q : ℚ) ^ m) 3 1 - 1) * ((q : ℚ) ^ m - 1) ≤ (q : ℚ) ^ (3 * m) := by
    rw [qBinom_three_one_ring]
    have h3 : (q : ℚ) ^ (3 * m) = ((q : ℚ) ^ m) ^ 3 := by rw [← pow_mul, mul_comm]
    rw [h3]; nlinarith [show (0 : ℚ) ≤ (q : ℚ) ^ m from by positivity]
  have hN2m : (qBinom ((q : ℚ) ^ m) 3 1 - 2) * ((q : ℚ) ^ m - 1) ≤ (q : ℚ) ^ (3 * m) := by
    rw [qBinom_three_one_ring]
    have h3 : (q : ℚ) ^ (3 * m) = ((q : ℚ) ^ m) ^ 3 := by rw [← pow_mul, mul_comm]
    have h1 : (1 : ℚ) ≤ (q : ℚ) ^ m := by exact_mod_cast Nat.one_le_pow m q (by omega)
    rw [h3]; nlinarith
  have hN1_nn : (0 : ℚ) ≤ qBinom ((q : ℚ) ^ m) 3 1 - 1 := by
    rw [qBinom_three_one_ring]
    nlinarith [show (0 : ℚ) ≤ (q : ℚ) ^ m from by positivity]
  have hN2_nn : (0 : ℚ) ≤ qBinom ((q : ℚ) ^ m) 3 1 - 2 := by
    rw [qBinom_three_one_ring]
    have : (1 : ℚ) ≤ (q : ℚ) ^ m := by exact_mod_cast Nat.one_le_pow m q (by omega)
    nlinarith
  rw [qBinom_two_rat hq2 m, containmentProb_six hq2 hm,
    containmentProb_five hq2 hm, containmentProb_four hq2 hm]
  have hqm : (0 : ℚ) < (q : ℚ) ^ m - 1 := pow_sub_one_pos hq2 (by omega)
  have hqm1 : (0 : ℚ) < (q : ℚ) ^ (m - 1) - 1 := pow_sub_one_pos hq2 (by omega)
  have hqm2 : (0 : ℚ) < (q : ℚ) ^ (m - 2) - 1 := pow_sub_one_pos hq2 (by omega)
  have hqm3 : (0 : ℚ) < (q : ℚ) ^ (m - 3) - 1 := pow_sub_one_pos hq2 (by omega)
  have hqmp1 : (0 : ℚ) < (q : ℚ) ^ (m + 1) - 1 := pow_sub_one_pos hq2 (by omega)
  have hqmp2 : (0 : ℚ) < (q : ℚ) ^ (m + 2) - 1 := pow_sub_one_pos hq2 (by omega)
  have hq3m : (0 : ℚ) < (q : ℚ) ^ (3 * m) - 1 := pow_sub_one_pos hq2 (by omega)
  have hq3m1 : (0 : ℚ) < (q : ℚ) ^ (3 * m - 1) - 1 := pow_sub_one_pos hq2 (by omega)
  have hq3m2 : (0 : ℚ) < (q : ℚ) ^ (3 * m - 2) - 1 := pow_sub_one_pos hq2 (by omega)
  have hq3m3 : (0 : ℚ) < (q : ℚ) ^ (3 * m - 3) - 1 := pow_sub_one_pos hq2 (by omega)
  have hq3m4 : (0 : ℚ) < (q : ℚ) ^ (3 * m - 4) - 1 := pow_sub_one_pos hq2 (by omega)
  have hq3m5 : (0 : ℚ) < (q : ℚ) ^ (3 * m - 5) - 1 := pow_sub_one_pos hq2 (by omega)
  have hqden : (0 : ℚ) < ((q : ℚ) ^ 2 - 1) * ((q : ℚ) - 1) :=
    mul_pos (pow_sub_one_pos hq2 (by omega)) (q_sub_one_pos hq2)
  have hrew :
      qBinom ((q : ℚ) ^ m) 3 1 * (qBinom ((q : ℚ) ^ m) 3 1 - 1) *
        (qBinom ((q : ℚ) ^ m) 3 1 - 2) / 6 *
        ((((q : ℚ) ^ m - 1) * ((q : ℚ) ^ (m - 1) - 1)) / (((q : ℚ) ^ 2 - 1) * ((q : ℚ) - 1))) ^ 3 *
        ((((q : ℚ) ^ (m + 2) - 1) / ((q : ℚ) ^ (3 * m) - 1)) *
          (((q : ℚ) ^ (m + 1) - 1) / ((q : ℚ) ^ (3 * m - 1) - 1)) *
          (((q : ℚ) ^ m - 1) / ((q : ℚ) ^ (3 * m - 2) - 1)) *
          (((q : ℚ) ^ (m - 1) - 1) / ((q : ℚ) ^ (3 * m - 3) - 1)) *
          (((q : ℚ) ^ (m - 2) - 1) / ((q : ℚ) ^ (3 * m - 4) - 1)) *
          (((q : ℚ) ^ (m - 3) - 1) / ((q : ℚ) ^ (3 * m - 5) - 1))) =
      (((qBinom ((q : ℚ) ^ m) 3 1 - 1) * ((q : ℚ) ^ m - 1)) *
        ((qBinom ((q : ℚ) ^ m) 3 1 - 2) * ((q : ℚ) ^ m - 1)) *
        ((q : ℚ) ^ m - 1) * ((q : ℚ) ^ (m - 1) - 1) ^ 4 *
        ((q : ℚ) ^ (m + 2) - 1) * ((q : ℚ) ^ (m + 1) - 1) *
        ((q : ℚ) ^ (m - 2) - 1) * ((q : ℚ) ^ (m - 3) - 1)) /
      (6 * (((q : ℚ) ^ 2 - 1) * ((q : ℚ) - 1)) ^ 3 *
        (((q : ℚ) ^ (3 * m - 1) - 1) * ((q : ℚ) ^ (3 * m - 2) - 1) *
          ((q : ℚ) ^ (3 * m - 3) - 1) * ((q : ℚ) ^ (3 * m - 4) - 1) *
          ((q : ℚ) ^ (3 * m - 5) - 1))) := by
    set X1 := qBinom ((q : ℚ) ^ m) 3 1 - 1
    set X2 := qBinom ((q : ℚ) ^ m) 3 1 - 2
    rw [hN]
    field_simp [hqm.ne', hq3m.ne', hq3m1.ne', hq3m2.ne', hq3m3.ne', hq3m4.ne', hq3m5.ne',
      hqden.ne']
  rw [hrew]
  have h5_mul :
      ((q : ℚ) ^ (m - 2) - 1) * (q : ℚ) ^ (15 * m - 15) ≤
        (q : ℚ) ^ (m - 2) *
          (((q : ℚ) ^ (3 * m - 1) - 1) * ((q : ℚ) ^ (3 * m - 2) - 1) *
            ((q : ℚ) ^ (3 * m - 3) - 1) * ((q : ℚ) ^ (3 * m - 4) - 1) *
            ((q : ℚ) ^ (3 * m - 5) - 1)) := by
    set l : List ℚ := [1 / (q : ℚ) ^ (3 * m - 1), 1 / (q : ℚ) ^ (3 * m - 2),
      1 / (q : ℚ) ^ (3 * m - 3), 1 / (q : ℚ) ^ (3 * m - 4), 1 / (q : ℚ) ^ (3 * m - 5)]
    have hmem : ∀ x ∈ l, 0 ≤ x ∧ x ≤ 1 := by
      intro x hx
      have h1 : ∀ k : ℕ, 0 ≤ 1 / (q : ℚ) ^ k ∧ 1 / (q : ℚ) ^ k ≤ 1 := fun k ↦
        ⟨by positivity, div_le_one_of_le₀
          (by exact_mod_cast Nat.one_le_pow k q (by omega)) (by positivity)⟩
      simp only [l, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> exact h1 _
    have hbern := bernoulli_list_prod l hmem
    have hmono : ∀ k : ℕ, 3 * m - 5 ≤ k → 1 / (q : ℚ) ^ k ≤ 1 / (q : ℚ) ^ (3 * m - 5) :=
      fun k hk ↦ one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ q) hk)
    have h5q : 5 * q ^ (m - 2) ≤ q ^ (3 * m - 5) := by
      have h7 : 5 ≤ q ^ (2 * m - 3) :=
        le_trans (by norm_num : 5 ≤ 4 ^ 2)
          (le_trans (Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ 2 * m - 3))
            (Nat.pow_le_pow_left hq _))
      calc 5 * q ^ (m - 2) ≤ q ^ (2 * m - 3) * q ^ (m - 2) := Nat.mul_le_mul_right _ h7
        _ = q ^ (3 * m - 5) := by rw [← pow_add]; congr 1; omega
    have h5le : 5 * (1 / (q : ℚ) ^ (3 * m - 5)) ≤ 1 / (q : ℚ) ^ (m - 2) := by
      rw [show 5 * (1 / (q : ℚ) ^ (3 * m - 5)) = 5 / (q : ℚ) ^ (3 * m - 5) by ring,
        div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      exact_mod_cast h5q
    have hsum : l.sum ≤ 1 / (q : ℚ) ^ (m - 2) := by
      simp only [l, List.sum_cons, List.sum_nil, add_zero]
      linarith [hmono (3 * m - 1) (by omega), hmono (3 * m - 2) (by omega),
        hmono (3 * m - 3) (by omega), hmono (3 * m - 4) (by omega)]
    have hprod_eq : (l.map fun x ↦ 1 - x).prod =
        (((q : ℚ) ^ (3 * m - 1) - 1) * ((q : ℚ) ^ (3 * m - 2) - 1) *
          ((q : ℚ) ^ (3 * m - 3) - 1) * ((q : ℚ) ^ (3 * m - 4) - 1) *
          ((q : ℚ) ^ (3 * m - 5) - 1)) / (q : ℚ) ^ (15 * m - 15) := by
      have hexp : (q : ℚ) ^ (3 * m - 1) * (q : ℚ) ^ (3 * m - 2) * (q : ℚ) ^ (3 * m - 3) *
          (q : ℚ) ^ (3 * m - 4) * (q : ℚ) ^ (3 * m - 5) = (q : ℚ) ^ (15 * m - 15) := by
        rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]; congr 1; omega
      simp only [l, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      rw [← hexp]; field_simp
    have hineq : ((q : ℚ) ^ (m - 2) - 1) / (q : ℚ) ^ (m - 2) ≤
        (((q : ℚ) ^ (3 * m - 1) - 1) * ((q : ℚ) ^ (3 * m - 2) - 1) *
          ((q : ℚ) ^ (3 * m - 3) - 1) * ((q : ℚ) ^ (3 * m - 4) - 1) *
          ((q : ℚ) ^ (3 * m - 5) - 1)) / (q : ℚ) ^ (15 * m - 15) := by
      have h1 : ((q : ℚ) ^ (m - 2) - 1) / (q : ℚ) ^ (m - 2) = 1 - 1 / (q : ℚ) ^ (m - 2) := by
        field_simp
      linarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at hineq
    linarith
  have hnum_le :
      ((qBinom ((q : ℚ) ^ m) 3 1 - 1) * ((q : ℚ) ^ m - 1)) *
        ((qBinom ((q : ℚ) ^ m) 3 1 - 2) * ((q : ℚ) ^ m - 1)) *
        ((q : ℚ) ^ m - 1) * ((q : ℚ) ^ (m - 1) - 1) ^ 4 *
        ((q : ℚ) ^ (m + 2) - 1) * ((q : ℚ) ^ (m + 1) - 1) *
        ((q : ℚ) ^ (m - 2) - 1) * ((q : ℚ) ^ (m - 3) - 1) ≤
      (q : ℚ) ^ (13 * m - 1) * ((q : ℚ) ^ (m - 2) - 1) * ((q : ℚ) ^ (m - 3) - 1) := by
    have hexp : (q : ℚ) ^ (3 * m) * (q : ℚ) ^ (3 * m) * (q : ℚ) ^ m *
        ((q : ℚ) ^ (m - 1)) ^ 4 * (q : ℚ) ^ (m + 2) * (q : ℚ) ^ (m + 1) =
        (q : ℚ) ^ (13 * m - 1) := by
      rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_add]; congr 1; omega
    have h1 : (q : ℚ) ^ m - 1 ≤ (q : ℚ) ^ m := by linarith
    have h2 : (q : ℚ) ^ (m - 1) - 1 ≤ (q : ℚ) ^ (m - 1) := by linarith
    have h3 : (q : ℚ) ^ (m + 2) - 1 ≤ (q : ℚ) ^ (m + 2) := by linarith
    have h4 : (q : ℚ) ^ (m + 1) - 1 ≤ (q : ℚ) ^ (m + 1) := by linarith
    rw [← hexp]; gcongr
  refine le_trans (div_le_div_of_nonneg_right hnum_le (by positivity)) ?_
  have hrhs_rew :
      ((q : ℚ) ^ 3 / (((q : ℚ) ^ 2 - 1) * ((q : ℚ) - 1))) ^ 3 / 6 *
        (1 - 1 / (q : ℚ) ^ (m - 3)) =
      ((q : ℚ) ^ 9 * ((q : ℚ) ^ (m - 3) - 1)) /
        (6 * (((q : ℚ) ^ 2 - 1) * ((q : ℚ) - 1)) ^ 3 * (q : ℚ) ^ (m - 3)) := by
    field_simp [hqden.ne']
  rw [hrhs_rew, div_le_div_iff₀ (by positivity) (by positivity)]
  have hq_direct : (q : ℚ) ^ (13 * m - 1) * (q : ℚ) ^ (m - 3) * (q : ℚ) ^ (m - 2) =
      (q : ℚ) ^ 9 * (q : ℚ) ^ (15 * m - 15) := by
    rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
  have hgoal :
      (q : ℚ) ^ (13 * m - 1) * ((q : ℚ) ^ (m - 2) - 1) * (q : ℚ) ^ (m - 3) ≤
        (q : ℚ) ^ 9 *
          (((q : ℚ) ^ (3 * m - 1) - 1) * ((q : ℚ) ^ (3 * m - 2) - 1) *
            ((q : ℚ) ^ (3 * m - 3) - 1) * ((q : ℚ) ^ (3 * m - 4) - 1) *
            ((q : ℚ) ^ (3 * m - 5) - 1)) := by
    apply le_of_mul_le_mul_right _ (by positivity : (0 : ℚ) < (q : ℚ) ^ (m - 2))
    calc
      _ = ((q : ℚ) ^ (13 * m - 1) * (q : ℚ) ^ (m - 3) * (q : ℚ) ^ (m - 2)) *
            ((q : ℚ) ^ (m - 2) - 1) := by ring
      _ = (q : ℚ) ^ 9 * (((q : ℚ) ^ (m - 2) - 1) * (q : ℚ) ^ (15 * m - 15)) := by
            rw [hq_direct]; ring
      _ ≤ _ := by
            have := mul_le_mul_of_nonneg_left h5_mul (by positivity : (0 : ℚ) ≤ (q : ℚ) ^ 9)
            linarith
  have hpos_c : (0 : ℚ) ≤ 6 * (((q : ℚ) ^ 2 - 1) * ((q : ℚ) - 1)) ^ 3 *
      ((q : ℚ) ^ (m - 3) - 1) := by positivity
  have := mul_le_mul_of_nonneg_left hgoal hpos_c
  linarith

private lemma bound_d2 {q m : ℕ} (hq : 4 ≤ q) (hm : 5 ≤ m) :
    (qBinom ((q : ℚ) ^ m) 3 1 * ((q : ℚ) ^ m + 1) * (q : ℚ) ^ m *
        ((q : ℚ) ^ m - 1) / 6) * qBinom (q : ℚ) m 2 * containmentProb q m 4 ≤
      (q : ℚ) ^ 7 / (6 * (q : ℚ) ^ m * ((q : ℚ) ^ 2 - 1) * ((q : ℚ) - 1)) := by
  have hq2 : 2 ≤ q := by omega
  rw [qBinom_three_one_pow_rat hq2 (by omega), qBinom_two_rat hq2 m,
    containmentProb_four hq2 hm]
  have hqden : (0 : ℚ) < ((q : ℚ) ^ 2 - 1) * ((q : ℚ) - 1) :=
    mul_pos (pow_sub_one_pos hq2 (by omega)) (q_sub_one_pos hq2)
  have hpow2m : ((q : ℚ) ^ m + 1) * ((q : ℚ) ^ m - 1) = (q : ℚ) ^ (2 * m) - 1 := by
    have h : ((q : ℚ) ^ m) ^ 2 = (q : ℚ) ^ (2 * m) := by rw [← pow_mul, mul_comm]
    linarith
  have hrew :
      (((q : ℚ) ^ (3 * m) - 1) / ((q : ℚ) ^ m - 1) * ((q : ℚ) ^ m + 1) * (q : ℚ) ^ m *
        ((q : ℚ) ^ m - 1) / 6) *
        ((((q : ℚ) ^ m - 1) * ((q : ℚ) ^ (m - 1) - 1)) / (((q : ℚ) ^ 2 - 1) * ((q : ℚ) - 1))) *
        ((((q : ℚ) ^ (m + 2) - 1) / ((q : ℚ) ^ (3 * m) - 1)) *
          (((q : ℚ) ^ (m + 1) - 1) / ((q : ℚ) ^ (3 * m - 1) - 1)) *
          (((q : ℚ) ^ m - 1) / ((q : ℚ) ^ (3 * m - 2) - 1)) *
          (((q : ℚ) ^ (m - 1) - 1) / ((q : ℚ) ^ (3 * m - 3) - 1))) =
      ((q : ℚ) ^ m * ((q : ℚ) ^ (m + 2) - 1) * ((q : ℚ) ^ (m + 1) - 1) * ((q : ℚ) ^ m - 1)) /
        (6 * (((q : ℚ) ^ 2 - 1) * ((q : ℚ) - 1))) *
        (((q : ℚ) ^ (2 * m) - 1) / ((q : ℚ) ^ (3 * m - 1) - 1)) *
        (((q : ℚ) ^ (m - 1) - 1) / ((q : ℚ) ^ (3 * m - 2) - 1)) *
        (((q : ℚ) ^ (m - 1) - 1) / ((q : ℚ) ^ (3 * m - 3) - 1)) := by
    field_simp [(pow_sub_one_pos hq2 (k := m) (by omega)).ne',
      (pow_sub_one_pos hq2 (k := 3 * m) (by omega)).ne',
      (pow_sub_one_pos hq2 (k := 3 * m - 1) (by omega)).ne',
      (pow_sub_one_pos hq2 (k := 3 * m - 2) (by omega)).ne',
      (pow_sub_one_pos hq2 (k := 3 * m - 3) (by omega)).ne', hqden.ne']
    rw [← hpow2m]; ring
  rw [hrew]
  have hf1 := pow_sub_one_div_le_pow_div hq2 (a := 2 * m) (b := 3 * m - 1) (by omega) (by omega)
  have hf2 := pow_sub_one_div_le_pow_div hq2 (a := m - 1) (b := 3 * m - 2) (by omega) (by omega)
  have hf3 := pow_sub_one_div_le_pow_div hq2 (a := m - 1) (b := 3 * m - 3) (by omega) (by omega)
  have h1 : (q : ℚ) ^ (m + 2) - 1 ≤ (q : ℚ) ^ (m + 2) := by linarith
  have h2 : (q : ℚ) ^ (m + 1) - 1 ≤ (q : ℚ) ^ (m + 1) := by linarith
  have h3 : (q : ℚ) ^ m - 1 ≤ (q : ℚ) ^ m := by linarith
  have : (0 : ℚ) ≤ (q : ℚ) ^ (m + 2) - 1 := (pow_sub_one_pos hq2 (by omega)).le
  have hp2 : (0 : ℚ) ≤ (q : ℚ) ^ (m + 1) - 1 := (pow_sub_one_pos hq2 (by omega)).le
  have hp3 : (0 : ℚ) ≤ (q : ℚ) ^ m - 1 := (pow_sub_one_pos hq2 (by omega)).le
  have hp4 : (0 : ℚ) ≤ (q : ℚ) ^ (2 * m) - 1 := (pow_sub_one_pos hq2 (by omega)).le
  have hp5 : (0 : ℚ) ≤ (q : ℚ) ^ (m - 1) - 1 := (pow_sub_one_pos hq2 (by omega)).le
  have hq3m1 : (0 : ℚ) < (q : ℚ) ^ (3 * m - 1) - 1 := pow_sub_one_pos hq2 (by omega)
  have hq3m2 : (0 : ℚ) < (q : ℚ) ^ (3 * m - 2) - 1 := pow_sub_one_pos hq2 (by omega)
  have hq3m3 : (0 : ℚ) < (q : ℚ) ^ (3 * m - 3) - 1 := pow_sub_one_pos hq2 (by omega)
  refine le_trans (?_ : _ ≤ ((q : ℚ) ^ m * (q : ℚ) ^ (m + 2) * (q : ℚ) ^ (m + 1) * (q : ℚ) ^ m) /
      (6 * (((q : ℚ) ^ 2 - 1) * ((q : ℚ) - 1))) *
      ((q : ℚ) ^ (2 * m) / (q : ℚ) ^ (3 * m - 1)) *
      ((q : ℚ) ^ (m - 1) / (q : ℚ) ^ (3 * m - 2)) *
      ((q : ℚ) ^ (m - 1) / (q : ℚ) ^ (3 * m - 3))) (le_of_eq ?_)
  · gcongr
  have hq1_ne : (q : ℚ) - 1 ≠ 0 := (q_sub_one_pos hq2).ne'
  have hq2_ne : (q : ℚ) ^ 2 - 1 ≠ 0 := (pow_sub_one_pos hq2 (by omega)).ne'
  field_simp [hq1_ne, hq2_ne]
  simp only [← pow_mul, ← pow_add]
  congr 1; omega

private lemma bound_d1 {q m : ℕ} (hq : 4 ≤ q) (hm : 5 ≤ m) :
    (qBinom ((q : ℚ) ^ m) 3 1 * ((q : ℚ) ^ m + 1) * (q : ℚ) ^ m *
        ((q : ℚ) ^ m - 1) / 6) *
        qBinom (q : ℚ) m 1 * qBinom (q : ℚ) (m - 1) 1 ^ 3 * containmentProb q m 5 ≤
      (q : ℚ) ^ 7 / (6 * (q : ℚ) ^ m * ((q : ℚ) - 1) ^ 4) := by
  have hq2 : 2 ≤ q := by omega
  rw [qBinom_three_one_pow_rat hq2 (by omega), qBinom_one_rat hq2 m,
    qBinom_one_rat hq2 (m - 1), containmentProb_five hq2 hm, containmentProb_four hq2 hm]
  have hq1_pos : (0 : ℚ) < (q : ℚ) - 1 := q_sub_one_pos hq2
  have hpow2m : ((q : ℚ) ^ m + 1) * ((q : ℚ) ^ m - 1) = (q : ℚ) ^ (2 * m) - 1 := by
    have h : ((q : ℚ) ^ m) ^ 2 = (q : ℚ) ^ (2 * m) := by rw [← pow_mul, mul_comm]
    linarith
  have hrew :
      (((q : ℚ) ^ (3 * m) - 1) / ((q : ℚ) ^ m - 1) * ((q : ℚ) ^ m + 1) * (q : ℚ) ^ m *
        ((q : ℚ) ^ m - 1) / 6) * (((q : ℚ) ^ m - 1) / ((q : ℚ) - 1)) *
        ((((q : ℚ) ^ (m - 1) - 1) / ((q : ℚ) - 1)) ^ 3) *
        ((((q : ℚ) ^ (m + 2) - 1) / ((q : ℚ) ^ (3 * m) - 1)) *
          (((q : ℚ) ^ (m + 1) - 1) / ((q : ℚ) ^ (3 * m - 1) - 1)) *
          (((q : ℚ) ^ m - 1) / ((q : ℚ) ^ (3 * m - 2) - 1)) *
          (((q : ℚ) ^ (m - 1) - 1) / ((q : ℚ) ^ (3 * m - 3) - 1)) *
          (((q : ℚ) ^ (m - 2) - 1) / ((q : ℚ) ^ (3 * m - 4) - 1))) =
      ((q : ℚ) ^ m * ((q : ℚ) ^ (m + 2) - 1) * ((q : ℚ) ^ (m + 1) - 1) *
          ((q : ℚ) ^ m - 1) * ((q : ℚ) ^ (m - 1) - 1) * ((q : ℚ) ^ (m - 2) - 1)) /
          (6 * ((q : ℚ) - 1) ^ 4) *
        (((q : ℚ) ^ (2 * m) - 1) / ((q : ℚ) ^ (3 * m - 1) - 1)) *
        (((q : ℚ) ^ (m - 1) - 1) / ((q : ℚ) ^ (3 * m - 2) - 1)) *
        (((q : ℚ) ^ (m - 1) - 1) / ((q : ℚ) ^ (3 * m - 3) - 1)) *
        (((q : ℚ) ^ (m - 1) - 1) / ((q : ℚ) ^ (3 * m - 4) - 1)) := by
    let hne (k : ℕ) (hk : 1 ≤ k) := pow_sub_one_ne hq2 (k := k) hk
    field_simp [hne m (by omega), hne (3 * m) (by omega), hne (3 * m - 1) (by omega),
      hne (3 * m - 2) (by omega), hne (3 * m - 3) (by omega), hne (3 * m - 4) (by omega),
      hq1_pos.ne']
    rw [← hpow2m]; ring
  rw [hrew]
  have hf1 := pow_sub_one_div_le_pow_div hq2 (a := 2 * m) (b := 3 * m - 1) (by omega) (by omega)
  have hf2 := pow_sub_one_div_le_pow_div hq2 (a := m - 1) (b := 3 * m - 2) (by omega) (by omega)
  have hf3 := pow_sub_one_div_le_pow_div hq2 (a := m - 1) (b := 3 * m - 3) (by omega) (by omega)
  have hf4 := pow_sub_one_div_le_pow_div hq2 (a := m - 1) (b := 3 * m - 4) (by omega) (by omega)
  have hprod := prod_five_pow_sub_one_le hq2 (by omega : 3 ≤ m)
  have hprod_nn := prod_five_pow_sub_one_nonneg hq2 (by omega : 3 ≤ m)
  have hnum_le :
      ((q : ℚ) ^ m * ((q : ℚ) ^ (m + 2) - 1) * ((q : ℚ) ^ (m + 1) - 1) *
          ((q : ℚ) ^ m - 1) * ((q : ℚ) ^ (m - 1) - 1) * ((q : ℚ) ^ (m - 2) - 1)) /
          (6 * ((q : ℚ) - 1) ^ 4) ≤
        ((q : ℚ) ^ m * (q : ℚ) ^ (m + 2) * (q : ℚ) ^ (m + 1) *
          (q : ℚ) ^ m * (q : ℚ) ^ (m - 1) * (q : ℚ) ^ (m - 2)) /
          (6 * ((q : ℚ) - 1) ^ 4) := by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    calc
      (q : ℚ) ^ m * ((q : ℚ) ^ (m + 2) - 1) * ((q : ℚ) ^ (m + 1) - 1) *
          ((q : ℚ) ^ m - 1) * ((q : ℚ) ^ (m - 1) - 1) * ((q : ℚ) ^ (m - 2) - 1)
          = (q : ℚ) ^ m * (((q : ℚ) ^ (m + 2) - 1) * ((q : ℚ) ^ (m + 1) - 1) *
              ((q : ℚ) ^ m - 1) * ((q : ℚ) ^ (m - 1) - 1) * ((q : ℚ) ^ (m - 2) - 1)) := by ring
      _ ≤ (q : ℚ) ^ m * ((q : ℚ) ^ (m + 2) * (q : ℚ) ^ (m + 1) *
            (q : ℚ) ^ m * (q : ℚ) ^ (m - 1) * (q : ℚ) ^ (m - 2)) :=
          mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = _ := by ring
  have :
      (0 : ℚ) ≤ ((q : ℚ) ^ m * ((q : ℚ) ^ (m + 2) - 1) * ((q : ℚ) ^ (m + 1) - 1) *
          ((q : ℚ) ^ m - 1) * ((q : ℚ) ^ (m - 1) - 1) * ((q : ℚ) ^ (m - 2) - 1)) /
          (6 * ((q : ℚ) - 1) ^ 4) := by
    refine div_nonneg ?_ (by positivity)
    calc
      (0 : ℚ) ≤ (q : ℚ) ^ m * (((q : ℚ) ^ (m + 2) - 1) * ((q : ℚ) ^ (m + 1) - 1) *
          ((q : ℚ) ^ m - 1) * ((q : ℚ) ^ (m - 1) - 1) * ((q : ℚ) ^ (m - 2) - 1)) :=
          mul_nonneg (by positivity) hprod_nn
      _ = _ := by ring
  have hp6 : (0 : ℚ) ≤ (q : ℚ) ^ (2 * m) - 1 := (pow_sub_one_pos hq2 (by omega)).le
  have hp4 : (0 : ℚ) ≤ (q : ℚ) ^ (m - 1) - 1 := (pow_sub_one_pos hq2 (by omega)).le
  have hf_nn : ∀ {a b : ℕ}, 1 ≤ b → (0 : ℚ) ≤ (q : ℚ) ^ a - 1 →
      (0 : ℚ) ≤ ((q : ℚ) ^ a - 1) / ((q : ℚ) ^ b - 1) := fun hb ha ↦
    div_nonneg ha (pow_sub_one_pos hq2 hb).le
  have h12 : (0 : ℚ) ≤ ((q : ℚ) ^ (2 * m) - 1) / ((q : ℚ) ^ (3 * m - 1) - 1) :=
    hf_nn (by omega) hp6
  have h13 : (0 : ℚ) ≤ ((q : ℚ) ^ (m - 1) - 1) / ((q : ℚ) ^ (3 * m - 2) - 1) :=
    hf_nn (by omega) hp4
  have h14 : (0 : ℚ) ≤ ((q : ℚ) ^ (m - 1) - 1) / ((q : ℚ) ^ (3 * m - 3) - 1) :=
    hf_nn (by omega) hp4
  have h15 : (0 : ℚ) ≤ ((q : ℚ) ^ (m - 1) - 1) / ((q : ℚ) ^ (3 * m - 4) - 1) :=
    hf_nn (by omega) hp4
  refine le_trans (?_ : _ ≤ ((q : ℚ) ^ m * (q : ℚ) ^ (m + 2) * (q : ℚ) ^ (m + 1) *
      (q : ℚ) ^ m * (q : ℚ) ^ (m - 1) * (q : ℚ) ^ (m - 2)) / (6 * ((q : ℚ) - 1) ^ 4) *
      ((q : ℚ) ^ (2 * m) / (q : ℚ) ^ (3 * m - 1)) *
      ((q : ℚ) ^ (m - 1) / (q : ℚ) ^ (3 * m - 2)) *
      ((q : ℚ) ^ (m - 1) / (q : ℚ) ^ (3 * m - 3)) *
      ((q : ℚ) ^ (m - 1) / (q : ℚ) ^ (3 * m - 4))) (le_of_eq ?_)
  · gcongr
  field_simp [hq1_pos.ne']
  simp only [← pow_mul, ← pow_add]
  congr 1; omega

private lemma bound_C21 {q m : ℕ} (hq : 4 ≤ q) (hm : 5 ≤ m) :
    qBinom ((q : ℚ) ^ m) 3 1 * (qBinom ((q : ℚ) ^ m) 3 1 - 1) * qBinom (q : ℚ) m 2 *
        (qBinom (q : ℚ) m 3 * (((q : ℚ) ^ 2 + (q : ℚ) + 1) * ((q : ℚ) ^ 2 + (q : ℚ))) / 2) *
        containmentProb q m 5 ≤
      (q : ℚ) ^ 7 / (2 * (q : ℚ) ^ m * ((q : ℚ) ^ 2 - 1) * ((q : ℚ) - 1) ^ 4) := by
  have hq2 : 2 ≤ q := by omega
  have hN := qBinom_three_one_pow_rat hq2 (by omega : 1 ≤ m)
  have hN1 : qBinom ((q : ℚ) ^ m) 3 1 - 1 = (q : ℚ) ^ m * ((q : ℚ) ^ m + 1) := by
    rw [qBinom_three_one_ring]; ring
  rw [hN1, hN, qBinom_two_rat hq2 m, qBinom_three_rat hq2 m,
    containmentProb_five hq2 hm, containmentProb_four hq2 hm]
  have hq1_pos : (0 : ℚ) < (q : ℚ) - 1 := q_sub_one_pos hq2
  have hq2_pos : (0 : ℚ) < (q : ℚ) ^ 2 - 1 := pow_sub_one_pos hq2 (by omega)
  have hq3_pos : (0 : ℚ) < (q : ℚ) ^ 3 - 1 := pow_sub_one_pos hq2 (by omega)
  have hpow2m : ((q : ℚ) ^ m + 1) * ((q : ℚ) ^ m - 1) = (q : ℚ) ^ (2 * m) - 1 := by
    have h : ((q : ℚ) ^ m) ^ 2 = (q : ℚ) ^ (2 * m) := by rw [← pow_mul, mul_comm]
    linarith
  have hrew :
      (((q : ℚ) ^ (3 * m) - 1) / ((q : ℚ) ^ m - 1) * ((q : ℚ) ^ m * ((q : ℚ) ^ m + 1)) *
        ((((q : ℚ) ^ m - 1) * ((q : ℚ) ^ (m - 1) - 1)) / (((q : ℚ) ^ 2 - 1) * ((q : ℚ) - 1))) *
        (((((q : ℚ) ^ m - 1) * ((q : ℚ) ^ (m - 1) - 1) * ((q : ℚ) ^ (m - 2) - 1)) /
            (((q : ℚ) ^ 3 - 1) * ((q : ℚ) ^ 2 - 1) * ((q : ℚ) - 1))) *
          (((q : ℚ) ^ 2 + (q : ℚ) + 1) * ((q : ℚ) ^ 2 + (q : ℚ))) / 2) *
        ((((q : ℚ) ^ (m + 2) - 1) / ((q : ℚ) ^ (3 * m) - 1)) *
          (((q : ℚ) ^ (m + 1) - 1) / ((q : ℚ) ^ (3 * m - 1) - 1)) *
          (((q : ℚ) ^ m - 1) / ((q : ℚ) ^ (3 * m - 2) - 1)) *
          (((q : ℚ) ^ (m - 1) - 1) / ((q : ℚ) ^ (3 * m - 3) - 1)) *
          (((q : ℚ) ^ (m - 2) - 1) / ((q : ℚ) ^ (3 * m - 4) - 1)))) =
      ((q : ℚ) ^ (m + 1) * ((q : ℚ) ^ (m + 2) - 1) * ((q : ℚ) ^ (m + 1) - 1) *
          ((q : ℚ) ^ m - 1) * ((q : ℚ) ^ (m - 1) - 1) * ((q : ℚ) ^ (m - 2) - 1)) /
          (2 * ((q : ℚ) ^ 2 - 1) * ((q : ℚ) - 1) ^ 4) *
        (((q : ℚ) ^ (2 * m) - 1) / ((q : ℚ) ^ (3 * m - 1) - 1)) *
        (((q : ℚ) ^ (m - 1) - 1) / ((q : ℚ) ^ (3 * m - 2) - 1)) *
        (((q : ℚ) ^ (m - 1) - 1) / ((q : ℚ) ^ (3 * m - 3) - 1)) *
        (((q : ℚ) ^ (m - 2) - 1) / ((q : ℚ) ^ (3 * m - 4) - 1)) := by
    have hq_succ : (q : ℚ) ^ (m + 1) = (q : ℚ) ^ m * (q : ℚ) := pow_succ (q : ℚ) m
    let hne (k : ℕ) (hk : 1 ≤ k) := pow_sub_one_ne hq2 (k := k) hk
    field_simp [hne m (by omega), hne (3 * m) (by omega), hne (3 * m - 1) (by omega),
      hne (3 * m - 2) (by omega), hne (3 * m - 3) (by omega), hne (3 * m - 4) (by omega),
      hq1_pos.ne', hq2_pos.ne', hq3_pos.ne']
    rw [hq_succ, ← hpow2m]; ring
  rw [hrew]
  have hf1 := pow_sub_one_div_le_pow_div hq2 (a := 2 * m) (b := 3 * m - 1) (by omega) (by omega)
  have hf2 := pow_sub_one_div_le_pow_div hq2 (a := m - 1) (b := 3 * m - 2) (by omega) (by omega)
  have hf3 := pow_sub_one_div_le_pow_div hq2 (a := m - 1) (b := 3 * m - 3) (by omega) (by omega)
  have hf4 := pow_sub_one_div_le_pow_div hq2 (a := m - 2) (b := 3 * m - 4) (by omega) (by omega)
  have hprod := prod_five_pow_sub_one_le hq2 (by omega : 3 ≤ m)
  have hprod_nn := prod_five_pow_sub_one_nonneg hq2 (by omega : 3 ≤ m)
  have hnum_le :
      ((q : ℚ) ^ (m + 1) * ((q : ℚ) ^ (m + 2) - 1) * ((q : ℚ) ^ (m + 1) - 1) *
          ((q : ℚ) ^ m - 1) * ((q : ℚ) ^ (m - 1) - 1) * ((q : ℚ) ^ (m - 2) - 1)) /
          (2 * ((q : ℚ) ^ 2 - 1) * ((q : ℚ) - 1) ^ 4) ≤
        ((q : ℚ) ^ (m + 1) * (q : ℚ) ^ (m + 2) * (q : ℚ) ^ (m + 1) *
          (q : ℚ) ^ m * (q : ℚ) ^ (m - 1) * (q : ℚ) ^ (m - 2)) /
          (2 * ((q : ℚ) ^ 2 - 1) * ((q : ℚ) - 1) ^ 4) := by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    calc
      (q : ℚ) ^ (m + 1) * ((q : ℚ) ^ (m + 2) - 1) * ((q : ℚ) ^ (m + 1) - 1) *
          ((q : ℚ) ^ m - 1) * ((q : ℚ) ^ (m - 1) - 1) * ((q : ℚ) ^ (m - 2) - 1)
          = (q : ℚ) ^ (m + 1) * (((q : ℚ) ^ (m + 2) - 1) * ((q : ℚ) ^ (m + 1) - 1) *
              ((q : ℚ) ^ m - 1) * ((q : ℚ) ^ (m - 1) - 1) * ((q : ℚ) ^ (m - 2) - 1)) := by ring
      _ ≤ (q : ℚ) ^ (m + 1) * ((q : ℚ) ^ (m + 2) * (q : ℚ) ^ (m + 1) *
            (q : ℚ) ^ m * (q : ℚ) ^ (m - 1) * (q : ℚ) ^ (m - 2)) :=
          mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = _ := by ring
  have :
      (0 : ℚ) ≤ ((q : ℚ) ^ (m + 1) * ((q : ℚ) ^ (m + 2) - 1) * ((q : ℚ) ^ (m + 1) - 1) *
          ((q : ℚ) ^ m - 1) * ((q : ℚ) ^ (m - 1) - 1) * ((q : ℚ) ^ (m - 2) - 1)) /
          (2 * ((q : ℚ) ^ 2 - 1) * ((q : ℚ) - 1) ^ 4) := by
    refine div_nonneg ?_ (by positivity)
    calc
      (0 : ℚ) ≤ (q : ℚ) ^ (m + 1) * (((q : ℚ) ^ (m + 2) - 1) * ((q : ℚ) ^ (m + 1) - 1) *
          ((q : ℚ) ^ m - 1) * ((q : ℚ) ^ (m - 1) - 1) * ((q : ℚ) ^ (m - 2) - 1)) :=
          mul_nonneg (by positivity) hprod_nn
      _ = _ := by ring
  have h12 : (0 : ℚ) ≤ ((q : ℚ) ^ (2 * m) - 1) / ((q : ℚ) ^ (3 * m - 1) - 1) :=
    div_nonneg (pow_sub_one_pos hq2 (by omega)).le (pow_sub_one_pos hq2 (by omega)).le
  have h13 : (0 : ℚ) ≤ ((q : ℚ) ^ (m - 1) - 1) / ((q : ℚ) ^ (3 * m - 2) - 1) :=
    div_nonneg (pow_sub_one_pos hq2 (by omega)).le (pow_sub_one_pos hq2 (by omega)).le
  have h14 : (0 : ℚ) ≤ ((q : ℚ) ^ (m - 1) - 1) / ((q : ℚ) ^ (3 * m - 3) - 1) :=
    div_nonneg (pow_sub_one_pos hq2 (by omega)).le (pow_sub_one_pos hq2 (by omega)).le
  have h15 : (0 : ℚ) ≤ ((q : ℚ) ^ (m - 2) - 1) / ((q : ℚ) ^ (3 * m - 4) - 1) :=
    div_nonneg (pow_sub_one_pos hq2 (by omega)).le (pow_sub_one_pos hq2 (by omega)).le
  refine le_trans (?_ : _ ≤ ((q : ℚ) ^ (m + 1) * (q : ℚ) ^ (m + 2) * (q : ℚ) ^ (m + 1) *
      (q : ℚ) ^ m * (q : ℚ) ^ (m - 1) * (q : ℚ) ^ (m - 2)) /
      (2 * ((q : ℚ) ^ 2 - 1) * ((q : ℚ) - 1) ^ 4) *
      ((q : ℚ) ^ (2 * m) / (q : ℚ) ^ (3 * m - 1)) *
      ((q : ℚ) ^ (m - 1) / (q : ℚ) ^ (3 * m - 2)) *
      ((q : ℚ) ^ (m - 1) / (q : ℚ) ^ (3 * m - 3)) *
      ((q : ℚ) ^ (m - 2) / (q : ℚ) ^ (3 * m - 4))) (le_of_eq ?_)
  · gcongr
  field_simp [hq1_pos.ne', hq2_pos.ne']
  simp only [← pow_mul, ← pow_add]
  congr 1; omega

private lemma bound_C22 {q m : ℕ} (hq : 4 ≤ q) (hm : 5 ≤ m) :
    qBinom ((q : ℚ) ^ m) 3 1 * (qBinom ((q : ℚ) ^ m) 3 1 - 1) / 2 *
        qBinom (q : ℚ) m 2 ^ 3 * containmentProb q m 6 ≤
      ((q : ℚ) ^ 3 / (((q : ℚ) ^ 2 - 1) * ((q : ℚ) - 1))) ^ 3 / (2 * (q : ℚ) ^ (2 * m)) := by
  have hq2 : 2 ≤ q := by omega
  have hN := qBinom_three_one_pow_rat hq2 (by omega : 1 ≤ m)
  have hN1 : qBinom ((q : ℚ) ^ m) 3 1 - 1 = (q : ℚ) ^ m * ((q : ℚ) ^ m + 1) := by
    rw [qBinom_three_one_ring]; ring
  rw [hN1, hN, qBinom_two_rat hq2 m, containmentProb_six hq2 hm,
    containmentProb_five hq2 hm, containmentProb_four hq2 hm]
  have hqden : (0 : ℚ) < ((q : ℚ) ^ 2 - 1) * ((q : ℚ) - 1) :=
    mul_pos (pow_sub_one_pos hq2 (by omega)) (q_sub_one_pos hq2)
  have hpow2m : ((q : ℚ) ^ m + 1) * ((q : ℚ) ^ m - 1) = (q : ℚ) ^ (2 * m) - 1 := by
    have h : ((q : ℚ) ^ m) ^ 2 = (q : ℚ) ^ (2 * m) := by rw [← pow_mul, mul_comm]
    linarith
  have hrew :
      ((q : ℚ) ^ (3 * m) - 1) / ((q : ℚ) ^ m - 1) * ((q : ℚ) ^ m * ((q : ℚ) ^ m + 1)) / 2 *
        ((((q : ℚ) ^ m - 1) * ((q : ℚ) ^ (m - 1) - 1)) / (((q : ℚ) ^ 2 - 1) * ((q : ℚ) - 1))) ^ 3 *
        ((((q : ℚ) ^ (m + 2) - 1) / ((q : ℚ) ^ (3 * m) - 1)) *
          (((q : ℚ) ^ (m + 1) - 1) / ((q : ℚ) ^ (3 * m - 1) - 1)) *
          (((q : ℚ) ^ m - 1) / ((q : ℚ) ^ (3 * m - 2) - 1)) *
          (((q : ℚ) ^ (m - 1) - 1) / ((q : ℚ) ^ (3 * m - 3) - 1)) *
          (((q : ℚ) ^ (m - 2) - 1) / ((q : ℚ) ^ (3 * m - 4) - 1)) *
          (((q : ℚ) ^ (m - 3) - 1) / ((q : ℚ) ^ (3 * m - 5) - 1))) =
      ((q : ℚ) ^ m * ((q : ℚ) ^ (m + 2) - 1) * ((q : ℚ) ^ (m + 1) - 1) *
          ((q : ℚ) ^ m - 1) * ((q : ℚ) ^ (m - 1) - 1) *
          ((q : ℚ) ^ (m - 2) - 1) * ((q : ℚ) ^ (m - 3) - 1)) /
          (2 * (((q : ℚ) ^ 2 - 1) * ((q : ℚ) - 1)) ^ 3) *
        (((q : ℚ) ^ (2 * m) - 1) / ((q : ℚ) ^ (3 * m - 1) - 1)) *
        (((q : ℚ) ^ m - 1) / ((q : ℚ) ^ (3 * m - 2) - 1)) *
        (((q : ℚ) ^ (m - 1) - 1) / ((q : ℚ) ^ (3 * m - 3) - 1)) *
        (((q : ℚ) ^ (m - 1) - 1) / ((q : ℚ) ^ (3 * m - 4) - 1)) *
        (((q : ℚ) ^ (m - 1) - 1) / ((q : ℚ) ^ (3 * m - 5) - 1)) := by
    let hne (k : ℕ) (hk : 1 ≤ k) := pow_sub_one_ne hq2 (k := k) hk
    field_simp [hne m (by omega), hne (3 * m) (by omega), hne (3 * m - 1) (by omega),
      hne (3 * m - 2) (by omega), hne (3 * m - 3) (by omega), hne (3 * m - 4) (by omega),
      hne (3 * m - 5) (by omega), hqden.ne']
    rw [← hpow2m]; ring
  rw [hrew]
  have hf1 := pow_sub_one_div_le_pow_div hq2 (a := 2 * m) (b := 3 * m - 1) (by omega) (by omega)
  have hf2 := pow_sub_one_div_le_pow_div hq2 (a := m) (b := 3 * m - 2) (by omega) (by omega)
  have hf3 := pow_sub_one_div_le_pow_div hq2 (a := m - 1) (b := 3 * m - 3) (by omega) (by omega)
  have hf4 := pow_sub_one_div_le_pow_div hq2 (a := m - 1) (b := 3 * m - 4) (by omega) (by omega)
  have hf5 := pow_sub_one_div_le_pow_div hq2 (a := m - 1) (b := 3 * m - 5) (by omega) (by omega)
  have hprod := prod_five_pow_sub_one_le hq2 (by omega : 3 ≤ m)
  have hprod_nn := prod_five_pow_sub_one_nonneg hq2 (by omega : 3 ≤ m)
  have hp6 : (0 : ℚ) ≤ (q : ℚ) ^ (m - 3) - 1 := (pow_sub_one_pos hq2 (by omega)).le
  have h6 := pow_sub_one_le (q : ℚ) (m - 3)
  have hnum_le :
      ((q : ℚ) ^ m * ((q : ℚ) ^ (m + 2) - 1) * ((q : ℚ) ^ (m + 1) - 1) *
          ((q : ℚ) ^ m - 1) * ((q : ℚ) ^ (m - 1) - 1) *
          ((q : ℚ) ^ (m - 2) - 1) * ((q : ℚ) ^ (m - 3) - 1)) /
          (2 * (((q : ℚ) ^ 2 - 1) * ((q : ℚ) - 1)) ^ 3) ≤
        ((q : ℚ) ^ m * (q : ℚ) ^ (m + 2) * (q : ℚ) ^ (m + 1) *
          (q : ℚ) ^ m * (q : ℚ) ^ (m - 1) * (q : ℚ) ^ (m - 2) * (q : ℚ) ^ (m - 3)) /
          (2 * (((q : ℚ) ^ 2 - 1) * ((q : ℚ) - 1)) ^ 3) := by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    calc
      (q : ℚ) ^ m * ((q : ℚ) ^ (m + 2) - 1) * ((q : ℚ) ^ (m + 1) - 1) *
          ((q : ℚ) ^ m - 1) * ((q : ℚ) ^ (m - 1) - 1) *
          ((q : ℚ) ^ (m - 2) - 1) * ((q : ℚ) ^ (m - 3) - 1)
          = (q : ℚ) ^ m * ((((q : ℚ) ^ (m + 2) - 1) * ((q : ℚ) ^ (m + 1) - 1) *
              ((q : ℚ) ^ m - 1) * ((q : ℚ) ^ (m - 1) - 1) * ((q : ℚ) ^ (m - 2) - 1)) *
              ((q : ℚ) ^ (m - 3) - 1)) := by ring
      _ ≤ (q : ℚ) ^ m * (((q : ℚ) ^ (m + 2) * (q : ℚ) ^ (m + 1) *
            (q : ℚ) ^ m * (q : ℚ) ^ (m - 1) * (q : ℚ) ^ (m - 2)) * (q : ℚ) ^ (m - 3)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hprod h6 hp6 (by positivity)) (by positivity)
      _ = _ := by ring
  have :
      (0 : ℚ) ≤ ((q : ℚ) ^ m * ((q : ℚ) ^ (m + 2) - 1) * ((q : ℚ) ^ (m + 1) - 1) *
          ((q : ℚ) ^ m - 1) * ((q : ℚ) ^ (m - 1) - 1) *
          ((q : ℚ) ^ (m - 2) - 1) * ((q : ℚ) ^ (m - 3) - 1)) /
          (2 * (((q : ℚ) ^ 2 - 1) * ((q : ℚ) - 1)) ^ 3) := by
    refine div_nonneg ?_ (by positivity)
    calc
      (0 : ℚ) ≤ (q : ℚ) ^ m * ((((q : ℚ) ^ (m + 2) - 1) * ((q : ℚ) ^ (m + 1) - 1) *
          ((q : ℚ) ^ m - 1) * ((q : ℚ) ^ (m - 1) - 1) * ((q : ℚ) ^ (m - 2) - 1)) *
          ((q : ℚ) ^ (m - 3) - 1)) :=
          mul_nonneg (by positivity) (mul_nonneg hprod_nn hp6)
      _ = _ := by ring
  have h12 : (0 : ℚ) ≤ ((q : ℚ) ^ (2 * m) - 1) / ((q : ℚ) ^ (3 * m - 1) - 1) :=
    div_nonneg (pow_sub_one_pos hq2 (by omega)).le (pow_sub_one_pos hq2 (by omega)).le
  have h13 : (0 : ℚ) ≤ ((q : ℚ) ^ m - 1) / ((q : ℚ) ^ (3 * m - 2) - 1) :=
    div_nonneg (pow_sub_one_pos hq2 (by omega)).le (pow_sub_one_pos hq2 (by omega)).le
  have h14 : (0 : ℚ) ≤ ((q : ℚ) ^ (m - 1) - 1) / ((q : ℚ) ^ (3 * m - 3) - 1) :=
    div_nonneg (pow_sub_one_pos hq2 (by omega)).le (pow_sub_one_pos hq2 (by omega)).le
  have h15 : (0 : ℚ) ≤ ((q : ℚ) ^ (m - 1) - 1) / ((q : ℚ) ^ (3 * m - 4) - 1) :=
    div_nonneg (pow_sub_one_pos hq2 (by omega)).le (pow_sub_one_pos hq2 (by omega)).le
  have h16 : (0 : ℚ) ≤ ((q : ℚ) ^ (m - 1) - 1) / ((q : ℚ) ^ (3 * m - 5) - 1) :=
    div_nonneg (pow_sub_one_pos hq2 (by omega)).le (pow_sub_one_pos hq2 (by omega)).le
  refine le_trans (?_ : _ ≤ ((q : ℚ) ^ m * (q : ℚ) ^ (m + 2) * (q : ℚ) ^ (m + 1) *
      (q : ℚ) ^ m * (q : ℚ) ^ (m - 1) * (q : ℚ) ^ (m - 2) * (q : ℚ) ^ (m - 3)) /
      (2 * (((q : ℚ) ^ 2 - 1) * ((q : ℚ) - 1)) ^ 3) *
      ((q : ℚ) ^ (2 * m) / (q : ℚ) ^ (3 * m - 1)) *
      ((q : ℚ) ^ m / (q : ℚ) ^ (3 * m - 2)) *
      ((q : ℚ) ^ (m - 1) / (q : ℚ) ^ (3 * m - 3)) *
      ((q : ℚ) ^ (m - 1) / (q : ℚ) ^ (3 * m - 4)) *
      ((q : ℚ) ^ (m - 1) / (q : ℚ) ^ (3 * m - 5))) (le_of_eq ?_)
  · gcongr
  field_simp [hqden.ne']
  simp only [← pow_mul, ← pow_add]
  congr 2; omega

private lemma cubic_bonferroni_antitone {x y : ℚ} (hxy : x ≤ y) :
    1 - y + y ^ 2 / 2 - y ^ 3 / 6 ≤ 1 - x + x ^ 2 / 2 - x ^ 3 / 6 := by
  have :
      (1 - x + x ^ 2 / 2 - x ^ 3 / 6) - (1 - y + y ^ 2 / 2 - y ^ 3 / 6) =
        (y - x) / 24 * (3 * (x + y - 2) ^ 2 + (x - y) ^ 2 + 12) := by ring
  have hpos : 0 ≤ (y - x) / 24 * (3 * (x + y - 2) ^ 2 + (x - y) ^ 2 + 12) := by positivity
  linarith

private lemma margin_pos_four_ge_six {m : ℕ} (hm : 6 ≤ m) :
    let L : ℚ := (4 : ℚ) ^ 3 / (((4 : ℚ) ^ 2 - 1) * ((4 : ℚ) - 1))
    0 < 1 - L + L ^ 2 / 2 * (1 - 4 / (4 : ℚ) ^ (m - 1)) -
      L ^ 3 / 6 * (1 - 1 / (4 : ℚ) ^ (m - 3)) -
      ((4 : ℚ) ^ 7 / (2 * (4 : ℚ) ^ m * ((4 : ℚ) ^ 2 - 1) * ((4 : ℚ) - 1) ^ 4) +
        L ^ 3 / (2 * (4 : ℚ) ^ (2 * m)) +
        (4 : ℚ) ^ 7 / (6 * (4 : ℚ) ^ m * ((4 : ℚ) ^ 2 - 1) * ((4 : ℚ) - 1)) +
        (4 : ℚ) ^ 7 / (6 * (4 : ℚ) ^ m * ((4 : ℚ) - 1) ^ 4)) := by
  intro L
  have hqm1 : (4 : ℚ) ^ 5 ≤ (4 : ℚ) ^ (m - 1) := by
    exact_mod_cast Nat.pow_le_pow_right (by omega) (by omega : 5 ≤ m - 1)
  have hqm : (4 : ℚ) ^ 6 ≤ (4 : ℚ) ^ m := by exact_mod_cast Nat.pow_le_pow_right (by omega) hm
  have hq2m : (4 : ℚ) ^ 12 ≤ (4 : ℚ) ^ (2 * m) := by
    exact_mod_cast Nat.pow_le_pow_right (by omega) (by omega : 12 ≤ 2 * m)
  have he1 : 4 / (4 : ℚ) ^ (m - 1) ≤ 4 / (4 : ℚ) ^ 5 := by gcongr
  have he2 : (4 : ℚ) ^ 7 / (2 * (4 : ℚ) ^ m * ((4 : ℚ) ^ 2 - 1) * ((4 : ℚ) - 1) ^ 4) ≤
      (4 : ℚ) ^ 7 / (2 * (4 : ℚ) ^ 6 * ((4 : ℚ) ^ 2 - 1) * ((4 : ℚ) - 1) ^ 4) := by gcongr
  have he3 : L ^ 3 / (2 * (4 : ℚ) ^ (2 * m)) ≤ L ^ 3 / (2 * (4 : ℚ) ^ 12) := by
    dsimp [L]; gcongr
  have he4 : (4 : ℚ) ^ 7 / (6 * (4 : ℚ) ^ m * ((4 : ℚ) ^ 2 - 1) * ((4 : ℚ) - 1)) ≤
      (4 : ℚ) ^ 7 / (6 * (4 : ℚ) ^ 6 * ((4 : ℚ) ^ 2 - 1) * ((4 : ℚ) - 1)) := by gcongr
  have he5 : (4 : ℚ) ^ 7 / (6 * (4 : ℚ) ^ m * ((4 : ℚ) - 1) ^ 4) ≤
      (4 : ℚ) ^ 7 / (6 * (4 : ℚ) ^ 6 * ((4 : ℚ) - 1) ^ 4) := by gcongr
  have hL_val : L = 64 / 45 := by norm_num [L]
  rw [hL_val] at he3 ⊢
  have hS3 : (64 / 45 : ℚ) ^ 3 / 6 * (1 - 1 / (4 : ℚ) ^ (m - 3)) ≤ (64 / 45 : ℚ) ^ 3 / 6 := by
    have : (0 : ℚ) ≤ 1 / (4 : ℚ) ^ (m - 3) := by positivity
    nlinarith
  have : (64 / 45 : ℚ) ^ 2 / 2 * (1 - 4 / (4 : ℚ) ^ 5) ≤
      (64 / 45 : ℚ) ^ 2 / 2 * (1 - 4 / (4 : ℚ) ^ (m - 1)) := by nlinarith
  norm_num at he2 he3 he4 he5
  linarith [show (64 / 45 : ℚ) ^ 3 / 6 = 131072 / 273375 by norm_num,
    show (64 / 45 : ℚ) ^ 2 / 2 * (1 - 4 / (4 : ℚ) ^ 5) = 136 / 135 by norm_num]

private lemma margin_pos_ge_five {q m : ℕ} (hq : 5 ≤ q) (hm : 5 ≤ m) :
    let L : ℚ := (q : ℚ) ^ 3 / (((q : ℚ) ^ 2 - 1) * ((q : ℚ) - 1))
    0 < 1 - L + L ^ 2 / 2 * (1 - 4 / (q : ℚ) ^ (m - 1)) -
      L ^ 3 / 6 * (1 - 1 / (q : ℚ) ^ (m - 3)) -
      ((q : ℚ) ^ 7 / (2 * (q : ℚ) ^ m * ((q : ℚ) ^ 2 - 1) * ((q : ℚ) - 1) ^ 4) +
        L ^ 3 / (2 * (q : ℚ) ^ (2 * m)) +
        (q : ℚ) ^ 7 / (6 * (q : ℚ) ^ m * ((q : ℚ) ^ 2 - 1) * ((q : ℚ) - 1)) +
        (q : ℚ) ^ 7 / (6 * (q : ℚ) ^ m * ((q : ℚ) - 1) ^ 4)) := by
  intro L
  have hqq : (5 : ℚ) ≤ q := by exact_mod_cast hq
  have hq1_pos : (0 : ℚ) < (q : ℚ) - 1 := by linarith
  have hden : 0 < ((q : ℚ) ^ 2 - 1) * ((q : ℚ) - 1) := by nlinarith
  have hL_pos : 0 < L := by dsimp [L]; positivity
  have hL_le : L ≤ 125 / 96 := by
    dsimp [L]; rw [div_le_div_iff₀ hden (by positivity)]
    have : 125 * (((q : ℚ) ^ 2 - 1) * ((q : ℚ) - 1)) - 96 * (q : ℚ) ^ 3 =
        ((q : ℚ) - 5) * (29 * (q : ℚ) ^ 2 + 20 * (q : ℚ) - 25) := by ring
    have ha : 0 ≤ (q : ℚ) - 5 := by linarith
    have hb : 0 ≤ 29 * (q : ℚ) ^ 2 + 20 * (q : ℚ) - 25 := by nlinarith
    linarith [mul_nonneg ha hb]
  have hcubic := cubic_bonferroni_antitone hL_le
  have hqm1 : (5 : ℚ) ^ 4 ≤ (q : ℚ) ^ (m - 1) := by
    exact_mod_cast le_trans (Nat.pow_le_pow_right (by omega) (by omega : 4 ≤ m - 1))
      (Nat.pow_le_pow_left hq _)
  have hq2m : (5 : ℚ) ^ 10 ≤ (q : ℚ) ^ (2 * m) := by
    exact_mod_cast le_trans (Nat.pow_le_pow_right (by omega) (by omega : 10 ≤ 2 * m))
      (Nat.pow_le_pow_left hq _)
  have hqm5 : (q : ℚ) ^ 5 ≤ (q : ℚ) ^ m := by
    exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ q) hm
  have h75 : (q : ℚ) ^ 7 / (q : ℚ) ^ m ≤ (q : ℚ) ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    calc (q : ℚ) ^ 7 = (q : ℚ) ^ 2 * (q : ℚ) ^ 5 := by ring
      _ ≤ (q : ℚ) ^ 2 * (q : ℚ) ^ m := mul_le_mul_of_nonneg_left hqm5 (by positivity)
  have hq2_div : (q : ℚ) ^ 2 / ((q : ℚ) - 1) ^ 4 ≤ 25 / 256 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : 5 * ((q : ℚ) - 1) ^ 2 - 16 * (q : ℚ) = ((q : ℚ) - 5) * (5 * (q : ℚ) - 1) := by ring
    have h1 : 16 * (q : ℚ) ≤ 5 * ((q : ℚ) - 1) ^ 2 := by
      have ha : 0 ≤ (q : ℚ) - 5 := by linarith
      have hb : 0 ≤ 5 * (q : ℚ) - 1 := by linarith
      linarith [mul_nonneg ha hb]
    have h2 : (16 * (q : ℚ)) ^ 2 ≤ (5 * ((q : ℚ) - 1) ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    linarith
  have hq2_1 : (24 : ℚ) ≤ (q : ℚ) ^ 2 - 1 := by nlinarith
  have he_t2 : L ^ 2 / 2 * (4 / (q : ℚ) ^ (m - 1)) ≤ (125 / 96 : ℚ) ^ 2 / 2 * (4 / 5 ^ 4) := by
    gcongr
  have he_c22 : L ^ 3 / (2 * (q : ℚ) ^ (2 * m)) ≤ (125 / 96 : ℚ) ^ 3 / (2 * 5 ^ 10) := by gcongr
  have he_d1 : (q : ℚ) ^ 7 / (6 * (q : ℚ) ^ m * ((q : ℚ) - 1) ^ 4) ≤ 25 / (6 * 256) := by
    calc _ = ((q : ℚ) ^ 7 / (q : ℚ) ^ m) / (6 * ((q : ℚ) - 1) ^ 4) := by field_simp
      _ ≤ (q : ℚ) ^ 2 / (6 * ((q : ℚ) - 1) ^ 4) := by gcongr
      _ = ((q : ℚ) ^ 2 / ((q : ℚ) - 1) ^ 4) / 6 := by field_simp
      _ ≤ (25 / 256) / 6 := by linarith
      _ = 25 / (6 * 256) := by ring
  have he_c21 :
      (q : ℚ) ^ 7 / (2 * (q : ℚ) ^ m * ((q : ℚ) ^ 2 - 1) * ((q : ℚ) - 1) ^ 4) ≤
        25 / (2 * 24 * 256) := by
    calc _ = ((q : ℚ) ^ 7 / (q : ℚ) ^ m) / (2 * ((q : ℚ) ^ 2 - 1) * ((q : ℚ) - 1) ^ 4) := by
            field_simp
      _ ≤ (q : ℚ) ^ 2 / (2 * 24 * ((q : ℚ) - 1) ^ 4) := by gcongr
      _ = ((q : ℚ) ^ 2 / ((q : ℚ) - 1) ^ 4) / (2 * 24) := by field_simp
      _ ≤ (25 / 256) / (2 * 24) := by linarith
      _ = 25 / (2 * 24 * 256) := by ring
  have he_d2 :
      (q : ℚ) ^ 7 / (6 * (q : ℚ) ^ m * ((q : ℚ) ^ 2 - 1) * ((q : ℚ) - 1)) ≤
        125 / (6 * 5 * 96) := by
    have hL_eq : L / (q : ℚ) = (q : ℚ) ^ 2 / (((q : ℚ) ^ 2 - 1) * ((q : ℚ) - 1)) := by
      dsimp [L]; field_simp [hden.ne']
    have hLq : L / (q : ℚ) ≤ (125 / 96 : ℚ) / 5 := by gcongr
    calc _ = ((q : ℚ) ^ 7 / (q : ℚ) ^ m) / (6 * (((q : ℚ) ^ 2 - 1) * ((q : ℚ) - 1))) := by
            field_simp
      _ ≤ (q : ℚ) ^ 2 / (6 * (((q : ℚ) ^ 2 - 1) * ((q : ℚ) - 1))) := by gcongr
      _ = (L / (q : ℚ)) / 6 := by rw [hL_eq]; field_simp [hden.ne']
      _ ≤ ((125 / 96 : ℚ) / 5) / 6 := by linarith
      _ = 125 / (6 * 5 * 96) := by ring
  have hS3 : L ^ 3 / 6 * (1 - 1 / (q : ℚ) ^ (m - 3)) ≤ L ^ 3 / 6 := by
    have : 0 ≤ 1 / (q : ℚ) ^ (m - 3) := by positivity
    nlinarith [pow_nonneg hL_pos.le 3]
  have hsplit : L ^ 2 / 2 * (1 - 4 / (q : ℚ) ^ (m - 1)) =
      L ^ 2 / 2 - L ^ 2 / 2 * (4 / (q : ℚ) ^ (m - 1)) := by ring
  rw [hsplit]
  norm_num at hcubic he_t2 he_c21 he_c22 he_d2 he_d1
  linarith

/-- Strict positivity of the three-term Bonferroni margin over the Grassmannian of
`(m + 2)`-dimensional subspaces of a `3m`-dimensional space for `q ≥ 4` and `m ≥ 5`. -/
theorem bonferroni_margin_pos {q m : ℕ} (hq : 4 ≤ q) (hm : 5 ≤ m) :
    0 < 1 - qBinom ((q : ℚ) ^ m) 3 1 * qBinom (q : ℚ) m 2 * containmentProb q m 2 +
      (qBinom ((q : ℚ) ^ m) 3 1 * (qBinom ((q : ℚ) ^ m) 3 1 - 1) / 2 *
          qBinom (q : ℚ) m 2 ^ 2 * containmentProb q m 4 -
        (qBinom ((q : ℚ) ^ m) 3 1 * (qBinom ((q : ℚ) ^ m) 3 1 - 1) *
            qBinom (q : ℚ) m 2 *
            (qBinom (q : ℚ) m 3 *
              (((q : ℚ) ^ 2 + (q : ℚ) + 1) * ((q : ℚ) ^ 2 + (q : ℚ))) / 2) *
            containmentProb q m 5 +
          qBinom ((q : ℚ) ^ m) 3 1 * (qBinom ((q : ℚ) ^ m) 3 1 - 1) / 2 *
            qBinom (q : ℚ) m 2 ^ 3 * containmentProb q m 6)) -
      (qBinom ((q : ℚ) ^ m) 3 1 * (qBinom ((q : ℚ) ^ m) 3 1 - 1) *
          (qBinom ((q : ℚ) ^ m) 3 1 - 2) / 6 *
          qBinom (q : ℚ) m 2 ^ 3 * containmentProb q m 6 +
        (qBinom ((q : ℚ) ^ m) 3 1 * ((q : ℚ) ^ m + 1) * (q : ℚ) ^ m *
            ((q : ℚ) ^ m - 1) / 6) * qBinom (q : ℚ) m 2 * containmentProb q m 4 +
        (qBinom ((q : ℚ) ^ m) 3 1 * ((q : ℚ) ^ m + 1) * (q : ℚ) ^ m *
            ((q : ℚ) ^ m - 1) / 6) * qBinom (q : ℚ) m 1 *
          qBinom (q : ℚ) (m - 1) 1 ^ 3 * containmentProb q m 5) := by
  have hb1 := bound_S1 hq hm
  have hb2 := bound_T2 hq hm
  have hb3 := bound_S3_main hq hm
  have hb4 := bound_d2 hq hm
  have hb5 := bound_d1 hq hm
  have hb6 := bound_C21 hq hm
  have hb7 := bound_C22 hq hm
  have hmain :
      0 < 1 - ((q : ℚ) ^ 3 / (((q : ℚ) ^ 2 - 1) * ((q : ℚ) - 1))) +
        ((q : ℚ) ^ 3 / (((q : ℚ) ^ 2 - 1) * ((q : ℚ) - 1))) ^ 2 / 2 *
          (1 - 4 / (q : ℚ) ^ (m - 1)) -
        ((q : ℚ) ^ 3 / (((q : ℚ) ^ 2 - 1) * ((q : ℚ) - 1))) ^ 3 / 6 *
          (1 - 1 / (q : ℚ) ^ (m - 3)) -
        ((q : ℚ) ^ 7 / (2 * (q : ℚ) ^ m * ((q : ℚ) ^ 2 - 1) * ((q : ℚ) - 1) ^ 4) +
          ((q : ℚ) ^ 3 / (((q : ℚ) ^ 2 - 1) * ((q : ℚ) - 1))) ^ 3 / (2 * (q : ℚ) ^ (2 * m)) +
          (q : ℚ) ^ 7 / (6 * (q : ℚ) ^ m * ((q : ℚ) ^ 2 - 1) * ((q : ℚ) - 1)) +
          (q : ℚ) ^ 7 / (6 * (q : ℚ) ^ m * ((q : ℚ) - 1) ^ 4)) := by
    rcases eq_or_lt_of_le hq with rfl | hq5
    · rcases eq_or_lt_of_le hm with rfl | hm6
      · norm_num
      · exact margin_pos_four_ge_six hm6
    · exact margin_pos_ge_five hq5 hm
  linarith

end PaperLib.Projectivization
