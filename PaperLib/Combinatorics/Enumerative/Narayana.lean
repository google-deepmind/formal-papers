module

public import PaperLib.Analysis.OrthogonalPolynomials.Jacobi
public import TauCeti.Combinatorics.NoncrossingPartition.Narayana

import PaperLib.Analysis.OrthogonalPolynomials.JacobiZeros

/-!
# Narayana Numbers, Symmetric Jacobi Turán Inequalities, and Modified Narayana Polynomials

Develops the combinatorial and polynomial theory of Narayana numbers `PaperLib.Nat.narayanaNumber`,
Narayana polynomials `PaperLib.Polynomial.narayanaPoly`, modified Narayana polynomials
`PaperLib.Polynomial.modNarayanaPoly`, Narayana difference polynomials
`PaperLib.Polynomial.narayanaDiffPoly`, normalized symmetric Jacobi polynomials
`PaperLib.Polynomial.normSymmJacobiPoly` (`-1 < α`) built directly on `Polynomial.jacobiPoly`, and
weighted interlacing combinations `PaperLib.Polynomial.narayanaWeightedCombo`.

## Main definitions

* `PaperLib.Nat.narayanaNumber`: the Narayana number `N(n, k)`.
* `PaperLib.Polynomial.normSymmJacobiPoly`: normalized symmetric Jacobi polynomial `R_n^{(α, α)}`.
* `PaperLib.Polynomial.narayanaPoly`, `PaperLib.Polynomial.modNarayanaPoly`,
  `PaperLib.Polynomial.narayanaDiffPoly`: Narayana, modified Narayana, and Narayana difference
  polynomials over `ℝ`.
* `PaperLib.Polynomial.narayanaWeightedCombo`, `PaperLib.Polynomial.narayanaInterlacingA`,
  `PaperLib.Polynomial.narayanaInterlacingB`, `PaperLib.Polynomial.narayanaInterlacingDelta`:
  weighted combinations of consecutive modified Narayana polynomials and their Liu–Wang interlacing
  coefficients and discriminant.

## Main results

* `PaperLib.Nat.narayanaNumber_eq_card_noncrossingPartition`, `PaperLib.Nat.mul_narayanaNumber`,
  `PaperLib.Nat.narayanaNumber_pos`, `PaperLib.Nat.narayanaNumber_symm`,
  `PaperLib.Nat.mul_narayanaNumber_succ`, `PaperLib.Nat.narayanaNumber_le_succ`,
  `PaperLib.Nat.add_two_mul_narayanaNumber_succ_succ`,
  `PaperLib.Nat.narayanaNumber_succ_succ_eq_choose_sq_sub`: combinatorial bijection with
  noncrossing partitions, division-free characterization, positivity, symmetry, and recurrences.
* `PaperLib.Polynomial.normSymmJacobiPoly_three_term_recurrence`,
  `PaperLib.Polynomial.normSymmJacobiPoly_turan_nonneg`,
  `PaperLib.Polynomial.normSymmJacobiPoly_turan_pos`: three-term recurrence and Szász–Gasper
  Turán inequalities for normalized symmetric Jacobi polynomials (`-1 < α`).
* `PaperLib.Polynomial.X_mul_modNarayanaPoly`, `PaperLib.Polynomial.X_mul_narayanaDiffPoly`,
  `PaperLib.Polynomial.coeff_narayanaDiffPoly_pos`, `PaperLib.Polynomial.natDegree_modNarayanaPoly`,
  `PaperLib.Polynomial.natDegree_narayanaDiffPoly`: coefficient formulas, positivity, degrees,
  and algebraic relations for Narayana and difference polynomials.
* `PaperLib.Polynomial.eval_modNarayanaPoly_eq_pow_mul_eval_normSymmJacobiPoly`,
  `PaperLib.Polynomial.modNarayanaPoly_three_term_recurrence`,
  `PaperLib.Polynomial.modNarayanaPoly_turan_nonneg`,
  `PaperLib.Polynomial.modNarayanaPoly_turan_pos`,
  `PaperLib.Polynomial.eval_modNarayanaPoly_ne_zero_or_succ_ne_zero`: Jacobi specialization,
  three-term recurrence, Turán inequalities on `(-∞, 0]`, and non-common-zero property.
* `PaperLib.Polynomial.natDegree_narayanaWeightedCombo`,
  `PaperLib.Polynomial.root_nonpos_of_eval_narayanaWeightedCombo_eq_zero`,
  `PaperLib.Polynomial.narayanaWeightedCombo_succ_eq`,
  `PaperLib.Polynomial.eval_narayanaInterlacingDelta_nonneg_of_eval_eq_zero`: degree, nonpositive
  real roots, and discriminant nonnegativity for weighted Narayana combinations.

## References

* G. Kreweras, *Sur les partitions non croisées d'un cycle*, Discrete Mathematics **1** (1972),
  no. 4, 333–350. DOI: `10.1016/0012-365x(72)90041-6`.
* R. P. Stanley and S. Fomin, *Enumerative Combinatorics*, Vol. 2, Cambridge University Press,
  Cambridge, 1999. DOI: `10.1017/cbo9780511609589`.
* P. Brändén, *Actions on permutations and unimodality of descent polynomials*, European Journal of
  Combinatorics **29** (2007), no. 2, 514–531. DOI: `10.1016/j.ejc.2006.12.010`.
* T. K. Petersen, *Eulerian Numbers*, Springer, New York, 2015.
  DOI: `10.1007/978-1-4939-3091-3`.
* Evan E. Franchere, Kyle Ormsby, Angélica M Osorno, Weihang Qin, Riley Waugh, *Self-duality of
  the lattice of transfer systems via weak factorization systems*, arXiv:2102.04415 (2021)
  (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

open Finset
open scoped _root_.Nat

namespace Nat

section NarayanaNumbers

/-- The Narayana number `N(n, k) = (1 / n) * C(n, k) * C(n, k - 1)` for `1 ≤ k ≤ n`,
with `N(0, 0) = 1` and `0` otherwise. -/
@[expose] def narayanaNumber (n k : ℕ) : ℕ :=
  if n = 0 ∧ k = 0 then 1
  else if 1 ≤ k ∧ k ≤ n then n.choose k * n.choose (k - 1) / n
  else 0

/-- Definitional expansion of `PaperLib.Nat.narayanaNumber`. -/
theorem narayanaNumber_def (n k : ℕ) :
    narayanaNumber n k =
      if n = 0 ∧ k = 0 then 1
      else if 1 ≤ k ∧ k ≤ n then n.choose k * n.choose (k - 1) / n
      else 0 :=
  rfl

@[simp]
theorem narayanaNumber_zero_zero : narayanaNumber 0 0 = 1 := rfl

/-- `PaperLib.Nat.narayanaNumber n k = 0` whenever `n < k`. -/
theorem narayanaNumber_eq_zero_of_lt {n k : ℕ} (h : n < k) : narayanaNumber n k = 0 := by
  rw [narayanaNumber_def]
  have h1 : ¬ (n = 0 ∧ k = 0) := by omega
  have h2 : ¬ (1 ≤ k ∧ k ≤ n) := by omega
  simp [h1, h2]

@[simp]
theorem narayanaNumber_eq_zero_of_zero {n : ℕ} (hn : n ≠ 0) : narayanaNumber n 0 = 0 := by
  rw [narayanaNumber_def]; simp [hn]

/-- Combinatorial bridge: the Narayana number `N(#s, k)` equals the number of noncrossing
partitions of a linearly ordered finite set `s` having exactly `k` parts. -/
theorem narayanaNumber_eq_card_noncrossingPartition {α : Type*} [LinearOrder α]
    (s : Finset α) (k : ℕ) :
    narayanaNumber s.card k =
      (Finset.univ.filter
        fun P : TauCeti.NoncrossingPartition s ↦ P.val.parts.card = k).card := by
  cases k with
  | zero =>
    rw [TauCeti.NoncrossingPartition.card_filter_card_parts_eq_zero, narayanaNumber_def]
    split_ifs <;> omega
  | succ j =>
    rw [TauCeti.NoncrossingPartition.card_parts_eq_div, narayanaNumber_def,
      ite_eq_right (by omega : ¬ (s.card = 0 ∧ j + 1 = 0))]
    split_ifs with h
    · simp
    · rw [_root_.Nat.choose_eq_zero_of_lt (by omega : s.card < j + 1), zero_mul,
        _root_.Nat.zero_div]

/-- Division-free characterization `n * N(n, k) = C(n, k) * C(n, k - 1)` for `1 ≤ k`. -/
theorem mul_narayanaNumber {n k : ℕ} (hk : 1 ≤ k) :
    n * narayanaNumber n k = n.choose k * n.choose (k - 1) := by
  obtain ⟨j, rfl⟩ := _root_.Nat.exists_eq_add_of_le' hk
  have hbr :=
    narayanaNumber_eq_card_noncrossingPartition (Finset.univ : Finset (Fin n)) (j + 1)
  rw [Finset.card_univ, Fintype.card_fin] at hbr
  rw [hbr, _root_.Nat.add_sub_cancel]
  exact TauCeti.NoncrossingPartition.card_fin_mul_card_parts_eq n j

/-- Positivity `0 < N(n, k)` for `1 ≤ k ≤ n`. -/
theorem narayanaNumber_pos {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    0 < narayanaNumber n k := by
  have hmul : 0 < n * narayanaNumber n k := by
    rw [mul_narayanaNumber hk1]
    exact _root_.Nat.mul_pos (_root_.Nat.choose_pos hkn) (_root_.Nat.choose_pos (by omega))
  exact _root_.Nat.pos_of_mul_pos_left hmul

@[simp]
theorem narayanaNumber_one {n : ℕ} (hn : 1 ≤ n) : narayanaNumber n 1 = 1 := by
  have h := mul_narayanaNumber (n := n) (k := 1) le_rfl
  simp only [_root_.Nat.choose_one_right, _root_.Nat.sub_self,
    _root_.Nat.choose_zero_right, mul_one] at h
  exact _root_.Nat.eq_of_mul_eq_mul_left (by omega : 0 < n) (by simpa using h)

@[simp]
theorem narayanaNumber_self {n : ℕ} (hn : 1 ≤ n) : narayanaNumber n n = 1 := by
  have h := mul_narayanaNumber (n := n) (k := n) hn
  have hch : n.choose (n - 1) = n := by
    rw [← _root_.Nat.choose_symm (by omega), show n - (n - 1) = 1 by omega,
      _root_.Nat.choose_one_right]
  rw [_root_.Nat.choose_self, one_mul, hch] at h
  exact _root_.Nat.eq_of_mul_eq_mul_left (by omega : 0 < n) (by simpa using h)

/-- Symmetry `N(n, n + 1 - k) = N(n, k)` for `1 ≤ k ≤ n`. -/
theorem narayanaNumber_symm {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    narayanaNumber n (n + 1 - k) = narayanaNumber n k := by
  apply _root_.Nat.eq_of_mul_eq_mul_left (by omega : 0 < n)
  rw [mul_narayanaNumber (by omega : 1 ≤ n + 1 - k), mul_narayanaNumber hk1]
  have h1 : n.choose (n + 1 - k) = n.choose (k - 1) := by
    rw [← _root_.Nat.choose_symm (by omega : k - 1 ≤ n)]; congr 1; omega
  have h2 : n.choose (n + 1 - k - 1) = n.choose k := by
    rw [← _root_.Nat.choose_symm hkn]; congr 1; omega
  rw [h1, h2, mul_comm]

/-- Shifted binomial identity `(k + 1) * N(n + 1, k + 1) = C(n, k) * C(n + 1, k)`. -/
theorem mul_narayanaNumber_succ (n k : ℕ) :
    (k + 1) * narayanaNumber (n + 1) (k + 1) = n.choose k * (n + 1).choose k := by
  apply _root_.Nat.eq_of_mul_eq_mul_left (_root_.Nat.succ_pos n)
  have hmul := mul_narayanaNumber (n := n + 1) (k := k + 1) (_root_.Nat.succ_pos k)
  rw [_root_.Nat.add_sub_cancel] at hmul
  have habs := _root_.Nat.add_one_mul_choose_eq n k
  calc (n + 1) * ((k + 1) * narayanaNumber (n + 1) (k + 1))
      = (k + 1) * ((n + 1) * narayanaNumber (n + 1) (k + 1)) := by ring
    _ = ((n + 1).choose (k + 1) * (k + 1)) * (n + 1).choose k := by rw [hmul]; ring
    _ = ((n + 1) * n.choose k) * (n + 1).choose k := by rw [← habs]
    _ = (n + 1) * (n.choose k * (n + 1).choose k) := by ring

/-- Monotonicity in the first argument: `N(n, k) ≤ N(n + 1, k)` for `1 ≤ k`. -/
theorem narayanaNumber_le_succ (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    narayanaNumber n k ≤ narayanaNumber (n + 1) k := by
  obtain ⟨j, rfl⟩ := _root_.Nat.exists_eq_add_of_le' hk
  cases n with
  | zero => exact _root_.Nat.zero_le _
  | succ m =>
    refine _root_.Nat.le_of_mul_le_mul_left ?_ (_root_.Nat.succ_pos j)
    rw [mul_narayanaNumber_succ, mul_narayanaNumber_succ]
    exact _root_.Nat.mul_le_mul (_root_.Nat.choose_le_succ m j)
      (_root_.Nat.choose_le_succ (m + 1) j)

/-- Absorption recurrence connecting consecutive rows of Narayana numbers, used to establish
coefficient nonnegativity of Narayana difference polynomials. -/
theorem add_two_mul_narayanaNumber_succ_succ (m k : ℕ) :
    (k + 2) * narayanaNumber (m + 2) (k + 2) =
      (k + 2) * narayanaNumber (m + 1) (k + 2) +
        (m + 1) * narayanaNumber (m + 1) (k + 1) +
        (m + 1).choose (k + 1) * m.choose k := by
  have h1 := mul_narayanaNumber_succ (m + 1) (k + 1)
  have h2 := mul_narayanaNumber_succ m (k + 1)
  have h3 := mul_narayanaNumber (n := m + 1) (k := k + 1) (_root_.Nat.succ_pos k)
  rw [_root_.Nat.add_sub_cancel] at h3
  rw [h1, h2, h3, _root_.Nat.choose_succ_succ (m + 1) k, _root_.Nat.choose_succ_succ m k]
  ring

/-- Ballot-type difference-of-products formula
`N(n + 1, k + 1) = C(n, k) ^ 2 - C(n, k + 1) * C(n, k - 1)` (with `C(n, -1) = 0`). -/
theorem narayanaNumber_succ_succ_eq_choose_sq_sub (n k : ℕ) :
    narayanaNumber (n + 1) (k + 1) =
      n.choose k ^ 2 - n.choose (k + 1) * (if k = 0 then 0 else n.choose (k - 1)) := by
  cases k with
  | zero => simp [narayanaNumber_one (_root_.Nat.succ_pos n)]
  | succ j =>
    simp only [_root_.Nat.succ_ne_zero, ↓reduceIte, _root_.Nat.add_sub_cancel]
    have hmul : (j + 2) * narayanaNumber (n + 1) (j + 2) +
        (j + 2) * (n.choose (j + 2) * n.choose j) = (j + 2) * n.choose (j + 1) ^ 2 := by
      rw [mul_narayanaNumber_succ, _root_.Nat.choose_succ_succ n j]
      have hz : ((j + 2 : ℕ) : ℤ) * (n.choose (j + 2) : ℤ) * (n.choose j : ℤ) +
          ((n.choose (j + 1) : ℤ) * ((n.choose j : ℤ) + (n.choose (j + 1) : ℤ))) =
          ((j + 2 : ℕ) : ℤ) * (n.choose (j + 1) : ℤ) ^ 2 := by
        rcases le_or_gt (j + 1) n with hjn | hjn
        · have h1 : (n.choose (j + 2) : ℤ) * ((j + 2 : ℕ) : ℤ) =
              (n.choose (j + 1) : ℤ) * ((n : ℤ) - (j + 1 : ℕ)) := by
            have := congrArg (_root_.Nat.cast (R := ℤ))
              (_root_.Nat.choose_succ_right_eq n (j + 1))
            rw [_root_.Nat.cast_mul, _root_.Nat.cast_mul, _root_.Nat.cast_sub hjn] at this
            simpa [add_assoc] using this
          have h2 : (n.choose (j + 1) : ℤ) * ((j + 1 : ℕ) : ℤ) =
              (n.choose j : ℤ) * ((n : ℤ) - (j : ℕ)) := by
            have := congrArg (_root_.Nat.cast (R := ℤ))
              (_root_.Nat.choose_succ_right_eq n j)
            simpa [_root_.Nat.cast_sub (by omega : j ≤ n)] using this
          push_cast at h1 h2 ⊢
          linear_combination (n.choose j : ℤ) * h1 - (n.choose (j + 1) : ℤ) * h2
        · rw [_root_.Nat.choose_eq_zero_of_lt hjn,
            _root_.Nat.choose_eq_zero_of_lt (by omega)]; simp
      have hnat : (j + 2) * n.choose (j + 2) * n.choose j +
          n.choose (j + 1) * (n.choose j + n.choose (j + 1)) =
          (j + 2) * n.choose (j + 1) ^ 2 := by exact_mod_cast hz
      linarith
    have hadd : narayanaNumber (n + 1) (j + 2) + n.choose (j + 2) * n.choose j =
        n.choose (j + 1) ^ 2 :=
      _root_.Nat.eq_of_mul_eq_mul_left (_root_.Nat.succ_pos (j + 1)) (by linarith)
    exact _root_.Nat.eq_sub_of_add_eq hadd

end NarayanaNumbers

end Nat

namespace Polynomial

open _root_.Polynomial

noncomputable section

section SymmJacobiTuran

private lemma ring_choose_succ_mul_eq (x : ℝ) (k : ℕ) :
    ((k : ℝ) + 1) * Ring.choose x (k + 1) = (x - k) * Ring.choose x k := by
  have h := Ring.choose_smul_choose x (_root_.Nat.le_succ k)
  rw [_root_.Nat.choose_succ_self_right, nsmul_eq_mul, show k.succ - k = 1 by omega,
    Ring.choose_one_right] at h
  push_cast at h ⊢; linarith

private lemma ring_choose_add_one_succ (x : ℝ) (k : ℕ) :
    ((k : ℝ) + 1) * Ring.choose (x + 1) (k + 1) = (x + 1) * Ring.choose x k := by
  have h := Ring.choose_smul_choose (x + 1) (_root_.Nat.succ_pos k)
  rw [_root_.Nat.choose_one_right, nsmul_eq_mul, Ring.choose_one_right, _root_.Nat.cast_one,
    add_sub_cancel_right, show k.succ - _root_.Nat.succ 0 = k by omega] at h
  push_cast at h ⊢; linarith

private lemma ring_choose_add_one_eq (x : ℝ) (k : ℕ) :
    (x + 1 - k) * Ring.choose (x + 1) k = (x + 1) * Ring.choose x k := by
  rw [← ring_choose_succ_mul_eq (x + 1) k, ring_choose_add_one_succ]

private lemma ring_choose_sub_one_eq (x : ℝ) (k : ℕ) :
    x * Ring.choose (x - 1) k = (x - k) * Ring.choose x k := by
  have h := ring_choose_add_one_eq (x - 1) k
  rw [sub_add_cancel] at h; linarith

private lemma ring_choose_add_pos {α : ℝ} (hα : -1 < α) (n : ℕ) :
    0 < Ring.choose (α + n) n := by
  simpa [eval_one_jacobiPoly] using eval_one_jacobiPoly_pos hα α n

private lemma ring_choose_add_sub_mul_choose (α : ℝ) {n j : ℕ} (hjn : j ≤ n) :
    Ring.choose (α + n) (n - j) * Ring.choose (α + j) j =
      (n.choose j : ℝ) * Ring.choose (α + n) n := by
  have h := Ring.choose_smul_choose (α + n) (show n - j ≤ n by omega)
  rw [_root_.Nat.choose_symm hjn, nsmul_eq_mul, _root_.Nat.sub_sub_self hjn,
    show α + (n : ℝ) - ((n - j : ℕ) : ℝ) = α + j by
      rw [_root_.Nat.cast_sub hjn]; ring] at h
  linarith

/-- Normalized symmetric Jacobi polynomial
`R_n^{(α, α)}(X) = P_n^{(α, α)}(X) / P_n^{(α, α)}(1) = C (Ring.choose (α + n) n)⁻¹ * P_n^{(α, α)}`,
satisfying `R_n^{(α, α)}(1) = 1` for `-1 < α`. -/
@[expose] def normSymmJacobiPoly (α : ℝ) (n : ℕ) : ℝ[X] :=
  C ((Ring.choose (α + n) n)⁻¹) * jacobiPoly ℝ α α n

/-- Definitional expansion of `PaperLib.Polynomial.normSymmJacobiPoly`. -/
theorem normSymmJacobiPoly_def (α : ℝ) (n : ℕ) :
    normSymmJacobiPoly α n = C ((Ring.choose (α + n) n)⁻¹) * jacobiPoly ℝ α α n :=
  rfl

@[simp]
theorem normSymmJacobiPoly_zero (α : ℝ) : normSymmJacobiPoly α 0 = 1 := by
  simp [normSymmJacobiPoly_def]

@[simp]
theorem normSymmJacobiPoly_one {α : ℝ} (hα : α + 1 ≠ 0) : normSymmJacobiPoly α 1 = X := by
  rw [normSymmJacobiPoly_def, jacobiPoly_one]
  simp only [_root_.Nat.cast_one, Ring.choose_one_right, sub_self, zero_div, map_zero, add_zero,
    ← mul_assoc, ← map_mul]
  have h : (α + 1)⁻¹ * ((α + α + 2) / 2) = 1 := by field_simp [hα]; ring
  rw [h, map_one, one_mul]

@[simp]
theorem eval_one_normSymmJacobiPoly {α : ℝ} (hα : -1 < α) (n : ℕ) :
    (normSymmJacobiPoly α n).eval 1 = 1 := by
  rw [normSymmJacobiPoly_def, eval_mul, eval_C, eval_one_jacobiPoly,
    inv_mul_cancel₀ (ring_choose_add_pos hα n).ne']

private lemma normSymmJacobiPoly_eq_sum_sub_one {α : ℝ} (hα : -1 < α) (n : ℕ) :
    normSymmJacobiPoly α n = ∑ j ∈ range (n + 1),
      C ((n.choose j : ℝ) * Ring.choose ((n : ℝ) + 2 * α + j) j / Ring.choose (α + j) j) *
        (C (2 : ℝ)⁻¹ * (X - 1)) ^ j := by
  rw [normSymmJacobiPoly_def, jacobiPoly_eq_sum_sub_one, mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := _root_.Nat.lt_succ_iff.mp (mem_range.mp hj)
  rw [← mul_assoc, ← map_mul]
  congr 2
  have hn_pos : Ring.choose (α + n) n ≠ 0 := (ring_choose_add_pos hα n).ne'
  have hj_pos : Ring.choose (α + j) j ≠ 0 := (ring_choose_add_pos hα j).ne'
  have hch := ring_choose_add_sub_mul_choose α hjn
  have harg : (n : ℝ) + α + α + j = (n : ℝ) + 2 * α + j := by ring
  rw [harg]
  set M := Ring.choose ((n : ℝ) + 2 * α + j) j
  field_simp [hn_pos, hj_pos]
  linear_combination M * hch

private lemma symm_jacobi_coeff_step {α : ℝ} (hα : -1 < α) {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    let c : ℕ → ℕ → ℝ := fun m j ↦
      Ring.choose (m : ℝ) j * Ring.choose ((m : ℝ) + 2 * α + j) j / Ring.choose (α + j) j
    ((n : ℝ) + 2 * α + 1) * c (n + 1) (k + 1) + (n : ℝ) * c (n - 1) (k + 1) =
      (2 * (n : ℝ) + 2 * α + 1) * (c n (k + 1) + 2 * c n k) := by
  intro c
  set K : ℝ := (k : ℝ) + 1
  set s : ℝ := (n : ℝ) + 2 * α + k
  set D : ℝ := Ring.choose (α + (k + 1 : ℕ)) (k + 1)
  set D0 : ℝ := Ring.choose (α + k) k
  set a0 : ℝ := Ring.choose (n : ℝ) k
  set b0 : ℝ := Ring.choose s k
  set a1 : ℝ := Ring.choose ((n + 1 : ℕ) : ℝ) (k + 1)
  set a2 : ℝ := Ring.choose (n : ℝ) (k + 1)
  set a3 : ℝ := Ring.choose ((n - 1 : ℕ) : ℝ) (k + 1)
  set b1 : ℝ := Ring.choose (((n + 1 : ℕ) : ℝ) + 2 * α + (k + 1 : ℕ)) (k + 1)
  set b2 : ℝ := Ring.choose ((n : ℝ) + 2 * α + (k + 1 : ℕ)) (k + 1)
  set b3 : ℝ := Ring.choose (((n - 1 : ℕ) : ℝ) + 2 * α + (k + 1 : ℕ)) (k + 1)
  have hK : K ≠ 0 := by positivity
  have hD : D ≠ 0 := (ring_choose_add_pos hα (k + 1)).ne'
  have hD0 : D0 ≠ 0 := (ring_choose_add_pos hα k).ne'
  have hDstep : K * D = (α + k + 1) * D0 := by
    have h := ring_choose_add_one_succ (α + k) k
    rwa [show Ring.choose (α + (k : ℝ) + 1) (k + 1) = D by
      simp only [D]; congr 1; push_cast; ring] at h
  have ha1 : K * a1 = ((n : ℝ) + 1) * a0 := by
    simpa [K, a1, a0, _root_.Nat.cast_add, _root_.Nat.cast_one] using
      ring_choose_add_one_succ (n : ℝ) k
  have ha2 : K * a2 = ((n : ℝ) - k) * a0 := ring_choose_succ_mul_eq (n : ℝ) k
  have ha3 : (n : ℝ) * (K * a3) = ((n : ℝ) - k - 1) * ((n : ℝ) - k) * a0 := by
    have h1 := ring_choose_sub_one_eq (n : ℝ) (k + 1)
    rw [show a3 = Ring.choose ((n : ℝ) - 1) (k + 1) by
      simp only [a3, _root_.Nat.cast_sub hn, _root_.Nat.cast_one]]
    have h2 : (n : ℝ) * (K * Ring.choose ((n : ℝ) - 1) (k + 1)) =
        ((n : ℝ) - ((k + 1 : ℕ) : ℝ)) * (K * a2) := by linear_combination K * h1
    rw [h2, ha2]; push_cast; ring
  have hb3 : K * b3 = (s - k) * b0 := by
    rw [show b3 = Ring.choose s (k + 1) by
      simp only [b3, s, _root_.Nat.cast_sub hn]; congr 1; push_cast; ring]
    exact ring_choose_succ_mul_eq s k
  have hb2 : K * b2 = (s + 1) * b0 := by
    rw [show b2 = Ring.choose (s + 1) (k + 1) by simp only [b2, s]; congr 1; push_cast; ring]
    exact ring_choose_add_one_succ s k
  have hb1 : ((n : ℝ) + 2 * α + 1) * (K * b1) = (s + 2) * (s + 1) * b0 := by
    rw [show b1 = Ring.choose ((s + 1) + 1) (k + 1) by
        simp only [b1, s]; congr 1; push_cast; ring,
      ring_choose_add_one_succ (s + 1) k]
    have h2 := ring_choose_add_one_eq s k
    rw [show s + 1 - k = (n : ℝ) + 2 * α + 1 by simp only [s]; ring] at h2
    linear_combination (s + 2) * h2
  change ((n : ℝ) + 2 * α + 1) * (a1 * b1 / D) + (n : ℝ) * (a3 * b3 / D) =
    (2 * (n : ℝ) + 2 * α + 1) * (a2 * b2 / D + 2 * (a0 * b0 / D0))
  field_simp [hD, hD0]
  refine mul_left_cancel₀ (pow_ne_zero 2 hK) ?_
  have hpoly :
      D0 * (((n : ℝ) + 1) * (s + 2) * (s + 1) + ((n : ℝ) - k - 1) * ((n : ℝ) - k) * (s - k)) *
        a0 * b0 =
      D0 * ((2 * (n : ℝ) + 2 * α + 1) * (((n : ℝ) - k) * (s + 1) + 2 * (α + k + 1) * K)) *
        a0 * b0 := by simp only [K, s]; ring
  linear_combination D0 * (K * a1) * hb1 + D0 * (s + 2) * (s + 1) * b0 * ha1 +
    D0 * (K * b3) * ha3 + D0 * ((n : ℝ) - k - 1) * ((n : ℝ) - k) * a0 * hb3 -
    (2 * (n : ℝ) + 2 * α + 1) * D0 * (K * b2) * ha2 -
    (2 * (n : ℝ) + 2 * α + 1) * D0 * ((n : ℝ) - k) * a0 * hb2 -
    (2 * (n : ℝ) + 2 * α + 1) * 2 * K * a0 * b0 * hDstep + hpoly

/-- Three-term recurrence for normalized symmetric Jacobi polynomials `R_n^{(α, α)}` (`-1 < α`):
`(n + 2α + 1) R_{n+1}(X) = (2n + 2α + 1) X R_n(X) - n R_{n-1}(X)` for all `n ≥ 1`. -/
theorem normSymmJacobiPoly_three_term_recurrence {α : ℝ} (hα : -1 < α) {n : ℕ} (hn : 1 ≤ n) :
    C ((n : ℝ) + 2 * α + 1) * normSymmJacobiPoly α (n + 1) =
      C (2 * (n : ℝ) + 2 * α + 1) * X * normSymmJacobiPoly α n -
        C (n : ℝ) * normSymmJacobiPoly α (n - 1) := by
  let A : ℝ[X] := C (2 : ℝ)⁻¹ * (X - 1)
  let c : ℕ → ℕ → ℝ := fun m j ↦
    Ring.choose (m : ℝ) j * Ring.choose ((m : ℝ) + 2 * α + j) j / Ring.choose (α + j) j
  have hR : ∀ m : ℕ, m ≤ n + 1 →
      normSymmJacobiPoly α m = ∑ j ∈ range (n + 2), C (c m j) * A ^ j := by
    intro m hm
    rw [normSymmJacobiPoly_eq_sum_sub_one hα m]
    have hcongr : (∑ j ∈ range (m + 1), C ((m.choose j : ℝ) *
        Ring.choose ((m : ℝ) + 2 * α + j) j / Ring.choose (α + j) j) * A ^ j) =
        ∑ j ∈ range (m + 1), C (c m j) * A ^ j :=
      sum_congr rfl fun j _ ↦ by simp [c, Ring.choose_natCast]
    change (∑ j ∈ range (m + 1), C ((m.choose j : ℝ) *
        Ring.choose ((m : ℝ) + 2 * α + j) j / Ring.choose (α + j) j) * A ^ j) = _
    rw [hcongr]
    refine sum_subset (range_mono (by omega)) fun j _ hjm ↦ ?_
    have hmj : m < j := by rw [mem_range] at hjm; omega
    have hcz : c m j = 0 := by
      simp [c, Ring.choose_natCast, _root_.Nat.choose_eq_zero_of_lt hmj]
    rw [hcz, map_zero, zero_mul]
  have hX : X = 1 + C (2 : ℝ) * A := by
    have h2 : (C (2 : ℝ) * C (2 : ℝ)⁻¹ : ℝ[X]) = 1 := by
      rw [← map_mul, mul_inv_cancel₀ two_ne_zero, map_one]
    calc X = 1 + (C (2 : ℝ) * C (2 : ℝ)⁻¹) * (X - 1) := by rw [h2, one_mul]; ring
      _ = 1 + C (2 : ℝ) * A := by simp only [A]; ring
  have hAR : A * normSymmJacobiPoly α n =
      ∑ j ∈ range (n + 2), C (if j = 0 then 0 else c n (j - 1)) * A ^ j := by
    rw [normSymmJacobiPoly_eq_sum_sub_one hα n, mul_sum]
    conv_rhs => rw [sum_range_succ']
    simp only [↓reduceIte, map_zero, zero_mul, add_zero, _root_.Nat.succ_ne_zero,
      _root_.Nat.add_sub_cancel]
    refine sum_congr rfl fun j _ ↦ by simp only [c, A, Ring.choose_natCast, pow_succ]; ring
  suffices hsum :
      C ((n : ℝ) + 2 * α + 1) * normSymmJacobiPoly α (n + 1) +
        C (n : ℝ) * normSymmJacobiPoly α (n - 1) =
      C (2 * (n : ℝ) + 2 * α + 1) * X * normSymmJacobiPoly α n by
    linear_combination hsum
  rw [hX, show C (2 * (n : ℝ) + 2 * α + 1) * (1 + C 2 * A) * normSymmJacobiPoly α n =
      C (2 * (n : ℝ) + 2 * α + 1) * normSymmJacobiPoly α n +
        C (2 * (n : ℝ) + 2 * α + 1) * C 2 * (A * normSymmJacobiPoly α n) by ring,
    hAR, hR (n + 1) le_rfl, hR (n - 1) (by omega), hR n (_root_.Nat.le_succ n),
    mul_sum, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  have hc : ((n : ℝ) + 2 * α + 1) * c (n + 1) j + (n : ℝ) * c (n - 1) j =
      (2 * (n : ℝ) + 2 * α + 1) * (c n j + 2 * if j = 0 then 0 else c n (j - 1)) := by
    cases j with
    | zero =>
      simp only [c, _root_.Nat.cast_zero, add_zero, Ring.choose_zero_right, mul_one, div_one,
        ↓reduceIte, mul_zero]; ring
    | succ k =>
      simpa [c] using symm_jacobi_coeff_step hα hn k
  have hpoly : C (((n : ℝ) + 2 * α + 1) * c (n + 1) j + (n : ℝ) * c (n - 1) j) =
      C ((2 * (n : ℝ) + 2 * α + 1) * (c n j + 2 * if j = 0 then 0 else c n (j - 1))) :=
    congrArg C hc
  calc C ((n : ℝ) + 2 * α + 1) * (C (c (n + 1) j) * A ^ j) +
        C (n : ℝ) * (C (c (n - 1) j) * A ^ j)
      = C (((n : ℝ) + 2 * α + 1) * c (n + 1) j + (n : ℝ) * c (n - 1) j) * A ^ j := by
        simp only [map_add, map_mul]; ring
    _ = C ((2 * (n : ℝ) + 2 * α + 1) *
          (c n j + 2 * if j = 0 then 0 else c n (j - 1))) * A ^ j := by
        rw [hpoly]
    _ = C (2 * (n : ℝ) + 2 * α + 1) * (C (c n j) * A ^ j) +
        C (2 * (n : ℝ) + 2 * α + 1) * C 2 *
          (C (if j = 0 then 0 else c n (j - 1)) * A ^ j) := by
        simp only [map_mul, map_add]; ring

private lemma normSymmJacobiPoly_turan_base {α x : ℝ} (hα : -1 < α) :
    (2 * α + 2) * ((normSymmJacobiPoly α 1).eval x ^ 2 -
      (normSymmJacobiPoly α 0).eval x * (normSymmJacobiPoly α 2).eval x) = 1 - x ^ 2 := by
  have hrec := congrArg (eval x) (normSymmJacobiPoly_three_term_recurrence hα (n := 1) le_rfl)
  simp only [_root_.Nat.cast_one, _root_.Nat.sub_self, normSymmJacobiPoly_zero,
    normSymmJacobiPoly_one (by linarith : α + 1 ≠ 0), eval_sub, eval_mul, eval_C, eval_X,
    eval_one] at hrec ⊢
  linear_combination -hrec

private lemma normSymmJacobiPoly_turan_step {α x : ℝ} (hα : -1 < α) {m : ℕ} (hm : 1 ≤ m) :
    ((m : ℝ) + 2 * α + 2) *
        ((normSymmJacobiPoly α (m + 1)).eval x ^ 2 -
          (normSymmJacobiPoly α m).eval x * (normSymmJacobiPoly α (m + 2)).eval x) -
      (m : ℝ) *
        ((normSymmJacobiPoly α m).eval x ^ 2 -
          (normSymmJacobiPoly α (m - 1)).eval x * (normSymmJacobiPoly α (m + 1)).eval x) =
      ((normSymmJacobiPoly α (m + 1)).eval x - x * (normSymmJacobiPoly α m).eval x) ^ 2 +
        (1 - x ^ 2) * (normSymmJacobiPoly α m).eval x ^ 2 := by
  have h1 := congrArg (eval x)
    (normSymmJacobiPoly_three_term_recurrence hα (n := m + 1) (by omega))
  have h2 := congrArg (eval x) (normSymmJacobiPoly_three_term_recurrence hα (n := m) hm)
  simp only [_root_.Nat.add_sub_cancel, _root_.Nat.cast_add, _root_.Nat.cast_one,
    eval_sub, eval_mul, eval_C, eval_X] at h1 h2
  linear_combination -(normSymmJacobiPoly α m).eval x * h1 +
    (normSymmJacobiPoly α (m + 1)).eval x * h2

/-- **Szász–Gasper Turán inequality** for normalized symmetric Jacobi polynomials (`-1 < α`):
`R_n^{(α, α)}(x)^2 - R_{n-1}^{(α, α)}(x) R_{n+1}^{(α, α)}(x) ≥ 0` for all `n ≥ 1` and
`x ∈ [-1, 1]`. -/
theorem normSymmJacobiPoly_turan_nonneg {α x : ℝ} (hα : -1 < α) {n : ℕ} (hn : 1 ≤ n)
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    0 ≤ (normSymmJacobiPoly α n).eval x ^ 2 -
      (normSymmJacobiPoly α (n - 1)).eval x * (normSymmJacobiPoly α (n + 1)).eval x := by
  have hx2 : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  induction n, hn using _root_.Nat.le_induction with
  | base =>
    have hbase := normSymmJacobiPoly_turan_base (x := x) hα
    nlinarith
  | succ m hm ih =>
    have hstep := normSymmJacobiPoly_turan_step (x := x) hα hm
    have _hpos : 0 < (m : ℝ) + 2 * α + 2 := by linarith [_root_.Nat.cast_nonneg (α := ℝ) m]
    have _hm_nonneg : (0 : ℝ) ≤ m := _root_.Nat.cast_nonneg m
    have _hsq1 : 0 ≤ ((normSymmJacobiPoly α (m + 1)).eval x -
        x * (normSymmJacobiPoly α m).eval x) ^ 2 := sq_nonneg _
    have hsq2 : 0 ≤ (1 - x ^ 2) * (normSymmJacobiPoly α m).eval x ^ 2 :=
      mul_nonneg hx2 (sq_nonneg _)
    simp only [_root_.Nat.add_sub_cancel] at hstep ⊢
    nlinarith

/-- **Strict Szász–Gasper Turán inequality** for normalized symmetric Jacobi polynomials
(`-1 < α`): `R_n^{(α, α)}(x)^2 - R_{n-1}^{(α, α)}(x) R_{n+1}^{(α, α)}(x) > 0` for all `n ≥ 1`
and `x ∈ (-1, 1)`. -/
theorem normSymmJacobiPoly_turan_pos {α x : ℝ} (hα : -1 < α) {n : ℕ} (hn : 1 ≤ n)
    (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    0 < (normSymmJacobiPoly α n).eval x ^ 2 -
      (normSymmJacobiPoly α (n - 1)).eval x * (normSymmJacobiPoly α (n + 1)).eval x := by
  have hx2 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  induction n, hn using _root_.Nat.le_induction with
  | base =>
    have hbase := normSymmJacobiPoly_turan_base (x := x) hα
    nlinarith
  | succ m hm ih =>
    have hstep := normSymmJacobiPoly_turan_step (x := x) hα hm
    have _hpos : 0 < (m : ℝ) + 2 * α + 2 := by linarith [_root_.Nat.cast_nonneg (α := ℝ) m]
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have _hsq1 : 0 ≤ ((normSymmJacobiPoly α (m + 1)).eval x -
        x * (normSymmJacobiPoly α m).eval x) ^ 2 := sq_nonneg _
    have hsq2 : 0 ≤ (1 - x ^ 2) * (normSymmJacobiPoly α m).eval x ^ 2 :=
      mul_nonneg hx2.le (sq_nonneg _)
    simp only [_root_.Nat.add_sub_cancel] at hstep ⊢
    nlinarith

end SymmJacobiTuran

section NarayanaPolynomials

private lemma coeff_sum_range_C_mul_X_pow (f : ℕ → ℝ) (n k : ℕ) :
    (∑ j ∈ range (n + 1), C (f j) * X ^ j).coeff k = if k ≤ n then f k else 0 := by
  rw [finsetSum_coeff]
  split_ifs with hkn
  · rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; simp [coeff_X_pow, hjk.symm]
    · intro hk'; exact absurd (mem_range.mpr (_root_.Nat.lt_succ_of_le hkn)) hk'
  · refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hkj : k ≠ j := by have := mem_range.mp hj; omega
    simp [coeff_X_pow, hkj]

/-- The `n`-th Narayana polynomial `N_n(X) = ∑_{k=0}^n N(n, k) X^k` (so `N_0 = 1` and
`N_n = ∑_{k=1}^n N(n, k) X^k` for `n ≥ 1`). -/
@[expose] def narayanaPoly (n : ℕ) : ℝ[X] :=
  ∑ k ∈ range (n + 1), C (Nat.narayanaNumber n k : ℝ) * X ^ k

/-- Definitional expansion of `PaperLib.Polynomial.narayanaPoly`. -/
theorem narayanaPoly_def (n : ℕ) :
    narayanaPoly n = ∑ k ∈ range (n + 1), C (Nat.narayanaNumber n k : ℝ) * X ^ k :=
  rfl

@[simp]
theorem narayanaPoly_zero : narayanaPoly 0 = 1 := by simp [narayanaPoly_def]

@[simp]
theorem coeff_narayanaPoly (n k : ℕ) :
    (narayanaPoly n).coeff k = (Nat.narayanaNumber n k : ℝ) := by
  rw [narayanaPoly_def, coeff_sum_range_C_mul_X_pow]
  split_ifs with hkn
  · rfl
  · rw [Nat.narayanaNumber_eq_zero_of_lt (by omega), _root_.Nat.cast_zero]

/-- For `n ≥ 1`, `N_n(X) = ∑_{k=1}^n N(n, k) X^k`. -/
theorem narayanaPoly_eq_sum_Icc {n : ℕ} (hn : 1 ≤ n) :
    narayanaPoly n = ∑ k ∈ Icc 1 n, C (Nat.narayanaNumber n k : ℝ) * X ^ k := by
  rw [narayanaPoly_def, sum_range_succ']
  simp only [Nat.narayanaNumber_eq_zero_of_zero (by omega : n ≠ 0), _root_.Nat.cast_zero,
    map_zero, zero_mul, add_zero]
  rw [show Icc 1 n = (range n).map ⟨_root_.Nat.succ, _root_.Nat.succ_injective⟩ by
    ext k; simp only [mem_Icc, mem_map, mem_range, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨hk1, hkn⟩; exact ⟨k - 1, by omega, by omega⟩
    · rintro ⟨j, hj, rfl⟩; omega]
  simp [Finset.sum_map]

/-- The `n`-th modified Narayana polynomial `P_n(X) = ∑_{k=0}^n N(n + 1, k + 1) X^k`,
with constant term `1` and `X * P_n(X) = N_{n+1}(X)`. -/
@[expose] def modNarayanaPoly (n : ℕ) : ℝ[X] :=
  ∑ k ∈ range (n + 1), C (Nat.narayanaNumber (n + 1) (k + 1) : ℝ) * X ^ k

/-- Definitional expansion of `PaperLib.Polynomial.modNarayanaPoly`. -/
theorem modNarayanaPoly_def (n : ℕ) :
    modNarayanaPoly n = ∑ k ∈ range (n + 1), C (Nat.narayanaNumber (n + 1) (k + 1) : ℝ) * X ^ k :=
  rfl

@[simp]
theorem coeff_modNarayanaPoly (n k : ℕ) :
    (modNarayanaPoly n).coeff k = (Nat.narayanaNumber (n + 1) (k + 1) : ℝ) := by
  rw [modNarayanaPoly_def, coeff_sum_range_C_mul_X_pow]
  split_ifs with hkn
  · rfl
  · rw [Nat.narayanaNumber_eq_zero_of_lt (by omega), _root_.Nat.cast_zero]

/-- Relation `X * P_n(X) = N_{n+1}(X)` for all `n : ℕ`. -/
theorem X_mul_modNarayanaPoly (n : ℕ) : X * modNarayanaPoly n = narayanaPoly (n + 1) := by
  ext k
  cases k with
  | zero => simp [Nat.narayanaNumber_eq_zero_of_zero (_root_.Nat.succ_ne_zero n)]
  | succ j => simp [coeff_X_mul]

@[simp]
theorem modNarayanaPoly_zero : modNarayanaPoly 0 = 1 := by simp [modNarayanaPoly_def]

/-- Explicit formula $P_1(X) = 1 + X$. -/
theorem modNarayanaPoly_one : modNarayanaPoly 1 = 1 + X := by
  ext k
  rcases k with _ | _ | k
  · simp [Nat.narayanaNumber_one (by omega : 1 ≤ 2)]
  · simp [coeff_one]
  · simp [Nat.narayanaNumber_eq_zero_of_lt (by omega : 2 < k + 3), coeff_one, coeff_X]

/-- Explicit formula $P_2(X) = 1 + 3 X + X^2$. -/
theorem modNarayanaPoly_two : modNarayanaPoly 2 = 1 + 3 * X + X ^ 2 := by
  ext k
  rcases k with _ | _ | _ | k
  · simp [Nat.narayanaNumber_one (by omega : 1 ≤ 3)]
  · have h32 : Nat.narayanaNumber 3 2 = 3 := by decide
    simp [h32, coeff_one]
  · simp [coeff_one, coeff_X, coeff_X_pow]
  · simp [Nat.narayanaNumber_eq_zero_of_lt (by omega : 3 < k + 4), coeff_one, coeff_X, coeff_X_pow]

/-- The constant term of `modNarayanaPoly n` is `1`. -/
theorem coeff_modNarayanaPoly_zero (n : ℕ) : (modNarayanaPoly n).coeff 0 = 1 := by
  simp [Nat.narayanaNumber_one (_root_.Nat.succ_pos n)]

/-- The degree-`n` coefficient of `modNarayanaPoly n` is `1`. -/
theorem coeff_modNarayanaPoly_self (n : ℕ) : (modNarayanaPoly n).coeff n = 1 := by simp

/-- Every coefficient of `modNarayanaPoly n` is nonnegative. -/
theorem coeff_modNarayanaPoly_nonneg (n k : ℕ) : 0 ≤ (modNarayanaPoly n).coeff k := by
  rw [coeff_modNarayanaPoly]; exact _root_.Nat.cast_nonneg _

/-- Every coefficient of `modNarayanaPoly n` of degree `k ≤ n` is strictly positive. -/
theorem coeff_modNarayanaPoly_pos {n k : ℕ} (hkn : k ≤ n) : 0 < (modNarayanaPoly n).coeff k := by
  rw [coeff_modNarayanaPoly]
  exact _root_.Nat.cast_pos.mpr
    (Nat.narayanaNumber_pos (_root_.Nat.succ_pos k) (_root_.Nat.succ_le_succ hkn))

/-- Coefficients of `modNarayanaPoly n` above degree `n` vanish. -/
theorem coeff_modNarayanaPoly_eq_zero_of_lt {n k : ℕ} (hnk : n < k) :
    (modNarayanaPoly n).coeff k = 0 := by
  rw [coeff_modNarayanaPoly, Nat.narayanaNumber_eq_zero_of_lt (by omega), _root_.Nat.cast_zero]

@[simp]
theorem natDegree_modNarayanaPoly (n : ℕ) : (modNarayanaPoly n).natDegree = n := by
  refine le_antisymm ?_
    (le_natDegree_of_ne_zero (by rw [coeff_modNarayanaPoly_self]; exact one_ne_zero))
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk; exact coeff_modNarayanaPoly_eq_zero_of_lt hk

/-- The modified Narayana polynomial `modNarayanaPoly n` is monic. -/
theorem monic_modNarayanaPoly (n : ℕ) : (modNarayanaPoly n).Monic := by
  rw [Monic, leadingCoeff, natDegree_modNarayanaPoly, coeff_modNarayanaPoly_self]

/-- The modified Narayana polynomial `modNarayanaPoly n` is nonzero. -/
theorem modNarayanaPoly_ne_zero (n : ℕ) : modNarayanaPoly n ≠ 0 :=
  (monic_modNarayanaPoly n).ne_zero

/-- Consecutive modified Narayana polynomials increase coefficientwise. -/
theorem coeff_modNarayanaPoly_sub_nonneg (n k : ℕ) :
    0 ≤ (modNarayanaPoly (n + 1) - modNarayanaPoly n).coeff k := by
  rw [coeff_sub, coeff_modNarayanaPoly, coeff_modNarayanaPoly, sub_nonneg]
  exact _root_.Nat.cast_le.mpr (Nat.narayanaNumber_le_succ (n + 1) (_root_.Nat.succ_pos k))

/-- `modNarayanaPoly n` is strictly positive on `[0, ∞)`. -/
theorem eval_modNarayanaPoly_pos_of_nonneg (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    0 < (modNarayanaPoly n).eval t := by
  rw [eval_eq_sum_range]
  refine Finset.sum_pos' (fun k _ ↦ mul_nonneg (coeff_modNarayanaPoly_nonneg n k)
    (pow_nonneg ht k)) ⟨0, mem_range.mpr (_root_.Nat.succ_pos _), by simp⟩

/-- The `n`-th Narayana difference polynomial `G_n(X)`, characterized by
`X * G_n(X) = P_{n+1}(X) - (1 + X) * P_n(X)`. -/
@[expose] def narayanaDiffPoly (n : ℕ) : ℝ[X] :=
  (modNarayanaPoly (n + 1) - (1 + X) * modNarayanaPoly n).divX

/-- Definitional expansion of `PaperLib.Polynomial.narayanaDiffPoly`. -/
theorem narayanaDiffPoly_def (n : ℕ) :
    narayanaDiffPoly n = (modNarayanaPoly (n + 1) - (1 + X) * modNarayanaPoly n).divX :=
  rfl

/-- Defining relation `X * G_n(X) = P_{n+1}(X) - (1 + X) * P_n(X)`. -/
theorem X_mul_narayanaDiffPoly (n : ℕ) :
    X * narayanaDiffPoly n = modNarayanaPoly (n + 1) - (1 + X) * modNarayanaPoly n := by
  have h := X_mul_divX_add (modNarayanaPoly (n + 1) - (1 + X) * modNarayanaPoly n)
  have h0 : (modNarayanaPoly (n + 1) - (1 + X) * modNarayanaPoly n).coeff 0 = 0 := by
    rw [coeff_sub, add_mul, one_mul, coeff_add, coeff_X_mul_zero, add_zero,
      coeff_modNarayanaPoly_zero, coeff_modNarayanaPoly_zero, sub_self]
  rw [h0, map_zero, add_zero] at h
  exact h

/-- Index-shifted relation `X * G_{n-1}(X) = P_n(X) - (1 + X) * P_{n-1}(X)` for `1 ≤ n`. -/
theorem X_mul_narayanaDiffPoly_sub_one {n : ℕ} (hn : 1 ≤ n) :
    X * narayanaDiffPoly (n - 1) = modNarayanaPoly n - (1 + X) * modNarayanaPoly (n - 1) := by
  obtain ⟨m, rfl⟩ := _root_.Nat.exists_eq_add_of_le' hn
  simpa using X_mul_narayanaDiffPoly m

@[simp]
theorem narayanaDiffPoly_zero : narayanaDiffPoly 0 = 0 := by
  apply mul_left_cancel₀ X_ne_zero
  rw [X_mul_narayanaDiffPoly, modNarayanaPoly_one, modNarayanaPoly_zero]; ring

@[simp]
theorem narayanaDiffPoly_one : narayanaDiffPoly 1 = 1 := by
  apply mul_left_cancel₀ X_ne_zero
  rw [X_mul_narayanaDiffPoly, modNarayanaPoly_two, modNarayanaPoly_one]; ring

/-- Coefficient formula for `narayanaDiffPoly n`:
`[X^k] G_n = N(n + 2, k + 2) - N(n + 1, k + 2) - N(n + 1, k + 1)`. -/
theorem coeff_narayanaDiffPoly (n k : ℕ) :
    (narayanaDiffPoly n).coeff k =
      (Nat.narayanaNumber (n + 2) (k + 2) : ℝ) - (Nat.narayanaNumber (n + 1) (k + 2) : ℝ) -
        (Nat.narayanaNumber (n + 1) (k + 1) : ℝ) := by
  rw [narayanaDiffPoly_def, coeff_divX, coeff_sub, add_mul, one_mul, coeff_add, coeff_X_mul,
    coeff_modNarayanaPoly, coeff_modNarayanaPoly, coeff_modNarayanaPoly]
  ring

/-- Coefficients of `narayanaDiffPoly n` of degree `k ≥ n` vanish. -/
theorem coeff_narayanaDiffPoly_eq_zero_of_le {n k : ℕ} (hnk : n ≤ k) :
    (narayanaDiffPoly n).coeff k = 0 := by
  rw [coeff_narayanaDiffPoly]
  rcases eq_or_lt_of_le hnk with rfl | hlt
  · rw [Nat.narayanaNumber_self (by omega : 1 ≤ n + 2),
      Nat.narayanaNumber_eq_zero_of_lt (by omega : n + 1 < n + 2),
      Nat.narayanaNumber_self (by omega : 1 ≤ n + 1)]
    norm_num
  · rw [Nat.narayanaNumber_eq_zero_of_lt (by omega : n + 2 < k + 2),
      Nat.narayanaNumber_eq_zero_of_lt (by omega : n + 1 < k + 2),
      Nat.narayanaNumber_eq_zero_of_lt (by omega : n + 1 < k + 1)]
    norm_num

/-- Every coefficient of `narayanaDiffPoly n` of degree `k < n` is strictly positive. -/
theorem coeff_narayanaDiffPoly_pos {n k : ℕ} (hkn : k < n) :
    0 < (narayanaDiffPoly n).coeff k := by
  have hid : ((k : ℝ) + 2) * (Nat.narayanaNumber (n + 2) (k + 2) : ℝ) =
      ((k : ℝ) + 2) * (Nat.narayanaNumber (n + 1) (k + 2) : ℝ) +
        ((n : ℝ) + 1) * (Nat.narayanaNumber (n + 1) (k + 1) : ℝ) +
        ((n + 1).choose (k + 1) : ℝ) * (n.choose k : ℝ) := by
    exact_mod_cast Nat.add_two_mul_narayanaNumber_succ_succ n k
  have _hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hkn' : (k : ℝ) + 1 ≤ n := by exact_mod_cast hkn
  have h1 : (0 : ℝ) ≤ ((n : ℝ) - 1 - k) * (Nat.narayanaNumber (n + 1) (k + 1) : ℝ) :=
    mul_nonneg (by linarith) (_root_.Nat.cast_nonneg _)
  have h2 : (0 : ℝ) < ((n + 1).choose (k + 1) : ℝ) * (n.choose k : ℝ) :=
    mul_pos (_root_.Nat.cast_pos.mpr (_root_.Nat.choose_pos (by omega)))
      (_root_.Nat.cast_pos.mpr (_root_.Nat.choose_pos (by omega)))
  rw [coeff_narayanaDiffPoly]; nlinarith

/-- Every coefficient of `narayanaDiffPoly n` is nonnegative. -/
theorem coeff_narayanaDiffPoly_nonneg (n k : ℕ) : 0 ≤ (narayanaDiffPoly n).coeff k := by
  rcases lt_or_ge k n with hkn | hnk
  · exact (coeff_narayanaDiffPoly_pos hkn).le
  · rw [coeff_narayanaDiffPoly_eq_zero_of_le hnk]

@[simp]
theorem natDegree_narayanaDiffPoly (n : ℕ) : (narayanaDiffPoly n).natDegree = n - 1 := by
  cases n with
  | zero => simp
  | succ m =>
    rw [_root_.Nat.add_sub_cancel]
    refine le_antisymm ?_
      (le_natDegree_of_ne_zero (coeff_narayanaDiffPoly_pos (_root_.Nat.lt_succ_self m)).ne')
    rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk; exact coeff_narayanaDiffPoly_eq_zero_of_le (by omega)

/-- For `1 ≤ n`, the leading coefficient of `narayanaDiffPoly n` is strictly positive. -/
theorem leadingCoeff_narayanaDiffPoly_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < (narayanaDiffPoly n).leadingCoeff := by
  rw [leadingCoeff, natDegree_narayanaDiffPoly]; exact coeff_narayanaDiffPoly_pos (by omega)

/-- For `1 ≤ n`, `narayanaDiffPoly n` is nonzero. -/
theorem narayanaDiffPoly_ne_zero {n : ℕ} (hn : 1 ≤ n) : narayanaDiffPoly n ≠ 0 :=
  leadingCoeff_ne_zero.mp (leadingCoeff_narayanaDiffPoly_pos hn).ne'

/-- Positivity of the coefficients of `P_{n+1}(X) - X * P_n(X)` up to degree `n`. -/
theorem coeff_modNarayanaPoly_succ_sub_X_mul_pos {n k : ℕ} (hkn : k ≤ n) :
    0 < (modNarayanaPoly (n + 1) - X * modNarayanaPoly n).coeff k := by
  have heq : modNarayanaPoly (n + 1) - X * modNarayanaPoly n =
      modNarayanaPoly n + X * narayanaDiffPoly n := by rw [X_mul_narayanaDiffPoly]; ring
  rw [heq, coeff_add]
  have h1 : 0 < (modNarayanaPoly n).coeff k := coeff_modNarayanaPoly_pos hkn
  have h2 : 0 ≤ (X * narayanaDiffPoly n).coeff k := by
    cases k with
    | zero => simp
    | succ j => rw [coeff_X_mul]; exact coeff_narayanaDiffPoly_nonneg n j
  linarith

end NarayanaPolynomials

section JacobiSpecializationAndTuran

/-- Specialization of classical Jacobi polynomials `P_n^{(1, 1)}` to modified Narayana polynomials:
for `t ≠ 1`, `P_n(t) = (1 / (n + 1)) * (t - 1)^n * P_n^{(1, 1)}((t + 1) / (t - 1))`. -/
theorem eval_modNarayanaPoly_eq_div_mul_pow_mul_eval_jacobiPoly (n : ℕ) {t : ℝ} (ht : t ≠ 1) :
    (modNarayanaPoly n).eval t =
      (1 / ((n : ℝ) + 1)) * (t - 1) ^ n * (jacobiPoly ℝ 1 1 n).eval ((t + 1) / (t - 1)) := by
  have ht1 : t - 1 ≠ 0 := sub_ne_zero.mpr ht
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [modNarayanaPoly_def, jacobiPoly_def, eval_finsetSum, eval_finsetSum, mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := _root_.Nat.lt_succ_iff.mp (mem_range.mp hk)
  simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_add, eval_X, eval_one]
  have hch1 : Ring.choose ((1 : ℝ) + n) k = ((n + 1).choose k : ℝ) := by
    rw [show (1 : ℝ) + n = ((n + 1 : ℕ) : ℝ) by push_cast; ring, Ring.choose_natCast]
  have hch2 : Ring.choose ((1 : ℝ) + n) (n - k) = ((n + 1).choose (k + 1) : ℝ) := by
    rw [show (1 : ℝ) + n = ((n + 1 : ℕ) : ℝ) by push_cast; ring, Ring.choose_natCast,
      ← _root_.Nat.choose_symm (by omega : k + 1 ≤ n + 1), _root_.Nat.succ_sub_succ_eq_sub]
  have hnar : ((n : ℝ) + 1) * (Nat.narayanaNumber (n + 1) (k + 1) : ℝ) =
      ((n + 1).choose (k + 1) : ℝ) * ((n + 1).choose k : ℝ) := by
    have h := Nat.mul_narayanaNumber (n := n + 1) (k := k + 1) (_root_.Nat.succ_pos k)
    rw [_root_.Nat.add_sub_cancel] at h; exact_mod_cast h
  have hx1 : (2 : ℝ)⁻¹ * ((t + 1) / (t - 1) - 1) = (t - 1)⁻¹ := by field_simp [ht1]; ring
  have hx2 : (2 : ℝ)⁻¹ * ((t + 1) / (t - 1) + 1) = t * (t - 1)⁻¹ := by field_simp [ht1]; ring
  have hpow : (t - 1) ^ n * ((t - 1)⁻¹) ^ (n - k) * (t * (t - 1)⁻¹) ^ k = t ^ k := by
    calc (t - 1) ^ n * ((t - 1)⁻¹) ^ (n - k) * (t * (t - 1)⁻¹) ^ k
        = t ^ k * ((t - 1) ^ n * (((t - 1)⁻¹) ^ (n - k) * ((t - 1)⁻¹) ^ k)) := by
          rw [mul_pow]; ring
      _ = t ^ k * ((t - 1) * (t - 1)⁻¹) ^ n := by
        rw [← pow_add, _root_.Nat.sub_add_cancel hkn, ← mul_pow]
      _ = t ^ k := by rw [mul_inv_cancel₀ ht1, one_pow, mul_one]
  rw [hch1, hch2, hx1, hx2]
  calc (Nat.narayanaNumber (n + 1) (k + 1) : ℝ) * t ^ k
      = (1 / ((n : ℝ) + 1)) * (((n + 1).choose k : ℝ) * ((n + 1).choose (k + 1) : ℝ)) *
          ((t - 1) ^ n * ((t - 1)⁻¹) ^ (n - k) * (t * (t - 1)⁻¹) ^ k) := by
        rw [hpow]; field_simp [hn1]; linear_combination t ^ k * hnar
    _ = _ := by ring

/-- Normalized Jacobi specialization `P_n(t) = (t - 1)^n * R_n^{(1, 1)}((t + 1) / (t - 1))`
for `t ≠ 1`. -/
theorem eval_modNarayanaPoly_eq_pow_mul_eval_normSymmJacobiPoly (n : ℕ) {t : ℝ} (ht : t ≠ 1) :
    (modNarayanaPoly n).eval t =
      (t - 1) ^ n * (normSymmJacobiPoly 1 n).eval ((t + 1) / (t - 1)) := by
  rw [eval_modNarayanaPoly_eq_div_mul_pow_mul_eval_jacobiPoly n ht, normSymmJacobiPoly_def,
    eval_mul, eval_C]
  have hch : Ring.choose ((1 : ℝ) + n) n = (n : ℝ) + 1 := by
    rw [show (1 : ℝ) + n = ((n + 1 : ℕ) : ℝ) by push_cast; ring, Ring.choose_natCast,
      _root_.Nat.choose_succ_self_right]; push_cast; ring
  rw [hch, one_div]; ring

private lemma poly_eq_of_eval_eq_of_ne_one {p q : ℝ[X]}
    (h : ∀ t : ℝ, t ≠ 1 → p.eval t = q.eval t) : p = q := by
  by_contra hne
  have hsub : p - q ≠ 0 := sub_ne_zero.mpr hne
  set d := (p - q).natDegree
  have hle : (p - q).roots.card ≤ d := card_roots' (p - q)
  have hsub_fin : (Finset.Icc (2 : ℕ) (d + 2)).image (fun k : ℕ ↦ (k : ℝ)) ⊆
      (p - q).roots.toFinset := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
    rw [Multiset.mem_toFinset, mem_roots hsub, IsRoot.def, eval_sub]
    have hne1 : (k : ℝ) ≠ 1 := by
      have : (2 : ℝ) ≤ k := by exact_mod_cast (mem_Icc.mp hk).1
      linarith
    rw [h (k : ℝ) hne1, sub_self]
  have hcard : d + 1 ≤ (p - q).roots.card := by
    calc d + 1 = (Finset.Icc 2 (d + 2)).card := by simp
      _ = ((Finset.Icc 2 (d + 2)).image (fun k : ℕ ↦ (k : ℝ))).card :=
        (Finset.card_image_of_injective _ _root_.Nat.cast_injective).symm
      _ ≤ (p - q).roots.toFinset.card := Finset.card_le_card hsub_fin
      _ ≤ (p - q).roots.card := Multiset.toFinset_card_le _
  omega

/-- Three-term recurrence for modified Narayana polynomials: for all `m ≥ 1`,
`(m + 3) P_{m+1}(X) = (2m + 3)(1 + X) P_m(X) - m(1 - X)^2 P_{m-1}(X)`. -/
theorem modNarayanaPoly_three_term_recurrence {m : ℕ} (hm : 1 ≤ m) :
    C ((m : ℝ) + 3) * modNarayanaPoly (m + 1) =
      C (2 * (m : ℝ) + 3) * (1 + X) * modNarayanaPoly m -
        C (m : ℝ) * (1 - X) ^ 2 * modNarayanaPoly (m - 1) := by
  refine poly_eq_of_eval_eq_of_ne_one fun t ht ↦ ?_
  have ht1 : t - 1 ≠ 0 := sub_ne_zero.mpr ht
  have hrec := congrArg (eval ((t + 1) / (t - 1)))
    (normSymmJacobiPoly_three_term_recurrence (α := 1) (by norm_num) hm)
  simp only [eval_sub, eval_mul, eval_C, eval_X, eval_pow, eval_add, eval_one] at hrec ⊢
  rw [eval_modNarayanaPoly_eq_pow_mul_eval_normSymmJacobiPoly (m + 1) ht,
    eval_modNarayanaPoly_eq_pow_mul_eval_normSymmJacobiPoly m ht,
    eval_modNarayanaPoly_eq_pow_mul_eval_normSymmJacobiPoly (m - 1) ht]
  have hpow2 : (t - 1) ^ (m + 1) = (1 - t) ^ 2 * (t - 1) ^ (m - 1) := by
    obtain ⟨k, rfl⟩ := _root_.Nat.exists_eq_add_of_le' hm
    rw [_root_.Nat.add_sub_cancel, show (1 - t) ^ 2 = (t - 1) ^ 2 by ring, ← pow_add]
    congr 1; omega
  have hdiv : (t + 1) / (t - 1) * (t - 1) ^ (m + 1) = (1 + t) * (t - 1) ^ m := by
    rw [pow_succ']; field_simp [ht1]; ring
  have hmul : ((m : ℝ) + 3) * ((t - 1) ^ (m + 1) *
        (normSymmJacobiPoly 1 (m + 1)).eval ((t + 1) / (t - 1))) =
      (2 * (m : ℝ) + 3) * ((t + 1) / (t - 1) * (t - 1) ^ (m + 1)) *
        (normSymmJacobiPoly 1 m).eval ((t + 1) / (t - 1)) -
      (m : ℝ) * ((t - 1) ^ (m + 1) *
        (normSymmJacobiPoly 1 (m - 1)).eval ((t + 1) / (t - 1))) := by
    linear_combination (t - 1) ^ (m + 1) * hrec
  rw [hmul, hdiv, hpow2]; ring

private lemma modNarayanaPoly_turan_eq_pow_mul {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : t ≠ 1) :
    (modNarayanaPoly n).eval t ^ 2 -
      (modNarayanaPoly (n - 1)).eval t * (modNarayanaPoly (n + 1)).eval t =
    ((t - 1) ^ n) ^ 2 *
      ((normSymmJacobiPoly 1 n).eval ((t + 1) / (t - 1)) ^ 2 -
        (normSymmJacobiPoly 1 (n - 1)).eval ((t + 1) / (t - 1)) *
          (normSymmJacobiPoly 1 (n + 1)).eval ((t + 1) / (t - 1))) := by
  rw [eval_modNarayanaPoly_eq_pow_mul_eval_normSymmJacobiPoly n ht,
    eval_modNarayanaPoly_eq_pow_mul_eval_normSymmJacobiPoly (n - 1) ht,
    eval_modNarayanaPoly_eq_pow_mul_eval_normSymmJacobiPoly (n + 1) ht]
  have hpow : (t - 1) ^ (n - 1) * (t - 1) ^ (n + 1) = ((t - 1) ^ n) ^ 2 := by
    rw [← pow_add, ← pow_mul, show n - 1 + (n + 1) = n * 2 by omega]
  linear_combination -((normSymmJacobiPoly 1 (n - 1)).eval ((t + 1) / (t - 1)) *
    (normSymmJacobiPoly 1 (n + 1)).eval ((t + 1) / (t - 1))) * hpow

/-- **Narayana Turán inequality**: for all `n ≥ 1` and `t ≤ 0`,
`P_n(t)^2 - P_{n-1}(t) P_{n+1}(t) ≥ 0`. -/
theorem modNarayanaPoly_turan_nonneg {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : t ≤ 0) :
    0 ≤ (modNarayanaPoly n).eval t ^ 2 -
      (modNarayanaPoly (n - 1)).eval t * (modNarayanaPoly (n + 1)).eval t := by
  have ht1 : t ≠ 1 := by linarith
  have hneg : t - 1 < 0 := by linarith
  have hx : (t + 1) / (t - 1) ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨(le_div_iff_of_neg hneg).mpr (by linarith), (div_le_iff_of_neg hneg).mpr (by linarith)⟩
  rw [modNarayanaPoly_turan_eq_pow_mul hn ht1]
  exact mul_nonneg (sq_nonneg _) (normSymmJacobiPoly_turan_nonneg (by norm_num) hn hx)

/-- **Strict Narayana Turán inequality**: for all `n ≥ 1` and `t < 0`,
`P_n(t)^2 - P_{n-1}(t) P_{n+1}(t) > 0`. -/
theorem modNarayanaPoly_turan_pos {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : t < 0) :
    0 < (modNarayanaPoly n).eval t ^ 2 -
      (modNarayanaPoly (n - 1)).eval t * (modNarayanaPoly (n + 1)).eval t := by
  have ht1 : t ≠ 1 := by linarith
  have hneg : t - 1 < 0 := by linarith
  have hx : (t + 1) / (t - 1) ∈ Set.Ioo (-1 : ℝ) 1 :=
    ⟨(lt_div_iff_of_neg hneg).mpr (by linarith), (div_lt_iff_of_neg hneg).mpr (by linarith)⟩
  rw [modNarayanaPoly_turan_eq_pow_mul hn ht1]
  exact mul_pos (sq_pos_of_ne_zero (pow_ne_zero n (sub_ne_zero.mpr ht1)))
    (normSymmJacobiPoly_turan_pos (by norm_num) hn hx)

/-- Consecutive modified Narayana polynomials `P_n` and `P_{n+1}` share no common real zero. -/
theorem eval_modNarayanaPoly_ne_zero_or_succ_ne_zero (n : ℕ) (t : ℝ) :
    (modNarayanaPoly n).eval t ≠ 0 ∨ (modNarayanaPoly (n + 1)).eval t ≠ 0 := by
  induction n with
  | zero => left; simp
  | succ m ih =>
    by_contra h
    push Not at h
    rcases h with ⟨h1, h2⟩
    have ht1 : t ≠ 1 := fun hteq ↦
      (eval_modNarayanaPoly_pos_of_nonneg (m + 1) zero_le_one).ne' (hteq ▸ h1)
    have hrec := congrArg (eval t)
      (modNarayanaPoly_three_term_recurrence (m := m + 1) (_root_.Nat.succ_pos m))
    simp only [_root_.Nat.add_sub_cancel, eval_sub, eval_mul, eval_C, eval_add, eval_one,
      eval_X, eval_pow, h1, h2, mul_zero, zero_sub] at hrec
    have hcoef : ((m + 1 : ℕ) : ℝ) * (1 - t) ^ 2 ≠ 0 :=
      mul_ne_zero (_root_.Nat.cast_ne_zero.mpr (_root_.Nat.succ_ne_zero m))
        (pow_ne_zero 2 (sub_ne_zero.mpr ht1.symm))
    have hm0 : (modNarayanaPoly m).eval t = 0 :=
      (mul_eq_zero.mp (by linarith : ((m + 1 : ℕ) : ℝ) * (1 - t) ^ 2 *
        (modNarayanaPoly m).eval t = 0)).resolve_left hcoef
    rcases ih with hne | hne
    · exact hne hm0
    · exact hne h1

end JacobiSpecializationAndTuran

section WeightedComboAndDiscriminant

/-- Weighted combination `(l * X + v) * P_{m-1}(X) + P_m(X)` of consecutive modified Narayana
polynomials. -/
@[expose] def narayanaWeightedCombo (m : ℕ) (l v : ℝ) : ℝ[X] :=
  (C l * X + C v) * modNarayanaPoly (m - 1) + modNarayanaPoly m

/-- Definitional expansion of `PaperLib.Polynomial.narayanaWeightedCombo`. -/
theorem narayanaWeightedCombo_def (m : ℕ) (l v : ℝ) :
    narayanaWeightedCombo m l v = (C l * X + C v) * modNarayanaPoly (m - 1) + modNarayanaPoly m :=
  rfl

@[simp]
theorem narayanaWeightedCombo_zero_zero (m : ℕ) :
    narayanaWeightedCombo m 0 0 = modNarayanaPoly m := by simp [narayanaWeightedCombo_def]

/-- The degree-`m` coefficient of `(l * X + v) * P_{m-1} + P_m` (`1 ≤ m`) equals `l + 1`. -/
theorem coeff_narayanaWeightedCombo_self {m : ℕ} (hm : 1 ≤ m) (l v : ℝ) :
    (narayanaWeightedCombo m l v).coeff m = l + 1 := by
  obtain ⟨k, rfl⟩ := _root_.Nat.exists_eq_add_of_le' hm
  rw [narayanaWeightedCombo_def, _root_.Nat.add_sub_cancel, add_mul, mul_assoc, coeff_add,
    coeff_add, coeff_C_mul, coeff_X_mul, coeff_C_mul, coeff_modNarayanaPoly_self,
    coeff_modNarayanaPoly_eq_zero_of_lt (_root_.Nat.lt_succ_self k), coeff_modNarayanaPoly_self]
  ring

/-- Coefficients of `(l * X + v) * P_{m-1} + P_m` (`1 ≤ m`) above degree `m` vanish. -/
theorem coeff_narayanaWeightedCombo_eq_zero_of_lt {m k : ℕ} (hm : 1 ≤ m) (hmk : m < k)
    (l v : ℝ) : (narayanaWeightedCombo m l v).coeff k = 0 := by
  cases k with
  | zero => omega
  | succ j =>
    rw [narayanaWeightedCombo_def, add_mul, mul_assoc, coeff_add, coeff_add, coeff_C_mul,
      coeff_X_mul, coeff_C_mul, coeff_modNarayanaPoly_eq_zero_of_lt (by omega),
      coeff_modNarayanaPoly_eq_zero_of_lt (by omega), coeff_modNarayanaPoly_eq_zero_of_lt hmk]
    ring

/-- For `1 ≤ m` and `0 ≤ l`, `(l * X + v) * P_{m-1} + P_m` has degree `m`. -/
theorem natDegree_narayanaWeightedCombo {m : ℕ} (hm : 1 ≤ m) {l : ℝ} (hl : 0 ≤ l) (v : ℝ) :
    (narayanaWeightedCombo m l v).natDegree = m := by
  refine le_antisymm ?_ (le_natDegree_of_ne_zero ?_)
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk; exact coeff_narayanaWeightedCombo_eq_zero_of_lt hm hk l v
  · rw [coeff_narayanaWeightedCombo_self hm l v]; linarith

/-- For `1 ≤ m` and `0 ≤ l`, the leading coefficient of `(l * X + v) * P_{m-1} + P_m` is
`l + 1`. -/
theorem leadingCoeff_narayanaWeightedCombo {m : ℕ} (hm : 1 ≤ m) {l : ℝ} (hl : 0 ≤ l) (v : ℝ) :
    (narayanaWeightedCombo m l v).leadingCoeff = l + 1 := by
  rw [leadingCoeff, natDegree_narayanaWeightedCombo hm hl v,
    coeff_narayanaWeightedCombo_self hm l v]

/-- For `1 ≤ m` and `0 ≤ l`, the leading coefficient of `(l * X + v) * P_{m-1} + P_m` is
positive. -/
theorem leadingCoeff_narayanaWeightedCombo_pos {m : ℕ} (hm : 1 ≤ m) {l : ℝ} (hl : 0 ≤ l)
    (v : ℝ) : 0 < (narayanaWeightedCombo m l v).leadingCoeff := by
  rw [leadingCoeff_narayanaWeightedCombo hm hl v]; linarith

/-- Every coefficient of `(l * X + v) * P_{m-1} + P_m` is nonnegative for `1 ≤ m`, `0 ≤ l`,
and `-1 ≤ v`. -/
theorem coeff_narayanaWeightedCombo_nonneg {m : ℕ} (hm : 1 ≤ m) {l v : ℝ} (hl : 0 ≤ l)
    (hv : -1 ≤ v) (k : ℕ) : 0 ≤ (narayanaWeightedCombo m l v).coeff k := by
  obtain ⟨n, rfl⟩ := _root_.Nat.exists_eq_add_of_le' hm
  have hdecomp : narayanaWeightedCombo (n + 1) l v =
      C l * (X * modNarayanaPoly n) + C (v + 1) * modNarayanaPoly n +
        (modNarayanaPoly (n + 1) - modNarayanaPoly n) := by
    rw [narayanaWeightedCombo_def, _root_.Nat.add_sub_cancel, map_add, map_one]; ring
  rw [hdecomp, coeff_add, coeff_add, coeff_C_mul, coeff_C_mul]
  have h1 : 0 ≤ l * (X * modNarayanaPoly n).coeff k := by
    refine mul_nonneg hl ?_
    cases k with
    | zero => simp
    | succ j => rw [coeff_X_mul]; exact coeff_modNarayanaPoly_nonneg n j
  have h2 : 0 ≤ (v + 1) * (modNarayanaPoly n).coeff k :=
    mul_nonneg (by linarith) (coeff_modNarayanaPoly_nonneg n k)
  have h3 : 0 ≤ (modNarayanaPoly (n + 1) - modNarayanaPoly n).coeff k :=
    coeff_modNarayanaPoly_sub_nonneg n k
  linarith

/-- For `1 ≤ m`, `0 ≤ l`, and `-1 ≤ v`, `(l * X + v) * P_{m-1} + P_m` is strictly positive on
`(0, ∞)`. -/
theorem eval_narayanaWeightedCombo_pos_of_pos {m : ℕ} (hm : 1 ≤ m) {l v : ℝ} (hl : 0 ≤ l)
    (hv : -1 ≤ v) {t : ℝ} (ht : 0 < t) : 0 < (narayanaWeightedCombo m l v).eval t := by
  rw [eval_eq_sum_range, natDegree_narayanaWeightedCombo hm hl v]
  refine Finset.sum_pos'
    (fun k _ ↦ mul_nonneg (coeff_narayanaWeightedCombo_nonneg hm hl hv k) (pow_nonneg ht.le k))
    ⟨m, mem_range.mpr (_root_.Nat.lt_succ_self m), ?_⟩
  rw [coeff_narayanaWeightedCombo_self hm l v]
  exact mul_pos (by linarith) (pow_pos ht m)

/-- Every real root of `(l * X + v) * P_{m-1} + P_m` (`m ≥ 1`, `l ≥ 0`, `v ≥ -1`) is
non-positive. -/
theorem root_nonpos_of_eval_narayanaWeightedCombo_eq_zero {m : ℕ} (hm : 1 ≤ m) {l v r : ℝ}
    (hl : 0 ≤ l) (hv : -1 ≤ v) (hr : (narayanaWeightedCombo m l v).eval r = 0) : r ≤ 0 := by
  by_contra hgt; push Not at hgt
  exact (eval_narayanaWeightedCombo_pos_of_pos hm hl hv hgt).ne' hr

/-- First Liu–Wang coefficient polynomial
`a(X) = (l * X + v) + ((2m + 3) / (m + 3)) * (1 + X)`. -/
@[expose] def narayanaInterlacingA (m : ℕ) (l v : ℝ) : ℝ[X] :=
  (C l * X + C v) + C ((2 * (m : ℝ) + 3) / ((m : ℝ) + 3)) * (1 + X)

/-- Definitional expansion of `PaperLib.Polynomial.narayanaInterlacingA`. -/
theorem narayanaInterlacingA_def (m : ℕ) (l v : ℝ) :
    narayanaInterlacingA m l v =
      (C l * X + C v) + C ((2 * (m : ℝ) + 3) / ((m : ℝ) + 3)) * (1 + X) :=
  rfl

/-- Second Liu–Wang coefficient polynomial `b(X) = -(m / (m + 3)) * (1 - X)^2`. -/
@[expose] def narayanaInterlacingB (m : ℕ) : ℝ[X] :=
  -C ((m : ℝ) / ((m : ℝ) + 3)) * (1 - X) ^ 2

/-- Definitional expansion of `PaperLib.Polynomial.narayanaInterlacingB`. -/
theorem narayanaInterlacingB_def (m : ℕ) :
    narayanaInterlacingB m = -C ((m : ℝ) / ((m : ℝ) + 3)) * (1 - X) ^ 2 :=
  rfl

/-- Liu–Wang discriminant polynomial
`Δ(X) = a(X) * (l * X + v) - b(X)` for weighted Narayana interlacing. -/
@[expose] def narayanaInterlacingDelta (m : ℕ) (l v : ℝ) : ℝ[X] :=
  narayanaInterlacingA m l v * (C l * X + C v) - narayanaInterlacingB m

/-- Definitional expansion of `PaperLib.Polynomial.narayanaInterlacingDelta`. -/
theorem narayanaInterlacingDelta_def (m : ℕ) (l v : ℝ) :
    narayanaInterlacingDelta m l v =
      narayanaInterlacingA m l v * (C l * X + C v) - narayanaInterlacingB m :=
  rfl

/-- Decomposition of `(l * X + v) * P_m + P_{m+1}` in the basis `{P_m, P_{m-1}}` via the
three-term recurrence for `m ≥ 1`. -/
theorem narayanaWeightedCombo_succ_eq {m : ℕ} (hm : 1 ≤ m) (l v : ℝ) :
    (C l * X + C v) * modNarayanaPoly m + modNarayanaPoly (m + 1) =
      narayanaInterlacingA m l v * modNarayanaPoly m +
        narayanaInterlacingB m * modNarayanaPoly (m - 1) := by
  have hm3 : (m : ℝ) + 3 ≠ 0 := by positivity
  have hrec := congrArg (C (((m : ℝ) + 3)⁻¹) * ·) (modNarayanaPoly_three_term_recurrence hm)
  have h1 : C (((m : ℝ) + 3)⁻¹) * (C ((m : ℝ) + 3) * modNarayanaPoly (m + 1)) =
      modNarayanaPoly (m + 1) := by
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hm3, map_one, one_mul]
  have h2 : C (((m : ℝ) + 3)⁻¹) * C (2 * (m : ℝ) + 3) =
      C ((2 * (m : ℝ) + 3) / ((m : ℝ) + 3)) := by rw [← map_mul, div_eq_inv_mul]
  have h3 : C (((m : ℝ) + 3)⁻¹) * C (m : ℝ) = C ((m : ℝ) / ((m : ℝ) + 3)) := by
    rw [← map_mul, div_eq_inv_mul]
  rw [h1, mul_sub, ← mul_assoc, ← mul_assoc, h2, ← mul_assoc, ← mul_assoc, h3] at hrec
  rw [narayanaInterlacingA_def, narayanaInterlacingB_def, hrec]; ring

/-- Nonnegativity of the Liu–Wang discriminant `Δ(r) ≥ 0` at every real root `r` of
`(l * X + v) * P_{m-1} + P_m` for `m ≥ 1`, `l ≥ 0`, and `v ≥ -1`. -/
theorem eval_narayanaInterlacingDelta_nonneg_of_eval_eq_zero {m : ℕ} (hm : 1 ≤ m)
    {l v r : ℝ} (hl : 0 ≤ l) (hv : -1 ≤ v) (hr : (narayanaWeightedCombo m l v).eval r = 0) :
    0 ≤ (narayanaInterlacingDelta m l v).eval r := by
  have hr_le : r ≤ 0 := root_nonpos_of_eval_narayanaWeightedCombo_eq_zero hm hl hv hr
  have hlin : (l * r + v) * (modNarayanaPoly (m - 1)).eval r = -(modNarayanaPoly m).eval r := by
    rw [narayanaWeightedCombo_def, eval_add, eval_mul, eval_add, eval_mul, eval_C, eval_X,
      eval_C] at hr
    linarith
  have hPm1_ne : (modNarayanaPoly (m - 1)).eval r ≠ 0 := by
    intro h0
    have hPm0 : (modNarayanaPoly m).eval r = 0 := by rw [h0, mul_zero] at hlin; linarith
    have hcons := eval_modNarayanaPoly_ne_zero_or_succ_ne_zero (m - 1) r
    rw [_root_.Nat.sub_add_cancel hm] at hcons
    rcases hcons with hne | hne
    · exact hne h0
    · exact hne hPm0
  have hm3 : (0 : ℝ) < (m : ℝ) + 3 := by positivity
  have hrec := congrArg (eval r) (modNarayanaPoly_three_term_recurrence hm)
  simp only [eval_sub, eval_mul, eval_C, eval_add, eval_one, eval_X, eval_pow] at hrec
  have hdelta_eval : (narayanaInterlacingDelta m l v).eval r =
      ((l * r + v) + (2 * (m : ℝ) + 3) / ((m : ℝ) + 3) * (1 + r)) * (l * r + v) +
        (m : ℝ) / ((m : ℝ) + 3) * (1 - r) ^ 2 := by
    simp only [narayanaInterlacingDelta_def, narayanaInterlacingA_def, narayanaInterlacingB_def,
      eval_sub, eval_add, eval_mul, eval_neg, eval_C, eval_X, eval_one, eval_pow]; ring
  have hident : ((m : ℝ) + 3) * (narayanaInterlacingDelta m l v).eval r *
        (modNarayanaPoly (m - 1)).eval r ^ 2 =
      ((m : ℝ) + 3) * ((modNarayanaPoly m).eval r ^ 2 -
        (modNarayanaPoly (m - 1)).eval r * (modNarayanaPoly (m + 1)).eval r) := by
    rw [hdelta_eval]
    have hclear : ((m : ℝ) + 3) * (((l * r + v) + (2 * (m : ℝ) + 3) / ((m : ℝ) + 3) * (1 + r)) *
          (l * r + v) + (m : ℝ) / ((m : ℝ) + 3) * (1 - r) ^ 2) =
        ((m : ℝ) + 3) * (l * r + v) ^ 2 + (2 * (m : ℝ) + 3) * (1 + r) * (l * r + v) +
          (m : ℝ) * (1 - r) ^ 2 := by field_simp [hm3.ne']
    rw [hclear]
    linear_combination
      ((m : ℝ) + 3) * ((l * r + v) * (modNarayanaPoly (m - 1)).eval r -
        (modNarayanaPoly m).eval r) * hlin +
      (2 * (m : ℝ) + 3) * (1 + r) * (modNarayanaPoly (m - 1)).eval r * hlin +
      (modNarayanaPoly (m - 1)).eval r * hrec
  have hpos : 0 < ((m : ℝ) + 3) * (modNarayanaPoly (m - 1)).eval r ^ 2 :=
    mul_pos hm3 (sq_pos_of_ne_zero hPm1_ne)
  have hprod : 0 ≤ (narayanaInterlacingDelta m l v).eval r *
      (((m : ℝ) + 3) * (modNarayanaPoly (m - 1)).eval r ^ 2) := by
    have := mul_nonneg hm3.le (modNarayanaPoly_turan_nonneg hm hr_le)
    linarith
  exact nonneg_of_mul_nonneg_left hprod hpos

end WeightedComboAndDiscriminant

end

end Polynomial

end PaperLib
