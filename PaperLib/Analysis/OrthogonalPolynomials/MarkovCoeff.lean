module

public import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevBasis

import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Order.Interval.Basic
import Mathlib.Topology.Algebra.Polynomial

/-!
# V. A. Markov's Individual Coefficient Inequality

Develops the extremal Chebyshev coefficient `Polynomial.Chebyshev.chebyshevTildeCoeff` and proves
V. A. Markov's sharp individual monomial-coefficient bound for real polynomials bounded on
`[-1, 1]`, together with its factorial upper bound and sharpness witnesses:

1. **Extremal coefficient API (`chebyshevTildeCoeff`)**: definition as
   `(T ℝ k).coeff l` when `Even (k - l)` and `(T ℝ (k - 1)).coeff l` when `Odd (k - l)` (for
   `l ≤ k`, and `0` for `k < l`), evaluation at `l = 0` (`|chebyshevTildeCoeff k 0| = 1`),
   explicit connection to `ChebyshevBasis.chebyshevPowerCoeff`, and nonvanishing for `l ≤ k`.
2. **Factorial bound (`abs_chebyshevTildeCoeff_le`)**:
   `|chebyshevTildeCoeff k l| ≤ (k : ℝ) ^ l / l!` for all `k, l : ℕ`.
3. **V. A. Markov's individual coefficient inequality (`abs_coeff_le_chebyshevTildeCoeff`)**:
   if `l ≤ k`, `P.degree ≤ k`, `0 ≤ M`, and `|P.eval x| ≤ M` on `[-1, 1]`, then
   `|P.coeff l| ≤ |chebyshevTildeCoeff k l| * M`, proved via symmetrization, Chebyshev-node
   oscillation, IVT root localization, and sign alternation in `∏ (X^2 - r_j^2)`.
4. **Non-vacuity and sharpness witnesses**: exact attainment by `T ℝ k` (and `T ℝ (k - 1)` when
   `Odd (k - l)`), concrete attainment at `(3, 1)`, and counterexample `T ℝ 3` violating the
   `k = 2, l = 1` bound when `P.degree ≤ k` is omitted.

## Main declarations

* `Polynomial.Chebyshev.chebyshevTildeCoeff`, `Polynomial.Chebyshev.chebyshevTildeCoeff_def`,
  `Polynomial.Chebyshev.chebyshevTildeCoeff_eq_of_even`,
  `Polynomial.Chebyshev.chebyshevTildeCoeff_eq_of_odd`,
  `Polynomial.Chebyshev.chebyshevTildeCoeff_eq_zero_of_lt`,
  `Polynomial.Chebyshev.chebyshevTildeCoeff_self`,
  `Polynomial.Chebyshev.abs_chebyshevTildeCoeff_zero_right`,
  `Polynomial.Chebyshev.coeff_T_eq_chebyshevPowerCoeff`,
  `Polynomial.Chebyshev.chebyshevTildeCoeff_ne_zero_of_le`.
* `Polynomial.Chebyshev.abs_chebyshevTildeCoeff_le`.
* `Polynomial.Chebyshev.abs_coeff_le_chebyshevTildeCoeff`.
* `Polynomial.Chebyshev.abs_coeff_T_eq_chebyshevTildeCoeff`,
  `Polynomial.Chebyshev.markovCoeff_extremal_nonvacuity`,
  `Polynomial.Chebyshev.markovCoeff_witness_three_one`,
  `Polynomial.Chebyshev.not_abs_coeff_T_three_le_chebyshevTildeCoeff_two_one`,
  `Polynomial.Chebyshev.not_forall_abs_coeff_le_chebyshevTildeCoeff_without_degree`.

## References

* Alexandros Eskenazis, Haonan Zhang, *Approximation of polynomials from Walsh tail spaces*,
  arXiv:2311.09021 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Polynomial.Chebyshev

open scoped Polynomial

/-! ### Section 1: Extremal Chebyshev Coefficient API -/

section TildeCoeffAPI

/-- Extremal Chebyshev coefficient `chebyshevTildeCoeff k l` governing V. A. Markov's individual
coefficient bound for degree-`≤ k` polynomials bounded on `[-1, 1]`: for `l ≤ k`, it equals
`(T ℝ k).coeff l` when `Even (k - l)` and `(T ℝ (k - 1)).coeff l` when `Odd (k - l)`, and `0`
for `k < l`. -/
noncomputable def chebyshevTildeCoeff (k l : ℕ) : ℝ :=
  if l ≤ k then (if Even (k - l) then (T ℝ k).coeff l else (T ℝ (k - 1)).coeff l) else 0

theorem chebyshevTildeCoeff_def (k l : ℕ) :
    chebyshevTildeCoeff k l =
      if l ≤ k then (if Even (k - l) then (T ℝ k).coeff l else (T ℝ (k - 1)).coeff l) else 0 :=
  rfl

@[simp, grind =]
theorem chebyshevTildeCoeff_eq_of_even {k l : ℕ} (hlk : l ≤ k) (heven : Even (k - l)) :
    chebyshevTildeCoeff k l = (T ℝ k).coeff l := by
  simp [chebyshevTildeCoeff_def, hlk, heven]

@[simp, grind =]
theorem chebyshevTildeCoeff_eq_of_odd {k l : ℕ} (hodd : Odd (k - l)) :
    chebyshevTildeCoeff k l = (T ℝ (k - 1)).coeff l := by
  have hlk : l ≤ k := by
    by_contra hlt
    have hzero : k - l = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_not_ge hlt)
    rw [hzero] at hodd
    exact Nat.not_odd_zero hodd
  have hnot : ¬ Even (k - l) := Nat.not_even_iff_odd.mpr hodd
  simp only [chebyshevTildeCoeff_def, hlk, ↓reduceIte, hnot]

@[simp, grind =]
theorem chebyshevTildeCoeff_eq_zero_of_lt {k l : ℕ} (hkl : k < l) :
    chebyshevTildeCoeff k l = 0 := by
  simp [chebyshevTildeCoeff_def, not_le.mpr hkl]

/-- Diagonal value `chebyshevTildeCoeff k k = 2 ^ (k - 1)`. -/
theorem chebyshevTildeCoeff_self (k : ℕ) :
    chebyshevTildeCoeff k k = (2 : ℝ) ^ (k - 1) := by
  rw [chebyshevTildeCoeff_eq_of_even le_rfl (by simp)]
  have hdeg : (T ℝ k).natDegree = k := by simp
  have hlead := leadingCoeff_T ℝ (k : ℤ)
  rw [Polynomial.leadingCoeff, hdeg] at hlead
  simpa using hlead

@[simp, grind =]
theorem abs_chebyshevTildeCoeff_zero_right (k : ℕ) :
    |chebyshevTildeCoeff k 0| = 1 := by
  by_cases hk : Even k
  · have hke : Even (k : ℤ) := by
      rcases hk with ⟨r, rfl⟩
      exact ⟨r, by push_cast; ring⟩
    rw [chebyshevTildeCoeff_eq_of_even (Nat.zero_le k) (by simpa using hk),
      Polynomial.coeff_zero_eq_eval_zero, T_eval_zero_of_even ℝ hke]
    simp
  · have hodd : Odd k := Nat.not_even_iff_odd.mp hk
    have hk_pos : 1 ≤ k := hodd.pos
    have hk_pred_even : Even ((k - 1 : ℕ) : ℤ) := by
      rcases hodd with ⟨r, rfl⟩
      exact ⟨r, by push_cast; ring⟩
    rw [chebyshevTildeCoeff_eq_of_odd (by simpa using hodd),
      show (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) by omega,
      Polynomial.coeff_zero_eq_eval_zero, T_eval_zero_of_even ℝ hk_pred_even]
    simp

/-- For `1 ≤ m`, `l ≤ m`, and `Even (m - l)`, the `l`-th monomial coefficient of `T ℝ m` equals
`chebyshevPowerCoeff m ((m - l) / 2)`. -/
theorem coeff_T_eq_chebyshevPowerCoeff {m l : ℕ} (hm : 1 ≤ m) (hlm : l ≤ m)
    (heven : Even (m - l)) :
    (T ℝ m).coeff l = chebyshevPowerCoeff m ((m - l) / 2) := by
  have hT := T_eq_sum_chebyshevPowerCoeff hm
  rw [hT, ← Polynomial.lcoeff_apply, map_sum]
  rcases heven with ⟨r, hr⟩
  have hr_eq : (m - l) / 2 = r := by omega
  have hr_mem : r ∈ Finset.range (m / 2 + 1) := by
    rw [Finset.mem_range]
    omega
  rw [hr_eq, Finset.sum_eq_single r]
  · rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    simp only [show l = m - 2 * r by omega, ↓reduceIte, mul_one]
  · intro i hi hne
    have hi_le : 2 * i ≤ m := by
      have := Finset.mem_range.mp hi
      omega
    rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    simp only [show l ≠ m - 2 * i by omega, ↓reduceIte, mul_zero]
  · intro hnot
    exact absurd hr_mem hnot

private lemma chebyshevPowerCoeff_ne_zero {m i : ℕ} (hm : 1 ≤ m) :
    chebyshevPowerCoeff m i ≠ 0 := by
  rw [chebyshevPowerCoeff_def]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : (m : ℝ) / 2 ≠ 0 := div_ne_zero hm_ne (by norm_num)
  have h2 : (-1 : ℝ) ^ i ≠ 0 := pow_ne_zero _ (by norm_num)
  have h3 : ((m - i - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h4 : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h5 : ((m - 2 * i).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h6 : (2 : ℝ) ^ (m - 2 * i) ≠ 0 := pow_ne_zero _ (by norm_num)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) (div_ne_zero h3 (mul_ne_zero h4 h5))) h6

/-- For every `l ≤ k`, the extremal Chebyshev coefficient `chebyshevTildeCoeff k l` is nonzero. -/
theorem chebyshevTildeCoeff_ne_zero_of_le {k l : ℕ} (hlk : l ≤ k) :
    chebyshevTildeCoeff k l ≠ 0 := by
  by_cases heven : Even (k - l)
  · rw [chebyshevTildeCoeff_eq_of_even hlk heven]
    rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk_pos
    · have hl0 : l = 0 := Nat.le_zero.mp hlk
      subst hl0
      simp
    · rw [coeff_T_eq_chebyshevPowerCoeff hk_pos hlk heven]
      exact chebyshevPowerCoeff_ne_zero hk_pos
  · have hodd : Odd (k - l) := Nat.not_even_iff_odd.mp heven
    have hk_pos : 1 ≤ k := by
      rcases hodd with ⟨r, hr⟩
      omega
    rw [chebyshevTildeCoeff_eq_of_odd hodd, show (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) by omega]
    have hlm : l ≤ k - 1 := by
      rcases hodd with ⟨r, hr⟩
      omega
    have hm_even : Even (k - 1 - l) := by
      rcases hodd with ⟨r, hr⟩
      exact ⟨r, by omega⟩
    rcases Nat.eq_zero_or_pos (k - 1) with hk1 | hk1
    · have hl0 : l = 0 := by omega
      rw [hk1, hl0]
      simp
    · rw [coeff_T_eq_chebyshevPowerCoeff hk1 hlm hm_even]
      exact chebyshevPowerCoeff_ne_zero hk1

end TildeCoeffAPI

/-! ### Section 2: Factorial Upper Bound -/

section FactorialBound

private lemma factorial_add_mul_two_pow (i r : ℕ) :
    (i + r).factorial * 2 ^ r =
      i.factorial * ∏ j ∈ Finset.Ico 1 (r + 1), (2 * i + 2 * j) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show i + (r + 1) = (i + r) + 1 by omega, Nat.factorial_succ, pow_succ,
      Finset.prod_Ico_succ_top (by omega : 1 ≤ r + 1)]
    calc ((i + r + 1) * (i + r).factorial) * (2 ^ r * 2)
        = (2 * i + 2 * (r + 1)) * ((i + r).factorial * 2 ^ r) := by ring
      _ = (2 * i + 2 * (r + 1)) *
            (i.factorial * ∏ j ∈ Finset.Ico 1 (r + 1), (2 * i + 2 * j)) := by rw [ih]
      _ = i.factorial *
            ((∏ j ∈ Finset.Ico 1 (r + 1), (2 * i + 2 * j)) * (2 * i + 2 * (r + 1))) := by ring

private lemma prod_Ico_sub_add_two_mul_le {m l : ℕ} (hlm : l ≤ m) :
    ∏ j ∈ Finset.Ico 1 l, (m - l + 2 * j) ≤ m ^ (l - 1) := by
  let a : ℕ → ℕ := fun j ↦ m - l + 2 * j
  have hpair : ∀ j ∈ Finset.Ico 1 l, a j * a (l - j) ≤ m ^ 2 := fun j hj ↦ by
    have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
    have hjl : j < l := (Finset.mem_Ico.mp hj).2
    have h1 : ((a j : ℕ) : ℤ) = (m : ℤ) - (l : ℤ) + 2 * (j : ℤ) := by
      dsimp [a]; omega
    have h2 : ((a (l - j) : ℕ) : ℤ) = (m : ℤ) + (l : ℤ) - 2 * (j : ℤ) := by
      dsimp [a]; omega
    have hle : ((a j * a (l - j) : ℕ) : ℤ) ≤ ((m ^ 2 : ℕ) : ℤ) := by
      push_cast
      rw [h1, h2]
      nlinarith [sq_nonneg ((l : ℤ) - 2 * (j : ℤ))]
    exact_mod_cast hle
  have hrev : ∏ j ∈ Finset.Ico 1 l, a j = ∏ j ∈ Finset.Ico 1 l, a (l - j) := by
    refine Finset.prod_bij (fun j _ ↦ l - j) ?_ ?_ ?_ ?_
    · intro j hj
      have hj' := Finset.mem_Ico.mp hj
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    · intro j₁ hj₁ j₂ hj₂ heq
      have h1 := Finset.mem_Ico.mp hj₁
      have h2 := Finset.mem_Ico.mp hj₂
      omega
    · intro j hj
      have hj' := Finset.mem_Ico.mp hj
      exact ⟨l - j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j hj
      have hj' := Finset.mem_Ico.mp hj
      dsimp [a]
      rw [show l - (l - j) = j by omega]
  have hsq : (∏ j ∈ Finset.Ico 1 l, a j) ^ 2 ≤ (m ^ (l - 1)) ^ 2 := by
    calc (∏ j ∈ Finset.Ico 1 l, a j) ^ 2
        = (∏ j ∈ Finset.Ico 1 l, a j) * (∏ j ∈ Finset.Ico 1 l, a j) := sq _
      _ = (∏ j ∈ Finset.Ico 1 l, a j) * (∏ j ∈ Finset.Ico 1 l, a (l - j)) := by rw [← hrev]
      _ = ∏ j ∈ Finset.Ico 1 l, (a j * a (l - j)) := Finset.prod_mul_distrib.symm
      _ ≤ ∏ _j ∈ Finset.Ico 1 l, m ^ 2 := Finset.prod_le_prod hpair
      _ = (m ^ 2) ^ (l - 1) := by simp
      _ = (m ^ (l - 1)) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]
  exact (Nat.pow_le_pow_iff_left (by omega : 2 ≠ 0)).mp hsq

private lemma abs_chebyshevPowerCoeff_le {m l : ℕ} (hl : 1 ≤ l) (hlm : l ≤ m)
    (heven : Even (m - l)) :
    |chebyshevPowerCoeff m ((m - l) / 2)| ≤ (m : ℝ) ^ l / (l.factorial : ℝ) := by
  set i := (m - l) / 2
  have h2i : 2 * i = m - l := by
    rcases heven with ⟨r, hr⟩
    omega
  have hm_ge : 1 ≤ m := by omega
  have hi_eq : m - i - 1 = i + (l - 1) := by omega
  have hml_eq : m - 2 * i = l := by omega
  have hnat_id : m * (m - i - 1).factorial * 2 ^ (l - 1) =
      i.factorial * (m * ∏ j ∈ Finset.Ico 1 l, (m - l + 2 * j)) := by
    rw [hi_eq]
    have hfac := factorial_add_mul_two_pow i (l - 1)
    rw [Nat.sub_add_cancel hl] at hfac
    have hprod :
        ∏ j ∈ Finset.Ico 1 l, (2 * i + 2 * j) = ∏ j ∈ Finset.Ico 1 l, (m - l + 2 * j) :=
      Finset.prod_congr rfl fun j _ ↦ by rw [h2i]
    rw [hprod] at hfac
    calc m * (i + (l - 1)).factorial * 2 ^ (l - 1)
        = m * ((i + (l - 1)).factorial * 2 ^ (l - 1)) := by ring
      _ = m * (i.factorial * ∏ j ∈ Finset.Ico 1 l, (m - l + 2 * j)) := by rw [hfac]
      _ = i.factorial * (m * ∏ j ∈ Finset.Ico 1 l, (m - l + 2 * j)) := by ring
  have hnat_le : m * (m - i - 1).factorial * 2 ^ (l - 1) ≤ i.factorial * m ^ l := by
    rw [hnat_id]
    refine Nat.mul_le_mul_left _ ?_
    calc m * ∏ j ∈ Finset.Ico 1 l, (m - l + 2 * j)
        ≤ m * m ^ (l - 1) := Nat.mul_le_mul_left _ (prod_Ico_sub_add_two_mul_le hlm)
      _ = m ^ l := by
          conv_rhs => rw [← Nat.sub_add_cancel hl]
          rw [pow_succ']
  have hreal_le :
      ((m : ℝ) * ((m - i - 1).factorial : ℝ) * (2 : ℝ) ^ (l - 1)) ≤
        (i.factorial : ℝ) * (m : ℝ) ^ l := by
    exact_mod_cast hnat_le
  rw [chebyshevPowerCoeff_def, hml_eq]
  have habs :
      |(m : ℝ) / 2 * (-1 : ℝ) ^ i *
          (((m - i - 1).factorial : ℝ) / ((i.factorial : ℝ) * (l.factorial : ℝ))) *
          (2 : ℝ) ^ l| =
        ((m : ℝ) * ((m - i - 1).factorial : ℝ) * (2 : ℝ) ^ (l - 1)) /
          ((i.factorial : ℝ) * (l.factorial : ℝ)) := by
    rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]
    have hn1 : (0 : ℝ) ≤ (m : ℝ) / 2 := by positivity
    have hn2 : (0 : ℝ) ≤ ((m - i - 1).factorial : ℝ) / ((i.factorial : ℝ) * (l.factorial : ℝ)) := by
      positivity
    have hn3 : (0 : ℝ) ≤ (2 : ℝ) ^ l := by positivity
    rw [abs_of_nonneg hn1, abs_of_nonneg hn2, abs_of_nonneg hn3]
    have hpow2 : (2 : ℝ) ^ l = 2 * (2 : ℝ) ^ (l - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hl]
      rw [pow_succ']
    rw [hpow2]
    ring
  rw [habs]
  have hi_pos : (0 : ℝ) < (i.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hl_pos : (0 : ℝ) < (l.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [div_le_div_iff₀ (mul_pos hi_pos hl_pos) hl_pos]
  calc ((m : ℝ) * ((m - i - 1).factorial : ℝ) * (2 : ℝ) ^ (l - 1)) * (l.factorial : ℝ)
      ≤ ((i.factorial : ℝ) * (m : ℝ) ^ l) * (l.factorial : ℝ) :=
        mul_le_mul_of_nonneg_right hreal_le hl_pos.le
    _ = (m : ℝ) ^ l * ((i.factorial : ℝ) * (l.factorial : ℝ)) := by ring

/-- Factorial upper bound on the extremal Chebyshev coefficient:
`|chebyshevTildeCoeff k l| ≤ (k : ℝ) ^ l / l!` for all `k, l : ℕ`. -/
theorem abs_chebyshevTildeCoeff_le (k l : ℕ) :
    |chebyshevTildeCoeff k l| ≤ (k : ℝ) ^ l / (l.factorial : ℝ) := by
  rcases Nat.eq_zero_or_pos l with rfl | hl_pos
  · simp
  rcases lt_or_ge k l with hkl | hlk
  · rw [chebyshevTildeCoeff_eq_zero_of_lt hkl, abs_zero]
    positivity
  let m := if Even (k - l) then k else k - 1
  have hmk : m ≤ k := by
    dsimp [m]
    split_ifs <;> omega
  have hlm : l ≤ m := by
    dsimp [m]
    split_ifs with hev
    · exact hlk
    · have hodd : Odd (k - l) := Nat.not_even_iff_odd.mp hev
      rcases hodd with ⟨r, hr⟩
      omega
  have hm_pos : 1 ≤ m := by omega
  have hm_even : Even (m - l) := by
    dsimp [m]
    split_ifs with hev
    · exact hev
    · have hodd : Odd (k - l) := Nat.not_even_iff_odd.mp hev
      rcases hodd with ⟨r, hr⟩
      exact ⟨r, by omega⟩
  have hcoeff : chebyshevTildeCoeff k l = chebyshevPowerCoeff m ((m - l) / 2) := by
    dsimp [m]
    split_ifs with hev
    · rw [chebyshevTildeCoeff_eq_of_even hlk hev,
        coeff_T_eq_chebyshevPowerCoeff (by omega) hlk hev]
    · have hodd : Odd (k - l) := Nat.not_even_iff_odd.mp hev
      have hk_pos : 1 ≤ k := by
        rcases hodd with ⟨r, hr⟩
        omega
      rw [chebyshevTildeCoeff_eq_of_odd hodd, show (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) by omega]
      exact coeff_T_eq_chebyshevPowerCoeff (by simpa [m, hev] using hm_pos)
        (by simpa [m, hev] using hlm) (by simpa [m, hev] using hm_even)
  rw [hcoeff]
  refine (abs_chebyshevPowerCoeff_le hl_pos hlm hm_even).trans ?_
  gcongr

end FactorialBound

/-! ### Section 3: V. A. Markov's Individual Coefficient Inequality -/

section MarkovCoefficientInequality

private lemma neg_one_pow_of_even {n : ℕ} (h : Even n) : (-1 : ℝ) ^ n = 1 := by
  rcases h with ⟨r, rfl⟩
  rw [← two_mul, pow_mul, neg_one_sq, one_pow]

private lemma neg_one_pow_of_odd {n : ℕ} (h : Odd n) : (-1 : ℝ) ^ n = -1 := by
  rcases h with ⟨r, rfl⟩
  rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]

private lemma coeff_comp_neg_X {R : Type*} [CommRing R] (p : R[X]) (j : ℕ) :
    (p.comp (-Polynomial.X)).coeff j = (-1 : R) ^ j * p.coeff j := by
  conv_lhs => rw [p.as_sum_range]
  simp_rw [← Polynomial.C_mul_X_pow_eq_monomial]
  rw [Polynomial.sum_comp, ← Polynomial.lcoeff_apply, map_sum]
  have hterm : ∀ i : ℕ,
      ((Polynomial.C (p.coeff i) * Polynomial.X ^ i).comp (-Polynomial.X)).coeff j =
        if j = i then (-1 : R) ^ i * p.coeff i else 0 := fun i ↦ by
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
      neg_pow, ← map_one Polynomial.C, ← map_neg Polynomial.C, ← map_pow Polynomial.C,
      Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs <;> ring
  simp_rw [Polynomial.lcoeff_apply, hterm]
  by_cases hj : j < p.natDegree + 1
  · rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [hij.symm]
    · intro hnot
      exact absurd (Finset.mem_range.mpr hj) hnot
  · have hzero : p.coeff j = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hzero, mul_zero]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hij : i ≠ j := by
      have := Finset.mem_range.mp hi
      omega
    simp [hij.symm]

private lemma exists_root_in_Ioo_of_mul_neg {f : ℝ[X]} {a b : ℝ} (hab : a < b)
    (hmul : f.eval a * f.eval b < 0) :
    ∃ r, a < r ∧ r < b ∧ f.eval r = 0 := by
  have ha0 : f.eval a ≠ 0 := fun h ↦ by simp [h] at hmul
  have hb0 : f.eval b ≠ 0 := fun h ↦ by simp [h] at hmul
  rcases lt_or_gt_of_ne ha0 with ha_neg | ha_pos
  · have hb_pos : 0 < f.eval b := by nlinarith
    obtain ⟨r, hr_mem, hre⟩ := intermediate_value_Icc hab.le f.continuous.continuousOn
      (⟨ha_neg.le, hb_pos.le⟩ : (0 : ℝ) ∈ Set.Icc (f.eval a) (f.eval b))
    have hra : r ≠ a := fun h ↦ ha0 (h ▸ hre)
    have hrb : r ≠ b := fun h ↦ hb0 (h ▸ hre)
    exact ⟨r, lt_of_le_of_ne hr_mem.1 hra.symm, lt_of_le_of_ne hr_mem.2 hrb, hre⟩
  · have hb_neg : f.eval b < 0 := by nlinarith
    obtain ⟨r, hr_mem, hre⟩ := intermediate_value_Icc' hab.le f.continuous.continuousOn
      (⟨hb_neg.le, ha_pos.le⟩ : (0 : ℝ) ∈ Set.Icc (f.eval b) (f.eval a))
    have hra : r ≠ a := fun h ↦ ha0 (h ▸ hre)
    have hrb : r ≠ b := fun h ↦ hb0 (h ▸ hre)
    exact ⟨r, lt_of_le_of_ne hr_mem.1 hra.symm, lt_of_le_of_ne hr_mem.2 hrb, hre⟩

private lemma degree_prod_X_sq_sub_C_le {ι : Type*} (s : Finset ι) (a : ι → ℝ) :
    (∏ j ∈ s, (Polynomial.X ^ 2 - Polynomial.C (a j))).degree ≤ ((2 * s.card : ℕ) : WithBot ℕ) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert j s hjs ih =>
    rw [Finset.prod_insert hjs, Finset.card_insert_of_notMem hjs]
    have hdeg1 : (Polynomial.X ^ 2 - Polynomial.C (a j)).degree ≤ 2 :=
      (Polynomial.degree_sub_le _ _).trans
        (max_le (Polynomial.degree_X_pow_le 2) (Polynomial.degree_C_le.trans (by simp)))
    refine (Polynomial.degree_mul_le _ _).trans ((add_le_add hdeg1 ih).trans ?_)
    norm_cast
    omega

private lemma prod_X_sq_sub_C_coeff_even_sign {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ j ∈ s, 0 < a j) :
    ∀ d ≤ s.card,
      0 < (-1 : ℝ) ^ (s.card - d) *
        (∏ j ∈ s, (Polynomial.X ^ 2 - Polynomial.C (a j))).coeff (2 * d) := by
  classical
  induction s using Finset.induction with
  | empty =>
    intro d hd
    have hd0 : d = 0 := Nat.le_zero.mp hd
    subst hd0
    simp
  | @insert j s hjs ih =>
    have ha_s : ∀ i ∈ s, 0 < a i := fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)
    have haj : 0 < a j := ha j (Finset.mem_insert_self j s)
    have ih' := ih ha_s
    intro d hd
    rw [Finset.prod_insert hjs, Finset.card_insert_of_notMem hjs]
    set G := ∏ i ∈ s, (Polynomial.X ^ 2 - Polynomial.C (a i))
    have hcoeff_mul : ∀ k : ℕ,
        ((Polynomial.X ^ 2 - Polynomial.C (a j)) * G).coeff k =
          (if 2 ≤ k then G.coeff (k - 2) else 0) - a j * G.coeff k := fun k ↦ by
      rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
    rcases d with _ | d
    · rw [Nat.sub_zero, mul_zero, hcoeff_mul 0]
      simp only [show ¬ 2 ≤ 0 by omega, ↓reduceIte, zero_sub, mul_neg]
      have h0 := ih' 0 (Nat.zero_le _)
      rw [Nat.sub_zero, mul_zero] at h0
      rw [pow_succ']
      nlinarith
    · have hd' : d ≤ s.card := by
        rw [Finset.card_insert_of_notMem hjs] at hd
        omega
      rw [show s.card + 1 - (d + 1) = s.card - d by omega, hcoeff_mul (2 * (d + 1))]
      simp only [show 2 ≤ 2 * (d + 1) by omega, ↓reduceIte,
        show 2 * (d + 1) - 2 = 2 * d by omega]
      have h1 := ih' d hd'
      rcases eq_or_lt_of_le hd' with rfl | hd_lt
      · have hzero : G.coeff (2 * (s.card + 1)) = 0 := by
          refine Polynomial.coeff_eq_zero_of_degree_lt ?_
          refine lt_of_le_of_lt (degree_prod_X_sq_sub_C_le s a) ?_
          norm_cast
          omega
        rw [hzero, mul_zero, sub_zero]
        exact h1
      · have h2 := ih' (d + 1) (by omega)
        rw [show s.card - d = (s.card - (d + 1)) + 1 by omega, pow_succ'] at h1 ⊢
        have hsum :
            -1 * (-1 : ℝ) ^ (s.card - (d + 1)) * (G.coeff (2 * d) - a j * G.coeff (2 * (d + 1))) =
              -1 * (-1 : ℝ) ^ (s.card - (d + 1)) * G.coeff (2 * d) +
                a j * ((-1 : ℝ) ^ (s.card - (d + 1)) * G.coeff (2 * (d + 1))) := by
          ring
        rw [hsum]
        exact add_pos h1 (mul_pos haj h2)

private lemma abs_coeff_le_of_degree_le_one {m l : ℕ} (hm : m ≤ 1) (hlm : l ≤ m)
    (heven : Even (m - l)) {Q : ℝ[X]} (hQdeg : Q.degree ≤ m)
    (hQbnd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |Q.eval x| ≤ 1) :
    |Q.coeff l| ≤ |(T ℝ m).coeff l| := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with rfl | rfl
  · have hl0 : l = 0 := Nat.le_zero.mp hlm
    subst hl0
    have hQconst : Q = Polynomial.C (Q.coeff 0) := Polynomial.eq_C_of_degree_le_zero hQdeg
    have h0 := hQbnd 0 (by norm_num)
    rw [hQconst, Polynomial.eval_C] at h0
    simpa using h0
  · have hl1 : l = 1 := by
      rcases heven with ⟨r, hr⟩
      omega
    subst hl1
    have hQ1 := Polynomial.eq_X_add_C_of_degree_le_one hQdeg
    have h1 := hQbnd 1 (by norm_num)
    have hm1 := hQbnd (-1) (by norm_num)
    rw [hQ1] at h1 hm1
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      mul_one, mul_neg] at h1 hm1
    have h2 : 2 * |Q.coeff 1| ≤ 2 := by
      calc 2 * |Q.coeff 1|
          = |(Q.coeff 1 + Q.coeff 0) - (-Q.coeff 1 + Q.coeff 0)| := by
            rw [show (Q.coeff 1 + Q.coeff 0) - (-Q.coeff 1 + Q.coeff 0) = 2 * Q.coeff 1 by ring,
              abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ ≤ |Q.coeff 1 + Q.coeff 0| + |-Q.coeff 1 + Q.coeff 0| := abs_sub _ _
        _ ≤ 1 + 1 := add_le_add h1 hm1
        _ = 2 := by norm_num
    simpa using (by linarith : |Q.coeff 1| ≤ 1)

private lemma exists_positive_roots_chebyshev_sub {m : ℕ} {Q : ℝ[X]}
    (hQbnd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |Q.eval x| ≤ 1) {lam : ℝ} (hlam : 1 < |lam|) :
    let f : ℝ[X] := Polynomial.C lam * T ℝ m - Q
    f ≠ 0 ∧ ∃ r : Fin (m / 2) → ℝ,
      (∀ j, 0 < r j) ∧ StrictAnti r ∧ ∀ j, f.eval (r j) = 0 := by
  intro f
  have hnode_sign : ∀ j ≤ m, 0 < lam * (-1 : ℝ) ^ j * f.eval (node m j) := fun j hj ↦ by
    have hTev : (T ℝ m).eval (node m j) = (-1 : ℝ) ^ j :=
      eval_T_real_node (Finset.mem_Iic.mpr hj)
    have hfev : f.eval (node m j) = lam * (-1 : ℝ) ^ j - Q.eval (node m j) := by
      simp [f, hTev]
    have hQev : |Q.eval (node m j)| ≤ 1 := hQbnd (node m j) node_mem_Icc
    have hsq : |lam| < lam ^ 2 := by
      have hpos : 0 < |lam| := zero_lt_one.trans hlam
      nlinarith [sq_abs lam]
    have hprod_eq :
        lam * (-1 : ℝ) ^ j * f.eval (node m j) =
          lam ^ 2 - lam * (-1 : ℝ) ^ j * Q.eval (node m j) := by
      rw [hfev, mul_sub, show lam * (-1 : ℝ) ^ j * (lam * (-1 : ℝ) ^ j) =
        lam ^ 2 * ((-1 : ℝ) ^ j) ^ 2 by ring, ← pow_mul, mul_comm j 2, pow_mul, neg_one_sq,
        one_pow, mul_one]
    have hbound : lam * (-1 : ℝ) ^ j * Q.eval (node m j) ≤ |lam| := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]
      exact mul_le_of_le_one_right (abs_nonneg lam) hQev
    linarith
  have hf_ne : f ≠ 0 := fun hf0 ↦ by
    have h0 := hnode_sign 0 (Nat.zero_le m)
    rw [hf0, Polynomial.eval_zero, mul_zero] at h0
    exact lt_irrefl 0 h0
  have hroot_exists :
      ∀ j : Fin (m / 2),
        ∃ r : ℝ, node m (j.val + 1) < r ∧ r < node m j.val ∧ f.eval r = 0 := fun j ↦ by
    have hj_lt : j.val < m / 2 := j.isLt
    have hj1_le : j.val + 1 ≤ m := by omega
    have hlt_node : node m (j.val + 1) < node m j.val :=
      node_lt hj1_le (Nat.lt_succ_self j.val)
    have hs1 := hnode_sign j.val (by omega)
    have hs2 := hnode_sign (j.val + 1) hj1_le
    have hmul_pos := mul_pos hs1 hs2
    have hneg_prod : f.eval (node m (j.val + 1)) * f.eval (node m j.val) < 0 := by
      have hid :
          (lam * (-1 : ℝ) ^ j.val * f.eval (node m j.val)) *
            (lam * (-1 : ℝ) ^ (j.val + 1) * f.eval (node m (j.val + 1))) =
            -(lam ^ 2 * (f.eval (node m (j.val + 1)) * f.eval (node m j.val))) := by
        rw [pow_succ]
        have hsq1 : ((-1 : ℝ) ^ j.val) ^ 2 = 1 := by
          rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
        calc lam * (-1 : ℝ) ^ j.val * f.eval (node m j.val) *
              (lam * ((-1 : ℝ) ^ j.val * (-1)) * f.eval (node m (j.val + 1)))
            = -(lam ^ 2 * (((-1 : ℝ) ^ j.val) ^ 2) *
                (f.eval (node m (j.val + 1)) * f.eval (node m j.val))) := by ring
          _ = _ := by rw [hsq1, mul_one]
      rw [hid] at hmul_pos
      have hlam_ne : lam ≠ 0 := fun h ↦ by
        rw [h, abs_zero] at hlam
        linarith
      have hlam2 : 0 < lam ^ 2 := sq_pos_of_ne_zero hlam_ne
      nlinarith
    exact exists_root_in_Ioo_of_mul_neg hlt_node hneg_prod
  choose r hr_lo hr_hi hr_root using hroot_exists
  have hr_pos : ∀ j : Fin (m / 2), 0 < r j := fun j ↦ by
    have hj_lt : j.val < m / 2 := j.isLt
    have hle_pi2 : ((j.val : ℝ) + 1) * Real.pi / (m : ℝ) ≤ Real.pi / 2 := by
      rw [div_le_div_iff₀ (Nat.cast_pos.mpr (by omega)) (by norm_num)]
      have hnat : 2 * (j.val + 1) ≤ m := by omega
      have hreal : 2 * ((j.val : ℝ) + 1) ≤ (m : ℝ) := by exact_mod_cast hnat
      nlinarith [Real.pi_pos]
    have hnn : 0 ≤ ((j.val : ℝ) + 1) * Real.pi / (m : ℝ) := by positivity
    have hcos_nn : 0 ≤ node m (j.val + 1) := by
      rw [node]
      push_cast
      exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hnn], hle_pi2⟩
    exact lt_of_le_of_lt hcos_nn (hr_lo j)
  have hr_anti : StrictAnti r := fun j₁ j₂ hj ↦ by
    have hle : node m j₂.val ≤ node m (j₁.val + 1) := by
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hj) with heq | hlt'
      · rw [Nat.succ_eq_add_one] at heq
        rw [heq]
      · exact (node_lt (by have := j₂.isLt; omega) hlt').le
    exact (hr_hi j₂).trans_le hle |>.trans (hr_lo j₁)
  exact ⟨hf_ne, r, hr_pos, hr_anti, hr_root⟩

private lemma coeff_ne_zero_of_sym_roots {m l : ℕ} (hlm : l ≤ m) (heven : Even (m - l))
    {f : ℝ[X]} (hf_ne : f ≠ 0) (hf_deg : f.degree ≤ m)
    (hf_sym : f.comp (-Polynomial.X) = Polynomial.C ((-1 : ℝ) ^ m) * f)
    {r : Fin (m / 2) → ℝ} (hr_pos : ∀ j, 0 < r j) (hr_anti : StrictAnti r)
    (hr_root : ∀ j, f.eval (r j) = 0) :
    f.coeff l ≠ 0 := by
  let S_pos : Finset ℝ := Finset.univ.image r
  let S_neg : Finset ℝ := S_pos.image Neg.neg
  have hSpos_pos : ∀ x ∈ S_pos, 0 < x := fun x hx ↦ by
    rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
    exact hr_pos j
  have hSneg_neg : ∀ x ∈ S_neg, x < 0 := fun x hx ↦ by
    rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
    exact neg_lt_zero.mpr (hSpos_pos y hy)
  have hdisj : Disjoint S_pos S_neg :=
    Finset.disjoint_left.mpr fun x hx1 hx2 ↦ not_lt_of_gt (hSpos_pos x hx1) (hSneg_neg x hx2)
  have h0_notMem : (0 : ℝ) ∉ S_pos ∪ S_neg := fun hmem ↦ by
    rcases Finset.mem_union.mp hmem with h1 | h2
    · exact (hSpos_pos 0 h1).ne' rfl
    · exact (hSneg_neg 0 h2).ne rfl
  have hSpos_card : S_pos.card = m / 2 := by
    rw [Finset.card_image_of_injective _ hr_anti.injective, Finset.card_fin]
  have hSneg_card : S_neg.card = m / 2 := by
    rw [Finset.card_image_of_injective _ neg_injective, hSpos_card]
  let S : Finset ℝ := if Odd m then insert 0 (S_pos ∪ S_neg) else S_pos ∪ S_neg
  have hS_card : S.card = m := by
    dsimp [S]
    split_ifs with hodd
    · rw [Finset.card_insert_of_notMem h0_notMem, Finset.card_union_of_disjoint hdisj,
        hSpos_card, hSneg_card]
      rcases hodd with ⟨q, rfl⟩
      omega
    · have hevm : Even m := Nat.not_odd_iff_even.mp hodd
      rw [Finset.card_union_of_disjoint hdisj, hSpos_card, hSneg_card]
      rcases hevm with ⟨q, rfl⟩
      omega
  have hf_eval_neg : ∀ x : ℝ, f.eval (-x) = (-1 : ℝ) ^ m * f.eval x := fun x ↦ by
    have h := congrArg (Polynomial.eval x) hf_sym
    simpa [Polynomial.eval_comp] using h
  have hS_roots : ∀ x ∈ S, f.eval x = 0 := fun x hx ↦ by
    have hmem_union : ∀ y ∈ S_pos ∪ S_neg, f.eval y = 0 := fun y hy ↦ by
      rcases Finset.mem_union.mp hy with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨j, _, rfl⟩
        exact hr_root j
      · rcases Finset.mem_image.mp h2 with ⟨z, hz, rfl⟩
        rcases Finset.mem_image.mp hz with ⟨j, _, rfl⟩
        rw [hf_eval_neg, hr_root j, mul_zero]
    dsimp [S] at hx
    split_ifs at hx with hodd
    · rcases Finset.mem_insert.mp hx with rfl | hy
      · have h0 := hf_eval_neg 0
        rw [neg_zero, hodd.neg_one_pow] at h0
        linarith
      · exact hmem_union x hy
    · exact hmem_union x hx
  have hroots_eq : f.roots = S.val :=
    Polynomial.roots_eq_of_degree_le_card_of_ne_zero hS_roots (by rw [hS_card]; exact hf_deg) hf_ne
  have hnat_deg_le : f.natDegree ≤ m := Polynomial.natDegree_le_of_degree_le hf_deg
  have hroots_card_le : f.roots.card ≤ f.natDegree := Polynomial.card_roots' f
  have hroots_card_eq : f.roots.card = f.natDegree := by
    have hcard : f.roots.card = m := by rw [hroots_eq, Finset.card_val, hS_card]
    omega
  have hfac := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hroots_card_eq
  have hprod_S :
      (f.roots.map fun a ↦ Polynomial.X - Polynomial.C a).prod =
        (∏ j : Fin (m / 2), (Polynomial.X ^ 2 - Polynomial.C (r j ^ 2))) *
          if Odd m then Polynomial.X else 1 := by
    rw [hroots_eq]
    change (∏ a ∈ S, (Polynomial.X - Polynomial.C a)) = _
    have hpair_prod :
        ∏ a ∈ S_pos ∪ S_neg, (Polynomial.X - Polynomial.C a) =
          ∏ j : Fin (m / 2), (Polynomial.X ^ 2 - Polynomial.C (r j ^ 2)) := by
      rw [Finset.prod_union hdisj, Finset.prod_image (fun x _ y _ h ↦ neg_injective h),
        ← Finset.prod_mul_distrib]
      have hmul :
          ∏ x ∈ S_pos, ((Polynomial.X - Polynomial.C x) * (Polynomial.X - Polynomial.C (-x))) =
            ∏ x ∈ S_pos, (Polynomial.X ^ 2 - Polynomial.C (x ^ 2)) := by
        refine Finset.prod_congr rfl fun x _ ↦ ?_
        rw [map_neg, map_pow]
        ring
      rw [hmul, Finset.prod_image (fun i _ j _ h ↦ hr_anti.injective h)]
    dsimp [S]
    split_ifs with hodd
    · rw [Finset.prod_insert h0_notMem, hpair_prod, map_zero, sub_zero, mul_comm]
    · rw [hpair_prod, mul_one]
  rw [hprod_S] at hfac
  set c : ℝ := f.leadingCoeff
  have hc_ne : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf_ne
  set G : ℝ[X] := ∏ j : Fin (m / 2), (Polynomial.X ^ 2 - Polynomial.C (r j ^ 2))
  have hG_sign :
      ∀ d ≤ (Finset.univ : Finset (Fin (m / 2))).card,
        0 < (-1 : ℝ) ^ ((Finset.univ : Finset (Fin (m / 2))).card - d) * G.coeff (2 * d) :=
    prod_X_sq_sub_C_coeff_even_sign Finset.univ (fun j ↦ r j ^ 2)
      (fun j _ ↦ sq_pos_of_pos (hr_pos j))
  have hd_le : l / 2 ≤ (Finset.univ : Finset (Fin (m / 2))).card := by
    rw [Finset.card_fin]
    omega
  have hG_ne : G.coeff (2 * (l / 2)) ≠ 0 := fun hz ↦ by
    have hpos := hG_sign (l / 2) hd_le
    rw [hz, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  by_cases hodd : Odd m
  · have hodd_l : Odd l := by
      rcases heven with ⟨q, hq⟩
      rcases hodd with ⟨t, ht⟩
      exact ⟨t - q, by omega⟩
    have hl_eq : l = 2 * (l / 2) + 1 := by
      rcases hodd_l with ⟨q, rfl⟩
      omega
    have hcoeff_f : f.coeff l = c * G.coeff (2 * (l / 2)) := by
      conv_lhs =>
        rw [← hfac]
        simp only [hodd, ↓reduceIte]
        rw [Polynomial.coeff_C_mul, hl_eq, Polynomial.coeff_mul_X]
    rw [hcoeff_f]
    exact mul_ne_zero hc_ne hG_ne
  · have heven_m : Even m := Nat.not_odd_iff_even.mp hodd
    have heven_l : Even l := by
      rcases heven with ⟨q, hq⟩
      rcases heven_m with ⟨t, ht⟩
      exact ⟨t - q, by omega⟩
    have hl_eq : l = 2 * (l / 2) := by
      rcases heven_l with ⟨q, rfl⟩
      omega
    have hcoeff_f : f.coeff l = c * G.coeff (2 * (l / 2)) := by
      rw [← hfac]
      simp only [hodd, ↓reduceIte]
      rw [mul_one, Polynomial.coeff_C_mul, ← hl_eq]
    rw [hcoeff_f]
    exact mul_ne_zero hc_ne hG_ne

private lemma abs_coeff_le_of_degree_le_even_sub {m l : ℕ} (hlm : l ≤ m) (heven : Even (m - l))
    {Q : ℝ[X]} (hQdeg : Q.degree ≤ m) (hQbnd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |Q.eval x| ≤ 1)
    (hQsym : Q.comp (-Polynomial.X) = Polynomial.C ((-1 : ℝ) ^ m) * Q) :
    |Q.coeff l| ≤ |(T ℝ m).coeff l| := by
  rcases le_or_gt m 1 with hm1 | hm2
  · exact abs_coeff_le_of_degree_le_one hm1 hlm heven hQdeg hQbnd
  by_contra hlt
  push Not at hlt
  have hTne : (T ℝ m).coeff l ≠ 0 := by
    rw [coeff_T_eq_chebyshevPowerCoeff (by omega) hlm heven]
    exact chebyshevPowerCoeff_ne_zero (by omega)
  set lam : ℝ := Q.coeff l / (T ℝ m).coeff l
  have hlam : 1 < |lam| := by
    rw [abs_div, one_lt_div (abs_pos.mpr hTne)]
    exact hlt
  set f : ℝ[X] := Polynomial.C lam * T ℝ m - Q
  have hf_deg : f.degree ≤ m := by
    refine (Polynomial.degree_sub_le _ _).trans (max_le ?_ hQdeg)
    refine (Polynomial.degree_mul_le _ _).trans ?_
    grw [Polynomial.degree_C_le, zero_add]
    simp
  have hf_coeff : f.coeff l = 0 := by
    simp only [f, Polynomial.coeff_sub, Polynomial.coeff_C_mul, lam]
    rw [div_mul_cancel₀ _ hTne, sub_self]
  have hf_sym : f.comp (-Polynomial.X) = Polynomial.C ((-1 : ℝ) ^ m) * f := by
    simp only [f, Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.Chebyshev.T_comp_neg_X, hQsym]
    ring
  obtain ⟨hf_ne, r, hr_pos, hr_anti, hr_root⟩ :=
    exists_positive_roots_chebyshev_sub hQbnd hlam
  exact coeff_ne_zero_of_sym_roots hlm heven hf_ne hf_deg hf_sym hr_pos hr_anti hr_root hf_coeff

private lemma abs_coeff_le_chebyshevTildeCoeff_one {k l : ℕ} (hl : l ≤ k)
    {P : ℝ[X]} (hPdeg : P.degree ≤ k) (hPbnd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |P.eval x| ≤ 1) :
    |P.coeff l| ≤ |chebyshevTildeCoeff k l| := by
  let m := if Even (k - l) then k else k - 1
  let Q : ℝ[X] := (1 / 2 : ℝ) • (P + ((-1 : ℝ) ^ l) • P.comp (-Polynomial.X))
  have hlm : l ≤ m := by
    dsimp [m]
    split_ifs with hev
    · exact hl
    · have hodd : Odd (k - l) := Nat.not_even_iff_odd.mp hev
      rcases hodd with ⟨r, hr⟩
      omega
  have hm_even : Even (m - l) := by
    dsimp [m]
    split_ifs with hev
    · exact hev
    · have hodd : Odd (k - l) := Nat.not_even_iff_odd.mp hev
      rcases hodd with ⟨r, hr⟩
      exact ⟨r, by omega⟩
  have hm_pow : (-1 : ℝ) ^ m = (-1 : ℝ) ^ l := by
    rcases hm_even with ⟨r, hr⟩
    rw [show m = l + 2 * r by omega, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
  have hQ_coeff : ∀ j : ℕ,
      Q.coeff j = (1 / 2 : ℝ) * (1 + (-1 : ℝ) ^ (l + j)) * P.coeff j := fun j ↦ by
    simp only [Q, AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_add, coeff_comp_neg_X,
      smul_eq_mul]
    rw [pow_add]
    ring
  have hQl : Q.coeff l = P.coeff l := by
    rw [hQ_coeff l, ← two_mul, pow_mul, neg_one_sq, one_pow]
    ring
  have hQdeg : Q.degree ≤ m := by
    rw [Polynomial.degree_le_iff_coeff_zero]
    intro j hj
    have hj_gt : m < j := WithBot.coe_lt_coe.mp hj
    rw [hQ_coeff j]
    dsimp [m] at hj_gt
    split_ifs at hj_gt with hev
    · have hPj : P.coeff j = 0 :=
        Polynomial.coeff_eq_zero_of_degree_lt (lt_of_le_of_lt hPdeg (WithBot.coe_lt_coe.mpr hj_gt))
      rw [hPj, mul_zero]
    · by_cases hjk : k < j
      · have hPj : P.coeff j = 0 :=
          Polynomial.coeff_eq_zero_of_degree_lt (lt_of_le_of_lt hPdeg (WithBot.coe_lt_coe.mpr hjk))
        rw [hPj, mul_zero]
      · have hjk_eq : j = k := by omega
        rw [hjk_eq]
        have hodd_kl : Odd (k - l) := Nat.not_even_iff_odd.mp hev
        have hodd_lk : Odd (l + k) := by
          rcases hodd_kl with ⟨r, hr⟩
          exact ⟨l + r, by omega⟩
        rw [neg_one_pow_of_odd hodd_lk]
        ring
  have hQbnd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |Q.eval x| ≤ 1 := fun x hx ↦ by
    have hnx : -x ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have h1 : |P.eval x| ≤ 1 := hPbnd x hx
    have h2 : |P.eval (-x)| ≤ 1 := hPbnd (-x) hnx
    have heval : Q.eval x = (1 / 2 : ℝ) * (P.eval x + (-1 : ℝ) ^ l * P.eval (-x)) := by
      simp only [Q, Polynomial.eval_smul, Polynomial.eval_add, Polynomial.eval_comp,
        Polynomial.eval_neg, Polynomial.eval_X, smul_eq_mul, one_div]
    rw [heval, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have htri : |P.eval x + (-1 : ℝ) ^ l * P.eval (-x)| ≤ 2 := by
      calc |P.eval x + (-1 : ℝ) ^ l * P.eval (-x)|
          ≤ |P.eval x| + |(-1 : ℝ) ^ l * P.eval (-x)| := abs_add_le _ _
        _ = |P.eval x| + |P.eval (-x)| := by
            rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        _ ≤ 1 + 1 := add_le_add h1 h2
        _ = 2 := by norm_num
    linarith
  have hQsym : Q.comp (-Polynomial.X) = Polynomial.C ((-1 : ℝ) ^ m) * Q := by
    ext j
    rw [coeff_comp_neg_X, Polynomial.coeff_C_mul, hQ_coeff j]
    by_cases hev : Even (l + j)
    · have hpow_eq : (-1 : ℝ) ^ j = (-1 : ℝ) ^ m := by
        rw [hm_pow]
        have hl_pow : ((-1 : ℝ) ^ l) ^ 2 = 1 := by
          rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
        calc (-1 : ℝ) ^ j
            = (-1 : ℝ) ^ j * ((-1 : ℝ) ^ l) ^ 2 := by rw [hl_pow, mul_one]
          _ = (-1 : ℝ) ^ (l + j) * (-1 : ℝ) ^ l := by rw [pow_add]; ring
          _ = 1 * (-1 : ℝ) ^ l := by rw [neg_one_pow_of_even hev]
          _ = (-1 : ℝ) ^ l := one_mul _
      rw [hpow_eq]
    · have hodd : Odd (l + j) := Nat.not_even_iff_odd.mp hev
      rw [neg_one_pow_of_odd hodd]
      ring
  have hres := abs_coeff_le_of_degree_le_even_sub hlm hm_even hQdeg hQbnd hQsym
  rw [hQl] at hres
  have htilde : chebyshevTildeCoeff k l = (T ℝ m).coeff l := by
    dsimp [m]
    split_ifs with hev
    · exact chebyshevTildeCoeff_eq_of_even hl hev
    · have hodd : Odd (k - l) := Nat.not_even_iff_odd.mp hev
      have hk_pos : 1 ≤ k := by
        rcases hodd with ⟨r, hr⟩
        omega
      rw [chebyshevTildeCoeff_eq_of_odd hodd, show (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) by omega]
  rwa [htilde]

/-- **V. A. Markov's individual coefficient inequality**: if `l ≤ k`, `P : ℝ[X]` has degree at
most `k`, `0 ≤ M`, and `|P.eval x| ≤ M` for all `x ∈ [-1, 1]`, then
`|P.coeff l| ≤ |chebyshevTildeCoeff k l| * M`. -/
theorem abs_coeff_le_chebyshevTildeCoeff {k l : ℕ} (hl : l ≤ k) {P : ℝ[X]}
    (hPdeg : P.degree ≤ k) {M : ℝ} (hM : 0 ≤ M)
    (hPbnd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |P.eval x| ≤ M) :
    |P.coeff l| ≤ |chebyshevTildeCoeff k l| * M := by
  rcases eq_or_lt_of_le hM with rfl | hM_pos
  · have hP0 : P = 0 := by
      refine Polynomial.eq_zero_of_infinite_isRoot P ?_
      refine (Set.Icc_infinite (by norm_num : (-1 : ℝ) < 1)).mono fun x hx ↦ ?_
      exact abs_nonpos_iff.mp (hPbnd x hx)
    simp [hP0]
  let P₁ : ℝ[X] := Polynomial.C M⁻¹ * P
  have hP₁_deg : P₁.degree ≤ k := by
    refine (Polynomial.degree_mul_le _ _).trans ?_
    grw [Polynomial.degree_C_le, zero_add, hPdeg]
  have hP₁_bnd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |P₁.eval x| ≤ 1 := fun x hx ↦ by
    simp only [P₁, Polynomial.eval_mul, Polynomial.eval_C, abs_mul,
      abs_of_pos (inv_pos.mpr hM_pos)]
    exact inv_mul_le_one_of_le₀ (hPbnd x hx) hM_pos.le
  have h1 := abs_coeff_le_chebyshevTildeCoeff_one hl hP₁_deg hP₁_bnd
  have hmul := mul_le_mul_of_nonneg_right h1 hM_pos.le
  have hlhs : |P₁.coeff l| * M = |P.coeff l| := by
    simp only [P₁, Polynomial.coeff_C_mul, abs_mul, abs_of_pos (inv_pos.mpr hM_pos)]
    field_simp [hM_pos.ne']
  rwa [hlhs] at hmul

end MarkovCoefficientInequality

/-! ### Section 4: Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Equality witness in V. A. Markov's coefficient inequality when `Even (k - l)`: `T ℝ k` attains
equality `|(T ℝ k).coeff l| = |chebyshevTildeCoeff k l| * 1`. -/
theorem abs_coeff_T_eq_chebyshevTildeCoeff {k l : ℕ} (hlk : l ≤ k) (heven : Even (k - l)) :
    |(T ℝ k).coeff l| = |chebyshevTildeCoeff k l| * 1 := by
  rw [chebyshevTildeCoeff_eq_of_even hlk heven, mul_one]

/-- Joint non-vacuity and sharpness witness for `abs_coeff_le_chebyshevTildeCoeff`: for every
`l ≤ k`, `T ℝ (if Even (k - l) then k else k - 1)` satisfies all hypotheses of the theorem and
attains exact equality. -/
theorem markovCoeff_extremal_nonvacuity (k l : ℕ) (hl : l ≤ k) :
    let m := if Even (k - l) then k else k - 1
    (T ℝ m).degree ≤ k ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, |(T ℝ m).eval x| ≤ 1) ∧
      |(T ℝ m).coeff l| = |chebyshevTildeCoeff k l| * 1 := by
  intro m
  have hm_le : m ≤ k := by
    dsimp [m]
    split_ifs <;> omega
  refine ⟨(degree_T_le m).trans (by exact_mod_cast hm_le), ?_, ?_⟩
  · intro x hx
    exact abs_eval_T_real_le_one m (abs_le.mpr (Set.mem_Icc.mp hx))
  · dsimp [m]
    split_ifs with hev
    · rw [chebyshevTildeCoeff_eq_of_even hl hev, mul_one]
    · have hodd : Odd (k - l) := Nat.not_even_iff_odd.mp hev
      have hk_pos : 1 ≤ k := by
        rcases hodd with ⟨r, hr⟩
        omega
      rw [chebyshevTildeCoeff_eq_of_odd hodd, show (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) by omega,
        mul_one]

/-- Concrete witness at `(k, l) = (3, 1)`: `T ℝ 3` has degree `≤ 3`, satisfies `|T ℝ 3| ≤ 1` on
`[-1, 1]`, and attains equality `|(T ℝ 3).coeff 1| = 3 = |chebyshevTildeCoeff 3 1| = 3 ^ 1 / 1!`
in both `abs_coeff_le_chebyshevTildeCoeff` and `abs_chebyshevTildeCoeff_le`. -/
theorem markovCoeff_witness_three_one :
    (T ℝ 3).degree ≤ (3 : ℕ) ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, |(T ℝ 3).eval x| ≤ 1) ∧
      |(T ℝ 3).coeff 1| = 3 ∧
      |chebyshevTildeCoeff 3 1| = 3 ∧
      |chebyshevTildeCoeff 3 1| = (3 : ℝ) ^ 1 / ((1 : ℕ).factorial : ℝ) := by
  have hT3 : T ℝ (3 : ℕ) = 4 * Polynomial.X ^ 3 - 3 * Polynomial.X := by
    have h := T_add_two ℝ 1
    rw [show (1 : ℤ) + 2 = ((3 : ℕ) : ℤ) by rfl, show (1 : ℤ) + 1 = 2 by rfl, T_two, T_one] at h
    rw [h]
    ring
  have hc1 : (T ℝ (3 : ℕ)).coeff 1 = -3 := by
    rw [hT3]
    simp
  have htilde : chebyshevTildeCoeff 3 1 = -3 := by
    rw [chebyshevTildeCoeff_eq_of_even (by omega) (by decide), hc1]
  refine ⟨(degree_T_le 3).trans le_rfl, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact abs_eval_T_real_le_one 3 (abs_le.mpr (Set.mem_Icc.mp hx))
  · simpa using congrArg abs hc1
  · rw [htilde]
    norm_num
  · rw [htilde]
    norm_num

/-- Sharpness witness for the degree hypothesis `P.degree ≤ k` in
`abs_coeff_le_chebyshevTildeCoeff`: `T ℝ 3` satisfies `|T ℝ 3| ≤ 1` on `[-1, 1]`, yet
`|(T ℝ 3).coeff 1| = 3 > 1 = |chebyshevTildeCoeff 2 1| * 1`. -/
theorem not_abs_coeff_T_three_le_chebyshevTildeCoeff_two_one :
    (∀ x ∈ Set.Icc (-1 : ℝ) 1, |(T ℝ 3).eval x| ≤ 1) ∧
      ¬ |(T ℝ 3).coeff 1| ≤ |chebyshevTildeCoeff 2 1| * 1 := by
  have hT3 : T ℝ 3 = 4 * Polynomial.X ^ 3 - 3 * Polynomial.X := by
    have h := T_add_two ℝ 1
    rw [show (1 : ℤ) + 2 = 3 by rfl, show (1 : ℤ) + 1 = 2 by rfl, T_two, T_one] at h
    rw [h]
    ring
  have hc1 : |(T ℝ 3).coeff 1| = 3 := by
    rw [hT3]
    simp
  have htilde : |chebyshevTildeCoeff 2 1| = 1 := by
    rw [chebyshevTildeCoeff_eq_of_odd (by decide)]
    simp
  refine ⟨fun x hx ↦ abs_eval_T_real_le_one 3 (abs_le.mpr (Set.mem_Icc.mp hx)), ?_⟩
  rw [hc1, htilde]
  norm_num

/-- Quantified sharpness counterexample showing `P.degree ≤ k` cannot be omitted from
`abs_coeff_le_chebyshevTildeCoeff`. -/
theorem not_forall_abs_coeff_le_chebyshevTildeCoeff_without_degree :
    ¬ ∀ (k l : ℕ), l ≤ k → ∀ (P : ℝ[X]) (M : ℝ), 0 ≤ M →
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, |P.eval x| ≤ M) →
      |P.coeff l| ≤ |chebyshevTildeCoeff k l| * M := by
  intro h
  have h21 := h 2 1 (by omega) (T ℝ 3) 1 zero_le_one
    not_abs_coeff_T_three_le_chebyshevTildeCoeff_two_one.1
  exact not_abs_coeff_T_three_le_chebyshevTildeCoeff_two_one.2 h21

end Witnesses

end Polynomial.Chebyshev
