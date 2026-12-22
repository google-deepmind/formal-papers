module

public import PaperLib.NumberTheory.Diophantine.KGeneralizedFibonacci.Basic
public import PaperLib.NumberTheory.Diophantine.KGeneralizedFibonacci.Roots
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Lagrange

/-!
# Binet Formulas, Bravo--Luca Bounds, and Dominant-Root Approximations

This module develops the analytic and algebraic Binet theory of the two-sided $k$-generalized
Fibonacci sequence `PaperLib.Int.kGenFib k n` ($F_n^{(k)}$) and $k$-generalized Lucas sequence
`PaperLib.Int.kGenLucas k n` ($L_n^{(k)}$) for all $k \ge 2$ and $n \in \mathbb{Z}$.

We define the generalized Binet weight function $f_k(x) = (x - 1) / (2 + (k + 1)(x - 2))$ over
$\mathbb{R}$ and $\mathbb{C}$, show $1/2 < f_k(\alpha_k) < 1$ at the dominant real root
$\alpha_k = \mathrm{PaperLib.Real.kGenFibDomRoot}\ k$ (with golden-ratio specialization
$f_2(\alpha_2) = \varphi / \sqrt{5}$), prove the Bravo--Luca exponential growth bounds
$\alpha_k^{n-1} \le L_n^{(k)} \le 2\alpha_k^n$ for $n \ge 0$, establish the exact two-sided
complex Binet formulas for $F_n^{(k)}$ and $L_n^{(k)}$ on all of $\mathbb{Z}$ via Lagrange
interpolation and the Euler trace identity, deduce the uniform dominant-root approximation
$|L_n^{(k)} - f_k(\alpha_k)(2\alpha_k - 1)\alpha_k^{n-1}| < 3/2$ for all $n \ge 2 - k$ via a
Möbius transformation, Vieta's root sum, and Cauchy--Schwarz, and prove the exponential proximity
estimate comparing the dominant Binet term to $3 \cdot 2^{n-2}$ for $2 - k \le n < 2^{k/2}$.

## Main declarations

- `PaperLib.Real.kGenFibWeight`, `PaperLib.Real.kGenFibWeight_def`,
  `PaperLib.Complex.kGenFibWeight`, `PaperLib.Complex.kGenFibWeight_def`,
  `PaperLib.Complex.kGenFibWeight_ofReal`, `PaperLib.Real.half_lt_kGenFibWeight_domRoot`,
  `PaperLib.Real.kGenFibWeight_domRoot_lt_one`, `PaperLib.Real.kGenFibWeight_domRoot_pos`,
  `PaperLib.Real.kGenFibWeight_two_domRoot`: generalized Binet weight function, real-to-complex
  compatibility, uniform bounds $(1/2, 1)$ at $\alpha_k$, and specialization at $k = 2$.
- `PaperLib.Real.kGenFibDomRoot_zpow_le_kGenLucas`,
  `PaperLib.Real.kGenLucas_le_two_mul_kGenFibDomRoot_zpow`,
  `PaperLib.Real.kGenFibDomRoot_pow_pred_le_kGenLucas`,
  `PaperLib.Real.kGenLucas_le_two_mul_kGenFibDomRoot_pow`: Bravo--Luca exponential growth bounds
  $\alpha_k^{n-1} \le L_n^{(k)} \le 2\alpha_k^n$.
- `PaperLib.Complex.kGenFib_eq_binetSum`, `PaperLib.Complex.kGenLucas_eq_binetSum`: two-sided
  complex Binet representations of $F_n^{(k)}$ and $L_n^{(k)}$ for all $k \ge 2$ and
  $n \in \mathbb{Z}$.
- `PaperLib.Real.abs_kGenLucas_sub_binet_lt_three_halves`: uniform dominant-root approximation
  $|L_n^{(k)} - f_k(\alpha_k)(2\alpha_k - 1)\alpha_k^{n-1}| < 3/2$ for $n \ge 2 - k$.
- `PaperLib.Real.abs_kGenLucas_binet_sub_three_mul_two_zpow_lt`: exponential proximity of the
  dominant Binet term $f_k(\alpha_k)(2\alpha_k - 1)\alpha_k^{n-1}$ to $3 \cdot 2^{n-2}$ in the
  regime $2 - k \le n < 2^{k/2}$.

## References

* Herbert Batte, Florian Luca, *The Discriminant of the Characteristic Polynomial of the $k$th
  Fibonacci sequence is not a member of the $k$th Lucas sequence*, arXiv:2504.02514 (2025)
  (source licensed under CC BY 4.0).
-/

public section

open _root_.Polynomial PaperLib.Polynomial

/-! ### Elementary natural-number power inequalities -/

private lemma two_mul_le_two_pow {k : ℕ} (hk : 2 ≤ k) : 2 * k ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have h4 : 4 ≤ 2 ^ k :=
      (by decide : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by omega) hk)
    calc
      2 * (k + 1) = 2 * k + 2 := by omega
      _ ≤ 2 ^ k + 2 ^ k := by omega
      _ = 2 ^ (k + 1) := by rw [pow_succ']; omega

private lemma four_mul_pred_le_two_pow {k : ℕ} (hk : 2 ≤ k) : 4 * (k - 1) ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have h4 : 4 ≤ 2 ^ k :=
      (by decide : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by omega) hk)
    calc
      4 * (k + 1 - 1) = 4 * (k - 1) + 4 := by omega
      _ ≤ 2 ^ k + 2 ^ k := by omega
      _ = 2 ^ (k + 1) := by rw [pow_succ']; omega

private lemma two_mul_succ_le_two_pow {k : ℕ} (hk : 4 ≤ k) : 2 * (k + 1) ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have h16 : 16 ≤ 2 ^ k :=
      (by decide : 16 ≤ 2 ^ 4).trans (Nat.pow_le_pow_right (by omega) hk)
    calc
      2 * (k + 1 + 1) = 2 * (k + 1) + 2 := by omega
      _ ≤ 2 ^ k + 2 ^ k := by omega
      _ = 2 ^ (k + 1) := by rw [pow_succ']; omega

private lemma sq_lt_four_mul_two_pow (k : ℕ) : k ^ 2 < 4 * 2 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    by_cases hk : k < 3
    · interval_cases k <;> decide
    · have : 3 ≤ k := by omega
      have hstep : (k + 1) ^ 2 ≤ 2 * k ^ 2 := by nlinarith
      calc
        (k + 1) ^ 2 ≤ 2 * k ^ 2 := hstep
        _ < 2 * (4 * 2 ^ k) := by omega
        _ = 4 * 2 ^ (k + 1) := by rw [pow_succ']; ring

private lemma pred_sq_le_two_pow {k : ℕ} (hk : 2 ≤ k) : (k - 1) ^ 2 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    by_cases hk4 : k < 4
    · interval_cases k <;> decide
    · have : 4 ≤ k := by omega
      have hstep : (k + 1 - 1) ^ 2 ≤ 2 * (k - 1) ^ 2 := by
        have h1 : 3 ≤ k - 1 := by omega
        have h2 : ((k - 1) + 1) ^ 2 ≤ 2 * (k - 1) ^ 2 := by nlinarith
        have h3 : k + 1 - 1 = (k - 1) + 1 := by omega
        rw [h3]
        exact h2
      calc
        (k + 1 - 1) ^ 2 ≤ 2 * (k - 1) ^ 2 := hstep
        _ ≤ 2 * 2 ^ k := by omega
        _ = 2 ^ (k + 1) := (pow_succ' 2 k).symm

/-! ### Generalized Binet weight function -/

namespace PaperLib.Real

/-- The generalized Binet weight function $f_k(x) = \frac{x - 1}{2 + (k + 1)(x - 2)}$ associated
with the $k$-generalized Fibonacci recurrence over $\mathbb{R}$. -/
noncomputable def kGenFibWeight (k : ℕ) (x : ℝ) : ℝ :=
  (x - 1) / (2 + ((k : ℝ) + 1) * (x - 2))

/-- Definitional unfolding of `PaperLib.Real.kGenFibWeight`. -/
theorem kGenFibWeight_def (k : ℕ) (x : ℝ) :
    kGenFibWeight k x = (x - 1) / (2 + ((k : ℝ) + 1) * (x - 2)) := by
  rw [kGenFibWeight]

/-- Strict lower bound `1 / 2 < PaperLib.Real.kGenFibWeight k (PaperLib.Real.kGenFibDomRoot k)`
for `2 ≤ k`. -/
theorem half_lt_kGenFibWeight_domRoot {k : ℕ} (hk : 2 ≤ k) :
    (1 / 2 : ℝ) < kGenFibWeight k (kGenFibDomRoot k) := by
  rw [kGenFibWeight_def]
  have hden : 0 < 2 + ((k : ℝ) + 1) * (kGenFibDomRoot k - 2) :=
    two_add_succ_mul_kGenFibDomRoot_sub_two_pos hk
  rw [div_lt_div_iff₀ two_pos hden, one_mul]
  have hlt2 : kGenFibDomRoot k < 2 := kGenFibDomRoot_lt_two hk
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have : 2 * (kGenFibDomRoot k - 1) - (2 + ((k : ℝ) + 1) * (kGenFibDomRoot k - 2)) =
      ((k : ℝ) - 1) * (2 - kGenFibDomRoot k) := by ring
  have hpos : 0 < ((k : ℝ) - 1) * (2 - kGenFibDomRoot k) :=
    mul_pos (by linarith) (sub_pos.mpr hlt2)
  linarith

/-- Strict positivity `0 < PaperLib.Real.kGenFibWeight k (PaperLib.Real.kGenFibDomRoot k)`
for `2 ≤ k`. -/
theorem kGenFibWeight_domRoot_pos {k : ℕ} (hk : 2 ≤ k) :
    0 < kGenFibWeight k (kGenFibDomRoot k) :=
  lt_trans (by norm_num) (half_lt_kGenFibWeight_domRoot hk)

/-- Strict upper bound `PaperLib.Real.kGenFibWeight k (PaperLib.Real.kGenFibDomRoot k) < 1`
for `2 ≤ k`. -/
theorem kGenFibWeight_domRoot_lt_one {k : ℕ} (hk : 2 ≤ k) :
    kGenFibWeight k (kGenFibDomRoot k) < 1 := by
  rw [kGenFibWeight_def]
  have hden : 0 < 2 + ((k : ℝ) + 1) * (kGenFibDomRoot k - 2) :=
    two_add_succ_mul_kGenFibDomRoot_sub_two_pos hk
  rw [div_lt_one hden]
  have hlow : 2 * (1 - (2 : ℝ)⁻¹ ^ k) < kGenFibDomRoot k := (kGenFibDomRoot_mem_Ioo hk).1
  have hdelta : 2 - kGenFibDomRoot k < 2 * (2 : ℝ)⁻¹ ^ k := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have h2k_le : 2 * (k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast two_mul_le_two_pow hk
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hk_delta : (k : ℝ) * (2 - kGenFibDomRoot k) < 1 := by
    calc
      (k : ℝ) * (2 - kGenFibDomRoot k)
          < (k : ℝ) * (2 * (2 : ℝ)⁻¹ ^ k) := mul_lt_mul_of_pos_left hdelta hk_pos
      _ = (2 * (k : ℝ)) / (2 : ℝ) ^ k := by rw [inv_pow]; ring
      _ ≤ 1 := (div_le_one h2k_pos).mpr h2k_le
  linarith

/-- Golden-ratio specialization
`PaperLib.Real.kGenFibWeight 2 (PaperLib.Real.kGenFibDomRoot 2) = φ / √5`. -/
theorem kGenFibWeight_two_domRoot :
    kGenFibWeight 2 (kGenFibDomRoot 2) = _root_.Real.goldenRatio / _root_.Real.sqrt 5 := by
  have hden_pos : 0 < 2 + ((2 : ℝ) + 1) * (_root_.Real.goldenRatio - 2) := by
    simpa [kGenFibDomRoot_two_eq_goldenRatio] using
      two_add_succ_mul_kGenFibDomRoot_sub_two_pos (k := 2) le_rfl
  have hsqrt_pos : 0 < _root_.Real.sqrt 5 := by positivity
  rw [kGenFibDomRoot_two_eq_goldenRatio, kGenFibWeight_def]
  simp only [Nat.cast_ofNat]
  rw [div_eq_div_iff hden_pos.ne' hsqrt_pos.ne']
  have : _root_.Real.sqrt 5 ^ 2 = 5 := _root_.Real.sq_sqrt (by norm_num)
  have hphi : 2 * _root_.Real.goldenRatio = 1 + _root_.Real.sqrt 5 := by
    rw [_root_.Real.goldenRatio]
    ring
  nlinarith [_root_.Real.goldenRatio_sq]

end PaperLib.Real

namespace PaperLib.Complex

/-- The generalized Binet weight function $f_k(z) = \frac{z - 1}{2 + (k + 1)(z - 2)}$ associated
with the $k$-generalized Fibonacci recurrence over $\mathbb{C}$. -/
noncomputable def kGenFibWeight (k : ℕ) (z : ℂ) : ℂ :=
  (z - 1) / (2 + ((k : ℂ) + 1) * (z - 2))

/-- Definitional unfolding of `PaperLib.Complex.kGenFibWeight`. -/
theorem kGenFibWeight_def (k : ℕ) (z : ℂ) :
    kGenFibWeight k z = (z - 1) / (2 + ((k : ℂ) + 1) * (z - 2)) := by
  rw [kGenFibWeight]

/-- Compatibility of `PaperLib.Complex.kGenFibWeight` with real inputs. -/
@[simp]
theorem kGenFibWeight_ofReal (k : ℕ) (x : ℝ) :
    kGenFibWeight k (x : ℂ) = (PaperLib.Real.kGenFibWeight k x : ℂ) := by
  rw [kGenFibWeight_def, PaperLib.Real.kGenFibWeight_def]
  push_cast
  rfl

end PaperLib.Complex

/-! ### Bravo--Luca exponential growth bounds -/

private lemma sum_Icc_kGenFibDomRoot_zpow {k : ℕ} (hk : 2 ≤ k) (r : ℤ) :
    ∑ i ∈ Finset.Icc (1 : ℤ) (k : ℤ), PaperLib.Real.kGenFibDomRoot k ^ (r - i) =
      PaperLib.Real.kGenFibDomRoot k ^ r := by
  set α : ℝ := PaperLib.Real.kGenFibDomRoot k
  have hα_ne : α ≠ 0 := (PaperLib.Real.kGenFibDomRoot_pos hk).ne'
  have hbij : ∑ i ∈ Finset.Icc (1 : ℤ) (k : ℤ), α ^ (r - i) =
      ∑ j ∈ Finset.range k, α ^ (r - (k : ℤ)) * α ^ j := by
    refine Finset.sum_bij (fun i _ ↦ ((k : ℤ) - i).toNat)
      (fun i hi ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hi; omega))
      (fun i₁ hi₁ i₂ hi₂ h ↦ by
        have h1 := Finset.mem_Icc.mp hi₁
        have h2 := Finset.mem_Icc.mp hi₂
        omega)
      (fun j hj ↦ ⟨(k : ℤ) - (j : ℤ), Finset.mem_Icc.mpr (by
        have := Finset.mem_range.mp hj; omega), by
        have := Finset.mem_range.mp hj; omega⟩)
      (fun i hi ↦ ?_)
    have hi_mem := Finset.mem_Icc.mp hi
    rw [← zpow_natCast α ((k : ℤ) - i).toNat, ← zpow_add₀ hα_ne]
    congr 1
    omega
  rw [hbij, ← Finset.mul_sum, ← PaperLib.Real.kGenFibDomRoot_pow_eq_sum hk, ← zpow_natCast α k,
    ← zpow_add₀ hα_ne, sub_add_cancel]

private lemma three_eighths_lt_domRoot_div_two_pow {k m : ℕ} (hk : 2 ≤ k) (hmk : m ≤ k) :
    (3 / 8 : ℝ) < (PaperLib.Real.kGenFibDomRoot k / 2) ^ m := by
  set α : ℝ := PaperLib.Real.kGenFibDomRoot k
  have hα_low : 2 * (1 - (2 : ℝ)⁻¹ ^ k) < α := (PaperLib.Real.kGenFibDomRoot_mem_Ioo hk).1
  have hα_lt2 : α < 2 := PaperLib.Real.kGenFibDomRoot_lt_two hk
  have hα_pos : 0 < α := PaperLib.Real.kGenFibDomRoot_pos hk
  have hbase_lt : 1 - (2 : ℝ)⁻¹ ^ k < α / 2 := by linarith
  have hbase_pos : 0 < 1 - (2 : ℝ)⁻¹ ^ k := by
    have hpow : (2 : ℝ)⁻¹ ^ k ≤ (2 : ℝ)⁻¹ ^ 2 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
    linarith [show (2 : ℝ)⁻¹ ^ 2 = (1 / 4 : ℝ) by norm_num]
  have hge : (-2 : ℝ) ≤ -(2 : ℝ)⁻¹ ^ k := by
    have : (2 : ℝ)⁻¹ ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have hbern : 1 + (k : ℝ) * (-(2 : ℝ)⁻¹ ^ k) ≤ (1 + (-(2 : ℝ)⁻¹ ^ k)) ^ k :=
    one_add_mul_le_pow hge k
  have h2k_le : 2 * (k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast two_mul_le_two_pow hk
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hmul_le : (k : ℝ) * (2 : ℝ)⁻¹ ^ k ≤ 1 / 2 := by
    rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ h2k_pos]
    linarith
  have hhalf_le : (1 / 2 : ℝ) ≤ (1 - (2 : ℝ)⁻¹ ^ k) ^ k := by
    have hsub : 1 - (2 : ℝ)⁻¹ ^ k = 1 + (-(2 : ℝ)⁻¹ ^ k) := sub_eq_add_neg _ _
    rw [hsub]
    linarith
  have hpow_k : (1 - (2 : ℝ)⁻¹ ^ k) ^ k < (α / 2) ^ k :=
    pow_lt_pow_left₀ hbase_lt hbase_pos.le (by omega)
  have hpow_le : (α / 2) ^ k ≤ (α / 2) ^ m :=
    pow_le_pow_of_le_one (by positivity) (by linarith) hmk
  linarith

namespace PaperLib.Real

/-- Bravo--Luca lower bound
`PaperLib.Real.kGenFibDomRoot k ^ (n - 1) ≤ (PaperLib.Int.kGenLucas k n : ℝ)` for all `2 ≤ k`
and `0 ≤ n`. -/
theorem kGenFibDomRoot_zpow_le_kGenLucas {k : ℕ} (hk : 2 ≤ k) {n : ℤ} (hn : 0 ≤ n) :
    kGenFibDomRoot k ^ (n - 1) ≤ (PaperLib.Int.kGenLucas k n : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = (m : ℤ) := ⟨n.toNat, by omega⟩
  clear hn
  set α : ℝ := kGenFibDomRoot k
  have hα1 : 1 < α := one_lt_kGenFibDomRoot hk
  have hα_lt2 : α < 2 := kGenFibDomRoot_lt_two hk
  have hα_pos : 0 < α := kGenFibDomRoot_pos hk
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm0 : m = 0
    · subst hm0
      simp only [Nat.cast_zero, zero_sub, zpow_neg_one, PaperLib.Int.kGenLucas_zero hk,
        _root_.Int.cast_ofNat]
      have hinv : α⁻¹ < 1 := inv_lt_one_of_one_lt₀ hα1
      linarith
    · by_cases hm1 : m = 1
      · subst hm1
        simp [PaperLib.Int.kGenLucas_one hk]
      · by_cases hmk : m ≤ k
        · have hm2 : 2 ≤ m := by omega
          rw [PaperLib.Int.kGenLucas_eq_three_mul_two_pow hk hm2 hmk]
          push_cast
          have hexp : (m : ℤ) - 1 = ((m - 1 : ℕ) : ℤ) := by omega
          rw [hexp, zpow_natCast]
          have hpow_lt : α ^ (m - 1) ≤ (2 : ℝ) ^ (m - 1) :=
            pow_le_pow_left₀ hα_pos.le hα_lt2.le (m - 1)
          have h2pow : (2 : ℝ) ^ (m - 1) = 2 * (2 : ℝ) ^ (m - 2) := by
            rw [show m - 1 = (m - 2) + 1 by omega, pow_succ']
          have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (m - 2) := by positivity
          linarith
        · have hrec := PaperLib.Int.kGenLucas_eq_sum hk (m : ℤ)
          rw [hrec]
          push_cast
          rw [← sum_Icc_kGenFibDomRoot_zpow hk ((m : ℤ) - 1)]
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hi_mem := Finset.mem_Icc.mp hi
          have hsub_nonneg : 0 ≤ (m : ℤ) - i := by omega
          have hsub_lt : ((m : ℤ) - i).toNat < m := by omega
          have hsub_eq : ((((m : ℤ) - i).toNat : ℕ) : ℤ) = (m : ℤ) - i := by omega
          have hih := ih ((m : ℤ) - i).toNat hsub_lt
          rw [hsub_eq] at hih
          simpa only [sub_right_comm] using hih

/-- Bravo--Luca upper bound
`(PaperLib.Int.kGenLucas k n : ℝ) ≤ 2 * PaperLib.Real.kGenFibDomRoot k ^ n` for all `2 ≤ k`
and `0 ≤ n`. -/
theorem kGenLucas_le_two_mul_kGenFibDomRoot_zpow {k : ℕ} (hk : 2 ≤ k) {n : ℤ} (hn : 0 ≤ n) :
    (PaperLib.Int.kGenLucas k n : ℝ) ≤ 2 * kGenFibDomRoot k ^ n := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = (m : ℤ) := ⟨n.toNat, by omega⟩
  clear hn
  set α : ℝ := kGenFibDomRoot k
  have hα1 : 1 < α := one_lt_kGenFibDomRoot hk
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm0 : m = 0
    · subst hm0
      simp [PaperLib.Int.kGenLucas_zero hk]
    · by_cases hm1 : m = 1
      · subst hm1
        simp only [Nat.cast_one, PaperLib.Int.kGenLucas_one hk, _root_.Int.cast_one, zpow_one]
        linarith
      · by_cases hmk : m ≤ k
        · have hm2 : 2 ≤ m := by omega
          rw [PaperLib.Int.kGenLucas_eq_three_mul_two_pow hk hm2 hmk]
          push_cast
          rw [zpow_natCast]
          have h38 : (3 / 8 : ℝ) < (α / 2) ^ m := three_eighths_lt_domRoot_div_two_pow hk hmk
          have h2m_pos : (0 : ℝ) < 2 * (2 : ℝ) ^ m := by positivity
          have hmul := mul_lt_mul_of_pos_right h38 h2m_pos
          have hlhs : (3 / 8 : ℝ) * (2 * (2 : ℝ) ^ m) = 3 * (2 : ℝ) ^ (m - 2) := by
            have hm_split : (2 : ℝ) ^ m = 4 * (2 : ℝ) ^ (m - 2) := by
              conv_lhs => rw [show m = (m - 2) + 2 by omega]
              rw [pow_add]
              ring
            rw [hm_split]
            ring
          have hrhs : (α / 2) ^ m * (2 * (2 : ℝ) ^ m) = 2 * α ^ m := by
            rw [div_pow]
            have h2m_ne : (2 : ℝ) ^ m ≠ 0 := by positivity
            field_simp [h2m_ne]
          linarith
        · have hrec := PaperLib.Int.kGenLucas_eq_sum hk (m : ℤ)
          rw [hrec]
          push_cast
          calc
            ∑ i ∈ Finset.Icc (1 : ℤ) (k : ℤ), (PaperLib.Int.kGenLucas k ((m : ℤ) - i) : ℝ)
                ≤ ∑ i ∈ Finset.Icc (1 : ℤ) (k : ℤ), 2 * α ^ ((m : ℤ) - i) := by
                  refine Finset.sum_le_sum fun i hi ↦ ?_
                  have hi_mem := Finset.mem_Icc.mp hi
                  have hsub_lt : ((m : ℤ) - i).toNat < m := by omega
                  have hsub_eq : ((((m : ℤ) - i).toNat : ℕ) : ℤ) = (m : ℤ) - i := by omega
                  have hih := ih ((m : ℤ) - i).toNat hsub_lt
                  rwa [hsub_eq] at hih
            _ = 2 * ∑ i ∈ Finset.Icc (1 : ℤ) (k : ℤ), α ^ ((m : ℤ) - i) := by
                  rw [Finset.mul_sum]
            _ = 2 * α ^ (m : ℤ) := by rw [sum_Icc_kGenFibDomRoot_zpow hk (m : ℤ)]

/-- Natural-number exponent Bravo--Luca lower bound
`α_k ^ (n - 1) ≤ (PaperLib.Int.kGenLucas k n : ℝ)` for `2 ≤ k` and `1 ≤ n`. -/
theorem kGenFibDomRoot_pow_pred_le_kGenLucas {k : ℕ} (hk : 2 ≤ k) {n : ℕ} (hn : 1 ≤ n) :
    kGenFibDomRoot k ^ (n - 1) ≤ (PaperLib.Int.kGenLucas k n : ℝ) := by
  have h := kGenFibDomRoot_zpow_le_kGenLucas hk (n := (n : ℤ)) (by omega)
  have hexp : (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) := by omega
  rwa [hexp, zpow_natCast] at h

/-- Natural-number exponent Bravo--Luca upper bound
`(PaperLib.Int.kGenLucas k n : ℝ) ≤ 2 * α_k ^ n` for `2 ≤ k` and `n : ℕ`. -/
theorem kGenLucas_le_two_mul_kGenFibDomRoot_pow {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    (PaperLib.Int.kGenLucas k n : ℝ) ≤ 2 * kGenFibDomRoot k ^ n := by
  simpa only [zpow_natCast] using
    kGenLucas_le_two_mul_kGenFibDomRoot_zpow hk (n := (n : ℤ)) (by omega)

end PaperLib.Real

/-! ### Two-sided complex Binet formulas -/

private lemma eq_of_kGenRec_eq_on_init_complex {k : ℕ} (hk : 1 ≤ k) {u v : ℤ → ℂ}
    (hu : ∀ n : ℤ, u n = ∑ i ∈ Finset.Icc (1 : ℤ) (k : ℤ), u (n - i))
    (hv : ∀ n : ℤ, v n = ∑ i ∈ Finset.Icc (1 : ℤ) (k : ℤ), v (n - i))
    (hinit : ∀ n ∈ Finset.Icc (2 - (k : ℤ)) 1, u n = v n) (n : ℤ) :
    u n = v n := by
  have hsplit_top (w : ℤ → ℂ) :
      ∑ i ∈ Finset.Icc (1 : ℤ) (k : ℤ), w i =
        (∑ i ∈ Finset.Ico (1 : ℤ) (k : ℤ), w i) + w (k : ℤ) := by
    have hIcc : Finset.Icc (1 : ℤ) (k : ℤ) =
        insert (k : ℤ) (Finset.Ico (1 : ℤ) (k : ℤ)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [hIcc, Finset.sum_insert (by simp), add_comm]
  by_cases hn_ge : 2 - (k : ℤ) ≤ n
  · by_cases hn1 : n ≤ 1
    · exact hinit n (Finset.mem_Icc.mpr ⟨hn_ge, hn1⟩)
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = (m : ℤ) + 2 := ⟨(n - 2).toNat, by omega⟩
      clear hn_ge hn1
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        rw [hu ((m : ℤ) + 2), hv ((m : ℤ) + 2)]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi_mem := Finset.mem_Icc.mp hi
        by_cases hle1 : (m : ℤ) + 2 - i ≤ 1
        · exact hinit _ (Finset.mem_Icc.mpr ⟨by omega, hle1⟩)
        · have hm' : ((m : ℤ) + 2 - i - 2).toNat < m := by omega
          have hEq : ((((m : ℤ) + 2 - i - 2).toNat : ℕ) : ℤ) + 2 = (m : ℤ) + 2 - i := by omega
          rw [← hEq]
          exact ih ((m : ℤ) + 2 - i - 2).toNat hm'
  · obtain ⟨t, ht_eq⟩ : ∃ t : ℕ, 1 - (k : ℤ) - n = (t : ℤ) :=
      ⟨(1 - (k : ℤ) - n).toNat, by omega⟩
    have hn_eq : n = 1 - (k : ℤ) - (t : ℤ) := by omega
    subst hn_eq
    clear hn_ge ht_eq
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      have back_eq (w : ℤ → ℂ)
          (hw : ∀ x : ℤ, w x = ∑ i ∈ Finset.Icc (1 : ℤ) (k : ℤ), w (x - i)) (x : ℤ) :
          w x = w (x + (k : ℤ)) - ∑ i ∈ Finset.Ico (1 : ℤ) (k : ℤ), w (x + (k : ℤ) - i) := by
        have hstep := hw (x + (k : ℤ))
        rw [hsplit_top (fun i ↦ w (x + (k : ℤ) - i)), add_sub_cancel_right] at hstep
        exact eq_sub_of_add_eq' hstep.symm
      rw [back_eq u hu, back_eq v hv]
      have hterm : ∀ x : ℤ, x ≤ 1 → (1 - (k : ℤ) - x).toNat < t → u x = v x := by
        intro x hx1 hxt
        by_cases hx_ge : 2 - (k : ℤ) ≤ x
        · exact hinit x (Finset.mem_Icc.mpr ⟨hx_ge, hx1⟩)
        · have hsub : 1 - (k : ℤ) - ((1 - (k : ℤ) - x).toNat : ℤ) = x := by omega
          rw [← hsub]
          exact ih (1 - (k : ℤ) - x).toNat hxt
      have hx0 :
          u (1 - (k : ℤ) - (t : ℤ) + (k : ℤ)) = v (1 - (k : ℤ) - (t : ℤ) + (k : ℤ)) := by
        by_cases hx_ge : 2 - (k : ℤ) ≤ 1 - (k : ℤ) - (t : ℤ) + (k : ℤ)
        · exact hinit _ (Finset.mem_Icc.mpr ⟨hx_ge, by omega⟩)
        · exact hterm _ (by omega) (by omega)
      have hsum :
          ∑ i ∈ Finset.Ico (1 : ℤ) (k : ℤ), u (1 - (k : ℤ) - (t : ℤ) + (k : ℤ) - i) =
            ∑ i ∈ Finset.Ico (1 : ℤ) (k : ℤ), v (1 - (k : ℤ) - (t : ℤ) + (k : ℤ) - i) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi_mem := Finset.mem_Ico.mp hi
        by_cases hxi : 2 - (k : ℤ) ≤ 1 - (k : ℤ) - (t : ℤ) + (k : ℤ) - i
        · exact hinit _ (Finset.mem_Icc.mpr ⟨hxi, by omega⟩)
        · exact hterm _ (by omega) (by omega)
      rw [hx0, hsum]

private lemma sub_one_mul_derivative_kGenFibCharPoly_eval {k : ℕ} (hk : 2 ≤ k) {z : ℂ}
    (hz : ((kGenFibCharPoly k).map (Int.castRingHom ℂ)).IsRoot z) :
    (z - 1) * ((kGenFibCharPoly k).map (Int.castRingHom ℂ)).derivative.eval z =
      z ^ (k - 1) * (2 + ((k : ℂ) + 1) * (z - 2)) := by
  set g : ℂ[X] := (kGenFibCharPoly k).map (Int.castRingHom ℂ)
  have hcomp : (X - 1 : ℂ[X]) * g = X ^ (k + 1) - 2 * X ^ k + 1 := by
    have hmap := congrArg (Polynomial.map (Int.castRingHom ℂ)) (X_sub_one_mul_kGenFibCharPoly k)
    simpa [g, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow,
      Polynomial.map_ofNat, Polynomial.map_X, Polynomial.map_one] using hmap
  have hderiv := congrArg Polynomial.derivative hcomp
  have hlhs : ((X - 1 : ℂ[X]) * g).derivative = g + (X - 1) * g.derivative := by
    rw [derivative_mul, derivative_sub, derivative_X, derivative_one, sub_zero, one_mul]
  have hrhs : (X ^ (k + 1) - 2 * X ^ k + 1 : ℂ[X]).derivative =
      C ((k : ℂ) + 1) * X ^ k - C (2 * (k : ℂ)) * X ^ (k - 1) := by
    rw [derivative_add, derivative_sub, derivative_one, add_zero, derivative_X_pow,
      show (2 : ℂ[X]) = C (2 : ℂ) from (map_ofNat C 2).symm, derivative_C_mul, derivative_X_pow,
      Nat.add_sub_cancel]
    push_cast
    rw [C_mul]
    ring
  rw [hlhs, hrhs] at hderiv
  have heval := congrArg (Polynomial.eval z) hderiv
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_one,
    IsRoot.def.mp hz, zero_add] at heval
  rw [heval]
  have hzpow : z ^ k = z ^ (k - 1) * z := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  rw [hzpow]
  ring

private lemma kGenFibWeight_eq_pow_div_derivative {k : ℕ} (hk : 2 ≤ k) {z : ℂ}
    (hz : ((kGenFibCharPoly k).map (Int.castRingHom ℂ)).IsRoot z) :
    PaperLib.Complex.kGenFibWeight k z =
      z ^ (k - 1) / ((kGenFibCharPoly k).map (Int.castRingHom ℂ)).derivative.eval z := by
  have heq := sub_one_mul_derivative_kGenFibCharPoly_eval hk hz
  have hz_ne : z ≠ 0 := PaperLib.Complex.isRoot_kGenFibCharPoly_ne_zero k hz
  have hden_ne : 2 + ((k : ℂ) + 1) * (z - 2) ≠ 0 :=
    PaperLib.Complex.two_add_succ_mul_sub_two_ne_zero_of_isRoot_kGenFibCharPoly hk hz
  have hrhs_ne : z ^ (k - 1) * (2 + ((k : ℂ) + 1) * (z - 2)) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hz_ne) hden_ne
  have hderiv_ne : ((kGenFibCharPoly k).map (Int.castRingHom ℂ)).derivative.eval z ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at heq
    exact hrhs_ne heq.symm
  rw [PaperLib.Complex.kGenFibWeight_def, div_eq_div_iff hden_ne hderiv_ne]
  exact heq

private lemma eval_derivative_prod_X_sub_C {s : Finset ℂ} {z : ℂ} (hz : z ∈ s) :
    (∏ w ∈ s, (X - C w)).derivative.eval z = ∏ w ∈ s.erase z, (z - w) := by
  rw [← Finset.mul_prod_erase s (fun w ↦ (X - C w : ℂ[X])) hz, derivative_mul, derivative_X_sub_C,
    one_mul, eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero,
    eval_prod]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  simp

private lemma euler_trace_kGenFibCharPoly {k : ℕ} (hk : 2 ≤ k) {m : ℕ} (hm : m < k) :
    ∑ z ∈ (⟨((kGenFibCharPoly k).map (Int.castRingHom ℂ)).roots,
        nodup_roots_kGenFibCharPoly hk⟩ : Finset ℂ),
      z ^ m / ((kGenFibCharPoly k).map (Int.castRingHom ℂ)).derivative.eval z =
      if m = k - 1 then 1 else 0 := by
  classical
  set g : ℂ[X] := (kGenFibCharPoly k).map (Int.castRingHom ℂ)
  set s : Finset ℂ := ⟨g.roots, nodup_roots_kGenFibCharPoly hk⟩
  have hg_mon : g.Monic := (monic_kGenFibCharPoly k).map _
  have hg_deg : g.natDegree = k :=
    ((monic_kGenFibCharPoly k).natDegree_map _).trans (natDegree_kGenFibCharPoly k)
  have hs_card : s.card = k := by
    change g.roots.card = k
    rw [(IsAlgClosed.splits g).natDegree_eq_card_roots.symm, hg_deg]
  have hg_prod : ∏ w ∈ s, (X - C w) = g := by
    have hcard : g.roots.card = g.natDegree :=
      (IsAlgClosed.splits g).natDegree_eq_card_roots.symm
    simpa [s, Finset.prod_mk] using prod_multiset_X_sub_C_of_monic_of_roots_card_eq hg_mon hcard
  have hdeg_lt : (X ^ m : ℂ[X]).degree < (s.card : WithBot ℕ) := by
    rw [degree_X_pow, hs_card]
    exact_mod_cast hm
  have hinterp : (X ^ m : ℂ[X]) =
      Lagrange.interpolate s id (fun z ↦ (X ^ m : ℂ[X]).eval z) :=
    Lagrange.eq_interpolate (Set.injOn_id (s : Set ℂ)) hdeg_lt
  rw [Lagrange.interpolate_eq_sum] at hinterp
  have hcoeff := congrArg (fun p : ℂ[X] ↦ p.coeff (k - 1)) hinterp
  rw [coeff_X_pow, finsetSum_coeff] at hcoeff
  have hsum_eq :
      ∑ z ∈ s, (C ((X ^ m : ℂ[X]).eval z / ∏ w ∈ s.erase z, (id z - id w)) *
          ∏ w ∈ s.erase z, (X - C (id w))).coeff (k - 1) =
        ∑ z ∈ s, z ^ m / g.derivative.eval z := by
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    have hq_mon : (∏ w ∈ s.erase z, (X - C w : ℂ[X])).Monic :=
      monic_prod_of_monic _ _ fun w _ ↦ monic_X_sub_C w
    have hq_deg : (∏ w ∈ s.erase z, (X - C w : ℂ[X])).natDegree = k - 1 := by
      rw [natDegree_prod_of_monic _ _ fun w _ ↦ monic_X_sub_C w]
      simp [Finset.card_erase_of_mem hz, hs_card]
    have hq_coeff : (∏ w ∈ s.erase z, (X - C w : ℂ[X])).coeff (k - 1) = 1 := by
      rw [← hq_deg, coeff_natDegree, hq_mon.leadingCoeff]
    simp only [id_eq, eval_pow, eval_X, coeff_C_mul, hq_coeff, mul_one]
    rw [← hg_prod, eval_derivative_prod_X_sub_C hz]
  rw [hsum_eq] at hcoeff
  rw [← hcoeff]
  by_cases hmk : m = k - 1
  · subst hmk; simp
  · have hne : k - 1 ≠ m := fun h ↦ hmk h.symm
    simp [hmk, hne]

private lemma sum_Icc_isRoot_zpow {k : ℕ} (hk : 2 ≤ k) {z : ℂ}
    (hz : ((kGenFibCharPoly k).map (Int.castRingHom ℂ)).IsRoot z) (r : ℤ) :
    ∑ i ∈ Finset.Icc (1 : ℤ) (k : ℤ), z ^ (r - i) = z ^ r := by
  have hz_ne : z ≠ 0 := PaperLib.Complex.isRoot_kGenFibCharPoly_ne_zero k hz
  have hpow_eq : z ^ k = ∑ j ∈ Finset.range k, z ^ j := by
    have h := IsRoot.def.mp hz
    rw [kGenFibCharPoly_map] at h
    simp only [eval_sub, eval_pow, eval_X, eval_finsetSum] at h
    exact sub_eq_zero.mp h
  have hbij : ∑ i ∈ Finset.Icc (1 : ℤ) (k : ℤ), z ^ (r - i) =
      ∑ j ∈ Finset.range k, z ^ (r - (k : ℤ)) * z ^ j := by
    refine Finset.sum_bij (fun i _ ↦ ((k : ℤ) - i).toNat)
      (fun i hi ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hi; omega))
      (fun i₁ hi₁ i₂ hi₂ h ↦ by
        have h1 := Finset.mem_Icc.mp hi₁
        have h2 := Finset.mem_Icc.mp hi₂
        omega)
      (fun j hj ↦ ⟨(k : ℤ) - (j : ℤ), Finset.mem_Icc.mpr (by
        have := Finset.mem_range.mp hj; omega), by
        have := Finset.mem_range.mp hj; omega⟩)
      (fun i hi ↦ ?_)
    have hi_mem := Finset.mem_Icc.mp hi
    rw [← zpow_natCast z ((k : ℤ) - i).toNat, ← zpow_add₀ hz_ne]
    congr 1
    omega
  rw [hbij, ← Finset.mul_sum, ← hpow_eq, ← zpow_natCast z k, ← zpow_add₀ hz_ne, sub_add_cancel]

namespace PaperLib.Complex

/-- Two-sided complex Binet formula for the $k$-generalized Fibonacci sequence ($k \ge 2$,
$n \in \mathbb{Z}$):
$F_n^{(k)} = \sum_{\theta} f_k(\theta)\, \theta^{n - 1}$, summed over the $k$ complex roots of
$g_k(X)$. -/
theorem kGenFib_eq_binetSum {k : ℕ} (hk : 2 ≤ k) (n : ℤ) :
    (PaperLib.Int.kGenFib k n : ℂ) =
      (((PaperLib.Polynomial.kGenFibCharPoly k).map (_root_.Int.castRingHom ℂ)).roots.map
        fun z ↦ kGenFibWeight k z * z ^ (n - 1)).sum := by
  set g : ℂ[X] := (kGenFibCharPoly k).map (_root_.Int.castRingHom ℂ)
  set s : Finset ℂ := ⟨g.roots, nodup_roots_kGenFibCharPoly hk⟩
  change (PaperLib.Int.kGenFib k n : ℂ) = ∑ z ∈ s, kGenFibWeight k z * z ^ (n - 1)
  let u : ℤ → ℂ := fun m ↦ (PaperLib.Int.kGenFib k m : ℂ)
  let v : ℤ → ℂ := fun m ↦ ∑ z ∈ s, kGenFibWeight k z * z ^ (m - 1)
  have hu : ∀ m : ℤ, u m = ∑ i ∈ Finset.Icc (1 : ℤ) (k : ℤ), u (m - i) := by
    intro m
    dsimp [u]
    rw [PaperLib.Int.kGenFib_eq_sum hk m]
    push_cast
    rfl
  have hv : ∀ m : ℤ, v m = ∑ i ∈ Finset.Icc (1 : ℤ) (k : ℤ), v (m - i) := by
    intro m
    dsimp [v]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    have hz_root : g.IsRoot z := isRoot_of_mem_roots hz
    rw [← Finset.mul_sum]
    congr 1
    have hsum := sum_Icc_isRoot_zpow hk hz_root (m - 1)
    rw [← hsum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    ring
  refine eq_of_kGenRec_eq_on_init_complex (by omega) hu hv (fun m hm ↦ ?_) n
  have hm_mem := Finset.mem_Icc.mp hm
  let j : ℕ := (m + (k : ℤ) - 2).toNat
  have hj_lt : j < k := by dsimp [j]; omega
  have hj_eq : (j : ℤ) = m + (k : ℤ) - 2 := by dsimp [j]; omega
  have hv_eval : v m = ∑ z ∈ s, z ^ j / g.derivative.eval z := by
    dsimp [v]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    have hz_root : g.IsRoot z := isRoot_of_mem_roots hz
    have hz_ne : z ≠ 0 := isRoot_kGenFibCharPoly_ne_zero k hz_root
    rw [kGenFibWeight_eq_pow_div_derivative hk hz_root, div_mul_eq_mul_div,
      ← zpow_natCast z (k - 1), ← zpow_add₀ hz_ne, ← zpow_natCast z j]
    congr 2
    omega
  rw [hv_eval, euler_trace_kGenFibCharPoly hk hj_lt]
  dsimp [u]
  by_cases hm1 : m = 1
  · subst hm1
    have hjk : j = k - 1 := by dsimp [j]; omega
    simp [PaperLib.Int.kGenFib_one hk, hjk]
  · have hm0 : m ≤ 0 := by omega
    have hjk : j ≠ k - 1 := by dsimp [j]; omega
    simp [PaperLib.Int.kGenFib_neg_of_lt hm_mem.1 hm0, hjk]

/-- Two-sided complex Binet formula for the $k$-generalized Lucas sequence ($k \ge 2$,
$n \in \mathbb{Z}$):
$L_n^{(k)} = \sum_{\theta} (2\theta - 1)\, f_k(\theta)\, \theta^{n - 1}$, summed over the $k$
complex roots of $g_k(X)$. -/
theorem kGenLucas_eq_binetSum {k : ℕ} (hk : 2 ≤ k) (n : ℤ) :
    (PaperLib.Int.kGenLucas k n : ℂ) =
      (((PaperLib.Polynomial.kGenFibCharPoly k).map (_root_.Int.castRingHom ℂ)).roots.map
        fun z ↦ (2 * z - 1) * kGenFibWeight k z * z ^ (n - 1)).sum := by
  set g : ℂ[X] := (kGenFibCharPoly k).map (_root_.Int.castRingHom ℂ)
  set s : Finset ℂ := ⟨g.roots, nodup_roots_kGenFibCharPoly hk⟩
  have hbridge : (PaperLib.Int.kGenLucas k n : ℂ) =
      2 * (PaperLib.Int.kGenFib k (n + 1) : ℂ) - (PaperLib.Int.kGenFib k n : ℂ) := by
    exact_mod_cast PaperLib.Int.kGenLucas_eq_two_mul_kGenFib_succ_sub hk n
  rw [hbridge, kGenFib_eq_binetSum hk (n + 1), kGenFib_eq_binetSum hk n]
  change 2 * (∑ z ∈ s, kGenFibWeight k z * z ^ (n + 1 - 1)) -
      (∑ z ∈ s, kGenFibWeight k z * z ^ (n - 1)) =
    ∑ z ∈ s, (2 * z - 1) * kGenFibWeight k z * z ^ (n - 1)
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  have hz_ne : z ≠ 0 := isRoot_kGenFibCharPoly_ne_zero k (isRoot_of_mem_roots hz)
  have hpow : z ^ (n + 1 - 1) = z * z ^ (n - 1) := by
    rw [add_sub_cancel_right, ← zpow_one_add₀ hz_ne, show (1 : ℤ) + (n - 1) = n by ring]
  rw [hpow]
  ring

end PaperLib.Complex

/-! ### Uniform dominant-root Binet approximation (`< 3 / 2`) -/

private lemma norm_kGenFibWeight_lt_of_norm_lt_one {k : ℕ} (hk : 2 ≤ k) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖PaperLib.Complex.kGenFibWeight k z‖ < 2 / (3 * (k : ℝ) + 1) := by
  have hz1_ne : z - 1 ≠ 0 := by
    intro h0
    have hz1 : z = 1 := sub_eq_zero.mp h0
    rw [hz1, norm_one] at hz
    linarith
  set u : ℂ := (z - 2) / (z - 1)
  have hu_re : (3 / 2 : ℝ) < u.re := by
    have hnormsq_pos : 0 < Complex.normSq (z - 1) := Complex.normSq_pos.mpr hz1_ne
    have hdiv_re : u.re = ((z - 2) * starRingEnd ℂ (z - 1)).re / Complex.normSq (z - 1) := by
      dsimp [u]
      rw [div_eq_mul_inv, Complex.inv_def, ← mul_assoc, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero, div_eq_mul_inv]
    rw [hdiv_re, div_lt_div_iff₀ two_pos hnormsq_pos]
    have hsq_lt : z.re ^ 2 + z.im ^ 2 < 1 := by
      have h1 : ‖z‖ ^ 2 < 1 ^ 2 := by nlinarith [norm_nonneg z]
      have h2 := Complex.normSq_eq_norm_sq z
      rw [Complex.normSq_apply] at h2
      nlinarith
    simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im,
      Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.one_im, Complex.normSq_apply]
    nlinarith
  have hden_eq : 2 + ((k : ℂ) + 1) * (z - 2) = (z - 1) * (2 + ((k : ℂ) - 1) * u) := by
    dsimp [u]
    field_simp [hz1_ne]
    ring
  have hre_gt : (3 * (k : ℝ) + 1) / 2 < (2 + ((k : ℂ) - 1) * u).re := by
    have hre_calc : (2 + ((k : ℂ) - 1) * u).re = 2 + ((k : ℝ) - 1) * u.re := by
      simp [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.sub_im]
    rw [hre_calc]
    have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    nlinarith
  have hpos_bound : (0 : ℝ) < (3 * (k : ℝ) + 1) / 2 := by positivity
  have hnorm_gt : (3 * (k : ℝ) + 1) / 2 < ‖2 + ((k : ℂ) - 1) * u‖ :=
    lt_of_lt_of_le hre_gt (Complex.re_le_norm _)
  have hinv_eq : PaperLib.Complex.kGenFibWeight k z = (2 + ((k : ℂ) - 1) * u)⁻¹ := by
    rw [PaperLib.Complex.kGenFibWeight_def, hden_eq, div_mul_eq_div_div, div_self hz1_ne, one_div]
  rw [hinv_eq, norm_inv]
  calc
    ‖2 + ((k : ℂ) - 1) * u‖⁻¹ < ((3 * (k : ℝ) + 1) / 2)⁻¹ := inv_strictAnti₀ hpos_bound hnorm_gt
    _ = 2 / (3 * (k : ℝ) + 1) := by field_simp

private lemma sum_roots_kGenFibCharPoly {k : ℕ} (hk : 2 ≤ k) :
    ((kGenFibCharPoly k).map (Int.castRingHom ℂ)).roots.sum = 1 := by
  set g : ℂ[X] := (kGenFibCharPoly k).map (Int.castRingHom ℂ)
  have hg_mon : g.Monic := (monic_kGenFibCharPoly k).map _
  have hg_deg : g.natDegree = k :=
    ((monic_kGenFibCharPoly k).natDegree_map _).trans (natDegree_kGenFibCharPoly k)
  have hnext : g.nextCoeff = -g.roots.sum :=
    (IsAlgClosed.splits g).nextCoeff_eq_neg_sum_roots_of_monic hg_mon
  have hnext_val : g.nextCoeff = -1 := by
    rw [nextCoeff_of_natDegree_pos (by omega), hg_deg, coeff_map, coeff_kGenFibCharPoly]
    have hne : k - 1 ≠ k := by omega
    have hlt : k - 1 < k := by omega
    simp [hne, hlt]
  linear_combination hnext - hnext_val

namespace PaperLib.Real

/-- Uniform dominant-root Binet approximation for the $k$-generalized Lucas sequence: for every
$k \ge 2$ and every integer $n \ge 2 - k$,
$|L_n^{(k)} - f_k(\alpha_k)(2\alpha_k - 1)\alpha_k^{n-1}| < 3/2$. -/
theorem abs_kGenLucas_sub_binet_lt_three_halves {k : ℕ} (hk : 2 ≤ k) {n : ℤ}
    (hn : 2 - (k : ℤ) ≤ n) :
    |(PaperLib.Int.kGenLucas k n : ℝ) -
        kGenFibWeight k (kGenFibDomRoot k) *
          (2 * kGenFibDomRoot k - 1) * kGenFibDomRoot k ^ (n - 1)| < 3 / 2 := by
  set α : ℝ := kGenFibDomRoot k
  have hα_gt : (3 / 2 : ℝ) < α := three_halves_lt_kGenFibDomRoot hk
  have hα1 : 1 < α := one_lt_kGenFibDomRoot hk
  have hα_lt2 : α < 2 := kGenFibDomRoot_lt_two hk
  have hα_pos : 0 < α := kGenFibDomRoot_pos hk
  have hw_lo : (1 / 2 : ℝ) < kGenFibWeight k α := half_lt_kGenFibWeight_domRoot hk
  have hw_hi : kGenFibWeight k α < 1 := kGenFibWeight_domRoot_lt_one hk
  by_cases hn1 : 1 ≤ n
  · classical
    set g : ℂ[X] := (kGenFibCharPoly k).map (_root_.Int.castRingHom ℂ)
    set s : Finset ℂ := ⟨g.roots, nodup_roots_kGenFibCharPoly hk⟩
    have hα_mem : (α : ℂ) ∈ s :=
      PaperLib.Complex.ofReal_kGenFibDomRoot_mem_roots_kGenFibCharPoly hk
    set s' : Finset ℂ := s.erase (α : ℂ)
    have hs_card : s.card = k := by
      change g.roots.card = k
      have hg_deg : g.natDegree = k :=
        ((monic_kGenFibCharPoly k).natDegree_map _).trans (natDegree_kGenFibCharPoly k)
      rw [(IsAlgClosed.splits g).natDegree_eq_card_roots.symm, hg_deg]
    have hs'_card : s'.card = k - 1 := by
      dsimp [s']
      rw [Finset.card_erase_of_mem hα_mem, hs_card]
    have hdiffC :
        ((PaperLib.Int.kGenLucas k n : ℝ) -
            kGenFibWeight k α * (2 * α - 1) * α ^ (n - 1) : ℂ) =
          ∑ z ∈ s', (2 * z - 1) * PaperLib.Complex.kGenFibWeight k z * z ^ (n - 1) := by
      have hbin := PaperLib.Complex.kGenLucas_eq_binetSum hk n
      change (PaperLib.Int.kGenLucas k n : ℂ) =
        ∑ z ∈ s, (2 * z - 1) * PaperLib.Complex.kGenFibWeight k z * z ^ (n - 1) at hbin
      rw [← Finset.add_sum_erase s _ hα_mem] at hbin
      have hdom :
          (2 * (α : ℂ) - 1) * PaperLib.Complex.kGenFibWeight k (α : ℂ) * (α : ℂ) ^ (n - 1) =
            ((kGenFibWeight k α * (2 * α - 1) * α ^ (n - 1) : ℝ) : ℂ) := by
        rw [PaperLib.Complex.kGenFibWeight_ofReal]
        push_cast
        ring
      rw [hdom] at hbin
      push_cast at hbin ⊢
      linear_combination hbin
    have habs_eq :
        |(PaperLib.Int.kGenLucas k n : ℝ) - kGenFibWeight k α * (2 * α - 1) * α ^ (n - 1)| =
          ‖∑ z ∈ s', (2 * z - 1) * PaperLib.Complex.kGenFibWeight k z * z ^ (n - 1)‖ := by
      rw [← hdiffC, show ((PaperLib.Int.kGenLucas k n : ℝ) -
          kGenFibWeight k α * (2 * α - 1) * α ^ (n - 1) : ℂ) =
          (((PaperLib.Int.kGenLucas k n : ℝ) -
            kGenFibWeight k α * (2 * α - 1) * α ^ (n - 1) : ℝ) : ℂ) by push_cast; rfl,
        _root_.Complex.norm_real, _root_.Real.norm_eq_abs]
    have hnorm_le :
        ‖∑ z ∈ s', (2 * z - 1) * PaperLib.Complex.kGenFibWeight k z * z ^ (n - 1)‖ ≤
          (2 / (3 * (k : ℝ) + 1)) * ∑ z ∈ s', ‖2 * z - 1‖ := by
      calc
        ‖∑ z ∈ s', (2 * z - 1) * PaperLib.Complex.kGenFibWeight k z * z ^ (n - 1)‖
            ≤ ∑ z ∈ s', ‖(2 * z - 1) * PaperLib.Complex.kGenFibWeight k z * z ^ (n - 1)‖ :=
              norm_sum_le _ _
        _ ≤ ∑ z ∈ s', (2 / (3 * (k : ℝ) + 1)) * ‖2 * z - 1‖ := by
              refine Finset.sum_le_sum fun z hz ↦ ?_
              have hz_mem : z ∈ s := Finset.mem_of_mem_erase hz
              have hz_ne : z ≠ (α : ℂ) := Finset.ne_of_mem_erase hz
              have hz_lt : ‖z‖ < 1 :=
                PaperLib.Complex.norm_lt_one_of_mem_roots_kGenFibCharPoly_ne hk hz_mem hz_ne
              have hw_lt : ‖PaperLib.Complex.kGenFibWeight k z‖ < 2 / (3 * (k : ℝ) + 1) :=
                norm_kGenFibWeight_lt_of_norm_lt_one hk hz_lt
              have hzpow_le : ‖z ^ (n - 1)‖ ≤ 1 := by
                have hexp : n - 1 = ((n - 1).toNat : ℤ) := by omega
                rw [hexp, zpow_natCast, norm_pow]
                exact pow_le_one₀ (norm_nonneg z) hz_lt.le
              rw [norm_mul, norm_mul]
              have h1 : ‖2 * z - 1‖ * ‖PaperLib.Complex.kGenFibWeight k z‖ * ‖z ^ (n - 1)‖ ≤
                  ‖2 * z - 1‖ * ‖PaperLib.Complex.kGenFibWeight k z‖ * 1 :=
                mul_le_mul_of_nonneg_left hzpow_le (mul_nonneg (norm_nonneg _) (norm_nonneg _))
              have h2 : ‖2 * z - 1‖ * ‖PaperLib.Complex.kGenFibWeight k z‖ ≤
                  ‖2 * z - 1‖ * (2 / (3 * (k : ℝ) + 1)) :=
                mul_le_mul_of_nonneg_left hw_lt.le (norm_nonneg _)
              linarith
        _ = (2 / (3 * (k : ℝ) + 1)) * ∑ z ∈ s', ‖2 * z - 1‖ := by rw [Finset.mul_sum]
    have hsum_re : ∑ z ∈ s', z.re = 1 - α := by
      have hvieta : ∑ z ∈ s, z = 1 := by
        change (g.roots.map id).sum = 1
        rw [Multiset.map_id]
        exact sum_roots_kGenFibCharPoly hk
      rw [← Finset.add_sum_erase s _ hα_mem] at hvieta
      have hre := congrArg _root_.Complex.re hvieta
      simp only [_root_.Complex.add_re, _root_.Complex.ofReal_re, _root_.Complex.one_re,
        _root_.Complex.re_sum] at hre
      linarith
    have hsum_sq_lt : ∑ z ∈ s', ‖2 * z - 1‖ ^ 2 < 5 * (k : ℝ) - 1 := by
      have hs'_ne : s'.Nonempty := Finset.card_pos.mp (by omega)
      have hlt_sum : ∑ z ∈ s', ‖2 * z - 1‖ ^ 2 < ∑ z ∈ s', (5 - 4 * z.re) := by
        refine Finset.sum_lt_sum_of_nonempty hs'_ne fun z hz ↦ ?_
        have hz_lt : ‖z‖ < 1 := PaperLib.Complex.norm_lt_one_of_mem_roots_kGenFibCharPoly_ne hk
          (Finset.mem_of_mem_erase hz) (Finset.ne_of_mem_erase hz)
        have hsq_z : z.re ^ 2 + z.im ^ 2 < 1 := by
          have h1 : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
          have h2 := _root_.Complex.normSq_eq_norm_sq z
          rw [_root_.Complex.normSq_apply] at h2
          nlinarith
        have h2z : ‖2 * z - 1‖ ^ 2 = (2 * z.re - 1) ^ 2 + (2 * z.im) ^ 2 := by
          have h := _root_.Complex.normSq_eq_norm_sq (2 * z - 1)
          rw [_root_.Complex.normSq_apply] at h
          simp only [_root_.Complex.sub_re, _root_.Complex.mul_re, _root_.Complex.re_ofNat,
            _root_.Complex.im_ofNat, _root_.Complex.one_re, _root_.Complex.sub_im,
            _root_.Complex.mul_im, _root_.Complex.one_im] at h
          linarith
        nlinarith
      have hrhs_eq : ∑ z ∈ s', (5 - 4 * z.re) = 5 * ((k : ℝ) - 1) - 4 * (1 - α) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, hsum_re,
          hs'_card, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
        ring
      linarith
    have hcs : (∑ z ∈ s', ‖2 * z - 1‖) ^ 2 ≤ ((k : ℝ) - 1) * ∑ z ∈ s', ‖2 * z - 1‖ ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq s' (fun _ ↦ (1 : ℝ)) (fun z ↦ ‖2 * z - 1‖)
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, hs'_card,
        Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at h
      exact h
    have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have : (0 : ℝ) < (k : ℝ) - 1 := by linarith
    have : 16 * (∑ z ∈ s', ‖2 * z - 1‖) ^ 2 < 9 * (3 * (k : ℝ) + 1) ^ 2 := by
      have h1 : 16 * (∑ z ∈ s', ‖2 * z - 1‖) ^ 2 < 16 * ((k : ℝ) - 1) * (5 * (k : ℝ) - 1) := by
        nlinarith
      have hpoly : 16 * ((k : ℝ) - 1) * (5 * (k : ℝ) - 1) < 9 * (3 * (k : ℝ) + 1) ^ 2 := by
        nlinarith
      linarith
    have hsum_nonneg : 0 ≤ ∑ z ∈ s', ‖2 * z - 1‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have hlin_bound : 4 * ∑ z ∈ s', ‖2 * z - 1‖ < 3 * (3 * (k : ℝ) + 1) := by
      nlinarith
    have hden_pos : (0 : ℝ) < 3 * (k : ℝ) + 1 := by positivity
    have hfinal : (2 / (3 * (k : ℝ) + 1)) * ∑ z ∈ s', ‖2 * z - 1‖ < 3 / 2 := by
      rw [div_mul_eq_mul_div, div_lt_div_iff₀ hden_pos two_pos]
      linarith
    linarith
  · by_cases hn0 : n = 0
    · subst hn0
      rw [PaperLib.Int.kGenLucas_zero hk, _root_.Int.cast_ofNat, zero_sub, zpow_neg_one]
      have hratio_lo : (4 / 3 : ℝ) < (2 * α - 1) * α⁻¹ := by
        rw [← div_eq_mul_inv, lt_div_iff₀ hα_pos]
        linarith
      have hratio_hi : (2 * α - 1) * α⁻¹ < 3 / 2 := by
        rw [← div_eq_mul_inv, div_lt_iff₀ hα_pos]
        linarith
      have hterm_lo : (2 / 3 : ℝ) < kGenFibWeight k α * (2 * α - 1) * α⁻¹ := by
        have h := mul_lt_mul'' hw_lo hratio_lo (by norm_num) (by norm_num)
        linarith [show kGenFibWeight k α * ((2 * α - 1) * α⁻¹) =
          kGenFibWeight k α * (2 * α - 1) * α⁻¹ by ring]
      have hterm_hi : kGenFibWeight k α * (2 * α - 1) * α⁻¹ < 3 / 2 := by
        have h := mul_lt_mul'' hw_hi hratio_hi (by linarith) (by linarith)
        linarith [show kGenFibWeight k α * ((2 * α - 1) * α⁻¹) =
          kGenFibWeight k α * (2 * α - 1) * α⁻¹ by ring]
      rw [abs_lt]
      constructor <;> linarith
    · have hn_neg : n < 0 := by omega
      rw [PaperLib.Int.kGenLucas_neg_of_lt hn hn_neg, _root_.Int.cast_zero, zero_sub, abs_neg]
      have hzpow_pos : 0 < α ^ (n - 1) := zpow_pos hα_pos _
      have hterm_pos : 0 < kGenFibWeight k α * (2 * α - 1) * α ^ (n - 1) :=
        mul_pos (mul_pos (by linarith) (by linarith)) hzpow_pos
      rw [abs_of_pos hterm_pos]
      have hzpow_le : α ^ (n - 1) ≤ α ^ (-2 : ℤ) :=
        zpow_le_zpow_right₀ hα1.le (by omega)
      have hsq_pos : 0 < α ^ 2 := by positivity
      have h2_lt : (2 * α - 1) * α ^ (-2 : ℤ) < 1 := by
        rw [show α ^ (-2 : ℤ) = (α ^ 2)⁻¹ by norm_num, ← div_eq_mul_inv, div_lt_one hsq_pos]
        nlinarith
      have hprod_lt : kGenFibWeight k α * (2 * α - 1) * α ^ (n - 1) < 1 := by
        calc
          kGenFibWeight k α * (2 * α - 1) * α ^ (n - 1)
              ≤ kGenFibWeight k α * (2 * α - 1) * α ^ (-2 : ℤ) :=
                mul_le_mul_of_nonneg_left hzpow_le (mul_nonneg (by linarith) (by linarith))
          _ < 1 * ((2 * α - 1) * α ^ (-2 : ℤ)) := by
                rw [mul_assoc]
                exact mul_lt_mul_of_pos_right hw_hi (mul_pos (by linarith) (zpow_pos hα_pos _))
          _ = (2 * α - 1) * α ^ (-2 : ℤ) := one_mul _
          _ < 1 := h2_lt
      linarith

end PaperLib.Real

/-! ### Exponential proximity to `3 * 2 ^ (n - 2)` -/

private lemma rpow_half_sq (k : ℕ) : ((2 : ℝ) ^ ((k : ℝ) / 2)) ^ 2 = (2 : ℝ) ^ k := by
  rw [← Real.rpow_natCast ((2 : ℝ) ^ ((k : ℝ) / 2)) 2,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Nat.cast_ofNat, div_mul_cancel₀ _ two_ne_zero,
    Real.rpow_natCast]

private lemma abs_binetFactor_sub_one_lt {k : ℕ} (hk : 2 ≤ k) :
    |2 * PaperLib.Real.kGenFibWeight k (PaperLib.Real.kGenFibDomRoot k) *
        (2 * PaperLib.Real.kGenFibDomRoot k - 1) / 3 - 1| <
      4 / (2 : ℝ) ^ ((k : ℝ) / 2) := by
  set α : ℝ := PaperLib.Real.kGenFibDomRoot k
  set S : ℝ := (2 : ℝ) ^ ((k : ℝ) / 2)
  set A : ℝ := 2 * PaperLib.Real.kGenFibWeight k α * (2 * α - 1) / 3
  have hS_pos : 0 < S := Real.rpow_pos_of_pos two_pos _
  have hS_sq : S ^ 2 = (2 : ℝ) ^ k := rpow_half_sq k
  by_cases hk4 : k < 4
  · have hα_gt : (3 / 2 : ℝ) < α := PaperLib.Real.three_halves_lt_kGenFibDomRoot hk
    have hα_lt2 : α < 2 := PaperLib.Real.kGenFibDomRoot_lt_two hk
    have hw_lo : (1 / 2 : ℝ) < PaperLib.Real.kGenFibWeight k α :=
      PaperLib.Real.half_lt_kGenFibWeight_domRoot hk
    have hw_hi : PaperLib.Real.kGenFibWeight k α < 1 :=
      PaperLib.Real.kGenFibWeight_domRoot_lt_one hk
    have hA_lo : (2 / 3 : ℝ) < A := by
      dsimp [A]
      nlinarith
    have hA_hi : A < 2 := by
      dsimp [A]
      nlinarith
    have hS_lt4 : S < 4 := by
      have hpow_le : (2 : ℝ) ^ k ≤ 8 := by
        interval_cases k <;> norm_num
      nlinarith
    have h1_lt : (1 : ℝ) < 4 / S := (one_lt_div hS_pos).mpr hS_lt4
    rw [abs_lt]
    constructor <;> linarith
  · have hk_ge4 : 4 ≤ k := by omega
    set δ : ℝ := 2 - α
    have hδ_pos : 0 < δ := sub_pos.mpr (PaperLib.Real.kGenFibDomRoot_lt_two hk)
    have hδ_lt : δ < 2 / (2 : ℝ) ^ k := by
      have hlow := (PaperLib.Real.kGenFibDomRoot_mem_Ioo hk).1
      rw [inv_pow] at hlow
      dsimp [δ]
      linarith [show 2 * ((2 : ℝ) ^ k)⁻¹ = 2 / (2 : ℝ) ^ k by ring]
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have h2succ : 2 * ((k : ℝ) + 1) ≤ (2 : ℝ) ^ k := by
      exact_mod_cast two_mul_succ_le_two_pow hk_ge4
    have hk1_δ : ((k : ℝ) + 1) * δ < 1 := by
      calc
        ((k : ℝ) + 1) * δ < ((k : ℝ) + 1) * (2 / (2 : ℝ) ^ k) :=
          mul_lt_mul_of_pos_left hδ_lt (by positivity)
        _ = (2 * ((k : ℝ) + 1)) / (2 : ℝ) ^ k := by ring
        _ ≤ 1 := (div_le_one h2k_pos).mpr h2succ
    have : 1 < 2 + ((k : ℝ) + 1) * (α - 2) := by
      have : 2 + ((k : ℝ) + 1) * (α - 2) = 2 - ((k : ℝ) + 1) * δ := by dsimp [δ]; ring
      linarith
    have hA_sub : A - 1 =
        ((3 * (k : ℝ) - 7) * δ + 4 * δ ^ 2) / (3 * (2 + ((k : ℝ) + 1) * (α - 2))) := by
      dsimp [A]
      rw [PaperLib.Real.kGenFibWeight_def]
      have hden_ne : 2 + ((k : ℝ) + 1) * (α - 2) ≠ 0 := by linarith
      field_simp [hden_ne]
      dsimp [δ]
      ring
    have hk4_r : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge4
    have hnum_pos : 0 < (3 * (k : ℝ) - 7) * δ + 4 * δ ^ 2 := by nlinarith
    have hA_sub_pos : 0 < A - 1 := by
      rw [hA_sub]
      exact div_pos hnum_pos (by linarith)
    have : δ < 1 / 2 := by
      have hα_gt := PaperLib.Real.three_halves_lt_kGenFibDomRoot hk
      dsimp [δ]
      linarith
    have hnum_lt : (3 * (k : ℝ) - 7) * δ + 4 * δ ^ 2 < 6 * (k : ℝ) / (2 : ℝ) ^ k := by
      have h1 : (3 * (k : ℝ) - 7) * δ + 4 * δ ^ 2 < 3 * (k : ℝ) * δ := by nlinarith
      have h2 : 3 * (k : ℝ) * δ < 3 * (k : ℝ) * (2 / (2 : ℝ) ^ k) :=
        mul_lt_mul_of_pos_left hδ_lt (by positivity)
      linarith [show 3 * (k : ℝ) * (2 / (2 : ℝ) ^ k) = 6 * (k : ℝ) / (2 : ℝ) ^ k by ring]
    have hA_sub_lt : A - 1 < 2 * (k : ℝ) / (2 : ℝ) ^ k := by
      rw [hA_sub]
      calc
        ((3 * (k : ℝ) - 7) * δ + 4 * δ ^ 2) / (3 * (2 + ((k : ℝ) + 1) * (α - 2)))
            < ((3 * (k : ℝ) - 7) * δ + 4 * δ ^ 2) / 3 := by
              exact div_lt_div_of_pos_left hnum_pos (by norm_num) (by linarith)
        _ < (6 * (k : ℝ) / (2 : ℝ) ^ k) / 3 := div_lt_div_of_pos_right hnum_lt (by norm_num)
        _ = 2 * (k : ℝ) / (2 : ℝ) ^ k := by ring
    have hk_lt_2S : (k : ℝ) < 2 * S := by
      have hsq : (k : ℝ) ^ 2 < 4 * (2 : ℝ) ^ k := by exact_mod_cast sq_lt_four_mul_two_pow k
      nlinarith
    have h2k_lt : 2 * (k : ℝ) / (2 : ℝ) ^ k < 4 / S := by
      rw [div_lt_div_iff₀ h2k_pos hS_pos]
      nlinarith
    rw [abs_of_pos hA_sub_pos]
    exact hA_sub_lt.trans h2k_lt

private lemma domRoot_div_two_zpow_bounds {k : ℕ} (hk : 2 ≤ k) {n : ℤ}
    (hn_lo : 2 - (k : ℤ) ≤ n) (hn_hi : (n : ℝ) < (2 : ℝ) ^ ((k : ℝ) / 2)) :
    (PaperLib.Real.kGenFibDomRoot k / 2) ^ (n - 1) < 4 / 3 ∧
      |(PaperLib.Real.kGenFibDomRoot k / 2) ^ (n - 1) - 1| <
        (4 / 3) / (2 : ℝ) ^ ((k : ℝ) / 2) := by
  set α : ℝ := PaperLib.Real.kGenFibDomRoot k
  set S : ℝ := (2 : ℝ) ^ ((k : ℝ) / 2)
  set δ : ℝ := 2 - α
  have hS_pos : 0 < S := Real.rpow_pos_of_pos two_pos _
  have hS_sq : S ^ 2 = (2 : ℝ) ^ k := rpow_half_sq k
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hδ_pos : 0 < δ := sub_pos.mpr (PaperLib.Real.kGenFibDomRoot_lt_two hk)
  have hδ_half_lt : δ / 2 < 1 / (2 : ℝ) ^ k := by
    have hlow := (PaperLib.Real.kGenFibDomRoot_mem_Ioo hk).1
    rw [inv_pow] at hlow
    dsimp [δ]
    linarith [show ((2 : ℝ) ^ k)⁻¹ = 1 / (2 : ℝ) ^ k by ring]
  have hbase_eq : α / 2 = 1 + (-(δ / 2)) := by dsimp [δ]; ring
  have hge : (-2 : ℝ) ≤ -(δ / 2) := by
    have hα_pos : 0 < α := PaperLib.Real.kGenFibDomRoot_pos hk
    dsimp [δ]
    linarith
  have hbase_pos : 0 < α / 2 := by linarith [PaperLib.Real.kGenFibDomRoot_pos hk]
  have hbase_lt1 : α / 2 < 1 := by linarith [PaperLib.Real.kGenFibDomRoot_lt_two hk]
  by_cases hn1 : 1 ≤ n
  · set m : ℕ := (n - 1).toNat
    have hm_eq : (m : ℤ) = n - 1 := by dsimp [m]; omega
    have hB_eq : (α / 2) ^ (n - 1) = (α / 2) ^ m := by rw [← hm_eq, zpow_natCast]
    rw [hB_eq]
    have hB_le1 : (α / 2) ^ m ≤ 1 := pow_le_one₀ hbase_pos.le hbase_lt1.le
    have hbern : 1 + (m : ℝ) * (-(δ / 2)) ≤ (α / 2) ^ m := by
      rw [hbase_eq]
      exact one_add_mul_le_pow hge m
    have hm_lt_S : (m : ℝ) < S := by
      have hm_r : (m : ℝ) = (n : ℝ) - 1 := by exact_mod_cast hm_eq
      linarith
    have hprod_lt : (m : ℝ) * (δ / 2) < 1 / S := by
      calc
        (m : ℝ) * (δ / 2) ≤ (m : ℝ) * (1 / (2 : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_left hδ_half_lt.le (Nat.cast_nonneg m)
        _ < S * (1 / (2 : ℝ) ^ k) := mul_lt_mul_of_pos_right hm_lt_S (by positivity)
        _ = 1 / S := by rw [← hS_sq]; field_simp [hS_pos.ne']
    have habs_lt : |(α / 2) ^ m - 1| < (4 / 3) / S := by
      rw [abs_of_nonpos (sub_nonpos.mpr hB_le1)]
      have h1S : 1 / S < (4 / 3) / S := div_lt_div_of_pos_right (by norm_num) hS_pos
      linarith
    exact ⟨by linarith, habs_lt⟩
  · set m : ℕ := (1 - n).toNat
    have hm_pos : 1 ≤ m := by dsimp [m]; omega
    have hm_le : m ≤ k - 1 := by dsimp [m]; omega
    have hm_eq : n - 1 = -(m : ℤ) := by dsimp [m]; omega
    set c : ℝ := (α / 2) ^ m
    have hB_eq : (α / 2) ^ (n - 1) = c⁻¹ := by
      rw [hm_eq, zpow_neg, zpow_natCast]
    rw [hB_eq]
    have hc_pos : 0 < c := pow_pos hbase_pos m
    have hc_lt1 : c < 1 := pow_lt_one₀ hbase_pos.le hbase_lt1 (by omega)
    have hbern : 1 + (m : ℝ) * (-(δ / 2)) ≤ c := by
      dsimp [c]
      rw [hbase_eq]
      exact one_add_mul_le_pow hge m
    have hm_r_le : (m : ℝ) ≤ (k : ℝ) - 1 := by
      have : (m : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast hm_le
      rwa [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at this
    have hm_r_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
    have hmd_lt : (m : ℝ) * (δ / 2) < ((k : ℝ) - 1) / (2 : ℝ) ^ k := by
      calc
        (m : ℝ) * (δ / 2) < (m : ℝ) * (1 / (2 : ℝ) ^ k) :=
          mul_lt_mul_of_pos_left hδ_half_lt hm_r_pos
        _ ≤ ((k : ℝ) - 1) * (1 / (2 : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_right hm_r_le (by positivity)
        _ = ((k : ℝ) - 1) / (2 : ℝ) ^ k := by ring
    have h4pred : 4 * ((k : ℝ) - 1) ≤ (2 : ℝ) ^ k := by
      have h := four_mul_pred_le_two_pow hk
      have hr : (4 * ((k - 1 : ℕ) : ℝ)) ≤ (2 : ℝ) ^ k := by exact_mod_cast h
      rwa [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at hr
    have hquarter : ((k : ℝ) - 1) / (2 : ℝ) ^ k ≤ 1 / 4 := by
      rw [div_le_div_iff₀ h2k_pos (by norm_num)]
      linarith
    have hc_gt : (3 / 4 : ℝ) < c := by linarith
    have hB_lt : c⁻¹ < 4 / 3 := by
      calc
        c⁻¹ < (3 / 4 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) hc_gt
        _ = 4 / 3 := by norm_num
    have hB_gt1 : 1 < c⁻¹ := one_lt_inv_iff₀.mpr ⟨hc_pos, hc_lt1⟩
    have hpred_le_S : (k : ℝ) - 1 ≤ S := by
      have hsq : ((k - 1 : ℕ) : ℝ) ^ 2 ≤ (2 : ℝ) ^ k := by
        exact_mod_cast pred_sq_le_two_pow hk
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at hsq
      nlinarith
    have hratio_le : ((k : ℝ) - 1) / (2 : ℝ) ^ k ≤ 1 / S := by
      rw [div_le_div_iff₀ h2k_pos hS_pos, one_mul, ← hS_sq]
      nlinarith
    have habs_lt : |c⁻¹ - 1| < (4 / 3) / S := by
      rw [abs_of_pos (sub_pos.mpr hB_gt1)]
      have hsub_eq : c⁻¹ - 1 = (1 - c) * c⁻¹ := by field_simp [hc_pos.ne']
      rw [hsub_eq]
      have h1c_pos : 0 < 1 - c := sub_pos.mpr hc_lt1
      have h1c_lt : 1 - c < 1 / S := by linarith
      calc
        (1 - c) * c⁻¹ < (1 / S) * (4 / 3) := mul_lt_mul'' h1c_lt hB_lt h1c_pos.le (by positivity)
        _ = (4 / 3) / S := by ring
    exact ⟨hB_lt, habs_lt⟩

namespace PaperLib.Real

/-- Exponential proximity of the dominant Binet term for $L_n^{(k)}$ to $3 \cdot 2^{n-2}$:
for $k \ge 2$ and every integer $n$ satisfying $2 - k \le n < 2^{k/2}$,
$|f_k(\alpha_k)(2\alpha_k - 1)\alpha_k^{n-1} - 3 \cdot 2^{n-2}|
  < 3 \cdot 2^{n-2} \cdot \frac{36}{2^{k/2}}$. -/
theorem abs_kGenLucas_binet_sub_three_mul_two_zpow_lt {k : ℕ} (hk : 2 ≤ k) {n : ℤ}
    (hn_lo : 2 - (k : ℤ) ≤ n) (hn_hi : (n : ℝ) < (2 : ℝ) ^ ((k : ℝ) / 2)) :
    |kGenFibWeight k (kGenFibDomRoot k) *
        (2 * kGenFibDomRoot k - 1) * kGenFibDomRoot k ^ (n - 1) -
        3 * (2 : ℝ) ^ (n - 2)| <
      3 * (2 : ℝ) ^ (n - 2) * (36 / (2 : ℝ) ^ ((k : ℝ) / 2)) := by
  set α : ℝ := kGenFibDomRoot k
  set S : ℝ := (2 : ℝ) ^ ((k : ℝ) / 2)
  set A : ℝ := 2 * kGenFibWeight k α * (2 * α - 1) / 3
  set B : ℝ := (α / 2) ^ (n - 1)
  have hS_pos : 0 < S := _root_.Real.rpow_pos_of_pos two_pos _
  have hscale_pos : 0 < 3 * (2 : ℝ) ^ (n - 2) := mul_pos (by norm_num) (zpow_pos two_pos _)
  have hfactor : kGenFibWeight k α * (2 * α - 1) * α ^ (n - 1) - 3 * (2 : ℝ) ^ (n - 2) =
      3 * (2 : ℝ) ^ (n - 2) * (A * B - 1) := by
    have h2pow : (2 : ℝ) ^ (n - 2) * 2 = (2 : ℝ) ^ (n - 1) := by
      rw [← zpow_add_one₀ (two_ne_zero : (2 : ℝ) ≠ 0), show n - 2 + 1 = n - 1 by ring]
    have h2ne : (2 : ℝ) ^ (n - 1) ≠ 0 := (zpow_pos two_pos _).ne'
    dsimp [A, B]
    rw [div_zpow]
    calc
      kGenFibWeight k α * (2 * α - 1) * α ^ (n - 1) - 3 * (2 : ℝ) ^ (n - 2)
          = ((2 : ℝ) ^ (n - 2) * 2) * (kGenFibWeight k α * (2 * α - 1) *
              (α ^ (n - 1) / (2 : ℝ) ^ (n - 1))) - 3 * (2 : ℝ) ^ (n - 2) := by
            rw [h2pow]
            field_simp [h2ne]
      _ = 3 * (2 : ℝ) ^ (n - 2) *
            (2 * kGenFibWeight k α * (2 * α - 1) / 3 * (α ^ (n - 1) / (2 : ℝ) ^ (n - 1)) - 1) := by
            ring
  rw [hfactor, abs_mul, abs_of_pos hscale_pos]
  refine mul_lt_mul_of_pos_left ?_ hscale_pos
  have hA : |A - 1| < 4 / S := abs_binetFactor_sub_one_lt hk
  obtain ⟨hB_lt, hB_sub⟩ := domRoot_div_two_zpow_bounds hk hn_lo hn_hi
  have hB_pos : 0 < B := zpow_pos (div_pos (kGenFibDomRoot_pos hk) two_pos) _
  have htri : |A * B - 1| ≤ |A - 1| * B + |B - 1| := by
    calc
      |A * B - 1| = |(A - 1) * B + (B - 1)| := by ring_nf
      _ ≤ |(A - 1) * B| + |B - 1| := abs_add_le _ _
      _ = |A - 1| * B + |B - 1| := by rw [abs_mul, abs_of_pos hB_pos]
  have hprod : |A - 1| * B < (4 / S) * (4 / 3) :=
    mul_lt_mul'' hA hB_lt (abs_nonneg _) hB_pos.le
  have h20 : (4 / S) * (4 / 3) + (4 / 3) / S < 36 / S := by
    have h20_eq : (4 / S) * (4 / 3) + (4 / 3) / S = (20 / 3) / S := by ring
    rw [h20_eq]
    exact div_lt_div_of_pos_right (by norm_num) hS_pos
  linarith

end PaperLib.Real
