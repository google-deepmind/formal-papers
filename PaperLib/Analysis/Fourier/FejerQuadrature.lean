module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Tactic.Positivity

/-!
# Fejér Quadrature Nodes, Discrete Orthogonality, and Quadrature Weights

This module develops the discrete trigonometric quadrature nodes and weights underlying the
Fejér--Egerváry--Szász extremal theory:

1. **Fejér nodes (`Real.fejerNode`)**: the odd-multiple grid `(2 * m + 1) * π / M`, its reflection
   symmetry (`Real.fejerNode_symm`), bounds, and discrete orthogonality over `Finset.range M`
   (`Real.sum_exp_fejerNode_mul_I_eq_zero`, `Real.sum_cos_int_mul_fejerNode_eq_zero`,
   `Real.sum_cos_mul_fejerNode_eq_zero`, `Real.sum_sin_mul_fejerNode_eq_zero`,
   `Real.sum_cos_M_mul_fejerNode`).
2. **Fejér quadrature weights (`Real.fejerWeight`)**:
   `1 - cos (fejerNode (n + 2) m) / cos (π / (n + 2))`, endpoint vanishing (`Real.fejerWeight_zero`,
   `Real.fejerWeight_succ_self`), nonnegativity and interior strict positivity
   (`Real.fejerWeight_nonneg`, `Real.fejerWeight_pos`), and exact quadrature moments
   (`Real.sum_fejerWeight_eq`, `Real.sum_fejerWeight_mul_cos_one`,
   `Real.sum_fejerWeight_mul_cos_eq_zero`, `Real.sum_fejerWeight_mul_sin_int_eq_zero`,
   `Real.sum_fejerWeight_mul_sin_eq_zero`).

## Main declarations

* `Real.fejerNode`, `Real.fejerNode_def`, `Real.fejerNode_pos`, `Real.fejerNode_lt_two_pi`,
  `Real.fejerNode_symm`, `Real.cos_fejerNode_le_cos_pi_div`, `Real.cos_fejerNode_lt_cos_pi_div`,
  `Real.sum_exp_fejerNode_mul_I_eq_zero`, `Real.sum_cos_int_mul_fejerNode_eq_zero`,
  `Real.sum_cos_mul_fejerNode_eq_zero`, `Real.sum_sin_mul_fejerNode_eq_zero`,
  `Real.sum_cos_M_mul_fejerNode`.
* `Real.fejerWeight`, `Real.fejerWeight_def`, `Real.fejerWeight_zero`,
  `Real.fejerWeight_succ_self`, `Real.fejerWeight_nonneg`, `Real.fejerWeight_pos`,
  `Real.sum_fejerWeight_eq`, `Real.sum_fejerWeight_mul_cos_one`,
  `Real.sum_fejerWeight_mul_cos_eq_zero`, `Real.sum_fejerWeight_mul_sin_int_eq_zero`,
  `Real.sum_fejerWeight_mul_sin_eq_zero`.

## References

* Dmitriy Dmitrishin, Daniel Gray, Alexander Stokolos, Iryna Tarasenko, *An extremal problem for
  odd univalent polynomials*, arXiv:2208.02054 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace Real

open Complex Finset

/-! ### Fejér quadrature nodes and discrete orthogonality -/

/-- The `m`-th Fejér quadrature node `(2 * m + 1) * π / M`. -/
noncomputable def fejerNode (M m : ℕ) : ℝ :=
  (2 * (m : ℝ) + 1) * Real.pi / (M : ℝ)

/-- Definitional formula for `Real.fejerNode`. -/
theorem fejerNode_def (M m : ℕ) :
    fejerNode M m = (2 * (m : ℝ) + 1) * Real.pi / (M : ℝ) := by
  rfl

/-- Positivity of `Real.fejerNode M m` when `1 ≤ M`. -/
theorem fejerNode_pos {M : ℕ} (hM : 1 ≤ M) (m : ℕ) : 0 < fejerNode M m := by
  rw [fejerNode_def]
  have hM' : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hnum : 0 < (2 * (m : ℝ) + 1) * Real.pi := mul_pos (by positivity) Real.pi_pos
  exact div_pos hnum hM'

/-- Upper bound `fejerNode M m < 2 * π` for `m < M`. -/
theorem fejerNode_lt_two_pi {M m : ℕ} (hm : m < M) : fejerNode M m < 2 * Real.pi := by
  rw [fejerNode_def]
  have hM : (0 : ℝ) < (M : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hm
  rw [div_lt_iff₀ hM]
  have hle : 2 * (m : ℝ) + 1 < 2 * (M : ℝ) := by
    exact_mod_cast show 2 * m + 1 < 2 * M by omega
  nlinarith [Real.pi_pos]

/-- Reflection symmetry `fejerNode M (M - 1 - m) = 2 * π - fejerNode M m` for `m < M`. -/
theorem fejerNode_symm {M m : ℕ} (hm : m < M) :
    fejerNode M (M - 1 - m) = 2 * Real.pi - fejerNode M m := by
  rw [fejerNode_def, fejerNode_def]
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_zero_of_lt hm)
  have hcast : ((M - 1 - m : ℕ) : ℝ) = (M : ℝ) - 1 - (m : ℝ) := by
    have h1 : m ≤ M - 1 := Nat.le_pred_of_lt hm
    have h2 : 1 ≤ M := Nat.one_le_of_lt hm
    rw [Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_one]
  rw [hcast]
  field_simp [hM]
  ring

private lemma cos_pi_div_add_two_pos (n : ℕ) (hn : 1 ≤ n) :
    0 < Real.cos (Real.pi / (n + 2 : ℝ)) := by
  refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
  · have hpos : 0 < Real.pi / (n + 2 : ℝ) := div_pos Real.pi_pos (by positivity)
    linarith [Real.pi_pos, hpos]
  · rw [div_lt_div_iff_of_pos_left Real.pi_pos (by positivity) zero_lt_two]
    exact_mod_cast show 2 < n + 2 by omega

private lemma cos_fejerNode_le_cos_pi_div_of_lt {n m : ℕ} (hn : 1 ≤ n) (hm : m < n + 2) :
    Real.cos (fejerNode (n + 2) m) ≤ Real.cos (Real.pi / (n + 2 : ℝ)) := by
  have hMpos : (0 : ℝ) < (n + 2 : ℝ) := by positivity
  have hlow : Real.pi / (n + 2 : ℝ) ≤ fejerNode (n + 2) m := by
    rw [fejerNode_def]
    push_cast
    refine div_le_div_of_nonneg_right ?_ hMpos.le
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    nlinarith [Real.pi_pos]
  have hhigh : fejerNode (n + 2) m ≤ 2 * Real.pi - Real.pi / (n + 2 : ℝ) := by
    have hsym : fejerNode (n + 2) m = 2 * Real.pi - fejerNode (n + 2) (n + 1 - m) := by
      have h := fejerNode_symm (M := n + 2) (m := n + 1 - m) (by omega)
      have hidx : n + 2 - 1 - (n + 1 - m) = m := by omega
      rw [hidx] at h
      exact h
    rw [hsym]
    have hlow' : Real.pi / (n + 2 : ℝ) ≤ fejerNode (n + 2) (n + 1 - m) := by
      rw [fejerNode_def]
      push_cast
      refine div_le_div_of_nonneg_right ?_ hMpos.le
      have hm0 : (0 : ℝ) ≤ ((n + 1 - m : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith [Real.pi_pos]
    linarith
  rcases le_total (fejerNode (n + 2) m) Real.pi with hpi | hpi
  · exact Real.cos_le_cos_of_nonneg_of_le_pi (div_nonneg Real.pi_pos.le hMpos.le) hpi hlow
  · rw [← Real.cos_two_pi_sub]
    refine Real.cos_le_cos_of_nonneg_of_le_pi (div_nonneg Real.pi_pos.le hMpos.le)
      (by linarith) (by linarith)

/-- Upper bound `cos (fejerNode (n + 2) m) ≤ cos (π / (n + 2))` for `1 ≤ n` and all `m`. -/
theorem cos_fejerNode_le_cos_pi_div {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    Real.cos (fejerNode (n + 2) m) ≤ Real.cos (Real.pi / (n + 2 : ℝ)) := by
  have hMpos : 0 < n + 2 := by omega
  have hmod : m % (n + 2) < n + 2 := Nat.mod_lt m hMpos
  have hper : fejerNode (n + 2) m =
      fejerNode (n + 2) (m % (n + 2)) + (m / (n + 2) : ℕ) * (2 * Real.pi) := by
    rw [fejerNode_def, fejerNode_def]
    have hdiv : (m : ℝ) = ((n + 2 : ℕ) : ℝ) * ((m / (n + 2) : ℕ) : ℝ) +
        ((m % (n + 2) : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_add_mod m (n + 2)).symm
    have hMne : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [hdiv]
    field_simp [hMne]
    ring
  rw [hper, Real.cos_add_nat_mul_two_pi]
  exact cos_fejerNode_le_cos_pi_div_of_lt hn hmod

/-- Strict bound `cos (fejerNode (n + 2) m) < cos (π / (n + 2))` for `1 ≤ n` and `1 ≤ m ≤ n`. -/
theorem cos_fejerNode_lt_cos_pi_div {n m : ℕ} (hn : 1 ≤ n) (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    Real.cos (fejerNode (n + 2) m) < Real.cos (Real.pi / (n + 2 : ℝ)) := by
  have hMpos : (0 : ℝ) < (n + 2 : ℝ) := by positivity
  have hlow : Real.pi / (n + 2 : ℝ) < fejerNode (n + 2) m := by
    rw [fejerNode_def]
    push_cast
    refine div_lt_div_of_pos_right ?_ hMpos
    have hm1' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    nlinarith [Real.pi_pos]
  have hhigh : fejerNode (n + 2) m < 2 * Real.pi - Real.pi / (n + 2 : ℝ) := by
    have hsym : fejerNode (n + 2) m = 2 * Real.pi - fejerNode (n + 2) (n + 1 - m) := by
      have h := fejerNode_symm (M := n + 2) (m := n + 1 - m) (by omega)
      have hidx : n + 2 - 1 - (n + 1 - m) = m := by omega
      rw [hidx] at h
      exact h
    rw [hsym]
    have hlow' : Real.pi / (n + 2 : ℝ) < fejerNode (n + 2) (n + 1 - m) := by
      rw [fejerNode_def]
      push_cast
      refine div_lt_div_of_pos_right ?_ hMpos
      have hm' : (1 : ℝ) ≤ ((n + 1 - m : ℕ) : ℝ) := by
        exact_mod_cast show 1 ≤ n + 1 - m by omega
      nlinarith [Real.pi_pos]
    linarith
  rcases le_total (fejerNode (n + 2) m) Real.pi with hpi | hpi
  · exact Real.cos_lt_cos_of_nonneg_of_le_pi (div_nonneg Real.pi_pos.le hMpos.le) hpi hlow
  · rw [← Real.cos_two_pi_sub]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (div_nonneg Real.pi_pos.le hMpos.le)
      (by linarith) (by linarith)

/-- Discrete exponential orthogonality on `fejerNode`: if `¬ (M : ℤ) ∣ k`, then the sum of
`exp (k * fejerNode M m * I)` over `m ∈ Finset.range M` vanishes. -/
theorem sum_exp_fejerNode_mul_I_eq_zero {M : ℕ} {k : ℤ} (hk : ¬ (M : ℤ) ∣ k) :
    ∑ m ∈ Finset.range M, Complex.exp ((k : ℤ) * (fejerNode M m : ℂ) * Complex.I) = 0 := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  have hMne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  let w : ℂ := Complex.exp (2 * (k : ℂ) * Real.pi * Complex.I / (M : ℂ))
  have hw_ne : w ≠ 1 := by
    intro hw
    obtain ⟨j, hj⟩ := Complex.exp_eq_one_iff.mp hw
    apply hk
    refine ⟨j, ?_⟩
    apply (@Int.cast_inj ℂ _ _).mp
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast
    have hk_eq : (k : ℂ) = (M : ℂ) * (j : ℂ) := by
      have hmul : 2 * (k : ℂ) * (Real.pi : ℂ) * Complex.I =
          (j : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * (M : ℂ) := by
        exact (div_eq_iff hMne).mp hj
      have hnz : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero
      apply mul_right_cancel₀ hnz
      calc
        (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)
          = 2 * (k : ℂ) * (Real.pi : ℂ) * Complex.I := by ring
        _ = (j : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * (M : ℂ) := hmul
        _ = (M : ℂ) * (j : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by ring
    exact hk_eq
  have hwM : w ^ M = 1 := by
    dsimp [w]
    rw [← Complex.exp_natCast_mul]
    have hexp : (M : ℂ) * (2 * (k : ℂ) * (Real.pi : ℂ) * Complex.I / (M : ℂ)) =
        (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      field_simp [hMne]
    rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
  let c : ℂ := Complex.exp ((k : ℂ) * Real.pi * Complex.I / (M : ℂ))
  have hterm : ∀ m ∈ Finset.range M,
      Complex.exp ((k : ℤ) * (fejerNode M m : ℂ) * Complex.I) = c * w ^ m := by
    intro m _
    dsimp [c, w]
    rw [← Complex.exp_natCast_mul, ← Complex.exp_add]
    congr 1
    rw [fejerNode_def]
    push_cast
    field_simp [hMne]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, geom_sum_eq hw_ne, hwM, sub_self, zero_div,
    mul_zero]

/-- Discrete cosine orthogonality on `fejerNode` for `k : ℤ` not divisible by `M`. -/
theorem sum_cos_int_mul_fejerNode_eq_zero {M : ℕ} {k : ℤ} (hk : ¬ (M : ℤ) ∣ k) :
    ∑ m ∈ Finset.range M, Real.cos ((k : ℝ) * fejerNode M m) = 0 := by
  have h := congr_arg Complex.re (sum_exp_fejerNode_mul_I_eq_zero hk)
  have hre : ∀ m, (Complex.exp ((k : ℤ) * (fejerNode M m : ℂ) * Complex.I)).re =
      Real.cos ((k : ℝ) * fejerNode M m) := by
    intro m
    rw [show (k : ℤ) * (fejerNode M m : ℂ) * Complex.I =
        (((k : ℝ) * fejerNode M m : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re]
  simpa [Complex.re_sum, hre] using h

/-- Discrete cosine orthogonality on `fejerNode` for `k : ℕ` not divisible by `M`. -/
theorem sum_cos_mul_fejerNode_eq_zero {M k : ℕ} (hk : ¬ M ∣ k) :
    ∑ m ∈ Finset.range M, Real.cos ((k : ℝ) * fejerNode M m) = 0 := by
  exact_mod_cast sum_cos_int_mul_fejerNode_eq_zero (M := M) (k := (k : ℤ))
    (fun hdvd ↦ hk (Int.natCast_dvd_natCast.mp hdvd))

/-- Discrete sine sum on `fejerNode` vanishes for every integer frequency `k : ℤ`. -/
theorem sum_sin_mul_fejerNode_eq_zero (M : ℕ) (k : ℤ) :
    ∑ m ∈ Finset.range M, Real.sin ((k : ℝ) * fejerNode M m) = 0 := by
  by_cases hk : (M : ℤ) ∣ k
  · rcases Nat.eq_zero_or_pos M with rfl | hM
    · simp
    obtain ⟨j, rfl⟩ := hk
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    rw [fejerNode_def]
    have harg : (((M : ℤ) * j : ℤ) : ℝ) * ((2 * (m : ℝ) + 1) * Real.pi / (M : ℝ)) =
        ((j * (2 * (m : ℤ) + 1) : ℤ) : ℝ) * Real.pi := by
      have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
      push_cast
      field_simp [hMne]
    rw [harg, Real.sin_int_mul_pi]
  · have h := congr_arg Complex.im (sum_exp_fejerNode_mul_I_eq_zero hk)
    have him : ∀ m, (Complex.exp ((k : ℤ) * (fejerNode M m : ℂ) * Complex.I)).im =
        Real.sin ((k : ℝ) * fejerNode M m) := by
      intro m
      rw [show (k : ℤ) * (fejerNode M m : ℂ) * Complex.I =
          (((k : ℝ) * fejerNode M m : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_ofReal_mul_I_im]
    simpa [Complex.im_sum, him] using h

/-- Discrete cosine sum at frequency `M` over `fejerNode M m` equals `-M`. -/
theorem sum_cos_M_mul_fejerNode (M : ℕ) :
    ∑ m ∈ Finset.range M, Real.cos ((M : ℝ) * fejerNode M m) = -(M : ℝ) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hterm : ∀ m ∈ Finset.range M, Real.cos ((M : ℝ) * fejerNode M m) = -1 := by
    intro m _
    rw [fejerNode_def]
    have harg : (M : ℝ) * ((2 * (m : ℝ) + 1) * Real.pi / (M : ℝ)) =
        Real.pi + (m : ℕ) * (2 * Real.pi) := by
      field_simp [hMne]
      ring
    rw [harg, Real.cos_add_nat_mul_two_pi, Real.cos_pi]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

/-! ### Fejér quadrature weights -/

/-- The `m`-th Fejér quadrature weight `1 - cos (fejerNode (n + 2) m) / cos (π / (n + 2))`. -/
noncomputable def fejerWeight (n m : ℕ) : ℝ :=
  1 - Real.cos (fejerNode (n + 2) m) / Real.cos (Real.pi / (n + 2 : ℝ))

/-- Definitional formula for `Real.fejerWeight`. -/
theorem fejerWeight_def (n m : ℕ) :
    fejerWeight n m =
      1 - Real.cos (fejerNode (n + 2) m) / Real.cos (Real.pi / (n + 2 : ℝ)) := by
  rfl

/-- The `0`-th Fejér weight vanishes when `1 ≤ n`. -/
@[simp]
theorem fejerWeight_zero {n : ℕ} (hn : 1 ≤ n) : fejerWeight n 0 = 0 := by
  rw [fejerWeight_def, fejerNode_def]
  have hcos : Real.cos (Real.pi / (n + 2 : ℝ)) ≠ 0 := (cos_pi_div_add_two_pos n hn).ne'
  have harg : (2 * ((0 : ℕ) : ℝ) + 1) * Real.pi / ((n + 2 : ℕ) : ℝ) =
      Real.pi / (n + 2 : ℝ) := by
    push_cast
    ring
  rw [harg, div_self hcos, sub_self]

/-- The `(n + 1)`-th Fejér weight vanishes when `1 ≤ n`. -/
@[simp]
theorem fejerWeight_succ_self {n : ℕ} (hn : 1 ≤ n) : fejerWeight n (n + 1) = 0 := by
  rw [fejerWeight_def]
  have hsym := fejerNode_symm (M := n + 2) (m := 0) (by omega)
  have hidx : n + 2 - 1 - 0 = n + 1 := by omega
  rw [hidx] at hsym
  have hnode0 : fejerNode (n + 2) 0 = Real.pi / (n + 2 : ℝ) := by
    rw [fejerNode_def]
    push_cast
    ring
  rw [hsym, Real.cos_two_pi_sub, hnode0, div_self (cos_pi_div_add_two_pos n hn).ne', sub_self]

/-- Nonnegativity of `Real.fejerWeight n m` when `1 ≤ n`. -/
theorem fejerWeight_nonneg {n : ℕ} (hn : 1 ≤ n) (m : ℕ) : 0 ≤ fejerWeight n m := by
  rw [fejerWeight_def, sub_nonneg, div_le_one (cos_pi_div_add_two_pos n hn)]
  exact cos_fejerNode_le_cos_pi_div hn m

/-- Strict positivity of `Real.fejerWeight n m` for `1 ≤ n` and `1 ≤ m ≤ n`. -/
theorem fejerWeight_pos {n m : ℕ} (hn : 1 ≤ n) (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    0 < fejerWeight n m := by
  rw [fejerWeight_def, sub_pos, div_lt_one (cos_pi_div_add_two_pos n hn)]
  exact cos_fejerNode_lt_cos_pi_div hn hm1 hmn

/-- Total mass of the Fejér quadrature weights is `n + 2` for `1 ≤ n`. -/
theorem sum_fejerWeight_eq {n : ℕ} (hn : 1 ≤ n) :
    ∑ m ∈ Finset.range (n + 2), fejerWeight n m = (n : ℝ) + 2 := by
  have hsum : ∑ m ∈ Finset.range (n + 2), Real.cos ((1 : ℕ) * fejerNode (n + 2) m) = 0 :=
    sum_cos_mul_fejerNode_eq_zero (M := n + 2) (k := 1) (by
      intro h
      have := Nat.le_of_dvd Nat.one_pos h
      omega)
  simp only [Nat.cast_one, one_mul] at hsum
  simp_rw [fejerWeight_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, ← Finset.sum_div, hsum, zero_div, sub_zero]
  push_cast
  ring

/-- First cosine moment of the Fejér quadrature weights for `1 ≤ n`. -/
theorem sum_fejerWeight_mul_cos_one {n : ℕ} (hn : 1 ≤ n) :
    ∑ m ∈ Finset.range (n + 2), fejerWeight n m * Real.cos (fejerNode (n + 2) m) =
      -((n + 2 : ℝ) / (2 * Real.cos (Real.pi / (n + 2 : ℝ)))) := by
  have hsum1 : ∑ m ∈ Finset.range (n + 2), Real.cos ((1 : ℕ) * fejerNode (n + 2) m) = 0 :=
    sum_cos_mul_fejerNode_eq_zero (M := n + 2) (k := 1) (by
      intro h
      have := Nat.le_of_dvd Nat.one_pos h
      omega)
  have hsum2 : ∑ m ∈ Finset.range (n + 2), Real.cos ((2 : ℕ) * fejerNode (n + 2) m) = 0 :=
    sum_cos_mul_fejerNode_eq_zero (M := n + 2) (k := 2) (by
      intro h
      have := Nat.le_of_dvd (by decide) h
      omega)
  simp only [Nat.cast_one, one_mul] at hsum1
  simp only [Nat.cast_ofNat] at hsum2
  have hsq : ∑ m ∈ Finset.range (n + 2), Real.cos (fejerNode (n + 2) m) ^ 2 =
      ((n : ℝ) + 2) / 2 := by
    have hcos_sq : ∀ m, Real.cos (fejerNode (n + 2) m) ^ 2 =
        1 / 2 + Real.cos (2 * fejerNode (n + 2) m) / 2 := fun m ↦ Real.cos_sq _
    simp_rw [hcos_sq, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.sum_div, hsum2, zero_div, add_zero]
    push_cast
    ring
  have hterm : ∀ m, fejerWeight n m * Real.cos (fejerNode (n + 2) m) =
      Real.cos (fejerNode (n + 2) m) -
        Real.cos (fejerNode (n + 2) m) ^ 2 / Real.cos (Real.pi / (n + 2 : ℝ)) := by
    intro m
    rw [fejerWeight_def]
    ring
  simp_rw [hterm, Finset.sum_sub_distrib, hsum1, ← Finset.sum_div, hsq, zero_sub]
  ring

/-- Vanishing of higher cosine moments (`2 ≤ k ≤ n`) against `Real.fejerWeight`. -/
theorem sum_fejerWeight_mul_cos_eq_zero {n k : ℕ} (hn : 1 ≤ n) (hk2 : 2 ≤ k) (hkn : k ≤ n) :
    ∑ m ∈ Finset.range (n + 2),
      fejerWeight n m * Real.cos ((k : ℝ) * fejerNode (n + 2) m) = 0 := by
  have hsum0 : ∑ m ∈ Finset.range (n + 2), Real.cos ((k : ℝ) * fejerNode (n + 2) m) = 0 :=
    sum_cos_mul_fejerNode_eq_zero (M := n + 2) (k := k) (by
      intro h
      have := Nat.le_of_dvd (by omega) h
      omega)
  have hsum_add :
      ∑ m ∈ Finset.range (n + 2), Real.cos (((k + 1 : ℕ) : ℝ) * fejerNode (n + 2) m) = 0 :=
    sum_cos_mul_fejerNode_eq_zero (M := n + 2) (k := k + 1) (by
      intro h
      have := Nat.le_of_dvd (by omega) h
      omega)
  have hsum_sub :
      ∑ m ∈ Finset.range (n + 2), Real.cos (((k - 1 : ℕ) : ℝ) * fejerNode (n + 2) m) = 0 :=
    sum_cos_mul_fejerNode_eq_zero (M := n + 2) (k := k - 1) (by
      intro h
      have := Nat.le_of_dvd (by omega) h
      omega)
  have hprod : ∀ m, Real.cos ((k : ℝ) * fejerNode (n + 2) m) * Real.cos (fejerNode (n + 2) m) =
      (Real.cos (((k - 1 : ℕ) : ℝ) * fejerNode (n + 2) m) +
        Real.cos (((k + 1 : ℕ) : ℝ) * fejerNode (n + 2) m)) / 2 := by
    intro m
    have h2 := Real.two_mul_cos_mul_cos (fejerNode (n + 2) m) ((k : ℝ) * fejerNode (n + 2) m)
    have hcast1 : fejerNode (n + 2) m - (k : ℝ) * fejerNode (n + 2) m =
        -(((k - 1 : ℕ) : ℝ) * fejerNode (n + 2) m) := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
      ring
    have hcast2 : fejerNode (n + 2) m + (k : ℝ) * fejerNode (n + 2) m =
        ((k + 1 : ℕ) : ℝ) * fejerNode (n + 2) m := by
      push_cast
      ring
    rw [hcast1, Real.cos_neg, hcast2] at h2
    linarith
  have hcos_ne : Real.cos (Real.pi / (n + 2 : ℝ)) ≠ 0 := (cos_pi_div_add_two_pos n hn).ne'
  have hterm : ∀ m, fejerWeight n m * Real.cos ((k : ℝ) * fejerNode (n + 2) m) =
      Real.cos ((k : ℝ) * fejerNode (n + 2) m) -
        (Real.cos (((k - 1 : ℕ) : ℝ) * fejerNode (n + 2) m) +
          Real.cos (((k + 1 : ℕ) : ℝ) * fejerNode (n + 2) m)) /
          (2 * Real.cos (Real.pi / (n + 2 : ℝ))) := by
    intro m
    rw [fejerWeight_def, sub_mul, one_mul, div_mul_eq_mul_div,
      mul_comm _ (Real.cos ((k : ℝ) * fejerNode (n + 2) m)), hprod m]
    field_simp [hcos_ne]
  simp_rw [hterm, Finset.sum_sub_distrib, hsum0, ← Finset.sum_div, Finset.sum_add_distrib,
    hsum_sub, hsum_add, add_zero, zero_div, sub_zero]

/-- Vanishing of all sine moments against `Real.fejerWeight` (integer frequency version). -/
theorem sum_fejerWeight_mul_sin_int_eq_zero (n : ℕ) (k : ℤ) :
    ∑ m ∈ Finset.range (n + 2),
      fejerWeight n m * Real.sin ((k : ℝ) * fejerNode (n + 2) m) = 0 := by
  have hterm : ∀ m, fejerWeight n m * Real.sin ((k : ℝ) * fejerNode (n + 2) m) =
      Real.sin ((k : ℝ) * fejerNode (n + 2) m) -
        (Real.sin (((k - 1 : ℤ) : ℝ) * fejerNode (n + 2) m) +
          Real.sin (((k + 1 : ℤ) : ℝ) * fejerNode (n + 2) m)) /
          (2 * Real.cos (Real.pi / (n + 2 : ℝ))) := by
    intro m
    have h2 := Real.two_mul_sin_mul_cos ((k : ℝ) * fejerNode (n + 2) m) (fejerNode (n + 2) m)
    have hcast1 : (k : ℝ) * fejerNode (n + 2) m - fejerNode (n + 2) m =
        ((k - 1 : ℤ) : ℝ) * fejerNode (n + 2) m := by
      push_cast
      ring
    have hcast2 : (k : ℝ) * fejerNode (n + 2) m + fejerNode (n + 2) m =
        ((k + 1 : ℤ) : ℝ) * fejerNode (n + 2) m := by
      push_cast
      ring
    rw [hcast1, hcast2] at h2
    have hsin_prod :
        Real.sin ((k : ℝ) * fejerNode (n + 2) m) * Real.cos (fejerNode (n + 2) m) =
          (Real.sin (((k - 1 : ℤ) : ℝ) * fejerNode (n + 2) m) +
            Real.sin (((k + 1 : ℤ) : ℝ) * fejerNode (n + 2) m)) / 2 := by
      linarith
    rw [fejerWeight_def, sub_mul, one_mul, div_mul_eq_mul_div,
      mul_comm _ (Real.sin ((k : ℝ) * fejerNode (n + 2) m)), hsin_prod]
    ring
  simp_rw [hterm, Finset.sum_sub_distrib, sum_sin_mul_fejerNode_eq_zero, ← Finset.sum_div,
    Finset.sum_add_distrib, sum_sin_mul_fejerNode_eq_zero, add_zero, zero_div, sub_zero]

/-- Vanishing of all sine moments against `Real.fejerWeight`. -/
theorem sum_fejerWeight_mul_sin_eq_zero (n k : ℕ) :
    ∑ m ∈ Finset.range (n + 2),
      fejerWeight n m * Real.sin ((k : ℝ) * fejerNode (n + 2) m) = 0 := by
  exact_mod_cast sum_fejerWeight_mul_sin_int_eq_zero n (k : ℤ)

end Real
