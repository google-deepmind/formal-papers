/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.QuadraticForm.MeanSquare.Defs

import PaperLib.NumberTheory.QuadraticForm.MeanSquare.HyperbolaBounds

/-!
# Unconditional Mean-Square Asymptotics for Gaussian and Eisenstein Binary Quadratic Forms

This module proves unconditional `O(x)` mean-square asymptotics (matching W. Müller's binary
formula `A_q x log x + O(x)`) under standard Lean axioms for the canonical Gaussian and Eisenstein
binary quadratic forms and their associated `2 × 2` even positive-definite Gram matrices.

## Main results

* `TauCeti.BinaryQuadraticForm.isBigO_sum_reprCount_sq_one_zero_one_sub`: `O(x)` mean-square
  error term for `⟨1, 0, 1⟩` (`x^2 + y^2`, discriminant `-4`) with leading constant `4`.
* `TauCeti.BinaryQuadraticForm.isBigO_sum_reprCount_sq_one_one_one_sub`: `O(x)` mean-square
  error term for `⟨1, 1, 1⟩` (`x^2 + x y + y^2`, discriminant `-3`) with leading constant `6`.
* `ModularForm.isBigO_sum_gramReprCount_two_smul_one_sq_sub_mullerBinaryConst`: `O(x)`
  mean-square error term for `(2 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ)` with constant
  `mullerBinaryConst 4 = 4`.
* `ModularForm.isBigO_sum_gramReprCount_four_smul_one_sq_sub`,
  `ModularForm.not_isBigO_sum_gramReprCount_four_smul_one_sq_sub_mullerBinaryConst`: `O(x)`
  asymptotic with constant `2` for the imprimitive matrix `4 I_2`, and disproof of the primitive
  constant `mullerBinaryConst 16 = 3 / 2`.

## References

* W. Müller, *The mean square of Dirichlet series associated with automorphic forms*,
  Monatsh. Math. **113** (1992), 121–159, `doi:10.1007/bf01303063`.
* H. Davenport, *Multiplicative Number Theory*, 2nd ed., Graduate Texts in Mathematics **74**,
  Springer, 1980, `doi:10.1007/978-1-4757-5927-3`.
* G. H. Hardy and E. M. Wright, *An Introduction to the Theory of Numbers*, 6th ed.,
  Oxford University Press, 2008, `doi:10.1093/oso/9780199219858.001.0001`.
* H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory I: Classical Theory*,
  Cambridge Studies in Advanced Mathematics **97**, Cambridge University Press, 2006,
  `doi:10.1017/cbo9780511618314`.
* Zhipeng Lu, Xianchang Meng, *Asymptotic estimate on the distance energy of lattices*,
  arXiv:2211.12682 (2022) (source licensed under CC0 1.0).

## Tags

binary quadratic forms, mean square, divisor sum, Gaussian integers, Eisenstein integers
-/

public section

open Asymptotics Filter Finset
open scoped ArithmeticFunction ArithmeticFunction.zeta Topology Real

namespace TauCeti.BinaryQuadraticForm

open ModularForm

private theorem sum_divisors_zeta_mul_quadChar {D : ℤ} {n : ℕ} :
    ((ζ : ArithmeticFunction ℝ) * quadCharArith D) n =
      ∑ d ∈ n.divisors, (TauCeti.kroneckerSym D (d : ℤ) : ℝ) := by
  rw [ArithmeticFunction.coe_zeta_mul_apply]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  exact quadCharArith_apply D (Nat.ne_of_gt (Nat.pos_of_mem_divisors hd))

private theorem kroneckerSym_prime_eq_one_or_neg_one_of_coprime {D : ℤ} {p : ℕ}
    (hcop : p.Coprime D.natAbs) :
    TauCeti.kroneckerSym D (p : ℤ) = 1 ∨ TauCeti.kroneckerSym D (p : ℤ) = -1 := by
  rcases TauCeti.kroneckerSym_trichotomy D (p : ℤ) with h0 | h1 | hm1
  · rw [TauCeti.kroneckerSym_eq_zero_iff] at h0
    exact absurd (by simpa [Int.gcd_eq_natAbs_gcd_natAbs] using hcop.symm.gcd_eq_one) h0
  · exact Or.inl h1
  · exact Or.inr hm1

private theorem isBigO_sum_reprCount_sq_sub_of_divisor_formula
    (f : BinaryQuadraticForm ℤ) {D : ℤ} {p₀ : ℕ} (hp₀ : p₀.Prime) (hDne : D ≠ -1)
    {c₀ : ℤ} {L A : ℝ}
    (hchar_p₀ : TauCeti.kroneckerSym D (p₀ : ℤ) = 0)
    (hchar_odd : ∀ {p : ℕ}, p.Prime → p ≠ p₀ →
      TauCeti.kroneckerSym D (p : ℤ) = 1 ∨ TauCeti.kroneckerSym D (p : ℤ) = -1)
    (hchar : ∀ y : ℝ, |PaperLib.ArithmeticFunction.summatory (quadCharArith D) y| ≤ 1)
    (hlim : Tendsto (fun K : ℕ ↦ ∑ n ∈ Icc 1 K, quadCharArith D n / (n : ℝ)) atTop (𝓝 L))
    (hrepr : ∀ {n : ℕ}, 1 ≤ n →
      (f.reprCount n : ℤ) = c₀ * ∑ d ∈ n.divisors, TauCeti.kroneckerSym D (d : ℤ))
    (hconst : L ^ 2 * (6 / (π ^ 2 * (1 + 1 / (p₀ : ℝ)))) * (c₀ : ℝ) ^ 2 = A) :
    (fun x : ℝ ↦
        (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (f.reprCount n : ℝ) ^ 2) - A * x * Real.log x)
      =O[Filter.atTop] (fun x : ℝ ↦ x) := by
  -- Step 1: Scale the character-twisted divisor mean-square bound by `c₀ ^ 2`.
  have hO := (ModularForm.isBigO_summatory_pmul_zeta_mul_quadChar_sub hp₀ hDne
    hchar_p₀ hchar_odd hchar hlim).const_mul_left ((c₀ : ℝ) ^ 2)
  refine hO.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x _
  -- Step 2: Identify `f.reprCount n` with `c₀ * (ζ * quadCharArith D) n` for `1 ≤ n`.
  have hsum_eq :
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (f.reprCount n : ℝ) ^ 2) =
        (c₀ : ℝ) ^ 2 * PaperLib.ArithmeticFunction.summatory
          (((ζ : ArithmeticFunction ℝ) * ModularForm.quadCharArith D).pmul
            ((ζ : ArithmeticFunction ℝ) * ModularForm.quadCharArith D)) x := by
    rw [PaperLib.ArithmeticFunction.summatory_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hr : (f.reprCount n : ℝ) =
        (c₀ : ℝ) * ((ζ : ArithmeticFunction ℝ) * ModularForm.quadCharArith D) n := by
      have hreal : (f.reprCount n : ℝ) =
          (c₀ : ℝ) * ∑ d ∈ n.divisors, (TauCeti.kroneckerSym D (d : ℤ) : ℝ) := by
        exact_mod_cast hrepr (Finset.mem_Icc.mp hn).1
      rw [hreal, sum_divisors_zeta_mul_quadChar]
    rw [ArithmeticFunction.pmul_apply, hr]
    ring
  rw [hsum_eq, ← hconst]
  ring

/-- Unconditional `O(x)` mean-square asymptotic for the Gaussian sum-of-two-squares form
`⟨1, 0, 1⟩` (`x^2 + y^2`, discriminant `-4`, `mullerBinaryConst 4 = 4`):
`∑_{1 ≤ n ≤ ⌊x⌋₊} r(n)^2 - 4 * x * log x = O(x)`. -/
theorem isBigO_sum_reprCount_sq_one_zero_one_sub :
    (fun x : ℝ ↦ (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        ((⟨1, 0, 1⟩ : BinaryQuadraticForm ℤ).reprCount n : ℝ) ^ 2) - 4 * x * Real.log x)
      =O[Filter.atTop] (fun x : ℝ ↦ x) := by
  refine isBigO_sum_reprCount_sq_sub_of_divisor_formula ⟨1, 0, 1⟩ Nat.prime_two (by decide)
    (by rw [TauCeti.kroneckerSym_eq_zero_iff]; decide) ?_
    ModularForm.abs_summatory_quadChar_neg_four_le ModularForm.lval_neg_four
    (fun hn ↦ reprCount_mk_one_zero_one hn) ?_
  · intro p hp hp2
    refine kroneckerSym_prime_eq_one_or_neg_one_of_coprime ?_
    refine hp.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_
    have h4 : (-4 : ℤ).natAbs = 2 ^ 2 := rfl
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow (h4 ▸ hdvd)))
  · have hpi : π ≠ 0 := Real.pi_ne_zero
    field_simp
    norm_num

/-- Unconditional `O(x)` mean-square asymptotic for the Eisenstein norm form `⟨1, 1, 1⟩`
(`x^2 + x y + y^2`, discriminant `-3`, `mullerBinaryConst 3 = 6`):
`∑_{1 ≤ n ≤ ⌊x⌋₊} r(n)^2 - 6 * x * log x = O(x)`. -/
theorem isBigO_sum_reprCount_sq_one_one_one_sub :
    (fun x : ℝ ↦ (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        ((⟨1, 1, 1⟩ : BinaryQuadraticForm ℤ).reprCount n : ℝ) ^ 2) - 6 * x * Real.log x)
      =O[Filter.atTop] (fun x : ℝ ↦ x) := by
  refine isBigO_sum_reprCount_sq_sub_of_divisor_formula ⟨1, 1, 1⟩ Nat.prime_three (by decide)
    (by rw [TauCeti.kroneckerSym_eq_zero_iff]; decide) ?_
    ModularForm.abs_summatory_quadChar_neg_three_le ModularForm.lval_neg_three
    (fun hn ↦ reprCount_mk_one_one_one hn) ?_
  · intro p hp hp3
    refine kroneckerSym_prime_eq_one_or_neg_one_of_coprime ?_
    refine hp.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_
    have h3 : (-3 : ℤ).natAbs = 3 := rfl
    exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (h3 ▸ hdvd))
  · have hpi : π ≠ 0 := Real.pi_ne_zero
    field_simp
    norm_num

end TauCeti.BinaryQuadraticForm

namespace ModularForm

/-- Unconditional `O(x)` mean-square asymptotic for the primitive even positive-definite Gram
matrix `2 I_2` (`det = 4`, matching `mullerBinaryConst 4 = 4`). -/
theorem isBigO_sum_gramReprCount_two_smul_one_sq_sub_mullerBinaryConst :
    (fun x : ℝ ↦ (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        (gramReprCount ((2 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ)) n : ℝ) ^ 2) -
        mullerBinaryConst (((2 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ)).det.natAbs) *
          x * Real.log x)
      =O[Filter.atTop] (fun x : ℝ ↦ x) := by
  have hdet : ((2 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ)).det.natAbs = 4 := by
    rw [Matrix.det_smul, Matrix.det_one, Fintype.card_fin]
    norm_num
  have hgram : (⟨1, 0, 1⟩ : TauCeti.BinaryQuadraticForm ℤ).evenGram =
      (2 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ) :=
    TauCeti.BinaryQuadraticForm.evenGram_mk_one_zero_one
  have hrepr (n : ℕ) :
      gramReprCount ((2 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ)) n =
        (⟨1, 0, 1⟩ : TauCeti.BinaryQuadraticForm ℤ).reprCount n := by
    rw [← hgram, TauCeti.BinaryQuadraticForm.gramReprCount_evenGram (by decide) (by decide)]
  rw [hdet, mullerBinaryConst_four]
  simpa only [hrepr] using TauCeti.BinaryQuadraticForm.isBigO_sum_reprCount_sq_one_zero_one_sub

/-- Unconditional `O(x)` mean-square asymptotic for the imprimitive even positive-definite Gram
matrix `4 I_2` (`det = 16`): `∑_{1 ≤ n ≤ ⌊x⌋₊} r_{4 I_2}(n)^2 - 2 x log x = O(x)`. -/
theorem isBigO_sum_gramReprCount_four_smul_one_sq_sub :
    (fun x : ℝ ↦ (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        (gramReprCount ((4 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ)) n : ℝ) ^ 2) -
        2 * x * Real.log x)
      =O[Filter.atTop] (fun x : ℝ ↦ x) := by
  have h4eq : ((4 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ)) =
      (2 : ℤ) • ((2 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ)) := by
    rw [smul_smul]; norm_num
  have h2is := isEvenPosDefGram_two_smul_one 2
  -- Step 1: Drop odd indices (where `r_{4 I_2}(n) = 0`) and reindex `n = 2 m`.
  have hsum_eq (x : ℝ) (hx : 0 ≤ x) :
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          (gramReprCount ((4 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ)) n : ℝ) ^ 2) =
        ∑ m ∈ Finset.Icc 1 ⌊x / 2⌋₊,
          (gramReprCount ((2 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ)) m : ℝ) ^ 2 := by
    have hsplit : (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          (gramReprCount ((4 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ)) n : ℝ) ^ 2) =
        ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter Even,
          (gramReprCount ((4 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ)) n : ℝ) ^ 2 := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 ⌊x⌋₊) Even]
      have hodd : (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ ¬ Even n),
          (gramReprCount ((4 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ)) n : ℝ) ^ 2) = 0 := by
        refine Finset.sum_eq_zero fun n hn ↦ ?_
        obtain ⟨r, rfl⟩ := Nat.not_even_iff_odd.mp (Finset.mem_filter.mp hn).2
        rw [h4eq, gramReprCount_two_smul_mul_two_add_one h2is r, Nat.cast_zero,
          zero_pow two_ne_zero]
      rw [hodd, add_zero]
    rw [hsplit]
    refine Finset.sum_nbij' (fun n ↦ n / 2) (fun m ↦ 2 * m) ?_ ?_ ?_ ?_ ?_
    · intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hnIcc, r, rfl⟩
      obtain ⟨hn1, hn_x⟩ := Finset.mem_Icc.mp hnIcc
      refine Finset.mem_Icc.mpr ⟨by omega, ?_⟩
      have h_le : ((2 * r : ℕ) : ℝ) ≤ x := by
        have h2 : ((r + r : ℕ) : ℝ) ≤ x := (Nat.cast_le.mpr hn_x).trans (Nat.floor_le hx)
        rwa [show 2 * r = r + r by omega]
      rw [show (r + r) / 2 = r by omega]
      exact Nat.le_floor (by push_cast at h_le; linarith)
    · intro m hm
      obtain ⟨hm1, hm_x⟩ := Finset.mem_Icc.mp hm
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, ?_⟩, ⟨m, by omega⟩⟩
      have hm_le : (m : ℝ) ≤ x / 2 := (Nat.cast_le.mpr hm_x).trans (Nat.floor_le (by linarith))
      exact Nat.le_floor (by push_cast; linarith)
    · intro n hn
      obtain ⟨r, rfl⟩ := (Finset.mem_filter.mp hn).2; omega
    · intro m _; omega
    · intro n hn
      obtain ⟨r, rfl⟩ := (Finset.mem_filter.mp hn).2
      rw [show r + r = 2 * r by omega, Nat.mul_div_cancel_left r (by decide),
        h4eq, gramReprCount_two_smul_mul_two h2is r]
  -- Step 2: Rescale `2 I_2` at `x / 2` and absorb the `2 * log 2 * x` shift into `O(x)`.
  have hO := isBigO_sum_gramReprCount_two_smul_one_sq_sub_mullerBinaryConst
  have hdet2 : ((2 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ)).det.natAbs = 4 := by
    rw [Matrix.det_smul, Matrix.det_one, Fintype.card_fin]; norm_num
  rw [hdet2, mullerBinaryConst_four] at hO
  have hO_half : (fun x : ℝ ↦
      (∑ m ∈ Finset.Icc 1 ⌊x / 2⌋₊,
        (gramReprCount ((2 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ)) m : ℝ) ^ 2) -
        4 * (x / 2) * Real.log (x / 2)) =O[Filter.atTop] (fun x : ℝ ↦ x) := by
    have htend : Tendsto (fun x : ℝ ↦ x / 2) Filter.atTop Filter.atTop :=
      Filter.Tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 2) tendsto_id
    have hhalf : (fun x : ℝ ↦ x / 2) =O[Filter.atTop] (fun x : ℝ ↦ x) :=
      ((Asymptotics.isBigO_refl (fun x : ℝ ↦ x) Filter.atTop).const_mul_left (1 / 2)).congr'
        (by filter_upwards with x; ring) EventuallyEq.rfl
    exact (hO.comp_tendsto htend).trans hhalf
  have hO_log2 : (fun x : ℝ ↦ 2 * Real.log 2 * x) =O[Filter.atTop] (fun x : ℝ ↦ x) :=
    (Asymptotics.isBigO_refl (fun x : ℝ ↦ x) Filter.atTop).const_mul_left (2 * Real.log 2)
  refine (hO_half.sub hO_log2).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [hsum_eq x hx.le, Real.log_div hx.ne' (by norm_num : (2 : ℝ) ≠ 0)]
  ring

/-- **Sharpness of primitivity in W. Müller's binary theorem**: for the imprimitive even
positive-definite matrix `4 I_2` (`det = 16`), `mullerBinaryConst 16 = 3 / 2 ≠ 2`, so the
primitive constant fails to give an `O(x)` remainder. -/
theorem not_isBigO_sum_gramReprCount_four_smul_one_sq_sub_mullerBinaryConst :
    ¬ ((fun x : ℝ ↦ (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        (gramReprCount ((4 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ)) n : ℝ) ^ 2) -
        mullerBinaryConst (((4 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ)).det.natAbs) *
          x * Real.log x)
      =O[Filter.atTop] (fun x : ℝ ↦ x)) := by
  intro hbad
  have hdet16 : ((4 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ)).det.natAbs = 16 := by
    rw [Matrix.det_smul, Matrix.det_one, Fintype.card_fin]; norm_num
  rw [hdet16, mullerBinaryConst_sixteen] at hbad
  -- Step 1: Subtracting the `O(x)` asymptotic from the candidate gives `-(1/2) x log x = O(x)`.
  have hdiff := (isBigO_sum_gramReprCount_four_smul_one_sq_sub.sub hbad).congr' (by
    filter_upwards with x; ring :
    (fun x : ℝ ↦ ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        (gramReprCount ((4 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ)) n : ℝ) ^ 2) -
        2 * x * Real.log x) -
      ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        (gramReprCount ((4 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ)) n : ℝ) ^ 2) -
        (3 / 2 : ℝ) * x * Real.log x))
      =ᶠ[Filter.atTop] (fun x : ℝ ↦ -(1 / 2 : ℝ) * x * Real.log x)) EventuallyEq.rfl
  -- Step 2: Derive a contradiction for large `x` since `log x → ∞`.
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hdiff
  obtain ⟨x0, hx0⟩ := Filter.eventually_atTop.mp hC
  have h_ex : ∃ x : ℝ, max x0 2 ≤ x ∧ |C| < (1 / 2 : ℝ) * Real.log x := by
    have ht := Real.tendsto_log_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (ht.eventually_gt_atTop (|C|))
    exact ⟨max (max x0 2) M, le_max_left _ _, hM _ (le_max_right _ _)⟩
  obtain ⟨x, hxmin, hC_lt⟩ := h_ex
  have hx_ge_x0 : x0 ≤ x := (le_max_left x0 2).trans hxmin
  have hx_ge_2 : 2 ≤ x := (le_max_right x0 2).trans hxmin
  have h1 := hx0 x hx_ge_x0
  have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by linarith),
    show |-(1 / 2 : ℝ) * x * Real.log x| = (1 / 2 : ℝ) * Real.log x * x by
      rw [show -(1 / 2 : ℝ) * x * Real.log x = -((1 / 2 : ℝ) * Real.log x * x) by ring, abs_neg,
        abs_of_nonneg (by positivity)]] at h1
  have hle_C : (1 / 2 : ℝ) * Real.log x ≤ C := by
    nlinarith [show (0 : ℝ) < x by linarith]
  linarith [le_abs_self C]

end ModularForm
