module

public import PaperLib.NumberTheory.ArithmeticFunction.HyperbolaMethod
public import PaperLib.NumberTheory.QuadraticForm.MeanSquare.Convolution
public import PaperLib.NumberTheory.QuadraticForm.MeanSquare.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Cotangent

/-!
# Hyperbola Mean-Square Bounds for Character-Twisted Divisor Functions

This module proves under standard Lean axioms the Dirichlet hyperbola and partial-summation bounds
needed to establish `O(x)` mean-square asymptotics for binary quadratic forms with
character-twisted divisor representation numbers, together with the explicit
`L(1, χ_{-4}) = π / 4` and `L(1, χ_{-3}) = π / (3 √3)` evaluations and bounded character-sum
estimates.

## Main declarations

* `ModularForm.lval_neg_four`:
  `Tendsto (fun K ↦ ∑ n ∈ Icc 1 K, quadCharArith (-4) n / n) atTop (𝓝 (π / 4))`.
* `ModularForm.lval_neg_three`:
  `Tendsto (fun K ↦ ∑ n ∈ Icc 1 K, quadCharArith (-3) n / n) atTop (𝓝 (π / (3 * √3)))`.
* `ModularForm.abs_summatory_quadChar_neg_four_le`,
  `ModularForm.abs_summatory_quadChar_neg_three_le`: uniform `≤ 1` character summatory bounds.
* `ModularForm.isBigO_summatory_pmul_zeta_mul_quadChar_sub`: `O(x)` error bound for
  `summatory ((ζ * χ_D).pmul (ζ * χ_D)) x - L^2 * (6 / (π^2 (1 + 1/p₀))) * x * log x`.

## References

* Zhipeng Lu, Xianchang Meng, *Asymptotic estimate on the distance energy of lattices*,
  arXiv:2211.12682 (2022) (source licensed under CC0 1.0).
-/

@[expose] public section

open Asymptotics Filter Finset
open scoped ArithmeticFunction ArithmeticFunction.zeta Topology Real

namespace ModularForm

private theorem sum_Ioc_eq_sum_Ico_add_sub {f : ℕ → ℝ} {M N : ℕ} (hMN : M ≤ N) :
    (∑ n ∈ Ioc M N, f n) = (∑ k ∈ Ico M N, f k) + f N - f M := by
  induction N, hMN using Nat.le_induction with
  | base => simp
  | succ N hMN ih =>
    rw [Finset.sum_Ioc_succ_top hMN, ih, Finset.sum_Ico_succ_top hMN]
    ring

private theorem sum_Ico_sub_succ {g : ℕ → ℝ} {M N : ℕ} (hMN : M ≤ N) :
    (∑ k ∈ Ico M N, (g k - g (k + 1))) = g M - g N := by
  induction N, hMN using Nat.le_induction with
  | base => simp
  | succ N hMN ih =>
    rw [Finset.sum_Ico_succ_top hMN, ih]
    ring

private theorem tendsto_sum_quadChar_div {D : ℤ} (hD4 : D ≡ 0 [ZMOD 4] ∨ D ≡ 1 [ZMOD 4])
    (hDneg : D < 0) (L : ℝ)
    (hL : (∑ k ∈ range D.natAbs, (TauCeti.kroneckerSym D k : ℂ) / (D.natAbs : ℂ) *
        (π * Complex.cot (π * ((k : ℂ) / (D.natAbs : ℂ))))) = 2 * (L : ℂ)) :
    Tendsto (fun K : ℕ ↦ ∑ n ∈ Icc 1 K, quadCharArith D n / (n : ℝ)) atTop (𝓝 L) := by
  have hD0 : D ≠ 0 := hDneg.ne
  let : NeZero D.natAbs := ⟨Int.natAbs_ne_zero.mpr hD0⟩
  let χC : DirichletCharacter ℂ D.natAbs := TauCeti.kroneckerChar ℂ D hD4 hD0
  have hχ_odd : χC.Odd := by
    rw [DirichletCharacter.Odd]
    dsimp [χC]
    rw [TauCeti.kroneckerChar_neg_one, Int.sign_eq_neg_one_of_neg hDneg]
    norm_num
  have hχ_ne1 : χC ≠ 1 := by
    intro h1
    have hev : χC.Even := h1 ▸ DirichletCharacter.even_one
    exact DirichletCharacter.Odd.not_even χC hχ_odd hev
  have hcot := χC.two_mul_LFunction_one_eq_sum_mul_cot hχ_odd
  have hsum_zmod : (∑ a : ZMod D.natAbs, χC a / (D.natAbs : ℂ) *
      (π * Complex.cot (π * ((a.val : ℂ) / (D.natAbs : ℂ))))) = 2 * (L : ℂ) := by
    rw [← hL]
    refine Finset.sum_nbij' (fun a : ZMod D.natAbs ↦ a.val)
      (fun k ↦ (k : ZMod D.natAbs)) ?_ ?_ ?_ ?_ ?_
    · intro a _; exact Finset.mem_range.mpr a.val_lt
    · intro _ _; exact Finset.mem_univ _
    · intro a _; exact ZMod.natCast_zmod_val a
    · intro k hk; exact ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)
    · intro a _; rw [TauCeti.kroneckerChar_apply]
  have hLval : χC.LFunction 1 = (L : ℂ) := by
    have h2 : 2 * χC.LFunction 1 = 2 * (L : ℂ) := hcot.trans hsum_zmod
    exact mul_left_cancel₀ two_ne_zero h2
  have hlimC := χC.tendsto_sum_Icc_div_LFunction_one hχ_ne1
  rw [hLval] at hlimC
  have hlimR := Complex.continuous_re.continuousAt.tendsto.comp hlimC
  refine hlimR.congr fun K ↦ ?_
  dsimp only [Function.comp_apply]
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have hn0 : n ≠ 0 := by omega
  rw [TauCeti.kroneckerChar_natCast, quadCharArith_apply D hn0]
  norm_cast

/-- Leibniz–Dirichlet evaluation $\sum_{n=1}^\infty \chi_{-4}(n) / n = \pi / 4$. -/
theorem lval_neg_four :
    Tendsto (fun K : ℕ ↦ ∑ n ∈ Icc 1 K, quadCharArith (-4) n / (n : ℝ)) atTop (𝓝 (π / 4)) := by
  have hD4 : (-4 : ℤ) ≡ 0 [ZMOD 4] ∨ (-4 : ℤ) ≡ 1 [ZMOD 4] := Or.inl (by decide)
  refine tendsto_sum_quadChar_div hD4 (by norm_num) (π / 4) ?_
  rw [show (-4 : ℤ).natAbs = 4 by decide, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  have hk0 : TauCeti.kroneckerSym (-4) 0 = 0 := by
    rw [TauCeti.kroneckerSym_eq_zero_iff]; decide
  have hk1 : TauCeti.kroneckerSym (-4) 1 = 1 := TauCeti.kroneckerSym_one_right (-4)
  have hk2 : TauCeti.kroneckerSym (-4) 2 = 0 := by
    rw [TauCeti.kroneckerSym_eq_zero_iff]; decide
  have hk3 : TauCeti.kroneckerSym (-4) 3 = -1 := by
    rw [TauCeti.kroneckerSym_mod_right' hD4 (m := (3 : ℤ)) (n := (-1 : ℤ)) (by decide)]
    simp
  have hcot1 : Complex.cot (π * ((1 : ℂ) / 4)) = 1 := by
    rw [Complex.cot_eq_cos_div_sin,
      show (π : ℂ) * ((1 : ℂ) / 4) = ((π / 4 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]
    push_cast
    have hsq2 : (√2 : ℂ) / 2 ≠ 0 := by
      exact_mod_cast (div_pos (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)).ne'
    exact div_self hsq2
  have hcot3 : Complex.cot (π * ((3 : ℂ) / 4)) = -1 := by
    rw [Complex.cot_eq_cos_div_sin,
      show (π : ℂ) * ((3 : ℂ) / 4) = ((π - π / 4 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_sub, Real.sin_pi_sub,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    push_cast
    have hsq2 : (√2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  rw [hk0, hk1, hk2, hk3]
  simp only [Int.cast_zero, zero_div, zero_mul, zero_add, Int.cast_one, Int.cast_neg, hcot1, hcot3]
  push_cast
  ring

/-- Dirichlet class-number evaluation $\sum_{n=1}^\infty \chi_{-3}(n) / n = \pi / (3 \sqrt{3})$. -/
theorem lval_neg_three :
    Tendsto (fun K : ℕ ↦ ∑ n ∈ Icc 1 K, quadCharArith (-3) n / (n : ℝ))
      atTop (𝓝 (π / (3 * √3))) := by
  have hD4 : (-3 : ℤ) ≡ 0 [ZMOD 4] ∨ (-3 : ℤ) ≡ 1 [ZMOD 4] := Or.inr (by decide)
  refine tendsto_sum_quadChar_div hD4 (by norm_num) (π / (3 * √3)) ?_
  rw [show (-3 : ℤ).natAbs = 3 by decide, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  have hk0 : TauCeti.kroneckerSym (-3) 0 = 0 := by
    rw [TauCeti.kroneckerSym_eq_zero_iff]; decide
  have hk1 : TauCeti.kroneckerSym (-3) 1 = 1 := TauCeti.kroneckerSym_one_right (-3)
  have hk2 : TauCeti.kroneckerSym (-3) 2 = -1 := by
    rw [TauCeti.kroneckerSym_mod_right' hD4 (m := (2 : ℤ)) (n := (-1 : ℤ)) (by decide)]
    simp
  have hcot1 : Complex.cot (π * ((1 : ℂ) / 3)) = 1 / √3 := by
    rw [Complex.cot_eq_cos_div_sin,
      show (π : ℂ) * ((1 : ℂ) / 3) = ((π / 3 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_three, Real.sin_pi_div_three]
    push_cast
    have hsq3 : (√3 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp
  have hcot2 : Complex.cot (π * ((2 : ℂ) / 3)) = -1 / √3 := by
    rw [Complex.cot_eq_cos_div_sin,
      show (π : ℂ) * ((2 : ℂ) / 3) = ((π - π / 3 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_sub, Real.sin_pi_sub,
      Real.cos_pi_div_three, Real.sin_pi_div_three]
    push_cast
    have hsq3 : (√3 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  rw [hk0, hk1, hk2]
  simp only [Int.cast_zero, zero_div, zero_mul, zero_add, Int.cast_one, Int.cast_neg, hcot1, hcot2]
  push_cast
  ring

/-- Uniform bound $|\sum_{1 \le n \le \lfloor x \rfloor} \chi_{-4}(n)| \le 1$ for all
$x \in \mathbb{R}$. -/
theorem abs_summatory_quadChar_neg_four_le (x : ℝ) :
    |PaperLib.ArithmeticFunction.summatory (quadCharArith (-4)) x| ≤ 1 := by
  have hD4 : (-4 : ℤ) ≡ 0 [ZMOD 4] ∨ (-4 : ℤ) ≡ 1 [ZMOD 4] := Or.inl (by decide)
  rw [PaperLib.ArithmeticFunction.summatory_eq_sum_Ioc]
  set N : ℕ := ⌊x⌋₊
  have hk0 : TauCeti.kroneckerSym (-4) 0 = 0 := by
    rw [TauCeti.kroneckerSym_eq_zero_iff]; decide
  have hk1 : TauCeti.kroneckerSym (-4) 1 = 1 := TauCeti.kroneckerSym_one_right (-4)
  have hk2 : TauCeti.kroneckerSym (-4) 2 = 0 := by
    rw [TauCeti.kroneckerSym_eq_zero_iff]; decide
  have hk3 : TauCeti.kroneckerSym (-4) 3 = -1 := by
    rw [TauCeti.kroneckerSym_mod_right' hD4 (m := (3 : ℤ)) (n := (-1 : ℤ)) (by decide)]
    simp
  have hval (n : ℕ) (hn : 1 ≤ n) :
      quadCharArith (-4) n =
        if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0 := by
    have hn0 : n ≠ 0 := Nat.ne_of_gt hn
    rw [quadCharArith_apply (-4) hn0,
      TauCeti.kroneckerSym_mod_right' hD4 (m := (n : ℤ)) (n := ((n % 4 : ℕ) : ℤ)) (by
        rw [show (-4 : ℤ) = -(4 : ℤ) by rfl, Int.emod_neg, Int.emod_neg]
        norm_cast; simp)]
    have hlt : n % 4 < 4 := Nat.mod_lt n (by decide)
    rcases show n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 by omega with
      h | h | h | h <;> rw [h]
    · rw [Nat.cast_zero, hk0, Int.cast_zero]; norm_num
    · rw [Nat.cast_one, hk1, Int.cast_one]; norm_num
    · rw [Nat.cast_ofNat, hk2, Int.cast_zero]; norm_num
    · rw [Nat.cast_ofNat, hk3]; norm_num
  have hsum_eq : (∑ n ∈ Ioc 0 N, quadCharArith (-4) n) =
      if N % 4 = 1 ∨ N % 4 = 2 then 1 else 0 := by
    induction N with
    | zero => simp
    | succ k ihk =>
      rw [Finset.sum_Ioc_succ_top (Nat.zero_le k), ihk, hval (k + 1) (by omega)]
      have hlt : k % 4 < 4 := Nat.mod_lt k (by decide)
      rcases show k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 by omega with h | h | h | h
      · have h1 : (k + 1) % 4 = 1 := by omega
        rw [ite_eq_right (by omega), ite_eq_left h1, ite_eq_left (Or.inl h1)]; norm_num
      · have h1 : (k + 1) % 4 = 2 := by omega
        rw [ite_eq_left (Or.inl h), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_left (Or.inr h1)]; norm_num
      · have h1 : (k + 1) % 4 = 3 := by omega
        rw [ite_eq_left (Or.inr h), ite_eq_right (by omega), ite_eq_left h1,
          ite_eq_right (by omega)]; norm_num
      · have h1 : (k + 1) % 4 = 0 := by omega
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega)]; norm_num
  rw [hsum_eq]
  split_ifs <;> norm_num

/-- Uniform bound $|\sum_{1 \le n \le \lfloor x \rfloor} \chi_{-3}(n)| \le 1$ for all
$x \in \mathbb{R}$. -/
theorem abs_summatory_quadChar_neg_three_le (x : ℝ) :
    |PaperLib.ArithmeticFunction.summatory (quadCharArith (-3)) x| ≤ 1 := by
  have hD4 : (-3 : ℤ) ≡ 0 [ZMOD 4] ∨ (-3 : ℤ) ≡ 1 [ZMOD 4] := Or.inr (by decide)
  rw [PaperLib.ArithmeticFunction.summatory_eq_sum_Ioc]
  set N : ℕ := ⌊x⌋₊
  have hk0 : TauCeti.kroneckerSym (-3) 0 = 0 := by
    rw [TauCeti.kroneckerSym_eq_zero_iff]; decide
  have hk1 : TauCeti.kroneckerSym (-3) 1 = 1 := TauCeti.kroneckerSym_one_right (-3)
  have hk2 : TauCeti.kroneckerSym (-3) 2 = -1 := by
    rw [TauCeti.kroneckerSym_mod_right' hD4 (m := (2 : ℤ)) (n := (-1 : ℤ)) (by decide)]
    simp
  have hval (n : ℕ) (hn : 1 ≤ n) :
      quadCharArith (-3) n =
        if n % 3 = 1 then 1 else if n % 3 = 2 then -1 else 0 := by
    have hn0 : n ≠ 0 := Nat.ne_of_gt hn
    rw [quadCharArith_apply (-3) hn0,
      TauCeti.kroneckerSym_mod_right' hD4 (m := (n : ℤ)) (n := ((n % 3 : ℕ) : ℤ)) (by
        rw [show (-3 : ℤ) = -(3 : ℤ) by rfl, Int.emod_neg, Int.emod_neg]
        norm_cast; simp)]
    have hlt : n % 3 < 3 := Nat.mod_lt n (by decide)
    rcases show n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 by omega with h | h | h <;> rw [h]
    · rw [Nat.cast_zero, hk0, Int.cast_zero]; norm_num
    · rw [Nat.cast_one, hk1, Int.cast_one]; norm_num
    · rw [Nat.cast_ofNat, hk2]; norm_num
  have hsum_eq : (∑ n ∈ Ioc 0 N, quadCharArith (-3) n) = if N % 3 = 1 then 1 else 0 := by
    induction N with
    | zero => simp
    | succ k ihk =>
      rw [Finset.sum_Ioc_succ_top (Nat.zero_le k), ihk, hval (k + 1) (by omega)]
      have hlt : k % 3 < 3 := Nat.mod_lt k (by decide)
      rcases show k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 by omega with h | h | h
      · have h1 : (k + 1) % 3 = 1 := by omega
        rw [ite_eq_right (by omega), ite_eq_left h1, ite_eq_left h1]; norm_num
      · have h1 : (k + 1) % 3 = 2 := by omega
        rw [ite_eq_left h, ite_eq_right (by omega), ite_eq_left h1,
          ite_eq_right (by omega)]; norm_num
      · have h1 : (k + 1) % 3 = 0 := by omega
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega)]; norm_num
  rw [hsum_eq]
  split_ifs <;> norm_num

private theorem abs_summatory_quadChar_sq_le {D : ℤ}
    (hchar : ∀ y : ℝ, |PaperLib.ArithmeticFunction.summatory (quadCharArith D) y| ≤ 1)
    {x : ℝ} (hx : 0 ≤ x) :
    |PaperLib.ArithmeticFunction.summatory (quadCharArith D * quadCharArith D) x| ≤ 2 * √x + 1 := by
  rw [PaperLib.ArithmeticFunction.summatory_sq_eq_sqrt_hyperbola (quadCharArith D) hx]
  have htri1 : |2 * (∑ a ∈ Icc 1 ⌊√x⌋₊,
      quadCharArith D a * PaperLib.ArithmeticFunction.summatory (quadCharArith D) (x / a))| ≤
      2 * (⌊√x⌋₊ : ℝ) := by
    rw [abs_mul, abs_of_nonneg (by norm_num)]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    calc |∑ a ∈ Icc 1 ⌊√x⌋₊,
          quadCharArith D a * PaperLib.ArithmeticFunction.summatory (quadCharArith D) (x / a)|
        ≤ ∑ a ∈ Icc 1 ⌊√x⌋₊,
            |quadCharArith D a * PaperLib.ArithmeticFunction.summatory (quadCharArith D) (x / a)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a ∈ Icc 1 ⌊√x⌋₊, (1 : ℝ) := Finset.sum_le_sum fun a _ ↦ by
          rw [abs_mul]
          calc |quadCharArith D a| *
                |PaperLib.ArithmeticFunction.summatory (quadCharArith D) (x / a)|
              ≤ 1 * 1 := mul_le_mul (abs_quadCharArith_le_one D a) (hchar (x / a))
                (abs_nonneg _) zero_le_one
            _ = 1 := one_mul 1
      _ = (⌊√x⌋₊ : ℝ) := by simp
  have htri2 : |PaperLib.ArithmeticFunction.summatory (quadCharArith D) (√x) ^ 2| ≤ 1 := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (hchar (√x))
  calc |2 * (∑ a ∈ Icc 1 ⌊√x⌋₊,
        quadCharArith D a * PaperLib.ArithmeticFunction.summatory (quadCharArith D) (x / a)) -
        PaperLib.ArithmeticFunction.summatory (quadCharArith D) (√x) ^ 2|
      ≤ |2 * (∑ a ∈ Icc 1 ⌊√x⌋₊,
          quadCharArith D a * PaperLib.ArithmeticFunction.summatory (quadCharArith D) (x / a))| +
          |PaperLib.ArithmeticFunction.summatory (quadCharArith D) (√x) ^ 2| := abs_sub _ _
    _ ≤ 2 * (⌊√x⌋₊ : ℝ) + 1 := add_le_add htri1 htri2
    _ ≤ 2 * √x + 1 := by gcongr; exact Nat.floor_le (Real.sqrt_nonneg x)

private theorem abs_sum_Ioc_quadChar_div_le {D : ℤ}
    (hchar : ∀ y : ℝ, |PaperLib.ArithmeticFunction.summatory (quadCharArith D) y| ≤ 1)
    {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) :
    |∑ n ∈ Ioc M N, quadCharArith D n / (n : ℝ)| ≤ 4 / (M : ℝ) := by
  let S (k : ℕ) : ℝ := PaperLib.ArithmeticFunction.summatory (quadCharArith D) k
  have hS_le (k : ℕ) : |S k| ≤ 1 := hchar k
  have hterm (n : ℕ) (hn : n ∈ Ioc M N) : quadCharArith D n = S n - S (n - 1) := by
    have hn1 : 1 ≤ n := lt_of_le_of_lt (by omega) (Finset.mem_Ioc.mp hn).1
    change quadCharArith D n = PaperLib.ArithmeticFunction.summatory (quadCharArith D) (n : ℝ) -
      PaperLib.ArithmeticFunction.summatory (quadCharArith D) ((n - 1 : ℕ) : ℝ)
    rw [PaperLib.ArithmeticFunction.summatory_eq_sum_Ioc,
      PaperLib.ArithmeticFunction.summatory_eq_sum_Ioc,
      Nat.floor_natCast, Nat.floor_natCast, ← Nat.sub_add_cancel hn1,
      Finset.sum_Ioc_succ_top (Nat.zero_le _), Nat.add_sub_cancel]
    ring
  have hab : (∑ n ∈ Ioc M N, quadCharArith D n / (n : ℝ)) =
      S N / (N : ℝ) - S M / (M : ℝ) +
        ∑ k ∈ Ico M N, S k * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) := by
    have hsplit : (∑ n ∈ Ioc M N, quadCharArith D n / (n : ℝ)) =
        (∑ n ∈ Ioc M N, S n / (n : ℝ)) - ∑ n ∈ Ioc M N, S (n - 1) / (n : ℝ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [hterm n hn]; ring
    have hshift : (∑ n ∈ Ioc M N, S (n - 1) / (n : ℝ)) =
        ∑ k ∈ Ico M N, S k / ((k + 1 : ℕ) : ℝ) := by
      refine Finset.sum_nbij' (fun n ↦ n - 1) (fun k ↦ k + 1) ?_ ?_ ?_ ?_ ?_
      · intro n hn; obtain ⟨hMn, hnN⟩ := Finset.mem_Ioc.mp hn
        exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      · intro k hk; obtain ⟨hMk, hkN⟩ := Finset.mem_Ico.mp hk
        exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
      · intro n hn; have := (Finset.mem_Ioc.mp hn).1; omega
      · intro k _; omega
      · intro n hn; have := (Finset.mem_Ioc.mp hn).1; rw [Nat.sub_add_cancel (by omega)]
    have hfirst : (∑ n ∈ Ioc M N, S n / (n : ℝ)) =
        (∑ k ∈ Ico M N, S k / (k : ℝ)) + S N / (N : ℝ) - S M / (M : ℝ) :=
      sum_Ioc_eq_sum_Ico_add_sub hMN
    rw [hsplit, hshift, hfirst]
    have hcongr : (∑ k ∈ Ico M N, S k / (k : ℝ)) - (∑ k ∈ Ico M N, S k / ((k + 1 : ℕ) : ℝ)) =
        ∑ k ∈ Ico M N, S k * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    linarith
  rw [hab]
  have htele : (∑ k ∈ Ico M N, (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ))) =
      1 / (M : ℝ) - 1 / (N : ℝ) :=
    sum_Ico_sub_succ hMN
  have hsum_abs : |∑ k ∈ Ico M N, S k * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ))| ≤
      1 / (M : ℝ) - 1 / (N : ℝ) := by
    calc |∑ k ∈ Ico M N, S k * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ))|
        ≤ ∑ k ∈ Ico M N, |S k * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Ico M N, (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hkM : M ≤ k := (Finset.mem_Ico.mp hk).1
          have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
          have hdiff_nn : 0 ≤ 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) := by
            refine sub_nonneg.mpr (one_div_le_one_div_of_le hk0 ?_)
            exact_mod_cast Nat.le_succ k
          rw [abs_mul, abs_of_nonneg hdiff_nn]
          exact mul_le_of_le_one_left hdiff_nn (hS_le k)
      _ = 1 / (M : ℝ) - 1 / (N : ℝ) := htele
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hMN_le : 1 / (N : ℝ) ≤ 1 / (M : ℝ) := one_div_le_one_div_of_le hMpos (by exact_mod_cast hMN)
  calc |S N / (N : ℝ) - S M / (M : ℝ) +
        ∑ k ∈ Ico M N, S k * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ))|
      ≤ |S N / (N : ℝ)| + |S M / (M : ℝ)| +
          |∑ k ∈ Ico M N, S k * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ))| := by
        grw [abs_add_le, abs_sub]
    _ ≤ 1 / (N : ℝ) + 1 / (M : ℝ) + (1 / (M : ℝ) - 1 / (N : ℝ)) := by
        gcongr
        · rw [abs_div, abs_of_pos hNpos]; exact div_le_div_of_nonneg_right (hS_le N) hNpos.le
        · rw [abs_div, abs_of_pos hMpos]; exact div_le_div_of_nonneg_right (hS_le M) hMpos.le
    _ = 2 / (M : ℝ) := by ring
    _ ≤ 4 / (M : ℝ) := by gcongr; norm_num

private noncomputable def quadCharDiv (D : ℤ) : ArithmeticFunction ℝ where
  toFun n := if n = 0 then 0 else quadCharArith D n / (n : ℝ)
  map_zero' := rfl

private theorem abs_summatory_quadCharDiv_sub_L_le {D : ℤ} {L : ℝ}
    (hchar : ∀ y : ℝ, |PaperLib.ArithmeticFunction.summatory (quadCharArith D) y| ≤ 1)
    (hlim : Tendsto (fun K : ℕ ↦ ∑ n ∈ Icc 1 K, quadCharArith D n / (n : ℝ)) atTop (𝓝 L))
    {y : ℝ} (hy : 1 ≤ y) :
    |PaperLib.ArithmeticFunction.summatory (quadCharDiv D) y - L| ≤ 8 / y := by
  set M : ℕ := ⌊y⌋₊
  have hM1 : 1 ≤ M := Nat.floor_pos.mpr hy
  have hS_eq : PaperLib.ArithmeticFunction.summatory (quadCharDiv D) y =
      ∑ n ∈ Icc 1 M, quadCharArith D n / (n : ℝ) := by
    rw [PaperLib.ArithmeticFunction.summatory_apply]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
    simp [quadCharDiv, hn0]
  have htail_lim : Tendsto (fun N : ℕ ↦ ∑ n ∈ Ioc M N, quadCharArith D n / (n : ℝ)) atTop
      (𝓝 (L - ∑ n ∈ Icc 1 M, quadCharArith D n / (n : ℝ))) := by
    have hsub := hlim.sub_const (∑ n ∈ Icc 1 M, quadCharArith D n / (n : ℝ))
    refine hsub.congr' ?_
    filter_upwards [eventually_ge_atTop M] with N hMN
    have hpart : (∑ n ∈ Icc 1 N, quadCharArith D n / (n : ℝ)) =
        (∑ n ∈ Icc 1 M, quadCharArith D n / (n : ℝ)) +
          ∑ n ∈ Ioc M N, quadCharArith D n / (n : ℝ) := by
      rw [← Finset.Ico_add_one_right_eq_Icc, ← Finset.Ico_add_one_right_eq_Icc,
        ← Finset.Icc_add_one_left_eq_Ioc, ← Finset.Ico_add_one_right_eq_Icc]
      exact (Finset.sum_Ico_consecutive _ (by omega : 1 ≤ M + 1) (by omega : M + 1 ≤ N + 1)).symm
    linarith
  have htail_le : |L - ∑ n ∈ Icc 1 M, quadCharArith D n / (n : ℝ)| ≤ 4 / (M : ℝ) := by
    refine le_of_tendsto htail_lim.abs ?_
    filter_upwards [eventually_ge_atTop M] with N hMN
    exact abs_sum_Ioc_quadChar_div_le hchar hM1 hMN
  have hhalf : y / 2 ≤ (M : ℝ) := by
    by_cases hy2 : y < 2
    · have h1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
      linarith
    · have hlt := Nat.sub_one_lt_floor y
      linarith
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
  rw [hS_eq, abs_sub_comm]
  calc |L - ∑ n ∈ Icc 1 M, quadCharArith D n / (n : ℝ)|
      ≤ 4 / (M : ℝ) := htail_le
    _ ≤ 4 / (y / 2) := div_le_div_of_nonneg_left (by norm_num) (by linarith) hhalf
    _ = 8 / y := by ring

private theorem abs_summatory_quadChar_sq_div_sub_sq_le {D : ℤ} {L : ℝ}
    (hchar : ∀ y : ℝ, |PaperLib.ArithmeticFunction.summatory (quadCharArith D) y| ≤ 1)
    (hlim : Tendsto (fun K : ℕ ↦ ∑ n ∈ Icc 1 K, quadCharArith D n / (n : ℝ)) atTop (𝓝 L))
    {z : ℝ} (hz : 1 ≤ z) :
    |PaperLib.ArithmeticFunction.summatory (quadCharDiv D * quadCharDiv D) z - L ^ 2| ≤
      80 / √z := by
  have hz0 : 0 ≤ z := by linarith
  have hsz1 : 1 ≤ √z := Real.one_le_sqrt.mpr hz
  have hsz_le_z : √z ≤ z := Real.sqrt_le_iff.mpr ⟨hz0, by nlinarith⟩
  rw [PaperLib.ArithmeticFunction.summatory_sq_eq_sqrt_hyperbola (quadCharDiv D) hz0]
  set M : ℕ := ⌊√z⌋₊
  have hM_le : (M : ℝ) ≤ √z := Nat.floor_le (Real.sqrt_nonneg z)
  let S := PaperLib.ArithmeticFunction.summatory (quadCharDiv D)
  have hS_M : S (√z) = ∑ a ∈ Icc 1 M, quadCharDiv D a := by
    change PaperLib.ArithmeticFunction.summatory (quadCharDiv D) (√z) = _
    rw [PaperLib.ArithmeticFunction.summatory_apply]
  have hid : 2 * (∑ a ∈ Icc 1 M, quadCharDiv D a * S (z / a)) - S (√z) ^ 2 - L ^ 2 =
      2 * (∑ a ∈ Icc 1 M, quadCharDiv D a * (S (z / a) - L)) - (L - S (√z)) ^ 2 := by
    have hmul : ∑ a ∈ Icc 1 M, quadCharDiv D a * L = S (√z) * L := by
      rw [← Finset.sum_mul, ← hS_M]
    have hsub : (∑ a ∈ Icc 1 M, quadCharDiv D a * (S (z / a) - L)) =
        (∑ a ∈ Icc 1 M, quadCharDiv D a * S (z / a)) - ∑ a ∈ Icc 1 M, quadCharDiv D a * L := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ ↦ by ring
    rw [hsub, hmul]
    ring
  rw [hid]
  have hterm1 : |2 * ∑ a ∈ Icc 1 M, quadCharDiv D a * (S (z / a) - L)| ≤ 16 / √z := by
    rw [abs_mul, abs_of_nonneg (by norm_num)]
    calc 2 * |∑ a ∈ Icc 1 M, quadCharDiv D a * (S (z / a) - L)|
        ≤ 2 * ∑ a ∈ Icc 1 M, |quadCharDiv D a * (S (z / a) - L)| := by
          gcongr; exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ 2 * ∑ _a ∈ Icc 1 M, (8 / z) := by
          gcongr with a ha
          have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
          have ha0 : a ≠ 0 := by omega
          have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
          have ha_le_z : (a : ℝ) ≤ z :=
            ((Nat.cast_le.mpr (Finset.mem_Icc.mp ha).2).trans hM_le).trans hsz_le_z
          have hza1 : 1 ≤ z / (a : ℝ) := (one_le_div ha_pos).mpr ha_le_z
          have hq_le : |quadCharDiv D a| ≤ 1 / (a : ℝ) := by
            simp only [quadCharDiv, ArithmeticFunction.coe_mk, ite_eq_right ha0, abs_div,
              abs_of_pos ha_pos]
            exact div_le_div_of_nonneg_right (abs_quadCharArith_le_one D a) ha_pos.le
          have herr_le : |S (z / a) - L| ≤ 8 / (z / a) :=
            abs_summatory_quadCharDiv_sub_L_le hchar hlim hza1
          rw [abs_mul]
          calc |quadCharDiv D a| * |S (z / a) - L|
              ≤ (1 / (a : ℝ)) * (8 / (z / (a : ℝ))) :=
                mul_le_mul hq_le herr_le (abs_nonneg _) (by positivity)
            _ = 8 / z := by field_simp
      _ = 2 * ((M : ℝ) * (8 / z)) := by simp
      _ ≤ 2 * (√z * (8 / z)) := by gcongr
      _ = 16 / √z := by
          have hz_eq : z = √z * √z := (Real.mul_self_sqrt hz0).symm
          conv_lhs => rhs; rhs; rw [hz_eq]
          field_simp; norm_num
  have hterm2 : |(L - S (√z)) ^ 2| ≤ 64 / √z := by
    rw [abs_pow, ← abs_sub_comm (S (√z)) L]
    have h1 : |S (√z) - L| ≤ 8 / √z := abs_summatory_quadCharDiv_sub_L_le hchar hlim hsz1
    calc |S (√z) - L| ^ 2 ≤ (8 / √z) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = (64 / √z) * (1 / √z) := by ring
      _ ≤ (64 / √z) * 1 := by
          gcongr
          exact div_le_one_of_le₀ hsz1 (by positivity)
      _ = 64 / √z := mul_one _
  calc |2 * ∑ a ∈ Icc 1 M, quadCharDiv D a * (S (z / a) - L) - (L - S (√z)) ^ 2|
      ≤ |2 * ∑ a ∈ Icc 1 M, quadCharDiv D a * (S (z / a) - L)| + |(L - S (√z)) ^ 2| :=
        abs_sub _ _
    _ ≤ 16 / √z + 64 / √z := add_le_add hterm1 hterm2
    _ = 80 / √z := by ring

private theorem sum_Icc_quadCharDiv_mul_eq {D : ℤ} (z : ℝ) :
    PaperLib.ArithmeticFunction.summatory (quadCharDiv D * quadCharDiv D) z =
      ∑ d ∈ Icc 1 ⌊z⌋₊, (quadCharArith D * quadCharArith D) d / (d : ℝ) := by
  rw [PaperLib.ArithmeticFunction.summatory_apply]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd0 : d ≠ 0 := by have := (Finset.mem_Icc.mp hd).1; omega
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply, Finset.sum_div]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hmul := (Nat.mem_divisorsAntidiagonal.mp hp).1
  have hp10 : p.1 ≠ 0 := fun h ↦ hd0 (by rw [← hmul, h, zero_mul])
  have hp20 : p.2 ≠ 0 := fun h ↦ hd0 (by rw [← hmul, h, mul_zero])
  simp only [quadCharDiv, ArithmeticFunction.coe_mk, ite_eq_right hp10, ite_eq_right hp20]
  rw [← hmul]
  push_cast
  ring

private theorem sum_inv_sqrt_le (M : ℕ) :
    ∑ k ∈ Icc 1 M, (1 : ℝ) / √(k : ℝ) ≤ 2 * √(M : ℝ) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_succ_top (by omega : 1 ≤ M + 1),
      Finset.Ico_add_one_right_eq_Icc]
    have hstep : (1 : ℝ) / √((M + 1 : ℕ) : ℝ) ≤
        2 * √((M + 1 : ℕ) : ℝ) - 2 * √(M : ℝ) := by
      have hpos : 0 < √((M + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
      have hsum_pos : 0 < √((M + 1 : ℕ) : ℝ) + √(M : ℝ) := by positivity
      have hdiff : √((M + 1 : ℕ) : ℝ) - √(M : ℝ) =
          1 / (√((M + 1 : ℕ) : ℝ) + √(M : ℝ)) := by
        rw [eq_div_iff hsum_pos.ne']
        have hsq1 : √((M + 1 : ℕ) : ℝ) ^ 2 = ((M + 1 : ℕ) : ℝ) := Real.sq_sqrt (by positivity)
        have hsq2 : √(M : ℝ) ^ 2 = (M : ℝ) := Real.sq_sqrt (by positivity)
        nlinarith [show ((M + 1 : ℕ) : ℝ) = (M : ℝ) + 1 by push_cast; ring]
      rw [show 2 * √((M + 1 : ℕ) : ℝ) - 2 * √(M : ℝ) =
          2 * (√((M + 1 : ℕ) : ℝ) - √(M : ℝ)) by ring, hdiff]
      have hle : √((M + 1 : ℕ) : ℝ) + √(M : ℝ) ≤ 2 * √((M + 1 : ℕ) : ℝ) := by
        have : √(M : ℝ) ≤ √((M + 1 : ℕ) : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ M)
        linarith
      rw [mul_one_div, div_le_div_iff₀ hpos hsum_pos]
      linarith
    linarith

private theorem summatory_zeta_sq_eq (x : ℝ) :
    PaperLib.ArithmeticFunction.summatory
        ((ζ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ)) x =
      ((PaperLib.ArithmeticFunction.summatory (ArithmeticFunction.sigma 0) x : ℕ) : ℝ) := by
  rw [PaperLib.ArithmeticFunction.summatory_apply, PaperLib.ArithmeticFunction.summatory_apply,
    Nat.cast_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [ArithmeticFunction.coe_zeta_mul_apply (R := ℝ) (f := (ζ : ArithmeticFunction ℝ)),
    ArithmeticFunction.sigma_zero_apply, Finset.card_eq_sum_ones, Nat.cast_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd0 : d ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors hd)
  rw [ArithmeticFunction.natCoe_apply (R := ℝ) (f := ζ),
    ArithmeticFunction.zeta_apply_ne hd0, Nat.cast_one]

private theorem abs_summatory_zeta_sq_sub_le {x : ℝ} (hx : 1 ≤ x) :
    |PaperLib.ArithmeticFunction.summatory
          ((ζ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ)) x -
        (x * Real.log x + (2 * Real.eulerMascheroniConstant - 1) * x)| ≤ 6 * √x := by
  rw [summatory_zeta_sq_eq]
  exact PaperLib.ArithmeticFunction.abs_summatory_sigma_zero_sub_le hx

private theorem log_le_four_rpow_quarter {u : ℝ} (hu : 1 ≤ u) :
    Real.log u ≤ 4 * u ^ (1 / 4 : ℝ) := by
  have hu0 : 0 < u := by linarith
  have hr : 0 < u ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hu0 _
  have h1 := Real.log_le_sub_one_of_pos hr
  rw [Real.log_rpow hu0] at h1
  linarith

private theorem sum_zeta_sq_div_sqrt_le {M : ℕ} (hM : 1 ≤ M) :
    ∑ a ∈ Icc 1 M,
        ((ζ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ)) a / √(a : ℝ) ≤
      (2 * Real.log (M : ℝ) + 2 * |2 * Real.eulerMascheroniConstant - 1| + 20) * √(M : ℝ) := by
  let S (k : ℕ) : ℝ :=
    PaperLib.ArithmeticFunction.summatory
      ((ζ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ)) k
  let c : ℝ := |2 * Real.eulerMascheroniConstant - 1|
  have hS_le (k : ℕ) (hk : 1 ≤ k) (hkM : k ≤ M) :
      S k ≤ (k : ℝ) * (Real.log (M : ℝ) + c + 6) := by
    have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hkMR : (k : ℝ) ≤ (M : ℝ) := by exact_mod_cast hkM
    have hlog : Real.log (k : ℝ) ≤ Real.log (M : ℝ) := Real.log_le_log (by positivity) hkMR
    have hab := (abs_le.mp (abs_summatory_zeta_sq_sub_le hkR)).2
    have hc : (2 * Real.eulerMascheroniConstant - 1) * (k : ℝ) ≤ c * (k : ℝ) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    have hsqrt : √(k : ℝ) ≤ (k : ℝ) := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
    change PaperLib.ArithmeticFunction.summatory
      ((ζ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ)) (k : ℝ) ≤ _
    nlinarith
  have hterm (a : ℕ) (ha : a ∈ Icc 1 M) :
      ((ζ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ)) a = S a - S (a - 1) := by
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    change ((ζ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ)) a =
      PaperLib.ArithmeticFunction.summatory
        ((ζ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ)) (a : ℝ) -
      PaperLib.ArithmeticFunction.summatory
        ((ζ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ)) ((a - 1 : ℕ) : ℝ)
    rw [PaperLib.ArithmeticFunction.summatory_eq_sum_Ioc,
      PaperLib.ArithmeticFunction.summatory_eq_sum_Ioc,
      Nat.floor_natCast, Nat.floor_natCast, ← Nat.sub_add_cancel ha1,
      Finset.sum_Ioc_succ_top (Nat.zero_le _), Nat.add_sub_cancel]
    ring
  have hab : (∑ a ∈ Icc 1 M,
      ((ζ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ)) a / √(a : ℝ)) =
      S M / √(M : ℝ) +
        ∑ k ∈ Ico 1 M, S k * (1 / √(k : ℝ) - 1 / √((k + 1 : ℕ) : ℝ)) := by
    have hsplit : (∑ a ∈ Icc 1 M,
          ((ζ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ)) a / √(a : ℝ)) =
        (∑ a ∈ Icc 1 M, S a / √(a : ℝ)) - ∑ a ∈ Icc 1 M, S (a - 1) / √(a : ℝ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      rw [hterm a ha]; ring
    have hshift : (∑ a ∈ Icc 1 M, S (a - 1) / √(a : ℝ)) =
        ∑ k ∈ Ico 0 M, S k / √((k + 1 : ℕ) : ℝ) := by
      refine Finset.sum_nbij' (fun a ↦ a - 1) (fun k ↦ k + 1) ?_ ?_ ?_ ?_ ?_
      · intro a ha
        obtain ⟨_, haM⟩ := Finset.mem_Icc.mp ha; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      · intro k hk
        obtain ⟨_, hkM⟩ := Finset.mem_Ico.mp hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro a ha; have := (Finset.mem_Icc.mp ha).1; omega
      · intro k _; omega
      · intro a ha; have := (Finset.mem_Icc.mp ha).1; rw [Nat.sub_add_cancel (by omega)]
    have hS0 : S 0 = 0 := by simp [S, PaperLib.ArithmeticFunction.summatory_apply]
    have hshift1 : (∑ k ∈ Ico 0 M, S k / √((k + 1 : ℕ) : ℝ)) =
        ∑ k ∈ Ico 1 M, S k / √((k + 1 : ℕ) : ℝ) := by
      rw [← Finset.sum_Ico_consecutive (f := fun k ↦ S k / √((k + 1 : ℕ) : ℝ))
        (by omega : 0 ≤ 1) hM]
      simp [hS0]
    have hfirst : (∑ a ∈ Icc 1 M, S a / √(a : ℝ)) =
        (∑ k ∈ Ico 1 M, S k / √(k : ℝ)) + S M / √(M : ℝ) := by
      rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_succ_top hM]
    rw [hsplit, hshift, hshift1, hfirst]
    have hsub_sum : (∑ k ∈ Ico 1 M, S k / √(k : ℝ)) - ∑ k ∈ Ico 1 M, S k / √((k + 1 : ℕ) : ℝ) =
        ∑ k ∈ Ico 1 M, S k * (1 / √(k : ℝ) - 1 / √((k + 1 : ℕ) : ℝ)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    linarith
  rw [hab]
  have hMpos : 0 < √(M : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hM)
  have hbdy : S M / √(M : ℝ) ≤ (Real.log (M : ℝ) + c + 6) * √(M : ℝ) := by
    have h1 := div_le_div_of_nonneg_right (hS_le M hM le_rfl) hMpos.le
    calc S M / √(M : ℝ) ≤ ((M : ℝ) * (Real.log (M : ℝ) + c + 6)) / √(M : ℝ) := h1
      _ = (Real.log (M : ℝ) + c + 6) * √(M : ℝ) := by
          have hsq : (M : ℝ) = √(M : ℝ) * √(M : ℝ) := (Real.mul_self_sqrt (by positivity)).symm
          conv_lhs => lhs; lhs; rw [hsq]
          field_simp
  have hsum_le : (∑ k ∈ Ico 1 M, S k * (1 / √(k : ℝ) - 1 / √((k + 1 : ℕ) : ℝ))) ≤
      (Real.log (M : ℝ) + c + 6) * √(M : ℝ) := by
    have hstep_le (k : ℕ) (hk : k ∈ Ico 1 M) :
        S k * (1 / √(k : ℝ) - 1 / √((k + 1 : ℕ) : ℝ)) ≤
          (Real.log (M : ℝ) + c + 6) / 2 * (1 / √(k : ℝ)) := by
      obtain ⟨hk1, hkM⟩ := Finset.mem_Ico.mp hk
      have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
      have hsk_pos : 0 < √(k : ℝ) := Real.sqrt_pos.mpr hkpos
      have hsk1_pos : 0 < √((k + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
      have hdiff_nn : 0 ≤ 1 / √(k : ℝ) - 1 / √((k + 1 : ℕ) : ℝ) := by
        refine sub_nonneg.mpr (one_div_le_one_div_of_le hsk_pos (Real.sqrt_le_sqrt ?_))
        exact_mod_cast Nat.le_succ k
      have hdiff_le : 1 / √(k : ℝ) - 1 / √((k + 1 : ℕ) : ℝ) ≤ 1 / (2 * (k : ℝ) * √(k : ℝ)) := by
        have hident : 1 / √(k : ℝ) - 1 / √((k + 1 : ℕ) : ℝ) =
            1 / (√(k : ℝ) * √((k + 1 : ℕ) : ℝ) * (√((k + 1 : ℕ) : ℝ) + √(k : ℝ))) := by
          have hsq : (√((k + 1 : ℕ) : ℝ) - √(k : ℝ)) * (√((k + 1 : ℕ) : ℝ) + √(k : ℝ)) = 1 := by
            have h1 : √((k + 1 : ℕ) : ℝ) ^ 2 = ((k + 1 : ℕ) : ℝ) := Real.sq_sqrt (by positivity)
            have h2 : √(k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt (by positivity)
            nlinarith [show ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 by push_cast; ring]
          field_simp; nlinarith
        rw [hident]
        refine one_div_le_one_div_of_le (by positivity) ?_
        have hsk_le : √(k : ℝ) ≤ √((k + 1 : ℕ) : ℝ) :=
          Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ k)
        have hmul1 : (k : ℝ) ≤ √(k : ℝ) * √((k + 1 : ℕ) : ℝ) := by
          have : √(k : ℝ) * √(k : ℝ) = (k : ℝ) := Real.mul_self_sqrt (by positivity)
          nlinarith
        nlinarith
      calc S k * (1 / √(k : ℝ) - 1 / √((k + 1 : ℕ) : ℝ))
          ≤ ((k : ℝ) * (Real.log (M : ℝ) + c + 6)) * (1 / (2 * (k : ℝ) * √(k : ℝ))) :=
            mul_le_mul (hS_le k hk1 hkM.le) hdiff_le hdiff_nn (by positivity)
        _ = (Real.log (M : ℝ) + c + 6) / 2 * (1 / √(k : ℝ)) := by field_simp
    have hM1R : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hlogM_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg hM1R
    have hfac_nn : 0 ≤ (Real.log (M : ℝ) + c + 6) / 2 := by
      have : 0 ≤ c := abs_nonneg _
      linarith
    calc (∑ k ∈ Ico 1 M, S k * (1 / √(k : ℝ) - 1 / √((k + 1 : ℕ) : ℝ)))
        ≤ ∑ k ∈ Ico 1 M, (Real.log (M : ℝ) + c + 6) / 2 * (1 / √(k : ℝ)) :=
          Finset.sum_le_sum hstep_le
      _ = (Real.log (M : ℝ) + c + 6) / 2 * ∑ k ∈ Ico 1 M, (1 : ℝ) / √(k : ℝ) := by
          rw [← Finset.mul_sum]
      _ ≤ (Real.log (M : ℝ) + c + 6) / 2 * (2 * √(M : ℝ)) :=
          mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.Ico_subset_Icc_self) fun _ _ _ ↦ by positivity).trans (sum_inv_sqrt_le M))
            hfac_nn
      _ = (Real.log (M : ℝ) + c + 6) * √(M : ℝ) := by ring
  linarith

private theorem abs_sum_quadChar_sq_mul_log_div_le {D : ℤ}
    (hchar : ∀ y : ℝ, |PaperLib.ArithmeticFunction.summatory (quadCharArith D) y| ≤ 1) :
    ∃ C : ℝ, ∀ M : ℕ,
      |∑ b ∈ Icc 1 M,
        (quadCharArith D * quadCharArith D) b * (Real.log (b : ℝ) / (b : ℝ))| ≤ C := by
  let f := quadCharArith D * quadCharArith D
  let S (k : ℕ) : ℝ := PaperLib.ArithmeticFunction.summatory f k
  have hS_le (k : ℕ) (hk : 1 ≤ k) : |S k| ≤ 3 * √(k : ℝ) := by
    have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hk_sq : 1 ≤ √(k : ℝ) := Real.one_le_sqrt.mpr hkR
    exact (abs_summatory_quadChar_sq_le hchar (by positivity)).trans (by linarith)
  have hsum32 : Summable (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) ^ (3 / 2 : ℝ)) := by
    simpa [one_div] using Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2)
  have hsum54 : Summable (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) ^ (5 / 4 : ℝ)) := by
    simpa [one_div] using Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 5 / 4)
  refine ⟨12 + 3 * (∑' k : ℕ, (1 : ℝ) / (k : ℝ) ^ (3 / 2 : ℝ)) +
      12 * (∑' k : ℕ, (1 : ℝ) / (k : ℝ) ^ (5 / 4 : ℝ)), fun M ↦ ?_⟩
  rcases eq_or_ne M 0 with rfl | hM0
  · simp only [Icc_eq_empty_of_lt (by decide : 0 < 1), sum_empty, abs_zero]
    have h1 : 0 ≤ ∑' k : ℕ, (1 : ℝ) / (k : ℝ) ^ (3 / 2 : ℝ) := tsum_nonneg fun _ ↦ by positivity
    have h2 : 0 ≤ ∑' k : ℕ, (1 : ℝ) / (k : ℝ) ^ (5 / 4 : ℝ) := tsum_nonneg fun _ ↦ by positivity
    linarith
  have hM1 : 1 ≤ M := Nat.pos_of_ne_zero hM0
  let w (k : ℕ) : ℝ := Real.log (k : ℝ) / (k : ℝ)
  have hterm (b : ℕ) (hb : b ∈ Icc 1 M) : f b = S b - S (b - 1) := by
    have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hb).1
    change f b = PaperLib.ArithmeticFunction.summatory f (b : ℝ) -
      PaperLib.ArithmeticFunction.summatory f ((b - 1 : ℕ) : ℝ)
    rw [PaperLib.ArithmeticFunction.summatory_eq_sum_Ioc,
      PaperLib.ArithmeticFunction.summatory_eq_sum_Ioc,
      Nat.floor_natCast, Nat.floor_natCast, ← Nat.sub_add_cancel hb1,
      Finset.sum_Ioc_succ_top (Nat.zero_le _), Nat.add_sub_cancel]
    ring
  have hab : (∑ b ∈ Icc 1 M, f b * w b) =
      S M * w M + ∑ k ∈ Ico 1 M, S k * (w k - w (k + 1)) := by
    have hsplit : (∑ b ∈ Icc 1 M, f b * w b) =
        (∑ b ∈ Icc 1 M, S b * w b) - ∑ b ∈ Icc 1 M, S (b - 1) * w b := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      rw [hterm b hb]; ring
    have hshift : (∑ b ∈ Icc 1 M, S (b - 1) * w b) = ∑ k ∈ Ico 0 M, S k * w (k + 1) := by
      refine Finset.sum_nbij' (fun b ↦ b - 1) (fun k ↦ k + 1) ?_ ?_ ?_ ?_ ?_
      · intro b hb
        obtain ⟨_, hbM⟩ := Finset.mem_Icc.mp hb; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      · intro k hk
        obtain ⟨_, hkM⟩ := Finset.mem_Ico.mp hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro b hb; have := (Finset.mem_Icc.mp hb).1; omega
      · intro k _; omega
      · intro b hb; have := (Finset.mem_Icc.mp hb).1; rw [Nat.sub_add_cancel (by omega)]
    have hS0 : S 0 = 0 := by simp [S, PaperLib.ArithmeticFunction.summatory_apply]
    have hshift1 : (∑ k ∈ Ico 0 M, S k * w (k + 1)) = ∑ k ∈ Ico 1 M, S k * w (k + 1) := by
      rw [← Finset.sum_Ico_consecutive (f := fun k ↦ S k * w (k + 1)) (by omega : 0 ≤ 1) hM1]
      simp [hS0]
    have hfirst : (∑ b ∈ Icc 1 M, S b * w b) = (∑ k ∈ Ico 1 M, S k * w k) + S M * w M := by
      rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_succ_top hM1]
    rw [hsplit, hshift, hshift1, hfirst]
    have hsub_sum : (∑ k ∈ Ico 1 M, S k * w k) - ∑ k ∈ Ico 1 M, S k * w (k + 1) =
        ∑ k ∈ Ico 1 M, S k * (w k - w (k + 1)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    linarith
  rw [hab]
  have hbdy : |S M * w M| ≤ 12 := by
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
    have hM1R : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
    have hlogM : Real.log (M : ℝ) ≤ 4 * (M : ℝ) ^ (1 / 4 : ℝ) := log_le_four_rpow_quarter hM1R
    have hlog_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg hM1R
    rw [abs_mul, show |w M| = Real.log (M : ℝ) / (M : ℝ) by
      dsimp [w]; rw [abs_of_nonneg (div_nonneg hlog_nn hMpos.le)]]
    have h1 : |S M| * (Real.log (M : ℝ) / (M : ℝ)) ≤
        (3 * √(M : ℝ)) * (4 * (M : ℝ) ^ (1 / 4 : ℝ) / (M : ℝ)) :=
      mul_le_mul (hS_le M hM1) (div_le_div_of_nonneg_right hlogM hMpos.le)
        (div_nonneg hlog_nn hMpos.le) (by positivity)
    have h2 : (3 * √(M : ℝ)) * (4 * (M : ℝ) ^ (1 / 4 : ℝ) / (M : ℝ)) ≤ 12 := by
      have hsq_le : √(M : ℝ) ≤ (M : ℝ) ^ (3 / 4 : ℝ) := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le hM1R (by norm_num)
      have hprod : (M : ℝ) ^ (3 / 4 : ℝ) * (M : ℝ) ^ (1 / 4 : ℝ) = (M : ℝ) := by
        rw [← Real.rpow_add hMpos, show (3 / 4 : ℝ) + 1 / 4 = 1 by norm_num, Real.rpow_one]
      have h3 : (3 * √(M : ℝ)) * (4 * (M : ℝ) ^ (1 / 4 : ℝ) / (M : ℝ)) ≤
          3 * (M : ℝ) ^ (3 / 4 : ℝ) * (4 * (M : ℝ) ^ (1 / 4 : ℝ) / (M : ℝ)) := by
        gcongr
      have h4 : 3 * (M : ℝ) ^ (3 / 4 : ℝ) * (4 * (M : ℝ) ^ (1 / 4 : ℝ) / (M : ℝ)) = 12 := by
        calc 3 * (M : ℝ) ^ (3 / 4 : ℝ) * (4 * (M : ℝ) ^ (1 / 4 : ℝ) / (M : ℝ))
            = 12 * ((M : ℝ) ^ (3 / 4 : ℝ) * (M : ℝ) ^ (1 / 4 : ℝ)) / (M : ℝ) := by ring
          _ = 12 * (M : ℝ) / (M : ℝ) := by rw [hprod]
          _ = 12 := mul_div_cancel_right₀ _ hMpos.ne'
      exact h3.trans_eq h4
    exact h1.trans h2
  have hsum_le : |∑ k ∈ Ico 1 M, S k * (w k - w (k + 1))| ≤
      3 * (∑' k : ℕ, (1 : ℝ) / (k : ℝ) ^ (3 / 2 : ℝ)) +
        12 * (∑' k : ℕ, (1 : ℝ) / (k : ℝ) ^ (5 / 4 : ℝ)) := by
    have hstep (k : ℕ) (hk : k ∈ Ico 1 M) :
        |S k * (w k - w (k + 1))| ≤
          3 * ((1 : ℝ) / (k : ℝ) ^ (3 / 2 : ℝ)) + 12 * ((1 : ℝ) / (k : ℝ) ^ (5 / 4 : ℝ)) := by
      have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
      have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
      have hk1pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hlog_step : Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) ≤ 1 / (k : ℝ) := by
        rw [← Real.log_div hk1pos.ne' hkpos.ne']
        have h := Real.log_le_sub_one_of_pos (div_pos hk1pos hkpos)
        have hdiv : ((k + 1 : ℕ) : ℝ) / (k : ℝ) - 1 = 1 / (k : ℝ) := by
          push_cast; field_simp; ring
        linarith
      have hlog_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg hk1R
      have hw_diff : |w k - w (k + 1)| ≤ (1 + Real.log (k : ℝ)) / (k : ℝ) ^ 2 := by
        have hrew : w k - w (k + 1) =
            Real.log (k : ℝ) * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) -
              (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) / ((k + 1 : ℕ) : ℝ) := by
          dsimp [w]; ring
        rw [hrew]
        have h1 : |Real.log (k : ℝ) * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ))| ≤
            Real.log (k : ℝ) / (k : ℝ) ^ 2 := by
          have hd_nn : 0 ≤ 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) :=
            sub_nonneg.mpr (one_div_le_one_div_of_le hkpos (by exact_mod_cast Nat.le_succ k))
          rw [abs_mul, abs_of_nonneg hlog_nn, abs_of_nonneg hd_nn]
          have hd_le : 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) ≤ 1 / (k : ℝ) ^ 2 := by
            have hd_eq : 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) =
                1 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) := by push_cast; field_simp; ring
            rw [hd_eq]
            exact one_div_le_one_div_of_le (by positivity) (by push_cast; nlinarith)
          calc Real.log (k : ℝ) * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ))
              ≤ Real.log (k : ℝ) * (1 / (k : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hd_le hlog_nn
            _ = Real.log (k : ℝ) / (k : ℝ) ^ 2 := by ring
        have h2 : |(Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) / ((k + 1 : ℕ) : ℝ)| ≤
            1 / (k : ℝ) ^ 2 := by
          have hl_nn : 0 ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) :=
            sub_nonneg.mpr (Real.log_le_log hkpos (by exact_mod_cast Nat.le_succ k))
          rw [abs_div, abs_of_nonneg hl_nn, abs_of_pos hk1pos]
          calc (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) / ((k + 1 : ℕ) : ℝ)
              ≤ (1 / (k : ℝ)) / ((k + 1 : ℕ) : ℝ) :=
                div_le_div_of_nonneg_right hlog_step hk1pos.le
            _ ≤ (1 / (k : ℝ)) / (k : ℝ) :=
                div_le_div_of_nonneg_left (by positivity) hkpos (by exact_mod_cast Nat.le_succ k)
            _ = 1 / (k : ℝ) ^ 2 := by ring
        calc |Real.log (k : ℝ) * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) -
              (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) / ((k + 1 : ℕ) : ℝ)|
            ≤ |Real.log (k : ℝ) * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ))| +
                |(Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) / ((k + 1 : ℕ) : ℝ)| :=
              abs_sub _ _
          _ ≤ Real.log (k : ℝ) / (k : ℝ) ^ 2 + 1 / (k : ℝ) ^ 2 := add_le_add h1 h2
          _ = (1 + Real.log (k : ℝ)) / (k : ℝ) ^ 2 := by ring
      have hlogk : Real.log (k : ℝ) ≤ 4 * (k : ℝ) ^ (1 / 4 : ℝ) := log_le_four_rpow_quarter hk1R
      have hpow32 : √(k : ℝ) / (k : ℝ) ^ 2 = (1 : ℝ) / (k : ℝ) ^ (3 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_two (k : ℝ), ← Real.rpow_sub hkpos,
          one_div ((k : ℝ) ^ (3 / 2 : ℝ)), ← Real.rpow_neg hkpos.le]
        congr 1; norm_num
      have hpow54 : √(k : ℝ) * (k : ℝ) ^ (1 / 4 : ℝ) / (k : ℝ) ^ 2 =
          (1 : ℝ) / (k : ℝ) ^ (5 / 4 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hkpos, ← Real.rpow_two (k : ℝ),
          ← Real.rpow_sub hkpos, one_div ((k : ℝ) ^ (5 / 4 : ℝ)), ← Real.rpow_neg hkpos.le]
        congr 1; norm_num
      rw [abs_mul]
      calc |S k| * |w k - w (k + 1)|
          ≤ (3 * √(k : ℝ)) * ((1 + 4 * (k : ℝ) ^ (1 / 4 : ℝ)) / (k : ℝ) ^ 2) :=
            mul_le_mul (hS_le k hk1) (hw_diff.trans (div_le_div_of_nonneg_right
              (by linarith) (by positivity))) (abs_nonneg _) (by positivity)
        _ = 3 * (√(k : ℝ) / (k : ℝ) ^ 2) +
              12 * (√(k : ℝ) * (k : ℝ) ^ (1 / 4 : ℝ) / (k : ℝ) ^ 2) := by ring
        _ = 3 * ((1 : ℝ) / (k : ℝ) ^ (3 / 2 : ℝ)) +
              12 * ((1 : ℝ) / (k : ℝ) ^ (5 / 4 : ℝ)) := by rw [hpow32, hpow54]
    calc |∑ k ∈ Ico 1 M, S k * (w k - w (k + 1))|
        ≤ ∑ k ∈ Ico 1 M, |S k * (w k - w (k + 1))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Ico 1 M,
            (3 * ((1 : ℝ) / (k : ℝ) ^ (3 / 2 : ℝ)) + 12 * ((1 : ℝ) / (k : ℝ) ^ (5 / 4 : ℝ))) :=
          Finset.sum_le_sum hstep
      _ = 3 * (∑ k ∈ Ico 1 M, (1 : ℝ) / (k : ℝ) ^ (3 / 2 : ℝ)) +
            12 * (∑ k ∈ Ico 1 M, (1 : ℝ) / (k : ℝ) ^ (5 / 4 : ℝ)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 3 * (∑' k : ℕ, (1 : ℝ) / (k : ℝ) ^ (3 / 2 : ℝ)) +
            12 * (∑' k : ℕ, (1 : ℝ) / (k : ℝ) ^ (5 / 4 : ℝ)) := by
          gcongr
          · exact hsum32.sum_le_tsum (Ico 1 M) (fun _ _ ↦ by positivity)
          · exact hsum54.sum_le_tsum (Ico 1 M) (fun _ _ ↦ by positivity)
  exact (abs_add_le _ _).trans (by linarith)

private theorem abs_quadChar_sq_le_zeta_sq (D : ℤ) (b : ℕ) :
    |(quadCharArith D * quadCharArith D) b| ≤
      ((ζ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ)) b := by
  rcases eq_or_ne b 0 with rfl | hb0
  · simp
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
  calc |∑ p ∈ b.divisorsAntidiagonal, quadCharArith D p.1 * quadCharArith D p.2|
      ≤ ∑ p ∈ b.divisorsAntidiagonal, |quadCharArith D p.1 * quadCharArith D p.2| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ b.divisorsAntidiagonal,
          (ζ : ArithmeticFunction ℝ) p.1 * (ζ : ArithmeticFunction ℝ) p.2 := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        have hmul := (Nat.mem_divisorsAntidiagonal.mp hp).1
        have hp10 : p.1 ≠ 0 := fun h ↦ hb0 (by rw [← hmul, h, zero_mul])
        have hp20 : p.2 ≠ 0 := fun h ↦ hb0 (by rw [← hmul, h, mul_zero])
        rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.natCoe_apply,
          ArithmeticFunction.zeta_apply_ne hp10, ArithmeticFunction.zeta_apply_ne hp20,
          Nat.cast_one, mul_one, abs_mul]
        simpa only [mul_one] using mul_le_mul (abs_quadCharArith_le_one D p.1)
          (abs_quadCharArith_le_one D p.2) (abs_nonneg _) zero_le_one

private theorem sqrt_mul_sum_zeta_sq_div_sqrt_le {x : ℝ} (hx : 1 ≤ x) :
    √x * (∑ a ∈ Icc 1 ⌊√x⌋₊,
        ((ζ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ)) a / √(a : ℝ)) ≤
      (8 + 2 * |2 * Real.eulerMascheroniConstant - 1| + 20) * x := by
  have hx0 : 0 ≤ x := by linarith
  have hsx1 : 1 ≤ √x := Real.one_le_sqrt.mpr hx
  have hsx_le_x : √x ≤ x := Real.sqrt_le_iff.mpr ⟨hx0, by nlinarith⟩
  set M : ℕ := ⌊√x⌋₊
  set c : ℝ := 2 * Real.eulerMascheroniConstant - 1
  have hM1 : 1 ≤ M := Nat.floor_pos.mpr hsx1
  have hM_le : (M : ℝ) ≤ √x := Nat.floor_le (Real.sqrt_nonneg x)
  have hsM_le : √(M : ℝ) ≤ x ^ (1 / 4 : ℝ) := by
    calc √(M : ℝ) = (M : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
      _ ≤ (√x) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) hM_le (by norm_num)
      _ = (x ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) := by rw [Real.sqrt_eq_rpow]
      _ = x ^ (1 / 4 : ℝ) := by rw [← Real.rpow_mul hx0]; norm_num
  have hlogM_x14 : Real.log (M : ℝ) ≤ 4 * x ^ (1 / 4 : ℝ) := by
    calc Real.log (M : ℝ) ≤ Real.log (√x) := Real.log_le_log (by exact_mod_cast hM1) hM_le
      _ ≤ 4 * (√x) ^ (1 / 4 : ℝ) := log_le_four_rpow_quarter hsx1
      _ ≤ 4 * x ^ (1 / 4 : ℝ) := by
          have := Real.rpow_le_rpow (by positivity) hsx_le_x (by norm_num : (0 : ℝ) ≤ 1 / 4)
          linarith
  have hlogM_mul : √x * Real.log (M : ℝ) * √(M : ℝ) ≤ 4 * x := by
    have h2 : √x * Real.log (M : ℝ) * √(M : ℝ) ≤
        √x * (4 * x ^ (1 / 4 : ℝ)) * x ^ (1 / 4 : ℝ) := by
      have hnn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM1)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hlogM_x14 (by positivity)) hsM_le
        (by positivity) (by positivity)
    have h3 : √x * (4 * x ^ (1 / 4 : ℝ)) * x ^ (1 / 4 : ℝ) = 4 * x := by
      rw [Real.sqrt_eq_rpow]
      calc x ^ (1 / 2 : ℝ) * (4 * x ^ (1 / 4 : ℝ)) * x ^ (1 / 4 : ℝ)
          = 4 * (x ^ (1 / 2 : ℝ) * x ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ)) := by ring
        _ = 4 * x ^ ((1 / 2 : ℝ) + 1 / 4 + 1 / 4) := by
            rw [Real.rpow_add (by linarith), Real.rpow_add (by linarith)]
        _ = 4 * x := by norm_num
    linarith
  have hM_sx : √x * √(M : ℝ) ≤ x := by
    calc √x * √(M : ℝ) ≤ √x * x ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_left hsM_le (by positivity)
      _ ≤ √x * √x := mul_le_mul_of_nonneg_left (by
            rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num))
          (by positivity)
      _ = x := Real.mul_self_sqrt hx0
  calc √x * ∑ a ∈ Icc 1 M,
        ((ζ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ)) a / √(a : ℝ)
      ≤ √x * ((2 * Real.log (M : ℝ) + 2 * |c| + 20) * √(M : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_zeta_sq_div_sqrt_le hM1) (by positivity)
    _ = 2 * (√x * Real.log (M : ℝ) * √(M : ℝ)) + (2 * |c| + 20) * (√x * √(M : ℝ)) := by ring
    _ ≤ 2 * (4 * x) + (2 * |c| + 20) * x := by gcongr
    _ = (8 + 2 * |c| + 20) * x := by ring

private theorem hyperbola_term1_le {D : ℤ}
    (hchar : ∀ y : ℝ, |PaperLib.ArithmeticFunction.summatory (quadCharArith D) y| ≤ 1)
    {x : ℝ} (hx : 1 ≤ x) :
    |∑ a ∈ Icc 1 ⌊√x⌋₊,
        ((ζ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ)) a *
          PaperLib.ArithmeticFunction.summatory (quadCharArith D * quadCharArith D) (x / a)| ≤
      (2 * (8 + 2 * |2 * Real.eulerMascheroniConstant - 1| + 20) +
        (|2 * Real.eulerMascheroniConstant - 1| + 10)) * x := by
  have hx0 : 0 ≤ x := by linarith
  have hsx1 : 1 ≤ √x := Real.one_le_sqrt.mpr hx
  have hsx_le_x : √x ≤ x := Real.sqrt_le_iff.mpr ⟨hx0, by nlinarith⟩
  set M : ℕ := ⌊√x⌋₊
  set c : ℝ := 2 * Real.eulerMascheroniConstant - 1
  let A := (ζ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ)
  let B := quadCharArith D * quadCharArith D
  have hq34 : (x ^ (1 / 4 : ℝ)) * √x ≤ x := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by linarith)]
    calc x ^ ((1 / 4 : ℝ) + 1 / 2) ≤ x ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
      _ = x := Real.rpow_one x
  have hsum_A : ∑ a ∈ Icc 1 M, A a ≤ (|c| + 10) * x := by
    have hSA : ∑ a ∈ Icc 1 M, A a = PaperLib.ArithmeticFunction.summatory A (√x) :=
      (PaperLib.ArithmeticFunction.summatory_apply A (√x)).symm
    rw [hSA]
    have hab_A := (abs_le.mp (abs_summatory_zeta_sq_sub_le hsx1)).2
    have hlc : c * √x ≤ |c| * √x := mul_le_mul_of_nonneg_right (le_abs_self c) (by positivity)
    have hlog_sx : √x * Real.log (√x) ≤ 4 * x := by
      have h1 := log_le_four_rpow_quarter hsx1
      have h2 : (√x) ^ (1 / 4 : ℝ) ≤ x ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hsx_le_x (by norm_num)
      have h3 : √x * (4 * x ^ (1 / 4 : ℝ)) ≤ 4 * x := by nlinarith [hq34]
      nlinarith [show 0 ≤ √x by positivity]
    have h6_sx : 6 * √(√x) ≤ 6 * x := by
      have h1 : √(√x) ≤ √x := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
      nlinarith
    have hcx : |c| * √x ≤ |c| * x := mul_le_mul_of_nonneg_left hsx_le_x (abs_nonneg c)
    change PaperLib.ArithmeticFunction.summatory A (√x) ≤ (|c| + 10) * x
    change PaperLib.ArithmeticFunction.summatory A (√x) -
      (√x * Real.log (√x) + c * √x) ≤ 6 * √(√x) at hab_A
    linarith
  calc |∑ a ∈ Icc 1 M, A a * PaperLib.ArithmeticFunction.summatory B (x / a)|
      ≤ ∑ a ∈ Icc 1 M, |A a * PaperLib.ArithmeticFunction.summatory B (x / a)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a ∈ Icc 1 M, A a * (2 * √(x / a) + 1) := by
        refine Finset.sum_le_sum fun a ha ↦ ?_
        have ha0 : a ≠ 0 := by have := (Finset.mem_Icc.mp ha).1; omega
        have hAa_nn : 0 ≤ A a := by
          change 0 ≤ ((ζ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ)) a
          rw [ArithmeticFunction.mul_apply]
          refine Finset.sum_nonneg fun p hp ↦ ?_
          have hp10 : p.1 ≠ 0 :=
            fun h ↦ ha0 (by rw [← (Nat.mem_divisorsAntidiagonal.mp hp).1, h, zero_mul])
          have hp20 : p.2 ≠ 0 :=
            fun h ↦ ha0 (by rw [← (Nat.mem_divisorsAntidiagonal.mp hp).1, h, mul_zero])
          rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.natCoe_apply,
            ArithmeticFunction.zeta_apply_ne hp10, ArithmeticFunction.zeta_apply_ne hp20]
          norm_num
        rw [abs_mul, abs_of_nonneg hAa_nn]
        exact mul_le_mul_of_nonneg_left
          (abs_summatory_quadChar_sq_le hchar (by positivity)) hAa_nn
    _ = 2 * (√x * ∑ a ∈ Icc 1 M, A a / √(a : ℝ)) + ∑ a ∈ Icc 1 M, A a := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Real.sqrt_div hx0]; ring
    _ ≤ 2 * ((8 + 2 * |c| + 20) * x) + (|c| + 10) * x := add_le_add
        (mul_le_mul_of_nonneg_left (sqrt_mul_sum_zeta_sq_div_sqrt_le hx) (by norm_num)) hsum_A
    _ = (2 * (8 + 2 * |c| + 20) + (|c| + 10)) * x := by ring

private theorem hyperbola_term3_le {D : ℤ}
    (hchar : ∀ y : ℝ, |PaperLib.ArithmeticFunction.summatory (quadCharArith D) y| ≤ 1)
    {x : ℝ} (hx : 1 ≤ x) :
    |PaperLib.ArithmeticFunction.summatory ((ζ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ))
      (√x) *
        PaperLib.ArithmeticFunction.summatory (quadCharArith D * quadCharArith D) (√x)| ≤
      (12 + 3 * |2 * Real.eulerMascheroniConstant - 1| + 18) * x := by
  have hx0 : 0 ≤ x := by linarith
  have hsx1 : 1 ≤ √x := Real.one_le_sqrt.mpr hx
  have hsx_le_x : √x ≤ x := Real.sqrt_le_iff.mpr ⟨hx0, by nlinarith⟩
  set c : ℝ := 2 * Real.eulerMascheroniConstant - 1
  let A := (ζ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ)
  let B := quadCharArith D * quadCharArith D
  have hq34 : (x ^ (1 / 4 : ℝ)) * √x ≤ x := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by linarith)]
    calc x ^ ((1 / 4 : ℝ) + 1 / 2) ≤ x ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
      _ = x := Real.rpow_one x
  have hA_le : |PaperLib.ArithmeticFunction.summatory A (√x)| ≤
    √x * Real.log (√x) + (|c| + 6) * √x := by
    have hab_A := abs_summatory_zeta_sq_sub_le hsx1
    have h6_le : 6 * √(√x) ≤ 6 * √x := by
      have hsqrt_le : √(√x) ≤ √x := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
      linarith
    have h1 : |PaperLib.ArithmeticFunction.summatory A (√x)| ≤
        |√x * Real.log (√x) + c * √x| + 6 * √x := by
      calc |PaperLib.ArithmeticFunction.summatory A (√x)|
          = |(PaperLib.ArithmeticFunction.summatory A (√x) -
              (√x * Real.log (√x) + c * √x)) +
              (√x * Real.log (√x) + c * √x)| := by ring_nf
        _ ≤ |PaperLib.ArithmeticFunction.summatory A (√x) - (√x * Real.log (√x) + c * √x)| +
              |√x * Real.log (√x) + c * √x| := abs_add_le _ _
        _ ≤ 6 * √(√x) + |√x * Real.log (√x) + c * √x| := by gcongr
        _ ≤ |√x * Real.log (√x) + c * √x| + 6 * √x := by linarith
    have h2 : |√x * Real.log (√x) + c * √x| ≤ √x * Real.log (√x) + |c| * √x := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.log_nonneg hsx1))]
      · rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    linarith
  have hB_sx : |PaperLib.ArithmeticFunction.summatory B (√x)| ≤ 3 * √(√x) :=
    (abs_summatory_quadChar_sq_le hchar (by positivity)).trans
      (by linarith [Real.one_le_sqrt.mpr hsx1])
  have hsqrt_sx : √(√x) = x ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx0]; norm_num
  rw [hsqrt_sx] at hB_sx
  have hprod_le : (√x * Real.log (√x) + (|c| + 6) * √x) * (3 * x ^ (1 / 4 : ℝ)) ≤
      (12 + 3 * |c| + 18) * x := by
    have hlog_part : √x * Real.log (√x) * (3 * x ^ (1 / 4 : ℝ)) ≤ 12 * x := by
      have h1 : √x * Real.log (√x) * x ^ (1 / 4 : ℝ) ≤
          √x * (4 * (√x) ^ (1 / 4 : ℝ)) * x ^ (1 / 4 : ℝ) := by
        gcongr; exact log_le_four_rpow_quarter hsx1
      have h2 : (√x) ^ (1 / 4 : ℝ) ≤ x ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hsx_le_x (by norm_num)
      have h3 : √x * (4 * x ^ (1 / 4 : ℝ)) * x ^ (1 / 4 : ℝ) = 4 * x := by
        rw [Real.sqrt_eq_rpow]
        calc x ^ (1 / 2 : ℝ) * (4 * x ^ (1 / 4 : ℝ)) * x ^ (1 / 4 : ℝ)
            = 4 * (x ^ (1 / 2 : ℝ) * x ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ)) := by ring
          _ = 4 * x ^ ((1 / 2 : ℝ) + 1 / 4 + 1 / 4) := by
              rw [Real.rpow_add (by linarith), Real.rpow_add (by linarith)]
          _ = 4 * x := by norm_num
      nlinarith [show 0 ≤ √x * (4 * x ^ (1 / 4 : ℝ)) by positivity]
    have hlin_part : ((|c| + 6) * √x) * (3 * x ^ (1 / 4 : ℝ)) ≤ (3 * |c| + 18) * x := by
      have h1 : √x * x ^ (1 / 4 : ℝ) ≤ x := by nlinarith [hq34]
      nlinarith [show (0 : ℝ) ≤ |c| + 6 by positivity]
    linarith
  rw [abs_mul]
  have hrhs_nn : 0 ≤ √x * Real.log (√x) + (|c| + 6) * √x :=
    add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.log_nonneg hsx1))
      (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
  exact (mul_le_mul hA_le hB_sx (abs_nonneg _) hrhs_nn).trans hprod_le

private theorem isBigO_summatory_zeta_sq_mul_quadChar_sq {D : ℤ} {L : ℝ}
    (hchar : ∀ y : ℝ, |PaperLib.ArithmeticFunction.summatory (quadCharArith D) y| ≤ 1)
    (hlim : Tendsto (fun K : ℕ ↦ ∑ n ∈ Icc 1 K, quadCharArith D n / (n : ℝ)) atTop (𝓝 L)) :
    (fun x : ℝ ↦
        PaperLib.ArithmeticFunction.summatory
          (((ζ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ)) *
            (quadCharArith D * quadCharArith D)) x - L ^ 2 * x * Real.log x)
      =O[atTop] (fun x : ℝ ↦ x) := by
  obtain ⟨Clog, hClog⟩ := abs_sum_quadChar_sq_mul_log_div_le hchar
  let c : ℝ := 2 * Real.eulerMascheroniConstant - 1
  let A := (ζ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ)
  let B := quadCharArith D * quadCharArith D
  refine Asymptotics.isBigO_iff.mpr
    ⟨80 * (|c| + 1) + 12 * (|c| + 1) + 20 * (2 * |c| + 20) + 100 + Clog + L ^ 2 * |c| +
      20 * (|c| + 6) + 20, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx0 : 0 ≤ x := by linarith
  have hsx1 : 1 ≤ √x := Real.one_le_sqrt.mpr hx
  have hsx_le_x : √x ≤ x := Real.sqrt_le_iff.mpr ⟨hx0, by nlinarith⟩
  have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  have hxq_logx : x ^ (3 / 4 : ℝ) * Real.log x ≤ 4 * x := by
    have h1 := log_le_four_rpow_quarter hx
    have h2 : x ^ (3 / 4 : ℝ) * (4 * x ^ (1 / 4 : ℝ)) = 4 * (x ^ (3 / 4 : ℝ) * x ^ (1 / 4 : ℝ)) :=
      by ring
    have h3 : x ^ (3 / 4 : ℝ) * x ^ (1 / 4 : ℝ) = x := by
      rw [← Real.rpow_add (by linarith), show (3 / 4 : ℝ) + 1 / 4 = 1 by norm_num, Real.rpow_one]
    have h4 : 0 ≤ x ^ (3 / 4 : ℝ) := Real.rpow_nonneg hx0 _
    nlinarith
  set M : ℕ := ⌊√x⌋₊
  have hM_le : (M : ℝ) ≤ √x := Nat.floor_le (Real.sqrt_nonneg x)
  have hsx_sig_bound := sqrt_mul_sum_zeta_sq_div_sqrt_le hx
  have hterm1 := hyperbola_term1_le hchar hx
  have hterm3 := hyperbola_term3_le hchar hx
  rw [PaperLib.ArithmeticFunction.summatory_mul_eq_sqrt_hyperbola A B hx0]
  let rem (b : ℕ) : ℝ := PaperLib.ArithmeticFunction.summatory A (x / b) -
      ((x / b) * (Real.log x - Real.log b + c))
  have hrem_le (b : ℕ) (hb : b ∈ Icc 1 M) : |rem b| ≤ 6 * √(x / b) := by
    have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hb).1
    have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb1
    have hb_le : (b : ℝ) ≤ x :=
      ((Nat.cast_le.mpr (Finset.mem_Icc.mp hb).2).trans hM_le).trans hsx_le_x
    have hxb1 : 1 ≤ x / (b : ℝ) := (one_le_div hbpos).mpr hb_le
    have heq : (x / (b : ℝ)) * (Real.log x - Real.log (b : ℝ) + c) =
        (x / (b : ℝ)) * Real.log (x / (b : ℝ)) + c * (x / (b : ℝ)) := by
      rw [Real.log_div (by linarith) hbpos.ne']; ring
    have hrem_eq : rem b = PaperLib.ArithmeticFunction.summatory A (x / b) -
        ((x / b) * Real.log (x / b) + c * (x / b)) := by
      dsimp only [rem]
      rw [heq]
    rw [hrem_eq]
    exact abs_summatory_zeta_sq_sub_le hxb1
  have hBsum_eq : (∑ b ∈ Icc 1 M, B b * PaperLib.ArithmeticFunction.summatory A (x / b)) =
      x * (Real.log x + c) * (∑ b ∈ Icc 1 M, B b / (b : ℝ)) -
        x * (∑ b ∈ Icc 1 M, B b * (Real.log (b : ℝ) / (b : ℝ))) +
        ∑ b ∈ Icc 1 M, B b * rem b := by
    have hterm_eq (b : ℕ) (_ : b ∈ Icc 1 M) :
        B b * PaperLib.ArithmeticFunction.summatory A (x / b) =
          x * (Real.log x + c) * (B b / (b : ℝ)) - x * (B b * (Real.log (b : ℝ) / (b : ℝ))) +
            B b * rem b := by
      dsimp [rem]; ring
    rw [Finset.sum_congr rfl hterm_eq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]
  have hBsum_err : |∑ b ∈ Icc 1 M, B b * rem b| ≤ 6 * (8 + 2 * |c| + 20) * x := by
    calc |∑ b ∈ Icc 1 M, B b * rem b|
        ≤ ∑ b ∈ Icc 1 M, |B b * rem b| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ b ∈ Icc 1 M, A b * (6 * √(x / b)) := by
          refine Finset.sum_le_sum fun b hb ↦ ?_
          rw [abs_mul]
          have hAb_nn : 0 ≤ A b := (abs_nonneg _).trans (abs_quadChar_sq_le_zeta_sq D b)
          exact mul_le_mul (abs_quadChar_sq_le_zeta_sq D b) (hrem_le b hb)
            (abs_nonneg _) hAb_nn
      _ = 6 * (√x * ∑ b ∈ Icc 1 M, A b / √(b : ℝ)) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Real.sqrt_div hx0]; ring
      _ ≤ 6 * ((8 + 2 * |c| + 20) * x) :=
          mul_le_mul_of_nonneg_left hsx_sig_bound (by norm_num)
      _ = 6 * (8 + 2 * |c| + 20) * x := by ring
  have hBdiv_err : |∑ b ∈ Icc 1 M, B b / (b : ℝ) - L ^ 2| ≤ 80 / x ^ (1 / 4 : ℝ) := by
    have h1 := abs_summatory_quadChar_sq_div_sub_sq_le hchar hlim hsx1
    rw [sum_Icc_quadCharDiv_mul_eq (√x)] at h1
    have h2 : √(√x) = x ^ (1 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx0]; norm_num
    rwa [h2] at h1
  have hmain_err :
      |x * (Real.log x + c) * (∑ b ∈ Icc 1 M, B b / (b : ℝ)) - L ^ 2 * x * Real.log x| ≤
        (320 + 80 * |c| + L ^ 2 * |c|) * x := by
    have hrew : x * (Real.log x + c) * (∑ b ∈ Icc 1 M, B b / (b : ℝ)) - L ^ 2 * x * Real.log x =
        x * (Real.log x + c) * ((∑ b ∈ Icc 1 M, B b / (b : ℝ)) - L ^ 2) + L ^ 2 * c * x := by ring
    rw [hrew]
    have h1 : |x * (Real.log x + c) * ((∑ b ∈ Icc 1 M, B b / (b : ℝ)) - L ^ 2)| ≤
        x * (Real.log x + |c|) * (80 / x ^ (1 / 4 : ℝ)) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hx0]
      exact mul_le_mul (mul_le_mul_of_nonneg_left
        ((abs_add_le _ _).trans (by rw [abs_of_nonneg hlogx_nn])) hx0)
        hBdiv_err (abs_nonneg _) (by positivity)
    have h2 : x * (Real.log x + |c|) * (80 / x ^ (1 / 4 : ℝ)) =
        80 * (x ^ (3 / 4 : ℝ) * Real.log x) + 80 * |c| * x ^ (3 / 4 : ℝ) := by
      have hx_split : x / x ^ (1 / 4 : ℝ) = x ^ (3 / 4 : ℝ) := by
        conv_lhs => lhs; rw [← Real.rpow_one x]
        rw [← Real.rpow_sub (by linarith)]
        norm_num
      calc x * (Real.log x + |c|) * (80 / x ^ (1 / 4 : ℝ))
          = 80 * ((x / x ^ (1 / 4 : ℝ)) * Real.log x) + 80 * |c| * (x / x ^ (1 / 4 : ℝ)) := by ring
        _ = 80 * (x ^ (3 / 4 : ℝ) * Real.log x) + 80 * |c| * x ^ (3 / 4 : ℝ) := by rw [hx_split]
    have hx34 : x ^ (3 / 4 : ℝ) ≤ x := by
      conv_rhs => rw [← Real.rpow_one x]
      exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
    have h3 : |L ^ 2 * c * x| = L ^ 2 * |c| * x := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg L), abs_of_nonneg hx0]
    calc |x * (Real.log x + c) * ((∑ b ∈ Icc 1 M, B b / (b : ℝ)) - L ^ 2) + L ^ 2 * c * x|
        ≤ |x * (Real.log x + c) * ((∑ b ∈ Icc 1 M, B b / (b : ℝ)) - L ^ 2)| + |L ^ 2 * c * x| :=
          abs_add_le _ _
      _ ≤ (80 * (4 * x) + 80 * |c| * x) + L ^ 2 * |c| * x := by
          refine add_le_add ?_ h3.le
          calc |x * (Real.log x + c) * ((∑ b ∈ Icc 1 M, B b / (b : ℝ)) - L ^ 2)|
              ≤ x * (Real.log x + |c|) * (80 / x ^ (1 / 4 : ℝ)) := h1
            _ = 80 * (x ^ (3 / 4 : ℝ) * Real.log x) + 80 * |c| * x ^ (3 / 4 : ℝ) := h2
            _ ≤ 80 * (4 * x) + 80 * |c| * x := by gcongr
      _ = (320 + 80 * |c| + L ^ 2 * |c|) * x := by ring
  have hlog_err : |x * ∑ b ∈ Icc 1 M, B b * (Real.log (b : ℝ) / (b : ℝ))| ≤ Clog * x := by
    rw [abs_mul, abs_of_nonneg hx0, mul_comm]
    exact mul_le_mul_of_nonneg_right (hClog M) hx0
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hx0]
  have hcomb : |∑ a ∈ Icc 1 M, A a * PaperLib.ArithmeticFunction.summatory B (x / a) +
      ∑ b ∈ Icc 1 M, B b * PaperLib.ArithmeticFunction.summatory A (x / b) -
      PaperLib.ArithmeticFunction.summatory A (√x) *
        PaperLib.ArithmeticFunction.summatory B (√x) -
      L ^ 2 * x * Real.log x| ≤
      |∑ a ∈ Icc 1 M, A a * PaperLib.ArithmeticFunction.summatory B (x / a)| +
        |PaperLib.ArithmeticFunction.summatory A (√x) *
          PaperLib.ArithmeticFunction.summatory B (√x)| +
        |x * (Real.log x + c) * (∑ b ∈ Icc 1 M, B b / (b : ℝ)) -
          L ^ 2 * x * Real.log x| +
        |x * ∑ b ∈ Icc 1 M, B b * (Real.log (b : ℝ) / (b : ℝ))| +
        |∑ b ∈ Icc 1 M, B b * rem b| := by
    rw [hBsum_eq]
    calc |∑ a ∈ Icc 1 M, A a * PaperLib.ArithmeticFunction.summatory B (x / a) +
          (x * (Real.log x + c) * ∑ b ∈ Icc 1 M, B b / (b : ℝ) -
            x * ∑ b ∈ Icc 1 M, B b * (Real.log (b : ℝ) / (b : ℝ)) +
            ∑ b ∈ Icc 1 M, B b * rem b) -
          PaperLib.ArithmeticFunction.summatory A (√x) *
            PaperLib.ArithmeticFunction.summatory B (√x) -
          L ^ 2 * x * Real.log x|
        = |(∑ a ∈ Icc 1 M, A a * PaperLib.ArithmeticFunction.summatory B (x / a)) -
            (PaperLib.ArithmeticFunction.summatory A (√x) *
              PaperLib.ArithmeticFunction.summatory B (√x)) +
            (x * (Real.log x + c) * ∑ b ∈ Icc 1 M, B b / (b : ℝ) -
              L ^ 2 * x * Real.log x) -
            (x * ∑ b ∈ Icc 1 M, B b * (Real.log (b : ℝ) / (b : ℝ))) +
            ∑ b ∈ Icc 1 M, B b * rem b| := by ring_nf
      _ ≤ _ := by grw [abs_add_le, abs_sub, abs_add_le, abs_sub]
  have hfin : (2 * (8 + 2 * |c| + 20) + (|c| + 10)) + (12 + 3 * |c| + 18) +
      (320 + 80 * |c| + L ^ 2 * |c|) + Clog + 6 * (8 + 2 * |c| + 20) ≤
      80 * (|c| + 1) + 12 * (|c| + 1) + 20 * (2 * |c| + 20) + 100 + Clog + L ^ 2 * |c| +
        20 * (|c| + 6) + 20 := by
    have hc_nn : 0 ≤ |c| := abs_nonneg c
    linarith
  calc |∑ a ∈ Icc 1 M, A a * PaperLib.ArithmeticFunction.summatory B (x / a) +
        ∑ b ∈ Icc 1 M, B b * PaperLib.ArithmeticFunction.summatory A (x / b) -
        PaperLib.ArithmeticFunction.summatory A (√x) *
          PaperLib.ArithmeticFunction.summatory B (√x) -
        L ^ 2 * x * Real.log x|
      ≤ |∑ a ∈ Icc 1 M, A a * PaperLib.ArithmeticFunction.summatory B (x / a)| +
          |PaperLib.ArithmeticFunction.summatory A (√x) *
            PaperLib.ArithmeticFunction.summatory B (√x)| +
          |x * (Real.log x + c) * (∑ b ∈ Icc 1 M, B b / (b : ℝ)) -
            L ^ 2 * x * Real.log x| +
          |x * ∑ b ∈ Icc 1 M, B b * (Real.log (b : ℝ) / (b : ℝ))| +
          |∑ b ∈ Icc 1 M, B b * rem b| := hcomb
    _ ≤ ((2 * (8 + 2 * |c| + 20) + (|c| + 10)) + (12 + 3 * |c| + 18) +
          (320 + 80 * |c| + L ^ 2 * |c|) + Clog + 6 * (8 + 2 * |c| + 20)) * x := by
        have h1' : |∑ a ∈ Icc 1 M, A a * PaperLib.ArithmeticFunction.summatory B (x / a)| ≤
            (2 * (8 + 2 * |c| + 20) + (|c| + 10)) * x := hterm1
        have h3' : |PaperLib.ArithmeticFunction.summatory A (√x) *
            PaperLib.ArithmeticFunction.summatory B (√x)| ≤
            (12 + 3 * |c| + 18) * x := hterm3
        linarith
    _ ≤ (80 * (|c| + 1) + 12 * (|c| + 1) + 20 * (2 * |c| + 20) + 100 + Clog + L ^ 2 * |c| +
          20 * (|c| + 6) + 20) * x := mul_le_mul_of_nonneg_right hfin hx0

/-- Dirichlet hyperbola asymptotic $\sum_{n \le x} ((\zeta * \chi_D)(n))^2 =
L(1, \chi_D)^2 \frac{6}{\pi^2 (1 + 1 / p_0)} x \log x + O(x)$ as $x \to \infty$. -/
theorem isBigO_summatory_pmul_zeta_mul_quadChar_sub {D : ℤ} {p₀ : ℕ} (hp₀ : p₀.Prime)
    (hDne : D ≠ -1) {L : ℝ}
    (hchar_p₀ : TauCeti.kroneckerSym D (p₀ : ℤ) = 0)
    (hchar_odd : ∀ {p : ℕ}, p.Prime → p ≠ p₀ →
      TauCeti.kroneckerSym D (p : ℤ) = 1 ∨ TauCeti.kroneckerSym D (p : ℤ) = -1)
    (hchar : ∀ y : ℝ, |PaperLib.ArithmeticFunction.summatory (quadCharArith D) y| ≤ 1)
    (hlim : Tendsto (fun K : ℕ ↦ ∑ n ∈ Icc 1 K, quadCharArith D n / (n : ℝ)) atTop (𝓝 L)) :
    (fun x : ℝ ↦
        PaperLib.ArithmeticFunction.summatory
          (((ζ : ArithmeticFunction ℝ) * quadCharArith D).pmul
            ((ζ : ArithmeticFunction ℝ) * quadCharArith D)) x -
          L ^ 2 * (6 / (π ^ 2 * (1 + 1 / (p₀ : ℝ)))) * x * Real.log x)
      =O[atTop] (fun x : ℝ ↦ x) := by
  have hG_bigO := isBigO_summatory_zeta_sq_mul_quadChar_sq hchar hlim
  set G : ArithmeticFunction ℝ :=
    ((ζ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ)) *
      (quadCharArith D * quadCharArith D)
  rw [Asymptotics.isBigO_iff] at hG_bigO
  obtain ⟨CG, hCG_ev⟩ := hG_bigO
  obtain ⟨xG, hxG⟩ := Filter.eventually_atTop.mp hCG_ev
  let X0 : ℝ := max 1 xG
  have hCG_unif : ∃ CG' : ℝ, 0 ≤ CG' ∧ ∀ y : ℝ, 1 ≤ y →
      |PaperLib.ArithmeticFunction.summatory G y - L ^ 2 * y * Real.log y| ≤ CG' * y := by
    let M0 : ℝ := (∑ k ∈ Icc 1 ⌊X0⌋₊, |G k|) + L ^ 2 * X0 * Real.log X0
    refine ⟨max (|CG|) M0, le_trans (abs_nonneg CG) (le_max_left _ _), fun y hy ↦ ?_⟩
    by_cases hyX : X0 ≤ y
    · have hy_xG : xG ≤ y := (le_max_right 1 xG).trans hyX
      have hy0 : 0 ≤ y := by linarith
      have h1 := hxG y hy_xG
      rw [Real.norm_eq_abs, Real.norm_of_nonneg hy0] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right ((le_abs_self CG).trans (le_max_left _ _)) hy0)
    · push Not at hyX
      have hy0 : 0 ≤ y := by linarith
      have hSG : |PaperLib.ArithmeticFunction.summatory G y| ≤ ∑ k ∈ Icc 1 ⌊X0⌋₊, |G k| := by
        rw [PaperLib.ArithmeticFunction.summatory_apply]
        calc |∑ k ∈ Icc 1 ⌊y⌋₊, G k|
            ≤ ∑ k ∈ Icc 1 ⌊y⌋₊, |G k| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k ∈ Icc 1 ⌊X0⌋₊, |G k| := by
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ abs_nonneg _)
              exact Finset.Icc_subset_Icc_right (Nat.floor_mono hyX.le)
      have hlog : L ^ 2 * y * Real.log y ≤ L ^ 2 * X0 * Real.log X0 := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left hyX.le (sq_nonneg L))
          (Real.log_le_log (by linarith) hyX.le) (Real.log_nonneg hy) (by positivity)
      have hlog_nn : 0 ≤ L ^ 2 * y * Real.log y :=
        mul_nonneg (mul_nonneg (sq_nonneg L) hy0) (Real.log_nonneg hy)
      calc |PaperLib.ArithmeticFunction.summatory G y - L ^ 2 * y * Real.log y|
          ≤ |PaperLib.ArithmeticFunction.summatory G y| + |L ^ 2 * y * Real.log y| := abs_sub _ _
        _ ≤ (∑ k ∈ Icc 1 ⌊X0⌋₊, |G k|) + L ^ 2 * X0 * Real.log X0 := by
            rw [abs_of_nonneg hlog_nn]; exact add_le_add hSG hlog
        _ = M0 * 1 := (mul_one _).symm
        _ ≤ max (|CG|) M0 * y := mul_le_mul (le_max_right _ _) hy zero_le_one
            (le_trans (abs_nonneg CG) (le_max_left _ _))
  obtain ⟨CG', hCG'_nn, hCG'⟩ := hCG_unif
  obtain ⟨Cdiv, hCdiv⟩ := abs_sum_quadSqCorr_div_sub_le hp₀
  obtain ⟨Clog, hClog⟩ := sum_abs_quadSqCorr_mul_log_div_le hp₀
  let Ctot : ℝ := 4 * CG' + 2 * L ^ 2 * |Cdiv| + L ^ 2 * Clog
  refine Asymptotics.isBigO_iff.mpr ⟨Ctot, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx0 : 0 ≤ x := by linarith
  have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  rw [pmul_zeta_mul_quadChar_eq hp₀ hDne hchar_p₀ hchar_odd,
    PaperLib.ArithmeticFunction.summatory_mul_eq_sum_summatory_mul G (quadSqCorr p₀) x]
  let RG (n : ℕ) : ℝ := PaperLib.ArithmeticFunction.summatory G (x / n) -
      L ^ 2 * (x / n) * Real.log (x / n)
  have hRG_le (n : ℕ) (hn : n ∈ Icc 1 ⌊x⌋₊) : |RG n| ≤ CG' * (x / n) := by
    obtain ⟨hn1, hn_le⟩ := Finset.mem_Icc.mp hn
    have hnx : (n : ℝ) ≤ x := (Nat.cast_le.mpr hn_le).trans (Nat.floor_le hx0)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    exact hCG' (x / n) ((one_le_div hn_pos).mpr hnx)
  have hrew : (∑ n ∈ Icc 1 ⌊x⌋₊,
    PaperLib.ArithmeticFunction.summatory G (x / n) * quadSqCorr p₀ n) =
      L ^ 2 * x * Real.log x * (∑ n ∈ Icc 1 ⌊x⌋₊, quadSqCorr p₀ n / (n : ℝ)) -
        L ^ 2 * x * (∑ n ∈ Icc 1 ⌊x⌋₊, quadSqCorr p₀ n * (Real.log (n : ℝ) / (n : ℝ))) +
        ∑ n ∈ Icc 1 ⌊x⌋₊, quadSqCorr p₀ n * RG n := by
    have hterm (n : ℕ) (hn : n ∈ Icc 1 ⌊x⌋₊) :
        PaperLib.ArithmeticFunction.summatory G (x / n) * quadSqCorr p₀ n =
          L ^ 2 * x * Real.log x * (quadSqCorr p₀ n / (n : ℝ)) -
            L ^ 2 * x * (quadSqCorr p₀ n * (Real.log (n : ℝ) / (n : ℝ))) +
            quadSqCorr p₀ n * RG n := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
      dsimp [RG]
      rw [Real.log_div (by linarith) hn_pos.ne']
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hrew, Real.norm_eq_abs, Real.norm_of_nonneg hx0]
  have herr1 : |∑ n ∈ Icc 1 ⌊x⌋₊, quadSqCorr p₀ n * RG n| ≤ 4 * CG' * x := by
    calc |∑ n ∈ Icc 1 ⌊x⌋₊, quadSqCorr p₀ n * RG n|
        ≤ ∑ n ∈ Icc 1 ⌊x⌋₊, |quadSqCorr p₀ n * RG n| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Icc 1 ⌊x⌋₊, |quadSqCorr p₀ n| * (CG' * (x / n)) := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hRG_le n hn) (abs_nonneg _)
      _ = CG' * x * ∑ n ∈ Icc 1 ⌊x⌋₊, |quadSqCorr p₀ n| / (n : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ by ring
      _ ≤ CG' * x * 4 :=
          mul_le_mul_of_nonneg_left (sum_abs_quadSqCorr_div_le hp₀ x) (mul_nonneg hCG'_nn hx0)
      _ = 4 * CG' * x := by ring
  have herr2 : |L ^ 2 * x * (∑ n ∈ Icc 1 ⌊x⌋₊, quadSqCorr p₀ n * (Real.log (n : ℝ) / (n : ℝ)))| ≤
      L ^ 2 * Clog * x := by
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg L), abs_of_nonneg hx0]
    have hsum_le : |∑ n ∈ Icc 1 ⌊x⌋₊, quadSqCorr p₀ n * (Real.log (n : ℝ) / (n : ℝ))| ≤ Clog := by
      calc |∑ n ∈ Icc 1 ⌊x⌋₊, quadSqCorr p₀ n * (Real.log (n : ℝ) / (n : ℝ))|
          ≤ ∑ n ∈ Icc 1 ⌊x⌋₊, |quadSqCorr p₀ n * (Real.log (n : ℝ) / (n : ℝ))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ n ∈ Icc 1 ⌊x⌋₊, |quadSqCorr p₀ n| * (Real.log (n : ℝ) / (n : ℝ)) := by
            refine Finset.sum_congr rfl fun n hn ↦ ?_
            have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
            rw [abs_mul, abs_of_nonneg (div_nonneg (Real.log_nonneg (by exact_mod_cast hn1))
              (by positivity))]
        _ ≤ Clog := hClog x hx0
    calc L ^ 2 * x * |∑ n ∈ Icc 1 ⌊x⌋₊, quadSqCorr p₀ n * (Real.log (n : ℝ) / (n : ℝ))|
        ≤ L ^ 2 * x * Clog := mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = L ^ 2 * Clog * x := by ring
  have herr3 : |L ^ 2 * x * Real.log x * (∑ n ∈ Icc 1 ⌊x⌋₊, quadSqCorr p₀ n / (n : ℝ)) -
      L ^ 2 * (6 / (π ^ 2 * (1 + 1 / (p₀ : ℝ)))) * x * Real.log x| ≤ 2 * L ^ 2 * |Cdiv| * x := by
    have hsub_eq : L ^ 2 * x * Real.log x * (∑ n ∈ Icc 1 ⌊x⌋₊, quadSqCorr p₀ n / (n : ℝ)) -
        L ^ 2 * (6 / (π ^ 2 * (1 + 1 / (p₀ : ℝ)))) * x * Real.log x =
        L ^ 2 * x * Real.log x * (∑ n ∈ Icc 1 ⌊x⌋₊, quadSqCorr p₀ n / (n : ℝ) -
          6 / (π ^ 2 * (1 + 1 / (p₀ : ℝ)))) := by ring
    rw [hsub_eq, abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg L), abs_of_nonneg hx0,
      abs_of_nonneg hlogx_nn]
    have hC_pos : Cdiv ≤ |Cdiv| := le_abs_self Cdiv
    have h1 := (hCdiv x hx).trans (div_le_div_of_nonneg_right hC_pos (Real.sqrt_nonneg x))
    have hlog_le : Real.log x ≤ 2 * √x := by
      have h2 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by linarith : 0 < x))
      rw [Real.log_sqrt hx0] at h2
      linarith [show 0 ≤ Real.sqrt x by positivity]
    have hprod : Real.log x * (|Cdiv| / √x) ≤ 2 * |Cdiv| := by
      have hsx_pos : 0 < √x := Real.sqrt_pos.mpr (by linarith)
      calc Real.log x * (|Cdiv| / √x) ≤ (2 * √x) * (|Cdiv| / √x) :=
            mul_le_mul_of_nonneg_right hlog_le (by positivity)
        _ = 2 * |Cdiv| := by field_simp
    calc L ^ 2 * x * Real.log x *
          |∑ n ∈ Icc 1 ⌊x⌋₊, quadSqCorr p₀ n / (n : ℝ) - 6 / (π ^ 2 * (1 + 1 / (p₀ : ℝ)))|
        ≤ L ^ 2 * x * (Real.log x * (|Cdiv| / √x)) := by
          rw [mul_assoc (L ^ 2 * x)]; gcongr
      _ ≤ L ^ 2 * x * (2 * |Cdiv|) := by gcongr
      _ = 2 * L ^ 2 * |Cdiv| * x := by ring
  calc |(L ^ 2 * x * Real.log x * (∑ n ∈ Icc 1 ⌊x⌋₊, quadSqCorr p₀ n / (n : ℝ)) -
          L ^ 2 * x * (∑ n ∈ Icc 1 ⌊x⌋₊, quadSqCorr p₀ n * (Real.log (n : ℝ) / (n : ℝ))) +
          ∑ n ∈ Icc 1 ⌊x⌋₊, quadSqCorr p₀ n * RG n) -
        L ^ 2 * (6 / (π ^ 2 * (1 + 1 / (p₀ : ℝ)))) * x * Real.log x|
      = |(L ^ 2 * x * Real.log x * (∑ n ∈ Icc 1 ⌊x⌋₊, quadSqCorr p₀ n / (n : ℝ)) -
            L ^ 2 * (6 / (π ^ 2 * (1 + 1 / (p₀ : ℝ)))) * x * Real.log x) -
          L ^ 2 * x * (∑ n ∈ Icc 1 ⌊x⌋₊, quadSqCorr p₀ n * (Real.log (n : ℝ) / (n : ℝ))) +
          ∑ n ∈ Icc 1 ⌊x⌋₊, quadSqCorr p₀ n * RG n| := by ring_nf
    _ ≤ |L ^ 2 * x * Real.log x * (∑ n ∈ Icc 1 ⌊x⌋₊, quadSqCorr p₀ n / (n : ℝ)) -
            L ^ 2 * (6 / (π ^ 2 * (1 + 1 / (p₀ : ℝ)))) * x * Real.log x| +
          |L ^ 2 * x * (∑ n ∈ Icc 1 ⌊x⌋₊, quadSqCorr p₀ n * (Real.log (n : ℝ) / (n : ℝ)))| +
          |∑ n ∈ Icc 1 ⌊x⌋₊, quadSqCorr p₀ n * RG n| := by grw [abs_add_le, abs_sub]
    _ ≤ 2 * L ^ 2 * |Cdiv| * x + L ^ 2 * Clog * x + 4 * CG' * x := by linarith
    _ = Ctot * x := by dsimp [Ctot]; ring

end ModularForm
