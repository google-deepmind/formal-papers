/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Legendre

import PaperLib.Analysis.SpecialFunctions.EllipticIntegral.ModularTransformation
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Relation

/-!
# Singular Moduli $k_{15}$ and $k_{5/3}$ and Complete Elliptic Integral Evaluations

This module establishes radical properties, golden-ratio eighth-power identities, exact $K(k) E(k)$
evaluations, and Ramanujan--Guillera closed-form multiplier identities for Legendre's complete
elliptic integrals $K(k)$ (`TauCeti.Real.legendreK`) and $E(k)$ (`TauCeti.Real.legendreEc`) at the
singular moduli
$$
  k_{15} = \frac{(3\sqrt{5} - 1) - (\sqrt{15} + \sqrt{3})}{8\sqrt{2}}, \qquad
  k_{5/3} = \frac{(3\sqrt{5} + 1) - (\sqrt{15} - \sqrt{3})}{8\sqrt{2}},
$$
combining Jacobi's degree-$3$ modular transformation, the $X_0(10)$ degree-$5$ modular
transformation (`PaperLib.Analysis.SpecialFunctions.EllipticIntegral.ModularTransformation`),
and Legendre's relation.

## Main declarations

* `PaperLib.EllipticIntegral.singularModulusFifteen`,
  `PaperLib.EllipticIntegral.singularModulusFifteen_def`,
  `PaperLib.EllipticIntegral.singularModulusFifteen_pos`,
  `PaperLib.EllipticIntegral.singularModulusFifteen_sq_lt_half`,
  `PaperLib.EllipticIntegral.singularModulusFifteen_lt_one_div_sqrt_two`,
  `PaperLib.EllipticIntegral.four_mul_sq_one_sub_sq_singularModulusFifteen`.
* `PaperLib.EllipticIntegral.singularModulusFiveThirds`,
  `PaperLib.EllipticIntegral.singularModulusFiveThirds_def`,
  `PaperLib.EllipticIntegral.singularModulusFiveThirds_pos`,
  `PaperLib.EllipticIntegral.singularModulusFiveThirds_sq_lt_half`,
  `PaperLib.EllipticIntegral.singularModulusFiveThirds_lt_one_div_sqrt_two`,
  `PaperLib.EllipticIntegral.four_mul_sq_one_sub_sq_singularModulusFiveThirds`.
* `PaperLib.EllipticIntegral.legendreK_mul_legendreEc_singularModulusFifteen`,
  `PaperLib.EllipticIntegral.legendreK_mul_legendreEc_singularModulusFiveThirds`,
  `PaperLib.EllipticIntegral.legendre_singularModulusFifteen_identity`,
  `PaperLib.EllipticIntegral.legendre_singularModulusFiveThirds_identity`.

## References

* Wadim Zudilin, *A supercongruence fantasy on Fibonacci and Lucas (after Guillera)*,
  arXiv:2602.06679 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.EllipticIntegral

open Real TauCeti.Real

/-! ### Exact arithmetic in $\mathbb{Q}(\sqrt{3}, \sqrt{5})$ -/

/-- Exact rational coordinate representation of elements of $\mathbb{Q}(\sqrt{3}, \sqrt{5})$. -/
@[ext]
private structure Q35 where
  c0 : ℚ
  c3 : ℚ
  c5 : ℚ
  c15 : ℚ

private def Q35.add (x y : Q35) : Q35 :=
  ⟨x.c0 + y.c0, x.c3 + y.c3, x.c5 + y.c5, x.c15 + y.c15⟩

private def Q35.sub (x y : Q35) : Q35 :=
  ⟨x.c0 - y.c0, x.c3 - y.c3, x.c5 - y.c5, x.c15 - y.c15⟩

private def Q35.mul (x y : Q35) : Q35 :=
  ⟨x.c0 * y.c0 + 3 * x.c3 * y.c3 + 5 * x.c5 * y.c5 + 15 * x.c15 * y.c15,
   x.c0 * y.c3 + x.c3 * y.c0 + 5 * x.c5 * y.c15 + 5 * x.c15 * y.c5,
   x.c0 * y.c5 + 3 * x.c3 * y.c15 + x.c5 * y.c0 + 3 * x.c15 * y.c3,
   x.c0 * y.c15 + x.c3 * y.c5 + x.c5 * y.c3 + x.c15 * y.c0⟩

private def Q35.pow (x : Q35) : ℕ → Q35
  | 0 => ⟨1, 0, 0, 0⟩
  | n + 1 => x.mul (x.pow n)

private noncomputable def Q35.val (x : Q35) : ℝ :=
  (x.c0 : ℝ) + (x.c3 : ℝ) * √3 + (x.c5 : ℝ) * √5 + (x.c15 : ℝ) * (√3 * √5)

private lemma sq_sqrt2 : (√2 : ℝ) ^ 2 = 2 := sq_sqrt zero_le_two

private lemma sq_sqrt3 : (√3 : ℝ) ^ 2 = 3 := sq_sqrt (by norm_num)

private lemma sq_sqrt5 : (√5 : ℝ) ^ 2 = 5 := sq_sqrt (by norm_num)

private lemma sqrt15_eq : (√15 : ℝ) = √3 * √5 := by
  rw [show (15 : ℝ) = 3 * 5 by norm_num, sqrt_mul (by norm_num)]

private lemma Q35.val_add (x y : Q35) : (x.add y).val = x.val + y.val := by
  simp only [Q35.val, Q35.add, Rat.cast_add]; ring

private lemma Q35.val_sub (x y : Q35) : (x.sub y).val = x.val - y.val := by
  simp only [Q35.val, Q35.sub, Rat.cast_sub]; ring

private lemma Q35.val_mul (x y : Q35) : (x.mul y).val = x.val * y.val := by
  simp only [Q35.val, Q35.mul, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat]
  linear_combination
    -((x.c3 : ℝ) * y.c3 + ((x.c3 : ℝ) * y.c15 + (x.c15 : ℝ) * y.c3) * √5 +
      (x.c15 : ℝ) * y.c15 * √5 ^ 2) * sq_sqrt3 -
    ((x.c5 : ℝ) * y.c5 + ((x.c5 : ℝ) * y.c15 + (x.c15 : ℝ) * y.c5) * √3 +
      3 * (x.c15 : ℝ) * y.c15) * sq_sqrt5

private lemma Q35.val_pow (x : Q35) (n : ℕ) : (x.pow n).val = x.val ^ n := by
  induction n with
  | zero => simp [Q35.pow, Q35.val]
  | succ n ih => rw [Q35.pow, Q35.val_mul, ih, pow_succ']

/-! ### Singular moduli $k_{15}$ and $k_{5/3}$ and golden-ratio identities -/

/-- The singular modulus $k_{15} = \frac{(3\sqrt{5} - 1) - (\sqrt{15} + \sqrt{3})}{8\sqrt{2}}$. -/
@[expose] noncomputable def singularModulusFifteen : ℝ :=
  ((3 * √5 - 1) - (√15 + √3)) / (8 * √2)

/-- Defining formula for `singularModulusFifteen`. -/
theorem singularModulusFifteen_def :
    singularModulusFifteen = ((3 * √5 - 1) - (√15 + √3)) / (8 * √2) := rfl

/-- The singular modulus $k_{5/3} = \frac{(3\sqrt{5} + 1) - (\sqrt{15} - \sqrt{3})}{8\sqrt{2}}$. -/
@[expose] noncomputable def singularModulusFiveThirds : ℝ :=
  ((3 * √5 + 1) - (√15 - √3)) / (8 * √2)

/-- Defining formula for `singularModulusFiveThirds`. -/
theorem singularModulusFiveThirds_def :
    singularModulusFiveThirds = ((3 * √5 + 1) - (√15 - √3)) / (8 * √2) := rfl

/-- The singular modulus $k_{15}$ is strictly positive. -/
theorem singularModulusFifteen_pos : 0 < singularModulusFifteen := by
  rw [singularModulusFifteen_def]; apply div_pos _ (by positivity)
  have h1 : 0 < 3 * √5 - 1 := by
    have h5 : (1 : ℝ) < √5 := by
      calc (1 : ℝ) = √1 := sqrt_one.symm
        _ < √5 := sqrt_lt_sqrt zero_le_one (by norm_num)
    linarith
  have h2 : 0 < √15 + √3 := by positivity
  have hdiff : (3 * √5 - 1) ^ 2 - (√15 + √3) ^ 2 = 28 - 12 * √5 := by
    rw [sqrt15_eq]
    linear_combination (9 - √3 ^ 2) * sq_sqrt5 + (-6 - 2 * √5) * sq_sqrt3
  have h28 : 12 * √5 < 28 := by nlinarith [sq_sqrt5, sqrt_nonneg 5]
  nlinarith

private lemma singularModulusFifteen_sq_eq :
    singularModulusFifteen ^ 2 = (⟨1 / 2, -7 / 32, 0, -1 / 32⟩ : Q35).val := by
  rw [singularModulusFifteen_def, sqrt15_eq, div_pow, mul_pow, sq_sqrt2]
  have hnum : ((3 * √5 - 1) - (√3 * √5 + √3)) = (⟨-1, -1, 3, -1⟩ : Q35).val := by
    simp only [Q35.val]; push_cast; ring
  rw [hnum, ← Q35.val_pow, show (⟨-1, -1, 3, -1⟩ : Q35).pow 2 = ⟨64, -28, 0, -4⟩ by
    ext <;> norm_num [Q35.mul, Q35.pow]]
  simp only [Q35.val]; push_cast; ring

/-- The square of $k_{15}$ is strictly less than $1/2$. -/
theorem singularModulusFifteen_sq_lt_half : singularModulusFifteen ^ 2 < 1 / 2 := by
  rw [singularModulusFifteen_sq_eq]; simp only [Q35.val]; push_cast
  linarith [show (0 : ℝ) < (7 / 32) * √3 + (1 / 32) * (√3 * √5) by positivity]

/-- The singular modulus $k_{15}$ satisfies $k_{15} < 1 / \sqrt{2}$. -/
theorem singularModulusFifteen_lt_one_div_sqrt_two : singularModulusFifteen < 1 / √2 := by
  have hrhs : 0 ≤ 1 / √2 := by positivity
  rw [← sq_lt_sq₀ singularModulusFifteen_pos.le hrhs, div_pow, one_pow, sq_sqrt2]
  exact singularModulusFifteen_sq_lt_half

/-- Golden-ratio eighth-power identity for $k_{15}$:
$4 k_{15}^2 (1 - k_{15}^2) = ((1 - \sqrt{5}) / 2)^8 / 64$. -/
theorem four_mul_sq_one_sub_sq_singularModulusFifteen :
    4 * singularModulusFifteen ^ 2 * (1 - singularModulusFifteen ^ 2) =
      ((1 - √5) / 2) ^ 8 / 64 := by
  have hphi : (1 - √5) / 2 = (⟨1 / 2, 0, -1 / 2, 0⟩ : Q35).val := by
    simp only [Q35.val]; push_cast; ring
  have h1 : (1 : ℝ) = (⟨1, 0, 0, 0⟩ : Q35).val := by simp [Q35.val]
  have h4 : (4 : ℝ) = (⟨4, 0, 0, 0⟩ : Q35).val := by simp [Q35.val]
  have h64 : (64 : ℝ) = (⟨64, 0, 0, 0⟩ : Q35).val := by simp [Q35.val]
  rw [eq_div_iff (by norm_num : (64 : ℝ) ≠ 0), singularModulusFifteen_sq_eq, hphi, h4, h64]
  conv_lhs => rw [h1]
  rw [← Q35.val_sub, ← Q35.val_mul, ← Q35.val_mul, ← Q35.val_mul, ← Q35.val_pow]
  congr 1; ext <;> norm_num [Q35.mul, Q35.add, Q35.sub, Q35.pow]

/-- The singular modulus $k_{5/3}$ is strictly positive. -/
theorem singularModulusFiveThirds_pos : 0 < singularModulusFiveThirds := by
  refine singularModulusFifteen_pos.trans ?_
  rw [singularModulusFifteen_def, singularModulusFiveThirds_def]
  apply div_lt_div_of_pos_right _ (by positivity)
  linarith [sqrt_pos.2 (show (0 : ℝ) < 3 by norm_num)]

private lemma singularModulusFiveThirds_sq_eq :
    singularModulusFiveThirds ^ 2 = (⟨1 / 2, -7 / 32, 0, 1 / 32⟩ : Q35).val := by
  rw [singularModulusFiveThirds_def, sqrt15_eq, div_pow, mul_pow, sq_sqrt2]
  have hnum : ((3 * √5 + 1) - (√3 * √5 - √3)) = (⟨1, 1, 3, -1⟩ : Q35).val := by
    simp only [Q35.val]; push_cast; ring
  rw [hnum, ← Q35.val_pow, show (⟨1, 1, 3, -1⟩ : Q35).pow 2 = ⟨64, -28, 0, 4⟩ by
    ext <;> norm_num [Q35.mul, Q35.pow]]
  simp only [Q35.val]; push_cast; ring

/-- The square of $k_{5/3}$ is strictly less than $1/2$. -/
theorem singularModulusFiveThirds_sq_lt_half : singularModulusFiveThirds ^ 2 < 1 / 2 := by
  rw [singularModulusFiveThirds_sq_eq]; simp only [Q35.val]; push_cast
  have h5 : √5 < 7 := by nlinarith [sq_sqrt5, sqrt_nonneg 5]
  have h3 : 0 < √3 := sqrt_pos.2 (by norm_num)
  nlinarith

/-- The singular modulus $k_{5/3}$ satisfies $k_{5/3} < 1 / \sqrt{2}$. -/
theorem singularModulusFiveThirds_lt_one_div_sqrt_two : singularModulusFiveThirds < 1 / √2 := by
  have hrhs : 0 ≤ 1 / √2 := by positivity
  rw [← sq_lt_sq₀ singularModulusFiveThirds_pos.le hrhs, div_pow, one_pow, sq_sqrt2]
  exact singularModulusFiveThirds_sq_lt_half

/-- Golden-ratio eighth-power identity for $k_{5/3}$:
$4 k_{5/3}^2 (1 - k_{5/3}^2) = ((1 + \sqrt{5}) / 2)^8 / 64$. -/
theorem four_mul_sq_one_sub_sq_singularModulusFiveThirds :
    4 * singularModulusFiveThirds ^ 2 * (1 - singularModulusFiveThirds ^ 2) =
      ((1 + √5) / 2) ^ 8 / 64 := by
  have hphi : (1 + √5) / 2 = (⟨1 / 2, 0, 1 / 2, 0⟩ : Q35).val := by
    simp only [Q35.val]; push_cast; ring
  have h1 : (1 : ℝ) = (⟨1, 0, 0, 0⟩ : Q35).val := by simp [Q35.val]
  have h4 : (4 : ℝ) = (⟨4, 0, 0, 0⟩ : Q35).val := by simp [Q35.val]
  have h64 : (64 : ℝ) = (⟨64, 0, 0, 0⟩ : Q35).val := by simp [Q35.val]
  rw [eq_div_iff (by norm_num : (64 : ℝ) ≠ 0), singularModulusFiveThirds_sq_eq, hphi, h4, h64]
  conv_lhs => rw [h1]
  rw [← Q35.val_sub, ← Q35.val_mul, ← Q35.val_mul, ← Q35.val_mul, ← Q35.val_pow]
  congr 1; ext <;> norm_num [Q35.mul, Q35.add, Q35.sub, Q35.pow]

/-! ### Coupled modular evaluations at $k_{15}$ and $k_{5/3}$ -/

private lemma compl_singularModulusFifteen_eq :
    √(1 - singularModulusFifteen ^ 2) = ((3 * √5 - 1) + (√15 + √3)) / (8 * √2) := by
  have hrhs_pos : 0 < ((3 * √5 - 1) + (√15 + √3)) / (8 * √2) := by
    apply div_pos _ (by positivity)
    have h5 : (1 : ℝ) < √5 := by
      calc (1 : ℝ) = √1 := sqrt_one.symm
        _ < √5 := sqrt_lt_sqrt zero_le_one (by norm_num)
    linarith [sqrt_pos.2 (show (0 : ℝ) < 15 by norm_num),
      sqrt_pos.2 (show (0 : ℝ) < 3 by norm_num)]
  have hsub : 0 ≤ 1 - singularModulusFifteen ^ 2 := by linarith [singularModulusFifteen_sq_lt_half]
  rw [← sq_eq_sq₀ (sqrt_nonneg _) hrhs_pos.le, sq_sqrt hsub, singularModulusFifteen_sq_eq,
    sqrt15_eq, div_pow, mul_pow, sq_sqrt2]
  have hnum : ((3 * √5 - 1) + (√3 * √5 + √3)) = (⟨-1, 1, 3, 1⟩ : Q35).val := by
    simp only [Q35.val]; push_cast; ring
  rw [hnum, ← Q35.val_pow, show (⟨-1, 1, 3, 1⟩ : Q35).pow 2 = ⟨64, 28, 0, 4⟩ by
    ext <;> norm_num [Q35.mul, Q35.pow]]
  simp only [Q35.val]; push_cast; ring

private lemma u3_spec :
    let u₃ : ℝ := (√15 - √3 - 2) / 4
    0 < u₃ ∧ u₃ < 1 ∧
      u₃ ^ 3 * (2 + u₃) / (1 + 2 * u₃) = singularModulusFifteen ^ 2 ∧
      u₃ * (2 + u₃) ^ 3 / (1 + 2 * u₃) ^ 3 = singularModulusFiveThirds ^ 2 := by
  set u₃ : ℝ := (√15 - √3 - 2) / 4
  have hu0 : 0 < u₃ := by
    dsimp only [u₃]
    have h3 : √3 < 2 := by
      calc √3 < √(2 ^ 2) := sqrt_lt_sqrt (by norm_num) (by norm_num)
        _ = 2 := sqrt_sq zero_le_two
    have h1 : √3 + 2 < √15 := by
      nlinarith [sq_sqrt3, sq_sqrt (show (0 : ℝ) ≤ 15 by norm_num), sqrt_nonneg 15]
    linarith
  have hu1 : u₃ < 1 := by
    dsimp only [u₃]
    have h15 : √15 < 4 := by
      calc √15 < √(4 ^ 2) := sqrt_lt_sqrt (by norm_num) (by norm_num)
        _ = 4 := sqrt_sq (by norm_num)
    linarith [sqrt_pos.2 (show (0 : ℝ) < 3 by norm_num)]
  have h12u : 0 < 1 + 2 * u₃ := by linarith
  have hu_q : u₃ = (⟨-1 / 2, -1 / 4, 0, 1 / 4⟩ : Q35).val := by
    dsimp only [u₃]; simp only [Q35.val]; rw [sqrt15_eq]; push_cast; ring
  have h2u_q : 2 + u₃ = (⟨3 / 2, -1 / 4, 0, 1 / 4⟩ : Q35).val := by
    rw [hu_q]; simp only [Q35.val]; push_cast; ring
  have h12u_q : 1 + 2 * u₃ = (⟨0, -1 / 2, 0, 1 / 2⟩ : Q35).val := by
    rw [hu_q]; simp only [Q35.val]; push_cast; ring
  have hX : u₃ ^ 3 * (2 + u₃) / (1 + 2 * u₃) = singularModulusFifteen ^ 2 := by
    rw [div_eq_iff h12u.ne', singularModulusFifteen_sq_eq, h2u_q, h12u_q, hu_q,
      ← Q35.val_pow, ← Q35.val_mul, ← Q35.val_mul]
    congr 1; ext <;> norm_num [Q35.mul, Q35.add, Q35.sub, Q35.pow]
  have hL : u₃ * (2 + u₃) ^ 3 / (1 + 2 * u₃) ^ 3 = singularModulusFiveThirds ^ 2 := by
    rw [div_eq_iff (pow_ne_zero 3 h12u.ne'), singularModulusFiveThirds_sq_eq, h2u_q, h12u_q, hu_q,
      ← Q35.val_pow, ← Q35.val_pow, ← Q35.val_mul, ← Q35.val_mul]
    congr 1; ext <;> norm_num [Q35.mul, Q35.add, Q35.sub, Q35.pow]
  exact ⟨hu0, hu1, hX, hL⟩

private lemma w5_spec :
    let w₅ : ℝ := (-17 + 10 * √3 - 7 * √5 + 4 * √15) / 2
    0 < w₅ ∧ w₅ < 1 / 4 ∧
      modParamX (w₅ ^ 5 * (1 + w₅) / (1 - 4 * w₅)) = singularModulusFifteen ^ 2 ∧
      modParamX (w₅ * (1 + w₅) ^ 5 / (1 - 4 * w₅) ^ 5) = 1 - singularModulusFiveThirds ^ 2 ∧
      √((1 + 4 * w₅ ^ 2) / (1 - 4 * w₅)) = 2 * √3 - √5 := by
  set w₅ : ℝ := (-17 + 10 * √3 - 7 * √5 + 4 * √15) / 2
  have hw0 : 0 < w₅ := by
    dsimp only [w₅]; rw [sqrt15_eq]
    have hA : 0 < (10 + 4 * √5) * √3 := by positivity
    have hB : 0 < 17 + 7 * √5 := by positivity
    have hdiff : ((10 + 4 * √5) * √3) ^ 2 - (17 + 7 * √5) ^ 2 = 6 + 2 * √5 := by
      linear_combination (10 + 4 * √5) ^ 2 * sq_sqrt3 - sq_sqrt5
    nlinarith [sqrt_pos.2 (show (0 : ℝ) < 5 by norm_num)]
  have hw1 : w₅ < 1 / 4 := by
    dsimp only [w₅]; rw [sqrt15_eq]
    have hA : 0 < (20 + 8 * √5) * √3 := by positivity
    have hB : 0 < 35 + 14 * √5 := by positivity
    have hdiff : (35 + 14 * √5) ^ 2 - ((20 + 8 * √5) * √3) ^ 2 = 45 + 20 * √5 := by
      linear_combination -(20 + 8 * √5) ^ 2 * sq_sqrt3 + 4 * sq_sqrt5
    nlinarith [sqrt_pos.2 (show (0 : ℝ) < 5 by norm_num)]
  have h14w : 0 < 1 - 4 * w₅ := by linarith
  have hw_q : w₅ = (⟨-17 / 2, 5, -7 / 2, 2⟩ : Q35).val := by
    dsimp only [w₅]; simp only [Q35.val]; rw [sqrt15_eq]; push_cast; ring
  have h1pw_q : 1 + w₅ = (⟨-15 / 2, 5, -7 / 2, 2⟩ : Q35).val := by
    rw [hw_q]; simp only [Q35.val]; push_cast; ring
  have h14w_q : 1 - 4 * w₅ = (⟨35, -20, 14, -8⟩ : Q35).val := by
    rw [hw_q]; simp only [Q35.val]; push_cast; ring
  have h1mk15_pos : 0 < 1 - singularModulusFifteen ^ 2 := by
    linarith [singularModulusFifteen_sq_lt_half]
  have hk53_sq_pos : 0 < singularModulusFiveThirds ^ 2 :=
    sq_pos_of_pos singularModulusFiveThirds_pos
  have h1_q : (1 : ℝ) = (⟨1, 0, 0, 0⟩ : Q35).val := by simp [Q35.val]
  have h16_q : (16 : ℝ) = (⟨16, 0, 0, 0⟩ : Q35).val := by simp [Q35.val]
  have hY5 : w₅ ^ 5 * (1 + w₅) / (1 - 4 * w₅) =
      singularModulusFifteen ^ 2 / (16 * (1 - singularModulusFifteen ^ 2) ^ 2) := by
    rw [div_eq_div_iff h14w.ne' (by positivity), singularModulusFifteen_sq_eq,
      h1pw_q, h14w_q, hw_q, h16_q]
    conv_lhs => rw [h1_q]
    rw [← Q35.val_sub, ← Q35.val_pow, ← Q35.val_pow, ← Q35.val_mul, ← Q35.val_mul,
      ← Q35.val_mul, ← Q35.val_mul]
    congr 1; ext <;> norm_num [Q35.mul, Q35.add, Q35.sub, Q35.pow]
  have hY1 : w₅ * (1 + w₅) ^ 5 / (1 - 4 * w₅) ^ 5 =
      (1 - singularModulusFiveThirds ^ 2) /
        (16 * (1 - (1 - singularModulusFiveThirds ^ 2)) ^ 2) := by
    rw [sub_sub_cancel, div_eq_div_iff (pow_ne_zero 5 h14w.ne') (by positivity),
      singularModulusFiveThirds_sq_eq, h1pw_q, h14w_q, hw_q, h16_q]
    conv_rhs => rw [h1_q]
    rw [← Q35.val_sub, ← Q35.val_pow, ← Q35.val_pow, ← Q35.val_pow, ← Q35.val_mul,
      ← Q35.val_mul, ← Q35.val_mul, ← Q35.val_mul]
    congr 1; ext <;> norm_num [Q35.mul, Q35.add, Q35.sub, Q35.pow]
  have hx5 := modParamX_of_eq_div (by linarith [sq_nonneg singularModulusFifteen])
    (by linarith [singularModulusFifteen_sq_lt_half]) hY5
  have hx1 := modParamX_of_eq_div (by linarith [singularModulusFiveThirds_sq_lt_half])
    (by linarith [hk53_sq_pos]) hY1
  have hsr_pos : 0 < 2 * √3 - √5 := by
    have h53 : √5 < 2 * √3 := by nlinarith [sq_sqrt3, sq_sqrt5, sqrt_nonneg 3, sqrt_nonneg 5]
    linarith
  have hsr : √((1 + 4 * w₅ ^ 2) / (1 - 4 * w₅)) = 2 * √3 - √5 := by
    rw [← sq_eq_sq₀ (sqrt_nonneg _) hsr_pos.le,
      sq_sqrt (div_pos (by positivity) h14w).le, div_eq_iff h14w.ne']
    have h4_q : (4 : ℝ) = (⟨4, 0, 0, 0⟩ : Q35).val := by simp [Q35.val]
    have hr_q : 2 * √3 - √5 = (⟨0, 2, -1, 0⟩ : Q35).val := by simp only [Q35.val]; push_cast; ring
    rw [h14w_q, hw_q, hr_q, h4_q]
    conv_lhs => rw [h1_q]
    rw [← Q35.val_pow, ← Q35.val_pow, ← Q35.val_mul, ← Q35.val_add, ← Q35.val_mul]
    congr 1; ext <;> norm_num [Q35.mul, Q35.add, Q35.sub, Q35.pow]
  exact ⟨hw0, hw1, hx5, hx1, hsr⟩

private lemma singularModulus_KE_evals :
    legendreK singularModulusFiveThirds * legendreEc singularModulusFiveThirds =
      (1 / 2 + √3 / 6 - √15 / 30) * legendreK singularModulusFiveThirds ^ 2 +
        (√15 / 20) * π ∧
    legendreK singularModulusFifteen * legendreEc singularModulusFifteen =
      (1 / 2 + √3 / 6 + √15 / 30) * legendreK singularModulusFifteen ^ 2 +
        (√15 / 60) * π := by
  set k15 := singularModulusFifteen; set k53 := singularModulusFiveThirds
  have hk15_pos := singularModulusFifteen_pos; have hk53_pos := singularModulusFiveThirds_pos
  have hk53_lt1 : k53 < 1 := by nlinarith [singularModulusFiveThirds_sq_lt_half]
  set kp15 := √(1 - k15 ^ 2); set kp53 := √(1 - k53 ^ 2)
  have hkp15_pos : 0 < kp15 := sqrt_pos.2 (by linarith [singularModulusFifteen_sq_lt_half])
  set u₃ : ℝ := (√15 - √3 - 2) / 4
  set w₅ : ℝ := (-17 + 10 * √3 - 7 * √5 + 4 * √15) / 2
  obtain ⟨hu0, hu1, hX3, hL3⟩ := u3_spec
  obtain ⟨hw0, hw1, hx5, hx1, hsr⟩ := w5_spec
  change 0 < u₃ at hu0; change u₃ < 1 at hu1
  change 0 < w₅ at hw0; change w₅ < 1 / 4 at hw1
  have hK3 : legendreK k53 = (1 + 2 * u₃) * legendreK k15 := by
    have h := legendreK_degree_three hu0 hu1
    rw [hL3, hX3, sqrt_sq hk53_pos.le, sqrt_sq hk15_pos.le] at h; exact h
  have hE3 : legendreEc k53 =
      (3 * legendreEc k15 - 2 * (1 - u₃ ^ 2) * legendreK k15) / (1 + 2 * u₃) := by
    have h := legendreEc_degree_three hu0 hu1
    rw [hL3, hX3, sqrt_sq hk53_pos.le, sqrt_sq hk15_pos.le] at h; exact h
  have hK5 : k53 * legendreK kp53 = (1 - 4 * w₅) * (kp15 * legendreK k15) := by
    have h := legendreK_degree_five hw0 hw1; dsimp only at h
    rw [hx1, hx5, sub_sub_cancel, sqrt_sq hk53_pos.le, sqrt_sq hk15_pos.le] at h; exact h
  have hE5 : (1 - 4 * w₅) / k53 * (legendreEc kp53 - legendreK kp53) =
      5 / kp15 * (legendreEc k15 - legendreK k15) -
        8 * w₅ * (1 + w₅) * (2 * √3 - √5) * kp15 * legendreK k15 := by
    have h := legendreEc_degree_five hw0 hw1; dsimp only at h
    rw [hx1, hx5, sub_sub_cancel, sqrt_sq hk53_pos.le, sqrt_sq hk15_pos.le, hsr] at h; exact h
  have hs2 : (√2 : ℝ) ≠ 0 := (sqrt_pos.2 two_pos).ne'
  have hkp15_q : 8 * √2 * kp15 = (⟨-1, 1, 3, 1⟩ : Q35).val := by
    dsimp only [kp15, k15]; rw [compl_singularModulusFifteen_eq, sqrt15_eq]
    simp only [Q35.val]; field_simp [hs2]; push_cast; ring
  have hk53_q : 8 * √2 * k53 = (⟨1, 1, 3, -1⟩ : Q35).val := by
    dsimp only [k53]; rw [singularModulusFiveThirds_def, sqrt15_eq]
    simp only [Q35.val]; field_simp [hs2]; push_cast; ring
  have h12u_q : 1 + 2 * u₃ = (⟨0, -1 / 2, 0, 1 / 2⟩ : Q35).val := by
    dsimp only [u₃]; simp only [Q35.val]; rw [sqrt15_eq]; push_cast; ring
  have h14w_q : 1 - 4 * w₅ = (⟨35, -20, 14, -8⟩ : Q35).val := by
    dsimp only [w₅]; simp only [Q35.val]; rw [sqrt15_eq]; push_cast; ring
  have h12u_pos : 0 < 1 + 2 * u₃ := by linarith
  have h14w_pos : 0 < 1 - 4 * w₅ := by linarith
  have hq1 : √15 / 3 = (⟨0, 0, 0, 1 / 3⟩ : Q35).val := by
    simp only [Q35.val]; rw [sqrt15_eq]; push_cast; ring
  have hratio_K : (1 - 4 * w₅) * (8 * √2 * kp15) =
      (√15 / 3) * ((8 * √2 * k53) * (1 + 2 * u₃)) := by
    rw [hq1, h14w_q, hkp15_q, hk53_q, h12u_q, ← Q35.val_mul, ← Q35.val_mul, ← Q35.val_mul]
    congr 1; ext <;> norm_num [Q35.mul, Q35.add, Q35.sub, Q35.pow]
  have hKp53 : legendreK kp53 = (√15 / 3) * legendreK k53 := by
    have h1 : (8 * √2 * k53) * legendreK kp53 =
        (1 - 4 * w₅) * (8 * √2 * kp15) * legendreK k15 := by linear_combination 8 * √2 * hK5
    rw [hratio_K] at h1
    apply mul_left_cancel₀ (show (8 * √2 * k53 : ℝ) ≠ 0 by positivity)
    linear_combination h1 - (√15 / 3) * (8 * √2 * k53) * hK3
  have hratio_E1 : 5 * (8 * √2 * k53) * (1 + 2 * u₃) =
      3 * (√15 / 3) * ((1 - 4 * w₅) * (8 * √2 * kp15)) := by
    rw [hq1, hk53_q, h12u_q, h14w_q, hkp15_q,
      show (5 : ℝ) = (⟨5, 0, 0, 0⟩ : Q35).val by simp [Q35.val],
      show (3 : ℝ) = (⟨3, 0, 0, 0⟩ : Q35).val by simp [Q35.val],
      ← Q35.val_mul, ← Q35.val_mul, ← Q35.val_mul, ← Q35.val_mul, ← Q35.val_mul]
    congr 1; ext <;> norm_num [Q35.mul, Q35.add, Q35.sub, Q35.pow]
  have hratio_E2 : (1 - 4 * w₅) * (8 * √2 * kp15) * ((1 - √5) / 3 - √15 / 3) * (1 + 2 * u₃) =
      (8 * √2 * k53) * (5 * ((2 / 3) * (1 - u₃ ^ 2) - 1) -
        8 * w₅ * (1 + w₅) * (2 * √3 - √5) * (1 - k15 ^ 2)) := by
    have hu_q : u₃ = (⟨-1 / 2, -1 / 4, 0, 1 / 4⟩ : Q35).val := by
      dsimp only [u₃]; simp only [Q35.val]; rw [sqrt15_eq]; push_cast; ring
    have hw_q : w₅ = (⟨-17 / 2, 5, -7 / 2, 2⟩ : Q35).val := by
      dsimp only [w₅]; simp only [Q35.val]; rw [sqrt15_eq]; push_cast; ring
    have h1pw_q : 1 + w₅ = (⟨-15 / 2, 5, -7 / 2, 2⟩ : Q35).val := by
      rw [hw_q]; simp only [Q35.val]; push_cast; ring
    have hsr_q : 2 * √3 - √5 = (⟨0, 2, -1, 0⟩ : Q35).val := by
      simp only [Q35.val]; push_cast; ring
    have hq2 : (1 - √5) / 3 = (⟨1 / 3, 0, -1 / 3, 0⟩ : Q35).val := by
      simp only [Q35.val]; push_cast; ring
    have h1_q : (1 : ℝ) = (⟨1, 0, 0, 0⟩ : Q35).val := by simp [Q35.val]
    have h5_q : (5 : ℝ) = (⟨5, 0, 0, 0⟩ : Q35).val := by simp [Q35.val]
    have h23_q : (2 / 3 : ℝ) = (⟨2 / 3, 0, 0, 0⟩ : Q35).val := by simp [Q35.val]
    have h8_q : (8 : ℝ) = (⟨8, 0, 0, 0⟩ : Q35).val := by simp [Q35.val]
    rw [hq1, hq2, h14w_q, hkp15_q, h12u_q, hk53_q, h1pw_q, hsr_q, hu_q, hw_q,
      singularModulusFifteen_sq_eq, h5_q, h23_q, h8_q]
    conv_rhs => rw [h1_q]
    simp only [← Q35.val_pow, ← Q35.val_sub, ← Q35.val_mul]
    congr 1; ext <;> norm_num [Q35.mul, Q35.add, Q35.sub, Q35.pow]
  have hEp53 : legendreEc kp53 =
      (√15 / 3) * legendreEc k53 + ((1 - √5) / 3) * legendreK k53 := by
    have hE15 : 3 * legendreEc k15 =
        (1 + 2 * u₃) * legendreEc k53 + 2 * (1 - u₃ ^ 2) * legendreK k15 := by
      linear_combination -(eq_div_iff h12u_pos.ne').mp hE3
    have hE5_clear : (1 - 4 * w₅) * (8 * √2 * kp15) * (legendreEc kp53 - legendreK kp53) =
        5 * (8 * √2 * k53) * (legendreEc k15 - legendreK k15) -
          8 * w₅ * (1 + w₅) * (2 * √3 - √5) * (1 - k15 ^ 2) * (8 * √2 * k53) * legendreK k15 := by
      have hkp15_sq : kp15 ^ 2 = 1 - k15 ^ 2 :=
        sq_sqrt (by linarith [singularModulusFifteen_sq_lt_half])
      have h := congrArg (fun z ↦ 8 * √2 * k53 * kp15 * z) hE5
      have hl : 8 * √2 * k53 * kp15 * ((1 - 4 * w₅) / k53 * (legendreEc kp53 - legendreK kp53)) =
          (1 - 4 * w₅) * (8 * √2 * kp15) * (legendreEc kp53 - legendreK kp53) := by
        have hk53_ne : k53 ≠ 0 := hk53_pos.ne'
        field_simp [hk53_ne]
      have hr : 8 * √2 * k53 * kp15 * (5 / kp15 * (legendreEc k15 - legendreK k15) -
            8 * w₅ * (1 + w₅) * (2 * √3 - √5) * kp15 * legendreK k15) =
          5 * (8 * √2 * k53) * (legendreEc k15 - legendreK k15) -
            8 * w₅ * (1 + w₅) * (2 * √3 - √5) * kp15 ^ 2 * (8 * √2 * k53) * legendreK k15 := by
        have hkp15_ne : kp15 ≠ 0 := hkp15_pos.ne'
        field_simp [hkp15_ne]
      rw [hl, hr, hkp15_sq] at h; exact h
    have hden_ne : (1 - 4 * w₅) * (8 * √2 * kp15) ≠ 0 := by positivity
    apply mul_left_cancel₀ hden_ne
    linear_combination hE5_clear + ((1 - 4 * w₅) * (8 * √2 * kp15)) * hKp53 +
      (5 / 3 * (8 * √2 * k53)) * hE15 + (legendreEc k53 / 3) * hratio_E1 -
      legendreK k15 * hratio_E2 -
      ((1 - 4 * w₅) * (8 * √2 * kp15) * ((1 - √5) / 3 - √15 / 3)) * hK3
  have hleg := legendre_relation hk53_pos hk53_lt1
  change legendreEc k53 * legendreK kp53 + legendreEc kp53 * legendreK k53 -
      legendreK k53 * legendreK kp53 = π / 2 at hleg
  rw [hKp53, hEp53] at hleg
  have h15_sq : √15 ^ 2 = 15 := sq_sqrt (by norm_num)
  have hKE53 : legendreK k53 * legendreEc k53 =
      (1 / 2 + √3 / 6 - √15 / 30) * legendreK k53 ^ 2 + (√15 / 20) * π := by
    have hcoeff : (2 / 3 * √15) * (1 / 2 + √3 / 6 - √15 / 30) = √15 / 3 - (1 - √5) / 3 := by
      rw [show 2 / 3 * √15 = (⟨0, 0, 0, 2 / 3⟩ : Q35).val by
          simp only [Q35.val]; rw [sqrt15_eq]; push_cast; ring,
        show 1 / 2 + √3 / 6 - √15 / 30 = (⟨1 / 2, 1 / 6, 0, -1 / 30⟩ : Q35).val by
          simp only [Q35.val]; rw [sqrt15_eq]; push_cast; ring,
        show √15 / 3 - (1 - √5) / 3 = (⟨-1 / 3, 0, 1 / 3, 1 / 3⟩ : Q35).val by
          simp only [Q35.val]; rw [sqrt15_eq]; push_cast; ring, ← Q35.val_mul]
      congr 1; ext <;> norm_num [Q35.mul, Q35.add, Q35.sub, Q35.pow]
    have hpi : (2 / 3 * √15) * (√15 / 20) = 1 / 2 := by linear_combination h15_sq / 30
    apply mul_left_cancel₀ (show (2 / 3 * √15 : ℝ) ≠ 0 by positivity)
    linear_combination hleg - legendreK k53 ^ 2 * hcoeff - π * hpi
  have hKE15 : legendreK k15 * legendreEc k15 =
      (1 / 2 + √3 / 6 + √15 / 30) * legendreK k15 ^ 2 + (√15 / 60) * π := by
    have hE15_mul : legendreK k15 * legendreEc k15 =
        (1 / 3) * (legendreK k53 * legendreEc k53) +
          (2 / 3 * (1 - u₃ ^ 2)) * legendreK k15 ^ 2 := by
      have h := (eq_div_iff h12u_pos.ne').mp hE3
      linear_combination -(legendreEc k53 / 3) * hK3 - (legendreK k15 / 3) * h
    have hA15 : (1 / 3) * (1 / 2 + √3 / 6 - √15 / 30) * (1 + 2 * u₃) ^ 2 +
        (2 / 3) * (1 - u₃ ^ 2) = 1 / 2 + √3 / 6 + √15 / 30 := by
      have hu_q : u₃ = (⟨-1 / 2, -1 / 4, 0, 1 / 4⟩ : Q35).val := by
        dsimp only [u₃]; simp only [Q35.val]; rw [sqrt15_eq]; push_cast; ring
      have h1_q : (1 : ℝ) = (⟨1, 0, 0, 0⟩ : Q35).val := by simp [Q35.val]
      rw [show 1 / 2 + √3 / 6 - √15 / 30 = (⟨1 / 2, 1 / 6, 0, -1 / 30⟩ : Q35).val by
          simp only [Q35.val]; rw [sqrt15_eq]; push_cast; ring,
        show 1 / 2 + √3 / 6 + √15 / 30 = (⟨1 / 2, 1 / 6, 0, 1 / 30⟩ : Q35).val by
          simp only [Q35.val]; rw [sqrt15_eq]; push_cast; ring,
        show (1 / 3 : ℝ) = (⟨1 / 3, 0, 0, 0⟩ : Q35).val by simp [Q35.val],
        show (2 / 3 : ℝ) = (⟨2 / 3, 0, 0, 0⟩ : Q35).val by simp [Q35.val], h12u_q, hu_q]
      conv_lhs => rw [h1_q]
      simp only [← Q35.val_pow, ← Q35.val_sub, ← Q35.val_mul, ← Q35.val_add]
      congr 1; ext <;> norm_num [Q35.mul, Q35.add, Q35.sub, Q35.pow]
    rw [hE15_mul, hKE53, hK3]
    linear_combination legendreK k15 ^ 2 * hA15
  exact ⟨hKE53, hKE15⟩

/-- Exact closed-form evaluation of $K(k_{15}) E(k_{15})$ in terms of $K(k_{15})^2$ and $\pi$. -/
theorem legendreK_mul_legendreEc_singularModulusFifteen :
    legendreK singularModulusFifteen * legendreEc singularModulusFifteen =
      (1 / 2 + √3 / 6 + √15 / 30) * legendreK singularModulusFifteen ^ 2 +
        (√15 / 60) * π :=
  singularModulus_KE_evals.2

/-- Exact closed-form evaluation of $K(k_{5/3}) E(k_{5/3})$ in terms of $K(k_{5/3})^2$ and $\pi$. -/
theorem legendreK_mul_legendreEc_singularModulusFiveThirds :
    legendreK singularModulusFiveThirds * legendreEc singularModulusFiveThirds =
      (1 / 2 + √3 / 6 - √15 / 30) * legendreK singularModulusFiveThirds ^ 2 +
        (√15 / 20) * π :=
  singularModulus_KE_evals.1

/-- **Ramanujan--Guillera closed-form identity at $k_{15}$**:
$$(30 + 42\sqrt{5})\,\frac{4}{\pi^2(1 - 2k_{15}^2)}
    \bigl(K(k_{15})E(k_{15}) - (1 - k_{15}^2)K(k_{15})^2\bigr)
  + (-1 + 5\sqrt{5})\left(\frac{2}{\pi} K(k_{15})\right)^2 = \frac{32}{\pi}.$$ -/
theorem legendre_singularModulusFifteen_identity :
    (30 + 42 * √5) * (4 / (π ^ 2 * (1 - 2 * singularModulusFifteen ^ 2)) *
      (legendreK singularModulusFifteen * legendreEc singularModulusFifteen -
        (1 - singularModulusFifteen ^ 2) * legendreK singularModulusFifteen ^ 2)) +
      (-1 + 5 * √5) * (2 / π * legendreK singularModulusFifteen) ^ 2 = 32 / π := by
  have h1m2 : 0 < 1 - 2 * singularModulusFifteen ^ 2 := by
    linarith [singularModulusFifteen_sq_lt_half]
  rw [legendreK_mul_legendreEc_singularModulusFifteen]
  have h1_q : (1 : ℝ) = (⟨1, 0, 0, 0⟩ : Q35).val := by simp [Q35.val]
  have h2_q : (2 : ℝ) = (⟨2, 0, 0, 0⟩ : Q35).val := by simp [Q35.val]
  have hcoeffK : (30 + 42 * √5) *
        (1 / 2 + √3 / 6 + √15 / 30 - (1 - singularModulusFifteen ^ 2)) +
      (-1 + 5 * √5) * (1 - 2 * singularModulusFifteen ^ 2) = 0 := by
    rw [singularModulusFifteen_sq_eq,
      show (30 + 42 * √5) = (⟨30, 0, 42, 0⟩ : Q35).val by simp only [Q35.val]; push_cast; ring,
      show (1 / 2 + √3 / 6 + √15 / 30) = (⟨1 / 2, 1 / 6, 0, 1 / 30⟩ : Q35).val by
        simp only [Q35.val]; rw [sqrt15_eq]; push_cast; ring,
      show (-1 + 5 * √5) = (⟨-1, 0, 5, 0⟩ : Q35).val by simp only [Q35.val]; push_cast; ring,
      show (0 : ℝ) = (⟨0, 0, 0, 0⟩ : Q35).val by simp [Q35.val], h2_q]
    conv_lhs => rw [h1_q]
    simp only [← Q35.val_mul, ← Q35.val_sub, ← Q35.val_add]
    congr 1; ext <;> norm_num [Q35.mul, Q35.add, Q35.sub, Q35.pow]
  have hcoeffPi : (30 + 42 * √5) * (4 * (√15 / 60)) =
      32 * (1 - 2 * singularModulusFifteen ^ 2) := by
    rw [singularModulusFifteen_sq_eq,
      show (30 + 42 * √5) = (⟨30, 0, 42, 0⟩ : Q35).val by simp only [Q35.val]; push_cast; ring,
      show 4 * (√15 / 60) = (⟨0, 0, 0, 1 / 15⟩ : Q35).val by
        simp only [Q35.val]; rw [sqrt15_eq]; push_cast; ring,
      show (32 : ℝ) = (⟨32, 0, 0, 0⟩ : Q35).val by simp [Q35.val], h2_q]
    conv_rhs => rw [h1_q]
    simp only [← Q35.val_mul, ← Q35.val_sub]
    congr 1; ext <;> norm_num [Q35.mul, Q35.add, Q35.sub, Q35.pow]
  have hnum : (30 + 42 * √5) * (4 * ((1 / 2 + √3 / 6 + √15 / 30) *
        legendreK singularModulusFifteen ^ 2 + √15 / 60 * π -
        (1 - singularModulusFifteen ^ 2) * legendreK singularModulusFifteen ^ 2)) +
      (-1 + 5 * √5) * (4 * legendreK singularModulusFifteen ^ 2 *
        (1 - 2 * singularModulusFifteen ^ 2)) =
      32 * π * (1 - 2 * singularModulusFifteen ^ 2) := by
    linear_combination 4 * legendreK singularModulusFifteen ^ 2 * hcoeffK + π * hcoeffPi
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 pi_ne_zero) h1m2.ne')
  have hl : π ^ 2 * (1 - 2 * singularModulusFifteen ^ 2) *
      ((30 + 42 * √5) * (4 / (π ^ 2 * (1 - 2 * singularModulusFifteen ^ 2)) *
        ((1 / 2 + √3 / 6 + √15 / 30) * legendreK singularModulusFifteen ^ 2 + √15 / 60 * π -
          (1 - singularModulusFifteen ^ 2) * legendreK singularModulusFifteen ^ 2)) +
      (-1 + 5 * √5) * (2 / π * legendreK singularModulusFifteen) ^ 2) =
      (30 + 42 * √5) * (4 * ((1 / 2 + √3 / 6 + √15 / 30) *
        legendreK singularModulusFifteen ^ 2 + √15 / 60 * π -
        (1 - singularModulusFifteen ^ 2) * legendreK singularModulusFifteen ^ 2)) +
      (-1 + 5 * √5) * (4 * legendreK singularModulusFifteen ^ 2 *
        (1 - 2 * singularModulusFifteen ^ 2)) := by
    field_simp [pi_ne_zero, h1m2.ne']; ring
  have hr : π ^ 2 * (1 - 2 * singularModulusFifteen ^ 2) * (32 / π) =
      32 * π * (1 - 2 * singularModulusFifteen ^ 2) := by
    field_simp [pi_ne_zero]
  rw [hl, hr, hnum]

/-- **Ramanujan--Guillera closed-form identity at $k_{5/3}$**:
$$(30 - 42\sqrt{5})\,\frac{4}{\pi^2(1 - 2k_{5/3}^2)}
    \bigl(K(k_{5/3})E(k_{5/3}) - (1 - k_{5/3}^2)K(k_{5/3})^2\bigr)
  + (-1 - 5\sqrt{5})\left(\frac{2}{\pi} K(k_{5/3})\right)^2 = -\frac{96}{\pi}.$$ -/
theorem legendre_singularModulusFiveThirds_identity :
    (30 - 42 * √5) * (4 / (π ^ 2 * (1 - 2 * singularModulusFiveThirds ^ 2)) *
      (legendreK singularModulusFiveThirds * legendreEc singularModulusFiveThirds -
        (1 - singularModulusFiveThirds ^ 2) * legendreK singularModulusFiveThirds ^ 2)) +
      (-1 - 5 * √5) * (2 / π * legendreK singularModulusFiveThirds) ^ 2 = -96 / π := by
  have h1m2 : 0 < 1 - 2 * singularModulusFiveThirds ^ 2 := by
    linarith [singularModulusFiveThirds_sq_lt_half]
  rw [legendreK_mul_legendreEc_singularModulusFiveThirds]
  have h1_q : (1 : ℝ) = (⟨1, 0, 0, 0⟩ : Q35).val := by simp [Q35.val]
  have h2_q : (2 : ℝ) = (⟨2, 0, 0, 0⟩ : Q35).val := by simp [Q35.val]
  have hcoeffK : (30 - 42 * √5) * (1 / 2 + √3 / 6 - √15 / 30 -
      (1 - singularModulusFiveThirds ^ 2)) +
      (-1 - 5 * √5) * (1 - 2 * singularModulusFiveThirds ^ 2) = 0 := by
    rw [singularModulusFiveThirds_sq_eq,
      show (30 - 42 * √5) = (⟨30, 0, -42, 0⟩ : Q35).val by simp only [Q35.val]; push_cast; ring,
      show (1 / 2 + √3 / 6 - √15 / 30) = (⟨1 / 2, 1 / 6, 0, -1 / 30⟩ : Q35).val by
        simp only [Q35.val]; rw [sqrt15_eq]; push_cast; ring,
      show (-1 - 5 * √5) = (⟨-1, 0, -5, 0⟩ : Q35).val by simp only [Q35.val]; push_cast; ring,
      show (0 : ℝ) = (⟨0, 0, 0, 0⟩ : Q35).val by simp [Q35.val], h2_q]
    conv_lhs => rw [h1_q]
    simp only [← Q35.val_mul, ← Q35.val_sub, ← Q35.val_add]
    congr 1; ext <;> norm_num [Q35.mul, Q35.add, Q35.sub, Q35.pow]
  have hcoeffPi : (30 - 42 * √5) * (4 * (√15 / 20)) =
      -96 * (1 - 2 * singularModulusFiveThirds ^ 2) := by
    rw [singularModulusFiveThirds_sq_eq,
      show (30 - 42 * √5) = (⟨30, 0, -42, 0⟩ : Q35).val by simp only [Q35.val]; push_cast; ring,
      show 4 * (√15 / 20) = (⟨0, 0, 0, 1 / 5⟩ : Q35).val by
        simp only [Q35.val]; rw [sqrt15_eq]; push_cast; ring,
      show (-96 : ℝ) = (⟨-96, 0, 0, 0⟩ : Q35).val by simp [Q35.val], h2_q]
    conv_rhs => rw [h1_q]
    simp only [← Q35.val_mul, ← Q35.val_sub]
    congr 1; ext <;> norm_num [Q35.mul, Q35.add, Q35.sub, Q35.pow]
  have hnum : (30 - 42 * √5) * (4 * ((1 / 2 + √3 / 6 - √15 / 30) *
        legendreK singularModulusFiveThirds ^ 2 + √15 / 20 * π -
        (1 - singularModulusFiveThirds ^ 2) * legendreK singularModulusFiveThirds ^ 2)) +
      (-1 - 5 * √5) * (4 * legendreK singularModulusFiveThirds ^ 2 *
        (1 - 2 * singularModulusFiveThirds ^ 2)) =
      -96 * π * (1 - 2 * singularModulusFiveThirds ^ 2) := by
    linear_combination 4 * legendreK singularModulusFiveThirds ^ 2 * hcoeffK + π * hcoeffPi
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 pi_ne_zero) h1m2.ne')
  have hl : π ^ 2 * (1 - 2 * singularModulusFiveThirds ^ 2) *
      ((30 - 42 * √5) * (4 / (π ^ 2 * (1 - 2 * singularModulusFiveThirds ^ 2)) *
        ((1 / 2 + √3 / 6 - √15 / 30) * legendreK singularModulusFiveThirds ^ 2 + √15 / 20 * π -
          (1 - singularModulusFiveThirds ^ 2) * legendreK singularModulusFiveThirds ^ 2)) +
      (-1 - 5 * √5) * (2 / π * legendreK singularModulusFiveThirds) ^ 2) =
      (30 - 42 * √5) * (4 * ((1 / 2 + √3 / 6 - √15 / 30) *
        legendreK singularModulusFiveThirds ^ 2 + √15 / 20 * π -
        (1 - singularModulusFiveThirds ^ 2) * legendreK singularModulusFiveThirds ^ 2)) +
      (-1 - 5 * √5) * (4 * legendreK singularModulusFiveThirds ^ 2 *
        (1 - 2 * singularModulusFiveThirds ^ 2)) := by
    field_simp [pi_ne_zero, h1m2.ne']; ring
  have hr : π ^ 2 * (1 - 2 * singularModulusFiveThirds ^ 2) * (-96 / π) =
      -96 * π * (1 - 2 * singularModulusFiveThirds ^ 2) := by
    field_simp [pi_ne_zero]
  rw [hl, hr, hnum]

end PaperLib.EllipticIntegral
