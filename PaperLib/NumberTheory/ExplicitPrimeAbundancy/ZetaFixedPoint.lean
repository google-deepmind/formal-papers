module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Certified Fixed-Point Elementary Functions

This module defines (under standard Lean axioms), kernel-reducible fixed-point arithmetic
(`fpS = 10^9`) and evaluators for `exp`, `cos`, and `sin`, together with shared pure-`ℕ`
fixed-point rounding, Horner-step, Taylor, and `atanh` verification primitives.
-/

namespace PaperLib.NumberTheory.ExplicitPrimeAbundancy

public section

/-! ### Shared Fixed-Point Representation, Division, and Lipschitz Bounds -/

/-- Signed real value represented by a `(isPos, mag)` pair. -/
@[expose] noncomputable def signedVal (isPos : Bool) (mag : ℕ) : ℝ :=
  if isPos then (mag : ℝ) else -(mag : ℝ)

/-- Evaluation of `signedVal` on `true`. -/
@[simp]
theorem signedVal_true (mag : ℕ) : signedVal true mag = (mag : ℝ) := rfl

/-- Evaluation of `signedVal` on `false`. -/
@[simp]
theorem signedVal_false (mag : ℕ) : signedVal false mag = -(mag : ℝ) := rfl

/-- Negating the sign flag negates `signedVal`. -/
@[simp]
theorem signedVal_not (isPos : Bool) (mag : ℕ) :
    signedVal (!isPos) mag = -signedVal isPos mag := by
  cases isPos <;> simp

/-- Real upper bound on natural-number floor division. -/
theorem natDiv_real_le (a b : ℕ) : ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  · rw [le_div_iff₀ (Nat.cast_pos.mpr hb)]
    exact_mod_cast Nat.div_mul_le_self a b

/-- Natural division is at most real division for positive divisor `b`. -/
theorem natDiv_le_real_div (a b : ℕ) (_hb : 0 < b) :
    ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) :=
  natDiv_real_le a b

/-- Truncation error of natural division is strictly less than `1`. -/
theorem real_div_sub_natDiv_lt_one (a b : ℕ) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) - ((a / b : ℕ) : ℝ) < 1 := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hmod : a < (a / b + 1) * b := by
    have h1 := Nat.div_add_mod a b
    have h2 := Nat.mod_lt a hb
    nlinarith
  have hmod' : (a : ℝ) < (((a / b : ℕ) : ℝ) + 1) * (b : ℝ) := by exact_mod_cast hmod
  rw [sub_lt_iff_lt_add, div_lt_iff₀ hb_pos]
  linarith

/-- Real lower bound on natural-number floor division. -/
theorem natDiv_real_gt (a : ℕ) {b : ℕ} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) - 1 < ((a / b : ℕ) : ℝ) := by
  linarith [real_div_sub_natDiv_lt_one a b hb]

/-- Absolute truncation error of natural division is at most `1`. -/
theorem abs_natDiv_sub_real_div_le_one (a b : ℕ) (hb : 0 < b) :
    |((a / b : ℕ) : ℝ) - (a : ℝ) / (b : ℝ)| ≤ 1 := by
  rw [abs_le]
  exact ⟨by linarith [natDiv_real_gt a hb], by linarith [natDiv_le_real_div a b hb]⟩

/-- Scaled truncation error of natural division is at most `1 / S`. -/
theorem abs_natDiv_scale_le {a b : ℕ} (hb : 0 < b) {S : ℝ} (hS : 0 < S) :
    |((a / b : ℕ) : ℝ) / S - ((a : ℝ) / (b : ℝ)) / S| ≤ 1 / S := by
  rw [← sub_div, abs_div, abs_of_pos hS]
  exact div_le_div_of_nonneg_right (abs_natDiv_sub_real_div_le_one a b hb) hS.le

/-- Derivative-monotonicity helper on `[0, b]`. -/
theorem nonneg_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hf0 : 0 ≤ f 0)
    (hderiv : ∀ x ∈ Set.Icc 0 b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Set.Icc 0 b, 0 ≤ f' x) :
    ∀ x ∈ Set.Icc 0 b, 0 ≤ f x := by
  have hcont : ContinuousOn f (Set.Icc 0 b) := fun x hx ↦
    (hderiv x hx).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ f (interior (Set.Icc 0 b)) := fun x hx ↦
    (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
  have hmono : MonotoneOn f (Set.Icc 0 b) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 b) hcont hdiff fun x hx ↦ by
      rw [(hderiv x (interior_subset hx)).deriv]; exact hf' x (interior_subset hx)
  intro x hx
  exact hf0.trans (hmono ⟨le_rfl, hb⟩ hx hx.1)

/-- Global `1`-Lipschitz bound `|cos a - cos b| ≤ |a - b|`. -/
theorem abs_cos_sub_cos_le (a b : ℝ) : |Real.cos a - Real.cos b| ≤ |a - b| := by
  rw [Real.cos_sub_cos, abs_mul, abs_mul, abs_neg, abs_two]
  have h1 : |Real.sin ((a + b) / 2)| ≤ 1 := Real.abs_sin_le_one _
  have h2 : |Real.sin ((a - b) / 2)| ≤ |(a - b) / 2| := Real.abs_sin_le_abs
  rw [abs_div, abs_two] at h2
  nlinarith [abs_nonneg (a - b), abs_nonneg (Real.sin ((a - b) / 2))]

/-- Global `1`-Lipschitz bound `|sin a - sin b| ≤ |a - b|`. -/
theorem abs_sin_sub_sin_le (a b : ℝ) : |Real.sin a - Real.sin b| ≤ |a - b| := by
  rw [Real.sin_sub_sin, abs_mul, abs_mul, abs_two]
  have h1 : |Real.cos ((a + b) / 2)| ≤ 1 := Real.abs_cos_le_one _
  have h2 : |Real.sin ((a - b) / 2)| ≤ |(a - b) / 2| := Real.abs_sin_le_abs
  rw [abs_div, abs_two] at h2
  nlinarith [abs_nonneg (a - b), abs_nonneg (Real.sin ((a - b) / 2))]

/-- Global `1`-Lipschitz bound `|exp (-a) - exp (-b)| ≤ |a - b|` for `a, b ≥ 0`. -/
theorem abs_exp_neg_sub_exp_neg_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
  have hdiff : ∀ u v : ℝ, 0 ≤ u → u ≤ v → Real.exp (-u) - Real.exp (-v) ≤ v - u := by
    intro u v hu huv
    have h1 : 1 - (v - u) ≤ Real.exp (-(v - u)) := by linarith [Real.add_one_le_exp (-(v - u))]
    have h2 : Real.exp (-v) = Real.exp (-u) * Real.exp (-(v - u)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h2]
    have heu : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    nlinarith [Real.exp_pos (-u)]
  rcases le_total a b with hab | hba
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))),
      abs_of_nonpos (by linarith)]
    linarith [hdiff a b ha hab]
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr (by linarith))),
      abs_of_nonneg (by linarith)]
    linarith [hdiff b a hb hba]

/-- Closure of `[0, S]` under `(a * b) / S`. -/
theorem mulDivScaled_le {S a b : ℕ} (ha : a ≤ S) (hb : b ≤ S) : (a * b) / S ≤ S :=
  Nat.div_le_of_le_mul (Nat.mul_le_mul ha hb)

/-- Scale-parameterized `ℕ` fixed-point multiplication error bound for `(a * b) / S`. -/
theorem mulDivScaled_err {S : ℕ} (hS : 0 < S) {a b : ℕ} {x y ea eb : ℝ}
    (ha : |(a : ℝ) / (S : ℝ) - x| ≤ ea / (S : ℝ))
    (hb : |(b : ℝ) / (S : ℝ) - y| ≤ eb / (S : ℝ))
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hb1 : (b : ℝ) / (S : ℝ) ≤ 1) :
    |(((a * b) / S : ℕ) : ℝ) / (S : ℝ) - x * y| ≤ (ea + eb + 1) / (S : ℝ) := by
  have hS_pos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  have hb0 : (0 : ℝ) ≤ (b : ℝ) / (S : ℝ) := div_nonneg (Nat.cast_nonneg _) hS_pos.le
  have hdiv := abs_natDiv_scale_le (a := a * b) (b := S) hS hS_pos
  have hdiv' : |(((a * b) / S : ℕ) : ℝ) / (S : ℝ) -
      ((a : ℝ) / (S : ℝ)) * ((b : ℝ) / (S : ℝ))| ≤ 1 / (S : ℝ) := by
    have hrew : ((a * b : ℕ) : ℝ) / (S : ℝ) / (S : ℝ) =
        ((a : ℝ) / (S : ℝ)) * ((b : ℝ) / (S : ℝ)) := by push_cast; ring
    rwa [hrew] at hdiv
  have ha0 : 0 ≤ ea / (S : ℝ) := (abs_nonneg _).trans ha
  have hA : |((a : ℝ) / (S : ℝ) - x) * ((b : ℝ) / (S : ℝ))| ≤ ea / (S : ℝ) := by
    rw [abs_mul, abs_of_nonneg hb0]
    calc |(a : ℝ) / (S : ℝ) - x| * ((b : ℝ) / (S : ℝ))
        ≤ (ea / (S : ℝ)) * 1 := mul_le_mul ha hb1 hb0 ha0
      _ = ea / (S : ℝ) := mul_one _
  have hB : |x * ((b : ℝ) / (S : ℝ) - y)| ≤ eb / (S : ℝ) := by
    rw [abs_mul, abs_of_nonneg hx0]
    calc x * |(b : ℝ) / (S : ℝ) - y| ≤ 1 * (eb / (S : ℝ)) :=
          mul_le_mul hx1 hb (abs_nonneg _) zero_le_one
      _ = eb / (S : ℝ) := one_mul _
  have hsp : (((a * b) / S : ℕ) : ℝ) / (S : ℝ) - x * y =
      ((((a * b) / S : ℕ) : ℝ) / (S : ℝ) - ((a : ℝ) / (S : ℝ)) * ((b : ℝ) / (S : ℝ))) +
      (((a : ℝ) / (S : ℝ) - x) * ((b : ℝ) / (S : ℝ)) + x * ((b : ℝ) / (S : ℝ) - y)) := by
    ring
  rw [hsp]
  have ht1 := abs_add_le
    ((((a * b) / S : ℕ) : ℝ) / (S : ℝ) - ((a : ℝ) / (S : ℝ)) * ((b : ℝ) / (S : ℝ)))
    (((a : ℝ) / (S : ℝ) - x) * ((b : ℝ) / (S : ℝ)) + x * ((b : ℝ) / (S : ℝ) - y))
  have ht2 := abs_add_le
    (((a : ℝ) / (S : ℝ) - x) * ((b : ℝ) / (S : ℝ))) (x * ((b : ℝ) / (S : ℝ) - y))
  have hsum : (1 : ℝ) / (S : ℝ) + ea / (S : ℝ) + eb / (S : ℝ) = (ea + eb + 1) / (S : ℝ) := by
    ring
  linarith

/-- Scale-parameterized fixed-point division by a positive constant `k`. -/
theorem divConstScaled_err {S : ℕ} (hS : 0 < S) {a k : ℕ} {v ev : ℝ} (hk : 0 < k)
    (ha : |(a : ℝ) / (S : ℝ) - v| ≤ ev / (S : ℝ)) :
    |((a / k : ℕ) : ℝ) / (S : ℝ) - v / (k : ℝ)| ≤ (ev / (k : ℝ) + 1) / (S : ℝ) := by
  have hS_pos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have h1 := abs_natDiv_scale_le (a := a) hk hS_pos
  have h1' : |((a / k : ℕ) : ℝ) / (S : ℝ) - ((a : ℝ) / (S : ℝ)) / (k : ℝ)| ≤ 1 / (S : ℝ) := by
    have hrew : ((a : ℝ) / (k : ℝ)) / (S : ℝ) = ((a : ℝ) / (S : ℝ)) / (k : ℝ) := by ring
    rwa [hrew] at h1
  have h2 : |((a : ℝ) / (S : ℝ)) / (k : ℝ) - v / (k : ℝ)| ≤ (ev / (k : ℝ)) / (S : ℝ) := by
    rw [← sub_div, abs_div, abs_of_pos hk_pos]
    exact (div_le_div_of_nonneg_right ha hk_pos.le).trans_eq (by ring)
  have hsp : ((a / k : ℕ) : ℝ) / (S : ℝ) - v / (k : ℝ) =
      (((a / k : ℕ) : ℝ) / (S : ℝ) - ((a : ℝ) / (S : ℝ)) / (k : ℝ)) +
      (((a : ℝ) / (S : ℝ)) / (k : ℝ) - v / (k : ℝ)) := by ring
  rw [hsp]
  have hsum : (1 : ℝ) / (S : ℝ) + (ev / (k : ℝ)) / (S : ℝ) =
      (ev / (k : ℝ) + 1) / (S : ℝ) := by ring
  linarith [abs_add_le (((a / k : ℕ) : ℝ) / (S : ℝ) - ((a : ℝ) / (S : ℝ)) / (k : ℝ))
    (((a : ℝ) / (S : ℝ)) / (k : ℝ) - v / (k : ℝ))]

/-- Shared fixed-point Horner step `S - ((y * t) / S) / d` error bound. -/
theorem hornerNegStep_err {S : ℕ} (hS : 0 < S) {y t d : ℕ} {Y T eY E : ℝ}
    (hd : 0 < d) (hy : y ≤ S) (ht : t ≤ S) (hY0 : 0 ≤ Y) (hY1 : Y ≤ 1)
    (heY : |(y : ℝ) / (S : ℝ) - Y| ≤ eY / (S : ℝ))
    (heT : |(t : ℝ) / (S : ℝ) - T| ≤ E) :
    S - ((y * t) / S) / d ≤ S ∧
    |((S - ((y * t) / S) / d : ℕ) : ℝ) / (S : ℝ) - (1 - Y * T / (d : ℝ))| ≤
      (E + (eY + 1) / (S : ℝ)) / (d : ℝ) + 1 / (S : ℝ) := by
  have hS_pos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  have hdiv_le : ((y * t) / S) / d ≤ S := (Nat.div_le_self _ _).trans (mulDivScaled_le hy ht)
  refine ⟨Nat.sub_le _ _, ?_⟩
  have ht_le1 : (t : ℝ) / (S : ℝ) ≤ 1 := (div_le_one hS_pos).mpr (by exact_mod_cast ht)
  have heT' : |(t : ℝ) / (S : ℝ) - T| ≤ (E * (S : ℝ)) / (S : ℝ) := by
    rwa [mul_div_cancel_right₀ _ hS_pos.ne']
  have hm := mulDivScaled_err hS heY heT' hY0 hY1 ht_le1
  have hdiv := divConstScaled_err hS (a := (y * t) / S) (v := Y * T)
    (ev := eY + E * (S : ℝ) + 1) hd hm
  have hu_eq : ((S - ((y * t) / S) / d : ℕ) : ℝ) / (S : ℝ) =
      1 - ((((y * t) / S) / d : ℕ) : ℝ) / (S : ℝ) := by
    rw [Nat.cast_sub hdiv_le, sub_div, div_self hS_pos.ne']
  rw [hu_eq, show (1 - ((((y * t) / S) / d : ℕ) : ℝ) / (S : ℝ)) - (1 - Y * T / (d : ℝ)) =
      -(((((y * t) / S) / d : ℕ) : ℝ) / (S : ℝ) - Y * T / (d : ℝ)) by ring, abs_neg]
  have hbd : ((eY + E * (S : ℝ) + 1) / (d : ℝ) + 1) / (S : ℝ) =
      (E + (eY + 1) / (S : ℝ)) / (d : ℝ) + 1 / (S : ℝ) := by
    field_simp [hS_pos.ne']; ring
  exact hdiv.trans_eq hbd

/-! ### Shared Taylor and `atanh` Analytic Bounds -/

private lemma hd_pow_div (n : ℕ) (c t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ u ^ (n + 1) / c) (((n + 1 : ℕ) : ℝ) * t ^ n / c) t := by
  simpa [Nat.add_sub_cancel] using (hasDerivAt_pow (n + 1) t).div_const c

/-- Alternating Maclaurin polynomial bounds for `cos` and `sin` on `[0, 1]`. -/
theorem cos_sin_taylor_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x ∧
      Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320) ∧
    (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800 ≤ Real.cos x) ∧
    (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 ≤ Real.sin x ∧
      Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880) := by
  have b1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ t - Real.sin t :=
    nonneg_of_hasDerivAt_nonneg zero_le_one (by norm_num)
      (fun t _ ↦ (hasDerivAt_id t).fun_sub (Real.hasDerivAt_sin t))
      (fun t _ ↦ by linarith [Real.cos_le_one t])
  have b2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ Real.cos t - (1 - t ^ 2 / 2) :=
    nonneg_of_hasDerivAt_nonneg zero_le_one (by norm_num) (fun t _ ↦ by
      convert (Real.hasDerivAt_cos t).fun_sub ((hasDerivAt_const t (1 : ℝ)).fun_sub
        (hd_pow_div 1 2 t)) using 1) (fun t ht ↦ by linarith [b1 t ht])
  have b3 : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ Real.sin t - (t - t ^ 3 / 6) :=
    nonneg_of_hasDerivAt_nonneg zero_le_one (by norm_num) (fun t _ ↦ by
      convert (Real.hasDerivAt_sin t).fun_sub ((hasDerivAt_id t).fun_sub
        (hd_pow_div 2 6 t)) using 1; norm_num) (fun t ht ↦ by linarith [b2 t ht])
  have b4 : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t :=
    nonneg_of_hasDerivAt_nonneg zero_le_one (by norm_num) (fun t _ ↦ by
      convert (((hasDerivAt_const t (1 : ℝ)).fun_sub (hd_pow_div 1 2 t)).fun_add
        (hd_pow_div 3 24 t)).fun_sub (Real.hasDerivAt_cos t) using 1)
      (fun t ht ↦ by linarith [b3 t ht])
  have b5 : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t :=
    nonneg_of_hasDerivAt_nonneg zero_le_one (by norm_num) (fun t _ ↦ by
      convert (((hasDerivAt_id t).fun_sub (hd_pow_div 2 6 t)).fun_add
        (hd_pow_div 4 120 t)).fun_sub (Real.hasDerivAt_sin t) using 1; norm_num)
      (fun t ht ↦ by linarith [b4 t ht])
  have b6 : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      0 ≤ Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720) :=
    nonneg_of_hasDerivAt_nonneg zero_le_one (by norm_num) (fun t _ ↦ by
      convert (Real.hasDerivAt_cos t).fun_sub ((((hasDerivAt_const t (1 : ℝ)).fun_sub
        (hd_pow_div 1 2 t)).fun_add (hd_pow_div 3 24 t)).fun_sub
        (hd_pow_div 5 720 t)) using 1) (fun t ht ↦ by linarith [b5 t ht])
  have b7 : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      0 ≤ Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040) :=
    nonneg_of_hasDerivAt_nonneg zero_le_one (by norm_num) (fun t _ ↦ by
      convert (Real.hasDerivAt_sin t).fun_sub ((((hasDerivAt_id t).fun_sub
        (hd_pow_div 2 6 t)).fun_add (hd_pow_div 4 120 t)).fun_sub
        (hd_pow_div 6 5040 t)) using 1; norm_num) (fun t ht ↦ by linarith [b6 t ht])
  have b8 : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      0 ≤ (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320) - Real.cos t :=
    nonneg_of_hasDerivAt_nonneg zero_le_one (by norm_num) (fun t _ ↦ by
      convert (((((hasDerivAt_const t (1 : ℝ)).fun_sub (hd_pow_div 1 2 t)).fun_add
        (hd_pow_div 3 24 t)).fun_sub (hd_pow_div 5 720 t)).fun_add
        (hd_pow_div 7 40320 t)).fun_sub (Real.hasDerivAt_cos t) using 1)
      (fun t ht ↦ by linarith [b7 t ht])
  have b9 : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      0 ≤ (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880) - Real.sin t :=
    nonneg_of_hasDerivAt_nonneg zero_le_one (by norm_num) (fun t _ ↦ by
      convert (((((hasDerivAt_id t).fun_sub (hd_pow_div 2 6 t)).fun_add
        (hd_pow_div 4 120 t)).fun_sub (hd_pow_div 6 5040 t)).fun_add
        (hd_pow_div 8 362880 t)).fun_sub (Real.hasDerivAt_sin t) using 1; norm_num)
      (fun t ht ↦ by linarith [b8 t ht])
  have b10 : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      0 ≤ Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 -
        t ^ 10 / 3628800) :=
    nonneg_of_hasDerivAt_nonneg zero_le_one (by norm_num) (fun t _ ↦ by
      convert (Real.hasDerivAt_cos t).fun_sub ((((((hasDerivAt_const t (1 : ℝ)).fun_sub
        (hd_pow_div 1 2 t)).fun_add (hd_pow_div 3 24 t)).fun_sub
        (hd_pow_div 5 720 t)).fun_add (hd_pow_div 7 40320 t)).fun_sub
        (hd_pow_div 9 3628800 t)) using 1) (fun t ht ↦ by linarith [b9 t ht])
  exact ⟨⟨by linarith [b6 x ⟨hx0, hx1⟩], by linarith [b8 x ⟨hx0, hx1⟩]⟩,
    by linarith [b10 x ⟨hx0, hx1⟩],
    ⟨by linarith [b7 x ⟨hx0, hx1⟩], by linarith [b9 x ⟨hx0, hx1⟩]⟩⟩

/-- Alternating degree-10 Maclaurin polynomial bounds for `exp (-x)` on `[0, 1]`. -/
theorem exp_neg_taylor_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ (1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120 +
        x ^ 6 / 720 - x ^ 7 / 5040 + x ^ 8 / 40320 - x ^ 9 / 362880 + x ^ 10 / 3628800) -
        Real.exp (-x) ∧
      (1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120 +
        x ^ 6 / 720 - x ^ 7 / 5040 + x ^ 8 / 40320 - x ^ 9 / 362880 + x ^ 10 / 3628800) -
        Real.exp (-x) ≤ x ^ 11 / 39916800 := by
  set P10 : ℝ → ℝ := fun t ↦ 1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24 - t ^ 5 / 120 +
    t ^ 6 / 720 - t ^ 7 / 5040 + t ^ 8 / 40320 - t ^ 9 / 362880 + t ^ 10 / 3628800
  have hP10_d : ∀ t : ℝ, HasDerivAt P10
      (-1 + t - t ^ 2 / 2 + t ^ 3 / 6 - t ^ 4 / 24 + t ^ 5 / 120 -
        t ^ 6 / 720 + t ^ 7 / 5040 - t ^ 8 / 40320 + t ^ 9 / 362880) t := by
    intro t
    have d1 : HasDerivAt (fun u : ℝ ↦ u) 1 t := hasDerivAt_id t
    have h := ((((((((((hasDerivAt_const t (1 : ℝ)).fun_sub d1).fun_add
      (hd_pow_div 1 2 t)).fun_sub (hd_pow_div 2 6 t)).fun_add (hd_pow_div 3 24 t)).fun_sub
      (hd_pow_div 4 120 t)).fun_add (hd_pow_div 5 720 t)).fun_sub
      (hd_pow_div 6 5040 t)).fun_add (hd_pow_div 7 40320 t)).fun_sub
      (hd_pow_div 8 362880 t)).fun_add (hd_pow_div 9 3628800 t)
    dsimp only [P10]
    convert h using 1; norm_num; ring
  have hlo_e : 0 ≤ Real.exp x * P10 x - 1 := by
    refine nonneg_of_hasDerivAt_nonneg (f := fun t ↦ Real.exp t * P10 t - 1)
      (f' := fun t ↦ Real.exp t * (t ^ 10 / 3628800))
      zero_le_one (by norm_num [P10]) (fun t _ ↦ ?_) (fun t ht ↦ ?_) x ⟨hx0, hx1⟩
    · convert ((Real.hasDerivAt_exp t).fun_mul (hP10_d t)).fun_sub (hasDerivAt_const t 1) using 1
      simp only [P10]; ring
    · have ht0 : 0 ≤ t := ht.1; positivity
  have hhi_e : 0 ≤ 1 - Real.exp x * (P10 x - x ^ 11 / 39916800) := by
    refine nonneg_of_hasDerivAt_nonneg
      (f := fun t ↦ 1 - Real.exp t * (P10 t - t ^ 11 / 39916800))
      (f' := fun t ↦ Real.exp t * (t ^ 11 / 39916800))
      zero_le_one (by norm_num [P10]) (fun t _ ↦ ?_) (fun t ht ↦ ?_) x ⟨hx0, hx1⟩
    · have d11 : HasDerivAt (fun u : ℝ ↦ u ^ 11 / 39916800) (t ^ 10 / 3628800) t := by
        convert hd_pow_div 10 39916800 t using 1; norm_num; ring
      have h := (hasDerivAt_const t (1 : ℝ)).fun_sub
        ((Real.hasDerivAt_exp t).fun_mul ((hP10_d t).fun_sub d11))
      convert h using 1; simp only [P10]; ring
    · have ht0 : 0 ≤ t := ht.1; positivity
  have hmul_lo : Real.exp (-x) ≤ P10 x := by
    have h1 := mul_le_mul_of_nonneg_left hlo_e (Real.exp_pos (-x)).le
    rw [mul_zero, mul_sub, mul_one, ← mul_assoc, ← Real.exp_add, neg_add_cancel,
      Real.exp_zero, one_mul] at h1
    linarith
  have hmul_hi : P10 x - x ^ 11 / 39916800 ≤ Real.exp (-x) := by
    have h1 := mul_le_mul_of_nonneg_left hhi_e (Real.exp_pos (-x)).le
    rw [mul_zero, mul_sub, mul_one, ← mul_assoc, ← Real.exp_add, neg_add_cancel,
      Real.exp_zero, one_mul] at h1
    linarith
  dsimp only [P10] at hmul_lo hmul_hi
  exact ⟨by linarith, by linarith⟩

private lemma sum_log_odd_diff (u : ℝ) : ∀ m : ℕ,
    (∑ i ∈ Finset.range (2 * m), u ^ (i + 1) / (i + 1 : ℝ)) -
      (∑ i ∈ Finset.range (2 * m), (-u) ^ (i + 1) / (i + 1 : ℝ)) =
    2 * ∑ k ∈ Finset.range m, u ^ (2 * k + 1) / (2 * k + 1 : ℝ) := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 2 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    have hev : (-u) ^ (2 * m + 1 + 1) = u ^ (2 * m + 1 + 1) := by
      rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, pow_mul, pow_mul, neg_sq]
    have hodd : (-u) ^ (2 * m + 1) = -(u ^ (2 * m + 1)) := by
      rw [pow_succ, pow_mul, neg_sq, ← pow_mul]; ring
    rw [hev, hodd, neg_div]
    push_cast; linarith [ih]

/-- Truncation error bound for the odd `2 * atanh(u) = log((1 + u)/(1 - u))` series. -/
theorem abs_log_one_add_div_one_sub_sub_sum_le {u : ℝ} (hu : |u| < 1) (m : ℕ) :
    |Real.log ((1 + u) / (1 - u)) -
        2 * ∑ k ∈ Finset.range m, u ^ (2 * k + 1) / (2 * k + 1 : ℝ)| ≤
      2 * |u| ^ (2 * m + 1) / (1 - |u|) := by
  have h1p : 0 < 1 + u := by linarith [(abs_lt.mp hu).1]
  have h1m : 0 < 1 - u := by linarith [(abs_lt.mp hu).2]
  have hpos := Real.abs_log_sub_add_sum_range_le hu (2 * m)
  have hneg := Real.abs_log_sub_add_sum_range_le (x := -u) (by simpa using hu) (2 * m)
  rw [sub_neg_eq_add, abs_neg] at hneg
  rw [Real.log_div h1p.ne' h1m.ne']
  have hident : (Real.log (1 + u) - Real.log (1 - u)) -
        2 * ∑ k ∈ Finset.range m, u ^ (2 * k + 1) / (2 * k + 1 : ℝ) =
      ((∑ i ∈ Finset.range (2 * m), (-u) ^ (i + 1) / (i + 1 : ℝ)) + Real.log (1 + u)) -
      ((∑ i ∈ Finset.range (2 * m), u ^ (i + 1) / (i + 1 : ℝ)) + Real.log (1 - u)) := by
    linarith [sum_log_odd_diff u m]
  rw [hident]
  calc _ ≤ |(∑ i ∈ Finset.range (2 * m), (-u) ^ (i + 1) / (i + 1 : ℝ)) + Real.log (1 + u)| +
           |(∑ i ∈ Finset.range (2 * m), u ^ (i + 1) / (i + 1 : ℝ)) + Real.log (1 - u)| :=
        abs_sub _ _
    _ ≤ |u| ^ (2 * m + 1) / (1 - |u|) + |u| ^ (2 * m + 1) / (1 - |u|) := add_le_add hneg hpos
    _ = 2 * |u| ^ (2 * m + 1) / (1 - |u|) := by ring

/-- Seven-term series remainder bounds for `2 * atanh(u) = log((1 + u)/(1 - u))` on `[0, 1/7]`. -/
theorem atanh_series_bounds_seven {u : ℝ} (hu0 : 0 ≤ u) (hu7 : u ≤ 1 / 7) :
    0 ≤ Real.log ((1 + u) / (1 - u)) -
        2 * (u + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / 7 +
          u ^ 9 / 9 + u ^ 11 / 11 + u ^ 13 / 13) ∧
      Real.log ((1 + u) / (1 - u)) -
        2 * (u + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / 7 +
          u ^ 9 / 9 + u ^ 11 / 11 + u ^ 13 / 13) ≤ (49 / 360) * u ^ 15 := by
  set g : ℝ → ℝ := fun x ↦ Real.log (1 + x) - Real.log (1 - x) -
    2 * (x + x ^ 3 / 3 + x ^ 5 / 5 + x ^ 7 / 7 + x ^ 9 / 9 + x ^ 11 / 11 + x ^ 13 / 13)
  have hg_eq : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 7), g x = Real.log ((1 + x) / (1 - x)) -
      2 * (x + x ^ 3 / 3 + x ^ 5 / 5 + x ^ 7 / 7 + x ^ 9 / 9 + x ^ 11 / 11 + x ^ 13 / 13) :=
    fun x hx ↦ by simp only [g]; rw [Real.log_div (by linarith [hx.1]) (by linarith [hx.2])]
  have hg_deriv : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 7), HasDerivAt g (2 * x ^ 14 / (1 - x ^ 2)) x := by
    intro x hx
    dsimp only [g]
    have h1p : (1 + x : ℝ) ≠ 0 := by linarith [hx.1]
    have h1m : (1 - x : ℝ) ≠ 0 := by linarith [hx.2]
    have hlog1 : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) (1 / (1 + x)) x := by
      simpa using ((hasDerivAt_id x).const_add 1).log h1p
    have hlog2 : HasDerivAt (fun t : ℝ ↦ Real.log (1 - t)) (-1 / (1 - x)) x := by
      simpa using ((hasDerivAt_id x).const_sub 1).log h1m
    have d1 : HasDerivAt (fun t : ℝ ↦ t) 1 x := hasDerivAt_id x
    have hpoly := ((((((d1.fun_add (hd_pow_div 2 3 x)).fun_add
      (hd_pow_div 4 5 x)).fun_add (hd_pow_div 6 7 x)).fun_add (hd_pow_div 8 9 x)).fun_add
      (hd_pow_div 10 11 x)).fun_add (hd_pow_div 12 13 x)).const_mul 2
    convert (hlog1.fun_sub hlog2).fun_sub hpoly using 1
    have h1m2 : 1 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
    field_simp [h1p, h1m, h1m2]; norm_num; ring
  have hlo : 0 ≤ g u := nonneg_of_hasDerivAt_nonneg (by norm_num) (by norm_num [g]) hg_deriv
    (fun x hx ↦ div_nonneg (by positivity) (by nlinarith [hx.1, hx.2])) u ⟨hu0, hu7⟩
  have hhi_fn : 0 ≤ (49 / 360) * u ^ 15 - g u := by
    refine nonneg_of_hasDerivAt_nonneg (f := fun t ↦ (49 / 360 : ℝ) * t ^ 15 - g t)
      (f' := fun t ↦ (49 / 24 : ℝ) * t ^ 14 - 2 * t ^ 14 / (1 - t ^ 2))
      (by norm_num) (by norm_num [g]) (fun x hx ↦ ?_) (fun x hx ↦ ?_) u ⟨hu0, hu7⟩
    · have hp15 : HasDerivAt (fun t : ℝ ↦ (49 / 360 : ℝ) * t ^ 15) ((49 / 24 : ℝ) * x ^ 14) x := by
        convert (hasDerivAt_pow 15 x).const_mul (49 / 360 : ℝ) using 1; ring
      exact hp15.fun_sub (hg_deriv x hx)
    · have h1m2 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      have hnum : 0 ≤ 1 - 49 * x ^ 2 := by nlinarith [hx.1, hx.2]
      have heq : (49 / 24 : ℝ) * x ^ 14 - 2 * x ^ 14 / (1 - x ^ 2) =
          x ^ 14 * (1 - 49 * x ^ 2) / (24 * (1 - x ^ 2)) := by
        field_simp [h1m2.ne']; ring
      rw [heq]; positivity
  have hgu := hg_eq u ⟨hu0, hu7⟩
  constructor <;> linarith

/-! ### Shared Pure-`ℕ` Small-Angle Horner Evaluators -/

/-- Pure-`ℕ` Horner approximation to `S * cos (x / S)` on `[0, π / 4]`. -/
@[expose] def cosHornerNat (S x : ℕ) : ℕ :=
  let y := (x * x) / S
  let t4 := S - y / 56
  let t3 := S - ((y * t4) / S) / 30
  let t2 := S - ((y * t3) / S) / 12
  S - ((y * t2) / S) / 2

/-- Pure-`ℕ` Horner approximation to `S * sin (x / S)` on `[0, π / 4]`. -/
@[expose] def sinHornerNat (S x : ℕ) : ℕ :=
  let y := (x * x) / S
  let u4 := S - y / 72
  let u3 := S - ((y * u4) / S) / 42
  let u2 := S - ((y * u3) / S) / 20
  let u1 := S - ((y * u2) / S) / 6
  (x * u1) / S

/-- Upper bound `cosHornerNat S x ≤ S`. -/
theorem cosHornerNat_le (S x : ℕ) : cosHornerNat S x ≤ S := Nat.sub_le _ _

/-- Upper bound `sinHornerNat S x ≤ S` for `x ≤ S`. -/
theorem sinHornerNat_le {S x : ℕ} (hx : x ≤ S) : sinHornerNat S x ≤ S :=
  mulDivScaled_le hx (Nat.sub_le _ _)

private lemma baseHornerNeg_err {S : ℕ} (hS : 0 < S) {y d : ℕ} {Y : ℝ} (hd : 0 < d)
    (hy : y ≤ S) (heY : |(y : ℝ) / (S : ℝ) - Y| ≤ 1 / (S : ℝ)) :
    S - y / d ≤ S ∧
    |((S - y / d : ℕ) : ℝ) / (S : ℝ) - (1 - Y / (d : ℝ))| ≤ 2 / (S : ℝ) := by
  have hS_pos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdiv_le : y / d ≤ S := (Nat.div_le_self _ _).trans hy
  refine ⟨Nat.sub_le _ _, ?_⟩
  have hdiv := divConstScaled_err hS (a := y) (v := Y) (ev := 1) hd heY
  have hu_eq : ((S - y / d : ℕ) : ℝ) / (S : ℝ) = 1 - ((y / d : ℕ) : ℝ) / (S : ℝ) := by
    rw [Nat.cast_sub hdiv_le, sub_div, div_self hS_pos.ne']
  rw [hu_eq, show (1 - ((y / d : ℕ) : ℝ) / (S : ℝ)) - (1 - Y / (d : ℝ)) =
      -(((y / d : ℕ) : ℝ) / (S : ℝ) - Y / (d : ℝ)) by ring, abs_neg]
  exact hdiv.trans (div_le_div_of_nonneg_right
    (by linarith [div_le_one_of_le₀ hd_ge1 (by positivity)]) hS_pos.le)

/-- Soundness of `cosHornerNat 1000000000` for `x ≤ 785398164`. -/
theorem cosHornerNat_sound {x : ℕ} (hx : x ≤ 785398164) :
    |((cosHornerNat 1000000000 x : ℕ) : ℝ) / 1000000000 - Real.cos ((x : ℝ) / 1000000000)| ≤
      35 / 1000000000 := by
  set S : ℕ := 1000000000
  have hS : 0 < S := by norm_num [S]
  have hS_pos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  set r : ℝ := (x : ℝ) / (S : ℝ)
  have hr0 : 0 ≤ r := by positivity
  have hr_le : r ≤ 785398164 / 1000000000 := by
    have hxR : (x : ℝ) ≤ 785398164 := by exact_mod_cast hx
    rw [div_le_iff₀ hS_pos]; norm_num [S] at *; linarith
  have hr1 : r ≤ 1 := by linarith
  have hx_le : x ≤ S := hx.trans (by norm_num [S])
  set y : ℕ := (x * x) / S
  have hy_le : y ≤ S := mulDivScaled_le hx_le hx_le
  have heY : |(y : ℝ) / (S : ℝ) - r ^ 2| ≤ 1 / (S : ℝ) := by
    have h1 := abs_natDiv_scale_le (a := x * x) (b := S) hS hS_pos
    have hrew : ((x * x : ℕ) : ℝ) / (S : ℝ) / (S : ℝ) = r ^ 2 := by dsimp [r]; push_cast; ring
    rwa [hrew] at h1
  have hY0 : 0 ≤ r ^ 2 := sq_nonneg r
  have hY1 : r ^ 2 ≤ 1 := by nlinarith
  set T4 := 1 - r ^ 2 / 56; set T3 := 1 - r ^ 2 * T4 / 30
  set T2 := 1 - r ^ 2 * T3 / 12; set T1 := 1 - r ^ 2 * T2 / 2
  have h4 := baseHornerNeg_err hS (by omega : 0 < 56) hy_le heY (Y := r ^ 2)
  have h3 := hornerNegStep_err hS (by omega : 0 < 30) hy_le h4.1 hY0 hY1 heY h4.2 (T := T4)
  have h2 := hornerNegStep_err hS (by omega : 0 < 12) hy_le h3.1 hY0 hY1 heY h3.2 (T := T3)
  have h1 := hornerNegStep_err hS (by omega : 0 < 2) hy_le h2.1 hY0 hY1 heY h2.2 (T := T2)
  have hpoly : T1 = 1 - r ^ 2 / 2 + r ^ 4 / 24 - r ^ 6 / 720 + r ^ 8 / 40320 := by
    dsimp [T1, T2, T3, T4]; ring
  have hhor : |((cosHornerNat S x : ℕ) : ℝ) / (S : ℝ) -
      (1 - r ^ 2 / 2 + r ^ 4 / 24 - r ^ 6 / 720 + r ^ 8 / 40320)| ≤ 7 / (S : ℝ) := by
    rw [← hpoly]; exact h1.2.trans (by norm_num [S])
  have htay := cos_sin_taylor_bounds hr0 hr1
  have hrem : r ^ 10 / 3628800 ≤ 28 / (S : ℝ) := by
    have hp : r ^ 10 ≤ (785398164 / 1000000000 : ℝ) ^ 10 := pow_le_pow_left₀ hr0 hr_le 10
    have hn : (785398164 / 1000000000 : ℝ) ^ 10 / 3628800 ≤ 28 / (S : ℝ) := by norm_num [S]
    linarith
  have hcos_tay : |(1 - r ^ 2 / 2 + r ^ 4 / 24 - r ^ 6 / 720 + r ^ 8 / 40320) - Real.cos r| ≤
      28 / (S : ℝ) := by
    rw [abs_le]; constructor <;> linarith [htay.1.2, htay.2.1]
  have htri := abs_sub_le (((cosHornerNat S x : ℕ) : ℝ) / (S : ℝ))
    (1 - r ^ 2 / 2 + r ^ 4 / 24 - r ^ 6 / 720 + r ^ 8 / 40320) (Real.cos r)
  change |((cosHornerNat S x : ℕ) : ℝ) / (S : ℝ) - Real.cos r| ≤ 35 / (S : ℝ)
  linarith

/-- Soundness of `sinHornerNat 1000000000` for `x ≤ 785398164`. -/
theorem sinHornerNat_sound {x : ℕ} (hx : x ≤ 785398164) :
    |((sinHornerNat 1000000000 x : ℕ) : ℝ) / 1000000000 - Real.sin ((x : ℝ) / 1000000000)| ≤
      35 / 1000000000 := by
  set S : ℕ := 1000000000
  have hS : 0 < S := by norm_num [S]
  have hS_pos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  set r : ℝ := (x : ℝ) / (S : ℝ)
  have hr0 : 0 ≤ r := by positivity
  have hr_le : r ≤ 785398164 / 1000000000 := by
    have hxR : (x : ℝ) ≤ 785398164 := by exact_mod_cast hx
    rw [div_le_iff₀ hS_pos]; norm_num [S] at *; linarith
  have hr1 : r ≤ 1 := by linarith
  have hx_le : x ≤ S := hx.trans (by norm_num [S])
  set y : ℕ := (x * x) / S
  have hy_le : y ≤ S := mulDivScaled_le hx_le hx_le
  have heY : |(y : ℝ) / (S : ℝ) - r ^ 2| ≤ 1 / (S : ℝ) := by
    have h1 := abs_natDiv_scale_le (a := x * x) (b := S) hS hS_pos
    have hrew : ((x * x : ℕ) : ℝ) / (S : ℝ) / (S : ℝ) = r ^ 2 := by dsimp [r]; push_cast; ring
    rwa [hrew] at h1
  have hY0 : 0 ≤ r ^ 2 := sq_nonneg r
  have hY1 : r ^ 2 ≤ 1 := by nlinarith
  set U4 := 1 - r ^ 2 / 72; set U3 := 1 - r ^ 2 * U4 / 42
  set U2 := 1 - r ^ 2 * U3 / 20; set U1 := 1 - r ^ 2 * U2 / 6
  have h4 := baseHornerNeg_err hS (by omega : 0 < 72) hy_le heY (Y := r ^ 2)
  have h3 := hornerNegStep_err hS (by omega : 0 < 42) hy_le h4.1 hY0 hY1 heY h4.2 (T := U4)
  have h2 := hornerNegStep_err hS (by omega : 0 < 20) hy_le h3.1 hY0 hY1 heY h3.2 (T := U3)
  have h1 := hornerNegStep_err hS (by omega : 0 < 6) hy_le h2.1 hY0 hY1 heY h2.2 (T := U2)
  set u4 := S - y / 72
  set u1 := S - ((y * (S - ((y * (S - ((y * u4) / S) / 42)) / S) / 20)) / S) / 6
  have hu1_err : |(u1 : ℝ) / (S : ℝ) - U1| ≤ 5 / (S : ℝ) := h1.2.trans (by norm_num [S])
  have hx_err : |(x : ℝ) / (S : ℝ) - r| ≤ 0 / (S : ℝ) := by simp [r]
  have hmul := mulDivScaled_err hS hx_err hu1_err hr0 hr1
    ((div_le_one hS_pos).mpr (by exact_mod_cast h1.1))
  have hpoly : r * U1 = r - r ^ 3 / 6 + r ^ 5 / 120 - r ^ 7 / 5040 + r ^ 9 / 362880 := by
    dsimp [U1, U2, U3, U4]; ring
  have hhor : |((sinHornerNat S x : ℕ) : ℝ) / (S : ℝ) -
      (r - r ^ 3 / 6 + r ^ 5 / 120 - r ^ 7 / 5040 + r ^ 9 / 362880)| ≤ 6 / (S : ℝ) := by
    rw [← hpoly]; exact hmul.trans (by norm_num [S])
  have hnorm_rI : ‖(r : ℂ) * Complex.I‖ = r := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0]
  have hcb := Complex.exp_bound (x := (r : ℂ) * Complex.I) (by rw [hnorm_rI]; exact hr1)
    (n := 10) (by omega)
  have htay_le : ‖Complex.exp ((r : ℂ) * Complex.I) -
      ∑ m ∈ Finset.range 10, ((r : ℂ) * Complex.I) ^ m / (m.factorial : ℂ)‖ ≤ 28 / (S : ℝ) := by
    calc ‖Complex.exp ((r : ℂ) * Complex.I) -
            ∑ m ∈ Finset.range 10, ((r : ℂ) * Complex.I) ^ m / (m.factorial : ℂ)‖
        ≤ r ^ 10 * (((10 : ℕ).succ : ℝ) * ((Nat.factorial 10 : ℝ) * (10 : ℕ))⁻¹) := by
          simpa [hnorm_rI, abs_of_nonneg hr0] using hcb
      _ ≤ (785398164 / 1000000000 : ℝ) ^ 10 *
            (((10 : ℕ).succ : ℝ) * ((Nat.factorial 10 : ℝ) * (10 : ℕ))⁻¹) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr0 hr_le 10) (by positivity)
      _ ≤ 28 / (S : ℝ) := by norm_num [Nat.factorial, S]
  have hsum_im : (∑ m ∈ Finset.range 10, ((r : ℂ) * Complex.I) ^ m / (m.factorial : ℂ)).im =
      r - r ^ 3 / 6 + r ^ 5 / 120 - r ^ 7 / 5040 + r ^ 9 / 362880 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
      Complex.add_im, Complex.zero_im, mul_pow, pow_succ, pow_zero]
    simp; ring
  have hsin_tay : |(r - r ^ 3 / 6 + r ^ 5 / 120 - r ^ 7 / 5040 + r ^ 9 / 362880) - Real.sin r| ≤
      28 / (S : ℝ) := by
    rw [abs_sub_comm]
    have h := (Complex.abs_im_le_norm _).trans htay_le
    rwa [Complex.sub_im, Complex.exp_ofReal_mul_I_im, hsum_im] at h
  have htri := abs_sub_le (((sinHornerNat S x : ℕ) : ℝ) / (S : ℝ))
    (r - r ^ 3 / 6 + r ^ 5 / 120 - r ^ 7 / 5040 + r ^ 9 / 362880) (Real.sin r)
  change |((sinHornerNat S x : ℕ) : ℝ) / (S : ℝ) - Real.sin r| ≤ 35 / (S : ℝ)
  have h35 : (6 : ℝ) / (S : ℝ) + 28 / (S : ℝ) ≤ 35 / (S : ℝ) := by norm_num [S]
  linarith

end

end PaperLib.NumberTheory.ExplicitPrimeAbundancy

namespace Complex

public section

/-- Fixed-point scaling factor `10^9`. -/
@[expose] def fpS : ℕ := 1000000000

/-- Fixed-point approximation to `e` scaled by `fpS`. -/
@[expose] def fpE : ℕ := 2718281828

/-- Fixed-point approximation to `e⁻¹` scaled by `fpS`. -/
@[expose] def fpEInv : ℕ := 367879441

/-- Fixed-point approximation to `π` scaled by `fpS`. -/
@[expose] def fpPi : ℕ := 3141592654

/-- Fixed-point approximation to `2 π` scaled by `fpS`. -/
@[expose] def fpTwoPi : ℕ := 6283185307

/-- Fixed-point approximation to `π / 2` scaled by `fpS`. -/
@[expose] def fpHalfPi : ℕ := 1570796327

/-- Strict continuation on `ℕ` forcing kernel WHNF evaluation before reuse. -/
@[expose] def strictNat {α : Type} (n : ℕ) (k : ℕ → α) : α :=
  match n with
  | 0 => k 0
  | m + 1 => k (m + 1)

/-- Strict continuation on `ℤ` forcing kernel WHNF evaluation before reuse. -/
@[expose] def strictInt {α : Type} (x : ℤ) (k : ℤ → α) : α :=
  match x with
  | Int.ofNat 0 => k 0
  | Int.ofNat (m + 1) => k (Int.ofNat (m + 1))
  | Int.negSucc 0 => k (-1)
  | Int.negSucc (m + 1) => k (Int.negSucc (m + 1))

/-- Fixed-point multiplication `⌊(a * b) / fpS⌋`. -/
@[expose] def fpMul (a b : ℤ) : ℤ := (a * b) / (fpS : ℤ)

/-- Fixed-point complex multiplication on pairs `(re, im)` scaled by `fpS`. -/
@[expose] def fpCMul (a b : ℤ × ℤ) : ℤ × ℤ :=
  match a, b with
  | (a1, a2), (b1, b2) =>
    strictInt a1 fun x1 => strictInt a2 fun x2 =>
    strictInt b1 fun y1 => strictInt b2 fun y2 =>
    (fpMul x1 y1 - fpMul x2 y2, fpMul x1 y2 + fpMul x2 y1)

/-- Horner accumulator for the exponential Maclaurin polynomial at fixed-point input `u`. -/
@[expose] def expHorner (u : ℤ) : ℕ → ℤ → ℤ
  | 0, acc => acc
  | k + 1, acc => expHorner u k ((fpS : ℤ) + fpMul u acc / ((k + 1 : ℕ) : ℤ))

/-- Fixed-point approximation to `exp (u / fpS)` for `|u| ≤ fpS`. -/
@[expose] def expSmall (u : ℤ) : ℤ :=
  strictInt u fun u' => expHorner u' 12 (fpS : ℤ)

/-- Iterated fixed-point multiplication by `c`, repeated `k` times. -/
@[expose] def fpMulPow (c : ℤ) : ℕ → ℤ → ℤ
  | 0, y => y
  | k + 1, y => fpMulPow c k (fpMul y c)

/-- Fixed-point approximation to `exp (x / fpS)` for `x ≥ 0` via integer-fractional splitting. -/
@[expose] def expPosSplit (x : ℕ) : ℤ :=
  strictNat x fun x' => fpMulPow (fpE : ℤ) (x' / fpS) (expSmall ((x' % fpS : ℕ) : ℤ))

/-- Fixed-point approximation to `exp (-x / fpS)` for `x ≥ 0` via integer-fractional splitting. -/
@[expose] def expNegSplit (x : ℕ) : ℤ :=
  strictNat x fun x' => fpMulPow (fpEInv : ℤ) (x' / fpS) (expSmall (-((x' % fpS : ℕ) : ℤ)))

/-- Fixed-point approximation to `exp (x / fpS)` for signed `x : ℤ`. -/
@[expose] def expSplit (x : ℤ) : ℤ :=
  strictInt x fun x' => if 0 ≤ x' then expPosSplit x'.toNat else expNegSplit (-x').toNat

/-- Fixed-point `(cos (v / fpS), sin (v / fpS))` for small `v ≤ fpHalfPi / 2`. -/
@[expose] def cosSinSmall (v : ℕ) : ℤ × ℤ :=
  strictNat v fun v' =>
  strictNat ((v' * v') / fpS) fun v2 =>
    let v2z : ℤ := (v2 : ℤ)
    let c4 : ℤ := (fpS : ℤ) - ((v2 / 56 : ℕ) : ℤ)
    let c3 : ℤ := (fpS : ℤ) - fpMul v2z c4 / 30
    let c2 : ℤ := (fpS : ℤ) - fpMul v2z c3 / 12
    let c : ℤ := (fpS : ℤ) - fpMul v2z c2 / 2
    let s4 : ℤ := (fpS : ℤ) - ((v2 / 72 : ℕ) : ℤ)
    let s3 : ℤ := (fpS : ℤ) - fpMul v2z s4 / 42
    let s2 : ℤ := (fpS : ℤ) - fpMul v2z s3 / 20
    let s1 : ℤ := (fpS : ℤ) - fpMul v2z s2 / 6
    (c, fpMul (v' : ℤ) s1)

/-- Fixed-point `(cos (u / fpS), sin (u / fpS))` on `[0, π / 2]` via one angle doubling. -/
@[expose] def cosSinQuad (u : ℕ) : ℤ × ℤ :=
  match cosSinSmall (u / 2) with
  | (c, s) =>
    strictInt c fun c' =>
      (2 * fpMul c' c' - (fpS : ℤ), 2 * fpMul s c')

/-- Fixed-point `(cos (a / fpS), sin (a / fpS))` for any signed `a : ℤ` via range reduction. -/
@[expose] def cosSinS (a : ℤ) : ℤ × ℤ :=
  strictNat (a % (fpTwoPi : ℤ)).toNat fun r =>
  let q := r / fpHalfPi
  match cosSinQuad (r % fpHalfPi) with
  | (c, s) =>
    if q == 0 then (c, s)
    else if q == 1 then (-s, c)
    else if q == 2 then (-c, -s)
    else (s, -c)

end

public section

/-! ### 1. Fixed-Point Interpretations and Basic Rounding Bounds -/

/-- Real value represented by a fixed-point integer `x` scaled by `fpS`. -/
@[expose] noncomputable def fpVal (x : ℤ) : ℝ := (x : ℝ) / (fpS : ℝ)

/-- Complex value represented by a fixed-point pair `(a, b)` scaled by `fpS`. -/
@[expose] noncomputable def fpCVal (p : ℤ × ℤ) : ℂ :=
  (fpVal p.1 : ℂ) + (fpVal p.2 : ℂ) * I

/-- `strictNat` is extensionally function application. -/
@[simp] theorem strictNat_eq {α : Type} (n : ℕ) (k : ℕ → α) : strictNat n k = k n := by
  cases n <;> rfl

/-- `strictInt` is extensionally function application. -/
@[simp] theorem strictInt_eq {α : Type} (x : ℤ) (k : ℤ → α) : strictInt x k = k x := by
  cases x with
  | ofNat n => cases n <;> rfl
  | negSucc n => cases n <;> rfl

/-- Unfolding lemma for `fpS`. -/
theorem fpS_def : fpS = 1000000000 := rfl

/-- Unfolding lemma for `fpVal`. -/
theorem fpVal_def (a : ℤ) : fpVal a = (a : ℝ) / (fpS : ℝ) := rfl

/-- Unfolding lemma for `fpCVal`. -/
theorem fpCVal_def (p : ℤ × ℤ) : fpCVal p = (fpVal p.1 : ℂ) + (fpVal p.2 : ℂ) * I := rfl

/-- Unfolding lemma for `fpMul`. -/
theorem fpMul_def (a b : ℤ) : fpMul a b = (a * b) / (fpS : ℤ) := rfl

/-- Unfolding lemma for `fpCMul`. -/
theorem fpCMul_def (a1 a2 b1 b2 : ℤ) :
    fpCMul (a1, a2) (b1, b2) =
      (fpMul a1 b1 - fpMul a2 b2, fpMul a1 b2 + fpMul a2 b1) := by
  simp [fpCMul]

/-- Base case of `expHorner`. -/
theorem expHorner_zero (u acc : ℤ) : expHorner u 0 acc = acc := rfl

/-- Step equation of `expHorner`. -/
theorem expHorner_succ (u : ℤ) (k : ℕ) (acc : ℤ) :
    expHorner u (k + 1) acc =
      expHorner u k ((fpS : ℤ) + fpMul u acc / ((k + 1 : ℕ) : ℤ)) := rfl

/-- Unfolding lemma for `expSmall`. -/
theorem expSmall_def (u : ℤ) : expSmall u = expHorner u 12 (fpS : ℤ) := by
  simp [expSmall]

/-- Base case of `fpMulPow`. -/
theorem fpMulPow_zero (c y : ℤ) : fpMulPow c 0 y = y := rfl

/-- Step equation of `fpMulPow`. -/
theorem fpMulPow_succ (c : ℤ) (k : ℕ) (y : ℤ) :
    fpMulPow c (k + 1) y = fpMulPow c k (fpMul y c) := rfl

/-- Unfolding lemma for `expPosSplit`. -/
theorem expPosSplit_def (x : ℕ) :
    expPosSplit x = fpMulPow (fpE : ℤ) (x / fpS) (expSmall ((x % fpS : ℕ) : ℤ)) := by
  simp [expPosSplit]

/-- Unfolding lemma for `expNegSplit`. -/
theorem expNegSplit_def (x : ℕ) :
    expNegSplit x = fpMulPow (fpEInv : ℤ) (x / fpS) (expSmall (-((x % fpS : ℕ) : ℤ))) := by
  simp [expNegSplit]

/-- Unfolding lemma for `expSplit`. -/
theorem expSplit_def (x : ℤ) :
    expSplit x = if 0 ≤ x then expPosSplit x.toNat else expNegSplit (-x).toNat := by
  simp [expSplit]

/-- Unfolding lemma for `cosSinSmall`. -/
theorem cosSinSmall_def (v : ℕ) :
    cosSinSmall v =
      (let v2 : ℕ := (v * v) / fpS
       let v2z : ℤ := (v2 : ℤ)
       let c4 : ℤ := (fpS : ℤ) - ((v2 / 56 : ℕ) : ℤ)
       let c3 : ℤ := (fpS : ℤ) - fpMul v2z c4 / 30
       let c2 : ℤ := (fpS : ℤ) - fpMul v2z c3 / 12
       let c : ℤ := (fpS : ℤ) - fpMul v2z c2 / 2
       let s4 : ℤ := (fpS : ℤ) - ((v2 / 72 : ℕ) : ℤ)
       let s3 : ℤ := (fpS : ℤ) - fpMul v2z s4 / 42
       let s2 : ℤ := (fpS : ℤ) - fpMul v2z s3 / 20
       let s1 : ℤ := (fpS : ℤ) - fpMul v2z s2 / 6
       (c, fpMul (v : ℤ) s1)) := by
  simp [cosSinSmall]

/-- Unfolding lemma for `cosSinQuad`. -/
theorem cosSinQuad_def (u : ℕ) :
    cosSinQuad u =
      match cosSinSmall (u / 2) with
      | (c, s) => (2 * fpMul c c - (fpS : ℤ), 2 * fpMul s c) := by
  simp [cosSinQuad]

/-- Unfolding lemma for `cosSinS`. -/
theorem cosSinS_def (a : ℤ) :
    cosSinS a =
      let r := (a % (fpTwoPi : ℤ)).toNat
      let q := r / fpHalfPi
      match cosSinQuad (r % fpHalfPi) with
      | (c, s) =>
        if q == 0 then (c, s)
        else if q == 1 then (-s, c)
        else if q == 2 then (-c, -s)
        else (s, -c) := by
  simp [cosSinS]

/-- Real value of `fpS` is positive. -/
theorem fpS_pos_real : (0 : ℝ) < (fpS : ℝ) := by norm_num [fpS]

/-- `fpVal 0 = 0`. -/
@[simp] theorem fpVal_zero : fpVal 0 = 0 := by simp [fpVal]

/-- `fpVal fpS = 1`. -/
@[simp] theorem fpVal_fpS : fpVal (fpS : ℤ) = 1 := by
  simp [fpVal, fpS]

/-- `fpVal` is additive. -/
@[simp] theorem fpVal_add (a b : ℤ) : fpVal (a + b) = fpVal a + fpVal b := by
  simp [fpVal, add_div]

/-- `fpVal` preserves subtraction. -/
@[simp] theorem fpVal_sub (a b : ℤ) : fpVal (a - b) = fpVal a - fpVal b := by
  simp [fpVal, sub_div]

/-- `fpVal` preserves negation. -/
@[simp] theorem fpVal_neg (a : ℤ) : fpVal (-a) = -fpVal a := by
  simp [fpVal, neg_div]

/-- `fpCVal` on `(0, 0)` is `0`. -/
@[simp] theorem fpCVal_zero : fpCVal (0, 0) = 0 := by simp [fpCVal]

/-- `fpCVal` is additive on pairs. -/
@[simp] theorem fpCVal_add (a b : ℤ × ℤ) :
    fpCVal (a.1 + b.1, a.2 + b.2) = fpCVal a + fpCVal b := by
  apply Complex.ext <;> simp [fpCVal]

/-- Euclidean integer division differs from real quotient by at most `1`. -/
theorem abs_intDiv_sub_le (a : ℤ) {d : ℤ} (hd : 0 < d) :
    |((a / d : ℤ) : ℝ) - (a : ℝ) / (d : ℝ)| ≤ 1 := by
  have hdm : a = d * (a / d) + a % d := (Int.mul_ediv_add_emod a d).symm
  have h0 : (0 : ℤ) ≤ a % d := Int.emod_nonneg a (ne_of_gt hd)
  have hlt : a % d < d := Int.emod_lt_of_pos a hd
  have hdmR : (a : ℝ) = (d : ℝ) * ((a / d : ℤ) : ℝ) + ((a % d : ℤ) : ℝ) := by
    exact_mod_cast hdm
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have h0R : (0 : ℝ) ≤ ((a % d : ℤ) : ℝ) := by exact_mod_cast h0
  have hltR : ((a % d : ℤ) : ℝ) < (d : ℝ) := by exact_mod_cast hlt
  have hdiff : ((a / d : ℤ) : ℝ) - (a : ℝ) / (d : ℝ) =
      -(((a % d : ℤ) : ℝ) / (d : ℝ)) := by
    field_simp [hdR.ne']
    linarith
  rw [hdiff, abs_neg, abs_of_nonneg (div_nonneg h0R hdR.le)]
  exact (div_le_one hdR).mpr hltR.le

/-- Natural division differs from real quotient by at most `1`. -/
theorem abs_natDiv_sub_le (a : ℕ) {d : ℕ} (hd : 0 < d) :
    |((a / d : ℕ) : ℝ) - (a : ℝ) / (d : ℝ)| ≤ 1 :=
  PaperLib.NumberTheory.ExplicitPrimeAbundancy.abs_natDiv_sub_real_div_le_one a d hd

/-- Fixed-point division by a positive integer incurs rounding error at most `1 / fpS`. -/
theorem abs_fpVal_intDiv_sub_le (a : ℤ) {d : ℤ} (hd : 0 < d) :
    |fpVal (a / d) - fpVal a / (d : ℝ)| ≤ 1 / (fpS : ℝ) := by
  have hS := fpS_pos_real
  have h1 := abs_intDiv_sub_le a hd
  have heq : fpVal (a / d) - fpVal a / (d : ℝ) =
      (((a / d : ℤ) : ℝ) - (a : ℝ) / (d : ℝ)) / (fpS : ℝ) := by
    simp only [fpVal]; ring
  rw [heq, abs_div, abs_of_pos hS]
  exact div_le_div_of_nonneg_right h1 hS.le

/-- Fixed-point multiplication incurs rounding error at most `1 / fpS`. -/
theorem abs_fpVal_fpMul_sub_le (a b : ℤ) :
    |fpVal (fpMul a b) - fpVal a * fpVal b| ≤ 1 / (fpS : ℝ) := by
  have hS := fpS_pos_real
  have h1 := abs_intDiv_sub_le (a * b) (d := (fpS : ℤ)) (by norm_num [fpS])
  have heq : fpVal (fpMul a b) - fpVal a * fpVal b =
      (((a * b / (fpS : ℤ) : ℤ) : ℝ) - ((a * b : ℤ) : ℝ) / (fpS : ℝ)) /
        (fpS : ℝ) := by
    simp only [fpVal, fpMul, Int.cast_mul]; ring
  rw [heq, abs_div, abs_of_pos hS]
  exact div_le_div_of_nonneg_right h1 hS.le

/-- Complex norm bound in terms of coordinate-wise fixed-point errors. -/
theorem norm_fpCVal_sub_le (p : ℤ × ℤ) (z : ℂ) :
    ‖fpCVal p - z‖ ≤ |fpVal p.1 - z.re| + |fpVal p.2 - z.im| := by
  calc ‖fpCVal p - z‖
      ≤ |(fpCVal p - z).re| + |(fpCVal p - z).im| := Complex.norm_le_abs_re_add_abs_im _
    _ = |fpVal p.1 - z.re| + |fpVal p.2 - z.im| := by simp [fpCVal]

/-- Fixed-point complex multiplication incurs rounding error at most `4 / fpS`. -/
theorem norm_fpCVal_fpCMul_sub_le (a b : ℤ × ℤ) :
    ‖fpCVal (fpCMul a b) - fpCVal a * fpCVal b‖ ≤ 4 / (fpS : ℝ) := by
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
  simp only [fpCMul, strictInt_eq]
  have h1 := abs_fpVal_fpMul_sub_le a1 b1; have h2 := abs_fpVal_fpMul_sub_le a2 b2
  have h3 := abs_fpVal_fpMul_sub_le a1 b2; have h4 := abs_fpVal_fpMul_sub_le a2 b1
  have hre : |fpVal (fpMul a1 b1 - fpMul a2 b2) -
      (fpCVal (a1, a2) * fpCVal (b1, b2)).re| ≤ 2 / (fpS : ℝ) := by
    have hr : (fpCVal (a1, a2) * fpCVal (b1, b2)).re =
        fpVal a1 * fpVal b1 - fpVal a2 * fpVal b2 := by simp [fpCVal]
    rw [hr, fpVal_sub, show fpVal (fpMul a1 b1) - fpVal (fpMul a2 b2) -
        (fpVal a1 * fpVal b1 - fpVal a2 * fpVal b2) =
        (fpVal (fpMul a1 b1) - fpVal a1 * fpVal b1) -
        (fpVal (fpMul a2 b2) - fpVal a2 * fpVal b2) by ring]
    exact (abs_sub _ _).trans (by
      rw [show (2 : ℝ) / (fpS : ℝ) = 1 / (fpS : ℝ) + 1 / (fpS : ℝ) by ring]; linarith)
  have him : |fpVal (fpMul a1 b2 + fpMul a2 b1) -
      (fpCVal (a1, a2) * fpCVal (b1, b2)).im| ≤ 2 / (fpS : ℝ) := by
    have hi : (fpCVal (a1, a2) * fpCVal (b1, b2)).im =
        fpVal a1 * fpVal b2 + fpVal a2 * fpVal b1 := by simp [fpCVal]
    rw [hi, fpVal_add, show fpVal (fpMul a1 b2) + fpVal (fpMul a2 b1) -
        (fpVal a1 * fpVal b2 + fpVal a2 * fpVal b1) =
        (fpVal (fpMul a1 b2) - fpVal a1 * fpVal b2) +
        (fpVal (fpMul a2 b1) - fpVal a2 * fpVal b1) by ring]
    exact (abs_add_le _ _).trans (by
      rw [show (2 : ℝ) / (fpS : ℝ) = 1 / (fpS : ℝ) + 1 / (fpS : ℝ) by ring]; linarith)
  have hn := norm_fpCVal_sub_le (fpMul a1 b1 - fpMul a2 b2, fpMul a1 b2 + fpMul a2 b1)
    (fpCVal (a1, a2) * fpCVal (b1, b2))
  have h4S : (2 : ℝ) / (fpS : ℝ) + 2 / (fpS : ℝ) = 4 / (fpS : ℝ) := by ring
  exact hn.trans (by dsimp only at hn; linarith)

/-- Combined approximation error for fixed-point complex multiplication. -/
theorem norm_fpCMul_approx_le (a b : ℤ × ℤ) (A B : ℂ) {ea eb Ma Mb : ℝ}
    (hea : ‖fpCVal a - A‖ ≤ ea) (heb : ‖fpCVal b - B‖ ≤ eb)
    (hMa : ‖A‖ ≤ Ma) (hMb : ‖B‖ ≤ Mb) :
    ‖fpCVal (fpCMul a b) - A * B‖ ≤ 4 / (fpS : ℝ) + ea * (Mb + eb) + Ma * eb := by
  have h1 := norm_fpCVal_fpCMul_sub_le a b
  have hfb : ‖fpCVal b‖ ≤ Mb + eb := by
    have := norm_add_le (fpCVal b - B) B
    rw [sub_add_cancel] at this; linarith
  have h2 : ‖fpCVal a * fpCVal b - A * B‖ ≤ ea * (Mb + eb) + Ma * eb := by
    rw [show fpCVal a * fpCVal b - A * B = (fpCVal a - A) * fpCVal b + A * (fpCVal b - B) by ring]
    have ht := norm_add_le ((fpCVal a - A) * fpCVal b) (A * (fpCVal b - B))
    rw [norm_mul, norm_mul] at ht
    have m1 := mul_le_mul hea hfb (norm_nonneg _) (by linarith [norm_nonneg (fpCVal a - A)])
    have m2 := mul_le_mul hMa heb (norm_nonneg _) (by linarith [norm_nonneg A])
    linarith
  have ht := norm_add_le (fpCVal (fpCMul a b) - fpCVal a * fpCVal b) (fpCVal a * fpCVal b - A * B)
  rw [sub_add_sub_cancel] at ht; linarith

/-! ### 2. Exponential Function Soundness -/

private lemma fpE_bounds :
    fpVal (fpE : ℤ) ≤ Real.exp 1 ∧ |fpVal (fpE : ℤ) - Real.exp 1| ≤ 1 / (fpS : ℝ) := by
  have hlo := Real.exp_one_gt_d9; have hhi := Real.exp_one_lt_d9
  have hv : fpVal (fpE : ℤ) = 2718281828 / 1000000000 := by norm_num [fpVal, fpE, fpS]
  have hS : (1 : ℝ) / (fpS : ℝ) = 1 / 1000000000 := by norm_num [fpS]
  rw [hv, hS]; refine ⟨by linarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩

private lemma fpEInv_bounds :
    0 < fpVal (fpEInv : ℤ) ∧ fpVal (fpEInv : ℤ) ≤ 1 / 2 ∧
      |fpVal (fpEInv : ℤ) - Real.exp (-1)| ≤ 1 / (fpS : ℝ) := by
  have hinv_lo : (2.7182818286 : ℝ)⁻¹ < Real.exp (-1) := by
    rw [Real.exp_neg]; exact inv_strictAnti₀ (by positivity) Real.exp_one_lt_d9
  have hinv_hi : Real.exp (-1) < (2.7182818283 : ℝ)⁻¹ := by
    rw [Real.exp_neg]; exact inv_strictAnti₀ (by positivity) Real.exp_one_gt_d9
  have hv : fpVal (fpEInv : ℤ) = 367879441 / 1000000000 := by norm_num [fpVal, fpEInv, fpS]
  have hS : (1 : ℝ) / (fpS : ℝ) = 1 / 1000000000 := by norm_num [fpS]
  rw [hv, hS]
  refine ⟨by norm_num, by norm_num, abs_le.mpr ⟨?_, ?_⟩⟩
  · have : (2.7182818283 : ℝ)⁻¹ < 367879441 / 1000000000 + 1 / 1000000000 := by norm_num
    linarith
  · have : 367879441 / 1000000000 < (2.7182818286 : ℝ)⁻¹ := by norm_num
    linarith

private noncomputable def expHornerReal (x : ℝ) : ℕ → ℝ → ℝ
  | 0, acc => acc
  | k + 1, acc => expHornerReal x k (1 + x * acc / ((k + 1 : ℕ) : ℝ))

private lemma expHornerReal_12_eq (x : ℝ) :
    expHornerReal x 12 1 = ∑ j ∈ Finset.range 13, x ^ j / (j.factorial : ℝ) := by
  simp only [expHornerReal, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    Nat.factorial]
  ring

private lemma abs_expHorner_sub_le (u : ℤ) (hu : |fpVal u| ≤ 1) (k : ℕ) :
    ∀ (acc : ℤ) (y : ℝ),
      |fpVal (expHorner u k acc) - expHornerReal (fpVal u) k y| ≤
        |fpVal acc - y| + (2 * (k : ℝ)) / (fpS : ℝ) := by
  induction k with
  | zero => intro acc y; simp [expHorner, expHornerReal]
  | succ k ih =>
    intro acc y; simp only [expHorner, expHornerReal]
    have hstep := ih ((fpS : ℤ) + fpMul u acc / ((k + 1 : ℕ) : ℤ))
      (1 + fpVal u * y / ((k + 1 : ℕ) : ℝ))
    have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hk_ge1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    have h1 := abs_fpVal_intDiv_sub_le (fpMul u acc) (d := ((k + 1 : ℕ) : ℤ)) (by positivity)
    simp only [Int.cast_natCast] at h1
    have h2 := abs_fpVal_fpMul_sub_le u acc
    have hacc_diff : |fpVal ((fpS : ℤ) + fpMul u acc / ((k + 1 : ℕ) : ℤ)) -
        (1 + fpVal u * y / ((k + 1 : ℕ) : ℝ))| ≤ |fpVal acc - y| + 2 / (fpS : ℝ) := by
      rw [fpVal_add, fpVal_fpS, show (1 + fpVal (fpMul u acc / ((k + 1 : ℕ) : ℤ))) -
          (1 + fpVal u * y / ((k + 1 : ℕ) : ℝ)) =
          (fpVal (fpMul u acc / ((k + 1 : ℕ) : ℤ)) -
            fpVal (fpMul u acc) / ((k + 1 : ℕ) : ℝ)) +
          ((fpVal (fpMul u acc) - fpVal u * fpVal acc) / ((k + 1 : ℕ) : ℝ) +
            fpVal u * (fpVal acc - y) / ((k + 1 : ℕ) : ℝ)) by ring]
      have hd1 : |(fpVal (fpMul u acc) - fpVal u * fpVal acc) / ((k + 1 : ℕ) : ℝ)| ≤
          1 / (fpS : ℝ) := by
        rw [abs_div, abs_of_pos hk_pos]; exact (div_le_self (abs_nonneg _) hk_ge1).trans h2
      have hd2 : |fpVal u * (fpVal acc - y) / ((k + 1 : ℕ) : ℝ)| ≤ |fpVal acc - y| := by
        rw [abs_div, abs_mul, abs_of_pos hk_pos]
        calc |fpVal u| * |fpVal acc - y| / ((k + 1 : ℕ) : ℝ)
            ≤ |fpVal u| * |fpVal acc - y| := div_le_self (by positivity) hk_ge1
          _ ≤ 1 * |fpVal acc - y| := mul_le_mul_of_nonneg_right hu (abs_nonneg _)
          _ = |fpVal acc - y| := one_mul _
      have ht1 := abs_add_le
        (fpVal (fpMul u acc / ((k + 1 : ℕ) : ℤ)) - fpVal (fpMul u acc) / ((k + 1 : ℕ) : ℝ))
        ((fpVal (fpMul u acc) - fpVal u * fpVal acc) / ((k + 1 : ℕ) : ℝ) +
          fpVal u * (fpVal acc - y) / ((k + 1 : ℕ) : ℝ))
      have ht2 := abs_add_le ((fpVal (fpMul u acc) - fpVal u * fpVal acc) / ((k + 1 : ℕ) : ℝ))
        (fpVal u * (fpVal acc - y) / ((k + 1 : ℕ) : ℝ))
      have : 1 / (fpS : ℝ) + 1 / (fpS : ℝ) = 2 / (fpS : ℝ) := by ring
      linarith
    have h2k : (2 * ((k + 1 : ℕ) : ℝ)) / (fpS : ℝ) =
        2 / (fpS : ℝ) + (2 * (k : ℝ)) / (fpS : ℝ) := by push_cast; ring
    linarith

/-- Soundness of `expSmall`: error at most `25 / fpS` for `|fpVal u| ≤ 1`. -/
theorem abs_fpVal_expSmall_sub_le {u : ℤ} (hu : |fpVal u| ≤ 1) :
    |fpVal (expSmall u) - Real.exp (fpVal u)| ≤ 25 / (fpS : ℝ) := by
  simp only [expSmall, strictInt_eq]
  have h1 := abs_expHorner_sub_le u hu 12 (fpS : ℤ) 1
  rw [fpVal_fpS, sub_self, abs_zero, zero_add, expHornerReal_12_eq] at h1
  have h1' : |fpVal (expHorner u 12 (fpS : ℤ)) -
      ∑ j ∈ Finset.range 13, fpVal u ^ j / (j.factorial : ℝ)| ≤ 24 / (fpS : ℝ) := by
    convert h1 using 1; norm_num
  have h2' : |Real.exp (fpVal u) -
      ∑ j ∈ Finset.range 13, fpVal u ^ j / (j.factorial : ℝ)| ≤ 1 / (fpS : ℝ) := by
    have h := (Real.exp_bound hu (n := 13) (by omega)).trans
      (mul_le_mul_of_nonneg_right (pow_le_one₀ (abs_nonneg _) hu) (by positivity))
    exact h.trans (by norm_num [Nat.factorial, fpS])
  rw [abs_sub_comm] at h2'
  have ht := abs_sub_le (fpVal (expHorner u 12 (fpS : ℤ)))
    (∑ j ∈ Finset.range 13, fpVal u ^ j / (j.factorial : ℝ)) (Real.exp (fpVal u))
  have : 24 / (fpS : ℝ) + 1 / (fpS : ℝ) = 25 / (fpS : ℝ) := by ring
  linarith

private lemma abs_fpMulPow_pos_sub_le (k : ℕ) :
    ∀ (y : ℤ) (E ρ : ℝ), 1 ≤ E → 0 ≤ ρ → |fpVal y - E| ≤ ρ * E →
      |fpVal (fpMulPow (fpE : ℤ) k y) - Real.exp (k : ℝ) * E| ≤
        (ρ + (k : ℝ) / (fpS : ℝ)) * (Real.exp (k : ℝ) * E) := by
  induction k with
  | zero => intro y E ρ _ _ hy; simpa [fpMulPow] using hy
  | succ k ih =>
    intro y E ρ hE hρ hy; simp only [fpMulPow]
    obtain ⟨he_le, he_err⟩ := fpE_bounds
    have he1_ge2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hstep : |fpVal (fpMul y (fpE : ℤ)) - Real.exp 1 * E| ≤
        (ρ + 1 / (fpS : ℝ)) * (Real.exp 1 * E) := by
      have hm := abs_fpVal_fpMul_sub_le y (fpE : ℤ)
      have hfe_nn : 0 ≤ fpVal (fpE : ℤ) := by norm_num [fpVal, fpE, fpS]
      have hE0 : 0 ≤ E := by linarith
      rw [show fpVal (fpMul y (fpE : ℤ)) - Real.exp 1 * E =
          (fpVal (fpMul y (fpE : ℤ)) - fpVal y * fpVal (fpE : ℤ)) +
          ((fpVal y - E) * fpVal (fpE : ℤ) + E * (fpVal (fpE : ℤ) - Real.exp 1)) by ring]
      have ht1 := abs_add_le (fpVal (fpMul y (fpE : ℤ)) - fpVal y * fpVal (fpE : ℤ))
        ((fpVal y - E) * fpVal (fpE : ℤ) + E * (fpVal (fpE : ℤ) - Real.exp 1))
      have ht2 := abs_add_le ((fpVal y - E) * fpVal (fpE : ℤ))
        (E * (fpVal (fpE : ℤ) - Real.exp 1))
      rw [abs_mul, abs_mul, abs_of_nonneg hfe_nn, abs_of_nonneg hE0] at ht2
      have hmid : |fpVal y - E| * fpVal (fpE : ℤ) ≤ ρ * (Real.exp 1 * E) :=
        (mul_le_mul hy he_le hfe_nn (by positivity)).trans_eq (by ring)
      have hlast : E * |fpVal (fpE : ℤ) - Real.exp 1| ≤ E / (fpS : ℝ) :=
        (mul_le_mul_of_nonneg_left he_err hE0).trans_eq (by ring)
      have h12 : 1 / (fpS : ℝ) + E / (fpS : ℝ) ≤ (1 / (fpS : ℝ)) * (Real.exp 1 * E) := by
        rw [show 1 / (fpS : ℝ) + E / (fpS : ℝ) = (1 + E) / (fpS : ℝ) by ring,
          show (1 / (fpS : ℝ)) * (Real.exp 1 * E) = (Real.exp 1 * E) / (fpS : ℝ) by ring]
        exact div_le_div_of_nonneg_right (by nlinarith) fpS_pos_real.le
      have hlin : (ρ + 1 / (fpS : ℝ)) * (Real.exp 1 * E) =
          ρ * (Real.exp 1 * E) + (1 / (fpS : ℝ)) * (Real.exp 1 * E) := by ring
      linarith
    have hrec := ih (fpMul y (fpE : ℤ)) (Real.exp 1 * E) (ρ + 1 / (fpS : ℝ))
      (by nlinarith) (by positivity) hstep
    rw [show Real.exp ((k + 1 : ℕ) : ℝ) * E = Real.exp (k : ℝ) * (Real.exp 1 * E) by
      push_cast; rw [Real.exp_add]; ring]
    convert hrec using 1; push_cast; ring

/-- Relative error bound for `expPosSplit x` on `0 ≤ x ≤ 6 * fpS`. -/
theorem abs_fpVal_expPosSplit_sub_le {x : ℕ} (hx : x ≤ 6 * fpS) :
    |fpVal (expPosSplit x) - Real.exp ((x : ℝ) / (fpS : ℝ))| ≤
      (37 / (fpS : ℝ)) * Real.exp ((x : ℝ) / (fpS : ℝ)) := by
  simp only [expPosSplit, strictNat_eq]
  set q : ℕ := x / fpS; set r : ℕ := x % fpS
  have hS : 0 < fpS := by norm_num [fpS]
  have hq : q ≤ 6 := by
    have := Nat.div_le_div_right (c := fpS) hx; simpa [q, Nat.mul_div_cancel _ hS] using this
  have hr_bd : |fpVal (r : ℤ)| ≤ 1 := by
    rw [fpVal, Int.cast_natCast, abs_of_nonneg (by positivity)]
    exact (div_le_one fpS_pos_real).mpr (by exact_mod_cast (Nat.mod_lt x hS).le)
  have hE1 : (1 : ℝ) ≤ Real.exp (fpVal (r : ℤ)) :=
    Real.one_le_exp (by simp only [fpVal]; positivity)
  have hsmall : |fpVal (expSmall (r : ℤ)) - Real.exp (fpVal (r : ℤ))| ≤
      (25 / (fpS : ℝ)) * Real.exp (fpVal (r : ℤ)) :=
    calc |fpVal (expSmall (r : ℤ)) - Real.exp (fpVal (r : ℤ))|
        ≤ 25 / (fpS : ℝ) := abs_fpVal_expSmall_sub_le hr_bd
      _ = (25 / (fpS : ℝ)) * 1 := (mul_one _).symm
      _ ≤ (25 / (fpS : ℝ)) * Real.exp (fpVal (r : ℤ)) :=
          mul_le_mul_of_nonneg_left hE1 (by positivity)
  have hpow := abs_fpMulPow_pos_sub_le q (expSmall (r : ℤ)) (Real.exp (fpVal (r : ℤ)))
    (25 / (fpS : ℝ)) hE1 (by positivity) hsmall
  have hxeq : ((x : ℝ) / (fpS : ℝ)) = (q : ℝ) + fpVal (r : ℤ) := by
    have hdivR : (x : ℝ) = (fpS : ℝ) * (q : ℝ) + (r : ℝ) := by
      exact_mod_cast (Nat.div_add_mod x fpS).symm
    simp only [fpVal, Int.cast_natCast]; field_simp [fpS_pos_real.ne']; linarith
  rw [hxeq, Real.exp_add]
  have hqR : (q : ℝ) ≤ 6 := by exact_mod_cast hq
  have hcoef : 25 / (fpS : ℝ) + (q : ℝ) / (fpS : ℝ) ≤ 37 / (fpS : ℝ) := by
    rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) fpS_pos_real.le
  exact hpow.trans (mul_le_mul_of_nonneg_right hcoef (by positivity))

private lemma abs_fpMulPow_neg_sub_le (k : ℕ) :
    ∀ (y : ℤ) (E : ℝ), 0 ≤ E → E ≤ 1 → |fpVal y - E| ≤ 25 / (fpS : ℝ) →
      |fpVal (fpMulPow (fpEInv : ℤ) k y) - Real.exp (-(k : ℝ)) * E| ≤ 25 / (fpS : ℝ) := by
  induction k with
  | zero => intro y E _ _ hy; simpa [fpMulPow] using hy
  | succ k ih =>
    intro y E hE0 hE1 hy; simp only [fpMulPow]
    obtain ⟨hinv_pos, hinv_half, hinv_err⟩ := fpEInv_bounds
    have he1_le1 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    have hstep : |fpVal (fpMul y (fpEInv : ℤ)) - Real.exp (-1) * E| ≤ 25 / (fpS : ℝ) := by
      have hm := abs_fpVal_fpMul_sub_le y (fpEInv : ℤ)
      rw [show fpVal (fpMul y (fpEInv : ℤ)) - Real.exp (-1) * E =
          (fpVal (fpMul y (fpEInv : ℤ)) - fpVal y * fpVal (fpEInv : ℤ)) +
          ((fpVal y - E) * fpVal (fpEInv : ℤ) +
            E * (fpVal (fpEInv : ℤ) - Real.exp (-1))) by ring]
      have ht1 := abs_add_le (fpVal (fpMul y (fpEInv : ℤ)) - fpVal y * fpVal (fpEInv : ℤ))
        ((fpVal y - E) * fpVal (fpEInv : ℤ) + E * (fpVal (fpEInv : ℤ) - Real.exp (-1)))
      have ht2 := abs_add_le ((fpVal y - E) * fpVal (fpEInv : ℤ))
        (E * (fpVal (fpEInv : ℤ) - Real.exp (-1)))
      rw [abs_mul, abs_mul, abs_of_pos hinv_pos, abs_of_nonneg hE0] at ht2
      have hmid := mul_le_mul hy hinv_half hinv_pos.le (by positivity)
      have hlast : E * |fpVal (fpEInv : ℤ) - Real.exp (-1)| ≤ 1 / (fpS : ℝ) :=
        (mul_le_mul hE1 hinv_err (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      have hcomb : 1 / (fpS : ℝ) + (25 / (fpS : ℝ)) * (1 / 2) + 1 / (fpS : ℝ) ≤
          25 / (fpS : ℝ) := by
        rw [show 1 / (fpS : ℝ) + (25 / (fpS : ℝ)) * (1 / 2) + 1 / (fpS : ℝ) =
            (29 / 2) / (fpS : ℝ) by ring]
        exact div_le_div_of_nonneg_right (by norm_num) fpS_pos_real.le
      linarith
    have hrec := ih (fpMul y (fpEInv : ℤ)) (Real.exp (-1) * E)
      (mul_nonneg (Real.exp_pos _).le hE0) (by nlinarith) hstep
    rwa [show Real.exp (-((k + 1 : ℕ) : ℝ)) * E = Real.exp (-(k : ℝ)) * (Real.exp (-1) * E) by
      push_cast; rw [← mul_assoc, ← Real.exp_add]; congr 2; ring]

/-- Uniform absolute error bound for `expNegSplit x` for every `x : ℕ`. -/
theorem abs_fpVal_expNegSplit_sub_le (x : ℕ) :
    |fpVal (expNegSplit x) - Real.exp (-((x : ℝ) / (fpS : ℝ)))| ≤ 25 / (fpS : ℝ) := by
  simp only [expNegSplit, strictNat_eq]
  set q : ℕ := x / fpS; set r : ℕ := x % fpS
  have hS : 0 < fpS := by norm_num [fpS]
  have hr_bd : |fpVal (-(r : ℤ))| ≤ 1 := by
    rw [fpVal_neg, abs_neg, fpVal, Int.cast_natCast, abs_of_nonneg (by positivity)]
    exact (div_le_one fpS_pos_real).mpr (by exact_mod_cast (Nat.mod_lt x hS).le)
  have hE1 : Real.exp (fpVal (-(r : ℤ))) ≤ 1 := by
    rw [fpVal_neg]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by simp only [fpVal]; positivity))
  have hpow := abs_fpMulPow_neg_sub_le q (expSmall (-(r : ℤ))) (Real.exp (fpVal (-(r : ℤ))))
    (Real.exp_pos _).le hE1 (abs_fpVal_expSmall_sub_le hr_bd)
  have hxeq : -((x : ℝ) / (fpS : ℝ)) = -(q : ℝ) + fpVal (-(r : ℤ)) := by
    have hdivR : (x : ℝ) = (fpS : ℝ) * (q : ℝ) + (r : ℝ) := by
      exact_mod_cast (Nat.div_add_mod x fpS).symm
    simp only [fpVal, Int.cast_neg, Int.cast_natCast]; field_simp [fpS_pos_real.ne']; linarith
  rwa [hxeq, Real.exp_add]

/-- Relative error bound for `expSplit x` on `-fpS ≤ x ≤ 6 * fpS`. -/
theorem abs_fpVal_expSplit_sub_le {x : ℤ} (hlo : -(fpS : ℤ) ≤ x)
    (hhi : x ≤ 6 * (fpS : ℤ)) :
    |fpVal (expSplit x) - Real.exp (fpVal x)| ≤ (100 / (fpS : ℝ)) * Real.exp (fpVal x) := by
  simp only [expSplit, strictInt_eq]
  by_cases hx : 0 ≤ x
  · simp only [hx, ↓reduceIte]
    have h := abs_fpVal_expPosSplit_sub_le (x := x.toNat) (by omega)
    have hxeq : ((x.toNat : ℝ) / (fpS : ℝ)) = fpVal x := by
      simp only [fpVal]; rw [← Int.toNat_of_nonneg hx]; push_cast; rfl
    rw [hxeq] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by norm_num) fpS_pos_real.le) (Real.exp_pos _).le)
  · simp only [hx, ↓reduceIte]
    have h := abs_fpVal_expNegSplit_sub_le (-x).toNat
    have hxeq : -(((-x).toNat : ℝ) / (fpS : ℝ)) = fpVal x := by
      have hR : ((-x).toNat : ℝ) = -(x : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
      simp only [fpVal]; rw [hR]; ring
    rw [hxeq] at h
    have hx_ge : (-1 : ℝ) ≤ fpVal x := by
      have hloR : -((fpS : ℝ)) ≤ (x : ℝ) := by exact_mod_cast hlo
      rw [fpVal, le_div_iff₀ fpS_pos_real]; linarith
    have hexp_lo : (1 / 4 : ℝ) ≤ Real.exp (fpVal x) := by
      have h1 : (1 / 4 : ℝ) < (2.7182818286 : ℝ)⁻¹ := by norm_num
      have h2 := inv_strictAnti₀ (by positivity) Real.exp_one_lt_d9
      rw [← Real.exp_neg] at h2
      exact (h1.trans h2).le.trans (Real.exp_le_exp.mpr hx_ge)
    calc |fpVal (expNegSplit (-x).toNat) - Real.exp (fpVal x)|
        ≤ 25 / (fpS : ℝ) := h
      _ = (100 / (fpS : ℝ)) * (1 / 4) := by ring
      _ ≤ (100 / (fpS : ℝ)) * Real.exp (fpVal x) :=
          mul_le_mul_of_nonneg_left hexp_lo (by positivity)

/-! ### 3. Trigonometric Function Soundness -/

/-- The map `θ ↦ exp (θ * I)` is `1`-Lipschitz on `ℝ`. -/
theorem norm_exp_ofReal_mul_I_sub_le (a b : ℝ) :
    ‖Complex.exp ((a : ℂ) * I) - Complex.exp ((b : ℂ) * I)‖ ≤ |a - b| := by
  set m : ℝ := (a + b) / 2
  set d : ℝ := (a - b) / 2
  have h1 : Complex.exp ((a : ℂ) * I) - Complex.exp ((b : ℂ) * I) =
      Complex.exp ((m : ℂ) * I) * (2 * (Real.sin d : ℂ) * I) := by
    have ha : (a : ℂ) * I = (m : ℂ) * I + (d : ℂ) * I := by simp [m, d]; ring
    have hb : (b : ℂ) * I = (m : ℂ) * I + (-(d : ℂ)) * I := by simp [m, d]; ring
    rw [ha, hb, Complex.exp_add, Complex.exp_add, ← mul_sub]
    congr 1
    rw [Complex.exp_mul_I, show (-(d : ℂ)) * I = ((-d : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_mul,
    Complex.norm_I, mul_one, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
  have hsin : |Real.sin d| ≤ |d| := Real.abs_sin_le_abs
  have hd : 2 * |d| = |a - b| := by
    simp only [d, abs_div, show |(2 : ℝ)| = 2 by norm_num]; ring
  linarith

/-- Fixed-point `π`, `2 π`, `π / 2`, and `π / 8` constants are accurate to `1 / fpS`. -/
theorem pi_fp_bounds :
    |fpVal (fpPi : ℤ) - Real.pi| ≤ 1 / (fpS : ℝ) ∧
    |fpVal (fpTwoPi : ℤ) - 2 * Real.pi| ≤ 1 / (fpS : ℝ) ∧
    |fpVal (fpHalfPi : ℤ) - Real.pi / 2| ≤ 1 / (fpS : ℝ) ∧
    |fpVal ((fpPi / 8 : ℕ) : ℤ) - Real.pi / 8| ≤ 1 / (fpS : ℝ) := by
  have hlo := Real.pi_gt_d20
  have hhi := Real.pi_lt_d20
  have h1 : fpVal (fpPi : ℤ) = 3141592654 / 1000000000 := by norm_num [fpVal, fpPi, fpS]
  have h2 : fpVal (fpTwoPi : ℤ) = 6283185307 / 1000000000 := by norm_num [fpVal, fpTwoPi, fpS]
  have h3 : fpVal (fpHalfPi : ℤ) = 1570796327 / 1000000000 := by norm_num [fpVal, fpHalfPi, fpS]
  have h4 : fpVal ((fpPi / 8 : ℕ) : ℤ) = 392699081 / 1000000000 := by
    norm_num [fpVal, fpPi, fpS]
  have hS : (1 : ℝ) / (fpS : ℝ) = 1 / 1000000000 := by norm_num [fpS]
  rw [h1, h2, h3, h4, hS]
  refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩,
    abs_le.mpr ⟨by linarith, by linarith⟩,
    abs_le.mpr ⟨by linarith, by linarith⟩,
    abs_le.mpr ⟨by linarith, by linarith⟩⟩

private lemma fpMul_nat_eq (a b : ℕ) :
    fpMul (a : ℤ) (b : ℤ) = (((a * b) / fpS : ℕ) : ℤ) := by
  simp [fpMul, Int.natCast_ediv]

private lemma fpHornerNat_int {v2 t : ℕ} (dZ : ℤ) (d : ℕ) (hd : dZ = (d : ℤ))
    (hv2 : v2 ≤ fpS) (ht : t ≤ fpS) :
    (fpS : ℤ) - fpMul (v2 : ℤ) (t : ℤ) / dZ =
      ((fpS - ((v2 * t) / fpS) / d : ℕ) : ℤ) := by
  rw [hd, fpMul_nat_eq, ← Int.natCast_ediv]
  exact (Int.ofNat_sub ((Nat.div_le_self _ _).trans
    (PaperLib.NumberTheory.ExplicitPrimeAbundancy.mulDivScaled_le hv2 ht))).symm

private lemma cosSinSmall_eq_horner {v : ℕ} (hv : v ≤ fpS) :
    cosSinSmall v =
      ((PaperLib.NumberTheory.ExplicitPrimeAbundancy.cosHornerNat fpS v : ℤ),
       (PaperLib.NumberTheory.ExplicitPrimeAbundancy.sinHornerNat fpS v : ℤ)) := by
  have hv2 : (v * v) / fpS ≤ fpS :=
    PaperLib.NumberTheory.ExplicitPrimeAbundancy.mulDivScaled_le hv hv
  have hsub : ∀ {a : ℕ}, a ≤ fpS → ((fpS : ℤ) - (a : ℤ)) = ((fpS - a : ℕ) : ℤ) :=
    fun ha ↦ (Int.ofNat_sub ha).symm
  simp only [cosSinSmall, strictNat_eq,
    PaperLib.NumberTheory.ExplicitPrimeAbundancy.cosHornerNat,
    PaperLib.NumberTheory.ExplicitPrimeAbundancy.sinHornerNat]
  rw [hsub ((Nat.div_le_self _ _).trans hv2),
    fpHornerNat_int 30 30 rfl hv2 (Nat.sub_le _ _),
    fpHornerNat_int 12 12 rfl hv2 (Nat.sub_le _ _),
    fpHornerNat_int 2 2 rfl hv2 (Nat.sub_le _ _),
    hsub ((Nat.div_le_self _ _).trans hv2),
    fpHornerNat_int 42 42 rfl hv2 (Nat.sub_le _ _),
    fpHornerNat_int 20 20 rfl hv2 (Nat.sub_le _ _),
    fpHornerNat_int 6 6 rfl hv2 (Nat.sub_le _ _), fpMul_nat_eq]

/-- Soundness of `cosSinSmall`: coordinate errors at most `35 / fpS` for `v ≤ fpHalfPi / 2`. -/
theorem cosSinSmall_sound {v : ℕ} (hv : v ≤ fpHalfPi / 2) :
    |fpVal (cosSinSmall v).1 - Real.cos ((v : ℝ) / (fpS : ℝ))| ≤ 35 / (fpS : ℝ) ∧
    |fpVal (cosSinSmall v).2 - Real.sin ((v : ℝ) / (fpS : ℝ))| ≤ 35 / (fpS : ℝ) := by
  have hv_bd : v ≤ 785398164 := by dsimp only [fpHalfPi] at hv; omega
  rw [cosSinSmall_eq_horner (hv_bd.trans (by norm_num [fpS]))]
  simpa only [fpVal, fpS, Int.cast_natCast, Nat.cast_ofNat] using And.intro
    (PaperLib.NumberTheory.ExplicitPrimeAbundancy.cosHornerNat_sound hv_bd)
    (PaperLib.NumberTheory.ExplicitPrimeAbundancy.sinHornerNat_sound hv_bd)

/-- Soundness of `cosSinQuad`: complex error at most `450 / fpS` for `u ≤ fpHalfPi`. -/
theorem cosSinQuad_sound {u : ℕ} (hu : u ≤ fpHalfPi) :
    ‖fpCVal (cosSinQuad u) - Complex.exp (((u : ℝ) / (fpS : ℝ) : ℂ) * I)‖ ≤
      450 / (fpS : ℝ) := by
  have hsm := cosSinSmall_sound (Nat.div_le_div_right hu)
  simp only [cosSinQuad]
  rcases hp : cosSinSmall (u / 2) with ⟨c, s⟩
  simp only [strictInt_eq]; rw [hp] at hsm
  set x : ℝ := (u : ℝ) / (fpS : ℝ)
  set y : ℝ := ((u / 2 : ℕ) : ℝ) / (fpS : ℝ)
  have hc_err : |fpVal c - Real.cos y| ≤ 35 / (fpS : ℝ) := hsm.1
  have hs_err : |fpVal s - Real.sin y| ≤ 35 / (fpS : ℝ) := hsm.2
  have hc_le2 : |fpVal c| ≤ 2 := by
    have h1 := abs_add_le (fpVal c - Real.cos y) (Real.cos y)
    rw [sub_add_cancel] at h1
    have h35 : (35 : ℝ) / (fpS : ℝ) ≤ 1 := by norm_num [fpS]
    linarith [Real.abs_cos_le_one y]
  have h2y_diff : |2 * y - x| ≤ 1 / (fpS : ℝ) := by
    have hdmR : (u : ℝ) = 2 * ((u / 2 : ℕ) : ℝ) + ((u % 2 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_add_mod u 2).symm
    have hmodR : ((u % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (by omega : u % 2 ≤ 1)
    rw [show 2 * y - x = -(((u % 2 : ℕ) : ℝ) / (fpS : ℝ)) by simp only [x, y]; rw [hdmR]; ring,
      abs_neg, abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_right hmodR fpS_pos_real.le
  have hcc := abs_fpVal_fpMul_sub_le c c
  have hsc := abs_fpVal_fpMul_sub_le s c
  have hre_2y : |fpVal (2 * fpMul c c - (fpS : ℤ)) - Real.cos (2 * y)| ≤ 212 / (fpS : ℝ) := by
    rw [Real.cos_two_mul, fpVal_sub, fpVal_fpS,
      show fpVal (2 * fpMul c c) = 2 * fpVal (fpMul c c) by simp [fpVal]; ring]
    rw [show 2 * fpVal (fpMul c c) - 1 - (2 * Real.cos y ^ 2 - 1) =
        2 * ((fpVal (fpMul c c) - fpVal c * fpVal c) +
          (fpVal c - Real.cos y) * (fpVal c + Real.cos y)) by ring,
      abs_mul, show |(2 : ℝ)| = 2 by norm_num]
    have ht := abs_add_le (fpVal (fpMul c c) - fpVal c * fpVal c)
      ((fpVal c - Real.cos y) * (fpVal c + Real.cos y))
    rw [abs_mul] at ht
    have hmul : |fpVal c - Real.cos y| * |fpVal c + Real.cos y| ≤ (35 / (fpS : ℝ)) * 3 :=
      mul_le_mul hc_err ((abs_add_le _ _).trans (by linarith [Real.abs_cos_le_one y]))
        (abs_nonneg _) (by positivity)
    have hbd : 2 * (1 / (fpS : ℝ) + (35 / (fpS : ℝ)) * 3) = 212 / (fpS : ℝ) := by ring
    linarith
  have him_2y : |fpVal (2 * fpMul s c) - Real.sin (2 * y)| ≤ 212 / (fpS : ℝ) := by
    rw [Real.sin_two_mul, show fpVal (2 * fpMul s c) = 2 * fpVal (fpMul s c) by simp [fpVal]; ring]
    rw [show 2 * fpVal (fpMul s c) - 2 * Real.sin y * Real.cos y =
        2 * ((fpVal (fpMul s c) - fpVal s * fpVal c) +
          ((fpVal s - Real.sin y) * fpVal c + Real.sin y * (fpVal c - Real.cos y))) by ring,
      abs_mul, show |(2 : ℝ)| = 2 by norm_num]
    have ht1 := abs_add_le (fpVal (fpMul s c) - fpVal s * fpVal c)
      ((fpVal s - Real.sin y) * fpVal c + Real.sin y * (fpVal c - Real.cos y))
    have ht2 := abs_add_le ((fpVal s - Real.sin y) * fpVal c) (Real.sin y * (fpVal c - Real.cos y))
    rw [abs_mul, abs_mul] at ht2
    have hm1 : |fpVal s - Real.sin y| * |fpVal c| ≤ (35 / (fpS : ℝ)) * 2 :=
      mul_le_mul hs_err hc_le2 (abs_nonneg _) (by positivity)
    have hm2 : |Real.sin y| * |fpVal c - Real.cos y| ≤ 1 * (35 / (fpS : ℝ)) :=
      mul_le_mul (Real.abs_sin_le_one y) hc_err (abs_nonneg _) zero_le_one
    have hbd : 2 * (1 / (fpS : ℝ) + (35 / (fpS : ℝ)) * 2 + 1 * (35 / (fpS : ℝ))) =
        212 / (fpS : ℝ) := by ring
    linarith
  have h2y_norm : ‖fpCVal (2 * fpMul c c - (fpS : ℤ), 2 * fpMul s c) -
      Complex.exp (((2 * y : ℝ) : ℂ) * I)‖ ≤ 424 / (fpS : ℝ) := by
    have h1 := norm_fpCVal_sub_le (2 * fpMul c c - (fpS : ℤ), 2 * fpMul s c)
      (Complex.exp (((2 * y : ℝ) : ℂ) * I))
    rw [exp_ofReal_mul_I_re, exp_ofReal_mul_I_im] at h1
    have h424 : (212 : ℝ) / (fpS : ℝ) + 212 / (fpS : ℝ) = 424 / (fpS : ℝ) := by ring
    exact h1.trans (by linarith)
  have hlip := (norm_exp_ofReal_mul_I_sub_le (2 * y) x).trans h2y_diff
  have htri : ‖fpCVal (2 * fpMul c c - (fpS : ℤ), 2 * fpMul s c) - Complex.exp ((x : ℂ) * I)‖ ≤
      ‖fpCVal (2 * fpMul c c - (fpS : ℤ), 2 * fpMul s c) -
        Complex.exp (((2 * y : ℝ) : ℂ) * I)‖ +
      ‖Complex.exp (((2 * y : ℝ) : ℂ) * I) - Complex.exp ((x : ℂ) * I)‖ := by
    simpa [sub_add_sub_cancel] using norm_add_le
      (fpCVal (2 * fpMul c c - (fpS : ℤ), 2 * fpMul s c) -
        Complex.exp (((2 * y : ℝ) : ℂ) * I))
      (Complex.exp (((2 * y : ℝ) : ℂ) * I) - Complex.exp ((x : ℂ) * I))
  have hres : ‖fpCVal (2 * fpMul c c - (fpS : ℤ), 2 * fpMul s c) -
      Complex.exp ((x : ℂ) * I)‖ ≤ 450 / (fpS : ℝ) := by
    have h425 : (424 : ℝ) / (fpS : ℝ) + 1 / (fpS : ℝ) ≤ 450 / (fpS : ℝ) := by
      rw [show (424 : ℝ) / (fpS : ℝ) + 1 / (fpS : ℝ) = 425 / (fpS : ℝ) by ring]
      exact div_le_div_of_nonneg_right (by norm_num) fpS_pos_real.le
    linarith
  simpa only [x, Complex.ofReal_div, Complex.ofReal_natCast] using hres

/-- Soundness of `cosSinS`: complex error at most `2500 / fpS` for `|a| ≤ 10^13`. -/
theorem cosSinS_sound {a : ℤ} (hlo : -(10 ^ 13 : ℤ) ≤ a) (hhi : a ≤ (10 ^ 13 : ℤ)) :
    ‖fpCVal (cosSinS a) - Complex.exp ((fpVal a : ℂ) * I)‖ ≤ 2500 / (fpS : ℝ) := by
  simp only [cosSinS, strictNat_eq]
  set k : ℤ := a / (fpTwoPi : ℤ)
  set r : ℕ := (a % (fpTwoPi : ℤ)).toNat
  set q : ℕ := r / fpHalfPi
  set rem : ℕ := r % fpHalfPi
  have htp_pos : (0 : ℤ) < (fpTwoPi : ℤ) := by norm_num [fpTwoPi]
  have hr_eq : (r : ℤ) = a % (fpTwoPi : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg a htp_pos.ne')
  have hr_lt : r < fpTwoPi := by have hlt := Int.emod_lt_of_pos a htp_pos; omega
  have hq_le3 : q ≤ 3 := by
    have h4 : r < 4 * fpHalfPi := lt_trans hr_lt (by norm_num [fpTwoPi, fpHalfPi])
    exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by norm_num [fpHalfPi])).mpr h4)
  have hrem_le : rem ≤ fpHalfPi := (Nat.mod_lt r (by norm_num [fpHalfPi])).le
  have hk_abs : |(k : ℝ)| ≤ 1600 := by
    have hk_lo : -(1600 : ℤ) ≤ k := by dsimp only [k, fpTwoPi]; omega
    have hk_hi : k ≤ 1600 := by dsimp only [k, fpTwoPi]; omega
    exact abs_le.mpr ⟨by exact_mod_cast hk_lo, by exact_mod_cast hk_hi⟩
  have hquad := cosSinQuad_sound hrem_le
  rcases hp : cosSinQuad rem with ⟨c, s⟩
  rw [hp] at hquad
  set θq : ℝ := (q : ℝ) * (Real.pi / 2) + (rem : ℝ) / (fpS : ℝ)
  set res : ℤ × ℤ := if (q == 0) = true then (c, s)
    else if (q == 1) = true then (-s, c) else if (q == 2) = true then (-c, -s) else (s, -c)
  have hrot_norm : ‖fpCVal res - Complex.exp ((θq : ℂ) * I)‖ ≤ 450 / (fpS : ℝ) := by
    have hexp_split : Complex.exp ((θq : ℂ) * I) =
        Complex.exp ((((q : ℝ) * (Real.pi / 2) : ℝ) : ℂ) * I) *
          Complex.exp ((((rem : ℝ) / (fpS : ℝ) : ℝ) : ℂ) * I) := by
      rw [← Complex.exp_add]; congr 1; simp only [θq]; push_cast; ring
    rw [hexp_split]
    have hquad' :
        ‖fpCVal (c, s) - Complex.exp ((((rem : ℝ) / (fpS : ℝ) : ℝ) : ℂ) * I)‖ ≤
          450 / (fpS : ℝ) := by
      simpa only [Complex.ofReal_div, Complex.ofReal_natCast] using hquad
    have hpi2 : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * I) = I := by
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
    have hcases : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by clear_value q; omega
    rcases hcases with hq | hq | hq | hq
    · simp only [res, hq, beq_self_eq_true, ↓reduceIte, Nat.cast_zero, zero_mul,
        Complex.ofReal_zero, Complex.exp_zero, one_mul]; exact hquad'
    · simp only [res, hq, beq_iff_eq, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, Nat.cast_one,
        one_mul]
      have hrot : fpCVal (-s, c) = I * fpCVal (c, s) := by apply Complex.ext <;> simp [fpCVal]
      rw [hpi2, hrot, ← mul_sub, norm_mul, Complex.norm_I, one_mul]; exact hquad'
    · simp only [res, hq, beq_iff_eq, show (2 : ℕ) ≠ 0 by decide,
        show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, Nat.cast_ofNat]
      have hexp2 : Complex.exp (((2 * (Real.pi / 2) : ℝ) : ℂ) * I) = -1 := by
        rw [show (2 * (Real.pi / 2) : ℝ) = Real.pi by ring, Complex.exp_pi_mul_I]
      have hrot : fpCVal (-c, -s) = (-1) * fpCVal (c, s) := by apply Complex.ext <;> simp [fpCVal]
      rw [hexp2, hrot, ← mul_sub, norm_mul, norm_neg, norm_one, one_mul]; exact hquad'
    · simp only [res, hq, beq_iff_eq, show (3 : ℕ) ≠ 0 by decide,
        show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte, Nat.cast_ofNat]
      have hexp3 : Complex.exp (((3 * (Real.pi / 2) : ℝ) : ℂ) * I) = -I := by
        rw [show ((3 * (Real.pi / 2) : ℝ) : ℂ) * I =
            (Real.pi : ℂ) * I + ((Real.pi / 2 : ℝ) : ℂ) * I by push_cast; ring,
          Complex.exp_add, Complex.exp_pi_mul_I, hpi2]; ring
      have hrot : fpCVal (s, -c) = (-I) * fpCVal (c, s) := by apply Complex.ext <;> simp [fpCVal]
      rw [hexp3, hrot, ← mul_sub, norm_mul, norm_neg, Complex.norm_I, one_mul]; exact hquad'
  have hper : Complex.exp ((fpVal a : ℂ) * I) =
      Complex.exp (((fpVal a - (k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * I) := by
    have h1 := Complex.exp_periodic.int_mul k
      (((fpVal a - (k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * I)
    rw [← h1]; congr 1; push_cast; ring
  have hangle_diff : |θq - (fpVal a - (k : ℝ) * (2 * Real.pi))| ≤ 1603 / (fpS : ℝ) := by
    have ha_val : fpVal a = (k : ℝ) * fpVal (fpTwoPi : ℤ) +
        (q : ℝ) * fpVal (fpHalfPi : ℤ) + (rem : ℝ) / (fpS : ℝ) := by
      have h1 : (a : ℝ) = (fpTwoPi : ℝ) * (k : ℝ) + (r : ℝ) := by
        exact_mod_cast (by rw [hr_eq]; exact (Int.mul_ediv_add_emod a (fpTwoPi : ℤ)).symm :
          a = (fpTwoPi : ℤ) * k + (r : ℤ))
      have h2 : (r : ℝ) = (fpHalfPi : ℝ) * (q : ℝ) + (rem : ℝ) := by
        exact_mod_cast (Nat.div_add_mod r fpHalfPi).symm
      simp only [fpVal, Int.cast_natCast]; rw [h1, h2]; ring
    rw [show θq - (fpVal a - (k : ℝ) * (2 * Real.pi)) =
        (k : ℝ) * (2 * Real.pi - fpVal (fpTwoPi : ℤ)) +
          (q : ℝ) * (Real.pi / 2 - fpVal (fpHalfPi : ℤ)) by simp only [θq]; rw [ha_val]; ring]
    obtain ⟨_, h2pi, hpi2, _⟩ := pi_fp_bounds
    rw [abs_sub_comm] at h2pi hpi2
    have hqR : |(q : ℝ)| ≤ 3 := by
      rw [abs_of_nonneg (Nat.cast_nonneg q)]; exact_mod_cast hq_le3
    have ht := abs_add_le ((k : ℝ) * (2 * Real.pi - fpVal (fpTwoPi : ℤ)))
      ((q : ℝ) * (Real.pi / 2 - fpVal (fpHalfPi : ℤ)))
    rw [abs_mul, abs_mul] at ht
    have hm1 := mul_le_mul hk_abs h2pi (abs_nonneg _) (by norm_num)
    have hm2 := mul_le_mul hqR hpi2 (abs_nonneg _) (by norm_num)
    have h1603 : 1600 * (1 / (fpS : ℝ)) + 3 * (1 / (fpS : ℝ)) = 1603 / (fpS : ℝ) := by ring
    linarith
  have hlip :=
    (norm_exp_ofReal_mul_I_sub_le θq (fpVal a - (k : ℝ) * (2 * Real.pi))).trans hangle_diff
  rw [hper]
  have htri : ‖fpCVal res -
        Complex.exp (((fpVal a - (k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * I)‖ ≤
      ‖fpCVal res - Complex.exp ((θq : ℂ) * I)‖ +
        ‖Complex.exp ((θq : ℂ) * I) -
          Complex.exp (((fpVal a - (k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * I)‖ := by
    simpa [sub_add_sub_cancel] using norm_add_le
      (fpCVal res - Complex.exp ((θq : ℂ) * I))
      (Complex.exp ((θq : ℂ) * I) -
        Complex.exp (((fpVal a - (k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * I))
  have h2500 : 450 / (fpS : ℝ) + 1603 / (fpS : ℝ) ≤ 2500 / (fpS : ℝ) :=
    (by ring_nf : 450 / (fpS : ℝ) + 1603 / (fpS : ℝ) = 2053 / (fpS : ℝ)) ▸
      div_le_div_of_nonneg_right (by norm_num) fpS_pos_real.le
  exact htri.trans (by linarith)

end

end Complex
