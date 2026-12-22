module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.PolynomialExp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.Real.Irrational

/-!
# Flat Exponential Cutoff, Point-Shifting, and Cantor–Franklin Dense-Set Diffeomorphisms

This module develops three reusable smooth ($C^\infty$) one-dimensional diffeomorphism tools:

1. **Flat quadratic-reciprocal exponential `Real.expNegInvSq`**:
   The smooth transition block `x ↦ if 0 < x then Real.exp (-(x ^ 2)⁻¹) else 0`, with
   polynomial–exponential differentiation (`Real.hasDerivAt_polynomial_eval_inv_mul_sq`) and
   global smoothness (`Real.contDiff_expNegInvSq`).
2. **Smooth point-shifting diffeomorphisms on `(a, b)`**:
   Given `a < b` and `x₀, y₀ ∈ Set.Ioo a b`, `Real.exists_contDiff_strictMono_point_map_Ioo`
   constructs a smooth diffeomorphism `f : ℝ → ℝ` with uniformly positive derivative
   (`∃ c > 0, ∀ x, c ≤ deriv f x`), equal to the identity outside `(a, b)`, and satisfying
   `f x₀ = y₀`.
3. **Pinned smooth Cantor–Franklin back-and-forth theorem**:
   Given countable dense subsets `A, B ⊆ (a, b)`, a finite pinned set `F ⊆ (a, b)` disjoint from
   `A`, and an initial diffeomorphism `f₀` with `∀ x ∈ F, f₀ x ∉ B`,
   `Real.exists_contDiff_strictMono_image_eq_Ioo_pinned` produces a smooth diffeomorphism `f`
   matching `f₀` on `F` and outside `(a, b)`, with `c / 2 ≤ deriv f x`, `f '' A = B`, and
   `∀ x ∈ Set.Ioo a b, f x ∈ B ↔ x ∈ A`. The unpinned version
   `Real.exists_contDiff_strictMono_image_eq_Ioo` follows for `F = ∅` and `f₀ = id`.

## Main declarations

* `Real.expNegInvSq`, `Real.expNegInvSq_def`, `Real.expNegInvSq_of_nonpos`,
  `Real.expNegInvSq_zero`, `Real.expNegInvSq_pos`, `Real.expNegInvSq_nonneg`,
  `Real.expNegInvSq_zero_iff_nonpos`, `Real.expNegInvSq_lt_one`, `Real.expNegInvSq_mem_Ioo`.
* `Real.tendsto_polynomial_inv_mul_sq_zero`, `Real.hasDerivAt_polynomial_eval_inv_mul_sq`,
  `Real.contDiff_polynomial_eval_inv_mul_sq`, `Real.contDiff_expNegInvSq`.
* `Real.exists_contDiff_strictMono_point_map_Ioo`.
* `Real.exists_contDiff_strictMono_image_eq_Ioo_pinned`,
  `Real.exists_contDiff_strictMono_image_eq_Ioo`.
* `Real.exists_contDiff_strictMono_rat_fixing_witness`,
  `Real.exists_contDiff_strictMono_rat_to_shifted_witness`,
  `Real.not_exists_pinned_image_eq_of_mem_inter`,
  `Real.not_exists_pinned_iff_of_image_mem`.

## References

* Ekaterina Pervova, *Finite-dimensional diffeological vector spaces being and not being
  coproducts*, arXiv:2212.02297 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ContDiff Polynomial

namespace Real

/-! ### 1. Flat Quadratic-Reciprocal Exponential `expNegInvSq` -/

section ExpNegInvSq

/-- Smooth flat transition block `x ↦ exp (-1 / x^2)` for `0 < x` and `0` for `x ≤ 0`. -/
def expNegInvSq (x : ℝ) : ℝ :=
  if 0 < x then Real.exp (-(x ^ 2)⁻¹) else 0

theorem expNegInvSq_def (x : ℝ) :
    expNegInvSq x = if 0 < x then Real.exp (-(x ^ 2)⁻¹) else 0 := rfl

/-- `expNegInvSq` vanishes on `(-∞, 0]`. -/
theorem expNegInvSq_of_nonpos {x : ℝ} (hx : x ≤ 0) : expNegInvSq x = 0 := by
  simp [expNegInvSq_def, not_lt.mpr hx]

@[simp]
theorem expNegInvSq_zero : expNegInvSq 0 = 0 :=
  expNegInvSq_of_nonpos le_rfl

/-- `expNegInvSq` is strictly positive on `(0, ∞)`. -/
theorem expNegInvSq_pos {x : ℝ} (hx : 0 < x) : 0 < expNegInvSq x := by
  simp [expNegInvSq_def, hx, Real.exp_pos]

/-- `expNegInvSq` is everywhere nonnegative. -/
theorem expNegInvSq_nonneg (x : ℝ) : 0 ≤ expNegInvSq x := by
  rcases le_or_gt x 0 with hx | hx
  · exact (expNegInvSq_of_nonpos hx).ge
  · exact (expNegInvSq_pos hx).le

@[simp]
theorem expNegInvSq_zero_iff_nonpos {x : ℝ} : expNegInvSq x = 0 ↔ x ≤ 0 :=
  ⟨fun h ↦ not_lt.mp fun hx ↦ (expNegInvSq_pos hx).ne' h, expNegInvSq_of_nonpos⟩

/-- `expNegInvSq` is everywhere strictly less than `1`. -/
theorem expNegInvSq_lt_one (x : ℝ) : expNegInvSq x < 1 := by
  rcases le_or_gt x 0 with hx | hx
  · rw [expNegInvSq_of_nonpos hx]
    exact zero_lt_one
  · simp [expNegInvSq_def, hx, Real.exp_lt_one_iff]

/-- For `0 < x`, `expNegInvSq x` lies in `(0, 1)`. -/
theorem expNegInvSq_mem_Ioo {x : ℝ} (hx : 0 < x) : expNegInvSq x ∈ Set.Ioo 0 1 :=
  ⟨expNegInvSq_pos hx, expNegInvSq_lt_one x⟩

/-- `p(x⁻¹) * expNegInvSq x` tends to `0` as `x → 0` for every real polynomial `p`. -/
theorem tendsto_polynomial_inv_mul_sq_zero (p : ℝ[X]) :
    Tendsto (fun x : ℝ ↦ p.eval x⁻¹ * expNegInvSq x) (𝓝 0) (𝓝 0) := by
  simp only [expNegInvSq, mul_ite, mul_zero]
  refine Tendsto.if ?_ tendsto_const_nhds
  have hlim : Tendsto (fun y : ℝ ↦ p.eval y / Real.exp (y ^ 2)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [norm_zero] using p.tendsto_div_exp_atTop.norm)
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
    have hysq : y ≤ y ^ 2 := by nlinarith
    have hexp : Real.exp y ≤ Real.exp (y ^ 2) := Real.exp_le_exp.mpr hysq
    simp only [Real.norm_eq_abs, abs_div, abs_of_pos (Real.exp_pos _)]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (Real.exp_pos y) hexp
  refine (hlim.comp tendsto_inv_nhdsGT_zero).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  simp [Real.exp_neg, div_eq_mul_inv, inv_pow]

/-- Differentiability formula for `x ↦ p(x⁻¹) * expNegInvSq x` everywhere on `ℝ`. -/
theorem hasDerivAt_polynomial_eval_inv_mul_sq (p : ℝ[X]) (x : ℝ) :
    HasDerivAt (fun x : ℝ ↦ p.eval x⁻¹ * expNegInvSq x)
      ((Polynomial.X ^ 2 * (2 * Polynomial.X * p - Polynomial.derivative p)).eval x⁻¹ *
        expNegInvSq x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [expNegInvSq_of_nonpos hx.le, mul_zero]
    refine (hasDerivAt_const x 0).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hx] with y hy
    rw [expNegInvSq_of_nonpos hy.le, mul_zero]
  · rw [expNegInvSq_zero, mul_zero, hasDerivAt_iff_tendsto_slope]
    refine ((tendsto_polynomial_inv_mul_sq_zero (p * Polynomial.X)).mono_left inf_le_left).congr
      fun y ↦ ?_
    simp [slope_def_field, div_eq_mul_inv, mul_right_comm]
  · have hp : HasDerivAt (fun y : ℝ ↦ p.eval y⁻¹)
        (p.derivative.eval x⁻¹ * (-(x ^ 2)⁻¹)) x :=
      (p.hasDerivAt x⁻¹).comp x (hasDerivAt_inv hx.ne')
    have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (-(y ^ 2)⁻¹))
        (Real.exp (-(x ^ 2)⁻¹) * (-(-(2 * x) / (x ^ 2) ^ 2))) x := by
      refine (((hasDerivAt_pow 2 x).inv (pow_ne_zero 2 hx.ne')).neg.exp).congr_deriv ?_
      simp [mul_comm]
    have hmul := hp.mul hexp
    refine (hmul.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [lt_mem_nhds hx] with y hy
      simp [expNegInvSq_def, hy]
    · simp only [expNegInvSq_def, hx, ↓reduceIte, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_ofNat]
      field_simp [hx.ne']
      ring

/-- Every polynomial–exponential product `x ↦ p(x⁻¹) * expNegInvSq x` is `C^n` for all `n : ℕ∞`. -/
theorem contDiff_polynomial_eval_inv_mul_sq {n : ℕ∞} (p : ℝ[X]) :
    ContDiff ℝ n (fun x : ℝ ↦ p.eval x⁻¹ * expNegInvSq x) := by
  apply contDiff_all_iff_nat.2 (fun m ↦ ?_) n
  induction m generalizing p with
  | zero =>
    exact contDiff_zero.2 <| Differentiable.continuous fun x ↦
      (hasDerivAt_polynomial_eval_inv_mul_sq p x).differentiableAt
  | succ m ihm =>
    rw [show ((m + 1 : ℕ) : WithTop ℕ∞) = m + 1 from rfl]
    refine contDiff_succ_iff_deriv.2
      ⟨fun x ↦ (hasDerivAt_polynomial_eval_inv_mul_sq p x).differentiableAt, by simp, ?_⟩
    convert ihm (Polynomial.X ^ 2 * (2 * Polynomial.X * p - Polynomial.derivative p)) using 2
    exact (hasDerivAt_polynomial_eval_inv_mul_sq p _).deriv

/-- `expNegInvSq` is infinitely smooth (`C^∞`) on `ℝ`. -/
@[fun_prop]
theorem contDiff_expNegInvSq : ContDiff ℝ ∞ expNegInvSq := by
  simpa using contDiff_polynomial_eval_inv_mul_sq (n := (⊤ : ℕ∞)) 1

end ExpNegInvSq

/-! ### 2. Smooth Point-Shifting Diffeomorphism on `(a, b)` -/

section PointMapIoo

private lemma exists_contDiff_strictMono_point_map_Ioo_of_lt {a b x₀ y₀ : ℝ} (ha : a < x₀)
    (hxy : x₀ < y₀) (hb : y₀ < b) :
    ∃ f : ℝ → ℝ,
      ContDiff ℝ ∞ f ∧
      (∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, c ≤ deriv f x) ∧
      StrictMono f ∧
      (∀ x : ℝ, x ∉ Set.Ioo a b → f x = x) ∧
      f x₀ = y₀ := by
  let b₁ : ContDiffBump ((a + x₀) / 2) := ⟨(x₀ - a) / 4, (x₀ - a) / 2, by linarith, by linarith⟩
  have hb₁_supp : Function.support b₁ = Set.Ioo a x₀ := by
    rw [b₁.support_eq, Real.ball_eq_Ioo]; congr 1 <;> ring
  have hb₁_zero : ∀ t : ℝ, t ∉ Set.Ioo a x₀ → b₁ t = 0 := fun t ht ↦ by
    rwa [← hb₁_supp, Function.notMem_support] at ht
  let ε : ℝ := (b - y₀) / 4
  let R : ℝ := (b - x₀) / 2
  let b₂ : ContDiffBump ((x₀ + b) / 2) :=
    ⟨R - ε, R, by dsimp [R, ε]; linarith, sub_lt_self R (by dsimp [ε]; linarith)⟩
  have hb₂_supp : Function.support b₂ = Set.Ioo x₀ b := by
    rw [b₂.support_eq, Real.ball_eq_Ioo]; congr 1 <;> dsimp only [b₂, R] <;> ring
  have hb₂_zero : ∀ t : ℝ, t ∉ Set.Ioo x₀ b → b₂ t = 0 := fun t ht ↦ by
    rwa [← hb₂_supp, Function.notMem_support] at ht
  let I₁ : ℝ := ∫ t in a..x₀, b₁ t
  have hI₁ : 0 < I₁ := by
    refine intervalIntegral.integral_pos ha b₁.continuous.continuousOn (fun t _ ↦ b₁.nonneg)
      ⟨(a + x₀) / 2, ⟨by linarith, by linarith⟩, ?_⟩
    rw [b₁.one_of_mem_closedBall (Metric.mem_closedBall_self b₁.rIn_pos.le)]; exact zero_lt_one
  let I₂ : ℝ := ∫ t in x₀..b, b₂ t
  have hI₂_gt : y₀ - x₀ < I₂ := by
    have hsub : Set.Icc (x₀ + ε) (b - ε) ⊆ Metric.closedBall ((x₀ + b) / 2) b₂.rIn := fun t ht ↦ by
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]; dsimp only [b₂, R, ε] at *
      constructor <;> linarith [ht.1, ht.2]
    have hmid : ∫ t in (x₀ + ε)..(b - ε), b₂ t = (b - ε) - (x₀ + ε) := by
      have hcongr : ∫ t in (x₀ + ε)..(b - ε), b₂ t = ∫ _ in (x₀ + ε)..(b - ε), (1 : ℝ) :=
        intervalIntegral.integral_congr fun t ht ↦ by
          rw [Set.uIcc_of_le (by dsimp only [ε]; linarith)] at ht
          exact b₂.one_of_mem_closedBall (hsub ht)
      rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_one]
    have hle : ∫ t in (x₀ + ε)..(b - ε), b₂ t ≤ I₂ :=
      intervalIntegral.integral_mono_interval (by dsimp only [ε]; linarith)
        (by dsimp only [ε]; linarith) (by dsimp only [ε]; linarith)
        (ae_of_all _ fun _ ↦ b₂.nonneg) (b₂.continuous.intervalIntegrable _ _)
    have hlen : y₀ - x₀ < (b - ε) - (x₀ + ε) := by dsimp only [ε]; linarith
    linarith
  have hI₂_pos : 0 < I₂ := lt_trans (sub_pos.mpr hxy) hI₂_gt
  let α : ℝ := (y₀ - x₀) / I₁
  let β : ℝ := (y₀ - x₀) / I₂
  have hα_pos : 0 < α := div_pos (sub_pos.mpr hxy) hI₁
  have hβ_pos : 0 < β := div_pos (sub_pos.mpr hxy) hI₂_pos
  have hβ_lt : β < 1 := (div_lt_one hI₂_pos).mpr hI₂_gt
  let ρ : ℝ → ℝ := fun t ↦ 1 + α * b₁ t - β * b₂ t
  have hρ_cd : ContDiff ℝ ∞ ρ :=
    (contDiff_const.add (contDiff_const.mul b₁.contDiff)).sub (contDiff_const.mul b₂.contDiff)
  have hρ_cont : Continuous ρ := hρ_cd.continuous
  let f : ℝ → ℝ := fun x ↦ a + ∫ t in a..x, ρ t
  have hf_deriv : ∀ x : ℝ, HasDerivAt f (ρ x) x := fun x ↦ by
    simpa only [zero_add] using (hasDerivAt_const x a).fun_add
      (intervalIntegral.integral_hasDerivAt_right (hρ_cont.intervalIntegrable a x)
        (hρ_cont.stronglyMeasurableAtFilter _ _) hρ_cont.continuousAt)
  have hf_deriv_eq : deriv f = ρ := funext fun x ↦ (hf_deriv x).deriv
  have hf_cd : ContDiff ℝ ∞ f :=
    contDiff_infty_iff_deriv.mpr ⟨fun x ↦ (hf_deriv x).differentiableAt, hf_deriv_eq ▸ hρ_cd⟩
  have hf_lb : ∀ x : ℝ, 1 - β ≤ deriv f x := fun x ↦ by
    rw [hf_deriv_eq]
    have h1 : 0 ≤ α * b₁ x := mul_nonneg hα_pos.le b₁.nonneg
    have h2 : β * b₂ x ≤ β := mul_le_of_le_one_right hβ_pos.le b₂.le_one
    dsimp only [ρ]; linarith
  have hf_sm : StrictMono f :=
    strictMono_of_deriv_pos fun x ↦ lt_of_lt_of_le (sub_pos.mpr hβ_lt) (hf_lb x)
  have hρ_int : ∀ u v : ℝ, ∫ t in u..v, ρ t =
      (v - u) + α * (∫ t in u..v, b₁ t) - β * (∫ t in u..v, b₂ t) := fun u v ↦ by
    have h1 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume u v :=
      continuous_const.intervalIntegrable _ _
    have h2 : IntervalIntegrable (fun t ↦ α * b₁ t) volume u v :=
      (continuous_const.mul b₁.continuous).intervalIntegrable _ _
    have h3 : IntervalIntegrable (fun t ↦ β * b₂ t) volume u v :=
      (continuous_const.mul b₂.continuous).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub (f := fun t ↦ 1 + α * b₁ t) (g := fun t ↦ β * b₂ t)
        (h1.add h2) h3,
      intervalIntegral.integral_add (f := fun _ ↦ (1 : ℝ)) (g := fun t ↦ α * b₁ t) h1 h2,
      intervalIntegral.integral_const, smul_eq_mul, mul_one,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hb_int_zero : ∀ (φ : ℝ → ℝ) (u v : ℝ),
      (∀ t ∈ Set.uIcc u v, φ t = 0) → ∫ t in u..v, φ t = 0 := fun φ u v h ↦ by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ 0) h, intervalIntegral.integral_zero]
  have hf_x₀ : f x₀ = y₀ := by
    have h2 : ∫ t in a..x₀, b₂ t = 0 := hb_int_zero b₂ a x₀ fun t ht ↦
      hb₂_zero t fun h ↦ absurd h.1 (not_lt.mpr (Set.uIcc_of_le ha.le ▸ ht).2)
    have hαI : α * I₁ = y₀ - x₀ := div_mul_cancel₀ _ hI₁.ne'
    simp only [f, hρ_int, h2, mul_zero, sub_zero]
    change a + (x₀ - a + α * I₁) = y₀
    linarith
  have hf_b : f b = b := by
    have h1 : ∫ t in x₀..b, b₁ t = 0 := hb_int_zero b₁ x₀ b fun t ht ↦
      hb₁_zero t fun h ↦ absurd h.2 (not_lt.mpr (Set.uIcc_of_le (hxy.trans hb).le ▸ ht).1)
    have hsplit : ∫ t in a..b, ρ t = (∫ t in a..x₀, ρ t) + ∫ t in x₀..b, ρ t :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hρ_cont.intervalIntegrable a x₀) (hρ_cont.intervalIntegrable x₀ b)).symm
    have hx₀b : ∫ t in x₀..b, ρ t = b - y₀ := by
      rw [hρ_int, h1, mul_zero, add_zero]
      change b - x₀ - β * I₂ = b - y₀
      rw [show β * I₂ = y₀ - x₀ from div_mul_cancel₀ _ hI₂_pos.ne']; ring
    simp only [f, hsplit, hx₀b]; linarith [hf_x₀]
  have hf_out : ∀ x : ℝ, x ∉ Set.Ioo a b → f x = x := fun x hx ↦ by
    rcases not_and_or.mp hx with hxa | hbx
    · have hle : x ≤ a := not_lt.mp hxa
      have h1 : ∫ t in a..x, b₁ t = 0 := hb_int_zero b₁ a x fun t ht ↦
        hb₁_zero t fun h ↦ absurd h.1 (not_lt.mpr (Set.uIcc_of_ge hle ▸ ht).2)
      have h2 : ∫ t in a..x, b₂ t = 0 := hb_int_zero b₂ a x fun t ht ↦
        hb₂_zero t fun h ↦ absurd (ha.trans h.1) (not_lt.mpr (Set.uIcc_of_ge hle ▸ ht).2)
      simp [f, hρ_int, h1, h2]
    · have hle : b ≤ x := not_lt.mp hbx
      have hsplit : ∫ t in a..x, ρ t = (∫ t in a..b, ρ t) + ∫ t in b..x, ρ t :=
        (intervalIntegral.integral_add_adjacent_intervals
          (hρ_cont.intervalIntegrable a b) (hρ_cont.intervalIntegrable b x)).symm
      have h1 : ∫ t in b..x, b₁ t = 0 := hb_int_zero b₁ b x fun t ht ↦
        hb₁_zero t fun h ↦
          absurd (h.2.trans (hxy.trans hb)) (not_lt.mpr (Set.uIcc_of_le hle ▸ ht).1)
      have h2 : ∫ t in b..x, b₂ t = 0 := hb_int_zero b₂ b x fun t ht ↦
        hb₂_zero t fun h ↦ absurd h.2 (not_lt.mpr (Set.uIcc_of_le hle ▸ ht).1)
      simp only [f, hsplit, hρ_int b x, h1, h2, mul_zero, add_zero, sub_zero]
      linarith [hf_b]
  exact ⟨f, hf_cd, ⟨1 - β, sub_pos.mpr hβ_lt, hf_lb⟩, hf_sm, hf_out, hf_x₀⟩

/-- Given `x₀, y₀ ∈ Set.Ioo a b` (in particular `a < b`), there exists a smooth diffeomorphism
`f : ℝ → ℝ` with uniformly positive derivative (`∃ c > 0, ∀ x, c ≤ deriv f x`), equal to the
identity outside `Set.Ioo a b`, and sending `x₀` to `y₀`. -/
theorem exists_contDiff_strictMono_point_map_Ioo {a b x₀ y₀ : ℝ}
    (hx₀ : x₀ ∈ Set.Ioo a b) (hy₀ : y₀ ∈ Set.Ioo a b) :
    ∃ f : ℝ → ℝ,
      ContDiff ℝ ∞ f ∧
      (∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, c ≤ deriv f x) ∧
      StrictMono f ∧
      (∀ x : ℝ, x ∉ Set.Ioo a b → f x = x) ∧
      f x₀ = y₀ := by
  rcases lt_trichotomy x₀ y₀ with hlt | rfl | hgt
  · exact exists_contDiff_strictMono_point_map_Ioo_of_lt hx₀.1 hlt hy₀.2
  · refine ⟨id, contDiff_id, ⟨1, zero_lt_one, fun x ↦ by simp⟩, strictMono_id,
      fun _ _ ↦ rfl, rfl⟩
  · obtain ⟨g, hg_cd, ⟨c, hc, hg_deriv⟩, hg_sm, hg_out, hg_map⟩ :=
      exists_contDiff_strictMono_point_map_Ioo_of_lt
        (neg_lt_neg hx₀.2) (neg_lt_neg hgt) (neg_lt_neg hy₀.1)
    let f : ℝ → ℝ := fun x ↦ -g (-x)
    have hf_cd : ContDiff ℝ ∞ f := (hg_cd.comp contDiff_neg).neg
    have hf_deriv : ∀ x : ℝ, deriv f x = deriv g (-x) := fun x ↦ by
      have hg_diff : HasDerivAt g (deriv g (-x)) (-x) :=
        (hg_cd.differentiable (by simp) (-x)).hasDerivAt
      have hcomp := (hg_diff.comp x (hasDerivAt_id x).neg).neg
      have hd := hcomp.deriv
      change deriv f x = -(deriv g (-x) * -1) at hd
      linarith
    refine ⟨f, hf_cd, ⟨c, hc, fun x ↦ (hf_deriv x).symm ▸ hg_deriv (-x)⟩, ?_, ?_, ?_⟩
    · intro u v huv
      exact neg_lt_neg (hg_sm (neg_lt_neg huv))
    · intro x hx
      have hneg : -x ∉ Set.Ioo (-b) (-a) := fun h ↦ hx ⟨by linarith [h.2], by linarith [h.1]⟩
      simp [f, hg_out (-x) hneg]
    · simp [f, hg_map]

end PointMapIoo

/-! ### 3. Pinned Smooth Cantor–Franklin Back-and-Forth Theorem -/

section CantorFranklin

private lemma bijective_of_strictMono_eq_outside_Ioo {a b : ℝ} {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_sm : StrictMono f)
    (hf_out : ∀ x : ℝ, x ∉ Set.Ioo a b → f x = x) :
    Function.Bijective f ∧ ∀ x : ℝ, f x ∈ Set.Ioo a b ↔ x ∈ Set.Ioo a b := by
  have hfa : f a = a := hf_out a (fun h ↦ lt_irrefl a h.1)
  have hfb : f b = b := hf_out b (fun h ↦ lt_irrefl b h.2)
  have hmem : ∀ x : ℝ, f x ∈ Set.Ioo a b ↔ x ∈ Set.Ioo a b := fun x ↦ by
    rw [Set.mem_Ioo, Set.mem_Ioo]
    nth_rw 1 [← hfa, ← hfb]
    rw [hf_sm.lt_iff_lt, hf_sm.lt_iff_lt]
  refine ⟨⟨hf_sm.injective, fun y ↦ ?_⟩, hmem⟩
  let m := min a (y - 1)
  let M := max b (y + 1)
  have hm_out : m ∉ Set.Ioo a b := fun h ↦ absurd h.1 (not_lt.mpr (min_le_left _ _))
  have hM_out : M ∉ Set.Ioo a b := fun h ↦ absurd h.2 (not_lt.mpr (le_max_left _ _))
  have hmM : m ≤ M := by
    rcases le_total a b with hab | hba
    · exact (min_le_left _ _).trans (hab.trans (le_max_left _ _))
    · exact (min_le_right _ _).trans (by linarith [le_max_right b (y + 1)])
  have hy_mem : y ∈ Set.Icc (f m) (f M) := by
    rw [hf_out m hm_out, hf_out M hM_out]
    exact ⟨(min_le_right _ _).trans (by linarith),
      (by linarith : y ≤ y + 1).trans (le_max_right _ _)⟩
  obtain ⟨x, -, rfl⟩ := intermediate_value_Icc hmM hf_cont.continuousOn hy_mem
  exact ⟨x, rfl⟩

private lemma exists_gap_around_notMem {a b x₀ : ℝ} (hx₀ : x₀ ∈ Set.Ioo a b)
    (S : Finset ℝ) (hS : (S : Set ℝ) ⊆ Set.Ioo a b) (hxS : x₀ ∉ S) :
    ∃ u v : ℝ, a ≤ u ∧ u < x₀ ∧ x₀ < v ∧ v ≤ b ∧ ∀ s ∈ S, s ∉ Set.Ioo u v := by
  classical
  let L : Finset ℝ := insert a (S.filter (· < x₀))
  let R : Finset ℝ := insert b (S.filter (x₀ < ·))
  let u : ℝ := L.max' (Finset.insert_nonempty _ _)
  let v : ℝ := R.min' (Finset.insert_nonempty _ _)
  have hu_ge : a ≤ u := by
    rcases Finset.mem_insert.mp (Finset.max'_mem L (Finset.insert_nonempty _ _)) with heq | hm
    · exact heq.ge
    · exact (hS (Finset.mem_filter.mp hm).1).1.le
  have hu_lt : u < x₀ := by
    rw [Finset.max'_lt_iff]; intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hx₀.1
    · exact (Finset.mem_filter.mp hz).2
  have hv_le : v ≤ b := by
    rcases Finset.mem_insert.mp (Finset.min'_mem R (Finset.insert_nonempty _ _)) with heq | hm
    · exact heq.le
    · exact (hS (Finset.mem_filter.mp hm).1).2.le
  have hv_gt : x₀ < v := by
    rw [Finset.lt_min'_iff]; intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hx₀.2
    · exact (Finset.mem_filter.mp hz).2
  refine ⟨u, v, hu_ge, hu_lt, hv_gt, hv_le, fun s hs hsv ↦ ?_⟩
  rcases lt_or_gt_of_ne (fun h : s = x₀ ↦ hxS (h ▸ hs)) with hlt | hgt
  · exact absurd hsv.1 (not_lt.mpr (Finset.le_max' L s
      (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hs, hlt⟩))))
  · exact absurd hsv.2 (not_lt.mpr (Finset.min'_le R s
      (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hs, hgt⟩))))

private lemma exists_gap_bump_perturbation {a b x₀ c : ℝ} (hc : 0 < c)
    (hx₀ : x₀ ∈ Set.Ioo a b) (S : Finset ℝ) (hS : (S : Set ℝ) ⊆ Set.Ioo a b)
    (hxS : x₀ ∉ S) (n : ℕ) :
    ∃ (ψ : ℝ → ℝ) (r ε : ℝ), 0 < r ∧ 0 < ε ∧ a ≤ x₀ - r ∧ x₀ + r ≤ b ∧ ContDiff ℝ ∞ ψ ∧
      (∀ z ∈ Set.Ioo (x₀ - r) (x₀ + r), ψ z = 1) ∧ (∀ z ∉ Set.Ioo a b, ψ z = 0) ∧
      (∀ z ∈ S, ψ z = 0) ∧ (∀ z : ℝ, |deriv ψ z| * ε ≤ (1 / 2 : ℝ) ^ (n + 2) * c) ∧
      (∀ k ≤ n + 1, ∀ z : ℝ, |iteratedDeriv k ψ z| * ε ≤ (1 / 2 : ℝ) ^ (n + 2)) := by
  obtain ⟨u, v, hua, hux, hxv, hvb, hS_out⟩ := exists_gap_around_notMem hx₀ S hS hxS
  let r₀ : ℝ := min (x₀ - u) (v - x₀)
  have hr₀ : 0 < r₀ := lt_min (sub_pos.mpr hux) (sub_pos.mpr hxv)
  let bBump : ContDiffBump x₀ := ⟨r₀ / 4, r₀ / 2, by positivity, by linarith⟩
  let ψ : ℝ → ℝ := bBump
  have hψ_cd : ContDiff ℝ ∞ ψ := bBump.contDiff
  have htsupp : tsupport ψ ⊆ Set.Ioo u v := by
    rw [bBump.tsupport_eq]
    intro z hz; rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hz; dsimp only [bBump] at hz
    have hr₀_u : r₀ ≤ x₀ - u := min_le_left _ _
    have hr₀_v : r₀ ≤ v - x₀ := min_le_right _ _
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hψ_zero_notMem_Ioo : ∀ z ∉ Set.Ioo u v, ψ z = 0 := fun z hz ↦
    by_contra fun hne ↦ hz (htsupp (subset_tsupport ψ hne))
  have hcs_iter : ∀ k : ℕ, HasCompactSupport (iteratedDeriv k ψ) := fun k ↦ by
    have hsub : tsupport (iteratedDeriv k ψ) ⊆ tsupport ψ := by
      induction k with
      | zero => simp [iteratedDeriv_zero]
      | succ k ih => rw [iteratedDeriv_succ]; exact tsupport_deriv_subset.trans ih
    exact HasCompactSupport.of_support_subset_isCompact bBump.hasCompactSupport.isCompact
      ((subset_tsupport _).trans hsub)
  have hbound_exists : ∀ k : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℝ, |iteratedDeriv k ψ z| ≤ M := fun k ↦ by
    obtain ⟨M, hM⟩ :=
      (hcs_iter k).exists_bound_of_continuous (hψ_cd.continuous_iteratedDeriv k (by simp))
    exact ⟨max 0 M, le_max_left _ _, fun z ↦
      (Real.norm_eq_abs _).symm.trans_le ((hM z).trans (le_max_right _ _))⟩
  choose M hM_nonneg hM_bound using hbound_exists
  let D : ℝ := 1 + ∑ k ∈ Finset.range (n + 2), M k
  have hD_pos : 0 < D := zero_lt_one.trans_le (le_add_of_nonneg_right
    (Finset.sum_nonneg fun k _ ↦ hM_nonneg k))
  let target : ℝ := min ((1 / 2 : ℝ) ^ (n + 2) * c) ((1 / 2 : ℝ) ^ (n + 2))
  have htarget_pos : 0 < target := lt_min (by positivity) (by positivity)
  let ε : ℝ := target / D
  have hε_pos : 0 < ε := div_pos htarget_pos hD_pos
  have hkey : ∀ k ≤ n + 1, ∀ z : ℝ, |iteratedDeriv k ψ z| * ε ≤ target := fun k hk z ↦ by
    have hMk_le : M k ≤ D := by
      have hsum := Finset.single_le_sum (fun j _ ↦ hM_nonneg j)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
      linarith
    calc |iteratedDeriv k ψ z| * ε ≤ M k * ε := mul_le_mul_of_nonneg_right (hM_bound k z) hε_pos.le
      _ ≤ D * ε := mul_le_mul_of_nonneg_right hMk_le hε_pos.le
      _ = target := mul_div_cancel₀ _ hD_pos.ne'
  refine ⟨ψ, r₀ / 4, ε, by positivity, hε_pos, ?_, ?_, hψ_cd, ?_, ?_, ?_, ?_, ?_⟩
  · have : r₀ ≤ x₀ - u := min_le_left _ _; linarith
  · have : r₀ ≤ v - x₀ := min_le_right _ _; linarith
  · intro z hz
    apply bBump.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]; dsimp only [bBump]
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  · exact fun z hz ↦ hψ_zero_notMem_Ioo z fun huv ↦ hz ⟨hua.trans_lt huv.1, huv.2.trans_le hvb⟩
  · exact fun z hz ↦ hψ_zero_notMem_Ioo z (hS_out z hz)
  · intro z; have h1 := hkey 1 (Nat.le_add_left 1 n) z; rw [iteratedDeriv_one] at h1
    exact h1.trans (min_le_left _ _)
  · exact fun k hk z ↦ (hkey k hk z).trans (min_le_right _ _)

private structure BackForthStage (a b c : ℝ) (A B : Set ℝ) (F : Finset ℝ)
    (f₀ : ℝ → ℝ) (aSeq bSeq : ℕ → ℝ) (n : ℕ) where
  fn : ℝ → ℝ
  AFin : Finset ℝ
  BFin : Finset ℝ
  fn_contDiff : ContDiff ℝ ∞ fn
  fn_deriv : ∀ x : ℝ, c * (1 / 2 + (1 / 2 : ℝ) ^ (n + 1)) ≤ deriv fn x
  fn_out : ∀ x : ℝ, x ∉ Set.Ioo a b → fn x = x
  fn_F : ∀ x ∈ F, fn x = f₀ x
  AFin_sub : (AFin : Set ℝ) ⊆ A
  BFin_sub : (BFin : Set ℝ) ⊆ B
  fn_image : fn '' (AFin : Set ℝ) = (BFin : Set ℝ)
  forth_mem : ∀ m : ℕ, 2 * m < n → aSeq m ∈ AFin
  back_mem : ∀ m : ℕ, 2 * m + 1 < n → bSeq m ∈ BFin

private lemma c_half_step_le {c : ℝ} (hc : 0 < c) (n : ℕ) :
    c * (1 / 2 + (1 / 2 : ℝ) ^ (n + 2)) ≤ c * (1 / 2 + (1 / 2 : ℝ) ^ (n + 1)) := by
  have hpow : (1 / 2 : ℝ) ^ (n + 2) ≤ (1 / 2 : ℝ) ^ (n + 1) := by
    rw [pow_succ]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (n + 1)]
  nlinarith

private lemma c_half_step_sub (c : ℝ) (n : ℕ) :
    c * (1 / 2 + (1 / 2 : ℝ) ^ (n + 1)) - (1 / 2 : ℝ) ^ (n + 2) * c =
      c * (1 / 2 + (1 / 2 : ℝ) ^ (n + 2)) := by
  rw [show n + 2 = (n + 1) + 1 by omega, pow_succ]
  ring

private def StageStepCond {a b c : ℝ} {A B : Set ℝ} {F : Finset ℝ} {f₀ : ℝ → ℝ}
    {aSeq bSeq : ℕ → ℝ} {n : ℕ} (st : BackForthStage a b c A B F f₀ aSeq bSeq n)
    (st' : BackForthStage a b c A B F f₀ aSeq bSeq (n + 1)) : Prop :=
  st.AFin ⊆ st'.AFin ∧
  st.BFin ⊆ st'.BFin ∧
  (∀ z ∈ F ∪ st.AFin, st'.fn z = st.fn z) ∧
  (∀ z : ℝ, |deriv (fun t ↦ st'.fn t - st.fn t) z| ≤ (1 / 2 : ℝ) ^ (n + 2) * c) ∧
  (∀ k ≤ n + 1, ∀ z : ℝ,
    |iteratedDeriv k (fun t ↦ st'.fn t - st.fn t) z| ≤ (1 / 2 : ℝ) ^ (n + 2))

private lemma exists_next_stage_of_no_pert {a b c : ℝ} (hc : 0 < c) {A B : Set ℝ} {F : Finset ℝ}
    {f₀ : ℝ → ℝ} {aSeq bSeq : ℕ → ℝ} {n : ℕ}
    (st : BackForthStage a b c A B F f₀ aSeq bSeq n)
    (AFin' BFin' : Finset ℝ) (hAsub : (AFin' : Set ℝ) ⊆ A) (hBsub : (BFin' : Set ℝ) ⊆ B)
    (himg : st.fn '' (AFin' : Set ℝ) = (BFin' : Set ℝ))
    (hAA : st.AFin ⊆ AFin') (hBB : st.BFin ⊆ BFin')
    (hforth : ∀ m : ℕ, 2 * m < n + 1 → aSeq m ∈ AFin')
    (hback : ∀ m : ℕ, 2 * m + 1 < n + 1 → bSeq m ∈ BFin') :
    ∃ st' : BackForthStage a b c A B F f₀ aSeq bSeq (n + 1), StageStepCond st st' := by
  refine ⟨{
    fn := st.fn, AFin := AFin', BFin := BFin', fn_contDiff := st.fn_contDiff,
    fn_deriv := fun z ↦ (c_half_step_le hc n).trans (st.fn_deriv z), fn_out := st.fn_out,
    fn_F := st.fn_F, AFin_sub := hAsub, BFin_sub := hBsub, fn_image := himg,
    forth_mem := hforth, back_mem := hback
  }, hAA, hBB, fun _ _ ↦ rfl, ?_, ?_⟩
  · intro z; simp only [sub_self, deriv_const', abs_zero]; positivity
  · intro k _ z; simp only [sub_self, iteratedDeriv_fun_const_zero, abs_zero]; positivity

private lemma exists_next_stage_of_bump_pert {a b c : ℝ} {A B : Set ℝ} {F : Finset ℝ}
    {f₀ : ℝ → ℝ} {aSeq bSeq : ℕ → ℝ} {n : ℕ}
    (st : BackForthStage a b c A B F f₀ aSeq bSeq n)
    {ψ : ℝ → ℝ} {ε δ x' y' : ℝ} (hx'A : x' ∈ A) (hy'B : y' ∈ B)
    (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_one : ψ x' = 1)
    (hψ_out : ∀ z ∉ Set.Ioo a b, ψ z = 0) (hψ_S : ∀ z ∈ F ∪ st.AFin, ψ z = 0)
    (hψ_deriv : ∀ z : ℝ, |deriv ψ z| * ε ≤ (1 / 2 : ℝ) ^ (n + 2) * c)
    (hψ_iter : ∀ k ≤ n + 1, ∀ z : ℝ, |iteratedDeriv k ψ z| * ε ≤ (1 / 2 : ℝ) ^ (n + 2))
    (hδ_lt : |δ| < ε) (hmap : st.fn x' + δ = y')
    (hforth : ∀ m : ℕ, 2 * m < n + 1 → aSeq m ∈ insert x' st.AFin)
    (hback : ∀ m : ℕ, 2 * m + 1 < n + 1 → bSeq m ∈ insert y' st.BFin) :
    ∃ st' : BackForthStage a b c A B F f₀ aSeq bSeq (n + 1), StageStepCond st st' := by
  let fn' : ℝ → ℝ := fun z ↦ st.fn z + δ * ψ z
  have hfn'_cd : ContDiff ℝ ∞ fn' := st.fn_contDiff.add (contDiff_const.mul hψ_cd)
  have hdiff_eq : (fun t ↦ fn' t - st.fn t) = fun t ↦ δ * ψ t := by ext t; simp [fn']
  have hderiv_pert : ∀ z : ℝ,
      |deriv (fun t ↦ fn' t - st.fn t) z| ≤ (1 / 2 : ℝ) ^ (n + 2) * c := fun z ↦ by
    rw [hdiff_eq, deriv_const_mul_field, abs_mul, mul_comm |δ|]
    exact (mul_le_mul_of_nonneg_left hδ_lt.le (abs_nonneg _)).trans (hψ_deriv z)
  have hiter_pert : ∀ k ≤ n + 1, ∀ z : ℝ,
      |iteratedDeriv k (fun t ↦ fn' t - st.fn t) z| ≤ (1 / 2 : ℝ) ^ (n + 2) := fun k hk z ↦ by
    rw [hdiff_eq, iteratedDeriv_const_mul_field, abs_mul, mul_comm |δ|]
    exact (mul_le_mul_of_nonneg_left hδ_lt.le (abs_nonneg _)).trans (hψ_iter k hk z)
  have hfn'_deriv : ∀ z : ℝ, c * (1 / 2 + (1 / 2 : ℝ) ^ (n + 2)) ≤ deriv fn' z := fun z ↦ by
    have hda : deriv fn' z = deriv st.fn z + deriv (fun t ↦ δ * ψ t) z :=
      deriv_add (st.fn_contDiff.differentiable (by simp) z)
        ((contDiff_const.mul hψ_cd).differentiable (by simp) z)
    have hdp := hderiv_pert z
    rw [hdiff_eq] at hdp; rw [hda, ← c_half_step_sub c n]
    linarith [st.fn_deriv z, (abs_le.mp hdp).1]
  have hfn'_agree : ∀ z ∈ F ∪ st.AFin, fn' z = st.fn z := fun z hz ↦ by simp [fn', hψ_S z hz]
  refine ⟨{
    fn := fn', AFin := insert x' st.AFin, BFin := insert y' st.BFin,
    fn_contDiff := hfn'_cd, fn_deriv := hfn'_deriv,
    fn_out := fun z hz ↦ by simp [fn', st.fn_out z hz, hψ_out z hz],
    fn_F := fun z hz ↦ by rw [hfn'_agree z (Finset.mem_union_left _ hz), st.fn_F z hz],
    AFin_sub := by rw [Finset.coe_insert]; exact Set.insert_subset hx'A st.AFin_sub,
    BFin_sub := by rw [Finset.coe_insert]; exact Set.insert_subset hy'B st.BFin_sub,
    fn_image := by
      rw [Finset.coe_insert, Finset.coe_insert, Set.image_insert_eq,
        show fn' x' = y' by simp [fn', hψ_one, hmap],
        Set.image_congr fun z hz ↦ hfn'_agree z (Finset.mem_union_right _ hz), st.fn_image],
    forth_mem := hforth, back_mem := hback
  }, Finset.subset_insert _ _, Finset.subset_insert _ _, hfn'_agree, hderiv_pert, hiter_pert⟩

private lemma exists_forth_step {a b c : ℝ} (hab : a < b) (hc : 0 < c)
    {A B : Set ℝ} (hA_sub : A ⊆ Set.Ioo a b)
    (hB_dense : ∀ u v : ℝ, a ≤ u → u < v → v ≤ b → (B ∩ Set.Ioo u v).Nonempty)
    (F : Finset ℝ) (hF_sub : (F : Set ℝ) ⊆ Set.Ioo a b) (hFA_disj : Disjoint (F : Set ℝ) A)
    {f₀ : ℝ → ℝ} (aSeq bSeq : ℕ → ℝ) (haSeq : ∀ m : ℕ, aSeq m ∈ A) {n : ℕ}
    (hn : n % 2 = 0) (st : BackForthStage a b c A B F f₀ aSeq bSeq n) :
    ∃ st' : BackForthStage a b c A B F f₀ aSeq bSeq (n + 1), StageStepCond st st' := by
  classical
  let m₀ : ℕ := n / 2; let x : ℝ := aSeq m₀; have hxA : x ∈ A := haSeq m₀
  have hback : ∀ j : ℕ, 2 * j + 1 < n + 1 → bSeq j ∈ st.BFin := fun j hj ↦ st.back_mem j (by omega)
  have hforth_ins : ∀ j : ℕ, 2 * j < n + 1 → aSeq j ∈ insert x st.AFin := fun j hj ↦ by
    rcases eq_or_lt_of_le (show 2 * j ≤ 2 * m₀ by omega) with heq | hlt
    · obtain rfl : j = m₀ := by omega
      exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (st.forth_mem j (by omega))
  by_cases hx_mem : x ∈ st.AFin
  · refine exists_next_stage_of_no_pert hc st st.AFin st.BFin st.AFin_sub st.BFin_sub
      st.fn_image Subset.rfl Subset.rfl (fun j hj ↦ ?_) hback
    rcases eq_or_lt_of_le (show 2 * j ≤ 2 * m₀ by omega) with heq | hlt
    · obtain rfl : j = m₀ := by omega
      exact hx_mem
    · exact st.forth_mem j (by omega)
  · have hx_not_FA : x ∉ F ∪ st.AFin := by
      rw [Finset.mem_union]
      rintro (hxF | hxA')
      · exact Set.disjoint_left.mp hFA_disj hxF hxA
      · exact hx_mem hxA'
    have hfn_sm : StrictMono st.fn := strictMono_of_deriv_pos fun z ↦
      lt_of_lt_of_le (by positivity) (st.fn_deriv z)
    have hfx_Ioo : st.fn x ∈ Set.Ioo a b := ((bijective_of_strictMono_eq_outside_Ioo
      st.fn_contDiff.continuous hfn_sm st.fn_out).2 x).mpr (hA_sub hxA)
    by_cases hfxB : st.fn x ∈ B
    · refine exists_next_stage_of_no_pert hc st (insert x st.AFin) (insert (st.fn x) st.BFin)
        ?_ ?_ ?_ (Finset.subset_insert _ _) (Finset.subset_insert _ _) hforth_ins
        (fun j hj ↦ Finset.mem_insert_of_mem (hback j hj))
      · rw [Finset.coe_insert]; exact Set.insert_subset hxA st.AFin_sub
      · rw [Finset.coe_insert]; exact Set.insert_subset hfxB st.BFin_sub
      · rw [Finset.coe_insert, Finset.coe_insert, Set.image_insert_eq, st.fn_image]
    · have hS_sub : ((F ∪ st.AFin : Finset ℝ) : Set ℝ) ⊆ Set.Ioo a b := by
        rw [Finset.coe_union]; exact Set.union_subset hF_sub (st.AFin_sub.trans hA_sub)
      obtain ⟨ψ, r, ε, hr, hε, -, -, hψ_cd, hψ_one, hψ_out, hψ_S, hψ_deriv, hψ_iter⟩ :=
        exists_gap_bump_perturbation hc (hA_sub hxA) (F ∪ st.AFin) hS_sub hx_not_FA n
      let w₁ : ℝ := max a (st.fn x - ε)
      let w₂ : ℝ := min b (st.fn x + ε)
      have hw₁₂ : w₁ < w₂ := lt_min (max_lt hab (by linarith [hfx_Ioo.2]))
        (max_lt (by linarith [hfx_Ioo.1]) (by linarith))
      obtain ⟨y', hy'B, hy'Ioo⟩ := hB_dense w₁ w₂ (le_max_left _ _) hw₁₂ (min_le_left _ _)
      have hy'_dist : |y' - st.fn x| < ε := by
        rw [abs_sub_lt_iff]; have h1 := le_max_right a (st.fn x - ε)
        have h2 := min_le_right b (st.fn x + ε); constructor <;> linarith [hy'Ioo.1, hy'Ioo.2]
      exact exists_next_stage_of_bump_pert st hxA hy'B hψ_cd
        (hψ_one x ⟨by linarith, by linarith⟩) hψ_out hψ_S hψ_deriv hψ_iter hy'_dist
        (by ring) hforth_ins fun j hj ↦ Finset.mem_insert_of_mem (hback j hj)

private lemma exists_back_step {a b c : ℝ} (hc : 0 < c)
    {A B : Set ℝ} (hA_sub : A ⊆ Set.Ioo a b) (hB_sub : B ⊆ Set.Ioo a b)
    (hA_dense : ∀ u v : ℝ, a ≤ u → u < v → v ≤ b → (A ∩ Set.Ioo u v).Nonempty)
    (F : Finset ℝ) (hF_sub : (F : Set ℝ) ⊆ Set.Ioo a b)
    {f₀ : ℝ → ℝ} (hf₀_F : ∀ z ∈ F, f₀ z ∉ B)
    (aSeq bSeq : ℕ → ℝ) (hbSeq : ∀ m : ℕ, bSeq m ∈ B) {n : ℕ}
    (hn : n % 2 ≠ 0) (st : BackForthStage a b c A B F f₀ aSeq bSeq n) :
    ∃ st' : BackForthStage a b c A B F f₀ aSeq bSeq (n + 1), StageStepCond st st' := by
  classical
  let m₀ : ℕ := n / 2; let y : ℝ := bSeq m₀; have hyB : y ∈ B := hbSeq m₀
  have hforth : ∀ j : ℕ, 2 * j < n + 1 → aSeq j ∈ st.AFin := fun j hj ↦ st.forth_mem j (by omega)
  have hback_ins : ∀ j : ℕ, 2 * j + 1 < n + 1 → bSeq j ∈ insert y st.BFin := fun j hj ↦ by
    rcases eq_or_lt_of_le (show 2 * j + 1 ≤ 2 * m₀ + 1 by omega) with heq | hlt
    · obtain rfl : j = m₀ := by omega
      exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (st.back_mem j (by omega))
  by_cases hy_mem : y ∈ st.BFin
  · refine exists_next_stage_of_no_pert hc st st.AFin st.BFin st.AFin_sub st.BFin_sub
      st.fn_image Subset.rfl Subset.rfl hforth fun j hj ↦ ?_
    rcases eq_or_lt_of_le (show 2 * j + 1 ≤ 2 * m₀ + 1 by omega) with heq | hlt
    · obtain rfl : j = m₀ := by omega
      exact hy_mem
    · exact st.back_mem j (by omega)
  · have hfn_sm : StrictMono st.fn := strictMono_of_deriv_pos fun z ↦
      lt_of_lt_of_le (by positivity) (st.fn_deriv z)
    have ⟨hbij, hmem_Ioo⟩ := bijective_of_strictMono_eq_outside_Ioo
      st.fn_contDiff.continuous hfn_sm st.fn_out
    obtain ⟨x₀, hx₀_eq⟩ := hbij.2 y
    have hx₀_Ioo : x₀ ∈ Set.Ioo a b := (hmem_Ioo x₀).mp (hx₀_eq ▸ hB_sub hyB)
    have hx₀_not_FA : x₀ ∉ F ∪ st.AFin := by
      rw [Finset.mem_union]
      rintro (hxF | hxA)
      · exact hf₀_F x₀ hxF (by rw [← st.fn_F x₀ hxF, hx₀_eq]; exact hyB)
      · exact hy_mem (by rw [← Finset.mem_coe, ← st.fn_image]; exact ⟨x₀, hxA, hx₀_eq⟩)
    by_cases hx₀A : x₀ ∈ A
    · refine exists_next_stage_of_no_pert hc st (insert x₀ st.AFin) (insert y st.BFin)
        ?_ ?_ ?_ (Finset.subset_insert _ _) (Finset.subset_insert _ _)
        (fun j hj ↦ Finset.mem_insert_of_mem (hforth j hj)) hback_ins
      · rw [Finset.coe_insert]; exact Set.insert_subset hx₀A st.AFin_sub
      · rw [Finset.coe_insert]; exact Set.insert_subset hyB st.BFin_sub
      · rw [Finset.coe_insert, Finset.coe_insert, Set.image_insert_eq, hx₀_eq, st.fn_image]
    · have hS_sub : ((F ∪ st.AFin : Finset ℝ) : Set ℝ) ⊆ Set.Ioo a b := by
        rw [Finset.coe_union]; exact Set.union_subset hF_sub (st.AFin_sub.trans hA_sub)
      obtain ⟨ψ, r, ε, hr, hε, ha_r, hr_b, hψ_cd, hψ_one, hψ_out, hψ_S, hψ_deriv, hψ_iter⟩ :=
        exists_gap_bump_perturbation hc hx₀_Ioo (F ∪ st.AFin) hS_sub hx₀_not_FA n
      obtain ⟨η, hη, hη_bound⟩ :=
        Metric.continuousAt_iff.mp st.fn_contDiff.continuous.continuousAt ε hε
      let ρ : ℝ := min r η; have hρ : 0 < ρ := lt_min hr hη
      have hρ_le_r : ρ ≤ r := min_le_left _ _; have hρ_le_η : ρ ≤ η := min_le_right _ _
      obtain ⟨x', hx'A, hx'Ioo⟩ :=
        hA_dense (x₀ - ρ) (x₀ + ρ) (by linarith) (by linarith) (by linarith)
      have hx'_dist : |x' - x₀| < η := by
        rw [abs_sub_lt_iff]; constructor <;> linarith [hx'Ioo.1, hx'Ioo.2]
      have hfx'_dist : |y - st.fn x'| < ε := by
        have hdist := hη_bound (by simpa [Real.dist_eq] using hx'_dist)
        rw [Real.dist_eq, hx₀_eq, abs_sub_comm] at hdist; exact hdist
      exact exists_next_stage_of_bump_pert st hx'A hyB hψ_cd
        (hψ_one x' ⟨by linarith [hx'Ioo.1], by linarith [hx'Ioo.2]⟩)
        hψ_out hψ_S hψ_deriv hψ_iter hfx'_dist (by ring)
        (fun j hj ↦ Finset.mem_insert_of_mem (hforth j hj)) hback_ins

private lemma exists_limit_of_backForthSeq {a b c : ℝ} {A B : Set ℝ} {F : Finset ℝ}
    {f₀ : ℝ → ℝ} (hf₀_cd : ContDiff ℝ ∞ f₀) (hc : 0 < c) (hf₀_deriv : ∀ x : ℝ, c ≤ deriv f₀ x)
    {aSeq bSeq : ℕ → ℝ} (haSeq : Set.range aSeq = A) (hbSeq : Set.range bSeq = B)
    (seq : ∀ n : ℕ, BackForthStage a b c A B F f₀ aSeq bSeq n)
    (hinit : (seq 0).fn = f₀)
    (hstep_prop : ∀ n : ℕ, StageStepCond (seq n) (seq (n + 1))) :
    ∃ f : ℝ → ℝ,
      ContDiff ℝ ∞ f ∧ (∀ x : ℝ, c / 2 ≤ deriv f x) ∧ StrictMono f ∧ Function.Bijective f ∧
      (∀ x : ℝ, x ∉ Set.Ioo a b → f x = x) ∧ (∀ x ∈ F, f x = f₀ x) ∧
      f '' A = B ∧ (∀ x ∈ Set.Ioo a b, f x ∈ B ↔ x ∈ A) := by
  let g : ℕ → ℝ → ℝ := fun n x ↦ (seq (n + 1)).fn x - (seq n).fn x
  have hfn_eq_sum : ∀ (n : ℕ) (x : ℝ), (seq n).fn x = f₀ x + ∑ i ∈ Finset.range n, g i x := by
    intro n x; induction n with
    | zero => simp [hinit]
    | succ n ih => rw [Finset.sum_range_succ, ← add_assoc, ← ih]; simp [g]
  have hg_cd : ∀ n : ℕ, ContDiff ℝ ∞ (g n) := fun n ↦
    (seq (n + 1)).fn_contDiff.sub (seq n).fn_contDiff
  have hsummable_half : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 2)) := by
    have hEq : (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 2)) =
        fun n : ℕ ↦ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ n := by ext n; rw [pow_add]; norm_num; ring
    rw [hEq]; exact summable_geometric_two.mul_left _
  have hg_iter_bound : ∀ k : ℕ, ∀ᶠ n : ℕ in (Filter.cofinite : Filter ℕ),
      ∀ x : ℝ, ‖iteratedFDeriv ℝ k (g n) x‖ ≤ (1 / 2 : ℝ) ^ (n + 2) := fun k ↦ by
    rw [Nat.cofinite_eq_atTop, Filter.eventually_atTop]
    refine ⟨k, fun n hn x ↦ ?_⟩
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
    exact (hstep_prop n).2.2.2.2 k (hn.trans (Nat.le_succ n)) x
  have hsum_cd : ContDiff ℝ ∞ (fun x : ℝ ↦ ∑' n : ℕ, g n x) :=
    contDiff_tsum_of_eventually hg_cd (fun _ _ ↦ hsummable_half) fun k _ ↦ hg_iter_bound k
  let f : ℝ → ℝ := fun x ↦ f₀ x + ∑' n : ℕ, g n x
  have hf_cd : ContDiff ℝ ∞ f := hf₀_cd.add hsum_cd
  have hg_summable : ∀ x : ℝ, Summable (fun n : ℕ ↦ g n x) := fun x ↦
    Summable.of_norm_bounded hsummable_half fun n ↦ by
      rw [Real.norm_eq_abs]
      simpa only [iteratedDeriv_zero] using (hstep_prop n).2.2.2.2 0 (Nat.zero_le _) x
  have hf_tendsto : ∀ x : ℝ, Tendsto (fun n : ℕ ↦ (seq n).fn x) atTop (𝓝 (f x)) := fun x ↦ by
    simpa only [hfn_eq_sum] using tendsto_const_nhds.add (hg_summable x).hasSum.tendsto_sum_nat
  have hsummable_c : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 2) * c) :=
    hsummable_half.mul_right c
  have htsum_c : ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 2) * c = c / 2 := by
    have hEq : (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 2) * c) =
        fun n : ℕ ↦ (c / 4) * (1 / 2 : ℝ) ^ n := by ext n; rw [pow_add]; norm_num; ring
    rw [hEq, tsum_mul_left, tsum_geometric_two]; ring
  have hf_deriv : ∀ x : ℝ, c / 2 ≤ deriv f x := fun x ↦ by
    have hda : deriv f x = deriv f₀ x + deriv (fun t ↦ ∑' n : ℕ, g n t) x :=
      deriv_add (hf₀_cd.differentiable (by simp) x) (hsum_cd.differentiable (by simp) x)
    have hds : deriv (fun t ↦ ∑' n : ℕ, g n t) x = ∑' n : ℕ, deriv (g n) x :=
      deriv_tsum_apply hsummable_c (fun n ↦ (hg_cd n).differentiable (by simp))
        (fun n y ↦ by rw [Real.norm_eq_abs]; exact (hstep_prop n).2.2.2.1 y) (hg_summable 0) x
    have hsum_norm : Summable fun n : ℕ ↦ ‖deriv (g n) x‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun n ↦ by rw [Real.norm_eq_abs]; exact (hstep_prop n).2.2.2.1 x) hsummable_c
    have habs_sum : |∑' n : ℕ, deriv (g n) x| ≤ c / 2 := by
      have hnorm : ‖∑' n : ℕ, deriv (g n) x‖ ≤ ∑' n : ℕ, ‖deriv (g n) x‖ :=
        norm_tsum_le_tsum_norm hsum_norm
      rw [Real.norm_eq_abs] at hnorm
      exact hnorm.trans (le_trans (Summable.tsum_le_tsum
        (fun n ↦ by rw [Real.norm_eq_abs]; exact (hstep_prop n).2.2.2.1 x)
        hsum_norm hsummable_c) htsum_c.le)
    rw [hda, hds]; linarith [hf₀_deriv x, (abs_le.mp habs_sum).1]
  have hf_sm : StrictMono f :=
    strictMono_of_deriv_pos fun x ↦ lt_of_lt_of_le (by positivity) (hf_deriv x)
  have hf_out : ∀ x : ℝ, x ∉ Set.Ioo a b → f x = x := fun x hx ↦
    tendsto_nhds_unique (hf_tendsto x) (tendsto_const_nhds.congr fun n ↦ ((seq n).fn_out x hx).symm)
  have hf_bij : Function.Bijective f :=
    (bijective_of_strictMono_eq_outside_Ioo hf_cd.continuous hf_sm hf_out).1
  have hf_F : ∀ x ∈ F, f x = f₀ x := fun x hx ↦
    tendsto_nhds_unique (hf_tendsto x) (tendsto_const_nhds.congr fun n ↦ ((seq n).fn_F x hx).symm)
  have hAFin_mono : ∀ {m n : ℕ}, m ≤ n → (seq m).AFin ⊆ (seq n).AFin := fun {m n} hmn ↦ by
    induction hmn with
    | refl => exact Subset.rfl
    | @step k _ ih => exact ih.trans (hstep_prop k).1
  have hfn_stable_AFin : ∀ (N : ℕ) {x : ℝ}, x ∈ (seq N).AFin → f x = (seq N).fn x := fun N x hx ↦ by
    have hconst : ∀ k : ℕ, (seq (k + N)).fn x = (seq N).fn x := fun k ↦ by
      induction k with
      | zero => rw [Nat.zero_add]
      | succ k ih =>
        rw [Nat.succ_add, ← ih]
        exact (hstep_prop (k + N)).2.2.1 x
          (Finset.mem_union_right _ (hAFin_mono (Nat.le_add_left N k) hx))
    exact tendsto_nhds_unique ((hf_tendsto x).comp (tendsto_add_atTop_nat N))
      (tendsto_const_nhds.congr fun k ↦ (hconst k).symm)
  have hf_image : f '' A = B := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro y ⟨x, hxA, rfl⟩
      obtain ⟨m, rfl⟩ := haSeq ▸ hxA
      have hm_mem : aSeq m ∈ (seq (2 * m + 1)).AFin :=
        (seq (2 * m + 1)).forth_mem m (Nat.lt_succ_self _)
      rw [hfn_stable_AFin (2 * m + 1) hm_mem]
      apply (seq (2 * m + 1)).BFin_sub
      rw [← (seq (2 * m + 1)).fn_image]; exact ⟨aSeq m, hm_mem, rfl⟩
    · intro y hyB
      obtain ⟨m, rfl⟩ := hbSeq ▸ hyB
      have hm_mem : bSeq m ∈ (seq (2 * m + 2)).BFin := (seq (2 * m + 2)).back_mem m (by omega)
      rw [← Finset.mem_coe, ← (seq (2 * m + 2)).fn_image] at hm_mem
      obtain ⟨x, hx_mem, hfx_eq⟩ := hm_mem
      refine ⟨x, (seq (2 * m + 2)).AFin_sub hx_mem, ?_⟩
      rw [hfn_stable_AFin (2 * m + 2) hx_mem, hfx_eq]
  have hf_iff : ∀ x ∈ Set.Ioo a b, f x ∈ B ↔ x ∈ A := fun x _ ↦
    ⟨fun hfx ↦ by
      obtain ⟨x', hx'A, hx'_eq⟩ := hf_image ▸ hfx
      exact (hf_sm.injective hx'_eq) ▸ hx'A,
     fun hxA ↦ hf_image ▸ ⟨x, hxA, rfl⟩⟩
  exact ⟨f, hf_cd, hf_deriv, hf_sm, hf_bij, hf_out, hf_F, hf_image, hf_iff⟩

/-- **Pinned Smooth Cantor–Franklin Back-and-Forth Theorem**: given `a < b`, countable dense
subsets `A, B ⊆ Set.Ioo a b`, a finite pinned set `F ⊆ Set.Ioo a b` disjoint from `A`, and an
initial smooth diffeomorphism `f₀` with `c ≤ deriv f₀ x` (`0 < c`), `f₀ x = x` outside `(a, b)`,
and `f₀ x ∉ B` for `x ∈ F`, there exists a smooth diffeomorphism `f : ℝ → ℝ` with
`c / 2 ≤ deriv f x`, `StrictMono f`, `Function.Bijective f`, `f x = x` outside `(a, b)`,
`f x = f₀ x` on `F`, `f '' A = B`, and `∀ x ∈ Set.Ioo a b, f x ∈ B ↔ x ∈ A`. -/
theorem exists_contDiff_strictMono_image_eq_Ioo_pinned {a b c : ℝ} (hab : a < b)
    {A B : Set ℝ} (hA_sub : A ⊆ Set.Ioo a b) (hB_sub : B ⊆ Set.Ioo a b)
    (hA_count : A.Countable) (hB_count : B.Countable)
    (hA_dense : ∀ u v : ℝ, a ≤ u → u < v → v ≤ b → (A ∩ Set.Ioo u v).Nonempty)
    (hB_dense : ∀ u v : ℝ, a ≤ u → u < v → v ≤ b → (B ∩ Set.Ioo u v).Nonempty)
    (F : Finset ℝ) (hF_sub : (F : Set ℝ) ⊆ Set.Ioo a b) (hFA_disj : Disjoint (F : Set ℝ) A)
    {f₀ : ℝ → ℝ} (hf₀_cd : ContDiff ℝ ∞ f₀) (hc : 0 < c)
    (hf₀_deriv : ∀ x : ℝ, c ≤ deriv f₀ x) (hf₀_eq : ∀ x : ℝ, x ∉ Set.Ioo a b → f₀ x = x)
    (hf₀_F : ∀ x ∈ F, f₀ x ∉ B) :
    ∃ f : ℝ → ℝ,
      ContDiff ℝ ∞ f ∧
      (∀ x : ℝ, c / 2 ≤ deriv f x) ∧
      StrictMono f ∧
      Function.Bijective f ∧
      (∀ x : ℝ, x ∉ Set.Ioo a b → f x = x) ∧
      (∀ x ∈ F, f x = f₀ x) ∧
      f '' A = B ∧
      (∀ x ∈ Set.Ioo a b, f x ∈ B ↔ x ∈ A) := by
  have hA_ne : A.Nonempty := by obtain ⟨x, hx, -⟩ := hA_dense a b le_rfl hab le_rfl; exact ⟨x, hx⟩
  have hB_ne : B.Nonempty := by obtain ⟨y, hy, -⟩ := hB_dense a b le_rfl hab le_rfl; exact ⟨y, hy⟩
  obtain ⟨aSeq, haSeq⟩ := hA_count.exists_eq_range hA_ne
  obtain ⟨bSeq, hbSeq⟩ := hB_count.exists_eq_range hB_ne
  have haSeq_mem : ∀ m : ℕ, aSeq m ∈ A := fun m ↦ haSeq ▸ Set.mem_range_self m
  have hbSeq_mem : ∀ m : ℕ, bSeq m ∈ B := fun m ↦ hbSeq ▸ Set.mem_range_self m
  let st₀ : BackForthStage a b c A B F f₀ aSeq bSeq 0 := {
    fn := f₀, AFin := ∅, BFin := ∅, fn_contDiff := hf₀_cd,
    fn_deriv := fun x ↦ by
      have h1 : (1 / 2 + (1 / 2 : ℝ) ^ (0 + 1)) = 1 := by norm_num
      rw [h1, mul_one]; exact hf₀_deriv x,
    fn_out := hf₀_eq, fn_F := fun _ _ ↦ rfl, AFin_sub := by simp, BFin_sub := by simp,
    fn_image := by simp, forth_mem := fun _ hm ↦ absurd hm (Nat.not_lt_zero _),
    back_mem := fun _ hm ↦ absurd hm (Nat.not_lt_zero _)
  }
  have hstep_all : ∀ n (st : BackForthStage a b c A B F f₀ aSeq bSeq n),
      ∃ st' : BackForthStage a b c A B F f₀ aSeq bSeq (n + 1), StageStepCond st st' := fun n st ↦ by
    by_cases hn : n % 2 = 0
    · exact exists_forth_step hab hc hA_sub hB_dense F hF_sub hFA_disj aSeq bSeq haSeq_mem hn st
    · exact exists_back_step hc hA_sub hB_sub hA_dense F hF_sub hf₀_F aSeq bSeq hbSeq_mem hn st
  let seq : ∀ n : ℕ, BackForthStage a b c A B F f₀ aSeq bSeq n :=
    Nat.rec st₀ fun n st ↦ Classical.choose (hstep_all n st)
  exact exists_limit_of_backForthSeq hf₀_cd hc hf₀_deriv haSeq.symm hbSeq.symm seq rfl
    fun n ↦ Classical.choose_spec (hstep_all n (seq n))

/-- **Unpinned Smooth Cantor–Franklin Theorem on `(a, b)`**: given `a < b` and countable dense
subsets `A, B ⊆ Set.Ioo a b`, there exists a smooth diffeomorphism `f : ℝ → ℝ` with
`1 / 2 ≤ deriv f x`, `StrictMono f`, `Function.Bijective f`, `f x = x` outside `(a, b)`,
`f '' A = B`, and `∀ x ∈ Set.Ioo a b, f x ∈ B ↔ x ∈ A`. -/
theorem exists_contDiff_strictMono_image_eq_Ioo {a b : ℝ} (hab : a < b)
    {A B : Set ℝ} (hA_sub : A ⊆ Set.Ioo a b) (hB_sub : B ⊆ Set.Ioo a b)
    (hA_count : A.Countable) (hB_count : B.Countable)
    (hA_dense : ∀ u v : ℝ, a ≤ u → u < v → v ≤ b → (A ∩ Set.Ioo u v).Nonempty)
    (hB_dense : ∀ u v : ℝ, a ≤ u → u < v → v ≤ b → (B ∩ Set.Ioo u v).Nonempty) :
    ∃ f : ℝ → ℝ,
      ContDiff ℝ ∞ f ∧
      (∀ x : ℝ, (1 / 2 : ℝ) ≤ deriv f x) ∧
      StrictMono f ∧
      Function.Bijective f ∧
      (∀ x : ℝ, x ∉ Set.Ioo a b → f x = x) ∧
      f '' A = B ∧
      (∀ x ∈ Set.Ioo a b, f x ∈ B ↔ x ∈ A) := by
  obtain ⟨f, hf_cd, hf_deriv, hf_sm, hf_bij, hf_out, -, hf_img, hf_iff⟩ :=
    exists_contDiff_strictMono_image_eq_Ioo_pinned hab hA_sub hB_sub hA_count hB_count
      hA_dense hB_dense ∅ (by simp) (by simp) contDiff_id zero_lt_one (fun _ ↦ by simp)
      (fun _ _ ↦ rfl) (fun _ hx ↦ by simp at hx)
  refine ⟨f, hf_cd, ?_, hf_sm, hf_bij, hf_out, hf_img, hf_iff⟩
  simpa using hf_deriv

end CantorFranklin

/-! ### 4. Concrete Rational-Preserving, Shifted-Rational, and Sharpness Witnesses -/

section Witnesses

private lemma rat_Ioo_countable :
    (Set.range ((↑) : ℚ → ℝ) ∩ Set.Ioo (0 : ℝ) 1).Countable :=
  (Set.countable_range _).mono Set.inter_subset_left

private lemma rat_Ioo_dense (u v : ℝ) (hu : (0 : ℝ) ≤ u) (huv : u < v) (hv : v ≤ 1) :
    ((Set.range ((↑) : ℚ → ℝ) ∩ Set.Ioo (0 : ℝ) 1) ∩ Set.Ioo u v).Nonempty := by
  obtain ⟨q, hqu, hqv⟩ := exists_rat_btwn huv
  exact ⟨q, ⟨⟨q, rfl⟩, hu.trans_lt hqu, hqv.trans_le hv⟩, hqu, hqv⟩

/-- Concrete witness: there exists a nontrivial smooth (`C^∞`) diffeomorphism `f : ℝ → ℝ` equal
to the identity outside `(0, 1)`, with `StrictMono f`, `Function.Bijective f`, preserving
`ℚ ∩ (0, 1)` setwise, and mapping the irrational point `√2 / 2` to `√2 / 3` (so `f ≠ id`). -/
theorem exists_contDiff_strictMono_rat_fixing_witness :
    ∃ f : ℝ → ℝ,
      ContDiff ℝ ∞ f ∧
      (∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, c ≤ deriv f x) ∧
      StrictMono f ∧
      Function.Bijective f ∧
      (∀ x : ℝ, x ∉ Set.Ioo (0 : ℝ) 1 → f x = x) ∧
      f '' (Set.range ((↑) : ℚ → ℝ) ∩ Set.Ioo (0 : ℝ) 1) =
        Set.range ((↑) : ℚ → ℝ) ∩ Set.Ioo (0 : ℝ) 1 ∧
      f (√2 / 2) = √2 / 3 := by
  have hsqrt_pos : 0 < √2 := Real.sqrt_pos.mpr zero_lt_two
  have hsqrt_lt : √2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hx₀_mem : √2 / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by positivity, by linarith⟩
  have hy₀_mem : √2 / 3 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by positivity, by linarith⟩
  obtain ⟨f₀, hf₀_cd, ⟨c, hc, hf₀_deriv⟩, _, hf₀_out, hf₀_map⟩ :=
    exists_contDiff_strictMono_point_map_Ioo hx₀_mem hy₀_mem
  have hirr₂ : Irrational (√2 / 2) :=
    irrational_div_natCast_iff.mpr ⟨by norm_num, irrational_sqrt_two⟩
  have hirr₃ : Irrational (√2 / 3) :=
    irrational_div_natCast_iff.mpr ⟨by norm_num, irrational_sqrt_two⟩
  have hdisj : Disjoint (({√2 / 2} : Finset ℝ) : Set ℝ)
      (Set.range ((↑) : ℚ → ℝ) ∩ Set.Ioo (0 : ℝ) 1) := by
    rw [Finset.coe_singleton, Set.disjoint_singleton_left]
    rintro ⟨⟨q, hq⟩, -⟩; exact hirr₂ ⟨q, hq⟩
  have hf₀_F : ∀ x ∈ ({√2 / 2} : Finset ℝ),
      f₀ x ∉ Set.range ((↑) : ℚ → ℝ) ∩ Set.Ioo (0 : ℝ) 1 := fun x hx ↦ by
    rw [Finset.mem_singleton] at hx; subst hx; rw [hf₀_map]
    rintro ⟨⟨q, hq⟩, -⟩; exact hirr₃ ⟨q, hq⟩
  obtain ⟨f, hf_cd, hf_deriv, hf_sm, hf_bij, hf_out, hf_F, hf_img, _⟩ :=
    exists_contDiff_strictMono_image_eq_Ioo_pinned (zero_lt_one' ℝ)
      Set.inter_subset_right Set.inter_subset_right rat_Ioo_countable rat_Ioo_countable
      rat_Ioo_dense rat_Ioo_dense ({√2 / 2} : Finset ℝ) (by simp [hx₀_mem]) hdisj
      hf₀_cd hc hf₀_deriv hf₀_out hf₀_F
  refine ⟨f, hf_cd, ⟨c / 2, half_pos hc, hf_deriv⟩, hf_sm, hf_bij, hf_out, hf_img, ?_⟩
  rw [hf_F (√2 / 2) (Finset.mem_singleton_self _), hf₀_map]

/-- Concrete witness: there exists a smooth (`C^∞`) diffeomorphism `f : ℝ → ℝ` equal to the
identity outside `(0, 1)` with `1 / 2 ≤ deriv f x` everywhere that maps `ℚ ∩ (0, 1)` onto the
irrational translate `(ℚ + √2) ∩ (0, 1)`. -/
theorem exists_contDiff_strictMono_rat_to_shifted_witness :
    ∃ f : ℝ → ℝ,
      ContDiff ℝ ∞ f ∧
      (∀ x : ℝ, (1 / 2 : ℝ) ≤ deriv f x) ∧
      StrictMono f ∧
      Function.Bijective f ∧
      (∀ x : ℝ, x ∉ Set.Ioo (0 : ℝ) 1 → f x = x) ∧
      f '' (Set.range ((↑) : ℚ → ℝ) ∩ Set.Ioo (0 : ℝ) 1) =
        Set.range (fun q : ℚ ↦ (q : ℝ) + √2) ∩ Set.Ioo (0 : ℝ) 1 := by
  let B : Set ℝ := Set.range (fun q : ℚ ↦ (q : ℝ) + √2) ∩ Set.Ioo (0 : ℝ) 1
  have hB_count : B.Countable := (Set.countable_range _).mono Set.inter_subset_left
  have hB_dense : ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 → (B ∩ Set.Ioo u v).Nonempty := by
    intro u v hu huv hv
    obtain ⟨q, hqu, hqv⟩ := exists_rat_btwn (sub_lt_sub_right huv (√2))
    have h1 : u < (q : ℝ) + √2 := by linarith
    have h2 : (q : ℝ) + √2 < v := by linarith
    exact ⟨(q : ℝ) + √2, ⟨⟨q, rfl⟩, hu.trans_lt h1, h2.trans_le hv⟩, h1, h2⟩
  obtain ⟨f, hf_cd, hf_deriv, hf_sm, hf_bij, hf_out, hf_img, -⟩ :=
    exists_contDiff_strictMono_image_eq_Ioo (zero_lt_one' ℝ)
      Set.inter_subset_right Set.inter_subset_right rat_Ioo_countable hB_count
      rat_Ioo_dense hB_dense
  exact ⟨f, hf_cd, hf_deriv, hf_sm, hf_bij, hf_out, hf_img⟩

/-- Sharpness counterexample for `Disjoint (F : Set ℝ) A` in
`exists_contDiff_strictMono_image_eq_Ioo_pinned`: when `x₀ = 1 / 2 ∈ F ∩ A` and
`f₀ (1 / 2) = 1 / 2 ∉ (ℚ + √2) ∩ (0, 1)`, no map fixing `1 / 2` can map `A` onto `B`. -/
theorem not_exists_pinned_image_eq_of_mem_inter :
    ¬ ∃ f : ℝ → ℝ,
      f (1 / 2 : ℝ) = (1 / 2 : ℝ) ∧
      f '' (Set.range ((↑) : ℚ → ℝ) ∩ Set.Ioo (0 : ℝ) 1) =
        Set.range (fun q : ℚ ↦ (q : ℝ) + √2) ∩ Set.Ioo (0 : ℝ) 1 := by
  rintro ⟨f, hf_pin, hf_img⟩
  have hmemA : (1 / 2 : ℝ) ∈ Set.range ((↑) : ℚ → ℝ) ∩ Set.Ioo (0 : ℝ) 1 :=
    ⟨⟨1 / 2, by norm_num⟩, by norm_num, by norm_num⟩
  have hmemB : (1 / 2 : ℝ) ∈ Set.range (fun q : ℚ ↦ (q : ℝ) + √2) ∩ Set.Ioo (0 : ℝ) 1 := by
    rw [← hf_img, ← hf_pin]; exact ⟨1 / 2, hmemA, rfl⟩
  obtain ⟨⟨q, hq⟩, -⟩ := hmemB
  exact (irrational_sqrt_two.ratCast_add q) ⟨1 / 2, by norm_num [hq]⟩

/-- Sharpness counterexample for `∀ x ∈ F, f₀ x ∉ B` in
`exists_contDiff_strictMono_image_eq_Ioo_pinned`: when `x₀ = √2 / 2 ∈ F \ A` and
`f₀ (√2 / 2) = 1 / 2 ∈ ℚ ∩ (0, 1)`, no map fixing `√2 / 2 ↦ 1 / 2` can satisfy
`∀ x ∈ Set.Ioo 0 1, f x ∈ ℚ ∩ (0, 1) ↔ x ∈ ℚ ∩ (0, 1)`. -/
theorem not_exists_pinned_iff_of_image_mem :
    ¬ ∃ f : ℝ → ℝ,
      f (√2 / 2) = (1 / 2 : ℝ) ∧
      ∀ x ∈ Set.Ioo (0 : ℝ) 1,
        (f x ∈ Set.range ((↑) : ℚ → ℝ) ∩ Set.Ioo (0 : ℝ) 1 ↔
          x ∈ Set.range ((↑) : ℚ → ℝ) ∩ Set.Ioo (0 : ℝ) 1) := by
  rintro ⟨f, hf_pin, hf_iff⟩
  have hsqrt_pos : 0 < √2 := Real.sqrt_pos.mpr zero_lt_two
  have hsqrt_lt : √2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hx₀ : √2 / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by positivity, by linarith⟩
  have hmemB : f (√2 / 2) ∈ Set.range ((↑) : ℚ → ℝ) ∩ Set.Ioo (0 : ℝ) 1 := by
    rw [hf_pin]; exact ⟨⟨1 / 2, by norm_num⟩, by norm_num, by norm_num⟩
  obtain ⟨⟨q, hq⟩, -⟩ := (hf_iff (√2 / 2) hx₀).mp hmemB
  exact (irrational_div_natCast_iff.mpr ⟨by norm_num, irrational_sqrt_two⟩) ⟨q, hq⟩

end Witnesses

end Real

