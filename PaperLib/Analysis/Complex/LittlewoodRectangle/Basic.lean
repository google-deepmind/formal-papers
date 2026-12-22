module

public import PaperLib.Analysis.Complex.ArgumentLift
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Complex.Rectangle
public import TauCeti.Analysis.Meromorphic.Counting.Basic

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.Analytic.IsolatedZeros
import TauCeti.Analysis.Analytic.Order
import TauCeti.Analysis.Contour.Argument.Lift
import TauCeti.Analysis.Contour.Argument.Rectangle.Basic
import TauCeti.Analysis.Contour.LogDerivFTC

/-!
# Continuous Argument Variation and the Rectangle Argument Principle

This module develops algebraic and variation utilities on `Complex.IsArgLift`
(`PaperLib/Analysis/Complex/ArgumentLift.lean`), logarithmic derivative contour integrals along
`C¹` segments, and the continuous-argument rectangle argument principle.

## Main declarations

* `Complex.IsArgLift.mono`, `Complex.IsArgLift.congr`, `Complex.IsArgLift.add_const`,
  `Complex.IsArgLift.const_mul`, `Complex.IsArgLift.mul`, `Complex.IsArgLift.div`,
  `Complex.IsArgLift.conj`, `Complex.IsArgLift.pow`, `Complex.isArgLift_prod_pow`,
  `Complex.IsArgLift.sub_eq`
* `Complex.isArgLift_arg_of_mapsTo_slitPlane`, `Complex.isArgLift_exp_ofReal_mul_I`
* `Complex.abs_sub_argLift_lt_pi_of_mem_ball`,
  `Complex.abs_sub_argLift_le_pi_of_re_div_nonneg`
* `Complex.integral_logDeriv_eq_ofReal_log_sub_add_argLift_mul_I`,
  `Complex.im_integral_logDeriv_eq_argLift_sub`, `Complex.re_integral_logDeriv_eq_log_norm_sub`
* `Complex.im_integral_logDeriv_horiz`, `Complex.im_integral_logDeriv_vert`,
  `Complex.two_pi_mul_zeroCount_rectangle_eq`

## References

* Arindam Roy, Kevin You, *Non-zero values of a family of approximations of a class of
  $L$-functions*, arXiv:2411.08364 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped Interval Real

namespace Complex

/-! ### 1. Algebra and Variation Bounds for `Complex.IsArgLift` -/

/-- Restricting to a sub-interval preserves `Complex.IsArgLift`. -/
theorem IsArgLift.mono {g : ℝ → ℂ} {a b c d : ℝ} {θ : ℝ → ℝ}
    (h : IsArgLift g a b θ) (hsub : Icc c d ⊆ Icc a b) :
    IsArgLift g c d θ :=
  ⟨h.1.mono hsub, fun t ht ↦ h.2 t (hsub ht)⟩

/-- Pointwise agreement on `[a, b]` preserves `Complex.IsArgLift`. -/
theorem IsArgLift.congr {g₁ g₂ : ℝ → ℂ} {a b : ℝ} {θ : ℝ → ℝ}
    (h : IsArgLift g₁ a b θ) (heq : ∀ t ∈ Icc a b, g₁ t = g₂ t) :
    IsArgLift g₂ a b θ :=
  ⟨h.1, fun t ht ↦ heq t ht ▸ h.2 t ht⟩

/-- Adding a constant `k : ℝ` to a continuous argument lift shifts values by `exp (k * I)`. -/
theorem IsArgLift.add_const {g : ℝ → ℂ} {a b : ℝ} {θ : ℝ → ℝ}
    (h : IsArgLift g a b θ) (k : ℝ) :
    IsArgLift (fun t ↦ g t * Complex.exp ((k : ℂ) * I)) a b (fun t ↦ θ t + k) := by
  refine ⟨h.1.add continuousOn_const, fun t ht ↦ ?_⟩
  dsimp only
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  conv_lhs => rw [h.2 t ht]
  push_cast
  rw [add_mul, Complex.exp_add, mul_assoc]

/-- Multiplying `g` by a constant `c` admits the shifted lift `θ + c.arg`. -/
theorem IsArgLift.const_mul {g : ℝ → ℂ} {a b : ℝ} {θ : ℝ → ℝ}
    (h : IsArgLift g a b θ) (c : ℂ) :
    IsArgLift (fun t ↦ c * g t) a b (fun t ↦ θ t + c.arg) := by
  refine ⟨h.1.add continuousOn_const, fun t ht ↦ ?_⟩
  dsimp only
  rw [norm_mul, Complex.ofReal_mul]
  conv_lhs => rw [h.2 t ht, ← Complex.norm_mul_exp_arg_mul_I c]
  push_cast
  rw [add_mul, Complex.exp_add]
  ring

/-- Multiplying two functions with continuous argument lifts adds their argument lifts. -/
theorem IsArgLift.mul {g₁ g₂ : ℝ → ℂ} {a b : ℝ} {θ₁ θ₂ : ℝ → ℝ}
    (h₁ : IsArgLift g₁ a b θ₁) (h₂ : IsArgLift g₂ a b θ₂) :
    IsArgLift (fun t ↦ g₁ t * g₂ t) a b (fun t ↦ θ₁ t + θ₂ t) := by
  refine ⟨h₁.1.add h₂.1, fun t ht ↦ ?_⟩
  dsimp only
  rw [norm_mul, Complex.ofReal_mul]
  conv_lhs => rw [h₁.2 t ht, h₂.2 t ht]
  push_cast
  rw [add_mul, Complex.exp_add]
  ring

/-- Dividing two functions with continuous argument lifts subtracts their argument lifts. -/
theorem IsArgLift.div {g₁ g₂ : ℝ → ℂ} {a b : ℝ} {θ₁ θ₂ : ℝ → ℝ}
    (h₁ : IsArgLift g₁ a b θ₁) (h₂ : IsArgLift g₂ a b θ₂) :
    IsArgLift (fun t ↦ g₁ t / g₂ t) a b (fun t ↦ θ₁ t - θ₂ t) := by
  refine ⟨h₁.1.sub h₂.1, fun t ht ↦ ?_⟩
  dsimp only
  by_cases hg₂ : g₂ t = 0
  · simp [hg₂]
  · rw [norm_div, Complex.ofReal_div]
    conv_lhs => rw [h₁.2 t ht, h₂.2 t ht]
    push_cast
    rw [sub_mul, Complex.exp_sub]
    field_simp [Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hg₂)]

/-- Conjugating a function negates its continuous argument lift. -/
theorem IsArgLift.conj {g : ℝ → ℂ} {a b : ℝ} {θ : ℝ → ℝ}
    (h : IsArgLift g a b θ) :
    IsArgLift (fun t ↦ starRingEnd ℂ (g t)) a b (-θ) := by
  refine ⟨h.1.neg, fun t ht ↦ ?_⟩
  dsimp only
  conv_lhs => rw [h.2 t ht]
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.norm_conj]
  congr 2
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Pi.neg_apply, Complex.ofReal_neg]
  ring

/-- Raising a function with continuous argument lift `θ` to the `m`-th power admits `m * θ`. -/
theorem IsArgLift.pow {g : ℝ → ℂ} {a b : ℝ} {θ : ℝ → ℝ}
    (h : IsArgLift g a b θ) (m : ℕ) :
    IsArgLift (fun t ↦ (g t) ^ m) a b (fun t ↦ (m : ℝ) * θ t) := by
  refine ⟨continuousOn_const.mul h.1, fun t ht ↦ ?_⟩
  dsimp only
  conv_lhs => rw [h.2 t ht]
  rw [mul_pow, norm_pow, Complex.ofReal_pow, ← Complex.exp_natCast_mul]
  congr 2
  push_cast
  ring

/-- A finite product of powers of functions with continuous argument lifts admits the weighted sum
of their lifts as a continuous argument lift. -/
theorem isArgLift_prod_pow {ι : Type*} (s : Finset ι)
    (g : ι → ℝ → ℂ) (m : ι → ℕ) (θ : ι → ℝ → ℝ) (a b : ℝ)
    (h : ∀ i ∈ s, IsArgLift (g i) a b (θ i)) :
    IsArgLift (fun t ↦ ∏ i ∈ s, (g i t) ^ m i) a b
      (fun t ↦ ∑ i ∈ s, (m i : ℝ) * θ i t) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    exact ⟨continuousOn_const, fun _ _ ↦ by simp⟩
  | @insert i s hi ih =>
    have h1 := (h i (Finset.mem_insert_self i s)).pow (m i)
    have h2 := ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj)
    have hmul := h1.mul h2
    refine ⟨hmul.1.congr (fun t _ ↦ by dsimp only; rw [Finset.sum_insert hi]), fun t ht ↦ ?_⟩
    have heq := hmul.2 t ht
    dsimp only at heq ⊢
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact heq

/-- Any two continuous argument lifts of the same nonvanishing function on `[a, b]` (`a ≤ b`)
have equal increments `θ₁ b - θ₁ a = θ₂ b - θ₂ a`. -/
theorem IsArgLift.sub_eq {g : ℝ → ℂ} {a b : ℝ} {θ₁ θ₂ : ℝ → ℝ}
    (hab : a ≤ b) (hne : ∀ t ∈ Icc a b, g t ≠ 0)
    (h₁ : IsArgLift g a b θ₁) (h₂ : IsArgLift g a b θ₂) :
    θ₁ b - θ₁ a = θ₂ b - θ₂ a := by
  obtain ⟨m, hm⟩ := exists_int_forall_eq_add_of_isArgLift hab hne h₁ h₂
  have ha := hm a (left_mem_Icc.mpr hab)
  have hb := hm b (right_mem_Icc.mpr hab)
  linarith

/-- If `g` maps `[a, b]` continuously into `slitPlane`, then `t ↦ (g t).arg` is a continuous
argument lift. -/
theorem isArgLift_arg_of_mapsTo_slitPlane {g : ℝ → ℂ} {a b : ℝ}
    (hg : ContinuousOn g (Icc a b)) (hslit : ∀ t ∈ Icc a b, g t ∈ slitPlane) :
    IsArgLift g a b (fun t ↦ (g t).arg) :=
  ⟨fun t ht ↦ (Complex.continuousAt_arg (hslit t ht)).comp_continuousWithinAt (hg t ht),
    fun t _ ↦ (Complex.norm_mul_exp_arg_mul_I (g t)).symm⟩

/-- `t ↦ exp ((α t : ℂ) * I)` has continuous argument lift `α` when `α` is continuous on `[a, b]`.
-/
theorem isArgLift_exp_ofReal_mul_I {α : ℝ → ℝ} {a b : ℝ}
    (hα : ContinuousOn α (Icc a b)) :
    IsArgLift (fun t ↦ Complex.exp ((α t : ℂ) * I)) a b α := by
  refine ⟨hα, fun t _ ↦ ?_⟩
  rw [Complex.norm_exp_ofReal_mul_I, Complex.ofReal_one, one_mul]

/-- If `g` is continuous on `[a, b]` (`a ≤ b`) and takes values in `ball c r` with `0 < r` and
`r ≤ ‖c‖`, then any continuous argument lift `θ` of `g` satisfies `|θ b - θ a| < π`. -/
theorem abs_sub_argLift_lt_pi_of_mem_ball {g : ℝ → ℂ} {a b : ℝ} {c : ℂ} {r : ℝ} {θ : ℝ → ℝ}
    (hab : a ≤ b) (hg : ContinuousOn g (Icc a b)) (hθ : IsArgLift g a b θ)
    (hr : 0 < r) (hrc : r ≤ ‖c‖) (hball : ∀ t ∈ Icc a b, g t ∈ Metric.ball c r) :
    |θ b - θ a| < π := by
  have hc0 : c ≠ 0 := norm_pos_iff.mp (hr.trans_le hrc)
  have hne : ∀ t ∈ Icc a b, g t ≠ 0 := fun t ht hg0 ↦ by
    have hb : ‖g t - c‖ < r := by simpa [Metric.mem_ball, Complex.dist_eq] using hball t ht
    rw [hg0, zero_sub, norm_neg] at hb
    linarith
  let h : ℝ → ℂ := fun t ↦ g t / c
  have hcont_h : ContinuousOn h (Icc a b) := hg.div_const c
  have hne_h : ∀ t ∈ Icc a b, h t ≠ 0 := fun t ht ↦ div_ne_zero (hne t ht) hc0
  have hmem : ∀ t ∈ Icc a b, h t ∈ Metric.ball 1 1 := fun t ht ↦ by
    rw [Metric.mem_ball, Complex.dist_eq,
      show g t / c - 1 = (g t - c) / c by field_simp [hc0], norm_div]
    have h1 : ‖g t - c‖ < r := by simpa [Metric.mem_ball, Complex.dist_eq] using hball t ht
    exact (div_lt_one (hr.trans_le hrc)).mpr (h1.trans_le hrc)
  have hre_pos : ∀ t ∈ Icc a b, 0 < (h t).re := fun t ht ↦ by
    have h1 : ‖h t - 1‖ < 1 := by simpa [Metric.mem_ball, Complex.dist_eq] using hmem t ht
    have hre_sub : |(h t).re - 1| ≤ ‖h t - 1‖ := by
      simpa using Complex.abs_re_le_norm (h t - 1)
    linarith [(abs_lt.mp (hre_sub.trans_lt h1)).1]
  have hslit : ∀ t ∈ Icc a b, h t ∈ slitPlane := fun t ht ↦
    Complex.mem_slitPlane_iff.mpr (Or.inl (hre_pos t ht))
  have harg_lift_h : IsArgLift h a b (fun t ↦ (h t).arg) :=
    isArgLift_arg_of_mapsTo_slitPlane hcont_h hslit
  have hconst_c : IsArgLift (fun _ : ℝ ↦ c) a b (fun _ ↦ c.arg) :=
    ⟨continuousOn_const, fun _ _ ↦ (Complex.norm_mul_exp_arg_mul_I c).symm⟩
  have heq := (hθ.div hconst_c).sub_eq hab hne_h harg_lift_h
  have hba : θ b - θ a = (h b).arg - (h a).arg := by linarith
  have harg_a : |(h a).arg| < π / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (hre_pos a (left_mem_Icc.mpr hab)))
  have harg_b : |(h b).arg| < π / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (hre_pos b (right_mem_Icc.mpr hab)))
  rw [hba]
  calc |(h b).arg - (h a).arg| ≤ |(h b).arg| + |(h a).arg| := abs_sub _ _
    _ < π / 2 + π / 2 := add_lt_add harg_b harg_a
    _ = π := add_halves π

/-- Half-plane variation bound (`≤ π`): if `g` is continuous and nonvanishing on `[a, b]` (`a ≤ b`)
and `Re (g t / c) ≥ 0` for all `t ∈ Icc a b` with a nonzero constant `c`, then
`|θ b - θ a| ≤ π`. -/
theorem abs_sub_argLift_le_pi_of_re_div_nonneg {g : ℝ → ℂ} {a b : ℝ} {c : ℂ} {θ : ℝ → ℝ}
    (hab : a ≤ b) (hg : ContinuousOn g (Icc a b)) (hne : ∀ t ∈ Icc a b, g t ≠ 0)
    (hθ : IsArgLift g a b θ) (hc : c ≠ 0) (hre : ∀ t ∈ Icc a b, 0 ≤ (g t / c).re) :
    |θ b - θ a| ≤ π := by
  let h : ℝ → ℂ := fun t ↦ g t / c
  have hcont_h : ContinuousOn h (Icc a b) := hg.div_const c
  have hne_h : ∀ t ∈ Icc a b, h t ≠ 0 := fun t ht ↦ div_ne_zero (hne t ht) hc
  have hslit : ∀ t ∈ Icc a b, h t ∈ slitPlane := fun t ht ↦ by
    rw [Complex.mem_slitPlane_iff]
    rcases eq_or_lt_of_le (hre t ht) with h0 | hpos
    · right
      intro him
      have hhz : h t = 0 := Complex.ext h0.symm him
      exact hne_h t ht hhz
    · exact Or.inl hpos
  have harg_lift_h : IsArgLift h a b (fun t ↦ (h t).arg) :=
    isArgLift_arg_of_mapsTo_slitPlane hcont_h hslit
  have hconst_c : IsArgLift (fun _ : ℝ ↦ c) a b (fun _ ↦ c.arg) :=
    ⟨continuousOn_const, fun _ _ ↦ (Complex.norm_mul_exp_arg_mul_I c).symm⟩
  have heq := (hθ.div hconst_c).sub_eq hab hne_h harg_lift_h
  have hba : θ b - θ a = (h b).arg - (h a).arg := by linarith
  have harg_a : |(h a).arg| ≤ π / 2 :=
    Complex.abs_arg_le_pi_div_two_iff.mpr (hre a (left_mem_Icc.mpr hab))
  have harg_b : |(h b).arg| ≤ π / 2 :=
    Complex.abs_arg_le_pi_div_two_iff.mpr (hre b (right_mem_Icc.mpr hab))
  rw [hba]
  calc |(h b).arg - (h a).arg| ≤ |(h b).arg| + |(h a).arg| := abs_sub _ _
    _ ≤ π / 2 + π / 2 := add_le_add harg_b harg_a
    _ = π := add_halves π

/-! ### 2. Log-Derivative Integrals and Continuous Argument Lifts -/

private lemma continuousOn_logDeriv_comp {f : ℂ → ℂ} {γ : ℝ → ℂ} {s : Set ℝ}
    (hf : ∀ t ∈ s, AnalyticAt ℂ f (γ t)) (hγc : ContinuousOn γ s)
    (hne : ∀ t ∈ s, f (γ t) ≠ 0) :
    ContinuousOn (fun t ↦ logDeriv f (γ t)) s := fun t ht ↦
  (AnalyticAt.logDeriv (hf t ht)
    (hne t ht)).continuousAt.comp_continuousWithinAt (hγc t ht)

private lemma integral_logDeriv_eq_of_const_mul_mem_slitPlane {f : ℂ → ℂ} {γ : ℝ → ℂ} {a b : ℝ}
    (hab : a ≤ b)
    (hf : ∀ t ∈ Icc a b, AnalyticAt ℂ f (γ t))
    (hγc : ContinuousOn γ (Icc a b))
    (hγd : ∀ t ∈ Ioo a b, DifferentiableAt ℝ γ t)
    (hγ'c : ContinuousOn (deriv γ) (Icc a b))
    {c : ℂ} (hc : c ≠ 0) (hslit : ∀ t ∈ Icc a b, c⁻¹ * f (γ t) ∈ slitPlane) :
    (∫ t in a..b, deriv γ t • logDeriv f (γ t)) =
      Complex.log (c⁻¹ * f (γ b)) - Complex.log (c⁻¹ * f (γ a)) := by
  let g : ℝ → ℂ := fun t ↦ c⁻¹ * f (γ t)
  have hne : ∀ t ∈ Icc a b, f (γ t) ≠ 0 := fun t ht h0 ↦ by
    have hs := hslit t ht
    rw [h0, mul_zero] at hs
    exact Complex.zero_notMem_slitPlane hs
  have hfc : ContinuousOn (fun t ↦ f (γ t)) (Icc a b) := fun t ht ↦
    (hf t ht).continuousAt.comp_continuousWithinAt (hγc t ht)
  have hgc : ContinuousOn g (Icc a b) := continuousOn_const.mul hfc
  have hgd : ∀ t ∈ Ioo a b, HasDerivAt g (c⁻¹ * (deriv f (γ t) * deriv γ t)) t := fun t ht ↦
    ((hf t (Ioo_subset_Icc_self ht)).differentiableAt.hasDerivAt.comp t
      (hγd t ht).hasDerivAt).const_mul c⁻¹
  have hint : IntervalIntegrable (fun t ↦ deriv γ t • logDeriv f (γ t)) volume a b := by
    have hcont : ContinuousOn (fun t ↦ deriv γ t • logDeriv f (γ t)) (uIcc a b) := by
      rw [uIcc_of_le hab]
      exact hγ'c.smul (continuousOn_logDeriv_comp hf hγc hne)
    exact hcont.intervalIntegrable
  have hint' : IntervalIntegrable (fun t ↦ (c⁻¹ * (deriv f (γ t) * deriv γ t)) / g t)
      volume a b := by
    refine hint.congr_uIoo fun t ht ↦ ?_
    have hmem : t ∈ Icc a b := Ioo_subset_Icc_self (by rwa [Set.uIoo_of_le hab] at ht)
    have hne_t : f (γ t) ≠ 0 := hne t hmem
    dsimp only [g]
    rw [smul_eq_mul, logDeriv_apply]
    field_simp [hc, hne_t]
  have hftc := TauCeti.Contour.integral_deriv_div_eq_log_sub_log (f := g)
    (f' := fun t ↦ c⁻¹ * (deriv f (γ t) * deriv γ t)) countable_empty
    (by rwa [uIcc_of_le hab])
    (fun t ht ↦ hgd t (by rw [← Set.uIoo_of_le hab]; exact ht.1))
    (by rwa [uIcc_of_le hab]) hint'
  rw [← hftc]
  refine intervalIntegral.integral_congr_uIoo fun t ht ↦ ?_
  have hmem : t ∈ Icc a b := Ioo_subset_Icc_self (by rwa [Set.uIoo_of_le hab] at ht)
  have hne_t : f (γ t) ≠ 0 := hne t hmem
  dsimp only [g]
  rw [smul_eq_mul, logDeriv_apply]
  field_simp [hc, hne_t]

/-- Along a `C¹` curve `γ : ℝ → ℂ` on `[a, b]` (`a ≤ b`) on which `f` is analytic, nonvanishing,
and admits a continuous argument lift `θ`, the contour integral of `logDeriv f` equals
`(Real.log ‖f (γ b)‖ - Real.log ‖f (γ a)‖) + (θ b - θ a) * I`. -/
theorem integral_logDeriv_eq_ofReal_log_sub_add_argLift_mul_I
    {f : ℂ → ℂ} {γ : ℝ → ℂ} {a b : ℝ} {θ : ℝ → ℝ}
    (hab : a ≤ b)
    (hf : ∀ t ∈ Icc a b, AnalyticAt ℂ f (γ t))
    (hγc : ContinuousOn γ (Icc a b))
    (hγd : ∀ t ∈ Ioo a b, DifferentiableAt ℝ γ t)
    (hγ'c : ContinuousOn (deriv γ) (Icc a b))
    (hne : ∀ t ∈ Icc a b, f (γ t) ≠ 0)
    (hθ : IsArgLift (fun t ↦ f (γ t)) a b θ) :
    (∫ t in a..b, deriv γ t • logDeriv f (γ t)) =
      ((Real.log ‖f (γ b)‖ - Real.log ‖f (γ a)‖ : ℝ) : ℂ) + ((θ b - θ a : ℝ) : ℂ) * I := by
  have hfgc : ContinuousOn (fun t ↦ f (γ t)) (Icc a b) := fun t ht ↦
    (hf t ht).continuousAt.comp_continuousWithinAt (hγc t ht)
  obtain ⟨N, s, -, hs0, hsN, hs_mono, hs_in, _, h_slit, -, -⟩ :=
    TauCeti.Contour.exists_continuousOn_arg_lift_with_partition hab hfgc hne
  have hint : ∀ k ≤ N,
      (∫ t in (s 0)..(s k), deriv γ t • logDeriv f (γ t)) =
        ((Real.log ‖f (γ (s k))‖ - Real.log ‖f (γ (s 0))‖ : ℝ) : ℂ) +
          ((θ (s k) - θ (s 0) : ℝ) : ℂ) * I := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hkN : k < N := hk
      have hsk_le : s k ≤ s (k + 1) := hs_mono (Nat.le_succ k)
      have hsub_k : Icc (s k) (s (k + 1)) ⊆ Icc a b := fun _ ht ↦
        ⟨(hs_in k hkN.le).1.trans ht.1, ht.2.trans (hs_in (k + 1) hk).2⟩
      have hγd_k : ∀ t ∈ Ioo (s k) (s (k + 1)), DifferentiableAt ℝ γ t := fun t ht ↦
        hγd t ⟨(hs_in k hkN.le).1.trans_lt ht.1, ht.2.trans_le (hs_in (k + 1) hk).2⟩
      have hslit_k : ∀ t ∈ Icc (s k) (s (k + 1)), (f (γ (s k)))⁻¹ * f (γ t) ∈ slitPlane :=
        fun t ht ↦ by simpa only [div_eq_inv_mul, sub_zero] using h_slit k hkN t ht
      have hstep := integral_logDeriv_eq_of_const_mul_mem_slitPlane hsk_le
        (fun t ht ↦ hf t (hsub_k ht)) (hγc.mono hsub_k) hγd_k (hγ'c.mono hsub_k)
        (hne (s k) (hs_in k hkN.le)) hslit_k
      have harg_k : (Complex.log ((f (γ (s k)))⁻¹ * f (γ (s (k + 1)))) -
          Complex.log ((f (γ (s k)))⁻¹ * f (γ (s k)))) =
          ((Real.log ‖f (γ (s (k + 1)))‖ - Real.log ‖f (γ (s k))‖ : ℝ) : ℂ) +
            ((θ (s (k + 1)) - θ (s k) : ℝ) : ℂ) * I := by
        have hlog1 : Complex.log ((f (γ (s k)))⁻¹ * f (γ (s k))) = 0 := by
          rw [inv_mul_cancel₀ (hne (s k) (hs_in k hkN.le)), Complex.log_one]
        rw [hlog1, sub_zero]
        have hlift_k : IsArgLift (fun t ↦ (f (γ (s k)))⁻¹ * f (γ t))
            (s k) (s (k + 1)) (fun t ↦ ((f (γ (s k)))⁻¹ * f (γ t)).arg) :=
          isArgLift_arg_of_mapsTo_slitPlane
            (continuousOn_const.mul (hfgc.mono hsub_k)) hslit_k
        have hlift_const := (hθ.mono hsub_k).const_mul (f (γ (s k)))⁻¹
        have hne_k : ∀ t ∈ Icc (s k) (s (k + 1)), (f (γ (s k)))⁻¹ * f (γ t) ≠ 0 := fun t ht ↦
          mul_ne_zero (inv_ne_zero (hne (s k) (hs_in k hkN.le))) (hne t (hsub_k ht))
        have hsub_arg := hlift_const.sub_eq hsk_le hne_k hlift_k
        have harg0 : ((f (γ (s k)))⁻¹ * f (γ (s k))).arg = 0 := by
          rw [inv_mul_cancel₀ (hne (s k) (hs_in k hkN.le)), Complex.arg_one]
        rw [harg0, sub_zero] at hsub_arg
        have hθ_eq : ((f (γ (s k)))⁻¹ * f (γ (s (k + 1)))).arg = θ (s (k + 1)) - θ (s k) := by
          linarith
        have hnorm_eq : Real.log ‖(f (γ (s k)))⁻¹ * f (γ (s (k + 1)))‖ =
            Real.log ‖f (γ (s (k + 1)))‖ - Real.log ‖f (γ (s k))‖ := by
          rw [norm_mul, norm_inv, inv_mul_eq_div,
            Real.log_div (norm_ne_zero_iff.mpr (hne (s (k + 1)) (hs_in (k + 1) hk)))
              (norm_ne_zero_iff.mpr (hne (s k) (hs_in k hkN.le)))]
        apply Complex.ext
        · simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
            sub_self, add_zero, Complex.log_re, hnorm_eq]
        · simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
            add_zero, zero_add, Complex.log_im, hθ_eq]
      rw [harg_k] at hstep
      have hs0k_le : s 0 ≤ s k := hs_mono (Nat.zero_le k)
      have hsub_0k : Icc (s 0) (s k) ⊆ Icc a b := fun _ ht ↦
        ⟨hs0 ▸ ht.1, ht.2.trans (hs_in k hkN.le).2⟩
      have hint_0k : IntervalIntegrable (fun t ↦ deriv γ t • logDeriv f (γ t))
          volume (s 0) (s k) := by
        have hcont : ContinuousOn (fun t ↦ deriv γ t • logDeriv f (γ t)) (uIcc (s 0) (s k)) := by
          rw [uIcc_of_le hs0k_le]
          exact (hγ'c.mono hsub_0k).smul (continuousOn_logDeriv_comp
            (fun t ht ↦ hf t (hsub_0k ht)) (hγc.mono hsub_0k)
            (fun t ht ↦ hne t (hsub_0k ht)))
        exact hcont.intervalIntegrable
      have hint_k1 : IntervalIntegrable (fun t ↦ deriv γ t • logDeriv f (γ t))
          volume (s k) (s (k + 1)) := by
        have hcont : ContinuousOn (fun t ↦ deriv γ t • logDeriv f (γ t))
            (uIcc (s k) (s (k + 1))) := by
          rw [uIcc_of_le hsk_le]
          exact (hγ'c.mono hsub_k).smul (continuousOn_logDeriv_comp
            (fun t ht ↦ hf t (hsub_k ht)) (hγc.mono hsub_k)
            (fun t ht ↦ hne t (hsub_k ht)))
        exact hcont.intervalIntegrable
      rw [← intervalIntegral.integral_add_adjacent_intervals hint_0k hint_k1, ih hkN.le, hstep]
      push_cast
      ring
  simpa [hs0, hsN] using hint N le_rfl

/-- Imaginary-part projection of `integral_logDeriv_eq_ofReal_log_sub_add_argLift_mul_I`:
along a `C¹` segment (`a ≤ b`) avoiding zeros of `f`, any continuous argument lift `θ` of `f ∘ γ`
satisfies `(∫ t in a..b, deriv γ t • logDeriv f (γ t)).im = θ b - θ a`. -/
theorem im_integral_logDeriv_eq_argLift_sub {f : ℂ → ℂ} {γ : ℝ → ℂ} {a b : ℝ} {θ : ℝ → ℝ}
    (hab : a ≤ b)
    (hf : ∀ t ∈ Icc a b, AnalyticAt ℂ f (γ t))
    (hγc : ContinuousOn γ (Icc a b))
    (hγd : ∀ t ∈ Ioo a b, DifferentiableAt ℝ γ t)
    (hγ'c : ContinuousOn (deriv γ) (Icc a b))
    (hne : ∀ t ∈ Icc a b, f (γ t) ≠ 0)
    (hθ : IsArgLift (fun t ↦ f (γ t)) a b θ) :
    (∫ t in a..b, deriv γ t • logDeriv f (γ t)).im = θ b - θ a := by
  have h := integral_logDeriv_eq_ofReal_log_sub_add_argLift_mul_I hab hf hγc hγd hγ'c hne hθ
  simpa using congrArg Complex.im h

/-- Real-part projection: along a `C¹` segment (`a ≤ b`) avoiding zeros of `f`,
`(∫ t in a..b, deriv γ t • logDeriv f (γ t)).re = Real.log ‖f (γ b)‖ - Real.log ‖f (γ a)‖`. -/
theorem re_integral_logDeriv_eq_log_norm_sub {f : ℂ → ℂ} {γ : ℝ → ℂ} {a b : ℝ}
    (hab : a ≤ b)
    (hf : ∀ t ∈ Icc a b, AnalyticAt ℂ f (γ t))
    (hγc : ContinuousOn γ (Icc a b))
    (hγd : ∀ t ∈ Ioo a b, DifferentiableAt ℝ γ t)
    (hγ'c : ContinuousOn (deriv γ) (Icc a b))
    (hne : ∀ t ∈ Icc a b, f (γ t) ≠ 0) :
    (∫ t in a..b, deriv γ t • logDeriv f (γ t)).re =
      Real.log ‖f (γ b)‖ - Real.log ‖f (γ a)‖ := by
  have hcont : ContinuousOn (fun t ↦ f (γ t)) (Icc a b) := fun t ht ↦
    (hf t ht).continuousAt.comp_continuousWithinAt (hγc t ht)
  obtain ⟨θ, hθ⟩ := exists_isArgLift hab hcont hne
  have h := integral_logDeriv_eq_ofReal_log_sub_add_argLift_mul_I hab hf hγc hγd hγ'c hne hθ
  simpa using congrArg Complex.re h

/-! ### 3. Argument Principle on a Rectangle via Edge Continuous Argument Lifts -/

/-- Imaginary-part log-derivative integral along a horizontal segment `x + y * I` (`a ≤ b`). -/
theorem im_integral_logDeriv_horiz {f : ℂ → ℂ} {a b y : ℝ} {θ : ℝ → ℝ}
    (hab : a ≤ b)
    (hf : ∀ x ∈ Icc a b, AnalyticAt ℂ f ((x : ℂ) + (y : ℂ) * I))
    (hne : ∀ x ∈ Icc a b, f ((x : ℂ) + (y : ℂ) * I) ≠ 0)
    (hθ : IsArgLift (fun x ↦ f ((x : ℂ) + (y : ℂ) * I)) a b θ) :
    (∫ x : ℝ in a..b, logDeriv f ((x : ℂ) + (y : ℂ) * I)).im = θ b - θ a := by
  let γ : ℝ → ℂ := fun x ↦ (x : ℂ) + (y : ℂ) * I
  have hγc : ContinuousOn γ (Icc a b) := by fun_prop
  have hγd : ∀ x : ℝ, HasDerivAt γ 1 x := fun x ↦
    ((Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((y : ℂ) * I)).congr_deriv (by
      simp [Complex.ofRealCLM_apply])
  have hderiv : deriv γ = fun _ ↦ (1 : ℂ) := funext fun x ↦ (hγd x).deriv
  have hγ'c : ContinuousOn (deriv γ) (Icc a b) := by rw [hderiv]; exact continuousOn_const
  have h := im_integral_logDeriv_eq_argLift_sub hab hf hγc (fun x _ ↦ (hγd x).differentiableAt)
    hγ'c hne hθ
  simpa [γ, hderiv] using h

/-- Imaginary-part log-derivative integral along a vertical segment `x + y * I` (`a ≤ b`). -/
theorem im_integral_logDeriv_vert {f : ℂ → ℂ} {x a b : ℝ} {θ : ℝ → ℝ}
    (hab : a ≤ b)
    (hf : ∀ y ∈ Icc a b, AnalyticAt ℂ f ((x : ℂ) + (y : ℂ) * I))
    (hne : ∀ y ∈ Icc a b, f ((x : ℂ) + (y : ℂ) * I) ≠ 0)
    (hθ : IsArgLift (fun y ↦ f ((x : ℂ) + (y : ℂ) * I)) a b θ) :
    (I * ∫ y : ℝ in a..b, logDeriv f ((x : ℂ) + (y : ℂ) * I)).im = θ b - θ a := by
  let γ : ℝ → ℂ := fun y ↦ (x : ℂ) + (y : ℂ) * I
  have hγc : ContinuousOn γ (Icc a b) := by fun_prop
  have hγd : ∀ y : ℝ, HasDerivAt γ I y := fun y ↦
    (((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const I).const_add (x : ℂ)).congr_deriv (by
      simp [Complex.ofRealCLM_apply])
  have hderiv : deriv γ = fun _ ↦ I := funext fun y ↦ (hγd y).deriv
  have hγ'c : ContinuousOn (deriv γ) (Icc a b) := by rw [hderiv]; exact continuousOn_const
  have h := im_integral_logDeriv_eq_argLift_sub hab hf hγc (fun y _ ↦ (hγd y).differentiableAt)
    hγ'c hne hθ
  simpa [γ, hderiv, intervalIntegral.integral_const_mul] using h

/-- **Argument principle on a rectangle in continuous-argument-lift form.**
Let `z w : ℂ` with `z.re ≤ w.re` and `z.im ≤ w.im`, let `U` be an open set containing
`Rectangle z w`, and let `f` be analytic on `U`, nonvanishing on `frontier (Rectangle z w)`,
and nonzero at some point of `Rectangle z w`.
For any continuous argument lifts `θ_bot, θ_top` on the horizontal edges and `θ_right, θ_left`
on the vertical edges,
```
2 * π * TauCeti.zeroCount f U (Rectangle z w) =
  (θ_bot w.re - θ_bot z.re) + (θ_right w.im - θ_right z.im) -
    (θ_top w.re - θ_top z.re) - (θ_left w.im - θ_left z.im).
```
-/
theorem two_pi_mul_zeroCount_rectangle_eq {f : ℂ → ℂ} {U : Set ℂ} {z w : ℂ}
    (hre : z.re ≤ w.re) (him : z.im ≤ w.im) (hU : IsOpen U) (hRU : Rectangle z w ⊆ U)
    (hf : AnalyticOnNhd ℂ f U) (hfr : ∀ s ∈ frontier (Rectangle z w), f s ≠ 0)
    (hneU : ∃ s ∈ Rectangle z w, f s ≠ 0)
    {θ_bot θ_top θ_right θ_left : ℝ → ℝ}
    (h_bot : IsArgLift (fun x ↦ f ((x : ℂ) + (z.im : ℂ) * I)) z.re w.re θ_bot)
    (h_top : IsArgLift (fun x ↦ f ((x : ℂ) + (w.im : ℂ) * I)) z.re w.re θ_top)
    (h_right : IsArgLift (fun y ↦ f ((w.re : ℂ) + (y : ℂ) * I)) z.im w.im θ_right)
    (h_left : IsArgLift (fun y ↦ f ((z.re : ℂ) + (y : ℂ) * I)) z.im w.im θ_left) :
    2 * π * (TauCeti.zeroCount f U (Rectangle z w) : ℝ) =
      (θ_bot w.re - θ_bot z.re) + (θ_right w.im - θ_right z.im) -
        (θ_top w.re - θ_top z.re) - (θ_left w.im - θ_left z.im) := by
  classical
  obtain ⟨s₀, hs₀R, hs₀ne⟩ := hneU
  have hcomp_R : IsCompact (Rectangle z w) :=
    (isCompact_uIcc.reProdIm isCompact_uIcc).of_isClosed_subset (Complex.isClosed_rectangle z w)
      (fun p hp ↦ hp)
  have hcon_R : IsConnected (Rectangle z w) :=
    ⟨⟨s₀, hs₀R⟩, (Complex.convex_rectangle z w).isPreconnected⟩
  let V := connectedComponentIn U s₀
  have hV_open : IsOpen V := hU.connectedComponentIn
  have hRV : Rectangle z w ⊆ V :=
    hcon_R.isPreconnected.subset_connectedComponentIn hs₀R hRU
  have hs₀V : s₀ ∈ V := hRV hs₀R
  have hfin : {s ∈ Rectangle z w | f s = 0}.Finite :=
    AnalyticOnNhd.finite_setOf_mem_and_eq_zero_of_isCompact
      (hf.mono (connectedComponentIn_subset U s₀))
      isPreconnected_connectedComponentIn hs₀V hs₀ne hcomp_R hRV
  let S : Finset ℂ := hfin.toFinset
  let W : Set ℂ := interior (Rectangle z w) ∪ {p ∈ V | f p ≠ 0}
  have hW_open : IsOpen W := by
    refine isOpen_interior.union ?_
    rw [isOpen_iff_mem_nhds]
    intro p ⟨hpV, hp0⟩
    have hfp := ((hf p (connectedComponentIn_subset U s₀ hpV)).continuousAt.eventually_ne hp0)
    exact Filter.mem_of_superset (Filter.inter_mem (hV_open.mem_nhds hpV) hfp) fun q hq ↦ hq
  have hRW : Rectangle z w ⊆ W := by
    intro p hp
    by_cases hpi : p ∈ interior (Rectangle z w)
    · exact Or.inl hpi
    · exact Or.inr ⟨hRV hp, hfr p ⟨(Complex.isClosed_rectangle z w).closure_eq.symm ▸ hp, hpi⟩⟩
  have hWU : W ⊆ U := by
    rintro p (hp | ⟨hpV, _⟩)
    · exact hRU (interior_subset hp)
    · exact connectedComponentIn_subset U s₀ hpV
  have hzeros_W : ∀ s ∈ W, f s = 0 → s ∈ S := by
    intro s hs hfs
    rw [hfin.mem_toFinset]
    rcases hs with hs | ⟨_, hne⟩
    · exact ⟨interior_subset hs, hfs⟩
    · exact (hne hfs).elim
  have hAP := TauCeti.Contour.argumentPrinciple_rectBoundary_of_analyticOnNhd
    (f := f) (S := S) (U := W) hre him hW_open hRW (hf.mono hWU) hzeros_W hfr
  have hcont_fr : ContinuousOn (logDeriv f) (frontier (Rectangle z w)) := by
    intro p hp
    have hpR : p ∈ Rectangle z w := (Complex.isClosed_rectangle z w).frontier_subset hp
    have han := hf p (hRU hpR)
    have hld := AnalyticAt.logDeriv han (hfr p hp)
    exact hld.continuousAt.continuousWithinAt
  have hsplit := Complex.integral_rectBoundary hcont_fr
  rw [hsplit] at hAP
  have hbot_an : ∀ x ∈ Icc z.re w.re, AnalyticAt ℂ f ((x : ℂ) + (z.im : ℂ) * I) := fun x hx ↦
    hf _ (hRU ⟨by rw [uIcc_of_le hre]; simpa using hx, by simp [left_mem_uIcc]⟩)
  have htop_an : ∀ x ∈ Icc z.re w.re, AnalyticAt ℂ f ((x : ℂ) + (w.im : ℂ) * I) := fun x hx ↦
    hf _ (hRU ⟨by rw [uIcc_of_le hre]; simpa using hx, by simp [right_mem_uIcc]⟩)
  have hright_an : ∀ y ∈ Icc z.im w.im, AnalyticAt ℂ f ((w.re : ℂ) + (y : ℂ) * I) := fun y hy ↦
    hf _ (hRU ⟨by simp [right_mem_uIcc], by rw [uIcc_of_le him]; simpa using hy⟩)
  have hleft_an : ∀ y ∈ Icc z.im w.im, AnalyticAt ℂ f ((z.re : ℂ) + (y : ℂ) * I) := fun y hy ↦
    hf _ (hRU ⟨by simp [left_mem_uIcc], by rw [uIcc_of_le him]; simpa using hy⟩)
  have hbot_nz : ∀ x ∈ Icc z.re w.re, f ((x : ℂ) + (z.im : ℂ) * I) ≠ 0 := fun x hx ↦
    hfr _ (Complex.frontier_rectangle z w ▸ Or.inl
      ⟨by rw [uIcc_of_le hre]; simpa using hx, Or.inl (by simp)⟩)
  have htop_nz : ∀ x ∈ Icc z.re w.re, f ((x : ℂ) + (w.im : ℂ) * I) ≠ 0 := fun x hx ↦
    hfr _ (Complex.frontier_rectangle z w ▸ Or.inl
      ⟨by rw [uIcc_of_le hre]; simpa using hx, Or.inr (by simp)⟩)
  have hright_nz : ∀ y ∈ Icc z.im w.im, f ((w.re : ℂ) + (y : ℂ) * I) ≠ 0 := fun y hy ↦
    hfr _ (Complex.frontier_rectangle z w ▸ Or.inr
      ⟨Or.inr (by simp), by rw [uIcc_of_le him]; simpa using hy⟩)
  have hleft_nz : ∀ y ∈ Icc z.im w.im, f ((z.re : ℂ) + (y : ℂ) * I) ≠ 0 := fun y hy ↦
    hfr _ (Complex.frontier_rectangle z w ▸ Or.inr
      ⟨Or.inl (by simp), by rw [uIcc_of_le him]; simpa using hy⟩)
  have hIbot := im_integral_logDeriv_horiz hre hbot_an hbot_nz h_bot
  have hItop := im_integral_logDeriv_horiz hre htop_an htop_nz h_top
  have hIright := im_integral_logDeriv_vert him hright_an hright_nz h_right
  have hIleft := im_integral_logDeriv_vert him hleft_an hleft_nz h_left
  have himAP := congrArg Complex.im hAP
  simp only [Complex.add_im, Complex.sub_im, smul_eq_mul, mul_im, ofReal_im, I_re, I_im, mul_re,
    ofReal_re, re_ofNat, im_ofNat, zero_mul, sub_zero, zero_add, add_zero, one_mul] at himAP
  have hcount_eq : TauCeti.zeroCount f U (Rectangle z w) =
      ∑ s ∈ S with s ∈ Rectangle z w, analyticOrderNatAt f s := by
    rw [TauCeti.zeroCount_def]
    have hsupp : (Rectangle z w ∩ Function.support fun p ↦ (MeromorphicOn.divisor f U p).toNat) ⊆
        (S.filter (· ∈ Rectangle z w) : Set ℂ) := by
      rintro p ⟨hpR, hp0⟩
      rw [Finset.mem_coe, Finset.mem_filter, hfin.mem_toFinset]
      refine ⟨⟨hpR, ?_⟩, hpR⟩
      by_contra hfp_ne
      have hord0 : MeromorphicOn.divisor f U p = 0 := by
        rw [hf.meromorphicOn.divisor_eq_analyticOrderNatAt (hf p (hRU hpR)) (hRU hpR)]
        have ha0 : analyticOrderNatAt f p = 0 := by
          rw [analyticOrderNatAt, (hf p (hRU hpR)).analyticOrderAt_eq_zero.mpr hfp_ne,
            ENat.toNat_zero]
        rw [ha0, Nat.cast_zero]
      exact hp0 (by simp [hord0])
    rw [finsum_mem_eq_sum_of_subset _ hsupp fun p hp ↦ (Finset.mem_filter.mp hp).2]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hpR := (Finset.mem_filter.mp hp).2
    rw [hf.meromorphicOn.divisor_eq_analyticOrderNatAt (hf p (hRU hpR)) (hRU hpR),
      Int.toNat_natCast]
  have hsum_re : (∑ s ∈ S with s ∈ Rectangle z w, (analyticOrderNatAt f s : ℂ)).re =
      ∑ s ∈ S with s ∈ Rectangle z w, (analyticOrderNatAt f s : ℝ) := by
    simp only [Complex.re_sum, Complex.natCast_re]
  have hsum_im : (∑ s ∈ S with s ∈ Rectangle z w, (analyticOrderNatAt f s : ℂ)).im = 0 := by
    simp only [Complex.im_sum, Complex.natCast_im, Finset.sum_const_zero]
  have hre_left : (∫ (y : ℝ) in z.im..w.im, logDeriv f (↑z.re + ↑y * I)).re =
      (I * ∫ (y : ℝ) in z.im..w.im, logDeriv f (↑z.re + ↑y * I)).im := by
    simp
  have hre_right : (∫ (y : ℝ) in z.im..w.im, logDeriv f (↑w.re + ↑y * I)).re =
      (I * ∫ (y : ℝ) in z.im..w.im, logDeriv f (↑w.re + ↑y * I)).im := by
    simp
  rw [hcount_eq, Nat.cast_sum]
  rw [hsum_re, hsum_im] at himAP
  rw [hre_left, hre_right, hIbot, hItop, hIright, hIleft] at himAP
  linarith

end Complex
