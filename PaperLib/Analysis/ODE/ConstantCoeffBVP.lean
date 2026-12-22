module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.Separation.Hausdorff

/-!
# Second-Order Constant-Coefficient ODEs and Boundary Value Uniqueness

General solution representation on open intervals and explicit uniqueness formulas for
complex-valued solutions of the second-order homogeneous linear ODE $y'' = \omega^2 y$ under
decaying half-line boundary conditions and non-resonant two-point Dirichlet or Neumann boundary
conditions.

## Main declarations

* `ODE.eq_add_exp_of_deriv_deriv_eq_sq_mul`: general exponential linear combination on open convex
  sets of $\mathbb{R}$ when $\omega \ne 0$.
* `ODE.eq_exp_of_tendsto_atBot_of_deriv_deriv_eq`: uniqueness on $(-\infty, 0]$ when
  $\mathrm{Re}\,\omega > 0$ and $y(x) \to 0$ as $x \to -\infty$.
* `ODE.eq_exp_neg_of_tendsto_atTop_of_deriv_deriv_eq`: uniqueness on $[0, \infty)$ when
  $\mathrm{Re}\,\omega > 0$ and $y(x) \to 0$ as $x \to +\infty$.
* `ODE.eq_sinh_add_of_zero_left_of_deriv_deriv_eq`: uniqueness on $[-a, 0]$ ($a > 0$) when
  $\sinh(\omega a) \ne 0$ and $y(-a) = 0$.
* `ODE.eq_sinh_sub_of_zero_right_of_deriv_deriv_eq`: uniqueness on $[0, b]$ ($b > 0$) when
  $\sinh(\omega b) \ne 0$ and $y(b) = 0$.
* `ODE.eq_exp_of_tendsto_atBot_of_hasDerivWithinAt_zero`: Neumann uniqueness on $(-\infty, 0]$
  when $\mathrm{Re}\,\omega > 0$, $y(x) \to 0$ as $x \to -\infty$, and $y'_-(0) = q$.
* `ODE.eq_exp_neg_of_tendsto_atTop_of_hasDerivWithinAt_zero`: Neumann uniqueness on $[0, \infty)$
  when $\mathrm{Re}\,\omega > 0$, $y(x) \to 0$ as $x \to +\infty$, and $y'_+(0) = q$.
* `ODE.eq_sinh_add_of_zero_left_of_hasDerivWithinAt_zero`: mixed Dirichlet–Neumann uniqueness on
  $[-a, 0]$ ($a > 0$) when $\sinh(\omega a) \ne 0$, $\cosh(\omega a) \ne 0$, $y(-a) = 0$, and
  $y'_-(0) = q$.
* `ODE.eq_sinh_sub_of_zero_right_of_hasDerivWithinAt_zero`: mixed Neumann–Dirichlet uniqueness on
  $[0, b]$ ($b > 0$) when $\sinh(\omega b) \ne 0$, $\cosh(\omega b) \ne 0$, $y(b) = 0$, and
  $y'_+(0) = q$.

## References

* Deeksha Tomer, Bankim Chandra Mandal, *Dirichlet-Neumann and Neumann-Neumann Waveform
  Relaxation Methods for PDEs with Time Delay*, arXiv:2408.11171 (2024) (source licensed under
  CC BY 4.0).
-/

public section

namespace ODE

open Filter Metric Set Topology

private lemma hasDerivAt_cexp_const_mul (ω : ℂ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (ω * t)) (Complex.exp (ω * x) * ω) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ ω * (t : ℂ)) (ω * 1) x :=
    (hasDerivAt_id x).ofReal_comp.const_mul ω
  simpa only [mul_one] using h1.cexp

private lemma exists_is_const_of_hasDerivAt_zero {s : Set ℝ} (hs : Convex ℝ s)
    (hopen : IsOpen s) {f : ℝ → ℂ} (hf : ∀ x ∈ s, HasDerivAt f 0 x) :
    ∃ C : ℂ, ∀ x ∈ s, f x = C :=
  hopen.exists_is_const_of_deriv_eq_zero hs.isPreconnected
    (fun x hx ↦ (hf x hx).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ (hf x hx).deriv)

private lemma hasDerivAt_comp_neg {f : ℝ → ℂ} {f' : ℂ} {x : ℝ}
    (hf : HasDerivAt f f' (-x)) :
    HasDerivAt (fun t : ℝ ↦ f (-t)) (-f') x := by
  have h : HasDerivAt (f ∘ fun t : ℝ ↦ -t) ((-1 : ℝ) • f') x :=
    hf.scomp x (hasDerivAt_neg x)
  rwa [neg_smul, one_smul] at h

private lemma hasDerivAt_neg_comp_neg {f : ℝ → ℂ} {f' : ℂ} {x : ℝ}
    (hf : HasDerivAt f f' (-x)) :
    HasDerivAt (fun t : ℝ ↦ -f (-t)) f' x := by
  simpa only [neg_neg] using (hasDerivAt_comp_neg hf).fun_neg

/-- On an open convex subset `s ⊆ ℝ`, any solution of `y'' = ω ^ 2 * y` with `ω ≠ 0` is a linear
combination of `exp (ω * x)` and `exp (-ω * x)`. -/
theorem eq_add_exp_of_deriv_deriv_eq_sq_mul {s : Set ℝ} (hs : Convex ℝ s) (hopen : IsOpen s)
    {y y' : ℝ → ℂ} {ω : ℂ} (hω : ω ≠ 0) (hy : ∀ x ∈ s, HasDerivAt y (y' x) x)
    (hy' : ∀ x ∈ s, HasDerivAt y' (ω ^ 2 * y x) x) :
    ∃ c₁ c₂ : ℂ, ∀ x ∈ s, y x = c₁ * Complex.exp (ω * x) + c₂ * Complex.exp (-ω * x) := by
  have hconst₁ : ∃ C₁ : ℂ, ∀ x ∈ s,
      Complex.exp (ω * x) * (y' x - ω * y x) = C₁ := by
    refine exists_is_const_of_hasDerivAt_zero hs hopen fun x hx ↦ ?_
    have hexp := hasDerivAt_cexp_const_mul ω x
    have hlin : HasDerivAt (fun t : ℝ ↦ y' t - ω * y t) (ω ^ 2 * y x - ω * y' x) x :=
      (hy' x hx).sub ((hy x hx).const_mul ω)
    convert hexp.mul hlin using 1
    ring
  have hconst₂ : ∃ C₂ : ℂ, ∀ x ∈ s,
      Complex.exp (-ω * x) * (y' x + ω * y x) = C₂ := by
    refine exists_is_const_of_hasDerivAt_zero hs hopen fun x hx ↦ ?_
    have hexp := hasDerivAt_cexp_const_mul (-ω) x
    have hlin : HasDerivAt (fun t : ℝ ↦ y' t + ω * y t) (ω ^ 2 * y x + ω * y' x) x :=
      (hy' x hx).add ((hy x hx).const_mul ω)
    convert hexp.mul hlin using 1
    ring
  rcases hconst₁ with ⟨C₁, hC₁⟩
  rcases hconst₂ with ⟨C₂, hC₂⟩
  refine ⟨C₂ / (2 * ω), -C₁ / (2 * ω), fun x hx ↦ ?_⟩
  have h1 : y' x - ω * y x = C₁ * Complex.exp (-ω * x) := by
    calc y' x - ω * y x
        = (Complex.exp (-ω * x) * Complex.exp (ω * x)) * (y' x - ω * y x) := by
          rw [← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero, one_mul]
      _ = Complex.exp (-ω * x) * (Complex.exp (ω * x) * (y' x - ω * y x)) := by ring
      _ = C₁ * Complex.exp (-ω * x) := by rw [hC₁ x hx, mul_comm]
  have h2 : y' x + ω * y x = C₂ * Complex.exp (ω * x) := by
    calc y' x + ω * y x
        = (Complex.exp (ω * x) * Complex.exp (-ω * x)) * (y' x + ω * y x) := by
          rw [← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero, one_mul]
      _ = Complex.exp (ω * x) * (Complex.exp (-ω * x) * (y' x + ω * y x)) := by ring
      _ = C₂ * Complex.exp (ω * x) := by rw [hC₂ x hx, mul_comm]
  have h2ω : (2 * ω : ℂ) ≠ 0 := mul_ne_zero two_ne_zero hω
  apply mul_left_cancel₀ h2ω
  calc (2 * ω) * y x
      = (y' x + ω * y x) - (y' x - ω * y x) := by ring
    _ = C₂ * Complex.exp (ω * x) - C₁ * Complex.exp (-ω * x) := by rw [h1, h2]
    _ = (2 * ω) * (C₂ / (2 * ω) * Complex.exp (ω * x) +
        -C₁ / (2 * ω) * Complex.exp (-ω * x)) := by
      field_simp [h2ω]
      ring

/-- Uniqueness on `(-∞, 0]` for `y'' = ω ^ 2 * y` when `0 < ω.re` and `y(x) → 0` as
`x → -∞`. -/
theorem eq_exp_of_tendsto_atBot_of_deriv_deriv_eq {y y' : ℝ → ℂ} {ω : ℂ} (hω : 0 < ω.re)
    (hcont : ContinuousOn y (Set.Iic 0)) (hy : ∀ x < (0 : ℝ), HasDerivAt y (y' x) x)
    (hy' : ∀ x < (0 : ℝ), HasDerivAt y' (ω ^ 2 * y x) x)
    (htend : Filter.Tendsto y Filter.atBot (nhds 0)) :
    ∀ x ≤ (0 : ℝ), y x = y 0 * Complex.exp (ω * x) := by
  have hω_ne : ω ≠ 0 := fun h ↦ by simp [h] at hω
  obtain ⟨c₁, c₂, hc⟩ := eq_add_exp_of_deriv_deriv_eq_sq_mul
    (convex_Iio (0 : ℝ)) isOpen_Iio hω_ne (fun x hx ↦ hy x hx) (fun x hx ↦ hy' x hx)
  have hexp_tend : Tendsto (fun x : ℝ ↦ Complex.exp (ω * x)) atBot (𝓝 0) := by
    rw [Complex.tendsto_exp_nhds_zero_iff]
    simpa [Complex.mul_re] using tendsto_id.const_mul_atBot hω
  have hc₂_tend : Tendsto (fun x : ℝ ↦ c₂ * Complex.exp (-ω * x)) atBot (𝓝 0) := by
    have heq : (fun x : ℝ ↦ y x - c₁ * Complex.exp (ω * x)) =ᶠ[atBot]
        fun x : ℝ ↦ c₂ * Complex.exp (-ω * x) := by
      filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx
      rw [hc x hx]
      ring
    rw [← tendsto_congr' heq]
    simpa using htend.sub (hexp_tend.const_mul c₁)
  have hc₂_norm_le : ‖c₂‖ ≤ 0 := by
    have hnorm : Tendsto (fun x : ℝ ↦ ‖c₂ * Complex.exp (-ω * x)‖) atBot (𝓝 0) := by
      simpa only [norm_zero] using hc₂_tend.norm
    have hle : ∀ᶠ x : ℝ in atBot, ‖c₂‖ ≤ ‖c₂ * Complex.exp (-ω * x)‖ := by
      filter_upwards [eventually_le_atBot (0 : ℝ)] with x hx
      have hre : 0 ≤ (-ω * (x : ℂ)).re := by
        simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
          Complex.ofReal_im, mul_zero, sub_zero]
        exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hω.le) hx
      have hexp_ge : 1 ≤ ‖Complex.exp (-ω * x)‖ := by
        rw [Complex.norm_exp]
        exact Real.one_le_exp hre
      calc ‖c₂‖ = ‖c₂‖ * 1 := (mul_one _).symm
        _ ≤ ‖c₂‖ * ‖Complex.exp (-ω * x)‖ := mul_le_mul_of_nonneg_left hexp_ge (norm_nonneg _)
        _ = ‖c₂ * Complex.exp (-ω * x)‖ := (norm_mul _ _).symm
    exact ge_of_tendsto hnorm hle
  have hc₂_zero : c₂ = 0 := norm_le_zero_iff.mp hc₂_norm_le
  have hy_Iio : ∀ x < (0 : ℝ), y x = c₁ * Complex.exp (ω * x) := by
    intro x hx
    rw [hc x hx, hc₂_zero, zero_mul, add_zero]
  have hy_zero : y 0 = c₁ := by
    have hleft : Tendsto y (𝓝[<] (0 : ℝ)) (𝓝 (y 0)) :=
      (hcont 0 (mem_Iic.mpr le_rfl)).mono_left (nhdsWithin_mono 0 Iio_subset_Iic_self)
    have hright : Tendsto (fun x : ℝ ↦ c₁ * Complex.exp (ω * x)) (𝓝[<] (0 : ℝ)) (𝓝 c₁) := by
      have hcont_exp : Continuous (fun x : ℝ ↦ c₁ * Complex.exp (ω * x)) :=
        continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal))
      have h0 : c₁ * Complex.exp (ω * ((0 : ℝ) : ℂ)) = c₁ := by
        rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
      simpa only [h0] using
        (hcont_exp.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have heq : EqOn y (fun x : ℝ ↦ c₁ * Complex.exp (ω * x)) (Iio 0) := hy_Iio
    exact tendsto_nhds_unique (hleft.congr' (eventuallyEq_of_mem self_mem_nhdsWithin heq)) hright
  intro x hx
  rcases eq_or_lt_of_le hx with rfl | hlt
  · simp
  · rw [hy_Iio x hlt, hy_zero]

/-- Uniqueness on `[0, ∞)` for `y'' = ω ^ 2 * y` when `0 < ω.re` and `y(x) → 0` as
`x → +∞`. -/
theorem eq_exp_neg_of_tendsto_atTop_of_deriv_deriv_eq {y y' : ℝ → ℂ} {ω : ℂ} (hω : 0 < ω.re)
    (hcont : ContinuousOn y (Set.Ici 0)) (hy : ∀ x : ℝ, 0 < x → HasDerivAt y (y' x) x)
    (hy' : ∀ x : ℝ, 0 < x → HasDerivAt y' (ω ^ 2 * y x) x)
    (htend : Filter.Tendsto y Filter.atTop (nhds 0)) :
    ∀ x : ℝ, 0 ≤ x → y x = y 0 * Complex.exp (-ω * x) := by
  have hcont' : ContinuousOn (fun x : ℝ ↦ y (-x)) (Iic 0) :=
    hcont.comp continuous_neg.continuousOn fun x hx ↦ neg_nonneg.mpr hx
  have hy_neg : ∀ x < (0 : ℝ), HasDerivAt (fun t : ℝ ↦ y (-t)) (-y' (-x)) x :=
    fun x hx ↦ hasDerivAt_comp_neg (hy (-x) (neg_pos.mpr hx))
  have hy'_neg : ∀ x < (0 : ℝ), HasDerivAt (fun t : ℝ ↦ -y' (-t)) (ω ^ 2 * y (-x)) x :=
    fun x hx ↦ hasDerivAt_neg_comp_neg (hy' (-x) (neg_pos.mpr hx))
  have htend' : Tendsto (fun x : ℝ ↦ y (-x)) atBot (𝓝 0) :=
    htend.comp tendsto_neg_atBot_atTop
  have hmain := eq_exp_of_tendsto_atBot_of_deriv_deriv_eq hω hcont' hy_neg hy'_neg htend'
  intro x hx
  have h := hmain (-x) (neg_nonpos.mpr hx)
  simpa [neg_zero, Complex.ofReal_neg, mul_neg, neg_mul] using h

/-- Uniqueness on `[-a, 0]` (`a > 0`) for `y'' = ω ^ 2 * y` with left Dirichlet condition
`y(-a) = 0` when `Complex.sinh (ω * a) ≠ 0`. -/
theorem eq_sinh_add_of_zero_left_of_deriv_deriv_eq {a : ℝ} (ha : 0 < a) {y y' : ℝ → ℂ} {ω : ℂ}
    (hω : Complex.sinh (ω * a) ≠ 0) (hcont : ContinuousOn y (Set.Icc (-a) 0))
    (hy_left : y (-a) = 0) (hy : ∀ x ∈ Set.Ioo (-a) 0, HasDerivAt y (y' x) x)
    (hy' : ∀ x ∈ Set.Ioo (-a) 0, HasDerivAt y' (ω ^ 2 * y x) x) :
    ∀ x ∈ Set.Icc (-a) 0, y x = y 0 * (Complex.sinh (ω * (x + a)) / Complex.sinh (ω * a)) := by
  have hω_ne : ω ≠ 0 := fun h ↦ by simp [h] at hω
  obtain ⟨c₁, c₂, hc⟩ := eq_add_exp_of_deriv_deriv_eq_sq_mul
    (convex_Ioo (-a) 0) isOpen_Ioo hω_ne hy hy'
  let g : ℝ → ℂ := fun x ↦ c₁ * Complex.exp (ω * x) + c₂ * Complex.exp (-ω * x)
  have hg_cont : ContinuousOn g (Icc (-a) 0) := by
    refine Continuous.continuousOn ?_
    exact (continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal))).add
      (continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)))
  have hIcc : EqOn y g (Icc (-a) 0) :=
    Set.EqOn.of_subset_closure hc hcont hg_cont Ioo_subset_Icc_self
      (by rw [closure_Ioo (neg_lt_zero.mpr ha).ne])
  have hleft_mem : (-a : ℝ) ∈ Icc (-a) 0 := left_mem_Icc.mpr (neg_nonpos.mpr ha.le)
  have hzero_mem : (0 : ℝ) ∈ Icc (-a) 0 := right_mem_Icc.mpr (neg_nonpos.mpr ha.le)
  have hrel : c₂ * Complex.exp (ω * a) = -c₁ * Complex.exp (-ω * a) := by
    have h0 := hIcc hleft_mem
    rw [hy_left] at h0
    simp only [g, Complex.ofReal_neg, mul_neg, neg_mul, neg_neg] at h0
    rw [← neg_mul] at h0
    linear_combination -h0
  have hsinh_eq : ∀ x ∈ Icc (-a) 0,
      Complex.exp (ω * a) * y x = 2 * c₁ * Complex.sinh (ω * (x + a)) := by
    intro x hx
    rw [hIcc hx]
    change Complex.exp (ω * a) * (c₁ * Complex.exp (ω * x) + c₂ * Complex.exp (-ω * x)) =
      2 * c₁ * ((Complex.exp (ω * (x + a)) - Complex.exp (-(ω * (x + a)))) / 2)
    have hexp₁ : Complex.exp (ω * a) * Complex.exp (ω * x) = Complex.exp (ω * (x + a)) := by
      rw [← Complex.exp_add]
      ring_nf
    have hexp₂ : Complex.exp (-ω * a) * Complex.exp (-ω * x) =
        Complex.exp (-(ω * (x + a))) := by
      rw [← Complex.exp_add]
      ring_nf
    calc Complex.exp (ω * a) * (c₁ * Complex.exp (ω * x) + c₂ * Complex.exp (-ω * x))
        = c₁ * (Complex.exp (ω * a) * Complex.exp (ω * x)) +
            (c₂ * Complex.exp (ω * a)) * Complex.exp (-ω * x) := by ring
      _ = c₁ * Complex.exp (ω * (x + a)) +
            (-c₁ * Complex.exp (-ω * a)) * Complex.exp (-ω * x) := by rw [hexp₁, hrel]
      _ = c₁ * (Complex.exp (ω * (x + a)) - Complex.exp (-(ω * (x + a)))) := by
          rw [← hexp₂]
          ring
      _ = 2 * c₁ * ((Complex.exp (ω * (x + a)) - Complex.exp (-(ω * (x + a)))) / 2) := by
          ring
  have hsinh_zero := hsinh_eq 0 hzero_mem
  simp only [Complex.ofReal_zero, zero_add] at hsinh_zero
  intro x hx
  have hmul : y x * Complex.sinh (ω * a) = y 0 * Complex.sinh (ω * (x + a)) := by
    apply mul_left_cancel₀ (Complex.exp_ne_zero (ω * a))
    calc Complex.exp (ω * a) * (y x * Complex.sinh (ω * a))
        = (Complex.exp (ω * a) * y x) * Complex.sinh (ω * a) := by ring
      _ = (2 * c₁ * Complex.sinh (ω * (x + a))) * Complex.sinh (ω * a) := by rw [hsinh_eq x hx]
      _ = (2 * c₁ * Complex.sinh (ω * a)) * Complex.sinh (ω * (x + a)) := by ring
      _ = (Complex.exp (ω * a) * y 0) * Complex.sinh (ω * (x + a)) := by rw [hsinh_zero]
      _ = Complex.exp (ω * a) * (y 0 * Complex.sinh (ω * (x + a))) := by ring
  rw [mul_div_assoc', eq_div_of_mul_eq hω hmul]

/-- Uniqueness on `[0, b]` (`b > 0`) for `y'' = ω ^ 2 * y` with right Dirichlet condition
`y(b) = 0` when `Complex.sinh (ω * b) ≠ 0`. -/
theorem eq_sinh_sub_of_zero_right_of_deriv_deriv_eq {b : ℝ} (hb : 0 < b) {y y' : ℝ → ℂ} {ω : ℂ}
    (hω : Complex.sinh (ω * b) ≠ 0) (hcont : ContinuousOn y (Set.Icc 0 b))
    (hy_right : y b = 0) (hy : ∀ x ∈ Set.Ioo 0 b, HasDerivAt y (y' x) x)
    (hy' : ∀ x ∈ Set.Ioo 0 b, HasDerivAt y' (ω ^ 2 * y x) x) :
    ∀ x ∈ Set.Icc 0 b, y x = y 0 * (Complex.sinh (ω * (b - x)) / Complex.sinh (ω * b)) := by
  have hcont' : ContinuousOn (fun x : ℝ ↦ y (-x)) (Icc (-b) 0) :=
    hcont.comp continuous_neg.continuousOn fun x hx ↦ ⟨neg_nonneg.mpr hx.2, neg_le.mpr hx.1⟩
  have hy_left' : y (-(-b)) = 0 := by simpa using hy_right
  have hy_neg : ∀ x ∈ Ioo (-b) 0, HasDerivAt (fun t : ℝ ↦ y (-t)) (-y' (-x)) x :=
    fun x hx ↦ hasDerivAt_comp_neg (hy (-x) ⟨neg_pos.mpr hx.2, neg_lt.mpr hx.1⟩)
  have hy'_neg : ∀ x ∈ Ioo (-b) 0, HasDerivAt (fun t : ℝ ↦ -y' (-t)) (ω ^ 2 * y (-x)) x :=
    fun x hx ↦ hasDerivAt_neg_comp_neg (hy' (-x) ⟨neg_pos.mpr hx.2, neg_lt.mpr hx.1⟩)
  have hmain := eq_sinh_add_of_zero_left_of_deriv_deriv_eq hb hω hcont' hy_left' hy_neg hy'_neg
  intro x hx
  have h := hmain (-x) ⟨neg_le_neg hx.2, neg_nonpos.mpr hx.1⟩
  simpa [neg_zero, Complex.ofReal_neg, Complex.ofReal_sub, sub_eq_add_neg, add_comm] using h

/-- Neumann uniqueness on `(-∞, 0]` for `y'' = ω ^ 2 * y` when `0 < ω.re`, `y(x) → 0` as
`x → -∞`, and `HasDerivWithinAt y q (Set.Iic 0) 0`. -/
theorem eq_exp_of_tendsto_atBot_of_hasDerivWithinAt_zero {y y' : ℝ → ℂ} {ω q : ℂ}
    (hω : 0 < ω.re) (hcont : ContinuousOn y (Set.Iic 0))
    (hy : ∀ x < (0 : ℝ), HasDerivAt y (y' x) x)
    (hy' : ∀ x < (0 : ℝ), HasDerivAt y' (ω ^ 2 * y x) x)
    (htend : Filter.Tendsto y Filter.atBot (nhds 0))
    (hneu : HasDerivWithinAt y q (Set.Iic 0) 0) :
    ∀ x ≤ (0 : ℝ), y x = (q / ω) * Complex.exp (ω * x) := by
  have hω_ne : ω ≠ 0 := fun h ↦ by simp [h] at hω
  have hy_eq : ∀ x ≤ (0 : ℝ), y x = y 0 * Complex.exp (ω * x) :=
    eq_exp_of_tendsto_atBot_of_deriv_deriv_eq hω hcont hy hy' htend
  have hexp : HasDerivAt (fun t : ℝ ↦ y 0 * Complex.exp (ω * t)) (y 0 * ω) 0 := by
    have h1 := (hasDerivAt_cexp_const_mul ω 0).const_mul (y 0)
    simpa only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] using h1
  have hev : y =ᶠ[𝓝[Set.Iic (0 : ℝ)] 0] fun t : ℝ ↦ y 0 * Complex.exp (ω * t) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact hy_eq x hx
  have h0 : y 0 = y 0 * Complex.exp (ω * ((0 : ℝ) : ℂ)) := hy_eq 0 le_rfl
  have hf_neu : HasDerivWithinAt y (y 0 * ω) (Set.Iic 0) 0 :=
    hexp.hasDerivWithinAt.congr_of_eventuallyEq hev h0
  have hq : q = y 0 * ω :=
    (uniqueDiffWithinAt_Iic (0 : ℝ)).eq_deriv (Set.Iic 0) hneu hf_neu
  have hy0 : y 0 = q / ω := eq_div_of_mul_eq hω_ne hq.symm
  intro x hx
  rw [hy_eq x hx, hy0]

/-- Neumann uniqueness on `[0, ∞)` for `y'' = ω ^ 2 * y` when `0 < ω.re`, `y(x) → 0` as
`x → +∞`, and `HasDerivWithinAt y q (Set.Ici 0) 0`. -/
theorem eq_exp_neg_of_tendsto_atTop_of_hasDerivWithinAt_zero {y y' : ℝ → ℂ} {ω q : ℂ}
    (hω : 0 < ω.re) (hcont : ContinuousOn y (Set.Ici 0))
    (hy : ∀ x : ℝ, 0 < x → HasDerivAt y (y' x) x)
    (hy' : ∀ x : ℝ, 0 < x → HasDerivAt y' (ω ^ 2 * y x) x)
    (htend : Filter.Tendsto y Filter.atTop (nhds 0))
    (hneu : HasDerivWithinAt y q (Set.Ici 0) 0) :
    ∀ x : ℝ, 0 ≤ x → y x = (-q / ω) * Complex.exp (-ω * x) := by
  have hω_ne : ω ≠ 0 := fun h ↦ by simp [h] at hω
  have hy_eq : ∀ x : ℝ, 0 ≤ x → y x = y 0 * Complex.exp (-ω * x) :=
    eq_exp_neg_of_tendsto_atTop_of_deriv_deriv_eq hω hcont hy hy' htend
  have hexp : HasDerivAt (fun t : ℝ ↦ y 0 * Complex.exp (-ω * t)) (y 0 * -ω) 0 := by
    have h1 := (hasDerivAt_cexp_const_mul (-ω) 0).const_mul (y 0)
    simpa only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] using h1
  have hev : y =ᶠ[𝓝[Set.Ici (0 : ℝ)] 0] fun t : ℝ ↦ y 0 * Complex.exp (-ω * t) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact hy_eq x hx
  have h0 : y 0 = y 0 * Complex.exp (-ω * ((0 : ℝ) : ℂ)) := hy_eq 0 le_rfl
  have hf_neu : HasDerivWithinAt y (y 0 * -ω) (Set.Ici 0) 0 :=
    hexp.hasDerivWithinAt.congr_of_eventuallyEq hev h0
  have hq : q = y 0 * -ω :=
    (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv (Set.Ici 0) hneu hf_neu
  have hy0 : y 0 = -q / ω := by
    rw [hq]
    field_simp [hω_ne]
  intro x hx
  rw [hy_eq x hx, hy0]

/-- Mixed Dirichlet–Neumann uniqueness on `[-a, 0]` (`a > 0`) for `y'' = ω ^ 2 * y` with left
Dirichlet condition `y(-a) = 0` and right Neumann condition
`HasDerivWithinAt y q (Set.Icc (-a) 0) 0`, assuming `Complex.sinh (ω * a) ≠ 0` and
`Complex.cosh (ω * a) ≠ 0`. -/
theorem eq_sinh_add_of_zero_left_of_hasDerivWithinAt_zero {a : ℝ} (ha : 0 < a)
    {y y' : ℝ → ℂ} {ω q : ℂ} (hsa : Complex.sinh (ω * a) ≠ 0)
    (hca : Complex.cosh (ω * a) ≠ 0) (hcont : ContinuousOn y (Set.Icc (-a) 0))
    (hy_left : y (-a) = 0) (hy : ∀ x ∈ Set.Ioo (-a) 0, HasDerivAt y (y' x) x)
    (hy' : ∀ x ∈ Set.Ioo (-a) 0, HasDerivAt y' (ω ^ 2 * y x) x)
    (hneu : HasDerivWithinAt y q (Set.Icc (-a) 0) 0) :
    ∀ x ∈ Set.Icc (-a) 0, y x = q * Complex.sinh (ω * (x + a)) / (ω * Complex.cosh (ω * a)) := by
  have hω_ne : ω ≠ 0 := fun h ↦ by simp [h] at hsa
  have hy_eq : ∀ x ∈ Set.Icc (-a) 0,
      y x = y 0 * (Complex.sinh (ω * (x + a)) / Complex.sinh (ω * a)) :=
    eq_sinh_add_of_zero_left_of_deriv_deriv_eq ha hsa hcont hy_left hy hy'
  have hsinh : HasDerivAt (fun t : ℝ ↦ Complex.sinh (ω * ((t : ℂ) + a)))
      (Complex.cosh (ω * a) * ω) 0 := by
    have h2 : HasDerivAt (fun z : ℂ ↦ Complex.sinh (ω * (z + a)))
        (Complex.cosh (ω * (((0 : ℝ) : ℂ) + a)) * ω) ((0 : ℝ) : ℂ) := by
      simpa only [mul_one] using
        (((hasDerivAt_id' ((0 : ℝ) : ℂ)).add_const (a : ℂ)).const_mul ω).csinh
    simpa only [Complex.ofReal_zero, zero_add] using h2.comp_ofReal
  have hf_deriv : HasDerivAt
      (fun t : ℝ ↦ y 0 * (Complex.sinh (ω * ((t : ℂ) + a)) / Complex.sinh (ω * a)))
      (y 0 * (Complex.cosh (ω * a) * ω / Complex.sinh (ω * a))) 0 :=
    (hsinh.div_const (Complex.sinh (ω * a))).const_mul (y 0)
  have hev : y =ᶠ[𝓝[Set.Icc (-a) 0] 0]
      fun t : ℝ ↦ y 0 * (Complex.sinh (ω * ((t : ℂ) + a)) / Complex.sinh (ω * a)) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact hy_eq x hx
  have hzero_mem : (0 : ℝ) ∈ Set.Icc (-a) 0 := right_mem_Icc.mpr (neg_nonpos.mpr ha.le)
  have h0 : y 0 = y 0 * (Complex.sinh (ω * (((0 : ℝ) : ℂ) + a)) / Complex.sinh (ω * a)) :=
    hy_eq 0 hzero_mem
  have hf_neu : HasDerivWithinAt y
      (y 0 * (Complex.cosh (ω * a) * ω / Complex.sinh (ω * a))) (Set.Icc (-a) 0) 0 :=
    hf_deriv.hasDerivWithinAt.congr_of_eventuallyEq hev h0
  have hud : UniqueDiffWithinAt ℝ (Set.Icc (-a) 0) 0 :=
    (uniqueDiffOn_Icc (neg_lt_zero.mpr ha)).uniqueDiffWithinAt hzero_mem
  have hq : q = y 0 * (Complex.cosh (ω * a) * ω / Complex.sinh (ω * a)) :=
    hud.eq_deriv (Set.Icc (-a) 0) hneu hf_neu
  have hy0 : y 0 = q * Complex.sinh (ω * a) / (ω * Complex.cosh (ω * a)) := by
    rw [hq]
    field_simp [hsa, hca, hω_ne]
  intro x hx
  rw [hy_eq x hx, hy0]
  field_simp [hsa, hca, hω_ne]

/-- Mixed Neumann–Dirichlet uniqueness on `[0, b]` (`b > 0`) for `y'' = ω ^ 2 * y` with right
Dirichlet condition `y(b) = 0` and left Neumann condition
`HasDerivWithinAt y q (Set.Icc 0 b) 0`, assuming `Complex.sinh (ω * b) ≠ 0` and
`Complex.cosh (ω * b) ≠ 0`. -/
theorem eq_sinh_sub_of_zero_right_of_hasDerivWithinAt_zero {b : ℝ} (hb : 0 < b)
    {y y' : ℝ → ℂ} {ω q : ℂ} (hsb : Complex.sinh (ω * b) ≠ 0)
    (hcb : Complex.cosh (ω * b) ≠ 0) (hcont : ContinuousOn y (Set.Icc 0 b))
    (hy_right : y b = 0) (hy : ∀ x ∈ Set.Ioo 0 b, HasDerivAt y (y' x) x)
    (hy' : ∀ x ∈ Set.Ioo 0 b, HasDerivAt y' (ω ^ 2 * y x) x)
    (hneu : HasDerivWithinAt y q (Set.Icc 0 b) 0) :
    ∀ x ∈ Set.Icc 0 b, y x = -q * Complex.sinh (ω * (b - x)) / (ω * Complex.cosh (ω * b)) := by
  have hω_ne : ω ≠ 0 := fun h ↦ by simp [h] at hsb
  have hy_eq : ∀ x ∈ Set.Icc 0 b,
      y x = y 0 * (Complex.sinh (ω * (b - x)) / Complex.sinh (ω * b)) :=
    eq_sinh_sub_of_zero_right_of_deriv_deriv_eq hb hsb hcont hy_right hy hy'
  have hsinh : HasDerivAt (fun t : ℝ ↦ Complex.sinh (ω * ((b : ℂ) - t)))
      (Complex.cosh (ω * b) * -ω) 0 := by
    have h2 : HasDerivAt (fun z : ℂ ↦ Complex.sinh (ω * ((b : ℂ) - z)))
        (Complex.cosh (ω * ((b : ℂ) - ((0 : ℝ) : ℂ))) * -ω) ((0 : ℝ) : ℂ) := by
      simpa only [mul_neg, mul_one] using
        (((hasDerivAt_id' ((0 : ℝ) : ℂ)).const_sub (b : ℂ)).const_mul ω).csinh
    simpa only [Complex.ofReal_zero, sub_zero] using h2.comp_ofReal
  have hf_deriv : HasDerivAt
      (fun t : ℝ ↦ y 0 * (Complex.sinh (ω * ((b : ℂ) - t)) / Complex.sinh (ω * b)))
      (y 0 * (Complex.cosh (ω * b) * -ω / Complex.sinh (ω * b))) 0 :=
    (hsinh.div_const (Complex.sinh (ω * b))).const_mul (y 0)
  have hev : y =ᶠ[𝓝[Set.Icc 0 b] 0]
      fun t : ℝ ↦ y 0 * (Complex.sinh (ω * ((b : ℂ) - t)) / Complex.sinh (ω * b)) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact hy_eq x hx
  have hzero_mem : (0 : ℝ) ∈ Set.Icc 0 b := left_mem_Icc.mpr hb.le
  have h0 : y 0 = y 0 * (Complex.sinh (ω * ((b : ℂ) - (0 : ℝ))) / Complex.sinh (ω * b)) :=
    hy_eq 0 hzero_mem
  have hf_neu : HasDerivWithinAt y
      (y 0 * (Complex.cosh (ω * b) * -ω / Complex.sinh (ω * b))) (Set.Icc 0 b) 0 :=
    hf_deriv.hasDerivWithinAt.congr_of_eventuallyEq hev h0
  have hud : UniqueDiffWithinAt ℝ (Set.Icc 0 b) 0 :=
    (uniqueDiffOn_Icc hb).uniqueDiffWithinAt hzero_mem
  have hq : q = y 0 * (Complex.cosh (ω * b) * -ω / Complex.sinh (ω * b)) :=
    hud.eq_deriv (Set.Icc 0 b) hneu hf_neu
  have hy0 : y 0 = -q * Complex.sinh (ω * b) / (ω * Complex.cosh (ω * b)) := by
    rw [hq]
    field_simp [hsb, hcb, hω_ne]
  intro x hx
  rw [hy_eq x hx, hy0]
  field_simp [hsb, hcb, hω_ne]

end ODE

end
