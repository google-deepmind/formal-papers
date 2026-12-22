module

public import PaperLib.Analysis.HeisenbergHeat.Group

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Gaveau–Hulanicki Heat Kernel on the $n$-Dimensional Heisenberg Group

This module constructs the concrete Gaveau–Hulanicki heat kernel $h_t(\eta)$ on the
$n$-dimensional real Heisenberg group `HeisenbergGroupN n` ($n \ge 1$) via the central Fourier
integral of the $2n$-dimensional Mehler kernel:
$$h_t(x, y, \tau) = \frac{1}{2(4\pi t)^{n+1}} \mathrm{Re}\!\int_{-\infty}^{\infty}
  \exp\!\left(\frac{i s \tau}{4t} - \frac{s \coth s}{4t}(\|x\|^2 + \|y\|^2)\right)
  \left(\frac{s}{\sinh s}\right)^n ds \qquad (t > 0),$$
extended by $0$ for $t \le 0$, and establishes its cosine integral representation, inversion and
coordinate-swap symmetries, parabolic dilation scaling, strict positivity at the identity,
horizontal-strip contour shift, Gaussian–Korányi upper bound, continuity, and Lebesgue
integrability.

## Main declarations

- `HeisenbergGroupN.sinhRatioR`, `HeisenbergGroupN.sCothR`,
  `HeisenbergGroupN.integrable_pow_mul_sinhRatioR_pow`,
  `HeisenbergGroupN.integrable_poly_mul_sinhRatioR_pow`
- `HeisenbergGroupN.ghIntegrand`, `HeisenbergGroupN.heisenbergHeatKernel`,
  `HeisenbergGroupN.heisenbergHeatKernel_def`, `HeisenbergGroupN.heisenbergHeatKernel_eq_gh`,
  `HeisenbergGroupN.heisenbergHeatKernel_of_nonpos`,
  `HeisenbergGroupN.heisenbergHeatKernel_eq_cos_integral`
- `HeisenbergGroupN.heisenbergHeatKernel_inv`, `HeisenbergGroupN.heisenbergHeatKernel_swapXY`,
  `HeisenbergGroupN.heisenbergHeatKernel_scaling`, `HeisenbergGroupN.heisenbergHeatKernel_eq_unit`,
  `HeisenbergGroupN.heisenbergHeatKernel_one_pos`
- `HeisenbergGroupN.abs_heisenbergHeatKernel_le`,
  `HeisenbergGroupN.continuous_heisenbergHeatKernel`,
  `HeisenbergGroupN.integrable_exp_neg_mul_koranyiNorm_sq`,
  `HeisenbergGroupN.integrable_heisenbergHeatKernel`
-/

@[expose] public section

open Complex Filter MeasureTheory Metric Set Topology
open scoped Real

namespace HeisenbergGroupN

/-! ### 1. Hyperbolic Kernel Primitives -/

section HyperbolicPrimitives

private noncomputable def sinhRatioC (z : ℂ) : ℂ :=
  if z = 0 then 1 else z / Complex.sinh z

private noncomputable def zCothC (z : ℂ) : ℂ :=
  if z = 0 then 1 else z * Complex.cosh z / Complex.sinh z

/-- The real hyperbolic kernel factor $s / \sinh s$, extended continuously by $1$ at $s = 0$. -/
noncomputable def sinhRatioR (s : ℝ) : ℝ :=
  if s = 0 then 1 else s / Real.sinh s

/-- Definitional unfolding of `HeisenbergGroupN.sinhRatioR`. -/
theorem sinhRatioR_def (s : ℝ) :
    sinhRatioR s = if s = 0 then 1 else s / Real.sinh s := rfl

@[simp, grind =]
theorem sinhRatioR_zero : sinhRatioR 0 = 1 := by simp [sinhRatioR]

/-- Formula for `HeisenbergGroupN.sinhRatioR` away from the origin. -/
theorem sinhRatioR_of_ne_zero {s : ℝ} (hs : s ≠ 0) :
    sinhRatioR s = s / Real.sinh s := by simp [sinhRatioR, hs]

/-- The real hyperbolic Mehler exponent factor $s \coth s = s \cosh s / \sinh s$, extended
continuously by $1$ at $s = 0$. -/
noncomputable def sCothR (s : ℝ) : ℝ :=
  if s = 0 then 1 else s * Real.cosh s / Real.sinh s

/-- Definitional unfolding of `HeisenbergGroupN.sCothR`. -/
theorem sCothR_def (s : ℝ) :
    sCothR s = if s = 0 then 1 else s * Real.cosh s / Real.sinh s := rfl

@[simp, grind =]
theorem sCothR_zero : sCothR 0 = 1 := by simp [sCothR]

/-- Formula for `HeisenbergGroupN.sCothR` away from the origin. -/
theorem sCothR_of_ne_zero {s : ℝ} (hs : s ≠ 0) :
    sCothR s = s * Real.cosh s / Real.sinh s := by simp [sCothR, hs]

private theorem abs_sinh_eq (s : ℝ) : |Real.sinh s| = Real.sinh |s| := by
  rcases le_total 0 s with h | h
  · rw [abs_of_nonneg h,
      abs_of_nonneg (by rw [← Real.sinh_zero]; exact Real.sinh_strictMono.monotone h)]
  · rw [abs_of_nonpos h, Real.sinh_neg,
      abs_of_nonpos (by rw [← Real.sinh_zero]; exact Real.sinh_strictMono.monotone h)]

private theorem four_fifths_pow_five_le_exp_neg_one : ((4 : ℝ) / 5) ^ 5 ≤ Real.exp (-1) := by
  have h5 : (4 : ℝ) / 5 ≤ Real.exp (-1 / 5) := by
    have := Real.add_one_le_exp (-1 / 5 : ℝ); linarith
  have hpow : Real.exp (-1 : ℝ) = Real.exp (-1 / 5) ^ 5 := by
    rw [← Real.exp_natCast_mul]; ring_nf
  rw [hpow]; exact pow_le_pow_left₀ (by norm_num) h5 5

private theorem sinhRatioC_ofReal (s : ℝ) : sinhRatioC (s : ℂ) = (sinhRatioR s : ℂ) := by
  by_cases hs : s = 0 <;> simp [sinhRatioC, sinhRatioR, hs, Complex.ofReal_sinh]

private theorem zCothC_ofReal (s : ℝ) : zCothC (s : ℂ) = (sCothR s : ℂ) := by
  by_cases hs : s = 0 <;> simp [zCothC, sCothR, hs, Complex.ofReal_sinh, Complex.ofReal_cosh]

/-- Evenness of `HeisenbergGroupN.sinhRatioR` on $\mathbb{R}$. -/
@[simp, grind =]
theorem sinhRatioR_even (s : ℝ) : sinhRatioR (-s) = sinhRatioR s := by
  by_cases hs : s = 0 <;> simp [sinhRatioR, hs, Real.sinh_neg, neg_div_neg_eq]

/-- Evenness of `HeisenbergGroupN.sCothR` on $\mathbb{R}$. -/
@[simp, grind =]
theorem sCothR_even (s : ℝ) : sCothR (-s) = sCothR s := by
  by_cases hs : s = 0 <;> simp [sCothR, hs, Real.sinh_neg, Real.cosh_neg]

/-- Strict positivity of `HeisenbergGroupN.sinhRatioR` on $\mathbb{R}$. -/
theorem sinhRatioR_pos (s : ℝ) : 0 < sinhRatioR s := by
  by_cases hs : s = 0
  · simp [hs]
  · rw [sinhRatioR_of_ne_zero hs]
    rcases lt_or_gt_of_ne hs with hlt | hgt
    · exact div_pos_of_neg_of_neg hlt (by rw [← Real.sinh_zero]; exact Real.sinh_strictMono hlt)
    · exact div_pos hgt (by rw [← Real.sinh_zero]; exact Real.sinh_strictMono hgt)

/-- Uniform lower bound $1 \le s \coth s$ on $\mathbb{R}$. -/
theorem one_le_sCothR (s : ℝ) : 1 ≤ sCothR s := by
  by_cases hs : s = 0
  · simp [hs]
  · rw [sCothR_of_ne_zero hs]
    have hkey : ∀ u : ℝ, 0 < u → Real.sinh u ≤ u * Real.cosh u := fun u hu ↦ by
      have hderiv : ∀ x : ℝ,
          HasDerivAt (fun x : ℝ ↦ x * Real.cosh x - Real.sinh x) (x * Real.sinh x) x := fun x ↦ by
        convert ((hasDerivAt_id' x).mul (Real.hasDerivAt_cosh x)).sub (Real.hasDerivAt_sinh x)
          using 1; ring
      have hmono : MonotoneOn (fun x : ℝ ↦ x * Real.cosh x - Real.sinh x) (Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt)
          (fun x _ ↦ (hderiv x).differentiableAt.differentiableWithinAt) fun x hx ↦ by
            rw [(hderiv x).deriv]
            have hx0 : 0 ≤ x := interior_subset hx
            exact mul_nonneg hx0 (by rw [← Real.sinh_zero]; exact Real.sinh_strictMono.monotone hx0)
      have h0 := hmono (le_refl (0 : ℝ)) hu.le hu.le
      simp only [zero_mul, Real.sinh_zero, sub_self] at h0; linarith
    rcases lt_or_gt_of_ne hs with hlt | hgt
    · rw [one_le_div_of_neg (by rw [← Real.sinh_zero]; exact Real.sinh_strictMono hlt)]
      have h := hkey (-s) (neg_pos.mpr hlt); rw [Real.sinh_neg, Real.cosh_neg] at h; linarith
    · rw [one_le_div (by rw [← Real.sinh_zero]; exact Real.sinh_strictMono hgt)]
      exact hkey s hgt

/-- Strict positivity of `HeisenbergGroupN.sCothR` on $\mathbb{R}$. -/
theorem sCothR_pos (s : ℝ) : 0 < sCothR s :=
  lt_of_lt_of_le zero_lt_one (one_le_sCothR s)

/-- Uniform upper bound $s / \sinh s \le 1$ on $\mathbb{R}$. -/
theorem sinhRatioR_le_one (s : ℝ) : sinhRatioR s ≤ 1 := by
  by_cases hs : s = 0
  · simp [hs]
  · rw [sinhRatioR_of_ne_zero hs]
    have hkey : ∀ u : ℝ, 0 < u → u ≤ Real.sinh u := fun u hu ↦ by
      have hderiv : ∀ x : ℝ, HasDerivAt (fun x : ℝ ↦ Real.sinh x - x) (Real.cosh x - 1) x :=
        fun x ↦ (Real.hasDerivAt_sinh x).sub (hasDerivAt_id x)
      have hmono : MonotoneOn (fun x : ℝ ↦ Real.sinh x - x) (Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt)
          (fun x _ ↦ (hderiv x).differentiableAt.differentiableWithinAt)
          (fun x _ ↦ by rw [(hderiv x).deriv]; linarith [Real.one_le_cosh x])
      have h0 := hmono (le_refl (0 : ℝ)) hu.le hu.le
      simp only [Real.sinh_zero, sub_self] at h0; linarith
    rcases lt_or_gt_of_ne hs with hlt | hgt
    · rw [div_le_one_of_neg (by rw [← Real.sinh_zero]; exact Real.sinh_strictMono hlt)]
      have h := hkey (-s) (neg_pos.mpr hlt); rw [Real.sinh_neg] at h; linarith
    · rw [div_le_one (by rw [← Real.sinh_zero]; exact Real.sinh_strictMono hgt)]
      exact hkey s hgt

private theorem abs_sinh_ge_exp_sub (s : ℝ) (hs : 1 ≤ |s|) :
    Real.exp |s| / 4 ≤ |Real.sinh s| := by
  rw [abs_sinh_eq, Real.sinh_eq]
  have h2 : (2 : ℝ) ≤ Real.exp (2 * |s|) := by have := Real.add_one_le_exp (2 * |s|); linarith
  have hmul : Real.exp (-|s|) * Real.exp (2 * |s|) = Real.exp |s| := by
    rw [← Real.exp_add]; ring_nf
  have hneg : Real.exp (-|s|) ≤ Real.exp |s| / 2 := by nlinarith [Real.exp_pos (-|s|)]
  linarith

/-- Global exponential decay bound $s / \sinh s \le 4(1 + |s|) e^{-|s|}$ on $\mathbb{R}$. -/
theorem sinhRatioR_le_exp_decay (s : ℝ) :
    sinhRatioR s ≤ 4 * (1 + |s|) * Real.exp (-|s|) := by
  by_cases hs : |s| < 1
  · have h1 := sinhRatioR_le_one s
    have h2 : Real.exp (-1) ≤ Real.exp (-|s|) := Real.exp_le_exp.mpr (by linarith)
    have h3 := four_fifths_pow_five_le_exp_neg_one
    nlinarith [Real.exp_pos (-|s|), abs_nonneg s]
  · push Not at hs
    have hs0 : s ≠ 0 := fun h ↦ by rw [h, abs_zero] at hs; linarith
    rw [← abs_of_pos (sinhRatioR_pos s), sinhRatioR_of_ne_zero hs0, abs_div]
    calc |s| / |Real.sinh s|
        ≤ |s| / (Real.exp |s| / 4) :=
          div_le_div_of_nonneg_left (abs_nonneg s) (by positivity) (abs_sinh_ge_exp_sub s hs)
      _ = 4 * |s| * Real.exp (-|s|) := by rw [Real.exp_neg]; ring
      _ ≤ 4 * (1 + |s|) * Real.exp (-|s|) := by nlinarith [Real.exp_pos (-|s|)]

/-- Linear growth bound $s \coth s \le 1 + |s|$ on $\mathbb{R}$. -/
theorem sCothR_le_one_add_abs (s : ℝ) : sCothR s ≤ 1 + |s| := by
  by_cases hs : s = 0
  · simp [hs]
  · have heven : sCothR s = sCothR |s| := by
      rcases le_total 0 s with h | h <;> [rw [abs_of_nonneg h]; rw [abs_of_nonpos h, sCothR_even]]
    rw [heven]
    have hu : 0 < |s| := abs_pos.mpr hs
    have hsh : 0 < Real.sinh |s| := by rw [← Real.sinh_zero]; exact Real.sinh_strictMono hu
    rw [sCothR_of_ne_zero hu.ne', div_le_iff₀ hsh]
    have h1 : |s| * Real.cosh |s| - |s| * Real.sinh |s| = |s| * Real.exp (-|s|) := by
      rw [Real.cosh_eq, Real.sinh_eq]; ring
    have h2 : Real.exp (-|s|) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h3 : |s| ≤ Real.sinh |s| := by
      have hle := sinhRatioR_le_one |s|
      rwa [sinhRatioR_of_ne_zero hu.ne', div_le_one hsh] at hle
    nlinarith

/-- Hyperbolic Pythagorean identity $(s \coth s)^2 - s^2 = (s / \sinh s)^2$ on $\mathbb{R}$. -/
theorem sCothR_sq_sub_sq (s : ℝ) : sCothR s ^ 2 - s ^ 2 = sinhRatioR s ^ 2 := by
  by_cases hs : s = 0
  · simp [hs]
  · have hsh : Real.sinh s ≠ 0 := by
      rw [← abs_pos, abs_sinh_eq, ← Real.sinh_zero]
      exact Real.sinh_strictMono (abs_pos.mpr hs)
    rw [sCothR_of_ne_zero hs, sinhRatioR_of_ne_zero hs]
    have hsq := Real.cosh_sq s
    field_simp
    nlinarith

/-- Factorization $s \coth s = (s / \sinh s) \cosh s$ on $\mathbb{R}$. -/
theorem sCothR_eq_sinhRatioR_mul_cosh (s : ℝ) : sCothR s = sinhRatioR s * Real.cosh s := by
  by_cases hs : s = 0 <;> simp [sCothR_def, sinhRatioR_def, hs, div_mul_eq_mul_div]

/-- Global continuity of `HeisenbergGroupN.sinhRatioR` on $\mathbb{R}$. -/
theorem continuous_sinhRatioR : Continuous sinhRatioR := by
  rw [continuous_iff_continuousAt]; intro s
  by_cases hs : s = 0
  · subst hs
    rw [ContinuousAt, sinhRatioR_zero]
    have h1 : HasDerivAt Real.sinh 1 0 := by simpa [Real.cosh_zero] using Real.hasDerivAt_sinh 0
    have hinv := (hasDerivAt_iff_tendsto_slope.mp h1).inv₀ one_ne_zero
    simp only [inv_one] at hinv
    rw [Metric.tendsto_nhds] at hinv ⊢
    intro ε hε
    filter_upwards [eventually_nhdsWithin_iff.mp (hinv ε hε)] with x hx
    by_cases hx0 : x = 0
    · simp [hx0, hε]
    · rw [show sinhRatioR x = (slope Real.sinh 0 x)⁻¹ by
        simp [sinhRatioR_of_ne_zero hx0, slope_def_field, Real.sinh_zero]]
      exact hx hx0
  · have hev : sinhRatioR =ᶠ[𝓝 s] fun x ↦ x / Real.sinh x := by
      filter_upwards [isOpen_ne.mem_nhds hs] with x hx; exact sinhRatioR_of_ne_zero hx
    rw [continuousAt_congr hev]
    have hsh : Real.sinh s ≠ 0 := by
      rw [← abs_pos, abs_sinh_eq, ← Real.sinh_zero]; exact Real.sinh_strictMono (abs_pos.mpr hs)
    exact continuousAt_id.div Real.continuous_sinh.continuousAt hsh

/-- Global continuity of `HeisenbergGroupN.sCothR` on $\mathbb{R}$. -/
theorem continuous_sCothR : Continuous sCothR := by
  rw [funext sCothR_eq_sinhRatioR_mul_cosh]
  exact continuous_sinhRatioR.mul Real.continuous_cosh

private theorem integrable_pow_mul_exp_neg_abs (k : ℕ) {c : ℝ} (hc : 0 < c) :
    Integrable (fun s : ℝ ↦ |s| ^ k * Real.exp (-c * |s|)) := by
  have hhalf : IntegrableOn (fun s : ℝ ↦ s ^ k * Real.exp (-c * s)) (Ioi 0) := by
    have hk : (-1 : ℝ) < (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    refine (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (k : ℝ)) hk zero_lt_one hc
      ).congr_fun (fun s _ ↦ ?_) measurableSet_Ioi
    simp only [Real.rpow_natCast, Real.rpow_one, neg_mul]
  have hpos : IntegrableOn (fun s : ℝ ↦ |s| ^ k * Real.exp (-c * |s|)) (Ioi 0) :=
    hhalf.congr_fun (fun s hs ↦ by simp [abs_of_pos (mem_Ioi.mp hs)]) measurableSet_Ioi
  have hneg : IntegrableOn (fun s : ℝ ↦ |s| ^ k * Real.exp (-c * |s|)) (Iic 0) := by
    have hcomp : IntegrableOn ((fun s : ℝ ↦ |s| ^ k * Real.exp (-c * |s|)) ∘ Neg.neg) (Ici 0) :=
      (hpos.congr_set_ae Ioi_ae_eq_Ici.symm).congr_fun (fun s _ ↦ by simp) measurableSet_Ici
    have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
    have hpre : Neg.neg ⁻¹' (Iic (0 : ℝ)) = Ici (0 : ℝ) := by ext x; simp
    rw [IntegrableOn, ← hpre] at hcomp
    exact (hmp.integrableOn_comp_preimage (MeasurableEquiv.neg ℝ).measurableEmbedding).mp hcomp
  have hunion := hneg.union hpos
  rwa [Iic_union_Ioi, integrableOn_univ] at hunion

/-- Every polynomial moment $|s|^k (s / \sinh s)^n$ ($k \in \mathbb{N}$, $n \ge 1$) is Lebesgue
integrable on $\mathbb{R}$. -/
theorem integrable_pow_mul_sinhRatioR_pow {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    Integrable (fun s : ℝ ↦ |s| ^ k * sinhRatioR s ^ n) := by
  have hdom : Integrable (fun s : ℝ ↦
      (4 : ℝ) * (|s| ^ k * Real.exp (-1 * |s|) + |s| ^ (k + 1) * Real.exp (-1 * |s|))) :=
    ((integrable_pow_mul_exp_neg_abs k zero_lt_one).add
      (integrable_pow_mul_exp_neg_abs (k + 1) zero_lt_one)).const_mul 4
  refine hdom.mono' ((continuous_abs.pow k).mul (continuous_sinhRatioR.pow n)).aestronglyMeasurable
    (Eventually.of_forall fun s ↦ ?_)
  have hpow : sinhRatioR s ^ n ≤ sinhRatioR s :=
    (pow_le_pow_of_le_one (sinhRatioR_pos s).le (sinhRatioR_le_one s) hn).trans (pow_one _).le
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg s) k)
    (pow_nonneg (sinhRatioR_pos s).le n))]
  have h1 := mul_le_mul_of_nonneg_left (hpow.trans (sinhRatioR_le_exp_decay s))
    (pow_nonneg (abs_nonneg s) k)
  have h2 : |s| ^ k * (4 * (1 + |s|) * Real.exp (-|s|)) =
      4 * (|s| ^ k * Real.exp (-1 * |s|) + |s| ^ (k + 1) * Real.exp (-1 * |s|)) := by
    rw [pow_succ]; ring_nf
  linarith

/-- Every polynomial-growth majorant $C (1 + |s|)^{\mathrm{deg}} (s / \sinh s)^n$ ($n \ge 1$) is
Lebesgue integrable on $\mathbb{R}$. -/
theorem integrable_poly_mul_sinhRatioR_pow {n : ℕ} (hn : 1 ≤ n) (C : ℝ) (deg : ℕ) :
    Integrable (fun s : ℝ ↦ C * (1 + |s|) ^ deg * sinhRatioR s ^ n) := by
  have hdom : Integrable (fun s : ℝ ↦
      |C| * 2 ^ deg * (|s| ^ 0 * sinhRatioR s ^ n + |s| ^ deg * sinhRatioR s ^ n)) :=
    ((integrable_pow_mul_sinhRatioR_pow hn 0).add
      (integrable_pow_mul_sinhRatioR_pow hn deg)).const_mul _
  have hcont : Continuous (fun s : ℝ ↦ C * (1 + |s|) ^ deg * sinhRatioR s ^ n) :=
    (continuous_const.mul ((continuous_const.add continuous_abs).pow deg)).mul
      (continuous_sinhRatioR.pow n)
  refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun s ↦ ?_)
  have hdeg_nn : 0 ≤ (1 + |s|) ^ deg := by positivity
  have hsr_nn : 0 ≤ sinhRatioR s ^ n := pow_nonneg (sinhRatioR_pos s).le n
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hdeg_nn, abs_of_nonneg hsr_nn,
    pow_zero, one_mul]
  have h1 : (1 + |s|) ^ deg ≤ 2 ^ deg * (1 + |s| ^ deg) := by
    rcases le_total |s| 1 with h | h
    · have := pow_le_pow_left₀ (by positivity) (show 1 + |s| ≤ 2 by linarith) deg
      nlinarith [pow_nonneg (abs_nonneg s) deg, pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) deg]
    · have := pow_le_pow_left₀ (by positivity) (show 1 + |s| ≤ 2 * |s| by linarith) deg
      rw [mul_pow] at this; nlinarith [pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) deg]
  have h2 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h1 (abs_nonneg C)) hsr_nn
  exact h2.trans_eq (by ring)

end HyperbolicPrimitives

/-! ### 2. Definition, Cosine Representation, Symmetries, and Scaling -/

section Definition

/-- The complexified Gaveau–Hulanicki integrand for $z \in \mathbb{C}$, with removable
singularities set to $1$ at $z = 0$. -/
noncomputable def ghIntegrand (n : ℕ) (t : ℝ) (η : HeisenbergGroupN n) (z : ℂ) : ℂ :=
  Complex.exp (Complex.I * z * (η.τ : ℂ) / (4 * t : ℂ) -
    (if z = 0 then 1 else z * Complex.cosh z / Complex.sinh z) *
      ((‖η.x‖ ^ 2 + ‖η.y‖ ^ 2 : ℝ) : ℂ) / (4 * t : ℂ)) *
    (if z = 0 then 1 else z / Complex.sinh z) ^ n

/-- Definitional unfolding of `HeisenbergGroupN.ghIntegrand`. -/
theorem ghIntegrand_def (n : ℕ) (t : ℝ) (η : HeisenbergGroupN n) (z : ℂ) :
    ghIntegrand n t η z =
      Complex.exp (Complex.I * z * (η.τ : ℂ) / (4 * t : ℂ) -
        (if z = 0 then 1 else z * Complex.cosh z / Complex.sinh z) *
          ((‖η.x‖ ^ 2 + ‖η.y‖ ^ 2 : ℝ) : ℂ) / (4 * t : ℂ)) *
        (if z = 0 then 1 else z / Complex.sinh z) ^ n := rfl

private theorem ghIntegrand_eq_complex (n : ℕ) (t : ℝ) (η : HeisenbergGroupN n) (z : ℂ) :
    ghIntegrand n t η z =
      Complex.exp (Complex.I * z * (η.τ : ℂ) / (4 * t : ℂ) -
        zCothC z * ((‖η.x‖ ^ 2 + ‖η.y‖ ^ 2 : ℝ) : ℂ) / (4 * t : ℂ)) * sinhRatioC z ^ n := by
  simp only [ghIntegrand, zCothC, sinhRatioC]

/-- The **Gaveau–Hulanicki heat kernel** $h_t(\eta)$ on `HeisenbergGroupN n`, defined for $t > 0$
by the central Fourier integral of the $2n$-dimensional Mehler kernel and extended by $0$ for
$t \le 0$. -/
noncomputable def heisenbergHeatKernel (n : ℕ) (t : ℝ) (η : HeisenbergGroupN n) : ℝ :=
  if 0 < t then
    (1 / (2 * (4 * π * t) ^ (n + 1))) *
      (∫ s : ℝ, Complex.exp (Complex.I * (s : ℂ) * (η.τ : ℂ) / (4 * t : ℂ) -
        (if (s : ℂ) = 0 then 1 else (s : ℂ) * Complex.cosh (s : ℂ) / Complex.sinh (s : ℂ)) *
          ((‖η.x‖ ^ 2 + ‖η.y‖ ^ 2 : ℝ) : ℂ) / (4 * t : ℂ)) *
        (if (s : ℂ) = 0 then 1 else (s : ℂ) / Complex.sinh (s : ℂ)) ^ n).re
  else 0

/-- Definitional unfolding of `HeisenbergGroupN.heisenbergHeatKernel`. -/
theorem heisenbergHeatKernel_def (n : ℕ) (t : ℝ) (η : HeisenbergGroupN n) :
    heisenbergHeatKernel n t η =
      if 0 < t then
        (1 / (2 * (4 * π * t) ^ (n + 1))) *
          (∫ s : ℝ, Complex.exp (Complex.I * (s : ℂ) * (η.τ : ℂ) / (4 * t : ℂ) -
            (if (s : ℂ) = 0 then 1 else (s : ℂ) * Complex.cosh (s : ℂ) / Complex.sinh (s : ℂ)) *
              ((‖η.x‖ ^ 2 + ‖η.y‖ ^ 2 : ℝ) : ℂ) / (4 * t : ℂ)) *
            (if (s : ℂ) = 0 then 1 else (s : ℂ) / Complex.sinh (s : ℂ)) ^ n).re
      else 0 := rfl

/-- Representation of `HeisenbergGroupN.heisenbergHeatKernel` for $t > 0$ via the real part of the
integral of `HeisenbergGroupN.ghIntegrand` along $\mathbb{R}$. -/
theorem heisenbergHeatKernel_eq_gh {n : ℕ} {t : ℝ} (ht : 0 < t) (η : HeisenbergGroupN n) :
    heisenbergHeatKernel n t η =
      (1 / (2 * (4 * π * t) ^ (n + 1))) * (∫ s : ℝ, ghIntegrand n t η (s : ℂ)).re := by
  simp only [heisenbergHeatKernel, ht, ↓reduceIte, ghIntegrand]

/-- Vanishing of `heisenbergHeatKernel` for nonpositive times $t \le 0$. -/
@[simp, grind =]
theorem heisenbergHeatKernel_of_nonpos {n : ℕ} {t : ℝ} (ht : t ≤ 0) (η : HeisenbergGroupN n) :
    heisenbergHeatKernel n t η = 0 := by
  simp [heisenbergHeatKernel, not_lt.mpr ht]

/-- Factorization of `HeisenbergGroupN.ghIntegrand` on the real axis $z = s \in \mathbb{R}$ into
its oscillatory central phase and real Mehler profile. -/
theorem ghIntegrand_ofReal (n : ℕ) (t : ℝ) (η : HeisenbergGroupN n) (s : ℝ) :
    ghIntegrand n t η (s : ℂ) =
      Complex.exp ((s * η.τ / (4 * t) : ℝ) * Complex.I) *
        ((Real.exp (-(sCothR s * (‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) / (4 * t))) * sinhRatioR s ^ n : ℝ) :
          ℂ) := by
  rw [ghIntegrand_eq_complex, zCothC_ofReal, sinhRatioC_ofReal, sub_eq_add_neg, Complex.exp_add,
    mul_assoc]
  congr 1
  · congr 1; push_cast; ring
  · rw [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_pow]; congr 2; push_cast; ring

/-- Pointwise domination of `HeisenbergGroupN.ghIntegrand` on the real axis by
$(s / \sinh s)^n$ for $t > 0$. -/
theorem norm_ghIntegrand_ofReal_le {n : ℕ} {t : ℝ} (ht : 0 < t)
    (η : HeisenbergGroupN n) (s : ℝ) :
    ‖ghIntegrand n t η (s : ℂ)‖ ≤ sinhRatioR s ^ n := by
  rw [ghIntegrand_ofReal, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le
      (pow_nonneg (sinhRatioR_pos s).le n))]
  have hexp : Real.exp (-(sCothR s * (‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) / (4 * t))) ≤ 1 := by
    refine Real.exp_le_one_iff.mpr ?_
    have := div_nonneg (mul_nonneg (sCothR_pos s).le (by positivity : 0 ≤ ‖η.x‖ ^ 2 + ‖η.y‖ ^ 2))
      (by linarith : (0 : ℝ) ≤ 4 * t)
    linarith
  exact (mul_le_mul_of_nonneg_right hexp (pow_nonneg (sinhRatioR_pos s).le n)).trans (one_mul _).le

/-- Continuity of `HeisenbergGroupN.ghIntegrand` along the real axis. -/
theorem continuous_ghIntegrand_real (n : ℕ) (t : ℝ) (η : HeisenbergGroupN n) :
    Continuous (fun s : ℝ ↦ ghIntegrand n t η (s : ℂ)) := by
  rw [funext (ghIntegrand_ofReal n t η)]
  have h1 : Continuous fun s : ℝ ↦ Complex.exp ((s * η.τ / (4 * t) : ℝ) * Complex.I) :=
    Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp ((continuous_id.mul continuous_const).div_const _)).mul
        continuous_const)
  have h2 : Continuous fun s : ℝ ↦
      Real.exp (-(sCothR s * (‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) / (4 * t))) * sinhRatioR s ^ n :=
    (Real.continuous_exp.comp
      (((continuous_sCothR.mul continuous_const).div_const _).neg)).mul
      (continuous_sinhRatioR.pow n)
  exact h1.mul (Complex.continuous_ofReal.comp h2)

/-- Integrability of `HeisenbergGroupN.ghIntegrand` along the real axis for $n \ge 1$ and
$t > 0$. -/
theorem integrable_ghIntegrand_real {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t)
    (η : HeisenbergGroupN n) :
    Integrable (fun s : ℝ ↦ ghIntegrand n t η (s : ℂ)) :=
  (by simpa using integrable_pow_mul_sinhRatioR_pow hn 0 : Integrable fun s ↦ sinhRatioR s ^ n
    ).mono' (continuous_ghIntegrand_real n t η).aestronglyMeasurable
    (Eventually.of_forall (norm_ghIntegrand_ofReal_le ht η))

/-- Vanishing of the imaginary part of the integral of `HeisenbergGroupN.ghIntegrand` over
$\mathbb{R}$ for $n \ge 1$ and $t > 0$. -/
theorem integral_ghIntegrand_im_eq_zero {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t)
    (η : HeisenbergGroupN n) :
    (∫ s : ℝ, ghIntegrand n t η (s : ℂ)).im = 0 := by
  rw [← Complex.imCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.imCLM
    (integrable_ghIntegrand_real hn ht η)]
  have him : ∀ s : ℝ, (ghIntegrand n t η (s : ℂ)).im =
      Real.sin (s * η.τ / (4 * t)) *
        Real.exp (-(sCothR s * (‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) / (4 * t))) * sinhRatioR s ^ n := fun s ↦ by
    rw [ghIntegrand_ofReal]
    simp only [Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add, mul_assoc]
  simp only [Complex.imCLM_apply, him]
  have hodd : ∀ s : ℝ,
      Real.sin ((-s) * η.τ / (4 * t)) *
        Real.exp (-(sCothR (-s) * (‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) / (4 * t))) * sinhRatioR (-s) ^ n =
      -(Real.sin (s * η.τ / (4 * t)) *
        Real.exp (-(sCothR s * (‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) / (4 * t))) * sinhRatioR s ^ n) := fun s ↦ by
    rw [sCothR_even, sinhRatioR_even,
      show (-s) * η.τ / (4 * t) = -(s * η.τ / (4 * t)) by ring, Real.sin_neg]; ring
  have hneg := (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
    (MeasurableEquiv.neg ℝ).measurableEmbedding (fun s : ℝ ↦
      Real.sin (s * η.τ / (4 * t)) *
        Real.exp (-(sCothR s * (‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) / (4 * t))) * sinhRatioR s ^ n)
  simp only [hodd, integral_neg] at hneg
  linarith

/-- Complex-valued integral formula for `HeisenbergGroupN.heisenbergHeatKernel` for $n \ge 1$ and
$t > 0$, without taking real parts. -/
theorem ofReal_heisenbergHeatKernel {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t)
    (η : HeisenbergGroupN n) :
    (heisenbergHeatKernel n t η : ℂ) =
      ((1 / (2 * (4 * π * t) ^ (n + 1)) : ℝ) : ℂ) * ∫ s : ℝ, ghIntegrand n t η (s : ℂ) := by
  rw [heisenbergHeatKernel_eq_gh ht, Complex.ofReal_mul]
  congr 1; apply Complex.ext <;> simp [integral_ghIntegrand_im_eq_zero hn ht η]

/-- Cosine integral representation of the Gaveau–Hulanicki heat kernel for $t > 0$ and $n \ge 1$. -/
theorem heisenbergHeatKernel_eq_cos_integral {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t)
    (η : HeisenbergGroupN n) :
    heisenbergHeatKernel n t η =
      (1 / (2 * (4 * π * t) ^ (n + 1))) *
        ∫ s : ℝ, Real.cos (s * η.τ / (4 * t)) *
          Real.exp (-(sCothR s * (‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) / (4 * t))) *
          sinhRatioR s ^ n := by
  rw [heisenbergHeatKernel_eq_gh ht]; congr 1
  rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM
    (integrable_ghIntegrand_real hn ht η)]
  refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
  simp only [Complex.reCLM_apply, ghIntegrand_ofReal, Complex.mul_re,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, mul_assoc]

/-- Symmetry under group inversion: $h_t(\eta^{-1}) = h_t(\eta)$. -/
@[simp, grind =]
theorem heisenbergHeatKernel_inv {n : ℕ} (hn : 1 ≤ n) (t : ℝ) (η : HeisenbergGroupN n) :
    heisenbergHeatKernel n t η⁻¹ = heisenbergHeatKernel n t η := by
  by_cases ht : 0 < t
  · rw [heisenbergHeatKernel_eq_cos_integral hn ht, heisenbergHeatKernel_eq_cos_integral hn ht]
    congr 1; refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
    simp only [inv_x, inv_y, inv_τ, norm_neg, mul_neg, neg_div, Real.cos_neg]
  · simp [not_lt.mp ht]

/-- Symmetry under coordinate swap `(x, y, τ) ↦ (y, x, -τ)`:
$h_t(\mathrm{swapXY}\,\eta) = h_t(\eta)$. -/
@[simp, grind =]
theorem heisenbergHeatKernel_swapXY {n : ℕ} (hn : 1 ≤ n) (t : ℝ) (η : HeisenbergGroupN n) :
    heisenbergHeatKernel n t (swapXY η) = heisenbergHeatKernel n t η := by
  by_cases ht : 0 < t
  · rw [heisenbergHeatKernel_eq_cos_integral hn ht, heisenbergHeatKernel_eq_cos_integral hn ht]
    congr 1; refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
    simp only [swapXY_x, swapXY_y, swapXY_τ, mul_neg, neg_div, Real.cos_neg, add_comm]
  · simp [not_lt.mp ht]

/-- Exact parabolic dilation scaling law:
$h_t(\xi) = \lambda^{2n+2} h_{\lambda^2 t}(\delta_\lambda \xi)$ for $t > 0$ and $\lambda > 0$. -/
theorem heisenbergHeatKernel_scaling (n : ℕ) {t r : ℝ} (ht : 0 < t) (hr : 0 < r)
    (η : HeisenbergGroupN n) :
    heisenbergHeatKernel n t η =
      r ^ (2 * n + 2) * heisenbergHeatKernel n (r ^ 2 * t) (dilation r η) := by
  have hrt : 0 < r ^ 2 * t := mul_pos (sq_pos_of_pos hr) ht
  rw [heisenbergHeatKernel_eq_gh ht, heisenbergHeatKernel_eq_gh hrt]
  have hint : ∀ s : ℝ, ghIntegrand n (r ^ 2 * t) (dilation r η) (s : ℂ) =
      ghIntegrand n t η (s : ℂ) := fun s ↦ by
    simp only [ghIntegrand, dilation_x, dilation_y, dilation_τ, norm_smul, Real.norm_eq_abs,
      abs_of_pos hr, mul_pow]
    have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    congr 2
    push_cast; field_simp
  simp_rw [hint]
  have hpow : (4 * π * (r ^ 2 * t)) ^ (n + 1) = r ^ (2 * n + 2) * (4 * π * t) ^ (n + 1) := by
    rw [show 4 * π * (r ^ 2 * t) = r ^ 2 * (4 * π * t) by ring, mul_pow, ← pow_mul,
      show 2 * (n + 1) = 2 * n + 2 by ring]
  rw [hpow]
  have hr0 : r ^ (2 * n + 2) ≠ 0 := pow_ne_zero _ hr.ne'
  have hpt : (4 * π * t) ^ (n + 1) ≠ 0 := by positivity
  field_simp

/-- Reduction to unit time: $h_t(\eta) = t^{-(n+1)} h_1(\delta_{t^{-1/2}} \eta)$ for $t > 0$. -/
theorem heisenbergHeatKernel_eq_unit (n : ℕ) {t : ℝ} (ht : 0 < t) (η : HeisenbergGroupN n) :
    heisenbergHeatKernel n t η =
      t ^ (-(n + 1 : ℤ)) * heisenbergHeatKernel n 1 (dilation (Real.sqrt t)⁻¹ η) := by
  have hr : 0 < (Real.sqrt t)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr ht)
  have ht1 : (Real.sqrt t)⁻¹ ^ 2 * t = 1 := by
    rw [inv_pow, Real.sq_sqrt ht.le, inv_mul_cancel₀ ht.ne']
  have h := heisenbergHeatKernel_scaling n ht hr η
  rw [ht1] at h
  rw [h]; congr 1
  rw [inv_pow, show 2 * n + 2 = 2 * (n + 1) by ring, pow_mul, Real.sq_sqrt ht.le,
    show -(n + 1 : ℤ) = -((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]

/-- Strict positivity of the Gaveau–Hulanicki heat kernel at the group identity for $t > 0$ and
$n \ge 1$. -/
theorem heisenbergHeatKernel_one_pos {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t) :
    0 < heisenbergHeatKernel n t 1 := by
  rw [heisenbergHeatKernel_eq_cos_integral hn ht 1]
  refine mul_pos (by positivity) ?_
  have heq : (fun s : ℝ ↦ Real.cos (s * (1 : HeisenbergGroupN n).τ / (4 * t)) *
      Real.exp (-(sCothR s * (‖(1 : HeisenbergGroupN n).x‖ ^ 2 + ‖(1 : HeisenbergGroupN n).y‖ ^ 2) /
        (4 * t))) * sinhRatioR s ^ n) = fun s ↦ sinhRatioR s ^ n := by
    ext s; simp
  rw [heq]
  exact integral_pos_of_integrable_nonneg_ne_zero (continuous_sinhRatioR.pow n)
    (by simpa using integrable_pow_mul_sinhRatioR_pow hn 0)
    (fun s ↦ pow_nonneg (sinhRatioR_pos s).le n) (x := 0)
    (pow_pos (sinhRatioR_pos 0) n).ne'

end Definition

/-! ### 3. Horizontal-Strip Contour Shift and Gaussian–Korányi Upper Bound -/

section ContourShiftAndUpperBound

private theorem sinh_re_im (z : ℂ) :
    (Complex.sinh z).re = Real.sinh z.re * Real.cos z.im ∧
    (Complex.sinh z).im = Real.cosh z.re * Real.sin z.im := by
  have hz : Complex.sinh z =
      ((Real.sinh z.re : ℂ) * (Real.cos z.im : ℂ)) +
      ((Real.cosh z.re : ℂ) * (Real.sin z.im : ℂ)) * Complex.I := by
    conv_lhs => rw [← Complex.re_add_im z]
    rw [Complex.sinh_add, Complex.sinh_mul_I, Complex.cosh_mul_I,
      Complex.ofReal_sinh, Complex.ofReal_cosh, Complex.ofReal_sin, Complex.ofReal_cos]; ring
  rw [hz]; constructor <;> simp only [Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero,
    mul_one, sub_zero, add_zero, zero_add, zero_mul]

private theorem cosh_re_im (z : ℂ) :
    (Complex.cosh z).re = Real.cosh z.re * Real.cos z.im ∧
    (Complex.cosh z).im = Real.sinh z.re * Real.sin z.im := by
  have hz : Complex.cosh z =
      ((Real.cosh z.re : ℂ) * (Real.cos z.im : ℂ)) +
      ((Real.sinh z.re : ℂ) * (Real.sin z.im : ℂ)) * Complex.I := by
    conv_lhs => rw [← Complex.re_add_im z]
    rw [Complex.cosh_add, Complex.sinh_mul_I, Complex.cosh_mul_I,
      Complex.ofReal_sinh, Complex.ofReal_cosh, Complex.ofReal_sin, Complex.ofReal_cos]; ring
  rw [hz]; constructor <;> simp only [Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero,
    mul_one, sub_zero, add_zero, zero_add, zero_mul]

private theorem normSq_sinh (z : ℂ) :
    Complex.normSq (Complex.sinh z) = Real.sinh z.re ^ 2 + Real.sin z.im ^ 2 := by
  rw [Complex.normSq_apply, (sinh_re_im z).1, (sinh_re_im z).2]
  nlinarith [Real.cosh_sq z.re, Real.sin_sq_add_cos_sq z.im]

private theorem sinh_ne_zero_of_abs_im_lt_pi {z : ℂ} (hz0 : z ≠ 0) (him : |z.im| < π) :
    Complex.sinh z ≠ 0 := by
  intro h0
  have hsq : Real.sinh z.re ^ 2 + Real.sin z.im ^ 2 = 0 := by rw [← normSq_sinh, h0, map_zero]
  have hre : Real.sinh z.re = 0 := by
    nlinarith [sq_nonneg (Real.sinh z.re), sq_nonneg (Real.sin z.im)]
  have him0 : Real.sin z.im = 0 := by
    nlinarith [sq_nonneg (Real.sinh z.re), sq_nonneg (Real.sin z.im)]
  have hre0 : z.re = 0 := by
    by_contra hne
    have := Real.sinh_strictMono (abs_pos.mpr hne)
    rw [Real.sinh_zero, ← abs_sinh_eq, hre, abs_zero] at this; linarith
  have him' : z.im = 0 := by
    rcases abs_lt.mp him with ⟨hlo, hhi⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < -z.im) (by linarith)
      rw [Real.sin_neg] at this; linarith
    · linarith [Real.sin_pos_of_pos_of_lt_pi hgt hhi]
  exact hz0 (Complex.ext hre0 him')

private theorem zCothC_re_formula (z : ℂ) :
    (z * Complex.cosh z / Complex.sinh z).re =
      (z.re * (Real.sinh z.re * Real.cosh z.re) + z.im * (Real.sin z.im * Real.cos z.im)) /
        (Real.sinh z.re ^ 2 + Real.sin z.im ^ 2) := by
  rw [Complex.div_re, normSq_sinh]
  have hs := sinh_re_im z; have hc := cosh_re_im z
  simp only [Complex.mul_re, Complex.mul_im, hs.1, hs.2, hc.1, hc.2, ← add_div]
  congr 1
  linear_combination
    z.re * Real.sinh z.re * Real.cosh z.re * Real.sin_sq_add_cos_sq z.im +
    z.im * Real.sin z.im * Real.cos z.im * Real.cosh_sq z.re

private theorem zCothC_re_nonneg_of_abs_im_le_one {z : ℂ} (him : |z.im| ≤ 1) :
    0 ≤ (zCothC z).re := by
  by_cases hz : z = 0
  · simp [zCothC, hz]
  · rw [zCothC, ite_eq_right_iff.mpr (fun h ↦ (hz h).elim), zCothC_re_formula z]
    refine div_nonneg (add_nonneg ?_ ?_) (by positivity)
    · have h1 : 0 ≤ z.re * Real.sinh z.re := by
        rcases le_total 0 z.re with h | h
        · exact mul_nonneg h (by rw [← Real.sinh_zero]; exact Real.sinh_strictMono.monotone h)
        · exact mul_nonneg_of_nonpos_of_nonpos h
            (by rw [← Real.sinh_zero]; exact Real.sinh_strictMono.monotone h)
      nlinarith [Real.cosh_pos z.re]
    · have hpi2 : |z.im| ≤ π / 2 := le_trans him (by linarith [Real.pi_gt_three])
      have hcos : 0 ≤ Real.cos z.im :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [abs_le.mp hpi2], (abs_le.mp hpi2).2⟩
      have hsin : 0 ≤ z.im * Real.sin z.im := by
        rcases le_total 0 z.im with h | h
        · exact mul_nonneg h (Real.sin_nonneg_of_nonneg_of_le_pi h
            (le_trans (abs_le.mp hpi2).2 (by linarith [Real.pi_pos])))
        · have hneg := Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr h)
            (by linarith [abs_le.mp hpi2, Real.pi_pos])
          rw [Real.sin_neg] at hneg; exact mul_nonneg_of_nonpos_of_nonpos h (by linarith)
      nlinarith

private theorem zCothC_re_ge_of_abs_im_eq_one {z : ℂ} (him : |z.im| = 1) :
    (1 : ℝ) / 10 ≤ (zCothC z).re := by
  have hz : z ≠ 0 := fun h ↦ by rw [h, Complex.zero_im, abs_zero] at him; norm_num at him
  have hsh := sinh_ne_zero_of_abs_im_lt_pi hz (by rw [him]; linarith [Real.pi_gt_three])
  rw [zCothC, ite_eq_right_iff.mpr (fun h ↦ (hz h).elim), zCothC_re_formula z]
  have hden_pos : 0 < Real.sinh z.re ^ 2 + Real.sin z.im ^ 2 := by
    rw [← normSq_sinh]; exact Complex.normSq_pos.mpr hsh
  rw [div_le_div_iff₀ (by norm_num) hden_pos]
  have hsin1 : (5 : ℝ) / 6 ≤ Real.sin 1 := by linarith [Real.sin_gt_sub_cube zero_lt_one]
  have hcos1 : (1 : ℝ) / 2 ≤ Real.cos 1 := by
    have hmono := Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num) (by linarith [Real.pi_pos])
      (show (1 : ℝ) ≤ π / 3 by linarith [Real.pi_gt_three])
    rwa [Real.cos_pi_div_three] at hmono
  have him_term : (5 : ℝ) / 12 ≤ z.im * (Real.sin z.im * Real.cos z.im) := by
    rcases (abs_eq zero_le_one).mp him with h1 | h1 <;>
      [rw [h1]; rw [h1, Real.sin_neg, Real.cos_neg]] <;> nlinarith
  have hsin_sq := Real.sin_sq_le_one z.im
  by_cases hs : |z.re| ≤ 1
  · have hre_nn : 0 ≤ z.re * (Real.sinh z.re * Real.cosh z.re) := by
      have h1 : 0 ≤ z.re * Real.sinh z.re := by
        rcases le_total 0 z.re with h | h
        · exact mul_nonneg h (by rw [← Real.sinh_zero]; exact Real.sinh_strictMono.monotone h)
        · exact mul_nonneg_of_nonpos_of_nonpos h
            (by rw [← Real.sinh_zero]; exact Real.sinh_strictMono.monotone h)
      nlinarith [Real.cosh_pos z.re]
    have hsh1 : Real.sinh 1 ≤ 3 / 2 := by
      rw [Real.sinh_eq]
      have hge := four_fifths_pow_five_le_exp_neg_one
      have he1 : Real.exp 1 ≤ 3125 / 1024 := by
        rw [Real.exp_neg, inv_eq_one_div, le_div_iff₀ (Real.exp_pos 1)] at hge; linarith
      linarith
    have hle1 : Real.sinh |z.re| ≤ Real.sinh 1 := Real.sinh_strictMono.monotone hs
    have hsh_nn : 0 ≤ Real.sinh |z.re| := by
      rw [← Real.sinh_zero]; exact Real.sinh_strictMono.monotone (abs_nonneg _)
    have hsh_le : Real.sinh z.re ^ 2 ≤ 3 := by rw [← sq_abs, abs_sinh_eq]; nlinarith
    nlinarith
  · push Not at hs
    have habs : |z.re| * |Real.sinh z.re| = z.re * Real.sinh z.re := by
      rcases le_total 0 z.re with h | h
      · rw [abs_of_nonneg h, abs_sinh_eq, abs_of_nonneg h]
      · rw [abs_of_nonpos h,
          abs_of_nonpos (by rw [← Real.sinh_zero]; exact Real.sinh_strictMono.monotone h)]
        ring
    have hch : |Real.sinh z.re| ≤ Real.cosh z.re := by
      rw [abs_le]; constructor <;> nlinarith [Real.cosh_sq z.re, Real.cosh_pos z.re]
    have hre_ge : Real.sinh z.re ^ 2 ≤ z.re * (Real.sinh z.re * Real.cosh z.re) := by
      rw [show Real.sinh z.re ^ 2 = |Real.sinh z.re| * |Real.sinh z.re| by rw [← sq, sq_abs],
        ← mul_assoc, ← habs]
      exact (mul_le_mul_of_nonneg_right (by nlinarith [abs_nonneg (Real.sinh z.re)])
        (abs_nonneg _)).trans (mul_le_mul_of_nonneg_left hch (by positivity))
    have hsh1_ge : 1 ≤ Real.sinh z.re ^ 2 := by
      have hpos : 0 < |z.re| := by linarith
      have hshpos : 0 < Real.sinh |z.re| := by
        rw [← Real.sinh_zero]; exact Real.sinh_strictMono hpos
      have hle := sinhRatioR_le_one |z.re|
      rw [sinhRatioR_of_ne_zero hpos.ne', div_le_one hshpos] at hle
      rw [← sq_abs, abs_sinh_eq]; nlinarith
    nlinarith

private theorem norm_sinhRatioC_le_of_abs_im_le_one {z : ℂ} (him : |z.im| ≤ 1) :
    ‖sinhRatioC z‖ ≤ 8 * (1 + |z.re|) * Real.exp (-|z.re|) := by
  by_cases hs : |z.re| < 1
  · by_cases hz : z = 0
    · simp [sinhRatioC, hz]
    · have hsh := sinh_ne_zero_of_abs_im_lt_pi hz
        (lt_of_le_of_lt him (by linarith [Real.pi_gt_three]))
      have hsin_lb : (1 / 2 : ℝ) * |z.im| ≤ |Real.sin z.im| := by
        rcases eq_or_ne z.im 0 with h0 | hy0
        · simp [h0]
        · have hypos : 0 < |z.im| := abs_pos.mpr hy0
          have habs : |Real.sin z.im| = Real.sin |z.im| := by
            rcases le_total 0 z.im with h | h
            · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h
                (le_trans (abs_le.mp him).2 (by linarith [Real.pi_gt_three])))]
            · rw [abs_of_nonpos h, Real.sin_neg, abs_of_nonpos (by
                have := Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr h)
                  (by linarith [abs_le.mp him, Real.pi_gt_three])
                rw [Real.sin_neg] at this; linarith)]
          rw [habs]
          nlinarith [Real.sin_gt_sub_cube hypos, sq_nonneg |z.im|]
      have hsinh_lb : |z.re| ≤ |Real.sinh z.re| := by
        by_cases hre : z.re = 0
        · simp [hre]
        · rw [abs_sinh_eq]
          have hpos : 0 < |z.re| := abs_pos.mpr hre
          have hshpos : 0 < Real.sinh |z.re| := by
            rw [← Real.sinh_zero]; exact Real.sinh_strictMono hpos
          have hle := sinhRatioR_le_one |z.re|
          rwa [sinhRatioR_of_ne_zero hpos.ne', div_le_one hshpos] at hle
      have hnorm_le : ‖sinhRatioC z‖ ≤ 2 := by
        rw [sinhRatioC, ite_eq_right_iff.mpr (fun h ↦ (hz h).elim), norm_div,
          div_le_iff₀ (norm_pos_iff.mpr hsh)]
        refine le_of_sq_le_sq ?_ (by positivity)
        rw [mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, normSq_sinh]
        have h2 : (1 / 4 : ℝ) * z.im ^ 2 ≤ Real.sin z.im ^ 2 := by
          rw [← sq_abs z.im, ← sq_abs (Real.sin z.im)]
          nlinarith [abs_nonneg z.im, abs_nonneg (Real.sin z.im)]
        have h3 : z.re ^ 2 ≤ Real.sinh z.re ^ 2 := by
          rw [← sq_abs z.re, ← sq_abs (Real.sinh z.re)]
          nlinarith [abs_nonneg z.re, abs_nonneg (Real.sinh z.re)]
        nlinarith
      have hexp : Real.exp (-1) ≤ Real.exp (-|z.re|) := Real.exp_le_exp.mpr (by linarith)
      nlinarith [four_fifths_pow_five_le_exp_neg_one, Real.exp_pos (-|z.re|), abs_nonneg z.re]
  · push Not at hs
    have hz : z ≠ 0 := fun h ↦ by rw [h, Complex.zero_re, abs_zero] at hs; linarith
    have hsh : Real.exp |z.re| / 4 ≤ ‖Complex.sinh z‖ :=
      (abs_sinh_ge_exp_sub z.re hs).trans <| le_of_sq_le_sq
        (by rw [sq_abs, Complex.sq_norm, normSq_sinh]; linarith [sq_nonneg (Real.sin z.im)])
        (norm_nonneg _)
    have hnorm_z : ‖z‖ ≤ 1 + |z.re| := by linarith [Complex.norm_le_abs_re_add_abs_im z]
    rw [sinhRatioC, ite_eq_right_iff.mpr (fun h ↦ (hz h).elim), norm_div]
    calc ‖z‖ / ‖Complex.sinh z‖
        ≤ (1 + |z.re|) / (Real.exp |z.re| / 4) :=
          div_le_div₀ (by positivity) hnorm_z (by positivity) hsh
      _ = 4 * (1 + |z.re|) * Real.exp (-|z.re|) := by rw [Real.exp_neg]; ring
      _ ≤ 8 * (1 + |z.re|) * Real.exp (-|z.re|) := by
          nlinarith [Real.exp_pos (-|z.re|), abs_nonneg z.re]

private theorem continuousOn_sinhRatioC_strip :
    ContinuousOn sinhRatioC {z : ℂ | |z.im| < π} := by
  intro z hz
  by_cases hz0 : z = 0
  · subst hz0
    refine ContinuousAt.continuousWithinAt ?_
    rw [ContinuousAt, sinhRatioC, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
    have h1 : HasDerivAt Complex.sinh 1 0 := by
      simpa [Complex.cosh_zero] using Complex.hasDerivAt_sinh 0
    have hinv := (hasDerivAt_iff_tendsto_slope.mp h1).inv₀ one_ne_zero
    simp only [inv_one] at hinv
    rw [Metric.tendsto_nhds] at hinv ⊢
    intro ε hε
    filter_upwards [eventually_nhdsWithin_iff.mp (hinv ε hε)] with w hw
    by_cases hw0 : w = 0
    · simp [sinhRatioC, hw0, hε]
    · rw [show sinhRatioC w = (slope Complex.sinh 0 w)⁻¹ by
        simp [sinhRatioC, hw0, slope_def_field, Complex.sinh_zero]]
      exact hw hw0
  · have hev : sinhRatioC =ᶠ[𝓝 z] fun w ↦ w / Complex.sinh w := by
      filter_upwards [isOpen_ne.mem_nhds hz0] with w hw; simp [sinhRatioC, hw]
    exact ((continuousAt_congr hev).mpr
      (continuousAt_id.div Complex.continuous_sinh.continuousAt
        (sinh_ne_zero_of_abs_im_lt_pi hz0 hz))).continuousWithinAt

private theorem continuousOn_zCothC_strip : ContinuousOn zCothC {z : ℂ | |z.im| < π} := by
  have heq : zCothC = fun z ↦ sinhRatioC z * Complex.cosh z := by
    ext z; by_cases hz : z = 0 <;> simp [zCothC, sinhRatioC, hz, div_mul_eq_mul_div]
  rw [heq]; exact continuousOn_sinhRatioC_strip.mul Complex.continuous_cosh.continuousOn

private theorem differentiableAt_sinhRatioC_of_ne_zero {z : ℂ} (hz0 : z ≠ 0) (him : |z.im| < π) :
    DifferentiableAt ℂ sinhRatioC z := by
  have hev : sinhRatioC =ᶠ[𝓝 z] fun w ↦ w / Complex.sinh w := by
    filter_upwards [isOpen_ne.mem_nhds hz0] with w hw; simp [sinhRatioC, hw]
  exact hev.differentiableAt_iff.mpr (differentiableAt_id.div
    Complex.differentiable_sinh.differentiableAt (sinh_ne_zero_of_abs_im_lt_pi hz0 him))

private theorem differentiableAt_zCothC_of_ne_zero {z : ℂ} (hz0 : z ≠ 0) (him : |z.im| < π) :
    DifferentiableAt ℂ zCothC z := by
  have heq : zCothC = fun w ↦ sinhRatioC w * Complex.cosh w := by
    ext w; by_cases hw : w = 0 <;> simp [zCothC, sinhRatioC, hw, div_mul_eq_mul_div]
  rw [heq]; exact (differentiableAt_sinhRatioC_of_ne_zero hz0 him).mul
    Complex.differentiable_cosh.differentiableAt

private theorem continuousOn_ghIntegrand_strip (n : ℕ) (t : ℝ) (η : HeisenbergGroupN n) :
    ContinuousOn (ghIntegrand n t η) {z : ℂ | |z.im| < π} := by
  rw [funext (ghIntegrand_eq_complex n t η)]
  exact (Complex.continuous_exp.comp_continuousOn <|
    (((continuousOn_const.mul continuousOn_id).mul continuousOn_const).div_const _).sub
      ((continuousOn_zCothC_strip.mul continuousOn_const).div_const _)).mul
    (continuousOn_sinhRatioC_strip.pow n)

private theorem differentiableAt_ghIntegrand_of_ne_zero (n : ℕ) (t : ℝ) (η : HeisenbergGroupN n)
    {z : ℂ} (hz0 : z ≠ 0) (him : |z.im| < π) :
    DifferentiableAt ℂ (ghIntegrand n t η) z := by
  rw [funext (ghIntegrand_eq_complex n t η)]
  exact (DifferentiableAt.cexp <|
    ((((differentiableAt_const _).mul differentiableAt_id).mul (differentiableAt_const _)).div_const
      _).sub (((differentiableAt_zCothC_of_ne_zero hz0 him).mul
      (differentiableAt_const _)).div_const _)).mul
    ((differentiableAt_sinhRatioC_of_ne_zero hz0 him).pow n)

private theorem norm_ghIntegrand_le_of_abs_im_le_one (n : ℕ) (t : ℝ)
    (η : HeisenbergGroupN n) {z : ℂ} (him : |z.im| ≤ 1) :
    ‖ghIntegrand n t η z‖ ≤
      Real.exp (-z.im * η.τ / (4 * t) - (zCothC z).re * (‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) / (4 * t)) *
        (8 * (1 + |z.re|) * Real.exp (-|z.re|)) ^ n := by
  rw [ghIntegrand_eq_complex, norm_mul, Complex.norm_exp, norm_pow]
  have hre : (Complex.I * z * (η.τ : ℂ) / (4 * (t : ℂ)) -
      zCothC z * ((‖η.x‖ ^ 2 + ‖η.y‖ ^ 2 : ℝ) : ℂ) / (4 * (t : ℂ))).re =
      -z.im * η.τ / (4 * t) - (zCothC z).re * (‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) / (4 * t) := by
    rw [show 4 * (t : ℂ) = ((4 * t : ℝ) : ℂ) by push_cast; ring,
      Complex.sub_re, Complex.div_ofReal_re, Complex.div_ofReal_re]
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, one_mul, zero_sub, mul_zero, sub_zero]
  rw [hre]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (norm_sinhRatioC_le_of_abs_im_le_one him) n)
    (Real.exp_pos _).le

private theorem integrable_eight_pow_decay {n : ℕ} (hn : 1 ≤ n) :
    Integrable (fun s : ℝ ↦ (8 * (1 + |s|) * Real.exp (-|s|)) ^ n) := by
  have hcont : Continuous (fun s : ℝ ↦ (8 * (1 + |s|) * Real.exp (-|s|)) ^ n) :=
    ((continuous_const.mul (continuous_const.add continuous_abs)).mul
      (Real.continuous_exp.comp continuous_abs.neg)).pow n
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdom : Integrable (fun s : ℝ ↦
      16 ^ n * (|s| ^ 0 * Real.exp (-(n : ℝ) * |s|) + |s| ^ n * Real.exp (-(n : ℝ) * |s|))) :=
    ((integrable_pow_mul_exp_neg_abs 0 hnpos).add
      (integrable_pow_mul_exp_neg_abs n hnpos)).const_mul (16 ^ n)
  refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun s ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_pow, mul_pow, ← Real.exp_natCast_mul]
  have h1 : (1 + |s|) ^ n ≤ 2 ^ n * (1 + |s| ^ n) := by
    rcases le_total |s| 1 with h | h
    · have := pow_le_pow_left₀ (by positivity) (show 1 + |s| ≤ 2 by linarith) n
      nlinarith [pow_nonneg (abs_nonneg s) n, pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) n]
    · have := pow_le_pow_left₀ (by positivity) (show 1 + |s| ≤ 2 * |s| by linarith) n
      rw [mul_pow] at this; nlinarith [pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) n]
  have hmul : (8 : ℝ) ^ n * (1 + |s|) ^ n ≤ 16 ^ n * (1 + |s| ^ n) := by
    calc (8 : ℝ) ^ n * (1 + |s|) ^ n
        ≤ 8 ^ n * (2 ^ n * (1 + |s| ^ n)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 16 ^ n * (1 + |s| ^ n) := by rw [← mul_assoc, ← mul_pow]; norm_num
  rw [show (n : ℝ) * -|s| = -(n : ℝ) * |s| by ring, pow_zero, one_mul]
  have := mul_le_mul_of_nonneg_right hmul (Real.exp_pos (-(n : ℝ) * |s|)).le
  linarith

private theorem ghIntegrand_strip_exp_le {n : ℕ} {t : ℝ} (ht : 0 < t)
    (η : HeisenbergGroupN n) {z : ℂ} (him : |z.im| ≤ 1) :
    Real.exp (-z.im * η.τ / (4 * t) - (zCothC z).re * (‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) / (4 * t)) ≤
      Real.exp (|η.τ| / (4 * t)) := by
  refine Real.exp_le_exp.mpr ?_
  have h1 : -z.im * η.τ ≤ |η.τ| := by
    have := neg_le_abs (z.im * η.τ); rw [abs_mul] at this
    linarith [mul_le_mul_of_nonneg_right him (abs_nonneg η.τ)]
  have h2 := div_nonneg (mul_nonneg (zCothC_re_nonneg_of_abs_im_le_one him)
    (by positivity : 0 ≤ ‖η.x‖ ^ 2 + ‖η.y‖ ^ 2)) (by linarith : (0 : ℝ) ≤ 4 * t)
  linarith [div_le_div_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ 4 * t)]

private theorem integrable_ghIntegrand_shifted {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t)
    (η : HeisenbergGroupN n) {σ : ℝ} (hσ : |σ| ≤ 1) :
    Integrable (fun s : ℝ ↦ ghIntegrand n t η ((s : ℂ) + (σ : ℂ) * Complex.I)) := by
  have hcont : Continuous (fun s : ℝ ↦ ghIntegrand n t η ((s : ℂ) + (σ : ℂ) * Complex.I)) :=
    (continuousOn_ghIntegrand_strip n t η).comp_continuous
      (Complex.continuous_ofReal.add continuous_const) fun s ↦ by
        simp only [Set.mem_ofPred_eq, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
          Complex.ofReal_re, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add]
        exact lt_of_le_of_lt hσ (by linarith [Real.pi_gt_three])
  refine ((integrable_eight_pow_decay hn).const_mul (Real.exp (|η.τ| / (4 * t)))).mono'
    hcont.aestronglyMeasurable (Eventually.of_forall fun s ↦ ?_)
  have him : |((s : ℂ) + (σ : ℂ) * Complex.I).im| ≤ 1 := by simpa using hσ
  have hle := norm_ghIntegrand_le_of_abs_im_le_one n t η him
  have hexp := ghIntegrand_strip_exp_le ht η him
  have hre : ((s : ℂ) + (σ : ℂ) * Complex.I).re = s := by simp
  rw [hre] at hle
  exact hle.trans (mul_le_mul_of_nonneg_right hexp (by positivity))

private theorem integral_ghIntegrand_shift {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t)
    (η : HeisenbergGroupN n) {σ : ℝ} (hσ : |σ| ≤ 1) :
    ∫ s : ℝ, ghIntegrand n t η (s : ℂ) =
      ∫ s : ℝ, ghIntegrand n t η ((s : ℂ) + (σ : ℂ) * Complex.I) := by
  let f := ghIntegrand n t η
  let I₁ : ℝ → ℂ := fun T ↦ ∫ s : ℝ in -T..T, f (s : ℂ)
  let I₂ : ℝ → ℂ := fun T ↦ ∫ s : ℝ in -T..T, f ((s : ℂ) + (σ : ℂ) * Complex.I)
  let V₁ : ℝ → ℂ := fun T ↦ ∫ y : ℝ in (0 : ℝ)..σ, f ((T : ℂ) + (y : ℂ) * Complex.I)
  let V₂ : ℝ → ℂ := fun T ↦ ∫ y : ℝ in (0 : ℝ)..σ, f ((-T : ℂ) + (y : ℂ) * Complex.I)
  have habs_uIcc : ∀ y ∈ uIcc (0 : ℝ) σ, |y| ≤ 1 := fun y hy ↦ by
    rcases le_total 0 σ with h | h
    · rw [uIcc_of_le h] at hy; rw [abs_of_nonneg hy.1]
      exact hy.2.trans (by rwa [abs_of_nonneg h] at hσ)
    · rw [uIcc_of_ge h] at hy; rw [abs_of_nonpos hy.2]
      have : -σ ≤ 1 := by rwa [abs_of_nonpos h] at hσ
      linarith [hy.1]
  have hrect : ∀ T : ℝ, I₁ T - I₂ T + Complex.I * V₁ T - Complex.I * V₂ T = 0 := fun T ↦ by
    have hc : ContinuousOn f (uIcc (-T : ℂ).re ((T : ℂ) + (σ : ℂ) * Complex.I).re ×ℂ
        uIcc (-T : ℂ).im ((T : ℂ) + (σ : ℂ) * Complex.I).im) :=
      (continuousOn_ghIntegrand_strip n t η).mono fun z hz ↦
        lt_of_le_of_lt (habs_uIcc z.im (by simpa using hz.2)) (by linarith [Real.pi_gt_three])
    have hd : ∀ z ∈ (uIoo (-T : ℂ).re ((T : ℂ) + (σ : ℂ) * Complex.I).re ×ℂ
        uIoo (-T : ℂ).im ((T : ℂ) + (σ : ℂ) * Complex.I).im) \ ({0} : Set ℂ),
        DifferentiableAt ℂ f z := fun z ⟨hz, hz0⟩ ↦
      differentiableAt_ghIntegrand_of_ne_zero n t η (Set.notMem_singleton_iff.mp hz0)
        (lt_of_le_of_lt (habs_uIcc z.im (uIoo_subset_uIcc_self (by simpa using hz.2)))
          (by linarith [Real.pi_gt_three]))
    simpa [I₁, I₂, V₁, V₂, f, smul_eq_mul] using
      Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable f
        (-T : ℂ) ((T : ℂ) + (σ : ℂ) * Complex.I) ({0} : Set ℂ) (Set.countable_singleton 0) hc hd
  have hV_bound : ∀ sgn : ℝ, |sgn| = 1 →
      Tendsto (fun T : ℝ ↦ ∫ y : ℝ in (0 : ℝ)..σ, f (((sgn * T : ℝ) : ℂ) + (y : ℂ) * Complex.I))
        atTop (𝓝 0) := fun sgn hsgn ↦ by
    refine squeeze_zero_norm' (a := fun T : ℝ ↦
        (Real.exp (|η.τ| / (4 * t)) * (8 * (1 + T) * Real.exp (-T)) ^ n) * |σ - 0|) ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦ ?_
      have him : |(((sgn * T : ℝ) : ℂ) + (y : ℂ) * Complex.I).im| ≤ 1 := by
        simpa using habs_uIcc y (uIoc_subset_uIcc hy)
      have hle := norm_ghIntegrand_le_of_abs_im_le_one n t η him
      have hre : (((sgn * T : ℝ) : ℂ) + (y : ℂ) * Complex.I).re = sgn * T := by simp
      rw [hre, abs_mul, hsgn, one_mul, abs_of_nonneg hT] at hle
      exact hle.trans
        (mul_le_mul_of_nonneg_right (ghIntegrand_strip_exp_le ht η him) (by positivity))
    · have h1 : Tendsto (fun T : ℝ ↦ Real.exp (-T)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
      have h2 : Tendsto (fun T : ℝ ↦ T * Real.exp (-T)) atTop (𝓝 0) := by
        simpa [Real.exp_neg, div_eq_mul_inv] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
      have hbase : Tendsto (fun T : ℝ ↦ 8 * (1 + T) * Real.exp (-T)) atTop (𝓝 0) := by
        have hsum := (h1.add h2).const_mul 8; simp only [add_zero, mul_zero] at hsum
        exact hsum.congr fun T ↦ by ring
      have hpow := hbase.pow n; rw [zero_pow (by omega : n ≠ 0)] at hpow
      simpa using (hpow.const_mul (Real.exp (|η.τ| / (4 * t)))).mul_const |σ - 0|
  have hI1 := intervalIntegral_tendsto_integral (integrable_ghIntegrand_real hn ht η)
    tendsto_neg_atTop_atBot tendsto_id
  have hI2 := intervalIntegral_tendsto_integral (integrable_ghIntegrand_shifted hn ht η hσ)
    tendsto_neg_atTop_atBot tendsto_id
  have hdiff : Tendsto (fun T : ℝ ↦ I₁ T - I₂ T) atTop (𝓝 0) := by
    rw [show (fun T : ℝ ↦ I₁ T - I₂ T) = fun T : ℝ ↦ Complex.I * V₂ T - Complex.I * V₁ T by
      ext T; linear_combination hrect T]
    simpa [V₁, V₂] using ((hV_bound (-1) (by norm_num)).const_mul Complex.I).sub
      ((hV_bound 1 (by norm_num)).const_mul Complex.I)
  exact sub_eq_zero.mp (tendsto_nhds_unique (hI1.sub hI2) hdiff)

private noncomputable def unitUpperConst (n : ℕ) : ℝ :=
  (1 / (2 * (4 * π) ^ (n + 1))) * ∫ s : ℝ, (8 * (1 + |s|) * Real.exp (-|s|)) ^ n

private theorem unitUpperConst_pos {n : ℕ} (hn : 1 ≤ n) : 0 < unitUpperConst n := by
  refine mul_pos (by positivity) (integral_pos_of_integrable_nonneg_ne_zero
    (((continuous_const.mul (continuous_const.add continuous_abs)).mul
      (Real.continuous_exp.comp continuous_abs.neg)).pow n)
    (integrable_eight_pow_decay hn) (fun _ ↦ by positivity) (x := 0) (by positivity))

private theorem abs_heisenbergHeatKernel_unit_le {n : ℕ} (hn : 1 ≤ n) (η : HeisenbergGroupN n) :
    |heisenbergHeatKernel n 1 η| ≤
      unitUpperConst n * Real.exp (-koranyiNorm η ^ 2 / 40) := by
  let σ : ℝ := if 0 ≤ η.τ then 1 else -1
  have hσ_abs : |σ| = 1 := by dsimp [σ]; split_ifs <;> norm_num
  have hσ_tau : -σ * η.τ = -|η.τ| := by
    dsimp [σ]; split_ifs with h <;> [rw [abs_of_nonneg h]; rw [abs_of_neg (not_le.mp h)]] <;> ring
  rw [heisenbergHeatKernel_eq_gh zero_lt_one, integral_ghIntegrand_shift hn zero_lt_one η hσ_abs.le,
    mul_one, abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * (4 * π) ^ (n + 1)))]
  have hint_le : ‖∫ s : ℝ, ghIntegrand n 1 η ((s : ℂ) + (σ : ℂ) * Complex.I)‖ ≤
      ∫ s : ℝ, Real.exp (-koranyiNorm η ^ 2 / 40) * (8 * (1 + |s|) * Real.exp (-|s|)) ^ n := by
    refine (norm_integral_le_integral_norm _).trans <| integral_mono
      (integrable_ghIntegrand_shifted hn zero_lt_one η hσ_abs.le).norm
      ((integrable_eight_pow_decay hn).const_mul _) fun s ↦ ?_
    have him : |((s : ℂ) + (σ : ℂ) * Complex.I).im| = 1 := by simpa using hσ_abs
    have hle := norm_ghIntegrand_le_of_abs_im_le_one n 1 η him.le
    have hre : ((s : ℂ) + (σ : ℂ) * Complex.I).re = s := by simp
    have him' : ((s : ℂ) + (σ : ℂ) * Complex.I).im = σ := by simp
    rw [hre, him'] at hle
    have hexp_le : Real.exp (-σ * η.τ / (4 * 1) -
        (zCothC ((s : ℂ) + (σ : ℂ) * Complex.I)).re * (‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) / (4 * 1)) ≤
        Real.exp (-koranyiNorm η ^ 2 / 40) := by
      refine Real.exp_le_exp.mpr ?_
      rw [hσ_tau, mul_one]
      have h1 := mul_le_mul_of_nonneg_right (zCothC_re_ge_of_abs_im_eq_one him)
        (by positivity : 0 ≤ ‖η.x‖ ^ 2 + ‖η.y‖ ^ 2)
      linarith [koranyiNorm_sq_le_sum η, abs_nonneg η.τ]
    exact hle.trans (mul_le_mul_of_nonneg_right hexp_le (by positivity))
  rw [integral_const_mul] at hint_le
  have hfinal := (Complex.abs_re_le_norm _).trans hint_le
  dsimp only [unitUpperConst]
  have hpre : 0 < 1 / (2 * (4 * π) ^ (n + 1)) := by positivity
  nlinarith

/-- **Gaussian–Korányi upper bound** for the Gaveau–Hulanicki heat kernel: for every $n \ge 1$,
there exists $C > 0$ such that for all $t > 0$ and $\eta \in \mathbf{H}_n$,
$$|h_t(\eta)| \le C\, t^{-(n+1)} \exp\!\left(-\frac{|\eta|_{\mathbf{H}_n}^2}{40 t}\right).$$ -/
theorem abs_heisenbergHeatKernel_le {n : ℕ} (hn : 1 ≤ n) :
    ∃ C > 0, ∀ {t : ℝ}, 0 < t → ∀ η : HeisenbergGroupN n,
      |heisenbergHeatKernel n t η| ≤
        C * t ^ (-(n + 1 : ℤ)) * Real.exp (-koranyiNorm η ^ 2 / (40 * t)) := by
  refine ⟨unitUpperConst n, unitUpperConst_pos hn, fun {t} ht η ↦ ?_⟩
  rw [heisenbergHeatKernel_eq_unit n ht η, abs_mul, abs_of_pos (zpow_pos ht (-(n + 1 : ℤ)))]
  have hu := abs_heisenbergHeatKernel_unit_le hn (dilation (Real.sqrt t)⁻¹ η)
  have hkor : koranyiNorm (dilation (Real.sqrt t)⁻¹ η) ^ 2 = koranyiNorm η ^ 2 / t := by
    rw [koranyiNorm_dilation, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr ht)), mul_pow, inv_pow,
      Real.sq_sqrt ht.le, inv_mul_eq_div]
  rw [hkor, show -(koranyiNorm η ^ 2 / t) / 40 = -koranyiNorm η ^ 2 / (40 * t) by ring] at hu
  calc t ^ (-(n + 1 : ℤ)) * |heisenbergHeatKernel n 1 (dilation (Real.sqrt t)⁻¹ η)|
      ≤ t ^ (-(n + 1 : ℤ)) * (unitUpperConst n * Real.exp (-koranyiNorm η ^ 2 / (40 * t))) :=
        mul_le_mul_of_nonneg_left hu (zpow_pos ht _).le
    _ = unitUpperConst n * t ^ (-(n + 1 : ℤ)) * Real.exp (-koranyiNorm η ^ 2 / (40 * t)) := by
        ring

/-- For every $n \ge 1$ and $t > 0$, the Gaveau–Hulanicki heat kernel is continuous on
`HeisenbergGroupN n`. -/
theorem continuous_heisenbergHeatKernel {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t) :
    Continuous (heisenbergHeatKernel n t) := by
  rw [funext (heisenbergHeatKernel_eq_gh ht)]
  refine continuous_const.mul (Complex.continuous_re.comp ?_)
  refine continuous_of_dominated (bound := fun s : ℝ ↦ sinhRatioR s ^ n)
    (fun η ↦ (continuous_ghIntegrand_real n t η).aestronglyMeasurable)
    (fun η ↦ Eventually.of_forall (norm_ghIntegrand_ofReal_le ht η))
    (by simpa using integrable_pow_mul_sinhRatioR_pow hn 0) (Eventually.of_forall fun s ↦ ?_)
  rw [funext fun η ↦ ghIntegrand_ofReal n t η s]
  have hx : Continuous (fun η : HeisenbergGroupN n ↦ η.x) :=
    continuous_fst.comp homeomorphProd.continuous
  have hy : Continuous (fun η : HeisenbergGroupN n ↦ η.y) :=
    continuous_fst.comp (continuous_snd.comp homeomorphProd.continuous)
  have hτ : Continuous (fun η : HeisenbergGroupN n ↦ η.τ) :=
    continuous_snd.comp (continuous_snd.comp homeomorphProd.continuous)
  exact (Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp ((continuous_const.mul hτ).div_const _)).mul
      continuous_const)).mul (Complex.continuous_ofReal.comp <|
        (Real.continuous_exp.comp
          (((continuous_const.mul ((hx.norm.pow 2).add (hy.norm.pow 2))).div_const _).neg)).mul
          continuous_const)

/-- For every $n \in \mathbb{N}$ and $c > 0$, the exponential Gaussian–Korányi profile
$\eta \mapsto \exp(-c |\eta|_{\mathbf{H}_n}^2)$ is integrable on `HeisenbergGroupN n`. -/
theorem integrable_exp_neg_mul_koranyiNorm_sq (n : ℕ) {c : ℝ} (hc : 0 < c) :
    Integrable (fun η : HeisenbergGroupN n ↦ Real.exp (-c * koranyiNorm η ^ 2)) := by
  have hc' : 0 < c / Real.sqrt 2 := div_pos hc (Real.sqrt_pos.mpr zero_lt_two)
  have hx : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      Real.exp (-(c / Real.sqrt 2) * ‖x‖ ^ 2)) := by
    refine (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := EuclideanSpace ℝ (Fin n))
      (b := ((c / Real.sqrt 2 : ℝ) : ℂ)) (by simpa using hc') 0 0).norm.congr
      (Eventually.of_forall fun x ↦ ?_)
    simp only [zero_mul, add_zero, Complex.norm_exp]; congr 1
    rw [show -((c / Real.sqrt 2 : ℝ) : ℂ) * (‖x‖ : ℂ) ^ 2 =
      ((-(c / Real.sqrt 2) * ‖x‖ ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
  have hprod := hx.mul_prod (hx.mul_prod (by simpa using integrable_pow_mul_exp_neg_abs 0 hc' :
    Integrable fun τ : ℝ ↦ Real.exp (-(c / Real.sqrt 2) * |τ|)))
  have hmp : MeasurePreserving (measurableEquivProd (n := n)) volume volume :=
    (⟨measurableEquivProd.symm.measurable, volume_def.symm⟩ :
      MeasurePreserving (measurableEquivProd (n := n)).symm volume volume).symm
      (e := measurableEquivProd.symm)
  have hdom := (hmp.integrable_comp_emb measurableEquivProd.measurableEmbedding).mpr hprod
  have hkor_cont : Continuous (fun η : HeisenbergGroupN n ↦ koranyiNorm η) :=
    (continuous_id.dist continuous_const).congr fun η ↦ dist_one_right η
  refine hdom.mono'
    (Real.continuous_exp.comp (continuous_const.mul (hkor_cont.pow 2))).aestronglyMeasurable
    (Eventually.of_forall fun η ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  change Real.exp (-c * koranyiNorm η ^ 2) ≤
    Real.exp (-(c / Real.sqrt 2) * ‖η.x‖ ^ 2) *
      (Real.exp (-(c / Real.sqrt 2) * ‖η.y‖ ^ 2) * Real.exp (-(c / Real.sqrt 2) * |η.τ|))
  rw [← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hdiv : (‖η.x‖ ^ 2 + ‖η.y‖ ^ 2 + |η.τ|) / Real.sqrt 2 ≤ koranyiNorm η ^ 2 := by
    rw [div_le_iff₀ hsqrt]; linarith [sum_le_sqrt_two_mul_koranyiNorm_sq η]
  have hmul := mul_le_mul_of_nonneg_left hdiv hc.le
  linarith [show -(c / Real.sqrt 2) * ‖η.x‖ ^ 2 +
    (-(c / Real.sqrt 2) * ‖η.y‖ ^ 2 + -(c / Real.sqrt 2) * |η.τ|) =
    -(c * ((‖η.x‖ ^ 2 + ‖η.y‖ ^ 2 + |η.τ|) / Real.sqrt 2)) by ring]

/-- For every $n \ge 1$ and $t > 0$, the Gaveau–Hulanicki heat kernel is integrable on
`HeisenbergGroupN n`. -/
theorem integrable_heisenbergHeatKernel {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t) :
    Integrable (heisenbergHeatKernel n t) := by
  obtain ⟨C, _, hbound⟩ := abs_heisenbergHeatKernel_le hn
  refine ((integrable_exp_neg_mul_koranyiNorm_sq n (c := 1 / (40 * t)) (by positivity)).const_mul
    (C * t ^ (-(n + 1 : ℤ)))).mono' (continuous_heisenbergHeatKernel hn ht).aestronglyMeasurable
    (Eventually.of_forall fun η ↦ ?_)
  rw [Real.norm_eq_abs, show -(1 / (40 * t)) * koranyiNorm η ^ 2 =
    -koranyiNorm η ^ 2 / (40 * t) by ring]
  exact hbound ht η

end ContourShiftAndUpperBound

end HeisenbergGroupN
