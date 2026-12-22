module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.ExpDecay
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.PrimeZetaEm
public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaMellinKernel
public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaSmoothedShift
public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaStirlingKernel
public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaZeroCount

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Explicit Smoothed Approximate Functional Equation for `hardyZ`

This module combines the smoothed Mellin representation of `hardyZ` (`ZetaSmoothedShift`), the
rational-kernel Mellin inversion formulas (`ZetaMellinKernel`), and the explicit Stirling /
log-Gamma bounds (`ZetaStirlingKernel`) to prove an explicit first-order smoothed approximate
functional equation for Hardy's `Z`-function valid for `180 ≤ t`, `6 ≤ A ≤ 16`, `30 * A ≤ t`,
and `1 ≤ N`.

## Main definitions and results

* `ExplicitPrimeAbundancy.vertical_shift_ratKernel`: general pole-free vertical contour shift
  against `exp (y * w) * ratKernel A w` on `[a, b] ⊂ (0, A)`.
* `ExplicitPrimeAbundancy.ratSum1`: the first-order smoothed rational-kernel Dirichlet sum
  approximating `hardyZ t / 2`.
* `ExplicitPrimeAbundancy.abs_hardyZ_sub_two_re_ratSum1_le`: explicit bound for
  `|hardyZ t - 2 * (exp (I * riemannSiegelTheta t) * ratSum1 t A N).re|`.
* `ExplicitPrimeAbundancy.abs_hardyZ_sub_two_re_thetaMain_ratSum1_le`: phase-rotated version
  replacing `riemannSiegelTheta t` with the elementary main term `thetaMain t`.
-/

namespace ExplicitPrimeAbundancy

open Complex Filter MeasureTheory Real Set Topology

public section

/-! ### 1. Pole-free vertical contour shift against `ratKernel` -/

/-- Tail decay bound for `ratKernel A w` when `A ≤ |w.im|`. -/
private lemma norm_ratKernel_im_ge {A : ℝ} (hA : 1 ≤ A) {w : ℂ} (hw : A ≤ |w.im|) :
    ‖ratKernel A w‖ ≤ 3 * (π / A) * Real.exp (-(π / A) * |w.im|) := by
  rw [ratKernel_eq, norm_div, Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ π / A)]
  have hsplit : ((π / A : ℝ) : ℂ) * w =
      (((π / A) * w.re : ℝ) : ℂ) + (((π / A) * w.im : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp
  rw [hsplit]
  have hsh : Real.sinh ((π / A) * |w.im|) ≤
      ‖Complex.sin ((((π / A) * w.re : ℝ) : ℂ) + (((π / A) * w.im : ℝ) : ℂ) * I)‖ := by
    have h := abs_sinh_le_norm_sin_add_mul_I ((π / A) * w.re) ((π / A) * w.im)
    rwa [abs_sinh_eq_sinh_abs, abs_mul, abs_of_pos (by positivity : 0 < π / A)] at h
  have hge1 : 1 ≤ (π / A) * |w.im| := by
    have h1 : π ≤ (π / A) * |w.im| := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]; nlinarith only [hw, Real.pi_pos]
    linarith only [h1, Real.two_le_pi]
  calc (π / A) / ‖Complex.sin _‖
      ≤ (π / A) / Real.sinh ((π / A) * |w.im|) :=
        div_le_div_of_nonneg_left (by positivity) (Real.sinh_pos_iff.mpr (by linarith)) hsh
    _ = (π / A) * (Real.sinh ((π / A) * |w.im|))⁻¹ := div_eq_mul_inv _ _
    _ ≤ (π / A) * (3 * Real.exp (-((π / A) * |w.im|))) :=
        mul_le_mul_of_nonneg_left (inv_sinh_le_three_exp_neg hge1) (by positivity)
    _ = 3 * (π / A) * Real.exp (-(π / A) * |w.im|) := by ring_nf

/-- Integrability of `F (σ + i v) * exp (y * (σ + i v)) * ratKernel A (σ + i v)` for any
continuous function `F` on the vertical line `Re w = σ ∈ (0, A)` with polynomial growth. -/
private lemma integrable_mul_exp_ratKernel {F : ℂ → ℂ} {A σ y C B : ℝ} {m : ℕ}
    (hA : 0 < A) (hσ0 : 0 < σ) (hσA : σ < A) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hcont : Continuous (fun v : ℝ ↦ F ((σ : ℂ) + (v : ℂ) * I)))
    (hgrow : ∀ v : ℝ, ‖F ((σ : ℂ) + (v : ℂ) * I)‖ ≤ C * (|v| + B) ^ m) :
    Integrable (fun v : ℝ ↦ F ((σ : ℂ) + (v : ℂ) * I) *
      Complex.exp ((y : ℂ) * ((σ : ℂ) + (v : ℂ) * I)) *
      ratKernel A ((σ : ℂ) + (v : ℂ) * I)) volume := by
  have hrat_fun : ratKernel A = fun q : ℂ ↦
      ((π / A : ℝ) : ℂ) / Complex.sin (((π / A : ℝ) : ℂ) * q) :=
    funext fun q ↦ ratKernel_eq A q
  have hmap : Continuous (fun v : ℝ ↦ (σ : ℂ) + (v : ℂ) * I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hK_cont : Continuous (fun v : ℝ ↦ ratKernel A ((σ : ℂ) + (v : ℂ) * I)) := by
    rw [hrat_fun]
    exact continuous_const.div (Complex.continuous_sin.comp (continuous_const.mul hmap))
      (fun v ↦ ratKernel_sin_ne_zero hA (by simpa using hσ0) (by simpa using hσA))
  have hprod_cont : Continuous (fun v : ℝ ↦ F ((σ : ℂ) + (v : ℂ) * I) *
      Complex.exp ((y : ℂ) * ((σ : ℂ) + (v : ℂ) * I)) *
      ratKernel A ((σ : ℂ) + (v : ℂ) * I)) :=
    (hcont.mul (Complex.continuous_exp.comp (continuous_const.mul hmap))).mul hK_cont
  set K₀ : ℝ := C * Real.exp (y * σ) * ((π / A) * (Real.exp 1 / Real.sin (π * σ / A) + 3))
  refine Integrable.mono'
    ((integrable_add_abs_pow_mul_exp_neg (by positivity : 0 < π / A) hB m).const_mul K₀)
    hprod_cont.aestronglyMeasurable (Eventually.of_forall fun v ↦ ?_)
  rw [norm_mul, norm_mul, Complex.norm_exp]
  have hre : ((y : ℂ) * ((σ : ℂ) + (v : ℂ) * I)).re = y * σ := by simp
  rw [hre]
  have h1 := hgrow v
  have h2 := norm_ratKernel_le_decay hA hσ0 hσA v
  calc ‖F ((σ : ℂ) + (v : ℂ) * I)‖ * Real.exp (y * σ) *
          ‖ratKernel A ((σ : ℂ) + (v : ℂ) * I)‖
      ≤ (C * (|v| + B) ^ m) * Real.exp (y * σ) *
          ((π / A) * (Real.exp 1 / Real.sin (π * σ / A) + 3) *
            Real.exp (-(π / A) * |v|)) := by gcongr
    _ = K₀ * ((|v| + B) ^ m * Real.exp (-(π / A) * |v|)) := by simp only [K₀]; ring

/-- Pole-free vertical contour shift for any holomorphic function `F` with polynomial vertical
growth on `[a, b]` against `exp (y * w) * ratKernel A w`, when `0 < a ≤ b < A`. -/
theorem vertical_shift_ratKernel {F : ℂ → ℂ} {A a b y : ℝ}
    (hA : 1 ≤ A) (ha0 : 0 < a) (hab : a ≤ b) (hbA : b < A)
    (hdiff : DifferentiableOn ℂ F {w : ℂ | a ≤ w.re ∧ w.re ≤ b})
    {C B : ℝ} {m : ℕ} (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hgrow : ∀ x v : ℝ, a ≤ x → x ≤ b → ‖F ((x : ℂ) + (v : ℂ) * I)‖ ≤ C * (|v| + B) ^ m) :
    ∫ v : ℝ, F ((a : ℂ) + (v : ℂ) * I) *
        Complex.exp ((y : ℂ) * ((a : ℂ) + (v : ℂ) * I)) *
        ratKernel A ((a : ℂ) + (v : ℂ) * I) =
      ∫ v : ℝ, F ((b : ℂ) + (v : ℂ) * I) *
        Complex.exp ((y : ℂ) * ((b : ℂ) + (v : ℂ) * I)) *
        ratKernel A ((b : ℂ) + (v : ℂ) * I) := by
  let g : ℂ → ℂ := fun w ↦ F w * Complex.exp ((y : ℂ) * w) * ratKernel A w
  have hrat_fun : ratKernel A = fun q : ℂ ↦
      ((π / A : ℝ) : ℂ) / Complex.sin (((π / A : ℝ) : ℂ) * q) :=
    funext fun q ↦ ratKernel_eq A q
  have hg_int : ∀ σ : ℝ, a ≤ σ → σ ≤ b →
      Integrable (fun v : ℝ ↦ g ((σ : ℂ) + (v : ℂ) * I)) volume := fun σ hσa hσb ↦ by
    have hmap : Continuous (fun v : ℝ ↦ (σ : ℂ) + (v : ℂ) * I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hF_cont : Continuous (fun v : ℝ ↦ F ((σ : ℂ) + (v : ℂ) * I)) :=
      continuousOn_univ.mp
        (hdiff.continuousOn.comp hmap.continuousOn fun v _ ↦ by
          change a ≤ ((σ : ℂ) + (v : ℂ) * I).re ∧ ((σ : ℂ) + (v : ℂ) * I).re ≤ b
          simp [hσa, hσb])
    exact integrable_mul_exp_ratKernel (by linarith) (lt_of_lt_of_le ha0 hσa)
      (lt_of_le_of_lt hσb hbA) hC hB hF_cont (fun v ↦ hgrow σ v hσa hσb)
  have hrect : ∀ V : ℝ, A ≤ V →
      (∫ x : ℝ in a..b, g ((x : ℂ) + (-V : ℂ) * I)) -
        (∫ x : ℝ in a..b, g ((x : ℂ) + (V : ℂ) * I)) +
        I * (∫ v : ℝ in (-V)..V, g ((b : ℂ) + (v : ℂ) * I)) -
        I * (∫ v : ℝ in (-V)..V, g ((a : ℂ) + (v : ℂ) * I)) = 0 := fun V hV ↦ by
    set z : ℂ := (a : ℂ) + (-V : ℂ) * I
    set w : ℂ := (b : ℂ) + (V : ℂ) * I
    have hg_diff : DifferentiableOn ℂ g (Complex.Rectangle z w) := fun u hu ↦ by
      have hre : u.re ∈ Icc a b := by
        have := hu.1; simpa [z, w, Set.uIcc_of_le hab] using this
      have hFu : DifferentiableWithinAt ℂ F (Complex.Rectangle z w) u :=
        (hdiff u ⟨hre.1, hre.2⟩).mono fun q hq ↦ by
          have := hq.1; simpa [z, w, Set.uIcc_of_le hab] using this
      have hEu : DifferentiableWithinAt ℂ (fun q : ℂ ↦ Complex.exp ((y : ℂ) * q))
          (Complex.Rectangle z w) u :=
        ((differentiableAt_const (y : ℂ) |>.mul differentiableAt_id).cexp).differentiableWithinAt
      have hKu : DifferentiableWithinAt ℂ (ratKernel A) (Complex.Rectangle z w) u := by
        have hsin := ratKernel_sin_ne_zero (by linarith)
          (lt_of_lt_of_le ha0 hre.1) (lt_of_le_of_lt hre.2 hbA)
        have h1 : DifferentiableAt ℂ (fun q : ℂ ↦
            ((π / A : ℝ) : ℂ) / Complex.sin (((π / A : ℝ) : ℂ) * q)) u :=
          (differentiableAt_const _).div
            ((Complex.differentiable_sin _).comp u
              ((differentiableAt_const _).mul differentiableAt_id)) hsin
        rw [hrat_fun]; exact h1.differentiableWithinAt
      exact (hFu.mul hEu).mul hKu
    have hz0 := Complex.integral_boundary_rect_eq_zero_of_differentiableOn g z w
      (by simpa [Complex.Rectangle, z, w, Set.uIcc_of_le hab,
        Set.uIcc_of_le (by linarith : -V ≤ V)] using hg_diff)
    simpa [z, w, smul_eq_mul] using hz0
  have hhoriz : ∀ sgn : ℝ, |sgn| = 1 →
      Tendsto (fun V : ℝ ↦ ∫ x : ℝ in a..b, g ((x : ℂ) + ((sgn * V : ℝ) : ℂ) * I))
        atTop (𝓝 0) := fun sgn hsgn ↦ by
    set K₁ : ℝ := C * Real.exp (|y| * A) * (3 * (π / A)) * (b - a)
    have hlim0 : Tendsto (fun V : ℝ ↦ K₁ * ((V + B) ^ m * Real.exp (-(π / A) * V)))
        atTop (𝓝 0) := by
      have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m).comp
        ((tendsto_id.atTop_add (tendsto_const_nhds (x := B))).const_mul_atTop
          (by positivity : 0 < π / A))
      have h2 := h1.const_mul (K₁ * ((π / A) ^ m)⁻¹ * Real.exp ((π / A) * B))
      simp only [mul_zero] at h2
      refine h2.congr fun V ↦ ?_
      simp only [Function.comp_def, id_eq, mul_pow]
      have hpa : (π / A) ^ m ≠ 0 := pow_ne_zero m (by positivity)
      have hexp : Real.exp ((π / A) * B) * Real.exp (-((π / A) * (V + B))) =
          Real.exp (-(π / A) * V) := by
        rw [← Real.exp_add]; congr 1; ring
      calc K₁ * ((π / A) ^ m)⁻¹ * Real.exp ((π / A) * B) *
            ((π / A) ^ m * (V + B) ^ m * Real.exp (-((π / A) * (V + B))))
          = K₁ * (((π / A) ^ m)⁻¹ * (π / A) ^ m) * (V + B) ^ m *
              (Real.exp ((π / A) * B) * Real.exp (-((π / A) * (V + B)))) := by ring
        _ = K₁ * ((V + B) ^ m * Real.exp (-(π / A) * V)) := by
            rw [inv_mul_cancel₀ hpa, hexp]; ring
    refine squeeze_zero_norm' ?_ hlim0
    filter_upwards [eventually_ge_atTop A] with V hV
    have hV0 : 0 ≤ V := by linarith
    have hbd : ∀ x ∈ Set.uIoc a b,
        ‖g ((x : ℂ) + ((sgn * V : ℝ) : ℂ) * I)‖ ≤
          C * Real.exp (|y| * A) * (3 * (π / A)) *
            ((V + B) ^ m * Real.exp (-(π / A) * V)) := fun x hx ↦ by
      rw [Set.uIoc_of_le hab] at hx
      simp only [g, norm_mul, Complex.norm_exp]
      have hre : ((y : ℂ) * ((x : ℂ) + ((sgn * V : ℝ) : ℂ) * I)).re = y * x := by simp
      rw [hre]
      have h1 : ‖F ((x : ℂ) + ((sgn * V : ℝ) : ℂ) * I)‖ ≤ C * (V + B) ^ m := by
        have h := hgrow x (sgn * V) hx.1.le hx.2
        rwa [abs_mul, hsgn, one_mul, abs_of_pos (by linarith : 0 < V)] at h
      have h2 : Real.exp (y * x) ≤ Real.exp (|y| * A) := Real.exp_le_exp.mpr <| by
        calc y * x ≤ |y| * x := mul_le_mul_of_nonneg_right (le_abs_self y) (by linarith [hx.1])
          _ ≤ |y| * A := mul_le_mul_of_nonneg_left (by linarith [hx.2]) (abs_nonneg y)
      have h3 : ‖ratKernel A ((x : ℂ) + ((sgn * V : ℝ) : ℂ) * I)‖ ≤
          3 * (π / A) * Real.exp (-(π / A) * V) := by
        have him : |((x : ℂ) + ((sgn * V : ℝ) : ℂ) * I).im| = V := by
          simp [abs_mul, hsgn, abs_of_pos (by linarith : 0 < V)]
        have h := norm_ratKernel_im_ge hA (w := (x : ℂ) + ((sgn * V : ℝ) : ℂ) * I) (by linarith)
        rwa [him] at h
      calc ‖F _‖ * Real.exp (y * x) * ‖ratKernel A _‖
          ≤ (C * (V + B) ^ m) * Real.exp (|y| * A) * (3 * (π / A) * Real.exp (-(π / A) * V)) := by
            gcongr
        _ = C * Real.exp (|y| * A) * (3 * (π / A)) *
              ((V + B) ^ m * Real.exp (-(π / A) * V)) := by ring
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    rw [abs_of_nonneg (sub_nonneg.mpr hab)] at hnorm
    calc _ ≤ _ := hnorm
      _ = K₁ * ((V + B) ^ m * Real.exp (-(π / A) * V)) := by simp only [K₁]; ring
  have hlim : Tendsto (fun V : ℝ ↦
      (∫ x : ℝ in a..b, g ((x : ℂ) + (-V : ℂ) * I)) -
        (∫ x : ℝ in a..b, g ((x : ℂ) + (V : ℂ) * I)) +
        I * (∫ v : ℝ in (-V)..V, g ((b : ℂ) + (v : ℂ) * I)) -
        I * (∫ v : ℝ in (-V)..V, g ((a : ℂ) + (v : ℂ) * I)))
      atTop (𝓝 (I * (∫ v : ℝ, g ((b : ℂ) + (v : ℂ) * I)) -
        I * (∫ v : ℝ, g ((a : ℂ) + (v : ℂ) * I)))) := by
    have ha_lim := intervalIntegral_tendsto_integral (hg_int a le_rfl hab)
      tendsto_neg_atTop_atBot tendsto_id
    have hb_lim := intervalIntegral_tendsto_integral (hg_int b hab le_rfl)
      tendsto_neg_atTop_atBot tendsto_id
    have h1 : Tendsto (fun V : ℝ ↦ ∫ x : ℝ in a..b, g ((x : ℂ) + (-V : ℂ) * I))
        atTop (𝓝 0) := by
      simpa only [neg_one_mul, Complex.ofReal_neg] using hhoriz (-1) (by norm_num)
    have h2 : Tendsto (fun V : ℝ ↦ ∫ x : ℝ in a..b, g ((x : ℂ) + (V : ℂ) * I))
        atTop (𝓝 0) := by simpa using hhoriz 1 (by norm_num)
    simpa using ((h1.sub h2).add (hb_lim.const_mul I)).sub (ha_lim.const_mul I)
  have hzero : Tendsto (fun V : ℝ ↦
      (∫ x : ℝ in a..b, g ((x : ℂ) + (-V : ℂ) * I)) -
        (∫ x : ℝ in a..b, g ((x : ℂ) + (V : ℂ) * I)) +
        I * (∫ v : ℝ in (-V)..V, g ((b : ℂ) + (v : ℂ) * I)) -
        I * (∫ v : ℝ in (-V)..V, g ((a : ℂ) + (v : ℂ) * I)))
      atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_ge_atTop A |>.mono fun V hV ↦ (hrect V hV).symm)
  have heq := tendsto_nhds_unique hlim hzero
  exact (mul_left_cancel₀ I_ne_zero (sub_eq_zero.mp heq)).symm

/-! ### 3. Main-sum and tail contour shifts -/

/-- Uniform polynomial vertical growth bound for `errKernel t` on the strip `0 ≤ Re w ≤ 1`. -/
private lemma norm_errKernel_strip_bound {t : ℝ} (ht : 1 ≤ t) :
    ∃ (C : ℝ) (m : ℕ), 0 ≤ C ∧ ∀ x v : ℝ, 0 ≤ x → x ≤ 1 →
      ‖errKernel t ((x : ℂ) + (v : ℂ) * I)‖ ≤ C * (|v| + (t + 2)) ^ m := by
  obtain ⟨C₀, hC₀, hgrow₀⟩ := norm_exp_gammaLogRem_strip_bound (t := t) (B := 1) ht zero_le_one
  set m : ℕ := max (Nat.ceil ((1 : ℝ) + 2)) 2
  refine ⟨C₀ + 2, m, by positivity, fun x v hx0 hx1 ↦ ?_⟩
  have h1 := hgrow₀ x v hx0 hx1
  have hge1 : (1 : ℝ) ≤ |v| + (t + 2) := by linarith [abs_nonneg v]
  have hpow1 : (|v| + (t + 2)) ^ Nat.ceil ((1 : ℝ) + 2) ≤ (|v| + (t + 2)) ^ m :=
    pow_le_pow_right₀ hge1 (le_max_left _ _)
  have hpow2 : (|v| + (t + 2)) ^ 2 ≤ (|v| + (t + 2)) ^ m :=
    pow_le_pow_right₀ hge1 (le_max_right _ _)
  have hnw : ‖(x : ℂ) + (v : ℂ) * I‖ ≤ |v| + 1 := by
    have h := norm_add_le (x : ℂ) ((v : ℂ) * I)
    simp only [Complex.norm_real, Real.norm_of_nonneg hx0, norm_mul, Complex.norm_I, mul_one,
      Real.norm_eq_abs] at h; linarith
  have hL : ‖linPhase t ((x : ℂ) + (v : ℂ) * I)‖ ≤ (|v| + (t + 2)) ^ 2 := by
    rw [linPhase_eq, norm_mul, norm_div, Complex.norm_I, norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ t)]
    have hsub : ‖((x : ℂ) + (v : ℂ) * I) - ((x : ℂ) + (v : ℂ) * I) ^ 2‖ ≤
        (|v| + 1) + (|v| + 1) ^ 2 := by
      have h := norm_sub_le ((x : ℂ) + (v : ℂ) * I) (((x : ℂ) + (v : ℂ) * I) ^ 2)
      rw [norm_pow] at h
      exact h.trans (add_le_add hnw (pow_le_pow_left₀ (norm_nonneg _) hnw 2))
    have hfac : 1 / (4 * t) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    calc 1 / (4 * t) * ‖((x : ℂ) + (v : ℂ) * I) - ((x : ℂ) + (v : ℂ) * I) ^ 2‖
        ≤ 1 * ((|v| + 1) + (|v| + 1) ^ 2) := mul_le_mul hfac hsub (norm_nonneg _) zero_le_one
      _ ≤ (|v| + (t + 2)) ^ 2 := by nlinarith only [ht, abs_nonneg v]
  have htri : ‖errKernel t ((x : ℂ) + (v : ℂ) * I)‖ ≤
      ‖Complex.exp (gammaLogRem t ((x : ℂ) + (v : ℂ) * I))‖ + 1 +
        ‖linPhase t ((x : ℂ) + (v : ℂ) * I)‖ := by
    rw [errKernel_eq]
    have h2 := norm_sub_le (Complex.exp (gammaLogRem t ((x : ℂ) + (v : ℂ) * I))) (1 : ℂ)
    simp only [norm_one] at h2
    exact (norm_sub_le _ _).trans (add_le_add h2 le_rfl)
  have h1le : (1 : ℝ) ≤ (|v| + (t + 2)) ^ m := one_le_pow₀ hge1
  calc ‖errKernel t ((x : ℂ) + (v : ℂ) * I)‖
      ≤ C₀ * (|v| + (t + 2)) ^ m + (|v| + (t + 2)) ^ m + (|v| + (t + 2)) ^ m := by
        linarith [mul_le_mul_of_nonneg_left hpow1 hC₀]
    _ = (C₀ + 2) * (|v| + (t + 2)) ^ m := by ring

/-- Contour shift of `errKernel t w * exp (y * w) * ratKernel A w` from `Re w = 1` to `Re w = 0`. -/
private lemma errKernel_shift_to_zero {t A : ℝ} (ht : 1 ≤ t) (hA : 6 ≤ A) (y : ℝ) :
    ∫ v : ℝ, errKernel t ((1 : ℂ) + (v : ℂ) * I) *
        Complex.exp ((y : ℂ) * ((1 : ℂ) + (v : ℂ) * I)) *
        ratKernel A ((1 : ℂ) + (v : ℂ) * I) =
      ∫ v : ℝ, errKernel t ((v : ℂ) * I) *
        Complex.exp ((y : ℂ) * ((v : ℂ) * I)) *
        ratKernel A ((v : ℂ) * I) := by
  obtain ⟨C, m, hC, hgrow⟩ := norm_errKernel_strip_bound ht
  have hshift_eps : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∫ v : ℝ, errKernel t ((1 : ℂ) + (v : ℂ) * I) *
          Complex.exp ((y : ℂ) * ((1 : ℂ) + (v : ℂ) * I)) *
          ratKernel A ((1 : ℂ) + (v : ℂ) * I) =
        ∫ v : ℝ, errKernel t ((ε : ℂ) + (v : ℂ) * I) *
          Complex.exp ((y : ℂ) * ((ε : ℂ) + (v : ℂ) * I)) *
          ratKernel A ((ε : ℂ) + (v : ℂ) * I) := fun ε hε0 hε1 ↦
    (vertical_shift_ratKernel (by linarith) hε0 hε1 (by linarith)
      ((differentiableOn_errKernel t).mono fun w hw ↦ by
        change -(1 / 2 : ℝ) < w.re; linarith [hw.1])
      hC (by positivity : 0 ≤ t + 2) (fun x v hxa hxb ↦ hgrow x v (by linarith) hxb)).symm
  have hlip : ∃ M : ℝ, 0 ≤ M ∧ ∀ w : ℂ, ‖w‖ ≤ 3 / 8 → ‖errKernel t w‖ ≤ M * ‖w‖ := by
    have hopen : IsOpen {u : ℂ | -(1 / 2 : ℝ) < u.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    have hball_sub : Metric.closedBall (0 : ℂ) (3 / 8) ⊆ {u : ℂ | -(1 / 2 : ℝ) < u.re} :=
      fun w hw ↦ by
        have h1 : ‖w‖ ≤ 3 / 8 := by simpa using hw
        have h2 := neg_le_abs w.re
        have h3 := Complex.abs_re_le_norm w
        change -(1 / 2 : ℝ) < w.re; linarith
    have hdiff_ball : ∀ w ∈ Metric.closedBall (0 : ℂ) (3 / 8),
        DifferentiableAt ℂ (errKernel t) w := fun w hw ↦
      (differentiableOn_errKernel t).differentiableAt (hopen.mem_nhds (hball_sub hw))
    have hd_cont : ContinuousOn (deriv (errKernel t)) (Metric.closedBall (0 : ℂ) (3 / 8)) :=
      (((differentiableOn_errKernel t).analyticOnNhd hopen).deriv.continuousOn).mono hball_sub
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) (3 / 8)).exists_bound_of_continuousOn hd_cont
    refine ⟨max M 0, le_max_right _ _, fun w hw ↦ ?_⟩
    have hconv : Convex ℝ (Metric.closedBall (0 : ℂ) (3 / 8)) := convex_closedBall 0 (3 / 8)
    have h := hconv.norm_image_sub_le_of_norm_deriv_le (f := errKernel t) (C := max M 0)
      hdiff_ball (fun u hu ↦ (hM u hu).trans (le_max_left _ _))
      (Metric.mem_closedBall_self (by norm_num)) (by simpa using hw)
    simpa [errKernel_zero] using h
  obtain ⟨M, hM0, hM_lip⟩ := hlip
  let F : ℝ → ℝ → ℂ := fun ε v ↦
    errKernel t ((ε : ℂ) + (v : ℂ) * I) *
      Complex.exp ((y : ℂ) * ((ε : ℂ) + (v : ℂ) * I)) *
      ratKernel A ((ε : ℂ) + (v : ℂ) * I)
  let f : ℝ → ℂ := fun v ↦
    errKernel t ((v : ℂ) * I) * Complex.exp ((y : ℂ) * ((v : ℂ) * I)) * ratKernel A ((v : ℂ) * I)
  set K_dom : ℝ := max (M * Real.exp |y| * (π / 2))
    (C * Real.exp |y| * (4 + 2 * π / A))
  let bound : ℝ → ℝ := fun v ↦
    (if |v| ≤ 1 / 4 then K_dom else 0) +
      K_dom * ((|v| + (t + 2)) ^ m * Real.exp (-(π / A) * |v|))
  have hbound_int : Integrable bound volume := by
    have h1 : Integrable (fun v : ℝ ↦ if |v| ≤ 1 / 4 then K_dom else 0) volume := by
      have heq : (fun v : ℝ ↦ if |v| ≤ 1 / 4 then K_dom else 0) =
          Set.indicator (Icc (-(1 / 4 : ℝ)) (1 / 4)) (fun _ ↦ K_dom) := by
        ext v; simp [Set.indicator, abs_le]
      rw [heq]
      exact (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator
        measurableSet_Icc
    have h2 : Integrable (fun v : ℝ ↦ K_dom * ((|v| + (t + 2)) ^ m *
        Real.exp (-(π / A) * |v|))) volume :=
      (integrable_add_abs_pow_mul_exp_neg (by positivity : 0 < π / A) (by positivity) m).const_mul
        K_dom
    exact h1.add h2
  have hrat_fun : ratKernel A = fun q : ℂ ↦
      ((π / A : ℝ) : ℂ) / Complex.sin (((π / A : ℝ) : ℂ) * q) :=
    funext fun q ↦ ratKernel_eq A q
  have hF_meas : ∀ᶠ ε in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (F ε) volume := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 8)] with ε hε
    have hmap : Continuous (fun v : ℝ ↦ (ε : ℂ) + (v : ℂ) * I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have h1 : Continuous (fun v : ℝ ↦ errKernel t ((ε : ℂ) + (v : ℂ) * I)) :=
      continuousOn_univ.mp
        ((differentiableOn_errKernel t).continuousOn.comp hmap.continuousOn fun v _ ↦ by
          change -(1 / 2 : ℝ) < ((ε : ℂ) + (v : ℂ) * I).re; simp; linarith [hε.1])
    have h2 : Continuous (fun v : ℝ ↦ ratKernel A ((ε : ℂ) + (v : ℂ) * I)) := by
      rw [hrat_fun]
      exact continuous_const.div (Complex.continuous_sin.comp (continuous_const.mul hmap))
        (fun v ↦ ratKernel_sin_ne_zero (by linarith) (by simpa using hε.1)
          (by simp; linarith [hε.2]))
    exact ((h1.mul (Complex.continuous_exp.comp (continuous_const.mul hmap))).mul
      h2).aestronglyMeasurable
  have hF_bound : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᵐ v ∂volume, ‖F ε v‖ ≤ bound v := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 8)] with ε hε
    refine Eventually.of_forall fun v ↦ ?_
    have hexp_y : ‖Complex.exp ((y : ℂ) * ((ε : ℂ) + (v : ℂ) * I))‖ ≤ Real.exp |y| := by
      rw [Complex.norm_exp]
      have hre : ((y : ℂ) * ((ε : ℂ) + (v : ℂ) * I)).re = y * ε := by simp
      rw [hre]
      refine Real.exp_le_exp.mpr ?_
      calc y * ε ≤ |y| * ε := mul_le_mul_of_nonneg_right (le_abs_self y) hε.1.le
        _ ≤ |y| * 1 := mul_le_mul_of_nonneg_left (by linarith [hε.2]) (abs_nonneg y)
        _ = |y| := mul_one _
    have hK_nn : 0 ≤ K_dom := le_trans (by positivity) (le_max_left _ _)
    have hterm2_nn : 0 ≤ K_dom * ((|v| + (t + 2)) ^ m * Real.exp (-(π / A) * |v|)) := by
      positivity
    rcases le_or_gt |v| (1 / 4) with hv | hv
    · have hnw : ‖(ε : ℂ) + (v : ℂ) * I‖ ≤ 3 / 8 := by
        have h := norm_add_le (ε : ℂ) ((v : ℂ) * I)
        simp only [Complex.norm_real, Real.norm_of_nonneg hε.1.le, norm_mul, Complex.norm_I,
          mul_one, Real.norm_eq_abs] at h; linarith [hε.2]
      have hE := hM_lip ((ε : ℂ) + (v : ℂ) * I) hnw
      have hnw_pos : 0 < ‖(ε : ℂ) + (v : ℂ) * I‖ := norm_pos_iff.mpr fun h ↦ by
        have := congrArg Complex.re h; simp at this; linarith [hε.1]
      have hrat : ‖ratKernel A ((ε : ℂ) + (v : ℂ) * I)‖ ≤ (π / 2) / ‖(ε : ℂ) + (v : ℂ) * I‖ := by
        rw [ratKernel_eq, norm_div, Complex.norm_real,
          Real.norm_of_nonneg (by positivity : 0 ≤ π / A)]
        have hsplit : ((π / A : ℝ) : ℂ) * ((ε : ℂ) + (v : ℂ) * I) =
            (((π / A) * ε : ℝ) : ℂ) + (((π / A) * v : ℝ) : ℂ) * I := by
          apply Complex.ext <;> simp
        rw [hsplit]
        have ha1 : (π / A) * ε ≤ π / 2 := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) two_pos]
          nlinarith only [hA, hε.2, Real.pi_pos]
        have hsin := two_div_pi_mul_norm_le_norm_sin
          (mul_nonneg (by positivity : 0 ≤ π / A) hε.1.le) ha1 ((π / A) * v)
        have hnorm_sc : ‖(((π / A) * ε : ℝ) : ℂ) + (((π / A) * v : ℝ) : ℂ) * I‖ =
            (π / A) * ‖(ε : ℂ) + (v : ℂ) * I‖ := by
          rw [← hsplit, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (by positivity : 0 ≤ π / A)]
        rw [hnorm_sc] at hsin
        have hsin_pos : 0 < (2 / π) * ((π / A) * ‖(ε : ℂ) + (v : ℂ) * I‖) := by positivity
        calc (π / A) / ‖Complex.sin _‖
            ≤ (π / A) / ((2 / π) * ((π / A) * ‖(ε : ℂ) + (v : ℂ) * I‖)) :=
              div_le_div_of_nonneg_left (by positivity) hsin_pos hsin
          _ = (π / 2) / ‖(ε : ℂ) + (v : ℂ) * I‖ := by
              field_simp [(by positivity : π / A ≠ 0), Real.pi_pos.ne', hnw_pos.ne']
      simp only [F, norm_mul, bound, hv, ↓reduceIte]
      have hprod : ‖errKernel t ((ε : ℂ) + (v : ℂ) * I)‖ *
          ‖Complex.exp ((y : ℂ) * ((ε : ℂ) + (v : ℂ) * I))‖ *
          ‖ratKernel A ((ε : ℂ) + (v : ℂ) * I)‖ ≤ M * Real.exp |y| * (π / 2) := by
        calc _ ≤ (M * ‖(ε : ℂ) + (v : ℂ) * I‖) * Real.exp |y| *
                ((π / 2) / ‖(ε : ℂ) + (v : ℂ) * I‖) := by gcongr
          _ = M * Real.exp |y| * (π / 2) := by field_simp [hnw_pos.ne']
      linarith [le_max_left (M * Real.exp |y| * (π / 2)) (C * Real.exp |y| * (4 + 2 * π / A))]
    · have hE := hgrow ε v hε.1.le (by linarith [hε.2])
      have hrat : ‖ratKernel A ((ε : ℂ) + (v : ℂ) * I)‖ ≤
          (4 + 2 * π / A) * Real.exp (-(π / A) * |v|) := by
        rw [ratKernel_eq, norm_div, Complex.norm_real,
          Real.norm_of_nonneg (by positivity : 0 ≤ π / A)]
        have hsplit : ((π / A : ℝ) : ℂ) * ((ε : ℂ) + (v : ℂ) * I) =
            (((π / A) * ε : ℝ) : ℂ) + (((π / A) * v : ℝ) : ℂ) * I := by
          apply Complex.ext <;> simp
        rw [hsplit]
        have hsh : Real.sinh ((π / A) * |v|) ≤
            ‖Complex.sin ((((π / A) * ε : ℝ) : ℂ) + (((π / A) * v : ℝ) : ℂ) * I)‖ := by
          have h := abs_sinh_le_norm_sin_add_mul_I ((π / A) * ε) ((π / A) * v)
          rwa [abs_sinh_eq_sinh_abs, abs_mul, abs_of_pos (by positivity : 0 < π / A)] at h
        have hu_pos : 0 < (π / A) * |v| := by positivity
        have hinv := inv_sinh_le_of_pos hu_pos
        have hv_inv : |v|⁻¹ ≤ 4 := by
          rw [inv_le_comm₀ (by linarith) (by norm_num : (0 : ℝ) < 4)]; linarith
        calc (π / A) / ‖Complex.sin _‖
            ≤ (π / A) / Real.sinh ((π / A) * |v|) :=
              div_le_div_of_nonneg_left (by positivity) (Real.sinh_pos_iff.mpr hu_pos) hsh
          _ = (π / A) * (Real.sinh ((π / A) * |v|))⁻¹ := div_eq_mul_inv _ _
          _ ≤ (π / A) * ((((π / A) * |v|)⁻¹ + 2) * Real.exp (-((π / A) * |v|))) :=
              mul_le_mul_of_nonneg_left hinv (by positivity)
          _ = (|v|⁻¹ + 2 * π / A) * Real.exp (-(π / A) * |v|) := by
              rw [show -((π / A) * |v|) = -(π / A) * |v| by ring]
              field_simp [(by positivity : π / A ≠ 0), Real.pi_pos.ne', (by linarith : A ≠ 0),
                (by linarith : |v| ≠ 0)]
          _ ≤ (4 + 2 * π / A) * Real.exp (-(π / A) * |v|) :=
              mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      have hite : (if |v| ≤ 1 / 4 then K_dom else 0) = 0 :=
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hv)
      simp only [F, norm_mul, bound, hite, zero_add]
      have hK2 : C * Real.exp |y| * (4 + 2 * π / A) ≤ K_dom := le_max_right _ _
      calc ‖errKernel t _‖ * ‖Complex.exp _‖ * ‖ratKernel A _‖
          ≤ (C * (|v| + (t + 2)) ^ m) * Real.exp |y| *
              ((4 + 2 * π / A) * Real.exp (-(π / A) * |v|)) := by gcongr
        _ = (C * Real.exp |y| * (4 + 2 * π / A)) *
              ((|v| + (t + 2)) ^ m * Real.exp (-(π / A) * |v|)) := by ring
        _ ≤ K_dom * ((|v| + (t + 2)) ^ m * Real.exp (-(π / A) * |v|)) :=
            mul_le_mul_of_nonneg_right hK2 (by positivity)
  have hlim_ae : ∀ᵐ v ∂volume, Tendsto (fun ε : ℝ ↦ F ε v) (𝓝[>] (0 : ℝ)) (𝓝 (f v)) := by
    have hne0 : ∀ᵐ v : ℝ ∂volume, v ≠ 0 := by
      have h : ({(0 : ℝ)} : Set ℝ)ᶜ ∈ ae volume := by
        rw [mem_ae_iff, compl_compl]; exact measure_singleton 0
      exact h
    filter_upwards [hne0] with v hv
    have hmap : Tendsto (fun ε : ℝ ↦ (ε : ℂ) + (v : ℂ) * I) (𝓝[>] (0 : ℝ))
        (𝓝 ((v : ℂ) * I)) := by
      have hcont : Continuous (fun ε : ℝ ↦ (ε : ℂ) + (v : ℂ) * I) :=
        Complex.continuous_ofReal.add continuous_const
      simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    have h1 : Tendsto (fun ε : ℝ ↦ errKernel t ((ε : ℂ) + (v : ℂ) * I)) (𝓝[>] (0 : ℝ))
        (𝓝 (errKernel t ((v : ℂ) * I))) := by
      have hopen : IsOpen {u : ℂ | -(1 / 2 : ℝ) < u.re} :=
        isOpen_lt continuous_const Complex.continuous_re
      have hc := ((differentiableOn_errKernel t).differentiableAt
        (hopen.mem_nhds (by change -(1 / 2 : ℝ) < ((v : ℂ) * I).re; simp))).continuousAt
      exact hc.tendsto.comp hmap
    have h2 : Tendsto (fun ε : ℝ ↦ Complex.exp ((y : ℂ) * ((ε : ℂ) + (v : ℂ) * I)))
        (𝓝[>] (0 : ℝ)) (𝓝 (Complex.exp ((y : ℂ) * ((v : ℂ) * I)))) :=
      (Complex.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt.tendsto.comp
        hmap
    have h3 : Tendsto (fun ε : ℝ ↦ ratKernel A ((ε : ℂ) + (v : ℂ) * I))
        (𝓝[>] (0 : ℝ)) (𝓝 (ratKernel A ((v : ℂ) * I))) := by
      have hsin_ne : Complex.sin (((π / A : ℝ) : ℂ) * ((v : ℂ) * I)) ≠ 0 := by
        intro h
        have h1 := abs_sinh_le_norm_sin_add_mul_I 0 ((π / A) * v)
        have hsplit : ((π / A : ℝ) : ℂ) * ((v : ℂ) * I) =
            ((0 : ℝ) : ℂ) + (((π / A) * v : ℝ) : ℂ) * I := by apply Complex.ext <;> simp
        rw [← hsplit, h, norm_zero, abs_sinh_eq_sinh_abs] at h1
        have hpos : 0 < Real.sinh |(π / A) * v| :=
          Real.sinh_pos_iff.mpr (abs_pos.mpr (mul_ne_zero (by positivity) hv))
        linarith
      have hc : ContinuousAt (ratKernel A) ((v : ℂ) * I) := by
        rw [hrat_fun]
        exact continuousAt_const.div
          (Complex.continuous_sin.continuousAt.comp
            (continuousAt_const.mul continuousAt_id)) hsin_ne
      exact hc.tendsto.comp hmap
    exact (h1.mul h2).mul h3
  have hdct := tendsto_integral_filter_of_dominated_convergence bound hF_meas hF_bound hbound_int
    hlim_ae
  have hconst : Tendsto (fun ε : ℝ ↦ ∫ v : ℝ, F ε v) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ v : ℝ, F 1 v)) :=
    tendsto_const_nhds.congr' <|
      Filter.mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) fun ε hε ↦ hshift_eps ε hε.1 hε.2.le
  exact tendsto_nhds_unique hconst hdct

/-- Contour shift of `exp (gammaLogRem t w) * exp (y * w) * ratKernel A w` from `Re w = 1`
to `Re w = A - 1`. -/
private lemma tail_shift_to_A_sub_one {t A : ℝ} (ht : 1 ≤ t) (hA : 6 ≤ A) (y : ℝ) :
    ∫ v : ℝ, Complex.exp (gammaLogRem t ((1 : ℂ) + (v : ℂ) * I)) *
        Complex.exp ((y : ℂ) * ((1 : ℂ) + (v : ℂ) * I)) *
        ratKernel A ((1 : ℂ) + (v : ℂ) * I) =
      ∫ v : ℝ, Complex.exp (gammaLogRem t (((A - 1 : ℝ) : ℂ) + (v : ℂ) * I)) *
        Complex.exp ((y : ℂ) * (((A - 1 : ℝ) : ℂ) + (v : ℂ) * I)) *
        ratKernel A (((A - 1 : ℝ) : ℂ) + (v : ℂ) * I) := by
  obtain ⟨C, hC, hgrow⟩ := norm_exp_gammaLogRem_strip_bound (t := t) (B := A - 1) ht (by linarith)
  have h := vertical_shift_ratKernel (F := fun w ↦ Complex.exp (gammaLogRem t w))
    (A := A) (a := 1) (b := A - 1) (y := y) (by linarith) zero_lt_one (by linarith) (by linarith)
    (((differentiableOn_gammaLogRem t).cexp).mono fun w hw ↦ by
      change -(1 / 2 : ℝ) < w.re; linarith [hw.1])
    hC (by positivity : 0 ≤ t + 2)
    (fun x v hxa hxb ↦ hgrow x v (by linarith) hxb)
  simpa using h

/-! ### 4. Quantitative bounds for main error, tail, and polar terms -/

/-- Even-function integral identity `∫ v : ℝ, g |v| = 2 * ∫ r in Ioi 0, g r`. -/
private lemma integral_comp_abs_eq_two_mul_Ioi {g : ℝ → ℝ}
    (_hg : Integrable (fun v : ℝ ↦ g |v|) volume) :
    ∫ v : ℝ, g |v| = 2 * ∫ r : ℝ in Ioi (0 : ℝ), g r :=
  integral_comp_abs

/-- Elementary numerical lower bound `20 ≤ exp 3`. -/
private lemma twenty_le_exp_three : (20 : ℝ) ≤ Real.exp 3 := by
  have he1 : (2718 / 1000 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
  have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_natCast_mul]; norm_num
  rw [h3]
  have hpow : (2718 / 1000 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) he1 3
  linarith only [hpow, (by norm_num : (20 : ℝ) ≤ (2718 / 1000 : ℝ) ^ 3)]

/-- Explicit numerical lower bound `128000000 ≤ exp (6 * π)`. -/
private lemma exp_six_pi_ge : (128000000 : ℝ) ≤ Real.exp (6 * π) := by
  have hpi : (314 / 100 : ℝ) < π := by linarith [Real.pi_gt_d2]
  have h6pi : (18 + 4 / 5 : ℝ) ≤ 6 * π := by linarith
  have he45 : (2 : ℝ) ≤ Real.exp (4 / 5) := by
    have h02 : (6 / 5 : ℝ) ≤ Real.exp (1 / 5) := by
      have h := Real.add_one_le_exp (1 / 5 : ℝ); linarith
    have h4 : Real.exp (4 / 5 : ℝ) = Real.exp (1 / 5 : ℝ) ^ 4 := by
      rw [← Real.exp_natCast_mul]; norm_num
    rw [h4]
    have hpow : (6 / 5 : ℝ) ^ 4 ≤ Real.exp (1 / 5 : ℝ) ^ 4 :=
      pow_le_pow_left₀ (by norm_num) h02 4
    linarith [hpow, (by norm_num : (2 : ℝ) ≤ (6 / 5 : ℝ) ^ 4)]
  have h18 : Real.exp 18 = Real.exp 3 ^ 6 := by rw [← Real.exp_natCast_mul]; norm_num
  calc (128000000 : ℝ) = (20 : ℝ) ^ 6 * 2 := by norm_num
    _ ≤ Real.exp 3 ^ 6 * Real.exp (4 / 5) :=
        mul_le_mul (pow_le_pow_left₀ (by norm_num) twenty_le_exp_three 6)
          he45 (by norm_num) (by positivity)
    _ = Real.exp (18 + 4 / 5) := by rw [← h18, ← Real.exp_add]
    _ ≤ Real.exp (6 * π) := Real.exp_le_exp.mpr h6pi

/-- Main-sum error integral bound on the imaginary axis `Re w = 0`. -/
private lemma norm_main_err_integral_le {t A : ℝ}
    (hA_lo : 6 ≤ A) (hA_hi : A ≤ 16) (htA : 30 * A ≤ t) (y : ℝ) :
    ‖((2 * π : ℝ) : ℂ)⁻¹ *
        ∫ v : ℝ, errKernel t ((v : ℂ) * I) *
          Complex.exp ((y : ℂ) * ((v : ℂ) * I)) * ratKernel A ((v : ℂ) * I)‖ ≤
      (A ^ 4 / 50 + 3 * A ^ 3 / 50 + A ^ 2 / 8 + 5 * A / 2) / t ^ 2 +
        t ^ (1 / 4 : ℝ) / 500000 := by
  have ht : 180 ≤ t := by linarith
  set c : ℝ := π / A
  have hc : 0 < c := by positivity
  let p1 : ℝ → ℝ := fun r ↦
    ((2 / 25) * (2 * c) * r ^ 4 + ((2 / 25) + (1 / 3) * (2 * c)) * r ^ 3 +
      ((1 / 3) + (2 / 3) * (2 * c)) * r ^ 2 + ((2 / 3) + 7 * (2 * c)) * r + 7) / t ^ 2 *
      Real.exp (-c * r)
  let p2 : ℝ → ℝ := fun r ↦
    if 6 * A < r then
      (151 * t ^ (1 / 4 : ℝ) + r ^ 2 / (2 * t)) * (3 * c) * Real.exp (-c * r)
    else 0
  have hint_pow : ∀ k : ℕ, Integrable (fun v : ℝ ↦ |v| ^ k * Real.exp (-c * |v|)) volume :=
    fun k ↦ by
      have h := integrable_add_abs_pow_mul_exp_neg hc le_rfl k
      simpa only [add_zero] using h
  have hp1_int : Integrable (fun v : ℝ ↦ p1 |v|) volume := by
    have h0 := (hint_pow 0).const_mul (7 / t ^ 2)
    have h1 := (hint_pow 1).const_mul (((2 / 3) + 7 * (2 * c)) / t ^ 2)
    have h2 := (hint_pow 2).const_mul (((1 / 3) + (2 / 3) * (2 * c)) / t ^ 2)
    have h3 := (hint_pow 3).const_mul (((2 / 25) + (1 / 3) * (2 * c)) / t ^ 2)
    have h4 := (hint_pow 4).const_mul (((2 / 25) * (2 * c)) / t ^ 2)
    exact ((((h4.add h3).add h2).add h1).add h0).congr
      (Eventually.of_forall fun v ↦ by simp only [Pi.add_apply, p1, pow_zero, pow_one]; ring)
  have hp2_int : Integrable (fun v : ℝ ↦ p2 |v|) volume := by
    have hdom : Integrable (fun v : ℝ ↦
        (151 * t ^ (1 / 4 : ℝ) * (3 * c)) * (|v| ^ 0 * Real.exp (-c * |v|)) +
        (3 * c / (2 * t)) * (|v| ^ 2 * Real.exp (-c * |v|))) volume :=
      ((hint_pow 0).const_mul _).add ((hint_pow 2).const_mul _)
    have hmeas : AEStronglyMeasurable (fun v : ℝ ↦ p2 |v|) volume := by
      have hcont_f : Continuous (fun v : ℝ ↦
          (151 * t ^ (1 / 4 : ℝ) + |v| ^ 2 / (2 * t)) * (3 * c) * Real.exp (-c * |v|)) :=
        ((continuous_const.add ((continuous_abs.pow 2).div_const _)).mul continuous_const).mul
          (Real.continuous_exp.comp (continuous_const.mul continuous_abs))
      have hset : MeasurableSet {v : ℝ | 6 * A < |v|} :=
        isOpen_lt continuous_const continuous_abs |>.measurableSet
      have heq : (fun v : ℝ ↦ p2 |v|) =
          Set.indicator {v : ℝ | 6 * A < |v|}
            (fun v ↦ (151 * t ^ (1 / 4 : ℝ) + |v| ^ 2 / (2 * t)) * (3 * c) *
              Real.exp (-c * |v|)) := by
        ext v; simp [p2, Set.indicator]
      rw [heq]
      exact hcont_f.aestronglyMeasurable.indicator hset
    refine Integrable.mono' hdom hmeas (Eventually.of_forall fun v ↦ ?_)
    by_cases h : 6 * A < |v|
    · simp only [p2, h, ↓reduceIte]
      rw [Real.norm_of_nonneg (by positivity), pow_zero, one_mul]
      linarith [show (151 * t ^ (1 / 4 : ℝ) + |v| ^ 2 / (2 * t)) * (3 * c) * Real.exp (-c * |v|) =
        151 * t ^ (1 / 4 : ℝ) * (3 * c) * Real.exp (-c * |v|) +
          3 * c / (2 * t) * (|v| ^ 2 * Real.exp (-c * |v|)) by ring]
    · have hite : p2 |v| = 0 := ite_eq_right_iff.mpr fun hc' ↦ absurd hc' h
      rw [hite, norm_zero]
      positivity
  have hpoint : ∀ᵐ v : ℝ ∂volume,
      ‖errKernel t ((v : ℂ) * I) * Complex.exp ((y : ℂ) * ((v : ℂ) * I)) *
        ratKernel A ((v : ℂ) * I)‖ ≤ p1 |v| + p2 |v| := by
    have hne0 : ∀ᵐ v : ℝ ∂volume, v ≠ 0 := by
      have h : ({(0 : ℝ)} : Set ℝ)ᶜ ∈ ae volume := by
        rw [mem_ae_iff, compl_compl]; exact measure_singleton 0
      exact h
    filter_upwards [hne0] with v hv
    have hv_pos : 0 < |v| := abs_pos.mpr hv
    have hexp_norm : ‖Complex.exp ((y : ℂ) * ((v : ℂ) * I))‖ = 1 := by
      rw [Complex.norm_exp]; simp
    rw [norm_mul, norm_mul, hexp_norm, mul_one]
    have hrat_base : ‖ratKernel A ((v : ℂ) * I)‖ = c / Real.sinh (c * |v|) := by
      rw [ratKernel_eq, norm_div, Complex.norm_real, Real.norm_of_nonneg hc.le]
      congr 1
      have hsplit : (c : ℂ) * ((v : ℂ) * I) = ((0 : ℝ) : ℂ) + ((c * v : ℝ) : ℂ) * I := by
        apply Complex.ext <;> simp
      rw [hsplit]
      have hsq := sq_norm_sin_add_mul_I 0 (c * v)
      simp only [Real.sin_zero, zero_pow two_ne_zero, zero_add] at hsq
      have hnn : 0 ≤ Real.sinh (c * |v|) := Real.sinh_nonneg_iff.mpr (by positivity)
      have habs : |Real.sinh (c * v)| = Real.sinh (c * |v|) := by
        rw [abs_sinh_eq_sinh_abs, abs_mul, abs_of_pos hc]
      have hsq2 : ‖Complex.sin (((0 : ℝ) : ℂ) + ((c * v : ℝ) : ℂ) * I)‖ ^ 2 =
          Real.sinh (c * |v|) ^ 2 := by
        rw [hsq, ← sq_abs, habs]
      nlinarith only [hsq2, norm_nonneg (Complex.sin (((0 : ℝ) : ℂ) + ((c * v : ℝ) : ℂ) * I)), hnn]
    have hp1_nn : 0 ≤ p1 |v| := by simp only [p1]; positivity
    have hp2_nn : 0 ≤ p2 |v| := by
      simp only [p2]; split_ifs <;> positivity
    rcases le_or_gt |v| (6 * A) with hv_sm | hv_lg
    · have hE := norm_errKernel_small_le ht (by linarith : |v| ≤ t / 5)
      have hrat_le : ‖ratKernel A ((v : ℂ) * I)‖ ≤ (|v|⁻¹ + 2 * c) * Real.exp (-c * |v|) := by
        rw [hrat_base, div_eq_mul_inv]
        have hinv := inv_sinh_le_of_pos (mul_pos hc hv_pos)
        calc c * (Real.sinh (c * |v|))⁻¹
            ≤ c * (((c * |v|)⁻¹ + 2) * Real.exp (-(c * |v|))) :=
              mul_le_mul_of_nonneg_left hinv hc.le
          _ = (|v|⁻¹ + 2 * c) * Real.exp (-c * |v|) := by
              have hne : c * |v| ≠ 0 := (mul_pos hc hv_pos).ne'
              have h1 : -(c * |v|) = -c * |v| := by ring
              rw [h1]; field_simp [hc.ne', hv_pos.ne', hne]
      have hprod : ‖errKernel t ((v : ℂ) * I)‖ * ‖ratKernel A ((v : ℂ) * I)‖ ≤ p1 |v| := by
        have hv2 : v ^ 2 = |v| ^ 2 := (sq_abs v).symm
        have hv4 : v ^ 4 = |v| ^ 4 := by rw [show v ^ 4 = (v ^ 2) ^ 2 by ring, hv2]; ring
        rw [hv2, hv4] at hE
        calc ‖errKernel t ((v : ℂ) * I)‖ * ‖ratKernel A ((v : ℂ) * I)‖
            ≤ (((2 / 25) * |v| ^ 4 + (1 / 3) * |v| ^ 3 + (2 / 3) * |v| ^ 2 + 7 * |v|) / t ^ 2) *
                ((|v|⁻¹ + 2 * c) * Real.exp (-c * |v|)) :=
              mul_le_mul hE hrat_le (norm_nonneg _) (by positivity)
          _ = p1 |v| := by
              simp only [p1]
              field_simp [hv_pos.ne', (by positivity : t ^ 2 ≠ 0)]; ring
      linarith only [hprod, hp2_nn]
    · have hE := norm_errKernel_large_le ht v
      have ht14 : (1 : ℝ) ≤ t ^ (1 / 4 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
      have hv1 : (1 : ℝ) ≤ |v| := by linarith
      have hv_sq : |v| ≤ |v| ^ 2 := by nlinarith only [hv1]
      have hE' : ‖errKernel t ((v : ℂ) * I)‖ ≤ 151 * t ^ (1 / 4 : ℝ) + |v| ^ 2 / (2 * t) := by
        rw [← sq_abs v] at hE
        have hfrac : (|v| ^ 2 + |v|) / (4 * t) ≤ |v| ^ 2 / (2 * t) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith only [hv_sq, ht]
        linarith only [hE, ht14, hfrac]
      have hge1 : 1 ≤ c * |v| := by
        have h1 : 6 * π ≤ c * |v| := by
          simp only [c]; rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
          nlinarith only [hv_lg, Real.pi_pos]
        linarith only [h1, Real.two_le_pi]
      have hrat_le : ‖ratKernel A ((v : ℂ) * I)‖ ≤ 3 * c * Real.exp (-c * |v|) := by
        rw [hrat_base, div_eq_mul_inv]
        calc c * (Real.sinh (c * |v|))⁻¹
            ≤ c * (3 * Real.exp (-(c * |v|))) :=
              mul_le_mul_of_nonneg_left (inv_sinh_le_three_exp_neg hge1) hc.le
          _ = 3 * c * Real.exp (-c * |v|) := by ring_nf
      have hprod : ‖errKernel t ((v : ℂ) * I)‖ * ‖ratKernel A ((v : ℂ) * I)‖ ≤ p2 |v| := by
        simp only [p2, hv_lg, ↓reduceIte]
        calc ‖errKernel t ((v : ℂ) * I)‖ * ‖ratKernel A ((v : ℂ) * I)‖
            ≤ (151 * t ^ (1 / 4 : ℝ) + |v| ^ 2 / (2 * t)) * (3 * c * Real.exp (-c * |v|)) :=
              mul_le_mul hE' hrat_le (norm_nonneg _) (by positivity)
          _ = (151 * t ^ (1 / 4 : ℝ) + |v| ^ 2 / (2 * t)) * (3 * c) * Real.exp (-c * |v|) := by
              ring
      linarith only [hprod, hp1_nn]
  have hnorm_int : ‖∫ v : ℝ, errKernel t ((v : ℂ) * I) *
        Complex.exp ((y : ℂ) * ((v : ℂ) * I)) * ratKernel A ((v : ℂ) * I)‖ ≤
      ∫ v : ℝ, (p1 |v| + p2 |v|) :=
    MeasureTheory.norm_integral_le_of_norm_le (hp1_int.add hp2_int) hpoint
  have h2pi_norm : ‖((2 * π : ℝ) : ℂ)⁻¹‖ = (2 * π)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [norm_mul, h2pi_norm]
  have hp1_val : (2 * π)⁻¹ * (2 * ∫ r : ℝ in Ioi (0 : ℝ), p1 r) ≤
      (A ^ 4 / 50 + 3 * A ^ 3 / 50 + A ^ 2 / 8 + 5 * A / 2) / t ^ 2 := by
    have hI : ∀ k : ℕ, IntegrableOn (fun r : ℝ ↦ r ^ k * Real.exp (-c * r)) (Ioi 0) volume :=
      fun k ↦ (hint_pow k).integrableOn.congr_fun
        (fun r hr ↦ by simp [abs_of_pos (hr : 0 < r)]) measurableSet_Ioi
    have heq_p1 : ∫ r : ℝ in Ioi (0 : ℝ), p1 r =
        (((2 / 25) * (2 * c)) / t ^ 2) * (∫ r : ℝ in Ioi 0, r ^ 4 * Real.exp (-c * r)) +
        (((2 / 25) + (1 / 3) * (2 * c)) / t ^ 2) * (∫ r : ℝ in Ioi 0, r ^ 3 * Real.exp (-c * r)) +
        (((1 / 3) + (2 / 3) * (2 * c)) / t ^ 2) * (∫ r : ℝ in Ioi 0, r ^ 2 * Real.exp (-c * r)) +
        (((2 / 3) + 7 * (2 * c)) / t ^ 2) * (∫ r : ℝ in Ioi 0, r ^ 1 * Real.exp (-c * r)) +
        (7 / t ^ 2) * (∫ r : ℝ in Ioi 0, r ^ 0 * Real.exp (-c * r)) := by
      let f0 : ℝ → ℝ := fun r ↦ (7 / t ^ 2) * (r ^ 0 * Real.exp (-c * r))
      let f1 : ℝ → ℝ := fun r ↦ ((2 / 3 + 14 * c) / t ^ 2) * (r ^ 1 * Real.exp (-c * r))
      let f2 : ℝ → ℝ := fun r ↦ ((1 / 3 + 4 * c / 3) / t ^ 2) * (r ^ 2 * Real.exp (-c * r))
      let f3 : ℝ → ℝ := fun r ↦ ((2 / 25 + 2 * c / 3) / t ^ 2) * (r ^ 3 * Real.exp (-c * r))
      let f4 : ℝ → ℝ := fun r ↦ (4 * c / 25 / t ^ 2) * (r ^ 4 * Real.exp (-c * r))
      have hfun : p1 = fun r : ℝ ↦ (((f4 r + f3 r) + f2 r) + f1 r) + f0 r := by
        ext r; simp only [p1, f0, f1, f2, f3, f4, pow_zero, pow_one]; ring
      have h0 : IntegrableOn f0 (Ioi 0) volume := (hI 0).const_mul _
      have h1 : IntegrableOn f1 (Ioi 0) volume := (hI 1).const_mul _
      have h2 : IntegrableOn f2 (Ioi 0) volume := (hI 2).const_mul _
      have h3 : IntegrableOn f3 (Ioi 0) volume := (hI 3).const_mul _
      have h4 : IntegrableOn f4 (Ioi 0) volume := (hI 4).const_mul _
      have h43 : IntegrableOn (fun r ↦ f4 r + f3 r) (Ioi 0) volume := h4.add h3
      have h432 : IntegrableOn (fun r ↦ (f4 r + f3 r) + f2 r) (Ioi 0) volume := h43.add h2
      have h4321 : IntegrableOn (fun r ↦ ((f4 r + f3 r) + f2 r) + f1 r) (Ioi 0) volume :=
        h432.add h1
      rw [hfun, integral_add h4321 h0, integral_add h432 h1, integral_add h43 h2,
        integral_add h4 h3]
      simp only [f0, f1, f2, f3, f4, integral_const_mul]; ring
    rw [heq_p1, integral_pow_mul_exp_neg_Ioi hc 4, integral_pow_mul_exp_neg_Ioi hc 3,
      integral_pow_mul_exp_neg_Ioi hc 2, integral_pow_mul_exp_neg_Ioi hc 1,
      integral_pow_mul_exp_neg_Ioi hc 0]
    have hfac : ((Nat.factorial 4 : ℕ) : ℝ) = 24 ∧ ((Nat.factorial 3 : ℕ) : ℝ) = 6 ∧
        ((Nat.factorial 2 : ℕ) : ℝ) = 2 ∧ ((Nat.factorial 1 : ℕ) : ℝ) = 1 ∧
        ((Nat.factorial 0 : ℕ) : ℝ) = 1 := by norm_num [Nat.factorial]
    rw [hfac.1, hfac.2.1, hfac.2.2.1, hfac.2.2.2.1, hfac.2.2.2.2, pow_one]
    have hsimp : (2 * π)⁻¹ * (2 *
        (2 / 25 * (2 * c) / t ^ 2 * (24 / c ^ 5) +
          (2 / 25 + 1 / 3 * (2 * c)) / t ^ 2 * (6 / c ^ 4) +
          (1 / 3 + 2 / 3 * (2 * c)) / t ^ 2 * (2 / c ^ 3) +
          (2 / 3 + 7 * (2 * c)) / t ^ 2 * (1 / c ^ 2) +
          7 / t ^ 2 * (1 / c))) =
        ((108 / 25 / π ^ 5) * A ^ 4 + (14 / 3 / π ^ 4) * A ^ 3 +
          (10 / 3 / π ^ 3) * A ^ 2 + (21 / π ^ 2) * A) / t ^ 2 := by
      simp only [c]
      field_simp [Real.pi_pos.ne', (by linarith : A ≠ 0), (by linarith : t ≠ 0)]
      ring
    rw [hsimp]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg t)
    have hpi3 : (3 : ℝ) < π := Real.pi_gt_three
    have hpow : ∀ k : ℕ, (3 : ℝ) ^ k ≤ π ^ k := fun k ↦ pow_le_pow_left₀ (by norm_num) hpi3.le k
    have hc4 : (108 / 25 : ℝ) / π ^ 5 ≤ 1 / 50 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hpow 5]
    have hc3 : (14 / 3 : ℝ) / π ^ 4 ≤ 3 / 50 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hpow 4]
    have hc2 : (10 / 3 : ℝ) / π ^ 3 ≤ 1 / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hpow 3]
    have hc1 : (21 : ℝ) / π ^ 2 ≤ 5 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hpow 2]
    have hA_nn : 0 ≤ A := by linarith
    have h4 := mul_le_mul_of_nonneg_right hc4 (pow_nonneg hA_nn 4)
    have h3 := mul_le_mul_of_nonneg_right hc3 (pow_nonneg hA_nn 3)
    have h2 := mul_le_mul_of_nonneg_right hc2 (pow_nonneg hA_nn 2)
    have h1 := mul_le_mul_of_nonneg_right hc1 hA_nn
    linarith only [h4, h3, h2, h1]
  have hp2_val : (2 * π)⁻¹ * (2 * ∫ r : ℝ in Ioi (0 : ℝ), p2 r) ≤ t ^ (1 / 4 : ℝ) / 500000 := by
    have hp2_eq : ∫ r : ℝ in Ioi (0 : ℝ), p2 r =
        ∫ r : ℝ in Ioi (6 * A),
          (151 * t ^ (1 / 4 : ℝ) + r ^ 2 / (2 * t)) * (3 * c) * Real.exp (-c * r) := by
      have hind : ∀ r : ℝ, p2 r =
          Set.indicator (Ioi (6 * A))
            (fun x : ℝ ↦ (151 * t ^ (1 / 4 : ℝ) + x ^ 2 / (2 * t)) * (3 * c) *
              Real.exp (-c * x)) r := fun r ↦ by simp [p2, Set.indicator]
      simp_rw [hind]
      rw [MeasureTheory.setIntegral_indicator measurableSet_Ioi,
        Set.inter_eq_right.mpr (Ioi_subset_Ioi (by linarith : (0 : ℝ) ≤ 6 * A))]
    rw [hp2_eq]
    have hI0 : IntegrableOn (fun r : ℝ ↦ Real.exp (-c * r)) (Ioi (6 * A)) volume :=
      ((hint_pow 0).integrableOn (s := Ioi (6 * A))).congr_fun
        (fun r hr ↦ by simp [abs_of_pos (by linarith [hr.out] : 0 < r)]) measurableSet_Ioi
    have hI2 : IntegrableOn (fun r : ℝ ↦ r ^ 2 * Real.exp (-c * r)) (Ioi (6 * A)) volume :=
      ((hint_pow 2).integrableOn (s := Ioi (6 * A))).congr_fun
        (fun r hr ↦ by simp [abs_of_pos (by linarith [hr.out] : 0 < r)]) measurableSet_Ioi
    have hsplit_p2 : ∫ r : ℝ in Ioi (6 * A),
        (151 * t ^ (1 / 4 : ℝ) + r ^ 2 / (2 * t)) * (3 * c) * Real.exp (-c * r) =
        (453 * c * t ^ (1 / 4 : ℝ)) * (∫ r : ℝ in Ioi (6 * A), Real.exp (-c * r)) +
        (3 * c / (2 * t)) * (∫ r : ℝ in Ioi (6 * A), r ^ 2 * Real.exp (-c * r)) := by
      have hfun : (fun r : ℝ ↦ (151 * t ^ (1 / 4 : ℝ) + r ^ 2 / (2 * t)) * (3 * c) *
          Real.exp (-c * r)) =
          fun r : ℝ ↦ (453 * c * t ^ (1 / 4 : ℝ)) * Real.exp (-c * r) +
            (3 * c / (2 * t)) * (r ^ 2 * Real.exp (-c * r)) := by ext r; ring
      rw [hfun, integral_add (hI0.const_mul _) (hI2.const_mul _), integral_const_mul,
        integral_const_mul]
    rw [hsplit_p2, integral_exp_neg_Ioi_tail hc (6 * A),
      integral_sq_mul_exp_neg_Ioi_tail hc (by linarith : 0 ≤ 6 * A)]
    have hc6A : -c * (6 * A) = -(6 * π) := by
      simp only [c]; field_simp [(by linarith : A ≠ 0)]
    rw [hc6A]
    have hsimp : (2 * π)⁻¹ * (2 *
        (453 * c * t ^ (1 / 4 : ℝ) * (Real.exp (-(6 * π)) / c) +
          3 * c / (2 * t) * (((6 * A) ^ 2 / c + 2 * (6 * A) / c ^ 2 + 2 / c ^ 3) *
            Real.exp (-(6 * π))))) =
        ((453 / π) * t ^ (1 / 4 : ℝ) +
          (3 * A ^ 2 / (2 * t)) * (36 / π + 12 / π ^ 2 + 2 / π ^ 3)) * Real.exp (-(6 * π)) := by
      simp only [c]
      field_simp [Real.pi_pos.ne', (by linarith : A ≠ 0), (by linarith : t ≠ 0)]
      ring
    rw [hsimp]
    have hpi3 : (3 : ℝ) < π := Real.pi_gt_three
    have h453 : 453 / π ≤ 151 := by rw [div_le_iff₀ Real.pi_pos]; linarith
    have hsum_pi : 36 / π + 12 / π ^ 2 + 2 / π ^ 3 ≤ 14 := by
      have h1 : 36 / π ≤ 12 := by rw [div_le_iff₀ Real.pi_pos]; linarith
      have h2 : 12 / π ^ 2 ≤ 4 / 3 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 3)]
        nlinarith only [hpi3]
      have h3 : 2 / π ^ 3 ≤ 2 / 27 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 27)]
        have h : (3 : ℝ) ^ 3 ≤ π ^ 3 := pow_le_pow_left₀ (by norm_num) hpi3.le 3
        nlinarith only [h]
      linarith only [h1, h2, h3]
    have hA2t : A ^ 2 / t ≤ 1 := by
      rw [div_le_one (by linarith)]; nlinarith only [hA_lo, hA_hi, htA]
    have ht14 : (1 : ℝ) ≤ t ^ (1 / 4 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    have hquad : (3 * A ^ 2 / (2 * t)) * (36 / π + 12 / π ^ 2 + 2 / π ^ 3) ≤
        21 * t ^ (1 / 4 : ℝ) := by
      have h1 : 3 * A ^ 2 / (2 * t) ≤ 3 / 2 := by
        rw [show 3 * A ^ 2 / (2 * t) = (3 / 2) * (A ^ 2 / t) by ring]; linarith only [hA2t]
      have h2 : (3 * A ^ 2 / (2 * t)) * (36 / π + 12 / π ^ 2 + 2 / π ^ 3) ≤ (3 / 2) * 14 :=
        mul_le_mul h1 hsum_pi (by positivity) (by norm_num)
      linarith only [h2, ht14]
    have hexp_le : Real.exp (-(6 * π)) ≤ 1 / 128000000 := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) exp_six_pi_ge
    calc ((453 / π) * t ^ (1 / 4 : ℝ) +
            (3 * A ^ 2 / (2 * t)) * (36 / π + 12 / π ^ 2 + 2 / π ^ 3)) * Real.exp (-(6 * π))
        ≤ (151 * t ^ (1 / 4 : ℝ) + 21 * t ^ (1 / 4 : ℝ)) * (1 / 128000000) :=
          mul_le_mul (add_le_add (mul_le_mul_of_nonneg_right h453 (by positivity)) hquad)
            hexp_le (Real.exp_pos _).le (by positivity)
      _ ≤ t ^ (1 / 4 : ℝ) / 500000 := by
          have ht_nn : 0 ≤ t ^ (1 / 4 : ℝ) := by positivity
          nlinarith only [ht_nn]
  have hcomb : (2 * π)⁻¹ * ‖∫ v : ℝ, errKernel t ((v : ℂ) * I) *
        Complex.exp ((y : ℂ) * ((v : ℂ) * I)) * ratKernel A ((v : ℂ) * I)‖ ≤
      (2 * π)⁻¹ * (2 * ∫ r : ℝ in Ioi (0 : ℝ), p1 r) +
        (2 * π)⁻¹ * (2 * ∫ r : ℝ in Ioi (0 : ℝ), p2 r) := by
    have h1 := mul_le_mul_of_nonneg_left hnorm_int (by positivity : 0 ≤ (2 * π)⁻¹)
    rw [MeasureTheory.integral_add hp1_int hp2_int,
      integral_comp_abs_eq_two_mul_Ioi hp1_int,
      integral_comp_abs_eq_two_mul_Ioi hp2_int, mul_add] at h1
    exact h1
  linarith only [hcomb, hp1_val, hp2_val]

/-- Shifted-contour bound for each term `n` on `Re w = 1`: shifting to `Re w = A - 1` yields
`≤ 5 * A * (√(t / (2π)) / (n + 1)) ^ (A - 1)`. -/
private lemma norm_tail_integral_le {t A : ℝ}
    (hA_lo : 6 ≤ A) (hA_hi : A ≤ 16) (htA : 30 * A ≤ t) (n : ℕ) :
    ‖((2 * π : ℝ) : ℂ)⁻¹ *
        ∫ v : ℝ, Complex.exp (gammaLogRem t ((1 : ℂ) + (v : ℂ) * I)) *
          Complex.exp ((Real.log (Real.sqrt (t / (2 * π)) / ((n : ℝ) + 1)) : ℂ) *
            ((1 : ℂ) + (v : ℂ) * I)) *
          ratKernel A ((1 : ℂ) + (v : ℂ) * I)‖ ≤
      5 * A * (Real.sqrt (t / (2 * π)) / ((n : ℝ) + 1)) ^ (A - 1) := by
  have ht : 180 ≤ t := by linarith
  set X : ℝ := Real.sqrt (t / (2 * π)) / ((n : ℝ) + 1)
  have hX : 0 < X := by positivity
  rw [tail_shift_to_A_sub_one (by linarith) hA_lo (Real.log X)]
  have hrat_coef : (π / A) * (Real.exp 1 / Real.sin (π * (A - 1) / A) + 3) ≤ 6 := by
    have hsin_eq : Real.sin (π * (A - 1) / A) = Real.sin (π / A) := by
      rw [show π * (A - 1) / A = π - π / A by field_simp [(by linarith : A ≠ 0)],
        Real.sin_pi_sub]
    rw [hsin_eq]
    have hsin_lo : 2 / A ≤ Real.sin (π / A) := by
      have h := Real.mul_le_sin (by positivity : 0 ≤ π / A)
        (by rw [div_le_div_iff₀ (by linarith) two_pos]; nlinarith only [hA_lo, Real.pi_pos])
      have hsimp : 2 / π * (π / A) = 2 / A := by
        field_simp [Real.pi_pos.ne', (by linarith : A ≠ 0)]
      rwa [hsimp] at h
    have h1 : Real.exp 1 / Real.sin (π / A) ≤ Real.exp 1 / (2 / A) :=
      div_le_div_of_nonneg_left (Real.exp_pos 1).le (by positivity) hsin_lo
    have he1 : Real.exp 1 ≤ 272 / 100 := by linarith only [Real.exp_one_lt_d9]
    have hpi : π ≤ 315 / 100 := by linarith only [Real.pi_lt_d2]
    have h2 : (π / A) * (Real.exp 1 / (2 / A) + 3) = π * Real.exp 1 / 2 + 3 * π / A := by
      field_simp [(by linarith : A ≠ 0)]
    have h3 : 3 * π / A ≤ π / 2 := by
      rw [div_le_div_iff₀ (by linarith) two_pos]; nlinarith only [hA_lo, Real.pi_pos]
    calc (π / A) * (Real.exp 1 / Real.sin (π / A) + 3)
        ≤ (π / A) * (Real.exp 1 / (2 / A) + 3) :=
          mul_le_mul_of_nonneg_left (by linarith only [h1]) (by positivity)
      _ = π * Real.exp 1 / 2 + 3 * π / A := h2
      _ ≤ π * Real.exp 1 / 2 + π / 2 := by linarith only [h3]
      _ ≤ 6 := by nlinarith only [he1, hpi, Real.pi_pos, Real.exp_pos 1]
  have hdom_int : Integrable (fun v : ℝ ↦
      (24 * X ^ (A - 1)) * Real.exp (-(π / (2 * A)) * |v|)) volume :=
    (integrable_exp_neg_mul_abs (by positivity : 0 < π / (2 * A))).const_mul _
  have hpt : ∀ v : ℝ,
      ‖Complex.exp (gammaLogRem t (((A - 1 : ℝ) : ℂ) + (v : ℂ) * I)) *
        Complex.exp ((Real.log X : ℂ) * (((A - 1 : ℝ) : ℂ) + (v : ℂ) * I)) *
        ratKernel A (((A - 1 : ℝ) : ℂ) + (v : ℂ) * I)‖ ≤
      (24 * X ^ (A - 1)) * Real.exp (-(π / (2 * A)) * |v|) := fun v ↦ by
    rw [norm_mul, norm_mul]
    have h1 := norm_exp_gammaLogRem_shift_le hA_lo hA_hi htA v
    have h2 : ‖Complex.exp ((Real.log X : ℂ) * (((A - 1 : ℝ) : ℂ) + (v : ℂ) * I))‖ =
        X ^ (A - 1) := by
      rw [Complex.norm_exp, Real.rpow_def_of_pos hX]
      congr 1; simp
    have h3 : ‖ratKernel A (((A - 1 : ℝ) : ℂ) + (v : ℂ) * I)‖ ≤
        6 * Real.exp (-(π / A) * |v|) := by
      have h := norm_ratKernel_le_decay (by linarith : 0 < A) (by linarith : 0 < A - 1)
        (by linarith : A - 1 < A) v
      exact h.trans (mul_le_mul_of_nonneg_right hrat_coef (Real.exp_pos _).le)
    rw [h2]
    have hexp_comb : Real.exp (π / (2 * A) * |v|) * Real.exp (-(π / A) * |v|) =
        Real.exp (-(π / (2 * A)) * |v|) := by
      rw [← Real.exp_add]; congr 1; ring
    calc ‖Complex.exp (gammaLogRem t _)‖ * X ^ (A - 1) * ‖ratKernel A _‖
        ≤ (4 * Real.exp (π / (2 * A) * |v|)) * X ^ (A - 1) *
            (6 * Real.exp (-(π / A) * |v|)) := by gcongr
      _ = (24 * X ^ (A - 1)) * (Real.exp (π / (2 * A) * |v|) * Real.exp (-(π / A) * |v|)) := by
            ring
      _ = (24 * X ^ (A - 1)) * Real.exp (-(π / (2 * A)) * |v|) := by rw [hexp_comb]
  have hnorm_int := MeasureTheory.norm_integral_le_of_norm_le hdom_int (Eventually.of_forall hpt)
  have hint_exp : ∫ v : ℝ, Real.exp (-(π / (2 * A)) * |v|) = 4 * A / π := by
    rw [integral_comp_abs_eq_two_mul_Ioi (g := fun r ↦ Real.exp (-(π / (2 * A)) * r))
      (integrable_exp_neg_mul_abs (by positivity : 0 < π / (2 * A))),
      integral_exp_neg_Ioi_tail (by positivity : 0 < π / (2 * A)) 0]
    simp only [mul_zero, Real.exp_zero]
    field_simp [Real.pi_pos.ne', (by linarith : A ≠ 0)]; norm_num
  have h2pi_norm : ‖((2 * π : ℝ) : ℂ)⁻¹‖ = (2 * π)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [norm_mul, h2pi_norm]
  rw [MeasureTheory.integral_const_mul, hint_exp] at hnorm_int
  have hpi2 : (48 : ℝ) / π ^ 2 ≤ 5 := by
    rw [div_le_iff₀ (by positivity)]
    have hpi : (314 / 100 : ℝ) < π := by linarith only [Real.pi_gt_d2]
    nlinarith only [hpi]
  calc (2 * π)⁻¹ * ‖∫ v : ℝ, _‖
      ≤ (2 * π)⁻¹ * (24 * X ^ (A - 1) * (4 * A / π)) :=
        mul_le_mul_of_nonneg_left hnorm_int (by positivity)
    _ = (48 / π ^ 2) * A * X ^ (A - 1) := by
        field_simp [Real.pi_pos.ne']; ring
    _ ≤ 5 * A * X ^ (A - 1) := by
        have hnn : 0 ≤ A * X ^ (A - 1) := by positivity
        nlinarith only [hpi2, hnn]

/-- Polar term bound in `hardyZ_eq_two_re_smoothed_integral`. -/
private lemma norm_polar_term_le {t A : ℝ}
    (hA_lo : 6 ≤ A) (hA_hi : A ≤ 16) (htA : 30 * A ≤ t) :
    |2 * (expRatKernel A ((1 / 2 : ℂ) - (t : ℂ) * I)).re /
        (π ^ (-(1 / 4 : ℝ)) * ‖Complex.Gamma ((1 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * I)‖)| ≤
      1 / (1000000 * t ^ 2) := by
  have ht : 180 ≤ t := by linarith
  have hΓ_lo := norm_Gamma_quarter_add_im_ge ht
  have hΓ_pos : 0 < ‖Complex.Gamma ((1 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * I)‖ :=
    lt_of_lt_of_le (by positivity) hΓ_lo
  have hden_pos : 0 < π ^ (-(1 / 4 : ℝ)) * ‖Complex.Gamma ((1 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * I)‖ :=
    mul_pos (Real.rpow_pos_of_pos Real.pi_pos _) hΓ_pos
  rw [abs_div, abs_of_pos hden_pos, abs_mul, show |(2 : ℝ)| = 2 by norm_num]
  have hnum : 2 * |(expRatKernel A ((1 / 2 : ℂ) - (t : ℂ) * I)).re| ≤
      π * Real.exp (-(π / 16) * t) * Real.exp (-(π / 4) * t) := by
    have hphase_re : (-I * ((π / 4 : ℝ) : ℂ) * ((1 / 2 : ℂ) - (t : ℂ) * I)).re = -(π / 4) * t := by
      simp
    have hre_le : |(expRatKernel A ((1 / 2 : ℂ) - (t : ℂ) * I)).re| ≤
        ‖ratKernel A ((1 / 2 : ℂ) - (t : ℂ) * I)‖ * Real.exp (-(π / 4) * t) := by
      have h := Complex.abs_re_le_norm (expRatKernel A ((1 / 2 : ℂ) - (t : ℂ) * I))
      simpa only [expRatKernel_eq, norm_mul, Complex.norm_exp, hphase_re] using h
    have hrat : ‖ratKernel A ((1 / 2 : ℂ) - (t : ℂ) * I)‖ ≤
        3 * (π / A) * Real.exp (-(π / A) * t) := by
      have h := norm_ratKernel_im_ge (by linarith : 1 ≤ A) (w := (1 / 2 : ℂ) - (t : ℂ) * I)
        (by simp [abs_of_pos (by linarith : 0 < t)]; linarith)
      simpa [abs_of_pos (by linarith : 0 < t)] using h
    have hcoef : 2 * (3 * (π / A)) ≤ π := by
      rw [show 2 * (3 * (π / A)) = 6 * π / A by ring, div_le_iff₀ (by linarith)]
      nlinarith only [hA_lo, Real.pi_pos]
    have hexp_A : Real.exp (-(π / A) * t) ≤ Real.exp (-(π / 16) * t) := by
      refine Real.exp_le_exp.mpr ?_
      have h1 : π / 16 ≤ π / A := div_le_div_of_nonneg_left Real.pi_pos.le (by linarith) hA_hi
      nlinarith only [h1, ht]
    calc 2 * |(expRatKernel A _).re|
        ≤ 2 * (3 * (π / A) * Real.exp (-(π / A) * t) * Real.exp (-(π / 4) * t)) := by
          gcongr
          exact hre_le.trans (mul_le_mul_of_nonneg_right hrat (Real.exp_pos _).le)
      _ = (2 * (3 * (π / A))) * Real.exp (-(π / A) * t) * Real.exp (-(π / 4) * t) := by ring
      _ ≤ π * Real.exp (-(π / 16) * t) * Real.exp (-(π / 4) * t) := by gcongr
  have hpi_bd : π * π ^ (1 / 4 : ℝ) ≤ 7 := by
    have hpi : π ≤ 315 / 100 := by linarith only [Real.pi_lt_d2]
    have hpi14 : π ^ (1 / 4 : ℝ) ≤ 2 := by
      have h1 : π ^ (1 / 4 : ℝ) ≤ (16 : ℝ) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow Real.pi_pos.le (by linarith only [hpi]) (by norm_num)
      have h2 : (16 : ℝ) ^ (1 / 4 : ℝ) = 2 := by
        rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      linarith only [h1, h2]
    nlinarith only [hpi, hpi14, Real.pi_pos]
  have ht14_le : t ^ (1 / 4 : ℝ) ≤ t := by
    calc t ^ (1 / 4 : ℝ) ≤ t ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = t := Real.rpow_one t
  have hexp_lo : 7 * 1000000 * t ^ 3 ≤ Real.exp ((π / 16) * t) := by
    have hsplit : (π / 16) * t = (π / 20) * t + (π / 80) * t := by ring
    rw [hsplit, Real.exp_add]
    have h1 : (1024000000000 : ℝ) ≤ Real.exp ((π / 20) * t) := by
      have h28 : (28 : ℝ) ≤ (π / 20) * t := by
        have hpi : (314 / 100 : ℝ) < π := by linarith only [Real.pi_gt_d2]
        nlinarith only [hpi, ht]
      have he1 : (2718 / 1000 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
      have h28_eq : Real.exp 28 = Real.exp 3 ^ 9 * Real.exp 1 := by
        rw [← Real.exp_natCast_mul, ← Real.exp_add]; norm_num
      calc (1024000000000 : ℝ) = (20 : ℝ) ^ 9 * 2 := by norm_num
        _ ≤ Real.exp 3 ^ 9 * Real.exp 1 :=
            mul_le_mul (pow_le_pow_left₀ (by norm_num) twenty_le_exp_three 9)
              (by linarith only [he1]) (by norm_num) (by positivity)
        _ = Real.exp 28 := h28_eq.symm
        _ ≤ Real.exp ((π / 20) * t) := Real.exp_le_exp.mpr h28
    have h2 : (27 / 3072000 : ℝ) * t ^ 3 ≤ Real.exp ((π / 80) * t) := by
      have harg : (3 / 80) * t ≤ (π / 80) * t := by
        nlinarith only [Real.pi_gt_three, ht]
      have htaylor := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ (3 / 80) * t) 4
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at htaylor
      have hterm : (27 / 3072000 : ℝ) * t ^ 3 ≤ Real.exp ((3 / 80) * t) := by
        have hnn : 0 ≤ (3 / 80) * t := by positivity
        nlinarith only [htaylor, hnn, sq_nonneg ((3 / 80) * t)]
      exact hterm.trans (Real.exp_le_exp.mpr harg)
    calc 7 * 1000000 * t ^ 3
        ≤ 1024000000000 * ((27 / 3072000 : ℝ) * t ^ 3) := by
          have ht3 : 0 ≤ t ^ 3 := by positivity
          nlinarith only [ht3]
      _ ≤ Real.exp ((π / 20) * t) * Real.exp ((π / 80) * t) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
  have hpi_inv : (π ^ (-(1 / 4 : ℝ)))⁻¹ = π ^ (1 / 4 : ℝ) := by
    rw [Real.rpow_neg Real.pi_pos.le, inv_inv]
  have ht_inv : (t ^ (-(1 / 4 : ℝ)))⁻¹ = t ^ (1 / 4 : ℝ) := by
    rw [Real.rpow_neg (by linarith), inv_inv]
  calc 2 * |(expRatKernel A _).re| /
        (π ^ (-(1 / 4 : ℝ)) * ‖Complex.Gamma ((1 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * I)‖)
      ≤ (π * Real.exp (-(π / 16) * t) * Real.exp (-(π / 4) * t)) /
          (π ^ (-(1 / 4 : ℝ)) * (t ^ (-(1 / 4 : ℝ)) * Real.exp (-(π / 4) * t))) := by
        gcongr
    _ = π * (π ^ (-(1 / 4 : ℝ)))⁻¹ * (t ^ (-(1 / 4 : ℝ)))⁻¹ * Real.exp (-(π / 16) * t) := by
        have he : Real.exp (-(π / 4) * t) ≠ 0 := (Real.exp_pos _).ne'
        field_simp [he, (Real.rpow_pos_of_pos Real.pi_pos _).ne',
          (Real.rpow_pos_of_pos (by linarith : 0 < t) _).ne']
    _ = (π * π ^ (1 / 4 : ℝ)) * t ^ (1 / 4 : ℝ) * Real.exp (-(π / 16) * t) := by
        rw [hpi_inv, ht_inv]
    _ ≤ 7 * t * Real.exp (-(π / 16) * t) := by gcongr
    _ = 7 * t / Real.exp ((π / 16) * t) := by
        rw [show -(π / 16) * t = -((π / 16) * t) by ring, Real.exp_neg, ← div_eq_mul_inv]
    _ ≤ 7 * t / (7 * 1000000 * t ^ 3) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hexp_lo
    _ = 1 / (1000000 * t ^ 2) := by field_simp [(by linarith : t ≠ 0)]

/-! ### 5. First-order smoothed Dirichlet sum `ratSum1` and main theorems -/

/-- First-order smoothed rational-kernel Dirichlet sum approximating `hardyZ t / 2` up to `N`
terms, with smoothing parameter `A`. -/
noncomputable def ratSum1 (t A : ℝ) (N : ℕ) : ℂ :=
  ∑ n ∈ Finset.range N,
    (((n : ℂ) + 1) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))) *
      ((ratWeight0 A (Real.log (Real.sqrt (t / (2 * π)) / ((n : ℝ) + 1))) : ℂ) +
        (I / (4 * (t : ℂ))) *
          ((ratWeight1 A (Real.log (Real.sqrt (t / (2 * π)) / ((n : ℝ) + 1))) -
            ratWeight2 A (Real.log (Real.sqrt (t / (2 * π)) / ((n : ℝ) + 1))) : ℝ) : ℂ))

/-- Unfolding identity for `ratSum1`. -/
theorem ratSum1_eq (t A : ℝ) (N : ℕ) :
    ratSum1 t A N =
      ∑ n ∈ Finset.range N,
        (((n : ℂ) + 1) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))) *
          ((ratWeight0 A (Real.log (Real.sqrt (t / (2 * π)) / ((n : ℝ) + 1))) : ℂ) +
            (I / (4 * (t : ℂ))) *
              ((ratWeight1 A (Real.log (Real.sqrt (t / (2 * π)) / ((n : ℝ) + 1))) -
                ratWeight2 A (Real.log (Real.sqrt (t / (2 * π)) / ((n : ℝ) + 1))) : ℝ) : ℂ)) := by
  rw [ratSum1]

@[simp]
theorem ratSum1_zero (t A : ℝ) : ratSum1 t A 0 = 0 := by
  simp [ratSum1]

/-- Explicit first-order smoothed approximate functional equation for `hardyZ t`, valid for
`6 ≤ A ≤ 16`, `30 * A ≤ t`, and `1 ≤ N`. -/
theorem abs_hardyZ_sub_two_re_ratSum1_le {t A : ℝ} {N : ℕ}
    (hA_lo : 6 ≤ A) (hA_hi : A ≤ 16) (htA : 30 * A ≤ t) (hN : 1 ≤ N) :
    |hardyZ t - 2 * (Complex.exp (I * (riemannSiegelTheta t : ℂ)) * ratSum1 t A N).re| ≤
      4 * Real.sqrt (N : ℝ) *
        ((A ^ 4 / 50 + 3 * A ^ 3 / 50 + A ^ 2 / 8 + 5 * A / 2) / t ^ 2 +
          t ^ (1 / 4 : ℝ) / 500000) +
      14 * Real.sqrt (t / (2 * π)) ^ (A - 1) / (N : ℝ) ^ (A - 3 / 2) +
      1 / (1000000 * t ^ 2) := by
  have ht : 180 ≤ t := by linarith
  set s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I
  set X_t : ℝ := Real.sqrt (t / (2 * π))
  have hX_pos : 0 < X_t := Real.sqrt_pos.mpr (by positivity)
  have hΓs_ne : Gammaℝ s ≠ 0 := by
    rw [Gammaℝ_def]
    exact mul_ne_zero
      (Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')))
      (Complex.Gamma_ne_zero_of_re_pos (by simp [s]))
  have hZ := hardyZ_eq_two_re_smoothed_integral (t := t) (A := A) (σ₀ := 1)
    (by linarith) hA_lo (by norm_num) (by linarith)
  simp only [Complex.ofReal_one] at hZ
  set I_tot : ℂ := ((2 * π : ℝ) : ℂ)⁻¹ *
    ∫ v : ℝ, (Gammaℝ (s + ((1 : ℂ) + (v : ℂ) * I)) / Gammaℝ s) *
      riemannZeta (s + ((1 : ℂ) + (v : ℂ) * I)) *
      expRatKernel A ((1 : ℂ) + (v : ℂ) * I)
  set term : ℕ → ℂ := fun n ↦
    (((n : ℂ) + 1) ^ (-s)) *
      (((2 * π : ℝ) : ℂ)⁻¹ *
        ∫ v : ℝ, Complex.exp (gammaLogRem t ((1 : ℂ) + (v : ℂ) * I)) *
          Complex.exp ((Real.log (X_t / ((n : ℝ) + 1)) : ℂ) * ((1 : ℂ) + (v : ℂ) * I)) *
          ratKernel A ((1 : ℂ) + (v : ℂ) * I))
  have hI_eq : I_tot = ∑' n : ℕ, term n := by
    have htsum := integral_Gammaℝ_mul_zeta_mul_expRatKernel_eq_tsum (z := s) (A := A) (σ₀ := 1)
      (by linarith) zero_lt_one (by linarith) (by simp [s])
    simp only [Complex.ofReal_one] at htsum
    have hdiv : ∫ v : ℝ, (Gammaℝ (s + ((1 : ℂ) + (v : ℂ) * I)) / Gammaℝ s) *
          riemannZeta (s + ((1 : ℂ) + (v : ℂ) * I)) *
          expRatKernel A ((1 : ℂ) + (v : ℂ) * I) =
        (Gammaℝ s)⁻¹ * ∫ v : ℝ, Gammaℝ (s + ((1 : ℂ) + (v : ℂ) * I)) *
          riemannZeta (s + ((1 : ℂ) + (v : ℂ) * I)) *
          expRatKernel A ((1 : ℂ) + (v : ℂ) * I) := by
      rw [← MeasureTheory.integral_const_mul]
      congr 1; ext v; ring
    rw [show I_tot = ((2 * π : ℝ) : ℂ)⁻¹ * ((Gammaℝ s)⁻¹ *
        ∑' n : ℕ, ∫ v : ℝ, Gammaℝ (s + ((1 : ℂ) + (v : ℂ) * I)) *
          (((n : ℂ) + 1) ^ (-(s + ((1 : ℂ) + (v : ℂ) * I)))) *
          expRatKernel A ((1 : ℂ) + (v : ℂ) * I)) by simp only [I_tot, hdiv, htsum]]
    rw [← tsum_mul_left, ← tsum_mul_left]
    congr 1; ext n
    simp only [term]
    rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul,
      ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul]
    congr 1; ext v
    have hn_ne : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hcpow : ((n : ℂ) + 1) ^ (-(s + ((1 : ℂ) + (v : ℂ) * I))) =
        ((n : ℂ) + 1) ^ (-s) * ((n : ℂ) + 1) ^ (-((1 : ℂ) + (v : ℂ) * I)) := by
      rw [neg_add, Complex.cpow_add _ _ hn_ne]
    have hexp := exp_gammaLogRem_mul_exp_eq (t := t) (by linarith)
      (w := (1 : ℂ) + (v : ℂ) * I) (by simp; norm_num) n
    rw [hcpow, expRatKernel_eq, hexp]
    simp only [s]
    field_simp [hΓs_ne]
  have hnorm_n : ∀ n : ℕ, ‖((n : ℂ) + 1) ^ (-s)‖ = ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := fun n ↦ by
    rw [show (n : ℂ) + 1 = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
    congr 1; simp [s]
  have hterm_bd : ∀ n : ℕ, ‖term n‖ ≤
      (5 * A * X_t ^ (A - 1)) * ((n : ℝ) + 1) ^ (-(A - 1 / 2)) := fun n ↦ by
    change ‖(((n : ℂ) + 1) ^ (-s)) * _‖ ≤ _
    rw [norm_mul, hnorm_n]
    have h1 := norm_tail_integral_le hA_lo hA_hi htA n
    have hpos : 0 < (n : ℝ) + 1 := by positivity
    have hrpow : ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * (X_t / ((n : ℝ) + 1)) ^ (A - 1) =
        X_t ^ (A - 1) * ((n : ℝ) + 1) ^ (-(A - 1 / 2)) := by
      rw [Real.div_rpow hX_pos.le hpos.le, div_eq_mul_inv (X_t ^ _), ← Real.rpow_neg hpos.le,
        mul_left_comm, ← Real.rpow_add hpos]
      congr 2; ring
    calc ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * ‖((2 * π : ℝ) : ℂ)⁻¹ * ∫ v : ℝ, _‖
        ≤ ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * (5 * A * (X_t / ((n : ℝ) + 1)) ^ (A - 1)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 5 * A * (((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * (X_t / ((n : ℝ) + 1)) ^ (A - 1)) := by ring
      _ = (5 * A * X_t ^ (A - 1)) * ((n : ℝ) + 1) ^ (-(A - 1 / 2)) := by rw [hrpow]; ring
  have hsumm_dom : Summable (fun n : ℕ ↦ (5 * A * X_t ^ (A - 1)) *
      ((n : ℝ) + 1) ^ (-(A - 1 / 2))) := by
    have h1 := (Real.summable_nat_rpow_inv (p := A - 1 / 2)).mpr (by linarith)
    have h2 := (h1.comp_injective Nat.succ_injective).mul_left (5 * A * X_t ^ (A - 1))
    refine h2.congr fun n ↦ ?_
    simp only [Function.comp_def, Nat.cast_succ, Real.rpow_neg (by positivity : 0 ≤ (n : ℝ) + 1)]
  have hsumm_term : Summable term :=
    Summable.of_norm_bounded hsumm_dom hterm_bd
  have hsplit_sum : I_tot = (∑ n ∈ Finset.range N, term n) + ∑' k : ℕ, term (k + N) := by
    rw [hI_eq]; exact (hsumm_term.sum_add_tsum_nat_add N).symm
  have hterm_decomp : ∀ n : ℕ,
      term n - (((n : ℂ) + 1) ^ (-s)) *
        ((ratWeight0 A (Real.log (X_t / ((n : ℝ) + 1))) : ℂ) +
          (I / (4 * (t : ℂ))) *
            ((ratWeight1 A (Real.log (X_t / ((n : ℝ) + 1))) -
              ratWeight2 A (Real.log (X_t / ((n : ℝ) + 1))) : ℝ) : ℂ)) =
      (((n : ℂ) + 1) ^ (-s)) *
        (((2 * π : ℝ) : ℂ)⁻¹ *
          ∫ v : ℝ, errKernel t ((v : ℂ) * I) *
            Complex.exp ((Real.log (X_t / ((n : ℝ) + 1)) : ℂ) * ((v : ℂ) * I)) *
            ratKernel A ((v : ℂ) * I)) := fun n ↦ by
    set y : ℝ := Real.log (X_t / ((n : ℝ) + 1))
    have h0 := integral_ratKernel_exp (by linarith : 0 < A) zero_lt_one (by linarith) y
    have h1 := integral_ratKernel_mul_exp (by linarith : 0 < A) zero_lt_one (by linarith) y
    have h2 := integral_ratKernel_mul_sq_exp (by linarith : 0 < A) zero_lt_one (by linarith) y
    simp only [Complex.ofReal_one] at h0 h1 h2
    have hmap : Continuous (fun v : ℝ ↦ (1 : ℂ) + (v : ℂ) * I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hint_pow_k : ∀ k : ℕ, Integrable (fun v : ℝ ↦
        ((1 : ℂ) + (v : ℂ) * I) ^ k *
          Complex.exp ((y : ℂ) * ((1 : ℂ) + (v : ℂ) * I)) *
          ratKernel A ((1 : ℂ) + (v : ℂ) * I)) volume := fun k ↦
      integrable_mul_exp_ratKernel (F := fun w : ℂ ↦ w ^ k) (by linarith) zero_lt_one
        (by linarith) zero_le_one zero_le_one (hmap.pow k) fun v ↦ by
          rw [norm_pow, one_mul]
          have hnw : ‖(1 : ℂ) + (v : ℂ) * I‖ ≤ |v| + 1 := by
            have h := norm_add_le (1 : ℂ) ((v : ℂ) * I)
            simp only [norm_one, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
              Real.norm_eq_abs] at h; linarith
          exact pow_le_pow_left₀ (norm_nonneg _) hnw k
    have hint_err : Integrable (fun v : ℝ ↦
        errKernel t ((1 : ℂ) + (v : ℂ) * I) *
          Complex.exp ((y : ℂ) * ((1 : ℂ) + (v : ℂ) * I)) *
          ratKernel A ((1 : ℂ) + (v : ℂ) * I)) volume := by
      obtain ⟨C, m, hC, hgrow⟩ := norm_errKernel_strip_bound (by linarith : 1 ≤ t)
      have hcont_e : Continuous (fun v : ℝ ↦ errKernel t ((1 : ℂ) + (v : ℂ) * I)) :=
        continuousOn_univ.mp
          ((differentiableOn_errKernel t).continuousOn.comp hmap.continuousOn fun v _ ↦ by
            change -(1 / 2 : ℝ) < ((1 : ℂ) + (v : ℂ) * I).re; simp; norm_num)
      exact integrable_mul_exp_ratKernel (by linarith) zero_lt_one (by linarith) hC
        (by positivity : 0 ≤ t + 2) hcont_e (fun v ↦ hgrow 1 v zero_le_one le_rfl)
    let g0 : ℝ → ℂ := fun v ↦ Complex.exp ((y : ℂ) * ((1 : ℂ) + (v : ℂ) * I)) *
      ratKernel A ((1 : ℂ) + (v : ℂ) * I)
    let g1 : ℝ → ℂ := fun v ↦ ((1 : ℂ) + (v : ℂ) * I) * g0 v
    let g2 : ℝ → ℂ := fun v ↦ ((1 : ℂ) + (v : ℂ) * I) ^ 2 * g0 v
    have hsplit_int : ∫ v : ℝ, Complex.exp (gammaLogRem t ((1 : ℂ) + (v : ℂ) * I)) * g0 v =
        (∫ v : ℝ, g0 v) + (I / (4 * (t : ℂ))) * ((∫ v : ℝ, g1 v) - (∫ v : ℝ, g2 v)) +
        ∫ v : ℝ, errKernel t ((1 : ℂ) + (v : ℂ) * I) * g0 v := by
      have hfun : (fun v : ℝ ↦ Complex.exp (gammaLogRem t ((1 : ℂ) + (v : ℂ) * I)) * g0 v) =
          fun v : ℝ ↦ (g0 v + (I / (4 * (t : ℂ))) * (g1 v - g2 v)) +
            errKernel t ((1 : ℂ) + (v : ℂ) * I) * g0 v := by
        ext v; simp only [g0, g1, g2]; rw [errKernel_eq, linPhase_eq]; ring
      rw [hfun]
      have hi0 : Integrable g0 volume := by simpa only [g0, pow_zero, one_mul] using hint_pow_k 0
      have hi1 : Integrable g1 volume := by
        simpa only [g1, g0, pow_one, mul_assoc] using hint_pow_k 1
      have hi2 : Integrable g2 volume := by
        simpa only [g2, g0, mul_assoc] using hint_pow_k 2
      have hi12 : Integrable (fun v : ℝ ↦ (I / (4 * (t : ℂ))) * (g1 v - g2 v)) volume :=
        (hi1.sub hi2).const_mul _
      have hi012 : Integrable (fun v : ℝ ↦ g0 v + (I / (4 * (t : ℂ))) * (g1 v - g2 v)) volume :=
        hi0.add hi12
      have hint_err' : Integrable (fun v : ℝ ↦ errKernel t ((1 : ℂ) + (v : ℂ) * I) * g0 v) volume :=
        by simpa only [g0, mul_assoc] using hint_err
      rw [MeasureTheory.integral_add hi012 hint_err', MeasureTheory.integral_add hi0 hi12,
        MeasureTheory.integral_const_mul, MeasureTheory.integral_sub hi1 hi2]
    simp only [term]
    have hsplit_int' : ∫ v : ℝ, Complex.exp (gammaLogRem t ((1 : ℂ) + (v : ℂ) * I)) *
          Complex.exp ((y : ℂ) * ((1 : ℂ) + (v : ℂ) * I)) *
          ratKernel A ((1 : ℂ) + (v : ℂ) * I) =
        (∫ v : ℝ, g0 v) + (I / (4 * (t : ℂ))) * ((∫ v : ℝ, g1 v) - (∫ v : ℝ, g2 v)) +
        ∫ v : ℝ, errKernel t ((1 : ℂ) + (v : ℂ) * I) *
          Complex.exp ((y : ℂ) * ((1 : ℂ) + (v : ℂ) * I)) *
          ratKernel A ((1 : ℂ) + (v : ℂ) * I) := by
      simpa only [g0, mul_assoc] using hsplit_int
    rw [hsplit_int', errKernel_shift_to_zero (by linarith) hA_lo y]
    have hlin_val : ((2 * π : ℝ) : ℂ)⁻¹ *
        ((∫ v : ℝ, g0 v) + (I / (4 * (t : ℂ))) * ((∫ v : ℝ, g1 v) - (∫ v : ℝ, g2 v))) =
        (ratWeight0 A y : ℂ) +
          (I / (4 * (t : ℂ))) * ((ratWeight1 A y - ratWeight2 A y : ℝ) : ℂ) := by
      have h0' : ((2 * π : ℝ) : ℂ)⁻¹ * (∫ v : ℝ, g0 v) = (ratWeight0 A y : ℂ) := h0
      have h1' : ((2 * π : ℝ) : ℂ)⁻¹ * (∫ v : ℝ, g1 v) = (ratWeight1 A y : ℂ) := by
        simpa only [g1, g0, mul_assoc] using h1
      have h2' : ((2 * π : ℝ) : ℂ)⁻¹ * (∫ v : ℝ, g2 v) = (ratWeight2 A y : ℂ) := by
        simpa only [g2, g0, mul_assoc] using h2
      have halg : ((2 * π : ℝ) : ℂ)⁻¹ *
            ((I / (4 * (t : ℂ))) * ((∫ v : ℝ, g1 v) - (∫ v : ℝ, g2 v))) =
          (I / (4 * (t : ℂ))) *
            (((2 * π : ℝ) : ℂ)⁻¹ * (∫ v : ℝ, g1 v) - ((2 * π : ℝ) : ℂ)⁻¹ * (∫ v : ℝ, g2 v)) := by
        ring
      rw [mul_add, h0', halg, h1', h2', Complex.ofReal_sub]
    rw [mul_add, hlin_val]
    ring
  have hmain_err : ‖(∑ n ∈ Finset.range N, term n) - ratSum1 t A N‖ ≤
      2 * Real.sqrt (N : ℝ) *
        ((A ^ 4 / 50 + 3 * A ^ 3 / 50 + A ^ 2 / 8 + 5 * A / 2) / t ^ 2 +
          t ^ (1 / 4 : ℝ) / 500000) := by
    rw [ratSum1_eq, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    set M_err : ℝ := (A ^ 4 / 50 + 3 * A ^ 3 / 50 + A ^ 2 / 8 + 5 * A / 2) / t ^ 2 +
      t ^ (1 / 4 : ℝ) / 500000
    have hM_nn : 0 ≤ M_err := by positivity
    calc ∑ n ∈ Finset.range N, ‖term n - _‖
        ≤ ∑ n ∈ Finset.range N, ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * M_err := by
          refine Finset.sum_le_sum fun n _ ↦ ?_
          rw [hterm_decomp n, norm_mul, hnorm_n]
          exact mul_le_mul_of_nonneg_left
            (norm_main_err_integral_le hA_lo hA_hi htA _) (by positivity)
      _ = (∑ n ∈ Finset.range N, ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ))) * M_err := by
          rw [Finset.sum_mul]
      _ ≤ (2 * Real.sqrt (N : ℝ)) * M_err :=
          mul_le_mul_of_nonneg_right (sum_inv_sqrt_le_two_sqrt N) hM_nn
  have htail_err : ‖∑' k : ℕ, term (k + N)‖ ≤
      7 * X_t ^ (A - 1) / (N : ℝ) ^ (A - 3 / 2) := by
    have hsumm_shift : Summable (fun k : ℕ ↦ ‖term (k + N)‖) :=
      hsumm_term.norm.comp_injective (fun a b (hab : a + N = b + N) ↦ by omega)
    have hsumm_rhs : Summable (fun k : ℕ ↦ (5 * A * X_t ^ (A - 1)) *
        (((N + k : ℕ) : ℝ) + 1) ^ (-(A - 1 / 2))) :=
      hsumm_dom.comp_injective (fun a b (hab : N + a = N + b) ↦ by omega)
    have h1 := norm_tsum_le_tsum_norm hsumm_shift
    have h2 : ∑' k : ℕ, ‖term (k + N)‖ ≤
        ∑' k : ℕ, (5 * A * X_t ^ (A - 1)) * (((N + k : ℕ) : ℝ) + 1) ^ (-(A - 1 / 2)) :=
      hsumm_shift.tsum_le_tsum
        (fun k ↦ by simpa only [add_comm k N] using hterm_bd (k + N)) hsumm_rhs
    rw [tsum_mul_left] at h2
    have h3 := tsum_tail_rpow_le (p := A - 1 / 2) (by linarith) hN
    have hN_pos : 0 < (N : ℝ) := by positivity
    have hN_pow : (N : ℝ) ^ (1 - (A - 1 / 2)) = ((N : ℝ) ^ (A - 3 / 2))⁻¹ := by
      rw [show 1 - (A - 1 / 2) = -(A - 3 / 2) by ring, Real.rpow_neg hN_pos.le]
    have hcoef : 5 * A / (A - 1 / 2 - 1) ≤ 7 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    calc ‖∑' k : ℕ, term (k + N)‖
        ≤ (5 * A * X_t ^ (A - 1)) * ((N : ℝ) ^ (1 - (A - 1 / 2)) / (A - 1 / 2 - 1)) :=
          h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity)))
      _ = (5 * A / (A - 1 / 2 - 1)) * (X_t ^ (A - 1) / (N : ℝ) ^ (A - 3 / 2)) := by
          rw [hN_pow]; ring
      _ ≤ 7 * (X_t ^ (A - 1) / (N : ℝ) ^ (A - 3 / 2)) :=
          mul_le_mul_of_nonneg_right hcoef (by positivity)
      _ = 7 * X_t ^ (A - 1) / (N : ℝ) ^ (A - 3 / 2) := by ring
  have hpol := norm_polar_term_le hA_lo hA_hi htA
  have hdiff_Z : hardyZ t - 2 * (Complex.exp (I * (riemannSiegelTheta t : ℂ)) * ratSum1 t A N).re =
      2 * (Complex.exp (I * (riemannSiegelTheta t : ℂ)) * (I_tot - ratSum1 t A N)).re -
      2 * (expRatKernel A ((1 / 2 : ℂ) - (t : ℂ) * I)).re /
        (π ^ (-(1 / 4 : ℝ)) * ‖Complex.Gamma ((1 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * I)‖) := by
    rw [hZ, mul_sub, Complex.sub_re]
    simp only [I_tot, s]
    ring
  rw [hdiff_Z]
  have hre_bd : |2 * (Complex.exp (I * (riemannSiegelTheta t : ℂ)) * (I_tot - ratSum1 t A N)).re| ≤
      2 * ‖I_tot - ratSum1 t A N‖ := by
    rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num]
    have h1 := Complex.abs_re_le_norm
      (Complex.exp (I * (riemannSiegelTheta t : ℂ)) * (I_tot - ratSum1 t A N))
    rw [norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul] at h1
    linarith only [h1]
  have hI_sub : ‖I_tot - ratSum1 t A N‖ ≤
      ‖(∑ n ∈ Finset.range N, term n) - ratSum1 t A N‖ + ‖∑' k : ℕ, term (k + N)‖ := by
    rw [hsplit_sum, show (∑ n ∈ Finset.range N, term n) + (∑' k : ℕ, term (k + N)) -
        ratSum1 t A N = ((∑ n ∈ Finset.range N, term n) - ratSum1 t A N) +
          ∑' k : ℕ, term (k + N) by ring]
    exact norm_add_le _ _
  have htri := abs_sub
    (2 * (Complex.exp (I * (riemannSiegelTheta t : ℂ)) * (I_tot - ratSum1 t A N)).re)
    (2 * (expRatKernel A ((1 / 2 : ℂ) - (t : ℂ) * I)).re /
      (π ^ (-(1 / 4 : ℝ)) * ‖Complex.Gamma ((1 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * I)‖))
  have h2m : 2 * (2 * Real.sqrt (N : ℝ) *
      ((A ^ 4 / 50 + 3 * A ^ 3 / 50 + A ^ 2 / 8 + 5 * A / 2) / t ^ 2 +
        t ^ (1 / 4 : ℝ) / 500000)) =
      4 * Real.sqrt (N : ℝ) *
      ((A ^ 4 / 50 + 3 * A ^ 3 / 50 + A ^ 2 / 8 + 5 * A / 2) / t ^ 2 +
        t ^ (1 / 4 : ℝ) / 500000) := by ring
  have h2t : 2 * (7 * X_t ^ (A - 1) / (N : ℝ) ^ (A - 3 / 2)) =
      14 * X_t ^ (A - 1) / (N : ℝ) ^ (A - 3 / 2) := by ring
  linarith only [htri, hre_bd, hI_sub, hmain_err, htail_err, hpol, h2m, h2t]

/-- Phase-rotated first-order smoothed approximate functional equation for `hardyZ t` using the
elementary phase `thetaMain t` instead of `riemannSiegelTheta t`. -/
theorem abs_hardyZ_sub_two_re_thetaMain_ratSum1_le {t A : ℝ} {N : ℕ}
    (hA_lo : 6 ≤ A) (hA_hi : A ≤ 16) (htA : 30 * A ≤ t) (hN : 1 ≤ N) :
    let z := Complex.exp (I * (thetaMain t : ℂ)) * ratSum1 t A N
    |hardyZ t - 2 * z.re| ≤
      4 * Real.sqrt (N : ℝ) *
        ((A ^ 4 / 50 + 3 * A ^ 3 / 50 + A ^ 2 / 8 + 5 * A / 2) / t ^ 2 +
          t ^ (1 / 4 : ℝ) / 500000) +
      14 * Real.sqrt (t / (2 * π)) ^ (A - 1) / (N : ℝ) ^ (A - 3 / 2) +
      1 / (1000000 * t ^ 2) +
      (10 / t) * |z.im| + (25 / t ^ 2) * |z.re| := by
  intro z
  have ht : 180 ≤ t := by linarith
  have hmain := abs_hardyZ_sub_two_re_ratSum1_le hA_lo hA_hi htA hN
  set δ : ℝ := riemannSiegelTheta t - thetaMain t
  have hδ : |δ| ≤ 5 / t := by
    have h := abs_riemannSiegelTheta_sub_le (T := t) (by linarith)
    rwa [← thetaMain_eq] at h
  have hrot_eq : Complex.exp (I * (riemannSiegelTheta t : ℂ)) * ratSum1 t A N =
      Complex.exp (I * (δ : ℂ)) * z := by
    simp only [z, δ, ← mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  have hre_rot : (Complex.exp (I * (δ : ℂ)) * z).re - z.re =
      (Real.cos δ - 1) * z.re - Real.sin δ * z.im := by
    have hexp : Complex.exp (I * (δ : ℂ)) = (Real.cos δ : ℂ) + (Real.sin δ : ℂ) * I := by
      rw [mul_comm, Complex.exp_mul_I]
      simp [Complex.ofReal_cos, Complex.ofReal_sin]
    rw [hexp]
    simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hsin_bd : |Real.sin δ| ≤ 5 / t := (Real.abs_sin_le_abs).trans hδ
  have hcos_bd : |Real.cos δ - 1| ≤ (25 / 2) / t ^ 2 := by
    have h1 : Real.cos δ - 1 = -(2 * Real.sin (δ / 2) ^ 2) := by
      have h := Real.cos_two_mul' (δ / 2)
      rw [show 2 * (δ / 2) = δ by ring] at h
      have hsq := Real.sin_sq_add_cos_sq (δ / 2)
      linarith only [h, hsq]
    rw [h1, abs_neg, abs_of_nonneg (by positivity)]
    have h2 : |Real.sin (δ / 2)| ≤ |δ| / 2 := by
      calc |Real.sin (δ / 2)| ≤ |δ / 2| := Real.abs_sin_le_abs
        _ = |δ| / 2 := by rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]
    have h3 : Real.sin (δ / 2) ^ 2 ≤ (|δ| / 2) ^ 2 := by
      rw [← sq_abs (Real.sin (δ / 2))]
      exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    have h4 : (|δ| / 2) ^ 2 ≤ (5 / t / 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith only [hδ]) 2
    have h5 : 2 * (5 / t / 2) ^ 2 = (25 / 2) / t ^ 2 := by ring
    linarith only [h3, h4, h5]
  have hphase : |2 * (Complex.exp (I * (riemannSiegelTheta t : ℂ)) * ratSum1 t A N).re -
        2 * z.re| ≤ (10 / t) * |z.im| + (25 / t ^ 2) * |z.re| := by
    rw [hrot_eq, ← mul_sub, hre_rot, abs_mul, show |(2 : ℝ)| = 2 by norm_num]
    have htri := abs_sub ((Real.cos δ - 1) * z.re) (Real.sin δ * z.im)
    rw [abs_mul, abs_mul] at htri
    have ha := mul_le_mul_of_nonneg_right hcos_bd (abs_nonneg z.re)
    have hb := mul_le_mul_of_nonneg_right hsin_bd (abs_nonneg z.im)
    have h2a : 2 * ((25 / 2) / t ^ 2 * |z.re|) = (25 / t ^ 2) * |z.re| := by ring
    have h2b : 2 * (5 / t * |z.im|) = (10 / t) * |z.im| := by ring
    linarith only [htri, ha, hb, h2a, h2b]
  have htri_tot : |hardyZ t - 2 * z.re| ≤
      |hardyZ t - 2 * (Complex.exp (I * (riemannSiegelTheta t : ℂ)) * ratSum1 t A N).re| +
      |2 * (Complex.exp (I * (riemannSiegelTheta t : ℂ)) * ratSum1 t A N).re - 2 * z.re| := by
    have h := abs_add_le
      (hardyZ t - 2 * (Complex.exp (I * (riemannSiegelTheta t : ℂ)) * ratSum1 t A N).re)
      (2 * (Complex.exp (I * (riemannSiegelTheta t : ℂ)) * ratSum1 t A N).re - 2 * z.re)
    simpa only [sub_add_sub_cancel] using h
  linarith only [htri_tot, hmain, hphase]

/-- Sign-certification corollary: `0 < hardyZ t` whenever `2 * z.re` dominates the explicit
first-order smoothed error bound. -/
theorem hardyZ_pos_of_ratSum1 {t A : ℝ} {N : ℕ}
    (hA_lo : 6 ≤ A) (hA_hi : A ≤ 16) (htA : 30 * A ≤ t) (hN : 1 ≤ N)
    (h : let z := Complex.exp (I * (thetaMain t : ℂ)) * ratSum1 t A N
      4 * Real.sqrt (N : ℝ) *
        ((A ^ 4 / 50 + 3 * A ^ 3 / 50 + A ^ 2 / 8 + 5 * A / 2) / t ^ 2 +
          t ^ (1 / 4 : ℝ) / 500000) +
      14 * Real.sqrt (t / (2 * π)) ^ (A - 1) / (N : ℝ) ^ (A - 3 / 2) +
      1 / (1000000 * t ^ 2) +
      (10 / t) * |z.im| + (25 / t ^ 2) * |z.re| < 2 * z.re) :
    0 < hardyZ t := by
  have hbd := abs_hardyZ_sub_two_re_thetaMain_ratSum1_le hA_lo hA_hi htA hN
  dsimp only at h hbd
  linarith [(abs_sub_le_iff.mp hbd).2]

/-- Sign-certification corollary: `hardyZ t < 0` whenever `-2 * z.re` dominates the explicit
first-order smoothed error bound. -/
theorem hardyZ_neg_of_ratSum1 {t A : ℝ} {N : ℕ}
    (hA_lo : 6 ≤ A) (hA_hi : A ≤ 16) (htA : 30 * A ≤ t) (hN : 1 ≤ N)
    (h : let z := Complex.exp (I * (thetaMain t : ℂ)) * ratSum1 t A N
      4 * Real.sqrt (N : ℝ) *
        ((A ^ 4 / 50 + 3 * A ^ 3 / 50 + A ^ 2 / 8 + 5 * A / 2) / t ^ 2 +
          t ^ (1 / 4 : ℝ) / 500000) +
      14 * Real.sqrt (t / (2 * π)) ^ (A - 1) / (N : ℝ) ^ (A - 3 / 2) +
      1 / (1000000 * t ^ 2) +
      (10 / t) * |z.im| + (25 / t ^ 2) * |z.re| < -(2 * z.re)) :
    hardyZ t < 0 := by
  have hbd := abs_hardyZ_sub_two_re_thetaMain_ratSum1_le hA_lo hA_hi htA hN
  dsimp only at h hbd
  linarith [(abs_sub_le_iff.mp hbd).1]

end

end ExplicitPrimeAbundancy
