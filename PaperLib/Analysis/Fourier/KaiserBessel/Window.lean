module

public import TauCeti.Analysis.SpecialFunctions.Bessel.I

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Integral
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Kaiser–Bessel Bump and Cumulative Blending Functions

Squared-argument cardinal sine `PaperLib.Real.sincSq`, unit-interval Kaiser–Bessel bump
`PaperLib.Real.kaiserBesselBump`, smooth interior profile `PaperLib.Real.kaiserBesselProfile`,
shifted derivative bump `PaperLib.Real.kaiserBesselDeriv`, cumulative blending function
`PaperLib.Real.kaiserBesselBlend`, exact `L¹` normalization, Fourier transform, sharp high-frequency
bandlimit decay, and sharpness under standard Lean axioms.

## Main definitions

* `PaperLib.Real.sincSq`: squared-argument cardinal sine power series.
* `PaperLib.Real.kaiserBesselBump`: unit-interval Kaiser–Bessel bump on `[-1, 1]`.
* `PaperLib.Real.kaiserBesselProfile`: entire smooth interior Kaiser–Bessel profile on `ℝ`.
* `PaperLib.Real.kaiserBesselDeriv`: shifted Kaiser–Bessel derivative bump on `[0, δ]`.
* `PaperLib.Real.kaiserBesselBlend`: cumulative Kaiser–Bessel blending function.

## Main results

* `PaperLib.Real.sincSq_def`, `PaperLib.Real.hasSum_sincSq`, `PaperLib.Real.contDiff_sincSq`,
  `PaperLib.Real.continuous_sincSq`, `PaperLib.Real.sincSq_zero`, `PaperLib.Real.sincSq_sq`,
  `PaperLib.Real.sincSq_of_nonneg`, `PaperLib.Real.abs_sincSq_le_one`,
  `PaperLib.Real.abs_sincSq_le_inv_sqrt`, `PaperLib.Real.sincSq_neg_sq`,
  `PaperLib.Real.one_le_sincSq_neg_sq`: squared-argument cardinal sine and its smooth,
  trigonometric, and hyperbolic identities and bounds.
* `PaperLib.Real.contDiff_kaiserBesselProfile`,
  `PaperLib.Real.kaiserBesselDeriv_eq_kaiserBesselProfile`,
  `PaperLib.Real.integrable_kaiserBesselDeriv`,
  `PaperLib.Real.integral_besselI_zero_sqrt_one_sub_sq`, `PaperLib.Real.integral_kaiserBesselBump`,
  `PaperLib.Real.intervalIntegral_kaiserBesselDeriv`, `PaperLib.Real.integral_kaiserBesselDeriv`,
  `PaperLib.Real.continuous_kaiserBesselBlend`, `PaperLib.Real.monotone_kaiserBesselBlend`,
  `PaperLib.Real.kaiserBesselBlend_sub_self`,
  `PaperLib.Real.hasDerivAt_kaiserBesselBlend_of_mem_Ioo`,
  `PaperLib.Real.hasDerivAt_deriv_kaiserBesselBlend_of_mem_Ioo`,
  `PaperLib.Real.deriv_deriv_kaiserBesselBlend_of_mem_Ioo`,
  `PaperLib.Real.contDiffOn_kaiserBesselBlend_Ioo`: Kaiser–Bessel bump, smooth interior profile,
  derivative bump, and cumulative blending function with exact `L¹` normalization, reflection
  symmetry, and interior `C^∞` smoothness.
* `PaperLib.Real.integral_besselI_zero_sqrt_one_sub_sq_cexp`,
  `PaperLib.Real.integral_kaiserBesselDeriv_cexp`,
  `PaperLib.Real.integral_kaiserBesselDeriv_cexp_of_le_abs`,
  `PaperLib.Real.im_integral_kaiserBesselDeriv_cexp_pi_div_pos`,
  `PaperLib.Real.norm_integral_kaiserBesselDeriv_cexp_le`,
  `PaperLib.Real.norm_integral_kaiserBesselDeriv_cexp_le_of_log_inv`,
  `PaperLib.Real.norm_integral_kaiserBesselDeriv_cexp_sharpness`: exact Fourier transform, sharp
  high-frequency bandlimit bound, and attainment of equality.

## References

* E. M. Stein and G. Weiss, *Introduction to Fourier Analysis on Euclidean Spaces*,
  Princeton Univ. Press, 1971, `doi:10.1515/9781400883899`.
* J. Kaiser and R. Schafer, *On the use of the I_0-sinh window for spectrum analysis*,
  IEEE Trans. Acoust. Speech Signal Process. 28 (1980), `doi:10.1109/tassp.1980.1163349`.
* A. H. Barnett, *Aliasing error of the exp(beta sqrt(1 - z^2)) kernel in the nonuniform fast
  Fourier transform*, Appl. Comput. Harmon. Anal. 51 (2021), `doi:10.1016/j.acha.2020.10.002`.
* Nour G. Al Hassanieh, Leslie Greengard, Alex H. Barnett, *A spectral method for the rapid
  evaluation of hyperbolic potentials in two dimensions using windowed Fourier projection*,
  arXiv:2604.07170 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set _root_.Real
open scoped Nat Topology ContDiff

namespace PaperLib.Real

/-! ### Squared-argument cardinal sine -/

/-- The squared-argument cardinal sine `∑' m : ℕ, (-1)^m * w^m / (2 * m + 1)!`. -/
def sincSq (w : ℝ) : ℝ :=
  ∑' m : ℕ, (-1 : ℝ) ^ m * w ^ m / ((2 * m + 1).factorial : ℝ)

/-- Unfolds `PaperLib.Real.sincSq` to its defining power series. -/
theorem sincSq_def (w : ℝ) :
    sincSq w = ∑' m : ℕ, (-1 : ℝ) ^ m * w ^ m / ((2 * m + 1).factorial : ℝ) := by
  rfl

private lemma summable_sincSq_term (w : ℝ) :
    Summable fun m : ℕ ↦ (-1 : ℝ) ^ m * w ^ m / ((2 * m + 1).factorial : ℝ) := by
  refine .of_norm_bounded (_root_.Real.summable_pow_div_factorial |w|) fun m ↦ ?_
  rw [_root_.Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_pow,
    Nat.abs_cast]
  have hfac : (m.factorial : ℝ) ≤ ((2 * m + 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (by omega)
  gcongr

/-- The power series `∑_{m=0}^∞ (-1)^m w^m / (2m + 1)!` converges to `PaperLib.Real.sincSq w`. -/
theorem hasSum_sincSq (w : ℝ) :
    HasSum (fun m : ℕ ↦ (-1 : ℝ) ^ m * w ^ m / ((2 * m + 1).factorial : ℝ)) (sincSq w) :=
  (summable_sincSq_term w).hasSum

private lemma analyticOnNhd_complexSincSq :
    AnalyticOnNhd ℂ
      (FormalMultilinearSeries.ofScalarsSum (E := ℂ) fun m : ℕ ↦
        (-1 : ℂ) ^ m / ((2 * m + 1).factorial : ℂ)) univ := by
  let c : ℕ → ℂ := fun m ↦ (-1 : ℂ) ^ m / ((2 * m + 1).factorial : ℂ)
  have hrad : (FormalMultilinearSeries.ofScalars ℂ c).radius = ⊤ := by
    refine FormalMultilinearSeries.ofScalars_radius_eq_top_of_tendsto ℂ c
      (Eventually.of_forall fun m ↦ div_ne_zero (pow_ne_zero m (by norm_num))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))) ?_
    have hlim : Tendsto (fun m : ℕ ↦ ((2 * (m : ℝ) + 2) * (2 * (m : ℝ) + 3))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp <|
        ((tendsto_natCast_atTop_atTop.const_mul_atTop two_pos).atTop_add tendsto_const_nhds)
          |>.atTop_mul_atTop₀
          ((tendsto_natCast_atTop_atTop.const_mul_atTop two_pos).atTop_add tendsto_const_nhds)
    refine hlim.congr fun m ↦ ?_
    have hfac : (2 * m.succ + 1).factorial =
        (2 * m + 1).factorial * ((2 * m + 2) * (2 * m + 3)) := by
      rw [show 2 * m.succ + 1 = (2 * m + 2) + 1 by omega, Nat.factorial_succ,
        show 2 * m + 2 = (2 * m + 1) + 1 by omega, Nat.factorial_succ]
      ring
    simp only [c, norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_natCast, hfac]
    push_cast
    have hf0 : ((2 * m + 1).factorial : ℝ) ≠ 0 := by positivity
    field_simp [hf0]
  have hball := (FormalMultilinearSeries.ofScalars ℂ c).analyticOnNhd
  rwa [hrad, Metric.eball_top] at hball

/-- `PaperLib.Real.sincSq` is real-analytic (`ContDiff ℝ ⊤`, hence `C^∞`) on `ℝ`. -/
@[fun_prop]
theorem contDiff_sincSq : ContDiff ℝ ⊤ sincSq := by
  let c : ℕ → ℂ := fun m ↦ (-1 : ℂ) ^ m / ((2 * m + 1).factorial : ℂ)
  have heq : sincSq = fun w : ℝ ↦
      Complex.reCLM (FormalMultilinearSeries.ofScalarsSum (E := ℂ) c (Complex.ofRealCLM w)) := by
    ext w
    rw [sincSq_def, Complex.reCLM_apply, Complex.ofRealCLM_apply,
      FormalMultilinearSeries.ofScalars_sum_eq]
    have hterm : (fun n : ℕ ↦ c n • (w : ℂ) ^ n) =
        fun n : ℕ ↦ (((-1 : ℝ) ^ n * w ^ n / ((2 * n + 1).factorial : ℝ) : ℝ) : ℂ) := by
      ext n
      simp only [c, smul_eq_mul]
      push_cast
      ring
    rw [hterm, ← Complex.ofReal_tsum, Complex.ofReal_re]
  rw [heq]
  refine (AnalyticOnNhd.contDiff ?_).of_le le_top
  intro w _
  exact (Complex.reCLM.analyticAt _).comp <|
    (analyticOnNhd_complexSincSq (Complex.ofRealCLM w) (mem_univ _)).restrictScalars.comp
      (Complex.ofRealCLM.analyticAt w)

/-- `PaperLib.Real.sincSq` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_sincSq : Continuous sincSq :=
  contDiff_sincSq.continuous

/-- Origin value `sincSq 0 = 1`. -/
@[simp, grind =]
theorem sincSq_zero : sincSq 0 = 1 := by
  refine (hasSum_sincSq 0).unique ?_
  convert hasSum_ite_eq (0 : ℕ) (1 : ℝ) using 1
  ext m
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · simp [hm.ne']

/-- On squares, `sincSq (x ^ 2) = sinc x` for every `x : ℝ`. -/
@[simp, grind =]
theorem sincSq_sq (x : ℝ) : sincSq (x ^ 2) = _root_.Real.sinc x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rw [sinc_of_ne_zero hx, eq_div_iff hx]
  refine ((hasSum_sincSq (x ^ 2)).mul_right x).unique
    ((_root_.Real.hasSum_sin x).congr_fun fun m ↦ ?_)
  rw [← pow_mul, pow_succ]
  ring

/-- For `0 ≤ w`, `sincSq w = sinc (√w)`. -/
theorem sincSq_of_nonneg {w : ℝ} (hw : 0 ≤ w) : sincSq w =
    _root_.Real.sinc (_root_.Real.sqrt w) := by
  conv_lhs => rw [← sq_sqrt hw]
  exact sincSq_sq (_root_.Real.sqrt w)

/-- For `0 ≤ w`, `|sincSq w| ≤ 1`. -/
theorem abs_sincSq_le_one {w : ℝ} (hw : 0 ≤ w) : |sincSq w| ≤ 1 := by
  rw [sincSq_of_nonneg hw]
  exact abs_sinc_le_one _

/-- For `0 < w`, `|sincSq w| ≤ (√w)⁻¹`. -/
theorem abs_sincSq_le_inv_sqrt {w : ℝ} (hw : 0 < w) : |sincSq w| ≤ (_root_.Real.sqrt w)⁻¹ := by
  have hsq : 0 < _root_.Real.sqrt w := _root_.Real.sqrt_pos.mpr hw
  rw [sincSq_of_nonneg hw.le, sinc_of_ne_zero hsq.ne', abs_div, abs_of_pos hsq, div_eq_mul_inv]
  exact mul_le_of_le_one_left (inv_nonneg.mpr hsq.le) (abs_sin_le_one _)

/-- At negative squares `-y ^ 2` with `y ≠ 0`, `sincSq (-y ^ 2) = sinh y / y`. -/
theorem sincSq_neg_sq {y : ℝ} (hy : y ≠ 0) : sincSq (-y ^ 2) = _root_.Real.sinh y / y := by
  rw [eq_div_iff hy]
  refine ((hasSum_sincSq (-y ^ 2)).mul_right y).unique
    ((_root_.Real.hasSum_sinh y).congr_fun fun m ↦ ?_)
  have hneg : (-1 : ℝ) ^ m * (-y ^ 2) ^ m = y ^ (2 * m) := by
    rw [show -y ^ 2 = (-1 : ℝ) * y ^ 2 by ring, mul_pow, ← mul_assoc, ← mul_pow,
      show (-1 : ℝ) * -1 = 1 by norm_num, one_pow, one_mul, ← pow_mul]
  rw [div_mul_eq_mul_div, hneg, ← pow_succ]

/-- Hyperbolic lower bound `1 ≤ sincSq (-y ^ 2)` for every `y : ℝ`. -/
theorem one_le_sincSq_neg_sq (y : ℝ) : 1 ≤ sincSq (-y ^ 2) := by
  have hs : HasSum (fun m : ℕ ↦ y ^ (2 * m) / ((2 * m + 1).factorial : ℝ)) (sincSq (-y ^ 2)) := by
    refine (hasSum_sincSq (-y ^ 2)).congr_fun fun m ↦ ?_
    have hneg : (-1 : ℝ) ^ m * (-y ^ 2) ^ m = y ^ (2 * m) := by
      rw [show -y ^ 2 = (-1 : ℝ) * y ^ 2 by ring, mul_pow, ← mul_assoc, ← mul_pow,
        show (-1 : ℝ) * -1 = 1 by norm_num, one_pow, one_mul, ← pow_mul]
    rw [hneg]
  simpa using le_hasSum hs 0 fun m _ ↦ by
    rw [pow_mul]
    positivity

/-! ### Kaiser–Bessel bump, smooth interior profile, derivative bump, and cumulative blend -/

/-- The unit-interval Kaiser–Bessel bump:
`b / (2 * sinh b) * I_0(b * √(1 - u ^ 2))` on `[-1, 1]` and `0` outside. -/
def kaiserBesselBump (b u : ℝ) : ℝ :=
  if |u| ≤ 1 then
    b / (2 * _root_.Real.sinh b) * _root_.Real.besselI 0 (b * _root_.Real.sqrt (1 - u ^ 2))
  else 0

/-- Unfolds `PaperLib.Real.kaiserBesselBump` to its piecewise formula on `[-1, 1]`. -/
theorem kaiserBesselBump_def (b u : ℝ) :
    kaiserBesselBump b u =
      if |u| ≤ 1 then
        b / (2 * _root_.Real.sinh b) * _root_.Real.besselI 0 (b * _root_.Real.sqrt (1 - u ^ 2))
      else 0 := by
  rfl

/-- Evenness `kaiserBesselBump b (-u) = kaiserBesselBump b u`. -/
@[simp, grind =]
theorem kaiserBesselBump_neg (b u : ℝ) :
    kaiserBesselBump b (-u) = kaiserBesselBump b u := by
  simp [kaiserBesselBump_def]

/-- `kaiserBesselBump b u = 0` outside `[-1, 1]`. -/
theorem kaiserBesselBump_of_one_lt_abs {b u : ℝ} (hu : 1 < |u|) :
    kaiserBesselBump b u = 0 := by
  rw [kaiserBesselBump_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hu)]

/-- Nonnegativity `0 ≤ kaiserBesselBump b u` for `0 < b`. -/
theorem kaiserBesselBump_nonneg {b : ℝ} (hb : 0 < b) (u : ℝ) :
    0 ≤ kaiserBesselBump b u := by
  rw [kaiserBesselBump_def]
  split_ifs with hu
  · have _hsinh : 0 < _root_.Real.sinh b := _root_.Real.sinh_pos_iff.mpr hb
    have hbI : 0 < _root_.Real.besselI 0 (b * _root_.Real.sqrt (1 - u ^ 2)) :=
      besselI_zero_left_pos _
    positivity
  · exact le_rfl

/-- The smooth interior Kaiser–Bessel profile on `ℝ`, defined globally by the entire power series
`b / (δ * sinh b) * ∑' m : ℕ, (b ^ 2 * t * (δ - t) / δ ^ 2) ^ m / (m!)^2`. -/
def kaiserBesselProfile (b δ t : ℝ) : ℝ :=
  b / (δ * _root_.Real.sinh b) *
    ∑' m : ℕ, (b ^ 2 * t * (δ - t) / δ ^ 2) ^ m / ((m.factorial : ℝ) ^ 2)

/-- Unfolds `PaperLib.Real.kaiserBesselProfile` to its defining power series. -/
theorem kaiserBesselProfile_def (b δ t : ℝ) :
    kaiserBesselProfile b δ t =
      b / (δ * _root_.Real.sinh b) *
        ∑' m : ℕ, (b ^ 2 * t * (δ - t) / δ ^ 2) ^ m / ((m.factorial : ℝ) ^ 2) := by
  rfl

private lemma kaiserBesselProfile_eq_regularizedHGFun (b δ t : ℝ) :
    kaiserBesselProfile b δ t =
      b / (δ * _root_.Real.sinh b) *
        (Complex.regularizedHGFun 0 {((1 : ℝ) : ℂ)}
          ((b ^ 2 * t * (δ - t) / δ ^ 2 : ℝ) : ℂ)).re := by
  rw [kaiserBesselProfile_def]
  congr 1
  have hs := Complex.hasSum_regularizedHGFun_zero_singleton_ofReal_re 1
    (b ^ 2 * t * (δ - t) / δ ^ 2)
  have hs' : HasSum (fun m : ℕ ↦ (b ^ 2 * t * (δ - t) / δ ^ 2) ^ m / ((m.factorial : ℝ) ^ 2))
      (Complex.regularizedHGFun 0 {((1 : ℝ) : ℂ)}
        ((b ^ 2 * t * (δ - t) / δ ^ 2 : ℝ) : ℂ)).re := by
    refine hs.congr_fun fun m ↦ ?_
    have hgam : _root_.Real.Gamma (1 + (m : ℝ)) = (m.factorial : ℝ) := by
      rw [add_comm, _root_.Real.Gamma_nat_eq_factorial]
    rw [hgam, ← sq]
  exact hs'.tsum_eq

private lemma analyticOnNhd_kaiserBesselProfile (b δ : ℝ) :
    AnalyticOnNhd ℝ (kaiserBesselProfile b δ) univ := by
  intro t _
  have heq : kaiserBesselProfile b δ = fun s : ℝ ↦
      b / (δ * _root_.Real.sinh b) *
        Complex.reCLM (Complex.regularizedHGFun 0 {((1 : ℝ) : ℂ)}
          (Complex.ofRealCLM (b ^ 2 * s * (δ - s) / δ ^ 2))) :=
    funext (kaiserBesselProfile_eq_regularizedHGFun b δ)
  rw [heq]
  have hpoly : AnalyticAt ℝ (fun s : ℝ ↦ b ^ 2 * s * (δ - s) / δ ^ 2) t := by fun_prop
  have harg : AnalyticAt ℝ (fun s : ℝ ↦ Complex.ofRealCLM (b ^ 2 * s * (δ - s) / δ ^ 2)) t :=
    AnalyticAt.comp (Complex.ofRealCLM.analyticAt _) hpoly
  have hF : AnalyticAt ℝ (Complex.regularizedHGFun 0 {((1 : ℝ) : ℂ)})
      (Complex.ofRealCLM (b ^ 2 * t * (δ - t) / δ ^ 2)) :=
    (Complex.analyticAt_regularizedHGFun_zero _).restrictScalars
  have hFG : AnalyticAt ℝ
      (fun s : ℝ ↦ Complex.regularizedHGFun 0 {((1 : ℝ) : ℂ)}
        (Complex.ofRealCLM (b ^ 2 * s * (δ - s) / δ ^ 2))) t :=
    AnalyticAt.comp hF harg
  exact analyticAt_const.mul (AnalyticAt.comp (Complex.reCLM.analyticAt _) hFG)

/-- `PaperLib.Real.kaiserBesselProfile b δ` is real-analytic (`ContDiff ℝ ⊤`, hence `C^∞`) on
`ℝ`. -/
@[fun_prop]
theorem contDiff_kaiserBesselProfile (b δ : ℝ) : ContDiff ℝ ⊤ (kaiserBesselProfile b δ) :=
  (analyticOnNhd_kaiserBesselProfile b δ).contDiff

/-- Reflection symmetry `kaiserBesselProfile b δ (δ - t) = kaiserBesselProfile b δ t`. -/
theorem kaiserBesselProfile_sub_self (b δ t : ℝ) :
    kaiserBesselProfile b δ (δ - t) = kaiserBesselProfile b δ t := by
  rw [kaiserBesselProfile_def, kaiserBesselProfile_def]
  congr 2
  ext m
  have harg : b ^ 2 * (δ - t) * (δ - (δ - t)) = b ^ 2 * t * (δ - t) := by ring
  rw [harg]

/-- Left-endpoint value `kaiserBesselProfile b δ 0 = b / (δ * sinh b)`. -/
@[simp, grind =]
theorem kaiserBesselProfile_zero (b δ : ℝ) :
    kaiserBesselProfile b δ 0 = b / (δ * _root_.Real.sinh b) := by
  rw [kaiserBesselProfile_eq_regularizedHGFun]
  simp

/-- Right-endpoint value `kaiserBesselProfile b δ δ = b / (δ * sinh b)`. -/
@[simp, grind =]
theorem kaiserBesselProfile_self (b δ : ℝ) :
    kaiserBesselProfile b δ δ = b / (δ * _root_.Real.sinh b) := by
  have h := (kaiserBesselProfile_sub_self b δ δ).symm
  rw [sub_self, kaiserBesselProfile_zero] at h
  exact h

/-- The shifted Kaiser–Bessel derivative bump supported on `[0, δ]`:
`b / (δ * sinh b) * I_0(b * √(1 - (2 * t / δ - 1) ^ 2))` on `Set.Icc 0 δ` and `0` outside. -/
def kaiserBesselDeriv (b δ t : ℝ) : ℝ :=
  if t ∈ Set.Icc 0 δ then
    b / (δ * _root_.Real.sinh b) * _root_.Real.besselI 0 (b * _root_.Real.sqrt (1 - (2 * t / δ -
      1) ^ 2))
  else 0

/-- Unfolds `PaperLib.Real.kaiserBesselDeriv` to its piecewise formula on `Set.Icc 0 δ`. -/
theorem kaiserBesselDeriv_def (b δ t : ℝ) :
    kaiserBesselDeriv b δ t =
      if t ∈ Set.Icc 0 δ then
        b / (δ * _root_.Real.sinh b) * _root_.Real.besselI 0 (b * _root_.Real.sqrt (1 - (2 * t / δ -
          1) ^ 2))
      else 0 := by
  rfl

/-- `kaiserBesselDeriv b δ t = 0` for `t ∉ Set.Icc 0 δ`. -/
theorem kaiserBesselDeriv_of_notMem_Icc {b δ t : ℝ} (ht : t ∉ Set.Icc 0 δ) :
    kaiserBesselDeriv b δ t = 0 := by
  rw [kaiserBesselDeriv_def, ite_eq_right_iff.mpr fun h ↦ absurd h ht]

/-- Reflection symmetry `kaiserBesselDeriv b δ (δ - t) = kaiserBesselDeriv b δ t` for `0 < δ`. -/
theorem kaiserBesselDeriv_sub_self {b δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    kaiserBesselDeriv b δ (δ - t) = kaiserBesselDeriv b δ t := by
  have hmem : δ - t ∈ Set.Icc 0 δ ↔ t ∈ Set.Icc 0 δ := by
    simp only [Set.mem_Icc]
    constructor <;> intro h <;> constructor <;> linarith
  rw [kaiserBesselDeriv_def, kaiserBesselDeriv_def]
  by_cases ht : t ∈ Set.Icc 0 δ
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hmem.mpr ht) h,
      ite_eq_left_iff.mpr fun h ↦ absurd ht h]
    have hsq : (2 * (δ - t) / δ - 1) ^ 2 = (2 * t / δ - 1) ^ 2 := by
      field_simp [hδ.ne']
      ring
    rw [hsq]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hmem.mp h) ht,
      ite_eq_right_iff.mpr fun h ↦ absurd h ht]

/-- Nonnegativity `0 ≤ kaiserBesselDeriv b δ t` for `0 < b` and `0 < δ`. -/
theorem kaiserBesselDeriv_nonneg {b δ : ℝ} (hb : 0 < b) (hδ : 0 < δ) (t : ℝ) :
    0 ≤ kaiserBesselDeriv b δ t := by
  rw [kaiserBesselDeriv_def]
  split_ifs with ht
  · have _hsinh : 0 < _root_.Real.sinh b := _root_.Real.sinh_pos_iff.mpr hb
    have hbI : 0 < _root_.Real.besselI 0 (b * _root_.Real.sqrt (1 - (2 * t / δ - 1) ^ 2)) :=
      besselI_zero_left_pos _
    positivity
  · exact le_rfl

/-- On `[0, δ]` (`0 < δ`), `kaiserBesselDeriv b δ` coincides with `kaiserBesselProfile b δ`. -/
theorem kaiserBesselDeriv_eq_kaiserBesselProfile {b δ t : ℝ} (hδ : 0 < δ)
    (ht : t ∈ Set.Icc 0 δ) :
    kaiserBesselDeriv b δ t = kaiserBesselProfile b δ t := by
  rw [kaiserBesselDeriv_def, ite_eq_left_iff.mpr fun h ↦ absurd ht h, kaiserBesselProfile_def]
  congr 1
  have hrad_eq : 1 - (2 * t / δ - 1) ^ 2 = 4 * t * (δ - t) / δ ^ 2 := by
    field_simp [hδ.ne']
    ring
  have hrad_nonneg : 0 ≤ 1 - (2 * t / δ - 1) ^ 2 := by
    rw [hrad_eq]
    exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) ht.1) (sub_nonneg.mpr ht.2))
      (sq_nonneg δ)
  have harg : (b * _root_.Real.sqrt (1 - (2 * t / δ - 1) ^ 2) / 2) ^ 2 =
      b ^ 2 * t * (δ - t) / δ ^ 2 := by
    rw [div_pow, mul_pow, sq_sqrt hrad_nonneg, hrad_eq]
    ring
  have hs := hasSum_besselI_natCast 0 (b * _root_.Real.sqrt (1 - (2 * t / δ - 1) ^ 2))
  simp only [Nat.cast_zero, add_zero] at hs
  have hs' : HasSum (fun m : ℕ ↦ (b ^ 2 * t * (δ - t) / δ ^ 2) ^ m / ((m.factorial : ℝ) ^ 2))
      (_root_.Real.besselI 0 (b * _root_.Real.sqrt (1 - (2 * t / δ - 1) ^ 2))) := by
    refine hs.congr_fun fun m ↦ ?_
    rw [pow_mul, harg, ← sq]
  exact hs'.tsum_eq.symm

/-- Left-endpoint value `kaiserBesselDeriv b δ 0 = b / (δ * sinh b)` for `0 < δ`. -/
theorem kaiserBesselDeriv_zero {b δ : ℝ} (hδ : 0 < δ) :
    kaiserBesselDeriv b δ 0 = b / (δ * _root_.Real.sinh b) := by
  rw [kaiserBesselDeriv_eq_kaiserBesselProfile hδ ⟨le_rfl, hδ.le⟩, kaiserBesselProfile_zero]

/-- Right-endpoint value `kaiserBesselDeriv b δ δ = b / (δ * sinh b)` for `0 < δ`. -/
theorem kaiserBesselDeriv_self {b δ : ℝ} (hδ : 0 < δ) :
    kaiserBesselDeriv b δ δ = b / (δ * _root_.Real.sinh b) := by
  rw [kaiserBesselDeriv_eq_kaiserBesselProfile hδ ⟨hδ.le, le_rfl⟩, kaiserBesselProfile_self]

private lemma continuous_besselI_zero : Continuous (_root_.Real.besselI 0) := by
  simpa using continuous_besselI_natCast 0

/-- `kaiserBesselDeriv b δ` is integrable on `ℝ` for all `b, δ : ℝ`. -/
theorem integrable_kaiserBesselDeriv (b δ : ℝ) :
    MeasureTheory.Integrable (kaiserBesselDeriv b δ) := by
  let g : ℝ → ℝ := fun t ↦
    b / (δ * _root_.Real.sinh b) * _root_.Real.besselI 0 (b * _root_.Real.sqrt (1 - (2 * t / δ -
      1) ^ 2))
  have hg_cont : Continuous g :=
    continuous_const.mul (continuous_besselI_zero.comp (by fun_prop))
  have hind : kaiserBesselDeriv b δ = (Set.Icc 0 δ).indicator g := by
    ext t
    simp [kaiserBesselDeriv_def, g, Set.indicator_apply]
  rw [hind, integrable_indicator_iff measurableSet_Icc]
  exact hg_cont.integrableOn_Icc

/-- The Kaiser–Bessel cumulative blending function `∫ τ in 0..t, kaiserBesselDeriv b δ τ`. -/
def kaiserBesselBlend (b δ t : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..t, kaiserBesselDeriv b δ τ

/-- Unfolds `PaperLib.Real.kaiserBesselBlend` to the oriented interval integral from `0` to `t`. -/
theorem kaiserBesselBlend_def (b δ t : ℝ) :
    kaiserBesselBlend b δ t = ∫ τ in (0 : ℝ)..t, kaiserBesselDeriv b δ τ := by
  rfl

/-! ### Beta moments, normalization, and Fourier transform -/

private lemma integral_pow_even_mul_one_sub_sq_pow (k m : ℕ) :
    (∫ u in (-1 : ℝ)..1, u ^ (2 * k) * (1 - u ^ 2) ^ m) =
      (2 ^ (2 * m + 1) * (2 * k).factorial * m.factorial * (k + m).factorial : ℝ) /
        (k.factorial * (2 * k + 2 * m + 1).factorial : ℝ) := by
  have ha : 0 < (k : ℝ) + 1 / 2 := by positivity
  have hb : 0 < (m : ℝ) + 1 := by positivity
  have hsq_img : (fun u : ℝ ↦ u ^ 2) '' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 := by
    ext v
    simp only [mem_image, mem_Ioo]
    refine ⟨fun ⟨u, ⟨hu0, hu1⟩, huv⟩ ↦ huv ▸ ⟨by positivity, by nlinarith⟩, fun ⟨hv0, hv1⟩ ↦
      ⟨sqrt v, ⟨sqrt_pos.mpr hv0, ?_⟩, sq_sqrt hv0.le⟩⟩
    rw [← sqrt_one]
    exact sqrt_lt_sqrt hv0.le hv1
  have hsq_inj : InjOn (fun u : ℝ ↦ u ^ 2) (Ioo (0 : ℝ) 1) := fun u hu v hv huv ↦ by
    nlinarith [sq_nonneg (u - v), hu.1, hv.1]
  have hsub := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun u _ ↦ (hasDerivAt_pow 2 u).hasDerivWithinAt) hsq_inj
    (fun v : ℝ ↦ v ^ ((k : ℝ) + 1 / 2 - 1) * (1 - v) ^ ((m : ℝ) + 1 - 1))
  rw [hsq_img] at hsub
  have hcongr : ∫ u in Ioo (0 : ℝ) 1, |((2 : ℕ) : ℝ) * u ^ (2 - 1)| •
        ((u ^ 2) ^ ((k : ℝ) + 1 / 2 - 1) * (1 - u ^ 2) ^ ((m : ℝ) + 1 - 1)) =
      2 * ∫ u in (0 : ℝ)..1, u ^ (2 * k) * (1 - u ^ 2) ^ m := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hu0 : 0 < u := hu.1
    have hpow : u * (u ^ 2) ^ ((k : ℝ) - 1 / 2) = u ^ (2 * k) := by
      rw [← rpow_two, ← rpow_mul hu0.le]
      nth_rw 1 [← rpow_one u]
      rw [← rpow_add hu0, show 1 + 2 * ((k : ℝ) - 1 / 2) = ((2 * k : ℕ) : ℝ) by push_cast; ring,
        rpow_natCast]
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, smul_eq_mul,
      abs_of_pos (mul_pos two_pos hu0), show (k : ℝ) + 1 / 2 - 1 = (k : ℝ) - 1 / 2 by ring,
      add_sub_cancel_right, rpow_natCast]
    linear_combination 2 * (1 - u ^ 2) ^ m * hpow
  have hbeta : ∫ v in Ioo (0 : ℝ) 1, v ^ ((k : ℝ) + 1 / 2 - 1) * (1 - v) ^ ((m : ℝ) + 1 - 1) =
      ProbabilityTheory.beta ((k : ℝ) + 1 / 2) ((m : ℝ) + 1) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    exact TauCeti.integral_rpow_mul_one_sub_rpow ha hb
  rw [hbeta, hcongr] at hsub
  let g : ℝ → ℝ := fun u ↦ u ^ (2 * k) * (1 - u ^ 2) ^ m
  have hg_cont : Continuous g := by fun_prop
  have hsym : ∫ u in (-1 : ℝ)..0, g u = ∫ u in (0 : ℝ)..1, g u := by
    simpa [g, pow_mul, neg_sq] using
      (intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1) g).symm
  have hint : ∫ u in (-1 : ℝ)..1, g u =
      ProbabilityTheory.beta ((k : ℝ) + 1 / 2) ((m : ℝ) + 1) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (-1) 0) (hg_cont.intervalIntegrable 0 1), hsym, ← two_mul,
      ← hsub]
  change ∫ u in (-1 : ℝ)..1, g u = _
  rw [hint, ProbabilityTheory.beta, Gamma_nat_eq_factorial, Gamma_nat_add_half_eq_factorial k,
    show (k : ℝ) + 1 / 2 + ((m : ℝ) + 1) = ((k + m + 1 : ℕ) : ℝ) + 1 / 2 by push_cast; ring,
    Gamma_nat_add_half_eq_factorial (k + m + 1)]
  have hfac1 : (2 * (k + m + 1)).factorial =
      (2 * k + 2 * m + 1).factorial * (2 * (k + m + 1)) := by
    rw [show 2 * (k + m + 1) = (2 * k + 2 * m + 1) + 1 by omega, Nat.factorial_succ]
    ring
  have hfac2 : (k + m + 1).factorial = (k + m).factorial * (k + m + 1) := by
    rw [Nat.factorial_succ]
    ring
  have hfour1 : (4 : ℝ) ^ k = 2 ^ (2 * k) := by rw [pow_mul]; norm_num
  have hfour2 : (4 : ℝ) ^ (k + m + 1) = 2 ^ (2 * k) * 2 ^ (2 * m + 1) * 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul,
      show 2 * (k + m + 1) = 2 * k + (2 * m + 1) + 1 by omega, pow_add, pow_add, pow_one]
  rw [hfac1, hfac2, hfour1, hfour2]
  push_cast
  have hpi : sqrt π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
  have hk0 : (k.factorial : ℝ) ≠ 0 := by positivity
  have hkm0 : ((k + m).factorial : ℝ) ≠ 0 := by positivity
  have hkm1 : ((k : ℝ) + m + 1) ≠ 0 := by positivity
  have h2k : (2 : ℝ) ^ (2 * k) ≠ 0 := by positivity
  have h2m : (2 : ℝ) ^ (2 * m + 1) ≠ 0 := by positivity
  have hbig : ((2 * k + 2 * m + 1).factorial : ℝ) ≠ 0 := by positivity
  field_simp [hpi, hk0, hkm0, hkm1, h2k, h2m, hbig]

private lemma integral_pow_even_mul_besselI_zero_sqrt_one_sub_sq (b z : ℝ) (k : ℕ) :
    ((-1 : ℝ) ^ k * z ^ (2 * k) / ((2 * k).factorial : ℝ)) *
        (∫ u in (-1 : ℝ)..1, u ^ (2 * k) * _root_.Real.besselI 0 (b * _root_.Real.sqrt (1 -
          u ^ 2))) =
      2 * ∑' m : ℕ, ((k + m).factorial : ℝ) / (k.factorial * m.factorial : ℝ) *
        ((-z ^ 2) ^ k * (b ^ 2) ^ m / ((2 * (k + m) + 1).factorial : ℝ)) := by
  let c : ℕ → ℝ := fun m ↦ (b / 2) ^ (2 * m) / ((m.factorial : ℝ) ^ 2)
  have hc_abs : Summable fun m : ℕ ↦ (|b| / 2) ^ (2 * m) / ((m.factorial : ℝ) ^ 2) := by
    refine .of_norm_bounded (_root_.Real.summable_pow_div_factorial ((|b| / 2) ^ 2)) fun m ↦ ?_
    have hnonneg : 0 ≤ (|b| / 2) ^ (2 * m) / ((m.factorial : ℝ) ^ 2) := by positivity
    rw [_root_.Real.norm_of_nonneg hnonneg, pow_mul]
    have hm1 : (1 : ℝ) ≤ (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
    have hsq : (m.factorial : ℝ) ≤ (m.factorial : ℝ) ^ 2 := by nlinarith
    gcongr
  let G : ℕ → ℝ → ℝ := fun m u ↦ c m * (u ^ (2 * k) * (1 - u ^ 2) ^ m)
  let boundG : ℕ → ℝ → ℝ := fun m _ ↦ (|b| / 2) ^ (2 * m) / ((m.factorial : ℝ) ^ 2)
  have hG_meas (m : ℕ) : AEStronglyMeasurable (G m) (volume.restrict (Ioc (-1 : ℝ) 1)) :=
    (by fun_prop : Continuous (G m)).aestronglyMeasurable
  have hG_le (m : ℕ) : ∀ᵐ u ∂volume.restrict (Ioc (-1 : ℝ) 1), ‖G m u‖ ≤ boundG m u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hu_abs : |u| ≤ 1 := abs_le.mpr ⟨hu.1.le, hu.2⟩
    have h1u0 : 0 ≤ 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
    have hp1 : |u| ^ (2 * k) ≤ 1 := pow_le_one₀ (abs_nonneg u) hu_abs
    have hp2 : (1 - u ^ 2) ^ m ≤ 1 := pow_le_one₀ h1u0 (by nlinarith [sq_nonneg u])
    have hc_abs_eq : |c m| = (|b| / 2) ^ (2 * m) / ((m.factorial : ℝ) ^ 2) := by
      dsimp [c]
      rw [abs_div, abs_pow, abs_div, Nat.abs_ofNat, abs_pow, Nat.abs_cast]
    simp only [G, boundG, _root_.Real.norm_eq_abs, abs_mul, hc_abs_eq, abs_pow, abs_of_nonneg h1u0]
    calc (|b| / 2) ^ (2 * m) / ((m.factorial : ℝ) ^ 2) * (|u| ^ (2 * k) * (1 - u ^ 2) ^ m)
        ≤ (|b| / 2) ^ (2 * m) / ((m.factorial : ℝ) ^ 2) * (1 * 1) := by gcongr
      _ = (|b| / 2) ^ (2 * m) / ((m.factorial : ℝ) ^ 2) := by ring
  have hlimG : ∀ᵐ u ∂volume.restrict (Ioc (-1 : ℝ) 1),
      HasSum (fun m ↦ G m u) (u ^ (2 * k) * _root_.Real.besselI 0 (b * _root_.Real.sqrt (1 -
        u ^ 2))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have h1u0 : 0 ≤ 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
    have hsI := (hasSum_besselI_natCast 0 (b * _root_.Real.sqrt (1 - u ^ 2))).mul_left (u ^ (2 * k))
    simp only [Nat.cast_zero, add_zero] at hsI
    refine hsI.congr_fun fun m ↦ ?_
    dsimp [G, c]
    have hpow1 : ((b * _root_.Real.sqrt (1 - u ^ 2) / 2) ^ 2) ^ m =
        (b / 2) ^ (2 * m) * (1 - u ^ 2) ^ m := by
      have hbase : (b * _root_.Real.sqrt (1 - u ^ 2) / 2) ^ 2 = (b / 2) ^ 2 * (1 - u ^ 2) := by
        rw [div_pow, mul_pow, sq_sqrt h1u0, div_pow]
        ring
      rw [hbase, mul_pow, ← pow_mul]
    rw [pow_mul (b * _root_.Real.sqrt (1 - u ^ 2) / 2) 2 m, hpow1, sq (m.factorial : ℝ)]
    ring
  have hboundG_int : Integrable (fun u ↦ ∑' m, boundG m u) (volume.restrict (Ioc (-1 : ℝ) 1)) :=
    integrable_const (∑' m : ℕ, (|b| / 2) ^ (2 * m) / ((m.factorial : ℝ) ^ 2))
  have hdom2 := (hasSum_integral_of_dominated_convergence boundG hG_meas hG_le
    (Eventually.of_forall fun _ ↦ hc_abs) hboundG_int hlimG).mul_left
    ((-1 : ℝ) ^ k * z ^ (2 * k) / ((2 * k).factorial : ℝ))
  rw [← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hdom2
  rw [← hdom2.tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  rw [← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    show (∫ u in (-1 : ℝ)..1, G m u) = c m * ∫ u in (-1 : ℝ)..1, u ^ (2 * k) * (1 - u ^ 2) ^ m from
      intervalIntegral.integral_const_mul _ _,
    integral_pow_even_mul_one_sub_sq_pow k m]
  dsimp [c]
  have hneg_z : (-1 : ℝ) ^ k * z ^ (2 * k) = (-z ^ 2) ^ k := by rw [pow_mul, ← mul_pow]; ring
  have hb_pow : (b / 2) ^ (2 * m) * 2 ^ (2 * m + 1) = 2 * (b ^ 2) ^ m := by
    rw [div_pow, pow_succ, ← mul_assoc, pow_mul b 2 m]
    have h2m : (2 : ℝ) ^ (2 * m) ≠ 0 := by positivity
    field_simp [h2m]
  rw [hneg_z, show 2 * k + 2 * m + 1 = 2 * (k + m) + 1 by omega]
  have h2kf : ((2 * k).factorial : ℝ) ≠ 0 := by positivity
  have hmf : (m.factorial : ℝ) ≠ 0 := by positivity
  have hkf : (k.factorial : ℝ) ≠ 0 := by positivity
  have hbig : ((2 * (k + m) + 1).factorial : ℝ) ≠ 0 := by positivity
  calc (-z ^ 2) ^ k / ((2 * k).factorial : ℝ) *
        ((b / 2) ^ (2 * m) / ((m.factorial : ℝ) ^ 2) *
          ((2 ^ (2 * m + 1) * (2 * k).factorial * m.factorial * (k + m).factorial : ℝ) /
            (k.factorial * (2 * (k + m) + 1).factorial : ℝ)))
      = (((b / 2) ^ (2 * m) * 2 ^ (2 * m + 1)) * (k + m).factorial * (-z ^ 2) ^ k) /
        (k.factorial * m.factorial * (2 * (k + m) + 1).factorial : ℝ) := by
          field_simp [h2kf, hmf, hkf, hbig]
    _ = 2 * (((k + m).factorial : ℝ) / (k.factorial * m.factorial : ℝ) *
          ((-z ^ 2) ^ k * (b ^ 2) ^ m / ((2 * (k + m) + 1).factorial : ℝ))) := by
          rw [hb_pow]; field_simp [hmf, hkf, hbig]

private lemma integral_besselI_zero_sqrt_one_sub_sq_cos (b z : ℝ) :
    (∫ u in (-1 : ℝ)..1, _root_.Real.besselI 0 (b * _root_.Real.sqrt (1 -
      u ^ 2)) * _root_.Real.cos (z * u)) =
      2 * sincSq (z ^ 2 - b ^ 2) := by
  let a : ℕ → ℝ := fun k ↦ (-1 : ℝ) ^ k * z ^ (2 * k) / ((2 * k).factorial : ℝ)
  have ha_abs : Summable fun k : ℕ ↦ |z| ^ (2 * k) / ((2 * k).factorial : ℝ) :=
    (_root_.Real.summable_pow_div_factorial |z|).comp_injective (mul_right_injective₀ two_ne_zero)
  let F : ℕ → ℝ → ℝ :=
    fun k u ↦ a k * (u ^ (2 * k) * _root_.Real.besselI 0 (b * _root_.Real.sqrt (1 - u ^ 2)))
  let B : ℝ := _root_.Real.exp |b|
  let bound : ℕ → ℝ → ℝ := fun k _ ↦ B * (|z| ^ (2 * k) / ((2 * k).factorial : ℝ))
  have hF_meas (k : ℕ) : AEStronglyMeasurable (F k) (volume.restrict (Ioc (-1 : ℝ) 1)) :=
    (continuous_const.mul ((by fun_prop : Continuous fun u : ℝ ↦ u ^ (2 * k)).mul
      (continuous_besselI_zero.comp (by fun_prop)))).aestronglyMeasurable
  have hF_le (k : ℕ) : ∀ᵐ u ∂volume.restrict (Ioc (-1 : ℝ) 1), ‖F k u‖ ≤ bound k u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hsqrt_le : _root_.Real.sqrt (1 - u ^ 2) ≤ 1 :=
      _root_.Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg u])
    have hbI_le : |_root_.Real.besselI 0 (b * _root_.Real.sqrt (1 - u ^ 2))| ≤ B := by
      refine (abs_besselI_zero_le_exp_abs _).trans (_root_.Real.exp_le_exp.mpr ?_)
      rw [abs_mul, abs_of_nonneg (_root_.Real.sqrt_nonneg _)]
      exact mul_le_of_le_one_right (abs_nonneg b) hsqrt_le
    have hu_pow : |u| ^ (2 * k) ≤ 1 := pow_le_one₀ (abs_nonneg u) (abs_le.mpr ⟨hu.1.le, hu.2⟩)
    simp only [F, a, bound, _root_.Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_neg, abs_one,
      one_pow, one_mul, Nat.abs_cast]
    calc |z| ^ (2 * k) / ((2 * k).factorial : ℝ) *
          (|u| ^ (2 * k) * |_root_.Real.besselI 0 (b * _root_.Real.sqrt (1 - u ^ 2))|)
        ≤ |z| ^ (2 * k) / ((2 * k).factorial : ℝ) * (1 * B) := by gcongr
      _ = B * (|z| ^ (2 * k) / ((2 * k).factorial : ℝ)) := by ring
  have hbound_int : Integrable (fun u ↦ ∑' k, bound k u) (volume.restrict (Ioc (-1 : ℝ) 1)) :=
    integrable_const (∑' k : ℕ, B * (|z| ^ (2 * k) / ((2 * k).factorial : ℝ)))
  have hlim : ∀ᵐ u ∂volume.restrict (Ioc (-1 : ℝ) 1),
      HasSum (fun k ↦ F k u) (_root_.Real.besselI 0 (b * _root_.Real.sqrt (1 -
        u ^ 2)) * _root_.Real.cos (z * u)) :=
    Eventually.of_forall fun u ↦ by
      refine ((_root_.Real.hasSum_cos (z * u)).mul_left
        (_root_.Real.besselI 0 (b * _root_.Real.sqrt (1 - u ^ 2)))).congr_fun fun k ↦ ?_
      dsimp [F, a]; rw [mul_pow]; ring
  have hdom1 := hasSum_integral_of_dominated_convergence bound hF_meas hF_le
    (Eventually.of_forall fun _ ↦ ha_abs.mul_left B) hbound_int hlim
  rw [← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hdom1
  let H : ℕ × ℕ → ℝ := fun p ↦
    2 * (((p.1 + p.2).factorial : ℝ) / (p.1.factorial * p.2.factorial : ℝ) *
      ((-z ^ 2) ^ p.1 * (b ^ 2) ^ p.2 / ((2 * (p.1 + p.2) + 1).factorial : ℝ)))
  have hH_summable : Summable H := by
    let u : ℕ → ℝ := fun k ↦ (z ^ 2) ^ k / (k.factorial : ℝ)
    let v : ℕ → ℝ := fun m ↦ (b ^ 2) ^ m / (m.factorial : ℝ)
    have huv : Summable fun p : ℕ × ℕ ↦ 2 * (u p.1 * v p.2) :=
      (Summable.mul_of_nonneg (_root_.Real.summable_pow_div_factorial _)
        (_root_.Real.summable_pow_div_factorial _) (fun _ ↦ by positivity)
        (fun _ ↦ by positivity)).mul_left 2
    refine .of_norm_bounded huv fun p ↦ ?_
    have hle_fac : ((p.1 + p.2).factorial : ℝ) ≤ ((2 * (p.1 + p.2) + 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega)
    have hquot_le : ((p.1 + p.2).factorial : ℝ) / ((2 * (p.1 + p.2) + 1).factorial : ℝ) ≤ 1 :=
      div_le_one_of_le₀ hle_fac (by positivity)
    have habs_z : |(-z ^ 2) ^ p.1| = (z ^ 2) ^ p.1 := by
      rw [abs_pow, abs_neg, abs_of_nonneg (sq_nonneg z)]
    have habs_b : |(b ^ 2) ^ p.2| = (b ^ 2) ^ p.2 := abs_of_nonneg (pow_nonneg (sq_nonneg b) _)
    simp only [H, u, v, _root_.Real.norm_eq_abs, abs_mul, Nat.abs_ofNat, abs_div, Nat.abs_cast,
      habs_z,
      habs_b]
    calc 2 * (((p.1 + p.2).factorial : ℝ) / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ)) *
          ((z ^ 2) ^ p.1 * (b ^ 2) ^ p.2 / ((2 * (p.1 + p.2) + 1).factorial : ℝ)))
        = 2 * (((z ^ 2) ^ p.1 / (p.1.factorial : ℝ)) * ((b ^ 2) ^ p.2 / (p.2.factorial : ℝ))) *
            (((p.1 + p.2).factorial : ℝ) / ((2 * (p.1 + p.2) + 1).factorial : ℝ)) := by ring
      _ ≤ 2 * (((z ^ 2) ^ p.1 / (p.1.factorial : ℝ)) * ((b ^ 2) ^ p.2 / (p.2.factorial : ℝ))) *
            1 := mul_le_mul_of_nonneg_left hquot_le (by positivity)
      _ = 2 * (((z ^ 2) ^ p.1 / (p.1.factorial : ℝ)) * ((b ^ 2) ^ p.2 / (p.2.factorial : ℝ))) :=
            mul_one _
  rw [← hdom1.tsum_eq]
  have hiter : (∑' k : ℕ, ∫ u in Ioc (-1 : ℝ) 1, F k u) = ∑' p : ℕ × ℕ, H p := by
    rw [hH_summable.tsum_prod' fun k ↦ hH_summable.prod_factor k]
    refine tsum_congr fun k ↦ ?_
    rw [← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      show ∫ u in (-1 : ℝ)..1, F k u =
        a k * ∫ u in (-1 : ℝ)..1, u ^ (2 * k) * _root_.Real.besselI 0 (b * _root_.Real.sqrt (1 -
          u ^ 2)) from
          intervalIntegral.integral_const_mul _ _,
      integral_pow_even_mul_besselI_zero_sqrt_one_sub_sq b z k, ← tsum_mul_left]
  rw [hiter, ← Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq H]
  have hsig : Summable fun x : Σ n : ℕ, Finset.antidiagonal n ↦
      H (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd x) :=
    Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.summable_iff.mpr hH_summable
  rw [hsig.tsum_sigma' fun _ ↦ (hasSum_fintype _).summable, sincSq_def, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [tsum_fintype]
  change (∑ b : Finset.antidiagonal n, H b.val) = _
  rw [Finset.sum_coe_sort (Finset.antidiagonal n)]
  have hsum_eq : (∑ p ∈ Finset.antidiagonal n, H p) =
      2 / ((2 * n + 1).factorial : ℝ) *
        ∑ p ∈ Finset.antidiagonal n, (n.choose p.1 : ℝ) * ((-z ^ 2) ^ p.1 * (b ^ 2) ^ p.2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hpn : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
    have hchoose : (n.choose p.1 : ℝ) =
        (n.factorial : ℝ) / (p.1.factorial * p.2.factorial : ℝ) := by
      have hc := Nat.choose_mul_factorial_mul_factorial (Nat.le.intro hpn)
      rw [show n - p.1 = p.2 by omega] at hc
      have hcast : (n.choose p.1 : ℝ) * (p.1.factorial : ℝ) * (p.2.factorial : ℝ) =
          (n.factorial : ℝ) := by exact_mod_cast hc
      have hp1 : (p.1.factorial : ℝ) ≠ 0 := by positivity
      have hp2 : (p.2.factorial : ℝ) ≠ 0 := by positivity
      field_simp [hp1, hp2]; linarith
    dsimp [H]; rw [hpn, hchoose]; ring
  have hbinom : (∑ p ∈ Finset.antidiagonal n,
        (n.choose p.1 : ℝ) * ((-z ^ 2) ^ p.1 * (b ^ 2) ^ p.2)) = (-z ^ 2 + b ^ 2) ^ n := by
    simpa [nsmul_eq_mul] using ((Commute.all (-z ^ 2) (b ^ 2)).add_pow' n).symm
  rw [hsum_eq, hbinom, show (-z ^ 2 + b ^ 2) ^ n = (-1 : ℝ) ^ n * (z ^ 2 - b ^ 2) ^ n by
    rw [show -z ^ 2 + b ^ 2 = (-1 : ℝ) * (z ^ 2 - b ^ 2) by ring, mul_pow]]
  ring

/-- Symmetric Fourier integral of `I_0(b * √(1 - u ^ 2))` on `[-1, 1]`:
`∫_{-1}^1 I_0(b * √(1 - u ^ 2)) * exp(i z u) du = 2 * sincSq (z ^ 2 - b ^ 2)`. -/
theorem integral_besselI_zero_sqrt_one_sub_sq_cexp (b z : ℝ) :
    (∫ u in (-1 : ℝ)..1,
      (_root_.Real.besselI 0 (b * _root_.Real.sqrt (1 -
        u ^ 2)) : ℂ) * Complex.exp (Complex.I * z * u)) =
      2 * (sincSq (z ^ 2 - b ^ 2) : ℂ) := by
  let fR : ℝ → ℝ :=
    fun u ↦ _root_.Real.besselI 0 (b * _root_.Real.sqrt (1 - u ^ 2)) * _root_.Real.cos (z * u)
  let fI : ℝ → ℝ :=
    fun u ↦ _root_.Real.besselI 0 (b * _root_.Real.sqrt (1 - u ^ 2)) * _root_.Real.sin (z * u)
  have hfR_cont : Continuous fR :=
    (continuous_besselI_zero.comp (by fun_prop)).mul (by fun_prop)
  have hfI_cont : Continuous fI :=
    (continuous_besselI_zero.comp (by fun_prop)).mul (by fun_prop)
  have hexp : ∀ u : ℝ,
      (_root_.Real.besselI 0 (b * _root_.Real.sqrt (1 -
        u ^ 2)) : ℂ) * Complex.exp (Complex.I * z * u) =
        (fR u : ℂ) + Complex.I * (fI u : ℂ) := fun u ↦ by
    have harg : Complex.I * (z : ℂ) * (u : ℂ) = ((z * u : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    dsimp [fR, fI]
    push_cast
    ring
  have hodd : ∫ u in (-1 : ℝ)..1, fI u = 0 := by
    have hIL : IntervalIntegrable fI volume (-1) 0 := hfI_cont.intervalIntegrable (-1) 0
    have hIR : IntervalIntegrable fI volume 0 1 := hfI_cont.intervalIntegrable 0 1
    have hneg : ∫ u in (-1 : ℝ)..0, fI u = -(∫ u in (0 : ℝ)..1, fI u) := by
      have h := (intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1) fI).symm
      rw [neg_zero] at h
      rw [h, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      dsimp [fI]
      rw [neg_sq, mul_neg, _root_.Real.sin_neg, mul_neg]
    rw [← intervalIntegral.integral_add_adjacent_intervals hIL hIR, hneg, neg_add_cancel]
  simp_rw [hexp]
  have hInt1 : IntervalIntegrable (fun u : ℝ ↦ (fR u : ℂ)) volume (-1) 1 :=
    (Complex.continuous_ofReal.comp hfR_cont).intervalIntegrable (-1) 1
  have hInt2 : IntervalIntegrable (fun u : ℝ ↦ Complex.I * (fI u : ℂ)) volume (-1) 1 :=
    (continuous_const.mul (Complex.continuous_ofReal.comp hfI_cont)).intervalIntegrable (-1) 1
  rw [intervalIntegral.integral_add hInt1 hInt2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_ofReal, hodd, Complex.ofReal_zero, mul_zero, add_zero,
    integral_besselI_zero_sqrt_one_sub_sq_cos, Complex.ofReal_mul, Complex.ofReal_ofNat]

/-- Exact semicircular integral `∫_{-1}^1 I_0(b * √(1 - u ^ 2)) du = 2 * sinh b / b` for `b ≠ 0`. -/
theorem integral_besselI_zero_sqrt_one_sub_sq {b : ℝ} (hb : b ≠ 0) :
    (∫ u in (-1 : ℝ)..1, _root_.Real.besselI 0 (b * _root_.Real.sqrt (1 - u ^ 2))) =
      2 * _root_.Real.sinh b / b := by
  have h := integral_besselI_zero_sqrt_one_sub_sq_cos b 0
  simp only [zero_mul, _root_.Real.cos_zero, mul_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_sub, sincSq_neg_sq hb] at h
  rw [h, mul_div_assoc]

/-- Exact `L¹` normalization `∫ u : ℝ, kaiserBesselBump b u = 1` for `0 < b`. -/
theorem integral_kaiserBesselBump {b : ℝ} (hb : 0 < b) :
    (∫ u : ℝ, kaiserBesselBump b u) = 1 := by
  have hsupp : ∀ u : ℝ, u ∉ Set.Icc (-1 : ℝ) 1 → kaiserBesselBump b u = 0 := fun u hu ↦ by
    have habs : ¬ |u| ≤ 1 := by rwa [abs_le]
    exact kaiserBesselBump_of_one_lt_abs (not_le.mp habs)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hcongr : ∫ u in (-1 : ℝ)..1, kaiserBesselBump b u =
      b / (2 * _root_.Real.sinh b) * ∫ u in (-1 : ℝ)..1,
        _root_.Real.besselI 0 (b * _root_.Real.sqrt (1 - u ^ 2)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hu
    rw [kaiserBesselBump_def, ite_eq_left_iff.mpr fun h ↦ absurd (abs_le.mpr hu) h]
  have hsinh : _root_.Real.sinh b ≠ 0 := (_root_.Real.sinh_pos_iff.mpr hb).ne'
  rw [hcongr, integral_besselI_zero_sqrt_one_sub_sq hb.ne']
  field_simp [hb.ne', hsinh]

/-- Exact interval integral `∫ τ in 0..δ, kaiserBesselDeriv b δ τ = 1` for `0 < b` and `0 < δ`. -/
theorem intervalIntegral_kaiserBesselDeriv {b δ : ℝ} (hb : 0 < b) (hδ : 0 < δ) :
    (∫ τ in (0 : ℝ)..δ, kaiserBesselDeriv b δ τ) = 1 := by
  have hcongr : ∫ τ in (0 : ℝ)..δ, kaiserBesselDeriv b δ τ =
      b / (δ * _root_.Real.sinh b) *
        ∫ τ in (0 : ℝ)..δ, _root_.Real.besselI 0 (b * _root_.Real.sqrt (1 - (2 * τ / δ -
          1) ^ 2)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le hδ.le] at hτ
    rw [kaiserBesselDeriv_def, ite_eq_left_iff.mpr fun h ↦ absurd hτ h]
  have hsub : ∫ τ in (0 : ℝ)..δ, _root_.Real.besselI 0 (b * _root_.Real.sqrt (1 - (2 * τ / δ -
    1) ^ 2)) =
      (δ / 2) * ∫ u in (-1 : ℝ)..1, _root_.Real.besselI 0 (b * _root_.Real.sqrt (1 - u ^ 2)) := by
    have hc : (2 / δ : ℝ) ≠ 0 := div_ne_zero two_ne_zero hδ.ne'
    have hcomp := intervalIntegral.integral_comp_mul_sub
      (fun u : ℝ ↦ _root_.Real.besselI 0 (b * _root_.Real.sqrt (1 - u ^ 2))) hc 1 (a :=
        (0 : ℝ)) (b := δ)
    have h0 : 2 / δ * 0 - 1 = -1 := by ring
    have h1 : 2 / δ * δ - 1 = 1 := by field_simp [hδ.ne']; ring
    have hinv : (2 / δ)⁻¹ = δ / 2 := by field_simp [hδ.ne']
    rw [h0, h1, smul_eq_mul, hinv] at hcomp
    refine (intervalIntegral.integral_congr fun τ _ ↦ ?_).trans hcomp
    have harg : 2 * τ / δ - 1 = 2 / δ * τ - 1 := by ring
    rw [harg]
  have hsinh : _root_.Real.sinh b ≠ 0 := (_root_.Real.sinh_pos_iff.mpr hb).ne'
  rw [hcongr, hsub, integral_besselI_zero_sqrt_one_sub_sq hb.ne']
  field_simp [hb.ne', hδ.ne', hsinh]

/-- Exact full-line normalization `∫ τ : ℝ, kaiserBesselDeriv b δ τ = 1` for `0 < b` and `0 < δ`. -/
theorem integral_kaiserBesselDeriv {b δ : ℝ} (hb : 0 < b) (hδ : 0 < δ) :
    (∫ τ : ℝ, kaiserBesselDeriv b δ τ) = 1 := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun τ hτ ↦ kaiserBesselDeriv_of_notMem_Icc hτ),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hδ.le]
  exact intervalIntegral_kaiserBesselDeriv hb hδ

/-- `kaiserBesselBlend b δ` is globally continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_kaiserBesselBlend (b δ : ℝ) : Continuous (kaiserBesselBlend b δ) :=
  (integrable_kaiserBesselDeriv b δ).continuous_primitive 0

/-- `kaiserBesselBlend b δ` is monotone nondecreasing on `ℝ` for `0 < b` and `0 < δ`. -/
theorem monotone_kaiserBesselBlend {b δ : ℝ} (hb : 0 < b) (hδ : 0 < δ) :
    Monotone (kaiserBesselBlend b δ) := by
  intro x y hxy
  have hint := integrable_kaiserBesselDeriv b δ
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (hint.intervalIntegrable (a := 0) (b := x)) (hint.intervalIntegrable (a := x) (b := y))
  have hnonneg : 0 ≤ ∫ τ in x..y, kaiserBesselDeriv b δ τ :=
    intervalIntegral.integral_nonneg_of_forall hxy (kaiserBesselDeriv_nonneg hb hδ)
  rw [kaiserBesselBlend_def, kaiserBesselBlend_def, ← hadj]
  linarith

/-- For `0 ≤ δ` and `t ≤ 0`, `kaiserBesselBlend b δ t = 0`. -/
theorem kaiserBesselBlend_of_nonpos {b δ t : ℝ} (hδ : 0 ≤ δ) (ht : t ≤ 0) :
    kaiserBesselBlend b δ t = 0 := by
  rw [kaiserBesselBlend_def, intervalIntegral.integral_symm, neg_eq_zero,
    intervalIntegral.integral_of_le ht, integral_Ioc_eq_integral_Ioo]
  rcases hδ.eq_or_lt with rfl | hδ_pos
  · exact setIntegral_eq_zero_of_forall_eq_zero fun τ hτ ↦
      kaiserBesselDeriv_of_notMem_Icc fun hmem ↦ hτ.2.ne (le_antisymm hmem.2 hmem.1)
  · refine setIntegral_eq_zero_of_forall_eq_zero fun τ hτ ↦ ?_
    rw [← kaiserBesselDeriv_sub_self hδ_pos]
    exact kaiserBesselDeriv_of_notMem_Icc fun hmem ↦ by linarith [hτ.2, hmem.2]

/-- For `0 < b`, `0 < δ`, and `δ ≤ t`, `kaiserBesselBlend b δ t = 1`. -/
theorem kaiserBesselBlend_of_ge {b δ t : ℝ} (hb : 0 < b) (hδ : 0 < δ) (ht : δ ≤ t) :
    kaiserBesselBlend b δ t = 1 := by
  have hint := integrable_kaiserBesselDeriv b δ
  rw [kaiserBesselBlend_def,
    ← intervalIntegral.integral_add_adjacent_intervals (b := δ) hint.intervalIntegrable
      hint.intervalIntegrable,
    intervalIntegral_kaiserBesselDeriv hb hδ, intervalIntegral.integral_of_le ht]
  have hzero : ∫ τ in Ioc δ t, kaiserBesselDeriv b δ τ = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun τ hτ ↦
      kaiserBesselDeriv_of_notMem_Icc fun hmem ↦ by linarith [hτ.1, hmem.2]
  rw [hzero, add_zero]

/-- Nonnegativity `0 ≤ kaiserBesselBlend b δ t` for `0 < b` and `0 < δ`. -/
theorem kaiserBesselBlend_nonneg {b δ : ℝ} (hb : 0 < b) (hδ : 0 < δ) (t : ℝ) :
    0 ≤ kaiserBesselBlend b δ t := by
  rcases le_total t 0 with ht | ht
  · rw [kaiserBesselBlend_of_nonpos hδ.le ht]
  · calc (0 : ℝ) = kaiserBesselBlend b δ 0 := (kaiserBesselBlend_of_nonpos hδ.le le_rfl).symm
      _ ≤ kaiserBesselBlend b δ t := monotone_kaiserBesselBlend hb hδ ht

/-- Upper bound `kaiserBesselBlend b δ t ≤ 1` for `0 < b` and `0 < δ`. -/
theorem kaiserBesselBlend_le_one {b δ : ℝ} (hb : 0 < b) (hδ : 0 < δ) (t : ℝ) :
    kaiserBesselBlend b δ t ≤ 1 := by
  rcases le_total δ t with ht | ht
  · rw [kaiserBesselBlend_of_ge hb hδ ht]
  · calc kaiserBesselBlend b δ t ≤ kaiserBesselBlend b δ δ := monotone_kaiserBesselBlend hb hδ ht
      _ = 1 := kaiserBesselBlend_of_ge hb hδ le_rfl

/-- Reflection identity `kaiserBesselBlend b δ (δ - t) = 1 - kaiserBesselBlend b δ t`
for `0 < b` and `0 < δ`. -/
theorem kaiserBesselBlend_sub_self {b δ : ℝ} (hb : 0 < b) (hδ : 0 < δ) (t : ℝ) :
    kaiserBesselBlend b δ (δ - t) = 1 - kaiserBesselBlend b δ t := by
  have hint := integrable_kaiserBesselDeriv b δ
  have hcomp : ∫ τ in (0 : ℝ)..(δ - t), kaiserBesselDeriv b δ τ =
      ∫ s in t..δ, kaiserBesselDeriv b δ s := by
    have h1 := (intervalIntegral.integral_comp_sub_left (kaiserBesselDeriv b δ) δ
      (a := t) (b := δ)).symm
    rw [sub_self] at h1
    refine h1.trans (intervalIntegral.integral_congr fun s _ ↦ ?_)
    exact kaiserBesselDeriv_sub_self hδ s
  rw [kaiserBesselBlend_def, hcomp, eq_sub_iff_add_eq, kaiserBesselBlend_def, add_comm,
    intervalIntegral.integral_add_adjacent_intervals hint.intervalIntegrable
      hint.intervalIntegrable,
    intervalIntegral_kaiserBesselDeriv hb hδ]

/-- On the open interval `Set.Ioo 0 δ` (`0 < δ`), `kaiserBesselBlend b δ` has derivative
`kaiserBesselProfile b δ t` at `t`. -/
theorem hasDerivAt_kaiserBesselBlend_of_mem_Ioo {b δ t : ℝ} (hδ : 0 < δ) (ht : t ∈ Set.Ioo 0 δ) :
    HasDerivAt (kaiserBesselBlend b δ) (kaiserBesselProfile b δ t) t := by
  have hev : kaiserBesselDeriv b δ =ᶠ[𝓝 t] kaiserBesselProfile b δ := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact kaiserBesselDeriv_eq_kaiserBesselProfile hδ (Ioo_subset_Icc_self hs)
  have hcont_at : ContinuousAt (kaiserBesselDeriv b δ) t :=
    ((contDiff_kaiserBesselProfile b δ).continuous.continuousAt).congr hev.symm
  have hmeas_at : StronglyMeasurableAtFilter (kaiserBesselDeriv b δ) (𝓝 t) :=
    ⟨Set.Ioo 0 δ, isOpen_Ioo.mem_nhds ht,
      ((contDiff_kaiserBesselProfile b δ).continuous.aestronglyMeasurable).congr
        (Eventually.mono (ae_restrict_mem measurableSet_Ioo) fun s hs ↦
          (kaiserBesselDeriv_eq_kaiserBesselProfile hδ (Ioo_subset_Icc_self hs)).symm)⟩
  have hd := intervalIntegral.integral_hasDerivAt_right (a := (0 : ℝ)) (b := t)
    ((integrable_kaiserBesselDeriv b δ).intervalIntegrable (a := 0) (b := t)) hmeas_at hcont_at
  rwa [kaiserBesselDeriv_eq_kaiserBesselProfile hδ (Ioo_subset_Icc_self ht)] at hd

/-- On the open interval `Set.Ioo 0 δ` (`0 < δ`), `deriv (kaiserBesselBlend b δ)` has derivative
`deriv (kaiserBesselProfile b δ) t` at `t`. -/
theorem hasDerivAt_deriv_kaiserBesselBlend_of_mem_Ioo {b δ t : ℝ} (hδ : 0 < δ)
    (ht : t ∈ Set.Ioo 0 δ) :
    HasDerivAt (deriv (kaiserBesselBlend b δ)) (deriv (kaiserBesselProfile b δ) t) t := by
  have hev : deriv (kaiserBesselBlend b δ) =ᶠ[𝓝 t] kaiserBesselProfile b δ := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact (hasDerivAt_kaiserBesselBlend_of_mem_Ioo hδ hs).deriv
  exact ((contDiff_kaiserBesselProfile b δ).differentiable (by simp)
    t).hasDerivAt.congr_of_eventuallyEq hev

/-- On the open interval `Set.Ioo 0 δ` (`0 < δ`), the second derivative
`deriv (deriv (kaiserBesselBlend b δ)) t` equals `deriv (kaiserBesselProfile b δ) t`. -/
theorem deriv_deriv_kaiserBesselBlend_of_mem_Ioo {b δ t : ℝ} (hδ : 0 < δ)
    (ht : t ∈ Set.Ioo 0 δ) :
    deriv (deriv (kaiserBesselBlend b δ)) t = deriv (kaiserBesselProfile b δ) t :=
  (hasDerivAt_deriv_kaiserBesselBlend_of_mem_Ioo hδ ht).deriv

/-- On `Set.Ioo 0 δ` (`0 < δ`), `kaiserBesselBlend b δ` is real-analytic
(`ContDiffOn ℝ ⊤`, hence `C^∞`). -/
theorem contDiffOn_kaiserBesselBlend_Ioo {b δ : ℝ} (hδ : 0 < δ) :
    ContDiffOn ℝ ⊤ (kaiserBesselBlend b δ) (Set.Ioo 0 δ) := by
  let G : ℝ → ℝ := fun t ↦ kaiserBesselBlend b δ (δ / 2) +
    (t - δ / 2) * ∫ u in (0 : ℝ)..1, kaiserBesselProfile b δ (δ / 2 + (t - δ / 2) * u)
  have heq : ∀ t ∈ Set.Ioo 0 δ, kaiserBesselBlend b δ t = G t := by
    intro t ht
    dsimp only [G]
    have hint := integrable_kaiserBesselDeriv b δ
    have hsplit : kaiserBesselBlend b δ t =
        kaiserBesselBlend b δ (δ / 2) + ∫ τ in (δ / 2)..t, kaiserBesselProfile b δ τ := by
      rw [kaiserBesselBlend_def,
        ← intervalIntegral.integral_add_adjacent_intervals
          (hint.intervalIntegrable (a := 0) (b := δ / 2))
          (hint.intervalIntegrable (a := δ / 2) (b := t)),
        kaiserBesselBlend_def]
      congr 1
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      refine kaiserBesselDeriv_eq_kaiserBesselProfile hδ ?_
      exact uIcc_subset_Icc ⟨by linarith, by linarith⟩ ⟨ht.1.le, ht.2.le⟩ hτ
    have hc := intervalIntegral.smul_integral_comp_mul_left
      (kaiserBesselProfile b δ ∘ (δ / 2 + ·)) (t - δ / 2) (a := (0 : ℝ)) (b := 1)
    simp only [Function.comp_apply, smul_eq_mul, mul_zero, mul_one] at hc
    rw [hsplit, hc, intervalIntegral.integral_comp_add_left, add_zero, add_sub_cancel]
  refine (AnalyticOnNhd.contDiffOn ?_ isOpen_Ioo.uniqueDiffOn).congr heq
  intro t₀ _
  let clamp : ℝ → ℂ := fun u ↦ (max 0 (min 1 u) : ℝ)
  have hclamp_cont : Continuous clamp :=
    Complex.continuous_ofReal.comp (continuous_const.max (continuous_const.min continuous_id))
  have hclamp_mem : ∀ u : ℝ, clamp u ∈ Complex.ofReal '' Icc (0 : ℝ) 1 := fun u ↦
    ⟨max 0 (min 1 u), ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, rfl⟩
  let fC : ℂ × ℂ → ℂ := fun p ↦
    Complex.regularizedHGFun 0 {((1 : ℝ) : ℂ)}
      ((b : ℂ) ^ 2 * ((δ / 2 : ℂ) + (p.1 - (δ / 2 : ℂ)) * p.2) *
        ((δ : ℂ) - ((δ / 2 : ℂ) + (p.1 - (δ / 2 : ℂ)) * p.2)) * ((δ : ℂ) ^ 2)⁻¹)
  let F : ℂ → ℂ := fun z ↦ ∫ u in Ioc (0 : ℝ) 1, (1 : ℂ) • fC (z, clamp u)
  have hF_an : AnalyticAt ℂ F (Complex.ofRealCLM t₀) := by
    refine TauCeti.analyticAt_integral_smul (isCompact_Icc.image Complex.continuous_ofReal)
      hclamp_cont hclamp_mem (fun y _ ↦ ?_) (integrable_const (1 : ℂ))
    have hlin : AnalyticAt ℂ (fun p : ℂ × ℂ ↦ (δ / 2 : ℂ) + (p.1 - (δ / 2 : ℂ)) * p.2)
        (Complex.ofRealCLM t₀, y) :=
      analyticAt_const.add ((analyticAt_fst.sub analyticAt_const).mul analyticAt_snd)
    have hquad : AnalyticAt ℂ (fun p : ℂ × ℂ ↦
        (b : ℂ) ^ 2 * ((δ / 2 : ℂ) + (p.1 - (δ / 2 : ℂ)) * p.2) *
          ((δ : ℂ) - ((δ / 2 : ℂ) + (p.1 - (δ / 2 : ℂ)) * p.2)) * ((δ : ℂ) ^ 2)⁻¹)
        (Complex.ofRealCLM t₀, y) :=
      ((analyticAt_const.mul hlin).mul (analyticAt_const.sub hlin)).mul analyticAt_const
    exact (Complex.analyticAt_regularizedHGFun_zero _).comp hquad
  have hint_eq :
      (fun t : ℝ ↦ ∫ u in (0 : ℝ)..1, kaiserBesselProfile b δ (δ / 2 + (t - δ / 2) * u)) =
        fun t : ℝ ↦ b / (δ * _root_.Real.sinh b) * Complex.reCLM (F (Complex.ofRealCLM t)) := by
    ext t
    rw [intervalIntegral.integral_of_le zero_le_one]
    have hconst :
        (∫ u in Ioc (0 : ℝ) 1, kaiserBesselProfile b δ (δ / 2 + (t - δ / 2) * u)) =
          b / (δ * _root_.Real.sinh b) *
            ∫ u in Ioc (0 : ℝ) 1,
              (Complex.regularizedHGFun 0 {((1 : ℝ) : ℂ)}
                (((b ^ 2 * (δ / 2 + (t - δ / 2) * u) *
                  (δ - (δ / 2 + (t - δ / 2) * u)) / δ ^ 2 : ℝ) : ℂ))).re := by
      simp_rw [kaiserBesselProfile_eq_regularizedHGFun]
      exact integral_const_mul _ _
    rw [hconst]
    congr 1
    have hpt : ∀ u ∈ Ioc (0 : ℝ) 1,
        (1 : ℂ) • fC (Complex.ofRealCLM t, clamp u) =
          Complex.regularizedHGFun 0 {((1 : ℝ) : ℂ)}
            (((b ^ 2 * (δ / 2 + (t - δ / 2) * u) *
              (δ - (δ / 2 + (t - δ / 2) * u)) / δ ^ 2 : ℝ) : ℂ)) := by
      intro u hu
      have hcl : max 0 (min 1 u) = u := by
        rw [min_eq_right hu.2, max_eq_right hu.1.le]
      simp only [one_smul, fC, clamp, hcl, Complex.ofRealCLM_apply]
      congr 1
      push_cast
      ring
    have hint_congr : F (Complex.ofRealCLM t) =
        ∫ u in Ioc (0 : ℝ) 1,
          Complex.regularizedHGFun 0 {((1 : ℝ) : ℂ)}
            (((b ^ 2 * (δ / 2 + (t - δ / 2) * u) *
              (δ - (δ / 2 + (t - δ / 2) * u)) / δ ^ 2 : ℝ) : ℂ)) :=
      setIntegral_congr_fun measurableSet_Ioc hpt
    have hg_cont : Continuous fun u : ℝ ↦
        Complex.regularizedHGFun 0 {((1 : ℝ) : ℂ)}
          (((b ^ 2 * (δ / 2 + (t - δ / 2) * u) *
            (δ - (δ / 2 + (t - δ / 2) * u)) / δ ^ 2 : ℝ) : ℂ)) :=
      (Complex.analyticOnNhd_regularizedHGFun_zero (b := {((1 : ℝ) : ℂ)})
        ).continuousOn.comp_continuous (by fun_prop) (fun _ ↦ mem_univ _)
    rw [Complex.reCLM_apply, hint_congr, ← RCLike.re_to_complex,
      ← integral_re hg_cont.integrableOn_Ioc]
    rfl
  have hI_an : AnalyticAt ℝ
      (fun t : ℝ ↦ ∫ u in (0 : ℝ)..1, kaiserBesselProfile b δ (δ / 2 + (t - δ / 2) * u)) t₀ := by
    rw [hint_eq]
    have hF_real : AnalyticAt ℝ F (Complex.ofRealCLM t₀) := hF_an.restrictScalars
    have h1 : AnalyticAt ℝ (fun t : ℝ ↦ F (Complex.ofRealCLM t)) t₀ :=
      hF_real.comp (Complex.ofRealCLM.analyticAt t₀)
    exact analyticAt_const.mul ((Complex.reCLM.analyticAt _).comp h1)
  exact analyticAt_const.add ((analyticAt_id.sub analyticAt_const).mul hI_an)

/-! ### Shifted Fourier transform, sharp high-frequency decay bound, and sharpness -/

/-- Full-line Fourier transform of `kaiserBesselDeriv b δ` (`0 < b`, `0 < δ`):
`∫ t : ℝ, kaiserBesselDeriv b δ t * exp(i ω t)` equals
`(b / sinh b) * exp(i δ ω / 2) * sincSq ((δ ω / 2)^2 - b^2)`. -/
theorem integral_kaiserBesselDeriv_cexp {b δ : ℝ} (hb : 0 < b) (hδ : 0 < δ) («ω» : ℝ) :
    (∫ t : ℝ, (kaiserBesselDeriv b δ t : ℂ) * Complex.exp (Complex.I * «ω» * t)) =
      (b / _root_.Real.sinh b : ℂ) * Complex.exp (Complex.I * δ * «ω» / 2) *
        (sincSq ((δ * «ω» / 2) ^ 2 - b ^ 2) : ℂ) := by
  let w := «ω»
  have hsupp : ∀ t : ℝ, t ∉ Set.Icc 0 δ →
      (kaiserBesselDeriv b δ t : ℂ) * Complex.exp (Complex.I * w * t) = 0 := fun t ht ↦ by
    rw [kaiserBesselDeriv_of_notMem_Icc ht, Complex.ofReal_zero, zero_mul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hδ.le]
  let g : ℝ → ℂ := fun u ↦
    (_root_.Real.besselI 0 (b * _root_.Real.sqrt (1 - u ^ 2)) : ℂ) *
      Complex.exp (Complex.I * ((δ * w / 2 : ℝ) : ℂ) * u)
  have hcongr : ∫ t in (0 : ℝ)..δ, (kaiserBesselDeriv b δ t : ℂ) * Complex.exp (Complex.I * w * t) =
      ((b / (δ * _root_.Real.sinh b) : ℂ) * Complex.exp (Complex.I * δ * w / 2)) *
        ∫ t in (0 : ℝ)..δ, g (2 / δ * t - 1) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hδ.le] at ht
    rw [kaiserBesselDeriv_def, ite_eq_left_iff.mpr fun h ↦ absurd ht h]
    dsimp [g]
    have harg1 : 2 * t / δ - 1 = 2 / δ * t - 1 := by ring
    have hexp_split : Complex.exp (Complex.I * (w : ℂ) * (t : ℂ)) =
        Complex.exp (Complex.I * (δ : ℂ) * (w : ℂ) / 2) *
          Complex.exp (Complex.I * ((δ * w / 2 : ℝ) : ℂ) * ((2 / δ * t - 1 : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      have hδc : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ.ne'
      push_cast
      field_simp [hδc]
      ring
    rw [harg1, hexp_split]
    push_cast
    ring
  have hsub : ∫ t in (0 : ℝ)..δ, g (2 / δ * t - 1) = (δ / 2 : ℂ) * ∫ u in (-1 : ℝ)..1, g u := by
    have hc : (2 / δ : ℝ) ≠ 0 := div_ne_zero two_ne_zero hδ.ne'
    have hcomp := intervalIntegral.integral_comp_mul_sub g hc 1 (a := (0 : ℝ)) (b := δ)
    have h0 : 2 / δ * 0 - 1 = -1 := by ring
    have h1 : 2 / δ * δ - 1 = 1 := by field_simp [hδ.ne']; ring
    have hinv : (2 / δ)⁻¹ = δ / 2 := by field_simp [hδ.ne']
    rw [h0, h1, hinv, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_ofNat] at hcomp
    exact hcomp
  have hbc : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  have hδc : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ.ne'
  rw [hcongr, hsub, show ∫ u in (-1 : ℝ)..1, g u = 2 * (sincSq ((δ * w / 2) ^ 2 - b ^ 2) : ℂ) from
    integral_besselI_zero_sqrt_one_sub_sq_cexp b (δ * w / 2)]
  dsimp [w]
  field_simp [hbc, hδc]

/-- Above the bandwidth threshold `2 * b / δ ≤ |ω|`, the Fourier transform of
`kaiserBesselDeriv b δ` evaluates in terms of `_root_.Real.sinc`:
`∫ t : ℝ, kaiserBesselDeriv b δ t * exp(i ω t)` equals
`(b / sinh b) * exp(i δ ω / 2) * sinc √((δ ω / 2)^2 - b^2)`. -/
theorem integral_kaiserBesselDeriv_cexp_of_le_abs {b δ «ω» : ℝ} (hb : 0 < b) (hδ : 0 < δ)
    (hω : 2 * b / δ ≤ |«ω»|) :
    (∫ t : ℝ, (kaiserBesselDeriv b δ t : ℂ) * Complex.exp (Complex.I * «ω» * t)) =
      (b / _root_.Real.sinh b : ℂ) * Complex.exp (Complex.I * δ * «ω» / 2) *
        (_root_.Real.sinc (_root_.Real.sqrt ((δ * «ω» / 2) ^ 2 - b ^ 2)) : ℂ) := by
  let w := «ω»
  have hb_le : b ≤ δ * |w| / 2 := by
    have h1 : 2 * b ≤ |w| * δ := (div_le_iff₀ hδ).mp hω
    linarith
  have hw_nonneg : 0 ≤ (δ * w / 2) ^ 2 - b ^ 2 := by
    have hsq : b ^ 2 ≤ (δ * |w| / 2) ^ 2 := pow_le_pow_left₀ hb.le hb_le 2
    have heq_sq : (δ * |w| / 2) ^ 2 = (δ * w / 2) ^ 2 := by
      rw [div_pow, div_pow, mul_pow, mul_pow, sq_abs]
    linarith
  rw [integral_kaiserBesselDeriv_cexp hb hδ «ω», sincSq_of_nonneg hw_nonneg]

/-- Positivity of the imaginary part of the Fourier transform at `ω = π / δ`:
`0 < (∫ t : ℝ, kaiserBesselDeriv b δ t * exp(i (π / δ) t)).im`. -/
theorem im_integral_kaiserBesselDeriv_cexp_pi_div_pos {b δ : ℝ} (hb : 0 < b) (hδ : 0 < δ) :
    0 < (∫ t : ℝ,
      (kaiserBesselDeriv b δ t : ℂ) * Complex.exp (Complex.I * (_root_.Real.pi / δ) * t)).im := by
  have heq : (∫ t : ℝ,
      (kaiserBesselDeriv b δ t : ℂ) * Complex.exp (Complex.I * (_root_.Real.pi / δ) * t)) =
    (∫ t : ℝ,
      (kaiserBesselDeriv b δ t : ℂ) * Complex.exp (Complex.I * ((_root_.Real.pi / δ : ℝ) : ℂ) * t))
        := by
    push_cast; rfl
  rw [heq, integral_kaiserBesselDeriv_cexp hb hδ (_root_.Real.pi / δ)]
  have harg :
      Complex.I * (δ : ℂ) * ((_root_.Real.pi / δ : ℝ) : ℂ) / 2 =
        (_root_.Real.pi : ℂ) / 2 * Complex.I := by
    have hδc : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ.ne'
    push_cast
    field_simp [hδc]
  have hfreq : δ * (_root_.Real.pi / δ) / 2 = _root_.Real.pi / 2 := by field_simp [hδ.ne']
  rw [harg, hfreq, Complex.exp_pi_div_two_mul_I]
  have him : ((b / _root_.Real.sinh b : ℂ) * Complex.I *
      (sincSq ((_root_.Real.pi / 2) ^ 2 - b ^ 2) : ℂ)).im =
        b / _root_.Real.sinh b * sincSq ((_root_.Real.pi / 2) ^ 2 - b ^ 2) := by
    have hcast : (b / _root_.Real.sinh b : ℂ) * Complex.I *
        (sincSq ((_root_.Real.pi / 2) ^ 2 - b ^ 2) : ℂ) =
          ((b / _root_.Real.sinh b * sincSq ((_root_.Real.pi / 2) ^ 2 -
            b ^ 2) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hcast, Complex.mul_I_im, Complex.ofReal_re]
  rw [him]
  have hpref : 0 < b / _root_.Real.sinh b := div_pos hb (_root_.Real.sinh_pos_iff.mpr hb)
  refine mul_pos hpref ?_
  rcases le_or_gt 0 ((_root_.Real.pi / 2) ^ 2 - b ^ 2) with hw | hw
  · rw [sincSq_of_nonneg hw]
    refine sinc_pos ?_
    rw [abs_of_nonneg (_root_.Real.sqrt_nonneg _)]
    calc _root_.Real.sqrt ((_root_.Real.pi / 2) ^ 2 - b ^ 2)
        ≤ _root_.Real.sqrt ((_root_.Real.pi / 2) ^ 2) :=
          _root_.Real.sqrt_le_sqrt (by nlinarith [sq_nonneg b])
      _ = _root_.Real.pi / 2 := _root_.Real.sqrt_sq (by positivity)
      _ < _root_.Real.pi := by linarith [_root_.Real.pi_pos]
  · have hneg : (_root_.Real.pi / 2) ^ 2 - b ^ 2 =
    -(_root_.Real.sqrt (b ^ 2 - (_root_.Real.pi / 2) ^ 2)) ^ 2 := by
      rw [sq_sqrt (by linarith)]; ring
    rw [hneg]
    exact zero_lt_one.trans_le (one_le_sincSq_neg_sq _)

/-- Sharp high-frequency decay bound for the Fourier transform of `kaiserBesselDeriv b δ`:
for `0 < b`, `0 < δ`, `1 < θ`, and `2 * b / (δ * √(1 - θ ^ (-2))) ≤ |ω|`,
`‖∫ t, kaiserBesselDeriv b δ t * exp(i ω t)‖ ≤ 2 * b * θ / (δ * |ω| * sinh b)`. -/
theorem norm_integral_kaiserBesselDeriv_cexp_le {b δ θ «ω» : ℝ} (hb : 0 < b) (hδ : 0 < δ)
    (hθ : 1 < θ) (hω : 2 * b / (δ * _root_.Real.sqrt (1 - θ ^ (-2 : ℝ))) ≤ |«ω»|) :
    ‖∫ t : ℝ, (kaiserBesselDeriv b δ t : ℂ) * Complex.exp (Complex.I * «ω» * t)‖ ≤
      2 * b * θ / (δ * |«ω»| * _root_.Real.sinh b) := by
  let w := «ω»
  have hθ0 : 0 < θ := zero_lt_one.trans hθ
  have hθinv : θ ^ (-2 : ℝ) = (θ ^ 2)⁻¹ := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, rpow_neg hθ0.le, rpow_natCast]
  have h1sub_pos : 0 < 1 - θ ^ (-2 : ℝ) := by
    rw [hθinv, sub_pos, inv_lt_one₀ (by positivity)]
    nlinarith
  have hsqrt_pos : 0 < _root_.Real.sqrt (1 - θ ^ (-2 : ℝ)) := _root_.Real.sqrt_pos.mpr h1sub_pos
  have hw_pos : 0 < |w| := lt_of_lt_of_le (by positivity) hω
  set Ω : ℝ := δ * |w| / 2
  have hΩ_pos : 0 < Ω := by positivity
  have hb_le : b ≤ Ω * _root_.Real.sqrt (1 - θ ^ (-2 : ℝ)) := by
    have h1 : 2 * b ≤ |w| * (δ * _root_.Real.sqrt (1 - θ ^ (-2 : ℝ))) :=
      (div_le_iff₀ (mul_pos hδ hsqrt_pos)).mp hω
    dsimp [Ω]
    linarith
  have hsq_le : b ^ 2 ≤ Ω ^ 2 * (1 - (θ ^ 2)⁻¹) := by
    have h2 := pow_le_pow_left₀ hb.le hb_le 2
    rwa [mul_pow, sq_sqrt h1sub_pos.le, hθinv] at h2
  have hw_ge : (Ω / θ) ^ 2 ≤ (δ * w / 2) ^ 2 - b ^ 2 := by
    have hΩ_eq : (δ * w / 2) ^ 2 = Ω ^ 2 := by
      dsimp [Ω]; rw [div_pow, div_pow, mul_pow, mul_pow, sq_abs]
    rw [hΩ_eq, div_pow]
    have h3 : Ω ^ 2 - Ω ^ 2 * (1 - (θ ^ 2)⁻¹) = Ω ^ 2 / θ ^ 2 := by
      field_simp [hθ0.ne']
      ring
    linarith
  have hw_arg_pos : 0 < (δ * w / 2) ^ 2 - b ^ 2 :=
    lt_of_lt_of_le (by positivity) hw_ge
  have hsqrt_ge : Ω / θ ≤ _root_.Real.sqrt ((δ * w / 2) ^ 2 - b ^ 2) := by
    rw [← _root_.Real.sqrt_sq (by positivity : 0 ≤ Ω / θ)]
    exact _root_.Real.sqrt_le_sqrt hw_ge
  rw [integral_kaiserBesselDeriv_cexp hb hδ w, norm_mul, norm_mul]
  have hnorm_exp : ‖Complex.exp (Complex.I * δ * w / 2)‖ = 1 := by
    have harg : Complex.I * (δ : ℂ) * (w : ℂ) / 2 = ((δ * w / 2 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  have hsinh_pos : 0 < _root_.Real.sinh b := _root_.Real.sinh_pos_iff.mpr hb
  have hnorm_pref : ‖(b / _root_.Real.sinh b : ℂ)‖ = b / _root_.Real.sinh b := by
    have hcast : (b / _root_.Real.sinh b : ℂ) = ((b / _root_.Real.sinh b : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, Complex.norm_real, _root_.Real.norm_of_nonneg (by positivity)]
  rw [hnorm_exp, mul_one, hnorm_pref, Complex.norm_real, _root_.Real.norm_eq_abs]
  calc b / _root_.Real.sinh b * |sincSq ((δ * w / 2) ^ 2 - b ^ 2)|
      ≤ b / _root_.Real.sinh b * (_root_.Real.sqrt ((δ * w / 2) ^ 2 - b ^ 2))⁻¹ :=
        mul_le_mul_of_nonneg_left (abs_sincSq_le_inv_sqrt hw_arg_pos) (by positivity)
    _ ≤ b / _root_.Real.sinh b * (Ω / θ)⁻¹ := by
        gcongr
    _ = 2 * b * θ / (δ * |w| * _root_.Real.sinh b) := by
        dsimp [Ω]
        field_simp [hδ.ne', hw_pos.ne', hθ0.ne', hsinh_pos.ne']

private lemma sinh_log_inv {ε : ℝ} (hε0 : 0 < ε) :
    _root_.Real.sinh (_root_.Real.log (1 / ε)) = (1 - ε ^ 2) / (2 * ε) := by
  rw [one_div, _root_.Real.log_inv, _root_.Real.sinh_neg, _root_.Real.sinh_eq,
    _root_.Real.exp_log hε0, _root_.Real.exp_neg,
    _root_.Real.exp_log hε0]
  field_simp [hε0.ne']
  ring

/-- Logarithmic-parameter specialization `b = log (1 / ε)` (`0 < ε < 1`) of the sharp
high-frequency bandlimit bound:
`‖∫ t, kaiserBesselDeriv (log (1 / ε)) δ t * exp(i ω t)‖` is at most
`4 * log (1 / ε) * θ * ε / ((1 - ε^2) * δ * |ω|)`. -/
theorem norm_integral_kaiserBesselDeriv_cexp_le_of_log_inv {ε δ θ «ω» : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ : 0 < δ) (hθ : 1 < θ)
    (hω : 2 * _root_.Real.log (1 / ε) / (δ * _root_.Real.sqrt (1 - θ ^ (-2 : ℝ))) ≤ |«ω»|) :
    ‖∫ t : ℝ,
        (kaiserBesselDeriv (_root_.Real.log (1 / ε)) δ t : ℂ) * Complex.exp (Complex.I * «ω» * t)‖ ≤
      4 * _root_.Real.log (1 / ε) * θ * ε / ((1 - ε ^ 2) * δ * |«ω»|) := by
  have hb : 0 < _root_.Real.log (1 / ε) := _root_.Real.log_pos (one_lt_one_div hε0 hε1)
  have h1e : 1 - ε ^ 2 ≠ 0 := by nlinarith
  have hw0 : |«ω»| ≠ 0 := (lt_of_lt_of_le (by
    have hθ0 : 0 < θ := zero_lt_one.trans hθ
    have hθinv : θ ^ (-2 : ℝ) = (θ ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, rpow_neg hθ0.le, rpow_natCast]
    have h1sub : 0 < 1 - θ ^ (-2 : ℝ) := by
      rw [hθinv, sub_pos, inv_lt_one₀ (by positivity)]; nlinarith
    have _hs : 0 < _root_.Real.sqrt (1 - θ ^ (-2 : ℝ)) := _root_.Real.sqrt_pos.mpr h1sub
    positivity) hω).ne'
  refine (norm_integral_kaiserBesselDeriv_cexp_le hb hδ hθ hω).trans_eq ?_
  rw [sinh_log_inv hε0]
  field_simp [hε0.ne', h1e, hδ.ne', hw0]
  ring

/-- Sharpness of the high-frequency Kaiser–Bessel bandlimit bound at `b = log (1 / ε)`:
at `θ = √(b^2 + (π / 2)^2) / (π / 2)` and `ω = (2 / δ) * √(b^2 + (π / 2)^2)`, the bound holds
with exact equality and strictly exceeds `4 * b * θ * ε / (δ * |ω|)`. -/
theorem norm_integral_kaiserBesselDeriv_cexp_sharpness {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ : 0 < δ) :
    let b := _root_.Real.log (1 / ε)
    let θ := _root_.Real.sqrt (b ^ 2 + (_root_.Real.pi / 2) ^ 2) / (_root_.Real.pi / 2)
    let «ω» := 2 / δ * _root_.Real.sqrt (b ^ 2 + (_root_.Real.pi / 2) ^ 2)
    1 < θ ∧
      |«ω»| = 2 * b / (δ * _root_.Real.sqrt (1 - θ ^ (-2 : ℝ))) ∧
      ‖∫ t : ℝ, (kaiserBesselDeriv b δ t : ℂ) * Complex.exp (Complex.I * «ω» * t)‖ =
        4 * b * θ * ε / ((1 - ε ^ 2) * δ * |«ω»|) ∧
      4 * b * θ * ε / (δ * |«ω»|) <
        ‖∫ t : ℝ, (kaiserBesselDeriv b δ t : ℂ) * Complex.exp (Complex.I * «ω» * t)‖ := by
  dsimp only
  set b := _root_.Real.log (1 / ε)
  set θ := _root_.Real.sqrt (b ^ 2 + (_root_.Real.pi / 2) ^ 2) / (_root_.Real.pi / 2)
  set w := 2 / δ * _root_.Real.sqrt (b ^ 2 + (_root_.Real.pi / 2) ^ 2)
  have hb : 0 < b := _root_.Real.log_pos (one_lt_one_div hε0 hε1)
  have hpi2 : 0 < _root_.Real.pi / 2 := half_pos _root_.Real.pi_pos
  set R : ℝ := _root_.Real.sqrt (b ^ 2 + (_root_.Real.pi / 2) ^ 2)
  have hR_sq : R ^ 2 = b ^ 2 + (_root_.Real.pi / 2) ^ 2 := _root_.Real.sq_sqrt (by positivity)
  have hR_gt_pi2 : _root_.Real.pi / 2 < R := by
    rw [← _root_.Real.sqrt_sq hpi2.le]
    exact _root_.Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  have hR_pos : 0 < R := hpi2.trans hR_gt_pi2
  have hθ_gt : 1 < θ := (one_lt_div hpi2).mpr hR_gt_pi2
  have hθ_pos : 0 < θ := zero_lt_one.trans hθ_gt
  have hw_pos : 0 < w := mul_pos (div_pos two_pos hδ) hR_pos
  have hθinv : θ ^ (-2 : ℝ) = (_root_.Real.pi / 2) ^ 2 / R ^ 2 := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, rpow_neg hθ_pos.le, rpow_natCast]
    change ((R / (_root_.Real.pi / 2)) ^ 2)⁻¹ = _
    rw [div_pow, inv_div]
  have h1sub : 1 - θ ^ (-2 : ℝ) = (b / R) ^ 2 := by
    rw [hθinv, div_pow]
    field_simp [hR_pos.ne']
    linarith [hR_sq]
  have hsqrt_1sub : _root_.Real.sqrt (1 - θ ^ (-2 : ℝ)) = b / R := by
    rw [h1sub, _root_.Real.sqrt_sq (by positivity)]
  have hw_eq : 2 * b / (δ * _root_.Real.sqrt (1 - θ ^ (-2 : ℝ))) = |w| := by
    rw [hsqrt_1sub, abs_of_pos hw_pos]
    change 2 * b / (δ * (b / R)) = 2 / δ * R
    field_simp [hb.ne', hδ.ne', hR_pos.ne']
  have hnorm_eq :
      ‖∫ t : ℝ, (kaiserBesselDeriv b δ t : ℂ) * Complex.exp (Complex.I * w * t)‖ =
        4 * b * θ * ε / ((1 - ε ^ 2) * δ * |w|) := by
    rw [integral_kaiserBesselDeriv_cexp hb hδ w, norm_mul, norm_mul]
    have hnorm_exp : ‖Complex.exp (Complex.I * δ * w / 2)‖ = 1 := by
      have harg : Complex.I * (δ : ℂ) * (w : ℂ) / 2 = ((δ * w / 2 : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    have _hsinh_pos : 0 < _root_.Real.sinh b := _root_.Real.sinh_pos_iff.mpr hb
    have hnorm_pref : ‖(b / _root_.Real.sinh b : ℂ)‖ = b / _root_.Real.sinh b := by
      have hcast : (b / _root_.Real.sinh b : ℂ) = ((b / _root_.Real.sinh b : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hcast, Complex.norm_real, _root_.Real.norm_of_nonneg (by positivity)]
    have hfreq : δ * w / 2 = R := by
      change δ * (2 / δ * R) / 2 = R
      field_simp [hδ.ne']
    have hw_arg : R ^ 2 - b ^ 2 = (_root_.Real.pi / 2) ^ 2 := by linarith [hR_sq]
    have hsinc : sincSq ((_root_.Real.pi / 2) ^ 2) = (_root_.Real.pi / 2)⁻¹ := by
      rw [sincSq_sq, sinc_of_ne_zero hpi2.ne', _root_.Real.sin_pi_div_two, one_div]
    have h1e : 1 - ε ^ 2 ≠ 0 := by nlinarith
    rw [hnorm_exp, mul_one, hnorm_pref, hfreq, hw_arg, hsinc, Complex.norm_real,
      _root_.Real.norm_of_nonneg (inv_nonneg.mpr hpi2.le), abs_of_pos hw_pos]
    change b / _root_.Real.sinh b * (_root_.Real.pi / 2)⁻¹ =
      4 * b * (R / (_root_.Real.pi / 2)) * ε / ((1 - ε ^ 2) * δ * (2 / δ * R))
    rw [sinh_log_inv hε0]
    field_simp [hε0.ne', h1e, hδ.ne', hR_pos.ne', hpi2.ne']
    ring
  have hstrict : 4 * b * θ * ε / (δ * |w|) < 4 * b * θ * ε / ((1 - ε ^ 2) * δ * |w|) := by
    have hnum_pos : 0 < 4 * b * θ * ε := by positivity
    have h1e_pos : 0 < 1 - ε ^ 2 := by nlinarith
    have h1e_lt : 1 - ε ^ 2 < 1 := by nlinarith [sq_pos_of_pos hε0]
    have hden_pos : 0 < (1 - ε ^ 2) * δ * |w| := by positivity
    exact div_lt_div_of_pos_left hnum_pos hden_pos
      (by nlinarith [mul_pos hδ (abs_pos.mpr hw_pos.ne')])
  exact ⟨hθ_gt, hw_eq.symm, hnorm_eq, hnorm_eq ▸ hstrict⟩

end PaperLib.Real

end
