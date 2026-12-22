module

public import PaperLib.Analysis.Fourier.DuffinSchaeffer
public import PaperLib.Analysis.InnerProductSpace.MinimalFrame
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.SpecialFunctions.Sinc
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Kadec's $1/4$-Theorem and Generalized Nonharmonic Perturbations

This module develops Kadec's $1/4$-theorem and the Balan–Christensen generalized perturbation
theorem for nonharmonic complex exponential systems on $L^2([-\pi, \pi], \mathbb{C})$ in Lean with
standard axioms.

Building on the canonical exponential family `Fourier.expIccPiLp` ($e_x(t) = e^{i x t}$ in
`Lp ℂ 2 (volume.restrict (Set.Icc (-Real.pi) Real.pi))`) from
`PaperLib.Analysis.Fourier.DuffinSchaeffer`, we show via Parseval's identity on the circle that
$\{e^{i n t} : n \in \mathbb{Z}\}$ forms a $(2\pi, 2\pi)$-tight Hilbert frame and
$(2\pi, 2\pi)$-Riesz basis. We then derive Kadec's exact orthogonal trigonometric expansion of
$1 - e^{i \mu t}$ on $[-\pi, \pi]$ in $\{1, \cos(nt), \sin((n + 1/2)t)\}$, evaluate its $\ell^1$
coefficient sum to $1 - \cos(\delta\pi) + \sin(\delta\pi)$, and deduce the uniform Bessel synthesis
perturbation bound. Combining this bound with the Christensen–Paley–Wiener perturbation theorem from
`PaperLib.Analysis.InnerProductSpace.MinimalFrame` yields the Balan–Christensen generalized Kadec
theorem, the classical Kadec $1/4$-theorem, and sharp threshold and nonharmonic witnesses.

## Main declarations

- Harmonic exponential basis on $L^2([-\pi, \pi], \mathbb{C})$ (`Fourier`): `inner_expIccPiLp_int`,
  `isHilbertFrame_expIccPiLp_int`, `isMinimalFamily_expIccPiLp_int`, `isRieszBasis_expIccPiLp_int`.
- Kadec trigonometric expansion & $\ell^1$ coefficient sum (`Fourier`): `kadecCosCoeff`,
  `kadecSinCoeff`, `hasSum_kadecCosCoeff`, `hasSum_kadecSinCoeff`, `hasSum_abs_kadecCosCoeff`,
  `hasSum_abs_kadecSinCoeff`, `tsum_abs_kadecCosCoeff_add_tsum_abs_kadecSinCoeff`,
  `kadec_synthesis_perturbation_bound`.
- Generalized and classical Kadec $1/4$-theorems (`Fourier`): `isHilbertFrame_kadec_generalized`,
  `isRieszBasis_kadec_generalized`, `isHilbertFrame_kadec_quarter`, `isRieszBasis_kadec_quarter`.
- Threshold & nonharmonic witnesses (`Fourier`): `kadec_threshold_quarter`,
  `kadec_constant_lt_one_of_lt_quarter`, `kadec_constant_one_eighth_lt_one`,
  `exists_nonharmonic_isRieszBasis_kadec_one_eighth`.
-/

public noncomputable section

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate Real

namespace Fourier

/-! ### Harmonic exponential basis on `L²([-π, π], ℂ)` -/

section ExponentialFamily

private lemma restrict_Icc_pi_eq_Ioc :
    (volume : Measure ℝ).restrict (Set.Icc (-Real.pi) Real.pi) =
      (volume : Measure ℝ).restrict (Set.Ioc (-Real.pi) Real.pi) :=
  Measure.restrict_congr_set Ioc_ae_eq_Icc.symm

private lemma norm_exp_I_mul_mul (x t : ℝ) :
    ‖Complex.exp (Complex.I * (x : ℂ) * (t : ℂ))‖ = 1 := by
  have h : Complex.I * (x : ℂ) * (t : ℂ) = ((x * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

/-- Orthogonality of the harmonic exponentials `{expIccPiLp n : n ∈ ℤ}` on `L²([-π, π], ℂ)`. -/
theorem inner_expIccPiLp_int (m n : ℤ) :
    ⟪expIccPiLp (m : ℝ), expIccPiLp (n : ℝ)⟫_ℂ = if m = n then (2 * Real.pi : ℂ) else 0 := by
  by_cases hmn : m = n
  · subst hmn
    simp only [↓reduceIte, inner_self_eq_norm_sq_to_K]
    rw [← RCLike.ofReal_pow, norm_expIccPiLp_sq]; push_cast; rfl
  · simp only [hmn, ↓reduceIte]
    rw [inner_expIccPiLp_eq_integral]
    have hae : (fun t : ℝ ↦
        Complex.exp (-Complex.I * ((m : ℝ) : ℂ) * (t : ℂ)) * (expIccPiLp (n : ℝ)) t) =ᵐ[
        volume.restrict (Set.Icc (-Real.pi) Real.pi)]
        fun t : ℝ ↦ Complex.exp (Complex.I * ((n - m : ℤ) : ℂ) * (t : ℂ)) := by
      filter_upwards [coeFn_expIccPiLp (n : ℝ)] with t ht
      rw [ht, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [integral_congr_ae hae, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    set k : ℤ := n - m
    have hk0 : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hmn))
    have hdenom : Complex.I * (k : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hk0
    have hderiv : ∀ t ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (s : ℂ)) / (Complex.I * (k : ℂ)))
          (Complex.exp (Complex.I * (k : ℂ) * (t : ℂ))) t := fun t _ ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ Complex.I * (k : ℂ) * (s : ℂ)) (Complex.I * (k : ℂ)) t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (Complex.I * (k : ℂ))
      convert h1.cexp.div_const (Complex.I * (k : ℂ)) using 1
      field_simp [hdenom, hk0]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    have hper : Complex.exp (Complex.I * (k : ℂ) * (Real.pi : ℂ)) =
        Complex.exp (Complex.I * (k : ℂ) * ((-Real.pi : ℝ) : ℂ)) := by
      have hdiff : Complex.I * (k : ℂ) * (Real.pi : ℂ) =
          Complex.I * (k : ℂ) * ((-Real.pi : ℝ) : ℂ) + (k : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    simp [hper]

/-- The harmonic exponentials `{expIccPiLp n : n ∈ ℤ}` form a `(2π, 2π)`-Hilbert frame of
`L²([-π, π], ℂ)`. -/
theorem isHilbertFrame_expIccPiLp_int :
    InnerProductSpace.IsHilbertFrame ℂ (fun n : ℤ ↦ expIccPiLp (n : ℝ))
      (2 * Real.pi) (2 * Real.pi) := by
  have hpi : -Real.pi < Real.pi := by linarith [Real.pi_pos]
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  refine InnerProductSpace.isHilbertFrame_iff.mpr ⟨h2pi_pos, le_rfl, fun f ↦ ?_⟩
  have hfL2 : MemLp (f : ℝ → ℂ) 2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) := by
    rw [← restrict_Icc_pi_eq_Ioc]; exact Lp.memLp f
  have hparseval := AddCircle.hasSum_sq_fourierCoeffOn hpi hfL2
  have hcoeff : ∀ n : ℤ,
      AddCircle.fourierCoeffOn hpi (f : ℝ →
          ℂ) n = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ⟪expIccPiLp (n : ℝ), f⟫_ℂ :=
    fun n ↦ by
      rw [AddCircle.fourierCoeffOn_eq_integral, inner_expIccPiLp_eq_integral,
          integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hpi.le,
        show Real.pi - -Real.pi = 2 * Real.pi by ring, one_div, Complex.real_smul]
      congr 1
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [AddCircle.fourier_coe_apply, smul_eq_mul]; congr 2
      have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      push_cast; field_simp [hpi0]
  have hterm : (fun n : ℤ ↦ ‖⟪expIccPiLp (n : ℝ), f⟫_ℂ‖ ^ 2) =
      fun n : ℤ ↦ (2 * Real.pi) ^ 2 * ‖AddCircle.fourierCoeffOn hpi (f : ℝ → ℂ) n‖ ^ 2 := by
    funext n
    rw [hcoeff n, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr h2pi_pos.le)]
    field_simp [h2pi_pos.ne']
  have hnorm_sq : ∫ t in -Real.pi..Real.pi, ‖(f : ℝ → ℂ) t‖ ^ 2 = ‖f‖ ^ 2 := by
    have hre := congrArg (RCLike.re (K := ℂ)) (MeasureTheory.L2.inner_def f f)
    rw [← integral_re (MeasureTheory.L2.integrable_inner f f), inner_self_eq_norm_sq] at hre
    rw [intervalIntegral.integral_of_le hpi.le, ← integral_Icc_eq_integral_Ioc, hre]
    exact integral_congr_ae (Eventually.of_forall fun t ↦ (inner_self_eq_norm_sq (f t)).symm)
  have hscaled := hparseval.mul_left ((2 * Real.pi) ^ 2)
  have hval : (2 * Real.pi) ^ 2 * ((Real.pi - -Real.pi)⁻¹ * ‖f‖ ^ 2) = 2 * Real.pi * ‖f‖ ^ 2 := by
    rw [show Real.pi - -Real.pi = 2 * Real.pi by ring]; field_simp [h2pi_pos.ne']
  rw [← hterm, smul_eq_mul, hnorm_sq, hval] at hscaled
  exact ⟨hscaled.summable, hscaled.tsum_eq.ge, hscaled.tsum_eq.le⟩

/-- The harmonic exponentials `{expIccPiLp n : n ∈ ℤ}` form a minimal family in `L²([-π, π], ℂ)`. -/
theorem isMinimalFamily_expIccPiLp_int :
    InnerProductSpace.IsMinimalFamily ℂ (fun n : ℤ ↦ expIccPiLp (n : ℝ)) := by
  rw [InnerProductSpace.isMinimalFamily_iff]
  intro m hmem
  have hclosed : IsClosed
      {x : Lp ℂ 2 (volume.restrict (Set.Icc (-Real.pi) Real.pi)) |
        ⟪expIccPiLp (m : ℝ), x⟫_ℂ = 0} :=
    isClosed_eq (continuous_const.inner continuous_id) continuous_const
  have hsub : (Submodule.span ℂ ((fun n : ℤ ↦ expIccPiLp (n : ℝ)) '' {j : ℤ | j ≠ m}) :
      Set (Lp ℂ 2 (volume.restrict (Set.Icc (-Real.pi) Real.pi)))) ⊆
      {x | ⟪expIccPiLp (m : ℝ), x⟫_ℂ = 0} := fun x hx ↦ by
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb ↦ by
        change ⟪expIccPiLp (m : ℝ), a⟫_ℂ = 0 at ha; change ⟪expIccPiLp (m : ℝ), b⟫_ℂ = 0 at hb
        change ⟪expIccPiLp (m : ℝ), a + b⟫_ℂ = 0; rw [inner_add_right, ha, hb, add_zero])
      (fun c a _ ha ↦ by
        change ⟪expIccPiLp (m : ℝ), a⟫_ℂ = 0 at ha
        change ⟪expIccPiLp (m : ℝ), c • a⟫_ℂ = 0; rw [inner_smul_right, ha, mul_zero]) hx
    rintro _ ⟨j, hj, rfl⟩
    simpa [Ne.symm hj] using inner_expIccPiLp_int m j
  have hself : ⟪expIccPiLp (m : ℝ), expIccPiLp (m : ℝ)⟫_ℂ = 0 :=
    closure_minimal hsub hclosed hmem
  rw [inner_expIccPiLp_int m m] at hself
  simp only [↓reduceIte, mul_eq_zero, OfNat.ofNat_ne_zero, false_or,
    Complex.ofReal_eq_zero] at hself
  exact Real.pi_ne_zero hself

/-- The harmonic exponentials `{expIccPiLp n : n ∈ ℤ}` form a `(2π, 2π)`-Riesz basis of
`L²([-π, π], ℂ)`. -/
theorem isRieszBasis_expIccPiLp_int :
    InnerProductSpace.IsRieszBasis ℂ (fun n : ℤ ↦ expIccPiLp (n : ℝ))
      (2 * Real.pi) (2 * Real.pi) :=
  isHilbertFrame_expIccPiLp_int.isRieszBasis_of_isMinimalFamily isMinimalFamily_expIccPiLp_int

end ExponentialFamily

/-! ### Kadec's orthogonal trigonometric expansion of `1 - e^{i μ t}` on `[-π, π]` -/

section KadecExpansion

/-- Fourier cosine coefficient `a_n(μ)` of `1 - cos(μ t)` on `[-π, π]`:
`a_0(μ) = 1 - sinc(π μ)` and `a_n(μ) = (-1)^n · 2 μ sin(π μ) / (π (n^2 - μ^2))` for `n ≥ 1`. -/
def kadecCosCoeff (μ : ℝ) : ℕ → ℝ
  | 0 => 1 - Real.sinc (Real.pi * μ)
  | n + 1 =>
    (-1 : ℝ) ^ (n + 1) * (2 * μ * Real.sin (Real.pi * μ)) /
      (Real.pi * (((n + 1 : ℕ) : ℝ) ^ 2 - μ ^ 2))

/-- Half-integer Fourier sine coefficient `b_n(μ)` of `sin(μ t)` on `[-π, π]`:
`b_n(μ) = (-1)^n · 2 μ cos(π μ) / (π ((n + 1/2)^2 - μ^2))`. -/
def kadecSinCoeff (μ : ℝ) (n : ℕ) : ℝ :=
  (-1 : ℝ) ^ n * (2 * μ * Real.cos (Real.pi * μ)) /
    (Real.pi * (((n : ℝ) + 1 / 2) ^ 2 - μ ^ 2))

/-- Definitional equation for `kadecCosCoeff μ 0`. -/
@[simp]
theorem kadecCosCoeff_zero (μ : ℝ) : kadecCosCoeff μ 0 = 1 - Real.sinc (Real.pi * μ) := by rfl

/-- Definitional equation for `kadecCosCoeff μ (n + 1)`. -/
@[simp]
theorem kadecCosCoeff_succ (μ : ℝ) (n : ℕ) :
    kadecCosCoeff μ (n + 1) =
      (-1 : ℝ) ^ (n + 1) * (2 * μ * Real.sin (Real.pi * μ)) /
        (Real.pi * (((n + 1 : ℕ) : ℝ) ^ 2 - μ ^ 2)) := by rfl

/-- Definitional equation for `Fourier.kadecSinCoeff`. -/
theorem kadecSinCoeff_def (μ : ℝ) (n : ℕ) :
    kadecSinCoeff μ n =
      (-1 : ℝ) ^ n * (2 * μ * Real.cos (Real.pi * μ)) /
        (Real.pi * (((n : ℝ) + 1 / 2) ^ 2 - μ ^ 2)) := by rfl

@[simp]
theorem kadecCosCoeff_neg (μ : ℝ) (n : ℕ) : kadecCosCoeff (-μ) n = kadecCosCoeff μ n := by
  cases n <;> simp [kadecCosCoeff]

@[simp]
theorem kadecSinCoeff_neg (μ : ℝ) (n : ℕ) : kadecSinCoeff (-μ) n = -kadecSinCoeff μ n := by
  simp only [kadecSinCoeff, mul_neg, Real.cos_neg]; ring

private lemma mul_sin_pi_mul_nonneg {μ : ℝ} (hμ : |μ| ≤ 1) :
    0 ≤ μ * Real.sin (Real.pi * μ) := by
  rcases le_total 0 μ with h | h
  · exact mul_nonneg h (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      (by nlinarith [Real.pi_pos, (abs_le.mp hμ).2]))
  · have hsin := Real.sin_nonneg_of_nonneg_of_le_pi (x := Real.pi * (-μ))
      (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos, (abs_le.mp hμ).1])
    rw [mul_neg, Real.sin_neg] at hsin
    exact mul_nonneg_of_nonpos_of_nonpos h (by linarith)

private lemma abs_kadecCosCoeff_eq {μ : ℝ} (hμ : |μ| < 1) (n : ℕ) :
    |kadecCosCoeff μ n| = kadecCosCoeff μ n * Real.cos ((n : ℝ) * Real.pi) := by
  cases n with
  | zero =>
    simpa [kadecCosCoeff_zero] using abs_of_nonneg (sub_nonneg.mpr (Real.sinc_le_one (Real.pi * μ)))
  | succ n =>
    simp only [kadecCosCoeff_succ, Real.cos_nat_mul_pi]
    have hnum : 0 ≤ 2 * μ * Real.sin (Real.pi * μ) := by linarith [mul_sin_pi_mul_nonneg hμ.le]
    have hden : 0 < Real.pi * (((n + 1 : ℕ) : ℝ) ^ 2 - μ ^ 2) := by
      have : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
      exact mul_pos Real.pi_pos (by nlinarith [abs_lt.mp hμ])
    rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg hnum, abs_of_pos hden, div_mul_eq_mul_div]
    have hsq : ((-1 : ℝ) ^ (n + 1)) * ((-1 : ℝ) ^ (n + 1)) = 1 := by rw [← mul_pow]; norm_num
    rw [mul_comm _ ((-1 : ℝ) ^ (n + 1)), ← mul_assoc, hsq, one_mul]

private lemma abs_kadecSinCoeff_eq {μ : ℝ} (hμ : |μ| < 1 / 2) (n : ℕ) :
    |kadecSinCoeff μ n| =
      kadecSinCoeff |μ| n * Real.sin (((n : ℝ) + 1 / 2) * Real.pi) := by
  have hsin_half : Real.sin (((n : ℝ) + 1 / 2) * Real.pi) = (-1 : ℝ) ^ n := by
    rw [add_mul, one_div_mul_eq_div, Real.sin_add_pi_div_two, Real.cos_nat_mul_pi]
  have hcos : 0 ≤ Real.cos (Real.pi * |μ|) :=
    Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos, abs_nonneg μ],
      by nlinarith [Real.pi_pos, hμ]⟩
  have hden : 0 < Real.pi * (((n : ℝ) + 1 / 2) ^ 2 - |μ| ^ 2) :=
    mul_pos Real.pi_pos (by nlinarith [abs_nonneg μ, Nat.cast_nonneg (α := ℝ) n])
  have habs_eq : |kadecSinCoeff μ n| = |kadecSinCoeff |μ| n| := by
    rcases le_total 0 μ with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, kadecSinCoeff_neg, abs_neg]
  rw [habs_eq, hsin_half, kadecSinCoeff_def, abs_div, abs_mul, abs_pow, abs_neg, abs_one,
    one_pow, one_mul, abs_of_nonneg (by positivity), abs_of_pos hden, div_mul_eq_mul_div]
  have hsq : ((-1 : ℝ) ^ n) * ((-1 : ℝ) ^ n) = 1 := by rw [← mul_pow]; norm_num
  rw [mul_comm _ ((-1 : ℝ) ^ n), ← mul_assoc, hsq, one_mul]

private lemma abs_kadecCosCoeff_le {μ δ : ℝ} (hμ : |μ| ≤ δ) (hδ : δ < 1 / 2) (n : ℕ) :
    |kadecCosCoeff μ n| ≤ |kadecCosCoeff δ n| := by
  have hδ0 : 0 ≤ δ := (abs_nonneg μ).trans hμ
  cases n with
  | zero =>
    rw [abs_kadecCosCoeff_eq (hμ.trans_lt (by linarith)),
      abs_kadecCosCoeff_eq (by rw [abs_of_nonneg hδ0]; linarith)]
    simp only [kadecCosCoeff_zero, Nat.cast_zero, zero_mul, Real.cos_zero, mul_one]
    have hs := Real.sinc_le_sinc_of_abs_le (x := Real.pi * μ) (y := Real.pi * δ)
      (by rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_nonneg hδ0]; gcongr)
      (by rw [abs_mul, abs_of_pos Real.pi_pos, abs_of_nonneg hδ0]; nlinarith [Real.pi_pos])
    linarith
  | succ n =>
    have hval : ∀ u : ℝ, 0 ≤ u → u < 1 / 2 →
        |kadecCosCoeff u (n + 1)| =
          (2 * u * Real.sin (Real.pi * u)) / (Real.pi * (((n + 1 : ℕ) : ℝ) ^ 2 - u ^ 2)) :=
      fun u hu0 hu1 ↦ by
        rw [abs_kadecCosCoeff_eq (by rw [abs_of_nonneg hu0]; linarith), kadecCosCoeff_succ,
          Real.cos_nat_mul_pi, div_mul_eq_mul_div]
        have hsq : ((-1 : ℝ) ^ (n + 1)) * ((-1 : ℝ) ^ (n + 1)) = 1 := by rw [← mul_pow]; norm_num
        rw [mul_comm _ ((-1 : ℝ) ^ (n + 1)), ← mul_assoc, hsq, one_mul]
    have hμ_abs : |kadecCosCoeff μ (n + 1)| = |kadecCosCoeff |μ| (n + 1)| := by
      rcases le_total 0 μ with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, kadecCosCoeff_neg]
    rw [hμ_abs, hval |μ| (abs_nonneg μ) (hμ.trans_lt hδ), hval δ hδ0 hδ]
    have hsin_le : Real.sin (Real.pi * |μ|) ≤ Real.sin (Real.pi * δ) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two
        (by nlinarith [Real.pi_pos, abs_nonneg μ]) (by nlinarith [Real.pi_pos, hδ])
        (mul_le_mul_of_nonneg_left hμ Real.pi_pos.le)
    have hsin_nn : 0 ≤ Real.sin (Real.pi * |μ|) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
        (by nlinarith [Real.pi_pos, hμ.trans_lt hδ])
    have hsin_δ : 0 ≤ Real.sin (Real.pi * δ) := hsin_nn.trans hsin_le
    have hn1 : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
    exact div_le_div₀ (by positivity) (by gcongr) (mul_pos Real.pi_pos (by nlinarith))
      (mul_le_mul_of_nonneg_left (by nlinarith [abs_nonneg μ]) Real.pi_pos.le)

private lemma monotoneOn_mul_cos_pi :
    MonotoneOn (fun x : ℝ ↦ x * Real.cos (Real.pi * x)) (Set.Icc 0 (1 / 4)) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 4)) (by fun_prop) (by fun_prop) fun x hx ↦ ?_
  rw [interior_Icc] at hx
  have hcos : HasDerivAt (fun t : ℝ ↦ Real.cos (Real.pi * t))
      (-Real.sin (Real.pi * x) * Real.pi) x := by
    convert ((hasDerivAt_id' x).const_mul Real.pi).cos using 1
    ring
  have hd : HasDerivAt (fun t : ℝ ↦ t * Real.cos (Real.pi * t))
      (Real.cos (Real.pi * x) - Real.pi * x * Real.sin (Real.pi * x)) x := by
    convert (hasDerivAt_id' x).mul hcos using 1
    ring
  rw [hd.deriv]
  have hsin_le_cos : Real.sin (Real.pi * x) ≤ Real.cos (Real.pi * x) := by
    rw [← Real.sin_pi_div_two_sub]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two
      (by nlinarith [Real.pi_pos, hx.1]) (by nlinarith [Real.pi_pos, hx.1])
      (by nlinarith [Real.pi_pos, hx.2])
  have hsin_nn : 0 ≤ Real.sin (Real.pi * x) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos, hx.1])
      (by nlinarith [Real.pi_pos, hx.2])
  have hpix_le : Real.pi * x ≤ 1 := by nlinarith [Real.pi_lt_four, Real.pi_pos, hx.1, hx.2]
  have hprod : Real.pi * x * Real.sin (Real.pi * x) ≤ 1 * Real.cos (Real.pi * x) :=
    mul_le_mul hpix_le hsin_le_cos hsin_nn zero_le_one
  linarith

private lemma abs_kadecSinCoeff_le {μ δ : ℝ} (hμ : |μ| ≤ δ) (hδ : δ ≤ 1 / 4) (n : ℕ) :
    |kadecSinCoeff μ n| ≤ |kadecSinCoeff δ n| := by
  have hδ0 : 0 ≤ δ := (abs_nonneg μ).trans hμ
  have hval : ∀ u : ℝ, 0 ≤ u → u < 1 / 2 →
      |kadecSinCoeff u n| =
        (2 * u * Real.cos (Real.pi * u)) / (Real.pi * (((n : ℝ) + 1 / 2) ^ 2 - u ^ 2)) :=
    fun u hu0 hu1 ↦ by
      rw [abs_kadecSinCoeff_eq (by rw [abs_of_nonneg hu0]; exact hu1), abs_of_nonneg hu0,
        kadecSinCoeff_def, add_mul, one_div_mul_eq_div, Real.sin_add_pi_div_two,
        Real.cos_nat_mul_pi, div_mul_eq_mul_div]
      have hsq : ((-1 : ℝ) ^ n) * ((-1 : ℝ) ^ n) = 1 := by rw [← mul_pow]; norm_num
      rw [mul_comm _ ((-1 : ℝ) ^ n), ← mul_assoc, hsq, one_mul]
  have habs_eq : |kadecSinCoeff μ n| = |kadecSinCoeff |μ| n| := by
    rcases le_total 0 μ with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, kadecSinCoeff_neg, abs_neg]
  rw [habs_eq, hval |μ| (abs_nonneg μ) (by linarith), hval δ hδ0 (by linarith)]
  have hnum_le : 2 * |μ| * Real.cos (Real.pi * |μ|) ≤ 2 * δ * Real.cos (Real.pi * δ) := by
    linarith [monotoneOn_mul_cos_pi ⟨abs_nonneg μ, hμ.trans hδ⟩ ⟨hδ0, hδ⟩ hμ]
  have hcos_nn : 0 ≤ Real.cos (Real.pi * δ) :=
    Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos, hδ0], by nlinarith [Real.pi_pos, hδ]⟩
  exact div_le_div₀ (by positivity) hnum_le
    (mul_pos Real.pi_pos (by nlinarith [Nat.cast_nonneg (α := ℝ) n]))
    (mul_le_mul_of_nonneg_left (by nlinarith [abs_nonneg μ]) Real.pi_pos.le)

private lemma integral_cos_mul_cos_pi {a b : ℝ} (hab : a + b ≠ 0) (hab' : a - b ≠ 0) :
    ∫ t in -Real.pi..Real.pi, Real.cos (a * t) * Real.cos (b * t) =
      Real.sin ((a + b) * Real.pi) / (a + b) + Real.sin ((a - b) * Real.pi) / (a - b) := by
  have hderiv : ∀ t ∈ Set.uIcc (-Real.pi) Real.pi,
      HasDerivAt (fun s ↦ (Real.sin ((a + b) * s) / (a + b) + Real.sin ((a - b) * s) / (a - b)) / 2)
        (Real.cos (a * t) * Real.cos (b * t)) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun s ↦ Real.sin ((a + b) * s) / (a + b)) (Real.cos ((a + b) * t)) t := by
      simpa [hab] using ((Real.hasDerivAt_sin ((a + b) * t)).comp t
        ((hasDerivAt_id t).const_mul (a + b))).div_const (a + b)
    have h2 : HasDerivAt (fun s ↦ Real.sin ((a - b) * s) / (a - b)) (Real.cos ((a - b) * t)) t := by
      simpa [hab'] using ((Real.hasDerivAt_sin ((a - b) * t)).comp t
        ((hasDerivAt_id t).const_mul (a - b))).div_const (a - b)
    convert (h1.add h2).div_const 2 using 1
    rw [show (a + b) * t = a * t + b * t by ring, show (a - b) * t = a * t - b * t by ring,
      Real.cos_add, Real.cos_sub]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [mul_neg, Real.sin_neg]; ring

private lemma integral_sin_mul_sin_pi {a b : ℝ} (hab : a - b ≠ 0) (hab' : a + b ≠ 0) :
    ∫ t in -Real.pi..Real.pi, Real.sin (a * t) * Real.sin (b * t) =
      Real.sin ((a - b) * Real.pi) / (a - b) - Real.sin ((a + b) * Real.pi) / (a + b) := by
  have hderiv : ∀ t ∈ Set.uIcc (-Real.pi) Real.pi,
      HasDerivAt (fun s ↦ (Real.sin ((a - b) * s) / (a - b) - Real.sin ((a + b) * s) / (a + b)) / 2)
        (Real.sin (a * t) * Real.sin (b * t)) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun s ↦ Real.sin ((a - b) * s) / (a - b)) (Real.cos ((a - b) * t)) t := by
      simpa [hab] using ((Real.hasDerivAt_sin ((a - b) * t)).comp t
        ((hasDerivAt_id t).const_mul (a - b))).div_const (a - b)
    have h2 : HasDerivAt (fun s ↦ Real.sin ((a + b) * s) / (a + b)) (Real.cos ((a + b) * t)) t := by
      simpa [hab'] using ((Real.hasDerivAt_sin ((a + b) * t)).comp t
        ((hasDerivAt_id t).const_mul (a + b))).div_const (a + b)
    convert (h1.sub h2).div_const 2 using 1
    rw [show (a + b) * t = a * t + b * t by ring, show (a - b) * t = a * t - b * t by ring,
      Real.cos_add, Real.cos_sub]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [mul_neg, Real.sin_neg]; ring

private lemma integral_odd_pi {f : ℝ → ℝ} (hodd : ∀ t, f (-t) = -f t) :
    ∫ t in -Real.pi..Real.pi, f t = 0 := by
  have h := intervalIntegral.integral_comp_neg (a := -Real.pi) (b := Real.pi) f
  simp only [neg_neg, hodd, intervalIntegral.integral_neg] at h
  linarith

private lemma hasSum_nat_pair_of_int {f : ℤ → ℂ} {S : ℂ} (hf : HasSum f S) :
    HasSum (fun n : ℕ ↦ if n = 0 then f 0 else f (n : ℤ) + f (-(n : ℤ))) S := by
  have h1 : Summable (fun n : ℕ ↦ f ((n : ℤ) + 1)) :=
    hf.summable.comp_injective fun _ _ h ↦ by omega
  have h2 : Summable (fun n : ℕ ↦ f (-((n : ℤ) + 1))) :=
    hf.summable.comp_injective fun _ _ h ↦ by omega
  have hS : (∑' n : ℕ, f ((n : ℤ) + 1)) + f 0 + ∑' n : ℕ, f (-((n : ℤ) + 1)) = S := by
    rw [← tsum_of_add_one_of_neg_add_one h1 h2, hf.tsum_eq]
  have hcomb : HasSum (fun n : ℕ ↦ f ((n : ℤ) + 1) + f (-((n : ℤ) + 1))) (S - f 0) := by
    convert h1.hasSum.add h2.hasSum using 1; rw [← hS]; ring
  simpa [Finset.sum_range_one] using
    (hasSum_nat_add_iff' 1 (f := fun n : ℕ ↦ if n = 0 then f 0 else f (n : ℤ) + f (-(n : ℤ)))).mp
      (by simpa [Nat.cast_add, Nat.cast_one] using hcomb)

private lemma liftIoc_eval_Icc {T : ℝ} [Fact (0 < T)] {a : ℝ} {f : ℝ → ℂ}
    (hper : f a = f (a + T)) {s : ℝ} (hs : s ∈ Set.Icc a (a + T)) :
    AddCircle.liftIoc T a f (s : AddCircle T) = f s := by
  rcases hs.1.eq_or_lt with rfl | hgt
  · have hcoe : (a : AddCircle T) = ((a + T : ℝ) : AddCircle T) :=
      (AddCircle.coe_add_period T a).symm
    rw [hcoe, AddCircle.liftIoc_coe_apply ⟨by linarith [(Fact.out : 0 < T)], le_rfl⟩, hper]
  · exact AddCircle.liftIoc_coe_apply ⟨hgt, hs.2⟩

private instance fact_two_pi_pos : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

private instance fact_four_pi_pos : Fact (0 < 4 * Real.pi) := ⟨by positivity⟩

private lemma fourierCoeff_cosFunc {μ : ℝ} (hμ : |μ| < 1) (k : ℤ) :
    AddCircle.fourierCoeff (AddCircle.liftIoc (2 * Real.pi) (-Real.pi)
      (fun s : ℝ ↦ ((1 - Real.cos (μ * s) : ℝ) : ℂ))) k =
      if k = 0 then (kadecCosCoeff μ 0 : ℂ) else ((kadecCosCoeff μ k.natAbs / 2 : ℝ) : ℂ) := by
  rw [AddCircle.fourierCoeff_liftIoc_eq, AddCircle.fourierCoeffOn_eq_integral,
    show -Real.pi + 2 * Real.pi - -Real.pi = 2 * Real.pi by ring,
    show -Real.pi + 2 * Real.pi = Real.pi by ring, one_div, Complex.real_smul]
  have hpt : ∀ s : ℝ, AddCircle.fourier (T := 2 * Real.pi) (-k) (s : AddCircle (2 * Real.pi)) •
      ((1 - Real.cos (μ * s) : ℝ) : ℂ) =
      ((Real.cos ((k : ℝ) * s) * (1 - Real.cos (μ * s)) : ℝ) : ℂ) -
        Complex.I * ((Real.sin ((k : ℝ) * s) * (1 - Real.cos (μ * s)) : ℝ) : ℂ) := fun s ↦ by
    rw [AddCircle.fourier_coe_apply, smul_eq_mul]
    have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hexp : 2 * (Real.pi : ℂ) * Complex.I * (-k : ℤ) * (s : ℂ) / ((2 * Real.pi : ℝ) : ℂ) =
        (-(((k : ℝ) * s : ℝ) : ℂ)) * Complex.I := by push_cast; field_simp [hpi0]
    rw [hexp, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]; push_cast; ring
  simp_rw [hpt]
  have himag : ∫ s in -Real.pi..Real.pi, Real.sin ((k : ℝ) * s) * (1 - Real.cos (μ * s)) = 0 :=
    integral_odd_pi fun s ↦ by simp [mul_neg, Real.sin_neg, Real.cos_neg]
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal, himag,
    Complex.ofReal_zero, mul_zero, sub_zero, ← Complex.ofReal_mul]
  by_cases hk : k = 0
  · subst hk; simp only [↓reduceIte]; congr 1
    simp only [Int.cast_zero, zero_mul, Real.cos_zero, one_mul, kadecCosCoeff_zero]
    by_cases hμ0 : μ = 0
    · subst hμ0; simp
    · have hint_cos :
          ∫ s in -Real.pi..Real.pi, Real.cos (μ * s) = 2 * Real.sin (Real.pi * μ) / μ := by
        have hd : ∀ s ∈ Set.uIcc (-Real.pi) Real.pi,
            HasDerivAt (fun u ↦ Real.sin (μ * u) / μ) (Real.cos (μ * s)) s := fun s _ ↦ by
          simpa [hμ0] using ((Real.hasDerivAt_sin (μ * s)).comp s
            ((hasDerivAt_id s).const_mul μ)).div_const μ
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          (Continuous.intervalIntegrable (by fun_prop) _ _)]
        simp only [mul_neg, Real.sin_neg]; rw [mul_comm μ Real.pi]; ring
      rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const,
        smul_eq_mul, mul_one, hint_cos, Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero hμ0)]
      field_simp [Real.pi_ne_zero, hμ0]; ring
  · simp only [hk, ↓reduceIte]; congr 1
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Int.natAbs_ne_zero.mpr hk)
    rw [hm]
    have hcos_abs : ∀ s : ℝ, Real.cos ((k : ℝ) * s) = Real.cos (((m + 1 : ℕ) : ℝ) * s) := fun s ↦ by
      rcases Int.natAbs_eq k with heq | heq
      · rw [heq, hm]; norm_cast
      · rw [heq, hm]; push_cast; rw [neg_mul, Real.cos_neg]
    simp_rw [hcos_abs, mul_sub, mul_one]
    rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    have hm0 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have h1 : ∫ s in -Real.pi..Real.pi, Real.cos (((m + 1 : ℕ) : ℝ) * s) = 0 := by
      have hd : ∀ s ∈ Set.uIcc (-Real.pi) Real.pi,
          HasDerivAt (fun u ↦ Real.sin (((m + 1 : ℕ) : ℝ) * u) / ((m + 1 : ℕ) : ℝ))
            (Real.cos (((m + 1 : ℕ) : ℝ) * s)) s := fun s _ ↦ by
        have hderiv := ((Real.hasDerivAt_sin (((m + 1 : ℕ) : ℝ) * s)).comp s
          ((hasDerivAt_id s).const_mul ((m + 1 : ℕ) : ℝ))).div_const ((m + 1 : ℕ) : ℝ)
        rwa [mul_one, mul_div_cancel_right₀ _ hm0] at hderiv
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (Continuous.intervalIntegrable (by fun_prop) _ _),
        mul_neg, Real.sin_neg, Real.sin_nat_mul_pi]
      ring
    have hm1 : (1 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast Nat.succ_pos m
    have hadd_ne : ((m + 1 : ℕ) : ℝ) + μ ≠ 0 := by linarith [(abs_lt.mp hμ).1]
    have hsub_ne : ((m + 1 : ℕ) : ℝ) - μ ≠ 0 := by linarith [(abs_lt.mp hμ).2]
    rw [h1, zero_sub, integral_cos_mul_cos_pi hadd_ne hsub_ne,
      show (((m + 1 : ℕ) : ℝ) + μ) * Real.pi = ((m + 1 : ℕ) : ℝ) * Real.pi + Real.pi * μ by ring,
      show (((m + 1 : ℕ) : ℝ) - μ) * Real.pi = ((m + 1 : ℕ) : ℝ) * Real.pi - Real.pi * μ by ring,
      Real.sin_add, Real.sin_sub, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi, kadecCosCoeff_succ,
      show (((m + 1 : ℕ) : ℝ) ^ 2 - μ ^ 2) =
        (((m + 1 : ℕ) : ℝ) + μ) * (((m + 1 : ℕ) : ℝ) - μ) by ring]
    field_simp [Real.pi_ne_zero, hadd_ne, hsub_ne]; ring

/-- **Kadec cosine expansion**: for `|μ| < 1` and `t ∈ [-π, π]`,
`1 - cos(μ t) = ∑'_{n=0}^∞ kadecCosCoeff μ n * cos(n t)`. -/
theorem hasSum_kadecCosCoeff {μ : ℝ} (hμ : |μ| < 1) {t : ℝ}
    (ht : t ∈ Set.Icc (-Real.pi) Real.pi) :
    HasSum (fun n : ℕ ↦ kadecCosCoeff μ n * Real.cos ((n : ℝ) * t)) (1 - Real.cos (μ * t)) := by
  let f : ℝ → ℂ := fun s ↦ ((1 - Real.cos (μ * s) : ℝ) : ℂ)
  have hper : f (-Real.pi) = f (-Real.pi + 2 * Real.pi) := by
    simp [f, show -Real.pi + 2 * Real.pi = Real.pi by ring, mul_neg]
  let F : C(AddCircle (2 * Real.pi), ℂ) :=
    ⟨AddCircle.liftIoc (2 * Real.pi) (-Real.pi) f, AddCircle.liftIoc_continuous hper (by fun_prop)⟩
  have hcoeff : ∀ k : ℤ, AddCircle.fourierCoeff F k =
      if k = 0 then (kadecCosCoeff μ 0 : ℂ) else ((kadecCosCoeff μ k.natAbs / 2 : ℝ) : ℂ) :=
    fourierCoeff_cosFunc hμ
  have hsum_coeff : Summable (AddCircle.fourierCoeff F) := by
    refine Summable.of_norm ?_
    have h1 : 0 < 1 - μ ^ 2 := by nlinarith [abs_lt.mp hμ]
    let C : ℝ := |2 * μ * Real.sin (Real.pi * μ)| / (2 * Real.pi * (1 - μ ^ 2))
    have hnat : Summable (fun n : ℕ ↦ |kadecCosCoeff μ (n + 1)| / 2) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
        (((Real.summable_one_div_nat_pow.mpr one_lt_two).comp_injective
          (fun _ _ h ↦ Nat.succ.inj h)).mul_left C)
      have hn1 : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
      have hn1_sq : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
      have hden_ge : (1 - μ ^ 2) * ((n + 1 : ℕ) : ℝ) ^ 2 ≤ ((n + 1 : ℕ) : ℝ) ^ 2 - μ ^ 2 := by
        nlinarith [sq_nonneg μ]
      simp only [Function.comp_apply, kadecCosCoeff_succ, C]
      rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_pos (mul_pos Real.pi_pos (by nlinarith)), div_div, mul_one_div]
      calc |2 * μ * Real.sin (Real.pi * μ)| / (Real.pi * (((n + 1 : ℕ) : ℝ) ^ 2 - μ ^ 2) * 2)
          ≤ |2 * μ * Real.sin (Real.pi * μ)| /
              (Real.pi * ((1 - μ ^ 2) * ((n + 1 : ℕ) : ℝ) ^ 2) * 2) := by gcongr
        _ = |2 * μ * Real.sin (Real.pi * μ)| / (2 * Real.pi * (1 - μ ^ 2)) /
              ((n + 1 : ℕ) : ℝ) ^ 2 := by field_simp [Real.pi_ne_zero, h1.ne']
    have h_pos : Summable (fun n : ℕ ↦ ‖AddCircle.fourierCoeff F (n : ℤ)‖) := by
      rw [← summable_nat_add_iff 1]
      refine hnat.congr fun n ↦ ?_
      rw [hcoeff _, ite_eq_right_iff.mpr (fun h ↦ absurd h (by positivity)), Complex.norm_real,
        Real.norm_eq_abs, Int.natAbs_natCast, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    have h_neg : Summable (fun n : ℕ ↦ ‖AddCircle.fourierCoeff F (-(n : ℤ))‖) := by
      rw [← summable_nat_add_iff 1]
      refine hnat.congr fun n ↦ ?_
      rw [hcoeff _, ite_eq_right_iff.mpr (fun h ↦ by omega), Complex.norm_real,
        Real.norm_eq_abs, Int.natAbs_neg, Int.natAbs_natCast, abs_div,
        abs_of_pos (two_pos : (0 : ℝ) < 2)]
    exact summable_int_iff_summable_nat_and_neg.mpr ⟨h_pos, h_neg⟩
  have hpt := AddCircle.hasSum_fourier_series_apply_of_summable hsum_coeff (t : AddCircle
      (2 * Real.pi))
  have hFt : F (t : AddCircle (2 * Real.pi)) = f t :=
    liftIoc_eval_Icc hper ⟨ht.1, by linarith [ht.2]⟩
  rw [hFt] at hpt
  have hre := Complex.reCLM.hasSum (hasSum_nat_pair_of_int hpt)
  have hlim : Complex.reCLM (f t) = 1 - Real.cos (μ * t) := by
    rw [Complex.reCLM_apply]; exact Complex.ofReal_re _
  rw [hlim] at hre
  refine hre.congr_fun fun n ↦ ?_
  cases n with
  | zero => simp [hcoeff]
  | succ n =>
    have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hf1 : AddCircle.fourier (T :=
        2 * Real.pi) ((n + 1 : ℕ) : ℤ) (t : AddCircle (2 * Real.pi)) =
        Complex.exp ((((n + 1 : ℕ) : ℝ) * t : ℝ) * Complex.I) := by
      rw [AddCircle.fourier_coe_apply]; congr 1; push_cast; field_simp [hpi0]
    have hf2 : AddCircle.fourier (T :=
        2 * Real.pi) (-((n + 1 : ℕ) : ℤ)) (t : AddCircle (2 * Real.pi)) =
        Complex.exp (-((((n + 1 : ℕ) : ℝ) * t : ℝ) * Complex.I)) := by
      rw [AddCircle.fourier_coe_apply]; congr 1; push_cast; field_simp [hpi0]
    have hcos_id : Complex.exp ((((n + 1 : ℕ) : ℝ) * t : ℝ) * Complex.I) +
        Complex.exp (-((((n + 1 : ℕ) : ℝ) * t : ℝ) * Complex.I)) =
        2 * (Real.cos (((n + 1 : ℕ) : ℝ) * t) : ℂ) := by
      rw [Complex.ofReal_cos, Complex.cos, show (-((((n + 1 : ℕ) : ℝ) * t : ℝ) * Complex.I)) =
        -((((n + 1 : ℕ) : ℝ) * t : ℝ) : ℂ) * Complex.I by ring]; ring
    have hne1 : ((n + 1 : ℕ) : ℤ) ≠ 0 := by positivity
    have hne2 : -((n + 1 : ℕ) : ℤ) ≠ 0 := by omega
    simp only [Nat.succ_ne_zero, ↓reduceIte, hcoeff,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hne1),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hne2), Int.natAbs_natCast, Int.natAbs_neg, smul_eq_mul,
      hf1, hf2]
    rw [← mul_add, hcos_id, show ((kadecCosCoeff μ (n + 1) / 2 : ℝ) : ℂ) *
      (2 * (Real.cos (((n + 1 : ℕ) : ℝ) * t) : ℂ)) =
      ((kadecCosCoeff μ (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * t) : ℝ) : ℂ) by push_cast; ring,
      Complex.reCLM_apply, Complex.ofReal_re]

private def kadecHalfSinExt (μ : ℝ) (s : ℝ) : ℂ :=
  ((if s ≤ Real.pi then Real.sin (μ * s) else Real.sin (μ * (2 * Real.pi - s)) : ℝ) : ℂ)

private lemma continuous_kadecHalfSinExt (μ : ℝ) : Continuous (kadecHalfSinExt μ) :=
  Complex.continuous_ofReal.comp <|
    Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const fun s hs ↦ by
      rw [hs]; congr 1; ring

private lemma continuous_fourier_smul_halfSinExt (μ : ℝ) (k : ℤ) :
    Continuous (fun s : ℝ ↦
      AddCircle.fourier (T := 4 * Real.pi) k (s : AddCircle (4 * Real.pi)) • kadecHalfSinExt μ s) :=
  (((map_continuous (AddCircle.fourier (T := 4 * Real.pi) k)).comp continuous_quotient_mk').smul
    (continuous_kadecHalfSinExt μ))

private lemma fourierCoeff_halfSinExt_even (μ : ℝ) (m : ℤ) :
    AddCircle.fourierCoeff (AddCircle.liftIoc (4 * Real.pi) (-Real.pi) (kadecHalfSinExt μ))
        (2 * m) = 0 := by
  rw [AddCircle.fourierCoeff_liftIoc_eq, AddCircle.fourierCoeffOn_eq_integral,
    show -Real.pi + 4 * Real.pi - -Real.pi = 4 * Real.pi by ring,
    show -Real.pi + 4 * Real.pi = 3 * Real.pi by ring, smul_eq_zero]
  right
  have hcont := continuous_fourier_smul_halfSinExt μ (-(2 * m))
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (-Real.pi) Real.pi)
    (hcont.intervalIntegrable Real.pi (3 * Real.pi))]
  have hcomp := intervalIntegral.integral_comp_add_right
    (f := fun s : ℝ ↦
      AddCircle.fourier (T := 4 * Real.pi) (-(2 * m)) (s : AddCircle (4 * Real.pi)) •
        kadecHalfSinExt μ s) (a := -Real.pi) (b := Real.pi) (2 * Real.pi)
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring,
    show Real.pi + 2 * Real.pi = 3 * Real.pi by ring] at hcomp
  have hneg : ∫ s in -Real.pi..Real.pi,
      AddCircle.fourier (T := 4 * Real.pi) (-(2 * m))
        ((s + 2 * Real.pi : ℝ) : AddCircle (4 * Real.pi)) •
        kadecHalfSinExt μ (s + 2 * Real.pi) =
      -(∫ s in -Real.pi..Real.pi,
        AddCircle.fourier (T := 4 * Real.pi) (-(2 * m)) (s : AddCircle (4 * Real.pi)) •
          kadecHalfSinExt μ s) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
    rw [Set.uIoc_of_le (by linarith [Real.pi_pos])] at hs
    have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hfper : AddCircle.fourier (T := 4 * Real.pi) (-(2 * m))
        ((s + 2 * Real.pi : ℝ) : AddCircle (4 * Real.pi)) =
        AddCircle.fourier (T := 4 * Real.pi) (-(2 * m)) (s : AddCircle (4 * Real.pi)) := by
      simp only [AddCircle.fourier_coe_apply]
      rw [show 2 * (Real.pi : ℂ) * Complex.I * (-(2 * m) : ℤ) * ((s + 2 * Real.pi : ℝ) : ℂ) /
          ((4 * Real.pi : ℝ) : ℂ) =
          2 * (Real.pi : ℂ) * Complex.I * (-(2 * m) : ℤ) * (s : ℂ) / ((4 * Real.pi : ℝ) : ℂ) +
            ((-m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; field_simp [hpi0]; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hgt : ¬ (s + 2 * Real.pi ≤ Real.pi) := by linarith [hs.1, Real.pi_pos]
    rw [hfper, smul_eq_mul, smul_eq_mul]
    simp only [kadecHalfSinExt, hgt, hs.2, ↓reduceIte,
      show μ * (2 * Real.pi - (s + 2 * Real.pi)) = -(μ * s) by ring,
      Real.sin_neg, Complex.ofReal_neg, mul_neg]
  rw [← hcomp, hneg, add_neg_cancel]

private lemma fourierCoeff_halfSinExt_odd (μ : ℝ) {k : ℤ} (hk : Odd k) :
    AddCircle.fourierCoeff (AddCircle.liftIoc (4 * Real.pi) (-Real.pi) (kadecHalfSinExt μ)) k =
      (-Complex.I / (2 * Real.pi : ℂ)) *
        ((∫ s in -Real.pi..Real.pi, Real.sin (((k : ℝ) / 2) * s) * Real.sin (μ * s) : ℝ) : ℂ) := by
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [AddCircle.fourierCoeff_liftIoc_eq, AddCircle.fourierCoeffOn_eq_integral,
    show -Real.pi + 4 * Real.pi - -Real.pi = 4 * Real.pi by ring,
    show -Real.pi + 4 * Real.pi = 3 * Real.pi by ring]
  have hcont := continuous_fourier_smul_halfSinExt μ (-k)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (-Real.pi) Real.pi)
    (hcont.intervalIntegrable Real.pi (3 * Real.pi))]
  have hshift :
      ∫ s in Real.pi..3 * Real.pi,
        AddCircle.fourier (T := 4 * Real.pi) (-k) (s : AddCircle (4 * Real.pi)) •
          kadecHalfSinExt μ s =
      ∫ s in -Real.pi..Real.pi,
        AddCircle.fourier (T := 4 * Real.pi) (-k) (s : AddCircle (4 * Real.pi)) •
          kadecHalfSinExt μ s := by
    have hcomp := intervalIntegral.integral_comp_add_right
      (f := fun s : ℝ ↦ AddCircle.fourier (T := 4 * Real.pi) (-k) (s : AddCircle (4 * Real.pi)) •
        kadecHalfSinExt μ s) (a := -Real.pi) (b := Real.pi) (2 * Real.pi)
    rw [show -Real.pi + 2 * Real.pi = Real.pi by ring,
      show Real.pi + 2 * Real.pi = 3 * Real.pi by ring] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
    rw [Set.uIoc_of_le (by linarith [Real.pi_pos])] at hs
    obtain ⟨m, rfl⟩ := hk
    have hfper : AddCircle.fourier (T := 4 * Real.pi) (-(2 * m + 1))
        ((s + 2 * Real.pi : ℝ) : AddCircle (4 * Real.pi)) =
        -AddCircle.fourier (T := 4 * Real.pi) (-(2 * m + 1)) (s : AddCircle (4 * Real.pi)) := by
      simp only [AddCircle.fourier_coe_apply]
      rw [show 2 * (Real.pi : ℂ) * Complex.I * (-(2 * m + 1) : ℤ) * ((s + 2 * Real.pi : ℝ) : ℂ) /
          ((4 * Real.pi : ℝ) : ℂ) =
          2 * (Real.pi : ℂ) * Complex.I * (-(2 * m + 1) : ℤ) * (s : ℂ) / ((4 * Real.pi : ℝ) : ℂ) +
            ((-m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) + -(Real.pi * Complex.I) by
          push_cast; field_simp [hpi0]; ring,
        Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one,
        Complex.exp_neg, Complex.exp_pi_mul_I]; ring
    have hgt : ¬ (s + 2 * Real.pi ≤ Real.pi) := by linarith [hs.1, Real.pi_pos]
    rw [hfper, smul_eq_mul, smul_eq_mul]
    simp only [kadecHalfSinExt, hgt, hs.2, ↓reduceIte,
      show μ * (2 * Real.pi - (s + 2 * Real.pi)) = -(μ * s) by ring,
      Real.sin_neg, Complex.ofReal_neg]; ring
  rw [hshift]
  have hcongr : ∫ s in -Real.pi..Real.pi,
      AddCircle.fourier (T := 4 * Real.pi) (-k) (s : AddCircle (4 * Real.pi)) •
        kadecHalfSinExt μ s =
      ∫ s in -Real.pi..Real.pi,
        (((Real.cos (((k : ℝ) / 2) * s) * Real.sin (μ * s) : ℝ) : ℂ) -
          Complex.I * ((Real.sin (((k : ℝ) / 2) * s) * Real.sin (μ * s) : ℝ) : ℂ)) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hs
    rw [AddCircle.fourier_coe_apply, smul_eq_mul]
    simp only [kadecHalfSinExt, hs.2, ↓reduceIte]
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (-k : ℤ) * (s : ℂ) / ((4 * Real.pi : ℝ) : ℂ) =
      (-((((k : ℝ) / 2) * s : ℝ) : ℂ)) * Complex.I by push_cast; field_simp [hpi0]; ring,
      Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]; push_cast; ring
  rw [hcongr, intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal,
    integral_odd_pi (fun s ↦ by simp [mul_neg, Real.cos_neg, Real.sin_neg]),
    Complex.ofReal_zero, zero_sub, one_div, Complex.real_smul, Complex.ofReal_inv]
  generalize (∫ s in -Real.pi..Real.pi, Real.sin (((k : ℝ) / 2) * s) * Real.sin (μ * s)) = I
  push_cast; field_simp [hpi0]; ring

private lemma fourierCoeff_halfSinExt_pos_odd {μ : ℝ} (hμ : |μ| < 1 / 2) (n : ℕ) :
    AddCircle.fourierCoeff (AddCircle.liftIoc (4 * Real.pi) (-Real.pi) (kadecHalfSinExt μ))
      (2 * (n : ℤ) + 1) = (-Complex.I / 2) * (kadecSinCoeff μ n : ℂ) := by
  rw [fourierCoeff_halfSinExt_odd μ ⟨n, rfl⟩,
    show ((2 * (n : ℤ) + 1 : ℤ) : ℝ) / 2 = (n : ℝ) + 1 / 2 by push_cast; ring]
  have hsub_ne : (n : ℝ) + 1 / 2 - μ ≠ 0 := by
    linarith [Nat.cast_nonneg (α := ℝ) n, (abs_lt.mp hμ).2]
  have hadd_ne : (n : ℝ) + 1 / 2 + μ ≠ 0 := by
    linarith [Nat.cast_nonneg (α := ℝ) n, (abs_lt.mp hμ).1]
  have hreal : (∫ s in -Real.pi..Real.pi, Real.sin (((n : ℝ) + 1 / 2) * s) * Real.sin (μ * s)) /
      Real.pi = kadecSinCoeff μ n := by
    rw [integral_sin_mul_sin_pi hsub_ne hadd_ne,
      show ((n : ℝ) + 1 / 2 - μ) * Real.pi = (n : ℝ) * Real.pi + (Real.pi / 2 - Real.pi * μ) by
        ring,
      show ((n : ℝ) + 1 / 2 + μ) * Real.pi = (n : ℝ) * Real.pi + (Real.pi * μ + Real.pi / 2) by
        ring,
      Real.sin_add, Real.sin_add, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi,
      Real.sin_pi_div_two_sub, Real.sin_add_pi_div_two, kadecSinCoeff_def,
      zero_mul, zero_add, zero_mul, zero_add]
    have hfrac : 1 / ((n : ℝ) + 1 / 2 - μ) - 1 / ((n : ℝ) + 1 / 2 + μ) =
        2 * μ / (((n : ℝ) + 1 / 2) ^ 2 - μ ^ 2) := by
      rw [div_sub_div _ _ hsub_ne hadd_ne]; congr 1 <;> ring
    have hfactor : ((-1 : ℝ) ^ n * Real.cos (Real.pi * μ)) / ((n : ℝ) + 1 / 2 - μ) -
        ((-1 : ℝ) ^ n * Real.cos (Real.pi * μ)) / ((n : ℝ) + 1 / 2 + μ) =
        (-1 : ℝ) ^ n * Real.cos (Real.pi * μ) *
          (1 / ((n : ℝ) + 1 / 2 - μ) - 1 / ((n : ℝ) + 1 / 2 + μ)) := by ring
    rw [hfactor, hfrac, mul_div_assoc', div_div]; ring
  rw [← hreal]; push_cast; ring

/-- **Kadec half-integer sine expansion**: for `|μ| < 1 / 2` and `t ∈ [-π, π]`,
`sin(μ t) = ∑'_{n=0}^∞ kadecSinCoeff μ n * sin((n + 1/2) t)`. -/
theorem hasSum_kadecSinCoeff {μ : ℝ} (hμ : |μ| < 1 / 2) {t : ℝ}
    (ht : t ∈ Set.Icc (-Real.pi) Real.pi) :
    HasSum (fun n : ℕ ↦ kadecSinCoeff μ n * Real.sin (((n : ℝ) + 1 / 2) * t))
      (Real.sin (μ * t)) := by
  have hg_per : kadecHalfSinExt μ (-Real.pi) = kadecHalfSinExt μ (-Real.pi + 4 * Real.pi) := by
    have hle1 : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
    have hle2 : ¬ (3 * Real.pi ≤ Real.pi) := by linarith [Real.pi_pos]
    simp only [kadecHalfSinExt, show -Real.pi + 4 * Real.pi = 3 * Real.pi by ring,
      hle1, hle2, ↓reduceIte]
    congr 2; ring
  let G : C(AddCircle (4 * Real.pi), ℂ) :=
    ⟨AddCircle.liftIoc (4 * Real.pi) (-Real.pi) (kadecHalfSinExt μ),
      AddCircle.liftIoc_continuous hg_per (continuous_kadecHalfSinExt μ).continuousOn⟩
  have hcoeff_neg_odd : ∀ n : ℕ,
      AddCircle.fourierCoeff G (-(2 * (n : ℤ) + 1)) =
          (Complex.I / 2) * (kadecSinCoeff μ n : ℂ) := fun n ↦ by
    change AddCircle.fourierCoeff (AddCircle.liftIoc (4 * Real.pi) (-Real.pi)
        (kadecHalfSinExt μ)) _ = _
    rw [fourierCoeff_halfSinExt_odd μ ⟨-(n : ℤ) - 1, by ring⟩,
      show ((-(2 * (n : ℤ) + 1) : ℤ) : ℝ) / 2 = -((n : ℝ) + 1 / 2) by push_cast; ring]
    have hneg : ∫ s in -Real.pi..Real.pi, Real.sin (-((n : ℝ) + 1 / 2) * s) * Real.sin (μ * s) =
        -(∫ s in -Real.pi..Real.pi, Real.sin (((n : ℝ) + 1 / 2) * s) * Real.sin (μ * s)) := by
      simp_rw [neg_mul, Real.sin_neg, neg_mul, intervalIntegral.integral_neg]
    have hpos := fourierCoeff_halfSinExt_pos_odd hμ n
    rw [fourierCoeff_halfSinExt_odd μ ⟨n, rfl⟩,
      show ((2 * (n : ℤ) + 1 : ℤ) : ℝ) / 2 = (n : ℝ) + 1 / 2 by push_cast; ring] at hpos
    rw [hneg, Complex.ofReal_neg]; linear_combination -hpos
  have hsum_coeff : Summable (AddCircle.fourierCoeff G) := by
    refine Summable.of_norm ?_
    have h1 : 0 < 1 - 4 * μ ^ 2 := by nlinarith [abs_lt.mp hμ]
    let C : ℝ := |2 * μ * Real.cos (Real.pi * μ)| / (2 * Real.pi * (1 - 4 * μ ^ 2))
    have hnat_odd : Summable (fun n : ℕ ↦ |kadecSinCoeff μ n| / 2) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
        (((Real.summable_one_div_nat_pow.mpr one_lt_two).comp_injective
          (fun _ _ h ↦ Nat.succ.inj h)).mul_left (4 * C))
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hsq_ge : (1 / 4 : ℝ) ≤ ((n : ℝ) + 1 / 2) ^ 2 := by nlinarith
      have hden_ge : (1 - 4 * μ ^ 2) * ((n : ℝ) + 1 / 2) ^ 2 ≤ ((n : ℝ) + 1 / 2) ^ 2 - μ ^ 2 := by
        nlinarith [sq_nonneg μ]
      have hcmp : ((n + 1 : ℕ) : ℝ) ^ 2 ≤ 4 * ((n : ℝ) + 1 / 2) ^ 2 := by push_cast; nlinarith
      simp only [Function.comp_apply, kadecSinCoeff, C]
      rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_pos (mul_pos Real.pi_pos (by nlinarith [sq_nonneg μ])), div_div, mul_one_div]
      calc |2 * μ * Real.cos (Real.pi * μ)| / (Real.pi * (((n : ℝ) + 1 / 2) ^ 2 - μ ^ 2) * 2)
          ≤ |2 * μ * Real.cos (Real.pi * μ)| /
              (Real.pi * ((1 - 4 * μ ^ 2) * ((n : ℝ) + 1 / 2) ^ 2) * 2) := by gcongr
        _ = 4 * (|2 * μ * Real.cos (Real.pi * μ)| / (2 * Real.pi * (1 - 4 * μ ^ 2))) /
              (4 * ((n : ℝ) + 1 / 2) ^ 2) := by field_simp [Real.pi_ne_zero, h1.ne']
        _ ≤ 4 * (|2 * μ * Real.cos (Real.pi * μ)| / (2 * Real.pi * (1 - 4 * μ ^ 2))) /
              ((n + 1 : ℕ) : ℝ) ^ 2 := by gcongr
    have h_pos : Summable (fun n : ℕ ↦ ‖AddCircle.fourierCoeff G (n : ℤ)‖) := by
      refine Summable.even_add_odd ?_ ?_
      · exact summable_zero.congr fun k ↦ by
          change 0 = ‖AddCircle.fourierCoeff (AddCircle.liftIoc (4 * Real.pi) (-Real.pi)
              (kadecHalfSinExt μ))
            ((2 * k : ℕ) : ℤ)‖
          rw [Nat.cast_mul, Nat.cast_ofNat, fourierCoeff_halfSinExt_even, norm_zero]
      · refine hnat_odd.congr fun m ↦ ?_
        change |kadecSinCoeff μ m| / 2 =
          ‖AddCircle.fourierCoeff (AddCircle.liftIoc (4 * Real.pi) (-Real.pi) (kadecHalfSinExt μ))
            ((2 * m + 1 : ℕ) : ℤ)‖
        rw [show ((2 * m + 1 : ℕ) : ℤ) = 2 * (m : ℤ) + 1 by push_cast; rfl,
          fourierCoeff_halfSinExt_pos_odd hμ m, norm_mul, norm_div, norm_neg, Complex.norm_I,
          RCLike.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]; ring
    have h_neg : Summable (fun n : ℕ ↦ ‖AddCircle.fourierCoeff G (-(n : ℤ))‖) := by
      refine Summable.even_add_odd ?_ ?_
      · exact summable_zero.congr fun k ↦ by
          change 0 = ‖AddCircle.fourierCoeff (AddCircle.liftIoc (4 * Real.pi) (-Real.pi)
              (kadecHalfSinExt μ))
            (-((2 * k : ℕ) : ℤ))‖
          rw [show -((2 * k : ℕ) : ℤ) = 2 * (-(k : ℤ)) by push_cast; ring,
            fourierCoeff_halfSinExt_even, norm_zero]
      · refine hnat_odd.congr fun m ↦ ?_
        rw [show -((2 * m + 1 : ℕ) : ℤ) = -(2 * (m : ℤ) + 1) by push_cast; rfl,
          hcoeff_neg_odd m, norm_mul, norm_div, Complex.norm_I, RCLike.norm_ofNat,
          Complex.norm_real, Real.norm_eq_abs]; ring
    exact summable_int_iff_summable_nat_and_neg.mpr ⟨h_pos, h_neg⟩
  have hpt := AddCircle.hasSum_fourier_series_apply_of_summable hsum_coeff (t : AddCircle
      (4 * Real.pi))
  have hGt : G (t : AddCircle (4 * Real.pi)) = (Real.sin (μ * t) : ℂ) := by
    have hev := liftIoc_eval_Icc hg_per ⟨ht.1, by linarith [ht.2, Real.pi_pos]⟩
    simpa [G, kadecHalfSinExt, ht.2] using hev
  rw [hGt] at hpt
  have hpair := hasSum_nat_pair_of_int hpt
  have hodd_inj : Function.Injective (fun n : ℕ ↦ 2 * n + 1) := fun a b h ↦ by
    dsimp only at h; omega
  have hodd_sum : HasSum (fun n : ℕ ↦
      AddCircle.fourierCoeff G ((2 * n + 1 : ℕ) : ℤ) •
        AddCircle.fourier ((2 * n + 1 : ℕ) : ℤ) (t : AddCircle (4 * Real.pi)) +
      AddCircle.fourierCoeff G (-((2 * n + 1 : ℕ) : ℤ)) •
        AddCircle.fourier (-((2 * n + 1 : ℕ) : ℤ)) (t : AddCircle (4 * Real.pi)))
      (Real.sin (μ * t) : ℂ) := by
    have hsub := (hodd_inj.hasSum_iff (f := fun n : ℕ ↦
      if n = 0 then AddCircle.fourierCoeff G 0 • AddCircle.fourier 0 (t : AddCircle (4 * Real.pi))
      else AddCircle.fourierCoeff G (n : ℤ) • AddCircle.fourier (n : ℤ) (t : AddCircle
          (4 * Real.pi)) +
        AddCircle.fourierCoeff G (-(n : ℤ)) • AddCircle.fourier (-(n : ℤ)) (t : AddCircle
            (4 * Real.pi))) ?_).mpr hpair
    · exact hsub.congr_fun fun n ↦ by simp only [Function.comp_apply, Nat.succ_ne_zero, ↓reduceIte]
    · intro m hm
      rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · by_cases hk : k = 0
        · subst hk
          have h0 : AddCircle.fourierCoeff G 0 = 0 := by
            change AddCircle.fourierCoeff (AddCircle.liftIoc (4 * Real.pi) (-Real.pi)
                (kadecHalfSinExt μ))
              (2 * 0) = 0
            exact fourierCoeff_halfSinExt_even μ 0
          simp only [add_zero, ↓reduceIte, h0, zero_smul]
        · have hne : k + k ≠ 0 := by omega
          have h1 : AddCircle.fourierCoeff G ((k + k : ℕ) : ℤ) = 0 := by
            change AddCircle.fourierCoeff (AddCircle.liftIoc (4 * Real.pi) (-Real.pi)
                (kadecHalfSinExt μ))
              ((k + k : ℕ) : ℤ) = 0
            rw [show ((k + k : ℕ) : ℤ) = 2 * (k : ℤ) by push_cast; ring]
            exact fourierCoeff_halfSinExt_even μ k
          have h2 : AddCircle.fourierCoeff G (-((k + k : ℕ) : ℤ)) = 0 := by
            change AddCircle.fourierCoeff (AddCircle.liftIoc (4 * Real.pi) (-Real.pi)
                (kadecHalfSinExt μ))
              (-((k + k : ℕ) : ℤ)) = 0
            rw [show -((k + k : ℕ) : ℤ) = 2 * (-(k : ℤ)) by push_cast; ring]
            exact fourierCoeff_halfSinExt_even μ (-k)
          simp only [hne, ↓reduceIte, h1, h2, zero_smul, add_zero]
      · exact (hm ⟨k, rfl⟩).elim
  have hre := Complex.reCLM.hasSum hodd_sum
  rw [show Complex.reCLM (Real.sin (μ * t) : ℂ) = Real.sin (μ * t) by
    rw [Complex.reCLM_apply]; exact Complex.ofReal_re _] at hre
  refine hre.congr_fun fun n ↦ ?_
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hf1 : AddCircle.fourier (T :=
      4 * Real.pi) ((2 * n + 1 : ℕ) : ℤ) (t : AddCircle (4 * Real.pi)) =
      Complex.exp ((((n : ℝ) + 1 / 2) * t : ℝ) * Complex.I) := by
    rw [AddCircle.fourier_coe_apply]; congr 1; push_cast; field_simp [hpi0]; ring
  have hf2 : AddCircle.fourier (T :=
      4 * Real.pi) (-((2 * n + 1 : ℕ) : ℤ)) (t : AddCircle (4 * Real.pi)) =
      Complex.exp (-((((n : ℝ) + 1 / 2) * t : ℝ) * Complex.I)) := by
    rw [AddCircle.fourier_coe_apply]; congr 1; push_cast; field_simp [hpi0]; ring
  have hsin_id : (-Complex.I / 2) * Complex.exp ((((n : ℝ) + 1 / 2) * t : ℝ) * Complex.I) +
      (Complex.I / 2) * Complex.exp (-((((n : ℝ) + 1 / 2) * t : ℝ) * Complex.I)) =
      (Real.sin (((n : ℝ) + 1 / 2) * t) : ℂ) := by
    rw [Complex.ofReal_sin, Complex.sin, div_eq_mul_inv]
    field_simp [Complex.I_ne_zero]; ring
  have hc1 : AddCircle.fourierCoeff G ((2 * n + 1 : ℕ) : ℤ) =
      (-Complex.I / 2) * (kadecSinCoeff μ n : ℂ) := by
    rw [show ((2 * n + 1 : ℕ) : ℤ) = 2 * (n : ℤ) + 1 by push_cast; rfl]
    exact fourierCoeff_halfSinExt_pos_odd hμ n
  have hc2 : AddCircle.fourierCoeff G (-((2 * n + 1 : ℕ) : ℤ)) =
      (Complex.I / 2) * (kadecSinCoeff μ n : ℂ) := by
    rw [show -((2 * n + 1 : ℕ) : ℤ) = -(2 * (n : ℤ) + 1) by push_cast; rfl]
    exact hcoeff_neg_odd n
  rw [smul_eq_mul, smul_eq_mul, hc1, hc2, hf1, hf2,
    show (-Complex.I / 2) * (kadecSinCoeff μ n : ℂ) *
        Complex.exp ((((n : ℝ) + 1 / 2) * t : ℝ) * Complex.I) +
      (Complex.I / 2) * (kadecSinCoeff μ n : ℂ) *
        Complex.exp (-((((n : ℝ) + 1 / 2) * t : ℝ) * Complex.I)) =
      (kadecSinCoeff μ n : ℂ) *
        ((-Complex.I / 2) * Complex.exp ((((n : ℝ) + 1 / 2) * t : ℝ) * Complex.I) +
          (Complex.I / 2) * Complex.exp (-((((n : ℝ) + 1 / 2) * t : ℝ) * Complex.I))) by ring,
    hsin_id, ← Complex.ofReal_mul, Complex.reCLM_apply, Complex.ofReal_re]

/-- Exact `ℓ¹` sum of Kadec cosine coefficients:
`∑'_{n=0}^∞ |kadecCosCoeff μ n| = 1 - cos(π μ)` for `|μ| < 1`. -/
theorem hasSum_abs_kadecCosCoeff {μ : ℝ} (hμ : |μ| < 1) :
    HasSum (fun n : ℕ ↦ |kadecCosCoeff μ n|) (1 - Real.cos (Real.pi * μ)) := by
  have h := hasSum_kadecCosCoeff hμ ⟨by linarith [Real.pi_pos], le_rfl⟩
  rw [mul_comm μ Real.pi] at h
  exact h.congr_fun fun n ↦ abs_kadecCosCoeff_eq hμ n

/-- Exact `ℓ¹` sum of Kadec half-integer sine coefficients:
`∑'_{n=0}^∞ |kadecSinCoeff μ n| = sin(π |μ|)` for `|μ| < 1 / 2`. -/
theorem hasSum_abs_kadecSinCoeff {μ : ℝ} (hμ : |μ| < 1 / 2) :
    HasSum (fun n : ℕ ↦ |kadecSinCoeff μ n|) (Real.sin (Real.pi * |μ|)) := by
  have h := hasSum_kadecSinCoeff (μ := |μ|) (by rwa [abs_abs]) ⟨by linarith [Real.pi_pos], le_rfl⟩
  rw [mul_comm |μ| Real.pi] at h
  exact h.congr_fun fun n ↦ abs_kadecSinCoeff_eq hμ n

/-- Combined `ℓ¹` Kadec coefficient sum: for `0 ≤ δ < 1 / 2`,
`(∑' n, |kadecCosCoeff δ n|) + (∑' n, |kadecSinCoeff δ n|) = 1 - cos(δ π) + sin(δ π)`. -/
theorem tsum_abs_kadecCosCoeff_add_tsum_abs_kadecSinCoeff {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2) :
    (∑' n : ℕ, |kadecCosCoeff δ n|) + (∑' n : ℕ, |kadecSinCoeff δ n|) =
      1 - Real.cos (δ * Real.pi) + Real.sin (δ * Real.pi) := by
  have habs : |δ| = δ := abs_of_nonneg hδ0
  rw [(hasSum_abs_kadecCosCoeff (by rw [habs]; linarith)).tsum_eq,
    (hasSum_abs_kadecSinCoeff (by rw [habs]; exact hδ1)).tsum_eq, habs, mul_comm Real.pi δ]

end KadecExpansion

/-! ### Bessel synthesis perturbation bound and Kadec's theorems -/

section KadecPerturbation

private lemma finset_synthesis_bound_of_isBesselFamily {ι : Type*}
    {v : ι → Lp ℂ 2 (volume.restrict (Set.Icc (-Real.pi) Real.pi))} {B : ℝ}
    (hv : InnerProductSpace.IsBesselFamily ℂ v B) (s : Finset ι) (c : ι → ℂ) :
    ‖∑ j ∈ s, c j • v j‖ ≤ √B * √(∑ j ∈ s, ‖c j‖ ^ 2) := by
  classical
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  let cs : lp (fun _ : ι ↦ ℂ) 2 := ∑ j ∈ s, lp.single 2 j (c j)
  have hcs_norm : ‖cs‖ = √(∑ j ∈ s, ‖c j‖ ^ 2) := by
    have hn := lp.norm_sum_single (E := fun _ : ι ↦ ℂ) (p := 2) (by rw [h2]; positivity) c s
    rw [h2] at hn
    have hsq : ‖cs‖ ^ 2 = ∑ j ∈ s, ‖c j‖ ^ 2 := by simpa [cs, Real.rpow_two] using hn
    rw [← hsq, Real.sqrt_sq (norm_nonneg cs)]
  rw [← hv.synthesisCLM_sum_single s c, ← hcs_norm]
  exact (hv.synthesisCLM.le_opNorm cs).trans
    (mul_le_mul_of_nonneg_right hv.norm_synthesisCLM_le (norm_nonneg cs))

private def mulBoundedIccPi (φ : ℝ → ℂ) (hφ_cont : Continuous φ) (hφ_le : ∀ u, ‖φ u‖ ≤ 1)
    (g : Lp ℂ 2 (volume.restrict (Set.Icc (-Real.pi) Real.pi))) :
    Lp ℂ 2 (volume.restrict (Set.Icc (-Real.pi) Real.pi)) :=
  ((Lp.memLp g).of_le
    (hφ_cont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable g))
    (Eventually.of_forall fun u ↦ by
      change ‖φ u * g u‖ ≤ ‖g u‖
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right (hφ_le u) (norm_nonneg _)).trans_eq (one_mul _))).toLp _

private lemma coeFn_mulBoundedIccPi (φ : ℝ → ℂ) (hφ_cont : Continuous φ) (hφ_le : ∀ u, ‖φ u‖ ≤ 1)
    (g : Lp ℂ 2 (volume.restrict (Set.Icc (-Real.pi) Real.pi))) :
    (mulBoundedIccPi φ hφ_cont hφ_le g : ℝ → ℂ) =ᵐ[volume.restrict (Set.Icc (-Real.pi) Real.pi)]
      fun u ↦ φ u * g u :=
  MemLp.coeFn_toLp _

private lemma norm_mulBoundedIccPi_le (φ : ℝ → ℂ) (hφ_cont : Continuous φ) (hφ_le : ∀ u, ‖φ u‖ ≤ 1)
    (g : Lp ℂ 2 (volume.restrict (Set.Icc (-Real.pi) Real.pi))) :
    ‖mulBoundedIccPi φ hφ_cont hφ_le g‖ ≤ ‖g‖ := by
  rw [MeasureTheory.Lp.norm_def, MeasureTheory.Lp.norm_def]
  refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top g) ?_
  calc eLpNorm (mulBoundedIccPi φ hφ_cont hφ_le g) 2 (volume.restrict (Set.Icc (-Real.pi) Real.pi))
      = eLpNorm (fun u ↦ φ u * g u) 2 (volume.restrict (Set.Icc (-Real.pi) Real.pi)) :=
        eLpNorm_congr_ae (coeFn_mulBoundedIccPi φ hφ_cont hφ_le g)
    _ ≤ eLpNorm g 2 (volume.restrict (Set.Icc (-Real.pi) Real.pi)) :=
        eLpNorm_mono_ae (hφ_cont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable g))
          (Eventually.of_forall fun u ↦ by
            rw [norm_mul]
            exact (mul_le_mul_of_nonneg_right (hφ_le u) (norm_nonneg _)).trans_eq (one_mul _))

private lemma norm_lp_le_of_ae_bound_IccPi
    {f : Lp ℂ 2 (volume.restrict (Set.Icc (-Real.pi) Real.pi))} {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ᵐ u ∂(volume.restrict (Set.Icc (-Real.pi) Real.pi)), ‖f u‖ ≤ C) :
    ‖f‖ ≤ C * √(2 * Real.pi) := by
  have hnorm_sq : ‖f‖ ^ 2 ≤ (C * √(2 * Real.pi)) ^ 2 := by
    have hre := congrArg (RCLike.re (K := ℂ)) (MeasureTheory.L2.inner_def f f)
    rw [← integral_re (MeasureTheory.L2.integrable_inner f f), inner_self_eq_norm_sq] at hre
    have hint_le : ∫ u in Set.Icc (-Real.pi) Real.pi, RCLike.re (K := ℂ) ⟪f u, f u⟫_ℂ ≤
        ∫ _ in Set.Icc (-Real.pi) Real.pi, C ^ 2 := by
      refine integral_mono_ae ((MeasureTheory.L2.integrable_inner f f).re)
        (integrableOn_const measure_Icc_lt_top.ne) ?_
      filter_upwards [hbound] with u hu
      rw [inner_self_eq_norm_sq]; exact pow_le_pow_left₀ (norm_nonneg _) hu 2
    have hconst : ∫ _ in Set.Icc (-Real.pi) Real.pi, C ^ 2 = (C * √(2 * Real.pi)) ^ 2 := by
      rw [integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
        intervalIntegral.integral_const, smul_eq_mul, mul_pow, Real.sq_sqrt (by positivity)]
      ring
    linarith
  exact le_of_sq_le_sq hnorm_sq (by positivity)

private lemma coeFn_finset_sum_lp {ι : Type*} (s : Finset ι)
    (g : ι → Lp ℂ 2 (volume.restrict (Set.Icc (-Real.pi) Real.pi))) :
    ((∑ j ∈ s, g j : Lp ℂ 2 (volume.restrict (Set.Icc (-Real.pi) Real.pi))) : ℝ → ℂ) =ᵐ[
      volume.restrict (Set.Icc (-Real.pi) Real.pi)] fun u ↦ ∑ j ∈ s, g j u := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume.restrict (Set.Icc (-Real.pi) Real.pi))] with u hu
    simpa using hu
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (g a) (∑ j ∈ s, g j), ih] with u hadd hsum
    rw [hadd, Pi.add_apply, hsum, Finset.sum_insert ha]

private lemma abs_sub_range_sum_le_of_hasSum {f g : ℕ → ℝ} {S T : ℝ}
    (hf : HasSum f S) (hg : HasSum g T) (hfg : ∀ n, |f n| ≤ g n) (N : ℕ) :
    |S - ∑ n ∈ Finset.range N, f n| ≤ T - ∑ n ∈ Finset.range N, g n := by
  have htf := (hasSum_nat_add_iff' N).mpr hf
  have htg := (hasSum_nat_add_iff' N).mpr hg
  rw [← htf.tsum_eq, ← htg.tsum_eq]
  have hsn : Summable (fun n ↦ ‖f (n + N)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun n ↦ by rw [Real.norm_eq_abs]; exact hfg (n + N)) htg.summable
  calc |∑' n, f (n + N)| = ‖∑' n, f (n + N)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' n, ‖f (n + N)‖ := norm_tsum_le_tsum_norm hsn
    _ ≤ ∑' n, g (n + N) :=
        hsn.tsum_le_tsum (fun n ↦ by rw [Real.norm_eq_abs]; exact hfg (n + N)) htg.summable

private lemma kadec_ptwise_tail_bound {ι : Type*} {x t : ι → ℝ} {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 4) (ht : ∀ j, |t j - x j| ≤ δ)
    (s : Finset ι) (c : ι → ℂ) (N : ℕ) {u : ℝ} (hu : u ∈ Set.Icc (-Real.pi) Real.pi) :
    ‖(∑ j ∈ s, c j * (Complex.exp (Complex.I * (x j : ℂ) * (u : ℂ)) -
        Complex.exp (Complex.I * (t j : ℂ) * (u : ℂ)))) -
      (∑ n ∈ Finset.range N,
        ((Real.cos ((n : ℝ) * u) : ℂ) *
            (∑ j ∈ s, c j * (kadecCosCoeff (t j - x j) n : ℂ) *
              Complex.exp (Complex.I * (x j : ℂ) * (u : ℂ))) +
          (-Complex.I * (Real.sin (((n : ℝ) + 1 / 2) * u) : ℂ)) *
            (∑ j ∈ s, c j * (kadecSinCoeff (t j - x j) n : ℂ) *
              Complex.exp (Complex.I * (x j : ℂ) * (u : ℂ)))))‖ ≤
    (∑ j ∈ s, ‖c j‖) *
      (((1 - Real.cos (δ * Real.pi)) - ∑ n ∈ Finset.range N, |kadecCosCoeff δ n|) +
        (Real.sin (δ * Real.pi) - ∑ n ∈ Finset.range N, |kadecSinCoeff δ n|)) := by
  have hsum_cos_δ : HasSum (fun n : ℕ ↦ |kadecCosCoeff δ n|) (1 - Real.cos (δ * Real.pi)) := by
    simpa [abs_of_nonneg hδ0, mul_comm Real.pi δ] using
      hasSum_abs_kadecCosCoeff (μ := δ) (by rw [abs_of_nonneg hδ0]; linarith)
  have hsum_sin_δ : HasSum (fun n : ℕ ↦ |kadecSinCoeff δ n|) (Real.sin (δ * Real.pi)) := by
    simpa [abs_of_nonneg hδ0, mul_comm Real.pi δ] using
      hasSum_abs_kadecSinCoeff (μ := δ) (by rw [abs_of_nonneg hδ0]; linarith)
  have hrearr :
      (∑ j ∈ s, c j * (Complex.exp (Complex.I * (x j : ℂ) * (u : ℂ)) -
          Complex.exp (Complex.I * (t j : ℂ) * (u : ℂ)))) -
      (∑ n ∈ Finset.range N,
        ((Real.cos ((n : ℝ) * u) : ℂ) *
            (∑ j ∈ s, c j * (kadecCosCoeff (t j - x j) n : ℂ) *
              Complex.exp (Complex.I * (x j : ℂ) * (u : ℂ))) +
          (-Complex.I * (Real.sin (((n : ℝ) + 1 / 2) * u) : ℂ)) *
            (∑ j ∈ s, c j * (kadecSinCoeff (t j - x j) n : ℂ) *
              Complex.exp (Complex.I * (x j : ℂ) * (u : ℂ))))) =
      ∑ j ∈ s, c j * Complex.exp (Complex.I * (x j : ℂ) * (u : ℂ)) *
        ((((1 - Real.cos ((t j - x j) * u)) -
            ∑ n ∈ Finset.range N, kadecCosCoeff (t j - x j) n * Real.cos ((n : ℝ) * u) : ℝ) : ℂ) -
          Complex.I * ((Real.sin ((t j - x j) * u) - ∑ n ∈ Finset.range N,
            kadecSinCoeff (t j - x j) n * Real.sin (((n : ℝ) + 1 / 2) * u) : ℝ) : ℂ)) := by
    rw [Finset.sum_add_distrib]
    have hsw1 : ∑ n ∈ Finset.range N, (Real.cos ((n : ℝ) * u) : ℂ) *
          (∑ j ∈ s, c j * (kadecCosCoeff (t j - x j) n : ℂ) *
            Complex.exp (Complex.I * (x j : ℂ) * (u : ℂ))) =
        ∑ j ∈ s, c j * Complex.exp (Complex.I * (x j : ℂ) * (u : ℂ)) *
          ((∑ n ∈ Finset.range N,
            kadecCosCoeff (t j - x j) n * Real.cos ((n : ℝ) * u) : ℝ) : ℂ) := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      push_cast; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ ↦ by ring
    have hsw2 : ∑ n ∈ Finset.range N, (-Complex.I * (Real.sin (((n : ℝ) + 1 / 2) * u) : ℂ)) *
          (∑ j ∈ s, c j * (kadecSinCoeff (t j - x j) n : ℂ) *
            Complex.exp (Complex.I * (x j : ℂ) * (u : ℂ))) =
        ∑ j ∈ s, -(c j * Complex.exp (Complex.I * (x j : ℂ) * (u : ℂ)) * (Complex.I *
          ((∑ n ∈ Finset.range N,
            kadecSinCoeff (t j - x j) n * Real.sin (((n : ℝ) + 1 / 2) * u) : ℝ) : ℂ))) := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      push_cast; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun n _ ↦ by ring
    rw [hsw1, hsw2, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hexp : Complex.exp (Complex.I * (t j : ℂ) * (u : ℂ)) =
        Complex.exp (Complex.I * (x j : ℂ) * (u : ℂ)) *
          ((Real.cos ((t j - x j) * u) : ℂ) + (Real.sin ((t j - x j) * u) : ℂ) * Complex.I) := by
      rw [show Complex.I * (t j : ℂ) * (u : ℂ) =
        Complex.I * (x j : ℂ) * (u : ℂ) + (((t j - x j) * u : ℝ) : ℂ) * Complex.I by
          push_cast; ring,
        Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rw [hexp]; push_cast; ring
  rw [hrearr]
  refine (norm_sum_le s _).trans
    ((Finset.sum_le_sum fun j _ ↦ ?_).trans_eq (Finset.sum_mul _ _ _).symm)
  rw [norm_mul, norm_mul, norm_exp_I_mul_mul, mul_one]
  refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (norm_nonneg _)
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs]
  exact add_le_add
    (abs_sub_range_sum_le_of_hasSum
      (hasSum_kadecCosCoeff ((ht j).trans_lt (by linarith)) hu) hsum_cos_δ
      (fun n ↦ by
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)).trans
          ((mul_one _).le.trans (abs_kadecCosCoeff_le (ht j) (by linarith) n))) N)
    (abs_sub_range_sum_le_of_hasSum
      (hasSum_kadecSinCoeff ((ht j).trans_lt (by linarith)) hu) hsum_sin_δ
      (fun n ↦ by
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)).trans
          ((mul_one _).le.trans (abs_kadecSinCoeff_le (ht j) hδ1.le n))) N)

/-- **Kadec synthesis perturbation bound**: if `{expIccPiLp (x j)}` is a `B`-Bessel family in
`L²([-π, π], ℂ)` and `|t j - x j| ≤ δ` with `0 ≤ δ < 1 / 4`, then every finite linear combination
satisfies
`‖∑ j ∈ s, c j • (expIccPiLp (x j) - expIccPiLp (t j))‖ ≤`
`(1 - cos(δπ) + sin(δπ)) √B √(∑ ‖c j‖²)`. -/
theorem kadec_synthesis_perturbation_bound {ι : Type*} {x t : ι → ℝ} {B δ : ℝ}
    (hv : InnerProductSpace.IsBesselFamily ℂ (fun j ↦ expIccPiLp (x j)) B)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 4) (ht : ∀ j, |t j - x j| ≤ δ)
    (s : Finset ι) (c : ι → ℂ) :
    ‖∑ j ∈ s, c j • (expIccPiLp (x j) - expIccPiLp (t j))‖ ≤
      (1 - Real.cos (δ * Real.pi) + Real.sin (δ * Real.pi)) * √B * √(∑ j ∈ s, ‖c j‖ ^ 2) := by
  let ν : Measure ℝ := volume.restrict (Set.Icc (-Real.pi) Real.pi)
  let L : Lp ℂ 2 ν := ∑ j ∈ s, c j • (expIccPiLp (x j) - expIccPiLp (t j))
  let uCos : ℕ → Lp ℂ 2 ν := fun n ↦
    mulBoundedIccPi (fun u ↦ (Real.cos ((n : ℝ) * u) : ℂ)) (by fun_prop)
      (fun u ↦ by rw [Complex.norm_real]; exact Real.abs_cos_le_one _)
      (∑ j ∈ s, (c j * (kadecCosCoeff (t j - x j) n : ℂ)) • expIccPiLp (x j))
  let uSin : ℕ → Lp ℂ 2 ν := fun n ↦
    mulBoundedIccPi (fun u ↦ -Complex.I * (Real.sin (((n : ℝ) + 1 / 2) * u) : ℂ)) (by fun_prop)
      (fun u ↦ by
        rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real]
        exact Real.abs_sin_le_one _)
      (∑ j ∈ s, (c j * (kadecSinCoeff (t j - x j) n : ℂ)) • expIccPiLp (x j))
  have hsum_cos_δ : HasSum (fun n : ℕ ↦ |kadecCosCoeff δ n|) (1 - Real.cos (δ * Real.pi)) := by
    simpa [abs_of_nonneg hδ0, mul_comm Real.pi δ] using
      hasSum_abs_kadecCosCoeff (μ := δ) (by rw [abs_of_nonneg hδ0]; linarith)
  have hsum_sin_δ : HasSum (fun n : ℕ ↦ |kadecSinCoeff δ n|) (Real.sin (δ * Real.pi)) := by
    simpa [abs_of_nonneg hδ0, mul_comm Real.pi δ] using
      hasSum_abs_kadecSinCoeff (μ := δ) (by rw [abs_of_nonneg hδ0]; linarith)
  have hpart_le : ∀ N : ℕ,
      ‖∑ n ∈ Finset.range N, (uCos n + uSin n)‖ ≤
        (1 - Real.cos (δ * Real.pi) + Real.sin (δ * Real.pi)) * √B * √(∑ j ∈ s, ‖c j‖ ^ 2) := by
    intro N
    have huC : ∀ n, ‖uCos n‖ ≤ |kadecCosCoeff δ n| * √B * √(∑ j ∈ s, ‖c j‖ ^ 2) := fun n ↦ by
      calc ‖uCos n‖
          ≤ ‖∑ j ∈ s, (c j * (kadecCosCoeff (t j - x j) n : ℂ)) • expIccPiLp (x j)‖ :=
            norm_mulBoundedIccPi_le _ _ _ _
        _ ≤ √B * √(∑ j ∈ s, ‖c j * (kadecCosCoeff (t j - x j) n : ℂ)‖ ^ 2) :=
            finset_synthesis_bound_of_isBesselFamily hv s _
        _ ≤ √B * √(∑ j ∈ s, |kadecCosCoeff δ n| ^ 2 * ‖c j‖ ^ 2) := by
            gcongr with j _
            rw [norm_mul, Complex.norm_real, mul_pow, mul_comm (‖c j‖ ^ 2)]
            gcongr; exact abs_kadecCosCoeff_le (ht j) (by linarith) n
        _ = |kadecCosCoeff δ n| * √B * √(∑ j ∈ s, ‖c j‖ ^ 2) := by
            rw [← Finset.mul_sum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (abs_nonneg _)]; ring
    have huS : ∀ n, ‖uSin n‖ ≤ |kadecSinCoeff δ n| * √B * √(∑ j ∈ s, ‖c j‖ ^ 2) := fun n ↦ by
      calc ‖uSin n‖
          ≤ ‖∑ j ∈ s, (c j * (kadecSinCoeff (t j - x j) n : ℂ)) • expIccPiLp (x j)‖ :=
            norm_mulBoundedIccPi_le _ _ _ _
        _ ≤ √B * √(∑ j ∈ s, ‖c j * (kadecSinCoeff (t j - x j) n : ℂ)‖ ^ 2) :=
            finset_synthesis_bound_of_isBesselFamily hv s _
        _ ≤ √B * √(∑ j ∈ s, |kadecSinCoeff δ n| ^ 2 * ‖c j‖ ^ 2) := by
            gcongr with j _
            rw [norm_mul, Complex.norm_real, mul_pow, mul_comm (‖c j‖ ^ 2)]
            gcongr; exact abs_kadecSinCoeff_le (ht j) hδ1.le n
        _ = |kadecSinCoeff δ n| * √B * √(∑ j ∈ s, ‖c j‖ ^ 2) := by
            rw [← Finset.mul_sum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (abs_nonneg _)]; ring
    have h1 : ‖∑ n ∈ Finset.range N, (uCos n + uSin n)‖ ≤
        ∑ n ∈ Finset.range N, (‖uCos n‖ + ‖uSin n‖) :=
      (norm_sum_le (Finset.range N) _).trans (Finset.sum_le_sum fun n _ ↦ norm_add_le _ _)
    have h2 : ∑ n ∈ Finset.range N, (‖uCos n‖ + ‖uSin n‖) ≤
        ((∑ n ∈ Finset.range N, |kadecCosCoeff δ n|) +
          (∑ n ∈ Finset.range N, |kadecSinCoeff δ n|)) * √B * √(∑ j ∈ s, ‖c j‖ ^ 2) := by
      rw [Finset.sum_add_distrib, add_mul, add_mul, Finset.sum_mul, Finset.sum_mul,
        Finset.sum_mul, Finset.sum_mul]
      exact add_le_add (Finset.sum_le_sum fun n _ ↦ huC n) (Finset.sum_le_sum fun n _ ↦ huS n)
    have h3 : ∑ n ∈ Finset.range N, |kadecCosCoeff δ n| ≤ 1 - Real.cos (δ * Real.pi) :=
      hsum_cos_δ.tsum_eq ▸ hsum_cos_δ.summable.sum_le_tsum (Finset.range N) (fun _ _ ↦ abs_nonneg _)
    have h4 : ∑ n ∈ Finset.range N, |kadecSinCoeff δ n| ≤ Real.sin (δ * Real.pi) :=
      hsum_sin_δ.tsum_eq ▸ hsum_sin_δ.summable.sum_le_tsum (Finset.range N) (fun _ _ ↦ abs_nonneg _)
    exact h1.trans (h2.trans (by gcongr))
  have htend : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, (uCos n + uSin n)) atTop (𝓝 L) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    let R : ℕ → ℝ := fun N ↦ (∑ j ∈ s, ‖c j‖) *
      (((1 - Real.cos (δ * Real.pi)) - ∑ n ∈ Finset.range N, |kadecCosCoeff δ n|) +
        (Real.sin (δ * Real.pi) - ∑ n ∈ Finset.range N, |kadecSinCoeff δ n|))
    have hR_tend : Tendsto (fun N ↦ R N * √(2 * Real.pi)) atTop (𝓝 0) := by
      have hc : Tendsto (fun N ↦ (1 - Real.cos (δ * Real.pi)) -
          ∑ n ∈ Finset.range N, |kadecCosCoeff δ n|) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := 1 - Real.cos (δ * Real.pi))).sub
          hsum_cos_δ.tendsto_sum_nat
      have hs : Tendsto (fun N ↦ Real.sin (δ * Real.pi) -
          ∑ n ∈ Finset.range N, |kadecSinCoeff δ n|) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := Real.sin (δ * Real.pi))).sub
          hsum_sin_δ.tendsto_sum_nat
      simpa [R] using ((hc.add hs).const_mul (∑ j ∈ s, ‖c j‖)).mul_const √(2 * Real.pi)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) hR_tend
    have hR_nn : 0 ≤ R N := by
      have h3 := hsum_cos_δ.tsum_eq ▸
        hsum_cos_δ.summable.sum_le_tsum (Finset.range N) (fun _ _ ↦ abs_nonneg _)
      have h4 := hsum_sin_δ.tsum_eq ▸
        hsum_sin_δ.summable.sum_le_tsum (Finset.range N) (fun _ _ ↦ abs_nonneg _)
      exact mul_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (by linarith)
    rw [norm_sub_rev]
    refine norm_lp_le_of_ae_bound_IccPi hR_nn ?_
    have hae_L : (L : ℝ → ℂ) =ᵐ[ν] fun u ↦ ∑ j ∈ s, c j *
        (Complex.exp (Complex.I * (x j : ℂ) * (u : ℂ)) -
          Complex.exp (Complex.I * (t j : ℂ) * (u : ℂ))) := by
      have hall : ∀ j ∈ s, ((c j • (expIccPiLp (x j) - expIccPiLp (t j)) : Lp ℂ 2 ν) : ℝ → ℂ) =ᵐ[ν]
          fun u ↦ c j * (Complex.exp (Complex.I * (x j : ℂ) * (u : ℂ)) -
            Complex.exp (Complex.I * (t j : ℂ) * (u : ℂ))) := fun j _ ↦ by
        filter_upwards [Lp.coeFn_smul (c j) (expIccPiLp (x j) - expIccPiLp (t j)),
          Lp.coeFn_sub (expIccPiLp (x j)) (expIccPiLp (t j)),
          coeFn_expIccPiLp (x j), coeFn_expIccPiLp (t j)] with u hsm hsub hx ht_
        rw [hsm, Pi.smul_apply, hsub, Pi.sub_apply, hx, ht_, smul_eq_mul]
      filter_upwards [coeFn_finset_sum_lp s _, (Finset.eventually_all s).mpr hall] with u hsum hj
      rw [hsum]; exact Finset.sum_congr rfl fun j hjs ↦ hj j hjs
    have hae_part : ((∑ n ∈ Finset.range N, (uCos n + uSin n) : Lp ℂ 2 ν) : ℝ → ℂ) =ᵐ[ν]
        fun u ↦ ∑ n ∈ Finset.range N,
          ((Real.cos ((n : ℝ) * u) : ℂ) *
              (∑ j ∈ s, c j * (kadecCosCoeff (t j - x j) n : ℂ) *
                Complex.exp (Complex.I * (x j : ℂ) * (u : ℂ))) +
            (-Complex.I * (Real.sin (((n : ℝ) + 1 / 2) * u) : ℂ)) *
              (∑ j ∈ s, c j * (kadecSinCoeff (t j - x j) n : ℂ) *
                Complex.exp (Complex.I * (x j : ℂ) * (u : ℂ)))) := by
      have hterm : ∀ n ∈ Finset.range N, ((uCos n + uSin n : Lp ℂ 2 ν) : ℝ → ℂ) =ᵐ[ν] fun u ↦
          (Real.cos ((n : ℝ) * u) : ℂ) *
            (∑ j ∈ s, c j * (kadecCosCoeff (t j - x j) n : ℂ) *
              Complex.exp (Complex.I * (x j : ℂ) * (u : ℂ))) +
          (-Complex.I * (Real.sin (((n : ℝ) + 1 / 2) * u) : ℂ)) *
            (∑ j ∈ s, c j * (kadecSinCoeff (t j - x j) n : ℂ) *
              Complex.exp (Complex.I * (x j : ℂ) * (u : ℂ))) := fun n _ ↦ by
        have hcj : ∀ j ∈ s, (((c j * (kadecCosCoeff (t j - x j) n : ℂ)) • expIccPiLp (x j) :
            Lp ℂ 2 ν) : ℝ → ℂ) =ᵐ[ν] fun u ↦ c j * (kadecCosCoeff (t j - x j) n : ℂ) *
              Complex.exp (Complex.I * (x j : ℂ) * (u : ℂ)) := fun j _ ↦ by
          filter_upwards [Lp.coeFn_smul (c j * (kadecCosCoeff (t j - x j) n : ℂ))
              (expIccPiLp (x j)), coeFn_expIccPiLp (x j)] with u hs hx
          rw [hs, Pi.smul_apply, hx, smul_eq_mul]
        have hsj : ∀ j ∈ s, (((c j * (kadecSinCoeff (t j - x j) n : ℂ)) • expIccPiLp (x j) :
            Lp ℂ 2 ν) : ℝ → ℂ) =ᵐ[ν] fun u ↦ c j * (kadecSinCoeff (t j - x j) n : ℂ) *
              Complex.exp (Complex.I * (x j : ℂ) * (u : ℂ)) := fun j _ ↦ by
          filter_upwards [Lp.coeFn_smul (c j * (kadecSinCoeff (t j - x j) n : ℂ))
              (expIccPiLp (x j)), coeFn_expIccPiLp (x j)] with u hs hx
          rw [hs, Pi.smul_apply, hx, smul_eq_mul]
        filter_upwards [Lp.coeFn_add (uCos n) (uSin n), coeFn_mulBoundedIccPi _ _ _ _,
          coeFn_mulBoundedIccPi _ _ _ _, coeFn_finset_sum_lp s _, coeFn_finset_sum_lp s _,
          (Finset.eventually_all s).mpr hcj, (Finset.eventually_all s).mpr hsj] with
          u hadd hmc hms hsc hss hjc hjs
        rw [hadd, Pi.add_apply, hmc, hms, hsc, hss]
        congr 2 <;> exact Finset.sum_congr rfl (by assumption)
      filter_upwards [coeFn_finset_sum_lp (Finset.range N) _,
        (Finset.eventually_all (Finset.range N)).mpr hterm] with u hsum hn
      rw [hsum]; exact Finset.sum_congr rfl fun n hnr ↦ hn n hnr
    filter_upwards [Lp.coeFn_sub L (∑ n ∈ Finset.range N, (uCos n + uSin n)),
      hae_L, hae_part, ae_restrict_mem measurableSet_Icc] with u hsub hLu hPu hu
    rw [hsub, Pi.sub_apply, hLu, hPu]
    exact kadec_ptwise_tail_bound hδ0 hδ1 ht s c N hu
  exact le_of_tendsto htend.norm (Eventually.of_forall hpart_le)

private lemma kadec_generalized_params {A B δ : ℝ} (hA : 0 < A) (hAB : A ≤ B)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 4)
    (hδ : 1 - Real.cos (δ * Real.pi) + Real.sin (δ * Real.pi) < √(A / B)) :
    let K := 1 - Real.cos (δ * Real.pi) + Real.sin (δ * Real.pi)
    0 ≤ √B * K ∧
    0 + √B * K / √A = √(B / A) * K ∧
    0 + √B * K / √A < 1 ∧
    1 + 0 + √B * K / √B = 2 - Real.cos (δ * Real.pi) + Real.sin (δ * Real.pi) := by
  have hB : 0 < B := hA.trans_le hAB
  have hK : 0 ≤ 1 - Real.cos (δ * Real.pi) + Real.sin (δ * Real.pi) := by
    have h1 : 0 ≤ 1 - Real.cos (δ * Real.pi) := sub_nonneg.mpr (Real.cos_le_one _)
    have h2 : 0 ≤ Real.sin (δ * Real.pi) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
    linarith
  have hθ_eq : 0 + √B * (1 - Real.cos (δ * Real.pi) + Real.sin (δ * Real.pi)) / √A =
      √(B / A) * (1 - Real.cos (δ * Real.pi) + Real.sin (δ * Real.pi)) := by
    rw [zero_add, Real.sqrt_div hB.le A]; ring
  refine ⟨mul_nonneg (Real.sqrt_nonneg B) hK, hθ_eq, ?_, ?_⟩
  · rw [hθ_eq]
    have hprod : √(B / A) * √(A / B) = 1 := by
      rw [← Real.sqrt_mul (div_nonneg hB.le hA.le),
        show B / A * (A / B) = 1 by field_simp [hA.ne', hB.ne'], Real.sqrt_one]
    calc √(B / A) * (1 - Real.cos (δ * Real.pi) + Real.sin (δ * Real.pi))
        < √(B / A) * √(A / B) := mul_lt_mul_of_pos_left hδ (Real.sqrt_pos.mpr (div_pos hB hA))
      _ = 1 := hprod
  · rw [add_zero, mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr hB).ne']; ring

/-- **Generalized Kadec $1/4$-theorem for exponential frames (Balan–Christensen)**:
if `{expIccPiLp (x j)}` is an `(A, B)`-Hilbert frame of `L²([-π, π], ℂ)` and `|t j - x j| ≤ δ`
with `0 ≤ δ < 1 / 4` and `1 - cos(δπ) + sin(δπ) < √(A / B)`, then `{expIccPiLp (t j)}` is a
Hilbert frame with explicit bounds
`A (1 - √(B / A) (1 - cos(δπ) + sin(δπ)))²` and `B (2 - cos(δπ) + sin(δπ))²`. -/
theorem isHilbertFrame_kadec_generalized {ι : Type*} {x t : ι → ℝ} {A B δ : ℝ}
    (hf : InnerProductSpace.IsHilbertFrame ℂ (fun j ↦ expIccPiLp (x j)) A B)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 4)
    (hδ : 1 - Real.cos (δ * Real.pi) + Real.sin (δ * Real.pi) < √(A / B))
    (ht : ∀ j, |t j - x j| ≤ δ) :
    InnerProductSpace.IsHilbertFrame ℂ (fun j ↦ expIccPiLp (t j))
      (A * (1 - √(B / A) * (1 - Real.cos (δ * Real.pi) + Real.sin (δ * Real.pi))) ^ 2)
      (B * (2 - Real.cos (δ * Real.pi) + Real.sin (δ * Real.pi)) ^ 2) := by
  obtain ⟨hA, hAB, _⟩ := InnerProductSpace.isHilbertFrame_iff.mp hf
  obtain ⟨hμ, hθ_eq, hθ, hup⟩ := kadec_generalized_params hA hAB hδ0 hδ1 hδ
  have hres := hf.of_perturbation_synthesis_bound le_rfl hμ hθ fun s c ↦ by
    rw [zero_mul, zero_add, mul_comm (√B)]
    exact kadec_synthesis_perturbation_bound hf.isBesselFamily hδ0 hδ1 ht s c
  rwa [hθ_eq, hup] at hres

/-- **Generalized Kadec $1/4$-theorem for exponential Riesz bases**:
if `{expIccPiLp (x j)}` is an `(A, B)`-Riesz basis of `L²([-π, π], ℂ)` and `|t j - x j| ≤ δ`
with `0 ≤ δ < 1 / 4` and `1 - cos(δπ) + sin(δπ) < √(A / B)`, then `{expIccPiLp (t j)}` is a
Riesz basis with explicit bounds
`A (1 - √(B / A) (1 - cos(δπ) + sin(δπ)))²` and `B (2 - cos(δπ) + sin(δπ))²`. -/
theorem isRieszBasis_kadec_generalized {ι : Type*} {x t : ι → ℝ} {A B δ : ℝ}
    (hb : InnerProductSpace.IsRieszBasis ℂ (fun j ↦ expIccPiLp (x j)) A B)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 4)
    (hδ : 1 - Real.cos (δ * Real.pi) + Real.sin (δ * Real.pi) < √(A / B))
    (ht : ∀ j, |t j - x j| ≤ δ) :
    InnerProductSpace.IsRieszBasis ℂ (fun j ↦ expIccPiLp (t j))
      (A * (1 - √(B / A) * (1 - Real.cos (δ * Real.pi) + Real.sin (δ * Real.pi))) ^ 2)
      (B * (2 - Real.cos (δ * Real.pi) + Real.sin (δ * Real.pi)) ^ 2) := by
  obtain ⟨hA, hAB, _⟩ := InnerProductSpace.isHilbertFrame_iff.mp hb.isHilbertFrame
  obtain ⟨hμ, hθ_eq, hθ, hup⟩ := kadec_generalized_params hA hAB hδ0 hδ1 hδ
  have hres := hb.of_perturbation_synthesis_bound le_rfl hμ hθ fun s c ↦ by
    rw [zero_mul, zero_add, mul_comm (√B)]
    exact kadec_synthesis_perturbation_bound hb.isHilbertFrame.isBesselFamily hδ0 hδ1 ht s c
  rwa [hθ_eq, hup] at hres

/-- Strict inequality `1 - cos(δπ) + sin(δπ) < 1` throughout `[0, 1 / 4)`. -/
theorem kadec_constant_lt_one_of_lt_quarter {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 4) :
    1 - Real.cos (δ * Real.pi) + Real.sin (δ * Real.pi) < 1 := by
  have hlt : Real.sin (δ * Real.pi) < Real.cos (δ * Real.pi) := by
    rw [← Real.sin_pi_div_two_sub]
    exact Real.strictMonoOn_sin
      ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
      ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
      (by nlinarith [Real.pi_pos])
  linarith

/-- **Classical Kadec $1/4$-theorem (Riesz basis form)**: if `t : ℤ → ℝ` satisfies
`|t j - j| ≤ δ < 1 / 4` for all `j : ℤ`, then `{expIccPiLp (t j)}` is a Riesz basis of
`L²([-π, π], ℂ)` with bounds `2π (cos(δπ) - sin(δπ))²` and `2π (2 - cos(δπ) + sin(δπ))²`. -/
theorem isRieszBasis_kadec_quarter {t : ℤ → ℝ} {δ : ℝ} (hδ : δ < 1 / 4)
    (ht : ∀ j : ℤ, |t j - (j : ℝ)| ≤ δ) :
    InnerProductSpace.IsRieszBasis ℂ (fun j : ℤ ↦ expIccPiLp (t j))
      (2 * Real.pi * (Real.cos (δ * Real.pi) - Real.sin (δ * Real.pi)) ^ 2)
      (2 * Real.pi * (2 - Real.cos (δ * Real.pi) + Real.sin (δ * Real.pi)) ^ 2) := by
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans (ht 0)
  have hdiv : (2 * Real.pi) / (2 * Real.pi) = 1 := div_self (by positivity)
  have hres := isRieszBasis_kadec_generalized isRieszBasis_expIccPiLp_int hδ0 hδ
    (by rw [hdiv, Real.sqrt_one]; exact kadec_constant_lt_one_of_lt_quarter hδ0 hδ) ht
  have hlow : 1 - √(2 * Real.pi / (2 * Real.pi)) *
      (1 - Real.cos (δ * Real.pi) + Real.sin (δ * Real.pi)) =
      Real.cos (δ * Real.pi) - Real.sin (δ * Real.pi) := by
    rw [hdiv, Real.sqrt_one]; ring
  rwa [hlow] at hres

/-- **Classical Kadec $1/4$-theorem (Hilbert frame form)**: if `t : ℤ → ℝ` satisfies
`|t j - j| ≤ δ < 1 / 4` for all `j : ℤ`, then `{expIccPiLp (t j)}` is a Hilbert frame of
`L²([-π, π], ℂ)` with bounds `2π (cos(δπ) - sin(δπ))²` and `2π (2 - cos(δπ) + sin(δπ))²`. -/
theorem isHilbertFrame_kadec_quarter {t : ℤ → ℝ} {δ : ℝ} (hδ : δ < 1 / 4)
    (ht : ∀ j : ℤ, |t j - (j : ℝ)| ≤ δ) :
    InnerProductSpace.IsHilbertFrame ℂ (fun j : ℤ ↦ expIccPiLp (t j))
      (2 * Real.pi * (Real.cos (δ * Real.pi) - Real.sin (δ * Real.pi)) ^ 2)
      (2 * Real.pi * (2 - Real.cos (δ * Real.pi) + Real.sin (δ * Real.pi)) ^ 2) :=
  (isRieszBasis_kadec_quarter hδ ht).isHilbertFrame

end KadecPerturbation

/-! ### Sharpness threshold and nonharmonic witnesses -/

section Witnesses

/-- Exact Kadec threshold identity at `δ = 1 / 4`: `1 - cos(π / 4) + sin(π / 4) = 1`. -/
theorem kadec_threshold_quarter :
    1 - Real.cos ((1 / 4 : ℝ) * Real.pi) + Real.sin ((1 / 4 : ℝ) * Real.pi) = 1 := by
  rw [show (1 / 4 : ℝ) * Real.pi = Real.pi / 4 by ring, Real.cos_pi_div_four, Real.sin_pi_div_four]
  ring

/-- Positive witness at `δ = 1 / 8`: the Kadec perturbation constant is strictly below `1`. -/
theorem kadec_constant_one_eighth_lt_one :
    1 - Real.cos ((1 / 8 : ℝ) * Real.pi) + Real.sin ((1 / 8 : ℝ) * Real.pi) < 1 :=
  kadec_constant_lt_one_of_lt_quarter (by norm_num) (by norm_num)

/-- Non-vacuity witness: there exists a genuinely non-uniform frequency sequence `t : ℤ → ℝ`
at displacement `δ = 1 / 8` whose complex exponentials form a Riesz basis of `L²([-π, π], ℂ)`
with the explicit Kadec bounds. -/
theorem exists_nonharmonic_isRieszBasis_kadec_one_eighth :
    ∃ t : ℤ → ℝ,
      (∀ j : ℤ, |t j - (j : ℝ)| = 1 / 8) ∧
      t 1 - t 0 ≠ t 2 - t 1 ∧
      InnerProductSpace.IsRieszBasis ℂ (fun j : ℤ ↦ expIccPiLp (t j))
        (2 * Real.pi * (Real.cos ((1 / 8 : ℝ) * Real.pi) - Real.sin ((1 / 8 : ℝ) * Real.pi)) ^ 2)
        (2 * Real.pi *
          (2 - Real.cos ((1 / 8 : ℝ) * Real.pi) + Real.sin ((1 / 8 : ℝ) * Real.pi)) ^ 2) := by
  classical
  let t : ℤ → ℝ := fun j ↦ (j : ℝ) + if Even j then (1 / 8 : ℝ) else -(1 / 8 : ℝ)
  have ht_eq : ∀ j : ℤ, |t j - (j : ℝ)| = 1 / 8 := fun j ↦ by
    simp only [t, add_sub_cancel_left]
    split_ifs <;> norm_num
  refine ⟨t, ht_eq, ?_, isRieszBasis_kadec_quarter (by norm_num) fun j ↦ (ht_eq j).le⟩
  have h0 : Even (0 : ℤ) := ⟨0, rfl⟩
  have h1 : ¬ Even (1 : ℤ) := by decide
  have h2 : Even (2 : ℤ) := by decide
  simp only [t, h0, h1, h2, ↓reduceIte]
  norm_num

end Witnesses

end Fourier
