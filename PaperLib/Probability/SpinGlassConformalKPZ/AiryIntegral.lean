module

public import PaperLib.Analysis.SpecialFunctions.Airy
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
public import PaperLib.Probability.RandomMatrixUniversality.DysonAiryEdge
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.TemperedDistribution
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Airy Function Decay, Contour Integral, Airy Transform Plancherel, and Analyticity

1. Bessel-K representation (`airyAi_eq_besselK`), positivity, super-exponential decay
   (`exists_airyAi_exp_bound`, `exists_deriv_airyAi_exp_bound`), and Airy kernel integral.
2. Airy contour integral identity on `ℂ` (`airyContour_eq_airyAi`).
3. Airy transform Plancherel isometry and Schrödinger diagonalization.
4. Entire analyticity of half-line Airy transforms of `L²(Ioi s)` functions.
-/

@[expose] public section

open Filter Set MeasureTheory
open scoped Topology ContDiff FourierTransform ComplexInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Bessel-K formula, positivity, monotonicity, decay, and Airy kernel integral -/

/-- **Macdonald Bessel-K representation of `Real.airyAi` on `(0, ∞)`** (DLMF 9.6.1):
`Ai(x) = (1 / π) * √(x / 3) * K_{1/3}((2 / 3) * x^(3/2))` for `x > 0`. -/
theorem airyAi_eq_besselK {x : ℝ} (hx : 0 < x) :
    Real.airyAi x =
      (1 / Real.pi) * Real.sqrt (x / 3) * Real.besselK (1 / 3) ((2 / 3) * x ^ ((3 : ℝ) / 2)) := by
  set u : ℝ := (2 / 3) * x ^ ((3 : ℝ) / 2)
  have hK := Real.two_mul_sin_pi_mul_besselK (1 / 3) (by positivity : 0 < u)
  rw [show Real.pi * (1 / 3 : ℝ) = Real.pi / 3 by ring, Real.sin_pi_div_three,
    show -(1 / 3 : ℝ) = -1 / 3 by ring] at hK
  have hdiff : Real.besselI (-1 / 3) u - Real.besselI (1 / 3) u =
      Real.sqrt 3 / Real.pi * Real.besselK (1 / 3) u := by field_simp [Real.pi_ne_zero]; linarith
  have hsqrt : Real.sqrt x / 3 * Real.sqrt 3 = Real.sqrt (x / 3) := by
    rw [Real.sqrt_div hx.le, eq_div_iff (by positivity : Real.sqrt 3 ≠ 0), mul_assoc,
      Real.mul_self_sqrt (by norm_num)]; ring
  rw [Real.airyAi_eq_besselI hx, hdiff]
  linear_combination (Real.besselK (1 / 3) u / Real.pi) * hsqrt

/-- Strict positivity `0 < Real.airyAi x` for every `x ≥ 0`. -/
theorem airyAi_pos_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 < Real.airyAi x := by
  rcases hx.eq_or_lt with rfl | hx
  · rw [Real.airyAi_zero]
    exact div_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.Gamma_pos_of_pos (by norm_num))
  · rw [airyAi_eq_besselK hx]
    have := Real.besselK_pos (1 / 3) (by positivity : 0 < (2 / 3 : ℝ) * x ^ ((3 : ℝ) / 2))
    have := Real.pi_pos; have := Real.sqrt_pos.mpr (by positivity : 0 < x / 3); positivity

private lemma besselK_le_exp_neg_half_mul (ν : ℝ) {u : ℝ} (hu : 1 ≤ u) :
    Real.besselK ν u ≤ Real.exp (-(u / 2)) * Real.besselK ν (1 / 2) := by
  rw [Real.besselK_def, Real.besselK_def, ← integral_const_mul]
  refine setIntegral_mono_on (Real.integrableOn_exp_neg_mul_cosh_mul_cosh ν (by linarith))
    ((Real.integrableOn_exp_neg_mul_cosh_mul_cosh ν (by norm_num)).const_mul _)
    measurableSet_Ioi fun t _ ↦ ?_
  rw [← mul_assoc, ← Real.exp_add]; exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (by nlinarith [Real.one_le_cosh t])) (Real.cosh_pos _).le

private lemma exp_bound_of_compact_and_tail {f : ℝ → ℝ} (hf : Continuous f) {c s X C₀ : ℝ}
    (hC₀ : 0 < C₀) (htail : ∀ x : ℝ, X < x → |f x| ≤ C₀ * Real.exp (-c * x)) :
    ∃ C > 0, ∀ x : ℝ, s ≤ x → |f x| ≤ C * Real.exp (-c * x) := by
  have hcont : ContinuousOn (fun x : ℝ ↦ |f x| * Real.exp (c * x)) (Set.Icc s X) :=
    (hf.abs.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨max C₀ (max M 1), lt_of_lt_of_le hC₀ (le_max_left _ _), fun x hx ↦ ?_⟩
  by_cases hxX : x ≤ X
  · have hMx : |f x| * Real.exp (c * x) ≤ M := by
      have h1 := hM x ⟨hx, hxX⟩
      rwa [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)] at h1
    calc |f x| = (|f x| * Real.exp (c * x)) * Real.exp (-c * x) := by
          rw [mul_assoc, ← Real.exp_add, show c * x + -c * x = 0 by ring, Real.exp_zero, mul_one]
      _ ≤ max C₀ (max M 1) * Real.exp (-c * x) := mul_le_mul_of_nonneg_right
          (hMx.trans ((le_max_left M 1).trans (le_max_right C₀ _))) (Real.exp_pos _).le
  · exact (htail x (not_le.mp hxX)).trans
      (mul_le_mul_of_nonneg_right (le_max_left C₀ _) (Real.exp_pos _).le)

/-- Super-exponential decay of `Real.airyAi`: for every rate `c > 0` and lower threshold `s : ℝ`,
there exists `C > 0` such that `|Ai(x)| ≤ C * exp (-c * x)` for all `x ≥ s`. -/
theorem exists_airyAi_exp_bound (c s : ℝ) (hc : 0 < c) :
    ∃ C > 0, ∀ x : ℝ, s ≤ x → |Real.airyAi x| ≤ C * Real.exp (-c * x) := by
  set X : ℝ := max (max s 2) ((3 * (c + 1)) ^ 2)
  set K0 : ℝ := (1 / Real.pi) * Real.besselK (1 / 3) (1 / 2)
  have hK0_pos : 0 < K0 := mul_pos (div_pos one_pos Real.pi_pos)
    (Real.besselK_pos (1 / 3) (by norm_num))
  refine exp_bound_of_compact_and_tail Real.continuous_airyAi hK0_pos (s := s) (X := X)
    fun x hxX ↦ ?_
  have hx2 : 2 ≤ x := ((le_max_right s 2).trans (le_max_left _ _)).trans hxX.le
  have hx_pos : 0 < x := by linarith
  have hsqx : 3 * (c + 1) ≤ Real.sqrt x := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ 3 * (c + 1))]
    exact Real.sqrt_le_sqrt ((le_max_right _ _).trans hxX.le)
  have hx32 : x ^ ((3 : ℝ) / 2) = x * Real.sqrt x := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hx_pos, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  set u : ℝ := (2 / 3) * x ^ ((3 : ℝ) / 2)
  have hu1 : 1 ≤ u := by
    have : 1 ≤ Real.sqrt x := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
    dsimp only [u]; rw [hx32]; nlinarith
  have hsqrt_le : Real.sqrt (x / 3) ≤ Real.exp x :=
    ((Real.sqrt_le_sqrt (by nlinarith : x / 3 ≤ x ^ 2)).trans_eq (Real.sqrt_sq hx_pos.le)).trans
      (by linarith [Real.add_one_le_exp x])
  have hexp_le : Real.exp x * Real.exp (-(u / 2)) ≤ Real.exp (-c * x) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
    have hu_eq : u / 2 = (1 / 3) * (x * Real.sqrt x) := by dsimp only [u]; rw [hx32]; ring
    rw [hu_eq]; nlinarith
  rw [abs_of_pos (airyAi_pos_of_nonneg hx_pos.le), airyAi_eq_besselK hx_pos]
  have hpi : 0 ≤ (1 : ℝ) / Real.pi := by positivity
  calc (1 / Real.pi) * Real.sqrt (x / 3) * Real.besselK (1 / 3) u
      ≤ (1 / Real.pi) * Real.exp x * (Real.exp (-(u / 2)) * Real.besselK (1 / 3) (1 / 2)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hsqrt_le hpi)
          (besselK_le_exp_neg_half_mul (1 / 3) hu1)
          (Real.besselK_pos (1 / 3) (by linarith)).le (mul_nonneg hpi (Real.exp_pos x).le)
    _ = K0 * (Real.exp x * Real.exp (-(u / 2))) := by dsimp only [K0]; ring
    _ ≤ K0 * Real.exp (-c * x) := mul_le_mul_of_nonneg_left hexp_le hK0_pos.le

private lemma tendsto_airyAi_atTop : Tendsto Real.airyAi atTop (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := exists_airyAi_exp_bound 1 0 zero_lt_one
  refine squeeze_zero_norm' ?_ (by simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul C)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx; simpa [Real.norm_eq_abs] using hC x hx

private lemma strictMonoOn_deriv_airyAi_Ici :
    StrictMonoOn (deriv Real.airyAi) (Set.Ici (0 : ℝ)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0)
    (Real.contDiff_airyAi.continuous_deriv (by simp)).continuousOn fun x hx ↦ ?_
  rw [interior_Ici] at hx; rw [Real.deriv_deriv_airyAi x]
  exact mul_pos hx (airyAi_pos_of_nonneg hx.le)

/-- Strict negativity `deriv Real.airyAi x < 0` for every `x ≥ 0`. -/
theorem deriv_airyAi_neg_of_nonneg {x : ℝ} (hx : 0 ≤ x) : deriv Real.airyAi x < 0 := by
  by_contra h
  have h1 : 0 < deriv Real.airyAi (x + 1) := lt_of_le_of_lt (not_lt.mp h)
    (strictMonoOn_deriv_airyAi_Ici (mem_Ici.mpr hx) (mem_Ici.mpr (by linarith)) (by linarith))
  have hmono : ∀ y : ℝ, x + 1 ≤ y → Real.airyAi (x + 1) ≤ Real.airyAi y := fun y hy ↦
    monotoneOn_of_deriv_nonneg (convex_Ici (x + 1)) Real.continuous_airyAi.continuousOn
      Real.differentiable_airyAi.differentiableOn (fun z hz ↦ by
        rw [interior_Ici] at hz
        exact (h1.trans (strictMonoOn_deriv_airyAi_Ici (mem_Ici.mpr (by linarith))
          (mem_Ici.mpr (by linarith [mem_Ioi.mp hz])) (mem_Ioi.mp hz))).le)
      (mem_Ici.mpr le_rfl) (mem_Ici.mpr hy) hy
  have hle := ge_of_tendsto tendsto_airyAi_atTop ((eventually_ge_atTop (x + 1)).mono hmono)
  linarith [airyAi_pos_of_nonneg (by linarith : 0 ≤ x + 1)]

/-- `Real.airyAi` is antitone (monotonically decreasing) on `[0, ∞)`. -/
theorem antitoneOn_airyAi_Ici : AntitoneOn Real.airyAi (Set.Ici (0 : ℝ)) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0) Real.continuous_airyAi.continuousOn
    Real.differentiable_airyAi.differentiableOn fun x hx ↦ ?_
  rw [interior_Ici] at hx; exact (deriv_airyAi_neg_of_nonneg (mem_Ioi.mp hx).le).le

private lemma abs_deriv_airyAi_le_airyAi_sub_one {x : ℝ} (hx : 1 ≤ x) :
    |deriv Real.airyAi x| ≤ Real.airyAi (x - 1) := by
  obtain ⟨ξ, ⟨_, hξx⟩, hslope⟩ := exists_deriv_eq_slope Real.airyAi (by linarith : x - 1 < x)
    Real.continuous_airyAi.continuousOn Real.differentiable_airyAi.differentiableOn
  have := strictMonoOn_deriv_airyAi_Ici (mem_Ici.mpr (by linarith)) (mem_Ici.mpr (by linarith)) hξx
  rw [abs_of_neg (deriv_airyAi_neg_of_nonneg (by linarith))]
  rw [show x - (x - 1) = 1 by ring, div_one] at hslope
  linarith [airyAi_pos_of_nonneg (by linarith : 0 ≤ x)]

/-- Super-exponential decay of `deriv Real.airyAi`: for every rate `c > 0` and lower threshold
`s : ℝ`, there exists `C > 0` such that `|Ai'(x)| ≤ C * exp (-c * x)` for all `x ≥ s`. -/
theorem exists_deriv_airyAi_exp_bound (c s : ℝ) (hc : 0 < c) :
    ∃ C > 0, ∀ x : ℝ, s ≤ x → |deriv Real.airyAi x| ≤ C * Real.exp (-c * x) := by
  obtain ⟨C₁, hC₁, hAi⟩ := exists_airyAi_exp_bound c 0 hc
  refine exp_bound_of_compact_and_tail (Real.contDiff_airyAi.continuous_deriv (by simp))
    (mul_pos hC₁ (Real.exp_pos c)) (s := s) (X := max s 1) fun x hx1 ↦ ?_
  have hx_ge1 : 1 ≤ x := (le_max_right s 1).trans hx1.le
  calc |deriv Real.airyAi x| ≤ Real.airyAi (x - 1) := abs_deriv_airyAi_le_airyAi_sub_one hx_ge1
    _ ≤ |Real.airyAi (x - 1)| := le_abs_self _
    _ ≤ C₁ * Real.exp (-c * (x - 1)) := hAi (x - 1) (by linarith)
    _ = C₁ * Real.exp c * Real.exp (-c * x) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma tendsto_shift_airyKernel_atTop (x y : ℝ) :
    Tendsto (fun L : ℝ ↦ (airyKernel ((x + L : ℝ) : ℂ) ((y + L : ℝ) : ℂ)).re) atTop (𝓝 0) := by
  obtain ⟨C₁, _, hAi⟩ := exists_airyAi_exp_bound 1 (min x y) zero_lt_one
  obtain ⟨C₂, _, hdAi⟩ := exists_deriv_airyAi_exp_bound 1 (min x y) zero_lt_one
  have hshift {f : ℝ → ℝ} {C a : ℝ} (hf : ∀ u, min x y ≤ u → |f u| ≤ C * Real.exp (-1 * u))
      (ha : min x y ≤ a) : Tendsto (fun L : ℝ ↦ f (a + L)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      (by simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (C * Real.exp (-a)))
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with L hL
    have hb := hf (a + L) (by linarith)
    rw [show -(1 : ℝ) * (a + L) = -a + -L by ring, Real.exp_add, ← mul_assoc] at hb
    rwa [Real.norm_eq_abs]
  by_cases hxy : x = y
  · subst hxy
    rw [show (fun L : ℝ ↦ (airyKernel ((x + L : ℝ) : ℂ) ((x + L : ℝ) : ℂ)).re) =
        fun L : ℝ ↦ deriv Real.airyAi (x + L) ^ 2 - (x + L) * Real.airyAi (x + L) ^ 2 from
      funext fun L ↦ by rw [airyKernel_ofReal_diag, Complex.ofReal_re]]
    have h1 : Tendsto (fun L : ℝ ↦ deriv Real.airyAi (x + L) ^ 2) atTop (𝓝 0) := by
      simpa using (hshift hdAi (min_le_left x x)).pow 2
    have h2 : Tendsto (fun L : ℝ ↦ (x + L) * Real.airyAi (x + L) ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_
        (by simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (C₁ ^ 2 * Real.exp (-x)))
      filter_upwards [eventually_ge_atTop (max 0 (-x))] with L hL
      have hxL0 : 0 ≤ x + L := by linarith [(le_max_right (0 : ℝ) (-x)).trans hL]
      have hL0 : 0 ≤ L := (le_max_left (0 : ℝ) (-x)).trans hL
      have hsq : Real.airyAi (x + L) ^ 2 ≤ C₁ ^ 2 * Real.exp (-(2 * (x + L))) := by
        have hsq1 := pow_le_pow_left₀ (abs_nonneg _)
          (hAi (x + L) (by simp only [min_self]; linarith)) 2
        rw [sq_abs, mul_pow, ← Real.exp_natCast_mul,
          show ((2 : ℕ) : ℝ) * (-1 * (x + L)) = -(2 * (x + L)) by push_cast; ring] at hsq1
        exact hsq1
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hxL0, abs_of_nonneg (sq_nonneg _)]
      calc (x + L) * Real.airyAi (x + L) ^ 2
          ≤ Real.exp (x + L) * (C₁ ^ 2 * Real.exp (-(2 * (x + L)))) := mul_le_mul
            (by linarith [Real.add_one_le_exp (x + L)]) hsq (sq_nonneg _) (Real.exp_pos _).le
        _ = C₁ ^ 2 * Real.exp (-x) * Real.exp (-L) := by
            rw [mul_left_comm, ← Real.exp_add, mul_assoc, ← Real.exp_add]; congr 2; ring
    simpa using h1.sub h2
  · rw [show (fun L : ℝ ↦ (airyKernel ((x + L : ℝ) : ℂ) ((y + L : ℝ) : ℂ)).re) =
        fun L : ℝ ↦ (Real.airyAi (x + L) * deriv Real.airyAi (y + L) -
          deriv Real.airyAi (x + L) * Real.airyAi (y + L)) / (x - y) from funext fun L ↦ by
        rw [airyKernel_ofReal_of_ne (by intro h; apply hxy; linarith), Complex.ofReal_re,
          add_sub_add_right_eq_sub]]
    simpa using (((hshift hAi (min_le_left x y)).mul (hshift hdAi (min_le_right x y))).sub
      ((hshift hdAi (min_le_left x y)).mul (hshift hAi (min_le_right x y)))).div_const (x - y)

/-- **Half-line integral representation of the real Airy kernel**: for all `x, y : ℝ`,
`(airyKernel x y).re = ∫ t in Ioi 0, Ai(x + t) * Ai(y + t)`. -/
theorem re_airyKernel_ofReal_eq_integral (x y : ℝ) :
    (airyKernel (x : ℂ) (y : ℂ)).re =
      ∫ t in Set.Ioi (0 : ℝ), Real.airyAi (x + t) * Real.airyAi (y + t) := by
  obtain ⟨Cx, _, hCx⟩ := exists_airyAi_exp_bound 1 x zero_lt_one
  obtain ⟨Cy, _, hCy⟩ := exists_airyAi_exp_bound 1 y zero_lt_one
  have hint : IntegrableOn (fun t : ℝ ↦ Real.airyAi (x + t) * Real.airyAi (y + t)) (Set.Ioi 0) := by
    refine ((integrableOn_exp_mul_Ioi (a := -2) (by norm_num) 0).const_mul
      (Cx * Cy * Real.exp (-x - y))).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    rw [Real.norm_eq_abs, abs_mul]
    calc |Real.airyAi (x + t)| * |Real.airyAi (y + t)|
        ≤ (Cx * Real.exp (-1 * (x + t))) * (Cy * Real.exp (-1 * (y + t))) := mul_le_mul
          (hCx (x + t) (by linarith)) (hCy (y + t) (by linarith)) (abs_nonneg _) (by positivity)
      _ = (Cx * Cy * Real.exp (-x - y)) * Real.exp (-2 * t) := by
          rw [mul_assoc (Cx * Cy), ← Real.exp_add, mul_mul_mul_comm, ← Real.exp_add]; congr 2; ring
  have hlim2 : Tendsto (fun L : ℝ ↦ ∫ t in (0 : ℝ)..L, Real.airyAi (x + t) * Real.airyAi (y + t))
      atTop (𝓝 (airyKernel (x : ℂ) (y : ℂ)).re) := by
    rw [show (fun L : ℝ ↦ ∫ t in (0 : ℝ)..L, Real.airyAi (x + t) * Real.airyAi (y + t)) =
        fun L : ℝ ↦ (airyKernel (x : ℂ) (y : ℂ)).re -
          (airyKernel ((x + L : ℝ) : ℂ) ((y + L : ℝ) : ℂ)).re from
      funext fun L ↦ (re_airyKernel_ofReal_sub_shift_eq_intervalIntegral x y L).symm]
    simpa using tendsto_const_nhds.sub (tendsto_shift_airyKernel_atTop x y)
  exact tendsto_nhds_unique hlim2 (intervalIntegral_tendsto_integral_Ioi (0 : ℝ) hint tendsto_id)

/-! ### 2. Airy contour integral representation on `ℂ` -/

/-- The shifted cubic Fourier contour integral representation of the Airy function,
`(2π)⁻¹ ∫_ℝ exp(i * ((t + i η)^3 / 3 + z * (t + i η))) dt`. -/
noncomputable def airyContour (η : ℝ) (z : ℂ) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ, Complex.exp (Complex.I *
    (((t : ℂ) + Complex.I * (η : ℂ)) ^ 3 / 3 + z * ((t : ℂ) + Complex.I * (η : ℂ))))

/-- Definitional unfolding of `airyContour`. -/
theorem airyContour_def (η : ℝ) (z : ℂ) :
    airyContour η z = (2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ, Complex.exp (Complex.I *
      (((t : ℂ) + Complex.I * (η : ℂ)) ^ 3 / 3 + z * ((t : ℂ) + Complex.I * (η : ℂ)))) := rfl

private abbrev shiftZ (η t : ℝ) : ℂ := (t : ℂ) + Complex.I * (η : ℂ)

private noncomputable def airyContourIntegrand (η : ℝ) (z : ℂ) (t : ℝ) : ℂ :=
  Complex.exp (Complex.I * (shiftZ η t ^ 3 / 3 + z * shiftZ η t))

private lemma continuous_airyContourIntegrand (η : ℝ) (z : ℂ) :
    Continuous (airyContourIntegrand η z) := by unfold airyContourIntegrand shiftZ; fun_prop

/-- Complex conjugation symmetry `airyContour η (conj z) = conj (airyContour η z)`. -/
@[simp]
theorem airyContour_conj (η : ℝ) (z : ℂ) :
    airyContour η (starRingEnd ℂ z) = starRingEnd ℂ (airyContour η z) := by
  rw [airyContour_def, airyContour_def, map_mul, map_inv₀, map_mul, map_ofNat, Complex.conj_ofReal,
    ← integral_conj]
  congr 1; change ∫ t : ℝ, airyContourIntegrand η (starRingEnd ℂ z) t = _
  have hneg : (∫ t : ℝ, airyContourIntegrand η (starRingEnd ℂ z) (-t)) =
      ∫ t : ℝ, airyContourIntegrand η (starRingEnd ℂ z) t := by
    simpa using Measure.integral_comp_mul_left (airyContourIntegrand η (starRingEnd ℂ z)) (-1)
  rw [← hneg]; refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  dsimp only [airyContourIntegrand, shiftZ]; rw [← Complex.exp_conj]; congr 1
  simp only [map_mul, map_add, map_div₀, map_pow, map_ofNat, Complex.conj_I, Complex.conj_ofReal,
    Complex.ofReal_neg]
  ring

private lemma re_I_mul_add_mul_I_cube_div_three (a b : ℝ) :
    (Complex.I * (((a : ℂ) + (b : ℂ) * Complex.I) ^ 3 / 3)).re = -a ^ 2 * b + b ^ 3 / 3 := by
  have hc : ((a : ℂ) + (b : ℂ) * Complex.I) ^ 3 / 3 =
      (((a ^ 3 - 3 * a * b ^ 2) / 3 : ℝ) : ℂ) +
        (((3 * a ^ 2 * b - b ^ 3) / 3 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring_nf; simp only [Complex.I_sq, Complex.I_pow_three]; ring
  rw [hc, Complex.I_mul_re, Complex.add_im, Complex.ofReal_im, Complex.mul_I_im,
    Complex.ofReal_re]; ring

private lemma airyContour_exponent_re (η : ℝ) (z : ℂ) (t : ℝ) :
    (Complex.I * (shiftZ η t ^ 3 / 3 + z * shiftZ η t)).re =
      -η * t ^ 2 + η ^ 3 / 3 - z.re * η - z.im * t := by
  dsimp only [shiftZ]
  rw [mul_add, Complex.add_re, mul_comm Complex.I (η : ℂ), re_I_mul_add_mul_I_cube_div_three,
    Complex.I_mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.mul_I_re, Complex.mul_I_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma norm_airyContourIntegrand_le {η : ℝ} (hη : 0 < η) (z : ℂ) (t : ℝ) :
    ‖airyContourIntegrand η z t‖ ≤
      Real.exp (η ^ 3 / 3 - z.re * η + z.im ^ 2 / (2 * η)) * Real.exp (-(η / 2) * t ^ 2) := by
  dsimp only [airyContourIntegrand]; rw [Complex.norm_exp, airyContour_exponent_re, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hsq : 0 ≤ (η * t + z.im) ^ 2 / (2 * η) := div_nonneg (sq_nonneg _) (by positivity)
  have hid : -η * t ^ 2 - z.im * t =
      -(η / 2) * t ^ 2 + z.im ^ 2 / (2 * η) - (η * t + z.im) ^ 2 / (2 * η) := by
    field_simp [hη.ne']; ring
  linarith

private lemma norm_airyContourIntegrand_ball_le {η R : ℝ} (hη : 0 < η) {w : ℂ} (hw : ‖w‖ ≤ R)
    (t : ℝ) : ‖airyContourIntegrand η w t‖ ≤
      Real.exp (η ^ 3 / 3 + R * η + R ^ 2 / (2 * η)) * Real.exp (-(η / 2) * t ^ 2) := by
  refine (norm_airyContourIntegrand_le hη w t).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le)
  have hre : |w.re| ≤ R := (Complex.abs_re_le_norm w).trans hw
  have him : |w.im| ≤ R := (Complex.abs_im_le_norm w).trans hw
  have h1 : -w.re * η ≤ R * η := by nlinarith [(abs_le.mp hre).1]
  have h2 : w.im ^ 2 / (2 * η) ≤ R ^ 2 / (2 * η) :=
    div_le_div_of_nonneg_right (by nlinarith [(abs_le.mp him).1, (abs_le.mp him).2]) (by positivity)
  linarith

private lemma norm_le_of_mem_ball_one {z w : ℂ} (hw : w ∈ Metric.ball z 1) : ‖w‖ ≤ ‖z‖ + 1 := by
  have h1 := Metric.mem_ball.mp hw; rw [dist_eq_norm] at h1; linarith [norm_sub_norm_le w z]

private lemma integrable_pow_abs_mul_exp_neg_sq {b : ℝ} (hb : 0 < b) (n : ℕ) :
    Integrable (fun t : ℝ ↦ |t| ^ n * Real.exp (-b * t ^ 2)) := by
  refine ((integrable_rpow_mul_exp_neg_mul_sq hb (s := (n : ℝ))
    (by linarith [Nat.cast_nonneg (α := ℝ) n])).norm).congr (Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [Real.norm_eq_abs, abs_mul, Real.rpow_natCast, abs_pow, abs_of_pos (Real.exp_pos _)]

private lemma add_pow_le_two_pow_mul_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) :
    (a + b) ^ n ≤ 2 ^ n * (a ^ n + b ^ n) := by
  have h : a + b ≤ 2 * max a b := by linarith [le_max_left a b, le_max_right a b]
  calc (a + b) ^ n ≤ (2 * max a b) ^ n := pow_le_pow_left₀ (by linarith) h n
    _ = 2 ^ n * max a b ^ n := mul_pow 2 (max a b) n
    _ ≤ 2 ^ n * (a ^ n + b ^ n) := mul_le_mul_of_nonneg_left (by
        rcases le_total a b with hab | hba
        · rw [max_eq_right hab]; exact le_add_of_nonneg_left (pow_nonneg ha n)
        · rw [max_eq_left hba]; exact le_add_of_nonneg_right (pow_nonneg hb n)) (by positivity)

private lemma norm_shiftZ_le {η : ℝ} (hη : 0 ≤ η) (t : ℝ) : ‖shiftZ η t‖ ≤ |t| + η :=
  (norm_add_le _ _).trans_eq (by
    rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hη])

private lemma norm_shiftZ_sq_le {η b : ℝ} (hη : 0 ≤ η) (hb : η ≤ b) (t : ℝ) :
    ‖shiftZ η t‖ ^ 2 ≤ 4 * (|t| ^ 2 + b ^ 2) := by
  have hle : ‖shiftZ η t‖ ≤ |t| + b := (norm_shiftZ_le hη t).trans (by linarith)
  have h1 := (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans
    (add_pow_le_two_pow_mul_add (abs_nonneg t) (by linarith) 2)
  linarith [sq_abs t]

private lemma integrable_pow_mul_airyContourIntegrand {η : ℝ} (hη : 0 < η) (z : ℂ) (n : ℕ) :
    Integrable (fun t : ℝ ↦ shiftZ η t ^ n * airyContourIntegrand η z t) := by
  set C : ℝ := Real.exp (η ^ 3 / 3 - z.re * η + z.im ^ 2 / (2 * η))
  have hdom := ((integrable_pow_abs_mul_exp_neg_sq (half_pos hη) n).add
    ((integrable_exp_neg_mul_sq (half_pos hη)).const_mul (η ^ n))).const_mul (2 ^ n * C)
  have hcont : Continuous fun t : ℝ ↦ shiftZ η t ^ n * airyContourIntegrand η z t :=
    ((Complex.continuous_ofReal.add continuous_const).pow n).mul
      (continuous_airyContourIntegrand η z)
  refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
  rw [norm_mul, norm_pow]
  have hp := (pow_le_pow_left₀ (norm_nonneg _) (norm_shiftZ_le hη.le t) n).trans
    (add_pow_le_two_pow_mul_add (abs_nonneg t) hη.le n)
  calc _ ≤ (2 ^ n * (|t| ^ n + η ^ n)) * (C * Real.exp (-(η / 2) * t ^ 2)) :=
        mul_le_mul hp (norm_airyContourIntegrand_le hη z t) (norm_nonneg _) (by positivity)
    _ = _ := by dsimp only [Pi.add_apply]; ring

private lemma hasDerivAt_airyContourIntegrand_z (η : ℝ) (z : ℂ) (t : ℝ) :
    HasDerivAt (fun w : ℂ ↦ airyContourIntegrand η w t)
      (Complex.I * shiftZ η t * airyContourIntegrand η z t) z := by
  dsimp only [airyContourIntegrand]
  have hlin : HasDerivAt (fun w : ℂ ↦ w * shiftZ η t) (shiftZ η t) z := by
    simpa using (hasDerivAt_id z).mul_const (shiftZ η t)
  exact (((hlin.const_add _).const_mul Complex.I).cexp).congr_deriv (by ring)

private lemma hasDerivAt_airyContourIntegrand_t (η : ℝ) (z : ℂ) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ airyContourIntegrand η z u)
      (Complex.I * (shiftZ η t ^ 2 + z) * airyContourIntegrand η z t) t := by
  dsimp only [airyContourIntegrand]
  have hw : HasDerivAt (fun u : ℝ ↦ shiftZ η u) 1 t := by
    simpa using ((hasDerivAt_id t).ofReal_comp).add_const (Complex.I * (η : ℂ))
  have hcub := ((hw.pow 3).div_const 3).congr_deriv
    (by ring : 3 * shiftZ η t ^ 2 * 1 / 3 = shiftZ η t ^ 2)
  have hlin : HasDerivAt (fun u : ℝ ↦ z * shiftZ η u) z t := by simpa using hw.const_mul z
  exact (((hcub.fun_add hlin).const_mul Complex.I).cexp).congr_deriv
    (by dsimp only [Pi.pow_apply]; ring)

private lemma hasDerivAt_airyContour {η : ℝ} (hη : 0 < η) (z : ℂ) :
    HasDerivAt (airyContour η)
      ((2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ, Complex.I * shiftZ η t * airyContourIntegrand η z t) z := by
  set C : ℝ := Real.exp (η ^ 3 / 3 + (‖z‖ + 1) * η + (‖z‖ + 1) ^ 2 / (2 * η))
  let bound : ℝ → ℝ := fun t ↦
    C * (|t| * Real.exp (-(η / 2) * t ^ 2) + η * Real.exp (-(η / 2) * t ^ 2))
  have hb_int : Integrable bound := (((integrable_pow_abs_mul_exp_neg_sq (half_pos hη) 1).congr
    (Eventually.of_forall fun t ↦ by simp)).add
    ((integrable_exp_neg_mul_sq (half_pos hη)).const_mul η)).const_mul C
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (s := Metric.ball z 1) (F := fun w (t : ℝ) ↦ airyContourIntegrand η w t)
    (F' := fun w (t : ℝ) ↦ Complex.I * shiftZ η t * airyContourIntegrand η w t)
    (bound := bound) (Metric.ball_mem_nhds z zero_lt_one)
    (Eventually.of_forall fun w ↦ (continuous_airyContourIntegrand η w).aestronglyMeasurable)
    (by simpa using integrable_pow_mul_airyContourIntegrand hη z 0)
    ((continuous_const.mul (Complex.continuous_ofReal.add continuous_const)).mul
      (continuous_airyContourIntegrand η z)).aestronglyMeasurable
    (Eventually.of_forall fun t w hw ↦ by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul]
      calc _ ≤ (|t| + η) * (C * Real.exp (-(η / 2) * t ^ 2)) := mul_le_mul (norm_shiftZ_le hη.le t)
            (norm_airyContourIntegrand_ball_le hη (norm_le_of_mem_ball_one hw) t)
            (norm_nonneg _) (by positivity)
        _ = bound t := by dsimp only [bound]; ring)
    hb_int (Eventually.of_forall fun t w _ ↦ hasDerivAt_airyContourIntegrand_z η w t)).2
  rw [show airyContour η = fun w ↦ (2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ, airyContourIntegrand η w t from
    funext fun w ↦ airyContour_def η w]
  exact hd.const_mul (2 * Real.pi : ℂ)⁻¹

private lemma hasDerivAt_deriv_airyContour {η : ℝ} (hη : 0 < η) (z : ℂ) :
    HasDerivAt (deriv (airyContour η))
      ((2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ, -(shiftZ η t ^ 2) * airyContourIntegrand η z t) z := by
  have hderiv_eq : deriv (airyContour η) = fun w : ℂ ↦ (2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ,
      Complex.I * shiftZ η t * airyContourIntegrand η w t :=
    funext fun w ↦ (hasDerivAt_airyContour hη w).deriv
  set C : ℝ := Real.exp (η ^ 3 / 3 + (‖z‖ + 1) * η + (‖z‖ + 1) ^ 2 / (2 * η))
  let bound : ℝ → ℝ := fun t ↦
    (4 * C) * (|t| ^ 2 * Real.exp (-(η / 2) * t ^ 2) + η ^ 2 * Real.exp (-(η / 2) * t ^ 2))
  have hb_int : Integrable bound := ((integrable_pow_abs_mul_exp_neg_sq (half_pos hη) 2).add
    ((integrable_exp_neg_mul_sq (half_pos hη)).const_mul (η ^ 2))).const_mul (4 * C)
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (s := Metric.ball z 1)
    (F := fun w (t : ℝ) ↦ Complex.I * shiftZ η t * airyContourIntegrand η w t)
    (F' := fun w (t : ℝ) ↦ -(shiftZ η t ^ 2) * airyContourIntegrand η w t)
    (bound := bound) (Metric.ball_mem_nhds z zero_lt_one)
    (Eventually.of_forall fun w ↦ ((continuous_const.mul (Complex.continuous_ofReal.add
      continuous_const)).mul (continuous_airyContourIntegrand η w)).aestronglyMeasurable)
    (((integrable_pow_mul_airyContourIntegrand hη z 1).const_mul Complex.I).congr
      (Eventually.of_forall fun t ↦ by dsimp only; ring))
    ((((Complex.continuous_ofReal.add continuous_const).pow 2).neg).mul
      (continuous_airyContourIntegrand η z)).aestronglyMeasurable
    (Eventually.of_forall fun t w hw ↦ by
      rw [norm_mul, norm_neg, norm_pow]
      calc _ ≤ (4 * (|t| ^ 2 + η ^ 2)) * (C * Real.exp (-(η / 2) * t ^ 2)) := mul_le_mul
            (norm_shiftZ_sq_le hη.le le_rfl t)
            (norm_airyContourIntegrand_ball_le hη (norm_le_of_mem_ball_one hw) t)
            (norm_nonneg _) (by positivity)
        _ = bound t := by dsimp only [bound]; ring)
    hb_int (Eventually.of_forall fun t w _ ↦
      ((hasDerivAt_airyContourIntegrand_z η w t).const_mul (Complex.I * shiftZ η t)).congr_deriv
        (by
          linear_combination (shiftZ η t ^ 2 * airyContourIntegrand η w t) * Complex.I_sq))).2
  rw [hderiv_eq]; exact hd.const_mul (2 * Real.pi : ℂ)⁻¹

private lemma deriv_deriv_airyContour {η : ℝ} (hη : 0 < η) (z : ℂ) :
    deriv (deriv (airyContour η)) z = z * airyContour η z := by
  have hi0 : Integrable (fun t : ℝ ↦ airyContourIntegrand η z t) := by
    simpa using integrable_pow_mul_airyContourIntegrand hη z 0
  have hi2 := integrable_pow_mul_airyContourIntegrand hη z 2
  have hftc : ∫ t : ℝ, Complex.I * (shiftZ η t ^ 2 + z) * airyContourIntegrand η z t = 0 :=
    integral_eq_zero_of_hasDerivAt_of_integrable (hasDerivAt_airyContourIntegrand_t η z)
      (((hi2.add (hi0.const_mul z)).const_mul Complex.I).congr
        (Eventually.of_forall fun t ↦ by dsimp only [Pi.add_apply]; ring)) hi0
  rw [(hasDerivAt_deriv_airyContour hη z).deriv, airyContour_def]
  have hneg_hi2 : Integrable (fun t : ℝ ↦ -(shiftZ η t ^ 2) * airyContourIntegrand η z t) :=
    hi2.neg.congr (Eventually.of_forall fun t ↦ by dsimp only [Pi.neg_apply]; ring)
  have hdiff : (∫ t : ℝ, -(shiftZ η t ^ 2) * airyContourIntegrand η z t) -
      z * ∫ t : ℝ, airyContourIntegrand η z t = 0 := by
    rw [← integral_const_mul, ← integral_sub hneg_hi2 (hi0.const_mul z),
      show (fun t : ℝ ↦ -(shiftZ η t ^ 2) * airyContourIntegrand η z t -
          z * airyContourIntegrand η z t) =
        fun t : ℝ ↦ Complex.I * (Complex.I * (shiftZ η t ^ 2 + z) * airyContourIntegrand η z t)
        from funext fun t ↦ by
          linear_combination -((shiftZ η t ^ 2 + z) * airyContourIntegrand η z t) * Complex.I_sq,
      integral_const_mul, hftc, mul_zero]
  change (2 * Real.pi : ℂ)⁻¹ * (∫ t : ℝ, -(shiftZ η t ^ 2) * airyContourIntegrand η z t) =
    z * ((2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ, airyContourIntegrand η z t)
  linear_combination (2 * Real.pi : ℂ)⁻¹ * hdiff

private lemma airyContour_zero_const_in_eta {η₁ η₂ : ℝ} (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) :
    airyContour η₁ 0 = airyContour η₂ 0 := by
  let F : ℝ → ℂ := fun η ↦ ∫ t : ℝ, airyContourIntegrand η 0 t
  have hF_deriv : ∀ η₀ : ℝ, 0 < η₀ → HasDerivAt F 0 η₀ := by
    intro η₀ hη₀; set a : ℝ := η₀ / 2; set b : ℝ := η₀ + 1; have ha : 0 < a := half_pos hη₀
    set C : ℝ := Real.exp (b ^ 3 / 3)
    let bound : ℝ → ℝ := fun t ↦
      (4 * C) * (|t| ^ 2 * Real.exp (-a * t ^ 2) + b ^ 2 * Real.exp (-a * t ^ 2))
    have hb_int : Integrable bound := ((integrable_pow_abs_mul_exp_neg_sq ha 2).add
      ((integrable_exp_neg_mul_sq ha).const_mul (b ^ 2))).const_mul (4 * C)
    have hdiff_eta (t η : ℝ) : HasDerivAt (fun u : ℝ ↦ airyContourIntegrand u 0 t)
        (-(shiftZ η t ^ 2) * airyContourIntegrand η 0 t) η := by
      have hw : HasDerivAt (fun u : ℝ ↦ shiftZ u t) Complex.I η := by
        simpa using (((hasDerivAt_id η).ofReal_comp).const_mul Complex.I).const_add (t : ℂ)
      refine (((((hw.pow 3).div_const 3).add_const (0 : ℂ)).const_mul Complex.I).cexp
        |>.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ by
          simp [airyContourIntegrand])).congr_deriv ?_
      dsimp only [airyContourIntegrand, Pi.pow_apply]; simp only [zero_mul, add_zero]
      linear_combination (shiftZ η t ^ 2 *
        Complex.exp (Complex.I * (shiftZ η t ^ 3 / 3))) * Complex.I_sq
    have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
      (s := Set.Ioo a b) (F := fun η (t : ℝ) ↦ airyContourIntegrand η 0 t)
      (F' := fun η (t : ℝ) ↦ -(shiftZ η t ^ 2) * airyContourIntegrand η 0 t)
      (bound := bound) (Ioo_mem_nhds (by dsimp [a]; linarith) (by dsimp [b]; linarith))
      (Eventually.of_forall fun η ↦ (continuous_airyContourIntegrand η 0).aestronglyMeasurable)
      (by simpa using integrable_pow_mul_airyContourIntegrand hη₀ 0 0)
      ((((Complex.continuous_ofReal.add continuous_const).pow 2).neg).mul
        (continuous_airyContourIntegrand η₀ 0)).aestronglyMeasurable
      (Eventually.of_forall fun t η hη ↦ by
        have hη_pos : 0 < η := ha.trans hη.1; rw [norm_mul, norm_neg, norm_pow]
        have he : ‖airyContourIntegrand η 0 t‖ ≤ C * Real.exp (-a * t ^ 2) := by
          dsimp only [airyContourIntegrand, C]
          rw [Complex.norm_exp, airyContour_exponent_re, ← Real.exp_add]
          apply Real.exp_le_exp.mpr
          simp only [Complex.zero_re, Complex.zero_im, zero_mul, sub_zero]
          have := pow_le_pow_left₀ hη_pos.le hη.2.le 3; nlinarith [hη.1, sq_nonneg t]
        calc _ ≤ (4 * (|t| ^ 2 + b ^ 2)) * (C * Real.exp (-a * t ^ 2)) := mul_le_mul
              (norm_shiftZ_sq_le hη_pos.le hη.2.le t) he (norm_nonneg _) (by positivity)
          _ = bound t := by dsimp only [bound]; ring)
      hb_int (Eventually.of_forall fun t η _ ↦ hdiff_eta t η)).2
    refine hd.congr_deriv ?_
    have h0 : deriv (deriv (airyContour η₀)) 0 = 0 := by
      rw [deriv_deriv_airyContour hη₀ 0, zero_mul]
    rw [(hasDerivAt_deriv_airyContour hη₀ 0).deriv] at h0
    have hpi : (2 * Real.pi : ℂ)⁻¹ ≠ 0 :=
      inv_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    exact (mul_eq_zero.mp h0).resolve_left hpi
  have hconst := (isOpen_Ioi (a := (0 : ℝ))).is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun η hη ↦ (hF_deriv η hη).differentiableAt.differentiableWithinAt)
    (fun η hη ↦ (hF_deriv η hη).deriv) (mem_Ioi.mpr hη₁) (mem_Ioi.mpr hη₂)
  rw [airyContour_def, airyContour_def]; exact congrArg ((2 * Real.pi : ℂ)⁻¹ * ·) hconst

private noncomputable abbrev rayZ (η θ r : ℝ) : ℂ :=
  (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) + Complex.I * (η : ℂ)

private noncomputable def rayIntegrand (η θ r : ℝ) : ℂ :=
  Complex.exp (Complex.I * (rayZ η θ r ^ 3 / 3)) * Complex.exp (Complex.I * (θ : ℂ))

private lemma continuous_rayIntegrand_r (η θ : ℝ) : Continuous (rayIntegrand η θ) := by
  unfold rayIntegrand rayZ; fun_prop

private lemma continuous_rayIntegrand_theta (η r : ℝ) :
    Continuous (fun θ : ℝ ↦ rayIntegrand η θ r) := by unfold rayIntegrand rayZ; fun_prop

private lemma rayIntegrand_exponent_re (η θ r : ℝ) :
    (Complex.I * (rayZ η θ r ^ 3 / 3)).re =
      -(1 / 3) * r ^ 3 * Real.sin (3 * θ) - η * r ^ 2 * Real.cos (2 * θ) +
        η ^ 2 * r * Real.sin θ + η ^ 3 / 3 := by
  set a : ℝ := r * Real.cos θ; set b : ℝ := r * Real.sin θ + η
  have hz : rayZ η θ r = (a : ℂ) + (b : ℂ) * Complex.I := by
    dsimp only [rayZ, a, b]
    rw [mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast; ring
  rw [hz, re_I_mul_add_mul_I_cube_div_three, Real.sin_three_mul, Real.cos_two_mul]
  dsimp only [a, b]; linear_combination (-r ^ 3 * Real.sin θ + η * r ^ 2) * Real.sin_sq_add_cos_sq θ

private lemma norm_rayIntegrand_le_fixed_eta {η : ℝ} (hη : 0 < η) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) (Real.pi / 6)) {r : ℝ} (hr : 0 ≤ r) :
    ‖rayIntegrand η θ r‖ ≤ Real.exp ((4 / 3) * η ^ 3) * Real.exp (-(η / 4) * r ^ 2) := by
  dsimp only [rayIntegrand]
  rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one, Complex.norm_exp,
    rayIntegrand_exponent_re, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hsin3 : 0 ≤ Real.sin (3 * θ) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1]) (by linarith [hθ.2, Real.pi_pos])
  have hcos2 : 1 / 2 ≤ Real.cos (2 * θ) := by
    rw [← Real.cos_pi_div_three]
    exact Real.strictAntiOn_cos.antitoneOn ⟨by linarith [hθ.1], by linarith [hθ.2, Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith [hθ.2])
  have h1 : 0 ≤ (1 / 3) * r ^ 3 * Real.sin (3 * θ) := by positivity
  have h2 : η * r ^ 2 * (1 / 2) ≤ η * r ^ 2 * Real.cos (2 * θ) :=
    mul_le_mul_of_nonneg_left hcos2 (by positivity)
  have h3 : η ^ 2 * r * Real.sin θ ≤ η ^ 2 * r := by
    simpa using mul_le_mul_of_nonneg_left (Real.sin_le_one θ) (by positivity : 0 ≤ η ^ 2 * r)
  nlinarith [mul_nonneg (by positivity : 0 ≤ η / 4) (sq_nonneg (r - 2 * η))]

private lemma norm_rayIntegrand_deriv_factor_le {η θ r : ℝ} (hη : 0 < η)
    (hθ : θ ∈ Set.Icc (0 : ℝ) (Real.pi / 6)) (hr : 0 < r) :
    ‖(1 + Complex.I * (r : ℂ) * rayZ η θ r ^ 2 * Complex.exp (Complex.I * (θ : ℂ))) *
        rayIntegrand η θ r‖ ≤
      (Real.exp ((4 / 3) * η ^ 3) * (1 + 4 * r * (r ^ 2 + η ^ 2))) *
        Real.exp (-(η / 4) * r ^ 2) := by
  have hz_le : ‖rayZ η θ r‖ ≤ r + η := (norm_add_le _ _).trans_eq (by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
      Complex.norm_exp_I_mul_ofReal, mul_one, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη])
  have hp : ‖rayZ η θ r‖ ^ 2 ≤ 4 * (r ^ 2 + η ^ 2) := by
    have := (pow_le_pow_left₀ (norm_nonneg _) hz_le 2).trans
      (add_pow_le_two_pow_mul_add hr.le hη.le 2); linarith
  have h1 : ‖(1 : ℂ) + Complex.I * (r : ℂ) * rayZ η θ r ^ 2 * Complex.exp (Complex.I * (θ : ℂ))‖ ≤
      1 + 4 * r * (r ^ 2 + η ^ 2) := by
    refine (norm_add_le _ _).trans (by
      simp only [norm_one, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hr, norm_pow, Complex.norm_exp_I_mul_ofReal, mul_one]
      nlinarith)
  rw [norm_mul]
  exact (mul_le_mul h1 (norm_rayIntegrand_le_fixed_eta hη hθ hr.le) (norm_nonneg _)
    (by positivity)).trans_eq (by ring)

private lemma rayIntegral_eq_pi_div_six {η : ℝ} (hη : 0 < η) :
    (∫ r in Set.Ioi (0 : ℝ), rayIntegrand η 0 r) =
      ∫ r in Set.Ioi (0 : ℝ), rayIntegrand η (Real.pi / 6) r := by
  let J : ℝ → ℂ := fun θ ↦ ∫ r in Set.Ioi (0 : ℝ), rayIntegrand η θ r
  have hcont : ContinuousOn J (Set.Icc 0 (Real.pi / 6)) := continuousOn_of_dominated
    (bound := fun r ↦ Real.exp ((4 / 3) * η ^ 3) * Real.exp (-(η / 4) * r ^ 2))
    (fun θ _ ↦ (continuous_rayIntegrand_r η θ).aestronglyMeasurable)
    (fun θ hθ ↦ by filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
                   exact norm_rayIntegrand_le_fixed_eta hη hθ hr.le)
    ((integrable_exp_neg_mul_sq (by positivity : 0 < η / 4)).const_mul _).integrableOn
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with r _
        exact (continuous_rayIntegrand_theta η r).continuousOn)
  have hderiv : ∀ θ₀ ∈ Set.Ioo (0 : ℝ) (Real.pi / 6), HasDerivAt J 0 θ₀ := by
    intro θ₀ hθ₀
    let g' : ℝ → ℝ → ℂ := fun θ r ↦
      (1 + Complex.I * (r : ℂ) * rayZ η θ r ^ 2 * Complex.exp (Complex.I * (θ : ℂ))) *
        rayIntegrand η θ r
    let bound : ℝ → ℝ := fun r ↦
      (Real.exp ((4 / 3) * η ^ 3) * (1 + 4 * r * (r ^ 2 + η ^ 2))) * Real.exp (-(η / 4) * r ^ 2)
    have hb_int : IntegrableOn bound (Set.Ioi 0) := by
      have ha : 0 < η / 4 := by positivity
      have h0 := (integrable_exp_neg_mul_sq ha).integrableOn (s := Set.Ioi 0)
      have h1 := (integrable_pow_abs_mul_exp_neg_sq ha 1).integrableOn (s := Set.Ioi 0)
      have h3 := (integrable_pow_abs_mul_exp_neg_sq ha 3).integrableOn (s := Set.Ioi 0)
      refine (((h0.add (h3.const_mul 4)).add (h1.const_mul (4 * η ^ 2))).const_mul
        (Real.exp ((4 / 3) * η ^ 3))).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
      dsimp only [bound, Pi.add_apply]; rw [abs_of_pos hr]; ring
    have hg'_cont (θ : ℝ) : Continuous (g' θ) :=
      (by dsimp only [rayZ]; fun_prop : Continuous fun r : ℝ ↦
        (1 : ℂ) + Complex.I * (r : ℂ) * rayZ η θ r ^ 2 * Complex.exp (Complex.I * (θ : ℂ))).mul
        (continuous_rayIntegrand_r η θ)
    have hdiff_theta (r θ : ℝ) :
        HasDerivAt (fun α : ℝ ↦ rayIntegrand η α r) (Complex.I * g' θ r) θ := by
      dsimp only [rayIntegrand, g']
      have he : HasDerivAt (fun α : ℝ ↦ Complex.exp (Complex.I * (α : ℂ)))
          (Complex.I * Complex.exp (Complex.I * (θ : ℂ))) θ :=
        (((by simpa using ((hasDerivAt_id θ).ofReal_comp).const_mul Complex.I :
          HasDerivAt (fun α : ℝ ↦ Complex.I * (α : ℂ)) Complex.I θ).cexp).congr_deriv (by ring))
      have hz := (he.const_mul (r : ℂ)).add_const (Complex.I * (η : ℂ))
      exact (((((hz.pow 3).div_const 3).const_mul Complex.I).cexp).mul he).congr_deriv
        (by dsimp only [rayZ, Pi.pow_apply]; ring)
    have hF_int : IntegrableOn (rayIntegrand η θ₀) (Set.Ioi 0) :=
      (((integrable_exp_neg_mul_sq (by positivity : 0 < η / 4)).const_mul _).integrableOn).mono'
        (continuous_rayIntegrand_r η θ₀).aestronglyMeasurable
        (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
            exact norm_rayIntegrand_le_fixed_eta hη (Ioo_subset_Icc_self hθ₀) hr.le)
    have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume.restrict (Set.Ioi (0 : ℝ))) (s := Set.Ioo 0 (Real.pi / 6))
      (F := fun θ (r : ℝ) ↦ rayIntegrand η θ r) (F' := fun θ (r : ℝ) ↦ Complex.I * g' θ r)
      (bound := bound) (Ioo_mem_nhds hθ₀.1 hθ₀.2)
      (Eventually.of_forall fun θ ↦ (continuous_rayIntegrand_r η θ).aestronglyMeasurable)
      hF_int (continuous_const.mul (hg'_cont θ₀)).aestronglyMeasurable
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r) θ hθ
          rw [norm_mul, Complex.norm_I, one_mul]
          exact norm_rayIntegrand_deriv_factor_le hη (Ioo_subset_Icc_self hθ) hr)
      hb_int (Eventually.of_forall fun r θ _ ↦ hdiff_theta r θ)).2
    refine hd.congr_deriv ?_
    let g : ℝ → ℂ := fun r ↦ (r : ℂ) * rayIntegrand η θ₀ r
    have hg_deriv : ∀ r ∈ Set.Ici (0 : ℝ), HasDerivAt g (g' θ₀ r) r := fun r _ ↦ by
      dsimp only [g, g', rayIntegrand]
      have hr_d : HasDerivAt (fun u : ℝ ↦ (u : ℂ)) 1 r := by
        simpa using (hasDerivAt_id r).ofReal_comp
      have hz := (hr_d.mul_const (Complex.exp (Complex.I * (θ₀ : ℂ)))).add_const
        (Complex.I * (η : ℂ))
      exact (hr_d.mul (((((hz.pow 3).div_const 3).const_mul Complex.I).cexp).mul_const
        (Complex.exp (Complex.I * (θ₀ : ℂ))))).congr_deriv
        (by dsimp only [rayZ, Pi.pow_apply]; ring)
    have hg'_int : IntegrableOn (g' θ₀) (Set.Ioi 0) :=
      hb_int.mono' (hg'_cont θ₀).aestronglyMeasurable (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
        exact norm_rayIntegrand_deriv_factor_le hη (Ioo_subset_Icc_self hθ₀) hr)
    have hg_top : Tendsto g atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (by
        simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (Real.exp ((4 / 3) * η ^ 3)))
      filter_upwards [eventually_ge_atTop (max 0 (8 / η))] with r hr
      have hr0 : 0 ≤ r := (le_max_left 0 (8 / η)).trans hr
      have hquad : 2 * r ≤ (η / 4) * r ^ 2 := by
        have h1 : 8 ≤ r * η := (div_le_iff₀ hη).mp ((le_max_right 0 (8 / η)).trans hr); nlinarith
      dsimp only [g]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0]
      calc r * ‖rayIntegrand η θ₀ r‖
          ≤ Real.exp r * (Real.exp ((4 / 3) * η ^ 3) * Real.exp (-(η / 4) * r ^ 2)) := mul_le_mul
            (by linarith [Real.add_one_le_exp r])
            (norm_rayIntegrand_le_fixed_eta hη (Ioo_subset_Icc_self hθ₀) hr0)
            (norm_nonneg _) (Real.exp_pos r).le
        _ = Real.exp ((4 / 3) * η ^ 3) * Real.exp (r + -(η / 4) * r ^ 2) := by
            rw [mul_left_comm, ← Real.exp_add]
        _ ≤ Real.exp ((4 / 3) * η ^ 3) * Real.exp (-r) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hg_deriv hg'_int hg_top
    rw [show g 0 = 0 by simp [g], sub_zero] at hftc; rw [integral_const_mul, hftc, mul_zero]
  have hconst_real {L : ℂ →L[ℝ] ℝ} : L (J 0) = L (J (Real.pi / 6)) := by
    have hL_d : ∀ θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 6), HasDerivAt (fun α ↦ L (J α)) 0 θ :=
      fun θ hθ ↦ by
        have h1 := L.hasFDerivAt.comp_hasDerivAt θ (hderiv θ hθ); rw [map_zero] at h1; exact h1
    obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope (fun α ↦ L (J α)) (fun _ ↦ 0)
      (by positivity : (0 : ℝ) < Real.pi / 6) (L.continuous.comp_continuousOn hcont) hL_d
    have hsub := (div_eq_zero_iff.mp hslope.symm).resolve_right
      (by linarith [Real.pi_pos] : Real.pi / 6 - 0 ≠ 0); linarith
  exact Complex.ext (hconst_real (L := Complex.reCLM)) (hconst_real (L := Complex.imCLM))

private lemma airyContour_zero_eq {η : ℝ} (hη : 0 < η) :
    airyContour η 0 = (Real.airyAi 0 : ℂ) := by
  have hlink (ε : ℝ) (hε : 0 < ε) : airyContour ε 0 =
      (((Real.pi)⁻¹ * (∫ r in Set.Ioi (0 : ℝ), rayIntegrand ε (Real.pi / 6) r).re : ℝ) : ℂ) := by
    have hi : Integrable (fun t : ℝ ↦ airyContourIntegrand ε 0 t) := by
      simpa using integrable_pow_mul_airyContourIntegrand hε 0 0
    have hsplit : ∫ t : ℝ, airyContourIntegrand ε 0 t =
        (∫ t in Set.Iic (0 : ℝ), airyContourIntegrand ε 0 t) +
          ∫ t in Set.Ioi (0 : ℝ), airyContourIntegrand ε 0 t := by
      rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)), setIntegral_union
        (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hi.integrableOn hi.integrableOn]
    have hpos : (∫ t in Set.Ioi (0 : ℝ), airyContourIntegrand ε 0 t) =
        ∫ r in Set.Ioi (0 : ℝ), rayIntegrand ε 0 r :=
      setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ by
        simp [airyContourIntegrand, rayIntegrand, shiftZ, rayZ]
    have hneg : (∫ t in Set.Iic (0 : ℝ), airyContourIntegrand ε 0 t) =
        starRingEnd ℂ (∫ r in Set.Ioi (0 : ℝ), rayIntegrand ε 0 r) := by
      rw [show (∫ t in Set.Iic (0 : ℝ), airyContourIntegrand ε 0 t) =
          ∫ r in Set.Ioi (0 : ℝ), airyContourIntegrand ε 0 (-r) by simp [integral_comp_neg_Ioi],
        ← hpos, ← integral_conj]
      refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
      dsimp only [airyContourIntegrand, shiftZ]; rw [← Complex.exp_conj]; congr 1
      simp only [map_mul, map_add, map_div₀, map_pow, map_ofNat, Complex.conj_I,
        Complex.conj_ofReal, Complex.ofReal_neg, zero_mul, add_zero]
      ring
    rw [airyContour_def]
    change (2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ, airyContourIntegrand ε 0 t = _
    rw [hsplit, hneg, hpos, rayIntegral_eq_pi_div_six hε]
    set w : ℂ := ∫ r in Set.Ioi (0 : ℝ), rayIntegrand ε (Real.pi / 6) r
    have hconj : starRingEnd ℂ w + w = (2 * w.re : ℂ) := by
      rw [add_comm, Complex.add_conj]; push_cast; ring
    rw [hconj]; have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast; field_simp [hpi]
  have hlim_ray : Tendsto (fun ε : ℝ ↦ ∫ r in Set.Ioi (0 : ℝ), rayIntegrand ε (Real.pi / 6) r)
      (𝓝[>] 0) (𝓝 (Complex.exp (Complex.I * (Real.pi / 6 : ℝ)) *
        ((∫ r in Set.Ioi (0 : ℝ), Real.exp (-(r ^ 3 / 3)) : ℝ) : ℂ))) := by
    have hdom : IntegrableOn (fun r : ℝ ↦ Real.exp 5 * Real.exp (-r)) (Set.Ioi 0) :=
      ((integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0).const_mul (Real.exp 5)).congr
        (Eventually.of_forall fun r ↦ by dsimp only; ring_nf)
    have hconv := tendsto_integral_filter_of_dominated_convergence (l := 𝓝[>] (0 : ℝ))
      (μ := volume.restrict (Set.Ioi (0 : ℝ))) (F := fun ε r ↦ rayIntegrand ε (Real.pi / 6) r)
      (f := fun r ↦ Complex.exp (Complex.I * (Real.pi / 6 : ℝ)) * (Real.exp (-(r ^ 3 / 3)) : ℂ))
      (bound := fun r ↦ Real.exp 5 * Real.exp (-r))
      (Eventually.of_forall fun ε ↦
        (continuous_rayIntegrand_r ε (Real.pi / 6)).aestronglyMeasurable)
      ?_ hdom ?_
    · rw [integral_const_mul] at hconv
      have hcoe : (∫ r in Set.Ioi (0 : ℝ), ((Real.exp (-(r ^ 3 / 3)) : ℝ) : ℂ)) =
          ((∫ r in Set.Ioi (0 : ℝ), Real.exp (-(r ^ 3 / 3)) : ℝ) : ℂ) := integral_ofReal (𝕜 := ℂ)
      rwa [hcoe] at hconv
    · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with ε hε
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
      dsimp only [rayIntegrand]
      rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one, Complex.norm_exp,
        rayIntegrand_exponent_re, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      rw [show 3 * (Real.pi / 6) = Real.pi / 2 by ring, Real.sin_pi_div_two,
        show 2 * (Real.pi / 6) = Real.pi / 3 by ring, Real.cos_pi_div_three, Real.sin_pi_div_six]
      have hε2 : ε ^ 2 ≤ 1 := by nlinarith [hε.1, hε.2]
      have hε3 : ε ^ 3 ≤ 1 := pow_le_one₀ hε.1.le hε.2.le
      have h_est : -(1 / 3 : ℝ) * r ^ 3 + (1 / 2) * r + 1 / 3 ≤ 5 + -r := by
        by_cases hr3 : r ≤ 3
        · nlinarith [pow_nonneg hr.le 3]
        · have hr2 : 9 ≤ r ^ 2 := by nlinarith [not_le.mp hr3]
          nlinarith
      nlinarith [sq_nonneg r, hε.1]
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r _
      have h0 : rayIntegrand 0 (Real.pi / 6) r =
          Complex.exp (Complex.I * (Real.pi / 6 : ℝ)) * (Real.exp (-(r ^ 3 / 3)) : ℂ) := by
        dsimp only [rayIntegrand, rayZ]
        rw [Complex.ofReal_zero, mul_zero, add_zero, mul_pow, ← Complex.exp_natCast_mul,
          show (3 : ℕ) * (Complex.I * ((Real.pi / 6 : ℝ) : ℂ)) = (Real.pi / 2 : ℂ) * Complex.I by
            push_cast; ring, Complex.exp_pi_div_two_mul_I, Complex.ofReal_exp, mul_comm]
        congr 2; ring_nf; rw [Complex.I_sq]; push_cast; ring
      rw [← h0]
      exact ((by dsimp only [rayIntegrand, rayZ]; fun_prop :
        Continuous fun ε : ℝ ↦ rayIntegrand ε (Real.pi / 6) r).tendsto 0).mono_left
        nhdsWithin_le_nhds
  have hlim_const : Tendsto (fun ε : ℝ ↦ airyContour ε 0) (𝓝[>] 0) (𝓝 (airyContour η 0)) :=
    tendsto_const_nhds.congr' (by filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
                                  exact airyContour_zero_const_in_eta hη hε)
  have hlim_eval : Tendsto (fun ε : ℝ ↦ airyContour ε 0) (𝓝[>] 0)
      (𝓝 (((Real.pi)⁻¹ * (Real.cos (Real.pi / 6) *
        ∫ r in Set.Ioi (0 : ℝ), Real.exp (-(r ^ 3 / 3))) : ℝ) : ℂ)) := by
    have h2 := (Complex.continuous_ofReal.tendsto _).comp
      (((Complex.continuous_re.tendsto _).comp hlim_ray).const_mul (Real.pi)⁻¹)
    rw [show (Complex.exp (Complex.I * (Real.pi / 6 : ℝ)) *
          ((∫ r in Set.Ioi (0 : ℝ), Real.exp (-(r ^ 3 / 3)) : ℝ) : ℂ)).re =
        Real.cos (Real.pi / 6) * ∫ r in Set.Ioi (0 : ℝ), Real.exp (-(r ^ 3 / 3)) by
      rw [mul_comm Complex.I ((Real.pi / 6 : ℝ) : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin, add_mul, Complex.add_re, ← Complex.ofReal_mul, Complex.ofReal_re,
        mul_right_comm, ← Complex.ofReal_mul, Complex.mul_I_re, Complex.ofReal_im, neg_zero,
        add_zero]] at h2
    exact h2.congr' (by filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
                        exact (hlink ε hε).symm)
  rw [tendsto_nhds_unique hlim_const hlim_eval]; congr 1
  have hint_val : ∫ r in Set.Ioi (0 : ℝ), Real.exp (-(r ^ 3 / 3)) =
      (3 : ℝ) ^ (-2 / 3 : ℝ) * Real.Gamma (1 / 3) := by
    rw [show (∫ r in Set.Ioi (0 : ℝ), Real.exp (-(r ^ 3 / 3))) =
        ∫ r in Set.Ioi (0 : ℝ), Real.exp (-(1 / 3) * r ^ (3 : ℝ)) from
      setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring_nf,
      integral_exp_neg_mul_rpow (p := 3) (b := 1 / 3) (by norm_num) (by norm_num),
      Real.Gamma_add_one (by norm_num : (1 / 3 : ℝ) ≠ 0), ← mul_assoc]; congr 1
    rw [one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 3), ← Real.rpow_neg (by norm_num),
      neg_div, neg_neg, show (3 : ℝ)⁻¹ = (3 : ℝ) ^ (-1 : ℝ) by rw [Real.rpow_neg_one],
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]; congr 1; norm_num
  have hsq3 : Real.sqrt 3 ≠ 0 := by positivity
  have hG2 : Real.Gamma (2 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hGamma : Real.Gamma (1 / 3) * Real.Gamma (2 / 3) = 2 * Real.pi / Real.sqrt 3 := by
    have href := Real.Gamma_mul_Gamma_one_sub (1 / 3 : ℝ)
    rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num,
      show Real.pi * (1 / 3 : ℝ) = Real.pi / 3 by ring, Real.sin_pi_div_three] at href
    rw [href]; field_simp [hsq3]
  have hG1 : Real.Gamma (1 / 3) = 2 * Real.pi / (Real.sqrt 3 * Real.Gamma (2 / 3)) := by
    field_simp [hsq3, hG2] at hGamma ⊢; linarith
  rw [hint_val, Real.cos_pi_div_six, Real.airyAi_zero, hG1]; field_simp [Real.pi_ne_zero, hsq3, hG2]

private lemma norm_airyContour_le {η : ℝ} (hη : 0 < η) (z : ℂ) :
    ‖airyContour η z‖ ≤ (2 * Real.pi)⁻¹ *
      Real.exp (η ^ 3 / 3 - z.re * η + z.im ^ 2 / (2 * η)) *
      ∫ t : ℝ, Real.exp (-(η / 2) * t ^ 2) := by
  rw [airyContour_def, norm_mul, norm_inv, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos, show ‖(2 : ℂ)‖ = 2 by norm_num, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
    (Eventually.of_forall fun _ ↦ norm_nonneg _)
    ((integrable_exp_neg_mul_sq (half_pos hη)).const_mul _)
    (Eventually.of_forall (norm_airyContourIntegrand_le hη z))).trans_eq (integral_const_mul _ _))

/-- **Airy contour integral identity on `ℂ`**: for every `η > 0` and `z : ℂ`,
`airyContour η z = TauCeti.airyAi z`. -/
theorem airyContour_eq_airyAi {η : ℝ} (hη : 0 < η) (z : ℂ) :
    airyContour η z = TauCeti.airyAi z := by
  set c₁ : ℂ := (Real.pi : ℂ) * airyWronskian (airyContour η) TauCeti.airyBi 0
  set c₂ : ℂ := (Real.pi : ℂ) * airyWronskian TauCeti.airyAi (airyContour η) 0
  have hcomb (w : ℂ) : airyContour η w = c₁ * TauCeti.airyAi w + c₂ * TauCeti.airyBi w :=
    eq_mul_airyAi_add_mul_airyBi_complex_of_deriv_deriv_eq
      (fun u ↦ (hasDerivAt_airyContour hη u).differentiableAt)
      (fun u ↦ (hasDerivAt_deriv_airyContour hη u).differentiableAt)
      (fun u ↦ deriv_deriv_airyContour hη u) w
  have hc2 : c₂ = 0 := by
    have hlim_contour : Tendsto (fun x : ℝ ↦ airyContour η (x : ℂ)) atTop (𝓝 0) := by
      set K : ℝ := (2 * Real.pi)⁻¹ * Real.exp (η ^ 3 / 3) * ∫ t : ℝ, Real.exp (-(η / 2) * t ^ 2)
      refine squeeze_zero_norm' ?_ (by simpa using (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hη))).const_mul K)
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with x _
      have hb := norm_airyContour_le hη (x : ℂ)
      simp only [Complex.ofReal_re, Complex.ofReal_im, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, zero_div, add_zero] at hb
      refine hb.trans_eq ?_; dsimp only [K]
      rw [show η ^ 3 / 3 - x * η = η ^ 3 / 3 + -(η * x) by ring, Real.exp_add]; ring
    have hlim_Ai : Tendsto (fun x : ℝ ↦ c₁ * TauCeti.airyAi (x : ℂ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ ↦ (Real.airyAi x : ℂ)) atTop (𝓝 0) := by
        simpa [Function.comp_def] using
          (Complex.continuous_ofReal.tendsto 0).comp tendsto_airyAi_atTop
      simpa [TauCeti.airyAi_ofReal] using h1.const_mul c₁
    have hnorm0 : Tendsto (fun x : ℝ ↦ ‖c₂‖ * Real.airyBi x) atTop (𝓝 0) := by
      have hlim_c2Bi : Tendsto (fun x : ℝ ↦ c₂ * (Real.airyBi x : ℂ)) atTop (𝓝 0) := by
        rw [show (fun x : ℝ ↦ c₂ * (Real.airyBi x : ℂ)) =
            fun x : ℝ ↦ airyContour η (x : ℂ) - c₁ * TauCeti.airyAi (x : ℂ) from
          funext fun x ↦ by rw [hcomb (x : ℂ), TauCeti.airyBi_ofReal]; ring]
        simpa using hlim_contour.sub hlim_Ai
      have h1 := hlim_c2Bi.norm; rw [norm_zero] at h1
      refine h1.congr' (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
                           rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
                             abs_of_pos (Real.airyBi_pos hx)])
    have hle : ‖c₂‖ * Real.airyBi 0 ≤ 0 := ge_of_tendsto hnorm0 (by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      exact mul_le_mul_of_nonneg_left
        (Real.strictMonoOn_airyBi_Ici.monotoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx)
        (norm_nonneg c₂))
    exact norm_eq_zero.mp (le_antisymm (by nlinarith [Real.airyBi_pos le_rfl]) (norm_nonneg c₂))
  have hc1 : c₁ = 1 := by
    have h0 := hcomb 0; rw [hc2, zero_mul, add_zero, airyContour_zero_eq hη,
      show (0 : ℂ) = ((0 : ℝ) : ℂ) by simp, TauCeti.airyAi_ofReal] at h0
    exact mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr (airyAi_pos_of_nonneg le_rfl).ne')
      (by rw [one_mul]; exact h0.symm)
  rw [hcomb z, hc1, hc2, one_mul, zero_mul, add_zero]

/-- **Real-axis Airy contour integral identity**: for every `η > 0` and `x : ℝ`,
`airyContour η (x : ℂ) = (Real.airyAi x : ℂ)`. -/
theorem airyContour_ofReal_eq_airyAi {η : ℝ} (hη : 0 < η) (x : ℝ) :
    airyContour η (x : ℂ) = (Real.airyAi x : ℂ) := by
  rw [airyContour_eq_airyAi hη (x : ℂ), TauCeti.airyAi_ofReal]

/-! ### 3. Airy transform Plancherel isometry and Schrödinger diagonalization -/

/-- The Airy integral transform `(𝒜 f)(t) = ∫_ℝ Ai(t + x) f(x) dx`. -/
noncomputable def airyTransform (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ x : ℝ, (Real.airyAi (t + x) : ℂ) * f x

/-- Definitional unfolding of `airyTransform`. -/
theorem airyTransform_def (f : ℝ → ℂ) (t : ℝ) :
    airyTransform f t = ∫ x : ℝ, (Real.airyAi (t + x) : ℂ) * f x := rfl

/-- The Airy transform of the zero function vanishes identically. -/
@[simp]
theorem airyTransform_zero (t : ℝ) : airyTransform 0 t = 0 := by simp [airyTransform_def]

private lemma hasCompactSupport_iteratedDeriv {f : ℝ → ℂ} (hsupp : HasCompactSupport f) (k : ℕ) :
    HasCompactSupport (iteratedDeriv k f) := by
  induction k with
  | zero => simpa [iteratedDeriv_zero] using hsupp
  | succ k ih => rw [iteratedDeriv_succ]; exact HasCompactSupport.deriv ih

private lemma integrable_iteratedDeriv_of_contDiff_two {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f)
    (hsupp : HasCompactSupport f) (k : ℕ) (hk : k ≤ 2) : Integrable (iteratedDeriv k f) :=
  (hf.continuous_iteratedDeriv k (by exact_mod_cast hk)).integrable_of_hasCompactSupport
    (hasCompactSupport_iteratedDeriv hsupp k)

private lemma continuous_fourierInv {g : ℝ → ℂ} (hg : Integrable g) : Continuous (𝓕⁻ g) := by
  rw [Real.fourierInv_eq_fourier_comp_neg]
  exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner
    hg.comp_neg

private lemma norm_exp_I_mul_ofReal_mul (x u η : ℝ) :
    ‖Complex.exp (Complex.I * (x : ℂ) * ((u : ℂ) + Complex.I * (η : ℂ)))‖ =
      Real.exp (-η * x) := by
  rw [Complex.norm_exp]; congr 1
  have h : Complex.I * (x : ℂ) * ((u : ℂ) + Complex.I * (η : ℂ)) =
      ((-η * x : ℝ) : ℂ) + ((u * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring_nf; simp only [Complex.I_sq]; ring
  rw [h, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero]

private lemma airyTransform_eq_fourierInv {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f)
    (hsupp : HasCompactSupport f) (t : ℝ) :
    airyTransform f t =
      𝓕⁻ (fun ξ : ℝ ↦
        Complex.exp (Complex.I * ((2 * Real.pi * (ξ : ℂ)) ^ 3 / 3)) * 𝓕⁻ f ξ) t := by
  obtain ⟨R, hR_ball⟩ := (hsupp.isCompact.isBounded).subset_closedBall (0 : ℝ)
  set R0 : ℝ := max R 0
  have hf_zero : ∀ x : ℝ, R0 < |x| → f x = 0 := fun x hx ↦ by
    by_contra hne; have hb := hR_ball (subset_tsupport f hne)
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hb; linarith [le_max_left R 0]
  have hdz {h : ℝ → ℂ} (hh : ∀ x : ℝ, R0 < |x| → h x = 0) : ∀ x : ℝ, R0 < |x| → deriv h x = 0 :=
    fun x hx ↦ by
      have hev : h =ᶠ[𝓝 x] 0 :=
        eventually_of_mem ((isOpen_lt continuous_const continuous_abs).mem_nhds hx) hh
      rw [hev.deriv_eq]; simp
  have hdf_zero := hdz hf_zero; have hd2f_zero := hdz hdf_zero
  have hexp_R0 {η x : ℝ} (hη : η ∈ Set.Icc (0 : ℝ) 1) (hx : |x| ≤ R0) :
      Real.exp (-η * x) ≤ Real.exp R0 :=
    Real.exp_le_exp.mpr (by nlinarith [(abs_le.mp hx).1, (abs_le.mp hx).2, hη.1, hη.2])
  have hf0_int : Integrable f := by
    simpa [iteratedDeriv_zero] using integrable_iteratedDeriv_of_contDiff_two hf hsupp 0 (by omega)
  have hf1_int : Integrable (deriv f) := by
    simpa [iteratedDeriv_one] using integrable_iteratedDeriv_of_contDiff_two hf hsupp 1 (by omega)
  have hf2_int : Integrable (deriv (deriv f)) := by
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using
      integrable_iteratedDeriv_of_contDiff_two hf hsupp 2 le_rfl
  let F : ℝ → ℝ → ℂ := fun η u ↦ ∫ x : ℝ, Complex.exp (Complex.I * (x : ℂ) * shiftZ η u) * f x
  have hF_dom_x : ∀ η ∈ Set.Icc (0 : ℝ) 1, ∀ u x : ℝ,
      ‖Complex.exp (Complex.I * (x : ℂ) * shiftZ η u) * f x‖ ≤ Real.exp R0 * ‖f x‖ :=
    fun η hη u x ↦ by
      rw [norm_mul, norm_exp_I_mul_ofReal_mul]
      by_cases hx : |x| ≤ R0
      · exact mul_le_mul_of_nonneg_right (hexp_R0 hη hx) (norm_nonneg _)
      · rw [hf_zero x (not_le.mp hx), norm_zero, mul_zero, mul_zero]
  set M : ℝ := Real.exp R0 * ((∫ x : ℝ, ‖f x‖) +
      (4 * Real.pi ^ 2)⁻¹ * ∫ x : ℝ, (‖f x‖ + 2 * ‖deriv f x‖ + ‖deriv (deriv f) x‖))
  have hF_bound : ∀ η ∈ Set.Icc (0 : ℝ) 1, ∀ u : ℝ,
      ‖F η u‖ ≤ M * (1 + (u / (2 * Real.pi)) ^ 2)⁻¹ := by
    intro η hη u
    let g : ℝ → ℂ := fun x ↦ ((Real.exp (-η * x) : ℝ) : ℂ) * f x
    have hg_cd : ContDiff ℝ 2 g := (Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp
      (contDiff_const.mul contDiff_id))).mul hf
    have hg_int : ∀ k ≤ 2, Integrable (iteratedDeriv k g) :=
      fun k hk ↦ integrable_iteratedDeriv_of_contDiff_two hg_cd hsupp.mul_left k hk
    have hF_eq : F η u = 𝓕 g (-u / (2 * Real.pi)) := by
      rw [Real.fourier_eq']; refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only [g, shiftZ]; rw [smul_eq_mul, ← mul_assoc, Complex.ofReal_exp, ← Complex.exp_add]
      congr 2
      rw [show inner ℝ x (-u / (2 * Real.pi)) = x * (-u / (2 * Real.pi)) by simp [mul_comm]]
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      push_cast; field_simp [hpi]; ring_nf; rw [Complex.I_sq]; ring
    have hdecay := Real.one_add_sq_mul_norm_fourier_le hg_cd hg_int (-u / (2 * Real.pi))
    rw [← hF_eq, neg_div, neg_sq] at hdecay
    have hexp_d (x : ℝ) : HasDerivAt (fun y : ℝ ↦ ((Real.exp (-η * y) : ℝ) : ℂ))
        (((Real.exp (-η * x) * (-η) : ℝ) : ℂ)) x :=
      (((Real.hasDerivAt_exp (-η * x)).comp x ((hasDerivAt_id x).const_mul (-η))).congr_deriv
        (by ring)).ofReal_comp
    have hg_d1 (x : ℝ) : HasDerivAt g
        (((Real.exp (-η * x) : ℝ) : ℂ) * (-(η : ℂ) * f x + deriv f x)) x :=
      ((hexp_d x).mul (hf.differentiable (by norm_num) x).hasDerivAt).congr_deriv
        (by push_cast; ring)
    have hg_d2 (x : ℝ) : HasDerivAt (deriv g) (((Real.exp (-η * x) : ℝ) : ℂ) *
        ((η : ℂ) ^ 2 * f x - 2 * (η : ℂ) * deriv f x + deriv (deriv f) x)) x := by
      rw [show deriv g = fun y ↦ ((Real.exp (-η * y) : ℝ) : ℂ) * (-(η : ℂ) * f y + deriv f y) from
        funext fun y ↦ (hg_d1 y).deriv]
      exact ((hexp_d x).mul
        (((hf.differentiable (by norm_num) x).hasDerivAt.const_mul (-(η : ℂ))).add
          ((hf.deriv' (n := 1)).differentiable one_ne_zero x).hasDerivAt)).congr_deriv
        (by dsimp only [Pi.add_apply]; push_cast; ring)
    have h1 : ∫ x : ℝ, ‖g x‖ ≤ Real.exp R0 * ∫ x : ℝ, ‖f x‖ := by
      rw [← integral_const_mul]
      refine integral_mono (hg_int 0 (by omega)).norm (hf0_int.norm.const_mul _) fun x ↦ ?_
      dsimp only [g]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      by_cases hx : |x| ≤ R0
      · exact mul_le_mul_of_nonneg_right (hexp_R0 hη hx) (norm_nonneg _)
      · rw [hf_zero x (not_le.mp hx), norm_zero, mul_zero, mul_zero]
    have h2 : ∫ x : ℝ, ‖iteratedDeriv 2 g x‖ ≤
        Real.exp R0 * ∫ x : ℝ, (‖f x‖ + 2 * ‖deriv f x‖ + ‖deriv (deriv f) x‖) := by
      rw [← integral_const_mul]
      refine integral_mono (hg_int 2 le_rfl).norm
        (((hf0_int.norm.add (hf1_int.norm.const_mul 2)).add hf2_int.norm).const_mul _) fun x ↦ ?_
      rw [iteratedDeriv_succ, iteratedDeriv_one, (hg_d2 x).deriv, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      by_cases hx : |x| ≤ R0
      · have htri : ‖(η : ℂ) ^ 2 * f x - 2 * (η : ℂ) * deriv f x + deriv (deriv f) x‖ ≤
            ‖f x‖ + 2 * ‖deriv f x‖ + ‖deriv (deriv f) x‖ := by
          have : η ^ 2 ≤ 1 := by nlinarith [hη.1, hη.2]
          have := norm_add_le ((η : ℂ) ^ 2 * f x - 2 * (η : ℂ) * deriv f x) (deriv (deriv f) x)
          have := norm_sub_le ((η : ℂ) ^ 2 * f x) (2 * (η : ℂ) * deriv f x)
          have hn1 : ‖(η : ℂ) ^ 2 * f x‖ = η ^ 2 * ‖f x‖ := by
            rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hη.1]
          have hn2 : ‖2 * (η : ℂ) * deriv f x‖ = 2 * η * ‖deriv f x‖ := by
            rw [norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, Complex.norm_real,
              Real.norm_eq_abs, abs_of_nonneg hη.1]
          nlinarith [norm_nonneg (f x), norm_nonneg (deriv f x), hη.2]
        exact mul_le_mul (hexp_R0 hη hx) htri (norm_nonneg _) (Real.exp_pos _).le
      · rw [hf_zero x (not_le.mp hx), hdf_zero x (not_le.mp hx), hd2f_zero x (not_le.mp hx)]; simp
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity : 0 < 1 + (u / (2 * Real.pi)) ^ 2), mul_comm]
    refine hdecay.trans ?_; dsimp only [M]
    nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (4 * Real.pi ^ 2)⁻¹)]
  have hfubini : ∀ η : ℝ, 0 < η → airyTransform f t = (2 * Real.pi : ℂ)⁻¹ * ∫ u : ℝ,
      airyContourIntegrand η (t : ℂ) u * F η u := by
    intro η hη
    have hprod_int : Integrable (Function.uncurry fun x u : ℝ ↦
        airyContourIntegrand η ((t + x : ℝ) : ℂ) u * f x) (volume.prod volume) := by
      have hdom := (hf0_int.norm.const_mul (Real.exp (η ^ 3 / 3 - t * η + R0 * η))).mul_prod
        (integrable_exp_neg_mul_sq (half_pos hη))
      have hcont : Continuous (Function.uncurry fun x u : ℝ ↦
          airyContourIntegrand η ((t + x : ℝ) : ℂ) u * f x) := by
        dsimp only [Function.uncurry, airyContourIntegrand, shiftZ]
        exact (by fun_prop : Continuous fun p : ℝ × ℝ ↦ Complex.exp (Complex.I *
          (((p.2 : ℂ) + Complex.I * (η : ℂ)) ^ 3 / 3 +
            ((t + p.1 : ℝ) : ℂ) * ((p.2 : ℂ) + Complex.I * (η : ℂ))))).mul
          (hf.continuous.comp continuous_fst)
      refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun ⟨x, u⟩ ↦ ?_)
      dsimp only [Function.uncurry]; rw [norm_mul]
      by_cases hx : |x| ≤ R0
      · have h1 := norm_airyContourIntegrand_le hη ((t + x : ℝ) : ℂ) u
        simp only [Complex.ofReal_re, Complex.ofReal_im, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, zero_div, add_zero] at h1
        have he := h1.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (show
          η ^ 3 / 3 - (t + x) * η ≤ η ^ 3 / 3 - t * η + R0 * η by
            nlinarith [(abs_le.mp hx).1, hη])) (Real.exp_pos _).le)
        calc _ ≤ (Real.exp (η ^ 3 / 3 - t * η + R0 * η) * Real.exp (-(η / 2) * u ^ 2)) * ‖f x‖ :=
              mul_le_mul_of_nonneg_right he (norm_nonneg _)
          _ = _ := by ring
      · rw [hf_zero x (not_le.mp hx), norm_zero, mul_zero, mul_zero, zero_mul]
    rw [airyTransform_def]
    calc ∫ x : ℝ, (Real.airyAi (t + x) : ℂ) * f x
        = ∫ x : ℝ, airyContour η ((t + x : ℝ) : ℂ) * f x := integral_congr_ae
          (Eventually.of_forall fun x ↦ by dsimp only; rw [airyContour_ofReal_eq_airyAi hη])
      _ = (2 * Real.pi : ℂ)⁻¹ *
            ∫ x : ℝ, ∫ u : ℝ, airyContourIntegrand η ((t + x : ℝ) : ℂ) u * f x := by
          rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
          dsimp only; rw [airyContour_def, mul_assoc, ← integral_mul_const]; rfl
      _ = (2 * Real.pi : ℂ)⁻¹ *
            ∫ u : ℝ, ∫ x : ℝ, airyContourIntegrand η ((t + x : ℝ) : ℂ) u * f x := by
          rw [integral_integral_swap hprod_int]
      _ = (2 * Real.pi : ℂ)⁻¹ * ∫ u : ℝ, airyContourIntegrand η (t : ℂ) u * F η u := by
          congr 1; refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
          dsimp only [F]; rw [← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
          dsimp only [airyContourIntegrand]
          rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  have hmeas_Fu (η u : ℝ) : AEStronglyMeasurable
      (fun x : ℝ ↦ Complex.exp (Complex.I * (x : ℂ) * shiftZ η u) * f x) volume :=
    (by dsimp only [shiftZ]; fun_prop : Continuous fun x : ℝ ↦
      Complex.exp (Complex.I * (x : ℂ) * shiftZ η u) * f x).aestronglyMeasurable
  have hlim_u : Tendsto (fun η : ℝ ↦ (2 * Real.pi : ℂ)⁻¹ * ∫ u : ℝ,
      airyContourIntegrand η (t : ℂ) u * F η u) (𝓝[>] 0)
      (𝓝 ((2 * Real.pi : ℂ)⁻¹ * ∫ u : ℝ,
        Complex.exp (Complex.I * ((u : ℂ) ^ 3 / 3 + (t : ℂ) * (u : ℂ))) * F 0 u)) := by
    apply Tendsto.const_mul
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_
      ((integrable_inv_one_add_sq.comp_div (by positivity : (2 * Real.pi : ℝ) ≠ 0)).const_mul
        (Real.exp (1 / 3 + |t|) * M)) ?_
    · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with η hη
      have hF_cont : Continuous (F η) :=
        continuous_of_dominated (bound := fun x ↦ Real.exp R0 * ‖f x‖) (hmeas_Fu η)
          (fun u ↦ Eventually.of_forall fun x ↦ hF_dom_x η (Ioo_subset_Icc_self hη) u x)
          (hf0_int.norm.const_mul _) (Eventually.of_forall fun x ↦ by dsimp only [shiftZ]; fun_prop)
      exact ((continuous_airyContourIntegrand η (t : ℂ)).mul hF_cont).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with η hη
      refine Eventually.of_forall fun u ↦ ?_; rw [norm_mul]
      have he : ‖airyContourIntegrand η (t : ℂ) u‖ ≤ Real.exp (1 / 3 + |t|) := by
        dsimp only [airyContourIntegrand]; rw [Complex.norm_exp, airyContour_exponent_re]
        apply Real.exp_le_exp.mpr
        simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        have := pow_le_one₀ hη.1.le hη.2.le (n := 3)
        have := mul_le_mul_of_nonneg_right (neg_le_abs t) hη.1.le
        have := mul_le_of_le_one_right (abs_nonneg t) hη.2.le; nlinarith [sq_nonneg u, hη.1]
      exact (mul_le_mul he (hF_bound η (Ioo_subset_Icc_self hη) u) (norm_nonneg _)
        (Real.exp_pos _).le).trans_eq (by ring)
    · refine Eventually.of_forall fun u ↦ ?_
      have h1 : Tendsto (fun η : ℝ ↦ airyContourIntegrand η (t : ℂ) u) (𝓝[>] 0)
          (𝓝 (Complex.exp (Complex.I * ((u : ℂ) ^ 3 / 3 + (t : ℂ) * (u : ℂ))))) := by
        have hc : Continuous fun η : ℝ ↦ airyContourIntegrand η (t : ℂ) u := by
          dsimp only [airyContourIntegrand, shiftZ]; fun_prop
        simpa [airyContourIntegrand, shiftZ] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      have h2 : Tendsto (fun η : ℝ ↦ F η u) (𝓝[>] 0) (𝓝 (F 0 u)) :=
        tendsto_integral_filter_of_dominated_convergence (fun x ↦ Real.exp R0 * ‖f x‖)
          (Eventually.of_forall fun η ↦ hmeas_Fu η u)
          (by filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with η hη
              exact Eventually.of_forall fun x ↦ hF_dom_x η (Ioo_subset_Icc_self hη) u x)
          (hf0_int.norm.const_mul _) (Eventually.of_forall fun x ↦
            ((by dsimp only [shiftZ]; fun_prop : Continuous fun η : ℝ ↦
              Complex.exp (Complex.I * (x : ℂ) * shiftZ η u) * f x).tendsto 0).mono_left
              nhdsWithin_le_nhds)
      exact h1.mul h2
  have hconst : Tendsto (fun η : ℝ ↦ (2 * Real.pi : ℂ)⁻¹ * ∫ u : ℝ,
      airyContourIntegrand η (t : ℂ) u * F η u) (𝓝[>] 0) (𝓝 (airyTransform f t)) :=
    tendsto_const_nhds.congr' (by filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
                                  exact hfubini η hη)
  rw [tendsto_nhds_unique hconst hlim_u]
  have hsub := Measure.integral_comp_mul_left (fun u : ℝ ↦
    Complex.exp (Complex.I * ((u : ℂ) ^ 3 / 3 + (t : ℂ) * (u : ℂ))) * F 0 u) (2 * Real.pi)
  rw [abs_of_pos (by positivity : (0 : ℝ) < (2 * Real.pi)⁻¹), Complex.real_smul] at hsub
  push_cast at hsub; rw [← hsub, Real.fourierInv_eq']
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_); dsimp only
  have hF0 : F 0 (2 * Real.pi * ξ) = 𝓕⁻ f ξ := by
    rw [Real.fourierInv_eq']; refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only [shiftZ]; rw [smul_eq_mul, show inner ℝ x ξ = x * ξ by simp [mul_comm]]
    congr 2; push_cast; ring
  rw [hF0, smul_eq_mul, show inner ℝ ξ t = ξ * t by simp [mul_comm], ← mul_assoc (Complex.exp _),
    ← Complex.exp_add]; congr 2; push_cast; ring

private lemma ofReal_integral (f : ℝ → ℝ) : ((∫ x : ℝ, f x : ℝ) : ℂ) = ∫ x : ℝ, (f x : ℂ) :=
  (integral_ofReal (𝕜 := ℂ)).symm

private lemma memLp_and_integral_norm_sq_fourierInv {g : ℝ → ℂ}
    (hg1 : Integrable g) (hg2 : MemLp g 2) :
    MemLp (𝓕⁻ g) 2 ∧ ∫ t : ℝ, ‖𝓕⁻ g t‖ ^ 2 = ∫ ξ : ℝ, ‖g ξ‖ ^ 2 := by
  let G : Lp ℂ 2 (volume : Measure ℝ) := hg2.toLp g
  let H : Lp ℂ 2 (volume : Measure ℝ) := 𝓕⁻ G
  have hcont : Continuous (𝓕⁻ g) := continuous_fourierInv hg1
  have hae_zero : (fun x : ℝ ↦ H x - 𝓕⁻ g x) =ᵐ[volume] 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (((Lp.memLp H).locallyIntegrable (by norm_num)).sub hcont.locallyIntegrable)
      fun φ hφ_sm hφ_cs ↦ ?_
    let ψ : SchwartzMap ℝ ℂ :=
      (hφ_cs.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hφ_sm)
    have hH_int : Integrable (fun x : ℝ ↦ ψ x * H x) := by
      have hψ2 := (memLp_two_iff_integrable_sq_norm ψ.continuous.aestronglyMeasurable).mp
        (ψ.memLp 2 (by norm_num) volume)
      have hH2 := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable H)).mp (Lp.memLp H)
      refine ((hψ2.add hH2).div_const 2).mono'
        (ψ.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable H))
        (Eventually.of_forall fun x ↦ by
          dsimp only [Pi.add_apply]; rw [norm_mul]; nlinarith [sq_nonneg (‖ψ x‖ - ‖H x‖)])
    have hFg_int : Integrable (fun x : ℝ ↦ ψ x * 𝓕⁻ g x) :=
      (ψ.integrable.norm.const_mul (∫ ξ : ℝ, ‖g ξ‖)).mono'
        (ψ.continuous.aestronglyMeasurable.mul hcont.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ by
          rw [norm_mul, mul_comm, Real.fourierInv_eq_fourier_neg]
          exact mul_le_mul_of_nonneg_right (Real.norm_fourier_le_integral_norm g (-x))
            (norm_nonneg _))
    have hleft : ∫ x : ℝ, ψ x * H x = ∫ ξ : ℝ, 𝓕⁻ ψ ξ * g ξ := by
      have h1 : Lp.toTemperedDistribution H ψ = ∫ x : ℝ, ψ x * H x := by
        simp [Lp.toTemperedDistribution_apply, smul_eq_mul]
      have h2 : Lp.toTemperedDistribution H ψ = Lp.toTemperedDistribution G (𝓕⁻ ψ) := by
        dsimp only [H]
        rw [← Lp.fourierInv_toTemperedDistribution_eq G, TemperedDistribution.fourierInv_apply]
      rw [← h1, h2, Lp.toTemperedDistribution_apply]
      exact integral_congr_ae (hg2.coeFn_toLp.mono fun ξ hξ ↦ by simp [G, hξ, smul_eq_mul])
    have hright : ∫ x : ℝ, ψ x * 𝓕⁻ g x = ∫ ξ : ℝ, 𝓕⁻ ψ ξ * g ξ := by
      have hswap := VectorFourier.integral_fourierIntegral_smul_eq_flip
        (e := Real.fourierChar) (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
        (L := -innerₗ ℝ) Real.continuous_fourierChar continuous_inner.neg hg1 ψ.integrable
      rw [show (-innerₗ ℝ).flip = -innerₗ ℝ by ext; simp] at hswap
      rw [show (∫ x : ℝ, ψ x * 𝓕⁻ g x) = ∫ x : ℝ,
            VectorFourier.fourierIntegral Real.fourierChar volume (-innerₗ ℝ) g x • ψ x from
          integral_congr_ae (Eventually.of_forall fun x ↦ by
            dsimp only; rw [smul_eq_mul, mul_comm]; rfl),
        show (∫ ξ : ℝ, 𝓕⁻ ψ ξ * g ξ) = ∫ ξ : ℝ,
            g ξ • VectorFourier.fourierIntegral Real.fourierChar volume (-innerₗ ℝ) ψ ξ from
          integral_congr_ae (Eventually.of_forall fun ξ ↦ by
            dsimp only; rw [smul_eq_mul, mul_comm, SchwartzMap.fourierInv_coe]; rfl), hswap]
    have hsub : ∫ x : ℝ, φ x • (H x - 𝓕⁻ g x) = (∫ x : ℝ, ψ x * H x) - ∫ x : ℝ, ψ x * 𝓕⁻ g x := by
      rw [← integral_sub hH_int hFg_int]; refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only; rw [Complex.real_smul]
      change (φ x : ℂ) * (H x - 𝓕⁻ g x) = (φ x : ℂ) * H x - (φ x : ℂ) * 𝓕⁻ g x; ring
    rw [hsub, hleft, hright, sub_self]
  have hae : (H : ℝ → ℂ) =ᵐ[volume] 𝓕⁻ g := hae_zero.mono fun x hx ↦ sub_eq_zero.mp hx
  have hnorm_sq (F : Lp ℂ 2 (volume : Measure ℝ)) : ‖F‖ ^ 2 = ∫ x : ℝ, ‖F x‖ ^ 2 := by
    apply Complex.ofReal_injective
    have h1 : ((‖F‖ ^ 2 : ℝ) : ℂ) = ⟪F, F⟫ := by
      rw [Complex.ofReal_pow]; exact (inner_self_eq_norm_sq_to_K F).symm
    rw [h1, ofReal_integral, L2.inner_def]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only; rw [Complex.ofReal_pow]; exact inner_self_eq_norm_sq_to_K (F x))
  refine ⟨(Lp.memLp H).ae_eq hae, ?_⟩
  calc ∫ t : ℝ, ‖𝓕⁻ g t‖ ^ 2 = ∫ t : ℝ, ‖H t‖ ^ 2 :=
        integral_congr_ae (hae.symm.mono fun t ht ↦ by dsimp only; rw [ht])
    _ = ‖H‖ ^ 2 := (hnorm_sq H).symm
    _ = ‖G‖ ^ 2 := by rw [show ‖H‖ = ‖G‖ from (Lp.fourierTransformₗᵢ ℝ ℂ).symm.norm_map G]
    _ = ∫ ξ : ℝ, ‖G ξ‖ ^ 2 := hnorm_sq G
    _ = ∫ ξ : ℝ, ‖g ξ‖ ^ 2 :=
        integral_congr_ae (hg2.coeFn_toLp.mono fun ξ hξ ↦ by dsimp only; rw [hξ])

private lemma airyTransform_plancherel_aux {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f)
    (hsupp : HasCompactSupport f) :
    MemLp (airyTransform f) 2 ∧ ∫ t : ℝ, ‖airyTransform f t‖ ^ 2 = ∫ x : ℝ, ‖f x‖ ^ 2 := by
  have hf1 : Integrable f := by
    simpa [iteratedDeriv_zero] using integrable_iteratedDeriv_of_contDiff_two hf hsupp 0 (by omega)
  have hf2 : MemLp f 2 := hf.continuous.memLp_of_hasCompactSupport hsupp
  have hdecay := Real.one_add_sq_mul_norm_fourier_le hf
    (fun k hk ↦ integrable_iteratedDeriv_of_contDiff_two hf hsupp k hk)
  set C : ℝ := (∫ v : ℝ, ‖f v‖) + (4 * Real.pi ^ 2)⁻¹ * ∫ v : ℝ, ‖iteratedDeriv 2 f v‖
  have hC_nonneg : 0 ≤ C := add_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)
    (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ norm_nonneg _))
  have hF_bound (ξ : ℝ) : ‖𝓕⁻ f ξ‖ ≤ C * (1 + ξ ^ 2)⁻¹ := by
    rw [Real.fourierInv_eq_fourier_neg, ← div_eq_mul_inv,
      le_div_iff₀ (by positivity : 0 < 1 + ξ ^ 2), mul_comm]
    simpa [neg_sq] using hdecay (-ξ)
  let h : ℝ → ℂ := fun ξ ↦ Complex.exp (Complex.I * ((2 * Real.pi * (ξ : ℂ)) ^ 3 / 3)) * 𝓕⁻ f ξ
  have hh_norm (ξ : ℝ) : ‖h ξ‖ = ‖𝓕⁻ f ξ‖ := by
    dsimp only [h]; rw [norm_mul, show Complex.I * ((2 * Real.pi * (ξ : ℂ)) ^ 3 / 3) =
      Complex.I * ((((2 * Real.pi * ξ) ^ 3 / 3 : ℝ) : ℂ)) by push_cast; ring,
      Complex.norm_exp_I_mul_ofReal, one_mul]
  have hh_cont : Continuous h :=
    (by fun_prop : Continuous fun ξ : ℝ ↦
      Complex.exp (Complex.I * ((2 * Real.pi * (ξ : ℂ)) ^ 3 / 3))).mul (continuous_fourierInv hf1)
  have hh1 : Integrable h := (integrable_inv_one_add_sq.const_mul C).mono'
    hh_cont.aestronglyMeasurable (Eventually.of_forall fun ξ ↦ by rw [hh_norm]; exact hF_bound ξ)
  have hh2 : MemLp h 2 := by
    rw [memLp_two_iff_integrable_sq_norm hh_cont.aestronglyMeasurable]
    refine (hh1.norm.const_mul C).mono' (hh_cont.norm.pow 2).aestronglyMeasurable
      (Eventually.of_forall fun ξ ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq, hh_norm]
    exact mul_le_mul_of_nonneg_right ((hF_bound ξ).trans (mul_le_of_le_one_right hC_nonneg
      (inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg ξ])))) (norm_nonneg _)
  have h1 := memLp_and_integral_norm_sq_fourierInv hh1 hh2
  have h2 := memLp_and_integral_norm_sq_fourierInv hf1 hf2
  rw [show airyTransform f = 𝓕⁻ h from funext fun t ↦ airyTransform_eq_fourierInv hf hsupp t]
  refine ⟨h1.1, ?_⟩; rw [h1.2, ← h2.2]
  exact integral_congr_ae (Eventually.of_forall fun ξ ↦ by dsimp only; rw [hh_norm])

/-- Square-integrability of `airyTransform f` for compactly supported `C^2` functions. -/
theorem integrable_norm_sq_airyTransform {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f)
    (hsupp : HasCompactSupport f) : Integrable (fun t : ℝ ↦ ‖airyTransform f t‖ ^ 2) :=
  (memLp_two_iff_integrable_sq_norm
    (airyTransform_plancherel_aux hf hsupp).1.aestronglyMeasurable).mp
    (airyTransform_plancherel_aux hf hsupp).1

/-- **Plancherel isometry of the Airy transform**: for every compactly supported `C^2` function
`f : ℝ → ℂ`, `∫ t, ‖airyTransform f t‖ ^ 2 = ∫ x, ‖f x‖ ^ 2`. -/
theorem integral_norm_sq_airyTransform {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f)
    (hsupp : HasCompactSupport f) : ∫ t : ℝ, ‖airyTransform f t‖ ^ 2 = ∫ x : ℝ, ‖f x‖ ^ 2 :=
  (airyTransform_plancherel_aux hf hsupp).2

/-- **Airy Schrödinger diagonalization**: the Airy transform intertwines `-d²/dx² + (x + λ)` with
multiplication by `-t + λ`. -/
theorem airyTransform_schrodinger {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f)
    (hsupp : HasCompactSupport f) (lam t : ℝ) :
    airyTransform (fun x ↦ -(deriv (deriv f) x) + ((x + lam : ℝ) : ℂ) * f x) t =
      ((-t + lam : ℝ) : ℂ) * airyTransform f t := by
  let g : ℝ → ℂ := fun x ↦ (Real.airyAi (t + x) : ℂ)
  let g' : ℝ → ℂ := fun x ↦ ((deriv Real.airyAi (t + x) : ℝ) : ℂ)
  let g'' : ℝ → ℂ := fun x ↦ (((t + x) * Real.airyAi (t + x) : ℝ) : ℂ)
  have hg_d (x : ℝ) : HasDerivAt g (g' x) x :=
    (((Real.differentiable_airyAi (t + x)).hasDerivAt.comp x
      ((hasDerivAt_id x).const_add t)).congr_deriv (mul_one _)).ofReal_comp
  have hg'_d (x : ℝ) : HasDerivAt g' (g'' x) x := by
    have hd_diff : Differentiable ℝ (deriv Real.airyAi) := by
      simpa [iteratedDeriv_one] using Real.contDiff_airyAi.differentiable_iteratedDeriv 1 (by simp)
    have hr := ((hd_diff (t + x)).hasDerivAt.comp x
      ((hasDerivAt_id x).const_add t)).congr_deriv (mul_one _)
    rw [Real.deriv_deriv_airyAi] at hr; exact hr.ofReal_comp
  have hg_cont : Continuous g := by dsimp only [g]; fun_prop
  have hg'_cont : Continuous g' := Complex.continuous_ofReal.comp
    ((Real.contDiff_airyAi.continuous_deriv (by simp)).comp (continuous_const.add continuous_id))
  have hg''_cont : Continuous g'' := by dsimp only [g'']; fun_prop
  have hf'_cont : Continuous (deriv f) := hf.continuous_deriv (by norm_num)
  have hf''_cont : Continuous (deriv (deriv f)) := by
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using hf.continuous_iteratedDeriv 2 le_rfl
  have hint {a b : ℝ → ℂ} (ha : Continuous a) (hb : Continuous b) (hcs : HasCompactSupport b) :
      Integrable (fun x ↦ a x * b x) := (ha.mul hb).integrable_of_hasCompactSupport hcs.mul_left
  have hcs1 := HasCompactSupport.deriv hsupp
  have hgf' := hint hg_cont hf'_cont hcs1; have hg'f' := hint hg'_cont hf'_cont hcs1
  have hgf'' := hint hg_cont hf''_cont (HasCompactSupport.deriv hcs1)
  have hg'f := hint hg'_cont hf.continuous hsupp; have hg''f := hint hg''_cont hf.continuous hsupp
  have hibp1 := integral_eq_zero_of_hasDerivAt_of_integrable
    (fun x ↦ (hg_d x).mul ((hf.deriv' (n := 1)).differentiable one_ne_zero x).hasDerivAt)
    (hg'f'.add hgf'') hgf'
  have hibp2 := integral_eq_zero_of_hasDerivAt_of_integrable
    (fun x ↦ (hg'_d x).mul (hf.differentiable (by norm_num) x).hasDerivAt) (hg''f.add hg'f') hg'f
  rw [integral_add hg'f' hgf''] at hibp1; rw [integral_add hg''f hg'f'] at hibp2
  have hsecond : ∫ x : ℝ, g x * (-(deriv (deriv f) x)) = ∫ x : ℝ, -(g'' x * f x) := by
    rw [show (fun x ↦ g x * -(deriv (deriv f) x)) = fun x ↦ -(g x * deriv (deriv f) x) by ext; ring,
      integral_neg, integral_neg]; linear_combination hibp2 - hibp1
  have hpot : Integrable (fun x : ℝ ↦ g x * (((x + lam : ℝ) : ℂ) * f x)) :=
    hint hg_cont ((Complex.continuous_ofReal.comp
      (continuous_id.add continuous_const)).mul hf.continuous) hsupp.mul_left
  rw [airyTransform_def, airyTransform_def, ← integral_const_mul]
  calc ∫ x : ℝ, g x * (-(deriv (deriv f) x) + ((x + lam : ℝ) : ℂ) * f x)
      = (∫ x : ℝ, g x * -(deriv (deriv f) x)) + ∫ x : ℝ, g x * (((x + lam : ℝ) : ℂ) * f x) := by
          rw [← integral_add (hgf''.neg.congr
            (Eventually.of_forall fun x ↦ by dsimp only [Pi.neg_apply]; ring)) hpot]
          exact integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only; ring)
    _ = ∫ x : ℝ, (-(g'' x * f x) + g x * (((x + lam : ℝ) : ℂ) * f x)) := by
          rw [hsecond]; exact (integral_add hg''f.neg hpot).symm
    _ = ∫ x : ℝ, ((-t + lam : ℝ) : ℂ) * (g x * f x) :=
          integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only [g, g'']; push_cast; ring)

/-- Real-valued Plancherel isometry of the Airy transform on compactly supported `C^2` functions. -/
theorem integral_norm_sq_airyTransform_real {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hsupp : HasCompactSupport f) :
    ∫ t : ℝ, (∫ x : ℝ, Real.airyAi (t + x) * f x) ^ 2 = ∫ x : ℝ, (f x) ^ 2 := by
  let fc : ℝ → ℂ := fun x ↦ (f x : ℂ)
  have hfc_cd : ContDiff ℝ 2 fc := Complex.ofRealCLM.contDiff.comp hf
  have hplanch := integral_norm_sq_airyTransform hfc_cd (hsupp.comp_left Complex.ofReal_zero)
  have hlhs : (fun t : ℝ ↦ ‖airyTransform fc t‖ ^ 2) =
      fun t : ℝ ↦ (∫ x : ℝ, Real.airyAi (t + x) * f x) ^ 2 := by
    ext t
    have heq : airyTransform fc t = ((∫ x : ℝ, Real.airyAi (t + x) * f x : ℝ) : ℂ) := by
      rw [airyTransform_def, ofReal_integral]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [fc])
    rw [heq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hrhs : (fun x : ℝ ↦ ‖fc x‖ ^ 2) = fun x : ℝ ↦ (f x) ^ 2 := by ext x; simp [fc, sq_abs]
  rwa [hlhs, hrhs] at hplanch

/-- Real-valued Airy Schrödinger diagonalization on compactly supported `C^2` functions. -/
theorem airyTransform_schrodinger_real {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hsupp : HasCompactSupport f) (lam t : ℝ) :
    (∫ x : ℝ, Real.airyAi (t + x) * (-(deriv (deriv f) x) + (x + lam) * f x)) =
      (-t + lam) * ∫ x : ℝ, Real.airyAi (t + x) * f x := by
  let fc : ℝ → ℂ := fun x ↦ (f x : ℂ)
  have hfc_cd : ContDiff ℝ 2 fc := Complex.ofRealCLM.contDiff.comp hf
  have hd1 : deriv fc = fun x ↦ ((deriv f x : ℝ) : ℂ) :=
    funext fun x ↦ ((hf.differentiable (by norm_num) x).hasDerivAt.ofReal_comp).deriv
  have hd2 : deriv (deriv fc) = fun x ↦ ((deriv (deriv f) x : ℝ) : ℂ) := by
    rw [hd1]; exact funext fun x ↦
      (((hf.deriv' (n := 1)).differentiable one_ne_zero x).hasDerivAt.ofReal_comp).deriv
  have hsch := airyTransform_schrodinger hfc_cd (hsupp.comp_left Complex.ofReal_zero) lam t
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, ofReal_integral, ofReal_integral,
    show (∫ x : ℝ, ((Real.airyAi (t + x) * (-(deriv (deriv f) x) + (x + lam) * f x) : ℝ) : ℂ)) =
        airyTransform (fun x ↦ -(deriv (deriv fc) x) + ((x + lam : ℝ) : ℂ) * fc x) t by
      rw [airyTransform_def, hd2]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [fc]),
    show (∫ x : ℝ, ((Real.airyAi (t + x) * f x : ℝ) : ℂ)) = airyTransform fc t by
      rw [airyTransform_def]; exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [fc]),
    hsch]

/-! ### 4. Entire analyticity of Airy transforms of `L²(Ioi s)` functions -/

private lemma exists_airyAi_and_deriv_complex_exp_bound (R : ℝ) :
    ∃ C > 0, ∀ z : ℂ, ‖z‖ ≤ R → ∀ y : ℝ,
      ‖TauCeti.airyAi (z + (y : ℂ))‖ ≤ C * Real.exp (-y) ∧
        ‖deriv TauCeti.airyAi (z + (y : ℂ))‖ ≤ C * Real.exp (-y) := by
  set R' : ℝ := max R 0; set E : ℝ := Real.exp (1 / 3 + R' + R' ^ 2 / 2)
  set K : ℝ := (2 * Real.pi)⁻¹ * E; set I0 : ℝ := ∫ t : ℝ, Real.exp (-(1 / 2 : ℝ) * t ^ 2)
  set I1 : ℝ := ∫ t : ℝ, (|t| + 1) * Real.exp (-(1 / 2 : ℝ) * t ^ 2)
  have hI0_pos : 0 < I0 := by dsimp only [I0]; rw [integral_gaussian]; positivity
  have hI1_int : Integrable (fun t : ℝ ↦ (|t| + 1) * Real.exp (-(1 / 2 : ℝ) * t ^ 2)) :=
    ((integrable_pow_abs_mul_exp_neg_sq (by norm_num : (0 : ℝ) < 1 / 2) 1).add
      (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2))).congr
      (Eventually.of_forall fun t ↦ by dsimp only [Pi.add_apply]; rw [pow_one]; ring)
  have hI0_le_I1 : I0 ≤ I1 := integral_mono (integrable_exp_neg_mul_sq (by norm_num)) hI1_int
    fun t ↦ by nlinarith [abs_nonneg t, Real.exp_pos (-(1 / 2 : ℝ) * t ^ 2)]
  set C : ℝ := K * I1
  refine ⟨C, mul_pos (by dsimp only [K, E]; positivity) (lt_of_lt_of_le hI0_pos hI0_le_I1),
    fun z hz y ↦ ?_⟩
  have hz' : ‖z‖ ≤ R' := hz.trans (le_max_left R 0)
  have hre : |z.re| ≤ R' := (Complex.abs_re_le_norm z).trans hz'
  have him : |z.im| ≤ R' := (Complex.abs_im_le_norm z).trans hz'
  have hexp_bound : Real.exp (1 ^ 3 / 3 - (z + (y : ℂ)).re * 1 + (z + (y : ℂ)).im ^ 2 / (2 * 1)) ≤
      E * Real.exp (-y) := by
    dsimp only [E]; rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
    simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, add_zero,
      mul_one, one_pow]
    have : -z.re ≤ R' := by linarith [(abs_le.mp hre).1]
    have : z.im ^ 2 ≤ R' ^ 2 := by nlinarith [(abs_le.mp him).1, (abs_le.mp him).2]
    linarith
  have hderiv_eq : deriv TauCeti.airyAi = deriv (airyContour 1) :=
    congrArg deriv (funext fun w ↦ (airyContour_eq_airyAi zero_lt_one w).symm)
  constructor
  · rw [← airyContour_eq_airyAi zero_lt_one]
    calc ‖airyContour 1 (z + (y : ℂ))‖
        ≤ (2 * Real.pi)⁻¹ * (E * Real.exp (-y)) * I0 := (norm_airyContour_le zero_lt_one _).trans
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_bound (by positivity))
              hI0_pos.le)
      _ = K * I0 * Real.exp (-y) := by dsimp only [K]; ring
      _ ≤ C * Real.exp (-y) := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hI0_le_I1 (by dsimp only [K, E]; positivity))
            (Real.exp_pos _).le
  · rw [hderiv_eq, (hasDerivAt_airyContour zero_lt_one (z + (y : ℂ))).deriv, norm_mul, norm_inv,
      norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
    have hint_le : ‖∫ t : ℝ, Complex.I * shiftZ 1 t * airyContourIntegrand 1 (z + (y : ℂ)) t‖ ≤
        (E * Real.exp (-y)) * I1 := by
      refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
        (Eventually.of_forall fun _ ↦ norm_nonneg _) (hI1_int.const_mul _)
        (Eventually.of_forall fun t ↦ ?_)).trans_eq (integral_const_mul _ _))
      dsimp only; rw [norm_mul, norm_mul, Complex.norm_I, one_mul]
      have hp := (norm_airyContourIntegrand_le zero_lt_one (z + (y : ℂ)) t).trans
        (mul_le_mul_of_nonneg_right hexp_bound (Real.exp_pos _).le)
      exact (mul_le_mul (norm_shiftZ_le zero_le_one t) hp (norm_nonneg _)
        (by positivity)).trans_eq (by ring)
    have := mul_le_mul_of_nonneg_left hint_le (by positivity : 0 ≤ (2 * Real.pi)⁻¹)
    dsimp only [C, K]; linarith

/-- Uniform exponential decay of `TauCeti.airyAi (z + y)` on complex balls `‖z‖ ≤ R`. -/
theorem exists_airyAi_complex_exp_bound (R : ℝ) :
    ∃ C > 0, ∀ z : ℂ, ‖z‖ ≤ R → ∀ y : ℝ, 0 ≤ y →
      ‖TauCeti.airyAi (z + (y : ℂ))‖ ≤ C * Real.exp (-y) :=
  let ⟨C, hC, h⟩ := exists_airyAi_and_deriv_complex_exp_bound R
  ⟨C, hC, fun z hz y _ ↦ (h z hz y).1⟩

private lemma integrableOn_exp_neg_mul_abs_of_memLp {s : ℝ} {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Ioi s))) :
    IntegrableOn (fun y : ℝ ↦ Real.exp (-y) * |f y|) (Set.Ioi s) := by
  have hexp2 : IntegrableOn (fun y : ℝ ↦ Real.exp (-y) ^ 2) (Set.Ioi s) :=
    (integrableOn_exp_mul_Ioi (a := -2) (by norm_num) s).congr
      (Eventually.of_forall fun y ↦ by dsimp only; rw [← Real.exp_natCast_mul]; congr 1; ring)
  have hmeas : AEStronglyMeasurable (fun y : ℝ ↦ Real.exp (-y) * |f y|)
      (volume.restrict (Set.Ioi s)) :=
    (by fun_prop : Continuous fun y : ℝ ↦ Real.exp (-y)).aestronglyMeasurable.mul
      (continuous_abs.comp_aestronglyMeasurable hf.aestronglyMeasurable)
  refine ((hexp2.add hf.integrable_sq).div_const 2).mono' hmeas (Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))]
  dsimp only [Pi.add_apply]; have := sq_abs (f y); nlinarith [sq_nonneg (Real.exp (-y) - |f y|)]

private lemma aestronglyMeasurable_comp_add_mul {s : ℝ} {g : ℂ → ℂ} (hg : Continuous g)
    {f : ℝ → ℝ} (hf : MemLp f 2 (volume.restrict (Set.Ioi s))) (z : ℂ) :
    AEStronglyMeasurable (fun y : ℝ ↦ g (z + (y : ℂ)) * (f y : ℂ))
      (volume.restrict (Set.Ioi s)) :=
  (hg.comp (continuous_const.add Complex.continuous_ofReal)).aestronglyMeasurable.mul
    (Complex.continuous_ofReal.comp_aestronglyMeasurable hf.aestronglyMeasurable)

/-- Integrability of `y ↦ TauCeti.airyAi (z + y) * f y` on `Ioi s` for every `f ∈ L²(Ioi s)`
and every `z : ℂ`. -/
theorem integrableOn_airyAi_mul_of_memLp {s : ℝ} {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Ioi s))) (z : ℂ) :
    IntegrableOn (fun y : ℝ ↦ TauCeti.airyAi (z + (y : ℂ)) * (f y : ℂ)) (Set.Ioi s) := by
  obtain ⟨C, _, hC⟩ := exists_airyAi_and_deriv_complex_exp_bound ‖z‖
  refine ((integrableOn_exp_neg_mul_abs_of_memLp hf).const_mul C).mono'
    (aestronglyMeasurable_comp_add_mul TauCeti.differentiable_airyAi.continuous hf z)
    (Eventually.of_forall fun y ↦ ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hC z le_rfl y).1 (abs_nonneg _)

/-- **Entire analyticity of the half-line Airy transform**: for every `f ∈ L²(Ioi s)`, the function
`z ↦ ∫ y in Ioi s, Ai(z + y) * f(y)` is entire (`Differentiable ℂ`). -/
theorem differentiable_airyTransform_Ioi {s : ℝ} {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Ioi s))) :
    Differentiable ℂ (fun z : ℂ ↦ ∫ y in Set.Ioi s, TauCeti.airyAi (z + (y : ℂ)) * (f y : ℂ)) := by
  intro z₀; obtain ⟨C, _, hC⟩ := exists_airyAi_and_deriv_complex_exp_bound (‖z₀‖ + 1)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Set.Ioi s)) (s := Metric.ball z₀ 1)
    (F := fun z (y : ℝ) ↦ TauCeti.airyAi (z + (y : ℂ)) * (f y : ℂ))
    (F' := fun z (y : ℝ) ↦ deriv TauCeti.airyAi (z + (y : ℂ)) * (f y : ℂ))
    (bound := fun y ↦ C * (Real.exp (-y) * |f y|))
    (Metric.ball_mem_nhds z₀ zero_lt_one)
    (Eventually.of_forall (aestronglyMeasurable_comp_add_mul
      TauCeti.differentiable_airyAi.continuous hf))
    (integrableOn_airyAi_mul_of_memLp hf z₀)
    (aestronglyMeasurable_comp_add_mul differentiable_deriv_airyAi.continuous hf z₀)
    (Eventually.of_forall fun y z hz ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hC z (norm_le_of_mem_ball_one hz) y).2 (abs_nonneg _))
    ((integrableOn_exp_neg_mul_abs_of_memLp hf).const_mul C)
    (Eventually.of_forall fun y z _ ↦
      (((TauCeti.differentiable_airyAi (z + (y : ℂ))).hasDerivAt.comp z
        ((hasDerivAt_id z).add_const (y : ℂ))).congr_deriv (mul_one _)).mul_const
          (f y : ℂ))).2.differentiableAt

end ProbabilityTheory
