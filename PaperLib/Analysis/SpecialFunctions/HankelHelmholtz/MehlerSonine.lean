module

public import PaperLib.Analysis.CylinderFunction.Hankel
public import PaperLib.Analysis.PlanarElasticScattering.CylindricalWave.WeberBessel
public import PaperLib.Analysis.SpecialFunctions.ComplexBesselK

import PaperLib.Analysis.Fourier.HankelTransform
import PaperLib.Analysis.PlanarElasticScattering.CylindricalWave.Wronskian
import PaperLib.Analysis.SpecialFunctions.BesselAsymptotics
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Complex–Real Weber Bridge, Resolvent Hankel Transform, and Mehler–Sonine Representation

This module connects the general complex-order Weber–Bessel and Hankel functions
(`Complex.besselY`, `Complex.hankelH1`, `Complex.hankelH2`) to Neumann's integer-order real
functions (`Real.besselYInt`, `Complex.hankelH1Int`, `Complex.hankelH2Int`), links Macdonald's
modified Bessel function `Complex.besselK` to the Hankel functions along the imaginary rays,
evaluates the 2D radial resolvent Hankel transform, and derives the Mehler–Sonine oscillatory
integral representations of `J_0` and `Y_0`.

## Main declarations

* **Complex–Real Weber & Hankel bridge** (`namespace Complex`):
  `Complex.besselY_intCast_ofReal_of_pos`, `Complex.hankelH1_intCast_ofReal_of_pos`,
  `Complex.hankelH2_intCast_ofReal_of_pos`.
* **Macdonald–Hankel analytic connection** (`namespace Complex`):
  `Complex.besselK_eq_hankelH1_of_sin_ne_zero`, `Complex.besselK_eq_hankelH2_of_sin_ne_zero`,
  `Complex.besselK_eq_hankelH1`, `Complex.besselK_eq_hankelH2`,
  `Complex.besselK_zero_eq_hankelH1`, `Complex.besselK_zero_eq_hankelH2`.
* **2D resolvent Hankel integral** (`namespace Real`, `namespace Complex`):
  `Real.integrableOn_mul_besselJ_zero_div_sq_add_sq`,
  `Real.integral_mul_besselJ_zero_div_sq_add_sq`,
  `Complex.integrableOn_mul_besselJ_zero_div_sq_add_sq`,
  `Complex.integral_mul_besselJ_zero_div_sq_add_sq`.
* **Mehler–Sonine oscillatory integrals** (`namespace Real`, `namespace Complex`):
  `Real.intervalIntegrable_cos_div_sqrt_sq_sub_one`,
  `Real.intervalIntegrable_sin_div_sqrt_sq_sub_one`,
  `Complex.intervalIntegrable_exp_neg_I_mul_div_sqrt_sq_sub_one`,
  `Complex.besselK_zero_eq_integral_Ioi_one`,
  `Real.tendsto_integral_cos_div_sqrt_sq_sub_one`,
  `Real.tendsto_integral_sin_div_sqrt_sq_sub_one`,
  `Real.besselYInt_zero_eq_mehlerSonine`.
* **Witnesses**:
  `Complex.hankelH2_zero_one_ne_zero`,
  `Real.integral_mul_besselJ_zero_div_sq_add_sq_one_pos`,
  `Complex.besselK_zero_one_add_I_eq_hankelH2`.

## References

* Matteo E. Masciocchi, Ermanno Citraro, Alexandre Dély, Lyes Rahmouni, Adrien Merlini, et al.,
  *On some Operator Filtering Strategies Based on Suitably Modified Green's Functions*,
  arXiv:2307.09276 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped Nat Real InnerProductSpace FourierTransform

/-! ### Section 1: Complex–Real Weber and Hankel Bridge -/

namespace Complex

private lemma besselY_natCast_ofReal_of_pos (k : ℕ) {x : ℝ} (hx : 0 < x) :
    besselY (k : ℂ) (x : ℂ) = (Real.besselYInt k x : ℂ) := by
  have hx_ne : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  rw [show (k : ℂ) = ((k : ℤ) : ℂ) by rfl, besselY_intCast (k : ℤ) hx_ne, Int.cast_natCast]
  have h1 := Real.deriv_besselJ_order_ofReal hx (k : ℝ)
  have h2 := Real.deriv_besselJ_order_ofReal hx (-(k : ℝ))
  simp only [ofReal_natCast, ofReal_neg] at h1 h2
  rw [← h1, ← h2]
  have hreal :
      (1 / Real.pi) * (deriv (fun t : ℝ ↦ Real.besselJ t x) k +
        (-1 : ℝ) ^ (k : ℤ) * deriv (fun t : ℝ ↦ Real.besselJ t x) (-(k : ℝ))) =
      Real.besselYInt k x := by
    have hs1 := Real.hasSum_deriv_order_besselJ_natCast hx k
    have hs2 := Real.hasSum_deriv_order_besselJ_neg_natCast hx k
    have hsum := hs1.add hs2
    have hJ := (Real.hasSum_besselJ_natCast k x).mul_left
      (2 * (Real.log (x / 2) + Real.eulerMascheroniConstant))
    have hY := Real.hasSum_besselYSeriesNat k x
    have heq := hsum.unique ((hJ.sub hY).congr_fun fun j ↦ by
      have hj : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
      have hjk : ((j + k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (j + k).factorial_ne_zero
      field_simp [hj, hjk]; ring)
    have hsing : ∑ j ∈ Finset.range k,
        ((k - 1 - j).factorial : ℝ) / (j.factorial : ℝ) * (x / 2) ^ (2 * (j : ℤ) - k) =
        Real.besselYSingularNat k x := by
      rw [Real.besselYSingularNat_def]
    rw [hsing] at heq
    rw [zpow_natCast, Real.besselYInt_natCast_of_pos k hx]
    linear_combination (1 / Real.pi) * heq
  rw [← hreal]
  push_cast
  rfl

/-- Compatibility between complex-order `Complex.besselY` and real integer-order
`Real.besselYInt` on `(0, ∞)` for every `n : ℤ`. -/
theorem besselY_intCast_ofReal_of_pos (n : ℤ) {x : ℝ} (hx : 0 < x) :
    besselY (n : ℂ) (x : ℂ) = (Real.besselYInt n x : ℂ) := by
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · exact besselY_natCast_ofReal_of_pos k hx
  · rw [besselY_neg_int (k : ℤ) (x : ℂ), Int.cast_natCast,
      besselY_natCast_ofReal_of_pos k hx, Real.besselYInt_neg_int (k : ℤ) x]
    push_cast
    rfl

/-- Compatibility between `Complex.hankelH1` and `Complex.hankelH1Int` on `(0, ∞)` for every
`n : ℤ`. -/
theorem hankelH1_intCast_ofReal_of_pos (n : ℤ) {x : ℝ} (hx : 0 < x) :
    hankelH1 (n : ℂ) (x : ℂ) = hankelH1Int n x := by
  rw [hankelH1_eq (n : ℂ) (ofReal_ne_zero.mpr hx.ne'), hankelH1Int_def,
    ← Real.ofReal_besselJ_intCast n x, besselY_intCast_ofReal_of_pos n hx]

/-- Compatibility between `Complex.hankelH2` and `Complex.hankelH2Int` on `(0, ∞)` for every
`n : ℤ`. -/
theorem hankelH2_intCast_ofReal_of_pos (n : ℤ) {x : ℝ} (hx : 0 < x) :
    hankelH2 (n : ℂ) (x : ℂ) = hankelH2Int n x := by
  rw [hankelH2_eq (n : ℂ) (ofReal_ne_zero.mpr hx.ne'), hankelH2Int_def,
    ← Real.ofReal_besselJ_intCast n x, besselY_intCast_ofReal_of_pos n hx]

/-! ### Section 2: Macdonald–Hankel Analytic Connection -/

private lemma I_mul_ofReal_cpow {r : ℝ} (hr : 0 < r) (μ : ℂ) :
    (I * (r : ℂ)) ^ μ = exp (I * Real.pi * μ / 2) * (r : ℂ) ^ μ := by
  have hr_ne : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
  have hI : I * (r : ℂ) = exp ((Real.log r : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * I) := by
    rw [exp_add, ← ofReal_exp, Real.exp_log hr, exp_ofReal_mul_I, Real.cos_pi_div_two,
      Real.sin_pi_div_two]
    simp [mul_comm]
  have him : ((Real.log r : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * I).im = Real.pi / 2 := by simp
  have hlog : log (I * (r : ℂ)) = (Real.log r : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * I := by
    rw [hI, log_exp (by rw [him]; linarith [Real.pi_pos]) (by rw [him]; linarith [Real.pi_pos])]
  rw [cpow_def_of_ne_zero (mul_ne_zero I_ne_zero hr_ne), hlog, cpow_def_of_ne_zero hr_ne,
    ← ofReal_log hr.le, add_mul, exp_add, mul_comm]
  congr 2
  push_cast
  ring

private lemma neg_I_mul_ofReal_cpow {r : ℝ} (hr : 0 < r) (μ : ℂ) :
    (-I * (r : ℂ)) ^ μ = exp (-I * Real.pi * μ / 2) * (r : ℂ) ^ μ := by
  have hr_ne : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
  have hI : -I * (r : ℂ) = exp ((Real.log r : ℂ) + ((-(Real.pi / 2) : ℝ) : ℂ) * I) := by
    rw [exp_add, ← ofReal_exp, Real.exp_log hr, exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp [mul_comm]
  have him : ((Real.log r : ℂ) + ((-(Real.pi / 2) : ℝ) : ℂ) * I).im = -(Real.pi / 2) := by simp
  have hlog : log (-I * (r : ℂ)) = (Real.log r : ℂ) + ((-(Real.pi / 2) : ℝ) : ℂ) * I := by
    rw [hI, log_exp (by rw [him]; linarith [Real.pi_pos]) (by rw [him]; linarith [Real.pi_pos])]
  rw [cpow_def_of_ne_zero (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) hr_ne), hlog,
    cpow_def_of_ne_zero hr_ne, ← ofReal_log hr.le, add_mul, exp_add, mul_comm]
  congr 2
  push_cast
  ring

private lemma besselJ_I_mul_ofReal (μ : ℂ) {x : ℝ} (hx : 0 < x) :
    besselJ μ (I * (x : ℂ)) = exp (I * Real.pi * μ / 2) * besselI μ (x : ℂ) := by
  have hx2 : 0 < x / 2 := half_pos hx
  rw [besselJ_def, besselI_def]
  dsimp only
  rw [show (I * (x : ℂ)) / 2 = I * ((x / 2 : ℝ) : ℂ) by push_cast; ring,
    I_mul_ofReal_cpow hx2 μ, show -(I * ((x / 2 : ℝ) : ℂ)) ^ 2 =
      ((x : ℂ) / 2) ^ 2 by push_cast; linear_combination -((x : ℂ) / 2) ^ 2 * I_sq]
  push_cast
  ring

private lemma besselJ_neg_I_mul_ofReal (μ : ℂ) {x : ℝ} (hx : 0 < x) :
    besselJ μ (-I * (x : ℂ)) = exp (-I * Real.pi * μ / 2) * besselI μ (x : ℂ) := by
  have hx2 : 0 < x / 2 := half_pos hx
  rw [besselJ_def, besselI_def]
  dsimp only
  rw [show (-I * (x : ℂ)) / 2 = -I * ((x / 2 : ℝ) : ℂ) by push_cast; ring,
    neg_I_mul_ofReal_cpow hx2 μ, show -(-I * ((x / 2 : ℝ) : ℂ)) ^ 2 =
      ((x : ℂ) / 2) ^ 2 by push_cast; linear_combination -((x : ℂ) / 2) ^ 2 * I_sq]
  push_cast
  ring

/-- Non-integer Macdonald–Hankel connection on `(0, ∞)` for `hankelH1`: for `sin (π * ν) ≠ 0`
and `0 < x`, `K_ν(x) = (π i / 2) * exp (i π ν / 2) * H_ν^{(1)}(i x)`. -/
theorem besselK_eq_hankelH1_of_sin_ne_zero {ν : ℝ} (hsin : Real.sin (Real.pi * ν) ≠ 0)
    {x : ℝ} (hx : 0 < x) :
    besselK ν (x : ℂ) =
      (Real.pi : ℂ) * I / 2 * exp (I * Real.pi * (ν : ℂ) / 2) *
        hankelH1 (ν : ℂ) (I * (x : ℂ)) := by
  have hxC : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have hIx : I * (x : ℂ) ≠ 0 := mul_ne_zero I_ne_zero hxC
  have hsinC : sin ((Real.pi : ℂ) * (ν : ℂ)) ≠ 0 := by
    rw [← ofReal_mul, ← ofReal_sin]
    exact ofReal_ne_zero.mpr hsin
  set e : ℂ := exp (I * Real.pi * (ν : ℂ) / 2)
  have he_ne : e ≠ 0 := exp_ne_zero _
  have hm1 : exp (I * Real.pi * -(ν : ℂ) / 2) = e⁻¹ := by
    rw [← exp_neg]; congr 1; ring
  have hm2 : exp (-I * Real.pi * (ν : ℂ)) = e⁻¹ ^ 2 := by
    rw [← exp_neg, ← exp_natCast_mul]; congr 1; push_cast; ring
  rw [hankelH1_eq_of_sin_ne_zero hIx hsinC, besselJ_I_mul_ofReal (-(ν : ℂ)) hx,
    besselJ_I_mul_ofReal (ν : ℂ) hx, besselK_eq_pi_div_two_mul_sin hsin (by simpa using hx),
    hm1, hm2]
  change _ = (Real.pi : ℂ) * I / 2 * e *
    ((e⁻¹ * besselI (-(ν : ℂ)) (x : ℂ) - e⁻¹ ^ 2 * (e * besselI (ν : ℂ) (x : ℂ))) /
      (I * sin ((Real.pi : ℂ) * (ν : ℂ))))
  field_simp [hsinC, I_ne_zero, he_ne]

/-- Non-integer Macdonald–Hankel connection on `(0, ∞)` for `hankelH2`: for `sin (π * ν) ≠ 0`
and `0 < x`, `K_ν(x) = -(π i / 2) * exp (-i π ν / 2) * H_ν^{(2)}(-i x)`. -/
theorem besselK_eq_hankelH2_of_sin_ne_zero {ν : ℝ} (hsin : Real.sin (Real.pi * ν) ≠ 0)
    {x : ℝ} (hx : 0 < x) :
    besselK ν (x : ℂ) =
      -(Real.pi : ℂ) * I / 2 * exp (-I * Real.pi * (ν : ℂ) / 2) *
        hankelH2 (ν : ℂ) (-I * (x : ℂ)) := by
  have hxC : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have hIx : -I * (x : ℂ) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr I_ne_zero) hxC
  have hsinC : sin ((Real.pi : ℂ) * (ν : ℂ)) ≠ 0 := by
    rw [← ofReal_mul, ← ofReal_sin]
    exact ofReal_ne_zero.mpr hsin
  set e : ℂ := exp (-I * Real.pi * (ν : ℂ) / 2)
  have he_ne : e ≠ 0 := exp_ne_zero _
  have hm1 : exp (-I * Real.pi * -(ν : ℂ) / 2) = e⁻¹ := by
    rw [← exp_neg]; congr 1; ring
  have hm2 : exp (I * Real.pi * (ν : ℂ)) = e⁻¹ ^ 2 := by
    rw [← exp_neg, ← exp_natCast_mul]; congr 1; push_cast; ring
  rw [hankelH2_eq_of_sin_ne_zero hIx hsinC, besselJ_neg_I_mul_ofReal (ν : ℂ) hx,
    besselJ_neg_I_mul_ofReal (-(ν : ℂ)) hx,
    besselK_eq_pi_div_two_mul_sin hsin (by simpa using hx), hm1, hm2]
  change _ = -(Real.pi : ℂ) * I / 2 * e *
    ((e⁻¹ ^ 2 * (e * besselI (ν : ℂ) (x : ℂ)) - e⁻¹ * besselI (-(ν : ℂ)) (x : ℂ)) /
      (I * sin ((Real.pi : ℂ) * (ν : ℂ))))
  field_simp [hsinC, I_ne_zero, he_ne]
  ring

private lemma cosh_le_cosh_of_abs_le {u v : ℝ} (huv : |u| ≤ v) : Real.cosh u ≤ Real.cosh v := by
  have h0 : 0 ≤ v := (abs_nonneg u).trans huv
  rw [← Real.cosh_abs u]
  have hdiff : Real.cosh v - Real.cosh |u| =
      (Real.exp v - Real.exp |u|) * (1 - Real.exp (-(|u| + v))) / 2 := by
    have he1 : Real.exp v * Real.exp (-(|u| + v)) = Real.exp (-|u|) := by
      rw [← Real.exp_add]; congr 1; ring
    have he2 : Real.exp |u| * Real.exp (-(|u| + v)) = Real.exp (-v) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [Real.cosh_eq, Real.cosh_eq, sub_mul, mul_sub, mul_one, mul_sub, mul_one, he1, he2]
    ring
  have h1 : 0 ≤ Real.exp v - Real.exp |u| := sub_nonneg.mpr (Real.exp_le_exp.mpr huv)
  have h2 : 0 ≤ 1 - Real.exp (-(|u| + v)) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith [abs_nonneg u]))
  linarith [mul_nonneg h1 h2]

private lemma continuous_besselK_order {x : ℝ} (hx : 0 < x) :
    Continuous fun ν : ℝ ↦ Real.besselK ν x := by
  rw [continuous_iff_continuousAt]
  intro ν₀
  rw [show (fun ν : ℝ ↦ Real.besselK ν x) =
      fun ν : ℝ ↦ ∫ t in Ioi (0 : ℝ), Real.exp (-x * Real.cosh t) * Real.cosh (ν * t) from
    funext fun ν ↦ Real.besselK_def ν x]
  refine continuousAt_of_dominated (bound := fun t ↦ Real.exp (-x * Real.cosh t) *
      Real.cosh ((|ν₀| + 1) * t)) ?_ ?_ (Real.integrableOn_exp_neg_mul_cosh_mul_cosh (|ν₀| + 1) hx)
      ?_
  · exact Eventually.of_forall fun ν ↦ (by fun_prop : Continuous _).aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds ν₀ one_pos] with ν hν
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    have hμ : |ν| ≤ |ν₀| + 1 := by
      have h1 := abs_sub_lt_iff.mp (by simpa [Real.dist_eq] using hν)
      rw [abs_le]
      constructor <;> linarith [le_abs_self ν₀, neg_le_abs ν₀]
    rw [Real.norm_of_nonneg (mul_pos (Real.exp_pos _) (Real.cosh_pos _)).le]
    refine mul_le_mul_of_nonneg_left (cosh_le_cosh_of_abs_le ?_) (Real.exp_pos _).le
    rw [abs_mul, abs_of_pos ht]
    exact mul_le_mul_of_nonneg_right hμ ht.le
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    exact (continuous_const.mul (Real.continuous_cosh.comp (continuous_id.mul continuous_const))
      ).continuousAt

private lemma dense_sin_pi_mul_ne_zero_real : Dense {ν : ℝ | Real.sin (Real.pi * ν) ≠ 0} := by
  rw [Metric.dense_iff]
  intro ν r hr
  by_cases hsin : Real.sin (Real.pi * ν) = 0
  · let δ : ℝ := min (r / 2) (1 / 2)
    have hδ0 : 0 < δ := lt_min (half_pos hr) (by norm_num)
    have hδ1 : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
    refine ⟨ν + δ, ?_, ?_⟩
    · rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ0]
      exact (min_le_left _ _).trans_lt (half_lt_self hr)
    · intro hsin'
      obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin
      obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hsin'
      have hδ_int : δ = ((m - k : ℤ) : ℝ) := by
        apply mul_left_cancel₀ Real.pi_ne_zero
        push_cast
        linarith
      have h0 : (0 : ℤ) < m - k := by exact_mod_cast hδ_int ▸ hδ0
      have h1 : m - k < 1 := by exact_mod_cast hδ_int ▸ hδ1
      omega
  · exact ⟨ν, Metric.mem_ball_self hr, hsin⟩

private lemma besselK_eq_hankelH1_of_pos (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    besselK ν (x : ℂ) =
      (Real.pi : ℂ) * I / 2 * exp (I * Real.pi * (ν : ℂ) / 2) *
        hankelH1 (ν : ℂ) (I * (x : ℂ)) := by
  have hIx : I * (x : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr hx.ne')
  have hL : Continuous fun μ : ℝ ↦ besselK μ (x : ℂ) := by
    simp_rw [besselK_ofReal]
    exact continuous_ofReal.comp (continuous_besselK_order hx)
  have hR : Continuous fun μ : ℝ ↦
      (Real.pi : ℂ) * I / 2 * exp (I * Real.pi * (μ : ℂ) / 2) *
        hankelH1 (μ : ℂ) (I * (x : ℂ)) := by
    refine (continuous_const.mul ((continuous_const.mul continuous_ofReal).div_const 2).cexp).mul
      ?_
    exact (differentiable_hankelH1_order hIx).continuous.comp continuous_ofReal
  exact congrFun (hL.ext_on dense_sin_pi_mul_ne_zero_real hR
    fun μ hμ ↦ besselK_eq_hankelH1_of_sin_ne_zero hμ hx) ν

private lemma besselK_eq_hankelH2_of_pos (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    besselK ν (x : ℂ) =
      -(Real.pi : ℂ) * I / 2 * exp (-I * Real.pi * (ν : ℂ) / 2) *
        hankelH2 (ν : ℂ) (-I * (x : ℂ)) := by
  have hIx : -I * (x : ℂ) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (ofReal_ne_zero.mpr hx.ne')
  have hL : Continuous fun μ : ℝ ↦ besselK μ (x : ℂ) := by
    simp_rw [besselK_ofReal]
    exact continuous_ofReal.comp (continuous_besselK_order hx)
  have hR : Continuous fun μ : ℝ ↦
      -(Real.pi : ℂ) * I / 2 * exp (-I * Real.pi * (μ : ℂ) / 2) *
        hankelH2 (μ : ℂ) (-I * (x : ℂ)) := by
    refine (continuous_const.mul ((continuous_const.mul continuous_ofReal).div_const 2).cexp).mul
      ?_
    exact (differentiable_hankelH2_order hIx).continuous.comp continuous_ofReal
  exact congrFun (hL.ext_on dense_sin_pi_mul_ne_zero_real hR
    fun μ hμ ↦ besselK_eq_hankelH2_of_sin_ne_zero hμ hx) ν

private lemma eqOn_rightHalfPlane_of_eqOn_pos {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f {z : ℂ | 0 < z.re}) (hg : AnalyticOnNhd ℂ g {z : ℂ | 0 < z.re})
    (hpos : ∀ x : ℝ, 0 < x → f (x : ℂ) = g (x : ℂ)) : EqOn f g {z : ℂ | 0 < z.re} := by
  have hre : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
  have htend : Tendsto (fun n : ℕ ↦ ((1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] (1 : ℂ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((continuous_ofReal.tendsto 1).comp hre) (Eventually.of_forall fun n heq ↦ by
        have hre' := congrArg Complex.re heq
        simp only [ofReal_re, one_re] at hre'
        linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
  exact hf.eqOn_of_preconnected_of_frequently_eq hg (convex_halfSpace_re_gt 0).isPreconnected
    (by simp) (htend.frequently (Frequently.of_forall fun n ↦ hpos _ (by positivity)))

private lemma I_mul_mem_slitPlane {z : ℂ} (hz : 0 < z.re) : I * z ∈ slitPlane :=
  mem_slitPlane_iff.mpr (Or.inr (by simp [hz.ne']))

private lemma neg_I_mul_mem_slitPlane {z : ℂ} (hz : 0 < z.re) : -I * z ∈ slitPlane :=
  mem_slitPlane_iff.mpr (Or.inr (by simp [hz.ne']))

/-- Macdonald–Hankel connection on `{z : ℂ | 0 < z.re}` for `hankelH1`:
`K_ν(z) = (π i / 2) * exp (i π ν / 2) * H_ν^{(1)}(i z)`. -/
theorem besselK_eq_hankelH1 (ν : ℝ) {z : ℂ} (hz : 0 < z.re) :
    besselK ν z =
      (Real.pi : ℂ) * I / 2 * exp (I * Real.pi * (ν : ℂ) / 2) * hankelH1 (ν : ℂ) (I * z) := by
  refine eqOn_rightHalfPlane_of_eqOn_pos (f := besselK ν)
    (g := fun w : ℂ ↦ (Real.pi : ℂ) * I / 2 * exp (I * Real.pi * (ν : ℂ) / 2) *
      hankelH1 (ν : ℂ) (I * w))
    (analyticOnNhd_besselK ν) ?_ (fun x hx ↦ besselK_eq_hankelH1_of_pos ν hx) hz
  refine analyticOnNhd_const.mul ?_
  exact (analyticOnNhd_hankelH1 (ν : ℂ)).comp
    (analyticOnNhd_const.mul analyticOnNhd_id) (fun _ hw ↦ I_mul_mem_slitPlane hw)

/-- Macdonald–Hankel connection on `{z : ℂ | 0 < z.re}` for `hankelH2`:
`K_ν(z) = -(π i / 2) * exp (-i π ν / 2) * H_ν^{(2)}(-i z)`. -/
theorem besselK_eq_hankelH2 (ν : ℝ) {z : ℂ} (hz : 0 < z.re) :
    besselK ν z =
      -(Real.pi : ℂ) * I / 2 * exp (-I * Real.pi * (ν : ℂ) / 2) *
        hankelH2 (ν : ℂ) (-I * z) := by
  refine eqOn_rightHalfPlane_of_eqOn_pos (f := besselK ν)
    (g := fun w : ℂ ↦ -(Real.pi : ℂ) * I / 2 * exp (-I * Real.pi * (ν : ℂ) / 2) *
      hankelH2 (ν : ℂ) (-I * w))
    (analyticOnNhd_besselK ν) ?_ (fun x hx ↦ besselK_eq_hankelH2_of_pos ν hx) hz
  refine analyticOnNhd_const.mul ?_
  exact (analyticOnNhd_hankelH2 (ν : ℂ)).comp
    (analyticOnNhd_const.mul analyticOnNhd_id) (fun _ hw ↦ neg_I_mul_mem_slitPlane hw)

/-- Order-zero Macdonald–Hankel connection on `{z : ℂ | 0 < z.re}`:
`K_0(z) = (π i / 2) * H_0^{(1)}(i z)`. -/
theorem besselK_zero_eq_hankelH1 {z : ℂ} (hz : 0 < z.re) :
    besselK 0 z = (Real.pi : ℂ) * I / 2 * hankelH1 0 (I * z) := by
  simpa using besselK_eq_hankelH1 0 hz

/-- Order-zero Macdonald–Hankel connection on `{z : ℂ | 0 < z.re}`:
`K_0(z) = -(π i / 2) * H_0^{(2)}(-i z)`. -/
theorem besselK_zero_eq_hankelH2 {z : ℂ} (hz : 0 < z.re) :
    besselK 0 z = -(Real.pi : ℂ) * I / 2 * hankelH2 0 (-I * z) := by
  simpa using besselK_eq_hankelH2 0 hz

end Complex

/-! ### Section 3: 2D Resolvent Hankel Integral -/

private lemma abs_besselJ_zero_le_rpow_neg_half :
    ∃ C > 0, ∀ t : ℝ, 0 < t → |Real.besselJ 0 t| ≤ C * t ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨C₀, _, hbd⟩ := PaperLib.Real.exists_abs_besselJ_le_rpow_neg_half_all 0
  refine ⟨max C₀ 1, lt_max_of_lt_right zero_lt_one, fun t ht ↦ ?_⟩
  by_cases ht1 : 1 ≤ t
  · exact (hbd t ht1).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg ht.le _))
  · push Not at ht1
    have h1 : 1 ≤ t ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_neg ht.le, one_le_inv₀ (Real.rpow_pos_of_pos ht _)]
      exact Real.rpow_le_one ht.le ht1.le (by norm_num)
    exact (by simpa using Real.abs_besselJ_int_le_one 0 t : |Real.besselJ 0 t| ≤ 1).trans
      (h1.trans (le_mul_of_one_le_left (Real.rpow_nonneg ht.le _) (le_max_right _ _)))

private lemma continuous_besselJ_zero_mul (r : ℝ) :
    Continuous fun s : ℝ ↦ Real.besselJ 0 (s * r) := by
  rw [show (0 : ℝ) = ((0 : ℤ) : ℝ) by simp]
  exact (Real.continuous_besselJ_int 0).comp (by fun_prop : Continuous fun s : ℝ ↦ s * r)

namespace Real

/-- Integrability of the 2D resolvent Hankel integrand `s ↦ s * J_0(s * r) / (s ^ 2 + κ ^ 2)`
on `(0, ∞)` for `0 < κ` and `0 < r`. -/
theorem integrableOn_mul_besselJ_zero_div_sq_add_sq {κ r : ℝ} (hκ : 0 < κ) (hr : 0 < r) :
    IntegrableOn (fun s : ℝ ↦ s * besselJ 0 (s * r) / (s ^ 2 + κ ^ 2)) (Ioi 0) := by
  obtain ⟨C, hC, hbd⟩ := abs_besselJ_zero_le_rpow_neg_half
  have hcont : Continuous fun s : ℝ ↦ s * besselJ 0 (s * r) / (s ^ 2 + κ ^ 2) :=
    (continuous_id.mul (continuous_besselJ_zero_mul r)).div
      ((continuous_pow 2).add continuous_const) fun s ↦ by positivity
  have hIoc : IntegrableOn (fun s : ℝ ↦ s * besselJ 0 (s * r) / (s ^ 2 + κ ^ 2)) (Ioc 0 1) :=
    hcont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hIoi : IntegrableOn (fun s : ℝ ↦ s * besselJ 0 (s * r) / (s ^ 2 + κ ^ 2)) (Ioi 1) := by
    have hdom : IntegrableOn (fun s : ℝ ↦ (C * r ^ (-(1 / 2 : ℝ))) * s ^ (-(3 / 2 : ℝ)))
        (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (show -(3 / 2 : ℝ) < -1 by norm_num) zero_lt_one).const_mul _
    refine hdom.mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 1 < s)
    have hs0 : 0 < s := zero_lt_one.trans hs
    have hJ := hbd (s * r) (mul_pos hs0 hr)
    rw [mul_rpow hs0.le hr.le] at hJ
    have hpow : s * s ^ (-(1 / 2 : ℝ)) * s⁻¹ ^ 2 = s ^ (-(3 / 2 : ℝ)) := by
      rw [show s⁻¹ ^ 2 = s ^ (-2 : ℝ) by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, rpow_neg hs0.le, rpow_natCast, inv_pow]]
      nth_rw 1 [← rpow_one s]
      rw [← rpow_add hs0, ← rpow_add hs0]
      congr 1
      ring
    rw [norm_eq_abs, abs_div, abs_mul, abs_of_pos hs0,
      abs_of_pos (by positivity : 0 < s ^ 2 + κ ^ 2)]
    calc s * |besselJ 0 (s * r)| / (s ^ 2 + κ ^ 2)
        ≤ s * (C * (s ^ (-(1 / 2 : ℝ)) * r ^ (-(1 / 2 : ℝ)))) / s ^ 2 :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hJ hs0.le)
            (sq_pos_of_pos hs0) (by linarith [sq_pos_of_pos hκ])
      _ = (C * r ^ (-(1 / 2 : ℝ))) * (s * s ^ (-(1 / 2 : ℝ)) * s⁻¹ ^ 2) := by ring
      _ = (C * r ^ (-(1 / 2 : ℝ))) * s ^ (-(3 / 2 : ℝ)) := by rw [hpow]
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  exact hIoc.union hIoi

private lemma integral_mul_besselJ_zero_mul_exp_neg {t r : ℝ} (ht : 0 < t) (hr : 0 < r) :
    ∫ s in Ioi (0 : ℝ), s * besselJ 0 (s * r) * exp (-t * s ^ 2) =
      (2 * t)⁻¹ * exp (-(r ^ 2) / (4 * t)) := by
  let g : ℝ → ℂ := fun s ↦ Complex.exp (-(t : ℂ) * (s : ℂ) ^ 2)
  let W : EuclideanSpace ℝ (Fin 2) → ℂ := fun v ↦ Complex.exp (-(t : ℂ) * (‖v‖ ^ 2 : ℂ))
  have hW : ∀ s > 0, ∀ θ, W (polarVec2D s θ) = g s * Complex.exp (Complex.I * (0 : ℤ) * θ) := by
    intro s hs θ
    simp [W, g, norm_polarVec2D_of_nonneg hs.le θ]
  have hGauss_int : IntegrableOn (fun s : ℝ ↦ exp (-t * s ^ 2) * s) (Ioi 0) := by
    have hbot : ContinuousWithinAt (fun s : ℝ ↦ -(2 * t)⁻¹ * exp (-t * s ^ 2)) (Ici 0) 0 := by
      fun_prop
    have hderiv : ∀ s ∈ Ioi (0 : ℝ),
        HasDerivAt (fun u : ℝ ↦ -(2 * t)⁻¹ * exp (-t * u ^ 2)) (exp (-t * s ^ 2) * s) s := by
      intro s _
      have hd : HasDerivAt (fun u : ℝ ↦ -t * u ^ 2) (-2 * t * s) s := by
        convert (hasDerivAt_pow 2 s).const_mul (-t) using 1
        simp; ring
      exact (hd.exp.const_mul (-(2 * t)⁻¹)).congr_deriv (by field_simp [ht.ne'])
    have htop : Tendsto (fun s : ℝ ↦ -(2 * t)⁻¹ * exp (-t * s ^ 2)) atTop (𝓝 0) := by
      have hsq : Tendsto (fun s : ℝ ↦ -t * s ^ 2) atTop atBot :=
        (tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg (neg_lt_zero.mpr ht)
      simpa using (tendsto_exp_atBot.comp hsq).const_mul (-(2 * t)⁻¹)
    exact integrableOn_Ioi_deriv_of_nonneg hbot hderiv
      (fun s hs ↦ mul_nonneg (exp_pos _).le (mem_Ioi.mp hs).le) htop
  have hg_int : IntegrableOn (fun s : ℝ ↦ g s * (s : ℂ)) (Ioi 0) := by
    have heq : (fun s : ℝ ↦ g s * (s : ℂ)) =
        fun s : ℝ ↦ Complex.ofRealCLM (exp (-t * s ^ 2) * s) := by
      ext s
      simp only [g, Complex.ofRealCLM_apply, Complex.ofReal_mul, Complex.ofReal_exp]
      push_cast
      rfl
    rw [heq]
    exact Complex.ofRealCLM.integrable_comp hGauss_int
  have hW_int : Integrable W volume := (integrable_angularMode_iff hW).mpr hg_int
  have hF1 := fourierPhys2D_angularMode hW hW_int r 0
  have hF2 : fourierPhys2D W (polarVec2D r 0) =
      ((π / t * exp (-(r ^ 2) / (4 * t)) : ℝ) : ℂ) := by
    rw [fourierPhys2D_eq_fourier]
    have hG := fourier_gaussian_innerProductSpace (V := EuclideanSpace ℝ (Fin 2))
      (b := (t : ℂ)) (by simpa using ht) ((2 * π)⁻¹ • polarVec2D r 0)
    have hW_eq : (fun v : EuclideanSpace ℝ (Fin 2) ↦
        Complex.exp (-(t : ℂ) * (‖v‖ : ℂ) ^ 2)) = W := by
      ext v; rfl
    rw [hW_eq, finrank_euclideanSpace_fin] at hG
    rw [hG, norm_smul, norm_inv, Real.norm_of_nonneg (by positivity),
      norm_polarVec2D_of_nonneg hr.le 0]
    rw [show ((2 : ℕ) : ℂ) / 2 = 1 by norm_num, Complex.cpow_one]
    have harg : -((π : ℂ) ^ 2) * (((2 * π)⁻¹ * r : ℝ) : ℂ) ^ 2 / (t : ℂ) =
        ((-(r ^ 2) / (4 * t) : ℝ) : ℂ) := by
      push_cast
      field_simp [pi_ne_zero, ht.ne']
      ring
    rw [harg, ← Complex.ofReal_exp, ← Complex.ofReal_div, ← Complex.ofReal_mul]
  have hcomb : 2 * (π : ℂ) * hankelTransform 0 g r =
      ((π / t * exp (-(r ^ 2) / (4 * t)) : ℝ) : ℂ) := by
    rw [← hF2, hF1]
    simp
  have hint_eq : hankelTransform 0 g r =
      ((∫ s in Ioi (0 : ℝ), s * besselJ 0 (s * r) * exp (-t * s ^ 2) : ℝ) : ℂ) := by
    rw [hankelTransform_def]
    have hfun : (fun s : ℝ ↦ g s * (besselJ (0 : ℤ) (s * r) : ℂ) * (s : ℂ)) =
        fun s : ℝ ↦ Complex.ofRealCLM (s * besselJ 0 (s * r) * exp (-t * s ^ 2)) := by
      ext s
      simp only [g, Int.cast_zero, Complex.ofRealCLM_apply, Complex.ofReal_mul, Complex.ofReal_exp]
      push_cast
      ring
    have hint_real : IntegrableOn (fun s : ℝ ↦ s * besselJ 0 (s * r) * exp (-t * s ^ 2))
        (Ioi 0) := by
      refine hGauss_int.mono'
        ((continuous_id.mul (continuous_besselJ_zero_mul r)).mul
          (continuous_exp.comp (continuous_const.mul (continuous_pow 2)))).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
      rw [norm_eq_abs, abs_mul, abs_mul, abs_of_pos hs, abs_of_pos (exp_pos _)]
      calc s * |besselJ 0 (s * r)| * exp (-t * s ^ 2)
          ≤ s * 1 * exp (-t * s ^ 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (by simpa using abs_besselJ_int_le_one 0 (s * r)) hs.le) (exp_pos _).le
        _ = exp (-t * s ^ 2) * s := by ring
    rw [hfun, ContinuousLinearMap.integral_comp_comm Complex.ofRealCLM hint_real]
    rfl
  rw [hint_eq, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    Complex.ofReal_inj] at hcomb
  have hcomb' : (∫ s in Ioi (0 : ℝ), s * besselJ 0 (s * r) * exp (-t * s ^ 2)) =
      (2 * t)⁻¹ * exp (-(r ^ 2) / (4 * t)) := by
    have hpi : 2 * π ≠ 0 := mul_ne_zero two_ne_zero pi_ne_zero
    apply mul_left_cancel₀ hpi
    calc 2 * π * ∫ s in Ioi (0 : ℝ), s * besselJ 0 (s * r) * exp (-t * s ^ 2)
        = π / t * exp (-(r ^ 2) / (4 * t)) := hcomb
      _ = 2 * π * ((2 * t)⁻¹ * exp (-(r ^ 2) / (4 * t))) := by
          field_simp [pi_ne_zero, ht.ne']
  exact hcomb'

private lemma integrableOn_exp_neg_mul_Ioi_real {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ ↦ exp (-a * t)) (Ioi 0) := by
  have hbot : ContinuousWithinAt (fun t : ℝ ↦ -a⁻¹ * exp (-a * t)) (Ici 0) 0 := by fun_prop
  have hderiv : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt (fun u : ℝ ↦ -a⁻¹ * exp (-a * u)) (exp (-a * t)) t := fun t _ ↦ by
    have hd : HasDerivAt (fun u : ℝ ↦ -a * u) (-a) t := by
      simpa using (hasDerivAt_id' t).const_mul (-a)
    exact (hd.exp.const_mul (-a⁻¹)).congr_deriv (by field_simp [ha.ne'])
  have htop : Tendsto (fun t : ℝ ↦ -a⁻¹ * exp (-a * t)) atTop (𝓝 0) := by
    simpa using (tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
      (neg_lt_zero.mpr ha))).const_mul (-a⁻¹)
  exact integrableOn_Ioi_deriv_of_nonneg hbot hderiv (fun t _ ↦ (exp_pos _).le) htop

private lemma integral_exp_neg_mul_Ioi_real {a : ℝ} (ha : 0 < a) :
    ∫ t in Ioi (0 : ℝ), exp (-a * t) = a⁻¹ := by
  have hbot : ContinuousWithinAt (fun t : ℝ ↦ -a⁻¹ * exp (-a * t)) (Ici 0) 0 := by fun_prop
  have hderiv : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt (fun u : ℝ ↦ -a⁻¹ * exp (-a * u)) (exp (-a * t)) t := fun t _ ↦ by
    have hd : HasDerivAt (fun u : ℝ ↦ -a * u) (-a) t := by
      simpa using (hasDerivAt_id' t).const_mul (-a)
    exact (hd.exp.const_mul (-a⁻¹)).congr_deriv (by field_simp [ha.ne'])
  have htop : Tendsto (fun t : ℝ ↦ -a⁻¹ * exp (-a * t)) atTop (𝓝 0) := by
    simpa using (tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
      (neg_lt_zero.mpr ha))).const_mul (-a⁻¹)
  simpa using integral_Ioi_of_hasDerivAt_of_tendsto hbot hderiv
    (integrableOn_exp_neg_mul_Ioi_real ha) htop

/-- **2D resolvent Hankel integral** for positive real parameters `κ > 0` and `r > 0`:
`∫ s in Ioi 0, s * J_0(s * r) / (s ^ 2 + κ ^ 2) = K_0(κ * r)`. -/
theorem integral_mul_besselJ_zero_div_sq_add_sq {κ r : ℝ} (hκ : 0 < κ) (hr : 0 < r) :
    ∫ s in Ioi (0 : ℝ), s * besselJ 0 (s * r) / (s ^ 2 + κ ^ 2) = besselK 0 (κ * r) := by
  let F : ℝ → ℝ → ℝ := fun s t ↦ (s * besselJ 0 (s * r)) * exp (-t * (s ^ 2 + κ ^ 2))
  have hF_cont : Continuous (Function.uncurry F) :=
    (continuous_fst.mul ((continuous_besselJ_zero_mul r).comp continuous_fst)).mul
      (continuous_exp.comp (continuous_snd.neg.mul ((continuous_fst.pow 2).add continuous_const)))
  have hF_int : Integrable (Function.uncurry F) ((volume.restrict (Ioi (0 : ℝ))).prod
      (volume.restrict (Ioi (0 : ℝ)))) := by
    rw [integrable_prod_iff hF_cont.aestronglyMeasurable]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
      have ha : 0 < s ^ 2 + κ ^ 2 := by positivity
      exact ((integrableOn_exp_neg_mul_Ioi_real ha).const_mul (s * besselJ 0 (s * r))).congr
        (.of_forall fun t ↦ by dsimp [F, Function.uncurry]; ring_nf)
    · have hnorm_int := (integrableOn_mul_besselJ_zero_div_sq_add_sq hκ hr).norm
      refine hnorm_int.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
      have ha : 0 < s ^ 2 + κ ^ 2 := by positivity
      have heq : (fun t : ℝ ↦ ‖Function.uncurry F (s, t)‖) =
          fun t : ℝ ↦ (s * |besselJ 0 (s * r)|) * exp (-(s ^ 2 + κ ^ 2) * t) := by
        ext t; dsimp [F, Function.uncurry]
        simp only [abs_mul, abs_of_pos hs, abs_of_pos (exp_pos _)]
        ring_nf
      simp_rw [heq]
      rw [integral_const_mul, integral_exp_neg_mul_Ioi_real ha,
        norm_eq_abs, abs_div, abs_mul, abs_of_pos hs, abs_of_pos ha, div_eq_mul_inv]
  have hswap := integral_integral_swap hF_int
  have hlhs : ∫ s in Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ), F s t =
      ∫ s in Ioi (0 : ℝ), s * besselJ 0 (s * r) / (s ^ 2 + κ ^ 2) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    have ha : 0 < s ^ 2 + κ ^ 2 := by positivity
    have heq : (fun t : ℝ ↦ F s t) =
        fun t : ℝ ↦ (s * besselJ 0 (s * r)) * exp (-(s ^ 2 + κ ^ 2) * t) := by
      ext t; dsimp [F]; ring_nf
    rw [heq, integral_const_mul, integral_exp_neg_mul_Ioi_real ha, div_eq_mul_inv]
  have hrhs : ∫ t in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ), F s t =
      (1 / 2 : ℝ) * ∫ t in Ioi (0 : ℝ), t⁻¹ * exp (-(κ ^ 2 * t + r ^ 2 / (4 * t))) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    have heq : (fun s : ℝ ↦ F s t) =
        fun s : ℝ ↦ exp (-t * κ ^ 2) * (s * besselJ 0 (s * r) * exp (-t * s ^ 2)) := by
      ext s; dsimp [F]
      rw [show -t * (s ^ 2 + κ ^ 2) = (-t * κ ^ 2) + (-t * s ^ 2) by ring, exp_add]
      ring
    rw [heq, integral_const_mul, integral_mul_besselJ_zero_mul_exp_neg ht hr]
    rw [show -(κ ^ 2 * t + r ^ 2 / (4 * t)) = (-t * κ ^ 2) + (-(r ^ 2) / (4 * t)) by ring, exp_add]
    ring
  have hc : 0 < r / (2 * κ) := by positivity
  have himg : (fun u : ℝ ↦ (r / (2 * κ)) * u) '' Ioi 0 = Ioi 0 := by
    ext t; simp only [mem_image, mem_Ioi]
    refine ⟨fun ⟨u, hu, htu⟩ ↦ htu ▸ mul_pos hc hu, fun ht ↦ ⟨(2 * κ / r) * t, by positivity, ?_⟩⟩
    field_simp [hκ.ne', hr.ne']
  have hsub := integral_image_eq_integral_abs_deriv_smul
    (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))
    (fun u _ ↦
      (((hasDerivAt_id' u).const_mul (r / (2 * κ))).congr_deriv (mul_one _)).hasDerivWithinAt)
    (fun _ _ _ _ h ↦ mul_left_cancel₀ hc.ne' h)
    (fun t : ℝ ↦ t⁻¹ * exp (-(κ ^ 2 * t + r ^ 2 / (4 * t))))
  rw [himg] at hsub
  have hbasset := besselK_eq_basset_integral 0 (mul_pos hκ hr)
  have hcongr : (1 / 2 : ℝ) * ∫ u in Ioi (0 : ℝ), |r / (2 * κ)| •
      (((r / (2 * κ) * u)⁻¹) *
        exp (-(κ ^ 2 * (r / (2 * κ) * u) + r ^ 2 / (4 * (r / (2 * κ) * u))))) =
      besselK 0 (κ * r) := by
    rw [hbasset]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
    rw [smul_eq_mul, abs_of_pos hc, show (0 : ℝ) - 1 = -1 by ring, rpow_neg_one]
    have hmul : (r / (2 * κ)) * (r / (2 * κ) * u)⁻¹ = u⁻¹ := by
      field_simp [hκ.ne', hr.ne', hu.ne']
    have harg : κ ^ 2 * (r / (2 * κ) * u) + r ^ 2 / (4 * (r / (2 * κ) * u)) =
        κ * r / 2 * (u + u⁻¹) := by
      field_simp [hκ.ne', hr.ne', hu.ne']
      ring
    rw [← mul_assoc, hmul, harg, neg_mul]
  rw [← hlhs, hswap, hrhs, hsub]
  exact hcongr

end Real

namespace Complex

/-- Integrability of the complex 2D resolvent Hankel integrand
`s ↦ s * J_0(s * r) / (s ^ 2 + κ ^ 2)` on `(0, ∞)` for `0 < κ.re` and `0 < r`. -/
theorem integrableOn_mul_besselJ_zero_div_sq_add_sq {κ : ℂ} (hκ : 0 < κ.re) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun s : ℝ ↦ (s : ℂ) * (Real.besselJ 0 (s * r) : ℂ) / ((s : ℂ) ^ 2 + κ ^ 2))
      (Ioi 0) := by
  obtain ⟨C, hC, hbd⟩ := abs_besselJ_zero_le_rpow_neg_half
  have hne : ∀ s : ℝ, (s : ℂ) ^ 2 + κ ^ 2 ≠ 0 := fun s h0 ↦ by
    have hfac : ((s : ℂ) + I * κ) * ((s : ℂ) - I * κ) = 0 := by
      linear_combination h0 - κ ^ 2 * I_sq
    rcases mul_eq_zero.mp hfac with hp | hm
    · have him := congrArg Complex.im hp
      simp at him
      linarith
    · have him := congrArg Complex.im hm
      simp at him
      linarith
  have hcont : Continuous fun s : ℝ ↦
      (s : ℂ) * (Real.besselJ 0 (s * r) : ℂ) / ((s : ℂ) ^ 2 + κ ^ 2) :=
    (continuous_ofReal.mul (continuous_ofReal.comp (continuous_besselJ_zero_mul r))).div
      ((continuous_ofReal.pow 2).add continuous_const) hne
  let R : ℝ := max 1 (2 * ‖κ‖)
  have hR_ge1 : 1 ≤ R := le_max_left _ _
  have hIoc : IntegrableOn (fun s : ℝ ↦
      (s : ℂ) * (Real.besselJ 0 (s * r) : ℂ) / ((s : ℂ) ^ 2 + κ ^ 2)) (Ioc 0 R) :=
    hcont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hIoi : IntegrableOn (fun s : ℝ ↦
      (s : ℂ) * (Real.besselJ 0 (s * r) : ℂ) / ((s : ℂ) ^ 2 + κ ^ 2)) (Ioi R) := by
    have hdom : IntegrableOn (fun s : ℝ ↦ (2 * C * r ^ (-(1 / 2 : ℝ))) * s ^ (-(3 / 2 : ℝ)))
        (Ioi R) :=
      (integrableOn_Ioi_rpow_of_lt (show -(3 / 2 : ℝ) < -1 by norm_num)
        (zero_lt_one.trans_le hR_ge1)).const_mul _
    refine hdom.mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : R < s)
    have hs0 : 0 < s := (zero_lt_one.trans_le hR_ge1).trans hs
    have h2k : 2 * ‖κ‖ ≤ s := (le_max_right _ _).trans hs.le
    have hden : s ^ 2 / 2 ≤ ‖(s : ℂ) ^ 2 + κ ^ 2‖ := by
      have htri := norm_sub_le ((s : ℂ) ^ 2 + κ ^ 2) (κ ^ 2)
      rw [add_sub_cancel_right, norm_pow, norm_real, Real.norm_of_nonneg hs0.le, norm_pow] at htri
      have hsq : 2 * ‖κ‖ ^ 2 ≤ s ^ 2 := by nlinarith [norm_nonneg κ]
      linarith
    have hJ := hbd (s * r) (mul_pos hs0 hr)
    rw [Real.mul_rpow hs0.le hr.le] at hJ
    have hpow : s * s ^ (-(1 / 2 : ℝ)) * s⁻¹ ^ 2 = s ^ (-(3 / 2 : ℝ)) := by
      rw [show s⁻¹ ^ 2 = s ^ (-2 : ℝ) by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hs0.le,
          Real.rpow_natCast, inv_pow]]
      nth_rw 1 [← Real.rpow_one s]
      rw [← Real.rpow_add hs0, ← Real.rpow_add hs0]
      congr 1
      ring
    rw [norm_div, norm_mul, norm_real, norm_real, Real.norm_of_nonneg hs0.le, Real.norm_eq_abs]
    calc s * |Real.besselJ 0 (s * r)| / ‖(s : ℂ) ^ 2 + κ ^ 2‖
        ≤ s * (C * (s ^ (-(1 / 2 : ℝ)) * r ^ (-(1 / 2 : ℝ)))) / (s ^ 2 / 2) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hJ hs0.le) (by positivity) hden
      _ = (2 * C * r ^ (-(1 / 2 : ℝ))) * (s * s ^ (-(1 / 2 : ℝ)) * s⁻¹ ^ 2) := by ring
      _ = (2 * C * r ^ (-(1 / 2 : ℝ))) * s ^ (-(3 / 2 : ℝ)) := by rw [hpow]
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one.trans hR_ge1)]
  exact hIoc.union hIoi

private lemma norm_sq_add_sq_ge_re_sq (s : ℝ) (w : ℂ) : w.re ^ 2 ≤ ‖(s : ℂ) ^ 2 + w ^ 2‖ := by
  have hfac : (s : ℂ) ^ 2 + w ^ 2 = ((s : ℂ) + I * w) * ((s : ℂ) - I * w) := by
    linear_combination w ^ 2 * I_sq
  have h1 : |w.re| ≤ ‖(s : ℂ) + I * w‖ := by
    simpa using abs_im_le_norm ((s : ℂ) + I * w)
  have h2 : |w.re| ≤ ‖(s : ℂ) - I * w‖ := by
    simpa using abs_im_le_norm ((s : ℂ) - I * w)
  rw [hfac, norm_mul, ← sq_abs w.re, sq]
  exact mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)

/-- **Complex 2D resolvent Hankel integral**: for `0 < κ.re` and `0 < r`,
`∫ s in Ioi 0, s * J_0(s * r) / (s ^ 2 + κ ^ 2) = K_0(κ * r)`. -/
theorem integral_mul_besselJ_zero_div_sq_add_sq {κ : ℂ} (hκ : 0 < κ.re) {r : ℝ} (hr : 0 < r) :
    ∫ s in Ioi (0 : ℝ), (s : ℂ) * (Real.besselJ 0 (s * r) : ℂ) / ((s : ℂ) ^ 2 + κ ^ 2) =
      besselK 0 (κ * (r : ℂ)) := by
  let F : ℂ → ℂ := fun w ↦
    ∫ s in Ioi (0 : ℝ), (s : ℂ) * (Real.besselJ 0 (s * r) : ℂ) / ((s : ℂ) ^ 2 + w ^ 2)
  have hF_diff : DifferentiableOn ℂ F {w : ℂ | 0 < w.re} := by
    intro κ₀ hκ₀
    let δ : ℝ := κ₀.re / 2
    have hδ : 0 < δ := half_pos hκ₀
    let R : ℝ := ‖κ₀‖ + δ
    let S : ℝ := max 1 (2 * R)
    have hS1 : 1 ≤ S := le_max_left _ _
    let bound : ℝ → ℝ := fun s ↦
      if s ≤ S then 2 * R * s / δ ^ 4 else 8 * R * s ^ (-3 : ℝ)
    have hbound_int : IntegrableOn bound (Ioi 0) := by
      have hIoc : IntegrableOn bound (Ioc 0 S) := by
        have h1 : IntegrableOn (fun s : ℝ ↦ 2 * R * s / δ ^ 4) (Ioc 0 S) :=
          (by fun_prop : Continuous fun s : ℝ ↦ 2 * R * s / δ ^ 4
            ).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
        exact h1.congr_fun (fun s hs ↦ (ite_eq_left hs.2).symm) measurableSet_Ioc
      have hIoi : IntegrableOn bound (Ioi S) := by
        have h2 : IntegrableOn (fun s : ℝ ↦ 8 * R * s ^ (-3 : ℝ)) (Ioi S) :=
          (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1)
            (zero_lt_one.trans_le hS1)).const_mul _
        exact h2.congr_fun (fun s (hs : S < s) ↦ (ite_eq_right (not_le.mpr hs)).symm)
          measurableSet_Ioi
      rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one.trans hS1)]
      exact hIoc.union hIoi
    let G : ℂ → ℝ → ℂ := fun w s ↦
      (s : ℂ) * (Real.besselJ 0 (s * r) : ℂ) / ((s : ℂ) ^ 2 + w ^ 2)
    let G' : ℂ → ℝ → ℂ := fun w s ↦
      -((2 * w * (s : ℂ) * (Real.besselJ 0 (s * r) : ℂ)) / ((s : ℂ) ^ 2 + w ^ 2) ^ 2)
    have hball_re : ∀ w ∈ Metric.ball κ₀ δ, δ < w.re := fun w hw ↦ by
      have hw' : ‖w - κ₀‖ < δ := by simpa [Complex.dist_eq] using Metric.mem_ball.mp hw
      have h1 := (abs_re_le_norm (w - κ₀)).trans_lt hw'
      rw [sub_re] at h1
      dsimp only [δ] at h1 ⊢
      linarith [(abs_lt.mp h1).1]
    have hball_norm : ∀ w ∈ Metric.ball κ₀ δ, ‖w‖ ≤ R := fun w hw ↦ by
      have hw' : ‖w - κ₀‖ ≤ δ := by simpa [Complex.dist_eq] using (Metric.mem_ball.mp hw).le
      calc ‖w‖ = ‖(w - κ₀) + κ₀‖ := by ring_nf
        _ ≤ ‖w - κ₀‖ + ‖κ₀‖ := norm_add_le _ _
        _ ≤ δ + ‖κ₀‖ := add_le_add hw' le_rfl
        _ = R := add_comm _ _
    have hJ_meas : Measurable fun s : ℝ ↦ Real.besselJ 0 (s * r) :=
      (continuous_besselJ_zero_mul r).measurable
    have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume.restrict (Ioi (0 : ℝ)))
      (s := Metric.ball κ₀ δ) (F := G) (F' := G') (bound := bound)
      (Metric.ball_mem_nhds κ₀ hδ) ?_ (integrableOn_mul_besselJ_zero_div_sq_add_sq hκ₀ hr) ?_ ?_
      hbound_int ?_).2
    · exact hd.differentiableAt.differentiableWithinAt
    · refine Eventually.of_forall fun w ↦ Measurable.aestronglyMeasurable ?_
      exact (measurable_ofReal.mul (measurable_ofReal.comp hJ_meas)).div
        ((measurable_ofReal.pow_const 2).add measurable_const)
    · refine Measurable.aestronglyMeasurable ?_
      exact (((measurable_const.mul measurable_ofReal).mul (measurable_ofReal.comp hJ_meas)).div
        (((measurable_ofReal.pow_const 2).add measurable_const).pow_const 2)).neg
    · refine ae_restrict_mem measurableSet_Ioi |>.mono fun s (hs : 0 < s) w hw ↦ ?_
      have hw_re := hball_re w hw
      have hw_norm := hball_norm w hw
      have hJ : |Real.besselJ 0 (s * r)| ≤ 1 := by simpa using Real.abs_besselJ_int_le_one 0 (s * r)
      have hnum : ‖2 * w * (s : ℂ) * (Real.besselJ 0 (s * r) : ℂ)‖ ≤ 2 * R * s := by
        rw [norm_mul, norm_mul, norm_mul, norm_ofNat, norm_real, norm_real,
          Real.norm_of_nonneg hs.le, Real.norm_eq_abs]
        calc 2 * ‖w‖ * s * |Real.besselJ 0 (s * r)|
            ≤ 2 * R * s * 1 := by gcongr
          _ = 2 * R * s := by ring
      dsimp only [G', bound]
      rw [norm_neg, norm_div, norm_pow]
      split_ifs with hsS
      · have hden : δ ^ 4 ≤ ‖(s : ℂ) ^ 2 + w ^ 2‖ ^ 2 := by
          have h1 : δ ^ 2 ≤ ‖(s : ℂ) ^ 2 + w ^ 2‖ :=
            (pow_le_pow_left₀ hδ.le hw_re.le 2).trans (norm_sq_add_sq_ge_re_sq s w)
          calc δ ^ 4 = (δ ^ 2) ^ 2 := by ring
            _ ≤ ‖(s : ℂ) ^ 2 + w ^ 2‖ ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
        exact div_le_div₀ (by positivity) hnum (by positivity) hden
      · have hsS' : S < s := not_le.mp hsS
        have h2R : 2 * R ≤ s := (le_max_right _ _).trans hsS'.le
        have hden1 : s ^ 2 / 2 ≤ ‖(s : ℂ) ^ 2 + w ^ 2‖ := by
          have htri := norm_sub_le ((s : ℂ) ^ 2 + w ^ 2) (w ^ 2)
          rw [add_sub_cancel_right, norm_pow, norm_real, Real.norm_of_nonneg hs.le,
            norm_pow] at htri
          have hR0 : 0 ≤ R := by positivity
          have hsq : 2 * R ^ 2 ≤ s ^ 2 := by nlinarith
          have hw_sq : ‖w‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw_norm 2
          linarith
        have hden : s ^ 4 / 4 ≤ ‖(s : ℂ) ^ 2 + w ^ 2‖ ^ 2 := by
          calc s ^ 4 / 4 = (s ^ 2 / 2) ^ 2 := by ring
            _ ≤ ‖(s : ℂ) ^ 2 + w ^ 2‖ ^ 2 := pow_le_pow_left₀ (by positivity) hden1 2
        have hrpow : s * (s ^ 4 / 4)⁻¹ = 4 * s ^ (-3 : ℝ) := by
          rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hs.le, Real.rpow_natCast]
          field_simp [hs.ne']
        calc ‖2 * w * (s : ℂ) * (Real.besselJ 0 (s * r) : ℂ)‖ / ‖(s : ℂ) ^ 2 + w ^ 2‖ ^ 2
            ≤ (2 * R * s) / (s ^ 4 / 4) := div_le_div₀ (by positivity) hnum (by positivity) hden
          _ = 2 * R * (s * (s ^ 4 / 4)⁻¹) := by ring
          _ = 8 * R * s ^ (-3 : ℝ) := by rw [hrpow]; ring
    · refine ae_restrict_mem measurableSet_Ioi |>.mono fun s _ w hw ↦ ?_
      have hne : (s : ℂ) ^ 2 + w ^ 2 ≠ 0 := fun h0 ↦ by
        have h := norm_sq_add_sq_ge_re_sq s w
        rw [h0, norm_zero] at h
        nlinarith [hball_re w hw]
      have hden : HasDerivAt (fun u : ℂ ↦ (s : ℂ) ^ 2 + u ^ 2) (2 * w) w := by
        simpa using (hasDerivAt_pow 2 w).const_add ((s : ℂ) ^ 2)
      exact (hden.inv hne |>.const_mul
          ((s : ℂ) * (Real.besselJ 0 (s * r) : ℂ))).congr_of_eventuallyEq
        (Eventually.of_forall fun u ↦ by dsimp [G]; rw [div_eq_mul_inv]) |>.congr_deriv (by
          dsimp [G']; ring)
  have hF_an : AnalyticOnNhd ℂ F {w : ℂ | 0 < w.re} :=
    hF_diff.analyticOnNhd (isOpen_lt continuous_const continuous_re)
  have hK_an : AnalyticOnNhd ℂ (fun w : ℂ ↦ besselK 0 (w * (r : ℂ))) {w : ℂ | 0 < w.re} :=
    fun _ hw ↦ (analyticOnNhd_besselK 0 _ (by simpa using mul_pos hw hr)).comp
      (analyticAt_id.mul analyticAt_const)
  refine eqOn_rightHalfPlane_of_eqOn_pos hF_an hK_an (fun x hx ↦ ?_) hκ
  dsimp only [F]
  rw [← ofReal_mul, besselK_ofReal, ← Real.integral_mul_besselJ_zero_div_sq_add_sq hx hr]
  have hfun : (fun s : ℝ ↦ (s : ℂ) * (Real.besselJ 0 (s * r) : ℂ) /
      ((s : ℂ) ^ 2 + (x : ℂ) ^ 2)) =
      fun s : ℝ ↦ ofRealCLM (s * Real.besselJ 0 (s * r) / (s ^ 2 + x ^ 2)) := by
    ext s; simp only [ofRealCLM_apply]; push_cast; rfl
  rw [hfun, ofRealCLM.integral_comp_comm (Real.integrableOn_mul_besselJ_zero_div_sq_add_sq hx hr)]
  rfl

end Complex

/-! ### Section 4: Mehler–Sonine Oscillatory Integrals -/

private lemma intervalIntegrable_inv_sqrt_sq_sub_one {M : ℝ} (hM : 1 ≤ M) :
    IntervalIntegrable (fun t : ℝ ↦ (Real.sqrt (t ^ 2 - 1))⁻¹) volume 1 M := by
  rcases hM.eq_or_lt with rfl | hM1
  · exact IntervalIntegrable.refl
  · have hrpow : IntervalIntegrable (fun t : ℝ ↦ (t - 1) ^ (-(1 / 2 : ℝ))) volume 1 M := by
      have h0 := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := M - 1)
        (r := -(1 / 2 : ℝ)) (by norm_num)
      simpa using h0.comp_sub_right 1
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hM] at hrpow ⊢
    have hmeas : Measurable fun t : ℝ ↦ (Real.sqrt (t ^ 2 - 1))⁻¹ :=
      (Real.continuous_sqrt.measurable.comp
        ((continuous_pow 2).sub continuous_const).measurable).inv
    refine hrpow.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht1 : 0 < t - 1 := sub_pos.mpr ht.1
    have hsq : t - 1 ≤ t ^ 2 - 1 := by nlinarith [ht.1]
    have hsqrt : Real.sqrt (t - 1) ≤ Real.sqrt (t ^ 2 - 1) := Real.sqrt_le_sqrt hsq
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
      Real.rpow_neg ht1.le, ← Real.sqrt_eq_rpow]
    exact inv_anti₀ (Real.sqrt_pos.mpr ht1) hsqrt

namespace Real

/-- Interval integrability of `t ↦ cos (x * t) / √(t ^ 2 - 1)` on `[1, M]` for `1 ≤ M`. -/
theorem intervalIntegrable_cos_div_sqrt_sq_sub_one (x : ℝ) {M : ℝ} (hM : 1 ≤ M) :
    IntervalIntegrable (fun t : ℝ ↦ cos (x * t) / sqrt (t ^ 2 - 1)) volume 1 M := by
  have hc : Continuous fun t : ℝ ↦ cos (x * t) :=
    continuous_cos.comp (continuous_const.mul continuous_id)
  simpa [div_eq_mul_inv, mul_comm] using
    (intervalIntegrable_inv_sqrt_sq_sub_one hM).continuousOn_mul hc.continuousOn

/-- Interval integrability of `t ↦ sin (x * t) / √(t ^ 2 - 1)` on `[1, M]` for `1 ≤ M`. -/
theorem intervalIntegrable_sin_div_sqrt_sq_sub_one (x : ℝ) {M : ℝ} (hM : 1 ≤ M) :
    IntervalIntegrable (fun t : ℝ ↦ sin (x * t) / sqrt (t ^ 2 - 1)) volume 1 M := by
  have hc : Continuous fun t : ℝ ↦ sin (x * t) :=
    continuous_sin.comp (continuous_const.mul continuous_id)
  simpa [div_eq_mul_inv, mul_comm] using
    (intervalIntegrable_inv_sqrt_sq_sub_one hM).continuousOn_mul hc.continuousOn

end Real

namespace Complex

private lemma intervalIntegrable_exp_neg_mul_div_sqrt_sq_sub_one (z : ℂ) {M : ℝ} (hM : 1 ≤ M) :
    IntervalIntegrable (fun t : ℝ ↦ exp (-z * (t : ℂ)) / (Real.sqrt (t ^ 2 - 1) : ℂ))
      volume 1 M := by
  have hbase : IntervalIntegrable (fun t : ℝ ↦ (Real.sqrt (t ^ 2 - 1) : ℂ)⁻¹) volume 1 M := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hM, IntegrableOn]
    simpa [ofRealCLM_apply] using ofRealCLM.integrable_comp
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hM).mp
        (intervalIntegrable_inv_sqrt_sq_sub_one hM))
  have hcont : Continuous fun t : ℝ ↦ exp (-z * (t : ℂ)) := by fun_prop
  simpa [div_eq_mul_inv, mul_comm] using hbase.continuousOn_mul hcont.continuousOn

/-- Interval integrability of `t ↦ exp (-I * x * t) / √(t ^ 2 - 1)` on `[1, M]` for `1 ≤ M`. -/
theorem intervalIntegrable_exp_neg_I_mul_div_sqrt_sq_sub_one (x : ℝ) {M : ℝ} (hM : 1 ≤ M) :
    IntervalIntegrable (fun t : ℝ ↦ exp (-I * (x : ℂ) * (t : ℂ)) / (Real.sqrt (t ^ 2 - 1) : ℂ))
      volume 1 M := by
  simpa [mul_assoc] using intervalIntegrable_exp_neg_mul_div_sqrt_sq_sub_one (I * (x : ℂ)) hM

private lemma cosh_image_Ioi_zero : Real.cosh '' Ioi (0 : ℝ) = Ioi 1 := by
  ext t; simp only [mem_image, mem_Ioi]
  refine ⟨fun ⟨u, hu, htu⟩ ↦ ?_,
    fun ht ↦ ⟨Real.arcosh t, Real.arcosh_pos ht, Real.cosh_arcosh ht.le⟩⟩
  rw [← htu, ← Real.cosh_zero]
  exact Real.cosh_strictMonoOn (le_refl 0) hu.le hu

private lemma integrableOn_exp_neg_mul_div_sqrt_sq_sub_one {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ ↦ exp (-z * (t : ℂ)) / (Real.sqrt (t ^ 2 - 1) : ℂ)) (Ioi 1) := by
  have hinj : InjOn Real.cosh (Ioi 0) := Real.cosh_strictMonoOn.injOn.mono Ioi_subset_Ici_self
  rw [← cosh_image_Ioi_zero, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun u _ ↦ (Real.hasDerivAt_cosh u).hasDerivWithinAt) hinj]
  have hint : IntegrableOn (fun u : ℝ ↦ exp (-z * (Real.cosh u : ℂ)) * (Real.cosh (0 * u) : ℂ))
      (Ioi 0) := integrableOn_exp_neg_mul_cosh_mul_cosh 0 hz
  refine hint.congr_fun (fun u (hu : 0 < u) ↦ ?_) measurableSet_Ioi
  have hsinh_pos : 0 < Real.sinh u := Real.sinh_pos_iff.mpr hu
  have hsqrt : Real.sqrt (Real.cosh u ^ 2 - 1) = Real.sinh u := by
    rw [show Real.cosh u ^ 2 - 1 = Real.sinh u ^ 2 by linarith [Real.cosh_sq_sub_sinh_sq u],
      Real.sqrt_sq hsinh_pos.le]
  dsimp only
  rw [Complex.real_smul, abs_of_pos hsinh_pos, hsqrt]
  have hs_ne : (Real.sinh u : ℂ) ≠ 0 := ofReal_ne_zero.mpr hsinh_pos.ne'
  field_simp [hs_ne]
  simp

/-- Schläfli integral representation over `(1, ∞)` for `Complex.besselK 0`:
`K_0(z) = ∫ t in Ioi 1, exp (-z * t) / √(t ^ 2 - 1)` for `0 < z.re`. -/
theorem besselK_zero_eq_integral_Ioi_one {z : ℂ} (_hz : 0 < z.re) :
    besselK 0 z = ∫ t in Ioi (1 : ℝ), exp (-z * (t : ℂ)) / (Real.sqrt (t ^ 2 - 1) : ℂ) := by
  have hinj : InjOn Real.cosh (Ioi 0) := Real.cosh_strictMonoOn.injOn.mono Ioi_subset_Ici_self
  rw [besselK_def, ← cosh_image_Ioi_zero,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun u _ ↦ (Real.hasDerivAt_cosh u).hasDerivWithinAt) hinj]
  refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
  have hsinh_pos : 0 < Real.sinh u := Real.sinh_pos_iff.mpr hu
  have hsqrt : Real.sqrt (Real.cosh u ^ 2 - 1) = Real.sinh u := by
    rw [show Real.cosh u ^ 2 - 1 = Real.sinh u ^ 2 by linarith [Real.cosh_sq_sub_sinh_sq u],
      Real.sqrt_sq hsinh_pos.le]
  rw [Complex.real_smul, abs_of_pos hsinh_pos, hsqrt]
  have hs_ne : (Real.sinh u : ℂ) ≠ 0 := ofReal_ne_zero.mpr hsinh_pos.ne'
  field_simp [hs_ne]
  simp

private lemma norm_integral_exp_neg_mul_div_sqrt_sq_sub_one_le {ε x M N : ℝ} (hε : 0 ≤ ε)
    (hx : 0 < x) (hM : 1 < M) (hMN : M ≤ N) :
    ‖∫ t in M..N, exp (-((ε : ℂ) + I * (x : ℂ)) * (t : ℂ)) / (Real.sqrt (t ^ 2 - 1) : ℂ)‖ ≤
      2 / (x * Real.sqrt (M ^ 2 - 1)) := by
  let z : ℂ := (ε : ℂ) + I * (x : ℂ)
  have hz_im : z.im = x := by simp [z]
  have hx_le_norm : x ≤ ‖z‖ := by
    simpa [hz_im, abs_of_pos hx] using abs_im_le_norm z
  have hz_ne : z ≠ 0 := fun h0 ↦ by rw [h0, zero_im] at hz_im; linarith
  let u : ℝ → ℂ := fun t ↦ -exp (-z * (t : ℂ)) / z
  let u' : ℝ → ℂ := fun t ↦ exp (-z * (t : ℂ))
  let v : ℝ → ℝ := fun t ↦ (Real.sqrt (t ^ 2 - 1))⁻¹
  let v' : ℝ → ℝ := fun t ↦ -(t / ((t ^ 2 - 1) * Real.sqrt (t ^ 2 - 1)))
  have hu : ∀ t ∈ uIcc M N, HasDerivAt u (u' t) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ -z * (s : ℂ)) (-z) t := by
      simpa using (ofRealCLM.hasDerivAt (x := t)).const_mul (-z)
    exact ((h1.cexp.neg).div_const z).congr_deriv (by
      dsimp [u']; field_simp [hz_ne])
  have hv_real : ∀ t ∈ uIcc M N, HasDerivAt v (v' t) t := fun t ht ↦ by
    rw [uIcc_of_le hMN] at ht
    have ht1 : 1 < t := hM.trans_le ht.1
    have hsq_pos : 0 < t ^ 2 - 1 := by nlinarith
    have hsqrt_ne : Real.sqrt (t ^ 2 - 1) ≠ 0 := (Real.sqrt_pos.mpr hsq_pos).ne'
    have hd_sq : HasDerivAt (fun s : ℝ ↦ s ^ 2 - 1) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t).sub_const 1
    have hd_sqrt : HasDerivAt (fun s : ℝ ↦ Real.sqrt (s ^ 2 - 1))
        (t / Real.sqrt (t ^ 2 - 1)) t :=
      ((Real.hasDerivAt_sqrt hsq_pos.ne').comp t hd_sq).congr_deriv (by ring)
    refine (hd_sqrt.inv hsqrt_ne).congr_deriv ?_
    dsimp [v']
    rw [Real.sq_sqrt hsq_pos.le]
    field_simp [hsq_pos.ne', hsqrt_ne]
  have hv : ∀ t ∈ uIcc M N, HasDerivAt (fun s : ℝ ↦ (v s : ℂ)) (v' t : ℂ) t :=
    fun t ht ↦ (hv_real t ht).ofReal_comp
  have hu'_int : IntervalIntegrable u' volume M N :=
    (by fun_prop : Continuous u').intervalIntegrable M N
  have hv'_real_cont : ContinuousOn v' (uIcc M N) := by
    rw [uIcc_of_le hMN]
    refine (ContinuousOn.div continuousOn_id
      (((continuousOn_pow 2).sub continuousOn_const).mul
        ((continuousOn_pow 2).sub continuousOn_const).sqrt) fun t ht ↦ ?_).neg
    have ht1 : 1 < t := hM.trans_le ht.1
    have hsq_pos : 0 < t ^ 2 - 1 := by nlinarith
    exact mul_ne_zero hsq_pos.ne' (Real.sqrt_pos.mpr hsq_pos).ne'
  have hv'_cont : ContinuousOn (fun t : ℝ ↦ (v' t : ℂ)) (uIcc M N) :=
    continuous_ofReal.continuousOn.comp hv'_real_cont (mapsTo_univ _ _)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (fun t ht ↦ (hu t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hu t (Ioo_subset_Icc_self ht))
    (fun t ht ↦ hv t (Ioo_subset_Icc_self ht))
    hu'_int hv'_cont.intervalIntegrable
  have hlhs : ∫ t in M..N, u' t * (v t : ℂ) =
      ∫ t in M..N, exp (-((ε : ℂ) + I * (x : ℂ)) * (t : ℂ)) / (Real.sqrt (t ^ 2 - 1) : ℂ) :=
    intervalIntegral.integral_congr fun t _ ↦ by
      dsimp [u', v, z]; rw [ofReal_inv, div_eq_mul_inv]
  have hu_le : ∀ t : ℝ, 0 ≤ t → ‖u t‖ ≤ x⁻¹ := fun t ht ↦ by
    dsimp [u]
    rw [norm_div, norm_neg, Complex.norm_exp, show (-z * (t : ℂ)).re = -ε * t by simp [z]]
    have hexp : Real.exp (-ε * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    calc Real.exp (-ε * t) / ‖z‖ ≤ 1 / x := div_le_div₀ zero_le_one hexp hx hx_le_norm
      _ = x⁻¹ := one_div x
  have hv_pos : ∀ t : ℝ, 1 < t → 0 < v t := fun t ht ↦
    inv_pos.mpr (Real.sqrt_pos.mpr (by nlinarith))
  have hv_int_eval : ∫ t in M..N, -v' t = v M - v N := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ (hv_real t ht).neg) hv'_real_cont.neg.intervalIntegrable
    simp only [Pi.neg_apply] at hftc
    linarith
  have hnorm_uv' : ‖∫ t in M..N, u t * (v' t : ℂ)‖ ≤ x⁻¹ * (v M - v N) := by
    have h1 : ‖∫ t in M..N, u t * (v' t : ℂ)‖ ≤ ∫ t in M..N, ‖u t * (v' t : ℂ)‖ :=
      intervalIntegral.norm_integral_le_integral_norm hMN
    have hu_cont : Continuous u := by fun_prop
    have hi_l : IntervalIntegrable (fun t : ℝ ↦ ‖u t * (v' t : ℂ)‖) volume M N :=
      (hu_cont.continuousOn.mul hv'_cont).norm.intervalIntegrable
    have hi_r : IntervalIntegrable (fun t : ℝ ↦ x⁻¹ * -v' t) volume M N :=
      (hv'_real_cont.neg.const_smul x⁻¹).intervalIntegrable
    have h2 : ∫ t in M..N, ‖u t * (v' t : ℂ)‖ ≤ ∫ t in M..N, x⁻¹ * -v' t := by
      refine intervalIntegral.integral_mono_on hMN hi_l hi_r fun t ht ↦ ?_
      have ht1 : 1 < t := hM.trans_le ht.1
      have hv'_nonpos : v' t ≤ 0 := by
        dsimp [v']
        have hsq_pos : 0 < t ^ 2 - 1 := by nlinarith
        exact neg_nonpos.mpr (by positivity)
      rw [norm_mul, norm_real, Real.norm_of_nonpos hv'_nonpos]
      exact mul_le_mul_of_nonneg_right (hu_le t (by linarith)) (by linarith)
    rw [intervalIntegral.integral_const_mul, hv_int_eval] at h2
    exact h1.trans h2
  have hbdry : ‖u N * (v N : ℂ) - u M * (v M : ℂ)‖ ≤ x⁻¹ * v N + x⁻¹ * v M := by
    have hN1 : 1 < N := hM.trans_le hMN
    have h1 : ‖u N * (v N : ℂ)‖ ≤ x⁻¹ * v N := by
      rw [norm_mul, norm_real, Real.norm_of_nonneg (hv_pos N hN1).le]
      exact mul_le_mul_of_nonneg_right (hu_le N (by linarith)) (hv_pos N hN1).le
    have h2 : ‖u M * (v M : ℂ)‖ ≤ x⁻¹ * v M := by
      rw [norm_mul, norm_real, Real.norm_of_nonneg (hv_pos M hM).le]
      exact mul_le_mul_of_nonneg_right (hu_le M (by linarith)) (hv_pos M hM).le
    exact (norm_sub_le _ _).trans (add_le_add h1 h2)
  have hibp' : ∫ t in M..N, u' t * (v t : ℂ) =
      u N * (v N : ℂ) - u M * (v M : ℂ) - ∫ t in M..N, u t * (v' t : ℂ) := by
    rw [hibp]; ring
  rw [← hlhs, hibp']
  calc ‖u N * (v N : ℂ) - u M * (v M : ℂ) - ∫ t in M..N, u t * (v' t : ℂ)‖
      ≤ ‖u N * (v N : ℂ) - u M * (v M : ℂ)‖ + ‖∫ t in M..N, u t * (v' t : ℂ)‖ :=
        norm_sub_le _ _
    _ ≤ (x⁻¹ * v N + x⁻¹ * v M) + x⁻¹ * (v M - v N) := add_le_add hbdry hnorm_uv'
    _ = 2 / (x * Real.sqrt (M ^ 2 - 1)) := by
        dsimp [v]; rw [div_eq_mul_inv, mul_inv]; ring

private lemma norm_integral_Ioi_exp_neg_mul_div_sqrt_sq_sub_one_le {ε x M : ℝ} (hε : 0 < ε)
    (hx : 0 < x) (hM : 1 < M) :
    ‖∫ t in Ioi M, exp (-((ε : ℂ) + I * (x : ℂ)) * (t : ℂ)) / (Real.sqrt (t ^ 2 - 1) : ℂ)‖ ≤
      2 / (x * Real.sqrt (M ^ 2 - 1)) := by
  let z : ℂ := (ε : ℂ) + I * (x : ℂ)
  have hz : 0 < z.re := by simp [z, hε]
  have hintM : IntegrableOn
      (fun t : ℝ ↦ exp (-z * (t : ℂ)) / (Real.sqrt (t ^ 2 - 1) : ℂ)) (Ioi M) :=
    (integrableOn_exp_neg_mul_div_sqrt_sq_sub_one hz).mono_set (Ioi_subset_Ioi hM.le)
  have hlim : Tendsto (fun N : ℝ ↦ ‖∫ t in M..N,
      exp (-z * (t : ℂ)) / (Real.sqrt (t ^ 2 - 1) : ℂ)‖) atTop
      (𝓝 ‖∫ t in Ioi M, exp (-z * (t : ℂ)) / (Real.sqrt (t ^ 2 - 1) : ℂ)‖) :=
    (intervalIntegral_tendsto_integral_Ioi M hintM tendsto_id).norm
  refine le_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop M] with N hMN
  exact norm_integral_exp_neg_mul_div_sqrt_sq_sub_one_le hε.le hx hM hMN

private lemma tendsto_integral_exp_neg_I_mul_div_sqrt_sq_sub_one {x : ℝ} (hx : 0 < x) :
    Tendsto (fun M : ℝ ↦ ∫ t in (1 : ℝ)..M,
        exp (-I * (x : ℂ) * (t : ℂ)) / (Real.sqrt (t ^ 2 - 1) : ℂ))
      atTop (𝓝 (-(Real.pi : ℂ) * I / 2 * hankelH2Int 0 x)) := by
  let L : ℂ := -(Real.pi : ℂ) * I / 2 * hankelH2Int 0 x
  have hK_lim : Tendsto (fun ε : ℝ ↦ besselK 0 ((ε : ℂ) + I * (x : ℂ))) (𝓝[>] 0) (𝓝 L) := by
    have hev : (fun ε : ℝ ↦ besselK 0 ((ε : ℂ) + I * (x : ℂ))) =ᶠ[𝓝[>] 0]
        fun ε : ℝ ↦ -(Real.pi : ℂ) * I / 2 * hankelH2 0 ((x : ℂ) - I * (ε : ℂ)) := by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      rw [besselK_zero_eq_hankelH2 (by simp [hε])]
      congr 2
      linear_combination -(x : ℂ) * I_sq
    rw [tendsto_congr' hev]
    have harg : Tendsto (fun ε : ℝ ↦ (x : ℂ) - I * (ε : ℂ)) (𝓝[>] 0) (𝓝 (x : ℂ)) := by
      have hc : Continuous fun ε : ℝ ↦ (x : ℂ) - I * (ε : ℂ) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hH : ContinuousAt (hankelH2 0) (x : ℂ) :=
      (analyticOnNhd_hankelH2 0 (x : ℂ) (ofReal_mem_slitPlane.mpr hx)).continuousAt
    have hlim := (hH.tendsto.comp harg).const_mul (-(Real.pi : ℂ) * I / 2)
    dsimp only [Function.comp_def] at hlim
    nth_rw 2 [show (0 : ℂ) = ((0 : ℤ) : ℂ) by simp] at hlim
    rw [hankelH2_intCast_ofReal_of_pos 0 hx] at hlim
    exact hlim
  rw [Metric.tendsto_atTop]
  intro η hη
  let A : ℝ := 6 / (x * η) + 1
  have hA : 0 < A := by positivity
  let M₀ : ℝ := A + 1
  have hM₀ : 1 < M₀ := by dsimp [M₀]; linarith
  refine ⟨M₀, fun M hM_ge ↦ ?_⟩
  have hM : 1 < M := hM₀.trans_le hM_ge
  have htail_bd : 2 / (x * Real.sqrt (M ^ 2 - 1)) < η / 3 := by
    have hsq : A ^ 2 < M ^ 2 - 1 := by
      have h1 : A ^ 2 < M₀ ^ 2 - 1 := by dsimp [M₀]; nlinarith
      nlinarith
    have hsqrt : A < Real.sqrt (M ^ 2 - 1) := by
      rw [← Real.sqrt_sq hA.le]
      exact Real.sqrt_lt_sqrt (sq_nonneg A) hsq
    have hA_gt : 6 / (x * η) < A := by dsimp [A]; linarith
    have hx_sqrt : 6 / η < x * Real.sqrt (M ^ 2 - 1) := by
      calc 6 / η = x * (6 / (x * η)) := by field_simp [hx.ne']
        _ < x * Real.sqrt (M ^ 2 - 1) := mul_lt_mul_of_pos_left (hA_gt.trans hsqrt) hx
    rw [div_lt_iff₀ (mul_pos hx (Real.sqrt_pos.mpr (by nlinarith)))]
    have hmul := mul_lt_mul_of_pos_left hx_sqrt (by positivity : 0 < η / 3)
    rw [show η / 3 * (6 / η) = 2 by field_simp [hη.ne']; ring] at hmul
    linarith
  let f₀ : ℝ → ℂ := fun t ↦ exp (-I * (x : ℂ) * (t : ℂ)) / (Real.sqrt (t ^ 2 - 1) : ℂ)
  let F : ℝ → ℝ → ℂ := fun ε t ↦
    exp (-((ε : ℂ) + I * (x : ℂ)) * (t : ℂ)) / (Real.sqrt (t ^ 2 - 1) : ℂ)
  have hF_lim : Tendsto (fun ε : ℝ ↦ ∫ t in (1 : ℝ)..M, F ε t) (𝓝[>] 0)
      (𝓝 (∫ t in (1 : ℝ)..M, f₀ t)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (bound := fun t : ℝ ↦ (Real.sqrt (t ^ 2 - 1))⁻¹) ?_ ?_
      (intervalIntegrable_inv_sqrt_sq_sub_one hM.le) ?_
    · filter_upwards [self_mem_nhdsWithin] with ε _
      have hi := intervalIntegrable_exp_neg_mul_div_sqrt_sq_sub_one ((ε : ℂ) + I * (x : ℂ)) hM.le
      rw [uIoc_of_le hM.le]
      exact hi.1.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      refine Eventually.of_forall fun t ht ↦ ?_
      rw [uIoc_of_le hM.le] at ht
      have ht0 : 0 ≤ t := by linarith [ht.1]
      have hsq_nonneg : 0 ≤ Real.sqrt (t ^ 2 - 1) := Real.sqrt_nonneg _
      dsimp [F]
      rw [norm_div, Complex.norm_exp, norm_real, Real.norm_of_nonneg hsq_nonneg,
        show (-((ε : ℂ) + I * (x : ℂ)) * (t : ℂ)).re = -ε * t by simp, div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.mpr hsq_nonneg)
        (Real.exp_le_one_iff.mpr (by nlinarith))
    · refine Eventually.of_forall fun t _ ↦ ?_
      have hc : Continuous fun ε : ℝ ↦ F ε t := by fun_prop
      simpa [F, f₀] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖(∫ t in (1 : ℝ)..M, f₀ t) - (∫ t in (1 : ℝ)..M, F ε t)‖ <
      η / 3 := by
    filter_upwards [hF_lim.eventually (Metric.ball_mem_nhds (∫ t in (1 : ℝ)..M, f₀ t)
      (by positivity : 0 < η / 3))] with ε hε
    simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hε
  have h2 : ∀ᶠ (ε : ℝ) in 𝓝[>] (0 : ℝ), ‖besselK 0 ((ε : ℂ) + I * (x : ℂ)) - L‖ < η / 3 := by
    filter_upwards [hK_lim.eventually (Metric.ball_mem_nhds L (by positivity : 0 < η / 3))]
      with ε hε
    simpa [Metric.mem_ball, dist_eq_norm] using hε
  obtain ⟨ε, ⟨hε_pos, h1ε⟩, h2ε⟩ := ((eventually_mem_nhdsWithin.and h1).and h2).exists
  have hε_pos' : 0 < ε := hε_pos
  have hz : 0 < ((ε : ℂ) + I * (x : ℂ)).re := by simpa using hε_pos'
  have hint1 := integrableOn_exp_neg_mul_div_sqrt_sq_sub_one hz
  have hintM := hint1.mono_set (Ioi_subset_Ioi hM.le)
  have hsplit : (∫ t in (1 : ℝ)..M, F ε t) - besselK 0 ((ε : ℂ) + I * (x : ℂ)) =
      -(∫ t in Ioi M, F ε t) := by
    rw [besselK_zero_eq_integral_Ioi_one hz,
      ← intervalIntegral.integral_interval_add_Ioi hint1 hintM]
    ring
  have h3ε : ‖(∫ t in (1 : ℝ)..M, F ε t) - besselK 0 ((ε : ℂ) + I * (x : ℂ))‖ < η / 3 := by
    rw [hsplit, norm_neg]
    exact (norm_integral_Ioi_exp_neg_mul_div_sqrt_sq_sub_one_le hε_pos' hx hM).trans_lt htail_bd
  rw [dist_eq_norm]
  calc ‖(∫ t in (1 : ℝ)..M, f₀ t) - L‖
      = ‖((∫ t in (1 : ℝ)..M, f₀ t) - (∫ t in (1 : ℝ)..M, F ε t)) +
          (((∫ t in (1 : ℝ)..M, F ε t) - besselK 0 ((ε : ℂ) + I * (x : ℂ))) +
            (besselK 0 ((ε : ℂ) + I * (x : ℂ)) - L))‖ := by congr 1; ring
    _ ≤ ‖(∫ t in (1 : ℝ)..M, f₀ t) - (∫ t in (1 : ℝ)..M, F ε t)‖ +
          (‖(∫ t in (1 : ℝ)..M, F ε t) - besselK 0 ((ε : ℂ) + I * (x : ℂ))‖ +
            ‖besselK 0 ((ε : ℂ) + I * (x : ℂ)) - L‖) :=
        (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    _ < η / 3 + (η / 3 + η / 3) := add_lt_add h1ε (add_lt_add h3ε h2ε)
    _ = η := by ring

end Complex

namespace Real

/-- **Mehler–Sonine cosine oscillatory integral** for `Y_0`: for every `0 < x`,
`∫ t in 1..M, cos (x * t) / √(t ^ 2 - 1) → -(π / 2) * Y_0(x)` as `M → ∞`. -/
theorem tendsto_integral_cos_div_sqrt_sq_sub_one {x : ℝ} (hx : 0 < x) :
    Tendsto (fun M : ℝ ↦ ∫ t in (1 : ℝ)..M, cos (x * t) / sqrt (t ^ 2 - 1))
      atTop (𝓝 (-(Real.pi / 2) * besselYInt 0 x)) := by
  have hC := (Complex.reCLM.continuous.tendsto _).comp
    (Complex.tendsto_integral_exp_neg_I_mul_div_sqrt_sq_sub_one hx)
  have hL : Complex.reCLM (-(Real.pi : ℂ) * Complex.I / 2 * Complex.hankelH2Int 0 x) =
      -(Real.pi / 2) * besselYInt 0 x := by
    rw [Complex.hankelH2Int_def,
      show -(Real.pi : ℂ) * Complex.I / 2 *
          ((besselJ (0 : ℤ) x : ℂ) - Complex.I * (besselYInt 0 x : ℂ)) =
        ((-(Real.pi / 2) * besselYInt 0 x : ℝ) : ℂ) +
          ((-(Real.pi / 2) * besselJ 0 x : ℝ) : ℂ) * Complex.I by
        push_cast; linear_combination (Real.pi : ℂ) / 2 * (besselYInt 0 x : ℂ) * Complex.I_sq]
    simp
  simp only [Function.comp_def, hL] at hC
  refine hC.congr' (eventually_ge_atTop (1 : ℝ) |>.mono fun M hM ↦ ?_)
  have hi := Complex.intervalIntegrable_exp_neg_I_mul_div_sqrt_sq_sub_one x hM
  rw [← Complex.reCLM.intervalIntegral_comp_comm hi]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [Complex.reCLM_apply,
    show -Complex.I * (x : ℂ) * (t : ℂ) = ((-(x * t) : ℝ) : ℂ) * Complex.I by
      push_cast; ring,
    Complex.exp_ofReal_mul_I, div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Real.cos_neg, div_eq_mul_inv]
  ring

/-- **Mehler–Sonine sine oscillatory integral** for `J_0`: for every `0 < x`,
`∫ t in 1..M, sin (x * t) / √(t ^ 2 - 1) → (π / 2) * J_0(x)` as `M → ∞`. -/
theorem tendsto_integral_sin_div_sqrt_sq_sub_one {x : ℝ} (hx : 0 < x) :
    Tendsto (fun M : ℝ ↦ ∫ t in (1 : ℝ)..M, sin (x * t) / sqrt (t ^ 2 - 1))
      atTop (𝓝 ((Real.pi / 2) * besselJ 0 x)) := by
  have hC := ((Complex.imCLM.continuous.tendsto _).comp
    (Complex.tendsto_integral_exp_neg_I_mul_div_sqrt_sq_sub_one hx)).neg
  have hL : -Complex.imCLM (-(Real.pi : ℂ) * Complex.I / 2 * Complex.hankelH2Int 0 x) =
      (Real.pi / 2) * besselJ 0 x := by
    rw [Complex.hankelH2Int_def,
      show -(Real.pi : ℂ) * Complex.I / 2 *
          ((besselJ (0 : ℤ) x : ℂ) - Complex.I * (besselYInt 0 x : ℂ)) =
        ((-(Real.pi / 2) * besselYInt 0 x : ℝ) : ℂ) +
          ((-(Real.pi / 2) * besselJ 0 x : ℝ) : ℂ) * Complex.I by
        push_cast; linear_combination (Real.pi : ℂ) / 2 * (besselYInt 0 x : ℂ) * Complex.I_sq]
    simp
  simp only [Function.comp_def, hL] at hC
  refine hC.congr' (eventually_ge_atTop (1 : ℝ) |>.mono fun M hM ↦ ?_)
  have hi := Complex.intervalIntegrable_exp_neg_I_mul_div_sqrt_sq_sub_one x hM
  rw [← Complex.imCLM.intervalIntegral_comp_comm hi, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [Complex.imCLM_apply,
    show -Complex.I * (x : ℂ) * (t : ℂ) = ((-(x * t) : ℝ) : ℂ) * Complex.I by
      push_cast; ring,
    Complex.exp_ofReal_mul_I, div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_im]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Real.sin_neg, div_eq_mul_inv]
  ring

/-- **Mehler–Sonine representation of `Y_0`**: for every `0 < x`,
`Y_0(x) = -(2 / π) * lim_{M → ∞} ∫ t in 1..M, cos (x * t) / √(t ^ 2 - 1)`. -/
theorem besselYInt_zero_eq_mehlerSonine {x : ℝ} (hx : 0 < x) :
    besselYInt 0 x = -(2 / Real.pi) *
      limUnder atTop (fun M : ℝ ↦ ∫ t in (1 : ℝ)..M, cos (x * t) / sqrt (t ^ 2 - 1)) := by
  rw [(tendsto_integral_cos_div_sqrt_sq_sub_one hx).limUnder_eq]
  field_simp [Real.pi_ne_zero]

end Real

/-! ### Section 5: Non-Vacuity and Benchmark Witnesses -/

namespace Complex

/-- Non-vanishing witness via the complex–real Hankel bridge: `H_0^{(2)}(1) ≠ 0`. -/
theorem hankelH2_zero_one_ne_zero : hankelH2 0 1 ≠ 0 := by
  have h := hankelH2_intCast_ofReal_of_pos 0 one_pos
  simp only [Int.cast_zero, ofReal_one] at h
  rw [h]
  exact hankelH2Int_ne_zero 0 one_pos

/-- Concrete benchmark witness for the complex Macdonald–Hankel connection at `z = 1 + I`:
`K_0(1 + i) = -(π i / 2) * H_0^{(2)}(1 - i)`. -/
theorem besselK_zero_one_add_I_eq_hankelH2 :
    besselK 0 (1 + I) = -(Real.pi : ℂ) * I / 2 * hankelH2 0 (1 - I) := by
  simpa [show -I * (1 + I) = 1 - I by linear_combination -I_sq] using
    besselK_zero_eq_hankelH2 (z := 1 + I) (by simp)

end Complex

namespace Real

/-- Positive non-vacuity witness for the 2D resolvent Hankel integral at `κ = r = 1`:
`0 < ∫ s in Ioi 0, s * J_0(s) / (s ^ 2 + 1)`. -/
theorem integral_mul_besselJ_zero_div_sq_add_sq_one_pos :
    0 < ∫ s in Ioi (0 : ℝ), s * besselJ 0 s / (s ^ 2 + 1) := by
  have h := integral_mul_besselJ_zero_div_sq_add_sq (κ := 1) (r := 1) one_pos one_pos
  simp only [mul_one, one_pow] at h
  rw [h]
  exact besselK_pos 0 one_pos

end Real

end
