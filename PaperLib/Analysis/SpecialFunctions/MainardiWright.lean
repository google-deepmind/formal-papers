module

public import PaperLib.Probability.JumpDirichletHeatKernel.StableSubordinator
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import PaperLib.Analysis.SpecialFunctions.Wright
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Mainardi's M-Wright Function and Inverse Stable Subordinator Bridge

Develops Mainardi's auxiliary Wright function (the $M$-Wright function of order $\beta$)
$$M_\beta(z) = \frac{1}{\pi} \sum_{j=1}^{\infty} \frac{(-z)^{j-1}}{(j-1)!}\,\Gamma(\beta j)\,
\sin(\pi \beta j),$$
its entire power-series convergence and $C^\infty$ regularity for $0 < \beta < 1$, its degenerate
vanishing $M_1(z) = 0$ at $\beta = 1$, its exact change-of-variables bridge to the one-sided
stable subordinator density `ProbabilityTheory.stableSubDensity` on $(0, \infty)$, and its strict
positivity $M_\beta(z) > 0$ for $z > 0$.

## Main declarations

* `Real.mWright`, `Real.mWright_def`, `Real.mWright_apply`, `Real.mWright_zero`,
  `Real.mWright_one`, `Real.mWrightCoeff`, `Real.mWrightCoeff_def`: Mainardi's $M$-Wright
  function $M_\beta(z)$, Taylor coefficients, origin evaluation, and vanishing at $\beta = 1$.
* `Real.summable_norm_mWright_term`, `Real.summable_mWright_term`,
  `Real.hasFPowerSeriesOnBall_mWright`, `Real.analyticOnNhd_mWright`, `Real.contDiff_mWright`,
  `Real.continuous_mWright`: entire power-series convergence and smoothness on $\mathbb{R}$ for
  $0 < \beta < 1$.
* `Real.mWright_eq_rpow_mul_stableSubDensity`, `Real.mWright_pos`, `Real.mWright_nonneg`:
  representation via `ProbabilityTheory.stableSubDensity (2 * β) 1` and strict positivity on
  $(0, \infty)$.
* `Real.mWright_half_zero`, `Real.mWright_one_zero`: non-vacuity and boundary witnesses.

## References

* Markus Kreer, *An elementary proof for dynamical scaling for certain fractional
  non-homogeneous Poisson processes*, arXiv:2103.07381 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Set
open scoped Nat Topology ContDiff Real

namespace Real

/-! ### Definition and Basic Evaluations -/

/-- Mainardi's $M$-Wright function
$M_\beta(z) = \frac{1}{\pi} \sum_{j=1}^{\infty} \frac{(-z)^{j-1}}{(j-1)!}\,\Gamma(\beta j)\,
\sin(\pi \beta j)$. -/
def mWright (β z : ℝ) : ℝ :=
  Real.pi⁻¹ * ∑' j : ℕ, (-z) ^ j / (j ! : ℝ) *
    Real.Gamma (β * ((j : ℝ) + 1)) * Real.sin (Real.pi * β * ((j : ℝ) + 1))

/-- Definitional unfolding of `Real.mWright`. -/
lemma mWright_def (β z : ℝ) :
    mWright β z = Real.pi⁻¹ * ∑' j : ℕ, (-z) ^ j / (j ! : ℝ) *
      Real.Gamma (β * ((j : ℝ) + 1)) * Real.sin (Real.pi * β * ((j : ℝ) + 1)) := rfl

/-- Evaluation formula for `Real.mWright`. -/
lemma mWright_apply (β z : ℝ) :
    mWright β z = Real.pi⁻¹ * ∑' j : ℕ, (-z) ^ j / (j ! : ℝ) *
      Real.Gamma (β * ((j : ℝ) + 1)) * Real.sin (Real.pi * β * ((j : ℝ) + 1)) := rfl

/-- Power-series coefficient
$a_j(\beta) = \frac{(-1)^j}{\pi\,j!}\,\Gamma(\beta(j+1))\,\sin(\pi\beta(j+1))$. -/
def mWrightCoeff (β : ℝ) (j : ℕ) : ℝ :=
  Real.pi⁻¹ * ((-1 : ℝ) ^ j / (j ! : ℝ) *
    Real.Gamma (β * ((j : ℝ) + 1)) * Real.sin (Real.pi * β * ((j : ℝ) + 1)))

/-- Definitional unfolding of `Real.mWrightCoeff`. -/
lemma mWrightCoeff_def (β : ℝ) (j : ℕ) :
    mWrightCoeff β j = Real.pi⁻¹ * ((-1 : ℝ) ^ j / (j ! : ℝ) *
      Real.Gamma (β * ((j : ℝ) + 1)) * Real.sin (Real.pi * β * ((j : ℝ) + 1))) := rfl

/-- Origin value $M_\beta(0) = \pi^{-1} \Gamma(\beta) \sin(\pi \beta)$. -/
@[simp, grind =]
theorem mWright_zero (β : ℝ) :
    mWright β 0 = Real.pi⁻¹ * (Real.Gamma β * Real.sin (Real.pi * β)) := by
  rw [mWright_apply]
  have h0 : ∀ j : ℕ, j ≠ 0 →
      (-(0 : ℝ)) ^ j / (j ! : ℝ) * Real.Gamma (β * ((j : ℝ) + 1)) *
        Real.sin (Real.pi * β * ((j : ℝ) + 1)) = 0 := by
    intro j hj
    simp [hj]
  rw [tsum_eq_single 0 h0]
  simp

/-- Degenerate vanishing $M_1(z) = 0$ at $\beta = 1$. -/
@[simp, grind =]
theorem mWright_one (z : ℝ) : mWright 1 z = 0 := by
  rw [mWright_apply]
  have h0 : ∀ j : ℕ, (-z) ^ j / (j ! : ℝ) * Real.Gamma (1 * ((j : ℝ) + 1)) *
      Real.sin (Real.pi * 1 * ((j : ℝ) + 1)) = 0 := by
    intro j
    have hsin : Real.sin (Real.pi * 1 * ((j : ℝ) + 1)) = 0 := by
      have : Real.pi * 1 * ((j : ℝ) + 1) = ((j + 1 : ℕ) : ℝ) * Real.pi := by push_cast; ring
      rw [this, Real.sin_nat_mul_pi]
    rw [hsin, mul_zero]
  simp_rw [h0, tsum_zero, mul_zero]

/-! ### Entire Power-Series Convergence and Smoothness -/

private lemma mWright_eq_tsum_coeff (β z : ℝ) :
    mWright β z = ∑' j : ℕ, mWrightCoeff β j * z ^ j := by
  rw [mWright_apply, ← tsum_mul_left]
  congr 1; ext j
  simp only [mWrightCoeff, neg_eq_neg_one_mul z, mul_pow]
  ring

private lemma gamma_add_nat_ge_pow_mul {x : ℝ} (hx : 0 < x) (k : ℕ) :
    x ^ k * Real.Gamma x ≤ Real.Gamma (x + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hxk : 0 < x + k := by positivity
    have hstep : Real.Gamma (x + ((k + 1 : ℕ) : ℝ)) = (x + k) * Real.Gamma (x + k) := by
      rw [show x + ((k + 1 : ℕ) : ℝ) = (x + k) + 1 by push_cast; ring,
        Real.Gamma_add_one hxk.ne']
    rw [hstep, pow_succ]
    have hle1 : x * (x ^ k * Real.Gamma x) ≤ x * Real.Gamma (x + k) :=
      mul_le_mul_of_nonneg_left ih hx.le
    have hle2 : x * Real.Gamma (x + k) ≤ (x + k) * Real.Gamma (x + k) :=
      mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) k])
        (Real.Gamma_pos_of_pos hxk).le
    linarith

private lemma gamma_le_of_mem_Icc_two {y : ℝ} {n : ℕ} (hy2 : 2 ≤ y) (hyn : y ≤ n) :
    Real.Gamma y ≤ ((n - 1)! : ℝ) := by
  have hn1 : 1 ≤ n := by
    have h2n : (2 : ℝ) ≤ (n : ℝ) := le_trans hy2 hyn
    exact_mod_cast (by linarith : (1 : ℝ) ≤ (n : ℝ))
  have hGamma_n : Real.Gamma (n : ℝ) = ((n - 1)! : ℝ) := by
    rw [show (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 by push_cast [hn1]; ring,
      Real.Gamma_nat_eq_factorial]
  rw [← hGamma_n]
  rcases eq_or_lt_of_le hy2 with rfl | hlt
  · rw [Real.Gamma_two, hGamma_n]
    exact Nat.one_le_cast (α := ℝ).mpr (Nat.succ_le_of_lt (Nat.factorial_pos _))
  · rcases eq_or_lt_of_le hyn with rfl | hyn_lt
    · exact le_rfl
    · have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
      have hsec := Real.convexOn_Gamma.secant_mono_aux1 (by norm_num : (2 : ℝ) ∈ Ioi 0)
        hn_pos hlt hyn_lt
      have hG2 : Real.Gamma 2 = 1 := Real.Gamma_two
      have hGn_ge : (1 : ℝ) ≤ Real.Gamma (n : ℝ) := by
        rw [hGamma_n]; exact Nat.one_le_cast (α := ℝ).mpr (Nat.succ_le_of_lt (Nat.factorial_pos _))
      nlinarith

private lemma summable_rpow_mul_gamma_div_factorial {β R : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hR : 0 ≤ R) :
    Summable fun j : ℕ ↦ R ^ j * (Real.Gamma (β * ((j : ℝ) + 1)) / (j ! : ℝ)) := by
  have h1m : 0 < 1 - β := by linarith
  have hc1 : 0 < (2 * R + 2) ^ (2 / (1 - β)) / β := by positivity
  have hc2 : 0 < 4 / (1 - β) := by positivity
  have hc3 : 0 < 4 / β := by positivity
  obtain ⟨N0, hN0⟩ := exists_nat_gt
    ((2 * R + 2) ^ (2 / (1 - β)) / β + 4 / (1 - β) + 4 / β)
  have hgeom : Summable fun j : ℕ ↦ (1 / 2 : ℝ) ^ j :=
    summable_geometric_of_lt_one (by positivity) (by norm_num)
  rw [← summable_nat_add_iff N0] at hgeom ⊢
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_) hgeom
  set j := m + N0
  have hj_gt : (N0 : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.le_add_left N0 m
  have hj_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  set x : ℝ := β * ((j : ℝ) + 1)
  have hx_pos : 0 < x := by positivity
  have hx_ge2 : 2 ≤ x := by
    have h4b : 4 / β ≤ (j : ℝ) := by linarith
    have hmul : 4 ≤ β * (j : ℝ) := (div_le_iff₀' hβ0).mp h4b
    dsimp [x]; linarith
  set k : ℕ := Nat.floor ((1 - β) * ((j : ℝ) + 1))
  have hk_le : (k : ℝ) ≤ (1 - β) * ((j : ℝ) + 1) := Nat.floor_le (by positivity)
  have hk_ge_half : ((1 - β) / 2) * ((j : ℝ) + 1) ≤ (k : ℝ) := by
    have h4m : 4 / (1 - β) ≤ (j : ℝ) := by linarith
    have hmul : 4 ≤ (1 - β) * (j : ℝ) := (div_le_iff₀' h1m).mp h4m
    have hk_sub : (1 - β) * ((j : ℝ) + 1) - 1 ≤ (k : ℝ) := (Nat.sub_one_lt_floor _).le
    nlinarith
  have hxk_le : x + (k : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by
    push_cast; dsimp [x]; linarith
  have hxk2 : 2 ≤ x + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hG_xk := gamma_le_of_mem_Icc_two hxk2 hxk_le
  simp only [Nat.add_sub_cancel] at hG_xk
  have hpow := gamma_add_nat_ge_pow_mul hx_pos k
  have hfac_pos : (0 : ℝ) < (j ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos j)
  have hxk_pos : 0 < x ^ k := pow_pos hx_pos k
  have hGx_div : Real.Gamma x / (j ! : ℝ) ≤ (x ^ k)⁻¹ := by
    have h1 : x ^ k * Real.Gamma x ≤ (j ! : ℝ) := le_trans hpow hG_xk
    rw [div_le_iff₀ hfac_pos, inv_mul_eq_div, le_div_iff₀' hxk_pos]
    linarith
  have hx_base : (2 * R + 2) ^ (2 / (1 - β)) ≤ x := by
    have hb : (2 * R + 2) ^ (2 / (1 - β)) / β ≤ (j : ℝ) := by linarith
    have hmul : (2 * R + 2) ^ (2 / (1 - β)) ≤ β * (j : ℝ) := (div_le_iff₀' hβ0).mp hb
    dsimp [x]; linarith
  have hx_pow_ge : (2 * R + 2) ^ ((j : ℝ) + 1) ≤ x ^ (k : ℝ) := by
    have h1 : ((2 * R + 2) ^ (2 / (1 - β))) ^ (k : ℝ) ≤ x ^ (k : ℝ) :=
      Real.rpow_le_rpow (by positivity) hx_base (Nat.cast_nonneg k)
    rw [← Real.rpow_mul (by positivity)] at h1
    have hexp : (j : ℝ) + 1 ≤ 2 / (1 - β) * (k : ℝ) := by
      have := mul_le_mul_of_nonneg_left hk_ge_half (show (0 : ℝ) ≤ 2 / (1 - β) by positivity)
      have hcancel : 2 / (1 - β) * (((1 - β) / 2) * ((j : ℝ) + 1)) = (j : ℝ) + 1 := by
        field_simp [h1m.ne']
      linarith
    exact le_trans (Real.rpow_le_rpow_of_exponent_le (by linarith) hexp) h1
  rw [← Real.rpow_natCast x k] at hGx_div
  have hzk : R ^ j * (x ^ (k : ℝ))⁻¹ ≤ (1 / 2 : ℝ) ^ j := by
    have h1 : R ^ j ≤ ((1 / 2 : ℝ) * (2 * R + 2)) ^ j :=
      pow_le_pow_left₀ hR (by linarith) j
    rw [mul_pow] at h1
    have h2 : (2 * R + 2) ^ j ≤ (2 * R + 2) ^ ((j : ℝ) + 1) := by
      rw [← Real.rpow_natCast (2 * R + 2) j]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have h3 : (2 * R + 2) ^ j * (x ^ (k : ℝ))⁻¹ ≤ 1 := by
      rw [mul_inv_le_iff₀ (Real.rpow_pos_of_pos (by linarith) _), one_mul]
      exact le_trans h2 hx_pow_ge
    calc R ^ j * (x ^ (k : ℝ))⁻¹
        ≤ ((1 / 2 : ℝ) ^ j * (2 * R + 2) ^ j) * (x ^ (k : ℝ))⁻¹ := by gcongr
      _ = (1 / 2 : ℝ) ^ j * ((2 * R + 2) ^ j * (x ^ (k : ℝ))⁻¹) := by ring
      _ ≤ (1 / 2 : ℝ) ^ j * 1 := by gcongr
      _ = (1 / 2 : ℝ) ^ j := mul_one _
  calc R ^ j * (Real.Gamma x / (j ! : ℝ))
      ≤ R ^ j * (x ^ (k : ℝ))⁻¹ := by gcongr
    _ ≤ (1 / 2 : ℝ) ^ j := hzk

/-- Norm-summability of the $M$-Wright series for $0 < \beta < 1$ and every $z \in \mathbb{R}$. -/
theorem summable_norm_mWright_term {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (z : ℝ) :
    Summable fun j : ℕ ↦ ‖(-z) ^ j / (j ! : ℝ) *
      Real.Gamma (β * ((j : ℝ) + 1)) * Real.sin (Real.pi * β * ((j : ℝ) + 1))‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
    (summable_rpow_mul_gamma_div_factorial hβ0 hβ1 (abs_nonneg z))
  have hfac_pos : (0 : ℝ) < (j ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos j)
  have hGx_pos : 0 < Real.Gamma (β * ((j : ℝ) + 1)) := Real.Gamma_pos_of_pos (by positivity)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_pow, abs_neg,
    abs_of_pos hfac_pos, abs_of_pos hGx_pos]
  have hsin : |Real.sin (Real.pi * β * ((j : ℝ) + 1))| ≤ 1 := Real.abs_sin_le_one _
  calc |z| ^ j / (j ! : ℝ) * Real.Gamma (β * ((j : ℝ) + 1)) *
        |Real.sin (Real.pi * β * ((j : ℝ) + 1))|
      ≤ |z| ^ j / (j ! : ℝ) * Real.Gamma (β * ((j : ℝ) + 1)) * 1 := by gcongr
    _ = |z| ^ j * (Real.Gamma (β * ((j : ℝ) + 1)) / (j ! : ℝ)) := by ring

/-- Summability of the $M$-Wright series for $0 < \beta < 1$ and every $z \in \mathbb{R}$. -/
theorem summable_mWright_term {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (z : ℝ) :
    Summable fun j : ℕ ↦ (-z) ^ j / (j ! : ℝ) *
      Real.Gamma (β * ((j : ℝ) + 1)) * Real.sin (Real.pi * β * ((j : ℝ) + 1)) :=
  Summable.of_norm (summable_norm_mWright_term hβ0 hβ1 z)

private lemma summable_abs_mWrightCoeff_mul_pow {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    {R : ℝ} (hR : 0 ≤ R) :
    Summable fun j : ℕ ↦ |mWrightCoeff β j| * R ^ j := by
  have hs := (summable_norm_mWright_term hβ0 hβ1 R).mul_left Real.pi⁻¹
  refine hs.congr fun j ↦ ?_
  simp only [mWrightCoeff, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos Real.pi_pos,
    abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_nonneg hR]
  ring

/-- Global power-series expansion of `Real.mWright β` on $\mathbb{R}$ for $0 < \beta < 1$. -/
theorem hasFPowerSeriesOnBall_mWright {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    HasFPowerSeriesOnBall (mWright β)
      (FormalMultilinearSeries.ofScalars ℝ (mWrightCoeff β)) 0 ⊤ :=
  hasFPowerSeriesOnBall_of_summable_norm_pow (mWright_eq_tsum_coeff β)
    (fun _ hR ↦ summable_abs_mWrightCoeff_mul_pow hβ0 hβ1 hR)

/-- Real analyticity of `Real.mWright β` on $\mathbb{R}$ for $0 < \beta < 1$. -/
theorem analyticOnNhd_mWright {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    AnalyticOnNhd ℝ (mWright β) Set.univ := by
  simpa using (hasFPowerSeriesOnBall_mWright hβ0 hβ1).analyticOnNhd

/-- Smoothness ($C^\infty$) of `Real.mWright β` on $\mathbb{R}$ for $0 < \beta < 1$. -/
theorem contDiff_mWright {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ContDiff ℝ ∞ (mWright β) :=
  (analyticOnNhd_mWright hβ0 hβ1).contDiff

/-- Continuity of `Real.mWright β` on $\mathbb{R}$ for $0 < \beta < 1$. -/
@[fun_prop]
theorem continuous_mWright {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    Continuous (mWright β) :=
  (contDiff_mWright hβ0 hβ1).continuous

/-! ### Bridge to One-Sided Stable Subordinator Density and Positivity -/

private lemma stableSubDensity_two_mul_eq_re_integral {β x : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (_hx : 0 < x) :
    ProbabilityTheory.stableSubDensity (2 * β) 1 x =
      Real.pi⁻¹ * (∫ t in Ioi (0 : ℝ),
        Complex.exp (-((t : ℂ) * (x : ℂ) * Complex.I) -
          ((t : ℂ) ^ (β : ℂ)) * Complex.exp (-((Real.pi * β / 2 : ℝ) : ℂ) * Complex.I))).re := by
  have hα0 : 0 < 2 * β := by linarith
  have hα2 : 2 * β < 2 := by linarith
  simp only [ProbabilityTheory.stableSubDensity_def, zero_lt_one, ↓reduceIte]
  have h2b_eq : 2 * β / 2 = β := by ring
  rw [h2b_eq, TauCeti.Probability.stablePDFReal_eq ⟨hβ0, by linarith⟩ (by norm_num)]
  have hexp_eq : ∀ t : ℝ,
      ((ProbabilityTheory.stableSubLoc (2 * β) 1 * t : ℝ) : ℂ) * Complex.I +
        TauCeti.Probability.stableCharacteristicExponent β 1
          ((ProbabilityTheory.stableSubScale (2 * β) 1 : ℝ) * t) =
      ((-(Real.cos (Real.pi * β / 2) * |t| ^ β) : ℝ) : ℂ) +
        (((Real.sign t * (Real.cos (Real.pi * β / 2) * |t| ^ β) *
          Real.tan (Real.pi * β / 2) : ℝ) : ℂ) * Complex.I) := by
    intro t
    have hs1 := ProbabilityTheory.stableS1Location_stableSub hα2 1
    rw [h2b_eq] at hs1
    rw [TauCeti.Probability.stableCharacteristicExponent_add_location_eq_s1_of_ne_one
      (by linarith : β ≠ 1) hβ0.ne', hs1]
    have habs : |(ProbabilityTheory.stableSubScale (2 * β) 1 : ℝ) * t| ^ β =
        Real.cos (Real.pi * β / 2) * |t| ^ β := by
      rw [abs_mul, abs_of_nonneg (NNReal.coe_nonneg _),
        Real.mul_rpow (NNReal.coe_nonneg _) (abs_nonneg t)]
      have hr := ProbabilityTheory.stableSubScale_rpow hα0 hα2 zero_lt_one.le
      rw [h2b_eq, one_mul] at hr
      rw [hr]
    rw [habs]
    simp only [zero_mul, zero_add, one_mul]
  have hcos : 0 < Real.cos (Real.pi * β / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have htan : Real.cos (Real.pi * β / 2) * Real.tan (Real.pi * β / 2) =
      Real.sin (Real.pi * β / 2) := by
    rw [Real.tan_eq_sin_div_cos, mul_div_cancel₀ _ hcos.ne']
  have hcos_neg : Complex.cos (-((Real.pi * β / 2 : ℝ) : ℂ)) =
      ((Real.cos (Real.pi * β / 2) : ℝ) : ℂ) := by
    rw [Complex.cos_neg, Complex.ofReal_cos]
  have hsin_neg : Complex.sin (-((Real.pi * β / 2 : ℝ) : ℂ)) =
      -(((Real.sin (Real.pi * β / 2) : ℝ) : ℂ)) := by
    rw [Complex.sin_neg, ← Complex.ofReal_sin]
  have hint_pos : ∀ t : ℝ, 0 < t →
      ((ProbabilityTheory.stableSubLoc (2 * β) 1 * t : ℝ) : ℂ) * Complex.I +
        TauCeti.Probability.stableCharacteristicExponent β 1
          ((ProbabilityTheory.stableSubScale (2 * β) 1 : ℝ) * t) =
      -((t : ℂ) ^ (β : ℂ)) * Complex.exp (-((Real.pi * β / 2 : ℝ) : ℂ) * Complex.I) := by
    intro t ht
    rw [hexp_eq t, abs_of_pos ht,
      Real.sign_of_pos ht, ← Complex.ofReal_cpow ht.le β, Complex.exp_mul_I, hcos_neg, hsin_neg]
    simp only [one_mul]
    rw [mul_right_comm (Real.cos _), htan]
    push_cast; ring
  have hint_neg : ∀ t : ℝ, 0 < t →
      Complex.exp (-((-t : ℝ) * x * Complex.I)) *
        Complex.exp (((ProbabilityTheory.stableSubLoc (2 * β) 1 * (-t) : ℝ) : ℂ) * Complex.I +
          TauCeti.Probability.stableCharacteristicExponent β 1
            ((ProbabilityTheory.stableSubScale (2 * β) 1 : ℝ) * (-t))) =
      star (Complex.exp (-((t : ℂ) * (x : ℂ) * Complex.I) -
        ((t : ℂ) ^ (β : ℂ)) * Complex.exp (-((Real.pi * β / 2 : ℝ) : ℂ) * Complex.I))) := by
    intro t ht
    rw [← Complex.exp_add, RCLike.star_def, ← Complex.exp_conj]
    congr 1
    rw [hexp_eq (-t),
      abs_of_neg (neg_lt_zero.mpr ht), Real.sign_of_neg (neg_lt_zero.mpr ht),
      ← Complex.ofReal_cpow ht.le β, Complex.exp_mul_I, hcos_neg, hsin_neg]
    simp only [map_sub, map_mul, map_add, map_neg, Complex.conj_ofReal, Complex.conj_I, neg_neg]
    rw [mul_assoc (-1 : ℝ), mul_right_comm (Real.cos _), htan]
    push_cast; ring
  let g : ℝ → ℂ := fun t ↦
    Complex.exp (-((t * x : ℝ) : ℂ) * Complex.I) *
      Complex.exp (((ProbabilityTheory.stableSubLoc (2 * β) 1 * t : ℝ) : ℂ) * Complex.I +
        TauCeti.Probability.stableCharacteristicExponent β 1
          ((ProbabilityTheory.stableSubScale (2 * β) 1 : ℝ) * t))
  have hint_full : Integrable g := by
    have hch := TauCeti.Probability.integrable_charFun_stableMeasure β 1
      (ProbabilityTheory.stableSubScale_pos hα0 hα2 zero_lt_one)
      (ProbabilityTheory.stableSubLoc (2 * β) 1)
    have heq_f : g = fun t : ℝ ↦ Complex.exp (-((t * x : ℝ) : ℂ) * Complex.I) *
          charFun (TauCeti.Probability.stableMeasure β 1
            (ProbabilityTheory.stableSubScale (2 * β) 1)
            (ProbabilityTheory.stableSubLoc (2 * β) 1)) t := by
      ext t
      dsimp [g]
      rw [TauCeti.Probability.charFun_stableMeasure ⟨hβ0, by linarith⟩ (by norm_num)]
    rw [heq_f]
    refine hch.norm.mono' ?_ (ae_of_all _ fun t ↦ ?_)
    · exact ((Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)).neg.mul
          continuous_const)).aestronglyMeasurable).mul
        (MeasureTheory.stronglyMeasurable_charFun).aestronglyMeasurable
    · rw [norm_mul, Complex.norm_exp]
      have hre : (-((t * x : ℝ) : ℂ) * Complex.I).re = 0 := by simp
      rw [hre, Real.exp_zero, one_mul]
  have huniv : (∫ t : ℝ, g t) = (∫ t in Iic (0 : ℝ), g t) + ∫ t in Ioi (0 : ℝ), g t := by
    rw [← setIntegral_univ, ← Iic_union_Ioi,
      setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hint_full.integrableOn
        hint_full.integrableOn]
  have hIic : (∫ t in Iic (0 : ℝ), g t) =
      star (∫ t in Ioi (0 : ℝ), Complex.exp (-((t : ℂ) * (x : ℂ) * Complex.I) -
        ((t : ℂ) ^ (β : ℂ)) * Complex.exp (-((Real.pi * β / 2 : ℝ) : ℂ) * Complex.I))) := by
    conv_lhs =>
      rw [show (0 : ℝ) = -0 from neg_zero.symm, ← integral_comp_neg_Ioi (c := 0)]
    have hcongr : (∫ t in Ioi (0 : ℝ), g (-t)) =
        ∫ t in Ioi (0 : ℝ), star (Complex.exp (-((t : ℂ) * (x : ℂ) * Complex.I) -
          ((t : ℂ) ^ (β : ℂ)) * Complex.exp (-((Real.pi * β / 2 : ℝ) : ℂ) * Complex.I))) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      rw [← hint_neg t ht]
      dsimp [g]
      congr 2; push_cast; ring
    rw [hcongr]
    exact integral_conj
  have hIoi : (∫ t in Ioi (0 : ℝ), g t) =
      ∫ t in Ioi (0 : ℝ), Complex.exp (-((t : ℂ) * (x : ℂ) * Complex.I) -
        ((t : ℂ) ^ (β : ℂ)) * Complex.exp (-((Real.pi * β / 2 : ℝ) : ℂ) * Complex.I)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    dsimp [g]
    rw [hint_pos t ht, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hgoal : (2 * Real.pi)⁻¹ * (∫ t : ℝ, g t).re =
      Real.pi⁻¹ * (∫ t in Ioi (0 : ℝ),
        Complex.exp (-((t : ℂ) * (x : ℂ) * Complex.I) -
          ((t : ℂ) ^ (β : ℂ)) * Complex.exp (-((Real.pi * β / 2 : ℝ) : ℂ) * Complex.I))).re := by
    rw [huniv, hIic, hIoi, Complex.add_re, RCLike.star_def, Complex.conj_re]
    ring
  simpa [g] using hgoal

private lemma tendsto_rpow_mul_exp_neg_mul_atTop {β c : ℝ} (hβ0 : 0 < β) (hc : 0 < c) :
    Tendsto (fun R : ℝ ↦ R * Real.exp (-c * R ^ β)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun u : ℝ ↦ u ^ (Nat.ceil (1 / β)) * Real.exp (-u)) atTop (𝓝 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (Nat.ceil (1 / β))
  have h2 : Tendsto (fun R : ℝ ↦ c * R ^ β) atTop atTop :=
    ((tendsto_rpow_atTop hβ0).const_mul_atTop hc)
  have h3 := (h1.comp h2).const_mul ((1 / c) ^ (1 / β))
  rw [mul_zero] at h3
  refine squeeze_zero_norm' ?_ h3
  filter_upwards [eventually_ge_atTop ((1 / c) ^ (1 / β))] with R hR
  have hR_pos : 0 < R := lt_of_lt_of_le (by positivity) hR
  have hu_ge1 : 1 ≤ c * R ^ β := by
    have h2' : ((1 / c) ^ (1 / β)) ^ β ≤ R ^ β := Real.rpow_le_rpow (by positivity) hR hβ0.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hβ0.ne', Real.rpow_one] at h2'
    have := (div_le_iff₀' hc).mp h2'
    linarith
  rw [Real.norm_of_nonneg (by positivity)]
  have hR_eq : R = (1 / c) ^ (1 / β) * (c * R ^ β) ^ (1 / β) := by
    rw [← Real.mul_rpow (by positivity) (by positivity),
      show 1 / c * (c * R ^ β) = R ^ β by field_simp [hc.ne'],
      ← Real.rpow_mul hR_pos.le, mul_one_div_cancel hβ0.ne', Real.rpow_one]
  have hpow_le : (c * R ^ β) ^ (1 / β) ≤ (c * R ^ β) ^ (Nat.ceil (1 / β)) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hu_ge1 (Nat.le_ceil _)
  calc R * Real.exp (-c * R ^ β)
      = ((1 / c) ^ (1 / β) * (c * R ^ β) ^ (1 / β)) * Real.exp (-(c * R ^ β)) := by
          rw [← hR_eq]; ring_nf
    _ ≤ ((1 / c) ^ (1 / β) * (c * R ^ β) ^ (Nat.ceil (1 / β))) * Real.exp (-(c * R ^ β)) := by
          gcongr
    _ = (1 / c) ^ (1 / β) * ((c * R ^ β) ^ (Nat.ceil (1 / β)) * Real.exp (-(c * R ^ β))) := by
          ring

private lemma integrableOn_exp_neg_mul_rpow_Ioi {β c : ℝ} (hβ0 : 0 < β) (hc : 0 < c) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-c * t ^ β)) (Ioi 0) := by
  have h0 := integrableOn_rpow_mul_exp_neg_rpow (p := β) (s := 0) (by norm_num) hβ0
  have hc_pos : 0 < c ^ (1 / β) := by positivity
  rw [one_div] at hc_pos
  have hsc : IntegrableOn (fun t : ℝ ↦ (t * c ^ β⁻¹) ^ (0 : ℝ) *
      Real.exp (-(t * c ^ β⁻¹) ^ β)) (Ioi 0) := by
    have hind : Integrable (fun u : ℝ ↦ (Ioi (0 : ℝ)).indicator
        (fun y : ℝ ↦ y ^ (0 : ℝ) * Real.exp (-y ^ β)) (u * c ^ β⁻¹)) volume :=
      ((integrable_indicator_iff measurableSet_Ioi).mpr h0).comp_mul_right' hc_pos.ne'
    rw [← integrable_indicator_iff measurableSet_Ioi]
    refine hind.congr (ae_of_all _ fun u ↦ ?_)
    by_cases hu : 0 < u
    · simp [hu, mul_pos hu hc_pos]
    · have huc : ¬ 0 < u * c ^ β⁻¹ := fun h ↦ hu ((mul_pos_iff_of_pos_right hc_pos).mp h)
      simp [hu, huc]
  refine hsc.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
  simp only [Real.rpow_zero, one_mul]
  rw [Real.mul_rpow ht.le hc_pos.le, ← Real.rpow_mul (by positivity),
    inv_mul_cancel₀ hβ0.ne', Real.rpow_one]
  congr 1; ring

private lemma integrableOn_rpow_mul_exp_neg_mul_Ioi_local {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    IntegrableOn (fun t : ℝ ↦ t ^ (a - 1) * Real.exp (-(r * t))) (Ioi 0) := by
  have h0 : IntegrableOn (fun w : ℝ ↦ w ^ (a - 1) * Real.exp (-w)) (Ioi 0) := by
    simpa [Real.rpow_one] using
      integrableOn_rpow_mul_exp_neg_rpow (p := 1) (s := a - 1) (by linarith) one_pos
  have hind : Integrable (fun t : ℝ ↦ (Ioi (0 : ℝ)).indicator
      (fun w : ℝ ↦ w ^ (a - 1) * Real.exp (-w)) (t * r)) volume :=
    ((integrable_indicator_iff measurableSet_Ioi).mpr h0).comp_mul_right' hr.ne'
  have h1 : IntegrableOn (fun t : ℝ ↦ (t * r) ^ (a - 1) * Real.exp (-(t * r))) (Ioi 0) := by
    rw [← integrable_indicator_iff measurableSet_Ioi]
    refine hind.congr (ae_of_all _ fun t ↦ ?_)
    by_cases ht : 0 < t
    · simp [ht, mul_pos ht hr]
    · have htr : ¬ 0 < t * r := fun h ↦ ht ((mul_pos_iff_of_pos_right hr).mp h)
      simp [ht, htr]
  refine IntegrableOn.congr_fun (h1.const_mul (r ^ (a - 1))⁻¹) (fun t ht ↦ ?_) measurableSet_Ioi
  rw [Real.mul_rpow ht.le hr.le]
  have hra : r ^ (a - 1) ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
  have hcomm : -(r * t) = -(t * r) := by ring
  rw [hcomm]; field_simp [hra]

private lemma ray_rotation_exp_integral {β x : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hx : 0 < x) :
    let θ := min (Real.pi / 4) (Real.pi * (1 - β) / (4 * β))
    (∫ t in Ioi (0 : ℝ),
      Complex.exp (-((t : ℂ) * (x : ℂ) * Complex.I) -
        ((t : ℂ) ^ (β : ℂ)) * Complex.exp (-((Real.pi * β / 2 : ℝ) : ℂ) * Complex.I))) =
    ∫ r in Ioi (0 : ℝ),
      Complex.exp (-((r : ℂ) * Complex.exp (-((θ : ℂ)) * Complex.I) * (x : ℂ) * Complex.I) -
        Complex.exp ((β : ℂ) * ((Real.log r : ℂ) - (θ : ℂ) * Complex.I) -
          ((Real.pi * β / 2 : ℝ) : ℂ) * Complex.I)) *
      Complex.exp (-((θ : ℂ)) * Complex.I) := by
  intro θ
  have hθ_pos : 0 < θ := lt_min (by positivity) (by positivity)
  have hθ_le1 : θ ≤ Real.pi / 4 := min_le_left _ _
  have hθ_le2 : θ ≤ Real.pi * (1 - β) / (4 * β) := min_le_right _ _
  have hβ_ang : ∀ ang ∈ Icc (0 : ℝ) θ,
      β * (ang + Real.pi / 2) ∈ Icc (0 : ℝ) (Real.pi / 2 - Real.pi * (1 - β) / 4) := by
    intro ang hang
    refine ⟨mul_nonneg hβ0.le (by linarith [hang.1, Real.pi_pos]), ?_⟩
    have hle : ang ≤ Real.pi * (1 - β) / (4 * β) := le_trans hang.2 hθ_le2
    have hmul : β * ang ≤ Real.pi * (1 - β) / 4 := by
      have := (le_div_iff₀' (by positivity : 0 < 4 * β)).mp hle
      linarith
    nlinarith [Real.pi_pos]
  set c0 : ℝ := Real.cos (Real.pi / 2 - Real.pi * (1 - β) / 4)
  have hc0_pos : 0 < c0 := Real.cos_pos_of_mem_Ioo
    ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have hcos_ge : ∀ ang ∈ Icc (0 : ℝ) θ, c0 ≤ Real.cos (β * (ang + Real.pi / 2)) := by
    intro ang hang
    have hmem := hβ_ang ang hang
    exact Real.cos_le_cos_of_nonneg_of_le_pi hmem.1
      (by nlinarith [Real.pi_pos, hmem.2]) hmem.2
  let H : ℂ → ℂ := fun w ↦
    Complex.exp (-(Complex.exp w * (x : ℂ) * Complex.I) -
      Complex.exp ((β : ℂ) * w - ((Real.pi * β / 2 : ℝ) : ℂ) * Complex.I) + w)
  have hH_diff : Differentiable ℂ H := by
    intro w; fun_prop
  have hH_norm : ∀ u : ℝ, ∀ ang ∈ Icc (0 : ℝ) θ,
      ‖H ((u : ℂ) - (ang : ℂ) * Complex.I)‖ ≤
        Real.exp u * Real.exp (-c0 * (Real.exp u) ^ β) := by
    intro u ang hang
    dsimp [H]
    rw [Complex.norm_exp]
    have hre_w : (((u : ℂ) - (ang : ℂ) * Complex.I)).re = u := by simp
    have him_w : (((u : ℂ) - (ang : ℂ) * Complex.I)).im = -ang := by simp
    have hre1 : (-(Complex.exp ((u : ℂ) - (ang : ℂ) * Complex.I) * (x : ℂ) * Complex.I)).re =
        -Real.exp u * x * Real.sin ang := by
      simp [Complex.exp_re, Complex.exp_im, hre_w, him_w]
      ring
    have hre2 : (-Complex.exp ((β : ℂ) * ((u : ℂ) - (ang : ℂ) * Complex.I) -
        ((Real.pi * β / 2 : ℝ) : ℂ) * Complex.I)).re =
        -Real.exp (β * u) * Real.cos (β * (ang + Real.pi / 2)) := by
      have hz_re : ((β : ℂ) * ((u : ℂ) - (ang : ℂ) * Complex.I) -
          ((Real.pi * β / 2 : ℝ) : ℂ) * Complex.I).re = β * u := by simp
      have hz_im : ((β : ℂ) * ((u : ℂ) - (ang : ℂ) * Complex.I) -
          ((Real.pi * β / 2 : ℝ) : ℂ) * Complex.I).im = -(β * (ang + Real.pi / 2)) := by
        simp; ring
      rw [Complex.neg_re, Complex.exp_re, hz_re, hz_im, Real.cos_neg]
      ring
    have hsin_nn : 0 ≤ Real.sin ang :=
      Real.sin_nonneg_of_mem_Icc
        ⟨hang.1, le_trans hang.2 (le_trans hθ_le1 (by linarith [Real.pi_pos]))⟩
    have hre1_le : -Real.exp u * x * Real.sin ang ≤ 0 := by
      have hpos1 : 0 ≤ Real.exp u * x * Real.sin ang := by positivity
      linarith
    have hre2_le : -Real.exp (β * u) * Real.cos (β * (ang + Real.pi / 2)) ≤
        -c0 * (Real.exp u) ^ β := by
      rw [← Real.exp_mul, mul_comm u β]
      have := mul_le_mul_of_nonneg_left (hcos_ge ang hang) (Real.exp_pos (β * u)).le
      linarith
    rw [Complex.add_re, sub_eq_add_neg, Complex.add_re, hre1, hre2, hre_w, Real.exp_add]
    have hexp_le : Real.exp (-Real.exp u * x * Real.sin ang +
        -Real.exp (β * u) * Real.cos (β * (ang + Real.pi / 2))) ≤
        Real.exp (-c0 * (Real.exp u) ^ β) :=
      Real.exp_le_exp.mpr (by linarith)
    calc Real.exp (-Real.exp u * x * Real.sin ang +
          -Real.exp (β * u) * Real.cos (β * (ang + Real.pi / 2))) * Real.exp u
        ≤ Real.exp (-c0 * (Real.exp u) ^ β) * Real.exp u := by gcongr
      _ = Real.exp u * Real.exp (-c0 * (Real.exp u) ^ β) := mul_comm _ _
  have hrect : ∀ a b : ℝ,
      (∫ u in a..b, H ((u : ℂ) - (θ : ℂ) * Complex.I)) - (∫ u in a..b, H u) +
      Complex.I * ((∫ y in (-θ)..(0 : ℝ), H ((b : ℂ) + (y : ℂ) * Complex.I)) -
        (∫ y in (-θ)..(0 : ℝ), H ((a : ℂ) + (y : ℂ) * Complex.I))) = 0 := by
    intro a b
    have h0 := Complex.integral_boundary_rect_eq_zero_of_differentiableOn H
      ((a : ℂ) + ((-θ : ℝ) : ℂ) * Complex.I) ((b : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)
      (hH_diff.differentiableOn)
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
      Complex.mul_im, zero_add, zero_mul, Complex.ofReal_zero, smul_eq_mul] at h0
    have h_eq : (∫ u in a..b, H ((u : ℂ) - (θ : ℂ) * Complex.I)) =
        ∫ u in a..b, H ((u : ℂ) + ((-θ : ℝ) : ℂ) * Complex.I) := by
      congr 1; funext u; congr 1; push_cast; ring
    rw [h_eq]
    linear_combination h0
  have hlim_left : Tendsto (fun a : ℝ ↦
      ∫ y in (-θ)..(0 : ℝ), H ((a : ℂ) + (y : ℂ) * Complex.I)) atBot (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h0 : Tendsto (fun a : ℝ ↦ Real.exp a * θ) atBot (𝓝 0) := by
      simpa using Real.tendsto_exp_atBot.mul_const θ
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun a ↦ ?_) h0
    have hbnd : ∀ y ∈ uIoc (-θ) 0, ‖H ((a : ℂ) + (y : ℂ) * Complex.I)‖ ≤ Real.exp a := by
      intro y hy
      rw [uIoc_of_le (by linarith)] at hy
      have hmem : -y ∈ Icc (0 : ℝ) θ := ⟨by linarith [hy.2], by linarith [hy.1]⟩
      have h1 := hH_norm a (-y) hmem
      have heq : (a : ℂ) + (y : ℂ) * Complex.I = (a : ℂ) - ((-y : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [heq]
      refine le_trans h1 ?_
      have hnonneg : 0 ≤ c0 * (Real.exp a) ^ β := by positivity
      exact mul_le_of_le_one_right (Real.exp_pos a).le
        (Real.exp_le_one_iff.mpr (by linarith))
    have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le_const hbnd
    simpa [abs_of_pos hθ_pos] using hnorm_le
  have hlim_right : Tendsto (fun b : ℝ ↦
      ∫ y in (-θ)..(0 : ℝ), H ((b : ℂ) + (y : ℂ) * Complex.I)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h0 : Tendsto (fun b : ℝ ↦
        Real.exp b * Real.exp (-c0 * (Real.exp b) ^ β) * θ) atTop (𝓝 0) := by
      have hcomp := ((tendsto_rpow_mul_exp_neg_mul_atTop hβ0 hc0_pos).comp
        Real.tendsto_exp_atTop).mul_const θ
      simpa [Function.comp_def] using hcomp
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun b ↦ ?_) h0
    have hbnd : ∀ y ∈ uIoc (-θ) 0,
        ‖H ((b : ℂ) + (y : ℂ) * Complex.I)‖ ≤
          Real.exp b * Real.exp (-c0 * (Real.exp b) ^ β) := by
      intro y hy
      rw [uIoc_of_le (by linarith)] at hy
      have hmem : -y ∈ Icc (0 : ℝ) θ := ⟨by linarith [hy.2], by linarith [hy.1]⟩
      have heq : (b : ℂ) + (y : ℂ) * Complex.I = (b : ℂ) - ((-y : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [heq]
      exact hH_norm b (-y) hmem
    have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le_const hbnd
    simpa [abs_of_pos hθ_pos] using hnorm_le
  let fTop : ℝ → ℂ := fun t ↦
    Complex.exp (-((t : ℂ) * (x : ℂ) * Complex.I) -
      ((t : ℂ) ^ (β : ℂ)) * Complex.exp (-((Real.pi * β / 2 : ℝ) : ℂ) * Complex.I))
  let fBot : ℝ → ℂ := fun r ↦
    Complex.exp (-((r : ℂ) * Complex.exp (-((θ : ℂ)) * Complex.I) * (x : ℂ) * Complex.I) -
      Complex.exp ((β : ℂ) * ((Real.log r : ℂ) - (θ : ℂ) * Complex.I) -
        ((Real.pi * β / 2 : ℝ) : ℂ) * Complex.I)) *
    Complex.exp (-((θ : ℂ)) * Complex.I)
  have hfTop_cont : ContinuousOn fTop (Ioi 0) := by
    refine Complex.continuous_exp.comp_continuousOn ?_
    refine ((Complex.continuous_ofReal.continuousOn.mul continuousOn_const).mul
      continuousOn_const).neg.sub ?_
    refine (ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn
      (fun t ht ↦ Complex.ofReal_mem_slitPlane.mpr
        ((Set.mem_Ioi (b := (0 : ℝ))).mp ht))).mul
      continuousOn_const
  have hfBot_cont : ContinuousOn fBot (Ioi 0) := by
    refine (Complex.continuous_exp.comp_continuousOn ?_).mul continuousOn_const
    refine (((Complex.continuous_ofReal.continuousOn.mul continuousOn_const).mul
      continuousOn_const).mul continuousOn_const).neg.sub ?_
    refine Complex.continuous_exp.comp_continuousOn ?_
    refine (continuousOn_const.mul ((Complex.continuous_ofReal.comp_continuousOn
      (Real.continuousOn_log.mono fun r (hr : r ∈ Ioi (0 : ℝ)) ↦
        ((Set.mem_Ioi (b := (0 : ℝ))).mp hr).ne')).sub
      continuousOn_const)).sub continuousOn_const
  have htop_subst : ∀ a b : ℝ, (∫ u in a..b, H u) = ∫ t in (Real.exp a)..(Real.exp b), fTop t := by
    intro a b
    have hsub : Real.exp '' uIcc a b ⊆ Ioi (0 : ℝ) := by
      rintro _ ⟨u, _, rfl⟩
      exact Set.mem_Ioi.mpr (Real.exp_pos u)
    have hcomp := intervalIntegral.integral_deriv_smul_comp' (a := a) (b := b)
      (f := Real.exp) (f' := Real.exp)
      (fun u _ ↦ Real.hasDerivAt_exp u) Real.continuous_exp.continuousOn (hfTop_cont.mono hsub)
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    dsimp [H, fTop]
    have hexp_cpow : (Complex.exp (u : ℂ)) ^ (β : ℂ) = Complex.exp ((β : ℂ) * (u : ℂ)) := by
      rw [← Complex.ofReal_exp, ← Complex.ofReal_cpow (Real.exp_pos u).le β, ← Real.exp_mul,
        mul_comm u β, Complex.ofReal_exp]
      push_cast; ring
    rw [Complex.ofReal_exp, hexp_cpow, Complex.exp_add, mul_comm (Complex.exp ↑u)]
    have hsub_exp : Complex.exp ((β : ℂ) * (u : ℂ) - ((Real.pi * β / 2 : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((β : ℂ) * (u : ℂ)) *
          Complex.exp (-((Real.pi * β / 2 : ℝ) : ℂ) * Complex.I) := by
      rw [sub_eq_add_neg, Complex.exp_add]; congr 2; ring
    rw [hsub_exp, mul_comm]
  have hbot_subst : ∀ a b : ℝ,
      (∫ u in a..b, H ((u : ℂ) - (θ : ℂ) * Complex.I)) =
        ∫ r in (Real.exp a)..(Real.exp b), fBot r := by
    intro a b
    have hsub : Real.exp '' uIcc a b ⊆ Ioi (0 : ℝ) := by
      rintro _ ⟨u, _, rfl⟩
      exact Set.mem_Ioi.mpr (Real.exp_pos u)
    have hcomp := intervalIntegral.integral_deriv_smul_comp' (a := a) (b := b)
      (f := Real.exp) (f' := Real.exp)
      (fun u _ ↦ Real.hasDerivAt_exp u) Real.continuous_exp.continuousOn (hfBot_cont.mono hsub)
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    dsimp [H, fBot]
    rw [Real.log_exp u, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have hexp_shift : Complex.exp ((u : ℂ) - (θ : ℂ) * Complex.I) =
        Complex.exp (u : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I) := by
      rw [sub_eq_add_neg, Complex.exp_add]; congr 2; ring
    rw [hexp_shift]; push_cast; ring
  have hfTop_int : IntegrableOn fTop (Ioi 0) := by
    refine (integrableOn_exp_neg_mul_rpow_Ioi hβ0 hc0_pos).mono'
      (hfTop_cont.aestronglyMeasurable measurableSet_Ioi)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_)
    have ht0 : 0 < t := ht
    have h1 := hH_norm (Real.log t) 0 ⟨le_rfl, hθ_pos.le⟩
    have heq : fTop t = H (Real.log t) * (t : ℂ)⁻¹ := by
      have ht0c : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
      dsimp [fTop, H]
      symm
      rw [Complex.exp_add, Complex.ofReal_log ht0.le, Complex.exp_log ht0c,
        mul_assoc, mul_inv_cancel₀ ht0c, mul_one,
        Complex.cpow_def_of_ne_zero ht0c, ← Complex.exp_add]
      congr 3; ring
    rw [heq, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ht0.le]
    simp only [Complex.ofReal_zero, zero_mul, sub_zero] at h1
    rw [Real.exp_log ht0] at h1
    calc ‖H (Real.log t)‖ * t⁻¹
        ≤ (t * Real.exp (-c0 * t ^ β)) * t⁻¹ := by gcongr
      _ = Real.exp (-c0 * t ^ β) := by field_simp [ht0.ne']
  have hfBot_int : IntegrableOn fBot (Ioi 0) := by
    refine (integrableOn_exp_neg_mul_rpow_Ioi hβ0 hc0_pos).mono'
      (hfBot_cont.aestronglyMeasurable measurableSet_Ioi)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦ ?_)
    have hr0 : 0 < r := hr
    have h1 := hH_norm (Real.log r) θ ⟨hθ_pos.le, le_rfl⟩
    have heq : fBot r = H ((Real.log r : ℂ) - (θ : ℂ) * Complex.I) * (r : ℂ)⁻¹ := by
      have hr0c : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
      have heq0 : Complex.exp ((Real.log r : ℂ) - (θ : ℂ) * Complex.I) =
          (r : ℂ) * Complex.exp (-((θ : ℂ)) * Complex.I) := by
        rw [Complex.exp_sub, Complex.ofReal_log hr0.le, Complex.exp_log hr0c,
          div_eq_mul_inv, ← Complex.exp_neg, ← neg_mul]
      have heq1 : Complex.exp ((Real.log r : ℂ) - (θ : ℂ) * Complex.I) * (r : ℂ)⁻¹ =
          Complex.exp (-((θ : ℂ)) * Complex.I) := by
        rw [heq0, mul_right_comm, mul_inv_cancel₀ hr0c, one_mul]
      dsimp [fBot, H]
      symm
      rw [Complex.exp_add, mul_assoc, heq1, heq0]
    rw [heq, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    rw [Real.exp_log hr0] at h1
    calc ‖H ((Real.log r : ℂ) - (θ : ℂ) * Complex.I)‖ * r⁻¹
        ≤ (r * Real.exp (-c0 * r ^ β)) * r⁻¹ := by gcongr
      _ = Real.exp (-c0 * r ^ β) := by field_simp [hr0.ne']
  have ht_exp_lim : ∀ f : ℝ → ℂ, IntegrableOn f (Ioi 0) →
      Tendsto (fun n : ℕ ↦ ∫ t in (Real.exp (-(n : ℝ)))..(Real.exp (n : ℝ)), f t)
        atTop (𝓝 (∫ t in Ioi (0 : ℝ), f t)) := by
    intro f hf
    have h1 : Tendsto (fun n : ℕ ↦ ∫ t in (Real.exp (-(n : ℝ)))..1, f t)
        atTop (𝓝 (∫ t in Ioc (0 : ℝ) 1, f t)) := by
      have hdom : Tendsto (fun n : ℕ ↦
          ∫ t in Ioc (0 : ℝ) 1, (Ioc (Real.exp (-(n : ℝ))) 1).indicator f t)
          atTop (𝓝 (∫ t in Ioc (0 : ℝ) 1, f t)) := by
        refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖f t‖)
          (Filter.Eventually.of_forall fun n ↦
            ((hf.mono_set Ioc_subset_Ioi_self).aestronglyMeasurable.indicator measurableSet_Ioc))
          (Filter.Eventually.of_forall fun n ↦
            ae_of_all _ fun t ↦ norm_indicator_le_norm_self f t)
          (hf.mono_set Ioc_subset_Ioi_self).norm ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        have h_ev : ∀ᶠ n : ℕ in atTop, Real.exp (-(n : ℝ)) < t :=
          ((Real.tendsto_exp_atBot.comp
            (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)).eventually
              (gt_mem_nhds ht.1))
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [h_ev] with n hn
        rw [Set.indicator_of_mem (⟨hn, ht.2⟩ : t ∈ Ioc (Real.exp (-(n : ℝ))) 1)]
      refine hdom.congr fun n ↦ ?_
      have hexp_le1 : Real.exp (-(n : ℝ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
      rw [intervalIntegral.integral_of_le hexp_le1,
        MeasureTheory.setIntegral_indicator measurableSet_Ioc,
        Set.inter_eq_right.mpr (Ioc_subset_Ioc_left (Real.exp_pos _).le)]
    have h2 : Tendsto (fun n : ℕ ↦ ∫ t in (1 : ℝ)..(Real.exp (n : ℝ)), f t)
        atTop (𝓝 (∫ t in Ioi (1 : ℝ), f t)) :=
      intervalIntegral_tendsto_integral_Ioi 1 (hf.mono_set (Ioi_subset_Ioi zero_le_one))
        (Real.tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop)
    have hsplit : (∫ t in Ioi (0 : ℝ), f t) =
        (∫ t in Ioc (0 : ℝ) 1, f t) + ∫ t in Ioi (1 : ℝ), f t := by
      rw [← Ioc_union_Ioi_eq_Ioi zero_le_one,
        setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
          (hf.mono_set Ioc_subset_Ioi_self) (hf.mono_set (Ioi_subset_Ioi zero_le_one))]
    rw [hsplit]
    refine (h1.add h2).congr fun n ↦ ?_
    have hexp_le1 : Real.exp (-(n : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hexp_ge1 : 1 ≤ Real.exp (n : ℝ) := Real.one_le_exp (Nat.cast_nonneg n)
    have hs1 : Icc (Real.exp (-(n : ℝ))) 1 ⊆ Ioi (0 : ℝ) :=
      fun _ hz ↦ lt_of_lt_of_le (Real.exp_pos _) hz.1
    have hs2 : Icc (1 : ℝ) (Real.exp (n : ℝ)) ⊆ Ioi (0 : ℝ) :=
      fun _ hz ↦ lt_of_lt_of_le zero_lt_one hz.1
    have hu1 : IntegrableOn f (uIcc (Real.exp (-(n : ℝ))) 1) := by
      rw [Set.uIcc_of_le hexp_le1]; exact hf.mono_set hs1
    have hu2 : IntegrableOn f (uIcc 1 (Real.exp (n : ℝ))) := by
      rw [Set.uIcc_of_le hexp_ge1]; exact hf.mono_set hs2
    exact intervalIntegral.integral_add_adjacent_intervals
      hu1.intervalIntegrable hu2.intervalIntegrable
  have ht_top := ht_exp_lim fTop hfTop_int
  have ht_bot := ht_exp_lim fBot hfBot_int
  have hlim_zero : Tendsto (fun n : ℕ ↦
      (∫ r in (Real.exp (-(n : ℝ)))..(Real.exp (n : ℝ)), fBot r) -
      (∫ t in (Real.exp (-(n : ℝ)))..(Real.exp (n : ℝ)), fTop t)) atTop (𝓝 0) := by
    have hL := hlim_left.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
    have hR := hlim_right.comp tendsto_natCast_atTop_atTop
    dsimp only [Function.comp_def] at hL hR
    have hcomb : Tendsto (fun n : ℕ ↦
        -(Complex.I * ((∫ y in (-θ)..(0 : ℝ), H ((n : ℂ) + (y : ℂ) * Complex.I)) -
          (∫ y in (-θ)..(0 : ℝ), H (((-(n : ℝ) : ℝ) : ℂ) + (y : ℂ) * Complex.I)))))
        atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul (hR.sub hL)).neg
    refine hcomb.congr fun n ↦ ?_
    have hr := hrect (-(n : ℝ)) (n : ℝ)
    rw [htop_subst, hbot_subst] at hr
    linear_combination -hr
  have hdiff_lim := ht_bot.sub ht_top
  exact (sub_eq_zero.mp (tendsto_nhds_unique hdiff_lim hlim_zero)).symm

private lemma ray_rotation_monomial_exp_integral {a x ang : ℝ} (ha : 0 < a) (hx : 0 < x)
    (hang0 : 0 < ang) (hangpi : ang < Real.pi / 2) :
    (∫ r in Ioi (0 : ℝ),
      Complex.exp (-((x : ℂ) * Complex.exp ((ang : ℂ) * Complex.I) * (r : ℂ)) +
        ((a : ℂ) - 1) * (Real.log r : ℂ))) =
    Complex.exp (-((ang * a : ℝ) : ℂ) * Complex.I) *
      (((Real.Gamma a / x ^ a : ℝ) : ℂ)) := by
  set c0 : ℝ := Real.cos ang
  have hc0_pos : 0 < c0 := Real.cos_pos_of_mem_Ioo ⟨by linarith, hangpi⟩
  have hcos_ge : ∀ y ∈ Icc (0 : ℝ) ang, c0 ≤ Real.cos y := fun _ hy ↦
    Real.cos_le_cos_of_nonneg_of_le_pi hy.1
      (by linarith [Real.pi_pos, hangpi]) hy.2
  let H : ℂ → ℂ := fun w ↦ Complex.exp (-((x : ℂ) * Complex.exp w) + (a : ℂ) * w)
  have hH_diff : Differentiable ℂ H := fun w ↦ by fun_prop
  have hH_norm : ∀ u : ℝ, ∀ y ∈ Icc (0 : ℝ) ang,
      ‖H ((u : ℂ) + (y : ℂ) * Complex.I)‖ ≤ (Real.exp u) ^ a * Real.exp (-x * c0 * Real.exp u) := by
    intro u y hy
    dsimp [H]
    rw [Complex.norm_exp, Complex.add_re, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.exp_re, Complex.exp_im]
    have hre_w : (((u : ℂ) + (y : ℂ) * Complex.I)).re = u := by simp
    have him_w : (((u : ℂ) + (y : ℂ) * Complex.I)).im = y := by simp
    have hre_a : ((a : ℂ) * ((u : ℂ) + (y : ℂ) * Complex.I)).re = a * u := by simp
    rw [hre_w, him_w, hre_a, Real.rpow_def_of_pos (Real.exp_pos u), Real.log_exp,
      mul_comm u a, Real.exp_add]
    have hcos := hcos_ge y hy
    have hexp_le : Real.exp (-(x * (Real.exp u * Real.cos y) - 0 * (Real.exp u * Real.sin y))) ≤
        Real.exp (-x * c0 * Real.exp u) := by
      refine Real.exp_le_exp.mpr ?_
      have := mul_le_mul_of_nonneg_left hcos (mul_nonneg hx.le (Real.exp_pos u).le)
      linarith
    calc Real.exp (-(x * (Real.exp u * Real.cos y) - 0 * (Real.exp u * Real.sin y))) *
          Real.exp (a * u)
        ≤ Real.exp (-x * c0 * Real.exp u) * Real.exp (a * u) := by gcongr
      _ = Real.exp (a * u) * Real.exp (-x * c0 * Real.exp u) := mul_comm _ _
  have hrect : ∀ l r : ℝ,
      (∫ u in l..r, H u) - (∫ u in l..r, H ((u : ℂ) + (ang : ℂ) * Complex.I)) +
      Complex.I * ((∫ y in (0 : ℝ)..ang, H ((r : ℂ) + (y : ℂ) * Complex.I)) -
        (∫ y in (0 : ℝ)..ang, H ((l : ℂ) + (y : ℂ) * Complex.I))) = 0 := by
    intro l r
    have h0 := Complex.integral_boundary_rect_eq_zero_of_differentiableOn H
      ((l : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) ((r : ℂ) + ((ang : ℝ) : ℂ) * Complex.I)
      hH_diff.differentiableOn
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, zero_mul,
      Complex.add_im, Complex.mul_im, zero_add, Complex.ofReal_zero, smul_eq_mul] at h0
    linear_combination h0
  have hlim_left : Tendsto (fun l : ℝ ↦
      ∫ y in (0 : ℝ)..ang, H ((l : ℂ) + (y : ℂ) * Complex.I)) atBot (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h0 : Tendsto (fun l : ℝ ↦ (Real.exp l) ^ a * ang) atBot (𝓝 0) := by
      have h1 : Tendsto (fun u : ℝ ↦ u ^ a) (𝓝[>] 0) (𝓝 0) := by
        simpa [Real.zero_rpow ha.ne'] using
          (Real.continuousAt_rpow_const 0 a (Or.inr ha.le)).tendsto.mono_left nhdsWithin_le_nhds
      have h2 : Tendsto Real.exp atBot (𝓝[>] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ Real.tendsto_exp_atBot
          (Filter.Eventually.of_forall fun l ↦ Set.mem_Ioi.mpr (Real.exp_pos l))
      simpa using (h1.comp h2).mul_const ang
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun l ↦ ?_) h0
    have hbnd : ∀ y ∈ uIoc 0 ang, ‖H ((l : ℂ) + (y : ℂ) * Complex.I)‖ ≤ (Real.exp l) ^ a := by
      intro y hy
      rw [uIoc_of_le hang0.le] at hy
      refine le_trans (hH_norm l y ⟨hy.1.le, hy.2⟩) ?_
      have hnonneg : 0 ≤ x * c0 * Real.exp l := by positivity
      exact mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.mpr (by linarith))
    have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le_const hbnd
    simpa [abs_of_pos hang0] using hnorm_le
  have hlim_right : Tendsto (fun r : ℝ ↦
      ∫ y in (0 : ℝ)..ang, H ((r : ℂ) + (y : ℂ) * Complex.I)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h0 : Tendsto (fun r : ℝ ↦
        (Real.exp r) ^ a * Real.exp (-(x * c0) * Real.exp r) * ang) atTop (𝓝 0) := by
      have h1 := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero a (x * c0) (by positivity)).comp
        Real.tendsto_exp_atTop).mul_const ang
      simpa [Function.comp_def] using h1
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun r ↦ ?_) h0
    have hbnd : ∀ y ∈ uIoc 0 ang,
        ‖H ((r : ℂ) + (y : ℂ) * Complex.I)‖ ≤
          (Real.exp r) ^ a * Real.exp (-x * c0 * Real.exp r) := by
      intro y hy
      rw [uIoc_of_le hang0.le] at hy
      exact hH_norm r y ⟨hy.1.le, hy.2⟩
    have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le_const hbnd
    simpa [abs_of_pos hang0, neg_mul] using hnorm_le
  let gTop : ℝ → ℂ := fun t ↦
    Complex.exp (-((x : ℂ) * Complex.exp ((ang : ℂ) * Complex.I) * (t : ℂ)) +
      ((a : ℂ) - 1) * (Real.log t : ℂ))
  let gBot : ℝ → ℂ := fun t ↦ (((t ^ (a - 1) * Real.exp (-(x * t)) : ℝ)) : ℂ)
  have hgTop_cont : ContinuousOn gTop (Ioi 0) := by
    refine Complex.continuous_exp.comp_continuousOn ?_
    refine ((continuousOn_const.mul Complex.continuous_ofReal.continuousOn).neg).add ?_
    exact continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
      (Real.continuousOn_log.mono fun t (ht : t ∈ Ioi (0 : ℝ)) ↦
        ((Set.mem_Ioi (b := (0 : ℝ))).mp ht).ne'))
  have hgBot_cont : ContinuousOn gBot (Ioi 0) := by
    refine Complex.continuous_ofReal.comp_continuousOn ?_
    refine (ContinuousOn.rpow_const continuousOn_id (fun t ht ↦ Or.inl (ne_of_gt ht))).mul ?_
    exact Real.continuous_exp.comp_continuousOn (continuousOn_const.mul continuousOn_id).neg
  have htop_subst : ∀ l r : ℝ,
      (∫ u in l..r, H ((u : ℂ) + (ang : ℂ) * Complex.I)) =
        Complex.exp (((ang * a : ℝ) : ℂ) * Complex.I) *
          ∫ t in (Real.exp l)..(Real.exp r), gTop t := by
    intro l r
    have hsub : Real.exp '' uIcc l r ⊆ Ioi (0 : ℝ) := by
      rintro _ ⟨u, _, rfl⟩
      exact Set.mem_Ioi.mpr (Real.exp_pos u)
    rw [← intervalIntegral.integral_const_mul]
    have hcomp := intervalIntegral.integral_deriv_smul_comp' (a := l) (b := r)
      (f := Real.exp) (f' := Real.exp)
      (g := fun t ↦ Complex.exp (((ang * a : ℝ) : ℂ) * Complex.I) * gTop t)
      (fun u _ ↦ Real.hasDerivAt_exp u) Real.continuous_exp.continuousOn
      (continuousOn_const.mul (hgTop_cont.mono hsub))
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    dsimp [H, gTop]
    rw [Real.log_exp u, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; rw [Complex.exp_add]; push_cast; ring
  have hbot_subst : ∀ l r : ℝ, (∫ u in l..r, H u) = ∫ t in (Real.exp l)..(Real.exp r), gBot t := by
    intro l r
    have hsub : Real.exp '' uIcc l r ⊆ Ioi (0 : ℝ) := by
      rintro _ ⟨u, _, rfl⟩
      exact Set.mem_Ioi.mpr (Real.exp_pos u)
    have hcomp := intervalIntegral.integral_deriv_smul_comp' (a := l) (b := r)
      (f := Real.exp) (f' := Real.exp)
      (fun u _ ↦ Real.hasDerivAt_exp u) Real.continuous_exp.continuousOn
      (hgBot_cont.mono hsub)
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    dsimp [H, gBot]
    rw [Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_exp,
      Complex.ofReal_cpow (Real.exp_pos u).le, Complex.cpow_def_of_ne_zero
        (Complex.ofReal_ne_zero.mpr (Real.exp_pos u).ne'),
      ← Complex.ofReal_log (Real.exp_pos u).le,
      Real.log_exp u, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hgBot_int : IntegrableOn gBot (Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_mul_Ioi_local ha hx).ofReal (𝕜 := ℂ)
  have hgTop_int : IntegrableOn gTop (Ioi 0) := by
    have hdom := integrableOn_rpow_mul_exp_neg_mul_Ioi_local ha (show 0 < x * c0 by positivity)
    refine hdom.mono' (hgTop_cont.aestronglyMeasurable measurableSet_Ioi)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_)
    have ht0 : 0 < t := ht
    dsimp [gTop]
    rw [Complex.norm_exp, Complex.add_re, Complex.neg_re, Complex.mul_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.exp_mul_I,
      ← Complex.ofReal_cos ang, ← Complex.ofReal_sin ang]
    have hre_a : (((a : ℂ) - 1) * (Real.log t : ℂ)).re = (a - 1) * Real.log t := by simp
    rw [hre_a, Real.exp_add, show (a - 1) * Real.log t = Real.log t * (a - 1) by ring,
      ← Real.rpow_def_of_pos ht0, mul_comm]
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
      sub_self, add_zero, sub_zero, zero_mul]
    exact le_rfl
  have ht_exp_lim : ∀ f : ℝ → ℂ, IntegrableOn f (Ioi 0) →
      Tendsto (fun n : ℕ ↦ ∫ t in (Real.exp (-(n : ℝ)))..(Real.exp (n : ℝ)), f t)
        atTop (𝓝 (∫ t in Ioi (0 : ℝ), f t)) := by
    intro f hf
    have h1 : Tendsto (fun n : ℕ ↦ ∫ t in (Real.exp (-(n : ℝ)))..1, f t)
        atTop (𝓝 (∫ t in Ioc (0 : ℝ) 1, f t)) := by
      have hdom : Tendsto (fun n : ℕ ↦
          ∫ t in Ioc (0 : ℝ) 1, (Ioc (Real.exp (-(n : ℝ))) 1).indicator f t)
          atTop (𝓝 (∫ t in Ioc (0 : ℝ) 1, f t)) := by
        refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖f t‖)
          (Filter.Eventually.of_forall fun n ↦
            ((hf.mono_set Ioc_subset_Ioi_self).aestronglyMeasurable.indicator measurableSet_Ioc))
          (Filter.Eventually.of_forall fun n ↦
            ae_of_all _ fun t ↦ norm_indicator_le_norm_self f t)
          (hf.mono_set Ioc_subset_Ioi_self).norm ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        have h_ev : ∀ᶠ n : ℕ in atTop, Real.exp (-(n : ℝ)) < t :=
          ((Real.tendsto_exp_atBot.comp
            (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)).eventually
              (gt_mem_nhds ht.1))
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [h_ev] with n hn
        rw [Set.indicator_of_mem (⟨hn, ht.2⟩ : t ∈ Ioc (Real.exp (-(n : ℝ))) 1)]
      refine hdom.congr fun n ↦ ?_
      have hexp_le1 : Real.exp (-(n : ℝ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
      rw [intervalIntegral.integral_of_le hexp_le1,
        MeasureTheory.setIntegral_indicator measurableSet_Ioc,
        Set.inter_eq_right.mpr (Ioc_subset_Ioc_left (Real.exp_pos _).le)]
    have h2 : Tendsto (fun n : ℕ ↦ ∫ t in (1 : ℝ)..(Real.exp (n : ℝ)), f t)
        atTop (𝓝 (∫ t in Ioi (1 : ℝ), f t)) :=
      intervalIntegral_tendsto_integral_Ioi 1 (hf.mono_set (Ioi_subset_Ioi zero_le_one))
        (Real.tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop)
    have hsplit : (∫ t in Ioi (0 : ℝ), f t) =
        (∫ t in Ioc (0 : ℝ) 1, f t) + ∫ t in Ioi (1 : ℝ), f t := by
      rw [← Ioc_union_Ioi_eq_Ioi zero_le_one,
        setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
          (hf.mono_set Ioc_subset_Ioi_self) (hf.mono_set (Ioi_subset_Ioi zero_le_one))]
    rw [hsplit]
    refine (h1.add h2).congr fun n ↦ ?_
    have hexp_le1 : Real.exp (-(n : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hexp_ge1 : 1 ≤ Real.exp (n : ℝ) := Real.one_le_exp (Nat.cast_nonneg n)
    have hs1 : Icc (Real.exp (-(n : ℝ))) 1 ⊆ Ioi (0 : ℝ) :=
      fun _ hz ↦ lt_of_lt_of_le (Real.exp_pos _) hz.1
    have hs2 : Icc (1 : ℝ) (Real.exp (n : ℝ)) ⊆ Ioi (0 : ℝ) :=
      fun _ hz ↦ lt_of_lt_of_le zero_lt_one hz.1
    have hu1 : IntegrableOn f (uIcc (Real.exp (-(n : ℝ))) 1) := by
      rw [Set.uIcc_of_le hexp_le1]; exact hf.mono_set hs1
    have hu2 : IntegrableOn f (uIcc 1 (Real.exp (n : ℝ))) := by
      rw [Set.uIcc_of_le hexp_ge1]; exact hf.mono_set hs2
    exact intervalIntegral.integral_add_adjacent_intervals
      hu1.intervalIntegrable hu2.intervalIntegrable
  have ht_bot := ht_exp_lim gBot hgBot_int
  have ht_top :=
    (ht_exp_lim gTop hgTop_int).const_mul (Complex.exp (((ang * a : ℝ) : ℂ) * Complex.I))
  have hlim_zero : Tendsto (fun n : ℕ ↦
      (∫ t in (Real.exp (-(n : ℝ)))..(Real.exp (n : ℝ)), gBot t) -
      Complex.exp (((ang * a : ℝ) : ℂ) * Complex.I) *
        (∫ t in (Real.exp (-(n : ℝ)))..(Real.exp (n : ℝ)), gTop t)) atTop (𝓝 0) := by
    have hL := hlim_left.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
    have hR := hlim_right.comp tendsto_natCast_atTop_atTop
    dsimp only [Function.comp_def] at hL hR
    have hcomb : Tendsto (fun n : ℕ ↦
        -(Complex.I * ((∫ y in (0 : ℝ)..ang, H ((n : ℂ) + (y : ℂ) * Complex.I)) -
          (∫ y in (0 : ℝ)..ang, H (((-(n : ℝ) : ℝ) : ℂ) + (y : ℂ) * Complex.I)))))
        atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul (hR.sub hL)).neg
    refine hcomb.congr fun n ↦ ?_
    have hr := hrect (-(n : ℝ)) (n : ℝ)
    rw [htop_subst, hbot_subst] at hr
    linear_combination -hr
  have hdiff_lim := ht_bot.sub ht_top
  have heq_int := sub_eq_zero.mp (tendsto_nhds_unique hdiff_lim hlim_zero)
  have hgBot_val : (∫ t in Ioi (0 : ℝ), gBot t) = ((Real.Gamma a / x ^ a : ℝ) : ℂ) := by
    have hcomm := Complex.ofRealCLM.integral_comp_comm
      (integrableOn_rpow_mul_exp_neg_mul_Ioi_local ha hx)
    change ∫ t in Ioi (0 : ℝ), Complex.ofRealCLM (t ^ (a - 1) * Real.exp (-(x * t))) = _
    rw [hcomm, Complex.ofRealCLM_apply, Real.integral_rpow_mul_exp_neg_mul_Ioi ha hx, one_div,
      Real.inv_rpow hx.le, div_eq_mul_inv, mul_comm]
  rw [hgBot_val] at heq_int
  calc (∫ r in Ioi (0 : ℝ), gTop r)
      = Complex.exp (-((ang * a : ℝ) : ℂ) * Complex.I) *
          (Complex.exp (((ang * a : ℝ) : ℂ) * Complex.I) * ∫ r in Ioi (0 : ℝ), gTop r) := by
            rw [← mul_assoc, ← Complex.exp_add]
            have : -((ang * a : ℝ) : ℂ) * Complex.I + ((ang * a : ℝ) : ℂ) * Complex.I = 0 := by ring
            rw [this, Complex.exp_zero, one_mul]
    _ = Complex.exp (-((ang * a : ℝ) : ℂ) * Complex.I) * ((Real.Gamma a / x ^ a : ℝ) : ℂ) := by
          rw [← heq_int]

private lemma ray_term_integral_eq {β x θ : ℝ} (hβ0 : 0 < β) (hθ0 : 0 < θ) (hθpi : θ ≤ Real.pi / 4)
    (hx : 0 < x) (j : ℕ) :
    (∫ r in Ioi (0 : ℝ),
      Complex.exp (-((r : ℂ) * Complex.exp (-((θ : ℂ)) * Complex.I) * (x : ℂ) * Complex.I)) *
      (((-Complex.exp (-((Real.pi * β / 2 : ℝ) : ℂ) * Complex.I)) ^ j / (j ! : ℂ)) *
        Complex.exp ((β : ℂ) * (j : ℂ) * ((Real.log r : ℂ) - (θ : ℂ) * Complex.I))) *
      Complex.exp (-((θ : ℂ)) * Complex.I)) =
    ((-1 : ℂ) ^ j / (j ! : ℂ)) *
      Complex.exp (-((Real.pi * β * j + Real.pi / 2 : ℝ) : ℂ) * Complex.I) *
      (((Real.Gamma (β * j + 1) / x ^ (β * j + 1) : ℝ) : ℂ)) := by
  have hrot := ray_rotation_monomial_exp_integral (a := β * (j : ℝ) + 1) (x := x)
    (ang := Real.pi / 2 - θ) (by positivity) hx (by linarith [Real.pi_pos]) (by linarith)
  have hrew : (∫ r in Ioi (0 : ℝ),
      Complex.exp (-((r : ℂ) * Complex.exp (-((θ : ℂ)) * Complex.I) * (x : ℂ) * Complex.I)) *
      (((-Complex.exp (-((Real.pi * β / 2 : ℝ) : ℂ) * Complex.I)) ^ j / (j ! : ℂ)) *
        Complex.exp ((β : ℂ) * (j : ℂ) * ((Real.log r : ℂ) - (θ : ℂ) * Complex.I))) *
      Complex.exp (-((θ : ℂ)) * Complex.I)) =
      ((-Complex.exp (-((Real.pi * β / 2 : ℝ) : ℂ) * Complex.I)) ^ j / (j ! : ℂ)) *
        Complex.exp (-((θ : ℂ)) * Complex.I) *
        Complex.exp (-((β : ℂ) * (j : ℂ) * ((θ : ℂ) * Complex.I))) *
      (∫ r in Ioi (0 : ℝ),
        Complex.exp (-((x : ℂ) * Complex.exp (((Real.pi / 2 - θ : ℝ) : ℂ) * Complex.I) * (r : ℂ)) +
          (((β * (j : ℝ) + 1 : ℝ) : ℂ) - 1) * (Real.log r : ℂ))) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
    have hangle : Complex.exp (-((θ : ℂ)) * Complex.I) * Complex.I =
        Complex.exp (((Real.pi / 2 - θ : ℝ) : ℂ) * Complex.I) := by
      rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
        ← Complex.ofReal_cos (Real.pi / 2 - θ), ← Complex.ofReal_sin (Real.pi / 2 - θ),
        Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
      simp only [Complex.ofReal_sin, Complex.ofReal_cos, neg_mul, add_mul,
        mul_assoc, Complex.I_mul_I]
      ring
    rw [Complex.exp_add, mul_sub, Complex.exp_sub ((β : ℂ) * (j : ℂ) * (Real.log r : ℂ)),
      div_eq_mul_inv (Complex.exp _), ← Complex.exp_neg]
    have harg : -((r : ℂ) * Complex.exp (-((θ : ℂ)) * Complex.I) * (x : ℂ) * Complex.I) =
        -((x : ℂ) * Complex.exp (((Real.pi / 2 - θ : ℝ) : ℂ) * Complex.I) * (r : ℂ)) := by
      rw [← hangle]; ring
    have hpow1 : (((β * (j : ℝ) + 1 : ℝ) : ℂ) - 1) * (Real.log r : ℂ) =
        (β : ℂ) * (j : ℂ) * (Real.log r : ℂ) := by push_cast; ring
    rw [harg, hpow1]; ring
  rw [hrew, hrot]
  have hneg_pow : (-Complex.exp (-((Real.pi * β / 2 : ℝ) : ℂ) * Complex.I)) ^ j =
      (-1 : ℂ) ^ j * Complex.exp (-((Real.pi * β / 2 * j : ℝ) : ℂ) * Complex.I) := by
    rw [neg_eq_neg_one_mul, mul_pow, ← Complex.exp_natCast_mul]
    congr 2; push_cast; ring
  rw [hneg_pow]
  have hexp_comb : Complex.exp (-((Real.pi * β / 2 * j : ℝ) : ℂ) * Complex.I) *
      Complex.exp (-((θ : ℂ)) * Complex.I) *
      Complex.exp (-((β : ℂ) * (j : ℂ) * ((θ : ℂ) * Complex.I))) *
      Complex.exp (-(((Real.pi / 2 - θ) * (β * (j : ℝ) + 1) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (-((Real.pi * β * j + Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  calc (-1 : ℂ) ^ j * Complex.exp (-((Real.pi * β / 2 * j : ℝ) : ℂ) * Complex.I) / (j ! : ℂ) *
        Complex.exp (-((θ : ℂ)) * Complex.I) *
        Complex.exp (-((β : ℂ) * (j : ℂ) * ((θ : ℂ) * Complex.I))) *
        (Complex.exp (-(((Real.pi / 2 - θ) * (β * (j : ℝ) + 1) : ℝ) : ℂ) * Complex.I) *
          (((Real.Gamma (β * (j : ℝ) + 1) / x ^ (β * (j : ℝ) + 1) : ℝ) : ℂ)))
      = ((-1 : ℂ) ^ j / (j ! : ℂ)) *
          (Complex.exp (-((Real.pi * β / 2 * j : ℝ) : ℂ) * Complex.I) *
            Complex.exp (-((θ : ℂ)) * Complex.I) *
            Complex.exp (-((β : ℂ) * (j : ℂ) * ((θ : ℂ) * Complex.I))) *
            Complex.exp (-(((Real.pi / 2 - θ) * (β * (j : ℝ) + 1) : ℝ) : ℂ) * Complex.I)) *
          (((Real.Gamma (β * (j : ℝ) + 1) / x ^ (β * (j : ℝ) + 1) : ℝ) : ℂ)) := by ring
    _ = ((-1 : ℂ) ^ j / (j ! : ℂ)) *
          Complex.exp (-((Real.pi * β * j + Real.pi / 2 : ℝ) : ℂ) * Complex.I) *
          (((Real.Gamma (β * (j : ℝ) + 1) / x ^ (β * (j : ℝ) + 1) : ℝ) : ℂ)) := by
        rw [hexp_comb]

/-- Exact representation of `Real.mWright β z` for $0 < \beta < 1$ and $z > 0$ via the one-sided
stable subordinator density `ProbabilityTheory.stableSubDensity (2 * β) 1`:
$$M_\beta(z) = \frac{1}{\beta z^{1 + 1/\beta}}\,\eta_{2\beta}(1, z^{-1/\beta}).$$ -/
theorem mWright_eq_rpow_mul_stableSubDensity {β z : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hz : 0 < z) :
    mWright β z = (β * z ^ (1 + 1 / β))⁻¹ *
      ProbabilityTheory.stableSubDensity (2 * β) 1 (z ^ (-1 / β)) := by
  set x : ℝ := z ^ (-1 / β)
  have hx : 0 < x := Real.rpow_pos_of_pos hz _
  have hxz : x ^ (-β) = z := by
    dsimp [x]
    rw [← Real.rpow_mul hz.le, show -1 / β * -β = 1 by field_simp [hβ0.ne'], Real.rpow_one]
  have hpref : (β * z ^ (1 + 1 / β))⁻¹ = x ^ (β + 1) / β := by
    rw [← hxz, ← Real.rpow_mul hx.le,
      show -β * (1 + 1 / β) = -(β + 1) by field_simp [hβ0.ne'],
      Real.rpow_neg hx.le, mul_inv, inv_inv, mul_comm]
    ring
  rw [hpref, stableSubDensity_two_mul_eq_re_integral hβ0 hβ1 hx,
    ray_rotation_exp_integral hβ0 hβ1 hx]
  set θ : ℝ := min (Real.pi / 4) (Real.pi * (1 - β) / (4 * β))
  have hθ0 : 0 < θ := lt_min (by positivity) (by positivity)
  have hθpi : θ ≤ Real.pi / 4 := min_le_left _ _
  have hsin_θ : 0 < Real.sin θ :=
    Real.sin_pos_of_mem_Ioo ⟨hθ0, lt_of_le_of_lt hθpi (by linarith [Real.pi_pos])⟩
  let term : ℕ → ℝ → ℂ := fun j r ↦
    Complex.exp (-((r : ℂ) * Complex.exp (-((θ : ℂ)) * Complex.I) * (x : ℂ) * Complex.I)) *
      (((-Complex.exp (-((Real.pi * β / 2 : ℝ) : ℂ) * Complex.I)) ^ j / (j ! : ℂ)) *
        Complex.exp ((β : ℂ) * (j : ℂ) * ((Real.log r : ℂ) - (θ : ℂ) * Complex.I))) *
      Complex.exp (-((θ : ℂ)) * Complex.I)
  have hterm_norm : ∀ j : ℕ, ∀ r : ℝ, 0 < r →
      ‖term j r‖ = ((j ! : ℝ)⁻¹) * (r ^ (β * j) * Real.exp (-(x * Real.sin θ * r))) := by
    intro j r hr
    dsimp [term]
    rw [norm_mul, norm_mul, norm_mul, norm_div, norm_pow, norm_neg, Complex.norm_exp,
      Complex.norm_exp, Complex.norm_exp, Complex.norm_exp, Complex.norm_natCast]
    have hre1 : (-((r : ℂ) * Complex.exp (-((θ : ℂ)) * Complex.I) * (x : ℂ) * Complex.I)).re =
        -(x * Real.sin θ * r) := by
      rw [Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
        ← Complex.ofReal_cos θ, ← Complex.ofReal_sin θ]
      simp [Complex.sin_ofReal_re]; ring
    have hre2 : (-((Real.pi * β / 2 : ℝ) : ℂ) * Complex.I).re = 0 := by simp
    have hre3 : ((β : ℂ) * (j : ℂ) * ((Real.log r : ℂ) - (θ : ℂ) * Complex.I)).re =
        β * j * Real.log r := by simp
    have hre4 : (-((θ : ℂ)) * Complex.I).re = 0 := by simp
    rw [hre1, hre2, hre3, hre4, Real.exp_zero, one_pow, one_div,
      show β * (j : ℝ) * Real.log r = Real.log r * (β * (j : ℝ)) by ring,
      ← Real.rpow_def_of_pos hr]
    ring
  have hterm_int : ∀ j : ℕ, IntegrableOn (term j) (Ioi 0) := by
    intro j
    have hdom : IntegrableOn (fun r : ℝ ↦
        ((j ! : ℝ)⁻¹) * (r ^ ((β * j + 1) - 1) * Real.exp (-(x * Real.sin θ * r)))) (Ioi 0) :=
      (integrableOn_rpow_mul_exp_neg_mul_Ioi_local (by positivity) (by positivity)).const_mul _
    refine hdom.mono' ?_ (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦ ?_)
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      dsimp [term]
      fun_prop (disch := intro r hr; exact ne_of_gt hr)
    · rw [hterm_norm j r hr, add_sub_cancel_right]
  have hterm_sum : Summable fun j : ℕ ↦ ∫ r in Ioi (0 : ℝ), ‖term j r‖ := by
    have hxsin_pos : 0 < x * Real.sin θ := by positivity
    set R0 : ℝ := (x * Real.sin θ) ^ (-β)
    have hR0_pos : 0 < R0 := Real.rpow_pos_of_pos hxsin_pos _
    have hsum_m := (summable_rpow_mul_gamma_div_factorial hβ0 hβ1 hR0_pos.le).mul_left
      ((x * Real.sin θ)⁻¹ * R0 * β)
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
      hsum_m
    have hrew_n : (∫ r in Ioi (0 : ℝ), ‖term (j + 1) r‖) =
        (((j + 1)! : ℝ)⁻¹) *
          ((1 / (x * Real.sin θ)) ^ (β * ((j + 1 : ℕ) : ℝ) + 1) *
            Real.Gamma (β * ((j + 1 : ℕ) : ℝ) + 1)) := by
      have heq : EqOn (fun r : ℝ ↦ ‖term (j + 1) r‖)
          (fun r : ℝ ↦ (((j + 1)! : ℝ)⁻¹) * (r ^ ((β * ((j + 1 : ℕ) : ℝ) + 1) - 1) *
            Real.exp (-(x * Real.sin θ * r)))) (Ioi 0) := by
        intro r hr
        dsimp only
        rw [hterm_norm (j + 1) r hr, add_sub_cancel_right]
      rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul,
        Real.integral_rpow_mul_exp_neg_mul_Ioi (by positivity) (by positivity)]
    rw [hrew_n]
    have hn_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
    have hbn_pos : 0 < β * ((j + 1 : ℕ) : ℝ) := by positivity
    have hG_step : Real.Gamma (β * ((j + 1 : ℕ) : ℝ) + 1) =
        β * ((j + 1 : ℕ) : ℝ) * Real.Gamma (β * ((j + 1 : ℕ) : ℝ)) :=
      Real.Gamma_add_one hbn_pos.ne'
    have hn_fac : (((j + 1)! : ℝ)⁻¹) * ((j + 1 : ℕ) : ℝ) = ((j ! : ℝ)⁻¹) := by
      have hfac : (((j + 1)! : ℝ)) = ((j + 1 : ℕ) : ℝ) * (j ! : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
      rw [hfac]; field_simp [hn_pos.ne']
    have hpow_eq : (1 / (x * Real.sin θ)) ^ (β * ((j + 1 : ℕ) : ℝ) + 1) =
        (x * Real.sin θ)⁻¹ * R0 ^ j * R0 := by
      dsimp [R0]
      rw [one_div, Real.inv_rpow hxsin_pos.le, ← Real.rpow_neg hxsin_pos.le,
        ← Real.rpow_natCast ((x * Real.sin θ) ^ (-β)) j,
        ← Real.rpow_mul hxsin_pos.le, ← Real.rpow_neg_one,
        ← Real.rpow_add hxsin_pos, ← Real.rpow_add hxsin_pos]
      congr 1; push_cast; ring
    have heq_rhs : (((j + 1)! : ℝ)⁻¹) *
        ((1 / (x * Real.sin θ)) ^ (β * ((j + 1 : ℕ) : ℝ) + 1) *
          Real.Gamma (β * ((j + 1 : ℕ) : ℝ) + 1)) =
        (x * Real.sin θ)⁻¹ * R0 * β *
          (R0 ^ j * (Real.Gamma (β * (((j + 1 : ℕ) : ℝ))) / (j ! : ℝ))) := by
      rw [hpow_eq, hG_step]
      have h1 : (((j + 1)! : ℝ)⁻¹) * ((x * Real.sin θ)⁻¹ * R0 ^ j * R0 *
          (β * ((j + 1 : ℕ) : ℝ) * Real.Gamma (β * ((j + 1 : ℕ) : ℝ)))) =
          ((((j + 1)! : ℝ)⁻¹) * ((j + 1 : ℕ) : ℝ)) * (x * Real.sin θ)⁻¹ * R0 * β *
            (R0 ^ j * Real.Gamma (β * ((j + 1 : ℕ) : ℝ))) := by ring
      rw [h1, hn_fac]; ring
    have hcast_j : (((j + 1 : ℕ) : ℝ)) = (j : ℝ) + 1 := by push_cast; ring
    rw [hcast_j] at heq_rhs ⊢
    exact heq_rhs.le
  have hexp_sum : ∀ w : ℂ, Complex.exp w = ∑' j : ℕ, w ^ j / (j ! : ℂ) := by
    intro w
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
    refine tsum_congr fun j ↦ ?_
    rw [smul_eq_mul, div_eq_mul_inv, mul_comm]
  have hpoint : EqOn (fun r : ℝ ↦
      Complex.exp (-((r : ℂ) * Complex.exp (-((θ : ℂ)) * Complex.I) * (x : ℂ) * Complex.I) -
        Complex.exp ((β : ℂ) * ((Real.log r : ℂ) - (θ : ℂ) * Complex.I) -
          ((Real.pi * β / 2 : ℝ) : ℂ) * Complex.I)) *
      Complex.exp (-((θ : ℂ)) * Complex.I))
      (fun r : ℝ ↦ ∑' j : ℕ, term j r) (Ioi 0) := by
    intro r _
    dsimp only
    rw [sub_eq_add_neg, Complex.exp_add, hexp_sum (-Complex.exp _)]
    have hsmul : ∀ j : ℕ,
        Complex.exp (-((r : ℂ) * Complex.exp (-((θ : ℂ)) * Complex.I) * (x : ℂ) * Complex.I)) *
          ((-Complex.exp ((β : ℂ) * ((Real.log r : ℂ) - (θ : ℂ) * Complex.I) -
            ((Real.pi * β / 2 : ℝ) : ℂ) * Complex.I)) ^ j / (j ! : ℂ)) *
          Complex.exp (-((θ : ℂ)) * Complex.I) = term j r := by
      intro j
      have hexp_j : Complex.exp ((β : ℂ) * (j : ℂ) * ((Real.log r : ℂ) - (θ : ℂ) * Complex.I)) =
          (Complex.exp ((β : ℂ) * ((Real.log r : ℂ) - (θ : ℂ) * Complex.I))) ^ j := by
        rw [← Complex.exp_natCast_mul]
        congr 1; ring
      have hbase : -Complex.exp ((β : ℂ) * ((Real.log r : ℂ) - (θ : ℂ) * Complex.I) -
            ((Real.pi * β / 2 : ℝ) : ℂ) * Complex.I) =
          (-Complex.exp (-((Real.pi * β / 2 : ℝ) : ℂ) * Complex.I)) *
            Complex.exp ((β : ℂ) * ((Real.log r : ℂ) - (θ : ℂ) * Complex.I)) := by
        rw [sub_eq_add_neg, Complex.exp_add, mul_comm (Complex.exp _), neg_mul]
        simp only [neg_mul]
      dsimp [term]
      rw [hbase, hexp_j, mul_pow]
      ring
    have hs_exp : Summable fun j : ℕ ↦
        (-Complex.exp ((β : ℂ) * ((Real.log r : ℂ) - (θ : ℂ) * Complex.I) -
          ((Real.pi * β / 2 : ℝ) : ℂ) * Complex.I)) ^ j / (j ! : ℂ) := by
      refine (NormedSpace.expSeries_summable (𝕂 := ℂ)
        (-Complex.exp ((β : ℂ) * ((Real.log r : ℂ) - (θ : ℂ) * Complex.I) -
          ((Real.pi * β / 2 : ℝ) : ℂ) * Complex.I))).congr fun j ↦ ?_
      rw [NormedSpace.expSeries_apply_eq, smul_eq_mul, inv_mul_eq_div]
    rw [← hs_exp.tsum_mul_left, ← (hs_exp.mul_left _).tsum_mul_right]
    exact tsum_congr hsmul
  have htsum_ne_top : (∑' j : ℕ, ∫⁻ r in Ioi (0 : ℝ), ‖term j r‖ₑ) ≠ ⊤ := by
    have hfin : (∑' j : ℕ, ∫⁻ r in Ioi (0 : ℝ), ‖term j r‖ₑ) =
        ENNReal.ofReal (∑' j : ℕ, ∫ r in Ioi (0 : ℝ), ‖term j r‖) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hterm_sum]
      congr 1
      funext j
      exact (ofReal_integral_norm_eq_lintegral_eNorm (hterm_int j)).symm
    rw [hfin]
    exact ENNReal.ofReal_ne_top
  rw [setIntegral_congr_fun measurableSet_Ioi hpoint,
    MeasureTheory.integral_tsum (fun j ↦ (hterm_int j).aestronglyMeasurable) htsum_ne_top]
  have hre_tsum : (∑' j : ℕ, ∫ r in Ioi (0 : ℝ), term j r).re =
      ∑' j : ℕ, (∫ r in Ioi (0 : ℝ), term j r).re := by
    refine Complex.re_tsum ?_
    refine Summable.of_norm ?_
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun j ↦ norm_integral_le_integral_norm _) hterm_sum
  rw [hre_tsum]
  have hterm_re : ∀ j : ℕ,
      (∫ r in Ioi (0 : ℝ), term j r).re =
        -((-1 : ℝ) ^ j / (j ! : ℝ) * Real.Gamma (β * (j : ℝ) + 1) / x ^ (β * (j : ℝ) + 1) *
          Real.sin (Real.pi * β * (j : ℝ))) := by
    intro j
    rw [ray_term_integral_eq hβ0 hθ0 hθpi hx j]
    have hpow_re : ((-1 : ℂ) ^ j / (j ! : ℂ)) = (((-1 : ℝ) ^ j / (j ! : ℝ) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hpow_re, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.add_re, Complex.neg_im, Complex.I_re, Complex.I_im, mul_one,
      Real.cos_add_pi_div_two]
    ring
  simp_rw [hterm_re]
  have hsum_re : Summable fun j : ℕ ↦
      -((-1 : ℝ) ^ j / (j ! : ℝ) * Real.Gamma (β * (j : ℝ) + 1) / x ^ (β * (j : ℝ) + 1) *
        Real.sin (Real.pi * β * (j : ℝ))) := by
    refine Summable.of_norm ?_
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_) hterm_sum
    rw [← hterm_re j]
    exact le_trans (Complex.abs_re_le_norm _) (norm_integral_le_integral_norm _)
  rw [hsum_re.tsum_eq_zero_add]
  have h0_term : -((-1 : ℝ) ^ 0 / ((0 : ℕ)! : ℝ) * Real.Gamma (β * ((0 : ℕ) : ℝ) + 1) /
      x ^ (β * ((0 : ℕ) : ℝ) + 1) * Real.sin (Real.pi * β * ((0 : ℕ) : ℝ))) = 0 := by simp
  rw [h0_term, zero_add, mWright_apply, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]
  congr 1
  funext j
  have hj1 : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
  have hbn_pos : 0 < β * ((j : ℝ) + 1) := by positivity
  have hG_step : Real.Gamma (β * ((j : ℝ) + 1) + 1) =
      β * ((j : ℝ) + 1) * Real.Gamma (β * ((j : ℝ) + 1)) := Real.Gamma_add_one hbn_pos.ne'
  have hfac_step : (((j + 1)! : ℝ)) = ((j : ℝ) + 1) * (j ! : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; ring
  have hpow_x : x ^ (β + 1) / x ^ (β * ((j : ℝ) + 1) + 1) = (x ^ (-β)) ^ j := by
    rw [← Real.rpow_natCast (x ^ (-β)) j, ← Real.rpow_mul hx.le,
      div_eq_mul_inv, ← Real.rpow_neg hx.le, ← Real.rpow_add hx]
    congr 1; ring
  rw [hj1, hG_step, hfac_step]
  have hneg_j : (-1 : ℝ) ^ (j + 1) = -((-1 : ℝ) ^ j) := by rw [pow_succ]; ring
  rw [hneg_j, neg_eq_neg_one_mul z, mul_pow]
  have hz_ne : z ^ j ≠ 0 := (pow_pos hz j).ne'
  have hj1_ne : (j : ℝ) + 1 ≠ 0 := by positivity
  symm
  calc x ^ (β + 1) / β * (Real.pi⁻¹ *
        -(-((-1 : ℝ) ^ j) / (((j : ℝ) + 1) * (j ! : ℝ)) *
          (β * ((j : ℝ) + 1) * Real.Gamma (β * ((j : ℝ) + 1))) /
          x ^ (β * ((j : ℝ) + 1) + 1) * Real.sin (Real.pi * β * ((j : ℝ) + 1))))
      = Real.pi⁻¹ * ((-1 : ℝ) ^ j * z ^ j / (j ! : ℝ) *
          Real.Gamma (β * ((j : ℝ) + 1)) * Real.sin (Real.pi * β * ((j : ℝ) + 1))) *
        ((x ^ (β + 1) / x ^ (β * ((j : ℝ) + 1) + 1)) / (z ^ j)) := by
          field_simp [hβ0.ne', Real.pi_ne_zero, hz_ne, hj1_ne]
    _ = Real.pi⁻¹ * ((-1 : ℝ) ^ j * z ^ j / (j ! : ℝ) *
          Real.Gamma (β * ((j : ℝ) + 1)) * Real.sin (Real.pi * β * ((j : ℝ) + 1))) := by
          rw [hpow_x, hxz, div_self hz_ne, mul_one]

/-- Strict positivity $M_\beta(z) > 0$ for all $0 < \beta < 1$ and $z > 0$. -/
theorem mWright_pos {β z : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hz : 0 < z) :
    0 < mWright β z := by
  rw [mWright_eq_rpow_mul_stableSubDensity hβ0 hβ1 hz]
  have hsd : 0 < ProbabilityTheory.stableSubDensity (2 * β) 1 (z ^ (-1 / β)) :=
    (ProbabilityTheory.stableSubDensity_pos_iff (by linarith) (by linarith) zero_lt_one).mpr
      (Real.rpow_pos_of_pos hz _)
  positivity

/-- Nonnegativity $M_\beta(z) \ge 0$ for all $0 < \beta < 1$ and $z \ge 0$. -/
theorem mWright_nonneg {β z : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hz : 0 ≤ z) :
    0 ≤ mWright β z := by
  rcases hz.eq_or_lt with rfl | hpos
  · rw [mWright_zero]
    have hsin : 0 < Real.sin (Real.pi * β) :=
      Real.sin_pos_of_mem_Ioo ⟨by positivity, by nlinarith [Real.pi_pos]⟩
    positivity
  · exact (mWright_pos hβ0 hβ1 hpos).le

/-! ### Non-Vacuity and Sharpness Witnesses -/

/-- Non-vacuity witness at $\beta = 1/2$: $M_{1/2}(0) = \pi^{-1} \Gamma(1/2) > 0$. -/
theorem mWright_half_zero :
    mWright (1 / 2) 0 = Real.pi⁻¹ * Real.Gamma (1 / 2) := by
  rw [mWright_zero, show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two, mul_one]

/-- Boundary sharpness witness at $\beta = 1$: $M_1(0) = 0$. -/
theorem mWright_one_zero : mWright 1 0 = 0 := mWright_one 0

end Real
