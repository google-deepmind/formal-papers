module

public import PaperLib.Analysis.SpecialFunctions.SphericalBessel.Asymptotics
public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Legendre
public import Mathlib.Analysis.SpecialFunctions.Bessel
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence

import PaperLib.Analysis.Approximation.LegendreProjection
import PaperLib.Analysis.SpecialFunctions.Bessel
import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.AdditionTheorem
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Divided Spherical Bessel Functions, Bauer–Gegenbauer Integrals, and Legendre–Bessel Series

Complex-analytic theory of `Complex.dividedSphericalBesselJ`, parity and entirety of spherical
Bessel functions, the half-integer `Complex.besselJ` bridge, Bauer–Gegenbauer Fourier–Legendre
integrals, horizontal-strip kernel bounds, and $L^2(-1, 1)$ Legendre–Bessel Parseval series.

## Main declarations

* `Complex.dividedSphericalBesselJ`, `Complex.mul_dividedSphericalBesselJ`,
  `Complex.dividedSphericalBesselJ_eq_div`, `Complex.dividedSphericalBesselJ_neg`,
  `Complex.differentiable_sphericalBesselJReg`, `Complex.differentiable_dividedSphericalBesselJ`,
  `Complex.sphericalBesselJ_ofReal_eq_sqrt_mul_besselJ`,
  `Complex.sphericalBesselJ_eq_cpow_mul_besselJ`.
* `Polynomial.integral_exp_mul_legendre`, `Polynomial.integral_cos_mul_legendre_even`,
  `Polynomial.integral_sin_mul_legendre_odd`,
  `Polynomial.integral_mul_sphericalBesselJ_zero_mul_legendre_odd`.
* `Complex.norm_cos_mul_le_cosh`, `Complex.norm_sin_mul_le_cosh`,
  `Complex.norm_mul_sphericalBesselJ_zero_le_cosh`.
* `MeasureTheory.legendreMoment`, `MeasureTheory.legendreFourCoeff`,
  `MeasureTheory.legendreEvenPart`, `MeasureTheory.legendreOddPart`,
  `MeasureTheory.legendreEvenProj`, `MeasureTheory.legendreOddProj`,
  `MeasureTheory.legendreEvenTail`, `MeasureTheory.legendreOddTail`,
  `MeasureTheory.hasSum_legendreMoment_sq`, `MeasureTheory.tendsto_legendreEvenTail`,
  `MeasureTheory.tendsto_legendreOddTail`, `MeasureTheory.norm_integral_cos_sub_sum_le`,
  `MeasureTheory.norm_integral_sin_sub_sum_le`,
  `MeasureTheory.hasSum_legendre_sphericalBesselJ_even`,
  `MeasureTheory.hasSum_legendre_sphericalBesselJ_odd`,
  `MeasureTheory.hasSum_legendre_dividedSphericalBesselJ`,
  `MeasureTheory.tendstoUniformlyOn_strip_legendre_cos`,
  `MeasureTheory.norm_integral_cos_le_of_im_ne_zero`,
  `MeasureTheory.norm_integral_sin_le_of_im_ne_zero`.

## References

* Sergei A. Avdonin, Kira V. Khmelnytskaya, Vladislav V. Kravchenko, *Recovery of a potential on
  a quantum star graph from Weyl's matrix*, arXiv:2210.15536 (2022) (source licensed under CC BY
  4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Nat Real Topology

namespace Complex

/-! ### Entire divided spherical Bessel functions, parity, holomorphy, and cylinder-Bessel bridge -/

/-- The entire divided spherical Bessel function $\widetilde{j}_m(z) = z^m \mathring{j}_{m+1}(z)$,
satisfying $z\,\widetilde{j}_m(z) = j_{m+1}(z)$ on all of $\mathbb{C}$. -/
def dividedSphericalBesselJ (m : ℕ) (z : ℂ) : ℂ := z ^ m * sphericalBesselJReg (m + 1) z
lemma dividedSphericalBesselJ_def (m : ℕ) (z : ℂ) :
    dividedSphericalBesselJ m z = z ^ m * sphericalBesselJReg (m + 1) z := rfl
/-- Power-series representation of `Complex.dividedSphericalBesselJ m z`. -/
theorem hasSum_dividedSphericalBesselJ (m : ℕ) (z : ℂ) :
    HasSum (fun k : ℕ ↦ (-1 : ℂ) ^ k * z ^ (m + 2 * k) /
        ((2 ^ k * k.factorial * (2 * (m + 1 + k) + 1)‼ : ℕ) : ℂ))
      (dividedSphericalBesselJ m z) := by
  rw [dividedSphericalBesselJ_def]
  refine ((hasSum_sphericalBesselJReg (m + 1) z).mul_left (z ^ m)).congr_fun fun k ↦ ?_
  rw [sphericalBesselJRegTerm_def, pow_add]; ring
/-- Global factorization $z\,\widetilde{j}_m(z) = j_{m+1}(z)$ for all $z \in \mathbb{C}$. -/
theorem mul_dividedSphericalBesselJ (m : ℕ) (z : ℂ) :
    z * dividedSphericalBesselJ m z = sphericalBesselJ (m + 1) z := by
  rw [dividedSphericalBesselJ_def, ← mul_assoc, ← pow_succ', ← sphericalBesselJ_eq_pow_mul_reg]
/-- Quotient representation $\widetilde{j}_m(z) = j_{m+1}(z) / z$ for $z \neq 0$. -/
theorem dividedSphericalBesselJ_eq_div (m : ℕ) {z : ℂ} (hz : z ≠ 0) :
    dividedSphericalBesselJ m z = sphericalBesselJ (m + 1) z / z := by
  rw [eq_div_iff hz, mul_comm, mul_dividedSphericalBesselJ]
@[simp, grind =] theorem dividedSphericalBesselJ_zero_zero :
    dividedSphericalBesselJ 0 0 = (3 : ℂ)⁻¹ := by
  simp [dividedSphericalBesselJ_def, Nat.doubleFactorial]
@[simp, grind =] theorem dividedSphericalBesselJ_succ_zero (m : ℕ) :
    dividedSphericalBesselJ (m + 1) 0 = 0 := by simp [dividedSphericalBesselJ_def]
private lemma sphericalBesselJRegTerm_neg (n k : ℕ) (z : ℂ) :
    sphericalBesselJRegTerm n k (-z) = sphericalBesselJRegTerm n k z := by
  rw [sphericalBesselJRegTerm_def, sphericalBesselJRegTerm_def, pow_mul (-z), neg_sq, ← pow_mul]
/-- Even parity $\mathring{j}_n(-z) = \mathring{j}_n(z)$ of `Complex.sphericalBesselJReg`. -/
@[simp, grind =] theorem sphericalBesselJReg_neg (n : ℕ) (z : ℂ) :
    sphericalBesselJReg n (-z) = sphericalBesselJReg n z := by
  rw [sphericalBesselJReg_def, sphericalBesselJReg_def]; simp_rw [sphericalBesselJRegTerm_neg]
private lemma sphericalBesselJ_neg_aux (n : ℕ) (z : ℂ) :
    sphericalBesselJ n (-z) = (-1 : ℂ) ^ n * sphericalBesselJ n z := by
  rw [sphericalBesselJ_eq_pow_mul_reg, sphericalBesselJ_eq_pow_mul_reg, sphericalBesselJReg_neg,
    neg_eq_neg_one_mul z, mul_pow, mul_assoc]
@[simp] theorem sphericalBesselJ_two_mul_neg (n : ℕ) (z : ℂ) :
    sphericalBesselJ (2 * n) (-z) = sphericalBesselJ (2 * n) z := by
  rw [sphericalBesselJ_neg_aux, pow_mul, neg_one_sq, one_pow, one_mul]
@[simp] theorem sphericalBesselJ_two_mul_add_one_neg (n : ℕ) (z : ℂ) :
    sphericalBesselJ (2 * n + 1) (-z) = -sphericalBesselJ (2 * n + 1) z := by
  rw [sphericalBesselJ_neg_aux, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, neg_one_mul]
/-- Reflection parity $\widetilde{j}_m(-z) = (-1)^m \widetilde{j}_m(z)$. -/
theorem dividedSphericalBesselJ_neg (m : ℕ) (z : ℂ) :
    dividedSphericalBesselJ m (-z) = (-1 : ℂ) ^ m * dividedSphericalBesselJ m z := by
  rw [dividedSphericalBesselJ_def, dividedSphericalBesselJ_def, sphericalBesselJReg_neg,
    neg_eq_neg_one_mul z, mul_pow, mul_assoc]
@[simp] theorem dividedSphericalBesselJ_two_mul_neg (n : ℕ) (z : ℂ) :
    dividedSphericalBesselJ (2 * n) (-z) = dividedSphericalBesselJ (2 * n) z := by
  rw [dividedSphericalBesselJ_neg, pow_mul, neg_one_sq, one_pow, one_mul]
@[simp] theorem dividedSphericalBesselJ_two_mul_add_one_neg (n : ℕ) (z : ℂ) :
    dividedSphericalBesselJ (2 * n + 1) (-z) = -dividedSphericalBesselJ (2 * n + 1) z := by
  rw [dividedSphericalBesselJ_neg, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, neg_one_mul]
/-- Global complex differentiability (entirety) of `Complex.sphericalBesselJReg n` on `ℂ`. -/
@[fun_prop] theorem differentiable_sphericalBesselJReg (n : ℕ) :
    Differentiable ℂ (sphericalBesselJReg n) := by
  rw [← differentiableOn_univ]
  refine (differentiableOn_compl_singleton_and_continuousAt_iff (c := (0 : ℂ)) univ_mem).mp
    ⟨?_, (continuous_sphericalBesselJReg n).continuousAt⟩
  refine (((differentiable_sphericalBesselJ n).differentiableOn).div
    (differentiable_pow n).differentiableOn fun z hz ↦
      pow_ne_zero n (mem_sdiff_singleton.mp hz).2).congr fun z hz ↦ ?_
  have hz0 : z ≠ 0 := (mem_sdiff_singleton.mp hz).2
  dsimp only [Pi.div_apply]
  rw [eq_div_iff (pow_ne_zero n hz0), mul_comm, ← sphericalBesselJ_eq_pow_mul_reg]
/-- Global complex differentiability (entirety) of `Complex.dividedSphericalBesselJ m` on `ℂ`. -/
@[fun_prop] theorem differentiable_dividedSphericalBesselJ (m : ℕ) :
    Differentiable ℂ (dividedSphericalBesselJ m) := by
  rw [funext (dividedSphericalBesselJ_def m)]
  exact (differentiable_pow m).mul (differentiable_sphericalBesselJReg (m + 1))
/-- Global continuity of `Complex.dividedSphericalBesselJ m` on `ℂ`. -/
@[fun_prop] theorem continuous_dividedSphericalBesselJ (m : ℕ) :
    Continuous (dividedSphericalBesselJ m) := (differentiable_dividedSphericalBesselJ m).continuous
/-- Analyticity of `Complex.sphericalBesselJ n` at every `z : ℂ`. -/
@[fun_prop] theorem analyticAt_sphericalBesselJ (n : ℕ) (z : ℂ) :
    AnalyticAt ℂ (sphericalBesselJ n) z := (differentiable_sphericalBesselJ n).analyticAt z
/-- Neighborhood analyticity of `Complex.sphericalBesselJ n` on `Set.univ`. -/
@[fun_prop] theorem analyticOnNhd_sphericalBesselJ (n : ℕ) :
    AnalyticOnNhd ℂ (sphericalBesselJ n) Set.univ := fun z _ ↦ analyticAt_sphericalBesselJ n z
/-- Analyticity of `Complex.sphericalBesselJReg n` at every `z : ℂ`. -/
@[fun_prop] theorem analyticAt_sphericalBesselJReg (n : ℕ) (z : ℂ) :
    AnalyticAt ℂ (sphericalBesselJReg n) z := (differentiable_sphericalBesselJReg n).analyticAt z
/-- Neighborhood analyticity of `Complex.sphericalBesselJReg n` on `Set.univ`. -/
@[fun_prop] theorem analyticOnNhd_sphericalBesselJReg (n : ℕ) :
    AnalyticOnNhd ℂ (sphericalBesselJReg n) Set.univ :=
  fun z _ ↦ analyticAt_sphericalBesselJReg n z
/-- Analyticity of `Complex.dividedSphericalBesselJ m` at every `z : ℂ`. -/
@[fun_prop] theorem analyticAt_dividedSphericalBesselJ (m : ℕ) (z : ℂ) :
    AnalyticAt ℂ (dividedSphericalBesselJ m) z :=
  (differentiable_dividedSphericalBesselJ m).analyticAt z
/-- Neighborhood analyticity of `Complex.dividedSphericalBesselJ m` on `Set.univ`. -/
@[fun_prop] theorem analyticOnNhd_dividedSphericalBesselJ (m : ℕ) :
    AnalyticOnNhd ℂ (dividedSphericalBesselJ m) Set.univ :=
  fun z _ ↦ analyticAt_dividedSphericalBesselJ m z
@[simp, grind =] theorem sphericalBesselJReg_ofReal_im_eq_zero (n : ℕ) (t : ℝ) :
    (sphericalBesselJReg n (t : ℂ)).im = 0 := by
  have h := imCLM.map_tsum (summable_sphericalBesselJRegTerm n (t : ℂ))
  dsimp only [imCLM_apply] at h
  rw [sphericalBesselJReg_def, h]
  exact (hasSum_zero.congr_fun fun k ↦ by
    rw [show sphericalBesselJRegTerm n k (t : ℂ) = (((-1 : ℝ) ^ k * t ^ (2 * k) /
      ((2 ^ k * k.factorial * (2 * (n + k) + 1)‼ : ℕ) : ℝ) : ℝ) : ℂ) by
        rw [sphericalBesselJRegTerm_def]; push_cast; rfl, ofReal_im]).tsum_eq
@[simp, grind =] theorem dividedSphericalBesselJ_ofReal_im_eq_zero (m : ℕ) (t : ℝ) :
    (dividedSphericalBesselJ m (t : ℂ)).im = 0 := by
  have hp : ((t : ℂ) ^ m).im = 0 := by rw [← ofReal_pow, ofReal_im]
  rw [dividedSphericalBesselJ_def, mul_im, hp, sphericalBesselJReg_ofReal_im_eq_zero]; ring
private lemma sphericalBesselJ_ofReal_eq_sqrt_mul_besselJ_pair (n : ℕ) {x : ℝ} (hx : 0 < x) :
    sphericalBesselJ n x = (Real.sqrt (Real.pi / (2 * x)) : ℂ) * besselJ ((n : ℂ) + 1 / 2) x ∧
      sphericalBesselJ (n + 1) x =
        (Real.sqrt (Real.pi / (2 * x)) : ℂ) * besselJ (((n + 1 : ℕ) : ℂ) + 1 / 2) x := by
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have hprod : Real.sqrt (Real.pi / (2 * x)) * Real.sqrt (2 / (Real.pi * x)) = x⁻¹ := by
    rw [← Real.sqrt_mul (by positivity), show Real.pi / (2 * x) * (2 / (Real.pi * x)) = (x⁻¹) ^ 2 by
        field_simp [Real.pi_ne_zero, hx.ne'], Real.sqrt_sq (inv_nonneg.mpr hx.le)]
  induction n with
  | zero =>
    have h0 : sphericalBesselJ 0 x =
        (Real.sqrt (Real.pi / (2 * x)) : ℂ) * besselJ (((0 : ℕ) : ℂ) + 1 / 2) x := by
      rw [Nat.cast_zero, zero_add, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
        ← Real.ofReal_besselJ_of_pos (1 / 2) hx, Real.besselJ_one_half hx, ← ofReal_mul,
        ← mul_assoc, hprod, sphericalBesselJ_zero_eq hx0, ← ofReal_sin]
      push_cast; field_simp [hx0]
    refine ⟨h0, ?_⟩
    have hm : (Real.sqrt (Real.pi / (2 * x)) : ℂ) * besselJ (-1 / 2 : ℂ) x = cos x / x := by
      rw [show (-1 / 2 : ℂ) = ((-1 / 2 : ℝ) : ℂ) by norm_num,
        ← Real.ofReal_besselJ_of_pos (-1 / 2) hx, Real.besselJ_neg_one_half hx, ← ofReal_mul,
        ← mul_assoc, hprod, ← ofReal_cos]
      push_cast; field_simp [hx0]
    have hrec := congr_arg ((Real.sqrt (Real.pi / (2 * x)) : ℂ) * ·)
      (two_mul_self_mul_besselJ (1 / 2 : ℂ) (x : ℂ))
    rw [show (1 / 2 : ℂ) - 1 = -1 / 2 by ring, show (1 / 2 : ℂ) + 1 = 3 / 2 by ring] at hrec
    rw [sphericalBesselJ_one_eq hx0, show (((0 + 1 : ℕ) : ℂ) + 1 / 2) = 3 / 2 by norm_num]
    have h0' : (Real.sqrt (Real.pi / (2 * x)) : ℂ) * besselJ (1 / 2 : ℂ) x = sin x / x := by
      simpa [Nat.cast_zero, zero_add, sphericalBesselJ_zero_eq hx0] using h0.symm
    refine mul_left_cancel₀ hx0 ?_
    field_simp [hx0] at h0' hm ⊢
    rw [show (-(1 / 2 : ℂ)) = (-1 / 2 : ℂ) by ring] at hm
    linear_combination (x : ℂ) * hrec - h0' + (x : ℂ) * hm
  | succ m ih =>
    refine ⟨ih.2, mul_left_cancel₀ hx0 ?_⟩
    have hrec := congr_arg ((Real.sqrt (Real.pi / (2 * x)) : ℂ) * ·)
      (two_mul_self_mul_besselJ (((m + 1 : ℕ) : ℂ) + 1 / 2) (x : ℂ))
    have hsb := mul_sphericalBesselJ_add_two m (x : ℂ)
    have ih1 := ih.1; have ih2 := ih.2
    rw [show ((m + 1 : ℕ) : ℂ) + 1 / 2 - 1 = (m : ℂ) + 1 / 2 by push_cast; ring,
      show ((m + 1 : ℕ) : ℂ) + 1 / 2 + 1 = (m : ℂ) + 5 / 2 by push_cast; ring,
      show ((m + 1 : ℕ) : ℂ) + 1 / 2 = (m : ℂ) + 3 / 2 by push_cast; ring] at hrec
    rw [show ((m + 1 : ℕ) : ℂ) + 1 / 2 = (m : ℂ) + 3 / 2 by push_cast; ring] at ih2
    rw [show ((m + 1 + 1 : ℕ) : ℂ) + 1 / 2 = (m : ℂ) + 5 / 2 by push_cast; ring]
    linear_combination hsb + hrec + (2 * (m : ℂ) + 3) * ih2 - (x : ℂ) * ih1
/-- Half-integer cylinder-Bessel identity on $(0, \infty)$: $j_n(x) = \sqrt{\pi / (2x)}\, J_{n +
1/2}(x)$ for every $x > 0$. -/
theorem sphericalBesselJ_ofReal_eq_sqrt_mul_besselJ (n : ℕ) {x : ℝ} (hx : 0 < x) :
    sphericalBesselJ n x = (Real.sqrt (Real.pi / (2 * x)) : ℂ) * besselJ ((n : ℂ) + 1 / 2) x :=
  (sphericalBesselJ_ofReal_eq_sqrt_mul_besselJ_pair n hx).1
private lemma pi_div_two_mul_mem_slitPlane {z : ℂ} (hz : z ∈ slitPlane) :
    (Real.pi : ℂ) / (2 * z) ∈ slitPlane := by
  have hpi : 0 < Real.pi / 2 := by positivity
  have hns : 0 < normSq z := normSq_pos.mpr (slitPlane_ne_zero hz)
  rw [show (Real.pi : ℂ) / (2 * z) = ((Real.pi / 2 : ℝ) : ℂ) * z⁻¹ by push_cast; field_simp]
  rw [mem_slitPlane_iff] at hz ⊢
  rcases hz with hre | him
  · exact Or.inl (by rw [re_ofReal_mul, inv_re]; exact mul_pos hpi (div_pos hre hns))
  · exact Or.inr (by
      rw [im_ofReal_mul, inv_im]
      exact mul_ne_zero hpi.ne' <| div_ne_zero (neg_ne_zero.mpr him) hns.ne')
/-- Analytic continuation of the half-integer cylinder-Bessel identity to `Complex.slitPlane`:
$j_n(z) = (\pi / (2z))^{1/2} J_{n + 1/2}(z)$ for every $z \in \mathrm{slitPlane}$. -/
theorem sphericalBesselJ_eq_cpow_mul_besselJ (n : ℕ) {z : ℂ} (hz : z ∈ slitPlane) :
    sphericalBesselJ n z =
      ((Real.pi : ℂ) / (2 * z)) ^ (1 / 2 : ℂ) * besselJ ((n : ℂ) + 1 / 2) z := by
  let g : ℂ → ℂ := fun w ↦ ((Real.pi : ℂ) / (2 * w)) ^ (1 / 2 : ℂ) * besselJ ((n : ℂ) + 1 / 2) w
  have hf_an := (analyticOnNhd_sphericalBesselJ n).mono (subset_univ slitPlane)
  have hg_an : AnalyticOnNhd ℂ g slitPlane := fun w hw ↦
    ((analyticAt_const.div (analyticAt_const.mul analyticAt_id)
      (mul_ne_zero two_ne_zero (slitPlane_ne_zero hw))).cpow analyticAt_const
        (pi_div_two_mul_mem_slitPlane hw)).mul (analyticAt_besselJ _ hw)
  have hfreq : ∃ᶠ w in 𝓝[≠] (1 : ℂ), sphericalBesselJ n w = g w := by
    let seq : ℕ → ℂ := fun k ↦ ((1 + ((k : ℝ) + 1)⁻¹ : ℝ) : ℂ)
    have hseq : Tendsto seq atTop (𝓝[≠] (1 : ℂ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((continuous_ofReal.tendsto 1).comp <| by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)))
        (Eventually.of_forall fun k h ↦ (by positivity : (0 : ℝ) < ((k : ℝ) + 1)⁻¹).ne'
          (by linarith [ofReal_injective h]))
    refine hseq.frequently (Frequently.of_forall fun k ↦ ?_)
    have hx : (0 : ℝ) < 1 + ((k : ℝ) + 1)⁻¹ := by positivity
    rw [show seq k = ((1 + ((k : ℝ) + 1)⁻¹ : ℝ) : ℂ) from rfl,
      sphericalBesselJ_ofReal_eq_sqrt_mul_besselJ n hx]
    dsimp only [g]; congr 1
    rw [Real.sqrt_eq_rpow, ofReal_cpow (by positivity)]; push_cast; rfl
  exact hf_an.eqOn_of_preconnected_of_frequently_eq hg_an
    (starConvex_one_slitPlane.isPathConnected one_mem_slitPlane).isConnected.isPreconnected
    one_mem_slitPlane hfreq hz

end Complex

namespace Polynomial

/-! ### Bauer–Gegenbauer Fourier–Legendre integral identities -/

private lemma continuous_legendre_ofReal (k : ℕ) :
    Continuous fun u : ℝ ↦ (((legendre k).eval u : ℝ) : ℂ) :=
  Complex.continuous_ofReal.comp <| continuous_iff_continuousAt.mpr fun u ↦
    ((legendre k).hasDerivAt u).continuousAt
private lemma integral_neg_one_to_one_eq_zero_of_odd {f : ℝ → ℂ} (hodd : ∀ u : ℝ, f (-u) = -f u) :
    ∫ u in (-1 : ℝ)..1, f u = 0 := by
  have hsym := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1) f
  simp only [neg_neg, hodd, intervalIntegral.integral_neg] at hsym
  exact mul_left_cancel₀ (two_ne_zero' ℂ) (by linear_combination -hsym)
private lemma bauer_exp_integral_pair (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    (∫ u in (-1 : ℝ)..1, Complex.exp (Complex.I * z * u) * (((legendre n).eval u : ℝ) : ℂ)) =
        2 * Complex.I ^ n * Complex.sphericalBesselJ n z ∧ (∫ u in (-1 : ℝ)..1,
        Complex.exp (Complex.I * z * u) * (((legendre (n + 1)).eval u : ℝ) : ℂ)) =
        2 * Complex.I ^ (n + 1) * Complex.sphericalBesselJ (n + 1) z := by
  have hiz : Complex.I * z ≠ 0 := mul_ne_zero Complex.I_ne_zero hz
  have hexp_deriv (u : ℝ) : HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * z * t))
        (Complex.I * z * Complex.exp (Complex.I * z * u)) u := by
    have hlin : HasDerivAt (fun t : ℝ ↦ Complex.I * z * (t : ℂ)) (Complex.I * z) u := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul (Complex.I * z)
    exact (Complex.hasDerivAt_exp _).comp u hlin |>.congr_deriv (by ring)
  induction n with
  | zero =>
    have h0 : (∫ u in (-1 : ℝ)..1,
          Complex.exp (Complex.I * z * u) * (((legendre 0).eval u : ℝ) : ℂ)) =
        2 * Complex.I ^ 0 * Complex.sphericalBesselJ 0 z := by
      simp only [legendre_zero, eval_one, Complex.ofReal_one, mul_one, pow_zero]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (-1 : ℝ)) (b := 1)
        (f := fun t : ℝ ↦ Complex.exp (Complex.I * z * t) / (Complex.I * z))
        (fun u _ ↦ (hexp_deriv u).div_const (Complex.I * z) |>.congr_deriv
          (mul_div_cancel_left₀ _ hiz))
        ((by fun_prop : Continuous fun u : ℝ ↦ Complex.exp (Complex.I * z * u)).intervalIntegrable
          (-1) 1)
      rw [hftc, Complex.sphericalBesselJ_zero_eq hz, Complex.sin]
      push_cast; field_simp [hz, Complex.I_ne_zero]; ring_nf
      linear_combination (Complex.exp (Complex.I * z) - Complex.exp (-(Complex.I * z))) *
        Complex.I_sq
    refine ⟨h0, ?_⟩
    rw [legendre_one, pow_one]; simp only [eval_X]
    have hftc1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (-1 : ℝ)) (b := 1)
      (f := fun t : ℝ ↦ ((t : ℂ) / (Complex.I * z) - 1 / (Complex.I * z) ^ 2) *
        Complex.exp (Complex.I * z * t))
      (f' := fun t : ℝ ↦ Complex.exp (Complex.I * z * t) * (t : ℂ))
      (fun u _ ↦ by
        have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) / (Complex.I * z) - 1 / (Complex.I * z) ^ 2)
            (1 / (Complex.I * z)) u := by
          simpa using ((Complex.ofRealCLM.hasDerivAt (x := u)).div_const (Complex.I * z)).sub_const
            (1 / (Complex.I * z) ^ 2)
        exact (h1.mul (hexp_deriv u)).congr_deriv (by field_simp [hiz]; ring))
      ((by fun_prop : Continuous fun u : ℝ ↦
        Complex.exp (Complex.I * z * u) * (u : ℂ)).intervalIntegrable (-1) 1)
    rw [hftc1, Complex.sphericalBesselJ_one_eq hz, Complex.sin, Complex.cos]
    push_cast; field_simp [hz, Complex.I_ne_zero]
    rw [show Complex.I ^ 3 = -Complex.I by ring_nf; linear_combination Complex.I * Complex.I_sq]
    linear_combination
      (Complex.exp (-(Complex.I * z)) - Complex.exp (Complex.I * z)) * Complex.I_sq
  | succ m ih =>
    refine ⟨ih.2, mul_left_cancel₀ hz ?_⟩
    let Q : ℝ[X] := legendre (m + 2) - legendre m
    let term (k : ℕ) (t : ℝ) : ℂ :=
      Complex.exp (Complex.I * z * t) * (((legendre k).eval t : ℝ) : ℂ)
    have hQ_deriv (u : ℝ) : HasDerivAt (fun t : ℝ ↦ ((Q.eval t : ℝ) : ℂ))
        ((2 * (m : ℂ) + 3) * (((legendre (m + 1)).eval u : ℝ) : ℂ)) u := by
      have hp := (Q.hasDerivAt u).ofReal_comp
      have hd := congr_arg (eval u) (derivative_legendre_succ_two_sub m)
      simp only [eval_mul, eval_C] at hd
      have hd' : (derivative Q).eval u = (2 * (m : ℝ) + 3) * (legendre (m + 1)).eval u := by
        dsimp only [Q]; rw [derivative_sub]; exact hd
      exact hp.congr_deriv (by
        change (((derivative Q).eval u : ℝ) : ℂ) = _; rw [hd']; push_cast; ring)
    have hcont (k : ℕ) : Continuous (term k) :=
      (by fun_prop : Continuous fun u : ℝ ↦ Complex.exp (Complex.I * z * u)).mul
        (continuous_legendre_ofReal k)
    have h1 : Continuous fun u : ℝ ↦ Complex.I * z * term (m + 2) u :=
      continuous_const.mul (hcont (m + 2))
    have h2 : Continuous fun u : ℝ ↦ Complex.I * z * term m u := continuous_const.mul (hcont m)
    have h3 : Continuous fun u : ℝ ↦ (2 * (m : ℂ) + 3) * term (m + 1) u :=
      continuous_const.mul (hcont (m + 1))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (-1 : ℝ)) (b := 1)
      (f := fun t : ℝ ↦ Complex.exp (Complex.I * z * t) * ((Q.eval t : ℝ) : ℂ))
      (f' := fun t : ℝ ↦ (Complex.I * z * term (m + 2) t - Complex.I * z * term m t) +
          (2 * (m : ℂ) + 3) * term (m + 1) t)
      (fun u _ ↦ ((hexp_deriv u).mul (hQ_deriv u)).congr_deriv (by
        simp only [Q, term, eval_sub, Complex.ofReal_sub]; ring))
      (((h1.sub h2).add h3).intervalIntegrable (-1) 1)
    have hQ1 : Q.eval 1 = 0 := by
      dsimp only [Q]; rw [eval_sub, legendre_eval_one, legendre_eval_one, sub_self]
    have hQm1 : Q.eval (-1) = 0 := by
      dsimp only [Q]; rw [eval_sub, legendre_eval_neg_one, legendre_eval_neg_one, pow_add]; norm_num
    rw [hQ1, hQm1, Complex.ofReal_zero, mul_zero, mul_zero, sub_self] at hftc
    have hsub_cont : Continuous fun u : ℝ ↦
        Complex.I * z * term (m + 2) u - Complex.I * z * term m u := h1.sub h2
    have hadd := intervalIntegral.integral_add (μ := volume)
      (hsub_cont.intervalIntegrable (-1) 1) (h3.intervalIntegrable (-1) 1)
    have hsub := intervalIntegral.integral_sub (μ := volume)
      (h1.intervalIntegrable (-1) 1) (h2.intervalIntegrable (-1) 1)
    rw [hadd, hsub, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at hftc
    change Complex.I * z * (∫ u in (-1 : ℝ)..1, term (m + 2) u) -
        Complex.I * z * (∫ u in (-1 : ℝ)..1, term m u) +
      (2 * (m : ℂ) + 3) * (∫ u in (-1 : ℝ)..1, term (m + 1) u) = 0 at hftc
    rw [show ∫ u in (-1 : ℝ)..1, term m u = 2 * Complex.I ^ m * Complex.sphericalBesselJ m z from
        ih.1, show ∫ u in (-1 : ℝ)..1, term (m + 1) u =
        2 * Complex.I ^ (m + 1) * Complex.sphericalBesselJ (m + 1) z from ih.2] at hftc
    have hftc' := congr_arg (Complex.I * ·) hftc
    rw [mul_zero, pow_succ Complex.I m] at hftc'
    have hpow : Complex.I ^ (m + 1 + 1) = Complex.I ^ m * (-1) := by
      rw [pow_succ, pow_succ, mul_assoc, ← sq, Complex.I_sq]
    change z * (∫ u in (-1 : ℝ)..1, term (m + 2) u) = _
    rw [hpow]
    linear_combination -hftc' +
      (z * (∫ u in (-1 : ℝ)..1, term (m + 2) u) -
        2 * Complex.I ^ m * z * Complex.sphericalBesselJ m z +
        2 * Complex.I ^ m * (2 * (m : ℂ) + 3) * Complex.sphericalBesselJ (m + 1) z) *
        Complex.I_sq +
      2 * Complex.I ^ m * Complex.mul_sphericalBesselJ_add_two m z
/-- **Bauer–Gegenbauer Fourier–Legendre integral**: $\int_{-1}^1 e^{i z u} P_n(u)\,du = 2 i^n
j_n(z)$ for all $n \in \mathbb{N}$ and $z \in \mathbb{C}$. -/
theorem integral_exp_mul_legendre (n : ℕ) (z : ℂ) :
    (∫ u in (-1 : ℝ)..1, Complex.exp (Complex.I * z * u) * (((legendre n).eval u : ℝ) : ℂ)) =
      2 * Complex.I ^ n * Complex.sphericalBesselJ n z := by
  rcases eq_or_ne z 0 with rfl | hz
  · have horth := integral_legendre_mul_legendre n 0
    simp only [legendre_zero, eval_one, mul_one] at horth
    rw [show (fun u : ℝ ↦ Complex.exp (Complex.I * 0 * u) * (((legendre n).eval u : ℝ) : ℂ)) =
        fun u ↦ (((legendre n).eval u : ℝ) : ℂ) by ext u; simp,
      intervalIntegral.integral_ofReal, horth]
    rcases n with _ | m <;> simp
  · exact (bauer_exp_integral_pair n hz).1
/-- Odd cosine–Legendre integral $\int_{-1}^1 \cos(z u) P_{2n+1}(u)\,du = 0$. -/
theorem integral_cos_mul_legendre_odd (n : ℕ) (z : ℂ) : (∫ u in (-1 : ℝ)..1,
        Complex.cos (z * u) * (((legendre (2 * n + 1)).eval u : ℝ) : ℂ)) = 0 :=
  integral_neg_one_to_one_eq_zero_of_odd fun u ↦ by
    rw [Complex.ofReal_neg, mul_neg, Complex.cos_neg, legendre_eval_neg, pow_succ, pow_mul]
    norm_num
/-- Even sine–Legendre integral $\int_{-1}^1 \sin(z u) P_{2n}(u)\,du = 0$. -/
theorem integral_sin_mul_legendre_even (n : ℕ) (z : ℂ) :
    (∫ u in (-1 : ℝ)..1, Complex.sin (z * u) * (((legendre (2 * n)).eval u : ℝ) : ℂ)) = 0 :=
  integral_neg_one_to_one_eq_zero_of_odd fun u ↦ by
    rw [Complex.ofReal_neg, mul_neg, Complex.sin_neg, legendre_eval_neg, pow_mul]; norm_num
private lemma integral_exp_eq_cos_add_I_sin_legendre (k : ℕ) (z : ℂ) :
    (∫ u in (-1 : ℝ)..1, Complex.exp (Complex.I * z * u) * (((legendre k).eval u : ℝ) : ℂ)) =
      (∫ u in (-1 : ℝ)..1, Complex.cos (z * u) * (((legendre k).eval u : ℝ) : ℂ)) +
        Complex.I * ∫ u in (-1 : ℝ)..1, Complex.sin (z * u) * (((legendre k).eval u : ℝ) : ℂ) := by
  have hc : Continuous fun u : ℝ ↦ Complex.cos (z * (u : ℂ)) * (((legendre k).eval u : ℝ) : ℂ) :=
    (by fun_prop : Continuous fun u : ℝ ↦ Complex.cos (z * (u : ℂ))).mul
      (continuous_legendre_ofReal k)
  have hs : Continuous fun u : ℝ ↦
      Complex.I * (Complex.sin (z * (u : ℂ)) * (((legendre k).eval u : ℝ) : ℂ)) :=
    continuous_const.mul ((by fun_prop : Continuous fun u : ℝ ↦ Complex.sin (z * (u : ℂ))).mul
      (continuous_legendre_ofReal k))
  have hexp_eq :
      (fun u : ℝ ↦ Complex.exp (Complex.I * z * (u : ℂ)) * (((legendre k).eval u : ℝ) : ℂ)) =
        fun u : ℝ ↦ Complex.cos (z * (u : ℂ)) * (((legendre k).eval u : ℝ) : ℂ) +
          Complex.I * (Complex.sin (z * (u : ℂ)) * (((legendre k).eval u : ℝ) : ℂ)) := by
    ext u; rw [show Complex.I * z * (u : ℂ) = (z * (u : ℂ)) * Complex.I by ring,
      ← Complex.cos_add_sin_I]; ring
  rw [hexp_eq, intervalIntegral.integral_add (μ := volume) (hc.intervalIntegrable (-1) 1)
    (hs.intervalIntegrable (-1) 1), intervalIntegral.integral_const_mul]
/-- **Even cosine Bauer–Gegenbauer identity**: $\int_{-1}^1 \cos(z u) P_{2n}(u)\,du = 2 (-1)^n
j_{2n}(z)$. -/
theorem integral_cos_mul_legendre_even (n : ℕ) (z : ℂ) :
    (∫ u in (-1 : ℝ)..1, Complex.cos (z * u) * (((legendre (2 * n)).eval u : ℝ) : ℂ)) =
      2 * (-1 : ℂ) ^ n * Complex.sphericalBesselJ (2 * n) z := by
  have hexp := integral_exp_mul_legendre (2 * n) z
  rw [integral_exp_eq_cos_add_I_sin_legendre, integral_sin_mul_legendre_even, mul_zero, add_zero,
    pow_mul, Complex.I_sq] at hexp
  exact hexp
/-- **Odd sine Bauer–Gegenbauer identity**: $\int_{-1}^1 \sin(z u) P_{2n+1}(u)\,du = 2 (-1)^n
j_{2n+1}(z)$. -/
theorem integral_sin_mul_legendre_odd (n : ℕ) (z : ℂ) :
    (∫ u in (-1 : ℝ)..1, Complex.sin (z * u) * (((legendre (2 * n + 1)).eval u : ℝ) : ℂ)) =
      2 * (-1 : ℂ) ^ n * Complex.sphericalBesselJ (2 * n + 1) z := by
  have hexp := integral_exp_mul_legendre (2 * n + 1) z
  rw [integral_exp_eq_cos_add_I_sin_legendre, integral_cos_mul_legendre_odd, zero_add,
    pow_succ, pow_mul, Complex.I_sq] at hexp
  exact mul_left_cancel₀ Complex.I_ne_zero (by linear_combination hexp)
/-- **Entire divided odd Bauer–Gegenbauer identity**: $\int_{-1}^1 u\, j_0(z u) P_{2n+1}(u)\,du = 2
(-1)^n \widetilde{j}_{2n}(z)$ on all of $\mathbb{C}$. -/
theorem integral_mul_sphericalBesselJ_zero_mul_legendre_odd (n : ℕ) (z : ℂ) : (∫ u in (-1 : ℝ)..1,
        (u : ℂ) * Complex.sphericalBesselJ 0 (z * u) * (((legendre (2 * n + 1)).eval u : ℝ) : ℂ)) =
      2 * (-1 : ℂ) ^ n * Complex.dividedSphericalBesselJ (2 * n) z := by
  rcases eq_or_ne z 0 with rfl | hz
  · have horth := integral_legendre_mul_legendre 1 (2 * n + 1)
    simp only [legendre_one, eval_X] at horth
    rw [show (fun u : ℝ ↦ (u : ℂ) * Complex.sphericalBesselJ 0 (0 * u) *
            (((legendre (2 * n + 1)).eval u : ℝ) : ℂ)) =
        fun u ↦ ((u * (legendre (2 * n + 1)).eval u : ℝ) : ℂ) by ext u; simp,
      intervalIntegral.integral_ofReal, horth]
    rcases n with _ | m
    · simp; norm_num
    · simp [show 2 * (m + 1) = (2 * m + 1) + 1 by omega]
  · refine mul_left_cancel₀ hz ?_
    have hmul_fun : (fun u : ℝ ↦ z * ((u : ℂ) * Complex.sphericalBesselJ 0 (z * (u : ℂ)) *
          (((legendre (2 * n + 1)).eval u : ℝ) : ℂ))) =
        fun u : ℝ ↦ Complex.sin (z * (u : ℂ)) * (((legendre (2 * n + 1)).eval u : ℝ) : ℂ) := by
      ext u; rw [← mul_assoc z, ← mul_assoc z, Complex.mul_sphericalBesselJ_zero_eq_sin]
    rw [← intervalIntegral.integral_const_mul, hmul_fun]
    change (∫ u in (-1 : ℝ)..1, Complex.sin (z * u) * (((legendre (2 * n + 1)).eval u : ℝ) : ℂ)) = _
    rw [integral_sin_mul_legendre_odd,
      show z * (2 * (-1 : ℂ) ^ n * Complex.dividedSphericalBesselJ (2 * n) z) =
        2 * (-1 : ℂ) ^ n * (z * Complex.dividedSphericalBesselJ (2 * n) z) by ring,
      Complex.mul_dividedSphericalBesselJ]

end Polynomial

namespace Complex

/-! ### Uniform horizontal-strip bounds for cosine, sine, and $u\,j_0(z u)$ kernels -/

private lemma cosh_le_cosh_of_abs_le {a b : ℝ} (h : |a| ≤ |b|) : Real.cosh a ≤ Real.cosh b := by
  have h1 : 0 ≤ (Real.exp |b| - Real.exp |a|) * (1 - Real.exp (-(|a| + |b|))) :=
    mul_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h))
      (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))))
  have h_exp (x : ℝ) : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h2 : (Real.exp |b| - Real.exp |a|) * (1 - Real.exp (-(|a| + |b|))) =
      (Real.exp |b| + Real.exp (-|b|)) - (Real.exp |a| + Real.exp (-|a|)) := by
    rw [neg_add, Real.exp_add]; linear_combination -Real.exp (-|a|) * h_exp |b| +
      Real.exp (-|b|) * h_exp |a|
  rw [← Real.cosh_abs a, ← Real.cosh_abs b, Real.cosh_eq, Real.cosh_eq]; linarith
private lemma norm_cos_sq_eq (w : ℂ) : ‖cos w‖ ^ 2 = Real.cos w.re ^ 2 + Real.sinh w.im ^ 2 := by
  have him0 : (sin w.re * sinh w.im * I).re = 0 := by
    rw [← ofReal_sin, ← ofReal_sinh, ← ofReal_mul, mul_I_re, ofReal_im, neg_zero]
  have him1 : (sin w.re * sinh w.im * I).im = Real.sin w.re * Real.sinh w.im := by
    rw [← ofReal_sin, ← ofReal_sinh, ← ofReal_mul, mul_I_im, ofReal_re]
  rw [← normSq_eq_norm_sq, normSq_apply, cos_eq, sub_re, sub_im, mul_re, mul_im, him0, him1]
  simp only [cos_ofReal_re, cos_ofReal_im, cosh_ofReal_re, cosh_ofReal_im]
  linear_combination (Real.cos w.re ^ 2) * Real.cosh_sq w.im +
    (Real.sinh w.im ^ 2) * Real.sin_sq_add_cos_sq w.re
private lemma norm_sin_sq_eq (w : ℂ) : ‖sin w‖ ^ 2 = Real.sin w.re ^ 2 + Real.sinh w.im ^ 2 := by
  have him0 : (cos w.re * sinh w.im * I).re = 0 := by
    rw [← ofReal_cos, ← ofReal_sinh, ← ofReal_mul, mul_I_re, ofReal_im, neg_zero]
  have him1 : (cos w.re * sinh w.im * I).im = Real.cos w.re * Real.sinh w.im := by
    rw [← ofReal_cos, ← ofReal_sinh, ← ofReal_mul, mul_I_im, ofReal_re]
  rw [← normSq_eq_norm_sq, normSq_apply, sin_eq, add_re, add_im, mul_re, mul_im, him0, him1]
  simp only [sin_ofReal_re, sin_ofReal_im, cosh_ofReal_re, cosh_ofReal_im]
  linear_combination (Real.sin w.re ^ 2) * Real.cosh_sq w.im +
    (Real.sinh w.im ^ 2) * Real.sin_sq_add_cos_sq w.re
private lemma norm_trig_le_cosh_aux (z : ℂ) {u : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1) (f : ℂ → ℂ)
    (hsq : ∀ w : ℂ, ‖f w‖ ^ 2 ≤ Real.cosh w.im ^ 2) : ‖f (z * u)‖ ≤ Real.cosh z.im := by
  refine ((sq_le_sq₀ (norm_nonneg _) (Real.cosh_pos _).le).mp (hsq (z * u))).trans
    (cosh_le_cosh_of_abs_le ?_)
  rw [show (z * (u : ℂ)).im = z.im * u by simp [mul_im], abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr hu)
/-- Uniform horizontal-strip cosine kernel bound: $\lVert \cos(z u) \rVert \le
\cosh(\mathrm{Im}\,z)$ for $u \in [-1, 1]$. -/
theorem norm_cos_mul_le_cosh (z : ℂ) {u : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1) :
    ‖cos (z * u)‖ ≤ Real.cosh z.im :=
  norm_trig_le_cosh_aux z hu cos fun w ↦ by
    rw [norm_cos_sq_eq]; nlinarith [Real.sin_sq_add_cos_sq w.re, Real.cosh_sq w.im,
      sq_nonneg (Real.sin w.re)]
/-- Uniform horizontal-strip sine kernel bound: $\lVert \sin(z u) \rVert \le \cosh(\mathrm{Im}\,z)$
for $u \in [-1, 1]$. -/
theorem norm_sin_mul_le_cosh (z : ℂ) {u : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1) :
    ‖sin (z * u)‖ ≤ Real.cosh z.im :=
  norm_trig_le_cosh_aux z hu sin fun w ↦ by
    rw [norm_sin_sq_eq]; nlinarith [Real.sin_sq_add_cos_sq w.re, Real.cosh_sq w.im,
      sq_nonneg (Real.cos w.re)]
/-- Uniform horizontal-strip bound for $u\,j_0(z u)$: $\lVert u\, j_0(z u) \rVert \le
\cosh(\mathrm{Im}\,z)$ for $u \in [-1, 1]$. -/
theorem norm_mul_sphericalBesselJ_zero_le_cosh (z : ℂ) {u : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1) :
    ‖(u : ℂ) * sphericalBesselJ 0 (z * u)‖ ≤ Real.cosh z.im := by
  have hbg := Polynomial.integral_cos_mul_legendre_even 0 (z * u)
  simp only [Nat.mul_zero, pow_zero, Polynomial.legendre_zero, Polynomial.eval_one, ofReal_one,
    mul_one] at hbg
  have hj0 : 2 * ‖sphericalBesselJ 0 (z * u)‖ ≤ 2 * Real.cosh z.im := by
    rw [show (2 : ℝ) * ‖sphericalBesselJ 0 (z * u)‖ = ‖(2 : ℂ) * sphericalBesselJ 0 (z * u)‖ by
      rw [norm_mul, norm_ofNat], ← hbg]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const fun v hv ↦ ?_).trans_eq (by ring)
    rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hv
    have huv : u * v ∈ Set.Icc (-1 : ℝ) 1 := Set.mem_Icc.mpr <| abs_le.mp <| by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨hv.1.le, hv.2⟩) (abs_nonneg u)).trans
        ((mul_one |u|).trans_le (abs_le.mpr hu))
    simpa only [ofReal_mul, ← mul_assoc] using norm_cos_mul_le_cosh z huv
  rw [norm_mul, norm_real, Real.norm_eq_abs]
  exact (mul_le_mul (abs_le.mpr hu) (by linarith) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

end Complex

namespace MeasureTheory

/-! ### Legendre moments, parity projections, Parseval identity, and strip/imaginary bounds -/

/-- The $n$-th Legendre moment $\mu_n(g) = \int_{-1}^1 g(t) P_n(t)\,dt$. -/
def legendreMoment (g : ℝ → ℝ) (n : ℕ) : ℝ :=
  ∫ t in (-1 : ℝ)..1, g t * (Polynomial.legendre n).eval t
lemma legendreMoment_def (g : ℝ → ℝ) (n : ℕ) :
    legendreMoment g n = ∫ t in (-1 : ℝ)..1, g t * (Polynomial.legendre n).eval t := rfl
/-- The normalized $n$-th Legendre Fourier coefficient $c_n(g) = \frac{2n + 1}{2}\mu_n(g)$. -/
def legendreFourCoeff (g : ℝ → ℝ) (n : ℕ) : ℝ := ((2 * (n : ℝ) + 1) / 2) * legendreMoment g n
lemma legendreFourCoeff_def (g : ℝ → ℝ) (n : ℕ) :
    legendreFourCoeff g n = ((2 * (n : ℝ) + 1) / 2) * legendreMoment g n := rfl
/-- Even reflection part $g_{\mathrm{even}}(u) = \frac{1}{2}(g(u) + g(-u))$. -/
def legendreEvenPart (g : ℝ → ℝ) (u : ℝ) : ℝ := (g u + g (-u)) / 2
lemma legendreEvenPart_def (g : ℝ → ℝ) (u : ℝ) : legendreEvenPart g u = (g u + g (-u)) / 2 := rfl
/-- Odd reflection part $g_{\mathrm{odd}}(u) = \frac{1}{2}(g(u) - g(-u))$. -/
def legendreOddPart (g : ℝ → ℝ) (u : ℝ) : ℝ := (g u - g (-u)) / 2
lemma legendreOddPart_def (g : ℝ → ℝ) (u : ℝ) : legendreOddPart g u = (g u - g (-u)) / 2 := rfl
/-- Orthogonal projection $\Pi_N^{\mathrm{even}} g$ onto $\mathrm{span}\{P_{2n} : n \le N\}$. -/
def legendreEvenProj (N : ℕ) (g : ℝ → ℝ) (u : ℝ) : ℝ := ∑ n ∈ Finset.range (N + 1),
    ((4 * (n : ℝ) + 1) / 2) * legendreMoment g (2 * n) * (Polynomial.legendre (2 * n)).eval u
lemma legendreEvenProj_def (N : ℕ) (g : ℝ → ℝ) (u : ℝ) : legendreEvenProj N g u =
    ∑ n ∈ Finset.range (N + 1), ((4 * (n : ℝ) + 1) / 2) * legendreMoment g (2 * n) *
      (Polynomial.legendre (2 * n)).eval u := rfl
/-- Orthogonal projection $\Pi_N^{\mathrm{odd}} g$ onto $\mathrm{span}\{P_{2n+1} : n \le N\}$. -/
def legendreOddProj (N : ℕ) (g : ℝ → ℝ) (u : ℝ) : ℝ := ∑ n ∈ Finset.range (N + 1),
    ((4 * (n : ℝ) + 3) / 2) * legendreMoment g (2 * n + 1) *
      (Polynomial.legendre (2 * n + 1)).eval u
lemma legendreOddProj_def (N : ℕ) (g : ℝ → ℝ) (u : ℝ) : legendreOddProj N g u =
    ∑ n ∈ Finset.range (N + 1), ((4 * (n : ℝ) + 3) / 2) * legendreMoment g (2 * n + 1) *
      (Polynomial.legendre (2 * n + 1)).eval u := rfl
/-- Even $L^2(-1, 1)$ projection tail norm $\varepsilon_N^{\mathrm{even}}(g) = \lVert
g_{\mathrm{even}} - \Pi_N^{\mathrm{even}} g \rVert$. -/
def legendreEvenTail (N : ℕ) (g : ℝ → ℝ) : ℝ :=
  Real.sqrt (∫ u in Set.Ioo (-1 : ℝ) 1, (legendreEvenPart g u - legendreEvenProj N g u) ^ 2)
lemma legendreEvenTail_def (N : ℕ) (g : ℝ → ℝ) : legendreEvenTail N g =
    Real.sqrt (∫ u in Set.Ioo (-1 : ℝ) 1,
      (legendreEvenPart g u - legendreEvenProj N g u) ^ 2) := rfl
/-- Odd $L^2(-1, 1)$ projection tail norm $\varepsilon_N^{\mathrm{odd}}(g) = \lVert g_{\mathrm{odd}}
- \Pi_N^{\mathrm{odd}} g \rVert$. -/
def legendreOddTail (N : ℕ) (g : ℝ → ℝ) : ℝ :=
  Real.sqrt (∫ u in Set.Ioo (-1 : ℝ) 1, (legendreOddPart g u - legendreOddProj N g u) ^ 2)
lemma legendreOddTail_def (N : ℕ) (g : ℝ → ℝ) : legendreOddTail N g =
    Real.sqrt (∫ u in Set.Ioo (-1 : ℝ) 1, (legendreOddPart g u - legendreOddProj N g u) ^ 2) := rfl
@[simp] theorem legendreMoment_zero (n : ℕ) : legendreMoment (fun _ ↦ 0) n = 0 := by
  simp [legendreMoment_def]
@[simp] theorem legendreFourCoeff_zero (n : ℕ) : legendreFourCoeff (fun _ ↦ 0) n = 0 := by
  simp [legendreFourCoeff_def]
@[simp] theorem legendreEvenPart_zero (u : ℝ) : legendreEvenPart (fun _ ↦ 0) u = 0 := by
  simp [legendreEvenPart_def]
@[simp] theorem legendreOddPart_zero (u : ℝ) : legendreOddPart (fun _ ↦ 0) u = 0 := by
  simp [legendreOddPart_def]
@[simp] theorem legendreEvenProj_zero_fun (N : ℕ) (u : ℝ) :
    legendreEvenProj N (fun _ ↦ 0) u = 0 := by simp [legendreEvenProj_def]
@[simp] theorem legendreOddProj_zero_fun (N : ℕ) (u : ℝ) :
    legendreOddProj N (fun _ ↦ 0) u = 0 := by simp [legendreOddProj_def]
theorem legendreEvenTail_nonneg (N : ℕ) (g : ℝ → ℝ) : 0 ≤ legendreEvenTail N g := Real.sqrt_nonneg _
theorem legendreOddTail_nonneg (N : ℕ) (g : ℝ → ℝ) : 0 ≤ legendreOddTail N g := Real.sqrt_nonneg _
private lemma continuous_legendre_eval (k : ℕ) :
    Continuous fun t : ℝ ↦ (Polynomial.legendre k).eval t :=
  continuous_iff_continuousAt.mpr fun t ↦ ((Polynomial.legendre k).hasDerivAt t).continuousAt
private lemma intervalIntegrable_Ioo_of_memLp {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (hf : MemLp f 2 (volume.restrict (Set.Ioo (-1 : ℝ) 1))) :
    IntervalIntegrable f volume (-1) 1 := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioo (-1 : ℝ) 1)) := ⟨by simp⟩
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).2 (hf.integrable one_le_two)
private lemma intervalIntegrable_mul_legendre {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Set.Ioo (-1 : ℝ) 1))) (n : ℕ) :
    IntervalIntegrable (fun t : ℝ ↦ g t * (Polynomial.legendre n).eval t) volume (-1) 1 :=
  (intervalIntegrable_Ioo_of_memLp hg).mul_continuousOn (continuous_legendre_eval n).continuousOn
private lemma continuous_legendreEvenProj (N : ℕ) (g : ℝ → ℝ) : Continuous (legendreEvenProj N g) :=
  continuous_finsetSum _ fun n _ ↦ continuous_const.mul (continuous_legendre_eval (2 * n))
private lemma continuous_legendreOddProj (N : ℕ) (g : ℝ → ℝ) : Continuous (legendreOddProj N g) :=
  continuous_finsetSum _ fun n _ ↦ continuous_const.mul (continuous_legendre_eval (2 * n + 1))
private lemma memLp_of_continuous_Ioo {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (hf : Continuous f) : MemLp f 2 (volume.restrict (Set.Ioo (-1 : ℝ) 1)) := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioo (-1 : ℝ) 1)) := ⟨by simp⟩
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  exact (memLp_top_of_bound hf.aestronglyMeasurable C
    ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦
      hC x (Ioo_subset_Icc_self hx))).mono_exponent le_top
private lemma measurePreserving_neg_Ioo :
    MeasurePreserving (Neg.neg : ℝ → ℝ) (volume.restrict (Set.Ioo (-1 : ℝ) 1))
      (volume.restrict (Set.Ioo (-1 : ℝ) 1)) := by
  have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Ioo (-1 : ℝ) 1 = Set.Ioo (-1 : ℝ) 1 := by
    ext u; simp [Set.mem_Ioo, neg_lt]
  refine ⟨measurable_neg, ?_⟩
  nth_rw 1 [← hpre]
  rw [← Measure.restrict_map measurable_neg measurableSet_Ioo,
    (Measure.measurePreserving_neg (volume : Measure ℝ)).map_eq]
private lemma memLp_evenPart {g : ℝ → ℝ} (hg : MemLp g 2 (volume.restrict (Set.Ioo (-1 : ℝ) 1))) :
    MemLp (legendreEvenPart g) 2 (volume.restrict (Set.Ioo (-1 : ℝ) 1)) :=
  ((hg.add (hg.comp_measurePreserving measurePreserving_neg_Ioo)).const_mul (2 : ℝ)⁻¹).ae_eq <|
    Eventually.of_forall fun u ↦ by dsimp [legendreEvenPart]; ring
private lemma memLp_oddPart {g : ℝ → ℝ} (hg : MemLp g 2 (volume.restrict (Set.Ioo (-1 : ℝ) 1))) :
    MemLp (legendreOddPart g) 2 (volume.restrict (Set.Ioo (-1 : ℝ) 1)) :=
  ((hg.sub (hg.comp_measurePreserving measurePreserving_neg_Ioo)).const_mul (2 : ℝ)⁻¹).ae_eq <|
    Eventually.of_forall fun u ↦ by dsimp [legendreOddPart]; ring
private lemma assocLegendreOrthonormal_zero_eq (n : ℕ) (x : ℝ) :
    SphericalHarmonic.assocLegendreOrthonormal 0 n x =
      Real.sqrt ((2 * (n : ℝ) + 1) / 2) * (Polynomial.legendre n).eval x := by
  rw [SphericalHarmonic.assocLegendreOrthonormal_def, Int.natAbs_zero, zero_add,
    SphericalHarmonic.normFactor_zero_right, Real.assocLegendre_zero_right,
    ← Real.sqrt_mul (by positivity)]
  congr 2
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]; ring
/-- **Legendre Parseval identity** on $(-1, 1)$: $\int_{-1}^1 g(u)^2\,du = \sum_{n=0}^\infty
\frac{2n+1}{2} \mu_n(g)^2$ for every $g \in L^2(-1, 1)$. -/
theorem hasSum_legendreMoment_sq {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Set.Ioo (-1 : ℝ) 1))) :
    HasSum (fun n : ℕ ↦ ((2 * (n : ℝ) + 1) / 2) * (legendreMoment g n) ^ 2)
      (∫ u in Set.Ioo (-1 : ℝ) 1, (g u) ^ 2) := by
  let μ := volume.restrict (Set.Ioo (-1 : ℝ) 1)
  let b := SphericalHarmonic.assocLegendreHilbertBasis 0
  have hgC : MemLp (fun u : ℝ ↦ (g u : ℂ)) 2 μ := hg.ofReal
  let G : Lp ℂ 2 μ := hgC.toLp _
  have hnorm : ‖G‖ ^ 2 = ∫ u in Set.Ioo (-1 : ℝ) 1, (g u) ^ 2 := by
    rw [MemLp.norm_toLp_sq hgC]
    exact integral_congr_ae (Eventually.of_forall fun u ↦ by simp [Complex.norm_real, sq_abs])
  have hinner (n : ℕ) : @inner ℂ _ _ (b n) G =
      ((Real.sqrt ((2 * (n : ℝ) + 1) / 2) * legendreMoment g n : ℝ) : ℂ) := by
    let c : ℝ := Real.sqrt ((2 * (n : ℝ) + 1) / 2)
    rw [show b n = SphericalHarmonic.assocLegendreModeLp 0 n from
        congr_fun (SphericalHarmonic.coe_assocLegendreHilbertBasis 0) n, L2.inner_def]
    have hcoe := (SphericalHarmonic.coeFn_assocLegendreModeLp 0 n).and hgC.coeFn_toLp
    rw [integral_congr_ae (hcoe.mono fun u ⟨h1, h2⟩ ↦ show @inner ℂ _ _
          (SphericalHarmonic.assocLegendreModeLp 0 n u) (G u) =
          (((g u * (c * (Polynomial.legendre n).eval u) : ℝ) : ℂ)) by
        rw [h1, h2, RCLike.inner_apply, Complex.conj_ofReal, assocLegendreOrthonormal_zero_eq]
        push_cast; ring)]
    have hreal : (∫ a, (((g a * (c * (Polynomial.legendre n).eval a) : ℝ) : ℂ)) ∂μ) =
        ((∫ a, g a * (c * (Polynomial.legendre n).eval a) ∂μ : ℝ) : ℂ) := integral_ofReal
    rw [hreal, show μ = volume.restrict (Set.Ioo (-1 : ℝ) 1) from rfl,
      ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      show (fun u : ℝ ↦ g u * (c * (Polynomial.legendre n).eval u)) =
        fun u ↦ c * (g u * (Polynomial.legendre n).eval u) by ext u; ring,
      intervalIntegral.integral_const_mul, ← legendreMoment_def]
  have hhs := (Complex.reCLM.hasSum (b.hasSum_inner_mul_inner G G)).congr_fun fun n ↦ by
    have hconj : @inner ℂ _ _ G (b n) = star (@inner ℂ _ _ (b n) G) := (inner_conj_symm _ _).symm
    rw [Complex.reCLM_apply, hconj, hinner n, Complex.star_def, Complex.conj_ofReal,
      ← Complex.ofReal_mul, Complex.ofReal_re, ← sq, mul_pow, Real.sq_sqrt (by positivity)]
  have hGG : Complex.reCLM (@inner ℂ _ _ G G) = ‖G‖ ^ 2 := by
    rw [Complex.reCLM_apply]; exact inner_self_eq_norm_sq (𝕜 := ℂ) G
  rwa [hGG, hnorm] at hhs
private lemma legendreMoment_neg_fun (g : ℝ → ℝ) (k : ℕ) :
    legendreMoment (fun u ↦ g (-u)) k = (-1 : ℝ) ^ k * legendreMoment g k := by
  have h := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1)
    (fun t ↦ g (-t) * (Polynomial.legendre k).eval t)
  simp only [neg_neg, Polynomial.legendre_eval_neg] at h
  rw [legendreMoment_def, legendreMoment_def, ← h, ← intervalIntegral.integral_const_mul]
  congr 1; ext t; ring
private lemma legendreMoment_parityPart {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Set.Ioo (-1 : ℝ) 1))) (s : ℝ) (k : ℕ) :
    legendreMoment (fun u ↦ (g u + s * g (-u)) / 2) k =
      ((1 + s * (-1 : ℝ) ^ k) / 2) * legendreMoment g k := by
  have hgn : IntervalIntegrable (fun t : ℝ ↦ g (-t) * (Polynomial.legendre k).eval t)
      volume (-1) 1 :=
    intervalIntegrable_mul_legendre (hg.comp_measurePreserving measurePreserving_neg_Ioo) k
  rw [legendreMoment_def, show (fun t : ℝ ↦ ((g t + s * g (-t)) / 2) *
        (Polynomial.legendre k).eval t) =
      fun t ↦ (2 : ℝ)⁻¹ * (g t * (Polynomial.legendre k).eval t +
        s * (g (-t) * (Polynomial.legendre k).eval t)) by ext t; ring,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (μ := volume) (intervalIntegrable_mul_legendre hg k)
      (hgn.const_mul s),
    intervalIntegral.integral_const_mul, ← legendreMoment_def, ← legendreMoment_def,
    legendreMoment_neg_fun]
  ring
private lemma legendreEvenPart_eq (g : ℝ → ℝ) :
    legendreEvenPart g = fun u ↦ (g u + 1 * g (-u)) / 2 := by ext u; simp [legendreEvenPart_def]
private lemma legendreOddPart_eq (g : ℝ → ℝ) :
    legendreOddPart g = fun u ↦ (g u + (-1) * g (-u)) / 2 := by
  ext u; simp [legendreOddPart_def]; ring
private lemma legendreMoment_evenPart_even {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Set.Ioo (-1 : ℝ) 1))) (n : ℕ) :
    legendreMoment (legendreEvenPart g) (2 * n) = legendreMoment g (2 * n) := by
  rw [legendreEvenPart_eq, legendreMoment_parityPart hg 1 (2 * n), pow_mul, neg_one_sq, one_pow]
  ring
private lemma legendreMoment_evenPart_odd {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Set.Ioo (-1 : ℝ) 1))) (n : ℕ) :
    legendreMoment (legendreEvenPart g) (2 * n + 1) = 0 := by
  rw [legendreEvenPart_eq, legendreMoment_parityPart hg 1 (2 * n + 1), pow_add, pow_mul,
    neg_one_sq, one_pow, pow_one]; ring
private lemma legendreMoment_oddPart_even {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Set.Ioo (-1 : ℝ) 1))) (n : ℕ) :
    legendreMoment (legendreOddPart g) (2 * n) = 0 := by
  rw [legendreOddPart_eq, legendreMoment_parityPart hg (-1) (2 * n), pow_mul, neg_one_sq, one_pow]
  ring
private lemma legendreMoment_oddPart_odd {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Set.Ioo (-1 : ℝ) 1))) (n : ℕ) :
    legendreMoment (legendreOddPart g) (2 * n + 1) = legendreMoment g (2 * n + 1) := by
  rw [legendreOddPart_eq, legendreMoment_parityPart hg (-1) (2 * n + 1), pow_add, pow_mul,
    neg_one_sq, one_pow, pow_one]; ring
private lemma legendreMoment_sub_of_memLp {f h : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Ioo (-1 : ℝ) 1)))
    (hh : MemLp h 2 (volume.restrict (Set.Ioo (-1 : ℝ) 1))) (k : ℕ) :
    legendreMoment (f - h) k = legendreMoment f k - legendreMoment h k := by
  rw [legendreMoment_def, legendreMoment_def, legendreMoment_def,
    show (fun t : ℝ ↦ (f - h) t * (Polynomial.legendre k).eval t) =
      fun t ↦ f t * (Polynomial.legendre k).eval t - h t * (Polynomial.legendre k).eval t by
      ext t; simp [Pi.sub_apply]; ring]
  exact intervalIntegral.integral_sub (intervalIntegrable_mul_legendre hf k)
    (intervalIntegrable_mul_legendre hh k)
private lemma legendreMoment_proj_aux (N : ℕ) (g : ℝ → ℝ) (p : ℕ) (hp : p ≤ 1) (k : ℕ) :
    legendreMoment (fun u ↦ ∑ n ∈ Finset.range (N + 1),
        ((2 * ((2 * n + p : ℕ) : ℝ) + 1) / 2) * legendreMoment g (2 * n + p) *
          (Polynomial.legendre (2 * n + p)).eval u) k =
      if k % 2 = p ∧ k / 2 ≤ N then legendreMoment g k else 0 := by
  have hsum_int := intervalIntegral.integral_finsetSum (a := (-1 : ℝ)) (b := 1) (μ := volume)
    (s := Finset.range (N + 1))
    (f := fun n t ↦ (((2 * ((2 * n + p : ℕ) : ℝ) + 1) / 2) * legendreMoment g (2 * n + p)) *
      ((Polynomial.legendre (2 * n + p)).eval t * (Polynomial.legendre k).eval t))
    fun n _ ↦ Continuous.intervalIntegrable (continuous_const.mul
      ((continuous_legendre_eval (2 * n + p)).mul (continuous_legendre_eval k))) (-1) 1
  rw [legendreMoment_def, show (fun t : ℝ ↦ (∑ n ∈ Finset.range (N + 1),
          ((2 * ((2 * n + p : ℕ) : ℝ) + 1) / 2) * legendreMoment g (2 * n + p) *
            (Polynomial.legendre (2 * n + p)).eval t) * (Polynomial.legendre k).eval t) =
      fun t ↦ ∑ n ∈ Finset.range (N + 1),
        (((2 * ((2 * n + p : ℕ) : ℝ) + 1) / 2) * legendreMoment g (2 * n + p)) *
          ((Polynomial.legendre (2 * n + p)).eval t * (Polynomial.legendre k).eval t) by
      ext t; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, hsum_int]
  simp_rw [intervalIntegral.integral_const_mul, Polynomial.integral_legendre_mul_legendre]
  split_ifs with hcond
  · rcases hcond with ⟨hm, hle⟩
    have hk : 2 * (k / 2) + p = k := by
      omega
    rw [Finset.sum_eq_single (k / 2) (fun n _ hne ↦ by simp [show 2 * n + p ≠ k by omega])
      (fun hmem ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)) hmem)]
    simp only [hk, ↓reduceIte]
    have hpos : (2 * (k : ℝ) + 1) ≠ 0 := by
      positivity
    field_simp [hpos]
  · refine Finset.sum_eq_zero fun n hn ↦ ?_
    have hn' : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    simp [show 2 * n + p ≠ k by omega]
private lemma legendreEvenProj_eq (N : ℕ) (g : ℝ → ℝ) : legendreEvenProj N g = fun u ↦
    ∑ n ∈ Finset.range (N + 1), ((2 * ((2 * n + 0 : ℕ) : ℝ) + 1) / 2) *
      legendreMoment g (2 * n + 0) * (Polynomial.legendre (2 * n + 0)).eval u := by
  ext u; simp only [legendreEvenProj_def, Nat.add_zero]
  exact Finset.sum_congr rfl fun n _ ↦ by push_cast; ring
private lemma legendreOddProj_eq (N : ℕ) (g : ℝ → ℝ) : legendreOddProj N g = fun u ↦
    ∑ n ∈ Finset.range (N + 1), ((2 * ((2 * n + 1 : ℕ) : ℝ) + 1) / 2) *
      legendreMoment g (2 * n + 1) * (Polynomial.legendre (2 * n + 1)).eval u := by
  ext u; simp only [legendreOddProj_def]; exact Finset.sum_congr rfl fun n _ ↦ by push_cast; ring
private lemma legendreMoment_legendreEvenProj (N : ℕ) (g : ℝ → ℝ) (k : ℕ) :
    legendreMoment (legendreEvenProj N g) k =
      if k % 2 = 0 ∧ k / 2 ≤ N then legendreMoment g k else 0 := by
  rw [legendreEvenProj_eq]; exact legendreMoment_proj_aux N g 0 (by omega) k
private lemma legendreMoment_legendreOddProj (N : ℕ) (g : ℝ → ℝ) (k : ℕ) :
    legendreMoment (legendreOddProj N g) k =
      if k % 2 = 1 ∧ k / 2 ≤ N then legendreMoment g k else 0 := by
  rw [legendreOddProj_eq]; exact legendreMoment_proj_aux N g 1 le_rfl k
private lemma hasSum_even_sub_of_odd_zero {f : ℕ → ℝ} {S : ℝ} (hS : HasSum f S)
    (hodd : ∀ n : ℕ, f (2 * n + 1) = 0) : HasSum (fun n : ℕ ↦ f (2 * n)) S := by
  have hev := (hS.summable.comp_injective (mul_right_injective₀ two_ne_zero)).hasSum
  have htot := hev.even_add_odd (hasSum_zero.congr_fun hodd); rw [add_zero] at htot
  rwa [htot.unique hS] at hev
private lemma hasSum_odd_sub_of_even_zero {f : ℕ → ℝ} {S : ℝ} (hS : HasSum f S)
    (heven : ∀ n : ℕ, f (2 * n) = 0) : HasSum (fun n : ℕ ↦ f (2 * n + 1)) S := by
  have hodd := (hS.summable.comp_injective
    ((add_left_injective 1).comp (mul_right_injective₀ two_ne_zero))).hasSum
  have htot := (hasSum_zero.congr_fun heven).even_add_odd hodd; rw [zero_add] at htot
  rwa [htot.unique hS] at hodd
/-- Even Parseval series: $\int_{-1}^1 g_{\mathrm{even}}(u)^2\,du = \sum_{n=0}^\infty \frac{4n +
1}{2}\mu_{2n}(g)^2$. -/
theorem hasSum_legendreMoment_even_sq {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Set.Ioo (-1 : ℝ) 1))) :
    HasSum (fun n : ℕ ↦ ((4 * (n : ℝ) + 1) / 2) * (legendreMoment g (2 * n)) ^ 2)
      (∫ u in Set.Ioo (-1 : ℝ) 1, (legendreEvenPart g u) ^ 2) := by
  refine (hasSum_even_sub_of_odd_zero (hasSum_legendreMoment_sq (memLp_evenPart hg))
    fun n ↦ by simp [legendreMoment_evenPart_odd hg n]).congr_fun fun n ↦ ?_
  rw [legendreMoment_evenPart_even hg n]; push_cast; ring
/-- Odd Parseval series: $\int_{-1}^1 g_{\mathrm{odd}}(u)^2\,du = \sum_{n=0}^\infty \frac{4n +
3}{2}\mu_{2n+1}(g)^2$. -/
theorem hasSum_legendreMoment_odd_sq {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Set.Ioo (-1 : ℝ) 1))) :
    HasSum (fun n : ℕ ↦ ((4 * (n : ℝ) + 3) / 2) * (legendreMoment g (2 * n + 1)) ^ 2)
      (∫ u in Set.Ioo (-1 : ℝ) 1, (legendreOddPart g u) ^ 2) := by
  refine (hasSum_odd_sub_of_even_zero (hasSum_legendreMoment_sq (memLp_oddPart hg))
    fun n ↦ by simp [legendreMoment_oddPart_even hg n]).congr_fun fun n ↦ ?_
  rw [legendreMoment_oddPart_odd hg n]; push_cast; ring
private lemma hasSum_legendreTail_sq_aux (N p : ℕ) {g part proj : ℝ → ℝ}
    (hp : p ≤ 1) (hpart : MemLp part 2 (volume.restrict (Set.Ioo (-1 : ℝ) 1)))
    (hproj : Continuous proj)
    (hmom_part : ∀ n, legendreMoment part (2 * n + p) = legendreMoment g (2 * n + p))
    (hmom_other : ∀ n, legendreMoment part (2 * n + (1 - p)) = 0)
    (hmom_proj : ∀ k, legendreMoment proj k =
      if k % 2 = p ∧ k / 2 ≤ N then legendreMoment g k else 0) : HasSum (fun m : ℕ ↦
        ((2 * ((2 * (m + (N + 1)) + p : ℕ) : ℝ) + 1) / 2) *
          (legendreMoment g (2 * (m + (N + 1)) + p)) ^ 2)
      (∫ u in Set.Ioo (-1 : ℝ) 1, (part u - proj u) ^ 2) := by
  have hmem := hpart.sub (memLp_of_continuous_Ioo hproj)
  have htot := hasSum_legendreMoment_sq hmem
  have hsub (k : ℕ) := legendreMoment_sub_of_memLp hpart (memLp_of_continuous_Ioo hproj) k
  have hs : HasSum (fun n : ℕ ↦
      ((2 * ((2 * n + p : ℕ) : ℝ) + 1) / 2) * (legendreMoment (part - proj) (2 * n + p)) ^ 2)
      (∫ u in Set.Ioo (-1 : ℝ) 1, (part u - proj u) ^ 2) := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hp with rfl | rfl
    · simpa [Pi.sub_apply] using hasSum_even_sub_of_odd_zero htot fun n ↦ by
        rw [hsub, show 2 * n + 1 = 2 * n + (1 - 0) by omega, hmom_other n, hmom_proj]; simp
    · simpa [Pi.sub_apply] using hasSum_odd_sub_of_even_zero htot fun n ↦ by
        rw [hsub, show 2 * n = 2 * n + (1 - 1) by omega, hmom_other n, hmom_proj]; simp
  have hzero : ∀ n ∈ Finset.range (N + 1), ((2 * ((2 * n + p : ℕ) : ℝ) + 1) / 2) *
        (legendreMoment (part - proj) (2 * n + p)) ^ 2 = 0 := fun n hn ↦ by
    have hn' : (2 * n + p) % 2 = p ∧ (2 * n + p) / 2 ≤ N :=
      ⟨by omega, by have := Finset.mem_range.mp hn; omega⟩
    rw [hsub, hmom_part n, hmom_proj]; simp [hn']
  have htail := (hasSum_nat_add_iff' (N + 1)).mpr hs
  rw [Finset.sum_eq_zero hzero, sub_zero] at htail
  refine htail.congr_fun fun m ↦ ?_
  rw [hsub, hmom_part, hmom_proj]
  split_ifs with hc
  · omega
  · ring
/-- Tail Parseval series for `legendreEvenTail`: $(\varepsilon_N^{\mathrm{even}}(g))^2 =
\sum_{n=N+1}^\infty \frac{4n + 1}{2}\mu_{2n}(g)^2$. -/
theorem hasSum_legendreEvenTail_sq (N : ℕ) {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Set.Ioo (-1 : ℝ) 1))) : HasSum (fun m : ℕ ↦
        ((4 * ((m + (N + 1) : ℕ) : ℝ) + 1) / 2) * (legendreMoment g (2 * (m + (N + 1)))) ^ 2)
      ((legendreEvenTail N g) ^ 2) := by
  rw [legendreEvenTail_def, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
  refine (hasSum_legendreTail_sq_aux N 0 (by omega) (memLp_evenPart hg)
    (continuous_legendreEvenProj N g) (legendreMoment_evenPart_even hg)
    (legendreMoment_evenPart_odd hg) (legendreMoment_legendreEvenProj N g)).congr_fun fun m ↦ ?_
  simp only [Nat.add_zero]; push_cast; ring
/-- Tail Parseval series for `legendreOddTail`: $(\varepsilon_N^{\mathrm{odd}}(g))^2 =
\sum_{n=N+1}^\infty \frac{4n + 3}{2}\mu_{2n+1}(g)^2$. -/
theorem hasSum_legendreOddTail_sq (N : ℕ) {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Set.Ioo (-1 : ℝ) 1))) : HasSum (fun m : ℕ ↦
        ((4 * ((m + (N + 1) : ℕ) : ℝ) + 3) / 2) * (legendreMoment g (2 * (m + (N + 1)) + 1)) ^ 2)
      ((legendreOddTail N g) ^ 2) := by
  rw [legendreOddTail_def, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
  refine (hasSum_legendreTail_sq_aux N 1 le_rfl (memLp_oddPart hg)
    (continuous_legendreOddProj N g) (legendreMoment_oddPart_odd hg)
    (legendreMoment_oddPart_even hg) (legendreMoment_legendreOddProj N g)).congr_fun fun m ↦ ?_
  push_cast; ring
private lemma tendsto_tail_of_hasSum {a tail : ℕ → ℝ} {S : ℝ} (ha : HasSum a S)
    (htail_nn : ∀ N, 0 ≤ tail N) (htail_hs : ∀ N, HasSum (fun m ↦ a (m + (N + 1))) ((tail N) ^ 2)) :
    Tendsto tail atTop (nhds 0) := by
  have hsq (N : ℕ) : (tail N) ^ 2 = S - ∑ n ∈ Finset.range (N + 1), a n := by
    linarith [((hasSum_nat_add_iff' (N + 1)).mpr ha).unique (htail_hs N)]
  have hsum : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range (N + 1), a n) atTop (nhds S) :=
    (tendsto_add_atTop_iff_nat 1).mpr ha.tendsto_sum_nat
  have htend_sq : Tendsto (fun N : ℕ ↦ (tail N) ^ 2) atTop (nhds 0) := by
    simpa only [sub_self, ← hsq] using (tendsto_const_nhds (x := S)).sub hsum
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp htend_sq
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun N ↦ Real.sqrt_sq (htail_nn N)
/-- $L^2$-convergence of the even Legendre tail. -/
theorem tendsto_legendreEvenTail {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Set.Ioo (-1 : ℝ) 1))) :
    Tendsto (fun N : ℕ ↦ legendreEvenTail N g) atTop (nhds 0) :=
  tendsto_tail_of_hasSum (hasSum_legendreMoment_even_sq hg) (legendreEvenTail_nonneg · g)
    (fun N ↦ hasSum_legendreEvenTail_sq N hg)
/-- $L^2$-convergence of the odd Legendre tail. -/
theorem tendsto_legendreOddTail {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Set.Ioo (-1 : ℝ) 1))) :
    Tendsto (fun N : ℕ ↦ legendreOddTail N g) atTop (nhds 0) :=
  tendsto_tail_of_hasSum (hasSum_legendreMoment_odd_sq hg) (legendreOddTail_nonneg · g)
    (fun N ↦ hasSum_legendreOddTail_sq N hg)

/-! ### Part (i): Exact orthogonal-projection partial-sum identities -/

private lemma integral_proj_mul_kernel (N : ℕ) (g : ℝ → ℝ) (p : ℕ) {K : ℝ → ℂ} (hK : Continuous K)
    {B : ℕ → ℂ} (hbg : ∀ n, (∫ u in (-1 : ℝ)..1,
      K u * (((Polynomial.legendre (2 * n + p)).eval u : ℝ) : ℂ)) = 2 * (-1 : ℂ) ^ n * B n) :
    (∫ u in (-1 : ℝ)..1, ((∑ n ∈ Finset.range (N + 1),
          ((2 * ((2 * n + p : ℕ) : ℝ) + 1) / 2) * legendreMoment g (2 * n + p) *
            (Polynomial.legendre (2 * n + p)).eval u : ℝ) : ℂ) * K u) = ∑ n ∈ Finset.range (N + 1),
        (-1 : ℂ) ^ n * (2 * ((2 * n + p : ℕ) : ℂ) + 1) * (legendreMoment g (2 * n + p) : ℂ) *
          B n := by
  let f : ℕ → ℝ → ℂ := fun n u ↦
    ((((2 * ((2 * n + p : ℕ) : ℝ) + 1) / 2) * legendreMoment g (2 * n + p) : ℝ) : ℂ) *
      (K u * (((Polynomial.legendre (2 * n + p)).eval u : ℝ) : ℂ))
  have hsum_int := intervalIntegral.integral_finsetSum (a := (-1 : ℝ)) (b := 1) (μ := volume)
    (s := Finset.range (N + 1)) (f := f) fun n _ ↦ Continuous.intervalIntegrable
      (continuous_const.mul (hK.mul (Complex.continuous_ofReal.comp
        (continuous_legendre_eval (2 * n + p))))) (-1) 1
  rw [show (fun u : ℝ ↦ ((∑ n ∈ Finset.range (N + 1), ((2 * ((2 * n + p : ℕ) : ℝ) + 1) / 2) *
          legendreMoment g (2 * n + p) * (Polynomial.legendre (2 * n + p)).eval u : ℝ) : ℂ) *
        K u) = fun u ↦ ∑ n ∈ Finset.range (N + 1), f n u by
      ext u; simp only [f, Complex.ofReal_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun n _ ↦ by push_cast; ring, hsum_int]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  dsimp only [f]; rw [intervalIntegral.integral_const_mul, hbg n]; push_cast; ring
/-- Exact even cosine orthogonal-projection partial-sum formula. -/
theorem integral_legendreEvenProj_mul_cos (N : ℕ) (g : ℝ → ℝ) (z : ℂ) :
    (∫ u in (-1 : ℝ)..1, (legendreEvenProj N g u : ℂ) * Complex.cos (z * u)) =
      ∑ n ∈ Finset.range (N + 1), (-1 : ℂ) ^ n * (4 * (n : ℂ) + 1) *
        (legendreMoment g (2 * n) : ℂ) * Complex.sphericalBesselJ (2 * n) z := by
  have h := integral_proj_mul_kernel N g 0
    (by fun_prop : Continuous fun u : ℝ ↦ Complex.cos (z * u))
    (fun n ↦ Polynomial.integral_cos_mul_legendre_even n z)
  rw [show (fun u : ℝ ↦ (legendreEvenProj N g u : ℂ) * Complex.cos (z * u)) = _ by
      ext u; rw [legendreEvenProj_eq], h]
  exact Finset.sum_congr rfl fun n _ ↦ by simp only [Nat.add_zero]; push_cast; ring
/-- Exact odd sine orthogonal-projection partial-sum formula. -/
theorem integral_legendreOddProj_mul_sin (N : ℕ) (g : ℝ → ℝ) (z : ℂ) :
    (∫ u in (-1 : ℝ)..1, (legendreOddProj N g u : ℂ) * Complex.sin (z * u)) =
      ∑ n ∈ Finset.range (N + 1), (-1 : ℂ) ^ n * (4 * (n : ℂ) + 3) *
        (legendreMoment g (2 * n + 1) : ℂ) * Complex.sphericalBesselJ (2 * n + 1) z := by
  have h := integral_proj_mul_kernel N g 1
    (by fun_prop : Continuous fun u : ℝ ↦ Complex.sin (z * u))
    (fun n ↦ Polynomial.integral_sin_mul_legendre_odd n z)
  rw [show (fun u : ℝ ↦ (legendreOddProj N g u : ℂ) * Complex.sin (z * u)) = _ by
      ext u; rw [legendreOddProj_eq], h]
  exact Finset.sum_congr rfl fun n _ ↦ by push_cast; ring
/-- Exact odd divided spherical Bessel orthogonal-projection partial-sum formula. -/
theorem integral_legendreOddProj_mul_sphericalBesselJ_zero (N : ℕ) (g : ℝ → ℝ) (z : ℂ) :
    (∫ u in (-1 : ℝ)..1,
        (legendreOddProj N g u : ℂ) * ((u : ℂ) * Complex.sphericalBesselJ 0 (z * u))) =
      ∑ n ∈ Finset.range (N + 1), (-1 : ℂ) ^ n * (4 * (n : ℂ) + 3) *
        (legendreMoment g (2 * n + 1) : ℂ) * Complex.dividedSphericalBesselJ (2 * n) z := by
  have h := integral_proj_mul_kernel N g 1
    (by fun_prop : Continuous fun u : ℝ ↦ (u : ℂ) * Complex.sphericalBesselJ 0 (z * u))
    (fun n ↦ Polynomial.integral_mul_sphericalBesselJ_zero_mul_legendre_odd n z)
  rw [show (fun u : ℝ ↦ (legendreOddProj N g u : ℂ) *
        ((u : ℂ) * Complex.sphericalBesselJ 0 (z * u))) = _ by ext u; rw [legendreOddProj_eq], h]
  exact Finset.sum_congr rfl fun n _ ↦ by push_cast; ring

/-! ### Part (ii): Horizontal-strip remainder bounds -/

private lemma norm_integral_ofReal_mul_le {f : ℝ → ℝ} {K : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Set.Ioo (-1 : ℝ) 1))) (hK : Continuous K) :
    ‖∫ u in (-1 : ℝ)..1, (f u : ℂ) * K u‖ ≤ Real.sqrt (∫ u in Set.Ioo (-1 : ℝ) 1, (f u) ^ 2) *
        Real.sqrt (∫ u in Set.Ioo (-1 : ℝ) 1, ‖K u‖ ^ 2) := by
  let μ := volume.restrict (Set.Ioo (-1 : ℝ) 1)
  have hKm : MemLp K 2 μ := memLp_of_continuous_Ioo hK
  have hle : ‖∫ u in (-1 : ℝ)..1, (f u : ℂ) * K u‖ ≤ ∫ u, ‖f u‖ * ‖K u‖ ∂μ := by
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), integral_Ioc_eq_integral_Ioo]
    exact (norm_integral_le_integral_norm _).trans_eq <|
      integral_congr_ae (Eventually.of_forall fun u ↦ by
        dsimp only; rw [norm_mul, Complex.norm_real])
  let F : Lp ℝ 2 μ := hf.norm.toLp (fun u ↦ ‖f u‖)
  let G : Lp ℝ 2 μ := hKm.norm.toLp (fun u ↦ ‖K u‖)
  have hcs : ∫ u, ‖f u‖ * ‖K u‖ ∂μ = @inner ℝ _ _ F G := by
    rw [L2.inner_def]
    refine integral_congr_ae ((hf.norm.coeFn_toLp.and hKm.norm.coeFn_toLp).mono fun u ⟨h1, h2⟩ ↦ ?_)
    change ‖f u‖ * ‖K u‖ = @inner ℝ _ _ (F u) (G u)
    rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
  have hF : ‖F‖ = Real.sqrt (∫ u in Set.Ioo (-1 : ℝ) 1, (f u) ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg F), MemLp.norm_toLp_sq hf.norm]
    congr 1; exact integral_congr_ae (Eventually.of_forall fun u ↦ by simp [sq_abs])
  have hG : ‖G‖ = Real.sqrt (∫ u in Set.Ioo (-1 : ℝ) 1, ‖K u‖ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg G), MemLp.norm_toLp_sq hKm.norm]
    congr 1; exact integral_congr_ae (Eventually.of_forall fun u ↦ by simp)
  exact ((hle.trans_eq hcs).trans (real_inner_le_norm F G)).trans_eq (by rw [hF, hG])
private lemma integral_parityPart_mul_of_sq_eq_one {g : ℝ → ℝ} {K : ℝ → ℂ} {s : ℝ}
    (hs : s ^ 2 = 1) (hg : MemLp g 2 (volume.restrict (Set.Ioo (-1 : ℝ) 1))) (hK : Continuous K)
    (hpar : ∀ u : ℝ, K (-u) = (s : ℂ) * K u) : (∫ u in (-1 : ℝ)..1, (g u : ℂ) * K u) =
      ∫ u in (-1 : ℝ)..1, (((g u + s * g (-u)) / 2 : ℝ) : ℂ) * K u := by
  have hgK : IntervalIntegrable (fun u : ℝ ↦ (g u : ℂ) * K u) volume (-1) 1 :=
    (intervalIntegrable_Ioo_of_memLp hg.ofReal).mul_continuousOn hK.continuousOn
  have hngK : IntervalIntegrable (fun u : ℝ ↦ (g (-u) : ℂ) * K u) volume (-1) 1 :=
    (intervalIntegrable_Ioo_of_memLp
      (hg.comp_measurePreserving measurePreserving_neg_Ioo).ofReal).mul_continuousOn hK.continuousOn
  have hneg : (∫ u in (-1 : ℝ)..1, (g (-u) : ℂ) * K u) =
      (s : ℂ) * ∫ u in (-1 : ℝ)..1, (g u : ℂ) * K u := by
    have h := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1)
      (fun u : ℝ ↦ (g (-u) : ℂ) * K u)
    rw [neg_neg, show (fun u : ℝ ↦ (g (-(-u)) : ℂ) * K (-u)) =
        fun u : ℝ ↦ (s : ℂ) * ((g u : ℂ) * K u) by ext u; simp only [neg_neg, hpar]; ring,
      intervalIntegral.integral_const_mul] at h
    exact h.symm
  rw [show (fun u : ℝ ↦ (((g u + s * g (-u)) / 2 : ℝ) : ℂ) * K u) =
      fun u ↦ (2 : ℂ)⁻¹ * ((g u : ℂ) * K u + (s : ℂ) * ((g (-u) : ℂ) * K u)) by
      ext u; push_cast; ring, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (μ := volume) hgK (hngK.const_mul _),
    intervalIntegral.integral_const_mul, hneg]
  have hsC : (s : ℂ) ^ 2 = 1 := by exact_mod_cast hs
  linear_combination -(1 / 2 : ℂ) * (∫ u in (-1 : ℝ)..1, (g u : ℂ) * K u) * hsC
private lemma sqrt_integral_norm_sq_le_sqrt_two_mul_cosh {K : ℝ → ℂ} (z : ℂ) (hK : Continuous K)
    (hb : ∀ u ∈ Set.Icc (-1 : ℝ) 1, ‖K u‖ ≤ Real.cosh z.im) :
    Real.sqrt (∫ u in Set.Ioo (-1 : ℝ) 1, ‖K u‖ ^ 2) ≤ Real.sqrt 2 * Real.cosh z.im := by
  have hint : IntegrableOn (fun u : ℝ ↦ ‖K u‖ ^ 2) (Set.Ioo (-1 : ℝ) 1) :=
    (memLp_of_continuous_Ioo hK).integrable_norm_pow two_ne_zero
  have hle : ∫ u in Set.Ioo (-1 : ℝ) 1, ‖K u‖ ^ 2 ≤ 2 * Real.cosh z.im ^ 2 := by
    calc ∫ u in Set.Ioo (-1 : ℝ) 1, ‖K u‖ ^ 2
        ≤ ∫ _u in Set.Ioo (-1 : ℝ) 1, Real.cosh z.im ^ 2 :=
          setIntegral_mono_on hint (integrableOn_const (by simp)) measurableSet_Ioo
            fun u hu ↦ pow_le_pow_left₀ (norm_nonneg _) (hb u (Ioo_subset_Icc_self hu)) 2
      _ = 2 * Real.cosh z.im ^ 2 := by simp; norm_num
  exact (Real.sqrt_le_sqrt hle).trans_eq (by
    rw [Real.sqrt_mul zero_le_two, Real.sqrt_sq (Real.cosh_pos _).le])
private lemma norm_integral_sub_proj_le_aux {g part proj : ℝ → ℝ} {K : ℝ → ℂ} {S : ℂ} (z : ℂ)
    (hpart : MemLp part 2 (volume.restrict (Set.Ioo (-1 : ℝ) 1))) (hproj : Continuous proj)
    (hK : Continuous K) (hint_part : (∫ u in (-1 : ℝ)..1, (g u : ℂ) * K u) =
      ∫ u in (-1 : ℝ)..1, (part u : ℂ) * K u)
    (hint_proj : (∫ u in (-1 : ℝ)..1, (proj u : ℂ) * K u) = S)
    (hb : ∀ u ∈ Set.Icc (-1 : ℝ) 1, ‖K u‖ ≤ Real.cosh z.im) :
    ‖(∫ u in (-1 : ℝ)..1, (g u : ℂ) * K u) - S‖ ≤
      Real.sqrt (∫ u in Set.Ioo (-1 : ℝ) 1, (part u - proj u) ^ 2) *
        Real.sqrt 2 * Real.cosh z.im := by
  have hp_int : IntervalIntegrable (fun u : ℝ ↦ (part u : ℂ) * K u) volume (-1) 1 :=
    (intervalIntegrable_Ioo_of_memLp hpart.ofReal).mul_continuousOn hK.continuousOn
  have hq_int : IntervalIntegrable (fun u : ℝ ↦ (proj u : ℂ) * K u) volume (-1) 1 :=
    (intervalIntegrable_Ioo_of_memLp (memLp_of_continuous_Ioo hproj).ofReal).mul_continuousOn
      hK.continuousOn
  rw [hint_part, ← hint_proj, ← intervalIntegral.integral_sub hp_int hq_int,
    show (fun u : ℝ ↦ (part u : ℂ) * K u - (proj u : ℂ) * K u) =
      fun u ↦ ((part u - proj u : ℝ) : ℂ) * K u by ext u; push_cast; ring]
  exact (norm_integral_ofReal_mul_le (hpart.sub (memLp_of_continuous_Ioo hproj)) hK).trans <| by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (sqrt_integral_norm_sq_le_sqrt_two_mul_cosh z hK hb)
      (Real.sqrt_nonneg _)
/-- Horizontal-strip remainder bound for the even cosine Neumann series. -/
theorem norm_integral_cos_sub_sum_le (N : ℕ) {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Set.Ioo (-1 : ℝ) 1))) (z : ℂ) :
    ‖(∫ u in (-1 : ℝ)..1, (g u : ℂ) * Complex.cos (z * u)) - ∑ n ∈ Finset.range (N + 1),
          (-1 : ℂ) ^ n * (4 * (n : ℂ) + 1) * (legendreMoment g (2 * n) : ℂ) *
            Complex.sphericalBesselJ (2 * n) z‖ ≤
      legendreEvenTail N g * Real.sqrt 2 * Real.cosh z.im :=
  norm_integral_sub_proj_le_aux z (memLp_evenPart hg) (continuous_legendreEvenProj N g)
    (by fun_prop) (by
      rw [integral_parityPart_mul_of_sq_eq_one (s := 1) (by norm_num) hg (by fun_prop)
          fun u ↦ by simp [mul_neg]]
      congr 1; ext u; simp [legendreEvenPart_def])
    (integral_legendreEvenProj_mul_cos N g z) fun u hu ↦ Complex.norm_cos_mul_le_cosh z hu
/-- Horizontal-strip remainder bound for the odd sine Neumann series. -/
theorem norm_integral_sin_sub_sum_le (N : ℕ) {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Set.Ioo (-1 : ℝ) 1))) (z : ℂ) :
    ‖(∫ u in (-1 : ℝ)..1, (g u : ℂ) * Complex.sin (z * u)) - ∑ n ∈ Finset.range (N + 1),
          (-1 : ℂ) ^ n * (4 * (n : ℂ) + 3) * (legendreMoment g (2 * n + 1) : ℂ) *
            Complex.sphericalBesselJ (2 * n + 1) z‖ ≤
      legendreOddTail N g * Real.sqrt 2 * Real.cosh z.im :=
  norm_integral_sub_proj_le_aux z (memLp_oddPart hg) (continuous_legendreOddProj N g)
    (by fun_prop) (by
      rw [integral_parityPart_mul_of_sq_eq_one (s := -1) (by norm_num) hg (by fun_prop)
          fun u ↦ by simp [mul_neg]]
      congr 1; ext u; simp [legendreOddPart_def, sub_eq_add_neg])
    (integral_legendreOddProj_mul_sin N g z) fun u hu ↦ Complex.norm_sin_mul_le_cosh z hu
/-- Horizontal-strip remainder bound for the divided odd Neumann series. -/
theorem norm_integral_sphericalBesselJ_zero_sub_sum_le (N : ℕ) {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Set.Ioo (-1 : ℝ) 1))) (z : ℂ) :
    ‖(∫ u in (-1 : ℝ)..1, (g u : ℂ) * ((u : ℂ) * Complex.sphericalBesselJ 0 (z * u))) -
        ∑ n ∈ Finset.range (N + 1), (-1 : ℂ) ^ n * (4 * (n : ℂ) + 3) *
          (legendreMoment g (2 * n + 1) : ℂ) * Complex.dividedSphericalBesselJ (2 * n) z‖ ≤
      legendreOddTail N g * Real.sqrt 2 * Real.cosh z.im :=
  norm_integral_sub_proj_le_aux z (memLp_oddPart hg) (continuous_legendreOddProj N g)
    (by fun_prop) (by
      rw [integral_parityPart_mul_of_sq_eq_one (s := -1) (by norm_num) hg (by fun_prop)
          fun u ↦ by simp [Complex.sphericalBesselJ_two_mul_neg 0]]
      congr 1; ext u; simp [legendreOddPart_def, sub_eq_add_neg])
    (integral_legendreOddProj_mul_sphericalBesselJ_zero N g z)
    fun u hu ↦ Complex.norm_mul_sphericalBesselJ_zero_le_cosh z hu

/-! ### Part (iii): Absolute summability, `HasSum`/`tsum`, and strip/compact uniform convergence -/

private lemma doubleFactorial_odd_le_add' (m : ℕ) : ∀ k : ℕ, (2 * m + 1)‼ ≤ (2 * (m + k) + 1)‼
  | 0 => le_rfl
  | k + 1 => by
      rw [show 2 * (m + (k + 1)) + 1 = (2 * (m + k) + 1) + 2 by omega, Nat.doubleFactorial_add_two]
      exact (doubleFactorial_odd_le_add' m k).trans (Nat.le_mul_of_pos_left _ (by omega))
private lemma norm_sphericalBesselJReg_le_exp_div (m : ℕ) (z : ℂ) :
    ‖Complex.sphericalBesselJReg m z‖ ≤ Real.exp (‖z‖ ^ 2) / ((2 * m + 1)‼ : ℝ) := by
  have hterm (k : ℕ) : ‖Complex.sphericalBesselJRegTerm m k z‖ ≤
      ((‖z‖ ^ 2) ^ k / (k.factorial : ℝ)) / ((2 * m + 1)‼ : ℝ) := by
    rw [Complex.norm_sphericalBesselJRegTerm, pow_mul]
    have hden : k.factorial * (2 * m + 1)‼ ≤ 2 ^ k * k.factorial * (2 * (m + k) + 1)‼ := by
      have := Nat.mul_le_mul (Nat.one_le_pow k 2 (by omega))
        (Nat.mul_le_mul_left k.factorial (doubleFactorial_odd_le_add' m k))
      linarith
    have hdf : (0 : ℝ) < ((2 * m + 1)‼ : ℝ) := Nat.cast_pos.mpr (Nat.doubleFactorial_pos _)
    have hk : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    calc (‖z‖ ^ 2) ^ k / ((2 ^ k * k.factorial * (2 * (m + k) + 1)‼ : ℕ) : ℝ)
        ≤ (‖z‖ ^ 2) ^ k / ((k.factorial : ℝ) * ((2 * m + 1)‼ : ℝ)) :=
          div_le_div₀ (by positivity) le_rfl (mul_pos hk hdf) (by exact_mod_cast hden)
      _ = ((‖z‖ ^ 2) ^ k / (k.factorial : ℝ)) / ((2 * m + 1)‼ : ℝ) := by ring
  have hexp : HasSum (fun k : ℕ ↦ ((‖z‖ ^ 2) ^ k / (k.factorial : ℝ)) / ((2 * m + 1)‼ : ℝ))
      (Real.exp (‖z‖ ^ 2) / ((2 * m + 1)‼ : ℝ)) := by
    simpa [Real.exp_eq_exp_ℝ] using
      (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (‖z‖ ^ 2)).div_const ((2 * m + 1)‼ : ℝ)
  have hsum := Complex.summable_norm_sphericalBesselJRegTerm m z
  rw [Complex.sphericalBesselJReg_def]
  exact ((norm_tsum_le_tsum_norm hsum).trans (hsum.tsum_le_tsum hterm hexp.summable)).trans_eq
    hexp.tsum_eq
private lemma factorial_le_doubleFactorial_two_mul_add_one :
    ∀ n : ℕ, (2 * n + 1).factorial ≤ (2 * (2 * n) + 1)‼
  | 0 => by simp [Nat.doubleFactorial]
  | n + 1 => by
      have ih := factorial_le_doubleFactorial_two_mul_add_one n
      rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega, Nat.factorial_succ,
        Nat.factorial_succ, show 2 * (2 * (n + 1)) + 1 = (2 * (2 * n) + 1) + 4 by omega,
        Nat.doubleFactorial_add_two, Nat.doubleFactorial_add_two]
      have hmul := Nat.mul_le_mul (by omega : 2 * n + 3 ≤ 2 * (2 * n) + 5)
        (Nat.mul_le_mul (by omega : 2 * n + 2 ≤ 2 * (2 * n) + 3) ih)
      linarith
private lemma abs_legendreMoment_le_bound {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Set.Ioo (-1 : ℝ) 1))) (k : ℕ) :
    |legendreMoment g k| ≤ Real.sqrt (∫ u in Set.Ioo (-1 : ℝ) 1, (g u) ^ 2) * Real.sqrt 2 := by
  have hK : Continuous fun u : ℝ ↦ (((Polynomial.legendre k).eval u : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_legendre_eval k)
  have hint := norm_integral_ofReal_mul_le hg hK
  rw [show (∫ u in (-1 : ℝ)..1, (g u : ℂ) * (((Polynomial.legendre k).eval u : ℝ) : ℂ)) =
      (legendreMoment g k : ℂ) by
      rw [show (fun u : ℝ ↦ (g u : ℂ) * (((Polynomial.legendre k).eval u : ℝ) : ℂ)) =
          fun u ↦ ((g u * (Polynomial.legendre k).eval u : ℝ) : ℂ) by ext u; push_cast; rfl,
        intervalIntegral.integral_ofReal, ← legendreMoment_def],
    Complex.norm_real, Real.norm_eq_abs] at hint
  have hK_le : Real.sqrt (∫ u in Set.Ioo (-1 : ℝ) 1,
        ‖(((Polynomial.legendre k).eval u : ℝ) : ℂ)‖ ^ 2) ≤ Real.sqrt 2 := by
    simpa [Complex.zero_im, Real.cosh_zero] using
      sqrt_integral_norm_sq_le_sqrt_two_mul_cosh (0 : ℂ) hK fun u hu ↦ by
        rw [Complex.norm_real, Real.norm_eq_abs, Complex.zero_im, Real.cosh_zero]
        exact Polynomial.abs_legendre_eval_le_one k hu
  exact hint.trans (mul_le_mul_of_nonneg_left hK_le (Real.sqrt_nonneg _))
private lemma summable_legendre_bessel_aux {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Set.Ioo (-1 : ℝ) 1))) (p k₀ : ℕ) (hp : p ≤ 1) (z : ℂ) :
    Summable fun n : ℕ ↦
      (-1 : ℂ) ^ n * (2 * ((2 * n + p : ℕ) : ℂ) + 1) * (legendreMoment g (2 * n + p) : ℂ) *
        (z ^ (2 * n + k₀) * Complex.sphericalBesselJReg (2 * n + p) z) := by
  set M := Real.sqrt (∫ u in Set.Ioo (-1 : ℝ) 1, (g u) ^ 2) * Real.sqrt 2
  set C := 4 * M * ‖z‖ ^ k₀ * Real.exp (‖z‖ ^ 2)
  refine Summable.of_norm_bounded
    ((NormedSpace.expSeries_div_summable (𝔸 := ℝ) (‖z‖ ^ 2)).mul_left C) fun n ↦ ?_
  have hreg := norm_sphericalBesselJReg_le_exp_div (2 * n + p) z
  have hden1 : (n + 1) * n.factorial ≤ (2 * (2 * n) + 1)‼ :=
    ((Nat.mul_le_mul (by omega : n + 1 ≤ 2 * n + 1) (Nat.factorial_le (by omega))).trans_eq
      (Nat.factorial_succ (2 * n)).symm).trans (factorial_le_doubleFactorial_two_mul_add_one n)
  have hden : ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) ≤ ((2 * (2 * n + p) + 1)‼ : ℝ) := by
    exact_mod_cast hden1.trans (doubleFactorial_odd_le_add' (2 * n) p)
  have h4n : (2 * ((2 * n + p : ℕ) : ℝ) + 1) / ((2 * (2 * n + p) + 1)‼ : ℝ) ≤
      4 / (n.factorial : ℝ) := by
    have h1 : 2 * ((2 * n + p : ℕ) : ℝ) + 1 ≤ 4 * ((n + 1 : ℕ) : ℝ) := by
      have : (p : ℝ) ≤ 1 := by exact_mod_cast hp
      push_cast; linarith
    have hnf : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    exact (div_le_div₀ (by positivity) h1 (mul_pos hn1 hnf) hden).trans_eq
      (by field_simp [hn1.ne', hnf.ne'])
  have h4c : ‖2 * ((2 * n + p : ℕ) : ℂ) + 1‖ = 2 * ((2 * n + p : ℕ) : ℝ) + 1 := by
    rw [show 2 * ((2 * n + p : ℕ) : ℂ) + 1 = ((2 * ((2 * n + p : ℕ) : ℝ) + 1 : ℝ) : ℂ) by
        push_cast; rfl, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, h4c,
    Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_pow, pow_add, pow_mul]
  calc (2 * ((2 * n + p : ℕ) : ℝ) + 1) * |legendreMoment g (2 * n + p)| *
        ((‖z‖ ^ 2) ^ n * ‖z‖ ^ k₀ * ‖Complex.sphericalBesselJReg (2 * n + p) z‖)
      ≤ (2 * ((2 * n + p : ℕ) : ℝ) + 1) * M *
          ((‖z‖ ^ 2) ^ n * ‖z‖ ^ k₀ * (Real.exp (‖z‖ ^ 2) / ((2 * (2 * n + p) + 1)‼ : ℝ))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (abs_legendreMoment_le_bound hg (2 * n + p))
            (by positivity))
          (mul_le_mul_of_nonneg_left hreg (by positivity)) (by positivity) (by positivity)
    _ = ((2 * ((2 * n + p : ℕ) : ℝ) + 1) / ((2 * (2 * n + p) + 1)‼ : ℝ)) * M * ‖z‖ ^ k₀ *
          Real.exp (‖z‖ ^ 2) * (‖z‖ ^ 2) ^ n := by ring
    _ ≤ (4 / (n.factorial : ℝ)) * M * ‖z‖ ^ k₀ * Real.exp (‖z‖ ^ 2) * (‖z‖ ^ 2) ^ n := by gcongr
    _ = C * ((‖z‖ ^ 2) ^ n / (n.factorial : ℝ)) := by dsimp [C]; ring
private lemma hasSum_of_tail_bound {f : ℕ → ℂ} {L : ℂ} {tail : ℕ → ℝ} {C : ℝ}
    (hsum : Summable f) (htend : Tendsto tail atTop (nhds 0)) (htail_nn : ∀ N, 0 ≤ tail N)
    (hC : 0 ≤ C) (hbd : ∀ N, ‖L - ∑ n ∈ Finset.range (N + 1), f n‖ ≤ tail N * C) : HasSum f L := by
  rw [hsum.hasSum_iff_tendsto_nat, ← tendsto_add_atTop_iff_nat 1, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp
    (by simpa only [zero_mul] using htend.mul_const C) ε hε
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have hε0 := hN₀ N hN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (htail_nn N) hC)] at hε0
  rw [dist_comm, Complex.dist_eq]; exact (hbd N).trans_lt hε0
/-- Convergent even cosine Neumann series of spherical Bessel functions. -/
theorem hasSum_legendre_sphericalBesselJ_even {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Set.Ioo (-1 : ℝ) 1))) (z : ℂ) : HasSum (fun n : ℕ ↦
        (-1 : ℂ) ^ n * (4 * (n : ℂ) + 1) * (legendreMoment g (2 * n) : ℂ) *
          Complex.sphericalBesselJ (2 * n) z)
      (∫ u in (-1 : ℝ)..1, (g u : ℂ) * Complex.cos (z * u)) :=
  hasSum_of_tail_bound ((summable_legendre_bessel_aux hg 0 0 (by omega) z).congr fun n ↦ by
      rw [Complex.sphericalBesselJ_eq_pow_mul_reg]; simp only [Nat.add_zero]; push_cast; ring)
    (tendsto_legendreEvenTail hg) (legendreEvenTail_nonneg · g) (by positivity)
    (fun N ↦ (norm_integral_cos_sub_sum_le N hg z).trans_eq (mul_assoc _ _ _))
/-- Convergent even cosine Neumann series (`tsum` form). -/
theorem tsum_legendre_sphericalBesselJ_even {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Set.Ioo (-1 : ℝ) 1))) (z : ℂ) :
    ∑' n : ℕ, (-1 : ℂ) ^ n * (4 * (n : ℂ) + 1) * (legendreMoment g (2 * n) : ℂ) *
        Complex.sphericalBesselJ (2 * n) z = ∫ u in (-1 : ℝ)..1, (g u : ℂ) * Complex.cos (z * u) :=
  (hasSum_legendre_sphericalBesselJ_even hg z).tsum_eq
/-- Convergent odd sine Neumann series of spherical Bessel functions. -/
theorem hasSum_legendre_sphericalBesselJ_odd {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Set.Ioo (-1 : ℝ) 1))) (z : ℂ) : HasSum (fun n : ℕ ↦
        (-1 : ℂ) ^ n * (4 * (n : ℂ) + 3) * (legendreMoment g (2 * n + 1) : ℂ) *
          Complex.sphericalBesselJ (2 * n + 1) z)
      (∫ u in (-1 : ℝ)..1, (g u : ℂ) * Complex.sin (z * u)) :=
  hasSum_of_tail_bound ((summable_legendre_bessel_aux hg 1 1 le_rfl z).congr fun n ↦ by
      rw [Complex.sphericalBesselJ_eq_pow_mul_reg]; push_cast; ring)
    (tendsto_legendreOddTail hg) (legendreOddTail_nonneg · g) (by positivity)
    (fun N ↦ (norm_integral_sin_sub_sum_le N hg z).trans_eq (mul_assoc _ _ _))
/-- Convergent odd sine Neumann series (`tsum` form). -/
theorem tsum_legendre_sphericalBesselJ_odd {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Set.Ioo (-1 : ℝ) 1))) (z : ℂ) :
    ∑' n : ℕ, (-1 : ℂ) ^ n * (4 * (n : ℂ) + 3) * (legendreMoment g (2 * n + 1) : ℂ) *
        Complex.sphericalBesselJ (2 * n + 1) z =
      ∫ u in (-1 : ℝ)..1, (g u : ℂ) * Complex.sin (z * u) :=
  (hasSum_legendre_sphericalBesselJ_odd hg z).tsum_eq
/-- Convergent divided odd Neumann series of spherical Bessel functions. -/
theorem hasSum_legendre_dividedSphericalBesselJ {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Set.Ioo (-1 : ℝ) 1))) (z : ℂ) : HasSum (fun n : ℕ ↦
        (-1 : ℂ) ^ n * (4 * (n : ℂ) + 3) * (legendreMoment g (2 * n + 1) : ℂ) *
          Complex.dividedSphericalBesselJ (2 * n) z)
      (∫ u in (-1 : ℝ)..1, (g u : ℂ) * ((u : ℂ) * Complex.sphericalBesselJ 0 (z * u))) :=
  hasSum_of_tail_bound ((summable_legendre_bessel_aux hg 1 0 le_rfl z).congr fun n ↦ by
      rw [Complex.dividedSphericalBesselJ_def]; push_cast; ring)
    (tendsto_legendreOddTail hg) (legendreOddTail_nonneg · g) (by positivity)
    (fun N ↦ (norm_integral_sphericalBesselJ_zero_sub_sum_le N hg z).trans_eq (mul_assoc _ _ _))
/-- Convergent divided odd Neumann series (`tsum` form). -/
theorem tsum_legendre_dividedSphericalBesselJ {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Set.Ioo (-1 : ℝ) 1))) (z : ℂ) :
    ∑' n : ℕ, (-1 : ℂ) ^ n * (4 * (n : ℂ) + 3) * (legendreMoment g (2 * n + 1) : ℂ) *
        Complex.dividedSphericalBesselJ (2 * n) z =
      ∫ u in (-1 : ℝ)..1, (g u : ℂ) * ((u : ℂ) * Complex.sphericalBesselJ 0 (z * u)) :=
  (hasSum_legendre_dividedSphericalBesselJ hg z).tsum_eq
private lemma tendstoUniformlyOn_strip_of_tail_bound {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ} {tail : ℕ → ℝ}
    (htend : Tendsto tail atTop (nhds 0)) (htail_nn : ∀ N, 0 ≤ tail N)
    (hbd : ∀ N z, ‖f z - F N z‖ ≤ tail N * Real.sqrt 2 * Real.cosh z.im) (B : ℝ) :
    TendstoUniformlyOn F f atTop {z : ℂ | |z.im| ≤ B} := by
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp
    (by simpa only [zero_mul] using htend.mul_const (Real.sqrt 2 * Real.cosh B)) ε hε
  rw [eventually_atTop]; refine ⟨N₀, fun N hN z hz ↦ ?_⟩
  have hB : Real.cosh z.im ≤ Real.cosh B :=
    Complex.cosh_le_cosh_of_abs_le (hz.trans (le_abs_self B))
  have hε0 := hN₀ N hN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (htail_nn N) (by positivity))] at hε0
  rw [Complex.dist_eq]
  have h2 :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB (Real.sqrt_nonneg 2)) (htail_nn N)
  exact ((hbd N z).trans (by rw [mul_assoc]; exact h2)).trans_lt hε0
private lemma tendstoUniformlyOn_isCompact_of_strip {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (hstrip : ∀ B : ℝ, TendstoUniformlyOn F f atTop {z : ℂ | |z.im| ≤ B})
    {K : Set ℂ} (hK : IsCompact K) : TendstoUniformlyOn F f atTop K := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp [TendstoUniformlyOn]
  obtain ⟨z₀, _, hz₀⟩ := hK.exists_isMaxOn hne (Complex.continuous_im.abs.continuousOn)
  exact (hstrip |z₀.im|).mono fun z hz ↦ hz₀ hz
/-- Uniform convergence on horizontal strips `{|Im z| ≤ B}` of the even cosine Neumann series. -/
theorem tendstoUniformlyOn_strip_legendre_cos {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Set.Ioo (-1 : ℝ) 1))) (B : ℝ) : TendstoUniformlyOn
      (fun N z ↦ ∑ n ∈ Finset.range (N + 1), (-1 : ℂ) ^ n * (4 * (n : ℂ) + 1) *
        (legendreMoment g (2 * n) : ℂ) * Complex.sphericalBesselJ (2 * n) z)
      (fun z ↦ ∫ u in (-1 : ℝ)..1, (g u : ℂ) * Complex.cos (z * u)) atTop {z : ℂ | |z.im| ≤ B} :=
  tendstoUniformlyOn_strip_of_tail_bound (tendsto_legendreEvenTail hg)
    (legendreEvenTail_nonneg · g) (fun N z ↦ norm_integral_cos_sub_sum_le N hg z) B
/-- Uniform convergence on compact sets in `ℂ` of the even cosine Neumann series. -/
theorem tendstoUniformlyOn_isCompact_legendre_cos {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Set.Ioo (-1 : ℝ) 1))) {K : Set ℂ} (hK : IsCompact K) :
    TendstoUniformlyOn (fun N z ↦ ∑ n ∈ Finset.range (N + 1), (-1 : ℂ) ^ n * (4 * (n : ℂ) + 1) *
        (legendreMoment g (2 * n) : ℂ) * Complex.sphericalBesselJ (2 * n) z)
      (fun z ↦ ∫ u in (-1 : ℝ)..1, (g u : ℂ) * Complex.cos (z * u)) atTop K :=
  tendstoUniformlyOn_isCompact_of_strip (tendstoUniformlyOn_strip_legendre_cos hg) hK
/-- Uniform convergence on horizontal strips `{|Im z| ≤ B}` of the odd sine Neumann series. -/
theorem tendstoUniformlyOn_strip_legendre_sin {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Set.Ioo (-1 : ℝ) 1))) (B : ℝ) : TendstoUniformlyOn
      (fun N z ↦ ∑ n ∈ Finset.range (N + 1), (-1 : ℂ) ^ n * (4 * (n : ℂ) + 3) *
        (legendreMoment g (2 * n + 1) : ℂ) * Complex.sphericalBesselJ (2 * n + 1) z)
      (fun z ↦ ∫ u in (-1 : ℝ)..1, (g u : ℂ) * Complex.sin (z * u)) atTop {z : ℂ | |z.im| ≤ B} :=
  tendstoUniformlyOn_strip_of_tail_bound (tendsto_legendreOddTail hg)
    (legendreOddTail_nonneg · g) (fun N z ↦ norm_integral_sin_sub_sum_le N hg z) B
/-- Uniform convergence on compact sets in `ℂ` of the odd sine Neumann series. -/
theorem tendstoUniformlyOn_isCompact_legendre_sin {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Set.Ioo (-1 : ℝ) 1))) {K : Set ℂ} (hK : IsCompact K) :
    TendstoUniformlyOn (fun N z ↦ ∑ n ∈ Finset.range (N + 1), (-1 : ℂ) ^ n * (4 * (n : ℂ) + 3) *
        (legendreMoment g (2 * n + 1) : ℂ) * Complex.sphericalBesselJ (2 * n + 1) z)
      (fun z ↦ ∫ u in (-1 : ℝ)..1, (g u : ℂ) * Complex.sin (z * u)) atTop K :=
  tendstoUniformlyOn_isCompact_of_strip (tendstoUniformlyOn_strip_legendre_sin hg) hK
/-- Uniform convergence on horizontal strips `{|Im z| ≤ B}` of the divided odd Neumann series. -/
theorem tendstoUniformlyOn_strip_legendre_divided {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Set.Ioo (-1 : ℝ) 1))) (B : ℝ) : TendstoUniformlyOn
      (fun N z ↦ ∑ n ∈ Finset.range (N + 1), (-1 : ℂ) ^ n * (4 * (n : ℂ) + 3) *
        (legendreMoment g (2 * n + 1) : ℂ) * Complex.dividedSphericalBesselJ (2 * n) z)
      (fun z ↦ ∫ u in (-1 : ℝ)..1, (g u : ℂ) * ((u : ℂ) * Complex.sphericalBesselJ 0 (z * u)))
      atTop {z : ℂ | |z.im| ≤ B} :=
  tendstoUniformlyOn_strip_of_tail_bound (tendsto_legendreOddTail hg) (legendreOddTail_nonneg · g)
    (fun N z ↦ norm_integral_sphericalBesselJ_zero_sub_sum_le N hg z) B
/-- Uniform convergence on compact sets in `ℂ` of the divided odd Neumann series. -/
theorem tendstoUniformlyOn_isCompact_legendre_divided {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Set.Ioo (-1 : ℝ) 1))) {K : Set ℂ} (hK : IsCompact K) :
    TendstoUniformlyOn (fun N z ↦ ∑ n ∈ Finset.range (N + 1), (-1 : ℂ) ^ n * (4 * (n : ℂ) + 3) *
        (legendreMoment g (2 * n + 1) : ℂ) * Complex.dividedSphericalBesselJ (2 * n) z)
      (fun z ↦ ∫ u in (-1 : ℝ)..1, (g u : ℂ) * ((u : ℂ) * Complex.sphericalBesselJ 0 (z * u)))
      atTop K :=
  tendstoUniformlyOn_isCompact_of_strip (tendstoUniformlyOn_strip_legendre_divided hg) hK

/-! ### Part (iv): High-imaginary-axis norm and partial-sum bounds -/

private lemma integral_exp_mul_neg_one_to_one {c : ℝ} (hc : c ≠ 0) :
    ∫ u in (-1 : ℝ)..1, Real.exp (c * u) = (Real.exp c - Real.exp (-c)) / c := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (-1 : ℝ)) (b := 1)
    (f := fun u : ℝ ↦ Real.exp (c * u) / c)
    (fun u _ ↦ (((hasDerivAt_id u).const_mul c).exp.div_const c).congr_deriv
      (by simp [mul_comm, hc]))
    ((by fun_prop : Continuous fun u : ℝ ↦ Real.exp (c * u)).intervalIntegrable (-1) 1)
  rw [hftc]; ring_nf
private lemma integral_cosh_sq_le_of_pos {t : ℝ} (ht : 0 < t) :
    ∫ u in (-1 : ℝ)..1, Real.cosh (t * u) ^ 2 ≤ t⁻¹ * Real.exp (2 * t) := by
  have hfun : (fun u : ℝ ↦ Real.cosh (t * u) ^ 2) =
      fun u ↦ (Real.exp (2 * t * u) + 2 + Real.exp ((-2 * t) * u)) / 4 := by
    ext u; rw [Real.cosh_eq]
    have h1 : Real.exp (t * u) ^ 2 = Real.exp (2 * t * u) := by
      rw [← Real.exp_natCast_mul]; ring_nf
    have h2 : Real.exp (-(t * u)) ^ 2 = Real.exp ((-2 * t) * u) := by
      rw [← Real.exp_natCast_mul]; ring_nf
    have h3 : Real.exp (t * u) * Real.exp (-(t * u)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linear_combination (h1 + h2 + 2 * h3) / 4
  have hval : (∫ u in (-1 : ℝ)..1, Real.cosh (t * u) ^ 2) =
      (4 * t + Real.exp (2 * t) - Real.exp (-2 * t)) / (4 * t) := by
    rw [hfun, intervalIntegral.integral_div, intervalIntegral.integral_add (μ := volume)
        (((by fun_prop : Continuous fun u : ℝ ↦ Real.exp (2 * t * u)).intervalIntegrable (-1) 1).add
          intervalIntegrable_const)
        ((by fun_prop : Continuous fun u : ℝ ↦ Real.exp ((-2 * t) * u)).intervalIntegrable (-1) 1),
      intervalIntegral.integral_add (μ := volume)
        ((by fun_prop : Continuous fun u : ℝ ↦ Real.exp (2 * t * u)).intervalIntegrable (-1) 1)
        intervalIntegrable_const, integral_exp_mul_neg_one_to_one (by positivity : 2 * t ≠ 0),
      integral_exp_mul_neg_one_to_one (by linarith : -2 * t ≠ 0)]
    simp only [intervalIntegral.integral_const, sub_neg_eq_add, one_add_one_eq_two, smul_eq_mul]
    field_simp [ht.ne']; ring_nf
  have hexp_ge := Real.add_one_le_exp (2 * t)
  have hexp_neg := Real.exp_pos (-2 * t)
  have hnum : 4 * t + Real.exp (2 * t) - Real.exp (-2 * t) ≤ 4 * Real.exp (2 * t) := by
    linarith [Real.exp_pos (2 * t)]
  rw [hval]
  exact (div_le_div_of_nonneg_right hnum (by positivity)).trans_eq (by field_simp [ht.ne'])
private lemma integral_norm_trig_sq_le {K : ℝ → ℂ} {z : ℂ} (hz : z.im ≠ 0) (hK : Continuous K)
    (hle : ∀ u : ℝ, ‖K u‖ ^ 2 ≤ Real.cosh (|z.im| * u) ^ 2) :
    ∫ u in Set.Ioo (-1 : ℝ) 1, ‖K u‖ ^ 2 ≤ |z.im|⁻¹ * Real.exp (2 * |z.im|) := by
  rw [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  exact (intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1)
    ((by fun_prop : Continuous fun u : ℝ ↦ ‖K u‖ ^ 2).intervalIntegrable (-1) 1)
    ((by fun_prop : Continuous fun u : ℝ ↦ Real.cosh (|z.im| * u) ^ 2).intervalIntegrable (-1) 1)
    fun u _ ↦ hle u).trans (integral_cosh_sq_le_of_pos (abs_pos.mpr hz))
private lemma sinh_mul_im_sq_eq (z : ℂ) (u : ℝ) :
    Real.sinh (z * (u : ℂ)).im ^ 2 = Real.sinh (|z.im| * u) ^ 2 := by
  rw [show (z * (u : ℂ)).im = z.im * u by simp [Complex.mul_im]]
  rcases abs_cases z.im with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
/-- High-imaginary-axis $L^2(-1, 1)$ bound for $u \mapsto \cos(z u)$ when $\mathrm{Im}\,z \neq 0$.
-/
theorem integral_norm_cos_sq_le {z : ℂ} (hz : z.im ≠ 0) :
    ∫ u in Set.Ioo (-1 : ℝ) 1, ‖Complex.cos (z * u)‖ ^ 2 ≤ |z.im|⁻¹ * Real.exp (2 * |z.im|) :=
  integral_norm_trig_sq_le hz (by fun_prop) fun u ↦ by
    rw [Complex.norm_cos_sq_eq, Real.cosh_sq', sinh_mul_im_sq_eq]
    exact add_le_add (Real.cos_sq_le_one _) le_rfl
/-- High-imaginary-axis $L^2(-1, 1)$ bound for $u \mapsto \sin(z u)$ when $\mathrm{Im}\,z \neq 0$.
-/
theorem integral_norm_sin_sq_le {z : ℂ} (hz : z.im ≠ 0) :
    ∫ u in Set.Ioo (-1 : ℝ) 1, ‖Complex.sin (z * u)‖ ^ 2 ≤ |z.im|⁻¹ * Real.exp (2 * |z.im|) :=
  integral_norm_trig_sq_le hz (by fun_prop) fun u ↦ by
    rw [Complex.norm_sin_sq_eq, Real.cosh_sq', sinh_mul_im_sq_eq]
    exact add_le_add (Real.sin_sq_le_one _) le_rfl
private lemma integral_proj_sq_le_aux (N p : ℕ) (hp : p ≤ 1) {g proj : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Set.Ioo (-1 : ℝ) 1))) (hproj : Continuous proj)
    (hmom : ∀ k, legendreMoment proj k = if k % 2 = p ∧ k / 2 ≤ N then legendreMoment g k else 0) :
    ∫ u in Set.Ioo (-1 : ℝ) 1, (proj u) ^ 2 ≤ ∫ u in Set.Ioo (-1 : ℝ) 1, (g u) ^ 2 := by
  have hsum := hasSum_legendreMoment_sq (memLp_of_continuous_Ioo hproj)
  have hzero : ∀ k ∉ (Finset.range (N + 1)).image (fun n ↦ 2 * n + p),
      ((2 * (k : ℝ) + 1) / 2) * (legendreMoment proj k) ^ 2 = 0 := by
    intro k hk; rw [hmom k]; split_ifs with hcond
    · exfalso; exact hk (Finset.mem_image.mpr ⟨k / 2,
        Finset.mem_range.mpr (Nat.lt_succ_of_le hcond.2), by omega⟩)
    · simp
  rw [← hsum.tsum_eq, tsum_eq_sum hzero, Finset.sum_image (fun a _ b _ hab ↦ by omega)]
  have hsub : ∑ x ∈ Finset.range (N + 1),
        ((2 * ((2 * x + p : ℕ) : ℝ) + 1) / 2) * (legendreMoment proj (2 * x + p)) ^ 2 =
      ∑ x ∈ Finset.range (N + 1),
        ((2 * ((2 * x + p : ℕ) : ℝ) + 1) / 2) * (legendreMoment g (2 * x + p)) ^ 2 := by
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn' : (2 * n + p) % 2 = p ∧ (2 * n + p) / 2 ≤ N :=
      ⟨by omega, by have := Finset.mem_range.mp hn; omega⟩
    rw [hmom]; simp [hn']
  rw [hsub, ← Finset.sum_image (f := fun k : ℕ ↦
      ((2 * (k : ℝ) + 1) / 2) * (legendreMoment g k) ^ 2) (fun a _ b _ hab ↦ by omega)]
  have hparse := hasSum_legendreMoment_sq hg
  rw [← hparse.tsum_eq]; exact hparse.summable.sum_le_tsum _ (fun k _ ↦ by positivity)
private lemma sqrt_inv_mul_exp_two_mul_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    Real.sqrt (t⁻¹ * Real.exp (2 * t)) = (Real.sqrt t)⁻¹ * Real.exp t := by
  rw [Real.sqrt_mul (inv_nonneg.mpr ht), Real.sqrt_inv,
    show Real.exp (2 * t) = Real.exp t ^ 2 by rw [← Real.exp_natCast_mul]; ring_nf,
    Real.sqrt_sq (Real.exp_pos t).le]
/-- High-imaginary-axis full-integral bound for the cosine transform when $\mathrm{Im}\,z \neq 0$:
$\bigl\lvert \int_{-1}^1 g(u)\cos(z u)\,du \bigr\rvert \le \lVert g \rVert_{L^2(-1, 1)} \lvert
\mathrm{Im}\,z \rvert^{-1/2} e^{\lvert \mathrm{Im}\,z \rvert}$. -/
theorem norm_integral_cos_le_of_im_ne_zero {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Set.Ioo (-1 : ℝ) 1))) {z : ℂ} (hz : z.im ≠ 0) :
    ‖∫ u in (-1 : ℝ)..1, (g u : ℂ) * Complex.cos (z * u)‖ ≤
      Real.sqrt (∫ u in Set.Ioo (-1 : ℝ) 1, (g u) ^ 2) / Real.sqrt |z.im| * Real.exp |z.im| := by
  have hcs := norm_integral_ofReal_mul_le hg
    (by fun_prop : Continuous fun u : ℝ ↦ Complex.cos (z * u))
  have hcos := (Real.sqrt_le_sqrt (integral_norm_cos_sq_le hz)).trans_eq
    (sqrt_inv_mul_exp_two_mul_of_nonneg (abs_nonneg _))
  exact (hcs.trans (mul_le_mul_of_nonneg_left hcos (Real.sqrt_nonneg _))).trans_eq
    (by rw [div_eq_mul_inv]; ring)
/-- High-imaginary-axis full-integral bound for the sine transform when $\mathrm{Im}\,z \neq 0$:
$\bigl\lvert \int_{-1}^1 g(u)\sin(z u)\,du \bigr\rvert \le \lVert g \rVert_{L^2(-1, 1)} \lvert
\mathrm{Im}\,z \rvert^{-1/2} e^{\lvert \mathrm{Im}\,z \rvert}$. -/
theorem norm_integral_sin_le_of_im_ne_zero {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Set.Ioo (-1 : ℝ) 1))) {z : ℂ} (hz : z.im ≠ 0) :
    ‖∫ u in (-1 : ℝ)..1, (g u : ℂ) * Complex.sin (z * u)‖ ≤
      Real.sqrt (∫ u in Set.Ioo (-1 : ℝ) 1, (g u) ^ 2) / Real.sqrt |z.im| * Real.exp |z.im| := by
  have hcs := norm_integral_ofReal_mul_le hg
    (by fun_prop : Continuous fun u : ℝ ↦ Complex.sin (z * u))
  have hsin := (Real.sqrt_le_sqrt (integral_norm_sin_sq_le hz)).trans_eq
    (sqrt_inv_mul_exp_two_mul_of_nonneg (abs_nonneg _))
  exact (hcs.trans (mul_le_mul_of_nonneg_left hsin (Real.sqrt_nonneg _))).trans_eq
    (by rw [div_eq_mul_inv]; ring)
/-- High-imaginary-axis partial-sum bound for the even cosine Neumann series when $\mathrm{Im}\,z
\neq 0$. -/
theorem norm_sum_legendre_sphericalBesselJ_even_le_of_im_ne_zero (N : ℕ) {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Set.Ioo (-1 : ℝ) 1))) {z : ℂ} (hz : z.im ≠ 0) :
    ‖∑ n ∈ Finset.range (N + 1), (-1 : ℂ) ^ n * (4 * (n : ℂ) + 1) * (legendreMoment g (2 * n) : ℂ) *
          Complex.sphericalBesselJ (2 * n) z‖ ≤
      Real.sqrt (∫ u in Set.Ioo (-1 : ℝ) 1, (g u) ^ 2) / Real.sqrt |z.im| * Real.exp |z.im| := by
  rw [← integral_legendreEvenProj_mul_cos]
  refine (norm_integral_cos_le_of_im_ne_zero
    (memLp_of_continuous_Ioo (continuous_legendreEvenProj N g)) hz).trans ?_
  have h1 := Real.sqrt_le_sqrt (integral_proj_sq_le_aux N 0 (by omega) hg
    (continuous_legendreEvenProj N g) (legendreMoment_legendreEvenProj N g))
  gcongr
/-- High-imaginary-axis partial-sum bound for the odd sine Neumann series when $\mathrm{Im}\,z \neq
0$. -/
theorem norm_sum_legendre_sphericalBesselJ_odd_le_of_im_ne_zero (N : ℕ) {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Set.Ioo (-1 : ℝ) 1))) {z : ℂ} (hz : z.im ≠ 0) :
    ‖∑ n ∈ Finset.range (N + 1), (-1 : ℂ) ^ n * (4 * (n : ℂ) + 3) *
        (legendreMoment g (2 * n + 1) : ℂ) * Complex.sphericalBesselJ (2 * n + 1) z‖ ≤
      Real.sqrt (∫ u in Set.Ioo (-1 : ℝ) 1, (g u) ^ 2) / Real.sqrt |z.im| * Real.exp |z.im| := by
  rw [← integral_legendreOddProj_mul_sin]
  refine (norm_integral_sin_le_of_im_ne_zero
    (memLp_of_continuous_Ioo (continuous_legendreOddProj N g)) hz).trans ?_
  have h1 := Real.sqrt_le_sqrt (integral_proj_sq_le_aux N 1 le_rfl hg
    (continuous_legendreOddProj N g) (legendreMoment_legendreOddProj N g))
  gcongr

end MeasureTheory
