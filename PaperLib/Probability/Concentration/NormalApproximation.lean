module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

import PaperLib.Probability.Concentration.LindebergComparison.Quintic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.MeasurableSpace.Pi.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Sum.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Sum.Real
import TauCeti.Probability.Distributions.Rademacher.Basic
import TauCeti.Probability.Moments.Covariance.Basic
import TauCeti.Probability.Moments.Covariance.InfiniteMeasure

/-!
# Quantitative Multivariate Normal Approximation for Complex Linear Combinations

This module proves quantitative multivariate normal approximation inequalities for the
coordinatewise maximum of real parts of linear combinations of independent centered complex random
variables with finite third moments, establishing Harper's Normal Approximation Result in Lean
with standard axioms via the explicit $C^2$ quintic Hermite product bump
`ProbabilityTheory.quinticProduct` and Lindeberg telescoping.

## Main declarations

- **Linear combinations and covariance matrices**:
  - `ProbabilityTheory.reLinearComb`, `ProbabilityTheory.reLinearComb_def`:
    coordinatewise real part `h ↦ (∑ i, c i h * V i ω).re`.
  - `ProbabilityTheory.reLinearCombCov`, `ProbabilityTheory.reLinearCombCov_def`,
    `ProbabilityTheory.reLinearCombCov_apply`:
    covariance matrix `∑ i, Matrix.of fun g h ↦ ∫ ω, (c i g * V i ω).re * (c i h * V i ω).re ∂P`.
  - `ProbabilityTheory.posSemidef_reLinearCombCov`: positive semidefiniteness of
    `reLinearCombCov c V P` for arbitrary index types `H` under `∀ i, MemLp (V i) 2 P`.
  - `ProbabilityTheory.integral_reLinearComb_eq_zero`,
    `ProbabilityTheory.covariance_reLinearComb`:
    exact mean-zero and covariance identification for `reLinearComb c V`.
- **Quantitative multivariate normal approximation**:
  - `ProbabilityTheory.probReal_forall_le_reLinearComb_le`: sharp Lindeberg upper bound
    `P.real {ω | ∀ h, reLinearComb c V ω h ≤ u} ≤ P'.real {ω' | ∀ h, Z ω' h ≤ u + η} +
    30 * η⁻¹ ^ 3 * ∑ i, (∫ ω, ‖V i ω‖ ^ 3 ∂P) * (∑ h, ‖c i h‖) ^ 3`
    for `Z ~ multivariateGaussian 0 (reLinearCombCov c V P)` and any `u : ℝ`, `0 < η`.
  - `ProbabilityTheory.harper_normal_approximation`: Harper's Normal Approximation Result
    including the additional nonnegative fourth-moment square-root sum term.
- **Non-vacuity witness**:
  - `ProbabilityTheory.exists_nontrivial_normal_approximation_witness`: active witness on `Fin 2`
    using independent Rademacher summands and non-degenerate complex weights.

## References

* Seth Hardy, *Bounds for Exponential Sums With Random Multiplicative Coefficients*,
  arXiv:2401.16256 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal MatrixOrder NNReal RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Real Parts of Complex Linear Combinations and Their Covariance Matrix -/

section AlgebraicDefs

variable {Ω H : Type*}

/-- Coordinatewise real part of a finite complex linear combination of random variables:
`reLinearComb c V ω h = (∑ i : Fin m, c i h * V i ω).re`. -/
def reLinearComb {m : ℕ} (c : Fin m → H → ℂ) (V : Fin m → Ω → ℂ) (ω : Ω) (h : H) : ℝ :=
  (∑ i : Fin m, c i h * V i ω).re

/-- Definitional unfolding of `ProbabilityTheory.reLinearComb`. -/
theorem reLinearComb_def {m : ℕ} (c : Fin m → H → ℂ) (V : Fin m → Ω → ℂ) (ω : Ω) (h : H) :
    reLinearComb c V ω h = (∑ i : Fin m, c i h * V i ω).re := rfl

end AlgebraicDefs

section CovarianceDefs

variable {Ω H : Type*} [MeasurableSpace Ω]

/-- Sum of summand covariance matrices for `reLinearComb c V` under `P`:
entry `(g, h)` equals `∑ i, ∫ ω, (c i g * V i ω).re * (c i h * V i ω).re ∂P`. -/
def reLinearCombCov {m : ℕ} (c : Fin m → H → ℂ) (V : Fin m → Ω → ℂ) (P : Measure Ω) :
    Matrix H H ℝ :=
  ∑ i : Fin m, Matrix.of fun g h ↦ ∫ ω, (c i g * V i ω).re * (c i h * V i ω).re ∂P

/-- Definitional unfolding of `ProbabilityTheory.reLinearCombCov`. -/
theorem reLinearCombCov_def {m : ℕ} (c : Fin m → H → ℂ) (V : Fin m → Ω → ℂ) (P : Measure Ω) :
    reLinearCombCov c V P =
      ∑ i : Fin m, Matrix.of fun g h ↦ ∫ ω, (c i g * V i ω).re * (c i h * V i ω).re ∂P := rfl

@[simp, grind =]
theorem reLinearCombCov_apply {m : ℕ} (c : Fin m → H → ℂ) (V : Fin m → Ω → ℂ) (P : Measure Ω)
    (g h : H) :
    reLinearCombCov c V P g h =
      ∑ i : Fin m, ∫ ω, (c i g * V i ω).re * (c i h * V i ω).re ∂P := by
  simp [reLinearCombCov_def, Matrix.sum_apply]

/-- Each summand coordinate `(z * f ω).re` inherits `MemLp` from `f`. -/
private lemma memLp_re_const_mul {P : Measure Ω} {p : ℝ≥0∞} {f : Ω → ℂ}
    (hf : MemLp f p P) (z : ℂ) :
    MemLp (fun ω ↦ (z * f ω).re) p P :=
  Complex.reCLM.comp_memLp' (hf.const_mul z)

/-- Each summand coordinate `(z * f ω).re` has mean zero when `f` is integrable with mean zero. -/
private lemma integral_re_const_mul_eq_zero {P : Measure Ω} {f : Ω → ℂ}
    (hf : Integrable f P) (hmean : ∫ ω, f ω ∂P = 0) (z : ℂ) :
    ∫ ω, (z * f ω).re ∂P = 0 := by
  have hre : ∫ ω, (z * f ω).re ∂P = (∫ ω, z * f ω ∂P).re :=
    Complex.reCLM.integral_comp_comm (hf.const_mul z)
  rw [hre, integral_const_mul, hmean, mul_zero, Complex.zero_re]

/-- Positive semidefiniteness of each rank-one-averaged summand matrix
`Matrix.of fun g h ↦ ∫ ω, (c g * V ω).re * (c h * V ω).re ∂P`. -/
private lemma posSemidef_reMulCov {P : Measure Ω} {V : Ω → ℂ}
    (hV2 : MemLp V 2 P) (c : H → ℂ) :
    (Matrix.of fun g h : H ↦ ∫ ω, (c g * V ω).re * (c h * V ω).re ∂P).PosSemidef := by
  refine ⟨?_, fun x ↦ ?_⟩
  · ext g h
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial, mul_comm]
  · have hint (g h : H) :
        Integrable (fun ω ↦ (c g * V ω).re * (c h * V ω).re) P :=
      (memLp_re_const_mul hV2 (c g)).integrable_mul (memLp_re_const_mul hV2 (c h))
    simp only [Finsupp.sum, Matrix.of_apply, star_trivial]
    have hinner (g : H) :
        ∑ h ∈ x.support, x g * (∫ ω, (c g * V ω).re * (c h * V ω).re ∂P) * x h =
          ∫ ω, ∑ h ∈ x.support, (x g * (c g * V ω).re) * (x h * (c h * V ω).re) ∂P := by
      rw [integral_finsetSum _ fun h _ ↦ by
        simpa [mul_assoc, mul_left_comm, mul_comm] using (hint g h).const_mul (x g * x h)]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      have hterm : (fun ω ↦ (x g * (c g * V ω).re) * (x h * (c h * V ω).re)) =
          fun ω ↦ (x g * x h) * ((c g * V ω).re * (c h * V ω).re) :=
        funext fun ω ↦ by ring
      rw [hterm, integral_const_mul]
      ring
    simp_rw [hinner]
    rw [← integral_finsetSum _ fun g _ ↦ integrable_finsetSum _ fun h _ ↦ by
      simpa [mul_assoc, mul_left_comm, mul_comm] using (hint g h).const_mul (x g * x h)]
    have hsq :
        (fun ω ↦ ∑ g ∈ x.support, ∑ h ∈ x.support,
          (x g * (c g * V ω).re) * (x h * (c h * V ω).re)) =
          fun ω ↦ (∑ g ∈ x.support, x g * (c g * V ω).re) ^ 2 := by
      funext ω
      rw [sq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun g _ ↦ (Finset.mul_sum _ _ _).symm
    rw [hsq]
    exact integral_nonneg fun _ ↦ sq_nonneg _

/-- `reLinearCombCov c V P` is positive semidefinite whenever every `V i` belongs to `L^2(P)`. -/
theorem posSemidef_reLinearCombCov {P : Measure Ω} {m : ℕ}
    (c : Fin m → H → ℂ) {V : Fin m → Ω → ℂ} (hV2 : ∀ i, MemLp (V i) 2 P) :
    (reLinearCombCov c V P).PosSemidef := by
  rw [reLinearCombCov_def]
  refine Finset.sum_induction
    (fun i : Fin m ↦ Matrix.of fun g h ↦ ∫ ω, (c i g * V i ω).re * (c i h * V i ω).re ∂P)
    (fun M ↦ M.PosSemidef) (fun _ _ ha hb ↦ ha.add hb) Matrix.PosSemidef.zero fun i _ ↦ ?_
  exact posSemidef_reMulCov (hV2 i) (c i)

/-- Every coordinate of `reLinearComb c V` has mean zero when every `V i` is integrable with mean
zero. -/
theorem integral_reLinearComb_eq_zero {P : Measure Ω} {m : ℕ}
    (c : Fin m → H → ℂ) {V : Fin m → Ω → ℂ}
    (hV1 : ∀ i, Integrable (V i) P) (hmean : ∀ i, ∫ ω, V i ω ∂P = 0) (h : H) :
    ∫ ω, reLinearComb c V ω h ∂P = 0 := by
  have hsum : (fun ω ↦ reLinearComb c V ω h) = fun ω ↦ ∑ i : Fin m, (c i h * V i ω).re :=
    funext fun ω ↦ by simp [reLinearComb_def]
  have hint (i : Fin m) : Integrable (fun ω ↦ (c i h * V i ω).re) P :=
    Complex.reCLM.integrable_comp ((hV1 i).const_mul (c i h))
  rw [hsum, integral_finsetSum _ fun i _ ↦ hint i]
  exact Finset.sum_eq_zero fun i _ ↦ integral_re_const_mul_eq_zero (hV1 i) (hmean i) (c i h)

/-- For mutually independent centered `L^2(P)` complex random variables `V i`, the covariance of
`reLinearComb c V · g` and `reLinearComb c V · h` equals `reLinearCombCov c V P g h`. -/
theorem covariance_reLinearComb {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ}
    (c : Fin m → H → ℂ) {V : Fin m → Ω → ℂ}
    (hindep : iIndepFun V P) (hmean : ∀ i, ∫ ω, V i ω ∂P = 0)
    (hV2 : ∀ i, MemLp (V i) 2 P) (g h : H) :
    cov[fun ω ↦ reLinearComb c V ω g, fun ω ↦ reLinearComb c V ω h; P] =
      reLinearCombCov c V P g h := by
  have hV1 (i : Fin m) : Integrable (V i) P := (hV2 i).integrable one_le_two
  have hmean_re (i : Fin m) (x : H) : ∫ ω, (c i x * V i ω).re ∂P = 0 :=
    integral_re_const_mul_eq_zero (hV1 i) (hmean i) (c i x)
  have hsum_eq (x : H) :
      (fun ω ↦ reLinearComb c V ω x) = fun ω ↦ ∑ i : Fin m, (c i x * V i ω).re :=
    funext fun ω ↦ by simp [reLinearComb_def]
  rw [hsum_eq g, hsum_eq h,
    covariance_fun_sum_fun_sum (fun i ↦ memLp_re_const_mul (hV2 i) (c i g))
      (fun j ↦ memLp_re_const_mul (hV2 j) (c j h)),
    reLinearCombCov_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · rw [covariance, hmean_re i g, hmean_re i h]
    simp only [sub_zero]
  · intro j _ hji
    have hind_ij : IndepFun (fun ω ↦ (c i g * V i ω).re) (fun ω ↦ (c j h * V j ω).re) P :=
      (hindep.indepFun hji.symm).comp
        (Complex.continuous_re.comp (continuous_const.mul continuous_id)).measurable
        (Complex.continuous_re.comp (continuous_const.mul continuous_id)).measurable
    exact hind_ij.covariance_eq_zero
      (memLp_re_const_mul (hV2 i) (c i g)) (memLp_re_const_mul (hV2 j) (c j h))
  · intro hi; exact absurd (Finset.mem_univ i) hi

end CovarianceDefs

/-! ### 2. Elementary Moment Inequalities and Lindeberg Telescoping Helpers -/

section Helpers

/-- Elementary three-factor AM-GM inequality on `[0, ∞)`:
`a * b * c ≤ (a ^ 3 + b ^ 3 + c ^ 3) / 3`. -/
private lemma mul_mul_le_sum_cube_div_three {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    a * b * c ≤ (a ^ 3 + b ^ 3 + c ^ 3) / 3 := by
  have hfac : a ^ 3 + b ^ 3 + c ^ 3 - 3 * a * b * c =
      (a + b + c) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 2 := by ring
  have hnn : 0 ≤ (a + b + c) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 2 := by positivity
  linarith

/-- Elementary Young inequality for exponents `(3 / 2, 3)` on `[0, ∞)`:
for `0 < t` and `0 ≤ x`, `x ^ 2 ≤ (2 / 3) * x ^ 3 / t + (1 / 3) * t ^ 2`. -/
private lemma sq_le_two_thirds_cube_div_add {x t : ℝ} (hx : 0 ≤ x) (ht : 0 < t) :
    x ^ 2 ≤ 2 / 3 * (x ^ 3 / t) + 1 / 3 * t ^ 2 := by
  have h1 := mul_mul_le_sum_cube_div_three hx hx ht.le
  have h2 : x ^ 2 * t ≤ (2 * x ^ 3 + t ^ 3) / 3 := by linarith
  have h3 : x ^ 2 ≤ ((2 * x ^ 3 + t ^ 3) / 3) / t := (le_div_iff₀ ht).mpr h2
  refine h3.trans_eq ?_
  field_simp [ht.ne']

/-- Probability-measure `L^2`-to-`L^3` moment comparison via Young's inequality:
`(∫ ω, f ω ^ 2 ∂P) ^ 3 ≤ (∫ ω, f ω ^ 3 ∂P) ^ 2` for nonnegative `f` with `f ^ 2, f ^ 3 ∈ L^1(P)`. -/
private lemma integral_sq_cube_le_integral_cube_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ}
    (hf_nn : ∀ ω, 0 ≤ f ω)
    (hf2 : Integrable (fun ω ↦ f ω ^ 2) P)
    (hf3 : Integrable (fun ω ↦ f ω ^ 3) P) :
    (∫ ω, f ω ^ 2 ∂P) ^ 3 ≤ (∫ ω, f ω ^ 3 ∂P) ^ 2 := by
  set I2 : ℝ := ∫ ω, f ω ^ 2 ∂P
  set I3 : ℝ := ∫ ω, f ω ^ 3 ∂P
  have hI2_nn : 0 ≤ I2 := integral_nonneg fun ω ↦ sq_nonneg (f ω)
  have hI3_nn : 0 ≤ I3 := integral_nonneg fun ω ↦ pow_nonneg (hf_nn ω) 3
  rcases eq_or_lt_of_le hI3_nn with hI3_zero | hI3_pos
  · have hI2_zero : I2 = 0 := by
      have hae : (fun ω ↦ f ω ^ 3) =ᵐ[P] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun ω ↦ pow_nonneg (hf_nn ω) 3) hf3).mp hI3_zero.symm
      have hsq_ae : (fun ω ↦ f ω ^ 2) =ᵐ[P] (fun _ ↦ (0 : ℝ)) := hae.mono fun ω hω ↦ by
        have hf0 : f ω = 0 := (pow_eq_zero_iff (by norm_num : 3 ≠ 0)).mp (show f ω ^ 3 = 0 from hω)
        simp [hf0]
      rw [show I2 = ∫ ω, f ω ^ 2 ∂P from rfl, integral_congr_ae hsq_ae, integral_zero]
    rw [hI2_zero, ← hI3_zero]; norm_num
  · set t : ℝ := I3 ^ ((1 : ℝ) / 3)
    have ht_pos : 0 < t := Real.rpow_pos_of_pos hI3_pos _
    have ht3 : t ^ 3 = I3 := by
      dsimp only [t]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hI3_pos.le]
      norm_num
    have hI2_le : I2 ≤ t ^ 2 := by
      have hdom : Integrable (fun ω ↦ 2 / 3 * (f ω ^ 3 / t) + 1 / 3 * t ^ 2) P :=
        ((hf3.div_const t).const_mul (2 / 3)).add (integrable_const _)
      calc I2 ≤ ∫ ω, (2 / 3 * (f ω ^ 3 / t) + 1 / 3 * t ^ 2) ∂P :=
            integral_mono hf2 hdom fun ω ↦ sq_le_two_thirds_cube_div_add (hf_nn ω) ht_pos
        _ = 2 / 3 * (I3 / t) + 1 / 3 * t ^ 2 := by
            rw [integral_add ((hf3.div_const t).const_mul _) (integrable_const _),
              integral_const_mul, integral_div, integral_const]
            simp [I3]
        _ = t ^ 2 := by
            rw [← ht3]
            field_simp [ht_pos.ne']
            ring
    calc I2 ^ 3 ≤ (t ^ 2) ^ 3 := pow_le_pow_left₀ hI2_nn hI2_le 3
      _ = (t ^ 3) ^ 2 := by ring
      _ = I3 ^ 2 := by rw [ht3]

/-- Three-factor Hölder inequality for nonnegative `L^3` functions on a measure space:
`∫ a * b * c ∂μ ≤ (∫ a ^ 3 ∂μ) ^ (1 / 3) * (∫ b ^ 3 ∂μ) ^ (1 / 3) * (∫ c ^ 3 ∂μ) ^ (1 / 3)`. -/
private lemma integral_mul_mul_le_rpow_cube {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {a b c : Ω → ℝ}
    (ha_nn : ∀ ω, 0 ≤ a ω) (hb_nn : ∀ ω, 0 ≤ b ω) (hc_nn : ∀ ω, 0 ≤ c ω)
    (habc : Integrable (fun ω ↦ a ω * b ω * c ω) μ)
    (ha3 : Integrable (fun ω ↦ a ω ^ 3) μ)
    (hb3 : Integrable (fun ω ↦ b ω ^ 3) μ)
    (hc3 : Integrable (fun ω ↦ c ω ^ 3) μ) :
    ∫ ω, a ω * b ω * c ω ∂μ ≤
      (∫ ω, a ω ^ 3 ∂μ) ^ ((1 : ℝ) / 3) *
        (∫ ω, b ω ^ 3 ∂μ) ^ ((1 : ℝ) / 3) *
        (∫ ω, c ω ^ 3 ∂μ) ^ ((1 : ℝ) / 3) := by
  set A : ℝ := ∫ ω, a ω ^ 3 ∂μ
  set B : ℝ := ∫ ω, b ω ^ 3 ∂μ
  set C : ℝ := ∫ ω, c ω ^ 3 ∂μ
  have hA_nn : 0 ≤ A := integral_nonneg fun ω ↦ pow_nonneg (ha_nn ω) 3
  have hB_nn : 0 ≤ B := integral_nonneg fun ω ↦ pow_nonneg (hb_nn ω) 3
  have hC_nn : 0 ≤ C := integral_nonneg fun ω ↦ pow_nonneg (hc_nn ω) 3
  by_cases hzero : A = 0 ∨ B = 0 ∨ C = 0
  · have hprod_ae : (fun ω ↦ a ω * b ω * c ω) =ᵐ[μ] fun _ ↦ (0 : ℝ) := by
      rcases hzero with hA0 | hB0 | hC0
      · have hae : (fun ω ↦ a ω ^ 3) =ᵐ[μ] 0 :=
          (integral_eq_zero_iff_of_nonneg (fun ω ↦ pow_nonneg (ha_nn ω) 3) ha3).mp hA0
        refine hae.mono fun ω hω ↦ ?_
        have h0 : a ω = 0 := (pow_eq_zero_iff (by norm_num : 3 ≠ 0)).mp (show a ω ^ 3 = 0 from hω)
        simp [h0]
      · have hae : (fun ω ↦ b ω ^ 3) =ᵐ[μ] 0 :=
          (integral_eq_zero_iff_of_nonneg (fun ω ↦ pow_nonneg (hb_nn ω) 3) hb3).mp hB0
        refine hae.mono fun ω hω ↦ ?_
        have h0 : b ω = 0 := (pow_eq_zero_iff (by norm_num : 3 ≠ 0)).mp (show b ω ^ 3 = 0 from hω)
        simp [h0]
      · have hae : (fun ω ↦ c ω ^ 3) =ᵐ[μ] 0 :=
          (integral_eq_zero_iff_of_nonneg (fun ω ↦ pow_nonneg (hc_nn ω) 3) hc3).mp hC0
        refine hae.mono fun ω hω ↦ ?_
        have h0 : c ω = 0 := (pow_eq_zero_iff (by norm_num : 3 ≠ 0)).mp (show c ω ^ 3 = 0 from hω)
        simp [h0]
    rw [integral_congr_ae hprod_ae, integral_zero]
    positivity
  · push Not at hzero
    obtain ⟨hA_ne, hB_ne, hC_ne⟩ := hzero
    have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA_ne)
    have hB_pos : 0 < B := lt_of_le_of_ne hB_nn (Ne.symm hB_ne)
    have hC_pos : 0 < C := lt_of_le_of_ne hC_nn (Ne.symm hC_ne)
    set α : ℝ := A ^ ((1 : ℝ) / 3)
    set β : ℝ := B ^ ((1 : ℝ) / 3)
    set γ : ℝ := C ^ ((1 : ℝ) / 3)
    have hα_pos : 0 < α := Real.rpow_pos_of_pos hA_pos _
    have hβ_pos : 0 < β := Real.rpow_pos_of_pos hB_pos _
    have hγ_pos : 0 < γ := Real.rpow_pos_of_pos hC_pos _
    have hα3 : α ^ 3 = A := by
      dsimp only [α]; rw [← Real.rpow_natCast, ← Real.rpow_mul hA_pos.le]; norm_num
    have hβ3 : β ^ 3 = B := by
      dsimp only [β]; rw [← Real.rpow_natCast, ← Real.rpow_mul hB_pos.le]; norm_num
    have hγ3 : γ ^ 3 = C := by
      dsimp only [γ]; rw [← Real.rpow_natCast, ← Real.rpow_mul hC_pos.le]; norm_num
    have h12 : Integrable (fun ω ↦ a ω ^ 3 / A + b ω ^ 3 / B) μ :=
      (ha3.div_const A).add (hb3.div_const B)
    have h123 : Integrable (fun ω ↦ (a ω ^ 3 / A + b ω ^ 3 / B) + c ω ^ 3 / C) μ :=
      h12.add (hc3.div_const C)
    have hdom : Integrable (fun ω ↦
        (a ω ^ 3 / A + b ω ^ 3 / B + c ω ^ 3 / C) / 3 * (α * β * γ)) μ :=
      (h123.div_const 3).mul_const _
    have hpt (ω : Ω) :
        a ω * b ω * c ω ≤ (a ω ^ 3 / A + b ω ^ 3 / B + c ω ^ 3 / C) / 3 * (α * β * γ) := by
      have ham := mul_mul_le_sum_cube_div_three
        (div_nonneg (ha_nn ω) hα_pos.le) (div_nonneg (hb_nn ω) hβ_pos.le)
        (div_nonneg (hc_nn ω) hγ_pos.le)
      have hmul := mul_le_mul_of_nonneg_right ham (by positivity : 0 ≤ α * β * γ)
      have hlhs : a ω / α * (b ω / β) * (c ω / γ) * (α * β * γ) = a ω * b ω * c ω := by
        field_simp [hα_pos.ne', hβ_pos.ne', hγ_pos.ne']
      have hrhs : ((a ω / α) ^ 3 + (b ω / β) ^ 3 + (c ω / γ) ^ 3) / 3 * (α * β * γ) =
          (a ω ^ 3 / A + b ω ^ 3 / B + c ω ^ 3 / C) / 3 * (α * β * γ) := by
        rw [div_pow, div_pow, div_pow, hα3, hβ3, hγ3]
      linarith
    have hsum_int :
        ∫ ω, (a ω ^ 3 / A + b ω ^ 3 / B + c ω ^ 3 / C) ∂μ = A / A + B / B + C / C := by
      change ∫ ω, ((fun x ↦ a x ^ 3 / A + b x ^ 3 / B) ω + (fun x ↦ c x ^ 3 / C) ω) ∂μ = _
      rw [integral_add h12 (hc3.div_const C)]
      change (∫ ω, ((fun x ↦ a x ^ 3 / A) ω + (fun x ↦ b x ^ 3 / B) ω) ∂μ) + _ = _
      rw [integral_add (ha3.div_const A) (hb3.div_const B),
        integral_div, integral_div, integral_div]
    calc ∫ ω, a ω * b ω * c ω ∂μ
        ≤ ∫ ω, (a ω ^ 3 / A + b ω ^ 3 / B + c ω ^ 3 / C) / 3 * (α * β * γ) ∂μ :=
          integral_mono habc hdom hpt
      _ = ((A / A + B / B + C / C) / 3) * (α * β * γ) := by
          rw [integral_mul_const, integral_div, hsum_int]
      _ = α * β * γ := by field_simp [hA_pos.ne', hB_pos.ne', hC_pos.ne']; ring

/-- Cubic expansion identity `(∑ r : ι, g r) ^ 3 = ∑ r, ∑ s, ∑ t, g r * g s * g t`. -/
private lemma sum_cube_eq_triple_sum {ι : Type*} [Fintype ι] (g : ι → ℝ) :
    (∑ r : ι, g r) ^ 3 = ∑ r : ι, ∑ s : ι, ∑ t : ι, g r * g s * g t := by
  have hsq : (∑ r : ι, g r) ^ 2 = ∑ r : ι, ∑ s : ι, g r * g s := by
    rw [sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun r _ ↦ Finset.mul_sum _ _ _
  rw [pow_succ, hsq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun s _ ↦ Finset.mul_sum _ _ _

/-- Elementary Minkowski `L^3` bound via triple Hölder:
`∫ (∑ r, |f r|) ^ 3 ∂μ ≤ (∑ r, (∫ |f r| ^ 3 ∂μ) ^ (1 / 3)) ^ 3`. -/
private lemma integral_sum_abs_cube_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} {f : ι → Ω → ℝ}
    (hf3 : ∀ r, MemLp (f r) 3 μ) :
    ∫ ω, (∑ r : ι, |f r ω|) ^ 3 ∂μ ≤
      (∑ r : ι, (∫ ω, |f r ω| ^ 3 ∂μ) ^ ((1 : ℝ) / 3)) ^ 3 := by
  have hint3 (r : ι) : Integrable (fun ω ↦ |f r ω| ^ 3) μ := by
    simpa [Real.norm_eq_abs] using (hf3 r).integrable_norm_rpow (by simp) (by simp)
  have hint_triple (r s t : ι) : Integrable (fun ω ↦ |f r ω| * |f s ω| * |f t ω|) μ := by
    have hmeas : AEStronglyMeasurable (fun ω ↦ |f r ω| * |f s ω| * |f t ω|) μ :=
      ((hf3 r).aestronglyMeasurable.norm.mul (hf3 s).aestronglyMeasurable.norm).mul
        (hf3 t).aestronglyMeasurable.norm
    have hdom : Integrable (fun ω ↦ (|f r ω| ^ 3 + |f s ω| ^ 3 + |f t ω| ^ 3) / 3) μ :=
      (((hint3 r).add (hint3 s)).add (hint3 t)).div_const 3
    refine hdom.mono' hmeas (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_mul_le_sum_cube_div_three (abs_nonneg _) (abs_nonneg _) (abs_nonneg _)
  have hexpand :
      (fun ω ↦ (∑ r : ι, |f r ω|) ^ 3) =
        fun ω ↦ ∑ r : ι, ∑ s : ι, ∑ t : ι, |f r ω| * |f s ω| * |f t ω| :=
    funext fun ω ↦ sum_cube_eq_triple_sum fun r ↦ |f r ω|
  rw [hexpand,
    integral_finsetSum _ fun r _ ↦
      integrable_finsetSum _ fun s _ ↦ integrable_finsetSum _ fun t _ ↦ hint_triple r s t,
    sum_cube_eq_triple_sum (fun r ↦ (∫ ω, |f r ω| ^ 3 ∂μ) ^ ((1 : ℝ) / 3))]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  rw [integral_finsetSum _ fun s _ ↦ integrable_finsetSum _ fun t _ ↦ hint_triple r s t]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  rw [integral_finsetSum _ fun t _ ↦ hint_triple r s t]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  exact integral_mul_mul_le_rpow_cube (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _)
    (fun _ ↦ abs_nonneg _) (hint_triple r s t) (hint3 r) (hint3 s) (hint3 t)

/-- Third absolute moment bound for a centered real Gaussian:
`∫ |x| ^ 3 ∂gaussianReal 0 v ≤ 2 * (v : ℝ) ^ (3 / 2 : ℝ)`. -/
private lemma integral_abs_cube_gaussianReal_le_two_rpow (v : ℝ≥0) :
    ∫ x, |x| ^ 3 ∂gaussianReal 0 v ≤ 2 * (v : ℝ) ^ ((3 : ℝ) / 2) := by
  have hraw := integral_abs_sub_pow_gaussianReal 0 v 3
  simp only [sub_zero, Nat.cast_ofNat] at hraw
  rw [hraw]
  have hGamma : Gamma (((3 : ℝ) + 1) / 2) = 1 := by
    rw [show ((3 : ℝ) + 1) / 2 = 2 by norm_num, Real.Gamma_two]
  rw [hGamma, mul_one, Real.mul_rpow zero_le_two (NNReal.coe_nonneg v)]
  have h2pow : (2 : ℝ) ^ ((3 : ℝ) / 2) = 2 * √2 := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add zero_lt_two,
      Real.rpow_one, ← Real.sqrt_eq_rpow]
  rw [h2pow]
  have hpi : √2 / √π ≤ 1 := by
    rw [div_le_one (Real.sqrt_pos.mpr Real.pi_pos)]
    exact Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])
  calc 2 * √2 * (v : ℝ) ^ ((3 : ℝ) / 2) / √π
      = (√2 / √π) * (2 * (v : ℝ) ^ ((3 : ℝ) / 2)) := by ring
    _ ≤ 1 * (2 * (v : ℝ) ^ ((3 : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_right hpi (by positivity)
    _ = 2 * (v : ℝ) ^ ((3 : ℝ) / 2) := one_mul _

/-- Telescoping sum over hybrid product measures `Measure.pi (hybrid m)` on `Fin n → E`:
changing `n` independent coordinates one at a time from `μ` to `ν`. -/
private lemma integral_pi_sub_integral_pi_eq_sum {E : Type*} [MeasurableSpace E] [AddCommMonoid E]
    [MeasurableAdd₂ E] {n : ℕ} (μ ν : Fin n → Measure E) [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, IsProbabilityMeasure (ν i)] {f : E → ℝ}
    (hf_meas : Measurable f) (hf_bd : ∃ C : ℝ, ∀ x, |f x| ≤ C) :
    (∫ x, f (∑ i : Fin n, x i) ∂Measure.pi μ) - (∫ x, f (∑ i : Fin n, x i) ∂Measure.pi ν) =
      ∑ m : Fin n,
        let ρ : Fin n → Measure E := fun i ↦ if i.val < m.val then ν i else μ i
        ∫ x, ((∫ y, f ((∑ i ∈ Finset.univ.erase m, x i) + y) ∂μ m) -
              (∫ y, f ((∑ i ∈ Finset.univ.erase m, x i) + y) ∂ν m)) ∂Measure.pi ρ := by
  classical
  obtain ⟨C, hC⟩ := hf_bd
  rcases n with _ | k
  · simp
  let hybrid : ℕ → Fin (k + 1) → Measure E := fun r i ↦ if i.val < r then ν i else μ i
  have hprob_hyb (r : ℕ) (i : Fin (k + 1)) : IsProbabilityMeasure (hybrid r i) := by
    dsimp only [hybrid]; split_ifs <;> infer_instance
  let F : (Fin (k + 1) → E) → ℝ := fun x ↦ f (∑ i : Fin (k + 1), x i)
  have hF_meas : Measurable F :=
    hf_meas.comp (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i)
  have hF_int (r : ℕ) : Integrable F (Measure.pi (hybrid r)) :=
    (integrable_const C).mono' hF_meas.aestronglyMeasurable (ae_of_all _ fun x ↦ hC _)
  have h0 : Measure.pi (hybrid 0) = Measure.pi μ :=
    congrArg Measure.pi (funext fun i ↦ by simp [hybrid])
  have hn : Measure.pi (hybrid (k + 1)) = Measure.pi ν :=
    congrArg Measure.pi (funext fun i ↦ by simp [hybrid, i.isLt])
  have htele :
      (∫ x, F x ∂Measure.pi (hybrid 0)) - (∫ x, F x ∂Measure.pi (hybrid (k + 1))) =
        ∑ m : Fin (k + 1),
          ((∫ x, F x ∂Measure.pi (hybrid m.val)) -
            (∫ x, F x ∂Measure.pi (hybrid (m.val + 1)))) := by
    have hsum := Fin.sum_univ_eq_sum_range
      (fun r ↦ (∫ x, F x ∂Measure.pi (hybrid r)) - (∫ x, F x ∂Measure.pi (hybrid (r + 1))))
      (k + 1)
    rw [hsum]
    have hrange : ∀ N : ℕ, ∑ r ∈ Finset.range N,
        ((∫ x, F x ∂Measure.pi (hybrid r)) - (∫ x, F x ∂Measure.pi (hybrid (r + 1)))) =
        (∫ x, F x ∂Measure.pi (hybrid 0)) - (∫ x, F x ∂Measure.pi (hybrid N)) := by
      intro N; induction N with
      | zero => simp
      | succ r ih => rw [Finset.sum_range_succ, ih]; ring
    exact (hrange (k + 1)).symm
  rw [← h0, ← hn, htele]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  let ρ : Fin (k + 1) → Measure E := hybrid m.val
  have hρ_m : ρ m = μ m := by simp [ρ, hybrid]
  have hstep1 :
      ∫ x, F x ∂Measure.pi (hybrid m.val) =
        ∫ x, ∫ y, F (Function.update x m y) ∂μ m ∂Measure.pi ρ := by
    have h := TauCeti.integral_integral_update_pi ρ m (hF_int m.val)
    rw [hρ_m] at h
    exact h.symm
  have hstep2 :
      ∫ x, F x ∂Measure.pi (hybrid (m.val + 1)) =
        ∫ x, ∫ y, F (Function.update x m y) ∂ν m ∂Measure.pi ρ := by
    let ρ' : Fin (k + 1) → Measure E := hybrid (m.val + 1)
    have hρ'_m : ρ' m = ν m := by simp [ρ', hybrid]
    have h1 := (TauCeti.integral_integral_update_pi ρ' m (hF_int (m.val + 1))).symm
    rw [hρ'_m] at h1
    let G : (Fin (k + 1) → E) → ℝ := fun x ↦ ∫ y, F (Function.update x m y) ∂ν m
    change ∫ x, F x ∂Measure.pi ρ' = ∫ x, G x ∂Measure.pi ρ
    rw [h1]
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ E) m
    have hmp' := (measurePreserving_piFinSuccAbove ρ' m).symm
    have hmp := (measurePreserving_piFinSuccAbove ρ m).symm
    have hmeas_p :
        Measurable (fun p : (Fin (k + 1) → E) × E ↦ F (Function.update p.1 m p.2)) :=
      hF_meas.comp (Measurable.of_eval fun i ↦ by
        by_cases hi : i = m
        · subst hi; simpa using measurable_snd
        · simp only [Function.update_of_ne hi]
          exact (measurable_pi_apply i).comp measurable_fst)
    have hint_g' : Integrable G (Measure.pi ρ') :=
      ((integrable_const C).mono' hmeas_p.aestronglyMeasurable
        (ae_of_all _ fun p ↦ hC _)).integral_prod_left
    have hint_g : Integrable G (Measure.pi ρ) :=
      ((integrable_const C).mono' hmeas_p.aestronglyMeasurable
        (ae_of_all _ fun p ↦ hC _)).integral_prod_left
    have hint_e' : Integrable (fun p : E × (Fin k → E) ↦ G (e.symm p))
        ((ρ' m).prod (Measure.pi fun j ↦ ρ' (m.succAbove j))) :=
      hmp'.integrable_comp_of_integrable hint_g'
    have hint_e : Integrable (fun p : E × (Fin k → E) ↦ G (e.symm p))
        ((ρ m).prod (Measure.pi fun j ↦ ρ (m.succAbove j))) :=
      hmp.integrable_comp_of_integrable hint_g
    have htail : (fun j : Fin k ↦ ρ' (m.succAbove j)) = fun j ↦ ρ (m.succAbove j) := by
      funext j
      have hne : (m.succAbove j).val ≠ m.val := Fin.ext_iff.not.mp (Fin.succAbove_ne m j)
      have hlt : (m.succAbove j).val < m.val + 1 ↔ (m.succAbove j).val < m.val := by omega
      simp only [ρ', ρ, hybrid, hlt]
    have hupd_e (z : E) (w : Fin k → E) (y : E) :
        Function.update (e.symm (z, w)) m y = e.symm (y, w) := by
      ext i
      refine Fin.succAboveCases m ?_ ?_ i
      · simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
      · intro j
        simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    have hG_indep (z : E) (w : Fin k → E) : G (e.symm (z, w)) = G (e.symm (0, w)) := by
      dsimp only [G]
      simp_rw [hupd_e]
    rw [← hmp'.integral_comp', ← hmp.integral_comp',
      integral_prod _ hint_e', integral_prod _ hint_e]
    simp_rw [hG_indep]
    rw [integral_const, probReal_univ, one_smul,
      integral_const, probReal_univ, one_smul, htail]
  have hF_upd (x : Fin (k + 1) → E) (y : E) :
      F (Function.update x m y) = f ((∑ i ∈ Finset.univ.erase m, x i) + y) := by
    dsimp only [F]
    congr 1
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m), Function.update_self, add_comm]
    congr 1
    exact Finset.sum_congr rfl fun i hi ↦ Function.update_of_ne (Finset.mem_erase.mp hi).1 y x
  simp_rw [hF_upd] at hstep1 hstep2
  have hmeas_p : Measurable (fun p : (Fin (k + 1) → E) × E ↦
      f ((∑ i ∈ Finset.univ.erase m, p.1 i) + p.2)) :=
    hf_meas.comp ((Finset.measurable_sum _ fun i _ ↦
      (measurable_pi_apply i).comp measurable_fst).add measurable_snd)
  have hint1 : Integrable (fun x ↦ ∫ y, f ((∑ i ∈ Finset.univ.erase m, x i) + y) ∂μ m)
      (Measure.pi ρ) :=
    ((integrable_const C).mono' hmeas_p.aestronglyMeasurable
      (ae_of_all _ fun p ↦ hC _)).integral_prod_left
  have hint2 : Integrable (fun x ↦ ∫ y, f ((∑ i ∈ Finset.univ.erase m, x i) + y) ∂ν m)
      (Measure.pi ρ) :=
    ((integrable_const C).mono' hmeas_p.aestronglyMeasurable
      (ae_of_all _ fun p ↦ hC _)).integral_prod_left
  rw [hstep1, hstep2, ← integral_sub hint1 hint2]

/-- Pushforward of `Measure.pi (fun i ↦ multivariateGaussian 0 (S i))` under summation
`x ↦ ∑ i, x i` is `multivariateGaussian 0 (∑ i, S i)` when every `S i` is PSD. -/
private lemma map_sum_pi_multivariateGaussian {H : Type*} [Fintype H] [DecidableEq H]
    {n : ℕ} (S : Fin n → Matrix H H ℝ) (hS : ∀ i, (S i).PosSemidef) :
    (Measure.pi fun i : Fin n ↦ multivariateGaussian 0 (S i)).map (fun x ↦ ∑ i : Fin n, x i) =
      multivariateGaussian 0 (∑ i : Fin n, S i) := by
  induction n with
  | zero =>
    simp [multivariateGaussian_zero_right]
  | succ n ih =>
    have hmeas_sum : Measurable
        (fun x : Fin (n + 1) → EuclideanSpace ℝ H ↦ ∑ i : Fin (n + 1), x i) :=
      Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i
    have hmp := (measurePreserving_piFinSuccAbove
      (fun i : Fin (n + 1) ↦ multivariateGaussian 0 (S i)) 0).symm
    have hcomp : (fun x : Fin (n + 1) → EuclideanSpace ℝ H ↦ ∑ i : Fin (n + 1), x i) ∘
        (MeasurableEquiv.piFinSuccAbove
          (fun _ : Fin (n + 1) ↦ EuclideanSpace ℝ H) 0).symm =
        fun p : EuclideanSpace ℝ H × (Fin n → EuclideanSpace ℝ H) ↦
          p.1 + ∑ i : Fin n, p.2 i := by
      funext ⟨a, w⟩
      simp only [Function.comp_apply, MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons,
        Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [← hmp.map_eq, Measure.map_map hmeas_sum hmp.measurable, hcomp]
    have hsucc : (fun j : Fin n ↦ multivariateGaussian 0 (S (Fin.succAbove 0 j))) =
        fun j : Fin n ↦ multivariateGaussian 0 (S j.succ) := funext fun j ↦ by simp
    rw [hsucc]
    have hconv : ((multivariateGaussian 0 (S 0)).prod
        (Measure.pi fun i : Fin n ↦ multivariateGaussian 0 (S i.succ))).map
          (fun p : EuclideanSpace ℝ H × (Fin n → EuclideanSpace ℝ H) ↦
            p.1 + ∑ i : Fin n, p.2 i) =
        (multivariateGaussian 0 (S 0)) ∗
          ((Measure.pi fun i : Fin n ↦ multivariateGaussian 0 (S i.succ)).map
            (fun w : Fin n → EuclideanSpace ℝ H ↦ ∑ i : Fin n, w i)) := by
      symm
      rw [Measure.conv, ← Measure.map_id (μ := multivariateGaussian 0 (S 0)),
        Measure.map_prod_map _ _ measurable_id
          (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i),
        Measure.map_map (by fun_prop) (by fun_prop), Measure.map_id]
      rfl
    have hS_sum : (∑ i : Fin n, S i.succ).PosSemidef := by
      refine Finset.sum_induction (fun i : Fin n ↦ S i.succ) (fun M ↦ M.PosSemidef)
        (fun _ _ ha hb ↦ ha.add hb) Matrix.PosSemidef.zero fun i _ ↦ hS i.succ
    rw [hconv, ih (fun i ↦ S i.succ) (fun i ↦ hS i.succ),
      multivariateGaussian_conv_multivariateGaussian 0 0 (hS 0) hS_sum, zero_add,
      Fin.sum_univ_succ]

end Helpers

/-! ### 3. Multivariate Normal Approximation and Harper's Normal Approximation Result -/

section NormalApproximation

/-- Single-step cubic Taylor comparison on `EuclideanSpace ℝ H` between two probability laws `μ`
and `ν` with matching zero means and matching covariance matrices. -/
private lemma abs_integral_quinticProduct_add_sub_le
    {H : Type*} [Fintype H]
    (μ ν : Measure (EuclideanSpace ℝ H)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {η : ℝ} (hη : 0 < η) (t : Fin (Fintype.card H) → ℝ) (e : H ≃ Fin (Fintype.card H))
    (w : EuclideanSpace ℝ H)
    (hμ_Lp3 : ∀ h, MemLp (fun z : EuclideanSpace ℝ H ↦ z h) 3 μ)
    (hν_Lp3 : ∀ h, MemLp (fun z : EuclideanSpace ℝ H ↦ z h) 3 ν)
    (hmean_eq : ∀ h, ∫ z, z h ∂μ = ∫ z, z h ∂ν)
    (hcov_eq : ∀ g h, ∫ z, z g * z h ∂μ = ∫ z, z g * z h ∂ν) :
    |(∫ y, quinticProduct η t (fun r ↦ (w + y) (e.symm r)) ∂μ) -
        (∫ y, quinticProduct η t (fun r ↦ (w + y) (e.symm r)) ∂ν)| ≤
      10 * η⁻¹ ^ 3 * ((∫ y, (∑ r, |y (e.symm r)|) ^ 3 ∂μ) +
        (∫ y, (∑ r, |y (e.symm r)|) ^ 3 ∂ν)) := by
  let k : ℕ := Fintype.card H
  let Φe : EuclideanSpace ℝ H → ℝ := fun z ↦ quinticProduct η t (fun r : Fin k ↦ z (e.symm r))
  have hΦe_meas : Measurable Φe :=
    ((continuous_quinticProduct η t).comp
      (continuous_pi fun r ↦ (EuclideanSpace.proj (𝕜 := ℝ) (e.symm r)).continuous)).measurable
  let wf : Fin k → ℝ := fun r ↦ w (e.symm r)
  let Q : EuclideanSpace ℝ H → ℝ := fun y ↦
    quinticProduct η t wf +
      (∑ r : Fin k, quinticProductPartial η t r wf * y (e.symm r)) +
      (∑ r : Fin k, ∑ q : Fin k,
        quinticProductPartial2 η t r q wf * y (e.symm r) * y (e.symm q)) / 2
  have hsum_int (τ : Measure (EuclideanSpace ℝ H)) [IsProbabilityMeasure τ]
      (hLp3 : ∀ h, MemLp (fun z : EuclideanSpace ℝ H ↦ z h) 3 τ) :
      Integrable (fun y : EuclideanSpace ℝ H ↦ (∑ r : Fin k, |y (e.symm r)|) ^ 3) τ := by
    have hsum_Lp : MemLp (fun y : EuclideanSpace ℝ H ↦ ∑ r : Fin k, |y (e.symm r)|) 3 τ :=
      memLp_finsetSum _ fun r _ ↦ (hLp3 (e.symm r)).norm
    refine (hsum_Lp.integrable_norm_rpow (by simp) (by simp)).congr (ae_of_all _ fun y ↦ ?_)
    have hnn : 0 ≤ ∑ r : Fin k, |y (e.symm r)| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    simp [Real.norm_eq_abs, abs_of_nonneg hnn]
  have hQ_eval (τ : Measure (EuclideanSpace ℝ H)) [IsProbabilityMeasure τ]
      (hLp3 : ∀ h, MemLp (fun z : EuclideanSpace ℝ H ↦ z h) 3 τ) :
      ∫ y, Q y ∂τ =
        quinticProduct η t wf +
          (∑ r : Fin k, quinticProductPartial η t r wf * (∫ y, y (e.symm r) ∂τ)) +
          (∑ r : Fin k, ∑ q : Fin k,
            quinticProductPartial2 η t r q wf * (∫ y, y (e.symm r) * y (e.symm q) ∂τ)) / 2 := by
    have hLp2 (h : H) : MemLp (fun z : EuclideanSpace ℝ H ↦ z h) 2 τ :=
      (hLp3 h).mono_exponent (by norm_num)
    have h1 (h : H) : Integrable (fun z : EuclideanSpace ℝ H ↦ z h) τ :=
      (hLp3 h).integrable (by norm_num)
    have h2 (g h : H) : Integrable (fun z : EuclideanSpace ℝ H ↦ z g * z h) τ :=
      (hLp2 g).integrable_mul (hLp2 h)
    dsimp only [Q]
    have hint_lin : Integrable (fun y : EuclideanSpace ℝ H ↦
        ∑ r : Fin k, quinticProductPartial η t r wf * y (e.symm r)) τ :=
      integrable_finsetSum _ fun r _ ↦ (h1 (e.symm r)).const_mul _
    have hint_quad : Integrable (fun y : EuclideanSpace ℝ H ↦
        (∑ r : Fin k, ∑ q : Fin k,
          quinticProductPartial2 η t r q wf * y (e.symm r) * y (e.symm q)) / 2) τ :=
      (integrable_finsetSum _ fun r _ ↦ integrable_finsetSum _ fun q _ ↦ by
        simpa [mul_assoc] using
          (h2 (e.symm r) (e.symm q)).const_mul (quinticProductPartial2 η t r q wf)).div_const 2
    have hadd1 : Integrable (fun y : EuclideanSpace ℝ H ↦
        quinticProduct η t wf +
          ∑ r : Fin k, quinticProductPartial η t r wf * y (e.symm r)) τ :=
      (integrable_const _).add hint_lin
    rw [integral_add hadd1 hint_quad,
      integral_add (integrable_const _) hint_lin, integral_const, integral_div,
      integral_finsetSum _ fun r _ ↦ (h1 (e.symm r)).const_mul _,
      integral_finsetSum _ fun r _ ↦ integrable_finsetSum _ fun q _ ↦ by
        simpa [mul_assoc] using
          (h2 (e.symm r) (e.symm q)).const_mul (quinticProductPartial2 η t r q wf)]
    simp only [probReal_univ, one_smul]
    congr 1
    · congr 1
      exact Finset.sum_congr rfl fun r _ ↦ integral_const_mul _ _
    · congr 1
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [integral_finsetSum _ fun q _ ↦ by
        simpa [mul_assoc] using
          (h2 (e.symm r) (e.symm q)).const_mul (quinticProductPartial2 η t r q wf)]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      simp_rw [mul_assoc]
      exact integral_const_mul _ _
  have hQ_eq : ∫ y, Q y ∂μ = ∫ y, Q y ∂ν := by
    rw [hQ_eval μ hμ_Lp3, hQ_eval ν hν_Lp3]
    simp_rw [hmean_eq, hcov_eq]
  have hrem (τ : Measure (EuclideanSpace ℝ H)) [IsProbabilityMeasure τ]
      (hLp3 : ∀ h, MemLp (fun z : EuclideanSpace ℝ H ↦ z h) 3 τ) :
      |(∫ y, Φe (w + y) ∂τ) - (∫ y, Q y ∂τ)| ≤
        10 * η⁻¹ ^ 3 * ∫ y, (∑ r : Fin k, |y (e.symm r)|) ^ 3 ∂τ := by
    have hLp2 (h : H) : MemLp (fun z : EuclideanSpace ℝ H ↦ z h) 2 τ :=
      (hLp3 h).mono_exponent (by norm_num)
    have h1 (h : H) : Integrable (fun z : EuclideanSpace ℝ H ↦ z h) τ :=
      (hLp3 h).integrable (by norm_num)
    have h2 (g h : H) : Integrable (fun z : EuclideanSpace ℝ H ↦ z g * z h) τ :=
      (hLp2 g).integrable_mul (hLp2 h)
    have h3 := hsum_int τ hLp3
    have hf_int : Integrable (fun y ↦ Φe (w + y)) τ :=
      (integrable_const (1 : ℝ)).mono'
        (hΦe_meas.comp (measurable_const.add measurable_id)).aestronglyMeasurable
        (ae_of_all _ fun y ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (quinticProduct_nonneg _ _ _)]
          exact quinticProduct_le_one _ _ _)
    have hQ_int : Integrable Q τ :=
      ((integrable_const _).add
        (integrable_finsetSum _ fun r _ ↦ (h1 (e.symm r)).const_mul _)).add
        ((integrable_finsetSum _ fun r _ ↦ integrable_finsetSum _ fun q _ ↦ by
          simpa [mul_assoc] using
            (h2 (e.symm r) (e.symm q)).const_mul
              (quinticProductPartial2 η t r q wf)).div_const 2)
    rw [← integral_sub hf_int hQ_int]
    calc |∫ y, (Φe (w + y) - Q y) ∂τ|
        ≤ ∫ y, |Φe (w + y) - Q y| ∂τ := abs_integral_le_integral_abs
      _ ≤ ∫ y, 10 * η⁻¹ ^ 3 * (∑ r : Fin k, |y (e.symm r)|) ^ 3 ∂τ :=
          integral_mono (hf_int.sub hQ_int).abs (h3.const_mul _) fun y ↦ by
            have htay := abs_quinticProduct_sub_quadratic_le hη t wf (fun r ↦ y (e.symm r))
            have harg : wf + (fun r ↦ y (e.symm r)) = fun r ↦ (w + y) (e.symm r) :=
              funext fun r ↦ rfl
            rw [harg] at htay
            simpa [Φe, Q, sub_sub] using htay
      _ = 10 * η⁻¹ ^ 3 * ∫ y, (∑ r : Fin k, |y (e.symm r)|) ^ 3 ∂τ := integral_const_mul _ _
  have hsplit : (∫ y, Φe (w + y) ∂μ) - (∫ y, Φe (w + y) ∂ν) =
      ((∫ y, Φe (w + y) ∂μ) - (∫ y, Q y ∂μ)) -
        ((∫ y, Φe (w + y) ∂ν) - (∫ y, Q y ∂ν)) := by rw [hQ_eq]; ring
  change |(∫ y, Φe (w + y) ∂μ) - (∫ y, Φe (w + y) ∂ν)| ≤ _
  rw [hsplit]
  calc |((∫ y, Φe (w + y) ∂μ) - (∫ y, Q y ∂μ)) -
          ((∫ y, Φe (w + y) ∂ν) - (∫ y, Q y ∂ν))|
      ≤ |(∫ y, Φe (w + y) ∂μ) - (∫ y, Q y ∂μ)| +
          |(∫ y, Φe (w + y) ∂ν) - (∫ y, Q y ∂ν)| := abs_sub _ _
    _ ≤ 10 * η⁻¹ ^ 3 * (∫ y, (∑ r, |y (e.symm r)|) ^ 3 ∂μ) +
          10 * η⁻¹ ^ 3 * (∫ y, (∑ r, |y (e.symm r)|) ^ 3 ∂ν) :=
        add_le_add (hrem μ hμ_Lp3) (hrem ν hν_Lp3)
    _ = 10 * η⁻¹ ^ 3 * ((∫ y, (∑ r, |y (e.symm r)|) ^ 3 ∂μ) +
          (∫ y, (∑ r, |y (e.symm r)|) ^ 3 ∂ν)) := by ring

/-- Cubic `ℓ^1`-norm moment bound for a centered multivariate Gaussian whose covariance comes from
`V : Ω → ℂ` and weights `c : H → ℂ`. -/
private lemma integral_sum_abs_cube_multivariateGaussian_reMul_le
    {Ω H : Type*} [MeasurableSpace Ω] [Fintype H] [DecidableEq H]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {V : Ω → ℂ} (hV3 : MemLp V 3 P) (c : H → ℂ) (e : H ≃ Fin (Fintype.card H)) :
    let S : Matrix H H ℝ := Matrix.of fun g h ↦ ∫ ω, (c g * V ω).re * (c h * V ω).re ∂P
    ∫ y, (∑ r, |y (e.symm r)|) ^ 3 ∂multivariateGaussian 0 S ≤
      2 * (∫ ω, ‖V ω‖ ^ 3 ∂P) * (∑ h : H, ‖c h‖) ^ 3 := by
  intro S
  have hV2 : MemLp V 2 P := hV3.mono_exponent (by norm_num)
  have hS_psd : S.PosSemidef := posSemidef_reMulCov hV2 c
  let ν : Measure (EuclideanSpace ℝ H) := multivariateGaussian 0 S
  have hproj_cont (h : H) : Continuous (fun z : EuclideanSpace ℝ H ↦ z h) :=
    (EuclideanSpace.proj (𝕜 := ℝ) h).continuous
  have hν_marginal (h : H) :
      ν.map (fun z : EuclideanSpace ℝ H ↦ z h) =
        gaussianReal 0 ⟨S h h, hS_psd.diag_nonneg⟩ := by
    have hmp := measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ H))
      hS_psd (i := h)
    have hcoe : (S h h).toNNReal = ⟨S h h, hS_psd.diag_nonneg⟩ := by
      apply NNReal.coe_injective
      exact Real.coe_toNNReal _ hS_psd.diag_nonneg
    simpa [ν, hcoe] using hmp.map_eq
  have hν_Lp3 (h : H) : MemLp (fun z : EuclideanSpace ℝ H ↦ z h) 3 ν := by
    have hg := memLp_id_gaussianReal' (μ := 0) (v := ⟨S h h, hS_psd.diag_nonneg⟩) 3 (by simp)
    rw [← hν_marginal h] at hg
    exact (memLp_map_measure_iff hg.aestronglyMeasurable (hproj_cont h).aemeasurable).mp hg
  have hV_norm3_int : Integrable (fun ω ↦ ‖V ω‖ ^ 3) P := by
    simpa using hV3.integrable_norm_rpow (by simp) (by simp)
  have hV_norm2_int : Integrable (fun ω ↦ ‖V ω‖ ^ 2) P := by
    simpa using hV2.integrable_norm_rpow (by simp) (by simp)
  have hS_diag_le (h : H) : S h h ≤ ‖c h‖ ^ 2 * ∫ ω, ‖V ω‖ ^ 2 ∂P := by
    have hpt (ω : Ω) : (c h * V ω).re * (c h * V ω).re ≤ ‖c h‖ ^ 2 * ‖V ω‖ ^ 2 := by
      have habs : |(c h * V ω).re| ≤ ‖c h‖ * ‖V ω‖ :=
        (Complex.abs_re_le_norm _).trans_eq (norm_mul _ _)
      calc (c h * V ω).re * (c h * V ω).re
          = |(c h * V ω).re| ^ 2 := by rw [sq_abs, sq]
        _ ≤ (‖c h‖ * ‖V ω‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
        _ = ‖c h‖ ^ 2 * ‖V ω‖ ^ 2 := mul_pow _ _ 2
    calc S h h
        = ∫ ω, (c h * V ω).re * (c h * V ω).re ∂P := rfl
      _ ≤ ∫ ω, ‖c h‖ ^ 2 * ‖V ω‖ ^ 2 ∂P :=
          integral_mono ((memLp_re_const_mul hV2 (c h)).integrable_mul
            (memLp_re_const_mul hV2 (c h))) (hV_norm2_int.const_mul _) hpt
      _ = ‖c h‖ ^ 2 * ∫ ω, ‖V ω‖ ^ 2 ∂P := integral_const_mul _ _
  have hI2_rpow_le : (∫ ω, ‖V ω‖ ^ 2 ∂P) ^ ((3 : ℝ) / 2) ≤ ∫ ω, ‖V ω‖ ^ 3 ∂P := by
    have hI2_nn : 0 ≤ ∫ ω, ‖V ω‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    have hI3_nn : 0 ≤ ∫ ω, ‖V ω‖ ^ 3 ∂P := integral_nonneg fun _ ↦ by positivity
    have hcube := integral_sq_cube_le_integral_cube_sq (fun _ ↦ norm_nonneg _)
      hV_norm2_int hV_norm3_int
    have hsq_le : ((∫ ω, ‖V ω‖ ^ 2 ∂P) ^ ((3 : ℝ) / 2)) ^ 2 ≤ (∫ ω, ‖V ω‖ ^ 3 ∂P) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hI2_nn]
      norm_num
      exact hcube
    nlinarith [Real.rpow_nonneg hI2_nn ((3 : ℝ) / 2), hI3_nn]
  have hν_coord_cube (h : H) :
      ∫ y, |y h| ^ 3 ∂ν ≤ 2 * (∫ ω, ‖V ω‖ ^ 3 ∂P) * ‖c h‖ ^ 3 := by
    have habs3_cont : Continuous (fun x : ℝ ↦ |x| ^ 3) := continuous_abs.pow 3
    have heq : ∫ y, |y h| ^ 3 ∂ν =
        ∫ x, |x| ^ 3 ∂gaussianReal 0 ⟨S h h, hS_psd.diag_nonneg⟩ := by
      rw [← hν_marginal h]
      exact (integral_map (hproj_cont h).aemeasurable habs3_cont.aestronglyMeasurable).symm
    rw [heq]
    have hI2_nn : 0 ≤ ∫ ω, ‖V ω‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    calc ∫ x, |x| ^ 3 ∂gaussianReal 0 ⟨S h h, hS_psd.diag_nonneg⟩
        ≤ 2 * (S h h) ^ ((3 : ℝ) / 2) :=
          integral_abs_cube_gaussianReal_le_two_rpow ⟨S h h, hS_psd.diag_nonneg⟩
      _ ≤ 2 * (‖c h‖ ^ 2 * ∫ ω, ‖V ω‖ ^ 2 ∂P) ^ ((3 : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow hS_psd.diag_nonneg (hS_diag_le h) (by norm_num)) zero_le_two
      _ = 2 * (‖c h‖ ^ 3 * (∫ ω, ‖V ω‖ ^ 2 ∂P) ^ ((3 : ℝ) / 2)) := by
          rw [Real.mul_rpow (sq_nonneg _) hI2_nn, ← Real.rpow_natCast ‖c h‖ 2,
            ← Real.rpow_mul (norm_nonneg _)]
          norm_num
      _ ≤ 2 * (‖c h‖ ^ 3 * ∫ ω, ‖V ω‖ ^ 3 ∂P) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hI2_rpow_le (by positivity)) zero_le_two
      _ = 2 * (∫ ω, ‖V ω‖ ^ 3 ∂P) * ‖c h‖ ^ 3 := by ring
  have hmink := integral_sum_abs_cube_le (μ := ν)
    (f := fun r (y : EuclideanSpace ℝ H) ↦ y (e.symm r)) (fun r ↦ hν_Lp3 (e.symm r))
  have hsum_c_eq : ∑ r, ‖c (e.symm r)‖ = ∑ h : H, ‖c h‖ :=
    Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl
  have hI3_nn : 0 ≤ ∫ ω, ‖V ω‖ ^ 3 ∂P := integral_nonneg fun _ ↦ by positivity
  have hterm (r : Fin (Fintype.card H)) :
      (∫ y, |y (e.symm r)| ^ 3 ∂ν) ^ ((1 : ℝ) / 3) ≤
        (2 * ∫ ω, ‖V ω‖ ^ 3 ∂P) ^ ((1 : ℝ) / 3) * ‖c (e.symm r)‖ := by
    refine (Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity)
      (hν_coord_cube (e.symm r)) (by norm_num)).trans_eq ?_
    rw [Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast ‖c (e.symm r)‖ 3, ← Real.rpow_mul (norm_nonneg _)]
    norm_num
  have hsum_le :
      ∑ r, (∫ y, |y (e.symm r)| ^ 3 ∂ν) ^ ((1 : ℝ) / 3) ≤
        (2 * ∫ ω, ‖V ω‖ ^ 3 ∂P) ^ ((1 : ℝ) / 3) * ∑ h : H, ‖c h‖ := by
    rw [← hsum_c_eq, Finset.mul_sum]
    exact Finset.sum_le_sum fun r _ ↦ hterm r
  refine hmink.trans ?_
  calc (∑ r, (∫ y, |y (e.symm r)| ^ 3 ∂ν) ^ ((1 : ℝ) / 3)) ^ 3
      ≤ ((2 * ∫ ω, ‖V ω‖ ^ 3 ∂P) ^ ((1 : ℝ) / 3) * ∑ h : H, ‖c h‖) ^ 3 :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ by positivity) hsum_le 3
    _ = ((2 * ∫ ω, ‖V ω‖ ^ 3 ∂P) ^ ((1 : ℝ) / 3)) ^ 3 * (∑ h : H, ‖c h‖) ^ 3 := mul_pow _ _ 3
    _ = 2 * (∫ ω, ‖V ω‖ ^ 3 ∂P) * (∑ h : H, ‖c h‖) ^ 3 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num

/-- Cubic `ℓ^1`-norm moment bound for the pushforward of `P` under `ω ↦ (c h * V ω).re`. -/
private lemma integral_sum_abs_cube_map_reMul_le
    {Ω H : Type*} [MeasurableSpace Ω] [Fintype H]
    {P : Measure Ω} {V : Ω → ℂ} (hmeas : AEMeasurable V P) (hV3 : MemLp V 3 P)
    (c : H → ℂ) (e : H ≃ Fin (Fintype.card H)) :
    let Xe : Ω → EuclideanSpace ℝ H := fun ω ↦ WithLp.toLp 2 (fun h : H ↦ (c h * V ω).re)
    ∫ y, (∑ r, |y (e.symm r)|) ^ 3 ∂(P.map Xe) ≤
      (∫ ω, ‖V ω‖ ^ 3 ∂P) * (∑ h : H, ‖c h‖) ^ 3 := by
  intro Xe
  have hmap_cont : Continuous (fun z : ℂ ↦ WithLp.toLp 2 (fun h : H ↦ (c h * z).re)) :=
    (PiLp.continuous_toLp 2 (fun _ : H ↦ ℝ)).comp
      (continuous_pi fun h ↦ Complex.continuous_re.comp (continuous_const.mul continuous_id))
  have hXe_aemeas : AEMeasurable Xe P := hmap_cont.measurable.comp_aemeasurable hmeas
  have hproj_cont (h : H) : Continuous (fun z : EuclideanSpace ℝ H ↦ z h) :=
    (EuclideanSpace.proj (𝕜 := ℝ) h).continuous
  have hμ_Lp3 (h : H) : MemLp (fun z : EuclideanSpace ℝ H ↦ z h) 3 (P.map Xe) :=
    (memLp_map_measure_iff (hproj_cont h).aestronglyMeasurable hXe_aemeas).mpr
      (memLp_re_const_mul hV3 (c h))
  have hmeas_sum : Continuous (fun y : EuclideanSpace ℝ H ↦ (∑ r, |y (e.symm r)|) ^ 3) :=
    (continuous_finsetSum _ fun r _ ↦ continuous_abs.comp (hproj_cont (e.symm r))).pow 3
  have hsum_Lp : MemLp (fun y : EuclideanSpace ℝ H ↦ ∑ r, |y (e.symm r)|) 3 (P.map Xe) :=
    memLp_finsetSum _ fun r _ ↦ (hμ_Lp3 (e.symm r)).norm
  have hμ_sum_int : Integrable (fun y : EuclideanSpace ℝ H ↦ (∑ r, |y (e.symm r)|) ^ 3)
      (P.map Xe) := by
    refine (hsum_Lp.integrable_norm_rpow (by simp) (by simp)).congr (ae_of_all _ fun y ↦ ?_)
    have hnn : 0 ≤ ∑ r, |y (e.symm r)| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    simp [Real.norm_eq_abs, abs_of_nonneg hnn]
  rw [integral_map hXe_aemeas hmeas_sum.aestronglyMeasurable]
  have hV_norm3_int : Integrable (fun ω ↦ ‖V ω‖ ^ 3) P := by
    simpa using hV3.integrable_norm_rpow (by simp) (by simp)
  have hsum_c_eq : ∑ r, ‖c (e.symm r)‖ = ∑ h : H, ‖c h‖ :=
    Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl
  have hpt (ω : Ω) :
      (∑ r, |(c (e.symm r) * V ω).re|) ^ 3 ≤ ‖V ω‖ ^ 3 * (∑ h : H, ‖c h‖) ^ 3 := by
    have hlin : ∑ r, |(c (e.symm r) * V ω).re| ≤ ‖V ω‖ * ∑ h : H, ‖c h‖ := by
      rw [← hsum_c_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun r _ ↦ ?_
      calc |(c (e.symm r) * V ω).re|
          ≤ ‖c (e.symm r) * V ω‖ := Complex.abs_re_le_norm _
        _ = ‖V ω‖ * ‖c (e.symm r)‖ := by rw [norm_mul, mul_comm]
    exact (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hlin 3).trans_eq
      (mul_pow _ _ 3)
  have hint_src : Integrable (fun ω ↦ (∑ r, |(c (e.symm r) * V ω).re|) ^ 3) P :=
    (integrable_map_measure hmeas_sum.aestronglyMeasurable hXe_aemeas).mp hμ_sum_int
  exact (integral_mono hint_src (hV_norm3_int.mul_const _) hpt).trans_eq (integral_mul_const _ _)

/-- Smooth product-bump comparison between `reLinearComb c V` and a centered multivariate Gaussian
with covariance `reLinearCombCov c V P`. -/
private lemma abs_integral_quinticProduct_reLinearComb_sub_gaussian_le
    {Ω Ω' H : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [Fintype H] [DecidableEq H]
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P]
    {m : ℕ} (c : Fin m → H → ℂ) {V : Fin m → Ω → ℂ}
    {Z : Ω' → EuclideanSpace ℝ H}
    (hmeas : ∀ i, AEMeasurable (V i) P)
    (hindep : iIndepFun V P)
    (hmean : ∀ i, ∫ ω, V i ω ∂P = 0)
    (hV3 : ∀ i, MemLp (V i) 3 P)
    (hZ : HasLaw Z (multivariateGaussian 0 (reLinearCombCov c V P)) P')
    {η : ℝ} (hη : 0 < η) (t : Fin (Fintype.card H) → ℝ) :
    let e := Fintype.equivFin H
    |(∫ ω, quinticProduct η t (fun r ↦ reLinearComb c V ω (e.symm r)) ∂P) -
        (∫ ω', quinticProduct η t (fun r ↦ Z ω' (e.symm r)) ∂P')| ≤
      30 * η⁻¹ ^ 3 * ∑ i : Fin m, (∫ ω, ‖V i ω‖ ^ 3 ∂P) * (∑ h : H, ‖c i h‖) ^ 3 := by
  intro e
  let k : ℕ := Fintype.card H
  let Xe : Fin m → Ω → EuclideanSpace ℝ H :=
    fun i ω ↦ WithLp.toLp 2 (fun h : H ↦ (c i h * V i ω).re)
  have hmap_cont (i : Fin m) :
      Continuous (fun z : ℂ ↦ WithLp.toLp 2 (fun h : H ↦ (c i h * z).re)) :=
    (PiLp.continuous_toLp 2 (fun _ : H ↦ ℝ)).comp
      (continuous_pi fun h ↦ Complex.continuous_re.comp (continuous_const.mul continuous_id))
  have hXe_aemeas (i : Fin m) : AEMeasurable (Xe i) P :=
    (hmap_cont i).measurable.comp_aemeasurable (hmeas i)
  have hXe_indep : iIndepFun Xe P :=
    hindep.comp (fun i z ↦ WithLp.toLp 2 (fun h : H ↦ (c i h * z).re))
      (fun i ↦ (hmap_cont i).measurable)
  let μ : Fin m → Measure (EuclideanSpace ℝ H) := fun i ↦ P.map (Xe i)
  have hprob_μ (i : Fin m) : IsProbabilityMeasure (μ i) :=
    (Measure.isProbabilityMeasure_map_iff (hXe_aemeas i)).mpr inferInstance
  let S : Fin m → Matrix H H ℝ :=
    fun i ↦ Matrix.of fun g h ↦ ∫ ω, (c i g * V i ω).re * (c i h * V i ω).re ∂P
  have hV2 (i : Fin m) : MemLp (V i) 2 P := (hV3 i).mono_exponent (by norm_num)
  have hV1 (i : Fin m) : Integrable (V i) P := (hV3 i).integrable (by norm_num)
  have hS_psd (i : Fin m) : (S i).PosSemidef := posSemidef_reMulCov (hV2 i) (c i)
  let ν : Fin m → Measure (EuclideanSpace ℝ H) := fun i ↦ multivariateGaussian 0 (S i)
  let Φe : EuclideanSpace ℝ H → ℝ := fun z ↦ quinticProduct η t (fun r : Fin k ↦ z (e.symm r))
  have hproj_cont (h : H) : Continuous (fun z : EuclideanSpace ℝ H ↦ z h) :=
    (EuclideanSpace.proj (𝕜 := ℝ) h).continuous
  have hΦe_meas : Measurable Φe :=
    ((continuous_quinticProduct η t).comp (continuous_pi fun r ↦ hproj_cont (e.symm r))).measurable
  have hpi_eq : P.map (fun ω (i : Fin m) ↦ Xe i ω) = Measure.pi μ :=
    (iIndepFun_iff_map_fun_eq_pi_map hXe_aemeas).mp hXe_indep
  have hX_int :
      ∫ ω, quinticProduct η t (fun r ↦ reLinearComb c V ω (e.symm r)) ∂P =
        ∫ x, Φe (∑ i : Fin m, x i) ∂Measure.pi μ := by
    have hfun_aemeas : AEMeasurable (fun ω (i : Fin m) ↦ Xe i ω) P :=
      AEMeasurable.of_eval hXe_aemeas
    have hsum_meas : Measurable (fun x : Fin m → EuclideanSpace ℝ H ↦ Φe (∑ i : Fin m, x i)) :=
      hΦe_meas.comp (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i)
    rw [← hpi_eq, integral_map hfun_aemeas hsum_meas.aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ fun ω ↦
      congrArg (quinticProduct η t) (funext fun r ↦ by simp [reLinearComb_def, Xe]))
  have hZ_int :
      ∫ ω', quinticProduct η t (fun r ↦ Z ω' (e.symm r)) ∂P' =
        ∫ x, Φe (∑ i : Fin m, x i) ∂Measure.pi ν := by
    change ∫ ω', (Φe ∘ Z) ω' ∂P' = _
    rw [hZ.integral_comp hΦe_meas.aestronglyMeasurable, reLinearCombCov_def,
      ← map_sum_pi_multivariateGaussian S hS_psd,
      integral_map (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i).aemeasurable
        hΦe_meas.aestronglyMeasurable]
  rw [hX_int, hZ_int, integral_pi_sub_integral_pi_eq_sum μ ν hΦe_meas
    ⟨1, fun z ↦ by
      rw [abs_of_nonneg (quinticProduct_nonneg _ _ _)]; exact quinticProduct_le_one _ _ _⟩]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  let ρ : Fin m → Measure (EuclideanSpace ℝ H) :=
    fun j ↦ if j.val < i.val then ν j else μ j
  have hprob_ρ (j : Fin m) : IsProbabilityMeasure (ρ j) := by
    dsimp only [ρ]; split_ifs <;> infer_instance
  have hμ_Lp3 (h : H) : MemLp (fun z : EuclideanSpace ℝ H ↦ z h) 3 (μ i) := by
    refine (memLp_map_measure_iff (hproj_cont h).aestronglyMeasurable (hXe_aemeas i)).mpr ?_
    exact memLp_re_const_mul (hV3 i) (c i h)
  have hν_Lp3 (h : H) : MemLp (fun z : EuclideanSpace ℝ H ↦ z h) 3 (ν i) := by
    have hmp := measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ H))
      (hS_psd i) (i := h)
    have hmap : (ν i).map (fun z : EuclideanSpace ℝ H ↦ z h) =
        gaussianReal 0 (S i h h).toNNReal := by simpa [ν] using hmp.map_eq
    have hg := memLp_id_gaussianReal' (μ := 0) (v := (S i h h).toNNReal) 3 (by simp)
    rw [← hmap] at hg
    exact (memLp_map_measure_iff hg.aestronglyMeasurable (hproj_cont h).aemeasurable).mp hg
  have hmean_eq (h : H) : ∫ z, z h ∂μ i = ∫ z, z h ∂ν i := by
    have hμ0 : ∫ z, z h ∂μ i = 0 := by
      have hmap := integral_map (hXe_aemeas i) (hproj_cont h).aestronglyMeasurable
      rw [show μ i = P.map (Xe i) from rfl, hmap]
      exact integral_re_const_mul_eq_zero (hV1 i) (hmean i) (c i h)
    have hν0 : ∫ z, z h ∂ν i = 0 := by
      simpa only [ν, PiLp.zero_apply] using
        integral_eval_multivariateGaussian (0 : EuclideanSpace ℝ H) (S i) h
    rw [hμ0, hν0]
  have hcov_eq (g h : H) : ∫ z, z g * z h ∂μ i = ∫ z, z g * z h ∂ν i := by
    have hprod_cont : Continuous (fun z : EuclideanSpace ℝ H ↦ z g * z h) :=
      (hproj_cont g).mul (hproj_cont h)
    have hμS : ∫ z, z g * z h ∂μ i = S i g h :=
      integral_map (hXe_aemeas i) hprod_cont.aestronglyMeasurable
    have hν0 (x : H) : ∫ z, z x ∂ν i = 0 := by
      simpa only [ν, PiLp.zero_apply] using
        integral_eval_multivariateGaussian (0 : EuclideanSpace ℝ H) (S i) x
    have hc := covariance_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ H)) (hS_psd i) g h
    change ∫ z, (z g - ∫ x, x g ∂ν i) * (z h - ∫ x, x h ∂ν i) ∂ν i = S i g h at hc
    rw [hμS, show ∫ z, z g * z h ∂ν i = S i g h by simpa [hν0] using hc]
  have hμ_sum_cube :
      ∫ y, (∑ r : Fin k, |y (e.symm r)|) ^ 3 ∂μ i ≤
        (∫ ω, ‖V i ω‖ ^ 3 ∂P) * (∑ h : H, ‖c i h‖) ^ 3 :=
    integral_sum_abs_cube_map_reMul_le (hmeas i) (hV3 i) (c i) e
  have hν_sum_cube :
      ∫ y, (∑ r : Fin k, |y (e.symm r)|) ^ 3 ∂ν i ≤
        2 * (∫ ω, ‖V i ω‖ ^ 3 ∂P) * (∑ h : H, ‖c i h‖) ^ 3 :=
    integral_sum_abs_cube_multivariateGaussian_reMul_le (hV3 i) (c i) e
  have hinner (w : EuclideanSpace ℝ H) :
      |(∫ y, Φe (w + y) ∂μ i) - (∫ y, Φe (w + y) ∂ν i)| ≤
        30 * η⁻¹ ^ 3 * ((∫ ω, ‖V i ω‖ ^ 3 ∂P) * (∑ h : H, ‖c i h‖) ^ 3) := by
    have hstep := abs_integral_quinticProduct_add_sub_le (μ i) (ν i) hη t e w
      hμ_Lp3 hν_Lp3 hmean_eq hcov_eq
    refine hstep.trans ?_
    have hsum_le := add_le_add hμ_sum_cube hν_sum_cube
    calc 10 * η⁻¹ ^ 3 * ((∫ y, (∑ r, |y (e.symm r)|) ^ 3 ∂μ i) +
            (∫ y, (∑ r, |y (e.symm r)|) ^ 3 ∂ν i))
        ≤ 10 * η⁻¹ ^ 3 * ((∫ ω, ‖V i ω‖ ^ 3 ∂P) * (∑ h : H, ‖c i h‖) ^ 3 +
            2 * (∫ ω, ‖V i ω‖ ^ 3 ∂P) * (∑ h : H, ‖c i h‖) ^ 3) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = 30 * η⁻¹ ^ 3 * ((∫ ω, ‖V i ω‖ ^ 3 ∂P) * (∑ h : H, ‖c i h‖) ^ 3) := by ring
  have hmeas_p : Measurable (Function.uncurry fun (x : Fin m → EuclideanSpace ℝ H)
      (y : EuclideanSpace ℝ H) ↦ Φe ((∑ j ∈ Finset.univ.erase i, x j) + y)) :=
    hΦe_meas.comp ((Finset.measurable_sum _ fun j _ ↦
      (measurable_pi_apply j).comp measurable_fst).add measurable_snd)
  have hint_diff : Integrable (fun x : Fin m → EuclideanSpace ℝ H ↦
      |(∫ y, Φe ((∑ j ∈ Finset.univ.erase i, x j) + y) ∂μ i) -
        (∫ y, Φe ((∑ j ∈ Finset.univ.erase i, x j) + y) ∂ν i)|)
      (Measure.pi ρ) :=
    (integrable_const _).mono'
      (continuous_abs.comp_aestronglyMeasurable
        ((hmeas_p.stronglyMeasurable.integral_prod_right.sub
          hmeas_p.stronglyMeasurable.integral_prod_right).aestronglyMeasurable))
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs, abs_abs]; exact hinner _)
  calc |∫ x, ((∫ y, Φe ((∑ j ∈ Finset.univ.erase i, x j) + y) ∂μ i) -
          (∫ y, Φe ((∑ j ∈ Finset.univ.erase i, x j) + y) ∂ν i)) ∂Measure.pi ρ|
      ≤ ∫ x, |(∫ y, Φe ((∑ j ∈ Finset.univ.erase i, x j) + y) ∂μ i) -
          (∫ y, Φe ((∑ j ∈ Finset.univ.erase i, x j) + y) ∂ν i)|
          ∂Measure.pi ρ := abs_integral_le_integral_abs
    _ ≤ ∫ _, (30 * η⁻¹ ^ 3 * ((∫ ω, ‖V i ω‖ ^ 3 ∂P) * (∑ h : H, ‖c i h‖) ^ 3))
          ∂Measure.pi ρ :=
        integral_mono hint_diff (integrable_const _) fun x ↦ hinner _
    _ = 30 * η⁻¹ ^ 3 * ((∫ ω, ‖V i ω‖ ^ 3 ∂P) * (∑ h : H, ‖c i h‖) ^ 3) := by simp

/-- **Quantitative multivariate normal approximation for real parts of complex linear
combinations**: let `V 0, …, V (m - 1) : Ω → ℂ` be mutually independent, mean-zero, `L^3(P)`
complex random variables, let `c : Fin m → H → ℂ` be deterministic weights on a finite index set
`H`, and let `Z : Ω' → EuclideanSpace ℝ H` have law
`multivariateGaussian 0 (reLinearCombCov c V P)`.
Then for every threshold `u : ℝ` and smoothing width `0 < η`,
`P.real {ω | ∀ h, reLinearComb c V ω h ≤ u} ≤ P'.real {ω' | ∀ h, Z ω' h ≤ u + η} +
  30 * η⁻¹ ^ 3 * ∑ i, (∫ ω, ‖V i ω‖ ^ 3 ∂P) * (∑ h, ‖c i h‖) ^ 3`. -/
theorem probReal_forall_le_reLinearComb_le
    {Ω Ω' H : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [Fintype H] [DecidableEq H]
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P]
    {m : ℕ} (c : Fin m → H → ℂ) {V : Fin m → Ω → ℂ}
    {Z : Ω' → EuclideanSpace ℝ H}
    (hmeas : ∀ i, AEMeasurable (V i) P)
    (hindep : iIndepFun V P)
    (hmean : ∀ i, ∫ ω, V i ω ∂P = 0)
    (hV3 : ∀ i, MemLp (V i) 3 P)
    (hZ : HasLaw Z (multivariateGaussian 0 (reLinearCombCov c V P)) P')
    (u : ℝ) {η : ℝ} (hη : 0 < η) :
    P.real {ω | ∀ h : H, reLinearComb c V ω h ≤ u} ≤
      P'.real {ω' | ∀ h : H, Z ω' h ≤ u + η} +
        30 * η⁻¹ ^ 3 * ∑ i : Fin m, (∫ ω, ‖V i ω‖ ^ 3 ∂P) * (∑ h : H, ‖c i h‖) ^ 3 := by
  have hprob_P' : IsProbabilityMeasure P' := hZ.isProbabilityMeasure
  let e := Fintype.equivFin H
  let k : ℕ := Fintype.card H
  let t : Fin k → ℝ := fun _ ↦ u + η
  have hcomp_aemeas (h : H) : AEMeasurable (fun ω ↦ reLinearComb c V ω h) P := by
    have hsum : (fun ω ↦ reLinearComb c V ω h) = fun ω ↦ ∑ i : Fin m, (c i h * V i ω).re :=
      funext fun ω ↦ by simp [reLinearComb_def]
    rw [hsum]
    refine Finset.aemeasurable_fun_sum _ fun i _ ↦ ?_
    exact (Complex.continuous_re.comp
      (continuous_const.mul continuous_id)).measurable.comp_aemeasurable (hmeas i)
  have hY_aemeas : AEMeasurable (fun ω (h : H) ↦ reLinearComb c V ω h) P :=
    AEMeasurable.of_eval hcomp_aemeas
  let SY : Set (H → ℝ) := Set.univ.pi fun _ ↦ Set.Iic u
  have hSY_meas : MeasurableSet SY := MeasurableSet.univ_pi fun _ ↦ measurableSet_Iic
  have hEY_eq : {ω | ∀ h : H, reLinearComb c V ω h ≤ u} =
      (fun ω (h : H) ↦ reLinearComb c V ω h) ⁻¹' SY := by
    ext ω
    simp [SY, Pi.le_def]
  let SZ : Set (EuclideanSpace ℝ H) := {z | ∀ h : H, z h ≤ u + η}
  have hSZ_meas : MeasurableSet SZ := by
    have hEq : SZ = ⋂ h : H, {z : EuclideanSpace ℝ H | z h ≤ u + η} := by
      ext z; simp [SZ]
    rw [hEq]
    exact MeasurableSet.iInter fun h ↦
      measurableSet_le (EuclideanSpace.proj (𝕜 := ℝ) h).continuous.measurable measurable_const
  have hEZ_eq : {ω' | ∀ h : H, Z ω' h ≤ u + η} = Z ⁻¹' SZ := rfl
  have hP_le :
      P.real {ω | ∀ h : H, reLinearComb c V ω h ≤ u} ≤
        ∫ ω, quinticProduct η t (fun r ↦ reLinearComb c V ω (e.symm r)) ∂P := by
    have hprob_map :
        P.real {ω | ∀ h : H, reLinearComb c V ω h ≤ u} =
          (P.map (fun ω (h : H) ↦ reLinearComb c V ω h)).real SY := by
      rw [hEY_eq, Measure.real, Measure.real, Measure.map_apply_of_aemeasurable hY_aemeas hSY_meas]
    have hmap_int :
        ∫ ω, quinticProduct η t (fun r ↦ reLinearComb c V ω (e.symm r)) ∂P =
          ∫ y, quinticProduct η t (fun r ↦ y (e.symm r))
            ∂(P.map (fun ω (h : H) ↦ reLinearComb c V ω h)) := by
      have hcont : Continuous (fun y : H → ℝ ↦ quinticProduct η t (fun r ↦ y (e.symm r))) :=
        (continuous_quinticProduct η t).comp (continuous_pi fun r ↦ continuous_apply (e.symm r))
      exact (integral_map hY_aemeas hcont.aestronglyMeasurable).symm
    have hprob_pi : IsProbabilityMeasure (P.map (fun ω (h : H) ↦ reLinearComb c V ω h)) :=
      (Measure.isProbabilityMeasure_map_iff hY_aemeas).mpr inferInstance
    rw [hprob_map, hmap_int,
      show (P.map (fun ω (h : H) ↦ reLinearComb c V ω h)).real SY =
          ∫ y, Set.indicator SY (fun _ ↦ (1 : ℝ)) y
            ∂(P.map (fun ω (h : H) ↦ reLinearComb c V ω h)) by
        rw [integral_indicator_const _ hSY_meas, smul_eq_mul, mul_one]]
    refine integral_mono ((integrable_const (1 : ℝ)).indicator hSY_meas)
      ((integrable_const (1 : ℝ)).mono'
        ((continuous_quinticProduct η t).comp
          (continuous_pi fun r ↦ continuous_apply (e.symm r))).aestronglyMeasurable
        (ae_of_all _ fun y ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (quinticProduct_nonneg _ _ _)]
          exact quinticProduct_le_one _ _ _))
      fun y ↦ ?_
    by_cases hy : y ∈ SY
    · rw [Set.indicator_of_mem hy, quinticProduct_def]
      have hall : ∀ r : Fin k, quinticStepScaled η (t r) (y (e.symm r)) = 1 := fun r ↦ by
        have hr : y (e.symm r) ≤ u := by simpa [SY] using hy (e.symm r)
        exact quinticStepScaled_of_le_sub hη (by simp [t]; linarith)
      simp [hall]
    · rw [Set.indicator_of_notMem hy]
      exact quinticProduct_nonneg _ _ _
  have hZ_le :
      ∫ ω', quinticProduct η t (fun r ↦ Z ω' (e.symm r)) ∂P' ≤
        P'.real {ω' | ∀ h : H, Z ω' h ≤ u + η} := by
    let μZ := multivariateGaussian 0 (reLinearCombCov c V P)
    have hprob_map : P'.real {ω' | ∀ h : H, Z ω' h ≤ u + η} = μZ.real SZ := by
      rw [hEZ_eq, Measure.real, Measure.real]
      have hmap_eq : P'.map Z SZ = μZ SZ := congrArg (fun ν ↦ ν SZ) hZ.map_eq
      rw [← hmap_eq, Measure.map_apply_of_aemeasurable hZ.aemeasurable hSZ_meas]
    have hcontZ : Continuous (fun z : EuclideanSpace ℝ H ↦
        quinticProduct η t (fun r ↦ z (e.symm r))) :=
      (continuous_quinticProduct η t).comp
        (continuous_pi fun r ↦ (EuclideanSpace.proj (e.symm r)).continuous)
    have hint_map :
        ∫ ω', quinticProduct η t (fun r ↦ Z ω' (e.symm r)) ∂P' =
          ∫ z, quinticProduct η t (fun r ↦ z (e.symm r)) ∂μZ :=
      hZ.integral_comp hcontZ.aestronglyMeasurable
    rw [hprob_map, hint_map,
      show μZ.real SZ = ∫ z, Set.indicator SZ (fun _ ↦ (1 : ℝ)) z ∂μZ by
        rw [integral_indicator_const _ hSZ_meas, smul_eq_mul, mul_one]]
    refine integral_mono
      ((integrable_const (1 : ℝ)).mono' hcontZ.aestronglyMeasurable
        (ae_of_all _ fun z ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (quinticProduct_nonneg _ _ _)]
          exact quinticProduct_le_one _ _ _))
      ((integrable_const (1 : ℝ)).indicator hSZ_meas)
      fun z ↦ ?_
    by_cases hz : z ∈ SZ
    · rw [Set.indicator_of_mem hz]
      exact quinticProduct_le_one _ _ _
    · rw [Set.indicator_of_notMem hz, quinticProduct_def]
      have hex : ∃ h : H, u + η < z h := by
        simpa [SZ] using hz
      obtain ⟨h₀, hh₀⟩ := hex
      have hfactor : quinticStepScaled η (t (e h₀)) (z (e.symm (e h₀))) = 0 := by
        rw [e.symm_apply_apply]
        exact quinticStepScaled_of_ge hη (by simp [t]; linarith)
      rw [Finset.prod_eq_zero (Finset.mem_univ (e h₀)) hfactor]
  have hcomp :=
    abs_integral_quinticProduct_reLinearComb_sub_gaussian_le c hmeas hindep hmean hV3 hZ hη t
  have hdiff := (abs_sub_le_iff.mp hcomp).1
  linarith

/-- **Harper's Normal Approximation Result**: under the hypotheses of
`probReal_forall_le_reLinearComb_le`, the upper tail comparison bound also holds with the
additional nonnegative fourth-moment square-root sum term
`η⁻¹ ^ 2 * ∑ g, ∑ h, √(∑ i, ‖c i g‖ ^ 2 * ‖c i h‖ ^ 2 * ∫ ω, ‖V i ω‖ ^ 4 ∂P)`. -/
theorem harper_normal_approximation
    {Ω Ω' H : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [Fintype H] [DecidableEq H]
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P]
    {m : ℕ} (c : Fin m → H → ℂ) {V : Fin m → Ω → ℂ}
    {Z : Ω' → EuclideanSpace ℝ H}
    (hmeas : ∀ i, AEMeasurable (V i) P)
    (hindep : iIndepFun V P)
    (hmean : ∀ i, ∫ ω, V i ω ∂P = 0)
    (hV3 : ∀ i, MemLp (V i) 3 P)
    (hZ : HasLaw Z (multivariateGaussian 0 (reLinearCombCov c V P)) P')
    (u : ℝ) {η : ℝ} (hη : 0 < η) :
    P.real {ω | ∀ h : H, reLinearComb c V ω h ≤ u} ≤
      P'.real {ω' | ∀ h : H, Z ω' h ≤ u + η} +
        30 * η⁻¹ ^ 3 * ∑ i : Fin m, (∫ ω, ‖V i ω‖ ^ 3 ∂P) * (∑ h : H, ‖c i h‖) ^ 3 +
        η⁻¹ ^ 2 * ∑ g : H, ∑ h : H,
          √(∑ i : Fin m, ‖c i g‖ ^ 2 * ‖c i h‖ ^ 2 * ∫ ω, ‖V i ω‖ ^ 4 ∂P) := by
  have hbase := probReal_forall_le_reLinearComb_le c hmeas hindep hmean hV3 hZ u hη
  have hnonneg :
      0 ≤ η⁻¹ ^ 2 * ∑ g : H, ∑ h : H,
        √(∑ i : Fin m, ‖c i g‖ ^ 2 * ‖c i h‖ ^ 2 * ∫ ω, ‖V i ω‖ ^ 4 ∂P) :=
    mul_nonneg (sq_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _)
  linarith

end NormalApproximation

/-! ### 4. Concrete Non-Vacuity Witness on `Fin 2` -/

section Witness

/-- Concrete `[Nontrivial]` non-vacuity witness on `H = Fin 2` with `m = 2` independent Rademacher
summands, genuinely complex non-real weights, positive-definite covariance matrix, and explicit
application of `probReal_forall_le_reLinearComb_le` and `harper_normal_approximation`. -/
theorem exists_nontrivial_normal_approximation_witness :
    ∃ (c : Fin 2 → Fin 2 → ℂ) (V : Fin 2 → (Fin 2 → ℝ) → ℂ) (P : Measure (Fin 2 → ℝ))
      (_ : IsProbabilityMeasure P),
      (∀ i, AEMeasurable (V i) P) ∧ iIndepFun V P ∧
      (∀ i, ∫ ω, V i ω ∂P = 0) ∧ (∀ i, MemLp (V i) 3 P) ∧
      (reLinearCombCov c V P).PosSemidef ∧
      (reLinearCombCov c V P 0 0 > 0 ∧ reLinearCombCov c V P 1 1 > 0) ∧
      ∀ (u η : ℝ), 0 < η →
        P.real {ω | ∀ h : Fin 2, reLinearComb c V ω h ≤ u} ≤
          (multivariateGaussian 0 (reLinearCombCov c V P)).real
            {z | ∀ h : Fin 2, z h ≤ u + η} +
            30 * η⁻¹ ^ 3 * ∑ i : Fin 2, (∫ ω, ‖V i ω‖ ^ 3 ∂P) * (∑ h : Fin 2, ‖c i h‖) ^ 3 := by
  let P : Measure (Fin 2 → ℝ) := Measure.pi (fun _ : Fin 2 ↦ rademacherMeasure)
  let c : Fin 2 → Fin 2 → ℂ := fun i h ↦
    if i = h then (1 : ℂ) else Complex.I / 2
  let V : Fin 2 → (Fin 2 → ℝ) → ℂ := fun i ω ↦ ((ω i : ℝ) : ℂ)
  have hmeas_V (i : Fin 2) : Measurable (V i) :=
    Complex.continuous_ofReal.measurable.comp (measurable_pi_apply i)
  have hV_aemeas (i : Fin 2) : AEMeasurable (V i) P := (hmeas_V i).aemeasurable
  have hindep : iIndepFun V P :=
    (iIndepFun_pi fun _ ↦ aemeasurable_id).comp (fun _ ↦ Complex.ofReal)
      (fun _ ↦ Complex.continuous_ofReal.measurable)
  have hmean (i : Fin 2) : ∫ ω, V i ω ∂P = 0 := by
    have hmp := measurePreserving_eval (fun _ : Fin 2 ↦ rademacherMeasure) i
    have hreal : ∫ ω, ω i ∂P = 0 := by
      rw [show ∫ ω : Fin 2 → ℝ, ω i ∂P = ∫ x : ℝ, x ∂rademacherMeasure from
        (integral_map hmp.measurable.aemeasurable measurable_id.aestronglyMeasurable).symm.trans
          (by rw [hmp.map_eq]; rfl)]
      simp [integral_rademacherMeasure]
    have hofReal : ∫ ω, ((ω i : ℝ) : ℂ) ∂P = ((∫ ω, ω i ∂P : ℝ) : ℂ) :=
      Complex.ofRealCLM.integral_comp_comm
        (by
          have hrad : ∀ᵐ x ∂rademacherMeasure, ‖x‖ ≤ (1 : ℝ) := by
            rw [ae_iff, rademacherMeasure_eq]; simp
          refine (integrable_const (1 : ℝ)).mono' (measurable_pi_apply i).aestronglyMeasurable ?_
          exact hmp.quasiMeasurePreserving.ae hrad)
    rw [show V i = fun ω ↦ ((ω i : ℝ) : ℂ) from rfl, hofReal, hreal, Complex.ofReal_zero]
  have hV_norm_ae (i : Fin 2) : ∀ᵐ ω ∂P, ‖V i ω‖ ≤ 1 := by
    have hrad : ∀ᵐ x ∂rademacherMeasure, |x| = 1 := by
      rw [ae_iff, rademacherMeasure_eq]; simp
    have hmp := measurePreserving_eval (fun _ : Fin 2 ↦ rademacherMeasure) i
    filter_upwards [hmp.quasiMeasurePreserving.ae hrad] with ω hω
    simp [V, hω]
  have hV3 (i : Fin 2) : MemLp (V i) 3 P :=
    MemLp.of_bound (hmeas_V i).aestronglyMeasurable 1 (hV_norm_ae i)
  have hpsd : (reLinearCombCov c V P).PosSemidef :=
    posSemidef_reLinearCombCov c fun i ↦ (hV3 i).mono_exponent (by norm_num)
  have hsq_int (i : Fin 2) : ∫ ω, ω i * ω i ∂P = 1 := by
    have hmp := measurePreserving_eval (fun _ : Fin 2 ↦ rademacherMeasure) i
    have hmeas_sq : Measurable (fun x : ℝ ↦ x * x) := measurable_id.mul measurable_id
    rw [show ∫ ω : Fin 2 → ℝ, ω i * ω i ∂P = ∫ x : ℝ, x * x ∂rademacherMeasure from
      (integral_map hmp.measurable.aemeasurable hmeas_sq.aestronglyMeasurable).symm.trans
        (by rw [hmp.map_eq])]
    simp [integral_rademacherMeasure]; norm_num
  have hdiag0 : reLinearCombCov c V P 0 0 = 1 := by
    rw [reLinearCombCov_apply, Fin.sum_univ_two]
    have h0 : (fun ω : Fin 2 → ℝ ↦ (c 0 0 * V 0 ω).re * (c 0 0 * V 0 ω).re) =
        fun ω ↦ ω 0 * ω 0 := funext fun ω ↦ by simp [c, V]
    have h1 : (fun ω : Fin 2 → ℝ ↦ (c 1 0 * V 1 ω).re * (c 1 0 * V 1 ω).re) =
        fun _ ↦ (0 : ℝ) := funext fun ω ↦ by simp [c, V]
    rw [h0, h1, hsq_int 0, integral_zero, add_zero]
  have hdiag1 : reLinearCombCov c V P 1 1 = 1 := by
    rw [reLinearCombCov_apply, Fin.sum_univ_two]
    have h0 : (fun ω : Fin 2 → ℝ ↦ (c 0 1 * V 0 ω).re * (c 0 1 * V 0 ω).re) =
        fun _ ↦ (0 : ℝ) := funext fun ω ↦ by simp [c, V]
    have h1 : (fun ω : Fin 2 → ℝ ↦ (c 1 1 * V 1 ω).re * (c 1 1 * V 1 ω).re) =
        fun ω ↦ ω 1 * ω 1 := funext fun ω ↦ by simp [c, V]
    rw [h0, h1, integral_zero, hsq_int 1, zero_add]
  refine ⟨c, V, P, inferInstance, hV_aemeas, hindep, hmean, hV3, hpsd,
    ⟨by rw [hdiag0]; norm_num, by rw [hdiag1]; norm_num⟩, fun u η hη ↦ ?_⟩
  exact probReal_forall_le_reLinearComb_le c hV_aemeas hindep hmean hV3
    (HasLaw.id (μ := multivariateGaussian 0 (reLinearCombCov c V P))) u hη

end Witness

end ProbabilityTheory

