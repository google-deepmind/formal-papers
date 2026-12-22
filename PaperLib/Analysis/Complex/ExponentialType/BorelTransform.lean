module

public import PaperLib.Analysis.Complex.ExponentialType.OrderType
public import Mathlib.Topology.Algebra.InfiniteSum.UniformOn

import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn
import TauCeti.Analysis.Complex.IteratedDeriv

/-!
# The Borel--Laplace Transform and Cauchy--Borel Inversion

This module develops the Borel--Laplace transform of an entire function `f : ℂ → ℂ` of finite
exponential type, proves its absolute and uniform convergence with geometric tail bounds on
exterior domains, establishes holomorphy and analyticity on `{ζ : ℂ | exponentialType f <
ENNReal.ofReal ‖ζ‖}`, proves a circle-integral series interchange theorem and the Cauchy--Borel
contour integral inversion formulas for `f` and all of its iterated derivatives, and evaluates the
transform on exponential, sine, and normalized monomial functions.

## Main definitions

* `PaperLib.Complex.borelTransform`: the Borel--Laplace transform
  `∑' k : ℕ, iteratedDeriv k f 0 * (ζ ^ (k + 1))⁻¹`.

## Main results

* `PaperLib.Complex.borelTransform_def`, `PaperLib.Complex.borelTransform_eq_tsum_zpow`,
  `PaperLib.Complex.borelTransform_congr`, `PaperLib.Complex.borelTransform_zero`,
  `PaperLib.Complex.borelTransform_const_mul`, `PaperLib.Complex.borelTransform_add`,
  `PaperLib.Complex.borelTransform_sub`, `PaperLib.Complex.borelTransform_neg`: unfolding,
  congruence, and linearity of the Borel--Laplace transform.
* `PaperLib.Complex.summable_norm_borelTransform_of_exponentialType_lt`,
  `PaperLib.Complex.summable_borelTransform_of_exponentialType_lt`,
  `PaperLib.Complex.hasSum_borelTransform_of_exponentialType_lt`,
  `PaperLib.Complex.exists_borelTransform_tail_bound`,
  `PaperLib.Complex.hasSumUniformlyOn_borelTransform`,
  `PaperLib.Complex.hasSumUniformlyOn_borelTransform_sphere`,
  `PaperLib.Complex.continuousOn_borelTransform_of_exponentialType_lt`,
  `PaperLib.Complex.continuousOn_borelTransform_sphere`,
  `PaperLib.Complex.differentiableOn_borelTransform`,
  `PaperLib.Complex.analyticAt_borelTransform`: absolute/uniform convergence, geometric tail
  bounds, continuity, holomorphy, and analyticity on the exterior domain.
* `PaperLib.Complex.hasSum_circleIntegral_of_norm_bounded`,
  `PaperLib.Complex.circleIntegral_tsum_of_norm_bounded`,
  `PaperLib.Complex.circleIntegral_cexp_mul_inv_pow`,
  `PaperLib.Complex.circleIntegral_cexp_mul_zpow`,
  `PaperLib.Complex.circleIntegral_pow_mul_cexp_mul_inv_pow`,
  `PaperLib.Complex.borelTransform_inversion`,
  `PaperLib.Complex.borelTransform_inversion_iteratedDeriv`: circle-integral series interchange,
  monomial Cauchy integrals, and Cauchy--Borel integral representation for `f` and
  `iteratedDeriv t f`.
* `PaperLib.Complex.borelTransform_cexp_mul`, `PaperLib.Complex.borelTransform_sin_mul`,
  `PaperLib.Complex.borelTransform_pow_div_factorial`: explicit transforms of exponentials, sines,
  and normalized monomials.

## References

* G. Doetsch, *Introduction to the Theory and Application of the Laplace Transformation*,
  Springer, Berlin, 1974, DOI `10.1007/978-3-642-65690-3`.
* B. Ya. Levin, *Lectures on Entire Functions*, Translations of Mathematical Monographs 150,
  American Mathematical Society, 1996, DOI `10.1090/mmono/150`.
* E. M. Stein, *Functions of Exponential Type*, Ann. of Math. (2) 65 (1957), no. 3, 582--592,
  DOI `10.2307/1970066`.
* Michel Waldschmidt, *Lidstone interpolation I. One variable*, arXiv:2303.04514 (2023) (source
  licensed under CC BY 4.0).
-/

public section

open Filter Metric Set Topology
open scoped ENNReal Nat BigOperators

namespace PaperLib.Complex

/-! ### 1. Definition and basic algebraic properties -/

/-- The Borel--Laplace transform of `f : ℂ → ℂ`, defined by the formal Laurent series at infinity
`∑' k : ℕ, iteratedDeriv k f 0 * (ζ ^ (k + 1))⁻¹`. For entire `f`, this series converges
absolutely and uniformly on `{ζ : ℂ | r ≤ ‖ζ‖}` whenever `exponentialType f < ENNReal.ofReal r`. -/
noncomputable def borelTransform (f : ℂ → ℂ) (ζ : ℂ) : ℂ :=
  ∑' k : ℕ, iteratedDeriv k f 0 * (ζ ^ (k + 1))⁻¹

/-- Definitional unfolding of `PaperLib.Complex.borelTransform`. -/
theorem borelTransform_def (f : ℂ → ℂ) (ζ : ℂ) :
    borelTransform f ζ = ∑' k : ℕ, iteratedDeriv k f 0 * (ζ ^ (k + 1))⁻¹ := by
  rfl

/-- Rewrite `PaperLib.Complex.borelTransform` using integer powers `ζ ^ (-(k : ℤ) - 1)`. -/
theorem borelTransform_eq_tsum_zpow (f : ℂ → ℂ) (ζ : ℂ) :
    borelTransform f ζ = ∑' k : ℕ, iteratedDeriv k f 0 * ζ ^ (-(k : ℤ) - 1) := by
  rw [borelTransform_def]
  refine tsum_congr fun k ↦ ?_
  have hexp : -(k : ℤ) - 1 = -((k + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [hexp, zpow_neg, zpow_natCast]

/-- Pointwise equal functions have the same Borel--Laplace transform. -/
theorem borelTransform_congr {f g : ℂ → ℂ} (h : ∀ z, f z = g z) (ζ : ℂ) :
    borelTransform f ζ = borelTransform g ζ :=
  congrArg (fun u ↦ borelTransform u ζ) (funext h)

/-- The Borel--Laplace transform of the zero function is identically zero. -/
@[simp]
theorem borelTransform_zero (ζ : ℂ) : borelTransform (fun _ ↦ (0 : ℂ)) ζ = 0 := by
  rw [borelTransform_def]
  simp only [iteratedDeriv_fun_const_zero, zero_mul, tsum_zero]

/-! ### 2. Convergence, uniform tail bounds, continuity, and holomorphy -/

private lemma pos_of_lt_ofReal {a : ℝ≥0∞} {r : ℝ} (h : a < ENNReal.ofReal r) : 0 < r := by
  by_contra hle
  push Not at hle
  rw [ENNReal.ofReal_of_nonpos hle] at h
  exact not_lt_bot h

private lemma exists_between_exponentialType_and_radius {f : ℂ → ℂ} {r : ℝ}
    (h : exponentialType f < ENNReal.ofReal r) :
    ∃ σ : ℝ, 0 < σ ∧ σ < r ∧ exponentialType f < ENNReal.ofReal σ := by
  have hr : 0 < r := pos_of_lt_ofReal h
  have hne : exponentialType f ≠ ⊤ := (h.trans ENNReal.ofReal_lt_top).ne
  let τ : ℝ := (exponentialType f).toReal
  have hτ_nn : 0 ≤ τ := ENNReal.toReal_nonneg
  have hτ_eq : ENNReal.ofReal τ = exponentialType f := ENNReal.ofReal_toReal hne
  have hτ_lt : τ < r := (ENNReal.ofReal_lt_ofReal_iff hr).mp (hτ_eq.symm ▸ h)
  refine ⟨(τ + r) / 2, by linarith, by linarith, ?_⟩
  rw [← hτ_eq]
  exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)

private lemma exists_borelTransform_majorant {f : ℂ → ℂ} {r : ℝ} (hf : Differentiable ℂ f)
    (h : exponentialType f < ENNReal.ofReal r) :
    ∃ (σ M : ℝ), 0 < σ ∧ σ < r ∧ 0 < M ∧
      (∀ k : ℕ, ‖iteratedDeriv k f 0‖ ≤ M * σ ^ k) ∧
      (∀ k : ℕ, ∀ ζ : ℂ, r ≤ ‖ζ‖ →
        ‖iteratedDeriv k f 0 * (ζ ^ (k + 1))⁻¹‖ ≤ (M / r) * (σ / r) ^ k) := by
  obtain ⟨σ, hσ_pos, hσ_lt, hlt⟩ := exists_between_exponentialType_and_radius h
  obtain ⟨M, hM_pos, hderiv⟩ := exists_iteratedDeriv_bound_of_exponentialType_lt hf hlt 0
  have hr_pos : 0 < r := hσ_pos.trans hσ_lt
  refine ⟨σ, M, hσ_pos, hσ_lt, hM_pos, hderiv, fun k ζ hζ ↦ ?_⟩
  have hζ_pos : 0 < ‖ζ‖ := hr_pos.trans_le hζ
  rw [norm_mul, norm_inv, norm_pow]
  calc ‖iteratedDeriv k f 0‖ * (‖ζ‖ ^ (k + 1))⁻¹
      ≤ (M * σ ^ k) * (r ^ (k + 1))⁻¹ := by
        refine mul_le_mul (hderiv k) ?_ (inv_nonneg.mpr (pow_nonneg hζ_pos.le _))
          (mul_nonneg hM_pos.le (pow_nonneg hσ_pos.le _))
        exact inv_anti₀ (pow_pos hr_pos _) (pow_le_pow_left₀ hr_pos.le hζ _)
    _ = (M / r) * (σ / r) ^ k := by
        rw [pow_succ', div_pow, mul_inv]
        ring

/-- Absolute summability of the Borel--Laplace series of an entire function `f` at every `ζ : ℂ`
with `exponentialType f < ENNReal.ofReal ‖ζ‖`. -/
theorem summable_norm_borelTransform_of_exponentialType_lt {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {ζ : ℂ} (hζ : exponentialType f < ENNReal.ofReal ‖ζ‖) :
    Summable (fun k : ℕ ↦ ‖iteratedDeriv k f 0 * (ζ ^ (k + 1))⁻¹‖) := by
  obtain ⟨σ, M, hσ_pos, hσ_lt, _, _, hbd⟩ := exists_borelTransform_majorant hf hζ
  have hζ_pos : 0 < ‖ζ‖ := hσ_pos.trans hσ_lt
  have hgeom : Summable (fun k : ℕ ↦ (M / ‖ζ‖) * (σ / ‖ζ‖) ^ k) :=
    (summable_geometric_of_lt_one (div_nonneg hσ_pos.le hζ_pos.le)
      ((div_lt_one hζ_pos).mpr hσ_lt)).mul_left (M / ‖ζ‖)
  exact hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ hbd k ζ le_rfl)

/-- Summability of the Borel--Laplace series of an entire function `f` at every `ζ : ℂ` with
`exponentialType f < ENNReal.ofReal ‖ζ‖`. -/
theorem summable_borelTransform_of_exponentialType_lt {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {ζ : ℂ} (hζ : exponentialType f < ENNReal.ofReal ‖ζ‖) :
    Summable (fun k : ℕ ↦ iteratedDeriv k f 0 * (ζ ^ (k + 1))⁻¹) :=
  (summable_norm_borelTransform_of_exponentialType_lt hf hζ).of_norm

/-- `HasSum` for the Borel--Laplace series of an entire function `f` at every `ζ : ℂ` with
`exponentialType f < ENNReal.ofReal ‖ζ‖`. -/
theorem hasSum_borelTransform_of_exponentialType_lt {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {ζ : ℂ} (hζ : exponentialType f < ENNReal.ofReal ‖ζ‖) :
    HasSum (fun k : ℕ ↦ iteratedDeriv k f 0 * (ζ ^ (k + 1))⁻¹) (borelTransform f ζ) :=
  (summable_borelTransform_of_exponentialType_lt hf hζ).hasSum

/-- Linearity of `PaperLib.Complex.borelTransform` under scalar multiplication. -/
theorem borelTransform_const_mul (c : ℂ) (f : ℂ → ℂ) (ζ : ℂ) :
    borelTransform (fun z ↦ c * f z) ζ = c * borelTransform f ζ := by
  rw [borelTransform_def, borelTransform_def, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [iteratedDeriv_const_mul_field, mul_assoc]

/-- Negation commutes with `PaperLib.Complex.borelTransform`. -/
theorem borelTransform_neg (f : ℂ → ℂ) (ζ : ℂ) :
    borelTransform (fun z ↦ -f z) ζ = -borelTransform f ζ := by
  rw [borelTransform_def, borelTransform_def, ← tsum_neg]
  refine tsum_congr fun k ↦ ?_
  rw [iteratedDeriv_fun_neg, neg_mul]

/-- Additivity of `PaperLib.Complex.borelTransform` for entire functions on the common exterior
domain `exponentialType < ENNReal.ofReal ‖ζ‖`. -/
theorem borelTransform_add {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    {ζ : ℂ} (hfζ : exponentialType f < ENNReal.ofReal ‖ζ‖)
    (hgζ : exponentialType g < ENNReal.ofReal ‖ζ‖) :
    borelTransform (fun z ↦ f z + g z) ζ = borelTransform f ζ + borelTransform g ζ := by
  rw [borelTransform_def, borelTransform_def, borelTransform_def,
    ← (summable_borelTransform_of_exponentialType_lt hf hfζ).tsum_add
      (summable_borelTransform_of_exponentialType_lt hg hgζ)]
  refine tsum_congr fun k ↦ ?_
  rw [iteratedDeriv_fun_add ((hf.contDiff (n := ⊤)).contDiffAt.of_le le_top)
    ((hg.contDiff (n := ⊤)).contDiffAt.of_le le_top), add_mul]

/-- Subtraction formula for `PaperLib.Complex.borelTransform` of entire functions on the common
exterior domain `exponentialType < ENNReal.ofReal ‖ζ‖`. -/
theorem borelTransform_sub {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    {ζ : ℂ} (hfζ : exponentialType f < ENNReal.ofReal ‖ζ‖)
    (hgζ : exponentialType g < ENNReal.ofReal ‖ζ‖) :
    borelTransform (fun z ↦ f z - g z) ζ = borelTransform f ζ - borelTransform g ζ := by
  rw [borelTransform_congr (fun z ↦ sub_eq_add_neg (f z) (g z)),
    borelTransform_add hf hg.fun_neg hfζ (by rwa [exponentialType_neg]), borelTransform_neg,
    sub_eq_add_neg]

/-- Uniform geometric tail bound for the Borel--Laplace series of an entire function `f`: for any
`σ < r` with `exponentialType f < ENNReal.ofReal σ`, there exists `M > 0` such that
`∑' k, ‖iteratedDeriv (k + N) f 0 * (ζ ^ (k + N + 1))⁻¹‖ ≤ (M / (r - σ)) * (σ / r) ^ N` for all
`N : ℕ` and all `ζ` with `r ≤ ‖ζ‖`. -/
theorem exists_borelTransform_tail_bound {f : ℂ → ℂ} (hf : Differentiable ℂ f) {σ r : ℝ}
    (hσ : exponentialType f < ENNReal.ofReal σ) (hσr : σ < r) :
    ∃ M > 0, ∀ (N : ℕ) (ζ : ℂ), r ≤ ‖ζ‖ →
      (∑' k : ℕ, ‖iteratedDeriv (k + N) f 0 * (ζ ^ (k + N + 1))⁻¹‖) ≤
        (M / (r - σ)) * (σ / r) ^ N := by
  have hσ_pos : 0 < σ := pos_of_lt_ofReal hσ
  have hr_pos : 0 < r := hσ_pos.trans hσr
  obtain ⟨M, hM_pos, hderiv⟩ := exists_iteratedDeriv_bound_of_exponentialType_lt hf hσ 0
  refine ⟨M, hM_pos, fun N ζ hζ ↦ ?_⟩
  have hζ_pos : 0 < ‖ζ‖ := hr_pos.trans_le hζ
  have hq_nn : 0 ≤ σ / r := div_nonneg hσ_pos.le hr_pos.le
  have hq_lt : σ / r < 1 := (div_lt_one hr_pos).mpr hσr
  have hgeom : Summable (fun k : ℕ ↦ ((M / r) * (σ / r) ^ N) * (σ / r) ^ k) :=
    (summable_geometric_of_lt_one hq_nn hq_lt).mul_left _
  have hterm : ∀ k : ℕ,
      ‖iteratedDeriv (k + N) f 0 * (ζ ^ (k + N + 1))⁻¹‖ ≤
        ((M / r) * (σ / r) ^ N) * (σ / r) ^ k := fun k ↦ by
    rw [norm_mul, norm_inv, norm_pow]
    calc ‖iteratedDeriv (k + N) f 0‖ * (‖ζ‖ ^ (k + N + 1))⁻¹
        ≤ (M * σ ^ (k + N)) * (r ^ (k + N + 1))⁻¹ := by
          refine mul_le_mul (hderiv (k + N)) ?_ (inv_nonneg.mpr (pow_nonneg hζ_pos.le _))
            (mul_nonneg hM_pos.le (pow_nonneg hσ_pos.le _))
          exact inv_anti₀ (pow_pos hr_pos _) (pow_le_pow_left₀ hr_pos.le hζ _)
      _ = ((M / r) * (σ / r) ^ N) * (σ / r) ^ k := by
          rw [pow_succ', mul_inv, pow_add, pow_add, div_pow, div_pow]
          ring
  have hsum_lhs : Summable (fun k : ℕ ↦ ‖iteratedDeriv (k + N) f 0 * (ζ ^ (k + N + 1))⁻¹‖) :=
    hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
  calc (∑' k : ℕ, ‖iteratedDeriv (k + N) f 0 * (ζ ^ (k + N + 1))⁻¹‖)
      ≤ ∑' k : ℕ, ((M / r) * (σ / r) ^ N) * (σ / r) ^ k :=
        hsum_lhs.tsum_le_tsum hterm hgeom
    _ = ((M / r) * (σ / r) ^ N) * (1 - σ / r)⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hq_nn hq_lt]
    _ = (M / (r - σ)) * (σ / r) ^ N := by
        have hsub : r - σ ≠ 0 := sub_ne_zero.mpr hσr.ne'
        field_simp [hr_pos.ne', hsub]

/-- Uniform convergence of the Borel--Laplace series on the exterior closed domain
`{ζ : ℂ | r ≤ ‖ζ‖}` whenever `0 < r` and `exponentialType f < ENNReal.ofReal r`. -/
theorem hasSumUniformlyOn_borelTransform {f : ℂ → ℂ} (hf : Differentiable ℂ f) {r : ℝ}
    (hr : 0 < r) (h : exponentialType f < ENNReal.ofReal r) :
    HasSumUniformlyOn (fun k ζ ↦ iteratedDeriv k f 0 * (ζ ^ (k + 1))⁻¹) (borelTransform f)
      {ζ : ℂ | r ≤ ‖ζ‖} := by
  obtain ⟨σ, M, hσ_pos, hσ_lt, _, _, hbd⟩ := exists_borelTransform_majorant hf h
  have hgeom : Summable (fun k : ℕ ↦ (M / r) * (σ / r) ^ k) :=
    (summable_geometric_of_lt_one (div_nonneg hσ_pos.le hr.le)
      ((div_lt_one hr).mpr hσ_lt)).mul_left (M / r)
  have hu := HasSumUniformlyOn.of_norm_le_summable (s := {ζ : ℂ | r ≤ ‖ζ‖}) hgeom
    (fun k ζ hζ ↦ hbd k ζ hζ)
  exact hu.congr_right fun ζ _ ↦ (borelTransform_def f ζ).symm

/-- Uniform convergence of the Borel--Laplace series on `Metric.sphere 0 r` whenever `0 < r` and
`exponentialType f < ENNReal.ofReal r`. -/
theorem hasSumUniformlyOn_borelTransform_sphere {f : ℂ → ℂ} (hf : Differentiable ℂ f) {r : ℝ}
    (hr : 0 < r) (h : exponentialType f < ENNReal.ofReal r) :
    HasSumUniformlyOn (fun k ζ ↦ iteratedDeriv k f 0 * (ζ ^ (k + 1))⁻¹) (borelTransform f)
      (Metric.sphere (0 : ℂ) r) :=
  (hasSumUniformlyOn_borelTransform hf hr h).mono fun _ hζ ↦
    (mem_sphere_zero_iff_norm.mp hζ).ge

/-- Continuity of `borelTransform f` on `{ζ : ℂ | r ≤ ‖ζ‖}` whenever `0 < r` and
`exponentialType f < ENNReal.ofReal r`. -/
theorem continuousOn_borelTransform_of_exponentialType_lt {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {r : ℝ} (hr : 0 < r) (h : exponentialType f < ENNReal.ofReal r) :
    ContinuousOn (borelTransform f) {ζ : ℂ | r ≤ ‖ζ‖} := by
  have hu := (hasSumUniformlyOn_borelTransform hf hr h).tendstoUniformlyOn
  refine hu.continuousOn (Frequently.of_forall fun s ↦ ?_)
  refine continuousOn_finsetSum s fun k _ ↦ continuousOn_const.mul ?_
  refine (continuousOn_id.pow (k + 1)).inv₀ fun ζ hζ ↦ pow_ne_zero (k + 1) ?_
  exact norm_pos_iff.mp (by dsimp; exact hr.trans_le hζ)

/-- Continuity of `borelTransform f` on `Metric.sphere 0 r` whenever `0 < r` and
`exponentialType f < ENNReal.ofReal r`. -/
theorem continuousOn_borelTransform_sphere {f : ℂ → ℂ} (hf : Differentiable ℂ f) {r : ℝ}
    (hr : 0 < r) (h : exponentialType f < ENNReal.ofReal r) :
    ContinuousOn (borelTransform f) (Metric.sphere (0 : ℂ) r) :=
  (continuousOn_borelTransform_of_exponentialType_lt hf hr h).mono fun _ hζ ↦
    (mem_sphere_zero_iff_norm.mp hζ).ge

private lemma isOpen_exterior_exponentialType (f : ℂ → ℂ) :
    IsOpen {ζ : ℂ | exponentialType f < ENNReal.ofReal ‖ζ‖} := by
  have hcont : Continuous (fun ζ : ℂ ↦ ENNReal.ofReal ‖ζ‖) :=
    ENNReal.continuous_ofReal.comp continuous_norm
  exact isOpen_Ioi.preimage hcont

/-- Holomorphy of `borelTransform f` on the exterior open domain
`{ζ : ℂ | exponentialType f < ENNReal.ofReal ‖ζ‖}` for any entire function `f`. -/
theorem differentiableOn_borelTransform {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    DifferentiableOn ℂ (borelTransform f) {ζ : ℂ | exponentialType f < ENNReal.ofReal ‖ζ‖} := by
  intro ζ₀ hζ₀
  obtain ⟨r, hr_pos, hr_lt, hlt_r⟩ := exists_between_exponentialType_and_radius hζ₀
  obtain ⟨σ, M, hσ_pos, hσ_lt, _, _, hbd⟩ := exists_borelTransform_majorant hf hlt_r
  let U : Set ℂ := {ζ : ℂ | r < ‖ζ‖}
  have hU_open : IsOpen U := isOpen_Ioi.preimage continuous_norm
  have hζ₀_U : ζ₀ ∈ U := hr_lt
  have hgeom : Summable (fun k : ℕ ↦ (M / r) * (σ / r) ^ k) :=
    (summable_geometric_of_lt_one (div_nonneg hσ_pos.le hr_pos.le)
      ((div_lt_one hr_pos).mpr hσ_lt)).mul_left (M / r)
  have hdiff_U : DifferentiableOn ℂ (fun ζ ↦ ∑' k : ℕ, iteratedDeriv k f 0 * (ζ ^ (k + 1))⁻¹) U :=
    Complex.differentiableOn_tsum_of_summable_norm hgeom
      (fun k ↦ (differentiableOn_const _).mul
        ((differentiableOn_id.pow (k + 1)).inv fun ζ hζ ↦
          pow_ne_zero (k + 1) (norm_pos_iff.mp (hr_pos.trans hζ))))
      hU_open (fun k ζ hζ ↦ hbd k ζ hζ.le)
  have hdiff_at : DifferentiableAt ℂ (borelTransform f) ζ₀ := by
    have heq : (fun ζ ↦ ∑' k : ℕ, iteratedDeriv k f 0 * (ζ ^ (k + 1))⁻¹) = borelTransform f :=
      funext fun ζ ↦ (borelTransform_def f ζ).symm
    rw [heq] at hdiff_U
    exact hdiff_U.differentiableAt (hU_open.mem_nhds hζ₀_U)
  exact hdiff_at.differentiableWithinAt

/-- Analyticity of `borelTransform f` at every `ζ : ℂ` with
`exponentialType f < ENNReal.ofReal ‖ζ‖` for any entire function `f`. -/
theorem analyticAt_borelTransform {f : ℂ → ℂ} (hf : Differentiable ℂ f) {ζ : ℂ}
    (hζ : exponentialType f < ENNReal.ofReal ‖ζ‖) :
    AnalyticAt ℂ (borelTransform f) ζ :=
  (differentiableOn_borelTransform hf).analyticAt
    ((isOpen_exterior_exponentialType f).mem_nhds hζ)

/-! ### 3. Circle-integral series interchange and Cauchy--Borel inversion -/

/-- Term-by-term circle integration (`HasSum` form) for a uniformly majorized series of continuous
functions on `Metric.sphere c r`. -/
theorem hasSum_circleIntegral_of_norm_bounded {c : ℂ} {r : ℝ} (hr : 0 ≤ r) {g : ℕ → ℂ → ℂ}
    {u : ℕ → ℝ} (hu : Summable u) (hg_cont : ∀ n : ℕ, ContinuousOn (g n) (Metric.sphere c r))
    (hg_le : ∀ n : ℕ, ∀ ζ ∈ Metric.sphere c r, ‖g n ζ‖ ≤ u n) :
    HasSum (fun n : ℕ ↦ ∮ ζ in C(c, r), g n ζ) (∮ ζ in C(c, r), ∑' n : ℕ, g n ζ) := by
  have hunif : TendstoUniformlyOn (fun s : Finset ℕ ↦ fun ζ ↦ ∑ n ∈ s, g n ζ)
      (fun ζ ↦ ∑' n : ℕ, g n ζ) atTop (Metric.sphere c r) :=
    (HasSumUniformlyOn.of_norm_le_summable hu hg_le).tendstoUniformlyOn
  have hcont_fin : ∀ s : Finset ℕ, ContinuousOn (fun ζ ↦ ∑ n ∈ s, g n ζ) (Metric.sphere c r) :=
    fun s ↦ continuousOn_finsetSum s fun n _ ↦ hg_cont n
  have htend := hunif.tendsto_circleIntegral_of_continuousOn hr (Eventually.of_forall hcont_fin)
  refine htend.congr fun s ↦ ?_
  exact circleIntegral.integral_fun_sum fun n _ ↦ (hg_cont n).circleIntegrable hr

/-- Term-by-term circle integration (`tsum` form) for a uniformly majorized series of continuous
functions on `Metric.sphere c r`. -/
theorem circleIntegral_tsum_of_norm_bounded {c : ℂ} {r : ℝ} (hr : 0 ≤ r) {g : ℕ → ℂ → ℂ}
    {u : ℕ → ℝ} (hu : Summable u) (hg_cont : ∀ n : ℕ, ContinuousOn (g n) (Metric.sphere c r))
    (hg_le : ∀ n : ℕ, ∀ ζ ∈ Metric.sphere c r, ‖g n ζ‖ ≤ u n) :
    (∮ ζ in C(c, r), ∑' n : ℕ, g n ζ) = ∑' n : ℕ, (∮ ζ in C(c, r), g n ζ) :=
  (hasSum_circleIntegral_of_norm_bounded hr hu hg_cont hg_le).tsum_eq.symm

private lemma iteratedDeriv_cexp_mul_right (k : ℕ) (z : ℂ) :
    iteratedDeriv k (fun ζ : ℂ ↦ Complex.exp (ζ * z)) 0 = z ^ k := by
  have hfn : (fun ζ : ℂ ↦ Complex.exp (ζ * z)) = fun ζ : ℂ ↦ Complex.exp (z * ζ) :=
    funext fun ζ ↦ by rw [mul_comm]
  rw [hfn]
  have hcomp := iteratedDeriv_comp_const_mul (n := k) (f := Complex.exp)
    (Complex.differentiable_exp.contDiff (n := k)) z
  have h0 := congrFun hcomp 0
  have hexp_deriv : ∀ n : ℕ, iteratedDeriv n Complex.exp = Complex.exp := fun n ↦ by
    induction n with
    | zero => exact iteratedDeriv_zero
    | succ n ih => rw [iteratedDeriv_succ, ih, Complex.deriv_exp]
  rw [h0, hexp_deriv, mul_zero, Complex.exp_zero, mul_one]

/-- Monomial Cauchy integral: for `0 < r`, `z : ℂ`, and `k : ℕ`,
`(2 * π * I)⁻¹ * ∮ ζ in C(0, r), exp (ζ * z) * (ζ ^ (k + 1))⁻¹ = z ^ k / k!`. -/
theorem circleIntegral_cexp_mul_inv_pow {r : ℝ} (hr : 0 < r) (z : ℂ) (k : ℕ) :
    (2 * Real.pi * Complex.I)⁻¹ * (∮ ζ in C(0, r), Complex.exp (ζ * z) * (ζ ^ (k + 1))⁻¹) =
      z ^ k / (k ! : ℂ) := by
  have hdiff : DifferentiableOn ℂ (fun ζ : ℂ ↦ Complex.exp (ζ * z)) (closedBall (0 : ℂ) r) :=
    (Complex.differentiable_exp.comp (differentiable_id.mul_const z)).differentiableOn
  have hcauchy := hdiff.circleIntegral_one_div_sub_center_pow_smul hr k
  have hcongr : (∮ ζ in C(0, r), Complex.exp (ζ * z) * (ζ ^ (k + 1))⁻¹) =
      ∮ ζ in C(0, r), (1 / (ζ - 0) ^ (k + 1)) • Complex.exp (ζ * z) := by
    refine circleIntegral.integral_congr hr.le fun ζ _ ↦ ?_
    rw [sub_zero, one_div, smul_eq_mul, mul_comm]
  rw [hcongr, hcauchy, smul_eq_mul, iteratedDeriv_cexp_mul_right]
  have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  field_simp [h2pi]

/-- Integer-power form of `PaperLib.Complex.circleIntegral_cexp_mul_inv_pow`:
`(2 * π * I)⁻¹ * ∮ ζ in C(0, r), exp (ζ * z) * ζ ^ (-(k : ℤ) - 1) = z ^ k / k!`. -/
theorem circleIntegral_cexp_mul_zpow {r : ℝ} (hr : 0 < r) (z : ℂ) (k : ℕ) :
    (2 * Real.pi * Complex.I)⁻¹ * (∮ ζ in C(0, r), Complex.exp (ζ * z) * ζ ^ (-(k : ℤ) - 1)) =
      z ^ k / (k ! : ℂ) := by
  have hexp : -(k : ℤ) - 1 = -((k + 1 : ℕ) : ℤ) := by push_cast; ring
  have hcongr : (∮ ζ in C(0, r), Complex.exp (ζ * z) * ζ ^ (-(k : ℤ) - 1)) =
      ∮ ζ in C(0, r), Complex.exp (ζ * z) * (ζ ^ (k + 1))⁻¹ := by
    refine circleIntegral.integral_congr hr.le fun ζ _ ↦ ?_
    rw [hexp, zpow_neg, zpow_natCast]
  rw [hcongr, circleIntegral_cexp_mul_inv_pow hr z k]

/-- Shifted monomial Cauchy integral: for `0 < r`, `z : ℂ`, and `t k : ℕ`,
`(2 * π * I)⁻¹ * ∮ ζ in C(0, r), ζ ^ t * exp (ζ * z) * (ζ ^ (k + 1))⁻¹` equals
`0` when `k < t` and `z ^ (k - t) / (k - t)!` when `t ≤ k`. -/
theorem circleIntegral_pow_mul_cexp_mul_inv_pow {r : ℝ} (hr : 0 < r) (z : ℂ) (t k : ℕ) :
    (2 * Real.pi * Complex.I)⁻¹ *
        (∮ ζ in C(0, r), ζ ^ t * Complex.exp (ζ * z) * (ζ ^ (k + 1))⁻¹) =
      if t ≤ k then z ^ (k - t) / ((k - t)! : ℂ) else 0 := by
  by_cases htk : t ≤ k
  · simp only [htk, ↓reduceIte]
    have hcongr : (∮ ζ in C(0, r), ζ ^ t * Complex.exp (ζ * z) * (ζ ^ (k + 1))⁻¹) =
        ∮ ζ in C(0, r), Complex.exp (ζ * z) * (ζ ^ ((k - t) + 1))⁻¹ := by
      refine circleIntegral.integral_congr hr.le fun ζ hζ ↦ ?_
      have hζ0 : ζ ≠ 0 := norm_pos_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hζ]; exact hr)
      have hpow : ζ ^ (k + 1) = ζ ^ t * ζ ^ ((k - t) + 1) := by
        rw [← pow_add]
        congr 1
        omega
      rw [hpow, mul_inv]
      field_simp [pow_ne_zero t hζ0, pow_ne_zero ((k - t) + 1) hζ0]
    rw [hcongr, circleIntegral_cexp_mul_inv_pow hr z (k - t)]
  · simp only [htk, ↓reduceIte]
    have hlt : k + 1 ≤ t := by omega
    have hcongr : (∮ ζ in C(0, r), ζ ^ t * Complex.exp (ζ * z) * (ζ ^ (k + 1))⁻¹) =
        ∮ ζ in C(0, r), ζ ^ (t - (k + 1)) * Complex.exp (ζ * z) := by
      refine circleIntegral.integral_congr hr.le fun ζ hζ ↦ ?_
      have hζ0 : ζ ≠ 0 := norm_pos_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hζ]; exact hr)
      have hpow : ζ ^ t = ζ ^ (t - (k + 1)) * ζ ^ (k + 1) := by
        rw [← pow_add, Nat.sub_add_cancel hlt]
      rw [hpow]
      field_simp [pow_ne_zero (k + 1) hζ0]
    have hentire : Differentiable ℂ (fun ζ : ℂ ↦ ζ ^ (t - (k + 1)) * Complex.exp (ζ * z)) :=
      (differentiable_id.pow _).mul
        (Complex.differentiable_exp.comp (differentiable_id.mul_const z))
    rw [hcongr, hentire.diffContOnCl.circleIntegral_eq_zero hr.le, mul_zero]

private lemma iteratedDeriv_iteratedDeriv (m t : ℕ) (f : ℂ → ℂ) :
    iteratedDeriv m (iteratedDeriv t f) = iteratedDeriv (t + m) f := by
  rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate,
    ← Function.iterate_add_apply, Nat.add_comm]

/-- **Cauchy--Borel integral representation for all derivatives**: for an entire function `f`,
`0 < r` with `exponentialType f < ENNReal.ofReal r`, `t : ℕ`, and `z : ℂ`,
`iteratedDeriv t f z = (2 * π * I)⁻¹ * ∮ ζ in C(0, r), ζ ^ t * exp (ζ * z) * borelTransform f ζ`.
-/
theorem borelTransform_inversion_iteratedDeriv {f : ℂ → ℂ} (hf : Differentiable ℂ f) {r : ℝ}
    (hr : 0 < r) (h : exponentialType f < ENNReal.ofReal r) (t : ℕ) (z : ℂ) :
    iteratedDeriv t f z =
      (2 * Real.pi * Complex.I)⁻¹ *
        (∮ ζ in C(0, r), ζ ^ t * Complex.exp (ζ * z) * borelTransform f ζ) := by
  obtain ⟨σ, M, hσ_pos, hσ_lt, _, _, hbd⟩ := exists_borelTransform_majorant hf h
  let C : ℝ := r ^ t * Real.exp (r * ‖z‖)
  have hC_nn : 0 ≤ C := mul_nonneg (pow_nonneg hr.le t) (Real.exp_pos _).le
  let g : ℕ → ℂ → ℂ := fun k ζ ↦
    ζ ^ t * Complex.exp (ζ * z) * (iteratedDeriv k f 0 * (ζ ^ (k + 1))⁻¹)
  let u : ℕ → ℝ := fun k ↦ C * ((M / r) * (σ / r) ^ k)
  have hu : Summable u :=
    ((summable_geometric_of_lt_one (div_nonneg hσ_pos.le hr.le)
      ((div_lt_one hr).mpr hσ_lt)).mul_left (M / r)).mul_left C
  have hpre_cont : ContinuousOn (fun ζ : ℂ ↦ ζ ^ t * Complex.exp (ζ * z))
      (Metric.sphere (0 : ℂ) r) :=
    ((continuous_id.pow t).mul
      (Complex.continuous_exp.comp (continuous_id.mul continuous_const))).continuousOn
  have hg_cont : ∀ k : ℕ, ContinuousOn (g k) (Metric.sphere (0 : ℂ) r) := fun k ↦ by
    refine hpre_cont.mul (continuousOn_const.mul ?_)
    refine (continuousOn_id.pow (k + 1)).inv₀ fun ζ hζ ↦ pow_ne_zero (k + 1) ?_
    exact norm_pos_iff.mp (by dsimp; rw [mem_sphere_zero_iff_norm.mp hζ]; exact hr)
  have hg_le : ∀ k : ℕ, ∀ ζ ∈ Metric.sphere (0 : ℂ) r, ‖g k ζ‖ ≤ u k := fun k ζ hζ ↦ by
    have hnormζ : ‖ζ‖ = r := mem_sphere_zero_iff_norm.mp hζ
    have hpre_le : ‖ζ ^ t * Complex.exp (ζ * z)‖ ≤ C := by
      rw [norm_mul, norm_pow, hnormζ, Complex.norm_exp]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (pow_nonneg hr.le t)
      exact (Complex.re_le_norm (ζ * z)).trans (by rw [norm_mul, hnormζ])
    dsimp [g, u]
    rw [norm_mul]
    exact mul_le_mul hpre_le (hbd k ζ hnormζ.ge) (norm_nonneg _) hC_nn
  have hcongr : (∮ ζ in C(0, r), ζ ^ t * Complex.exp (ζ * z) * borelTransform f ζ) =
      ∮ ζ in C(0, r), ∑' k : ℕ, g k ζ := by
    refine circleIntegral.integral_congr hr.le fun ζ _ ↦ ?_
    rw [borelTransform_def, ← tsum_mul_left]
  rw [hcongr, circleIntegral_tsum_of_norm_bounded hr.le hu hg_cont hg_le, ← tsum_mul_left]
  have hterm_eval : ∀ k : ℕ,
      (2 * Real.pi * Complex.I)⁻¹ * (∮ ζ in C(0, r), g k ζ) =
        if t ≤ k then iteratedDeriv k f 0 * (z ^ (k - t) / ((k - t)! : ℂ)) else 0 := fun k ↦ by
    have hpull : (∮ ζ in C(0, r), g k ζ) =
        iteratedDeriv k f 0 * (∮ ζ in C(0, r), ζ ^ t * Complex.exp (ζ * z) * (ζ ^ (k + 1))⁻¹) := by
      have hrewrite : (∮ ζ in C(0, r), g k ζ) =
          ∮ ζ in C(0, r),
            iteratedDeriv k f 0 • (ζ ^ t * Complex.exp (ζ * z) * (ζ ^ (k + 1))⁻¹) := by
        refine circleIntegral.integral_congr hr.le fun ζ _ ↦ ?_
        dsimp [g]
        ring
      rw [hrewrite, circleIntegral.integral_smul, smul_eq_mul]
    rw [hpull, mul_left_comm, circleIntegral_pow_mul_cexp_mul_inv_pow hr z t k]
    split_ifs <;> ring
  simp_rw [hterm_eval]
  have hsum_terms : Summable
      (fun k : ℕ ↦ if t ≤ k then iteratedDeriv k f 0 * (z ^ (k - t) / ((k - t)! : ℂ)) else 0) := by
    have hs := (hasSum_circleIntegral_of_norm_bounded hr.le hu hg_cont hg_le).summable.mul_left
      (2 * Real.pi * Complex.I)⁻¹
    exact hs.congr hterm_eval
  rw [← hsum_terms.sum_add_tsum_nat_add t]
  have hhead : ∑ k ∈ Finset.range t,
      (if t ≤ k then iteratedDeriv k f 0 * (z ^ (k - t) / ((k - t)! : ℂ)) else 0) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hnot : ¬ t ≤ k := not_le.mpr (Finset.mem_range.mp hk)
    simp only [hnot, ↓reduceIte]
  rw [hhead, zero_add]
  have htail : (∑' m : ℕ,
      if t ≤ m + t then
        iteratedDeriv (m + t) f 0 * (z ^ (m + t - t) / ((m + t - t)! : ℂ))
      else 0) =
      ∑' m : ℕ, (m ! : ℂ)⁻¹ * iteratedDeriv m (iteratedDeriv t f) 0 * (z - 0) ^ m := by
    refine tsum_congr fun m ↦ ?_
    simp only [Nat.le_add_left t m, ↓reduceIte, Nat.add_sub_cancel, sub_zero]
    rw [iteratedDeriv_iteratedDeriv, Nat.add_comm t m]
    ring
  rw [htail, Complex.taylorSeries_eq_of_entire' (c := 0) (z := z) (hf.iteratedDeriv t)]

/-- **Cauchy--Borel integral representation**: for an entire function `f`, `0 < r` with
`exponentialType f < ENNReal.ofReal r`, and `z : ℂ`,
`f z = (2 * π * I)⁻¹ * ∮ ζ in C(0, r), exp (ζ * z) * borelTransform f ζ`. -/
theorem borelTransform_inversion {f : ℂ → ℂ} (hf : Differentiable ℂ f) {r : ℝ} (hr : 0 < r)
    (h : exponentialType f < ENNReal.ofReal r) (z : ℂ) :
    f z =
      (2 * Real.pi * Complex.I)⁻¹ *
        (∮ ζ in C(0, r), Complex.exp (ζ * z) * borelTransform f ζ) := by
  simpa only [iteratedDeriv_zero, pow_zero, one_mul] using
    borelTransform_inversion_iteratedDeriv hf hr h 0 z

/-! ### 4. Explicit Borel--Laplace transforms of canonical functions -/

/-- The Borel--Laplace transform of `z ↦ Complex.exp (α * z)` is `(ζ - α)⁻¹` for `‖α‖ < ‖ζ‖`. -/
theorem borelTransform_cexp_mul {α ζ : ℂ} (h : ‖α‖ < ‖ζ‖) :
    borelTransform (fun z ↦ Complex.exp (α * z)) ζ = (ζ - α)⁻¹ := by
  have hζ_pos : 0 < ‖ζ‖ := (norm_nonneg α).trans_lt h
  have hζ0 : ζ ≠ 0 := norm_pos_iff.mp hζ_pos
  have hsub0 : ζ - α ≠ 0 := by
    intro h0
    have heq : ζ = α := sub_eq_zero.mp h0
    rw [heq] at h
    exact lt_irrefl _ h
  have hderiv : ∀ k : ℕ, iteratedDeriv k (fun z : ℂ ↦ Complex.exp (α * z)) 0 = α ^ k := fun k ↦ by
    have hfn : (fun z : ℂ ↦ Complex.exp (α * z)) = fun z : ℂ ↦ Complex.exp (z * α) :=
      funext fun z ↦ by rw [mul_comm]
    rw [hfn, iteratedDeriv_cexp_mul_right]
  rw [borelTransform_def]
  have hrewrite : (∑' k : ℕ, iteratedDeriv k (fun z : ℂ ↦ Complex.exp (α * z)) 0 *
      (ζ ^ (k + 1))⁻¹) = ζ⁻¹ * ∑' k : ℕ, (α / ζ) ^ k := by
    rw [← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    rw [hderiv k, pow_succ', mul_inv, div_pow]
    ring
  rw [hrewrite, tsum_geometric_of_norm_lt_one (by rw [norm_div]; exact (div_lt_one hζ_pos).mpr h)]
  field_simp [hζ0, hsub0]

/-- The Borel--Laplace transform of `z ↦ Complex.sin (α * z)` is `α / (ζ ^ 2 + α ^ 2)` for
`‖α‖ < ‖ζ‖`. -/
theorem borelTransform_sin_mul {α ζ : ℂ} (h : ‖α‖ < ‖ζ‖) :
    borelTransform (fun z ↦ Complex.sin (α * z)) ζ = α / (ζ ^ 2 + α ^ 2) := by
  have hsin_eq : ∀ z : ℂ, Complex.sin (α * z) =
      (2 * Complex.I)⁻¹ * Complex.exp ((α * Complex.I) * z) -
        (2 * Complex.I)⁻¹ * Complex.exp ((-(α * Complex.I)) * z) := fun z ↦ by
    rw [Complex.sin]
    have h1 : α * z * Complex.I = (α * Complex.I) * z := by ring
    have h2 : -(α * z) * Complex.I = (-(α * Complex.I)) * z := by ring
    rw [h1, h2]
    field_simp [Complex.I_ne_zero]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hnorm1 : ‖α * Complex.I‖ < ‖ζ‖ := by simpa only [norm_mul, Complex.norm_I, mul_one] using h
  have hnorm2 : ‖-(α * Complex.I)‖ < ‖ζ‖ := by rwa [norm_neg]
  have hd1 : Differentiable ℂ (fun z : ℂ ↦ (2 * Complex.I)⁻¹ * Complex.exp ((α * Complex.I) * z)) :=
    (Complex.differentiable_exp.comp (differentiable_id.const_mul _)).const_mul _
  have hd2 : Differentiable ℂ
      (fun z : ℂ ↦ (2 * Complex.I)⁻¹ * Complex.exp ((-(α * Complex.I)) * z)) :=
    (Complex.differentiable_exp.comp (differentiable_id.const_mul _)).const_mul _
  have ht1 : exponentialType (fun z : ℂ ↦ (2 * Complex.I)⁻¹ * Complex.exp ((α * Complex.I) * z)) <
      ENNReal.ofReal ‖ζ‖ :=
    (exponentialType_const_mul_le _ _).trans_lt (by
      rw [exponentialType_cexp_mul]
      exact (ENNReal.ofReal_lt_ofReal_iff ((norm_nonneg _).trans_lt hnorm1)).mpr hnorm1)
  have ht2 : exponentialType
      (fun z : ℂ ↦ (2 * Complex.I)⁻¹ * Complex.exp ((-(α * Complex.I)) * z)) <
      ENNReal.ofReal ‖ζ‖ :=
    (exponentialType_const_mul_le _ _).trans_lt (by
      rw [exponentialType_cexp_mul]
      exact (ENNReal.ofReal_lt_ofReal_iff ((norm_nonneg _).trans_lt hnorm2)).mpr hnorm2)
  rw [borelTransform_congr hsin_eq, borelTransform_sub hd1 hd2 ht1 ht2,
    borelTransform_const_mul, borelTransform_const_mul,
    borelTransform_cexp_mul hnorm1, borelTransform_cexp_mul hnorm2]
  have hne1 : ζ - α * Complex.I ≠ 0 := by
    intro h0
    have heq : ζ = α * Complex.I := sub_eq_zero.mp h0
    rw [heq] at hnorm1
    exact lt_irrefl _ hnorm1
  have hne2 : ζ - -(α * Complex.I) ≠ 0 := by
    intro h0
    have heq : ζ = -(α * Complex.I) := sub_eq_zero.mp h0
    rw [heq] at hnorm2
    exact lt_irrefl _ hnorm2
  have hfac : ζ ^ 2 + α ^ 2 = (ζ - α * Complex.I) * (ζ - -(α * Complex.I)) := by
    ring_nf
    rw [Complex.I_sq]
    ring
  have hden : ζ ^ 2 + α ^ 2 ≠ 0 := hfac ▸ mul_ne_zero hne1 hne2
  have hdiff_inv : (ζ - α * Complex.I)⁻¹ - (ζ - -(α * Complex.I))⁻¹ =
      (2 * Complex.I * α) / (ζ ^ 2 + α ^ 2) := by
    rw [inv_sub_inv hne1 hne2, ← hfac]
    congr 1
    ring
  rw [← mul_sub, hdiff_inv]
  field_simp [Complex.I_ne_zero, hden]

/-- The Borel--Laplace transform of the normalized monomial `z ↦ z ^ n / n!` is `(ζ ^ (n + 1))⁻¹`
for every `ζ ≠ 0`. -/
theorem borelTransform_pow_div_factorial (n : ℕ) {ζ : ℂ} (hζ : ζ ≠ 0) :
    borelTransform (fun z ↦ z ^ n / (n ! : ℂ)) ζ = (ζ ^ (n + 1))⁻¹ := by
  have hpow0 : ζ ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) hζ
  rw [borelTransform_def]
  have hterm : ∀ k : ℕ,
      iteratedDeriv k (fun z : ℂ ↦ z ^ n / (n ! : ℂ)) 0 * (ζ ^ (k + 1))⁻¹ =
        if k = n then (ζ ^ (n + 1))⁻¹ else 0 := fun k ↦ by
    rw [iteratedDeriv_div_const, iteratedDeriv_fun_pow_zero]
    split_ifs with hkn
    · subst hkn
      rw [div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), one_mul]
    · simp only [Nat.cast_zero, zero_div, zero_mul]
  simp_rw [hterm]
  exact eq_inv_of_mul_eq_one_left
    (by rw [tsum_ite_eq n (fun _ ↦ (ζ ^ (n + 1))⁻¹), inv_mul_cancel₀ hpow0])

end PaperLib.Complex
