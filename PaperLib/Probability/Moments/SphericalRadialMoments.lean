module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import PaperLib.Probability.Distributions.SphericalRadial
import PaperLib.Probability.Distributions.UniformSphere.PolynomialMoments
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Moments of Uniform Sphere Measures and Radial `‖x‖²` Integration

This module provides the bilinear fourth-order quadratic-form moment identity on the normalized
uniform sphere measure `TauCeti.Probability.uniformSphereMeasure`, together with radial `‖x‖²`
integration and polar-factorization pushforwards for radially symmetric densities on
finite-dimensional real inner product spaces.

## Main definitions

* `PaperLib.ProbabilityTheory.radialNormSqMeasure`: induced radial squared-norm measure on `ℝ`
  for a measure on `E` with density `x ↦ ENNReal.ofReal (g (‖x‖²))` against Lebesgue measure.

## Main results

* `PaperLib.ProbabilityTheory.integral_quadraticForm_mul_uniformSphereMeasure`: bilinear
  fourth-order moment of two matrix quadratic forms under `uniformSphereMeasure`.
* `PaperLib.ProbabilityTheory.integrable_comp_norm_sq_iff`,
  `PaperLib.ProbabilityTheory.integral_comp_norm_sq_eq_Ioi`: Lebesgue integrability equivalence
  and integral change-of-variables formula for functions of `‖x‖²` on a nontrivial
  finite-dimensional real inner product space.
* `PaperLib.ProbabilityTheory.radialNormSqMeasure_def`,
  `PaperLib.ProbabilityTheory.map_norm_sq_withDensity`,
  `PaperLib.ProbabilityTheory.map_sphereDirection_prod_norm_sq_withDensity`,
  `PaperLib.ProbabilityTheory.hasLaw_sphereDirection_withDensity`,
  `PaperLib.ProbabilityTheory.hasLaw_norm_sq_withDensity`,
  `PaperLib.ProbabilityTheory.indepFun_sphereDirection_norm_sq_withDensity`: definitional
  unfolding, induced law of `‖x‖²`, joint spherical-radial factorization, and independence of
  direction and squared norm for measures with radial density `x ↦ g (‖x‖²)`.

## References

* Kai-Tai Fang, Samuel Kotz, and Kai-Wang Ng, *Symmetric Multivariate and Related
  Distributions*, Monographs on Statistics and Applied Probability 36, Chapman & Hall, 1990,
  Ch. 2, ISBN 978-0-412-31430-8.
* Jean-Pierre Delmas, Habti Abeida, *The Gaussian data assumption does not always lead to the
  largest Cramér-Rao bound*, arXiv:2604.06974 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Metric Real Set ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace Matrix

namespace PaperLib.ProbabilityTheory

/-! ### 1. Bilinear Fourth-Order Moment on `uniformSphereMeasure` -/

section UniformSphereMoments

private lemma integrable_quadForm_sq_uniformSphere {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℝ) :
    Integrable (fun u : sphere (0 : EuclideanSpace ℝ ι) 1 ↦
      ⟪u.val, WithLp.toLp 2 (A.mulVec u.val)⟫_ℝ ^ 2)
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ ι)) := by
  have hexp (u : sphere (0 : EuclideanSpace ℝ ι) 1) :
      ⟪u.val, WithLp.toLp 2 (A.mulVec u.val)⟫_ℝ ^ 2 =
        ∑ i, ∑ j, ∑ k, ∑ l, (A i j * A k l) * (u.val i * u.val j * u.val k * u.val l) := by
    have hq : ⟪u.val, WithLp.toLp 2 (A.mulVec u.val)⟫_ℝ =
        ∑ i, ∑ j, A i j * (u.val i * u.val j) := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hq, sq]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  simp_rw [hexp]
  refine integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ ?_
  have hint : Integrable (fun u : sphere (0 : EuclideanSpace ℝ ι) 1 ↦
      u.val i * u.val j * u.val k * u.val l)
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ ι)) := by
    refine Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun u ↦ ?_)
    have hle (r : ι) : |u.val r| ≤ 1 := by
      calc |u.val r| = ‖u.val r‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖u.val‖ := PiLp.norm_apply_le u.val r
        _ = 1 := norm_eq_of_mem_sphere u
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
    calc |u.val i| * |u.val j| * |u.val k| * |u.val l|
        ≤ 1 * 1 * 1 * 1 := by gcongr <;> exact hle _
      _ = 1 := by norm_num
  exact hint.const_mul _

/-- Product moment of two matrix quadratic forms under the uniform sphere measure, obtained by
polarizing `ProbabilityTheory.integral_quadForm_sq_uniformSphereMeasure`. -/
theorem integral_quadraticForm_mul_uniformSphereMeasure {ι : Type*} [Fintype ι]
    (A B : Matrix ι ι ℝ) :
    ∫ u : sphere (0 : EuclideanSpace ℝ ι) 1,
        ⟪u.val, WithLp.toLp 2 (A.mulVec u.val)⟫_ℝ *
          ⟪u.val, WithLp.toLp 2 (B.mulVec u.val)⟫_ℝ
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ ι) =
      (A.trace * B.trace + (Aᵀ * B).trace + (A * B).trace) /
        ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 2)) := by
  have hpol (u : sphere (0 : EuclideanSpace ℝ ι) 1) :
      ⟪u.val, WithLp.toLp 2 (A.mulVec u.val)⟫_ℝ *
          ⟪u.val, WithLp.toLp 2 (B.mulVec u.val)⟫_ℝ =
        (4 : ℝ)⁻¹ *
          (⟪u.val, WithLp.toLp 2 ((A + B).mulVec u.val)⟫_ℝ ^ 2 -
            ⟪u.val, WithLp.toLp 2 ((A - B).mulVec u.val)⟫_ℝ ^ 2) := by
    have hadd : WithLp.toLp 2 ((A + B).mulVec u.val) =
        WithLp.toLp 2 (A.mulVec u.val) + WithLp.toLp 2 (B.mulVec u.val) := by
      rw [Matrix.add_mulVec]; rfl
    have hsub : WithLp.toLp 2 ((A - B).mulVec u.val) =
        WithLp.toLp 2 (A.mulVec u.val) - WithLp.toLp 2 (B.mulVec u.val) := by
      rw [Matrix.sub_mulVec]; rfl
    rw [hadd, hsub, inner_add_right, inner_sub_right]
    ring
  simp_rw [hpol]
  rw [integral_const_mul,
    integral_sub (integrable_quadForm_sq_uniformSphere (A + B))
      (integrable_quadForm_sq_uniformSphere (A - B)),
    integral_quadForm_sq_uniformSphereMeasure (A + B),
    integral_quadForm_sq_uniformSphereMeasure (A - B)]
  have htr : (A + B).trace ^ 2 - (A - B).trace ^ 2 = 4 * (A.trace * B.trace) := by
    rw [Matrix.trace_add, Matrix.trace_sub]
    ring
  have hfrob : (∑ i, ∑ j, (A + B) i j ^ 2) - (∑ i, ∑ j, (A - B) i j ^ 2) =
      4 * (Aᵀ * B).trace := by
    have hdiff : (∑ i, ∑ j, (A + B) i j ^ 2) - (∑ i, ∑ j, (A - B) i j ^ 2) =
        4 * ∑ i, ∑ j, A i j * B i j := by
      simp only [← Finset.sum_sub_distrib, Matrix.add_apply, Matrix.sub_apply]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have htr_tb : (Aᵀ * B).trace = ∑ i, ∑ j, A i j * B i j := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
      exact Finset.sum_comm
    rw [hdiff, htr_tb]
  have hmul : (∑ i, ∑ j, (A + B) i j * (A + B) j i) -
      (∑ i, ∑ j, (A - B) i j * (A - B) j i) = 4 * (A * B).trace := by
    have hdiff : (∑ i, ∑ j, (A + B) i j * (A + B) j i) -
        (∑ i, ∑ j, (A - B) i j * (A - B) j i) =
        2 * (∑ i, ∑ j, A i j * B j i) + 2 * (∑ i, ∑ j, B i j * A j i) := by
      simp only [← Finset.sum_sub_distrib, Matrix.add_apply, Matrix.sub_apply]
      have hterm (i j : ι) :
          (A i j + B i j) * (A j i + B j i) - (A i j - B i j) * (A j i - B j i) =
            2 * (A i j * B j i) + 2 * (B i j * A j i) := by ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    have htr_ab : (A * B).trace = ∑ i, ∑ j, A i j * B j i := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    have htr_ba : (B * A).trace = ∑ i, ∑ j, B i j * A j i := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    rw [hdiff, ← htr_ab, ← htr_ba, Matrix.trace_mul_comm B A]
    ring
  set D : ℝ := (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 2)
  calc (4 : ℝ)⁻¹ *
      ((((∑ i, ∑ j, (A + B) i j ^ 2) + (∑ i, ∑ j, (A + B) i j * (A + B) j i) +
            (A + B).trace ^ 2) / D) -
        (((∑ i, ∑ j, (A - B) i j ^ 2) + (∑ i, ∑ j, (A - B) i j * (A - B) j i) +
            (A - B).trace ^ 2) / D))
      = (((((∑ i, ∑ j, (A + B) i j ^ 2) - (∑ i, ∑ j, (A - B) i j ^ 2)) +
            ((∑ i, ∑ j, (A + B) i j * (A + B) j i) -
              (∑ i, ∑ j, (A - B) i j * (A - B) j i)) +
            ((A + B).trace ^ 2 - (A - B).trace ^ 2))) / 4) / D := by ring
    _ = (A.trace * B.trace + (Aᵀ * B).trace + (A * B).trace) / D := by
        rw [hfrob, hmul, htr]
        ring

end UniformSphereMoments

/-! ### 2. Radial `‖x‖²` Integration and Density Pushforwards -/

section RadialNormSq

private lemma rpow_finrank_sub_one_eq (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] {r : ℝ} (hr : 0 < r) :
    r ^ (Module.finrank ℝ E - 1) =
      r ^ ((2 : ℝ) - 1) * (r ^ (2 : ℝ)) ^ ((Module.finrank ℝ E : ℝ) / 2 - 1) := by
  have hd : 1 ≤ Module.finrank ℝ E := Module.finrank_pos
  rw [← Real.rpow_mul hr.le, ← Real.rpow_add hr, ← Real.rpow_natCast, Nat.cast_sub hd,
    Nat.cast_one]
  congr 1
  ring

private lemma sphere_const_mul_rpow_pos (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] :
    0 < Real.pi ^ ((Module.finrank ℝ E : ℝ) / 2) /
      Real.Gamma ((Module.finrank ℝ E : ℝ) / 2) := by
  have hd : (0 : ℝ) < Module.finrank ℝ E := Nat.cast_pos.mpr Module.finrank_pos
  exact div_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.Gamma_pos_of_pos (half_pos hd))

private lemma toSphere_real_univ_eq (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] :
    (Module.finrank ℝ E : ℝ) * (volume : Measure E).real (ball 0 1) =
      2 * Real.pi ^ ((Module.finrank ℝ E : ℝ) / 2) /
        Real.Gamma ((Module.finrank ℝ E : ℝ) / 2) := by
  have hpos := sphere_const_mul_rpow_pos E
  rw [← Measure.toSphere_real_apply_univ (μ := (volume : Measure E)), measureReal_def,
    TauCeti.toSphere_volume_apply_univ, ENNReal.toReal_ofReal (by positivity)]

/-- A function of `‖x‖²` is Lebesgue integrable on a nontrivial finite-dimensional real inner
product space `E` if and only if `q ↦ q ^ (d / 2 - 1) • f q` is Lebesgue integrable on `(0, ∞)`,
where `d = Module.finrank ℝ E`. -/
theorem integrable_comp_norm_sq_iff {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → F} :
    Integrable (fun x : E ↦ f (‖x‖ ^ 2)) volume ↔
      IntegrableOn (fun q : ℝ ↦ q ^ ((Module.finrank ℝ E : ℝ) / 2 - 1) • f q) (Ioi (0 : ℝ)) := by
  rw [MeasureTheory.integrable_fun_norm_addHaar (volume : Measure E) (f := fun r ↦ f (r ^ 2))]
  have hrw : EqOn (fun r : ℝ ↦ r ^ (Module.finrank ℝ E - 1) • f (r ^ 2))
      (fun r : ℝ ↦ r ^ ((2 : ℝ) - 1) •
        ((r ^ (2 : ℝ)) ^ ((Module.finrank ℝ E : ℝ) / 2 - 1) • f (r ^ (2 : ℝ)))) (Ioi 0) := by
    intro r hr
    dsimp only
    rw [smul_smul, ← rpow_finrank_sub_one_eq E (mem_Ioi.mp hr), Real.rpow_two]
  rw [integrableOn_congr_fun hrw measurableSet_Ioi]
  exact integrableOn_Ioi_comp_rpow_iff'
    (fun q : ℝ ↦ q ^ ((Module.finrank ℝ E : ℝ) / 2 - 1) • f q) two_ne_zero

/-- Polar `‖x‖²` change-of-variables formula for Lebesgue integration on a nontrivial
finite-dimensional real inner product space `E` of dimension `d`:
`∫ x : E, f (‖x‖²) ∂volume = (π ^ (d / 2) / Γ (d / 2)) • ∫ q in (0, ∞), q ^ (d / 2 - 1) • f q`. -/
theorem integral_comp_norm_sq_eq_Ioi {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : ℝ → F) :
    ∫ x : E, f (‖x‖ ^ 2) ∂volume =
      (Real.pi ^ ((Module.finrank ℝ E : ℝ) / 2) /
          Real.Gamma ((Module.finrank ℝ E : ℝ) / 2)) •
        ∫ q in Ioi (0 : ℝ), q ^ ((Module.finrank ℝ E : ℝ) / 2 - 1) • f q := by
  rw [MeasureTheory.integral_fun_norm_addHaar (volume : Measure E) (fun r ↦ f (r ^ 2)),
    ← smul_assoc, nsmul_eq_mul, toSphere_real_univ_eq]
  have hsub := integral_comp_rpow_Ioi_of_pos
    (g := fun q : ℝ ↦ q ^ ((Module.finrank ℝ E : ℝ) / 2 - 1) • f q) zero_lt_two
  have hrw : (∫ r in Ioi (0 : ℝ),
      ((2 : ℝ) * r ^ ((2 : ℝ) - 1)) •
        ((r ^ (2 : ℝ)) ^ ((Module.finrank ℝ E : ℝ) / 2 - 1) • f (r ^ (2 : ℝ)))) =
      (2 : ℝ) • ∫ r in Ioi (0 : ℝ), r ^ (Module.finrank ℝ E - 1) • f (r ^ 2) := by
    rw [← integral_smul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    rw [smul_smul, smul_smul, mul_assoc, ← rpow_finrank_sub_one_eq E (mem_Ioi.mp hr),
      Real.rpow_two]
  rw [hrw] at hsub
  have hhalf : ∫ r in Ioi (0 : ℝ), r ^ (Module.finrank ℝ E - 1) • f (r ^ 2) =
      (2 : ℝ)⁻¹ • ∫ q in Ioi (0 : ℝ), q ^ ((Module.finrank ℝ E : ℝ) / 2 - 1) • f q := by
    rw [← hsub, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  rw [hhalf, smul_smul]
  congr 1
  ring

/-- Induced radial squared-norm measure on `ℝ` for a measure on `E` with density
`x ↦ ENNReal.ofReal (g (‖x‖²))` against Lebesgue measure. -/
def radialNormSqMeasure (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g : ℝ → ℝ) : Measure ℝ :=
  volume.withDensity fun q : ℝ ↦
    if 0 < q then
      ENNReal.ofReal ((Real.pi ^ ((Module.finrank ℝ E : ℝ) / 2) /
        Real.Gamma ((Module.finrank ℝ E : ℝ) / 2)) *
        q ^ ((Module.finrank ℝ E : ℝ) / 2 - 1) * g q)
    else 0

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.radialNormSqMeasure`. -/
theorem radialNormSqMeasure_def (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g : ℝ → ℝ) :
    radialNormSqMeasure E g =
      volume.withDensity fun q : ℝ ↦
        if 0 < q then
          ENNReal.ofReal ((Real.pi ^ ((Module.finrank ℝ E : ℝ) / 2) /
            Real.Gamma ((Module.finrank ℝ E : ℝ) / 2)) *
            q ^ ((Module.finrank ℝ E : ℝ) / 2 - 1) * g q)
        else 0 := by
  rw [radialNormSqMeasure]

section RadialDensity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma map_norm_withDensity {g : ℝ → ℝ} [Nontrivial E] (hg_meas : Measurable g) :
    ((volume : Measure E).withDensity fun x ↦ ENNReal.ofReal (g (‖x‖ ^ 2))).map (‖·‖) =
      (volume.restrict (Ioi (0 : ℝ))).withDensity fun r ↦
        ENNReal.ofReal (2 * Real.pi ^ ((Module.finrank ℝ E : ℝ) / 2) /
          Real.Gamma ((Module.finrank ℝ E : ℝ) / 2) *
          r ^ (Module.finrank ℝ E - 1) * g (r ^ 2)) := by
  set c : ℝ := 2 * Real.pi ^ ((Module.finrank ℝ E : ℝ) / 2) /
    Real.Gamma ((Module.finrank ℝ E : ℝ) / 2)
  have hc_nonneg : 0 ≤ c := by dsimp only [c]; positivity
  ext s hs
  rw [Measure.map_apply measurable_norm hs, withDensity_apply _ (measurable_norm hs),
    withDensity_apply _ hs, ← lintegral_indicator (measurable_norm hs),
    ← lintegral_indicator hs]
  have hind_eq : (fun x : E ↦
      ((‖·‖ : E → ℝ) ⁻¹' s).indicator (fun x ↦ ENNReal.ofReal (g (‖x‖ ^ 2))) x) =
      fun x ↦ s.indicator (fun r ↦ ENNReal.ofReal (g (r ^ 2))) ‖x‖ := by
    ext x; by_cases hx : ‖x‖ ∈ s <;> simp [hx]
  have hmeas_lhs : Measurable fun x : E ↦
      s.indicator (fun r ↦ ENNReal.ofReal (g (r ^ 2))) ‖x‖ :=
    ((hg_meas.comp (measurable_id.pow_const 2)).ennreal_ofReal.indicator hs).comp measurable_norm
  rw [hind_eq, TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi hmeas_lhs]
  have hinner : ∀ u : sphere (0 : E) 1,
      (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) *
        s.indicator (fun r ↦ ENNReal.ofReal (g (r ^ 2))) ‖r • (u : E)‖) =
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) *
        s.indicator (fun r ↦ ENNReal.ofReal (g (r ^ 2))) r := by
    intro u
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    rw [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg (mem_Ioi.mp hr).le]
  simp_rw [hinner, lintegral_const, TauCeti.toSphere_volume_apply_univ]
  change (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) *
        s.indicator (fun r ↦ ENNReal.ofReal (g (r ^ 2))) r) * ENNReal.ofReal c = _
  rw [mul_comm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  by_cases hrs : r ∈ s
  · simp only [indicator_of_mem hrs]
    rw [← mul_assoc, ← ENNReal.ofReal_mul hc_nonneg,
      ← ENNReal.ofReal_mul (mul_nonneg hc_nonneg (pow_nonneg (mem_Ioi.mp hr).le _))]
  · simp [indicator_of_notMem hrs]

/-- Pushing a radial density measure `x ↦ ENNReal.ofReal (g (‖x‖²))` forward under `x ↦ ‖x‖²`
yields `PaperLib.ProbabilityTheory.radialNormSqMeasure E g`. -/
theorem map_norm_sq_withDensity [Nontrivial E] {g : ℝ → ℝ} (hg_meas : Measurable g) :
    ((volume : Measure E).withDensity fun x ↦ ENNReal.ofReal (g (‖x‖ ^ 2))).map
        (fun x ↦ ‖x‖ ^ 2) =
      radialNormSqMeasure E g := by
  have hcomp :
      ((volume : Measure E).withDensity fun x ↦ ENNReal.ofReal (g (‖x‖ ^ 2))).map
          (fun x ↦ ‖x‖ ^ 2) =
        (((volume : Measure E).withDensity fun x ↦ ENNReal.ofReal (g (‖x‖ ^ 2))).map
          (‖·‖)).map (fun r : ℝ ↦ r ^ 2) :=
    (Measure.map_map (measurable_id.pow_const 2) measurable_norm).symm
  rw [hcomp, map_norm_withDensity hg_meas]
  set f : ℝ → ℝ≥0∞ := fun q ↦ ENNReal.ofReal ((Real.pi ^ ((Module.finrank ℝ E : ℝ) / 2) /
    Real.Gamma ((Module.finrank ℝ E : ℝ) / 2)) *
    q ^ ((Module.finrank ℝ E : ℝ) / 2 - 1) * g q)
  have hsq : ((volume.restrict (Ioi (0 : ℝ))).withDensity fun r ↦
      ENNReal.ofReal (2 * Real.pi ^ ((Module.finrank ℝ E : ℝ) / 2) /
        Real.Gamma ((Module.finrank ℝ E : ℝ) / 2) *
        r ^ (Module.finrank ℝ E - 1) * g (r ^ 2))) =
      (volume.restrict (Ioi (0 : ℝ))).withDensity fun r ↦ ENNReal.ofReal (2 * r) * f (r ^ 2) := by
    refine withDensity_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hrpos : 0 < r := mem_Ioi.mp hr
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hpow : r * (r ^ 2) ^ ((Module.finrank ℝ E : ℝ) / 2 - 1) =
        r ^ (Module.finrank ℝ E - 1) := by
      have hrw := rpow_finrank_sub_one_eq E hrpos
      rw [Real.rpow_two, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one] at hrw
      exact hrw.symm
    calc 2 * Real.pi ^ ((Module.finrank ℝ E : ℝ) / 2) /
          Real.Gamma ((Module.finrank ℝ E : ℝ) / 2) *
          r ^ (Module.finrank ℝ E - 1) * g (r ^ 2)
        = 2 * (Real.pi ^ ((Module.finrank ℝ E : ℝ) / 2) /
            Real.Gamma ((Module.finrank ℝ E : ℝ) / 2)) *
            (r * (r ^ 2) ^ ((Module.finrank ℝ E : ℝ) / 2 - 1)) * g (r ^ 2) := by rw [hpow]; ring
      _ = 2 * r * ((Real.pi ^ ((Module.finrank ℝ E : ℝ) / 2) /
            Real.Gamma ((Module.finrank ℝ E : ℝ) / 2)) *
            (r ^ 2) ^ ((Module.finrank ℝ E : ℝ) / 2 - 1) * g (r ^ 2)) := by ring
  rw [hsq, TauCeti.MeasureTheory.map_sq_withDensity_restrict_Ioi f,
    ← withDensity_indicator measurableSet_Ioi, radialNormSqMeasure_def]
  congr 1

/-- **Joint spherical-radial factorization for squared-norm radial densities.** If a finite measure
on `E` has density `x ↦ ENNReal.ofReal (g (‖x‖²))` against Lebesgue measure, then the joint law
of direction `TauCeti.sphereDirection e x` and squared norm `‖x‖²` is the product of
`uniformSphereMeasure E` and `radialNormSqMeasure E g`. -/
theorem map_sphereDirection_prod_norm_sq_withDensity (e : sphere (0 : E) 1) {g : ℝ → ℝ}
    (hg_meas : Measurable g)
    [IsFiniteMeasure ((volume : Measure E).withDensity fun x ↦ ENNReal.ofReal (g (‖x‖ ^ 2)))] :
    ((volume : Measure E).withDensity fun x ↦ ENNReal.ofReal (g (‖x‖ ^ 2))).map
        (fun x ↦ (TauCeti.sphereDirection e x, ‖x‖ ^ 2)) =
      (TauCeti.Probability.uniformSphereMeasure E).prod (radialNormSqMeasure E g) := by
  have hnt : Nontrivial E := ⟨⟨(e : E), 0, ne_zero_of_mem_sphere one_ne_zero e⟩⟩
  set ν : Measure E := (volume : Measure E).withDensity fun x ↦ ENNReal.ofReal (g (‖x‖ ^ 2))
  have hφ : Measurable fun r : ℝ ↦ ENNReal.ofReal (g (r ^ 2)) :=
    (hg_meas.comp (measurable_id.pow_const 2)).ennreal_ofReal
  have hrad := TauCeti.Probability.map_sphereDirection_prod_norm_withDensity e hφ
  have hcomp :
      ν.map (fun x ↦ (TauCeti.sphereDirection e x, ‖x‖ ^ 2)) =
        (ν.map (fun x ↦ (TauCeti.sphereDirection e x, ‖x‖))).map
          (Prod.map id (fun r : ℝ ↦ r ^ 2)) :=
    (Measure.map_map (measurable_id.prodMap (measurable_id.pow_const 2))
      ((TauCeti.measurable_sphereDirection e).prodMk measurable_norm)).symm
  have hmap_prod :
      ((TauCeti.Probability.uniformSphereMeasure E).prod (ν.map (‖·‖))).map
          (Prod.map id (fun r : ℝ ↦ r ^ 2)) =
        (TauCeti.Probability.uniformSphereMeasure E).prod
          ((ν.map (‖·‖)).map (fun r : ℝ ↦ r ^ 2)) := by
    simpa only [Measure.map_id] using
      (Measure.map_prod_map (TauCeti.Probability.uniformSphereMeasure E) (ν.map (‖·‖))
        measurable_id (by fun_prop : Measurable fun r : ℝ ↦ r ^ 2)).symm
  have hmap_rad :
      (ν.map (fun x : E ↦ ‖x‖)).map (fun r : ℝ ↦ r ^ 2) = ν.map (fun x : E ↦ ‖x‖ ^ 2) := by
    simpa only [Function.comp_def] using
      Measure.map_map (by fun_prop : Measurable fun r : ℝ ↦ r ^ 2) (measurable_norm (α := E))
  rw [hcomp, hrad, hmap_prod, hmap_rad]
  exact congrArg ((TauCeti.Probability.uniformSphereMeasure E).prod ·)
    (map_norm_sq_withDensity hg_meas)

/-- Under a probability measure on `E` with radial density `x ↦ ENNReal.ofReal (g (‖x‖²))`,
the unit direction `TauCeti.sphereDirection e` has law `uniformSphereMeasure E`. -/
theorem hasLaw_sphereDirection_withDensity (e : sphere (0 : E) 1) {g : ℝ → ℝ}
    (hg_meas : Measurable g)
    [IsProbabilityMeasure ((volume : Measure E).withDensity fun x ↦ ENNReal.ofReal (g (‖x‖ ^ 2)))] :
    HasLaw (TauCeti.sphereDirection e) (TauCeti.Probability.uniformSphereMeasure E)
      ((volume : Measure E).withDensity fun x ↦ ENNReal.ofReal (g (‖x‖ ^ 2))) := by
  have hnt : Nontrivial E := ⟨⟨(e : E), 0, ne_zero_of_mem_sphere one_ne_zero e⟩⟩
  refine ⟨(TauCeti.measurable_sphereDirection e).aemeasurable, ?_⟩
  have hprod := map_sphereDirection_prod_norm_sq_withDensity e hg_meas
  have hsq : Measurable (fun x : E ↦ ‖x‖ ^ 2) := measurable_norm.pow_const 2
  have hrad_eq :
      radialNormSqMeasure E g =
        ((volume : Measure E).withDensity fun x ↦ ENNReal.ofReal (g (‖x‖ ^ 2))).map
          (fun x : E ↦ ‖x‖ ^ 2) :=
    (map_norm_sq_withDensity hg_meas).symm
  have hrad_univ : radialNormSqMeasure E g univ = 1 := by
    rw [hrad_eq, Measure.map_apply hsq MeasurableSet.univ, preimage_univ, measure_univ]
  have : IsProbabilityMeasure (radialNormSqMeasure E g) := ⟨hrad_univ⟩
  have hfst := congrArg (Measure.map Prod.fst) hprod
  rw [Measure.map_map measurable_fst ((TauCeti.measurable_sphereDirection e).prodMk hsq),
    Measure.map_fst_prod, hrad_univ, one_smul] at hfst
  exact hfst

/-- Under a measure on `E` with radial density `x ↦ ENNReal.ofReal (g (‖x‖²))`, the squared
norm `x ↦ ‖x‖²` has law `radialNormSqMeasure E g`. -/
theorem hasLaw_norm_sq_withDensity [Nontrivial E] {g : ℝ → ℝ} (hg_meas : Measurable g) :
    HasLaw (fun x : E ↦ ‖x‖ ^ 2) (radialNormSqMeasure E g)
      ((volume : Measure E).withDensity fun x ↦ ENNReal.ofReal (g (‖x‖ ^ 2))) :=
  ⟨(measurable_norm.pow_const 2).aemeasurable, map_norm_sq_withDensity hg_meas⟩

/-- Under a probability measure on `E` with radial density `x ↦ ENNReal.ofReal (g (‖x‖²))`,
the unit direction `TauCeti.sphereDirection e` and the squared norm `x ↦ ‖x‖²` are
independent. -/
theorem indepFun_sphereDirection_norm_sq_withDensity (e : sphere (0 : E) 1) {g : ℝ → ℝ}
    (hg_meas : Measurable g)
    [IsProbabilityMeasure ((volume : Measure E).withDensity fun x ↦ ENNReal.ofReal (g (‖x‖ ^ 2)))] :
    IndepFun (TauCeti.sphereDirection e) (fun x : E ↦ ‖x‖ ^ 2)
      ((volume : Measure E).withDensity fun x ↦ ENNReal.ofReal (g (‖x‖ ^ 2))) := by
  have hnt : Nontrivial E := ⟨⟨(e : E), 0, ne_zero_of_mem_sphere one_ne_zero e⟩⟩
  refine (indepFun_iff_hasLaw_prodMk_prod (hasLaw_sphereDirection_withDensity e hg_meas)
    (hasLaw_norm_sq_withDensity hg_meas)).2 ?_
  exact ⟨((TauCeti.measurable_sphereDirection e).prodMk
    (measurable_norm.pow_const 2)).aemeasurable,
    map_sphereDirection_prod_norm_sq_withDensity e hg_meas⟩

end RadialDensity

end RadialNormSq

/-! ### 3. Non-Vacuity and Dimension-Zero Sharpness Witnesses -/

section Witnesses

/- Concrete two-dimensional witness on `EuclideanSpace ℝ (Fin 2)`: the 2D standard Gaussian
density `g q = (2 * π)⁻¹ * exp (-q / 2)` yields a probability measure satisfying radial-density
independence, `∫ g (‖x‖²) dx = 1`, and fourth-order moment `∫ u₀⁴ ∂u = 3 / 8`. -/
example :
    let E := EuclideanSpace ℝ (Fin 2)
    let g : ℝ → ℝ := fun q ↦ (2 * Real.pi)⁻¹ * Real.exp (-q / 2)
    let e : sphere (0 : E) 1 :=
      ⟨EuclideanSpace.single 0 1, mem_sphere_zero_iff_norm.mpr (by
        rw [PiLp.norm_single]; norm_num)⟩
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
    IsProbabilityMeasure ((volume : Measure E).withDensity fun x ↦ ENNReal.ofReal (g (‖x‖ ^ 2))) ∧
      IndepFun (TauCeti.sphereDirection e) (fun x : E ↦ ‖x‖ ^ 2)
        ((volume : Measure E).withDensity fun x ↦ ENNReal.ofReal (g (‖x‖ ^ 2))) ∧
      (∫ u : sphere (0 : E) 1,
          ⟪(u : E), A.toEuclideanLin (u : E)⟫_ℝ ^ 2
          ∂TauCeti.Probability.uniformSphereMeasure E = 3 / 8) ∧
      (∫ x : E, g (‖x‖ ^ 2) ∂volume = 1) := by
  intro E g e A
  have hG : (volume : Measure E).withDensity (fun x ↦ ENNReal.ofReal (g (‖x‖ ^ 2))) =
      stdGaussian E := by
    rw [TauCeti.Probability.stdGaussian_eq_withDensity_norm E, finrank_euclideanSpace_fin]
    refine withDensity_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [g]
    norm_num
    rw [Real.rpow_neg_one, neg_div]
    ring_nf
  have hprob : IsProbabilityMeasure
      ((volume : Measure E).withDensity fun x ↦ ENNReal.ofReal (g (‖x‖ ^ 2))) := by
    rw [hG]; infer_instance
  have hindep : IndepFun (TauCeti.sphereDirection e) (fun x : E ↦ ‖x‖ ^ 2)
      ((volume : Measure E).withDensity fun x ↦ ENNReal.ofReal (g (‖x‖ ^ 2))) :=
    indepFun_sphereDirection_norm_sq_withDensity e (by fun_prop)
  have hquad : ∫ u : sphere (0 : E) 1,
      ⟪(u : E), A.toEuclideanLin (u : E)⟫_ℝ ^ 2
      ∂TauCeti.Probability.uniformSphereMeasure E = 3 / 8 := by
    have hsq : ∫ u : sphere (0 : E) 1,
        ⟪(u : E), A.toEuclideanLin (u : E)⟫_ℝ ^ 2
        ∂TauCeti.Probability.uniformSphereMeasure E =
        ((∑ i, ∑ j, A i j ^ 2) + (∑ i, ∑ j, A i j * A j i) + A.trace ^ 2) /
          ((Fintype.card (Fin 2) : ℝ) * ((Fintype.card (Fin 2) : ℝ) + 2)) := by
      simpa [Matrix.toLpLin_apply] using integral_quadForm_sq_uniformSphereMeasure A
    rw [hsq]
    simp [A, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
    norm_num
  have hint_g : ∫ x : E, g (‖x‖ ^ 2) ∂volume = 1 := by
    have h1 : (stdGaussian E).real univ = 1 := probReal_univ
    rw [← hG, measureReal_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
    have hg_nn : 0 ≤ᵐ[(volume : Measure E)] fun x : E ↦ g (‖x‖ ^ 2) :=
      Filter.Eventually.of_forall fun x ↦ by dsimp only [g]; positivity
    have hg_int : Integrable (fun x : E ↦ g (‖x‖ ^ 2)) volume := by
      rw [integrable_comp_norm_sq_iff, finrank_euclideanSpace_fin]
      have hconst : IntegrableOn (fun q : ℝ ↦ (2 * Real.pi)⁻¹ * Real.exp (-(1 / 2) * q))
          (Ioi 0) :=
        (integrableOn_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) 0).const_mul (2 * Real.pi)⁻¹
      refine hconst.congr_fun (fun q _ ↦ ?_) measurableSet_Ioi
      simp only [Nat.cast_ofNat, show (2 : ℝ) / 2 - 1 = 0 by norm_num, Real.rpow_zero,
        one_smul, g]
      ring_nf
    rw [← ofReal_integral_eq_lintegral_ofReal hg_int hg_nn,
      ENNReal.toReal_ofReal (integral_nonneg_of_ae hg_nn)] at h1
    exact h1
  exact ⟨hprob, hindep, hquad, hint_g⟩

/- Dimension-zero sharpness witness: on `EuclideanSpace ℝ (Fin 0)`, Lebesgue measure is a unit
mass at `0` while `Module.finrank ℝ E = 0` causes the radial prefactor `π ^ (0 / 2) / Γ(0 / 2)`
to vanish, so `integral_comp_norm_sq_eq_Ioi` fails without `[Nontrivial E]`. -/
example :
    Subsingleton (EuclideanSpace ℝ (Fin 0)) ∧
      (∫ _ : EuclideanSpace ℝ (Fin 0), (1 : ℝ) ∂volume = 1) ∧
      ((Real.pi ^ ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 0)) : ℝ) / 2) /
          Real.Gamma ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 0)) : ℝ) / 2)) •
        ∫ q in Ioi (0 : ℝ),
          q ^ ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 0)) : ℝ) / 2 - 1) • (1 : ℝ) = 0) := by
  refine ⟨inferInstance, ?_, ?_⟩
  · have hpar : ((EuclideanSpace.basisFun (Fin 0) ℝ).toBasis.parallelepiped :
        Set (EuclideanSpace ℝ (Fin 0))) = Set.univ := by
      ext _
      refine ⟨fun _ ↦ trivial, fun _ ↦ ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩⟩
      exact Subsingleton.elim _ _
    have huniv : (volume : Measure (EuclideanSpace ℝ (Fin 0))) Set.univ = 1 := by
      rw [← hpar]
      exact (EuclideanSpace.basisFun (Fin 0) ℝ).volume_parallelepiped
    simp [measureReal_def, huniv]
  · simp [Real.Gamma_zero]

end Witnesses

end PaperLib.ProbabilityTheory
