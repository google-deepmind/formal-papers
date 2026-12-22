module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.GaussQuadratic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.Reflection
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

/-!
# Spherical Riesz Potentials and Radial Boundary Growth Bounds

This module establishes the exact Gauss hypergeometric evaluation of spherical Riesz potentials
integrated against the normalized uniform surface measure `TauCeti.Probability.uniformSphereMeasure`
on the unit sphere, together with sharp radial boundary growth estimates for weighted spherical
Riesz integrals:

1. **Spherical Riesz potential hypergeometric identity**: for any finite-dimensional real inner
   product space `E` of dimension `d ≥ 2` (and in particular `EuclideanSpace ℝ (Fin n)` for
   `2 ≤ n`), `λ : ℝ`, and `x ∈ Metric.ball 0 1`,
   `∫ ζ : Metric.sphere (0 : E) 1, ‖x - (ζ : E)‖ ^ (-2 * λ) ∂uniformSphereMeasure E =`
   `ordinaryHypergeometric λ (λ - d / 2 + 1) (d / 2) (‖x‖ ^ 2)`
   (`MeasureTheory.integral_uniformSphereMeasure_rpow_norm_sub_of_finrank` and
   `MeasureTheory.integral_uniformSphereMeasure_rpow_norm_sub`).
2. **Concrete classical evaluations**: unit-mass normalization (`λ = 0`), Newton's shell theorem
   (`λ = d / 2 - 1`), and Euclidean Poisson kernel normalization (`λ = d / 2`, including the
   three-dimensional specialization in `ℝ³`).
3. **Uniform radial weighted Riesz potential bounds and sharpness**: for `2 ≤ n` and `0 ≤ q < p`,
   there exists `C > 0` such that uniformly for all `v ∈ Metric.sphere 0 1` and `r ∈ Set.Ico 0 1`,
   `∫ ζ, ‖ζ - v‖ ^ q / ‖ζ - r • v‖ ^ (n - 1 + p) ∂uniformSphereMeasure ≤ C / (1 - r) ^ (p - q)`
   (`MeasureTheory.exists_integral_uniformSphereMeasure_rpow_div_le_of_finrank` and
   `MeasureTheory.exists_integral_uniformSphereMeasure_rpow_div_le`), complemented by logarithmic
   boundary divergence at the critical exponent `p = q = 0`
   (`MeasureTheory.tendsto_integral_uniformSphereMeasure_inv_rpow_boundary_atTop` and
   `MeasureTheory.not_exists_integral_uniformSphereMeasure_inv_rpow_boundary_le`).

## Main declarations

* `MeasureTheory.integrable_uniformSphereMeasure_rpow_norm_sub_of_finrank`,
  `MeasureTheory.integrable_uniformSphereMeasure_rpow_norm_sub`,
  `MeasureTheory.integral_uniformSphereMeasure_rpow_norm_sub_of_finrank`,
  `MeasureTheory.integral_uniformSphereMeasure_rpow_norm_sub`.
* `MeasureTheory.integral_uniformSphereMeasure_rpow_norm_sub_zero`,
  `MeasureTheory.integral_uniformSphereMeasure_rpow_norm_sub_newtonian_of_finrank`,
  `MeasureTheory.integral_uniformSphereMeasure_rpow_norm_sub_newtonian`,
  `MeasureTheory.one_sub_norm_sq_mul_integral_uniformSphereMeasure_poisson_of_finrank`,
  `MeasureTheory.one_sub_norm_sq_mul_integral_uniformSphereMeasure_poisson`,
  `MeasureTheory.one_sub_norm_sq_mul_integral_uniformSphereMeasure_poisson_fin_three`.
* `MeasureTheory.exists_integral_uniformSphereMeasure_rpow_div_le_of_finrank`,
  `MeasureTheory.exists_integral_uniformSphereMeasure_rpow_div_le`,
  `MeasureTheory.exists_integral_uniformSphereMeasure_inv_rpow_le`,
  `MeasureTheory.exists_integral_uniformSphereMeasure_rpow_div_single_le`,
  `MeasureTheory.tendsto_integral_uniformSphereMeasure_inv_rpow_boundary_atTop`,
  `MeasureTheory.not_exists_integral_uniformSphereMeasure_inv_rpow_boundary_le`.

## References

* G. E. Andrews, R. Askey, and R. Roy, *Special Functions*, Encyclopedia of Mathematics and its
  Applications, Vol. 71, Cambridge University Press, 1999, Theorem 3.1.1.
* C. Liu and L. Peng, *Boundary regularity in the Dirichlet problem for the invariant
  Laplacians `Δ_γ` on the unit real ball*, Proc. Amer. Math. Soc. 132 (2004), 3259–3268,
  Lemma 2.1; *Generalized Helgason–Fourier transforms associated to variants of the
  Laplace–Beltrami operators on the unit ball in `ℝⁿ`*, Indiana Univ. Math. J. 58 (2009),
  no. 3, 1457–1491.
* M. Jevtić and M. Pavlović, *Harmonic Bergman functions on the unit ball in `ℝⁿ`*,
  Acta Math. Hungar. 85 (1999), no. 1–2, 81–96, Lemma 2.9.
* Congwen Liu, Heng Xu, *Lipschitz continuity of the solutions to the Dirichlet problems for the
  invariant Laplacians*, arXiv:2304.07760 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Finset MeasureTheory Metric ProbabilityTheory Set
open scoped RealInnerProductSpace Topology

namespace MeasureTheory

private lemma norm_sub_sphere_pos_of_mem_ball {E : Type*} [NormedAddCommGroup E]
    {x : E} (hx : x ∈ Metric.ball (0 : E) 1) (ζ : Metric.sphere (0 : E) 1) :
    0 < ‖x - (ζ : E)‖ := by
  rw [Metric.mem_ball, dist_zero_right] at hx
  have hζ : ‖(ζ : E)‖ = 1 := by simp
  have hle : 1 - ‖x‖ ≤ ‖x - (ζ : E)‖ := by
    calc 1 - ‖x‖ = ‖(ζ : E)‖ - ‖x‖ := by rw [hζ]
      _ ≤ ‖(ζ : E) - x‖ := norm_sub_norm_le _ _
      _ = ‖x - (ζ : E)‖ := norm_sub_rev _ _
  linarith

private lemma norm_sub_sphere_sq_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : E) (ζ : Metric.sphere (0 : E) 1) :
    ‖x - (ζ : E)‖ ^ 2 = 1 + ‖x‖ ^ 2 - 2 * ⟪x, (ζ : E)⟫ := by
  have hζ : ‖(ζ : E)‖ = 1 := by simp
  rw [norm_sub_sq_real, hζ, one_pow]
  ring

private lemma continuous_rpow_norm_sub_sphere {E : Type*} [NormedAddCommGroup E]
    (s : ℝ) {x : E} (hx : x ∈ Metric.ball (0 : E) 1) :
    Continuous (fun ζ : Metric.sphere (0 : E) 1 ↦ ‖x - (ζ : E)‖ ^ s) := by
  refine Continuous.rpow (by fun_prop) continuous_const fun ζ ↦ Or.inl ?_
  exact (norm_sub_sphere_pos_of_mem_ball hx ζ).ne'

/-- For any finite-dimensional real inner product space `E`, any `s : ℝ`, and any `x` in the open
unit ball, the Riesz kernel `ζ ↦ ‖x - ζ‖ ^ s` is integrable with respect to
`TauCeti.Probability.uniformSphereMeasure E`. -/
theorem integrable_uniformSphereMeasure_rpow_norm_sub_of_finrank {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (s : ℝ) {x : E} (hx : x ∈ Metric.ball (0 : E) 1) :
    Integrable (fun ζ : Metric.sphere (0 : E) 1 ↦ ‖x - (ζ : E)‖ ^ s)
      (TauCeti.Probability.uniformSphereMeasure E) :=
  (continuous_rpow_norm_sub_sphere s hx).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- Euclidean specialization of `integrable_uniformSphereMeasure_rpow_norm_sub_of_finrank`. -/
theorem integrable_uniformSphereMeasure_rpow_norm_sub {n : ℕ} (s : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) :
    Integrable (fun ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        ‖x - (ζ : EuclideanSpace ℝ (Fin n))‖ ^ s)
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) :=
  integrable_uniformSphereMeasure_rpow_norm_sub_of_finrank s hx

/-- **Coordinate-free spherical Riesz potential hypergeometric identity**: for any
finite-dimensional real inner product space `E` with `2 ≤ Module.finrank ℝ E`, any `lam : ℝ`, and
any `x ∈ Metric.ball 0 1`,
`∫ ζ : Metric.sphere (0 : E) 1, ‖x - (ζ : E)‖ ^ (-2 * lam) ∂uniformSphereMeasure E =`
`ordinaryHypergeometric lam (lam - Module.finrank ℝ E / 2 + 1) (Module.finrank ℝ E / 2) (‖x‖ ^ 2)`.
-/
theorem integral_uniformSphereMeasure_rpow_norm_sub_of_finrank {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (hd : 2 ≤ Module.finrank ℝ E) (lam : ℝ)
    {x : E} (hx : x ∈ Metric.ball (0 : E) 1) :
    ∫ ζ : Metric.sphere (0 : E) 1, ‖x - (ζ : E)‖ ^ (-2 * lam)
        ∂TauCeti.Probability.uniformSphereMeasure E =
      ordinaryHypergeometric lam (lam - (Module.finrank ℝ E : ℝ) / 2 + 1)
        ((Module.finrank ℝ E : ℝ) / 2) (‖x‖ ^ 2) := by
  set d : ℕ := Module.finrank ℝ E
  set b : ℝ := ((d : ℝ) - 1) / 2
  set r : ℝ := ‖x‖
  have hr0 : 0 ≤ r := norm_nonneg x
  have hr1 : r < 1 := by simpa [Metric.mem_ball, dist_zero_right, r] using hx
  have hb : 0 < b := by
    have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    dsimp only [b]; linarith
  have h1r : 0 < 1 + r := by linarith
  have hq_nonneg : 0 ≤ 4 * r / (1 + r) ^ 2 := by positivity
  have hq_lt : |4 * r / (1 + r) ^ 2| < 1 := by
    rw [Real.abs_four_mul_div_one_add_sq_lt_one_iff (by rw [abs_of_nonneg hr0]; exact hr1)]
    have h2 : 2 * √2 < 3 := by
      have hsq : (2 * √2) ^ 2 < 3 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; norm_num
      nlinarith [Real.sqrt_nonneg 2]
    linarith
  have hrewrite : (fun ζ : Metric.sphere (0 : E) 1 ↦ ‖x - (ζ : E)‖ ^ (-2 * lam)) =
      fun ζ : Metric.sphere (0 : E) 1 ↦ (1 + r ^ 2 - 2 * ⟪x, (ζ : E)⟫) ^ (-lam) := by
    ext ζ
    have hpos := norm_sub_sphere_pos_of_mem_ball hx ζ
    rw [← norm_sub_sphere_sq_eq x ζ, ← Real.rpow_natCast ‖x - (ζ : E)‖ 2,
      ← Real.rpow_mul hpos.le]
    congr 1
    push_cast
    ring
  rw [hrewrite]
  have hmeas_g : Measurable (fun u : ℝ ↦ (1 + r ^ 2 - 2 * u) ^ (-lam)) := by fun_prop
  have hmap1 : ∫ ζ : Metric.sphere (0 : E) 1, (1 + r ^ 2 - 2 * ⟪x, (ζ : E)⟫) ^ (-lam)
      ∂TauCeti.Probability.uniformSphereMeasure E =
      ∫ u : ℝ, (1 + r ^ 2 - 2 * u) ^ (-lam)
        ∂((TauCeti.Probability.uniformSphereMeasure E).map
          (fun ζ : Metric.sphere (0 : E) 1 ↦ ⟪x, (ζ : E)⟫)) :=
    (integral_map (by fun_prop) hmeas_g.aestronglyMeasurable).symm
  rw [hmap1, TauCeti.Probability.map_inner_uniformSphereMeasure hd x,
    integral_map (by fun_prop) hmeas_g.aestronglyMeasurable,
    TauCeti.Probability.integral_betaMeasure_eq_one_div_beta_smul hb hb, smul_eq_mul]
  have hcongr : ∫ t in Ioo (0 : ℝ) 1,
      (t ^ (b - 1) * (1 - t) ^ (b - 1)) • (1 + r ^ 2 - 2 * (r * (-1 + 2 * t))) ^ (-lam) =
      (1 + r) ^ (-2 * lam) * ∫ t in (0 : ℝ)..1,
        t ^ (b - 1) * (1 - t) ^ (b - 1) * (1 - (4 * r / (1 + r) ^ 2) * t) ^ (-lam) := by
    rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have hpos1 : 0 < (1 + r) ^ 2 := sq_pos_of_pos h1r
    have hpos2 : 0 < 1 - (4 * r / (1 + r) ^ 2) * t := by
      have hqt : (4 * r / (1 + r) ^ 2) * t < 1 := by
        have h1 : 4 * r / (1 + r) ^ 2 < 1 := (abs_lt.mp hq_lt).2
        calc (4 * r / (1 + r) ^ 2) * t ≤ (4 * r / (1 + r) ^ 2) * 1 := by gcongr; exact ht.2.le
          _ < 1 := by linarith
      linarith
    have hsplit : 1 + r ^ 2 - 2 * (r * (-1 + 2 * t)) =
        (1 + r) ^ 2 * (1 - (4 * r / (1 + r) ^ 2) * t) := by
      field_simp [hpos1.ne']
      ring
    simp only [smul_eq_mul]
    rw [hsplit, Real.mul_rpow hpos1.le hpos2.le, ← Real.rpow_natCast (1 + r) 2,
      ← Real.rpow_mul h1r.le]
    have hexp : ((2 : ℕ) : ℝ) * -lam = -2 * lam := by push_cast; ring
    rw [hexp]
    ring
  rw [hcongr]
  have heuler :=
    Real.ordinaryHypergeometric_eq_euler_integral lam hb (by linarith : b < 2 * b) hq_lt
  have hpref : 1 / beta b b = Real.Gamma (2 * b) / (Real.Gamma b * Real.Gamma b) := by
    simp only [ProbabilityTheory.beta, show b + b = 2 * b by ring]
    field_simp [(Real.Gamma_pos_of_pos hb).ne',
      (Real.Gamma_pos_of_pos (show 0 < 2 * b by linarith)).ne']
  have h2bb : 2 * b - b = b := by ring
  rw [h2bb] at heuler
  have hcalc : (1 / beta b b) * ((1 + r) ^ (-2 * lam) *
      ∫ t in (0 : ℝ)..1,
        t ^ (b - 1) * (1 - t) ^ (b - 1) * (1 - (4 * r / (1 + r) ^ 2) * t) ^ (-lam)) =
      (1 + r) ^ (-2 * lam) * ordinaryHypergeometric lam b (2 * b) (4 * r / (1 + r) ^ 2) := by
    rw [ordinaryHypergeometric_symm lam b (2 * b), heuler, hpref]
    ring
  rw [hcalc, Real.one_add_rpow_mul_ordinaryHypergeometric_quadratic_of_nonneg lam hb hr0 hr1]
  have hp1 : lam - b + 1 / 2 = lam - (d : ℝ) / 2 + 1 := by dsimp only [b]; ring
  have hp2 : b + 1 / 2 = (d : ℝ) / 2 := by dsimp only [b]; ring
  rw [hp1, hp2]

/-- **Spherical Riesz potential hypergeometric identity on `EuclideanSpace ℝ (Fin n)`**: for
`2 ≤ n`, `lam : ℝ`, and `x ∈ Metric.ball 0 1`,
`∫ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ‖x - ζ‖ ^ (-2 * lam) ∂uniformSphereMeasure =`
`ordinaryHypergeometric lam (lam - n / 2 + 1) (n / 2) (‖x‖ ^ 2)`. -/
theorem integral_uniformSphereMeasure_rpow_norm_sub {n : ℕ} (hn : 2 ≤ n) (lam : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ∫ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ‖x - (ζ : EuclideanSpace ℝ (Fin n))‖ ^ (-2 * lam)
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) =
      ordinaryHypergeometric lam (lam - (n : ℝ) / 2 + 1) ((n : ℝ) / 2) (‖x‖ ^ 2) := by
  have h := integral_uniformSphereMeasure_rpow_norm_sub_of_finrank
    (E := EuclideanSpace ℝ (Fin n)) (by simpa [finrank_euclideanSpace_fin] using hn) lam hx
  simpa [finrank_euclideanSpace_fin] using h

/-- Unit-mass witness (`λ = 0`): integrating `‖x - ζ‖ ^ 0 = 1` over the unit sphere against
`uniformSphereMeasure` gives `1`. -/
theorem integral_uniformSphereMeasure_rpow_norm_sub_zero {n : ℕ} (hn : 2 ≤ n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ∫ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ‖x - (ζ : EuclideanSpace ℝ (Fin n))‖ ^ (-2 * (0 : ℝ))
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) = 1 := by
  rw [integral_uniformSphereMeasure_rpow_norm_sub hn 0 hx]
  have hsum := hasSum_ordinaryHypergeometric (0 : ℝ) (0 - (n : ℝ) / 2 + 1) ((n : ℝ) / 2)
    (z := ‖x‖ ^ 2) (by
      rw [norm_pow, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x)]
      exact pow_lt_one₀ (norm_nonneg x) (by simpa [Metric.mem_ball, dist_zero_right] using hx)
        two_ne_zero)
  refine hsum.unique ?_
  have hsingle : HasSum (fun k : ℕ ↦ if k = 0 then (1 : ℝ) else 0) 1 := by
    simpa using hasSum_ite_eq (0 : ℕ) (1 : ℝ)
  refine hsingle.congr_fun fun k ↦ ?_
  cases k with
  | zero => simp [ordinaryHypergeometricCoefficient]
  | succ k => simp [ordinaryHypergeometricCoefficient]

/-- Newton's shell theorem (`λ = n / 2 - 1`): the interior Newtonian potential of the uniform unit
sphere is constant and equal to `1` throughout the open unit ball (`n ≥ 2`). -/
theorem integral_uniformSphereMeasure_rpow_norm_sub_newtonian {n : ℕ} (hn : 2 ≤ n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ∫ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ‖x - (ζ : EuclideanSpace ℝ (Fin n))‖ ^ (-2 * ((n : ℝ) / 2 - 1))
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) = 1 := by
  rw [integral_uniformSphereMeasure_rpow_norm_sub hn ((n : ℝ) / 2 - 1) hx]
  have harg : (n : ℝ) / 2 - 1 - (n : ℝ) / 2 + 1 = 0 := by ring
  rw [harg, ordinaryHypergeometric_symm]
  have hsum := hasSum_ordinaryHypergeometric (0 : ℝ) ((n : ℝ) / 2 - 1) ((n : ℝ) / 2)
    (z := ‖x‖ ^ 2) (by
      rw [norm_pow, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x)]
      exact pow_lt_one₀ (norm_nonneg x) (by simpa [Metric.mem_ball, dist_zero_right] using hx)
        two_ne_zero)
  refine hsum.unique ?_
  have hsingle : HasSum (fun k : ℕ ↦ if k = 0 then (1 : ℝ) else 0) 1 := by
    simpa using hasSum_ite_eq (0 : ℕ) (1 : ℝ)
  refine hsingle.congr_fun fun k ↦ ?_
  cases k with
  | zero => simp [ordinaryHypergeometricCoefficient]
  | succ k => simp [ordinaryHypergeometricCoefficient]

/-- **Euclidean Poisson kernel normalization** (`λ = n / 2`): for every `n ≥ 2` and every
`x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1`,
`(1 - ‖x‖ ^ 2) * ∫ ζ, ‖x - ζ‖ ^ (-(n : ℝ)) ∂uniformSphereMeasure = 1`. -/
theorem one_sub_norm_sq_mul_integral_uniformSphereMeasure_poisson {n : ℕ} (hn : 2 ≤ n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (1 - ‖x‖ ^ 2) *
        ∫ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          ‖x - (ζ : EuclideanSpace ℝ (Fin n))‖ ^ (-(n : ℝ))
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) = 1 := by
  have hexp : -(n : ℝ) = -2 * ((n : ℝ) / 2) := by ring
  rw [hexp, integral_uniformSphereMeasure_rpow_norm_sub hn ((n : ℝ) / 2) hx]
  have harg : (n : ℝ) / 2 - (n : ℝ) / 2 + 1 = 1 := by ring
  rw [harg]
  have hx2 : ‖x‖ ^ 2 < 1 :=
    pow_lt_one₀ (norm_nonneg x) (by simpa [Metric.mem_ball, dist_zero_right] using hx) two_ne_zero
  have hsum := hasSum_ordinaryHypergeometric ((n : ℝ) / 2) (1 : ℝ) ((n : ℝ) / 2) (z := ‖x‖ ^ 2)
    (by rw [norm_pow, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x)]; exact hx2)
  have hgeom : HasSum (fun k : ℕ ↦ (‖x‖ ^ 2) ^ k) ((1 - ‖x‖ ^ 2)⁻¹) :=
    hasSum_geometric_of_lt_one (sq_nonneg _) hx2
  have heq : ordinaryHypergeometric ((n : ℝ) / 2) (1 : ℝ) ((n : ℝ) / 2) (‖x‖ ^ 2) =
      (1 - ‖x‖ ^ 2)⁻¹ := by
    refine hsum.unique (hgeom.congr_fun fun k ↦ ?_)
    have hn_pos : (0 : ℝ) < (n : ℝ) / 2 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hpoch_ne : (ascPochhammer ℝ k).eval ((n : ℝ) / 2) ≠ 0 := by
      rw [Ne, ascPochhammer_eval_eq_zero_iff]
      rintro ⟨j, _, hj⟩
      linarith [Nat.cast_nonneg (α := ℝ) j]
    have hfac_ne : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    simp only [ordinaryHypergeometricCoefficient, ascPochhammer_eval_one]
    field_simp [hpoch_ne, hfac_ne]
  rw [heq, mul_inv_cancel₀ (by linarith)]

/-- Three-dimensional Euclidean Poisson normalization witness (`n = 3`, `λ = 3 / 2`) and
Newtonian shell witness (`n = 3`, `λ = 1 / 2`) in `ℝ³`. -/
theorem one_sub_norm_sq_mul_integral_uniformSphereMeasure_poisson_fin_three
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (1 - ‖x‖ ^ 2) *
        ∫ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          ‖x - (ζ : EuclideanSpace ℝ (Fin 3))‖ ^ (-(3 : ℝ))
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) = 1 ∧
      ∫ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ‖x - (ζ : EuclideanSpace ℝ (Fin 3))‖ ^ (-(1 : ℝ))
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) = 1 := by
  refine ⟨?_, ?_⟩
  · simpa using one_sub_norm_sq_mul_integral_uniformSphereMeasure_poisson (n := 3) (by omega) hx
  · have h := integral_uniformSphereMeasure_rpow_norm_sub_newtonian (n := 3) (by omega) hx
    rw [show -2 * (((3 : ℕ) : ℝ) / 2 - 1) = -(1 : ℝ) by norm_num] at h
    exact h

private lemma integral_Ioo_weighted_riesz_split {b p q r : ℝ} (hb : 0 < b) (hq : 0 ≤ q)
    (hqp : q < p) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∫ u in Ioo (0 : ℝ) 1,
        u ^ (b - 1) * (1 - u) ^ (b - 1) *
          (4 * u) ^ (q / 2) / ((1 - r) ^ 2 + 4 * r * u) ^ (b + p / 2) ≤
      (4 : ℝ) ^ (q / 2) *
        ((4 : ℝ) ^ (b + p / 2) * beta b b +
          (2 : ℝ) ^ (b + 1) * beta (b + q / 2) ((p - q) / 2)) / (1 - r) ^ (p - q) := by
  set α : ℝ := b + q / 2
  set β : ℝ := b + p / 2
  set δ : ℝ := (p - q) / 2
  have hα : 0 < α := by dsimp only [α]; linarith
  have hβ : 0 < β := by dsimp only [β]; linarith
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have hpq : 0 < p - q := sub_pos.mpr hqp
  have h1mr : 0 < 1 - r := sub_pos.mpr hr1
  have h1mr_le : (1 - r) ^ (p - q) ≤ 1 := Real.rpow_le_one h1mr.le (by linarith) hpq.le
  let f : ℝ → ℝ := fun u ↦
    u ^ (b - 1) * (1 - u) ^ (b - 1) * (4 * u) ^ (q / 2) / ((1 - r) ^ 2 + 4 * r * u) ^ β
  have hf_int : IntegrableOn f (Ioo (0 : ℝ) 1) := by
    have hbase := (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨hb, hb⟩).const_mul
      ((4 : ℝ) ^ (q / 2) / ((1 - r) ^ 2) ^ β)
    refine hbase.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hu0 : 0 < u := hu.1
    have h1mu : 0 < 1 - u := sub_pos.mpr hu.2
    have hden_ge : (1 - r) ^ 2 ≤ (1 - r) ^ 2 + 4 * r * u := by
      have : 0 ≤ 4 * r * u := by positivity
      linarith
    have hden_pos : 0 < (1 - r) ^ 2 + 4 * r * u := lt_of_lt_of_le (sq_pos_of_pos h1mr) hden_ge
    have hnum_le : (4 * u) ^ (q / 2) ≤ (4 : ℝ) ^ (q / 2) :=
      Real.rpow_le_rpow (by positivity) (by linarith [hu.2]) (by positivity)
    have hf_nn : 0 ≤ f u := by dsimp only [f]; positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hf_nn]
    dsimp only [f]
    calc u ^ (b - 1) * (1 - u) ^ (b - 1) * (4 * u) ^ (q / 2) /
          ((1 - r) ^ 2 + 4 * r * u) ^ β
        ≤ u ^ (b - 1) * (1 - u) ^ (b - 1) * (4 : ℝ) ^ (q / 2) /
            ((1 - r) ^ 2) ^ β := by gcongr
      _ = ((4 : ℝ) ^ (q / 2) / ((1 - r) ^ 2) ^ β) * (u ^ (b - 1) * (1 - u) ^ (b - 1)) := by ring
  by_cases hr_half : r ≤ 1 / 2
  · have hstep : ∫ u in Ioo (0 : ℝ) 1, f u ≤
        ((4 : ℝ) ^ (q / 2) * (4 : ℝ) ^ β) * beta b b := by
      rw [← TauCeti.integral_rpow_mul_one_sub_rpow hb hb,
        intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← integral_const_mul]
      refine setIntegral_mono_on hf_int
        ((TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨hb, hb⟩).const_mul _)
        measurableSet_Ioo fun u hu ↦ ?_
      have hu0 : 0 < u := hu.1
      have h1mu : 0 < 1 - u := sub_pos.mpr hu.2
      have hden_ge : (1 / 4 : ℝ) ≤ (1 - r) ^ 2 + 4 * r * u := by
        have h1 : (1 / 4 : ℝ) ≤ (1 - r) ^ 2 := by nlinarith
        have h2 : 0 ≤ 4 * r * u := by positivity
        linarith
      have hnum_le : (4 * u) ^ (q / 2) ≤ (4 : ℝ) ^ (q / 2) :=
        Real.rpow_le_rpow (by positivity) (by linarith [hu.2]) (by positivity)
      have hinv : ((1 - r) ^ 2 + 4 * r * u) ^ (-β) ≤ (4 : ℝ) ^ β := by
        have h1 : ((1 - r) ^ 2 + 4 * r * u) ^ β ≥ (1 / 4 : ℝ) ^ β :=
          Real.rpow_le_rpow (by norm_num) hden_ge hβ.le
        have h4 : ((1 / 4 : ℝ) ^ β)⁻¹ = (4 : ℝ) ^ β := by
          rw [one_div, Real.inv_rpow (by norm_num), inv_inv]
        rw [Real.rpow_neg (by linarith), ← h4]
        exact inv_anti₀ (by positivity) h1
      dsimp only [f]
      rw [div_eq_mul_inv, ← Real.rpow_neg (by linarith)]
      calc u ^ (b - 1) * (1 - u) ^ (b - 1) * (4 * u) ^ (q / 2) *
            ((1 - r) ^ 2 + 4 * r * u) ^ (-β)
          ≤ u ^ (b - 1) * (1 - u) ^ (b - 1) * (4 : ℝ) ^ (q / 2) * (4 : ℝ) ^ β := by gcongr
        _ = (4 : ℝ) ^ (q / 2) * (4 : ℝ) ^ β * (u ^ (b - 1) * (1 - u) ^ (b - 1)) := by ring
    have hbeta_pos : 0 < beta b b := beta_pos hb hb
    have hbeta2_pos : 0 < beta α δ := beta_pos hα hδ
    have hle1 : (4 : ℝ) ^ (q / 2) * (4 : ℝ) ^ β * beta b b ≤
        (4 : ℝ) ^ (q / 2) * ((4 : ℝ) ^ β * beta b b + (2 : ℝ) ^ (b + 1) * beta α δ) := by
      have hnonneg : 0 ≤ (4 : ℝ) ^ (q / 2) * ((2 : ℝ) ^ (b + 1) * beta α δ) := by positivity
      linarith
    have hdiv_ge : (4 : ℝ) ^ (q / 2) * ((4 : ℝ) ^ β * beta b b + (2 : ℝ) ^ (b + 1) * beta α δ) ≤
        (4 : ℝ) ^ (q / 2) * ((4 : ℝ) ^ β * beta b b + (2 : ℝ) ^ (b + 1) * beta α δ) /
          (1 - r) ^ (p - q) :=
      le_div_iff₀ (Real.rpow_pos_of_pos h1mr _) |>.mpr
        (mul_le_of_le_one_right (by positivity) h1mr_le)
    exact hstep.trans (hle1.trans hdiv_ge)
  · push Not at hr_half
    have hsplit_set : Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) (1 / 2) ∪ Ico (1 / 2 : ℝ) 1 := by
      ext u; simp only [Set.mem_Ioo, Set.mem_union, Set.mem_Ico]
      constructor
      · intro ⟨h0, h1⟩
        by_cases h : u < 1 / 2
        · exact Or.inl ⟨h0, h⟩
        · exact Or.inr ⟨not_lt.mp h, h1⟩
      · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩) <;> constructor <;> linarith
    have hdisj : Disjoint (Ioo (0 : ℝ) (1 / 2)) (Ico (1 / 2 : ℝ) 1) := by
      rw [Set.disjoint_left]
      intro u hu1 hu2; linarith [hu1.2, hu2.1]
    have hsub1 : Ioo (0 : ℝ) (1 / 2) ⊆ Ioo (0 : ℝ) 1 := fun u hu ↦ ⟨hu.1, by linarith [hu.2]⟩
    have hsub2 : Ico (1 / 2 : ℝ) 1 ⊆ Ioo (0 : ℝ) 1 := fun u hu ↦ ⟨by linarith [hu.1], hu.2⟩
    have hsplit_int : ∫ u in Ioo (0 : ℝ) 1, f u =
        (∫ u in Ioo (0 : ℝ) (1 / 2), f u) + ∫ u in Ico (1 / 2 : ℝ) 1, f u := by
      rw [hsplit_set, setIntegral_union hdisj measurableSet_Ico
        (hf_int.mono_set hsub1) (hf_int.mono_set hsub2)]
    rw [hsplit_int]
    have hpart1 : ∫ u in Ioo (0 : ℝ) (1 / 2), f u ≤
        (4 : ℝ) ^ (q / 2) * (2 : ℝ) ^ (b + 1) * beta α δ / (1 - r) ^ (p - q) := by
      have hc1 : (1 - r) ^ 2 > 0 := sq_pos_of_pos h1mr
      have hscale : 0 < 2 / (1 - r) ^ 2 := by positivity
      let g : ℝ → ℝ := fun u ↦
        (4 : ℝ) ^ (q / 2) * (2 : ℝ) ^ (b + 1) *
          (u ^ (α - 1) / ((1 - r) ^ 2 + 2 * u) ^ β)
      have hg_int : IntegrableOn g (Ioi (0 : ℝ)) := by
        have hbeta_int := TauCeti.integrableOn_rpow_mul_one_add_rpow hα hδ
        have hcomp : IntegrableOn (fun u : ℝ ↦
            ((2 / (1 - r) ^ 2) * u) ^ (α - 1) * (1 + (2 / (1 - r) ^ 2) * u) ^ (-(α + δ)))
            (Ioi (0 : ℝ)) := by
          rw [MeasureTheory.integrableOn_Ioi_comp_mul_left_iff
            (fun y : ℝ ↦ y ^ (α - 1) * (1 + y) ^ (-(α + δ))) 0 hscale, mul_zero]
          exact hbeta_int
        refine MeasureTheory.IntegrableOn.congr_fun (hcomp.const_mul
          ((4 : ℝ) ^ (q / 2) * (2 : ℝ) ^ (b + 1) *
            ((2 / (1 - r) ^ 2) ^ (-(α - 1)) * ((1 - r) ^ 2) ^ (-β))))
          (fun u hu ↦ ?_) measurableSet_Ioi
        have hu0 : 0 < u := hu
        have hαδ : α + δ = β := by dsimp only [α, β, δ]; ring
        have hden_eq : (1 - r) ^ 2 + 2 * u = (1 - r) ^ 2 * (1 + (2 / (1 - r) ^ 2) * u) := by
          field_simp [hc1.ne']
        have hpos_rhs : 0 < 1 + (2 / (1 - r) ^ 2) * u := by positivity
        dsimp only [g]
        rw [show u ^ (α - 1) / ((1 - r) ^ 2 + 2 * u) ^ β =
              u ^ (α - 1) * ((1 - r) ^ 2 + 2 * u) ^ (-β) by
            rw [div_eq_mul_inv, Real.rpow_neg (by positivity)],
          hden_eq, Real.mul_rpow hc1.le hpos_rhs.le, Real.mul_rpow hscale.le hu0.le, ← hαδ]
        have hcancel : (2 / (1 - r) ^ 2) ^ (-(α - 1)) * (2 / (1 - r) ^ 2) ^ (α - 1) = 1 := by
          rw [← Real.rpow_add hscale, neg_add_cancel, Real.rpow_zero]
        calc (4 : ℝ) ^ (q / 2) * (2 : ℝ) ^ (b + 1) *
              ((2 / (1 - r) ^ 2) ^ (-(α - 1)) * ((1 - r) ^ 2) ^ (-(α + δ))) *
              ((2 / (1 - r) ^ 2) ^ (α - 1) * u ^ (α - 1) *
                (1 + (2 / (1 - r) ^ 2) * u) ^ (-(α + δ)))
            = (4 : ℝ) ^ (q / 2) * (2 : ℝ) ^ (b + 1) *
                ((2 / (1 - r) ^ 2) ^ (-(α - 1)) * (2 / (1 - r) ^ 2) ^ (α - 1)) *
                (u ^ (α - 1) * (((1 - r) ^ 2) ^ (-(α + δ)) *
                  (1 + (2 / (1 - r) ^ 2) * u) ^ (-(α + δ)))) := by ring
          _ = (4 : ℝ) ^ (q / 2) * (2 : ℝ) ^ (b + 1) *
                (u ^ (α - 1) * (((1 - r) ^ 2) ^ (-(α + δ)) *
                  (1 + (2 / (1 - r) ^ 2) * u) ^ (-(α + δ)))) := by rw [hcancel, mul_one]
      have hg_eval : ∫ u in Ioi (0 : ℝ), g u =
          (4 : ℝ) ^ (q / 2) * (2 : ℝ) ^ (b + 1) *
            ((2 : ℝ) ^ (-α) * beta α δ / (1 - r) ^ (p - q)) := by
        have hαδ : α + δ = β := by dsimp only [α, β, δ]; ring
        have hfun : ∀ u ∈ Ioi (0 : ℝ), g u =
            ((4 : ℝ) ^ (q / 2) * (2 : ℝ) ^ (b + 1) *
              ((2 / (1 - r) ^ 2) ^ (-(α - 1)) * ((1 - r) ^ 2) ^ (-β))) *
              (((2 / (1 - r) ^ 2) * u) ^ (α - 1) *
                (1 + (2 / (1 - r) ^ 2) * u) ^ (-(α + δ))) := by
          intro u hu
          have hu0 : 0 < u := hu
          have hden_eq : (1 - r) ^ 2 + 2 * u = (1 - r) ^ 2 * (1 + (2 / (1 - r) ^ 2) * u) := by
            field_simp [hc1.ne']
          have hpos_rhs : 0 < 1 + (2 / (1 - r) ^ 2) * u := by positivity
          dsimp only [g]
          rw [show u ^ (α - 1) / ((1 - r) ^ 2 + 2 * u) ^ β =
                u ^ (α - 1) * ((1 - r) ^ 2 + 2 * u) ^ (-β) by
              rw [div_eq_mul_inv, Real.rpow_neg (by positivity)],
            hden_eq, Real.mul_rpow hc1.le hpos_rhs.le, Real.mul_rpow hscale.le hu0.le, ← hαδ]
          have hcancel : (2 / (1 - r) ^ 2) ^ (-(α - 1)) * (2 / (1 - r) ^ 2) ^ (α - 1) = 1 := by
            rw [← Real.rpow_add hscale, neg_add_cancel, Real.rpow_zero]
          calc (4 : ℝ) ^ (q / 2) * (2 : ℝ) ^ (b + 1) *
                (u ^ (α - 1) * (((1 - r) ^ 2) ^ (-(α + δ)) *
                  (1 + (2 / (1 - r) ^ 2) * u) ^ (-(α + δ))))
              = (4 : ℝ) ^ (q / 2) * (2 : ℝ) ^ (b + 1) *
                  ((2 / (1 - r) ^ 2) ^ (-(α - 1)) * (2 / (1 - r) ^ 2) ^ (α - 1)) *
                  (u ^ (α - 1) * (((1 - r) ^ 2) ^ (-(α + δ)) *
                    (1 + (2 / (1 - r) ^ 2) * u) ^ (-(α + δ)))) := by rw [hcancel, mul_one]
            _ = _ := by ring
        rw [setIntegral_congr_fun measurableSet_Ioi hfun, integral_const_mul,
          MeasureTheory.integral_comp_mul_left_Ioi
            (fun y : ℝ ↦ y ^ (α - 1) * (1 + y) ^ (-(α + δ))) 0 hscale,
          mul_zero, smul_eq_mul, TauCeti.integral_rpow_mul_one_add_rpow hα hδ]
        have hpow_comb : (2 / (1 - r) ^ 2) ^ (-(α - 1)) * ((1 - r) ^ 2) ^ (-β) *
            (2 / (1 - r) ^ 2)⁻¹ = (2 : ℝ) ^ (-α) / (1 - r) ^ (p - q) := by
          have h2inv : (2 / (1 - r) ^ 2)⁻¹ = (2 / (1 - r) ^ 2) ^ (-1 : ℝ) := by
            rw [Real.rpow_neg_one]
          rw [h2inv, mul_right_comm ((2 / (1 - r) ^ 2) ^ (-(α - 1))),
            ← Real.rpow_add hscale, show -(α - 1) + -1 = -α by ring,
            Real.div_rpow (by norm_num) hc1.le, ← Real.rpow_natCast (1 - r) 2,
            ← Real.rpow_mul h1mr.le, ← Real.rpow_mul h1mr.le, div_eq_mul_inv,
            ← Real.rpow_neg h1mr.le]
          have hexp : -(((2 : ℕ) : ℝ) * -α) + ((2 : ℕ) : ℝ) * -β = -(p - q) := by
            dsimp only [α, β]; push_cast; ring
          rw [mul_assoc, ← Real.rpow_add h1mr, hexp, Real.rpow_neg h1mr.le, div_eq_mul_inv]
        calc (4 : ℝ) ^ (q / 2) * (2 : ℝ) ^ (b + 1) *
              ((2 / (1 - r) ^ 2) ^ (-(α - 1)) * ((1 - r) ^ 2) ^ (-β)) *
              ((2 / (1 - r) ^ 2)⁻¹ * beta α δ)
            = (4 : ℝ) ^ (q / 2) * (2 : ℝ) ^ (b + 1) *
                (((2 / (1 - r) ^ 2) ^ (-(α - 1)) * ((1 - r) ^ 2) ^ (-β) *
                  (2 / (1 - r) ^ 2)⁻¹) * beta α δ) := by ring
          _ = (4 : ℝ) ^ (q / 2) * (2 : ℝ) ^ (b + 1) *
                ((2 : ℝ) ^ (-α) * beta α δ / (1 - r) ^ (p - q)) := by
              rw [hpow_comb]; ring
      have hdom1 : ∫ u in Ioo (0 : ℝ) (1 / 2), f u ≤ ∫ u in Ioo (0 : ℝ) (1 / 2), g u := by
        refine setIntegral_mono_on (hf_int.mono_set hsub1)
          (hg_int.mono_set fun u hu ↦ hu.1) measurableSet_Ioo fun u hu ↦ ?_
        have hu0 : 0 < u := hu.1
        have h1mu : 0 < 1 - u := by linarith [hu.2]
        have h1mu_ge : (1 / 2 : ℝ) ≤ 1 - u := by linarith [hu.2]
        have h1mu_le1 : 1 - u ≤ 1 := by linarith [hu.1]
        have h1mu_pow : (1 - u) ^ (b - 1) ≤ (2 : ℝ) ^ (b + 1) := by
          by_cases hb1 : 1 ≤ b
          · calc (1 - u) ^ (b - 1) ≤ (1 : ℝ) ^ (b - 1) :=
                  Real.rpow_le_rpow (by linarith) h1mu_le1 (by linarith)
              _ = 1 := Real.one_rpow _
              _ ≤ (2 : ℝ) ^ (b + 1) := Real.one_le_rpow (by norm_num) (by linarith)
          · push Not at hb1
            have hneg : 0 ≤ 1 - b := by linarith
            have hinv : (1 - u) ^ (b - 1) ≤ (2 : ℝ) ^ (1 - b) := by
              have h1 : (1 - u) ^ (1 - b) ≥ (1 / 2 : ℝ) ^ (1 - b) :=
                Real.rpow_le_rpow (by norm_num) h1mu_ge hneg
              rw [show b - 1 = -(1 - b) by ring, Real.rpow_neg (by linarith)]
              have h2 : ((1 / 2 : ℝ) ^ (1 - b))⁻¹ = (2 : ℝ) ^ (1 - b) := by
                rw [one_div, Real.inv_rpow (by norm_num), inv_inv]
              rw [← h2]
              exact inv_anti₀ (by positivity) h1
            exact hinv.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
        have hden_ge : (1 - r) ^ 2 + 2 * u ≤ (1 - r) ^ 2 + 4 * r * u := by
          have : 2 * u ≤ 4 * r * u := by nlinarith [hu.1]
          linarith
        have h4u : (4 * u) ^ (q / 2) = (4 : ℝ) ^ (q / 2) * u ^ (q / 2) :=
          Real.mul_rpow (by norm_num) hu.1.le
        have hupow : u ^ (b - 1) * u ^ (q / 2) = u ^ (α - 1) := by
          rw [← Real.rpow_add hu.1]
          congr 1; dsimp only [α]; ring
        dsimp only [f, g]
        rw [h4u]
        calc u ^ (b - 1) * (1 - u) ^ (b - 1) * ((4 : ℝ) ^ (q / 2) * u ^ (q / 2)) /
              ((1 - r) ^ 2 + 4 * r * u) ^ β
            = (4 : ℝ) ^ (q / 2) * (1 - u) ^ (b - 1) * (u ^ (b - 1) * u ^ (q / 2)) /
                ((1 - r) ^ 2 + 4 * r * u) ^ β := by ring
          _ = (4 : ℝ) ^ (q / 2) * (1 - u) ^ (b - 1) * u ^ (α - 1) /
                ((1 - r) ^ 2 + 4 * r * u) ^ β := by rw [hupow]
          _ ≤ (4 : ℝ) ^ (q / 2) * (2 : ℝ) ^ (b + 1) * u ^ (α - 1) /
                ((1 - r) ^ 2 + 2 * u) ^ β := by gcongr
          _ = (4 : ℝ) ^ (q / 2) * (2 : ℝ) ^ (b + 1) *
                (u ^ (α - 1) / ((1 - r) ^ 2 + 2 * u) ^ β) := by ring
      have hmono : ∫ u in Ioo (0 : ℝ) (1 / 2), g u ≤ ∫ u in Ioi (0 : ℝ), g u :=
        setIntegral_mono_set hg_int
          (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
              have hu0 : 0 < u := hu
              dsimp only [g]; positivity)
          (Filter.Eventually.of_forall fun u hu ↦ hu.1)
      have h2neg : (2 : ℝ) ^ (-α) ≤ 1 := by
        rw [Real.rpow_neg (by norm_num)]
        exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by norm_num) hα.le)
      have hbeta_nn : 0 ≤ beta α δ := (beta_pos hα hδ).le
      calc ∫ u in Ioo (0 : ℝ) (1 / 2), f u
          ≤ ∫ u in Ioi (0 : ℝ), g u := hdom1.trans hmono
        _ = (4 : ℝ) ^ (q / 2) * (2 : ℝ) ^ (b + 1) *
              ((2 : ℝ) ^ (-α) * beta α δ / (1 - r) ^ (p - q)) := hg_eval
        _ ≤ (4 : ℝ) ^ (q / 2) * (2 : ℝ) ^ (b + 1) *
              (1 * beta α δ / (1 - r) ^ (p - q)) := by gcongr
        _ = (4 : ℝ) ^ (q / 2) * (2 : ℝ) ^ (b + 1) * beta α δ / (1 - r) ^ (p - q) := by ring
    have hpart2 : ∫ u in Ico (1 / 2 : ℝ) 1, f u ≤
        (4 : ℝ) ^ (q / 2) * (4 : ℝ) ^ β * beta b b / (1 - r) ^ (p - q) := by
      have hle_dom : ∫ u in Ico (1 / 2 : ℝ) 1, f u ≤
          ∫ u in Ioo (0 : ℝ) 1,
            ((4 : ℝ) ^ (q / 2) * (4 : ℝ) ^ β) * (u ^ (b - 1) * (1 - u) ^ (b - 1)) := by
        have hdom_int : IntegrableOn
            (fun u : ℝ ↦ ((4 : ℝ) ^ (q / 2) * (4 : ℝ) ^ β) * (u ^ (b - 1) * (1 - u) ^ (b - 1)))
            (Ioo (0 : ℝ) 1) :=
          (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨hb, hb⟩).const_mul _
        refine (setIntegral_mono_on (hf_int.mono_set hsub2) (hdom_int.mono_set hsub2)
          measurableSet_Ico fun u hu ↦ ?_).trans
          (setIntegral_mono_set hdom_int
            (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
                have hu0 : 0 < u := hu.1
                have h1mu : 0 < 1 - u := sub_pos.mpr hu.2
                positivity)
            (Filter.Eventually.of_forall hsub2))
        have hu0 : 0 < u := by linarith [hu.1]
        have h1mu : 0 < 1 - u := sub_pos.mpr hu.2
        have hden_ge : (1 / 4 : ℝ) ≤ (1 - r) ^ 2 + 4 * r * u := by
          have h1 : 1 ≤ 4 * r * u := by nlinarith [hu.1]
          have h2 : 0 ≤ (1 - r) ^ 2 := sq_nonneg _
          linarith
        have hnum_le : (4 * u) ^ (q / 2) ≤ (4 : ℝ) ^ (q / 2) :=
          Real.rpow_le_rpow (by positivity) (by linarith [hu.2]) (by positivity)
        have hinv : ((1 - r) ^ 2 + 4 * r * u) ^ (-β) ≤ (4 : ℝ) ^ β := by
          have h1 : (1 / 4 : ℝ) ^ β ≤ ((1 - r) ^ 2 + 4 * r * u) ^ β :=
            Real.rpow_le_rpow (by norm_num) hden_ge hβ.le
          have h4 : ((1 / 4 : ℝ) ^ β)⁻¹ = (4 : ℝ) ^ β := by
            rw [one_div, Real.inv_rpow (by norm_num), inv_inv]
          rw [Real.rpow_neg (by linarith), ← h4]
          exact inv_anti₀ (by positivity) h1
        dsimp only [f]
        rw [div_eq_mul_inv, ← Real.rpow_neg (by linarith)]
        calc u ^ (b - 1) * (1 - u) ^ (b - 1) * (4 * u) ^ (q / 2) *
              ((1 - r) ^ 2 + 4 * r * u) ^ (-β)
            ≤ u ^ (b - 1) * (1 - u) ^ (b - 1) * (4 : ℝ) ^ (q / 2) * (4 : ℝ) ^ β := by gcongr
          _ = (4 : ℝ) ^ (q / 2) * (4 : ℝ) ^ β * (u ^ (b - 1) * (1 - u) ^ (b - 1)) := by ring
      have heval : ∫ u in Ioo (0 : ℝ) 1,
          ((4 : ℝ) ^ (q / 2) * (4 : ℝ) ^ β) * (u ^ (b - 1) * (1 - u) ^ (b - 1)) =
          (4 : ℝ) ^ (q / 2) * (4 : ℝ) ^ β * beta b b := by
        rw [integral_const_mul, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le zero_le_one,
          TauCeti.integral_rpow_mul_one_sub_rpow hb hb]
      rw [heval] at hle_dom
      have hbeta_pos : 0 < beta b b := beta_pos hb hb
      exact hle_dom.trans (le_div_iff₀ (Real.rpow_pos_of_pos h1mr _) |>.mpr
        (mul_le_of_le_one_right (by positivity) h1mr_le))
    calc (∫ u in Ioo (0 : ℝ) (1 / 2), f u) + ∫ u in Ico (1 / 2 : ℝ) 1, f u
        ≤ (4 : ℝ) ^ (q / 2) * (2 : ℝ) ^ (b + 1) * beta α δ / (1 - r) ^ (p - q) +
            (4 : ℝ) ^ (q / 2) * (4 : ℝ) ^ β * beta b b / (1 - r) ^ (p - q) :=
          add_le_add hpart1 hpart2
      _ = (4 : ℝ) ^ (q / 2) *
            ((4 : ℝ) ^ β * beta b b + (2 : ℝ) ^ (b + 1) * beta α δ) / (1 - r) ^ (p - q) := by
          ring

/-- **Coordinate-free uniform radial weighted Riesz potential bound**: for any finite-dimensional
real inner product space `E` with `d = Module.finrank ℝ E ≥ 2` and real exponents `0 ≤ q < p`,
there exists a positive constant `C > 0` such that for every unit vector `v : Metric.sphere 0 1`
and every radius `r ∈ Set.Ico (0 : ℝ) 1`,
`∫ ζ, ‖ζ - v‖ ^ q / ‖ζ - r • v‖ ^ (d - 1 + p) ∂uniformSphereMeasure E ≤ C / (1 - r) ^ (p - q)`. -/
theorem exists_integral_uniformSphereMeasure_rpow_div_le_of_finrank {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (hd : 2 ≤ Module.finrank ℝ E) {p q : ℝ}
    (hq : 0 ≤ q) (hqp : q < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (v : Metric.sphere (0 : E) 1) (r : ℝ), r ∈ Ico (0 : ℝ) 1 →
      ∫ ζ : Metric.sphere (0 : E) 1,
          ‖(ζ : E) - (v : E)‖ ^ q / ‖(ζ : E) - r • (v : E)‖ ^ ((Module.finrank ℝ E : ℝ) - 1 + p)
          ∂TauCeti.Probability.uniformSphereMeasure E ≤ C / (1 - r) ^ (p - q) := by
  set d : ℕ := Module.finrank ℝ E
  set b : ℝ := ((d : ℝ) - 1) / 2
  have hb : 0 < b := by
    have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    dsimp only [b]; linarith
  let C : ℝ := (1 / beta b b) * ((4 : ℝ) ^ (q / 2) *
    ((4 : ℝ) ^ (b + p / 2) * beta b b +
      (2 : ℝ) ^ (b + 1) * beta (b + q / 2) ((p - q) / 2)))
  have hC_pos : 0 < C := by
    have hbb : 0 < beta b b := beta_pos hb hb
    have hba : 0 < beta (b + q / 2) ((p - q) / 2) := beta_pos (by linarith) (by linarith)
    dsimp only [C]; positivity
  refine ⟨C, hC_pos, fun v r hr ↦ ?_⟩
  have hv : ‖(v : E)‖ = 1 := by simp
  have h1mr : 0 < 1 - r := sub_pos.mpr hr.2
  have hrewrite : (fun ζ : Metric.sphere (0 : E) 1 ↦
        ‖(ζ : E) - (v : E)‖ ^ q / ‖(ζ : E) - r • (v : E)‖ ^ ((d : ℝ) - 1 + p)) =
      fun ζ : Metric.sphere (0 : E) 1 ↦
        (2 - 2 * ⟪(v : E), (ζ : E)⟫) ^ (q / 2) /
          (1 + r ^ 2 - 2 * r * ⟪(v : E), (ζ : E)⟫) ^ (b + p / 2) := by
    ext ζ
    have hζ : ‖(ζ : E)‖ = 1 := by simp
    have hsq1 : ‖(ζ : E) - (v : E)‖ ^ 2 = 2 - 2 * ⟪(v : E), (ζ : E)⟫ := by
      rw [norm_sub_sq_real, hζ, hv, real_inner_comm]; ring
    have hsq2 : ‖(ζ : E) - r • (v : E)‖ ^ 2 = 1 + r ^ 2 - 2 * r * ⟪(v : E), (ζ : E)⟫ := by
      rw [norm_sub_sq_real, hζ, norm_smul, hv, Real.norm_eq_abs, abs_of_nonneg hr.1,
        inner_smul_right, real_inner_comm]
      ring
    have hnum : ‖(ζ : E) - (v : E)‖ ^ q = (2 - 2 * ⟪(v : E), (ζ : E)⟫) ^ (q / 2) := by
      rw [← hsq1, ← Real.rpow_natCast ‖(ζ : E) - (v : E)‖ 2, ← Real.rpow_mul (norm_nonneg _)]
      congr 1; push_cast; ring
    have hden : ‖(ζ : E) - r • (v : E)‖ ^ ((d : ℝ) - 1 + p) =
        (1 + r ^ 2 - 2 * r * ⟪(v : E), (ζ : E)⟫) ^ (b + p / 2) := by
      rw [← hsq2, ← Real.rpow_natCast ‖(ζ : E) - r • (v : E)‖ 2, ← Real.rpow_mul (norm_nonneg _)]
      congr 1; dsimp only [b]; push_cast; ring
    rw [hnum, hden]
  rw [hrewrite]
  let g : ℝ → ℝ := fun s ↦ (2 - 2 * s) ^ (q / 2) / (1 + r ^ 2 - 2 * r * s) ^ (b + p / 2)
  have hmeas_g : Measurable g := by dsimp only [g]; fun_prop
  have hmap1 : ∫ ζ : Metric.sphere (0 : E) 1, g ⟪(v : E), (ζ : E)⟫
      ∂TauCeti.Probability.uniformSphereMeasure E =
      ∫ s : ℝ, g s ∂((TauCeti.Probability.uniformSphereMeasure E).map
        (fun ζ : Metric.sphere (0 : E) 1 ↦ ⟪(v : E), (ζ : E)⟫)) :=
    (integral_map (by fun_prop) hmeas_g.aestronglyMeasurable).symm
  change ∫ ζ : Metric.sphere (0 : E) 1, g ⟪(v : E), (ζ : E)⟫
      ∂TauCeti.Probability.uniformSphereMeasure E ≤ C / (1 - r) ^ (p - q)
  rw [hmap1, TauCeti.Probability.map_inner_uniformSphereMeasure hd (v : E), hv]
  simp only [one_mul]
  rw [integral_map (by fun_prop) hmeas_g.aestronglyMeasurable,
    ← TauCeti.Probability.betaMeasure_map_one_sub b b,
    integral_map (by fun_prop) (Measurable.aestronglyMeasurable (by dsimp only [g]; fun_prop)),
    TauCeti.Probability.integral_betaMeasure_eq_one_div_beta_smul hb hb, smul_eq_mul]
  have hcongr : ∫ u in Ioo (0 : ℝ) 1,
      (u ^ (b - 1) * (1 - u) ^ (b - 1)) • g (-1 + 2 * (1 - u)) =
      ∫ u in Ioo (0 : ℝ) 1,
        u ^ (b - 1) * (1 - u) ^ (b - 1) *
          (4 * u) ^ (q / 2) / ((1 - r) ^ 2 + 4 * r * u) ^ (b + p / 2) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
    dsimp only [g]
    have h1 : 2 - 2 * (-1 + 2 * (1 - u)) = 4 * u := by ring
    have h2 : 1 + r ^ 2 - 2 * r * (-1 + 2 * (1 - u)) = (1 - r) ^ 2 + 4 * r * u := by ring
    rw [h1, h2, smul_eq_mul, mul_div_assoc]
  rw [hcongr]
  have hbb_pos : 0 < beta b b := beta_pos hb hb
  calc (1 / beta b b) * ∫ u in Ioo (0 : ℝ) 1,
        u ^ (b - 1) * (1 - u) ^ (b - 1) *
          (4 * u) ^ (q / 2) / ((1 - r) ^ 2 + 4 * r * u) ^ (b + p / 2)
      ≤ (1 / beta b b) *
          ((4 : ℝ) ^ (q / 2) *
            ((4 : ℝ) ^ (b + p / 2) * beta b b +
              (2 : ℝ) ^ (b + 1) * beta (b + q / 2) ((p - q) / 2)) / (1 - r) ^ (p - q)) := by
        gcongr
        exact integral_Ioo_weighted_riesz_split hb hq hqp hr.1 hr.2
    _ = C / (1 - r) ^ (p - q) := by dsimp only [C]; ring

/-- **Uniform radial weighted Riesz potential bound on `EuclideanSpace ℝ (Fin n)`**: for `2 ≤ n`
and `0 ≤ q < p`, there exists `C > 0` such that for every `v : Metric.sphere 0 1` and
`r ∈ Set.Ico 0 1`,
`∫ ζ, ‖ζ - v‖ ^ q / ‖ζ - r • v‖ ^ (n - 1 + p) ∂uniformSphereMeasure ≤ C / (1 - r) ^ (p - q)`. -/
theorem exists_integral_uniformSphereMeasure_rpow_div_le {n : ℕ} (hn : 2 ≤ n) {p q : ℝ}
    (hq : 0 ≤ q) (hqp : q < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (r : ℝ),
      r ∈ Ico (0 : ℝ) 1 →
      ∫ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          ‖(ζ : EuclideanSpace ℝ (Fin n)) - (v : EuclideanSpace ℝ (Fin n))‖ ^ q /
            ‖(ζ : EuclideanSpace ℝ (Fin n)) - r • (v : EuclideanSpace ℝ (Fin n))‖ ^
              ((n : ℝ) - 1 + p)
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) ≤
        C / (1 - r) ^ (p - q) := by
  have h := exists_integral_uniformSphereMeasure_rpow_div_le_of_finrank
    (E := EuclideanSpace ℝ (Fin n)) (by simpa [finrank_euclideanSpace_fin] using hn) hq hqp
  simpa [finrank_euclideanSpace_fin] using h

/-- Unweighted special case (`q = 0`) of `exists_integral_uniformSphereMeasure_rpow_div_le`: for
`2 ≤ n` and `0 < p`, there exists `C > 0` such that uniformly for `v ∈ Metric.sphere 0 1` and
`r ∈ Set.Ico 0 1`,
`∫ ζ, (‖ζ - r • v‖ ^ (n - 1 + p))⁻¹ ∂uniformSphereMeasure ≤ C / (1 - r) ^ p`. -/
theorem exists_integral_uniformSphereMeasure_inv_rpow_le {n : ℕ} (hn : 2 ≤ n) {p : ℝ}
    (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (r : ℝ),
      r ∈ Ico (0 : ℝ) 1 →
      ∫ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          (‖(ζ : EuclideanSpace ℝ (Fin n)) - r • (v : EuclideanSpace ℝ (Fin n))‖ ^
            ((n : ℝ) - 1 + p))⁻¹
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) ≤
        C / (1 - r) ^ p := by
  obtain ⟨C, hC, hbound⟩ := exists_integral_uniformSphereMeasure_rpow_div_le hn le_rfl hp
  refine ⟨C, hC, fun v r hr ↦ ?_⟩
  simpa only [Real.rpow_zero, one_div, sub_zero] using hbound v r hr

/-- North-pole specialization (`v = EuclideanSpace.single 0 1`) of
`exists_integral_uniformSphereMeasure_rpow_div_le`. -/
theorem exists_integral_uniformSphereMeasure_rpow_div_single_le {n : ℕ} (hn : 2 ≤ n) {p q : ℝ}
    (hq : 0 ≤ q) (hqp : q < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, r ∈ Ico (0 : ℝ) 1 →
      ∫ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          ‖(ζ : EuclideanSpace ℝ (Fin n)) -
              EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℝ)‖ ^ q /
            ‖(ζ : EuclideanSpace ℝ (Fin n)) -
              r • EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℝ)‖ ^ ((n : ℝ) - 1 + p)
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) ≤
        C / (1 - r) ^ (p - q) := by
  obtain ⟨C, hC, hbound⟩ := exists_integral_uniformSphereMeasure_rpow_div_le hn hq hqp
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℝ)
  have he₀ : e₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    simp [e₀]
  exact ⟨C, hC, fun r hr ↦ hbound ⟨e₀, he₀⟩ r hr⟩

/-- **Logarithmic boundary divergence at the critical exponent `p = q = 0`**: for `2 ≤ n` and any
unit vector `v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1`, the critical spherical Riesz
integral `∫ ζ, (‖ζ - r • v‖ ^ (n - 1))⁻¹ ∂uniformSphereMeasure` diverges to `+∞` as `r → 1⁻`
(bounded below by a multiple of `Real.log (1 / (1 - r))`). -/
theorem tendsto_integral_uniformSphereMeasure_inv_rpow_boundary_atTop {n : ℕ} (hn : 2 ≤ n)
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    Tendsto
      (fun r : ℝ ↦ ∫ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (‖(ζ : EuclideanSpace ℝ (Fin n)) - r • (v : EuclideanSpace ℝ (Fin n))‖ ^
          ((n : ℝ) - 1))⁻¹
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)))
      (𝓝[<] (1 : ℝ)) atTop := by
  set b : ℝ := ((n : ℝ) - 1) / 2
  have hb : 0 < b := by
    have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    dsimp only [b]; linarith
  have hbb_pos : 0 < beta b b := beta_pos hb hb
  let c₀ : ℝ := (1 / beta b b) * (min (1 : ℝ) ((1 / 2 : ℝ) ^ (b - 1))) * (5 : ℝ) ^ (-b)
  have hc₀_pos : 0 < c₀ := by
    have hmin_pos : 0 < min (1 : ℝ) ((1 / 2 : ℝ) ^ (b - 1)) :=
      lt_min zero_lt_one (by positivity)
    dsimp only [c₀]; positivity
  have hlog : Tendsto (fun r : ℝ ↦ c₀ * Real.log ((1 / 2 : ℝ) / (1 - r) ^ 2))
      (𝓝[<] (1 : ℝ)) atTop := by
    have hsq_zero : Tendsto (fun r : ℝ ↦ (1 - r) ^ 2) (𝓝[<] (1 : ℝ)) (𝓝[>] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h1 : Tendsto (fun r : ℝ ↦ (1 - r) ^ 2) (𝓝 (1 : ℝ)) (𝓝 ((1 - 1) ^ 2)) :=
          ((continuous_const.sub continuous_id).pow 2).continuousAt
        simpa using h1.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with r hr
        exact sq_pos_of_pos (sub_pos.mpr hr)
    have hdiv_top : Tendsto (fun r : ℝ ↦ (1 / 2 : ℝ) / (1 - r) ^ 2) (𝓝[<] (1 : ℝ)) atTop := by
      simpa [div_eq_mul_inv] using
        (tendsto_inv_nhdsGT_zero.comp hsq_zero).const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)
    exact (Real.tendsto_log_atTop.comp hdiv_top).const_mul_atTop hc₀_pos
  refine tendsto_atTop_mono' _ ?_ hlog
  filter_upwards [Ioo_mem_nhdsLT (show (1 / 2 : ℝ) < 1 by norm_num)] with r hr
  have hr0 : 0 ≤ r := by linarith [hr.1]
  have hr1 : r < 1 := hr.2
  have h1mr : 0 < 1 - r := sub_pos.mpr hr1
  have h1mr_sq_lt : (1 - r) ^ 2 < 1 / 2 := by nlinarith [hr.1, hr.2]
  have hv : ‖(v : EuclideanSpace ℝ (Fin n))‖ = 1 := by simp
  have hrewrite : (fun ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        (‖(ζ : EuclideanSpace ℝ (Fin n)) - r • (v : EuclideanSpace ℝ (Fin n))‖ ^
          ((n : ℝ) - 1))⁻¹) =
      fun ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        ((1 + r ^ 2 - 2 * r * ⟪(v : EuclideanSpace ℝ (Fin n)), (ζ : EuclideanSpace ℝ (Fin n))⟫) ^
          b)⁻¹ := by
    ext ζ
    have hζ : ‖(ζ : EuclideanSpace ℝ (Fin n))‖ = 1 := by simp
    have hsq : ‖(ζ : EuclideanSpace ℝ (Fin n)) - r • (v : EuclideanSpace ℝ (Fin n))‖ ^ 2 =
        1 + r ^ 2 - 2 * r * ⟪(v : EuclideanSpace ℝ (Fin n)), (ζ : EuclideanSpace ℝ (Fin n))⟫ := by
      rw [norm_sub_sq_real, hζ, norm_smul, hv, Real.norm_eq_abs, abs_of_nonneg hr0,
        inner_smul_right, real_inner_comm]
      ring
    congr 1
    rw [← hsq, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _)]
    congr 1; dsimp only [b]; push_cast; ring
  rw [hrewrite]
  let g : ℝ → ℝ := fun s ↦ ((1 + r ^ 2 - 2 * r * s) ^ b)⁻¹
  have hmeas_g : Measurable g := by dsimp only [g]; fun_prop
  have hmap1 : ∫ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        g ⟪(v : EuclideanSpace ℝ (Fin n)), (ζ : EuclideanSpace ℝ (Fin n))⟫
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) =
      ∫ s : ℝ, g s ∂((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).map
        (fun ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          ⟪(v : EuclideanSpace ℝ (Fin n)), (ζ : EuclideanSpace ℝ (Fin n))⟫)) :=
    (integral_map (by fun_prop) hmeas_g.aestronglyMeasurable).symm
  change c₀ * Real.log ((1 / 2 : ℝ) / (1 - r) ^ 2) ≤
    ∫ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      g ⟪(v : EuclideanSpace ℝ (Fin n)), (ζ : EuclideanSpace ℝ (Fin n))⟫
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
  rw [hmap1, TauCeti.Probability.map_inner_uniformSphereMeasure
    (by simpa [finrank_euclideanSpace_fin] using hn) (v : EuclideanSpace ℝ (Fin n)), hv]
  simp only [finrank_euclideanSpace_fin, one_mul]
  rw [integral_map (by fun_prop) hmeas_g.aestronglyMeasurable,
    ← TauCeti.Probability.betaMeasure_map_one_sub b b,
    integral_map (by fun_prop) (Measurable.aestronglyMeasurable (by dsimp only [g]; fun_prop)),
    TauCeti.Probability.integral_betaMeasure_eq_one_div_beta_smul hb hb, smul_eq_mul]
  let F : ℝ → ℝ := fun u ↦ u ^ (b - 1) * (1 - u) ^ (b - 1) / ((1 - r) ^ 2 + 4 * r * u) ^ b
  have hcongr : ∫ u in Ioo (0 : ℝ) 1,
      (u ^ (b - 1) * (1 - u) ^ (b - 1)) • g (-1 + 2 * (1 - u)) =
      ∫ u in Ioo (0 : ℝ) 1, F u := by
    refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
    dsimp only [g, F]
    have h2 : 1 + r ^ 2 - 2 * r * (-1 + 2 * (1 - u)) = (1 - r) ^ 2 + 4 * r * u := by ring
    rw [h2, smul_eq_mul, div_eq_mul_inv]
  rw [hcongr]
  have hF_int : IntegrableOn F (Ioo (0 : ℝ) 1) := by
    have hbase := (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨hb, hb⟩).const_mul
      (((1 - r) ^ 2) ^ b)⁻¹
    refine hbase.mono' (Measurable.aestronglyMeasurable (by dsimp only [F]; fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hu0 : 0 < u := hu.1
    have h1mu : 0 < 1 - u := sub_pos.mpr hu.2
    have hden_ge : (1 - r) ^ 2 ≤ (1 - r) ^ 2 + 4 * r * u := by
      have : 0 ≤ 4 * r * u := by positivity
      linarith
    have hF_nn : 0 ≤ F u := by dsimp only [F]; positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hF_nn]
    dsimp only [F]
    rw [div_eq_mul_inv, mul_comm (((1 - r) ^ 2) ^ b)⁻¹]
    gcongr
  have hsub : Ioo ((1 - r) ^ 2) (1 / 2 : ℝ) ⊆ Ioo (0 : ℝ) 1 := fun u hu ↦
    ⟨lt_trans (sq_pos_of_pos h1mr) hu.1, by linarith [hu.2]⟩
  have hmono_set : ∫ u in Ioo ((1 - r) ^ 2) (1 / 2 : ℝ), F u ≤ ∫ u in Ioo (0 : ℝ) 1, F u :=
    setIntegral_mono_set hF_int
      (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
          have hu0 : 0 < u := hu.1
          have h1mu : 0 < 1 - u := sub_pos.mpr hu.2
          dsimp only [F]; positivity)
      (Filter.Eventually.of_forall hsub)
  have hlower_int : (min (1 : ℝ) ((1 / 2 : ℝ) ^ (b - 1)) * (5 : ℝ) ^ (-b)) *
      Real.log ((1 / 2 : ℝ) / (1 - r) ^ 2) ≤ ∫ u in Ioo ((1 - r) ^ 2) (1 / 2 : ℝ), F u := by
    rw [← integral_inv_of_pos (sq_pos_of_pos h1mr) (by norm_num : (0 : ℝ) < 1 / 2),
      intervalIntegral.integral_of_le h1mr_sq_lt.le, MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← integral_const_mul]
    have hinv_int : IntegrableOn
        (fun u : ℝ ↦ (min (1 : ℝ) ((1 / 2 : ℝ) ^ (b - 1)) * (5 : ℝ) ^ (-b)) * u⁻¹)
        (Ioo ((1 - r) ^ 2) (1 / 2 : ℝ)) := by
      have hint_inv : IntervalIntegrable (fun u : ℝ ↦ u⁻¹) volume ((1 - r) ^ 2) (1 / 2) :=
        intervalIntegral.intervalIntegrable_inv (fun u hu ↦ by
          rw [Set.uIcc_of_le h1mr_sq_lt.le] at hu
          exact (lt_of_lt_of_le (sq_pos_of_pos h1mr) hu.1).ne') continuousOn_id
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le h1mr_sq_lt.le] at hint_inv
      exact hint_inv.const_mul _
    refine setIntegral_mono_on hinv_int (hF_int.mono_set hsub) measurableSet_Ioo fun u hu ↦ ?_
    have hu0 : 0 < u := lt_trans (sq_pos_of_pos h1mr) hu.1
    have h1mu : 0 < 1 - u := by linarith [hu.2]
    have h1mu_ge : min (1 : ℝ) ((1 / 2 : ℝ) ^ (b - 1)) ≤ (1 - u) ^ (b - 1) := by
      by_cases hb1 : 1 ≤ b
      · exact (min_le_right _ _).trans
          (Real.rpow_le_rpow (by norm_num) (by linarith [hu.2]) (by linarith))
      · push Not at hb1
        have h1 : (1 - u) ^ (1 - b) ≤ (1 : ℝ) ^ (1 - b) :=
          Real.rpow_le_rpow h1mu.le (by linarith) (by linarith)
        rw [Real.one_rpow] at h1
        have h2 : (1 : ℝ) ≤ (1 - u) ^ (b - 1) := by
          rw [show b - 1 = -(1 - b) by ring, Real.rpow_neg h1mu.le]
          exact one_le_inv₀ (by positivity) |>.mpr h1
        exact (min_le_left _ _).trans h2
    have hden_le : (1 - r) ^ 2 + 4 * r * u ≤ 5 * u := by nlinarith [hu.1, hr1]
    have hden_pow : ((1 - r) ^ 2 + 4 * r * u) ^ b ≤ (5 : ℝ) ^ b * u ^ b := by
      rw [← Real.mul_rpow (by norm_num) hu0.le]
      exact Real.rpow_le_rpow (by positivity) hden_le hb.le
    have hinv_den : (5 : ℝ) ^ (-b) * u ^ (-b) ≤ (((1 - r) ^ 2 + 4 * r * u) ^ b)⁻¹ := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_neg hu0.le, ← mul_inv]
      exact inv_anti₀ (by positivity) hden_pow
    have hupow : u ^ (b - 1) * u ^ (-b) = u⁻¹ := by
      rw [← Real.rpow_add hu0, show b - 1 + -b = (-1 : ℝ) by ring, Real.rpow_neg_one]
    dsimp only [F]
    rw [div_eq_mul_inv]
    calc (min (1 : ℝ) ((1 / 2 : ℝ) ^ (b - 1)) * (5 : ℝ) ^ (-b)) * u⁻¹
        = min (1 : ℝ) ((1 / 2 : ℝ) ^ (b - 1)) * (5 : ℝ) ^ (-b) * (u ^ (b - 1) * u ^ (-b)) := by
          rw [hupow]
      _ = u ^ (b - 1) * min (1 : ℝ) ((1 / 2 : ℝ) ^ (b - 1)) * ((5 : ℝ) ^ (-b) * u ^ (-b)) := by
          ring
      _ ≤ u ^ (b - 1) * (1 - u) ^ (b - 1) * (((1 - r) ^ 2 + 4 * r * u) ^ b)⁻¹ := by gcongr
  calc c₀ * Real.log ((1 / 2 : ℝ) / (1 - r) ^ 2)
      = (1 / beta b b) * ((min (1 : ℝ) ((1 / 2 : ℝ) ^ (b - 1)) * (5 : ℝ) ^ (-b)) *
          Real.log ((1 / 2 : ℝ) / (1 - r) ^ 2)) := by dsimp only [c₀]; ring
    _ ≤ (1 / beta b b) * ∫ u in Ioo ((1 - r) ^ 2) (1 / 2 : ℝ), F u := by gcongr
    _ ≤ (1 / beta b b) * ∫ u in Ioo (0 : ℝ) 1, F u := by gcongr

/-- **Sharpness of `q < p` at `p = q = 0`**: for `2 ≤ n` and any unit vector `v`, there is NO
uniform constant `C : ℝ` bounding
`∫ ζ, (‖ζ - r • v‖ ^ (n - 1))⁻¹ ∂uniformSphereMeasure ≤ C / (1 - r) ^ (0 - 0)` across
`r ∈ Set.Ico (0 : ℝ) 1`. -/
theorem not_exists_integral_uniformSphereMeasure_inv_rpow_boundary_le {n : ℕ} (hn : 2 ≤ n)
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ¬ ∃ C : ℝ, ∀ r : ℝ, r ∈ Ico (0 : ℝ) 1 →
      ∫ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          (‖(ζ : EuclideanSpace ℝ (Fin n)) - r • (v : EuclideanSpace ℝ (Fin n))‖ ^
            ((n : ℝ) - 1))⁻¹
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) ≤
        C / (1 - r) ^ ((0 : ℝ) - 0) := by
  rintro ⟨C, hC⟩
  have htend := tendsto_integral_uniformSphereMeasure_inv_rpow_boundary_atTop hn v
  have hev1 : ∀ᶠ r in 𝓝[<] (1 : ℝ),
      C + 1 ≤ ∫ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (‖(ζ : EuclideanSpace ℝ (Fin n)) - r • (v : EuclideanSpace ℝ (Fin n))‖ ^
          ((n : ℝ) - 1))⁻¹
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) :=
    htend.eventually (Filter.eventually_ge_atTop (C + 1))
  have hev2 : ∀ᶠ r in 𝓝[<] (1 : ℝ), r ∈ Ico (0 : ℝ) 1 := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    exact ⟨hr.1.le, hr.2⟩
  obtain ⟨r, hr1, hr2⟩ := (hev1.and hev2).exists
  have hle := hC r hr2
  simp only [sub_self, Real.rpow_zero, div_one] at hle
  linarith

end MeasureTheory

end
