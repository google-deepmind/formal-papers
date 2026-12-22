module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Chi.Moments
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

/-!
# Sharp Khintchine Inequality for Uniform Spherical Vectors

This module develops the König–Kwapień sharp Khintchine inequality for weighted sums of
independent random vectors distributed uniformly on the Euclidean unit sphere:
1. The sharp spherical Khintchine constant `ProbabilityTheory.sphericalKhintchineConst`, together
   with its positivity, nonnegativity, and Gaussian moment representation
   (`ProbabilityTheory.sphericalKhintchineConst_rpow_eq_integral_stdGaussian`).
2. Radial-Laplacian integration by parts on `[0, π]`, convexity of regularized spherical means in
   the squared radius, and the one-step spherical-to-Gaussian replacement inequality
   (`ProbabilityTheory.integral_rpow_norm_add_uniformSphereMeasure_le_stdGaussian`) for `n ≥ 2`
   and `p ≥ 2`.
3. The sharp spherical Khintchine inequality (`ProbabilityTheory.uniformSphere_khintchine_le`)
   for `n ≥ 2` and `p ≥ 2` via Lindeberg replacement.
4. Evaluation at `(n, p) = (2, 1)` and the sharpness witness
   `ProbabilityTheory.sphericalKhintchineConst_two_one_lt_integral_norm_uniformSphereMeasure`
   showing that the condition `2 ≤ p` cannot be dropped.

## Main declarations

* `ProbabilityTheory.sphericalKhintchineConst`
* `ProbabilityTheory.sphericalKhintchineConst_def`,
  `ProbabilityTheory.sphericalKhintchineConst_pos`,
  `ProbabilityTheory.sphericalKhintchineConst_nonneg`
* `ProbabilityTheory.sphericalKhintchineConst_rpow_eq_integral_stdGaussian`
* `ProbabilityTheory.integral_rpow_norm_add_uniformSphereMeasure_le_stdGaussian`
* `ProbabilityTheory.integral_rpow_norm_sum_smul_uniformSphere_le`,
  `ProbabilityTheory.uniformSphere_khintchine_le`
* `ProbabilityTheory.sphericalKhintchineConst_two_one`,
  `ProbabilityTheory.sphericalKhintchineConst_two_one_lt_one`,
  `ProbabilityTheory.sphericalKhintchineConst_two_one_lt_integral_norm_uniformSphereMeasure`

## References

* H. König and S. Kwapień, *Best Khintchine type inequalities for sums of independent,
  rotationally invariant random vectors*, Positivity **5** (2001), 115–152.
* Yihan Zhang, Shashank Vatedka, *Multiple Packing: Lower and Upper Bounds*, arXiv:2211.04406
  (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### Section 1: Sharp Spherical Khintchine Constant -/

/-- The sharp spherical Khintchine constant
`√(2 / n) * (Γ((p + n) / 2) / Γ(n / 2)) ^ (1 / p)` for `n`-dimensional Euclidean unit vectors
and moment exponent `p`. -/
def sphericalKhintchineConst (n : ℕ) (p : ℝ) : ℝ :=
  Real.sqrt (2 / (n : ℝ)) *
    (Real.Gamma ((p + (n : ℝ)) / 2) / Real.Gamma ((n : ℝ) / 2)) ^ (1 / p)

/-- Unfolding lemma for `ProbabilityTheory.sphericalKhintchineConst`. -/
theorem sphericalKhintchineConst_def (n : ℕ) (p : ℝ) :
    sphericalKhintchineConst n p =
      Real.sqrt (2 / (n : ℝ)) *
        (Real.Gamma ((p + (n : ℝ)) / 2) / Real.Gamma ((n : ℝ) / 2)) ^ (1 / p) := by
  rw [sphericalKhintchineConst]

/-- Positivity of `ProbabilityTheory.sphericalKhintchineConst` for `1 ≤ n` and `0 ≤ p`. -/
theorem sphericalKhintchineConst_pos {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : 0 ≤ p) :
    0 < sphericalKhintchineConst n p := by
  rw [sphericalKhintchineConst_def]
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  exact mul_pos (Real.sqrt_pos.2 (div_pos two_pos hn_pos))
    (Real.rpow_pos_of_pos (div_pos (Real.Gamma_pos_of_pos (by positivity))
      (Real.Gamma_pos_of_pos (by positivity))) _)

/-- Nonnegativity of `ProbabilityTheory.sphericalKhintchineConst` for `1 ≤ n` and `0 ≤ p`. -/
theorem sphericalKhintchineConst_nonneg {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ sphericalKhintchineConst n p :=
  (sphericalKhintchineConst_pos hn hp).le

/-- The `p`-th power of `sphericalKhintchineConst n p` equals the `p`-th norm moment of a
normalized standard Gaussian vector `(1 / √n) • G` in `ℝ^n`. -/
theorem sphericalKhintchineConst_rpow_eq_integral_stdGaussian {n : ℕ} (hn : 1 ≤ n) {p : ℝ}
    (hp : 0 < p) :
    (sphericalKhintchineConst n p) ^ p =
      ∫ x : EuclideanSpace ℝ (Fin n),
        ‖(1 / Real.sqrt (n : ℝ)) • x‖ ^ p ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hn_pos
  have hnorm :
      (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖(1 / Real.sqrt (n : ℝ)) • x‖ ^ p) =
        fun x ↦ (1 / Real.sqrt (n : ℝ)) ^ p * ‖x‖ ^ p := by
    ext x; rw [norm_smul, Real.norm_of_nonneg (by positivity),
      Real.mul_rpow (by positivity) (norm_nonneg x)]
  rw [hnorm, integral_const_mul]
  have hmap :
      ∫ x : EuclideanSpace ℝ (Fin n), ‖x‖ ^ p ∂stdGaussian (EuclideanSpace ℝ (Fin n)) =
        ∫ r : ℝ, r ^ p ∂chiMeasure (n : ℝ) 1 := by
    have h := integral_map (μ := stdGaussian (EuclideanSpace ℝ (Fin n)))
      (φ := fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖) (f := fun r : ℝ ↦ r ^ p)
      (by fun_prop) (by fun_prop)
    rw [stdGaussian_map_norm, finrank_euclideanSpace_fin] at h; exact h.symm
  rw [hmap, integral_rpow_chiMeasure hn_pos one_pos (by linarith), Real.one_rpow, one_mul,
    sphericalKhintchineConst_def]
  have hG1 : 0 < Real.Gamma ((p + (n : ℝ)) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hG2 : 0 < Real.Gamma ((n : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  rw [Real.mul_rpow (Real.sqrt_nonneg _) (Real.rpow_nonneg (div_pos hG1 hG2).le _),
    ← Real.rpow_mul (div_pos hG1 hG2).le, one_div_mul_cancel hp.ne', Real.rpow_one,
    Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity), Real.div_rpow (by positivity) hn_pos.le,
    Real.div_rpow zero_le_one hsq_pos.le, Real.one_rpow, Real.sqrt_eq_rpow,
    ← Real.rpow_mul hn_pos.le, show (1 / 2 : ℝ) * p = p / 2 by ring, add_comm (n : ℝ) p]
  ring

/-- Evaluation of `sphericalKhintchineConst` at `(n, p) = (2, 1)`. -/
theorem sphericalKhintchineConst_two_one :
    sphericalKhintchineConst 2 1 = Real.sqrt Real.pi / 2 := by
  rw [sphericalKhintchineConst_def, show ((1 : ℝ) + (2 : ℕ)) / 2 = (1 / 2 : ℝ) + 1 by norm_num,
    show ((2 : ℕ) : ℝ) / 2 = 1 by norm_num, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq, Real.Gamma_one]
  norm_num; ring

/-- At `n = 2` and `p = 1`, the spherical Khintchine constant is strictly less than `1`. -/
theorem sphericalKhintchineConst_two_one_lt_one : sphericalKhintchineConst 2 1 < 1 := by
  rw [sphericalKhintchineConst_two_one, div_lt_one two_pos]
  calc Real.sqrt Real.pi < Real.sqrt 4 := Real.sqrt_lt_sqrt Real.pi_pos.le Real.pi_lt_four
    _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-! ### Section 2: Radial-Laplacian Integration by Parts and Convexity of Spherical Means -/

private lemma hasDerivAt_intervalIntegral_of_continuous {a b r₀ : ℝ} {F F' : ℝ → ℝ → ℝ}
    (hF : Continuous (fun p : ℝ × ℝ ↦ F p.1 p.2))
    (hF' : Continuous (fun p : ℝ × ℝ ↦ F' p.1 p.2))
    (hderiv : ∀ r θ, HasDerivAt (fun x ↦ F x θ) (F' r θ) r) :
    HasDerivAt (fun r ↦ ∫ θ in a..b, F r θ) (∫ θ in a..b, F' r₀ θ) r₀ := by
  obtain ⟨C, hC⟩ := ((isCompact_closedBall r₀ 1).prod isCompact_uIcc).exists_bound_of_continuousOn
    hF'.continuousOn
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ ↦ C)
    (Metric.ball_mem_nhds r₀ zero_lt_one)
    (Eventually.of_forall fun r ↦
      (hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    ((hF.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a b)
    (hF'.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (Eventually.of_forall fun θ hθ r hr ↦
      hC (r, θ) ⟨ball_subset_closedBall hr, uIoc_subset_uIcc hθ⟩)
    intervalIntegrable_const (Eventually.of_forall fun θ _ r _ ↦ hderiv r θ)).2

private def radialSphericalArg (z r θ : ℝ) : ℝ := z ^ 2 + r ^ 2 + 2 * z * r * Real.cos θ

private lemma radialSphericalArg_nonneg (z r θ : ℝ) : 0 ≤ radialSphericalArg z r θ := by
  have h : radialSphericalArg z r θ = (z + r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 := by
    unfold radialSphericalArg; nlinarith [Real.sin_sq_add_cos_sq θ]
  rw [h]; positivity

private def radialSphericalMean (m : ℕ) (f : ℝ → ℝ) (z r : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..Real.pi, f (radialSphericalArg z r θ) * Real.sin θ ^ m

private def radialSphericalMeanDeriv (m : ℕ) (f' : ℝ → ℝ) (z r : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..Real.pi,
    2 * (r + z * Real.cos θ) * f' (radialSphericalArg z r θ) * Real.sin θ ^ m

private def radialLaplacian (m : ℕ) (f' f'' : ℝ → ℝ) (s : ℝ) : ℝ :=
  4 * s * f'' s + 2 * ((m : ℝ) + 2) * f' s

private lemma hasDerivAt_radialSphericalArg_left (z r θ : ℝ) :
    HasDerivAt (fun x ↦ radialSphericalArg z x θ) (2 * (r + z * Real.cos θ)) r := by
  unfold radialSphericalArg
  have h2 : HasDerivAt (fun x : ℝ ↦ 2 * z * x * Real.cos θ) (2 * z * 1 * Real.cos θ) r := by
    simpa [mul_assoc] using ((hasDerivAt_id r).const_mul (2 * z)).mul_const (Real.cos θ)
  convert ((hasDerivAt_const r (z ^ 2)).add (hasDerivAt_pow 2 r)).add h2 using 1; ring

private lemma hasDerivAt_radialSphericalArg_right (z r θ : ℝ) :
    HasDerivAt (fun t ↦ radialSphericalArg z r t) (-2 * z * r * Real.sin θ) θ := by
  unfold radialSphericalArg
  convert (hasDerivAt_const θ (z ^ 2 + r ^ 2)).add
    ((Real.hasDerivAt_cos θ).const_mul (2 * z * r)) using 1; ring

private lemma continuous_radialSphericalArg (z : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ radialSphericalArg z p.1 p.2) := by
  unfold radialSphericalArg; fun_prop

private lemma hasDerivAt_radialSphericalMean (m : ℕ) {f f' : ℝ → ℝ} (z r : ℝ)
    (hf : ContinuousOn f (Ici 0)) (hf' : ContinuousOn f' (Ici 0))
    (hderiv : ∀ s ≥ 0, HasDerivAt f (f' s) s) :
    HasDerivAt (radialSphericalMean m f z) (radialSphericalMeanDeriv m f' z r) r := by
  have harg := continuous_radialSphericalArg z
  have hsin : Continuous (fun p : ℝ × ℝ ↦ Real.sin p.2 ^ m) :=
    (Real.continuous_sin.comp continuous_snd).pow m
  refine hasDerivAt_intervalIntegral_of_continuous
    (F := fun x θ ↦ f (radialSphericalArg z x θ) * Real.sin θ ^ m)
    (F' := fun x θ ↦ 2 * (x + z * Real.cos θ) * f' (radialSphericalArg z x θ) * Real.sin θ ^ m)
    ((hf.comp_continuous harg fun p ↦ radialSphericalArg_nonneg z p.1 p.2).mul hsin)
    (((show Continuous fun p : ℝ × ℝ ↦ 2 * (p.1 + z * Real.cos p.2) by fun_prop).mul
      (hf'.comp_continuous harg fun p ↦ radialSphericalArg_nonneg z p.1 p.2)).mul hsin)
    fun x θ ↦ ?_
  refine (((hderiv _ (radialSphericalArg_nonneg z x θ)).comp x
    (hasDerivAt_radialSphericalArg_left z x θ)).mul_const (Real.sin θ ^ m)).congr_deriv ?_
  ring

/-- 1D radial-Laplacian integration-by-parts identity on `[0, π]`:
`d/dr (r^(m+1) M'(r)) = r^(m+1) ∫₀^π (4 s f''(s) + 2(m+2) f'(s)) sin^m θ dθ`. -/
private lemma hasDerivAt_pow_mul_radialSphericalMeanDeriv (m : ℕ) {f' f'' : ℝ → ℝ} (z r : ℝ)
    (hf' : ContinuousOn f' (Ici 0)) (hf'' : ContinuousOn f'' (Ici 0))
    (hderiv' : ∀ s ≥ 0, HasDerivAt f' (f'' s) s) :
    HasDerivAt (fun x ↦ x ^ (m + 1) * radialSphericalMeanDeriv m f' z x)
      (r ^ (m + 1) * radialSphericalMean m (radialLaplacian m f' f'') z r) r := by
  have harg := continuous_radialSphericalArg z
  have hsin_m : Continuous (fun p : ℝ × ℝ ↦ Real.sin p.2 ^ m) :=
    (Real.continuous_sin.comp continuous_snd).pow m
  have hcf' := hf'.comp_continuous harg fun p ↦ radialSphericalArg_nonneg z p.1 p.2
  have hcf'' := hf''.comp_continuous harg fun p ↦ radialSphericalArg_nonneg z p.1 p.2
  let F : ℝ → ℝ → ℝ := fun x θ ↦
    x ^ (m + 1) * (2 * (x + z * Real.cos θ) * f' (radialSphericalArg z x θ) * Real.sin θ ^ m)
  let F' : ℝ → ℝ → ℝ := fun x θ ↦
    ((2 * ((m : ℝ) + 2) * x ^ (m + 1) + 2 * ((m : ℝ) + 1) * z * x ^ m * Real.cos θ) *
        f' (radialSphericalArg z x θ) +
      4 * x ^ (m + 1) * (x + z * Real.cos θ) ^ 2 * f'' (radialSphericalArg z x θ)) *
      Real.sin θ ^ m
  have hF'_cont : Continuous (fun p : ℝ × ℝ ↦ F' p.1 p.2) :=
    (((by fun_prop : Continuous fun p : ℝ × ℝ ↦
        2 * ((m : ℝ) + 2) * p.1 ^ (m + 1) + 2 * ((m : ℝ) + 1) * z * p.1 ^ m * Real.cos p.2).mul
        hcf').add ((by fun_prop : Continuous fun p : ℝ × ℝ ↦
        4 * p.1 ^ (m + 1) * (p.1 + z * Real.cos p.2) ^ 2).mul hcf'')).mul hsin_m
  have hdiff : HasDerivAt (fun x ↦ ∫ θ in (0 : ℝ)..Real.pi, F x θ)
      (∫ θ in (0 : ℝ)..Real.pi, F' r θ) r := by
    refine hasDerivAt_intervalIntegral_of_continuous (F := F) (F' := F')
      ((continuous_fst.pow (m + 1)).mul (((show Continuous fun p : ℝ × ℝ ↦
        2 * (p.1 + z * Real.cos p.2) by fun_prop).mul hcf').mul hsin_m))
      hF'_cont fun x θ ↦ ?_
    have hfp : HasDerivAt (fun y ↦ f' (radialSphericalArg z y θ))
        (f'' (radialSphericalArg z x θ) * (2 * (x + z * Real.cos θ))) x :=
      (hderiv' _ (radialSphericalArg_nonneg z x θ)).comp x
        (hasDerivAt_radialSphericalArg_left z x θ)
    have hlin : HasDerivAt (fun y ↦ 2 * (y + z * Real.cos θ)) (2 * (1 + 0)) x :=
      ((hasDerivAt_id x).add (hasDerivAt_const x (z * Real.cos θ))).const_mul 2
    have hprod := (hasDerivAt_pow (m + 1) x).mul ((hlin.mul hfp).mul_const (Real.sin θ ^ m))
    refine hprod.congr_deriv ?_
    simp only [F', Pi.mul_apply, Nat.add_sub_cancel]; push_cast; ring
  let B : ℝ → ℝ := fun θ ↦
    -2 * z * r ^ m * Real.sin θ ^ (m + 1) * f' (radialSphericalArg z r θ)
  let B' : ℝ → ℝ := fun θ ↦
    (-2 * ((m : ℝ) + 1) * z * r ^ m * Real.cos θ * f' (radialSphericalArg z r θ) +
      4 * z ^ 2 * r ^ (m + 1) * Real.sin θ ^ 2 * f'' (radialSphericalArg z r θ)) *
      Real.sin θ ^ m
  have hB_deriv : ∀ θ ∈ uIcc (0 : ℝ) Real.pi, HasDerivAt B (B' θ) θ := fun θ _ ↦ by
    have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin t ^ (m + 1))
        (((m + 1 : ℕ) : ℝ) * Real.sin θ ^ m * Real.cos θ) θ := by
      simpa only [Function.comp_def, Nat.add_sub_cancel] using
        (hasDerivAt_pow (m + 1) (Real.sin θ)).comp θ (Real.hasDerivAt_sin θ)
    have hfp : HasDerivAt (fun t ↦ f' (radialSphericalArg z r t))
        (f'' (radialSphericalArg z r θ) * (-2 * z * r * Real.sin θ)) θ :=
      (hderiv' _ (radialSphericalArg_nonneg z r θ)).comp θ
        (hasDerivAt_radialSphericalArg_right z r θ)
    have hprod := (hsin.const_mul (-2 * z * r ^ m)).mul hfp
    refine hprod.congr_deriv ?_
    dsimp only [B']; push_cast; ring
  have hB'_int : IntervalIntegrable B' volume 0 Real.pi :=
    ((((continuous_const.mul Real.continuous_cos).mul
        (hcf'.comp (continuous_const.prodMk continuous_id))).add
      ((continuous_const.mul (Real.continuous_sin.pow 2)).mul
        (hcf''.comp (continuous_const.prodMk continuous_id)))).mul
      (Real.continuous_sin.pow m)).intervalIntegrable 0 Real.pi
  have hB_zero : ∫ θ in (0 : ℝ)..Real.pi, B' θ = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hB_deriv hB'_int]
    simp [B, Real.sin_zero, Real.sin_pi]
  have hF'_int : IntervalIntegrable (F' r) volume 0 Real.pi :=
    (hF'_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 Real.pi
  have heq : ∫ θ in (0 : ℝ)..Real.pi, F' r θ =
      r ^ (m + 1) * radialSphericalMean m (radialLaplacian m f' f'') z r := by
    have hsum : ∫ θ in (0 : ℝ)..Real.pi, F' r θ =
        ∫ θ in (0 : ℝ)..Real.pi, (F' r θ + B' θ) := by
      rw [intervalIntegral.integral_add hF'_int hB'_int, hB_zero, add_zero]
    rw [hsum, radialSphericalMean, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    dsimp only [F', B', radialLaplacian, radialSphericalArg]
    have hsc : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
    rw [hsc]; ring
  rw [show (fun x ↦ x ^ (m + 1) * radialSphericalMeanDeriv m f' z x) =
      fun x ↦ ∫ θ in (0 : ℝ)..Real.pi, F x θ by
    ext x; rw [radialSphericalMeanDeriv, ← intervalIntegral.integral_const_mul]]
  simpa only [heq] using hdiff

private lemma hasDerivAt_add_rpow {ε q s : ℝ} (hε : 0 < ε) (hs : 0 ≤ s) :
    HasDerivAt (fun x : ℝ ↦ (x + ε) ^ q) (q * (s + ε) ^ (q - 1)) s := by
  simpa only [Function.comp_def, id_eq, mul_one] using
    (Real.hasDerivAt_rpow_const (p := q) (x := s + ε) (Or.inl (by linarith))).comp s
      ((hasDerivAt_id s).add_const ε)

private lemma continuousOn_add_rpow {ε q : ℝ} (hε : 0 < ε) :
    ContinuousOn (fun s : ℝ ↦ (s + ε) ^ q) (Ici 0) := fun s hs ↦
  (ContinuousAt.rpow_const (f := fun x : ℝ ↦ x + ε)
    (continuousAt_id.add continuousAt_const)
    (Or.inl (show s + ε ≠ 0 by linarith [mem_Ici.1 hs]))).continuousWithinAt

private lemma radialLaplacian_add_rpow {m : ℕ} {ε α s : ℝ} (hε : 0 < ε) (hs : 0 ≤ s) :
    radialLaplacian m (fun x ↦ α * (x + ε) ^ (α - 1))
      (fun x ↦ α * (α - 1) * (x + ε) ^ (α - 2)) s =
    2 * α * (2 * α + (m : ℝ)) * (s + ε) ^ (α - 1) -
      4 * ε * α * (α - 1) * (s + ε) ^ (α - 2) := by
  have hpos : 0 < s + ε := by linarith
  have hpow : (s + ε) ^ (α - 1) = (s + ε) * (s + ε) ^ (α - 2) := by
    conv_lhs => rw [show α - 1 = 1 + (α - 2) by ring, Real.rpow_add hpos, Real.rpow_one]
  unfold radialLaplacian; dsimp only; rw [hpow]; ring

private lemma double_radialLaplacian_add_rpow_nonneg {m : ℕ} {ε p s : ℝ}
    (hε : 0 < ε) (hp : 2 ≤ p) (hs : 0 ≤ s) :
    let q : ℝ := p / 2
    let A : ℝ := 2 * q * (2 * q + (m : ℝ))
    let B : ℝ := 4 * ε * q * (q - 1)
    0 ≤ radialLaplacian m
      (fun x ↦ A * ((q - 1) * (x + ε) ^ (q - 2)) - B * ((q - 2) * (x + ε) ^ (q - 3)))
      (fun x ↦ A * ((q - 1) * (q - 2) * (x + ε) ^ (q - 3)) -
        B * ((q - 2) * (q - 3) * (x + ε) ^ (q - 4))) s := by
  intro q A B
  have hpos : 0 < s + ε := by linarith
  have hpow1 : (s + ε) ^ (q - 2) = (s + ε) ^ 2 * (s + ε) ^ (q - 4) := by
    conv_lhs => rw [show q - 2 = (2 : ℝ) + (q - 4) by ring, Real.rpow_add hpos,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hpow2 : (s + ε) ^ (q - 3) = (s + ε) * (s + ε) ^ (q - 4) := by
    conv_lhs => rw [show q - 3 = 1 + (q - 4) by ring, Real.rpow_add hpos, Real.rpow_one]
  have hfac :
      radialLaplacian m
        (fun x ↦ A * ((q - 1) * (x + ε) ^ (q - 2)) - B * ((q - 2) * (x + ε) ^ (q - 3)))
        (fun x ↦ A * ((q - 1) * (q - 2) * (x + ε) ^ (q - 3)) -
          B * ((q - 2) * (q - 3) * (x + ε) ^ (q - 4))) s =
      p * (s + ε) ^ (q - 4) *
        (2 * (q - 1) * (2 * (q - 1) + (m : ℝ) + 2) * (2 * (q - 1) + (m : ℝ)) * s ^ 2 +
          4 * (q - 1) * ((m : ℝ) + 4) * (2 * (q - 1) + (m : ℝ)) * s * ε +
          2 * (q - 1) * ((m : ℝ) + 4) * ((m : ℝ) + 2) * ε ^ 2) := by
    unfold radialLaplacian; dsimp only; rw [hpow1, hpow2]; dsimp only [A, B, q]; ring
  rw [hfac]
  have hu : 0 ≤ q - 1 := by dsimp [q]; linarith
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hrpow : 0 ≤ (s + ε) ^ (q - 4) := (Real.rpow_pos_of_pos hpos _).le
  positivity

/-- The regularized spherical mean `t ↦ M_ε(√t)` is convex on `[0, ∞)` for `n = m + 2 ≥ 2`,
`p ≥ 2`, and `ε > 0`. -/
private lemma convexOn_radialSphericalMean_sqrt (m : ℕ) {p ε : ℝ} (hp : 2 ≤ p) (hε : 0 < ε)
    (z : ℝ) :
    ConvexOn ℝ (Ici 0)
      (fun t ↦ radialSphericalMean m (fun s ↦ (s + ε) ^ (p / 2)) z (Real.sqrt t)) := by
  let q : ℝ := p / 2
  let f : ℝ → ℝ := fun s ↦ (s + ε) ^ q
  let f' : ℝ → ℝ := fun s ↦ q * (s + ε) ^ (q - 1)
  let f'' : ℝ → ℝ := fun s ↦ q * (q - 1) * (s + ε) ^ (q - 2)
  let A : ℝ := 2 * q * (2 * q + (m : ℝ))
  let B : ℝ := 4 * ε * q * (q - 1)
  let g : ℝ → ℝ := fun s ↦ A * (s + ε) ^ (q - 1) - B * (s + ε) ^ (q - 2)
  let g' : ℝ → ℝ := fun s ↦
    A * ((q - 1) * (s + ε) ^ (q - 2)) - B * ((q - 2) * (s + ε) ^ (q - 3))
  let g'' : ℝ → ℝ := fun s ↦
    A * ((q - 1) * (q - 2) * (s + ε) ^ (q - 3)) - B * ((q - 2) * (q - 3) * (s + ε) ^ (q - 4))
  have hc : ∀ α : ℝ, ContinuousOn (fun s ↦ (s + ε) ^ α) (Ici 0) := fun _ ↦ continuousOn_add_rpow hε
  have hf'_c : ContinuousOn f' (Ici 0) := continuousOn_const.mul (hc _)
  have hf''_c : ContinuousOn f'' (Ici 0) := continuousOn_const.mul (hc _)
  have hg_c : ContinuousOn g (Ici 0) :=
    (continuousOn_const.mul (hc _)).sub (continuousOn_const.mul (hc _))
  have hg'_c : ContinuousOn g' (Ici 0) :=
    (continuousOn_const.mul (continuousOn_const.mul (hc _))).sub
      (continuousOn_const.mul (continuousOn_const.mul (hc _)))
  have hg''_c : ContinuousOn g'' (Ici 0) :=
    (continuousOn_const.mul (continuousOn_const.mul (hc _))).sub
      (continuousOn_const.mul (continuousOn_const.mul (hc _)))
  let G : ℝ → ℝ := radialSphericalMean m g z
  let G' : ℝ → ℝ := radialSphericalMeanDeriv m g' z
  have hG_deriv : ∀ r, HasDerivAt G (G' r) r := fun r ↦
    hasDerivAt_radialSphericalMean m z r hg_c hg'_c fun s hs ↦ by
      convert ((hasDerivAt_add_rpow (q := q - 1) hε hs).const_mul A).sub
        ((hasDerivAt_add_rpow (q := q - 2) hε hs).const_mul B) using 1; dsimp only [g']; ring_nf
  have hG_lap : ∀ r, HasDerivAt (fun x ↦ x ^ (m + 1) * G' x)
      (r ^ (m + 1) * radialSphericalMean m (radialLaplacian m g' g'') z r) r := fun r ↦
    hasDerivAt_pow_mul_radialSphericalMeanDeriv m z r hg'_c hg''_c fun s hs ↦ by
      convert (((hasDerivAt_add_rpow (q := q - 2) hε hs).const_mul (q - 1)).const_mul A).sub
        (((hasDerivAt_add_rpow (q := q - 3) hε hs).const_mul (q - 2)).const_mul B) using 1
      dsimp only [g'']; ring_nf
  have hpowG'_nonneg : ∀ r ≥ 0, 0 ≤ r ^ (m + 1) * G' r := by
    have hmono : MonotoneOn (fun x ↦ x ^ (m + 1) * G' x) (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (continuous_iff_continuousAt.2 fun x ↦ (hG_lap x).continuousAt).continuousOn
        (fun x _ ↦ (hG_lap x).differentiableAt.differentiableWithinAt) fun x hx ↦ by
          rw [(hG_lap x).deriv]
          exact mul_nonneg (pow_nonneg (interior_subset hx) _)
            (intervalIntegral.integral_nonneg Real.pi_pos.le fun θ hθ ↦
              mul_nonneg (double_radialLaplacian_add_rpow_nonneg hε hp
                (radialSphericalArg_nonneg z x θ))
                (pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2) m))
    intro r hr
    simpa only [zero_pow (Nat.succ_ne_zero m), zero_mul] using hmono self_mem_Ici hr hr
  have hG_mono : MonotoneOn G (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (continuous_iff_continuousAt.2 fun x ↦ (hG_deriv x).continuousAt).continuousOn
      (fun x _ ↦ (hG_deriv x).differentiableAt.differentiableWithinAt) fun x hx ↦ by
        have hx_pos : 0 < x := by simpa [interior_Ici] using hx
        rw [(hG_deriv x).deriv]
        exact nonneg_of_mul_nonneg_right (hpowG'_nonneg x hx_pos.le) (pow_pos hx_pos (m + 1))
  let M : ℝ → ℝ := radialSphericalMean m f z
  let M' : ℝ → ℝ := radialSphericalMeanDeriv m f' z
  have hM_deriv : ∀ r, HasDerivAt M (M' r) r := fun r ↦
    hasDerivAt_radialSphericalMean m z r (hc q) hf'_c fun s hs ↦ hasDerivAt_add_rpow hε hs
  have hM_lap : ∀ r, HasDerivAt (fun x ↦ x ^ (m + 1) * M' x) (r ^ (m + 1) * G r) r := fun r ↦ by
    have h := hasDerivAt_pow_mul_radialSphericalMeanDeriv m z r hf'_c hf''_c fun s hs ↦ by
      convert (hasDerivAt_add_rpow (q := q - 1) hε hs).const_mul q using 1
      dsimp only [f'']; ring_nf
    have hG_eq : radialSphericalMean m (radialLaplacian m f' f'') z r = G r :=
      intervalIntegral.integral_congr fun θ _ ↦ congrArg (· * Real.sin θ ^ m)
        (radialLaplacian_add_rpow hε (radialSphericalArg_nonneg z r θ))
    rwa [hG_eq] at h
  have hG_cont : Continuous G := continuous_iff_continuousAt.2 fun x ↦ (hG_deriv x).continuousAt
  have hM'_formula :
      ∀ r > 0, M' r / (2 * r) = (1 / 2) * ∫ w in (0 : ℝ)..1, w ^ (m + 1) * G (r * w) := by
    intro r hr
    have hftc : ∫ ρ in (0 : ℝ)..r, ρ ^ (m + 1) * G ρ = r ^ (m + 1) * M' r := by
      simpa only [zero_pow (Nat.succ_ne_zero m), zero_mul, sub_zero] using
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hM_lap x)
          (((continuous_pow (m + 1)).mul hG_cont).intervalIntegrable 0 r)
    have hsub : ∫ ρ in (0 : ℝ)..r, ρ ^ (m + 1) * G ρ =
        r ^ (m + 2) * ∫ w in (0 : ℝ)..1, w ^ (m + 1) * G (r * w) := by
      have hcomp := intervalIntegral.mul_integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
        (c := r) (f := fun ρ ↦ ρ ^ (m + 1) * G ρ)
      simp only [mul_zero, mul_one] at hcomp; rw [← hcomp]
      simp_rw [show ∀ w : ℝ, (r * w) ^ (m + 1) * G (r * w) =
          r ^ (m + 1) * (w ^ (m + 1) * G (r * w)) from fun w ↦ by rw [mul_pow]; ring,
        intervalIntegral.integral_const_mul]
      ring
    have hM'eq : M' r = r * ∫ w in (0 : ℝ)..1, w ^ (m + 1) * G (r * w) :=
      mul_left_cancel₀ (pow_ne_zero (m + 1) hr.ne') (by rw [← hftc, hsub]; ring)
    rw [hM'eq]; field_simp [hr.ne']
  have hM_cont : Continuous M := continuous_iff_continuousAt.2 fun x ↦ (hM_deriv x).continuousAt
  have hφ_deriv : ∀ t > 0, HasDerivAt (fun s ↦ M (Real.sqrt s))
      ((1 / 2) * ∫ w in (0 : ℝ)..1, w ^ (m + 1) * G (Real.sqrt t * w)) t := fun t ht ↦ by
    have hEq : M' (Real.sqrt t) * (1 / (2 * Real.sqrt t)) =
        (1 / 2) * ∫ w in (0 : ℝ)..1, w ^ (m + 1) * G (Real.sqrt t * w) := by
      rw [mul_one_div]; exact hM'_formula (Real.sqrt t) (Real.sqrt_pos.2 ht)
    simpa only [Function.comp_def, hEq] using
      (hM_deriv (Real.sqrt t)).comp t (Real.hasDerivAt_sqrt ht.ne')
  refine MonotoneOn.convexOn_of_deriv (convex_Ici 0)
    (hM_cont.comp Real.continuous_sqrt).continuousOn
    (fun t ht ↦
      (hφ_deriv t (by simpa [interior_Ici] using ht)).differentiableAt.differentiableWithinAt)
    fun t₁ ht₁ t₂ ht₂ hle ↦ ?_
  rw [(hφ_deriv t₁ (by simpa [interior_Ici] using ht₁)).deriv,
    (hφ_deriv t₂ (by simpa [interior_Ici] using ht₂)).deriv]
  refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on zero_le_one
    (((continuous_pow (m + 1)).mul
      (hG_cont.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1)
    (((continuous_pow (m + 1)).mul
      (hG_cont.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1)
    fun w hw ↦ mul_le_mul_of_nonneg_left
      (hG_mono (mul_nonneg (Real.sqrt_nonneg t₁) hw.1) (mul_nonneg (Real.sqrt_nonneg t₂) hw.1)
        (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hle) hw.1))
      (pow_nonneg hw.1 _)) (by positivity)

/-- Regularized spherical average as a positive multiple of `radialSphericalMean (n - 2)`. -/
private lemma integral_rpow_norm_sq_add_uniformSphereMeasure_eq {n : ℕ} (hn : 2 ≤ n)
    (v : EuclideanSpace ℝ (Fin n)) (r p ε : ℝ) :
    ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (‖v + r • (u : EuclideanSpace ℝ (Fin n))‖ ^ 2 + ε) ^ (p / 2)
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) =
      (1 / beta (((n : ℝ) - 1) / 2) (((n : ℝ) - 1) / 2)) * (1 / (2 : ℝ) ^ (n - 2)) *
        radialSphericalMean (n - 2) (fun s ↦ (s + ε) ^ (p / 2)) ‖v‖ r := by
  set a : ℝ := ((n : ℝ) - 1) / 2
  have ha : 0 < a := by
    have : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    dsimp [a]; linarith
  have hnorm_eq : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      ‖v + r • (u : EuclideanSpace ℝ (Fin n))‖ ^ 2 =
        ‖v‖ ^ 2 + r ^ 2 + 2 * r * ⟪v, (u : EuclideanSpace ℝ (Fin n))⟫ := fun u ↦ by
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      norm_eq_of_mem_sphere u, one_pow, mul_one, real_inner_smul_right]; ring
  simp_rw [hnorm_eq]
  have hmap := map_inner_uniformSphereMeasure (E := EuclideanSpace ℝ (Fin n))
    (by simpa [finrank_euclideanSpace_fin] using hn) v
  simp only [finrank_euclideanSpace_fin] at hmap
  let ψ : ℝ → ℝ := fun y ↦ (‖v‖ ^ 2 + r ^ 2 + 2 * r * y + ε) ^ (p / 2)
  have hstep1 :
      ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ψ ⟪v, (u : EuclideanSpace ℝ (Fin n))⟫
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) =
      ∫ x : ℝ, ψ (‖v‖ * (-1 + 2 * x)) ∂betaMeasure a a := by
    have h1 := integral_map (μ := uniformSphereMeasure (EuclideanSpace ℝ (Fin n)))
      (φ := fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ ⟪v, (u : EuclideanSpace ℝ (Fin n))⟫)
      (f := ψ) (by fun_prop) (by fun_prop : Measurable ψ).aestronglyMeasurable
    have h2 := integral_map (μ := betaMeasure a a) (φ := fun x : ℝ ↦ ‖v‖ * (-1 + 2 * x))
      (f := ψ) (by fun_prop) (by fun_prop : Measurable ψ).aestronglyMeasurable
    rw [hmap] at h1; exact h1.symm.trans h2
  change ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ψ ⟪v, (u : EuclideanSpace ℝ (Fin n))⟫
    ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) = _
  rw [hstep1, integral_betaMeasure_eq_one_div_beta_smul ha ha]
  simp only [smul_eq_mul]
  let φ : ℝ → ℝ := fun θ ↦ (1 + Real.cos θ) / 2
  have himage : φ '' Ioo (0 : ℝ) Real.pi = Ioo (0 : ℝ) 1 := by
    ext x; constructor
    · rintro ⟨θ, hθ, rfl⟩
      have hlt1 : Real.cos θ < 1 := by
        simpa [Real.cos_zero] using Real.strictAntiOn_cos (left_mem_Icc.2 Real.pi_pos.le)
          ⟨hθ.1.le, hθ.2.le⟩ hθ.1
      have hgt : -1 < Real.cos θ := by
        simpa [Real.cos_pi] using Real.strictAntiOn_cos ⟨hθ.1.le, hθ.2.le⟩
          (right_mem_Icc.2 Real.pi_pos.le) hθ.2
      exact ⟨by dsimp [φ]; linarith, by dsimp [φ]; linarith⟩
    · intro hx
      refine ⟨Real.arccos (2 * x - 1), ⟨Real.arccos_pos.2 (by linarith [hx.2]),
        Real.arccos_lt_pi.2 (by linarith [hx.1])⟩, ?_⟩
      dsimp [φ]; rw [Real.cos_arccos (by linarith [hx.1]) (by linarith [hx.2])]; ring
  have hinj : InjOn φ (Ioo (0 : ℝ) Real.pi) := fun θ₁ hθ₁ θ₂ hθ₂ heq ↦
    Real.injOn_cos ⟨hθ₁.1.le, hθ₁.2.le⟩ ⟨hθ₂.1.le, hθ₂.2.le⟩ (by dsimp [φ] at heq; linarith)
  have hderiv : ∀ θ ∈ Ioo (0 : ℝ) Real.pi,
      HasDerivWithinAt φ (-Real.sin θ / 2) (Ioo (0 : ℝ) Real.pi) θ := fun θ _ ↦ by
    simpa [φ] using
      (((hasDerivAt_const θ (1 : ℝ)).add (Real.hasDerivAt_cos θ)).div_const 2).hasDerivWithinAt
  rw [← himage, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj]
  have hcongr :
      ∫ θ in Ioo (0 : ℝ) Real.pi,
        |-Real.sin θ / 2| • (φ θ ^ (a - 1) * (1 - φ θ) ^ (a - 1) * ψ (‖v‖ * (-1 + 2 * φ θ))) =
      ∫ θ in Ioo (0 : ℝ) Real.pi,
        (1 / (2 : ℝ) ^ (n - 2)) *
          ((radialSphericalArg ‖v‖ r θ + ε) ^ (p / 2) * Real.sin θ ^ (n - 2)) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
    have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    have habs : |-Real.sin θ / 2| = Real.sin θ / 2 := by
      rw [neg_div, abs_neg, abs_of_pos (half_pos hsin_pos)]
    have hφ_mem : φ θ ∈ Ioo (0 : ℝ) 1 := himage ▸ mem_image_of_mem φ hθ
    have hprod : φ θ * (1 - φ θ) = (Real.sin θ / 2) ^ 2 := by
      dsimp only [φ]; nlinarith [Real.sin_sq_add_cos_sq θ]
    have harg : ‖v‖ ^ 2 + r ^ 2 + 2 * r * (‖v‖ * (-1 + 2 * φ θ)) = radialSphericalArg ‖v‖ r θ := by
      dsimp only [φ, radialSphericalArg]; ring
    have hbeta_fac :
        Real.sin θ / 2 * (φ θ ^ (a - 1) * (1 - φ θ) ^ (a - 1)) =
          (1 / (2 : ℝ) ^ (n - 2)) * Real.sin θ ^ (n - 2) := by
      rw [← Real.mul_rpow hφ_mem.1.le (sub_nonneg.2 hφ_mem.2.le), hprod,
        show (Real.sin θ / 2) ^ 2 = (Real.sin θ / 2) ^ (2 : ℝ) by norm_cast,
        ← Real.rpow_mul (half_pos hsin_pos).le]
      nth_rw 1 [← Real.rpow_one (Real.sin θ / 2)]
      rw [← Real.rpow_add (half_pos hsin_pos),
        show (1 : ℝ) + 2 * (a - 1) = ((n - 2 : ℕ) : ℝ) by
          dsimp only [a]; rw [Nat.cast_sub hn]; push_cast; ring,
        Real.rpow_natCast, div_pow, div_eq_mul_inv, mul_comm, one_div]
    simp only [smul_eq_mul, habs, ψ, harg]; rw [← mul_assoc, hbeta_fac]; ring
  rw [hcongr, integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le Real.pi_pos.le]
  dsimp only [radialSphericalMean]; ring

/-! ### Section 3: One-Step Spherical-to-Gaussian Replacement and Theorem 3 -/

private lemma add_rpow_le_two_rpow_mul {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 ≤ p) :
    (a + b) ^ p ≤ 2 ^ p * (a ^ p + b ^ p) := by
  calc (a + b) ^ p ≤ (2 * max a b) ^ p :=
        Real.rpow_le_rpow (by linarith) (by linarith [le_max_left a b, le_max_right a b]) hp
    _ = 2 ^ p * (max a b) ^ p := Real.mul_rpow (by norm_num) (le_max_of_le_left ha)
    _ ≤ 2 ^ p * (a ^ p + b ^ p) := by
        gcongr; rcases le_total a b with h | h
        · rw [max_eq_right h]; linarith [Real.rpow_nonneg ha p]
        · rw [max_eq_left h]; linarith [Real.rpow_nonneg hb p]

private lemma rpow_norm_add_smul_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℝ} (hp : 0 ≤ p) (v w : E) (a : ℝ) :
    ‖v + a • w‖ ^ p ≤ 2 ^ p * (‖v‖ ^ p + |a| ^ p * ‖w‖ ^ p) := by
  calc ‖v + a • w‖ ^ p ≤ (‖v‖ + |a| * ‖w‖) ^ p :=
        Real.rpow_le_rpow (norm_nonneg _)
          ((norm_add_le _ _).trans_eq (by rw [norm_smul, Real.norm_eq_abs])) hp
    _ ≤ 2 ^ p * (‖v‖ ^ p + (|a| * ‖w‖) ^ p) :=
        add_rpow_le_two_rpow_mul (norm_nonneg v) (by positivity) hp
    _ = 2 ^ p * (‖v‖ ^ p + |a| ^ p * ‖w‖ ^ p) := by
        rw [Real.mul_rpow (abs_nonneg a) (norm_nonneg w)]

private lemma rpow_norm_sq_add_le {E : Type*} [NormedAddCommGroup E] {p ε : ℝ}
    (hp : 0 ≤ p) (hε : 0 ≤ ε) (w : E) :
    (‖w‖ ^ 2 + ε) ^ (p / 2) ≤ 2 ^ p * (‖w‖ ^ p + Real.sqrt ε ^ p) := by
  have hsq : ‖w‖ ^ 2 + ε ≤ (‖w‖ + Real.sqrt ε) ^ 2 := by
    nlinarith [norm_nonneg w, Real.sqrt_nonneg ε, Real.sq_sqrt hε]
  calc (‖w‖ ^ 2 + ε) ^ (p / 2) ≤ ((‖w‖ + Real.sqrt ε) ^ 2) ^ (p / 2) :=
        Real.rpow_le_rpow (by positivity) hsq (by linarith)
    _ = (‖w‖ + Real.sqrt ε) ^ p := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; push_cast; ring
    _ ≤ 2 ^ p * (‖w‖ ^ p + Real.sqrt ε ^ p) :=
        add_rpow_le_two_rpow_mul (norm_nonneg w) (Real.sqrt_nonneg ε) hp

private lemma integrable_rpow_norm_stdGaussian {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : 0 ≤ p) :
    Integrable (fun g : EuclideanSpace ℝ (Fin n) ↦ ‖g‖ ^ p)
      (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hchi : Integrable (fun r : ℝ ↦ r ^ p) (chiMeasure (n : ℝ) 1) :=
    (integrable_rpow_chiMeasure_iff hn_pos one_pos p).2 (by linarith)
  rw [← finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n), ← stdGaussian_map_norm] at hchi
  exact (integrable_map_measure (by fun_prop) (by fun_prop)).1 hchi

private lemma rpow_inv_le_mul_sqrt {a c S p : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hS : 0 ≤ S)
    (hp : 0 < p) (hle : a ≤ c ^ p * S ^ (p / 2)) :
    a ^ (1 / p) ≤ c * Real.sqrt S := by
  calc a ^ (1 / p) ≤ (c ^ p * S ^ (p / 2)) ^ (1 / p) := Real.rpow_le_rpow ha hle (by positivity)
    _ = c * Real.sqrt S := by
        rw [Real.mul_rpow (Real.rpow_nonneg hc p) (Real.rpow_nonneg hS _),
          ← Real.rpow_mul hc, ← Real.rpow_mul hS, mul_one_div_cancel hp.ne', Real.rpow_one,
          Real.sqrt_eq_rpow]
        congr 2; field_simp [hp.ne']

/-- Regularized one-step spherical-to-Gaussian replacement (`n ≥ 2`, `p ≥ 2`, `ε > 0`). -/
private lemma integral_rpow_norm_sq_add_uniformSphereMeasure_le_stdGaussian {n : ℕ} (hn : 2 ≤ n)
    {p ε : ℝ} (hp : 2 ≤ p) (hε : 0 < ε) (v : EuclideanSpace ℝ (Fin n)) :
    ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (‖v + (u : EuclideanSpace ℝ (Fin n))‖ ^ 2 + ε) ^ (p / 2)
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) ≤
      ∫ g : EuclideanSpace ℝ (Fin n),
        (‖v + (1 / Real.sqrt (n : ℝ)) • g‖ ^ 2 + ε) ^ (p / 2)
        ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have ha : 0 < ((n : ℝ) - 1) / 2 := by
    have : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    linarith
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩; infer_instance
  let σ := uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
  let γ := stdGaussian (EuclideanSpace ℝ (Fin n))
  let μ : Measure ℝ := chiMeasure (n : ℝ) 1
  have hμ_prob : IsProbabilityMeasure μ := isProbabilityMeasure_chiMeasure hn_pos.le one_pos
  let c : ℝ := (1 / beta (((n : ℝ) - 1) / 2) (((n : ℝ) - 1) / 2)) * (1 / (2 : ℝ) ^ (n - 2))
  have hc_pos : 0 < c := mul_pos (one_div_pos.2 (beta_pos ha ha)) (by positivity)
  let ψ : ℝ → ℝ := fun t ↦
    c * radialSphericalMean (n - 2) (fun s ↦ (s + ε) ^ (p / 2)) ‖v‖ (Real.sqrt t)
  have hψ_eq : ∀ r ≥ 0, ψ (r ^ 2) =
      ∫ u, (‖v + r • (u : EuclideanSpace ℝ (Fin n))‖ ^ 2 + ε) ^ (p / 2) ∂σ := fun r hr ↦ by
    dsimp only [ψ, c]; rw [Real.sqrt_sq hr]
    exact (integral_rpow_norm_sq_add_uniformSphereMeasure_eq hn v r p ε).symm
  have hψ_conv : ConvexOn ℝ (Ici 0) ψ :=
    (convexOn_radialSphericalMean_sqrt (n - 2) hp hε ‖v‖).smul hc_pos.le
  have hψ_cont : ContinuousOn ψ (Ici 0) := by
    have hM_cont : Continuous (radialSphericalMean (n - 2) (fun s ↦ (s + ε) ^ (p / 2)) ‖v‖) :=
      continuous_iff_continuousAt.2 fun r ↦
        (hasDerivAt_radialSphericalMean (n - 2) ‖v‖ r (continuousOn_add_rpow hε)
          (continuousOn_const.mul (continuousOn_add_rpow hε))
          fun s hs ↦ hasDerivAt_add_rpow hε hs).continuousAt
    exact (continuous_const.mul (hM_cont.comp Real.continuous_sqrt)).continuousOn
  let F : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ → ℝ := fun z ↦
    (‖v + (z.2 / Real.sqrt (n : ℝ)) • (z.1 : EuclideanSpace ℝ (Fin n))‖ ^ 2 + ε) ^ (p / 2)
  let e : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    ⟨EuclideanSpace.single ⟨0, by omega⟩ 1, by simp⟩
  have hF_int_gauss : Integrable (fun g : EuclideanSpace ℝ (Fin n) ↦
      (‖v + (1 / Real.sqrt (n : ℝ)) • g‖ ^ 2 + ε) ^ (p / 2)) γ := by
    let c_g : ℝ := (1 / Real.sqrt (n : ℝ)) ^ p
    have hg_int := (integrable_rpow_norm_stdGaussian (n := n) (p := p) (by omega)
      (by linarith)).const_mul c_g
    refine (((((integrable_const (‖v‖ ^ p)).add hg_int).const_mul (2 ^ p)).add
      (integrable_const (Real.sqrt ε ^ p))).const_mul (2 ^ p)).mono'
      (by fun_prop) (Eventually.of_forall fun g ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    refine (rpow_norm_sq_add_le (by linarith) hε.le _).trans ?_
    have h1 := rpow_norm_add_smul_le (by linarith : 0 ≤ p) v g (1 / Real.sqrt (n : ℝ))
    rw [abs_of_nonneg (by positivity : 0 ≤ 1 / Real.sqrt (n : ℝ))] at h1
    exact mul_le_mul_of_nonneg_left (add_le_add h1 le_rfl) (by positivity)
  have hΦ_meas : Measurable (fun g : EuclideanSpace ℝ (Fin n) ↦ (sphereDirection e g, ‖g‖)) :=
    (measurable_sphereDirection e).prodMk measurable_norm
  have hF_comp : (fun g : EuclideanSpace ℝ (Fin n) ↦ F (sphereDirection e g, ‖g‖)) =
      fun g ↦ (‖v + (1 / Real.sqrt (n : ℝ)) • g‖ ^ 2 + ε) ^ (p / 2) := by
    ext g; dsimp only [F]
    rw [show (‖g‖ / Real.sqrt (n : ℝ)) • (sphereDirection e g : EuclideanSpace ℝ (Fin n)) =
        (1 / Real.sqrt (n : ℝ)) • g by
      rw [div_eq_mul_inv, mul_comm, mul_smul, norm_smul_sphereDirection, one_div]]
  have hpolar : γ.map (fun g ↦ (sphereDirection e g, ‖g‖)) = σ.prod μ := by
    simpa only [finrank_euclideanSpace_fin] using stdGaussian_map_sphereDirection_prod_norm e
  have hF_int_prod : Integrable F (σ.prod μ) := by
    rw [← hpolar, integrable_map_measure (by fun_prop) hΦ_meas.aemeasurable]
    simpa only [Function.comp_def, hF_comp] using hF_int_gauss
  have hae : (fun r : ℝ ↦ ψ (r ^ 2 / (n : ℝ))) =ᵐ[μ] fun r ↦ ∫ u, F (u, r) ∂σ := by
    filter_upwards [ae_pos_chiMeasure hn_pos (s := 1)] with r hr
    rw [show r ^ 2 / (n : ℝ) = (r / Real.sqrt (n : ℝ)) ^ 2 by rw [div_pow, Real.sq_sqrt hn_pos.le]]
    exact hψ_eq (r / Real.sqrt (n : ℝ)) (by positivity)
  have hf_mean : ∫ r : ℝ, r ^ 2 / (n : ℝ) ∂μ = 1 := by
    rw [integral_div, integral_sq_chiMeasure hn_pos.le one_pos]; field_simp [hn_pos.ne']
  have hjensen : ψ 1 ≤ ∫ r : ℝ, ψ (r ^ 2 / (n : ℝ)) ∂μ := by
    have hle := hψ_conv.map_integral_le (μ := μ) hψ_cont isClosed_Ici
      (Eventually.of_forall fun r ↦ mem_Ici.2 (by positivity))
      ((integrable_pow_chiMeasure (n : ℝ) 1 2).div_const (n : ℝ))
      (hF_int_prod.integral_prod_right.congr hae.symm)
    simpa only [hf_mean, Function.comp_apply] using hle
  have hlhs : ψ 1 = ∫ u, (‖v + (u : EuclideanSpace ℝ (Fin n))‖ ^ 2 + ε) ^ (p / 2) ∂σ := by
    simpa only [one_pow, one_smul] using hψ_eq 1 zero_le_one
  have hrhs : ∫ r : ℝ, ψ (r ^ 2 / (n : ℝ)) ∂μ =
      ∫ g, (‖v + (1 / Real.sqrt (n : ℝ)) • g‖ ^ 2 + ε) ^ (p / 2) ∂γ := by
    rw [integral_congr_ae hae, ← integral_prod_symm F hF_int_prod, ← hpolar,
      integral_map hΦ_meas.aemeasurable (by fun_prop)]
    simp only [hF_comp]
  linarith [hjensen, hlhs, hrhs]

/-- **One-step spherical-to-Gaussian replacement inequality** (König–Kwapień):
for `2 ≤ n`, `2 ≤ p`, and every `v ∈ ℝ^n`, replacing a uniform unit vector `U` on `S^{n-1}`
by a variance-matched Gaussian `(1 / √n) • G` does not decrease `𝔼 ‖v + ·‖ ^ p`. -/
theorem integral_rpow_norm_add_uniformSphereMeasure_le_stdGaussian {n : ℕ} (hn : 2 ≤ n)
    {p : ℝ} (hp : 2 ≤ p) (v : EuclideanSpace ℝ (Fin n)) :
    ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ‖v + (u : EuclideanSpace ℝ (Fin n))‖ ^ p
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) ≤
      ∫ g : EuclideanSpace ℝ (Fin n),
        ‖v + (1 / Real.sqrt (n : ℝ)) • g‖ ^ p
        ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
  let ε : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hε_pos : ∀ k, 0 < ε k := fun k ↦ by positivity
  have hε_le : ∀ k, ε k ≤ 1 := fun k ↦
    div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
  have hpt : ∀ w : EuclideanSpace ℝ (Fin n),
      Tendsto (fun k ↦ (‖w‖ ^ 2 + ε k) ^ (p / 2)) atTop (𝓝 (‖w‖ ^ p)) := fun w ↦ by
    have h1 : Tendsto (fun k ↦ ‖w‖ ^ 2 + ε k) atTop (𝓝 (‖w‖ ^ 2)) := by
      simpa only [ε, add_zero] using
        (tendsto_const_nhds (x := ‖w‖ ^ 2)).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hEq : (‖w‖ ^ 2) ^ (p / 2) = ‖w‖ ^ p := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg w)]; congr 1; push_cast; ring
    simpa only [hEq] using h1.rpow_const (p := p / 2) (Or.inr (by linarith))
  have hdom_pt : ∀ (k : ℕ) (w : EuclideanSpace ℝ (Fin n)),
      ‖(‖w‖ ^ 2 + ε k) ^ (p / 2)‖ ≤ 2 ^ p * (‖w‖ ^ p + 1) := fun k w ↦ by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    refine (rpow_norm_sq_add_le (by linarith) (hε_pos k).le w).trans ?_
    have hsq : Real.sqrt (ε k) ^ p ≤ 1 := by
      calc Real.sqrt (ε k) ^ p ≤ (1 : ℝ) ^ p :=
            Real.rpow_le_rpow (Real.sqrt_nonneg _)
              ((Real.sqrt_le_sqrt (hε_le k)).trans_eq Real.sqrt_one) (by linarith)
        _ = 1 := Real.one_rpow p
    gcongr
  have hlhs_tendsto :
      Tendsto (fun k ↦ ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          (‖v + (u : EuclideanSpace ℝ (Fin n))‖ ^ 2 + ε k) ^ (p / 2)
          ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n)))
        atTop (𝓝 (∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          ‖v + (u : EuclideanSpace ℝ (Fin n))‖ ^ p
          ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n)))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ 2 ^ p * ((‖v‖ + 1) ^ p + 1))
      (fun _ ↦ by fun_prop) (integrable_const _) (fun k ↦ Eventually.of_forall fun u ↦ ?_)
      (Eventually.of_forall fun u ↦ hpt _)
    refine (hdom_pt k _).trans ?_
    have htri : ‖v + (u : EuclideanSpace ℝ (Fin n))‖ ≤ ‖v‖ + 1 :=
      (norm_add_le _ _).trans_eq (by rw [norm_eq_of_mem_sphere u])
    gcongr
  have hrhs_tendsto :
      Tendsto (fun k ↦ ∫ g : EuclideanSpace ℝ (Fin n),
          (‖v + (1 / Real.sqrt (n : ℝ)) • g‖ ^ 2 + ε k) ^ (p / 2)
          ∂stdGaussian (EuclideanSpace ℝ (Fin n)))
        atTop (𝓝 (∫ g : EuclideanSpace ℝ (Fin n),
          ‖v + (1 / Real.sqrt (n : ℝ)) • g‖ ^ p
          ∂stdGaussian (EuclideanSpace ℝ (Fin n)))) := by
    let c_g : ℝ := (1 / Real.sqrt (n : ℝ)) ^ p
    have hg_int := (integrable_rpow_norm_stdGaussian (n := n) (p := p) (by omega)
      (by linarith)).const_mul c_g
    refine tendsto_integral_of_dominated_convergence
      (fun g ↦ 2 ^ p * (2 ^ p * (‖v‖ ^ p + (1 / Real.sqrt (n : ℝ)) ^ p * ‖g‖ ^ p) + 1))
      (fun _ ↦ by fun_prop)
      (((((integrable_const (‖v‖ ^ p)).add hg_int).const_mul (2 ^ p)).add
        (integrable_const 1)).const_mul (2 ^ p))
      (fun k ↦ Eventually.of_forall fun g ↦ ?_) (Eventually.of_forall fun g ↦ hpt _)
    refine (hdom_pt k _).trans ?_
    have h1 := rpow_norm_add_smul_le (by linarith : 0 ≤ p) v g (1 / Real.sqrt (n : ℝ))
    rw [abs_of_nonneg (by positivity : 0 ≤ 1 / Real.sqrt (n : ℝ))] at h1
    exact mul_le_mul_of_nonneg_left (add_le_add h1 le_rfl) (by positivity)
  exact le_of_tendsto_of_tendsto hlhs_tendsto hrhs_tendsto (Eventually.of_forall fun k ↦
    integral_rpow_norm_sq_add_uniformSphereMeasure_le_stdGaussian hn hp (hε_pos k) v)

private lemma integral_rpow_norm_add_smul_uniformSphereMeasure_le_stdGaussian {n : ℕ}
    (hn : 2 ≤ n) {p : ℝ} (hp : 2 ≤ p) (v : EuclideanSpace ℝ (Fin n)) (a : ℝ) :
    ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ‖v + a • (u : EuclideanSpace ℝ (Fin n))‖ ^ p
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) ≤
      ∫ g : EuclideanSpace ℝ (Fin n),
        ‖v + (a / Real.sqrt (n : ℝ)) • g‖ ^ p
        ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩; infer_instance
  rcases eq_or_ne a 0 with rfl | ha
  · simp [integral_const]
  · have hfac : ∀ w : EuclideanSpace ℝ (Fin n), ‖v + a • w‖ ^ p = |a| ^ p * ‖a⁻¹ • v + w‖ ^ p :=
      fun w ↦ by
        rw [show v + a • w = a • (a⁻¹ • v + w) by rw [smul_add, smul_inv_smul₀ ha],
          norm_smul, Real.norm_eq_abs, Real.mul_rpow (abs_nonneg a) (norm_nonneg _)]
    have hfac2 : ∀ g : EuclideanSpace ℝ (Fin n),
        ‖v + (a / Real.sqrt (n : ℝ)) • g‖ ^ p =
          |a| ^ p * ‖a⁻¹ • v + (1 / Real.sqrt (n : ℝ)) • g‖ ^ p := fun g ↦ by
      rw [show (a / Real.sqrt (n : ℝ)) • g = a • ((1 / Real.sqrt (n : ℝ)) • g) by
        rw [smul_smul, mul_one_div]]
      exact hfac _
    simp_rw [hfac, hfac2, integral_const_mul]
    exact mul_le_mul_of_nonneg_left
      (integral_rpow_norm_add_uniformSphereMeasure_le_stdGaussian hn hp (a⁻¹ • v))
      (Real.rpow_nonneg (abs_nonneg a) p)

private lemma stdGaussian_prod_map_linear_comb {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (a b : ℝ) :
    ((stdGaussian E).prod (stdGaussian E)).map (fun p : E × E ↦ a • p.1 + b • p.2) =
      (stdGaussian E).map (fun g : E ↦ Real.sqrt (a ^ 2 + b ^ 2) • g) := by
  apply Measure.ext_of_charFun; ext t
  have h1 : charFun (((stdGaussian E).prod (stdGaussian E)).map
      (fun p : E × E ↦ a • p.1 + b • p.2)) t =
      Complex.exp (-(a ^ 2 + b ^ 2 : ℝ) * (‖t‖ ^ 2 : ℂ) / 2) := by
    rw [charFun_apply, integral_map (by fun_prop) (by fun_prop)]
    have hsplit : (fun p : E × E ↦ Complex.exp (⟪a • p.1 + b • p.2, t⟫ * Complex.I)) =
        fun p ↦ Complex.exp (⟪p.1, a • t⟫ * Complex.I) *
          Complex.exp (⟪p.2, b • t⟫ * Complex.I) := by
      ext ⟨x, y⟩
      rw [← Complex.exp_add, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_right, real_inner_smul_right]; push_cast; ring_nf
    rw [hsplit, integral_prod_mul (f := fun x : E ↦ Complex.exp (⟪x, a • t⟫ * Complex.I))
        (g := fun y : E ↦ Complex.exp (⟪y, b • t⟫ * Complex.I)),
      ← charFun_apply, ← charFun_apply, charFun_stdGaussian, charFun_stdGaussian, ← Complex.exp_add]
    congr 1
    have hna : (‖a • t‖ ^ 2 : ℂ) = (a ^ 2 : ℝ) * (‖t‖ ^ 2 : ℂ) := by
      norm_cast; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hnb : (‖b • t‖ ^ 2 : ℂ) = (b ^ 2 : ℝ) * (‖t‖ ^ 2 : ℂ) := by
      norm_cast; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [hna, hnb]; push_cast; ring
  have h2 : charFun ((stdGaussian E).map (fun g : E ↦ Real.sqrt (a ^ 2 + b ^ 2) • g)) t =
      Complex.exp (-(a ^ 2 + b ^ 2 : ℝ) * (‖t‖ ^ 2 : ℂ) / 2) := by
    rw [charFun_apply, integral_map (by fun_prop) (by fun_prop)]
    have harg : (fun g : E ↦ Complex.exp (⟪Real.sqrt (a ^ 2 + b ^ 2) • g, t⟫ * Complex.I)) =
        fun g ↦ Complex.exp (⟪g, Real.sqrt (a ^ 2 + b ^ 2) • t⟫ * Complex.I) := by
      ext g; rw [real_inner_smul_left, real_inner_smul_right]
    rw [harg, ← charFun_apply, charFun_stdGaussian]
    congr 1
    have hnc : (‖Real.sqrt (a ^ 2 + b ^ 2) • t‖ ^ 2 : ℂ) = (a ^ 2 + b ^ 2 : ℝ) * (‖t‖ ^ 2 : ℂ) := by
      norm_cast
      rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt (by positivity)]
    rw [hnc]; push_cast; ring
  exact h1.trans h2.symm

private lemma integral_rpow_norm_add_sum_pi_uniformSphereMeasure_le {n : ℕ} (hn : 2 ≤ n)
    {p : ℝ} (hp : 2 ≤ p) :
    ∀ (k : ℕ) (α : Fin k → ℝ) (v : EuclideanSpace ℝ (Fin n)),
      ∫ x : Fin k → sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          ‖v + ∑ i : Fin k, α i • (x i : EuclideanSpace ℝ (Fin n))‖ ^ p
          ∂Measure.pi (fun _ : Fin k ↦ uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) ≤
        ∫ g : EuclideanSpace ℝ (Fin n),
          ‖v + (Real.sqrt (∑ i : Fin k, α i ^ 2) / Real.sqrt (n : ℝ)) • g‖ ^ p
          ∂stdGaussian (EuclideanSpace ℝ (Fin n))
  | 0, α, v => by
    have : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
      have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩; infer_instance
    simp [integral_const]
  | k + 1, α, v => by
    have : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
      have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩; infer_instance
    let E := EuclideanSpace ℝ (Fin n)
    let S := sphere (0 : E) 1
    let σ := uniformSphereMeasure E
    let γ := stdGaussian E
    let α' : Fin k → ℝ := fun i ↦ α i.succ
    let S' : ℝ := Real.sqrt (∑ i : Fin k, α' i ^ 2)
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ σ) 0
    have hsplit :
        ∫ x : Fin (k + 1) → S, ‖v + ∑ i : Fin (k + 1), α i • (x i : E)‖ ^ p
          ∂Measure.pi (fun _ : Fin (k + 1) ↦ σ) =
        ∫ z : S × (Fin k → S), ‖(v + α 0 • (z.1 : E)) + ∑ i : Fin k, α' i • (z.2 i : E)‖ ^ p
          ∂σ.prod (Measure.pi (fun _ : Fin k ↦ σ)) := by
      rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable (by fun_prop)]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      simp only [MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_symm_apply,
        Fin.removeNth_apply, Fin.succAbove_zero, Fin.sum_univ_succ, α', add_assoc]
    have hint_sphere : Integrable (fun z : S × (Fin k → S) ↦
        ‖(v + α 0 • (z.1 : E)) + ∑ i : Fin k, α' i • (z.2 i : E)‖ ^ p)
        (σ.prod (Measure.pi (fun _ : Fin k ↦ σ))) := by
      refine Integrable.of_bound (by fun_prop) ((‖v‖ + |α 0| + ∑ i : Fin k, |α' i|) ^ p)
        (Eventually.of_forall fun z ↦ ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
      refine Real.rpow_le_rpow (norm_nonneg _) ?_ (by linarith)
      calc ‖(v + α 0 • (z.1 : E)) + ∑ i : Fin k, α' i • (z.2 i : E)‖
            ≤ (‖v‖ + ‖α 0 • (z.1 : E)‖) + ∑ i : Fin k, ‖α' i • (z.2 i : E)‖ :=
              (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_sum_le _ _))
        _ = ‖v‖ + |α 0| + ∑ i : Fin k, |α' i| := by simp [norm_smul, norm_eq_of_mem_sphere]
    have hint_mixed : Integrable (fun z : S × E ↦
        ‖(v + α 0 • (z.1 : E)) + (S' / Real.sqrt (n : ℝ)) • z.2‖ ^ p) (σ.prod γ) := by
      let c_mix : ℝ := S' / Real.sqrt (n : ℝ)
      have hg_int := ((integrable_rpow_norm_stdGaussian (n := n) (p := p) (by omega)
        (by linarith)).comp_snd σ).const_mul (c_mix ^ p)
      refine (((integrable_const ((‖v‖ + |α 0|) ^ p)).add hg_int).const_mul (2 ^ p)).mono'
        (by fun_prop) (Eventually.of_forall fun z ↦ ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
      refine (rpow_norm_add_smul_le (by linarith) _ _ _).trans ?_
      rw [abs_of_nonneg (by positivity : 0 ≤ S' / Real.sqrt (n : ℝ))]
      have htri : ‖v + α 0 • (z.1 : E)‖ ≤ ‖v‖ + |α 0| :=
        (norm_add_le _ _).trans_eq (by simp [norm_smul, norm_eq_of_mem_sphere])
      exact mul_le_mul_of_nonneg_left
        (add_le_add (Real.rpow_le_rpow (norm_nonneg _) htri (by linarith)) le_rfl)
        (by positivity)
    have hint_gauss : Integrable (fun z : E × E ↦
        ‖v + ((α 0 / Real.sqrt (n : ℝ)) • z.1 + (S' / Real.sqrt (n : ℝ)) • z.2)‖ ^ p)
        (γ.prod γ) := by
      let c₁ : ℝ := |α 0| / Real.sqrt (n : ℝ)
      let c₂ : ℝ := S' / Real.sqrt (n : ℝ)
      have h1_int := ((integrable_rpow_norm_stdGaussian (n := n) (p := p) (by omega)
        (by linarith)).comp_fst γ).const_mul (c₁ ^ p)
      have h2_int := ((integrable_rpow_norm_stdGaussian (n := n) (p := p) (by omega)
        (by linarith)).comp_snd γ).const_mul (c₂ ^ p)
      refine (((integrable_const (‖v‖ ^ p)).add
        ((h1_int.add h2_int).const_mul (2 ^ p))).const_mul (2 ^ p)).mono' (by fun_prop)
        (Eventually.of_forall fun z ↦ ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
      have h1 := rpow_norm_add_smul_le (by linarith : 0 ≤ p) v
        ((α 0 / Real.sqrt (n : ℝ)) • z.1 + (S' / Real.sqrt (n : ℝ)) • z.2) 1
      have h2 := rpow_norm_add_smul_le (by linarith : 0 ≤ p)
        ((α 0 / Real.sqrt (n : ℝ)) • z.1) z.2 (S' / Real.sqrt (n : ℝ))
      simp only [one_smul, abs_one, Real.one_rpow, one_mul] at h1
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.sqrt_nonneg _),
        Real.mul_rpow (by positivity) (norm_nonneg _),
        abs_of_nonneg (by positivity : 0 ≤ S' / Real.sqrt (n : ℝ))] at h2
      exact h1.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl h2) (by positivity))
    have hcoeff : Real.sqrt ((α 0 / Real.sqrt (n : ℝ)) ^ 2 + (S' / Real.sqrt (n : ℝ)) ^ 2) =
        Real.sqrt (∑ i : Fin (k + 1), α i ^ 2) / Real.sqrt (n : ℝ) := by
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      rw [div_pow, div_pow, Real.sq_sqrt hn_pos.le,
        Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _), ← add_div,
        ← Fin.sum_univ_succ (f := fun i : Fin (k + 1) ↦ α i ^ 2),
        Real.sqrt_div (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
    calc ∫ x : Fin (k + 1) → S, ‖v + ∑ i : Fin (k + 1), α i • (x i : E)‖ ^ p
          ∂Measure.pi (fun _ : Fin (k + 1) ↦ σ)
        = ∫ u : S, ∫ x' : Fin k → S, ‖(v + α 0 • (u : E)) + ∑ i : Fin k, α' i • (x' i : E)‖ ^ p
            ∂Measure.pi (fun _ : Fin k ↦ σ) ∂σ := by rw [hsplit, integral_prod _ hint_sphere]
      _ ≤ ∫ u : S, ∫ g' : E, ‖(v + α 0 • (u : E)) + (S' / Real.sqrt (n : ℝ)) • g'‖ ^ p ∂γ ∂σ :=
          integral_mono hint_sphere.integral_prod_left hint_mixed.integral_prod_left fun u ↦
            integral_rpow_norm_add_sum_pi_uniformSphereMeasure_le hn hp k α' (v + α 0 • (u : E))
      _ = ∫ g' : E, ∫ u : S, ‖(v + (S' / Real.sqrt (n : ℝ)) • g') + α 0 • (u : E)‖ ^ p ∂σ ∂γ := by
          rw [← integral_prod _ hint_mixed, integral_prod_symm _ hint_mixed]
          exact integral_congr_ae (Eventually.of_forall fun g' ↦
            integral_congr_ae (Eventually.of_forall fun u ↦ by dsimp only; rw [add_right_comm]))
      _ ≤ ∫ g' : E, ∫ g₀ : E,
            ‖(v + (S' / Real.sqrt (n : ℝ)) • g') + (α 0 / Real.sqrt (n : ℝ)) • g₀‖ ^ p ∂γ ∂γ :=
          integral_mono
            (hint_mixed.integral_prod_right.congr (Eventually.of_forall fun g' ↦
              integral_congr_ae (Eventually.of_forall fun u ↦ by dsimp only; rw [add_right_comm])))
            (hint_gauss.integral_prod_right.congr (Eventually.of_forall fun g' ↦
              integral_congr_ae (Eventually.of_forall fun g₀ ↦ by
                dsimp only; rw [add_assoc, add_comm ((S' / Real.sqrt (n : ℝ)) • g')])))
            fun g' ↦ integral_rpow_norm_add_smul_uniformSphereMeasure_le_stdGaussian hn hp
              (v + (S' / Real.sqrt (n : ℝ)) • g') (α 0)
      _ = ∫ z : E × E,
            ‖v + ((α 0 / Real.sqrt (n : ℝ)) • z.1 + (S' / Real.sqrt (n : ℝ)) • z.2)‖ ^ p
            ∂γ.prod γ := by
          rw [integral_prod_symm _ hint_gauss]
          exact integral_congr_ae (Eventually.of_forall fun g' ↦
            integral_congr_ae (Eventually.of_forall fun g₀ ↦ by
              dsimp only; rw [add_assoc, add_comm ((S' / Real.sqrt (n : ℝ)) • g')]))
      _ = ∫ g : E, ‖v + (Real.sqrt (∑ i : Fin (k + 1), α i ^ 2) / Real.sqrt (n : ℝ)) • g‖ ^ p
            ∂γ := by
          have h1 := integral_map (μ := γ.prod γ)
            (φ := fun z : E × E ↦ (α 0 / Real.sqrt (n : ℝ)) • z.1 + (S' / Real.sqrt (n : ℝ)) • z.2)
            (f := fun y : E ↦ ‖v + y‖ ^ p) (by fun_prop) (by fun_prop)
          have h2 := integral_map (μ := γ)
            (φ := fun g : E ↦
              Real.sqrt ((α 0 / Real.sqrt (n : ℝ)) ^ 2 + (S' / Real.sqrt (n : ℝ)) ^ 2) • g)
            (f := fun y : E ↦ ‖v + y‖ ^ p) (by fun_prop) (by fun_prop)
          rw [stdGaussian_prod_map_linear_comb] at h1
          rw [h1.symm.trans h2, hcoeff]

/-- **Sharp spherical Khintchine inequality (`p`-th power form, König–Kwapień 2001, Theorem 3)**:
for `2 ≤ n`, `2 ≤ p`, and independent uniform random unit vectors `X : Fin k → Ω → S^{n-1}`,
`𝔼 ‖∑ i, α i • X i‖ ^ p ≤ (sphericalKhintchineConst n p) ^ p * (∑ i, α i ^ 2) ^ (p / 2)`. -/
theorem integral_rpow_norm_sum_smul_uniformSphere_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n k : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 2 ≤ p)
    {X : Fin k → Ω → sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) P)
    (α : Fin k → ℝ) :
    ∫ ω, ‖∑ i : Fin k, α i • (X i ω : EuclideanSpace ℝ (Fin n))‖ ^ p ∂P ≤
      (sphericalKhintchineConst n p) ^ p * (∑ i : Fin k, α i ^ 2) ^ (p / 2) := by
  have hpi : P.map (fun ω i ↦ X i ω) =
      Measure.pi (fun _ : Fin k ↦ uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hlaw i).aemeasurable).1 hindep]
    congr 1; funext i; exact (hlaw i).map_eq
  have hf_meas : Measurable (fun x : Fin k → sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      ‖∑ i : Fin k, α i • (x i : EuclideanSpace ℝ (Fin n))‖ ^ p) :=
    ((Finset.measurable_sum _ fun i _ ↦
      (measurable_subtypeVal.comp (measurable_pi_apply i)).const_smul (α i)).norm).pow_const p
  have hEq : ∫ ω, ‖∑ i : Fin k, α i • (X i ω : EuclideanSpace ℝ (Fin n))‖ ^ p ∂P =
      ∫ x : Fin k → sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ‖(0 : EuclideanSpace ℝ (Fin n)) +
          ∑ i : Fin k, α i • (x i : EuclideanSpace ℝ (Fin n))‖ ^ p
        ∂Measure.pi (fun _ : Fin k ↦ uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) := by
    have h := integral_map (μ := P) (φ := fun ω i ↦ X i ω)
      (AEMeasurable.of_eval fun i ↦ (hlaw i).aemeasurable) hf_meas.aestronglyMeasurable
    rw [hpi] at h; simpa only [zero_add] using h.symm
  rw [hEq]
  refine (integral_rpow_norm_add_sum_pi_uniformSphereMeasure_le hn hp k α 0).trans_eq ?_
  have hscale :
      (fun g : EuclideanSpace ℝ (Fin n) ↦
        ‖(0 : EuclideanSpace ℝ (Fin n)) +
          (Real.sqrt (∑ i : Fin k, α i ^ 2) / Real.sqrt (n : ℝ)) • g‖ ^ p) =
      fun g ↦ (Real.sqrt (∑ i : Fin k, α i ^ 2)) ^ p * ‖(1 / Real.sqrt (n : ℝ)) • g‖ ^ p := by
    ext g
    rw [zero_add, show (Real.sqrt (∑ i : Fin k, α i ^ 2) / Real.sqrt (n : ℝ)) • g =
        Real.sqrt (∑ i : Fin k, α i ^ 2) • ((1 / Real.sqrt (n : ℝ)) • g) by
      rw [smul_smul, mul_one_div], norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.mul_rpow (Real.sqrt_nonneg _) (norm_nonneg _)]
  rw [hscale, integral_const_mul,
    ← sphericalKhintchineConst_rpow_eq_integral_stdGaussian (by omega) (by linarith),
    Real.sqrt_eq_rpow, ← Real.rpow_mul (Finset.sum_nonneg fun i _ ↦ sq_nonneg _),
    show (1 / 2 : ℝ) * p = p / 2 by ring, mul_comm]

/-- **Sharp spherical Khintchine inequality** (König–Kwapień 2001, Theorem 3):
for `2 ≤ n`, `2 ≤ p`, and independent uniform random unit vectors `X : Fin k → Ω → S^{n-1}`,
`(𝔼 ‖∑ i, α i • X i‖ ^ p) ^ (1 / p) ≤ sphericalKhintchineConst n p * √(∑ i, α i ^ 2)`. -/
theorem uniformSphere_khintchine_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n k : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 2 ≤ p)
    {X : Fin k → Ω → sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) P)
    (α : Fin k → ℝ) :
    (∫ ω, ‖∑ i : Fin k, α i • (X i ω : EuclideanSpace ℝ (Fin n))‖ ^ p ∂P) ^ (1 / p) ≤
      sphericalKhintchineConst n p * Real.sqrt (∑ i : Fin k, α i ^ 2) :=
  rpow_inv_le_mul_sqrt (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
    (sphericalKhintchineConst_nonneg (by omega) (by linarith))
    (Finset.sum_nonneg fun i _ ↦ sq_nonneg _) (by linarith)
    (integral_rpow_norm_sum_smul_uniformSphere_le hn hp hindep hlaw α)

/-! ### Section 4: Sharpness Witness for `p < 2` -/

/-- **Sharpness witness for the spherical Khintchine inequality at `p = 1`, `n = 2`**:
for a single uniform vector on `S¹ ⊆ ℝ²`, `𝔼 ‖U‖ = 1 > √π / 2 = sphericalKhintchineConst 2 1`,
showing that the hypothesis `2 ≤ p` in `ProbabilityTheory.uniformSphere_khintchine_le` is
necessary. -/
theorem sphericalKhintchineConst_two_one_lt_integral_norm_uniformSphereMeasure :
    sphericalKhintchineConst 2 1 <
      ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ‖(u : EuclideanSpace ℝ (Fin 2))‖ ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) := by
  have h1 : ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ‖(u : EuclideanSpace ℝ (Fin 2))‖ ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) = 1 := by
    simp [norm_eq_of_mem_sphere, integral_const]
  rw [h1]; exact sphericalKhintchineConst_two_one_lt_one

end ProbabilityTheory
