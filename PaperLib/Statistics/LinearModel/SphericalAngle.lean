module

public import TauCeti.Probability.Distributions.Beta.Cdf
public import TauCeti.Probability.Distributions.Gaussian.Projection
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import TauCeti.Probability.Distributions.Gamma.Beta
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

/-!
# Spherical Cosine-Angle Laws and Subspace Energy-Ratio Bounds

Algebraic API, exact Beta distributions, spherical-cap tail inequalities, mutual independence of
pairwise Gaussian angles, planar $d = 2$ sharpness, and Gaussian subspace energy-ratio tail bounds
for standard isotropic Gaussian vectors $U \sim \mathcal{N}(0, I_E)$ on finite-dimensional real
inner product spaces.

## Main declarations

- `ProbabilityTheory.cosSqAngle`, `ProbabilityTheory.cosSqAngle_def`,
  `ProbabilityTheory.cosSqAngle_comm`, `ProbabilityTheory.cosSqAngle_nonneg`,
  `ProbabilityTheory.cosSqAngle_le_one`, `ProbabilityTheory.cosSqAngle_self`,
  `ProbabilityTheory.cosSqAngle_smul_left`, `ProbabilityTheory.cosSqAngle_smul_right`,
  `ProbabilityTheory.norm_sq_starProjection_span_singleton`,
  `ProbabilityTheory.cosSqAngle_eq_norm_sq_starProjection_div`: squared cosine of the angle
  between two vectors and its exact relation to rank-one orthogonal projections.
- `ProbabilityTheory.HasLaw.cosSqAngle_stdGaussian_right`,
  `ProbabilityTheory.HasLaw.cosSqAngle_stdGaussian_left`,
  `ProbabilityTheory.HasLaw.cosSqAngle_of_indep_stdGaussian`: exact
  $\mathrm{Beta}(1/2, (d - 1)/2)$ law of squared cosine angles.
- `ProbabilityTheory.HasLaw.measureReal_cosSqAngle_ge_le`,
  `ProbabilityTheory.HasLaw.measureReal_cosSqAngle_starProjection_ge_le`: unconditional
  $\arccos$ upper tail bound for fixed and subspace-projected Gaussian cosine angles.
- `ProbabilityTheory.HasLaw.indepFun_cosSqAngle_stdGaussian`,
  `ProbabilityTheory.HasLaw.iIndepFun_cosSqAngle_stdGaussian`,
  `ProbabilityTheory.HasLaw.measureReal_cosSqAngle_gt_eq_two_div_pi_mul_arcsin`,
  `ProbabilityTheory.HasLaw.two_div_pi_mul_le_measureReal_cosSqAngle_gt_of_indep`,
  `ProbabilityTheory.HasLaw.lt_measureReal_cosSqAngle_gt_of_indep`,
  `ProbabilityTheory.HasLaw.measureReal_cosSqAngle_gt_ge_of_indep`,
  `ProbabilityTheory.HasLaw.measureReal_forall_cosSqAngle_le_le_of_iIndepFun`: angle independence
  and spherical-cap alignment lower bounds (with exact planar formula and $d \ge 3$ sharp bounds).
- `ProbabilityTheory.HasLaw.measureReal_norm_sq_starProjection_div_ge_le_half_finrank_orthogonal`,
  `ProbabilityTheory.HasLaw.measureReal_norm_sq_starProjection_div_ge_le`: Gaussian subspace
  energy-ratio upper tail bounds for $4 < \dim K^\perp$ and $0 < \gamma \le 3 / 5$.
- `ProbabilityTheory.measureReal_cosSqAngle_gt_fin_two_half_lt`,
  `ProbabilityTheory.sphericalAngle_fin_six_witness`: planar $d = 2$ sharpness witness and
  concrete `EuclideanSpace ℝ (Fin 6)` non-vacuity witness.

## References

* Peng Wang, Min-Ge Xie, Linjun Zhang, *Finite- and Large- Sample Inference for Model and
  Coefficients in High-dimensional Linear Regression with Repro Samples*, arXiv:2209.09299
  (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped RealInnerProductSpace ENNReal

namespace ProbabilityTheory

/-! ### Part 1: Squared Cosine Angle Algebra -/

section CosineAngleAlgebra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Squared cosine of the angle between two vectors `u, v : E`, totalized to `0` when either
vector vanishes via `0 / 0 = 0`. -/
def cosSqAngle (u v : E) : ℝ :=
  ⟪u, v⟫ ^ 2 / (‖u‖ ^ 2 * ‖v‖ ^ 2)

/-- Explicit formula for `cosSqAngle`. -/
theorem cosSqAngle_def (u v : E) :
    cosSqAngle u v = ⟪u, v⟫ ^ 2 / (‖u‖ ^ 2 * ‖v‖ ^ 2) :=
  rfl

/-- `cosSqAngle` vanishes when its first argument is zero. -/
@[simp, grind =]
theorem cosSqAngle_zero_left (v : E) : cosSqAngle (0 : E) v = 0 := by
  simp [cosSqAngle]

/-- `cosSqAngle` vanishes when its second argument is zero. -/
@[simp, grind =]
theorem cosSqAngle_zero_right (u : E) : cosSqAngle u (0 : E) = 0 := by
  simp [cosSqAngle]

/-- `cosSqAngle` is symmetric in its two arguments. -/
theorem cosSqAngle_comm (u v : E) : cosSqAngle u v = cosSqAngle v u := by
  rw [cosSqAngle, cosSqAngle, real_inner_comm, mul_comm]

/-- `cosSqAngle` is nonnegative everywhere. -/
theorem cosSqAngle_nonneg (u v : E) : 0 ≤ cosSqAngle u v :=
  div_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _))

/-- By Cauchy--Schwarz, `cosSqAngle u v ≤ 1` for all `u, v : E`. -/
theorem cosSqAngle_le_one (u v : E) : cosSqAngle u v ≤ 1 := by
  rw [cosSqAngle]
  by_cases hden : ‖u‖ ^ 2 * ‖v‖ ^ 2 = 0
  · rw [hden, div_zero]
    exact zero_le_one
  · have hpos : 0 < ‖u‖ ^ 2 * ‖v‖ ^ 2 :=
      lt_of_le_of_ne (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (Ne.symm hden)
    rw [div_le_one hpos]
    have hcs : |⟪u, v⟫| ≤ |‖u‖ * ‖v‖| := by
      rw [abs_of_nonneg (mul_nonneg (norm_nonneg u) (norm_nonneg v))]
      exact abs_real_inner_le_norm u v
    simpa only [mul_pow] using sq_le_sq.mpr hcs

/-- For any nonzero vector `u ≠ 0`, `cosSqAngle u u = 1`. -/
@[simp, grind =]
theorem cosSqAngle_self {u : E} (hu : u ≠ 0) : cosSqAngle u u = 1 := by
  have hn : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  rw [cosSqAngle, real_inner_self_eq_norm_sq]
  field_simp [hn]

/-- Nonzero scalar rescaling in the first argument leaves `cosSqAngle` invariant. -/
theorem cosSqAngle_smul_left {c : ℝ} (hc : c ≠ 0) (u v : E) :
    cosSqAngle (c • u) v = cosSqAngle u v := by
  rw [cosSqAngle, cosSqAngle, real_inner_smul_left, norm_smul, Real.norm_eq_abs,
    mul_pow, mul_pow, sq_abs]
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  rw [mul_assoc, mul_div_mul_left _ _ hc2]

/-- Nonzero scalar rescaling in the second argument leaves `cosSqAngle` invariant. -/
theorem cosSqAngle_smul_right {c : ℝ} (hc : c ≠ 0) (u v : E) :
    cosSqAngle u (c • v) = cosSqAngle u v := by
  rw [cosSqAngle_comm, cosSqAngle_smul_left hc, cosSqAngle_comm]

/-- Negating the first argument leaves `cosSqAngle` invariant. -/
@[simp, grind =]
theorem cosSqAngle_neg_left (u v : E) : cosSqAngle (-u) v = cosSqAngle u v := by
  simpa using cosSqAngle_smul_left (c := -1) (by norm_num) u v

/-- Negating the second argument leaves `cosSqAngle` invariant. -/
@[simp, grind =]
theorem cosSqAngle_neg_right (u v : E) : cosSqAngle u (-v) = cosSqAngle u v := by
  simpa using cosSqAngle_smul_right (c := -1) (by norm_num) u v

/-- A linear isometry preserves `cosSqAngle`. -/
@[simp]
theorem LinearIsometry.cosSqAngle_map {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (f : E →ₗᵢ[ℝ] F) (u v : E) : cosSqAngle (f u) (f v) = cosSqAngle u v := by
  simp [cosSqAngle, f.inner_map_map, f.norm_map]

/-- Unconditional identity relating the squared norm of `(ℝ ∙ u).starProjection v` to
`cosSqAngle u v * ‖v‖ ^ 2`. -/
theorem norm_sq_starProjection_span_singleton (u v : E) :
    ‖(ℝ ∙ u).starProjection v‖ ^ 2 = cosSqAngle u v * ‖v‖ ^ 2 := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  · rcases eq_or_ne v 0 with rfl | hv
    · simp
    · rw [Submodule.starProjection_singleton, RCLike.ofReal_real_eq_id, id_eq,
        norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, div_pow, cosSqAngle]
      have hun : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
      have hvn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
      field_simp [hun, hvn]

/-- Unconditional identity expressing `cosSqAngle u v` as the squared-norm ratio
`‖(ℝ ∙ u).starProjection v‖ ^ 2 / ‖v‖ ^ 2`. -/
theorem cosSqAngle_eq_norm_sq_starProjection_div (u v : E) :
    cosSqAngle u v = ‖(ℝ ∙ u).starProjection v‖ ^ 2 / ‖v‖ ^ 2 := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · have hvn : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
    rw [norm_sq_starProjection_span_singleton, mul_div_cancel_right₀ _ hvn]

end CosineAngleAlgebra

/-! ### Part 2: Spherical Cosine-Angle Distributions and Cap Bounds -/

section CosineAngleProbability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Joint measurability of `cosSqAngle` on `E × E`. -/
@[fun_prop]
theorem measurable_cosSqAngle : Measurable fun p : E × E ↦ cosSqAngle p.1 p.2 := by
  unfold cosSqAngle
  fun_prop

/-- Under `stdGaussian E` in positive dimension, the origin has measure zero, so vectors are
almost surely nonzero. -/
private theorem ae_ne_zero_stdGaussian (hd : 0 < Module.finrank ℝ E) :
    ∀ᵐ x ∂stdGaussian E, x ≠ 0 := by
  have hlaw : HasLaw (fun x : E ↦ ‖x‖ ^ 2) (gammaMeasure ((Module.finrank ℝ E : ℝ) / 2) (1 / 2))
      (stdGaussian E) := by
    rw [← chiSquaredMeasure_eq_gammaMeasure (Nat.cast_pos.mpr hd)]
    exact ⟨by fun_prop, stdGaussian_map_norm_sq E⟩
  have hae_pos : ∀ᵐ y ∂(stdGaussian E).map (fun x : E ↦ ‖x‖ ^ 2), 0 < y := by
    rw [hlaw.map_eq]
    exact ae_pos_gammaMeasure _ _
  filter_upwards [(ae_map_iff (by fun_prop) measurableSet_Ioi).mp hae_pos] with x hx h0
  simp [h0] at hx

/-- In dimension `d ≥ 2`, the squared cosine angle `cosSqAngle (U ω) v` against any fixed nonzero
vector `v ≠ 0` follows `betaMeasure (1 / 2) ((d - 1) / 2)`. -/
theorem HasLaw.cosSqAngle_stdGaussian_right
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → E}
    (hU : HasLaw U (stdGaussian E) P) (hd : 2 ≤ Module.finrank ℝ E) {v : E} (hv : v ≠ 0) :
    HasLaw (fun ω ↦ cosSqAngle (U ω) v)
      (betaMeasure (1 / 2) (((Module.finrank ℝ E : ℝ) - 1) / 2)) P := by
  let _ : IsProbabilityMeasure P := hU.isProbabilityMeasure
  let e : sphere (0 : E) 1 :=
    ⟨NormedSpace.normalize v, mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize hv)⟩
  have hdir := (hU.sphereDirection_stdGaussian e).sq_inner_uniformSphereMeasure hd v
  have hv2_ne : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
  have hdiv_map :
      ((betaMeasure (1 / 2) (((Module.finrank ℝ E : ℝ) - 1) / 2)).map (fun x ↦ ‖v‖ ^ 2 * x)).map
        (fun y ↦ y / ‖v‖ ^ 2) =
      betaMeasure (1 / 2) (((Module.finrank ℝ E : ℝ) - 1) / 2) := by
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    have hcomp : ((fun y : ℝ ↦ y / ‖v‖ ^ 2) ∘ fun x : ℝ ↦ ‖v‖ ^ 2 * x) = id := by
      ext x
      exact mul_div_cancel_left₀ x hv2_ne
    rw [hcomp, Measure.map_id]
  have hlaw_dir : HasLaw (fun ω ↦ ⟪v, (sphereDirection e (U ω) : E)⟫ ^ 2 / ‖v‖ ^ 2)
      (betaMeasure (1 / 2) (((Module.finrank ℝ E : ℝ) - 1) / 2)) P :=
    (HasLaw.mk (by fun_prop) hdiv_map).fun_comp hdir
  have hae_ne : ∀ᵐ ω ∂P, U ω ≠ 0 := by
    have h0 := ae_ne_zero_stdGaussian (E := E) (by omega)
    rw [← hU.map_eq] at h0
    exact (ae_map_iff hU.aemeasurable (measurableSet_singleton 0).compl).mp h0
  refine hlaw_dir.congr ?_
  filter_upwards [hae_ne] with ω hω
  have hdecomp : U ω = ‖U ω‖ • (sphereDirection e (U ω) : E) :=
    (norm_smul_sphereDirection e (U ω)).symm
  have hnorm_dir : ‖(sphereDirection e (U ω) : E)‖ = 1 := norm_eq_of_mem_sphere _
  calc
    cosSqAngle (U ω) v = cosSqAngle (‖U ω‖ • (sphereDirection e (U ω) : E)) v := by rw [← hdecomp]
    _ = cosSqAngle (sphereDirection e (U ω) : E) v :=
      cosSqAngle_smul_left (norm_ne_zero_iff.mpr hω) _ v
    _ = ⟪v, (sphereDirection e (U ω) : E)⟫ ^ 2 / ‖v‖ ^ 2 := by
      rw [cosSqAngle, real_inner_comm, hnorm_dir, one_pow, one_mul]

/-- Symmetric companion to `HasLaw.cosSqAngle_stdGaussian_right` with the fixed nonzero vector in
the first argument. -/
theorem HasLaw.cosSqAngle_stdGaussian_left
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → E}
    (hU : HasLaw U (stdGaussian E) P) (hd : 2 ≤ Module.finrank ℝ E) {u : E} (hu : u ≠ 0) :
    HasLaw (fun ω ↦ cosSqAngle u (U ω))
      (betaMeasure (1 / 2) (((Module.finrank ℝ E : ℝ) - 1) / 2)) P := by
  simpa only [cosSqAngle_comm u] using hU.cosSqAngle_stdGaussian_right hd hu

/-- Trigonometric integral representation of the incomplete beta kernel at `sin α ^ 2` for
`d ≥ 2` and `α ∈ [0, π / 2]`. -/
private theorem integral_sin_sq_beta_kernel {d : ℕ} (hd : 2 ≤ d) {α : ℝ}
    (hα : α ∈ Icc (0 : ℝ) (π / 2)) :
    ∫ t in (0 : ℝ)..(sin α ^ 2),
        t ^ (((d : ℝ) - 1) / 2 - 1) * (1 - t) ^ ((1 / 2 : ℝ) - 1) =
      2 * ∫ θ in (0 : ℝ)..α, sin θ ^ (d - 2) := by
  rcases hα.1.eq_or_lt with rfl | hα0
  · simp
  set g : ℝ → ℝ := fun θ ↦ sin θ ^ 2
  set f : ℝ → ℝ := fun t ↦ t ^ (((d : ℝ) - 1) / 2 - 1) * (1 - t) ^ ((1 / 2 : ℝ) - 1)
  have hderiv : ∀ θ ∈ Ioo (0 : ℝ) α,
      HasDerivWithinAt g (2 * sin θ * cos θ) (Ioo 0 α) θ := by
    intro θ _
    have hd1 : HasDerivAt (fun θ ↦ sin θ ^ 2) (2 * sin θ ^ 1 * cos θ) θ :=
      (Real.hasDerivAt_sin θ).pow 2
    simpa only [pow_one] using hd1.hasDerivWithinAt
  have hinj : InjOn g (Ioo (0 : ℝ) α) := by
    intro θ₁ hθ₁ θ₂ hθ₂ heq
    have hs₁ : 0 ≤ sin θ₁ := sin_nonneg_of_nonneg_of_le_pi hθ₁.1.le (by linarith [hα.2, hθ₁.2])
    have hs₂ : 0 ≤ sin θ₂ := sin_nonneg_of_nonneg_of_le_pi hθ₂.1.le (by linarith [hα.2, hθ₂.2])
    have hsin_eq : sin θ₁ = sin θ₂ := by nlinarith
    exact strictMonoOn_sin.injOn
      ⟨by linarith [pi_pos, hθ₁.1], hθ₁.2.le.trans hα.2⟩
      ⟨by linarith [pi_pos, hθ₂.1], hθ₂.2.le.trans hα.2⟩ hsin_eq
  have himg : g '' Ioo (0 : ℝ) α = Ioo (0 : ℝ) (sin α ^ 2) := by
    apply Subset.antisymm
    · rintro _ ⟨θ, hθ, rfl⟩
      have hs0 : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hα.2, hθ.2])
      have hsα : sin θ < sin α :=
        strictMonoOn_sin ⟨by linarith [pi_pos, hθ.1], hθ.2.le.trans hα.2⟩
          ⟨by linarith [pi_pos], hα.2⟩ hθ.2
      exact ⟨pow_pos hs0 2, sq_lt_sq' (by linarith) hsα⟩
    · intro y hy
      have hy_sqrt_pos : 0 < √y := Real.sqrt_pos.mpr hy.1
      have hsinα_pos : 0 < sin α := sin_pos_of_pos_of_lt_pi hα0 (by linarith [hα.2, pi_pos])
      have hy_sqrt_lt : √y < sin α := by
        rw [← Real.sqrt_sq hsinα_pos.le]
        exact Real.sqrt_lt_sqrt hy.1.le hy.2
      refine ⟨arcsin (√y), ⟨arcsin_pos.mpr hy_sqrt_pos, ?_⟩, ?_⟩
      · have harcsin_sin : arcsin (sin α) = α :=
          arcsin_sin (by linarith [pi_pos]) hα.2
        rw [← harcsin_sin]
        exact arcsin_lt_arcsin (by linarith) hy_sqrt_lt (sin_le_one α)
      · dsimp [g]
        rw [sin_arcsin (by linarith) (hy_sqrt_lt.le.trans (sin_le_one α)),
          Real.sq_sqrt hy.1.le]
  have hcov := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioo hderiv hinj f
  rw [himg] at hcov
  have hcongr : ∀ θ ∈ Ioo (0 : ℝ) α,
      |2 * sin θ * cos θ| • f (g θ) = 2 * sin θ ^ (d - 2) := by
    intro θ hθ
    have hs_pos : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hα.2, hθ.2])
    have hc_pos : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos, hθ.1], hθ.2.trans_le hα.2⟩
    change |2 * sin θ * cos θ| *
      ((sin θ ^ 2) ^ (((d : ℝ) - 1) / 2 - 1) * (1 - sin θ ^ 2) ^ ((1 / 2 : ℝ) - 1)) = _
    have h1mc : 1 - sin θ ^ 2 = cos θ ^ 2 := by linarith [sin_sq_add_cos_sq θ]
    rw [abs_of_pos (by positivity), h1mc,
      ← Real.rpow_natCast (sin θ) 2, ← Real.rpow_natCast (cos θ) 2,
      ← Real.rpow_mul hs_pos.le, ← Real.rpow_mul hc_pos.le]
    have hexp1 : ((2 : ℕ) : ℝ) * (((d : ℝ) - 1) / 2 - 1) = (d : ℝ) - 3 := by push_cast; ring
    have hexp2 : ((2 : ℕ) : ℝ) * ((1 / 2 : ℝ) - 1) = -1 := by norm_num
    rw [hexp1, hexp2, Real.rpow_neg_one]
    have hsin_pow : sin θ * sin θ ^ ((d : ℝ) - 3) = sin θ ^ (d - 2) := by
      have hd2 : ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 := Nat.cast_sub hd
      rw [← Real.rpow_natCast (sin θ) (d - 2), hd2,
        show (d : ℝ) - 2 = 1 + ((d : ℝ) - 3) by ring, Real.rpow_add hs_pos, Real.rpow_one]
    calc
      2 * sin θ * cos θ * (sin θ ^ ((d : ℝ) - 3) * (cos θ)⁻¹)
          = 2 * (cos θ * (cos θ)⁻¹) * (sin θ * sin θ ^ ((d : ℝ) - 3)) := by ring
      _ = 2 * sin θ ^ (d - 2) := by rw [mul_inv_cancel₀ hc_pos.ne', mul_one, hsin_pow]
  have hsin_pos : 0 ≤ sin α ^ 2 := sq_nonneg _
  rw [intervalIntegral.integral_of_le hsin_pos, integral_Ioc_eq_integral_Ioo,
    show (fun x ↦ x ^ (((d : ℝ) - 1) / 2 - 1) * (1 - x) ^ ((1 / 2 : ℝ) - 1)) = f from rfl,
    hcov, setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hα0.le]

/-- Exact spherical-cap integral ratio for `regularizedIncompleteBeta ((d - 1) / 2) (1 / 2)
(sin α ^ 2)` when `d ≥ 2` and `α ∈ [0, π / 2]`. -/
private theorem regularizedIncompleteBeta_sin_sq_eq_div_integral_sin_pow
    {d : ℕ} (hd : 2 ≤ d) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) (π / 2)) :
    regularizedIncompleteBeta (((d : ℝ) - 1) / 2) (1 / 2) (sin α ^ 2) =
      (∫ θ in (0 : ℝ)..α, sin θ ^ (d - 2)) /
        (∫ θ in (0 : ℝ)..(π / 2), sin θ ^ (d - 2)) := by
  have ha : 0 < ((d : ℝ) - 1) / 2 := by
    have : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
    linarith
  have hmem : sin α ^ 2 ∈ Icc (0 : ℝ) 1 := ⟨sq_nonneg _, sin_sq_le_one α⟩
  have hfull := integral_sin_sq_beta_kernel hd ⟨(by positivity : (0 : ℝ) ≤ π / 2), le_rfl⟩
  rw [sin_pi_div_two, one_pow, integral_rpow_mul_one_sub_rpow ha (by norm_num)] at hfull
  rw [regularizedIncompleteBeta_def_of_mem_Icc ha (by norm_num) hmem,
    integral_sin_sq_beta_kernel hd hα, hfull,
    mul_div_mul_left _ _ (two_ne_zero : (2 : ℝ) ≠ 0)]

/-- Atomlessness of `betaMeasure α β` for positive parameters: closed and open upper tails agree. -/
private theorem betaMeasure_real_Ici_eq_Ioi {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (x : ℝ) :
    (betaMeasure α β).real (Ici x) = (betaMeasure α β).real (Ioi x) := by
  let _ : IsProbabilityMeasure (betaMeasure α β) := isProbabilityMeasureBeta hα hβ
  have h0 : betaMeasure α β {x} = 0 :=
    (Measure.continuousAt_cdf_iff (betaMeasure α β) x).mp
      (continuous_cdf_betaMeasure hα hβ).continuousAt
  exact measureReal_congr (Ioi_ae_eq_Ici' h0).symm

/-- Ambient-space upper tail bound on `cosSqAngle (U ω) v ≥ γ ^ 2` for `2 ≤ finrank ℝ E`:
holds unconditionally for every `v : E` (including `v = 0`) and `γ ∈ [0, 1]`. -/
theorem HasLaw.measureReal_cosSqAngle_ge_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → E}
    (hU : HasLaw U (stdGaussian E) P) (hd : 2 ≤ Module.finrank ℝ E)
    (v : E) {γ : ℝ} (hγ : γ ∈ Icc (0 : ℝ) 1) :
    P.real {ω | γ ^ 2 ≤ cosSqAngle (U ω) v} ≤
      2 * (arccos γ) ^ (Module.finrank ℝ E - 1) := by
  let _ : IsProbabilityMeasure P := hU.isProbabilityMeasure
  set d := Module.finrank ℝ E
  rcases eq_or_ne v 0 with rfl | hv
  · simp only [cosSqAngle_zero_right]
    rcases hγ.1.eq_or_lt with rfl | hγ0
    · rw [arccos_zero]
      have hpi2 : 1 ≤ π / 2 := by linarith [Real.two_le_pi]
      have hpow : 1 ≤ (π / 2) ^ (d - 1) := one_le_pow₀ hpi2
      calc
        P.real _ ≤ 1 := (measureReal_mono (subset_univ _)).trans_eq probReal_univ
        _ ≤ 2 * (π / 2) ^ (d - 1) := by linarith
    · have hemp : {ω : Ω | γ ^ 2 ≤ (0 : ℝ)} = ∅ := by
        ext ω
        simp [not_le.mpr (pow_pos hγ0 2)]
      rw [hemp, measureReal_empty]
      have harc : 0 ≤ arccos γ := arccos_nonneg γ
      positivity
  · have hlaw := hU.cosSqAngle_stdGaussian_right hd hv
    have hb_pos : 0 < ((d : ℝ) - 1) / 2 := by
      have : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
      linarith
    have hprob : P.real {ω | γ ^ 2 ≤ cosSqAngle (U ω) v} =
        regularizedIncompleteBeta (((d : ℝ) - 1) / 2) (1 / 2) (1 - γ ^ 2) := by
      rw [hlaw.measureReal_eq (p := fun y ↦ γ ^ 2 ≤ y) measurableSet_Ici]
      change (betaMeasure (1 / 2) (((d : ℝ) - 1) / 2)).real (Ici (γ ^ 2)) = _
      rw [betaMeasure_real_Ici_eq_Ioi (by norm_num) hb_pos,
        measureReal_Ioi_betaMeasure (by norm_num) hb_pos,
        regularizedIncompleteBeta_symm hb_pos (by norm_num) (1 - γ ^ 2)]
      ring_nf
    set φ : ℝ := arccos γ
    have hφ_mem : φ ∈ Icc (0 : ℝ) (π / 2) :=
      ⟨arccos_nonneg γ, arccos_le_pi_div_two.mpr hγ.1⟩
    have hsin_φ : sin φ ^ 2 = 1 - γ ^ 2 := by
      dsimp [φ]
      rw [sin_arccos, Real.sq_sqrt (by nlinarith [hγ.1, hγ.2])]
    rw [hprob, ← hsin_φ, regularizedIncompleteBeta_sin_sq_eq_div_integral_sin_pow hd hφ_mem]
    set k : ℕ := d - 2
    have hk1 : k + 1 = d - 1 := by omega
    have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
    have hnum_le : (∫ θ in (0 : ℝ)..φ, sin θ ^ k) ≤ φ ^ (d - 1) / ((d : ℝ) - 1) := by
      have hint1 : IntervalIntegrable (fun θ ↦ sin θ ^ k) volume 0 φ :=
        (continuous_sin.pow k).intervalIntegrable _ _
      have hint2 : IntervalIntegrable (fun θ ↦ θ ^ k) volume 0 φ :=
        (continuous_pow k).intervalIntegrable _ _
      have hle : (∫ θ in (0 : ℝ)..φ, sin θ ^ k) ≤ ∫ θ in (0 : ℝ)..φ, θ ^ k := by
        refine intervalIntegral.integral_mono_on hφ_mem.1 hint1 hint2 fun θ hθ ↦ ?_
        have hs0 : 0 ≤ sin θ :=
          sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, hφ_mem.2, pi_pos])
        exact pow_le_pow_left₀ hs0 (sin_le hθ.1) k
      rw [integral_pow, zero_pow (Nat.succ_ne_zero k), sub_zero, hk1] at hle
      have hcast_k : ((k : ℝ) + 1) = (d : ℝ) - 1 := by
        have : ((k + 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [hk1, hcast]
        push_cast at this
        exact this
      rwa [hcast_k] at hle
    have hden_ge : π / (2 * ((d : ℝ) - 1)) ≤ ∫ θ in (0 : ℝ)..(π / 2), sin θ ^ k := by
      have hint1 : IntervalIntegrable (fun θ : ℝ ↦ ((2 / π) * θ) ^ k) volume 0 (π / 2) :=
        ((continuous_const.mul continuous_id).pow k).intervalIntegrable _ _
      have hint2 : IntervalIntegrable (fun θ ↦ sin θ ^ k) volume 0 (π / 2) :=
        (continuous_sin.pow k).intervalIntegrable _ _
      have hle : (∫ θ in (0 : ℝ)..(π / 2), ((2 / π) * θ) ^ k) ≤
          ∫ θ in (0 : ℝ)..(π / 2), sin θ ^ k := by
        refine intervalIntegral.integral_mono_on (by positivity) hint1 hint2 fun θ hθ ↦ ?_
        have hjordan : (2 / π) * θ ≤ sin θ := by
          simpa [div_mul_eq_mul_div, mul_comm] using mul_le_sin hθ.1 hθ.2
        have hnn : 0 ≤ (2 / π) * θ := mul_nonneg (by positivity) hθ.1
        exact pow_le_pow_left₀ hnn hjordan k
      have heval : (∫ θ in (0 : ℝ)..(π / 2), ((2 / π) * θ) ^ k) = π / (2 * ((d : ℝ) - 1)) := by
        simp_rw [mul_pow]
        rw [intervalIntegral.integral_const_mul, integral_pow,
          zero_pow (Nat.succ_ne_zero k), sub_zero]
        have hcast_k : ((k : ℝ) + 1) = (d : ℝ) - 1 := by
          have : ((k + 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [hk1, hcast]
          push_cast at this
          exact this
        have hcancel : (2 / π) ^ k * (π / 2) ^ (k + 1) = π / 2 := by
          rw [pow_succ, ← mul_assoc, ← mul_pow,
            show (2 / π) * (π / 2) = (1 : ℝ) by field_simp [pi_ne_zero], one_pow, one_mul]
        rw [← mul_div_assoc, hcancel, hcast_k, div_div]
      linarith
    have hd1_pos : 0 < (d : ℝ) - 1 := by
      have : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
      linarith
    have hden_pos : 0 < π / (2 * ((d : ℝ) - 1)) := by positivity
    have hnum_nn : 0 ≤ φ ^ (d - 1) / ((d : ℝ) - 1) := div_nonneg (pow_nonneg hφ_mem.1 _) hd1_pos.le
    calc
      (∫ θ in (0 : ℝ)..φ, sin θ ^ k) / (∫ θ in (0 : ℝ)..(π / 2), sin θ ^ k)
          ≤ (φ ^ (d - 1) / ((d : ℝ) - 1)) / (π / (2 * ((d : ℝ) - 1))) :=
            div_le_div₀ hnum_nn hnum_le hden_pos hden_ge
      _ = (2 / π) * φ ^ (d - 1) := by
            field_simp [pi_ne_zero, hd1_pos.ne']
      _ ≤ 2 * φ ^ (d - 1) := by
            have h2pi : 2 / π ≤ 2 := div_le_self (by norm_num) (by linarith [Real.two_le_pi])
            exact mul_le_mul_of_nonneg_right h2pi (pow_nonneg hφ_mem.1 _)

/-- **Projected Gaussian Cosine-Angle Upper Tail Bound**:
for `U ~ N(0, I_E)`, any subspace `K` with `2 ≤ finrank Kᗮ`, any vector `x : E` (including
`Kᗮ.starProjection x = 0`), and `γ ∈ [0, 1]`,
`P.real {ω | γ ^ 2 ≤ cosSqAngle (Kᗮ.starProjection (U ω)) (Kᗮ.starProjection x)} ≤
  2 * (arccos γ) ^ (finrank Kᗮ - 1)`. -/
theorem HasLaw.measureReal_cosSqAngle_starProjection_ge_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → E}
    (hU : HasLaw U (stdGaussian E) P) {K : Submodule ℝ E}
    (hd : 2 ≤ Module.finrank ℝ ↥(Kᗮ)) (x : E) {γ : ℝ} (hγ : γ ∈ Icc (0 : ℝ) 1) :
    P.real {ω | γ ^ 2 ≤ cosSqAngle (Kᗮ.starProjection (U ω)) (Kᗮ.starProjection x)} ≤
      2 * (arccos γ) ^ (Module.finrank ℝ ↥(Kᗮ) - 1) := by
  have hiso : ∀ y z : E,
      cosSqAngle (Kᗮ.starProjection y) (Kᗮ.starProjection z) =
        cosSqAngle (Kᗮ.orthogonalProjectionOnto y) (Kᗮ.orthogonalProjectionOnto z) :=
    fun y z ↦ Kᗮ.subtypeₗᵢ.cosSqAngle_map _ _
  simp_rw [hiso]
  exact (hU.orthogonalProjectionOnto_stdGaussian Kᗮ).measureReal_cosSqAngle_ge_le hd
    (Kᗮ.orthogonalProjectionOnto x) hγ

/-- Joint product law of `(U, fun b ↦ cosSqAngle (V b) U)` when `U` and `(V b)_{b : κ}` have
product standard Gaussian law in dimension `d ≥ 2`. -/
private theorem map_prod_pi_cosSqAngle_stdGaussian
    {κ : Type*} [Fintype κ] (hd : 2 ≤ Module.finrank ℝ E) :
    ((stdGaussian E).prod (Measure.pi fun _ : κ ↦ stdGaussian E)).map
        (fun p : E × (κ → E) ↦ (p.1, fun b : κ ↦ cosSqAngle (p.2 b) p.1)) =
      (stdGaussian E).prod
        (Measure.pi fun _ : κ ↦
          betaMeasure (1 / 2) (((Module.finrank ℝ E : ℝ) - 1) / 2)) := by
  set μ := stdGaussian E
  set ν := betaMeasure (1 / 2) (((Module.finrank ℝ E : ℝ) - 1) / 2)
  have hb_pos : 0 < ((Module.finrank ℝ E : ℝ) - 1) / 2 := by
    have : (1 : ℝ) < Module.finrank ℝ E := by exact_mod_cast (by omega : 1 < Module.finrank ℝ E)
    linarith
  let _ : IsProbabilityMeasure ν := isProbabilityMeasureBeta (by norm_num) hb_pos
  set Φ : E × (κ → E) → E × (κ → ℝ) := fun p ↦ (p.1, fun b ↦ cosSqAngle (p.2 b) p.1)
  have hΦ : Measurable Φ := by fun_prop
  refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
  rw [Measure.map_apply hΦ (hs.prod ht), Measure.prod_apply (hΦ (hs.prod ht))]
  have hae : ∀ᵐ u ∂μ, (Measure.pi fun _ : κ ↦ μ) (Prod.mk u ⁻¹' (Φ ⁻¹' (s ×ˢ t))) =
      s.indicator (fun _ ↦ (Measure.pi fun _ : κ ↦ ν) t) u := by
    filter_upwards [ae_ne_zero_stdGaussian (E := E) (by omega)] with u hu
    by_cases hus : u ∈ s
    · have hpre : Prod.mk u ⁻¹' (Φ ⁻¹' (s ×ˢ t)) =
          (fun v : κ → E ↦ fun b : κ ↦ cosSqAngle (v b) u) ⁻¹' t := by
        ext v
        simp [Φ, hus]
      rw [hpre, indicator_of_mem hus]
      have hmap_u : ∀ _ : κ, μ.map (fun z : E ↦ cosSqAngle z u) = ν := fun _ ↦
        ((HasLaw.mk aemeasurable_id Measure.map_id).cosSqAngle_stdGaussian_right hd hu).map_eq
      have hmeas_u : ∀ _ : κ, AEMeasurable (fun z : E ↦ cosSqAngle z u) μ := fun _ ↦
        (by fun_prop : Measurable fun z : E ↦ cosSqAngle z u).aemeasurable
      have hpi : (Measure.pi fun _ : κ ↦ μ).map
          (fun v : κ → E ↦ fun b : κ ↦ cosSqAngle (v b) u) = Measure.pi fun _ : κ ↦ ν := by
        rw [Measure.pi_map_pi hmeas_u, funext hmap_u]
      rw [← Measure.map_apply (by fun_prop) ht, hpi]
    · have hpre : Prod.mk u ⁻¹' (Φ ⁻¹' (s ×ˢ t)) = ∅ := by
        ext v
        simp [Φ, hus]
      rw [hpre, measure_empty, indicator_of_notMem hus]
  rw [lintegral_congr_ae hae, lintegral_indicator_const hs, mul_comm]

/-- Joint product law of `(U₁, cosSqAngle U₁ U₂)` for independent standard Gaussian vectors
`U₁, U₂` on `E` in dimension `d ≥ 2`. -/
private theorem map_prod_cosSqAngle_stdGaussian (hd : 2 ≤ Module.finrank ℝ E) :
    ((stdGaussian E).prod (stdGaussian E)).map
        (fun p : E × E ↦ (p.1, cosSqAngle p.1 p.2)) =
      (stdGaussian E).prod (betaMeasure (1 / 2) (((Module.finrank ℝ E : ℝ) - 1) / 2)) := by
  set μ := stdGaussian E
  set ν := betaMeasure (1 / 2) (((Module.finrank ℝ E : ℝ) - 1) / 2)
  have hb_pos : 0 < ((Module.finrank ℝ E : ℝ) - 1) / 2 := by
    have : (1 : ℝ) < Module.finrank ℝ E := by exact_mod_cast (by omega : 1 < Module.finrank ℝ E)
    linarith
  let _ : IsProbabilityMeasure ν := isProbabilityMeasureBeta (by norm_num) hb_pos
  set Φ : E × E → E × ℝ := fun p ↦ (p.1, cosSqAngle p.1 p.2)
  have hΦ : Measurable Φ := by fun_prop
  refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
  rw [Measure.map_apply hΦ (hs.prod ht), Measure.prod_apply (hΦ (hs.prod ht))]
  have hae : ∀ᵐ u ∂μ, μ (Prod.mk u ⁻¹' (Φ ⁻¹' (s ×ˢ t))) = s.indicator (fun _ ↦ ν t) u := by
    filter_upwards [ae_ne_zero_stdGaussian (E := E) (by omega)] with u hu
    by_cases hus : u ∈ s
    · have hpre : Prod.mk u ⁻¹' (Φ ⁻¹' (s ×ˢ t)) = (fun z : E ↦ cosSqAngle u z) ⁻¹' t := by
        ext z
        simp [Φ, hus]
      have hmap_u : μ.map (fun z : E ↦ cosSqAngle u z) = ν :=
        ((HasLaw.mk aemeasurable_id Measure.map_id).cosSqAngle_stdGaussian_left hd hu).map_eq
      rw [hpre, indicator_of_mem hus, ← Measure.map_apply (by fun_prop) ht, hmap_u]
    · have hpre : Prod.mk u ⁻¹' (Φ ⁻¹' (s ×ˢ t)) = ∅ := by
        ext z
        simp [Φ, hus]
      rw [hpre, measure_empty, indicator_of_notMem hus]
  rw [lintegral_congr_ae hae, lintegral_indicator_const hs, mul_comm]

/-- For independent standard Gaussian vectors `U₁, U₂` on `E` (`2 ≤ finrank ℝ E`),
`cosSqAngle (U₁ ω) (U₂ ω)` follows `betaMeasure (1 / 2) ((finrank ℝ E - 1) / 2)`. -/
theorem HasLaw.cosSqAngle_of_indep_stdGaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U₁ U₂ : Ω → E}
    (hU₁ : HasLaw U₁ (stdGaussian E) P) (hU₂ : HasLaw U₂ (stdGaussian E) P)
    (hindep : IndepFun U₁ U₂ P) (hd : 2 ≤ Module.finrank ℝ E) :
    HasLaw (fun ω ↦ cosSqAngle (U₁ ω) (U₂ ω))
      (betaMeasure (1 / 2) (((Module.finrank ℝ E : ℝ) - 1) / 2)) P := by
  let _ : IsProbabilityMeasure P := hU₁.isProbabilityMeasure
  have hb_pos : 0 < ((Module.finrank ℝ E : ℝ) - 1) / 2 := by
    have : (1 : ℝ) < Module.finrank ℝ E := by exact_mod_cast (by omega : 1 < Module.finrank ℝ E)
    linarith
  let _ := isProbabilityMeasureBeta (by norm_num : (0 : ℝ) < 1 / 2) hb_pos
  have hjoint := (HasLaw.mk (by fun_prop) (map_prod_cosSqAngle_stdGaussian (E := E) hd)).fun_comp
    (hindep.hasLaw_prod hU₁ hU₂)
  exact (MeasureTheory.measurePreserving_snd (μ := stdGaussian E)
    (ν := betaMeasure (1 / 2) (((Module.finrank ℝ E : ℝ) - 1) / 2))).hasLaw.fun_comp hjoint

/-- **Spherical Angle Independence (`HasLaw.indepFun_cosSqAngle_stdGaussian`)**:
for independent `U₁, U₂ ~ N(0, I_E)` in dimension `d ≥ 2`, `cosSqAngle (U₁ ω) (U₂ ω)` is
independent of `U₁`. -/
theorem HasLaw.indepFun_cosSqAngle_stdGaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U₁ U₂ : Ω → E}
    (hU₁ : HasLaw U₁ (stdGaussian E) P) (hU₂ : HasLaw U₂ (stdGaussian E) P)
    (hindep : IndepFun U₁ U₂ P) (hd : 2 ≤ Module.finrank ℝ E) :
    IndepFun (fun ω ↦ cosSqAngle (U₁ ω) (U₂ ω)) U₁ P := by
  let _ : IsProbabilityMeasure P := hU₁.isProbabilityMeasure
  have hb_pos : 0 < ((Module.finrank ℝ E : ℝ) - 1) / 2 := by
    have : (1 : ℝ) < Module.finrank ℝ E := by exact_mod_cast (by omega : 1 < Module.finrank ℝ E)
    linarith
  let _ := isProbabilityMeasureBeta (by norm_num : (0 : ℝ) < 1 / 2) hb_pos
  have hjoint := (HasLaw.mk (by fun_prop) (map_prod_cosSqAngle_stdGaussian (E := E) hd)).fun_comp
    (hindep.hasLaw_prod hU₁ hU₂)
  exact ((indepFun_iff_hasLaw_prodMk_prod hU₁
    (hU₁.cosSqAngle_of_indep_stdGaussian hU₂ hindep hd)).2 hjoint).symm

/-- Integral representation of `P.real {ω | 1 - γ ^ 2 < cosSqAngle (U₁ ω) (U₂ ω)}` in terms of
`∫ θ in 0..(arcsin γ), sin θ ^ (d - 2)` for `d ≥ 2` and `γ ∈ [0, 1]`. -/
private theorem HasLaw.measureReal_cosSqAngle_gt_eq_div_integral_sin_pow
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U₁ U₂ : Ω → E}
    (hU₁ : HasLaw U₁ (stdGaussian E) P) (hU₂ : HasLaw U₂ (stdGaussian E) P)
    (hindep : IndepFun U₁ U₂ P) (hd : 2 ≤ Module.finrank ℝ E)
    {γ : ℝ} (hγ : γ ∈ Icc (0 : ℝ) 1) :
    P.real {ω | 1 - γ ^ 2 < cosSqAngle (U₁ ω) (U₂ ω)} =
      (∫ θ in (0 : ℝ)..(arcsin γ), sin θ ^ (Module.finrank ℝ E - 2)) /
        (∫ θ in (0 : ℝ)..(π / 2), sin θ ^ (Module.finrank ℝ E - 2)) := by
  set d := Module.finrank ℝ E
  have hlaw := hU₁.cosSqAngle_of_indep_stdGaussian hU₂ hindep hd
  have hb_pos : 0 < ((d : ℝ) - 1) / 2 := by
    have : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
    linarith
  have hprob : P.real {ω | 1 - γ ^ 2 < cosSqAngle (U₁ ω) (U₂ ω)} =
      regularizedIncompleteBeta (((d : ℝ) - 1) / 2) (1 / 2) (γ ^ 2) := by
    rw [hlaw.measureReal_eq (p := fun y ↦ 1 - γ ^ 2 < y) measurableSet_Ioi]
    change (betaMeasure (1 / 2) (((d : ℝ) - 1) / 2)).real (Ioi (1 - γ ^ 2)) = _
    rw [measureReal_Ioi_betaMeasure (by norm_num) hb_pos,
      regularizedIncompleteBeta_symm hb_pos (by norm_num) (γ ^ 2)]
  have hψ_mem : arcsin γ ∈ Icc (0 : ℝ) (π / 2) :=
    ⟨arcsin_nonneg.mpr hγ.1, arcsin_le_pi_div_two γ⟩
  have hsin_ψ : sin (arcsin γ) ^ 2 = γ ^ 2 := by
    rw [sin_arcsin (by linarith [hγ.1]) hγ.2]
  rw [hprob, ← hsin_ψ, regularizedIncompleteBeta_sin_sq_eq_div_integral_sin_pow hd hψ_mem]

/-- In dimension `d = 2`, `P.real {ω | 1 - γ ^ 2 < cosSqAngle (U₁ ω) (U₂ ω)} = (2 / π) * arcsin γ`
for every `γ ∈ [0, 1]`. -/
theorem HasLaw.measureReal_cosSqAngle_gt_eq_two_div_pi_mul_arcsin
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U₁ U₂ : Ω → E}
    (hU₁ : HasLaw U₁ (stdGaussian E) P) (hU₂ : HasLaw U₂ (stdGaussian E) P)
    (hindep : IndepFun U₁ U₂ P) (hd : Module.finrank ℝ E = 2)
    {γ : ℝ} (hγ : γ ∈ Icc (0 : ℝ) 1) :
    P.real {ω | 1 - γ ^ 2 < cosSqAngle (U₁ ω) (U₂ ω)} = (2 / π) * arcsin γ := by
  rw [hU₁.measureReal_cosSqAngle_gt_eq_div_integral_sin_pow hU₂ hindep (by omega) hγ, hd]
  simp only [Nat.sub_self, pow_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    mul_one]
  field_simp [pi_ne_zero]

/-- Concavity lower bound `(γ / arcsin γ) * θ ≤ sin θ` on `[0, arcsin γ]` for `0 < γ ≤ 1`. -/
private theorem mul_div_arcsin_le_sin {γ θ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ arcsin γ) :
    (γ / arcsin γ) * θ ≤ sin θ := by
  have hψ_pos : 0 < arcsin γ := arcsin_pos.mpr hγ₀
  have hψ_le_pi : arcsin γ ≤ π := (arcsin_le_pi_div_two γ).trans (by linarith [pi_pos])
  set s : ℝ := θ / arcsin γ
  have hs0 : 0 ≤ s := div_nonneg hθ₀ hψ_pos.le
  have hs1 : 0 ≤ 1 - s := sub_nonneg.mpr ((div_le_one hψ_pos).mpr hθ₁)
  have hconc := strictConcaveOn_sin_Icc.concaveOn.2
    (⟨le_rfl, pi_pos.le⟩ : (0 : ℝ) ∈ Icc 0 π) ⟨hψ_pos.le, hψ_le_pi⟩ hs1 hs0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, sin_zero, sin_arcsin (by linarith) hγ₁] at hconc
  have hθ_eq : s * arcsin γ = θ := div_mul_cancel₀ θ hψ_pos.ne'
  have hval_eq : s * γ = (γ / arcsin γ) * θ := by dsimp [s]; ring
  rwa [hθ_eq, hval_eq] at hconc

/-- Strict concavity lower bound `(γ / arcsin γ) * θ < sin θ` on `(0, arcsin γ)` for
`γ ∈ (0, 1)`. -/
private theorem mul_div_arcsin_lt_sin {γ θ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 1)
    (hθ : θ ∈ Ioo (0 : ℝ) (arcsin γ)) :
    (γ / arcsin γ) * θ < sin θ := by
  have hψ_pos : 0 < arcsin γ := arcsin_pos.mpr hγ.1
  have hψ_le_pi : arcsin γ ≤ π := (arcsin_le_pi_div_two γ).trans (by linarith [pi_pos])
  set s : ℝ := θ / arcsin γ
  have hs0 : 0 < s := div_pos hθ.1 hψ_pos
  have hs1 : 0 < 1 - s := sub_pos.mpr ((div_lt_one hψ_pos).mpr hθ.2)
  have hconc := strictConcaveOn_sin_Icc.2
    (⟨le_rfl, pi_pos.le⟩ : (0 : ℝ) ∈ Icc 0 π) ⟨hψ_pos.le, hψ_le_pi⟩ hψ_pos.ne hs1 hs0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, sin_zero,
    sin_arcsin (by linarith [hγ.1]) hγ.2.le] at hconc
  have hθ_eq : s * arcsin γ = θ := div_mul_cancel₀ θ hψ_pos.ne'
  have hval_eq : s * γ = (γ / arcsin γ) * θ := by dsimp [s]; ring
  rwa [hθ_eq, hval_eq] at hconc

/-- Exact evaluation of `∫ θ in 0..ψ, ((γ / ψ) * θ) ^ (d - 2)` for `d ≥ 2` and `0 < ψ`. -/
private theorem integral_mul_div_pow_eq {d : ℕ} (hd : 2 ≤ d) {γ ψ : ℝ} (hψ : 0 < ψ) :
    (∫ θ in (0 : ℝ)..ψ, ((γ / ψ) * θ) ^ (d - 2)) = γ ^ (d - 2) * ψ / ((d : ℝ) - 1) := by
  set k : ℕ := d - 2
  have hk1 : k + 1 = d - 1 := by omega
  have hcast : ((k : ℝ) + 1) = (d : ℝ) - 1 := by
    have : ((k + 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [hk1, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
    push_cast at this
    exact this
  simp_rw [mul_pow]
  rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero k), sub_zero]
  have hcancel : (γ / ψ) ^ k * ψ ^ (k + 1) = γ ^ k * ψ := by
    rw [pow_succ, ← mul_assoc, ← mul_pow, div_mul_cancel₀ γ hψ.ne']
  rw [← mul_div_assoc, hcancel, hcast]

/-- Universal lower bound valid for every dimension `2 ≤ finrank ℝ E` and `γ ∈ [0, 1]`, with the
sharp planar constant `2 / π`. -/
theorem HasLaw.two_div_pi_mul_le_measureReal_cosSqAngle_gt_of_indep
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U₁ U₂ : Ω → E}
    (hU₁ : HasLaw U₁ (stdGaussian E) P) (hU₂ : HasLaw U₂ (stdGaussian E) P)
    (hindep : IndepFun U₁ U₂ P) (hd : 2 ≤ Module.finrank ℝ E)
    {γ : ℝ} (hγ : γ ∈ Icc (0 : ℝ) 1) :
    (2 / π) * (γ ^ (Module.finrank ℝ E - 1) / ((Module.finrank ℝ E : ℝ) - 1)) ≤
      P.real {ω | 1 - γ ^ 2 < cosSqAngle (U₁ ω) (U₂ ω)} := by
  set d := Module.finrank ℝ E
  rcases hγ.1.eq_or_lt with rfl | hγ0
  · rw [zero_pow (by omega : d - 1 ≠ 0), zero_div, mul_zero]
    exact measureReal_nonneg
  rw [hU₁.measureReal_cosSqAngle_gt_eq_div_integral_sin_pow hU₂ hindep hd hγ]
  set k : ℕ := d - 2
  set ψ : ℝ := arcsin γ
  have hψ_pos : 0 < ψ := arcsin_pos.mpr hγ0
  have hnum_ge : γ ^ k * ψ / ((d : ℝ) - 1) ≤ ∫ θ in (0 : ℝ)..ψ, sin θ ^ k := by
    rw [← integral_mul_div_pow_eq hd hψ_pos]
    refine intervalIntegral.integral_mono_on hψ_pos.le
      (((continuous_const.mul continuous_id).pow k).intervalIntegrable _ _)
      ((continuous_sin.pow k).intervalIntegrable _ _) fun θ hθ ↦ ?_
    have hnn : 0 ≤ (γ / ψ) * θ := mul_nonneg (div_nonneg hγ0.le hψ_pos.le) hθ.1
    exact pow_le_pow_left₀ hnn (mul_div_arcsin_le_sin hγ0 hγ.2 hθ.1 hθ.2) k
  have hden_le : (∫ θ in (0 : ℝ)..(π / 2), sin θ ^ k) ≤ π / 2 := by
    have hle := intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ π / 2)
      ((continuous_sin.pow k).intervalIntegrable (μ := volume) 0 (π / 2))
      (intervalIntegrable_const (μ := volume) (c := (1 : ℝ))) fun θ hθ ↦
        pow_le_one₀ (sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, pi_pos]))
          (sin_le_one θ)
    simpa using hle
  have hden_pos : 0 < ∫ θ in (0 : ℝ)..(π / 2), sin θ ^ k :=
    intervalIntegral.integral_pos (by positivity) (continuous_sin.pow k).continuousOn
      (fun θ hθ ↦ pow_nonneg (sin_nonneg_of_nonneg_of_le_pi hθ.1.le (by linarith [hθ.2, pi_pos])) k)
      ⟨π / 4, ⟨by positivity, by linarith [pi_pos]⟩,
        pow_pos (sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])) k⟩
  have hγ_le_ψ : γ ≤ ψ := by
    calc
      γ = arcsin (sin γ) :=
        (arcsin_sin (by linarith [pi_pos]) (hγ.2.trans (by linarith [Real.two_le_pi]))).symm
      _ ≤ arcsin γ := arcsin_le_arcsin (sin_le hγ0.le)
  have hgk_ψ : γ ^ (d - 1) ≤ γ ^ k * ψ := by
    have hd1 : d - 1 = k + 1 := by omega
    rw [hd1, pow_succ]
    exact mul_le_mul_of_nonneg_left hγ_le_ψ (pow_nonneg hγ0.le k)
  have hd1_pos : 0 < (d : ℝ) - 1 := by
    have : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
    linarith
  have hnum_nn : 0 ≤ γ ^ k * ψ / ((d : ℝ) - 1) :=
    div_nonneg (mul_nonneg (pow_nonneg hγ0.le k) hψ_pos.le) hd1_pos.le
  calc
    (2 / π) * (γ ^ (d - 1) / ((d : ℝ) - 1))
        ≤ (2 / π) * (γ ^ k * ψ / ((d : ℝ) - 1)) := by gcongr
    _ = (γ ^ k * ψ / ((d : ℝ) - 1)) / (π / 2) := by field_simp [pi_ne_zero]
    _ ≤ (∫ θ in (0 : ℝ)..ψ, sin θ ^ k) / (∫ θ in (0 : ℝ)..(π / 2), sin θ ^ k) :=
          div_le_div₀ (hnum_nn.trans hnum_ge) hnum_ge hden_pos hden_le

/-- **Strict `arcsin` Spherical-Cap Lower Bound (`3 ≤ finrank ℝ E`)**:
for independent `U₁, U₂ ~ N(0, I_E)` in dimension `d ≥ 3` and `γ ∈ (0, 1)`,
`γ ^ (d - 2) * arcsin γ / (d - 1) < P.real {ω | 1 - γ ^ 2 < cosSqAngle (U₁ ω) (U₂ ω)}`. -/
theorem HasLaw.lt_measureReal_cosSqAngle_gt_of_indep
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U₁ U₂ : Ω → E}
    (hU₁ : HasLaw U₁ (stdGaussian E) P) (hU₂ : HasLaw U₂ (stdGaussian E) P)
    (hindep : IndepFun U₁ U₂ P) (hd : 3 ≤ Module.finrank ℝ E)
    {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 1) :
    γ ^ (Module.finrank ℝ E - 2) * arcsin γ / ((Module.finrank ℝ E : ℝ) - 1) <
      P.real {ω | 1 - γ ^ 2 < cosSqAngle (U₁ ω) (U₂ ω)} := by
  set d := Module.finrank ℝ E
  rw [hU₁.measureReal_cosSqAngle_gt_eq_div_integral_sin_pow hU₂ hindep (by omega)
    ⟨hγ.1.le, hγ.2.le⟩]
  set k : ℕ := d - 2
  set ψ : ℝ := arcsin γ
  have hψ_pos : 0 < ψ := arcsin_pos.mpr hγ.1
  have hnum_lt : γ ^ k * ψ / ((d : ℝ) - 1) < ∫ θ in (0 : ℝ)..ψ, sin θ ^ k := by
    rw [← integral_mul_div_pow_eq (by omega : 2 ≤ d) hψ_pos]
    refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hψ_pos
      ((continuous_const.mul continuous_id).pow k).continuousOn
      (continuous_sin.pow k).continuousOn
      (fun θ hθ ↦ pow_le_pow_left₀ (mul_nonneg (div_nonneg hγ.1.le hψ_pos.le) hθ.1.le)
        (mul_div_arcsin_le_sin hγ.1 hγ.2.le hθ.1.le hθ.2) k)
      ⟨ψ / 2, ⟨by linarith, by linarith⟩, ?_⟩
    have hnn : 0 ≤ (γ / ψ) * (ψ / 2) := mul_nonneg (div_nonneg hγ.1.le hψ_pos.le) (by linarith)
    exact pow_lt_pow_left₀ (mul_div_arcsin_lt_sin hγ ⟨by linarith, by linarith⟩) hnn (by omega)
  have hden_le_one : (∫ θ in (0 : ℝ)..(π / 2), sin θ ^ k) ≤ 1 := by
    have hle : (∫ θ in (0 : ℝ)..(π / 2), sin θ ^ k) ≤ ∫ θ in (0 : ℝ)..(π / 2), sin θ := by
      refine intervalIntegral.integral_mono_on (by positivity)
        ((continuous_sin.pow k).intervalIntegrable _ _)
        (continuous_sin.intervalIntegrable _ _) fun θ hθ ↦ ?_
      have hs0 : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, pi_pos])
      exact pow_le_of_le_one hs0 (sin_le_one θ) (by omega)
    rw [integral_sin, cos_zero, cos_pi_div_two, sub_zero] at hle
    exact hle
  have hden_pos : 0 < ∫ θ in (0 : ℝ)..(π / 2), sin θ ^ k :=
    intervalIntegral.integral_pos (by positivity) (continuous_sin.pow k).continuousOn
      (fun θ hθ ↦ pow_nonneg (sin_nonneg_of_nonneg_of_le_pi hθ.1.le (by linarith [hθ.2, pi_pos])) k)
      ⟨π / 4, ⟨by positivity, by linarith [pi_pos]⟩,
        pow_pos (sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])) k⟩
  have hd1_pos : 0 < (d : ℝ) - 1 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hnum_nn : 0 ≤ γ ^ k * ψ / ((d : ℝ) - 1) :=
    div_nonneg (mul_nonneg (pow_nonneg hγ.1.le k) hψ_pos.le) hd1_pos.le
  calc
    γ ^ k * ψ / ((d : ℝ) - 1)
        < ∫ θ in (0 : ℝ)..ψ, sin θ ^ k := hnum_lt
    _ = (∫ θ in (0 : ℝ)..ψ, sin θ ^ k) / 1 := (div_one _).symm
    _ ≤ (∫ θ in (0 : ℝ)..ψ, sin θ ^ k) / (∫ θ in (0 : ℝ)..(π / 2), sin θ ^ k) :=
          div_le_div_of_nonneg_left (hnum_nn.trans hnum_lt.le) hden_pos hden_le_one

/-- **Polynomial Spherical-Cap Lower Bound (`3 ≤ finrank ℝ E`)**:
for independent `U₁, U₂ ~ N(0, I_E)` in dimension `d ≥ 3` and `γ ∈ [0, 1]`,
`γ ^ (d - 1) / (d - 1) ≤ P.real {ω | 1 - γ ^ 2 < cosSqAngle (U₁ ω) (U₂ ω)}`. -/
theorem HasLaw.measureReal_cosSqAngle_gt_ge_of_indep
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U₁ U₂ : Ω → E}
    (hU₁ : HasLaw U₁ (stdGaussian E) P) (hU₂ : HasLaw U₂ (stdGaussian E) P)
    (hindep : IndepFun U₁ U₂ P) (hd : 3 ≤ Module.finrank ℝ E)
    {γ : ℝ} (hγ : γ ∈ Icc (0 : ℝ) 1) :
    γ ^ (Module.finrank ℝ E - 1) / ((Module.finrank ℝ E : ℝ) - 1) ≤
      P.real {ω | 1 - γ ^ 2 < cosSqAngle (U₁ ω) (U₂ ω)} := by
  set d := Module.finrank ℝ E
  rcases hγ.1.eq_or_lt with rfl | hγ0
  · rw [zero_pow (by omega : d - 1 ≠ 0), zero_div]
    exact measureReal_nonneg
  rcases hγ.2.eq_or_lt with rfl | hγ1
  · rw [hU₁.measureReal_cosSqAngle_gt_eq_div_integral_sin_pow hU₂ hindep (by omega) hγ,
      arcsin_one]
    have hden_pos : 0 < ∫ θ in (0 : ℝ)..(π / 2), sin θ ^ (d - 2) :=
      intervalIntegral.integral_pos (by positivity) (continuous_sin.pow _).continuousOn
        (fun θ hθ ↦
          pow_nonneg (sin_nonneg_of_nonneg_of_le_pi hθ.1.le (by linarith [hθ.2, pi_pos])) _)
        ⟨π / 4, ⟨by positivity, by linarith [pi_pos]⟩,
          pow_pos (sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])) _⟩
    rw [div_self hden_pos.ne', one_pow]
    have hd2 : (2 : ℝ) ≤ (d : ℝ) - 1 := by
      have : (3 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    exact (div_le_one (by linarith)).mpr (by linarith)
  · have hlt := hU₁.lt_measureReal_cosSqAngle_gt_of_indep hU₂ hindep hd ⟨hγ0, hγ1⟩
    have hγ_le_ψ : γ ≤ arcsin γ := by
      calc
        γ = arcsin (sin γ) :=
          (arcsin_sin (by linarith [pi_pos]) (hγ1.le.trans (by linarith [Real.two_le_pi]))).symm
        _ ≤ arcsin γ := arcsin_le_arcsin (sin_le hγ0.le)
    have hd1 : d - 1 = (d - 2) + 1 := by omega
    have hpow : γ ^ (d - 1) ≤ γ ^ (d - 2) * arcsin γ := by
      rw [hd1, pow_succ]
      exact mul_le_mul_of_nonneg_left hγ_le_ψ (pow_nonneg hγ0.le _)
    have hd1_pos : 0 < (d : ℝ) - 1 := by
      have : (3 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    exact (div_le_div_of_nonneg_right hpow hd1_pos.le).trans hlt.le

/-- For a standard Gaussian `U` and a finite mutually independent standard Gaussian family
`V : κ → Ω → E` jointly independent of `U` in dimension `d ≥ 2`, the squared cosine angles
`b ↦ cosSqAngle (V b ω) (U ω)` are mutually independent. -/
theorem HasLaw.iIndepFun_cosSqAngle_stdGaussian
    {κ : Type*} [Finite κ] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Ω → E} {V : κ → Ω → E}
    (hU : HasLaw U (stdGaussian E) P)
    (hV : ∀ b, HasLaw (V b) (stdGaussian E) P)
    (hV_indep : iIndepFun V P)
    (hUV : IndepFun U (fun ω b ↦ V b ω) P)
    (hd : 2 ≤ Module.finrank ℝ E) :
    iIndepFun (fun b ω ↦ cosSqAngle (V b ω) (U ω)) P := by
  let _ : Fintype κ := Fintype.ofFinite κ
  let _ : IsProbabilityMeasure P := hU.isProbabilityMeasure
  have hb_pos : 0 < ((Module.finrank ℝ E : ℝ) - 1) / 2 := by
    have : (1 : ℝ) < Module.finrank ℝ E := by exact_mod_cast (by omega : 1 < Module.finrank ℝ E)
    linarith
  set ν := betaMeasure (1 / 2) (((Module.finrank ℝ E : ℝ) - 1) / 2)
  let _ := isProbabilityMeasureBeta (by norm_num : (0 : ℝ) < 1 / 2) hb_pos
  have hV_pi : HasLaw (fun ω b ↦ V b ω) (Measure.pi fun _ : κ ↦ stdGaussian E) P :=
    hV_indep.hasLaw_pi hV
  have hUV_prod : HasLaw (fun ω ↦ (U ω, fun b ↦ V b ω))
      ((stdGaussian E).prod (Measure.pi fun _ : κ ↦ stdGaussian E)) P :=
    hUV.hasLaw_prod hU hV_pi
  have hjoint := (HasLaw.mk (by fun_prop) (map_prod_pi_cosSqAngle_stdGaussian (κ := κ) hd))
    |>.fun_comp hUV_prod
  have hsnd : HasLaw (fun ω b ↦ cosSqAngle (V b ω) (U ω)) (Measure.pi fun _ : κ ↦ ν) P :=
    (MeasureTheory.measurePreserving_snd (μ := stdGaussian E)
      (ν := Measure.pi fun _ : κ ↦ ν)).hasLaw.fun_comp hjoint
  have hmarg : ∀ b : κ, HasLaw (fun ω ↦ cosSqAngle (V b ω) (U ω)) ν P := fun b ↦
    (MeasureTheory.measurePreserving_eval (fun _ : κ ↦ ν) b).hasLaw.fun_comp hsnd
  exact (iIndepFun_iff_hasLaw_pi_pi hmarg).mpr hsnd

/-- Multi-sample spherical alignment bound: for `U ~ N(0, I_E)` and `|κ|` independent copies
`V b ~ N(0, I_E)` jointly independent of `U` in dimension `d ≥ 3`, the probability that every
`V b` fails `cosSqAngle (V b ω) (U ω) > 1 - γ ^ 2` is at most
`(1 - γ ^ (d - 1) / (d - 1)) ^ card κ`. -/
theorem HasLaw.measureReal_forall_cosSqAngle_le_le_of_iIndepFun
    {κ : Type*} [Fintype κ] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Ω → E} {V : κ → Ω → E}
    (hU : HasLaw U (stdGaussian E) P)
    (hV : ∀ b, HasLaw (V b) (stdGaussian E) P)
    (hV_indep : iIndepFun V P)
    (hUV : IndepFun U (fun ω b ↦ V b ω) P)
    (hd : 3 ≤ Module.finrank ℝ E) {γ : ℝ} (hγ : γ ∈ Icc (0 : ℝ) 1) :
    P.real {ω | ∀ b : κ, cosSqAngle (V b ω) (U ω) ≤ 1 - γ ^ 2} ≤
      (1 - γ ^ (Module.finrank ℝ E - 1) / ((Module.finrank ℝ E : ℝ) - 1)) ^ Fintype.card κ := by
  let _ : IsProbabilityMeasure P := hU.isProbabilityMeasure
  have hb_pos : 0 < ((Module.finrank ℝ E : ℝ) - 1) / 2 := by
    have : (1 : ℝ) < Module.finrank ℝ E := by exact_mod_cast (by omega : 1 < Module.finrank ℝ E)
    linarith
  set ν := betaMeasure (1 / 2) (((Module.finrank ℝ E : ℝ) - 1) / 2)
  let _ := isProbabilityMeasureBeta (by norm_num : (0 : ℝ) < 1 / 2) hb_pos
  have hind := hU.iIndepFun_cosSqAngle_stdGaussian hV hV_indep hUV (by omega)
  have hevent : {ω | ∀ b : κ, cosSqAngle (V b ω) (U ω) ≤ 1 - γ ^ 2} =
      ⋂ b ∈ (Finset.univ : Finset κ),
        (fun ω ↦ cosSqAngle (V b ω) (U ω)) ⁻¹' Iic (1 - γ ^ 2) := by
    ext ω; simp
  have hmeas_inter :
      P (⋂ b ∈ (Finset.univ : Finset κ),
          (fun ω ↦ cosSqAngle (V b ω) (U ω)) ⁻¹' Iic (1 - γ ^ 2)) =
        ∏ b : κ, P ((fun ω ↦ cosSqAngle (V b ω) (U ω)) ⁻¹' Iic (1 - γ ^ 2)) :=
    hind.measure_inter_preimage_eq_mul Finset.univ
      (sets := fun _ ↦ Iic (1 - γ ^ 2)) (fun _ _ ↦ measurableSet_Iic)
  rw [hevent, measureReal_def, hmeas_inter, ENNReal.toReal_prod]
  have hterm_le (b : κ) :
      (P ((fun ω ↦ cosSqAngle (V b ω) (U ω)) ⁻¹' Iic (1 - γ ^ 2))).toReal ≤
        1 - γ ^ (Module.finrank ℝ E - 1) / ((Module.finrank ℝ E : ℝ) - 1) := by
    have hind_b : IndepFun (V b) U P :=
      hUV.symm.comp (measurable_pi_apply b) measurable_id
    have hlaw_b := (hV b).cosSqAngle_of_indep_stdGaussian hU hind_b (by omega)
    have hge := (hV b).measureReal_cosSqAngle_gt_ge_of_indep hU hind_b hd hγ
    have hcompl : (P ((fun ω ↦ cosSqAngle (V b ω) (U ω)) ⁻¹' Iic (1 - γ ^ 2))).toReal =
        1 - P.real {ω | 1 - γ ^ 2 < cosSqAngle (V b ω) (U ω)} := by
      have h1 : (P ((fun ω ↦ cosSqAngle (V b ω) (U ω)) ⁻¹' Iic (1 - γ ^ 2))).toReal =
          ν.real (Iic (1 - γ ^ 2)) := by
        rw [measureReal_def, ← Measure.map_apply_of_aemeasurable hlaw_b.aemeasurable
          measurableSet_Iic, hlaw_b.map_eq]
      have h2 : P.real {ω | 1 - γ ^ 2 < cosSqAngle (V b ω) (U ω)} =
          ν.real (Ioi (1 - γ ^ 2)) := by
        rw [hlaw_b.measureReal_eq (p := fun y ↦ 1 - γ ^ 2 < y) measurableSet_Ioi]
        rfl
      rw [h1, h2, ← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]
      ring
    linarith
  calc
    (∏ b : κ, (P ((fun ω ↦ cosSqAngle (V b ω) (U ω)) ⁻¹' Iic (1 - γ ^ 2))).toReal)
        ≤ ∏ _ : κ, (1 - γ ^ (Module.finrank ℝ E - 1) / ((Module.finrank ℝ E : ℝ) - 1)) :=
      Finset.prod_le_prod₀ (fun _ _ ↦ ENNReal.toReal_nonneg) fun b _ ↦ hterm_le b
    _ = (1 - γ ^ (Module.finrank ℝ E - 1) / ((Module.finrank ℝ E : ℝ) - 1)) ^ Fintype.card κ := by
      rw [Finset.prod_const, Finset.card_univ]

/-! ### Part 3: Subspace Energy-Ratio Beta Tail Bounds -/

/-- Lower bound `1 / a ≤ beta a (1 / 2)` for `0 < a`, since `(1 - t) ^ (-1 / 2) ≥ 1` on `(0, 1)`. -/
private theorem one_div_le_beta_one_half_right {a : ℝ} (ha : 0 < a) :
    1 / a ≤ beta a (1 / 2) := by
  rw [← integral_rpow_mul_one_sub_rpow ha (by norm_num)]
  have h1 : (1 / a : ℝ) = ∫ t in (0 : ℝ)..1, t ^ (a - 1) := by
    rw [integral_rpow (Or.inl (by linarith)), show a - 1 + 1 = a by ring,
      Real.one_rpow, Real.zero_rpow ha.ne', sub_zero, one_div]
  rw [h1]
  refine intervalIntegral.integral_mono_ae_restrict zero_le_one
    (intervalIntegral.intervalIntegrable_rpow' (by linarith))
    (intervalIntegrable_rpow_mul_one_sub_rpow ha (b := 1 / 2) (by norm_num)) ?_
  have hne0 : ∀ᵐ t : ℝ ∂volume.restrict (Icc 0 1), t ≠ 0 :=
    ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ)))
  have hne1 : ∀ᵐ t : ℝ ∂volume.restrict (Icc 0 1), t ≠ 1 :=
    ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ)))
  filter_upwards [ae_restrict_mem measurableSet_Icc, hne0, hne1] with t ⟨ht0, ht1⟩ _ hne1'
  have ht1' : t < 1 := lt_of_le_of_ne ht1 hne1'
  have hfac : 1 ≤ (1 - t) ^ ((1 / 2 : ℝ) - 1) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by linarith) (by linarith) (by norm_num)
  exact le_mul_of_one_le_right (Real.rpow_nonneg ht0 _) hfac

/-- Recurrence `beta a (b + 1) = (b / (a + b)) * beta a b` in the second parameter. -/
private theorem beta_add_one_right_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    beta a (b + 1) = (b / (a + b)) * beta a b := by
  rw [beta_comm a (b + 1), beta_add_one_left hb.ne' (by linarith), beta_comm b a, add_comm b a]

/-- Explicit rational lower bound `13 / 20 ≤ a ^ (5 / 2) * beta a (3 / 2)` for `5 / 2 ≤ a`. -/
private theorem thirteen_twentieths_le_rpow_mul_beta_three_halves {a : ℝ} (ha : 5 / 2 ≤ a) :
    13 / 20 ≤ a ^ (5 / 2 : ℝ) * beta a (3 / 2) := by
  have ha_pos : 0 < a := by linarith
  have hb32 : beta a (3 / 2) = ((1 / 2 : ℝ) / (a + 1 / 2)) * beta a (1 / 2) := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num]
    exact beta_add_one_right_eq ha_pos (by norm_num)
  have hsqrt : 39 / 25 ≤ a ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith
  have hrpow : a ^ (5 / 2 : ℝ) = a ^ 2 * a ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast a 2, ← Real.rpow_add ha_pos]
    norm_num
  have hb_ge : 1 / (a * (2 * a + 1)) ≤ beta a (3 / 2) := by
    rw [hb32]
    have hstep : (1 / 2 : ℝ) / (a + 1 / 2) = 1 / (2 * a + 1) := by
      field_simp [show a + 1 / 2 ≠ 0 by linarith, show 2 * a + 1 ≠ 0 by linarith]
    rw [hstep]
    have h1a := one_div_le_beta_one_half_right ha_pos
    calc
      1 / (a * (2 * a + 1)) = (1 / (2 * a + 1)) * (1 / a) := by
        field_simp [ha_pos.ne', show 2 * a + 1 ≠ 0 by linarith]
      _ ≤ (1 / (2 * a + 1)) * beta a (1 / 2) :=
        mul_le_mul_of_nonneg_left h1a (by positivity)
  calc
    (13 / 20 : ℝ) ≤ a * (39 / 25) / (2 * a + 1) := by
      rw [le_div_iff₀ (by linarith)]
      linarith
    _ ≤ a * a ^ (1 / 2 : ℝ) / (2 * a + 1) := by gcongr
    _ = a ^ (5 / 2 : ℝ) * (1 / (a * (2 * a + 1))) := by
      rw [hrpow]
      field_simp [ha_pos.ne', show 2 * a + 1 ≠ 0 by linarith]
    _ ≤ a ^ (5 / 2 : ℝ) * beta a (3 / 2) :=
      mul_le_mul_of_nonneg_left hb_ge (by positivity)

/-- Lower bound `3 / 5 ≤ a ^ (d₁ / 2 + 1) * beta a (d₁ / 2)` for all `a ≥ 5 / 2` and `d₁ ≥ 2`. -/
private theorem three_fifths_le_rpow_mul_beta_half :
    ∀ d₁ : ℕ, 2 ≤ d₁ → ∀ {a : ℝ}, 5 / 2 ≤ a →
      (3 / 5 : ℝ) ≤ a ^ ((d₁ : ℝ) / 2 + 1) * beta a ((d₁ : ℝ) / 2)
  | 0, hd₁, _, _ => absurd hd₁ (by decide)
  | 1, hd₁, _, _ => absurd hd₁ (by decide)
  | 2, _, a, ha => by
    have ha_pos : 0 < a := by linarith
    have h1 : ((2 : ℕ) : ℝ) / 2 = 1 := by norm_num
    rw [h1, show (1 : ℝ) + 1 = (2 : ℕ) by norm_num, Real.rpow_natCast, beta_one_right ha_pos.le]
    have : a ^ 2 * (1 / a) = a := by field_simp [ha_pos.ne']
    linarith
  | 3, _, a, ha => by
    have h3 : ((3 : ℕ) : ℝ) / 2 = 3 / 2 := by norm_num
    have h5 : (3 / 2 : ℝ) + 1 = 5 / 2 := by norm_num
    rw [h3, h5]
    exact (by norm_num : (3 / 5 : ℝ) ≤ 13 / 20).trans
      (thirteen_twentieths_le_rpow_mul_beta_three_halves ha)
  | 4, _, a, ha => by
    have ha_pos : 0 < a := by linarith
    have h2 : ((4 : ℕ) : ℝ) / 2 = 2 := by norm_num
    rw [h2, show (2 : ℝ) + 1 = (3 : ℕ) by norm_num, Real.rpow_natCast,
      show (2 : ℝ) = 1 + 1 by norm_num, beta_add_one_right_eq ha_pos one_pos,
      beta_one_right ha_pos.le]
    have hval : a ^ 3 * (1 / (a + 1) * (1 / a)) = a ^ 2 / (a + 1) := by
      field_simp [ha_pos.ne', show a + 1 ≠ 0 by linarith]
    rw [hval, le_div_iff₀ (by linarith)]
    nlinarith
  | 5, _, a, ha => by
    have ha_pos : 0 < a := by linarith
    have h5 : ((5 : ℕ) : ℝ) / 2 = 5 / 2 := by norm_num
    have h7 : (5 / 2 : ℝ) + 1 = 7 / 2 := by norm_num
    rw [h5, h7, show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num,
      beta_add_one_right_eq ha_pos (by norm_num : (0 : ℝ) < 3 / 2)]
    have hrpow : a ^ (7 / 2 : ℝ) = a * a ^ (5 / 2 : ℝ) := by
      conv_lhs => rw [show (7 / 2 : ℝ) = 1 + 5 / 2 by norm_num, Real.rpow_add ha_pos, Real.rpow_one]
    have hbase := thirteen_twentieths_le_rpow_mul_beta_three_halves ha
    have hstep : 15 / 16 ≤ a * ((3 / 2 : ℝ) / (a + 3 / 2)) := by
      rw [← mul_div_assoc, le_div_iff₀ (by linarith)]
      linarith
    calc
      (3 / 5 : ℝ) ≤ (15 / 16) * (13 / 20) := by norm_num
      _ ≤ (a * ((3 / 2 : ℝ) / (a + 3 / 2))) * (a ^ (5 / 2 : ℝ) * beta a (3 / 2)) :=
        mul_le_mul hstep hbase (by positivity) (by positivity)
      _ = a ^ (7 / 2 : ℝ) * ((3 / 2) / (a + 3 / 2) * beta a (3 / 2)) := by
        rw [hrpow]; ring
  | m + 6, _, a, ha => by
    have ha_pos : 0 < a := by linarith
    set s : ℝ := ((m + 4 : ℕ) : ℝ) / 2
    have hs_ge : 2 ≤ s := by
      dsimp [s]
      have : (4 : ℝ) ≤ (m + 4 : ℕ) := by exact_mod_cast (by omega : 4 ≤ m + 4)
      linarith
    have hs_pos : 0 < s := by linarith
    have hih := three_fifths_le_rpow_mul_beta_half (m + 4) (by omega) ha
    have hcast : ((m + 6 : ℕ) : ℝ) / 2 = s + 1 := by
      dsimp [s]
      push_cast
      ring
    rw [hcast, beta_add_one_right_eq ha_pos hs_pos]
    have hrpow : a ^ (s + 1 + 1) = a * a ^ (s + 1) := by
      rw [show s + 1 + 1 = 1 + (s + 1) by ring, Real.rpow_add ha_pos, Real.rpow_one]
    have hstep : 1 ≤ a * (s / (a + s)) := by
      rw [← mul_div_assoc, one_le_div (by linarith)]
      nlinarith
    calc
      (3 / 5 : ℝ) = 1 * (3 / 5) := (one_mul _).symm
      _ ≤ (a * (s / (a + s))) * (a ^ (s + 1) * beta a s) :=
        mul_le_mul hstep hih (by positivity) (by positivity)
      _ = a ^ (s + 1 + 1) * (s / (a + s) * beta a s) := by
        rw [hrpow]; ring

/-- Pure incomplete-beta tail bound underlying the subspace energy-ratio inequality:
for `a ≥ 5 / 2`, `d₁ ≥ 1`, and `0 < γ ≤ 3 / 5`,
`regularizedIncompleteBeta a (d₁ / 2) γ ≤ a ^ (d₁ / 2) * γ ^ (a - 1)`. -/
private theorem regularizedIncompleteBeta_le_rpow_mul_rpow_of_le_three_fifths
    {a γ : ℝ} (ha : 5 / 2 ≤ a) (d₁ : ℕ) (hd₁ : 1 ≤ d₁)
    (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 3 / 5) :
    regularizedIncompleteBeta a ((d₁ : ℝ) / 2) γ ≤
      a ^ ((d₁ : ℝ) / 2) * γ ^ (a - 1) := by
  have ha_pos : 0 < a := by linarith
  have hb_pos : 0 < (d₁ : ℝ) / 2 := by
    have : (0 : ℝ) < d₁ := Nat.cast_pos.mpr (by omega)
    linarith
  have hγ_mem : γ ∈ Icc (0 : ℝ) 1 := ⟨hγ₀.le, by linarith⟩
  rw [regularizedIncompleteBeta_def_of_mem_Icc ha_pos hb_pos hγ_mem]
  have hpow_int : (∫ t in (0 : ℝ)..γ, t ^ (a - 1)) = γ ^ a / a := by
    rw [integral_rpow (Or.inl (by linarith)), show a - 1 + 1 = a by ring,
      Real.zero_rpow ha_pos.ne', sub_zero]
  have hγa : γ ^ a = γ * γ ^ (a - 1) := by
    conv_lhs => rw [show a = 1 + (a - 1) by ring, Real.rpow_add hγ₀, Real.rpow_one]
  rcases eq_or_lt_of_le hd₁ with rfl | hd₁_gt
  · have h1 : ((1 : ℕ) : ℝ) / 2 = 1 / 2 := by norm_num
    rw [h1]
    set C : ℝ := (2 / 5 : ℝ) ^ (-1 / 2 : ℝ)
    have hnum_le : (∫ t in (0 : ℝ)..γ, t ^ (a - 1) * (1 - t) ^ ((1 / 2 : ℝ) - 1)) ≤
        C * (γ ^ a / a) := by
      rw [← hpow_int, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hγ₀.le
        (intervalIntegrable_rpow_mul_one_sub_rpow ha_pos (b := 1 / 2) (by norm_num))
        ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul C) fun t ht ↦ ?_
      have h1t : 2 / 5 ≤ 1 - t := by linarith [ht.2]
      have hfac : (1 - t) ^ ((1 / 2 : ℝ) - 1) ≤ C := by
        rw [show (1 / 2 : ℝ) - 1 = -1 / 2 by norm_num]
        exact Real.rpow_le_rpow_of_nonpos (by norm_num) h1t (by norm_num)
      calc
        t ^ (a - 1) * (1 - t) ^ ((1 / 2 : ℝ) - 1) ≤ t ^ (a - 1) * C :=
          mul_le_mul_of_nonneg_left hfac (Real.rpow_nonneg ht.1 _)
        _ = C * t ^ (a - 1) := mul_comm _ _
    have hden_ge := one_div_le_beta_one_half_right ha_pos
    have hC_gamma : C * γ ≤ a ^ (1 / 2 : ℝ) := by
      have hC_sq : (C * (3 / 5)) ^ 2 ≤ 1 := by
        dsimp [C]
        rw [mul_pow, ← Real.rpow_natCast ((2 / 5 : ℝ) ^ (-1 / 2 : ℝ)) 2,
          ← Real.rpow_mul (by norm_num)]
        norm_num
      have hC_le_one : C * γ ≤ 1 := by
        have h1' : C * γ ≤ C * (3 / 5) := mul_le_mul_of_nonneg_left hγ₁ (by positivity)
        have h2' : C * (3 / 5) ≤ 1 := by nlinarith [(by positivity : 0 ≤ C * (3 / 5))]
        exact h1'.trans h2'
      exact hC_le_one.trans (Real.one_le_rpow (by linarith) (by norm_num))
    calc
      (∫ t in (0 : ℝ)..γ, t ^ (a - 1) * (1 - t) ^ ((1 / 2 : ℝ) - 1)) / beta a (1 / 2)
          ≤ (C * (γ ^ a / a)) / (1 / a) :=
            div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
      _ = (C * γ) * γ ^ (a - 1) := by
            rw [hγa]
            field_simp [ha_pos.ne']
      _ ≤ a ^ (1 / 2 : ℝ) * γ ^ (a - 1) :=
            mul_le_mul_of_nonneg_right hC_gamma (Real.rpow_nonneg hγ₀.le _)
  · set b : ℝ := (d₁ : ℝ) / 2
    have hb_ge_one : 1 ≤ b := by
      dsimp [b]
      have : (2 : ℝ) ≤ d₁ := by exact_mod_cast (by omega : 2 ≤ d₁)
      linarith
    have hnum_le : (∫ t in (0 : ℝ)..γ, t ^ (a - 1) * (1 - t) ^ (b - 1)) ≤ γ ^ a / a := by
      rw [← hpow_int]
      refine intervalIntegral.integral_mono_on hγ₀.le
        (intervalIntegrable_rpow_mul_one_sub_rpow ha_pos hb_pos)
        (intervalIntegral.intervalIntegrable_rpow' (by linarith)) fun t ht ↦ ?_
      have hfac : (1 - t) ^ (b - 1) ≤ 1 :=
        Real.rpow_le_one (by linarith [ht.2, hγ₁]) (by linarith [ht.1]) (by linarith)
      exact mul_le_of_le_one_right (Real.rpow_nonneg ht.1 _) hfac
    have hbeta_ge := three_fifths_le_rpow_mul_beta_half d₁ (by omega) ha
    have hbeta_pos : 0 < beta a b := beta_pos ha_pos hb_pos
    calc
      (∫ t in (0 : ℝ)..γ, t ^ (a - 1) * (1 - t) ^ (b - 1)) / beta a b
          ≤ (γ ^ a / a) / beta a b :=
            div_le_div_of_nonneg_right hnum_le hbeta_pos.le
      _ = (γ / (a * beta a b)) * γ ^ (a - 1) := by
            rw [hγa]
            field_simp [ha_pos.ne', hbeta_pos.ne']
      _ ≤ a ^ b * γ ^ (a - 1) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hγ₀.le _)
            rw [div_le_iff₀ (mul_pos ha_pos hbeta_pos)]
            have hrpow : a ^ b * (a * beta a b) = a ^ (b + 1) * beta a b := by
              rw [← mul_assoc, ← Real.rpow_add_one ha_pos.ne']
            rw [hrpow]
            exact hγ₁.trans hbeta_ge

/-- Sharpened Gaussian subspace energy-ratio tail bound with base `finrank Kᗮ / 2`:
for `U ~ N(0, I_E)`, `4 < finrank Kᗮ`, and `0 < γ ≤ 3 / 5`,
`P.real {ω | 1 - γ ≤ ‖K.starProjection (U ω)‖² / ‖U ω‖²} ≤
  (finrank Kᗮ / 2) ^ (finrank K / 2) * γ ^ (finrank Kᗮ / 2 - 1)`. -/
theorem HasLaw.measureReal_norm_sq_starProjection_div_ge_le_half_finrank_orthogonal
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → E}
    (hU : HasLaw U (stdGaussian E) P) {K : Submodule ℝ E}
    (hd : 4 < Module.finrank ℝ ↥(Kᗮ)) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 3 / 5) :
    P.real {ω | 1 - γ ≤ ‖K.starProjection (U ω)‖ ^ 2 / ‖U ω‖ ^ 2} ≤
      ((Module.finrank ℝ ↥(Kᗮ) : ℝ) / 2) ^ ((Module.finrank ℝ K : ℝ) / 2) *
        γ ^ ((Module.finrank ℝ ↥(Kᗮ) : ℝ) / 2 - 1) := by
  let _ : IsProbabilityMeasure P := hU.isProbabilityMeasure
  set d₁ : ℕ := Module.finrank ℝ K
  set d₂ : ℕ := Module.finrank ℝ ↥(Kᗮ)
  have ha_ge : 5 / 2 ≤ (d₂ : ℝ) / 2 := by
    have : (5 : ℝ) ≤ d₂ := by exact_mod_cast (by omega : 5 ≤ d₂)
    linarith
  rcases Nat.eq_zero_or_pos d₁ with hd₁0 | hd₁_pos
  · have hK_bot : K = ⊥ := Submodule.finrank_eq_zero.mp hd₁0
    have hemp : {ω | 1 - γ ≤ ‖K.starProjection (U ω)‖ ^ 2 / ‖U ω‖ ^ 2} = ∅ := by
      ext ω
      simp only [hK_bot, Submodule.starProjection_bot, zero_apply, norm_zero,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, mem_ofPred_eq,
        mem_empty_iff_false, iff_false, not_le]
      linarith
    rw [hemp, measureReal_empty]
    positivity
  · let F : Bool → Submodule ℝ E := fun b ↦ if b then Kᗮ else K
    have hF : Pairwise fun i j ↦ F i ⟂ F j := by
      intro i j hij
      cases i <;> cases j
      · exact absurd rfl hij
      · exact K.isOrtho_orthogonal_right
      · exact K.isOrtho_orthogonal_right.symm
      · exact absurd rfl hij
    set X₁ : Ω → ℝ := fun ω ↦ ‖Kᗮ.orthogonalProjectionOnto (U ω)‖ ^ 2
    set X₂ : Ω → ℝ := fun ω ↦ ‖K.orthogonalProjectionOnto (U ω)‖ ^ 2
    have hindep : IndepFun X₁ X₂ P := by
      simpa [F, X₁, X₂] using
        (hU.iIndepFun_norm_sq_orthogonalProjectionOnto_stdGaussian F hF).indepFun
          (by decide : true ≠ false)
    have hX₁ : HasLaw X₁ (gammaMeasure ((d₂ : ℝ) / 2) (1 / 2)) P := by
      rw [← chiSquaredMeasure_eq_gammaMeasure (Nat.cast_pos.mpr (by omega : 0 < d₂))]
      exact hU.norm_sq_orthogonalProjectionOnto_stdGaussian Kᗮ
    have hX₂ : HasLaw X₂ (gammaMeasure ((d₁ : ℝ) / 2) (1 / 2)) P := by
      rw [← chiSquaredMeasure_eq_gammaMeasure (Nat.cast_pos.mpr hd₁_pos)]
      exact hU.norm_sq_orthogonalProjectionOnto_stdGaussian K
    have hbeta := hasLaw_div_add_gammaMeasure_of_indepFun
      (by linarith : 0 < (d₂ : ℝ) / 2)
      (by
        have : (0 : ℝ) < d₁ := Nat.cast_pos.mpr hd₁_pos
        linarith)
      (by norm_num) hindep hX₁ hX₂
    have hae_pos : ∀ᵐ ω ∂P, 0 < X₁ ω := by
      have h0 : ∀ᵐ y ∂P.map X₁, 0 < y := by
        rw [hX₁.map_eq]
        exact ae_pos_gammaMeasure _ _
      exact (ae_map_iff hX₁.aemeasurable measurableSet_Ioi).mp h0
    have hae_event :
        ({ω | 1 - γ ≤ ‖K.starProjection (U ω)‖ ^ 2 / ‖U ω‖ ^ 2} : Set Ω) =ᵐ[P]
          {ω | X₁ ω / (X₁ ω + X₂ ω) ≤ γ} := by
      filter_upwards [hae_pos] with ω hω
      have hX₂_nn : 0 ≤ X₂ ω := sq_nonneg _
      have hsum_pos : 0 < X₁ ω + X₂ ω := by linarith
      have hnorm_sq : ‖U ω‖ ^ 2 = X₁ ω + X₂ ω :=
        (Submodule.norm_sq_eq_add_norm_sq_projection (U ω) K).trans (add_comm _ _)
      have hK_eq : ‖K.starProjection (U ω)‖ ^ 2 = X₂ ω := rfl
      simp only [hnorm_sq, hK_eq]
      rw [le_div_iff₀ hsum_pos, div_le_iff₀ hsum_pos]
      constructor <;> intro h <;> linarith
    rw [measureReal_congr hae_event,
      measureReal_le_of_hasLaw_betaMeasure (by linarith)
        (by
          have : (0 : ℝ) < d₁ := Nat.cast_pos.mpr hd₁_pos
          linarith) hbeta γ]
    exact regularizedIncompleteBeta_le_rpow_mul_rpow_of_le_three_fifths ha_ge d₁ hd₁_pos hγ₀ hγ₁

/-- **Gaussian Subspace Energy-Ratio Upper Tail Bound**:
for `U ~ N(0, I_E)`, `4 < finrank Kᗮ`, and `0 < γ ≤ 3 / 5`,
`P.real {ω | 1 - γ ≤ ‖K.starProjection (U ω)‖² / ‖U ω‖²} ≤
  (finrank E) ^ (finrank K / 2) * γ ^ (finrank Kᗮ / 2 - 1)`. -/
theorem HasLaw.measureReal_norm_sq_starProjection_div_ge_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → E}
    (hU : HasLaw U (stdGaussian E) P) {K : Submodule ℝ E}
    (hd : 4 < Module.finrank ℝ ↥(Kᗮ)) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 3 / 5) :
    P.real {ω | 1 - γ ≤ ‖K.starProjection (U ω)‖ ^ 2 / ‖U ω‖ ^ 2} ≤
      (Module.finrank ℝ E : ℝ) ^ ((Module.finrank ℝ K : ℝ) / 2) *
        γ ^ ((Module.finrank ℝ ↥(Kᗮ) : ℝ) / 2 - 1) := by
  refine (hU.measureReal_norm_sq_starProjection_div_ge_le_half_finrank_orthogonal hd hγ₀ hγ₁).trans
    ?_
  have hdim : Module.finrank ℝ K + Module.finrank ℝ ↥(Kᗮ) = Module.finrank ℝ E :=
    K.finrank_add_finrank_orthogonal
  have hle : (Module.finrank ℝ ↥(Kᗮ) : ℝ) / 2 ≤ Module.finrank ℝ E := by
    have : (Module.finrank ℝ ↥(Kᗮ) : ℝ) ≤ Module.finrank ℝ E := by
      exact_mod_cast (by omega : Module.finrank ℝ ↥(Kᗮ) ≤ Module.finrank ℝ E)
    linarith
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (by positivity) hle (by positivity))
    (Real.rpow_nonneg hγ₀.le _)

end CosineAngleProbability

/-! ### Part 4: Planar Sharpness and Concrete Non-Vacuity Witnesses -/

section Examples

/-- **Planar Sharpness Witness (`d = 2`, `γ = 1 / 2`)**:
for independent standard Gaussian vectors on `EuclideanSpace ℝ (Fin 2)`,
`P.real {p | 1 - (1 / 2) ^ 2 < cosSqAngle p.1 p.2} = 1 / 3 < (1 / 2) ^ (2 - 1) / (2 - 1)`,
certifying that `3 ≤ finrank ℝ E` is sharp for the constant-`1` spherical-cap lower bound. -/
theorem measureReal_cosSqAngle_gt_fin_two_half_lt :
    let E₂ := EuclideanSpace ℝ (Fin 2)
    let P₂ := (stdGaussian E₂).prod (stdGaussian E₂)
    P₂.real {p : E₂ × E₂ | 1 - (1 / 2 : ℝ) ^ 2 < cosSqAngle p.1 p.2} = 1 / 3 ∧
      P₂.real {p : E₂ × E₂ | 1 - (1 / 2 : ℝ) ^ 2 < cosSqAngle p.1 p.2} <
        (1 / 2 : ℝ) ^ (Module.finrank ℝ E₂ - 1) / ((Module.finrank ℝ E₂ : ℝ) - 1) := by
  intro E₂ P₂
  have hfst : HasLaw (Prod.fst : E₂ × E₂ → E₂) (stdGaussian E₂) P₂ :=
    MeasureTheory.measurePreserving_fst.hasLaw
  have hsnd : HasLaw (Prod.snd : E₂ × E₂ → E₂) (stdGaussian E₂) P₂ :=
    MeasureTheory.measurePreserving_snd.hasLaw
  have hind : IndepFun (Prod.fst : E₂ × E₂ → E₂) Prod.snd P₂ :=
    (indepFun_iff_hasLaw_prodMk_prod hfst hsnd).mpr ⟨aemeasurable_id, Measure.map_id⟩
  have hdim : Module.finrank ℝ E₂ = 2 := by simp [E₂]
  have heval := hfst.measureReal_cosSqAngle_gt_eq_two_div_pi_mul_arcsin hsnd hind hdim
    (γ := 1 / 2) ⟨by norm_num, by norm_num⟩
  have harcsin : arcsin (1 / 2 : ℝ) = π / 6 := by
    rw [show (1 / 2 : ℝ) = sin (π / 6) by rw [sin_pi_div_six]]
    exact arcsin_sin (by linarith [pi_pos]) (by linarith [pi_pos])
  rw [harcsin] at heval
  have hval : (2 / π) * (π / 6) = (1 / 3 : ℝ) := by field_simp [pi_ne_zero]; ring
  rw [hval] at heval
  refine ⟨heval, ?_⟩
  rw [heval, hdim]
  norm_num

/-- Concrete non-vacuity witness on `EuclideanSpace ℝ (Fin 6)` exercising the strict 6D
spherical-cap lower bound and the Gaussian subspace energy-ratio upper tail bound (`4 < 5`). -/
theorem sphericalAngle_fin_six_witness :
    let E₆ := EuclideanSpace ℝ (Fin 6)
    let P₆ := (stdGaussian E₆).prod (stdGaussian E₆)
    let U₁ : E₆ × E₆ → E₆ := Prod.fst
    let U₂ : E₆ × E₆ → E₆ := Prod.snd
    let V₁ : Submodule ℝ E₆ := ℝ ∙ (EuclideanSpace.single 0 1 : E₆)
    (1 / 2 : ℝ) ^ 4 * arcsin (1 / 2) / 5 <
      P₆.real {ω | 1 - (1 / 2 : ℝ) ^ 2 < cosSqAngle (U₁ ω) (U₂ ω)} ∧
    P₆.real {ω | 1 - (1 / 2 : ℝ) ≤ ‖V₁.starProjection (U₁ ω)‖ ^ 2 / ‖U₁ ω‖ ^ 2} ≤
      (6 : ℝ) ^ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (3 / 2 : ℝ) := by
  intro E₆ P₆ U₁ U₂ V₁
  have hU₁ : HasLaw U₁ (stdGaussian E₆) P₆ := MeasureTheory.measurePreserving_fst.hasLaw
  have hU₂ : HasLaw U₂ (stdGaussian E₆) P₆ := MeasureTheory.measurePreserving_snd.hasLaw
  have hind : IndepFun U₁ U₂ P₆ :=
    (indepFun_iff_hasLaw_prodMk_prod hU₁ hU₂).mpr ⟨aemeasurable_id, Measure.map_id⟩
  have he₀_ne : (EuclideanSpace.single 0 (1 : ℝ) : E₆) ≠ 0 := by
    intro h
    have := congrArg (fun x : E₆ ↦ x 0) h
    simp at this
  have hdim_E₆ : Module.finrank ℝ E₆ = 6 := by simp [E₆]
  have hdim_V₁ : Module.finrank ℝ V₁ = 1 := finrank_span_singleton he₀_ne
  have hdim_V₁p : Module.finrank ℝ ↥(V₁ᗮ) = 5 := by
    have h := V₁.finrank_add_finrank_orthogonal
    omega
  refine ⟨?_, ?_⟩
  · have hcap := hU₁.lt_measureReal_cosSqAngle_gt_of_indep hU₂ hind
      (by omega : 3 ≤ Module.finrank ℝ E₆) (γ := 1 / 2) ⟨by norm_num, by norm_num⟩
    rwa [hdim_E₆, show 6 - 2 = 4 by rfl, show ((6 : ℕ) : ℝ) - 1 = 5 by norm_num] at hcap
  · have henergy := hU₁.measureReal_norm_sq_starProjection_div_ge_le
      (K := V₁) (by omega : 4 < Module.finrank ℝ ↥(V₁ᗮ))
      (γ := 1 / 2) (by norm_num) (by norm_num)
    rwa [hdim_E₆, hdim_V₁, hdim_V₁p,
      show ((6 : ℕ) : ℝ) = 6 by norm_num,
      show ((1 : ℕ) : ℝ) / 2 = 1 / 2 by norm_num,
      show ((5 : ℕ) : ℝ) / 2 - 1 = 3 / 2 by norm_num] at henergy

end Examples

end ProbabilityTheory

end
