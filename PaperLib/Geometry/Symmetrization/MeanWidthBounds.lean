module

public import PaperLib.Geometry.Symmetrization.Basic
public import PaperLib.Geometry.Symmetrization.DenseRounding
public import PaperLib.Geometry.Symmetrization.Nikodym
public import Mathlib.Probability.Distributions.Beta

import PaperLib.Geometry.Convex.ConvexJoin
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.Convex.Measure
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate
import TauCeti.Probability.Distributions.Uniform.Sphere.Moments
import TauCeti.Probability.Distributions.Uniform.Sphere.OneDimensional

/-!
# Spherical Lipschitz Bounds, Urysohn's Inequality, and 1D Mean-Radius Identities

This module develops quantitative uniform-to-$L^1$/$L^2$ bounds on the unit sphere, Urysohn's
inequality relating volume radius to mean radius, and one-dimensional mean-radius identities
for convex bodies `ConvexBody E` in finite-dimensional real inner product spaces:

- **Spherical Lipschitz $L^\infty$–$L^1$–$L^2$ polynomial bound**: using the symmetric-Beta
  marginal of a linear functional under `TauCeti.Probability.uniformSphereMeasure`, we define
  `ConvexBody.sphericalCapBoxConst` and prove that every $R$-Lipschitz function
  `f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ℝ)` (`d ≥ 1`, `R > 0`) with
  `‖f‖ ≤ 4 * R` (or zero mean) satisfies
  `‖f‖ ^ d ≤ sphericalCapBoxConst d * R ^ (d - 1) * ∫ θ, |f θ| ∂σ` and
  `‖f‖ ^ d ≤ sphericalCapBoxConst d * R ^ (d - 1) * √(∫ θ, (f θ) ^ 2 ∂σ)`.
  Specializations yield unconditional bounds for `K.centeredSupportFun` and
  `(K.iteratedMinkowskiSymmetral u n).centeredSupportFun`, together with a full-dimensional 2D
  counterexample (holding for all `n : ℕ`, including `n ≥ 1`) refuting the unnormalized right-cone
  constant `d * R ^ (d - 1) / vol(B^{d-1}(0, 1))`.
- **Mean-radius continuity and Urysohn's inequality**: `ConvexBody.meanRadius` is $1$-Lipschitz in
  the Hausdorff metric, `dist K (closedBall 0 K.meanRadius_nonneg) = ‖K.centeredSupportFunSphere‖`,
  and combining mean-radius antitonicity along Steiner symmetrizations with single-body dense
  Steiner rounding (`exists_iteratedSteinerSymmetral_hausdorffDist_lt_of_dense`) yields Urysohn's
  inequality `K.volumeRadius ≤ K.meanRadius` for every `K : ConvexBody E` in any nontrivial
  finite-dimensional real inner product space `E`, plus the unit-volume lower bounds
  `1 ≤ K.meanRadius` and `1 ≤ (K.iteratedSteinerSymmetral u n).meanRadius` and the unconditional
  `d = 1` identities.

## Main declarations

- `ConvexBody.centeredSupportFunSphere`, `ConvexBody.circumradius_iteratedMinkowskiSymmetral_le`:
  bundled centered support function on the unit sphere and circumradius contraction along iterated
  Minkowski symmetrizations.
- `ConvexBody.sphericalCapBoxConst`, `ConvexBody.sphericalCapBoxConst_pos`,
  `ConvexBody.pow_supNorm_le_sphericalCapBoxConst_mul_l1`,
  `ConvexBody.pow_supNorm_le_sphericalCapBoxConst_mul_l2`,
  `ConvexBody.pow_supNorm_le_sphericalCapBoxConst_mul_l1_of_integral_eq_zero`,
  `ConvexBody.pow_supNorm_le_sphericalCapBoxConst_mul_l2_of_integral_eq_zero`,
  `ConvexBody.pow_supNorm_centeredSupportFun_le_mul_l1`,
  `ConvexBody.pow_supNorm_centeredSupportFun_le_mul_l2`,
  `ConvexBody.pow_supNorm_centeredSupportFun_iteratedMinkowskiSymmetral_le_mul_l1`,
  `ConvexBody.pow_supNorm_centeredSupportFun_iteratedMinkowskiSymmetral_le_mul_l2`:
  spherical cap polynomial $L^\infty$–$L^1$–$L^2$ bounds for Lipschitz functions and centered
  support functions.
- `ConvexBody.unnormalizedRightConeConst`,
  `ConvexBody.exists_convexBody_counterexample_unnormalizedRightConeConst_finTwo`:
  unnormalized right-cone constant and full-dimensional 2D counterexample for all `n : ℕ`.
- `ConvexBody.dist_closedBall_meanRadius_eq_norm_centeredSupportFunSphere`,
  `ConvexBody.abs_meanRadius_sub_le_dist`, `ConvexBody.continuous_meanRadius`,
  `ConvexBody.volumeRadius_le_meanRadius`, `ConvexBody.one_le_meanRadius_of_volume_eq_unitBall`,
  `ConvexBody.one_le_meanRadius_iteratedSteinerSymmetral`,
  `ConvexBody.meanRadius_eq_half_volume_finOne`,
  `ConvexBody.meanRadius_iteratedSteinerSymmetral_one_eq_one`:
  Hausdorff distance to the mean-radius ball, $1$-Lipschitz continuity of mean radius, Urysohn's
  inequality, and unconditional `d = 1` identities.
-/

@[expose] public section

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal InnerProductSpace Pointwise Topology

namespace ConvexBody

private lemma nontrivial_euclideanSpace_fin (d : ℕ) [NeZero d] :
    Nontrivial (EuclideanSpace ℝ (Fin d)) :=
  Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using NeZero.pos d)

/-! ### Support-function helpers, translation, and circumradius along Minkowski iterates -/

section Helpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Circumradius is nonincreasing along iterated Minkowski symmetrization. -/
theorem circumradius_iteratedMinkowskiSymmetral_le (K : ConvexBody E) (u : ℕ → E) (n : ℕ) :
    (K.iteratedMinkowskiSymmetral u n).circumradius ≤ K.circumradius := by
  induction n with
  | zero => exact le_rfl
  | succ k ih =>
    exact ((K.iteratedMinkowskiSymmetral u k).circumradius_minkowskiSymmetral_le (u k)).trans ih

@[simp, grind =]
private theorem innerSupportFun_singleton (x₀ u : E) :
    (singleton x₀).innerSupportFun u = ⟪x₀, u⟫_ℝ := by
  rw [innerSupportFun_def, coe_singleton, image_singleton, csSup_singleton]

section MeanRadiusAndSphere

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Lipschitz bound `|h_K(u) - h_K(v)| ≤ K.circumradius * ‖u - v‖` for `centeredSupportFun`. -/
theorem abs_centeredSupportFun_sub_le (K : ConvexBody E) (u v : E) :
    |K.centeredSupportFun u - K.centeredSupportFun v| ≤ K.circumradius * ‖u - v‖ := by
  rw [centeredSupportFun_apply, centeredSupportFun_apply, sub_sub_sub_cancel_right]
  exact K.abs_innerSupportFun_sub_le_circumradius_mul_norm u v

/-- Continuity of `K.centeredSupportFun` restricted to the unit sphere `Metric.sphere 0 1`. -/
theorem continuous_centeredSupportFun_on_sphere (K : ConvexBody E) :
    Continuous fun θ : sphere (0 : E) 1 ↦ K.centeredSupportFun θ.val :=
  K.continuous_innerSupportFun_on_sphere.sub continuous_const

/-- The restriction of `K.centeredSupportFun` to the unit sphere, bundled as an element of
`C(Metric.sphere (0 : E) 1, ℝ)`. -/
noncomputable def centeredSupportFunSphere (K : ConvexBody E) : C(sphere (0 : E) 1, ℝ) :=
  ⟨fun θ ↦ K.centeredSupportFun θ.val, K.continuous_centeredSupportFun_on_sphere⟩

/-- Definitional unfolding of `ConvexBody.centeredSupportFunSphere`. -/
theorem centeredSupportFunSphere_def (K : ConvexBody E) :
    K.centeredSupportFunSphere =
      ⟨fun θ ↦ K.centeredSupportFun θ.val, K.continuous_centeredSupportFun_on_sphere⟩ := rfl

@[simp, grind =]
theorem centeredSupportFunSphere_apply (K : ConvexBody E) (θ : sphere (0 : E) 1) :
    K.centeredSupportFunSphere θ = K.centeredSupportFun θ.val := rfl

@[simp, grind =]
theorem meanRadius_singleton (x₀ : E) : (singleton x₀).meanRadius = 0 := by
  rw [meanRadius_def]
  have hfn : (fun θ : sphere (0 : E) 1 ↦ (singleton x₀).innerSupportFun θ.val) =
      fun θ ↦ ⟪x₀, θ.val⟫_ℝ := funext fun θ ↦ innerSupportFun_singleton x₀ θ.val
  rw [hfn,
    integral_inner ((TauCeti.Probability.memLp_coe_uniformSphereMeasure 1).integrable le_rfl),
    TauCeti.Probability.integral_coe_uniformSphereMeasure, inner_zero_right]

@[grind =]
theorem meanRadius_translate (z : E) (K : ConvexBody E) :
    (singleton z + K).meanRadius = K.meanRadius := by
  rw [meanRadius_add, meanRadius_singleton, zero_add]

omit [MeasurableSpace E] [BorelSpace E] in
private lemma closedBall_eq_singleton_add_closedBall_zero (x₀ : E) {r : ℝ} (hr : 0 ≤ r) :
    closedBall x₀ _ hr = singleton x₀ + closedBall (0 : E) _ hr := by
  ext x
  rw [coe_closedBall, coe_add, coe_singleton, coe_closedBall, Set.mem_add]
  exact ⟨fun hx ↦ ⟨x₀, rfl, x - x₀, by simpa [mem_closedBall, dist_eq_norm] using hx,
      add_sub_cancel _ _⟩,
    by rintro ⟨_, rfl, y, hy, rfl⟩; simpa [mem_closedBall, dist_eq_norm] using hy⟩

@[grind =]
theorem meanRadius_closedBall_center [Nontrivial E] (x₀ : E) {r : ℝ} (hr : 0 ≤ r) :
    (closedBall x₀ _ hr).meanRadius = r := by
  rw [closedBall_eq_singleton_add_closedBall_zero, meanRadius_translate, meanRadius_closedBall hr]

/-- Mean radius is `1`-Lipschitz with respect to the Hausdorff metric on `ConvexBody E`. -/
theorem abs_meanRadius_sub_le_dist [Nontrivial E] (K L : ConvexBody E) :
    |K.meanRadius - L.meanRadius| ≤ dist K L := by
  rw [meanRadius_def, meanRadius_def,
    ← integral_sub K.integrable_innerSupportFun_uniformSphereMeasure
      L.integrable_innerSupportFun_uniformSphereMeasure]
  have hnorm_le := norm_integral_le_integral_norm
    (μ := TauCeti.Probability.uniformSphereMeasure E)
    (fun θ : sphere (0 : E) 1 ↦ K.innerSupportFun θ.val - L.innerSupportFun θ.val)
  have hpt : ∀ θ : sphere (0 : E) 1,
      ‖K.innerSupportFun θ.val - L.innerSupportFun θ.val‖ ≤ dist K L := fun θ ↦ by
    rw [dist_eq_norm_innerSupportFunSphere_sub]
    simpa [sub_apply] using
      ContinuousMap.norm_coe_le_norm (K.innerSupportFunSphere - L.innerSupportFunSphere) θ
  calc |∫ θ : sphere (0 : E) 1, (K.innerSupportFun θ.val - L.innerSupportFun θ.val)
          ∂TauCeti.Probability.uniformSphereMeasure E|
      ≤ ∫ θ : sphere (0 : E) 1, ‖K.innerSupportFun θ.val - L.innerSupportFun θ.val‖
          ∂TauCeti.Probability.uniformSphereMeasure E := by
        simpa only [Real.norm_eq_abs] using hnorm_le
    _ ≤ ∫ _ : sphere (0 : E) 1, dist K L ∂TauCeti.Probability.uniformSphereMeasure E :=
        integral_mono ((K.integrable_innerSupportFun_uniformSphereMeasure.sub
          L.integrable_innerSupportFun_uniformSphereMeasure).norm) (integrable_const _) hpt
    _ = dist K L := by rw [integral_const, probReal_univ, one_smul]

/-- Hausdorff continuity of `ConvexBody.meanRadius` on `ConvexBody E`. -/
theorem continuous_meanRadius [Nontrivial E] : Continuous (meanRadius (E := E)) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun K L ↦ by
    simpa [Real.dist_eq] using abs_meanRadius_sub_le_dist K L).continuous

/-- Nonnegativity of `K.meanRadius` for every convex body `K`. -/
theorem meanRadius_nonneg (K : ConvexBody E) : 0 ≤ K.meanRadius := by
  have hneg : ∫ θ : sphere (0 : E) 1, K.innerSupportFun (-θ.val)
      ∂TauCeti.Probability.uniformSphereMeasure E = K.meanRadius := by
    let g : sphere (0 : E) 1 → sphere (0 : E) 1 :=
      Subtype.map (LinearIsometryEquiv.neg ℝ) fun x hx ↦ by simpa using hx
    have hg : Measurable g := (LinearIsometryEquiv.neg ℝ).continuous.measurable.subtype_map _
    have hmap := integral_map (μ := TauCeti.Probability.uniformSphereMeasure E) hg.aemeasurable
      K.continuous_innerSupportFun_on_sphere.aestronglyMeasurable
    rw [(LinearIsometryEquiv.neg ℝ).map_uniformSphereMeasure] at hmap
    rw [meanRadius_def, hmap]; exact integral_congr_ae (Eventually.of_forall fun _ ↦ rfl)
  have hsum : 0 ≤ ∫ θ : sphere (0 : E) 1, (K.innerSupportFun θ.val + K.innerSupportFun (-θ.val))
      ∂TauCeti.Probability.uniformSphereMeasure E :=
    integral_nonneg fun θ ↦ show (0 : ℝ) ≤ _ by
      obtain ⟨x, hx⟩ := K.nonempty
      have h1 := K.inner_le_innerSupportFun θ.val hx
      have h2 := K.inner_le_innerSupportFun (-θ.val) hx
      rw [inner_neg_right] at h2; linarith
  have hint_neg : Integrable (fun θ : sphere (0 : E) 1 ↦ K.innerSupportFun (-θ.val))
      (TauCeti.Probability.uniformSphereMeasure E) :=
    (K.continuous_innerSupportFun.comp continuous_subtypeVal.neg).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_add K.integrable_innerSupportFun_uniformSphereMeasure hint_neg,
    ← meanRadius_def, hneg] at hsum
  linarith

/-- Every convex body `K` is contained in the closed ball of radius
`K.meanRadius + ‖K.centeredSupportFunSphere‖`. -/
theorem le_closedBall_meanRadius_add_norm_centeredSupportFunSphere
    (K : ConvexBody E) :
    K ≤ closedBall (0 : E)
      _ (add_nonneg K.meanRadius_nonneg (norm_nonneg K.centeredSupportFunSphere)) := by
  intro x hx; rw [mem_closedBall, dist_zero_right]
  by_cases hx0 : x = 0
  · subst hx0; rw [norm_zero]; exact add_nonneg K.meanRadius_nonneg (norm_nonneg _)
  · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    let θ : sphere (0 : E) 1 :=
      ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne'])⟩
    have hinner : ⟪x, θ.val⟫_ℝ = ‖x‖ := by
      simp only [θ, real_inner_smul_right, real_inner_self_eq_norm_sq]; field_simp [hpos.ne']
    have hle_sup : ‖x‖ ≤ K.innerSupportFun θ.val := hinner ▸ K.inner_le_innerSupportFun θ.val hx
    have hcent : K.innerSupportFun θ.val - K.meanRadius ≤ ‖K.centeredSupportFunSphere‖ :=
      (le_abs_self _).trans (ContinuousMap.norm_coe_le_norm K.centeredSupportFunSphere θ)
    linarith

/-- Cauchy–Schwarz / Jensen comparison `∫ |f| dσ ≤ √(∫ f² dσ)` on the unit sphere under
`TauCeti.Probability.uniformSphereMeasure E`. -/
theorem integral_abs_le_sqrt_integral_sq [Nontrivial E] (f : C(sphere (0 : E) 1, ℝ)) :
    ∫ θ : sphere (0 : E) 1, |f θ| ∂TauCeti.Probability.uniformSphereMeasure E ≤
      Real.sqrt (∫ θ : sphere (0 : E) 1, (f θ) ^ 2
        ∂TauCeti.Probability.uniformSphereMeasure E) := by
  set σ := TauCeti.Probability.uniformSphereMeasure E
  have hmem2 : MemLp (fun θ ↦ |f θ|) 2 σ :=
    MemLp.of_bound (continuous_abs.comp f.continuous).aestronglyMeasurable ‖f‖
      (Eventually.of_forall fun θ ↦ by
        simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f θ)
  have hvar : 0 ≤ variance (fun θ ↦ |f θ|) σ := variance_nonneg _ σ
  rw [variance_eq_sub hmem2] at hvar; simp only [Pi.pow_apply, sq_abs] at hvar
  calc ∫ θ, |f θ| ∂σ
      = Real.sqrt ((∫ θ, |f θ| ∂σ) ^ 2) :=
        (Real.sqrt_sq (integral_nonneg fun _ ↦ abs_nonneg _)).symm
    _ ≤ Real.sqrt (∫ θ, (f θ) ^ 2 ∂σ) := Real.sqrt_le_sqrt (by linarith)

/-- Any `R`-Lipschitz continuous function `f : C(Metric.sphere (0 : E) 1, ℝ)` with zero integral
against `uniformSphereMeasure E` satisfies `‖f‖ ≤ 2 * R`. -/
theorem norm_le_two_mul_of_lipschitz_of_integral_eq_zero [Nontrivial E] {R : ℝ} (hR : 0 ≤ R)
    (f : C(sphere (0 : E) 1, ℝ))
    (hlip : ∀ θ₁ θ₂ : sphere (0 : E) 1, |f θ₁ - f θ₂| ≤ R * ‖θ₁.val - θ₂.val‖)
    (hmean : ∫ θ : sphere (0 : E) 1, f θ ∂TauCeti.Probability.uniformSphereMeasure E = 0) :
    ‖f‖ ≤ 2 * R := by
  set σ := TauCeti.Probability.uniformSphereMeasure E
  have hf_int : Integrable f σ :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro θ
  have hdiff_eq : f θ = ∫ φ : sphere (0 : E) 1, (f θ - f φ) ∂σ := by
    rw [integral_sub (integrable_const _) hf_int, integral_const, probReal_univ, one_smul,
      hmean, sub_zero]
  have hpt : ∀ φ : sphere (0 : E) 1, ‖f θ - f φ‖ ≤ 2 * R := fun φ ↦ by
    rw [Real.norm_eq_abs]
    have hnorm : ‖θ.val - φ.val‖ ≤ 2 := (norm_sub_le _ _).trans_eq
      (by rw [norm_eq_of_mem_sphere θ, norm_eq_of_mem_sphere φ]; norm_num)
    exact (hlip θ φ).trans (by nlinarith)
  calc ‖f θ‖
      = ‖∫ φ : sphere (0 : E) 1, (f θ - f φ) ∂σ‖ := by conv_lhs => rw [hdiff_eq]
    _ ≤ ∫ φ : sphere (0 : E) 1, ‖f θ - f φ‖ ∂σ := norm_integral_le_integral_norm _
    _ ≤ ∫ _ : sphere (0 : E) 1, (2 * R) ∂σ :=
        integral_mono ((integrable_const _).sub hf_int).norm (integrable_const _) hpt
    _ = 2 * R := by rw [integral_const, probReal_univ, one_smul]

end MeanRadiusAndSphere

end Helpers

/-! ### Spherical Lipschitz $L^\infty$–$L^1$–$L^2$ polynomial bound -/

section SphericalLipschitzBounds

/-- Dimension-dependent constant `C_cap(d)` in the spherical Lipschitz $L^\infty$–$L^1$–$L^2$
polynomial inequality `‖f‖ ^ d ≤ sphericalCapBoxConst d * R ^ (d - 1) * ∫ |f| dσ`.
For `d ≤ 1` it equals `2`, and for `d ≥ 2` it arises directly from the symmetric-Beta
`Beta((d - 1)/2, (d - 1)/2)` marginal of a spherical cap under `uniformSphereMeasure`. -/
noncomputable def sphericalCapBoxConst (d : ℕ) : ℝ :=
  if d ≤ 1 then 2
  else ((d : ℝ) - 1) * (8 : ℝ) ^ (d - 1) *
    ProbabilityTheory.beta (((d : ℝ) - 1) / 2) (((d : ℝ) - 1) / 2)

/-- Definitional unfolding of `ConvexBody.sphericalCapBoxConst`. -/
theorem sphericalCapBoxConst_def (d : ℕ) :
    sphericalCapBoxConst d =
      if d ≤ 1 then 2
      else ((d : ℝ) - 1) * (8 : ℝ) ^ (d - 1) *
        ProbabilityTheory.beta (((d : ℝ) - 1) / 2) (((d : ℝ) - 1) / 2) := rfl

@[simp, grind =]
theorem sphericalCapBoxConst_one : sphericalCapBoxConst 1 = 2 := by
  simp [sphericalCapBoxConst_def]

/-- `ConvexBody.sphericalCapBoxConst d` is strictly positive for every `d : ℕ`. -/
theorem sphericalCapBoxConst_pos (d : ℕ) : 0 < sphericalCapBoxConst d := by
  rw [sphericalCapBoxConst_def]
  split_ifs with hd
  · norm_num
  · have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 2 ≤ d)
    have ha : (0 : ℝ) < ((d : ℝ) - 1) / 2 := by linarith
    have hbeta := ProbabilityTheory.beta_pos ha ha
    have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
    positivity

/-- Lower bound on the uniform-sphere probability mass of a spherical cap
`{θ ∈ S^{d-1} | ‖θ - θ₀‖ ≤ r}` for `d ≥ 2` and `0 < r ≤ 2`. -/
private lemma uniformSphereMeasure_cap_ge {d : ℕ} (hd : 2 ≤ d)
    (θ₀ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) {r : ℝ} (hr0 : 0 < r) (hr2 : r ≤ 2) :
    2 * (r / 4) ^ (d - 1) /
        (((d : ℝ) - 1) * ProbabilityTheory.beta (((d : ℝ) - 1) / 2) (((d : ℝ) - 1) / 2)) ≤
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).real
        {θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 | ‖θ.val - θ₀.val‖ ≤ r} := by
  have : NeZero d := ⟨by omega⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_fin d
  have hfin : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by simpa using hd
  set a : ℝ := ((d : ℝ) - 1) / 2
  have hd2r : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have ha : 0 < a := by dsimp [a]; linarith
  have hbeta_pos : 0 < ProbabilityTheory.beta a a := ProbabilityTheory.beta_pos ha ha
  have hθ₀_norm : ‖θ₀.val‖ = 1 := norm_eq_of_mem_sphere θ₀
  have hθ₀_ne : θ₀.val ≠ 0 := by intro h; simp [h] at hθ₀_norm
  set s : ℝ := 1 - r ^ 2 / 2
  set u : ℝ := (s + 1) / 2
  have hu_eq : 1 - u = r ^ 2 / 4 := by dsimp [u, s]; ring
  set σ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))
  set proj : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ := fun θ ↦ ⟪θ₀.val, θ.val⟫_ℝ
  have hcap_eq : {θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 | ‖θ.val - θ₀.val‖ ≤ r} =
      {θ | s ≤ proj θ} := by
    ext θ; simp only [mem_ofPred_eq, proj]
    have hnorm_sq : ‖θ.val - θ₀.val‖ ^ 2 = 2 - 2 * ⟪θ₀.val, θ.val⟫_ℝ := by
      rw [norm_sub_sq_real, norm_eq_of_mem_sphere θ, hθ₀_norm, real_inner_comm]; ring
    constructor <;> intro h
    · have hsq : ‖θ.val - θ₀.val‖ ^ 2 ≤ r ^ 2 := by nlinarith [norm_nonneg (θ.val - θ₀.val)]
      rw [hnorm_sq] at hsq; dsimp [s]; linarith
    · have hsq : ‖θ.val - θ₀.val‖ ^ 2 ≤ r ^ 2 := by rw [hnorm_sq]; dsimp [s] at h; linarith
      nlinarith [norm_nonneg (θ.val - θ₀.val)]
  rw [hcap_eq]
  have hmeas_proj : Measurable proj := by fun_prop
  have htail_ge : (σ.map proj).real (Ioi s) ≤ σ.real {θ | s ≤ proj θ} := by
    rw [measureReal_def, Measure.map_apply hmeas_proj measurableSet_Ioi, ← measureReal_def]
    exact measureReal_mono fun _ h ↦ le_of_lt h
  have : IsProbabilityMeasure (σ.map proj) :=
    (Measure.isProbabilityMeasure_map_iff hmeas_proj.aemeasurable).mpr inferInstance
  have htail_eq : (σ.map proj).real (Ioi s) = TauCeti.regularizedIncompleteBeta a a (1 - u) := by
    rw [Measure.measureReal_Ioi_eq_one_sub_cdf,
      TauCeti.Probability.cdf_map_inner_uniformSphereMeasure hfin hθ₀_ne s]
    simp only [finrank_euclideanSpace_fin, hθ₀_norm, mul_one]
    change 1 - TauCeti.regularizedIncompleteBeta a a u =
      TauCeti.regularizedIncompleteBeta a a (1 - u)
    rw [TauCeti.regularizedIncompleteBeta_symm ha ha]; ring
  have h1u_mem : 1 - u ∈ Icc (0 : ℝ) 1 := ⟨by rw [hu_eq]; positivity, by rw [hu_eq]; nlinarith⟩
  have h1u_pos : 0 < 1 - u := by rw [hu_eq]; positivity
  refine le_trans ?_ (htail_eq ▸ htail_ge)
  rw [TauCeti.regularizedIncompleteBeta_def_of_mem_Icc ha ha h1u_mem]
  set m : ℝ := (1 - u) / 2
  have hm_pos : 0 < m := by positivity
  have hm_le_1u : m ≤ 1 - u := by dsimp [m]; linarith
  have hm_le_half : m ≤ 1 / 2 := by dsimp [m]; linarith [h1u_mem.2]
  have hint_left := TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow ha ha (u := 0) (v := m)
  have hint_right := TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow ha ha (u := m) (v := 1 - u)
  have hsplit : (∫ t in (0 : ℝ)..m, t ^ (a - 1) * (1 - t) ^ (a - 1)) ≤
      ∫ t in (0 : ℝ)..(1 - u), t ^ (a - 1) * (1 - t) ^ (a - 1) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_left hint_right]
    have hnn : 0 ≤ ∫ t in m..(1 - u), t ^ (a - 1) * (1 - t) ^ (a - 1) :=
      intervalIntegral.integral_nonneg hm_le_1u fun t ht ↦
        mul_nonneg (Real.rpow_nonneg (hm_pos.le.trans ht.1) _)
          (Real.rpow_nonneg (sub_nonneg.mpr (ht.2.trans h1u_mem.2)) _)
    linarith
  have hfactor : ∀ t ∈ Ioo (0 : ℝ) m,
      ((1 / 2 : ℝ) ^ a) * t ^ (a - 1) ≤ t ^ (a - 1) * (1 - t) ^ (a - 1) := fun t ht ↦ by
    have hpow : (1 / 2 : ℝ) ^ a ≤ (1 - t) ^ (a - 1) := by
      rcases le_or_gt 1 a with ha1 | ha1
      · exact (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)).trans
          (Real.rpow_le_rpow (by norm_num) (by linarith [ht.2, hm_le_half]) (by linarith))
      · exact (Real.rpow_le_one (by norm_num) (by norm_num) ha.le).trans <|
          (Real.one_rpow (a - 1)).symm.trans_le
            (Real.rpow_le_rpow_of_nonpos (by linarith [ht.2, hm_le_half]) (by linarith [ht.1])
              (by linarith))
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg ht.1.le _)
  have hint_pow : IntervalIntegrable (fun t : ℝ ↦ (1 / 2 : ℝ) ^ a * t ^ (a - 1)) volume 0 m :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < a - 1)).const_mul _
  have hpow_int : (∫ t in (0 : ℝ)..m, (1 / 2 : ℝ) ^ a * t ^ (a - 1)) =
      (1 / 2 : ℝ) ^ a * (m ^ a / a) := by
    rw [intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith : (-1 : ℝ) < a - 1)), sub_add_cancel,
      Real.zero_rpow ha.ne', sub_zero]
  have hlow_int := hpow_int ▸
    intervalIntegral.integral_mono_on_of_le_Ioo hm_pos.le hint_pow hint_left hfactor
  have hm_val : (1 / 2 : ℝ) ^ a * (m ^ a / a) = 2 * (r / 4) ^ (d - 1) / ((d : ℝ) - 1) := by
    have hcomb : (1 / 2 : ℝ) ^ a * m ^ a = (r / 4) ^ (d - 1) := by
      rw [← Real.mul_rpow (by positivity) hm_pos.le,
        show (1 / 2 : ℝ) * m = (r / 4) ^ 2 by dsimp [m]; rw [hu_eq]; ring,
        ← Real.rpow_natCast (r / 4) 2, ← Real.rpow_mul (by positivity),
        show ((2 : ℕ) : ℝ) * a = ((d - 1 : ℕ) : ℝ) by
          dsimp [a]; rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]; ring,
        Real.rpow_natCast]
    rw [mul_div_assoc', hcomb]
    have hd1_ne : (d : ℝ) - 1 ≠ 0 := by linarith
    dsimp [a]; field_simp [hd1_ne]
  have hdiv := div_le_div_of_nonneg_right (hm_val ▸ hlow_int.trans hsplit) hbeta_pos.le
  rwa [div_div] at hdiv

/-- **Spherical Lipschitz $L^\infty$–$L^1$ polynomial bound**: for any dimension `d ≥ 1`
(`[NeZero d]`), any `R > 0`, and any `R`-Lipschitz function
`f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ℝ)` with `‖f‖ ≤ 4 * R`,
`‖f‖ ^ d ≤ sphericalCapBoxConst d * R ^ (d - 1) * ∫ θ, |f θ| ∂uniformSphereMeasure`. -/
theorem pow_supNorm_le_sphericalCapBoxConst_mul_l1 {d : ℕ} [NeZero d] {R : ℝ} (hR : 0 < R)
    (f : C(sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ℝ))
    (hlip : ∀ θ₁ θ₂ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      |f θ₁ - f θ₂| ≤ R * ‖θ₁.val - θ₂.val‖)
    (hbound : ‖f‖ ≤ 4 * R) :
    ‖f‖ ^ d ≤
      sphericalCapBoxConst d * R ^ (d - 1) *
        ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, |f θ|
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_fin d
  set σ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))
  have hf_int : Integrable (fun θ ↦ |f θ|) σ :=
    (continuous_abs.comp f.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  obtain ⟨e₀, he₀⟩ := exists_norm_eq (EuclideanSpace ℝ (Fin d)) zero_le_one
  have : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    ⟨⟨e₀, mem_sphere_zero_iff_norm.mpr he₀⟩⟩
  obtain ⟨θ₀, _, hθ₀_max⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (continuous_abs.comp f.continuous).continuousOn
  have hM_eq : |f θ₀| = ‖f‖ :=
    le_antisymm (by simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f θ₀)
      ((ContinuousMap.norm_le _ (abs_nonneg _)).mpr fun θ ↦ hθ₀_max (mem_univ θ))
  set M : ℝ := ‖f‖
  rcases (norm_nonneg f).eq_or_lt with hM0 | hM_pos
  · rw [show M = 0 from hM0.symm, zero_pow (NeZero.ne d)]
    exact mul_nonneg (mul_nonneg (sphericalCapBoxConst_pos d).le (pow_nonneg hR.le _))
      (integral_nonneg fun _ ↦ abs_nonneg _)
  by_cases hd1 : d = 1
  · subst hd1
    simp only [pow_one, Nat.sub_self, pow_zero, mul_one, sphericalCapBoxConst_one]
    have hσ_eq := TauCeti.Probability.uniformSphereMeasure_eq_of_finrank_eq_one
      (E := EuclideanSpace ℝ (Fin 1)) (by simp) θ₀
    have hint_eq : ∫ θ, |f θ| ∂σ = (1 / 2 : ℝ) * |f θ₀| + (1 / 2 : ℝ) * |f (-θ₀)| := by
      dsimp only [σ]
      rw [hσ_eq, integral_add_measure
        ((integrable_dirac (by finiteness)).smul_measure (by finiteness))
        ((integrable_dirac (by finiteness)).smul_measure (by finiteness)),
        integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
      simp [smul_eq_mul]
    rw [hint_eq, hM_eq]; linarith [abs_nonneg (f (-θ₀))]
  · have hd2 : 2 ≤ d := by have := NeZero.pos d; omega
    set r : ℝ := M / (2 * R)
    have hr_pos : 0 < r := div_pos hM_pos (by positivity)
    have hr_le2 : r ≤ 2 := by dsimp [r]; rw [div_le_iff₀ (by positivity)]; linarith
    set C : Set (sphere (0 : EuclideanSpace ℝ (Fin d)) 1) := {θ | ‖θ.val - θ₀.val‖ ≤ r}
    have hC_meas : MeasurableSet C :=
      (isClosed_le (by fun_prop) continuous_const).measurableSet
    have hC_lower : ∀ θ ∈ C, M / 2 ≤ |f θ| := fun θ hθ ↦ by
      have hdiff := hlip θ₀ θ
      have htri : |f θ₀| - |f θ| ≤ |f θ₀ - f θ| := abs_sub_abs_le_abs_sub _ _
      have hdist : ‖θ₀.val - θ.val‖ ≤ r := by rw [norm_sub_rev]; exact hθ
      have hRr : R * r = M / 2 := by dsimp [r]; field_simp [hR.ne']
      have hpt := (mul_le_mul_of_nonneg_left hdist hR.le).trans_eq hRr
      linarith
    have hint_ge_cap : (M / 2) * σ.real C ≤ ∫ θ, |f θ| ∂σ := by
      calc (M / 2) * σ.real C
          = ∫ _ in C, (M / 2) ∂σ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ θ in C, |f θ| ∂σ :=
            setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ _))
              hf_int.integrableOn hC_meas hC_lower
        _ ≤ ∫ θ, |f θ| ∂σ :=
            setIntegral_le_integral hf_int (Eventually.of_forall fun _ ↦ abs_nonneg _)
    have hcap := uniformSphereMeasure_cap_ge hd2 θ₀ hr_pos hr_le2
    have hconst_eq : sphericalCapBoxConst d =
        ((d : ℝ) - 1) * (8 : ℝ) ^ (d - 1) *
          ProbabilityTheory.beta (((d : ℝ) - 1) / 2) (((d : ℝ) - 1) / 2) := by
      rw [sphericalCapBoxConst_def, ite_eq_right (by omega)]
    have hpow_eq : M ^ d = M * M ^ (d - 1) := by
      conv_lhs => rw [show d = 1 + (d - 1) by omega, pow_add, pow_one]
    have hcap_simpl : M ^ d / (sphericalCapBoxConst d * R ^ (d - 1)) ≤ (M / 2) * σ.real C := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hcap (by positivity : 0 ≤ M / 2))
      rw [show r / 4 = M / (8 * R) by dsimp [r]; ring, div_pow, mul_pow, hpow_eq, hconst_eq]
      have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
        have hd2r : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
        linarith
      have hbeta_pos : 0 < ProbabilityTheory.beta (((d : ℝ) - 1) / 2) (((d : ℝ) - 1) / 2) :=
        ProbabilityTheory.beta_pos (by linarith) (by linarith)
      field_simp [hd1_pos.ne', hbeta_pos.ne', (pow_pos hR (d - 1)).ne']
      exact le_rfl
    have hfinal := hcap_simpl.trans hint_ge_cap
    rwa [div_le_iff₀ (mul_pos (sphericalCapBoxConst_pos d) (pow_pos hR _)), mul_comm] at hfinal

/-- **Spherical Lipschitz $L^\infty$–$L^2$ polynomial bound**: for any dimension `d ≥ 1`
(`[NeZero d]`), any `R > 0`, and any `R`-Lipschitz function
`f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ℝ)` with `‖f‖ ≤ 4 * R`,
`‖f‖ ^ d ≤ sphericalCapBoxConst d * R ^ (d - 1) * √(∫ (f θ) ^ 2 ∂σ)`. -/
theorem pow_supNorm_le_sphericalCapBoxConst_mul_l2 {d : ℕ} [NeZero d] {R : ℝ} (hR : 0 < R)
    (f : C(sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ℝ))
    (hlip : ∀ θ₁ θ₂ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      |f θ₁ - f θ₂| ≤ R * ‖θ₁.val - θ₂.val‖)
    (hbound : ‖f‖ ≤ 4 * R) :
    ‖f‖ ^ d ≤
      sphericalCapBoxConst d * R ^ (d - 1) *
        Real.sqrt (∫ θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, (f θ) ^ 2
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_fin d
  exact (pow_supNorm_le_sphericalCapBoxConst_mul_l1 hR f hlip hbound).trans
    (mul_le_mul_of_nonneg_left (integral_abs_le_sqrt_integral_sq f)
      (mul_nonneg (sphericalCapBoxConst_pos d).le (pow_nonneg hR.le _)))

/-- Zero-mean spherical Lipschitz $L^\infty$–$L^1$ polynomial bound (no explicit `‖f‖ ≤ 4 * R`
hypothesis required). -/
theorem pow_supNorm_le_sphericalCapBoxConst_mul_l1_of_integral_eq_zero {d : ℕ} [NeZero d]
    {R : ℝ} (hR : 0 < R) (f : C(sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ℝ))
    (hlip : ∀ θ₁ θ₂ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      |f θ₁ - f θ₂| ≤ R * ‖θ₁.val - θ₂.val‖)
    (hmean : ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, f θ
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) = 0) :
    ‖f‖ ^ d ≤
      sphericalCapBoxConst d * R ^ (d - 1) *
        ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, |f θ|
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_fin d
  exact pow_supNorm_le_sphericalCapBoxConst_mul_l1 hR f hlip
    ((norm_le_two_mul_of_lipschitz_of_integral_eq_zero hR.le f hlip hmean).trans (by linarith))

/-- Zero-mean spherical Lipschitz $L^\infty$–$L^2$ polynomial bound (no explicit `‖f‖ ≤ 4 * R`
hypothesis required). -/
theorem pow_supNorm_le_sphericalCapBoxConst_mul_l2_of_integral_eq_zero {d : ℕ} [NeZero d]
    {R : ℝ} (hR : 0 < R) (f : C(sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ℝ))
    (hlip : ∀ θ₁ θ₂ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      |f θ₁ - f θ₂| ≤ R * ‖θ₁.val - θ₂.val‖)
    (hmean : ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, f θ
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) = 0) :
    ‖f‖ ^ d ≤
      sphericalCapBoxConst d * R ^ (d - 1) *
        Real.sqrt (∫ θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, (f θ) ^ 2
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_fin d
  exact pow_supNorm_le_sphericalCapBoxConst_mul_l2 hR f hlip
    ((norm_le_two_mul_of_lipschitz_of_integral_eq_zero hR.le f hlip hmean).trans (by linarith))

/-- Unconditional $L^\infty$–$L^1$ polynomial bound for `K.centeredSupportFun` with any
upper bound `R ≥ K.circumradius`. -/
theorem pow_supNorm_centeredSupportFun_le_mul_l1_of_circumradius_le {d : ℕ} [NeZero d]
    (K : ConvexBody (EuclideanSpace ℝ (Fin d))) {R : ℝ} (hR : K.circumradius ≤ R) :
    ‖K.centeredSupportFunSphere‖ ^ d ≤
      sphericalCapBoxConst d * R ^ (d - 1) *
        ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, |K.centeredSupportFun θ.val|
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_fin d
  have hlip : ∀ θ₁ θ₂ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      |K.centeredSupportFunSphere θ₁ - K.centeredSupportFunSphere θ₂| ≤
        R * ‖θ₁.val - θ₂.val‖ :=
    fun θ₁ θ₂ ↦ (K.abs_centeredSupportFun_sub_le θ₁.val θ₂.val).trans
      (mul_le_mul_of_nonneg_right hR (norm_nonneg _))
  have hmean := K.integral_centeredSupportFun_uniformSphereMeasure
  rcases (K.circumradius_nonneg.trans hR).eq_or_lt with rfl | hR_pos
  · have hnorm0 : ‖K.centeredSupportFunSphere‖ = 0 :=
      le_antisymm (by
        simpa using norm_le_two_mul_of_lipschitz_of_integral_eq_zero le_rfl
          K.centeredSupportFunSphere hlip hmean) (norm_nonneg _)
    rw [hnorm0, zero_pow (NeZero.ne d)]
    exact mul_nonneg (mul_nonneg (sphericalCapBoxConst_pos d).le (pow_nonneg le_rfl _))
      (integral_nonneg fun _ ↦ abs_nonneg _)
  · exact pow_supNorm_le_sphericalCapBoxConst_mul_l1_of_integral_eq_zero hR_pos
      K.centeredSupportFunSphere hlip hmean

/-- Unconditional $L^\infty$–$L^1$ polynomial bound for `K.centeredSupportFun`. -/
theorem pow_supNorm_centeredSupportFun_le_mul_l1 {d : ℕ} [NeZero d]
    (K : ConvexBody (EuclideanSpace ℝ (Fin d))) :
    ‖K.centeredSupportFunSphere‖ ^ d ≤
      sphericalCapBoxConst d * K.circumradius ^ (d - 1) *
        ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, |K.centeredSupportFun θ.val|
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) :=
  pow_supNorm_centeredSupportFun_le_mul_l1_of_circumradius_le K le_rfl

/-- Unconditional $L^\infty$–$L^2$ polynomial bound for `K.centeredSupportFun`. -/
theorem pow_supNorm_centeredSupportFun_le_mul_l2 {d : ℕ} [NeZero d]
    (K : ConvexBody (EuclideanSpace ℝ (Fin d))) :
    ‖K.centeredSupportFunSphere‖ ^ d ≤
      sphericalCapBoxConst d * K.circumradius ^ (d - 1) *
        Real.sqrt (∫ θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, K.centeredSupportFun θ.val ^ 2
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_fin d
  exact (pow_supNorm_centeredSupportFun_le_mul_l1 K).trans
    (mul_le_mul_of_nonneg_left (integral_abs_le_sqrt_integral_sq K.centeredSupportFunSphere)
      (mul_nonneg (sphericalCapBoxConst_pos d).le (pow_nonneg K.circumradius_nonneg _)))

/-- Unconditional $L^\infty$–$L^1$ polynomial bound for `K.iteratedMinkowskiSymmetral u n` in
terms of the initial circumradius `K.circumradius`. -/
theorem pow_supNorm_centeredSupportFun_iteratedMinkowskiSymmetral_le_mul_l1 {d : ℕ} [NeZero d]
    (K : ConvexBody (EuclideanSpace ℝ (Fin d)))
    (u : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    ‖(K.iteratedMinkowskiSymmetral u n).centeredSupportFunSphere‖ ^ d ≤
      sphericalCapBoxConst d * K.circumradius ^ (d - 1) *
        ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          |(K.iteratedMinkowskiSymmetral u n).centeredSupportFun θ.val|
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) :=
  pow_supNorm_centeredSupportFun_le_mul_l1_of_circumradius_le
    (K.iteratedMinkowskiSymmetral u n) (K.circumradius_iteratedMinkowskiSymmetral_le u n)

/-- Unconditional $L^\infty$–$L^2$ polynomial bound for `K.iteratedMinkowskiSymmetral u n` in
terms of the initial circumradius `K.circumradius`. -/
theorem pow_supNorm_centeredSupportFun_iteratedMinkowskiSymmetral_le_mul_l2 {d : ℕ} [NeZero d]
    (K : ConvexBody (EuclideanSpace ℝ (Fin d)))
    (u : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    ‖(K.iteratedMinkowskiSymmetral u n).centeredSupportFunSphere‖ ^ d ≤
      sphericalCapBoxConst d * K.circumradius ^ (d - 1) *
        Real.sqrt (∫ θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          (K.iteratedMinkowskiSymmetral u n).centeredSupportFun θ.val ^ 2
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_fin d
  exact (pow_supNorm_centeredSupportFun_iteratedMinkowskiSymmetral_le_mul_l1 K u n).trans
    (mul_le_mul_of_nonneg_left
      (integral_abs_le_sqrt_integral_sq
        (K.iteratedMinkowskiSymmetral u n).centeredSupportFunSphere)
      (mul_nonneg (sphericalCapBoxConst_pos d).le (pow_nonneg K.circumradius_nonneg _)))

/-- The unnormalized Euclidean right-cone constant `d * R ^ (d - 1) / vol(B^{d-1}(0, 1))`,
which omits normalization by `|S^{d-1}| = d * κ_d` when integrating against the probability
measure `uniformSphereMeasure`. -/
noncomputable def unnormalizedRightConeConst (d : ℕ) (R : ℝ) : ℝ :=
  (d : ℝ) * R ^ (d - 1) /
    volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d - 1))) 1)

/-- Definitional unfolding of `ConvexBody.unnormalizedRightConeConst`. -/
theorem unnormalizedRightConeConst_def (d : ℕ) (R : ℝ) :
    unnormalizedRightConeConst d R =
      (d : ℝ) * R ^ (d - 1) /
        volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d - 1))) 1) := rfl

private lemma volume_real_closedBall_finOne_one :
    volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) = 2 := by
  rw [measureReal_def, InnerProductSpace.volume_closedBall_of_dim_odd (k := 0) (by simp)]
  simp [Nat.doubleFactorial]

/-- **Machine-checked counterexample to the unnormalized right-cone constant (all `n : ℕ`, including
`n ≥ 1`)**: in `EuclideanSpace ℝ (Fin 2)`, the shifted closed disk `K = B((4/5) e₀, 1/5)` is a
full-dimensional convex body (nonempty interior), and the constant unit direction sequence
`u k = e₁` fixes `K` under Minkowski symmetrization (`K.iteratedMinkowskiSymmetral u n = K` for
every `n : ℕ`), so every iterate satisfies
`unnormalizedRightConeConst 2 K.circumradius * √(∫ h_{B_n K}^2 dσ) < ‖h_{B_n K}‖_∞^2`. -/
theorem exists_convexBody_counterexample_unnormalizedRightConeConst_finTwo :
    ∃ (K : ConvexBody (EuclideanSpace ℝ (Fin 2))) (u : ℕ → EuclideanSpace ℝ (Fin 2)),
      (interior (K : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty ∧
      (∀ k, ‖u k‖ = 1) ∧
      ∀ n : ℕ,
        unnormalizedRightConeConst 2 K.circumradius *
          Real.sqrt (∫ θ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
            (K.iteratedMinkowskiSymmetral u n).centeredSupportFun θ.val ^ 2
              ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))) <
          ‖(K.iteratedMinkowskiSymmetral u n).centeredSupportFunSphere‖ ^ 2 := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁, PiLp.norm_single]
  let x₀ : EuclideanSpace ℝ (Fin 2) := (4 / 5 : ℝ) • e₀
  have hx₀_norm : ‖x₀‖ = 4 / 5 := by simp [x₀, norm_smul, he₀_norm]
  have hr5 : (0 : ℝ) ≤ 1 / 5 := by norm_num
  let K : ConvexBody (EuclideanSpace ℝ (Fin 2)) := closedBall x₀ _ hr5
  have hK_int : (interior (K : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty := by
    refine ⟨x₀, ?_⟩
    rw [show (K : Set (EuclideanSpace ℝ (Fin 2))) = Metric.closedBall x₀ (1 / 5) from
      coe_closedBall x₀ _ hr5]
    exact (isOpen_ball.subset_interior_iff.mpr Metric.ball_subset_closedBall)
      (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 5))
  have hrefl_e₀ : EuclideanGeometry.orthReflection e₁ e₀ = e₀ := by
    rw [EuclideanGeometry.orthReflection_apply_of_norm_eq_one he₁_norm]
    have hinner : ⟪e₁, e₀⟫_ℝ = 0 := by
      simp [e₀, e₁, EuclideanSpace.inner_single_right]
    simp [hinner]
  have hrefl_x₀ : EuclideanGeometry.orthReflection e₁ x₀ = x₀ := by
    simp [x₀, map_smul, hrefl_e₀]
  have hK_fixed : K.minkowskiSymmetral e₁ = K := by
    ext x
    rw [coe_minkowskiSymmetral, Set.mem_minkowskiSymmetral_iff, coe_closedBall]
    refine ⟨?_, fun hx ↦ ⟨x, hx, EuclideanGeometry.orthReflection e₁ x, ?_, ?_⟩⟩
    · rintro ⟨x₁, hx₁, x₂, hx₂, rfl⟩
      rw [Metric.mem_closedBall, dist_eq_norm] at hx₁ hx₂ ⊢
      have hx₂' : ‖EuclideanGeometry.orthReflection e₁ x₂ - x₀‖ ≤ 1 / 5 := by
        rw [← hrefl_x₀, ← map_sub, LinearIsometryEquiv.norm_map]; exact hx₂
      have hdecomp : (1 / 2 : ℝ) • (x₁ + EuclideanGeometry.orthReflection e₁ x₂) - x₀ =
          (1 / 2 : ℝ) • (x₁ - x₀) + (1 / 2 : ℝ) • (EuclideanGeometry.orthReflection e₁ x₂ - x₀) :=
        by module
      rw [hdecomp]
      calc ‖(1 / 2 : ℝ) • (x₁ - x₀) +
              (1 / 2 : ℝ) • (EuclideanGeometry.orthReflection e₁ x₂ - x₀)‖
          ≤ ‖(1 / 2 : ℝ) • (x₁ - x₀)‖ +
              ‖(1 / 2 : ℝ) • (EuclideanGeometry.orthReflection e₁ x₂ - x₀)‖ := norm_add_le _ _
        _ = (1 / 2 : ℝ) * ‖x₁ - x₀‖ +
              (1 / 2 : ℝ) * ‖EuclideanGeometry.orthReflection e₁ x₂ - x₀‖ := by
            simp [norm_smul]
        _ ≤ 1 / 5 := by linarith
    · rw [Metric.mem_closedBall, dist_eq_norm] at hx ⊢
      rw [← hrefl_x₀, ← map_sub, LinearIsometryEquiv.norm_map]; exact hx
    · rw [EuclideanGeometry.orthReflection_orthReflection]; module
  have hK_iter : ∀ n : ℕ, K.iteratedMinkowskiSymmetral (fun _ ↦ e₁) n = K := fun n ↦ by
    induction n with
    | zero => rfl
    | succ k ih => rw [iteratedMinkowskiSymmetral_succ, ih, hK_fixed]
  have hR_le : K.circumradius ≤ 1 := by
    refine K.circumradius_le_iff.mpr fun x hx ↦ ?_
    have hdx : ‖x - x₀‖ ≤ 1 / 5 := by simpa [K, mem_closedBall, dist_eq_norm] using hx
    have htri : ‖x‖ ≤ ‖x - x₀‖ + ‖x₀‖ := by
      calc ‖x‖ = ‖(x - x₀) + x₀‖ := by rw [sub_add_cancel]
        _ ≤ ‖x - x₀‖ + ‖x₀‖ := norm_add_le _ _
    linarith
  have hK_cent : ∀ θ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      K.centeredSupportFun θ.val = (4 / 5 : ℝ) * ⟪e₀, θ.val⟫_ℝ := fun θ ↦ by
    have hdecomp : K = singleton x₀ + closedBall (0 : EuclideanSpace ℝ (Fin 2)) _ hr5 :=
      closedBall_eq_singleton_add_closedBall_zero x₀ hr5
    rw [centeredSupportFun_apply, hdecomp, innerSupportFun_add, innerSupportFun_singleton,
      innerSupportFun_closedBall hr5, norm_eq_of_mem_sphere θ, mul_one,
      meanRadius_translate, meanRadius_closedBall hr5]
    simp only [x₀, real_inner_smul_left]; ring
  have hsup_ge : (4 / 5 : ℝ) ≤ ‖K.centeredSupportFunSphere‖ := by
    let θ₀ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      ⟨e₀, mem_sphere_zero_iff_norm.mpr he₀_norm⟩
    have hle := ContinuousMap.norm_coe_le_norm K.centeredSupportFunSphere θ₀
    rw [centeredSupportFunSphere_apply, Real.norm_eq_abs, hK_cent θ₀,
      real_inner_self_eq_norm_sq, he₀_norm] at hle
    norm_num at hle; exact hle
  have hl2_eq :
      ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, K.centeredSupportFun θ.val ^ 2
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) = 8 / 25 := by
    have hfn :
        (fun θ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ K.centeredSupportFun θ.val ^ 2) =
          fun θ ↦ (16 / 25 : ℝ) * (⟪e₀, θ.val⟫_ℝ * ⟪e₀, θ.val⟫_ℝ) := by
      ext θ; rw [hK_cent θ]; ring
    rw [hfn, integral_const_mul,
      TauCeti.Probability.integral_inner_mul_inner_uniformSphereMeasure,
      real_inner_self_eq_norm_sq, he₀_norm, finrank_euclideanSpace_fin]
    norm_num
  have hcone_le : unnormalizedRightConeConst 2 K.circumradius ≤ 1 := by
    rw [unnormalizedRightConeConst_def]
    change (2 : ℝ) * K.circumradius ^ 1 /
        volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) ≤ 1
    rw [pow_one, volume_real_closedBall_finOne_one]; linarith
  refine ⟨K, fun _ ↦ e₁, hK_int, fun _ ↦ he₁_norm, fun n ↦ ?_⟩
  rw [hK_iter n, hl2_eq]
  have hsqrt_lt : Real.sqrt (8 / 25 : ℝ) < 16 / 25 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 16 / 25)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hlhs_le : unnormalizedRightConeConst 2 K.circumradius * Real.sqrt (8 / 25 : ℝ) ≤
      Real.sqrt (8 / 25 : ℝ) := by nlinarith [Real.sqrt_nonneg (8 / 25 : ℝ)]
  have hrhs_ge : (16 / 25 : ℝ) ≤ ‖K.centeredSupportFunSphere‖ ^ 2 := by nlinarith
  linarith

end SphericalLipschitzBounds

/-! ### Urysohn's inequality and 1D mean-radius identities -/

section UrysohnInequality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The Hausdorff distance from a convex body `K` to the centered ball of radius `K.meanRadius`
equals the supremum norm `‖K.centeredSupportFunSphere‖` of its centered support function on the
unit sphere. -/
theorem dist_closedBall_meanRadius_eq_norm_centeredSupportFunSphere [Nontrivial E]
    (K : ConvexBody E) :
    dist K (closedBall (0 : E) _ K.meanRadius_nonneg) = ‖K.centeredSupportFunSphere‖ := by
  rw [dist_eq_norm_innerSupportFunSphere_sub]
  congr 1
  ext θ
  simp only [sub_apply, innerSupportFunSphere_apply, centeredSupportFunSphere_apply,
    centeredSupportFun_apply, innerSupportFun_closedBall K.meanRadius_nonneg,
    norm_eq_of_mem_sphere θ, mul_one]

private lemma volume_real_closedBall_one_pos_aux :
    0 < volume.real (Metric.closedBall (0 : E) 1) := by
  rw [measureReal_def]
  exact ENNReal.toReal_pos
    ((Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr zero_lt_one)).trans_le
      (measure_mono Metric.ball_subset_closedBall)).ne'
    Metric.isBounded_closedBall.measure_lt_top.ne

/-- **Urysohn's inequality**: for every convex body `K : ConvexBody E` in a nontrivial
finite-dimensional real inner product space `E`, the volume radius never exceeds the mean radius:
`K.volumeRadius ≤ K.meanRadius`. -/
theorem volumeRadius_le_meanRadius [Nontrivial E] (K : ConvexBody E) :
    K.volumeRadius ≤ K.meanRadius := by
  by_cases hK_int : (interior (K : Set E)).Nonempty
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨n, u, _, hdist⟩ :=
      exists_iteratedSteinerSymmetral_hausdorffDist_lt_of_dense dense_univ hK_int hε
    have hmr_diff := abs_meanRadius_sub_le_dist (K.iteratedSteinerSymmetral u n)
      (closedBall (0 : E) _ K.volumeRadius_nonneg)
    rw [meanRadius_closedBall K.volumeRadius_nonneg] at hmr_diff
    have hanti : (K.iteratedSteinerSymmetral u n).meanRadius ≤ K.meanRadius :=
      K.meanRadius_iteratedSteinerSymmetral_antitone u (Nat.zero_le n)
    linarith [(abs_le.mp hmr_diff).1]
  · have hvol0 : volume.real (K : Set E) = 0 := by
      have hv0 : volume (K : Set E) = 0 := le_antisymm (not_lt.mp fun hpos ↦
        hK_int (K.convex.addHaar_pos_iff_interior_nonempty.mp hpos)) bot_le
      rw [measureReal_def, hv0, ENNReal.toReal_zero]
    rw [(K.volumeRadius_eq_zero_iff_volume_eq_zero).mpr hvol0]
    exact K.meanRadius_nonneg

/-- Unit-volume specialization of Urysohn's inequality: if `volume.real K = volume.real B(0, 1)`,
then `1 ≤ K.meanRadius`. -/
theorem one_le_meanRadius_of_volume_eq_unitBall [Nontrivial E] {K : ConvexBody E}
    (hvol : volume.real (K : Set E) = volume.real (Metric.closedBall (0 : E) 1)) :
    1 ≤ K.meanRadius := by
  have hvr : K.volumeRadius = 1 := by
    rw [volumeRadius_def, hvol, div_self volume_real_closedBall_one_pos_aux.ne', Real.one_rpow]
  exact hvr ▸ K.volumeRadius_le_meanRadius

/-- Along any iterated Steiner symmetrization of a unit-volume convex body, the mean radius stays
at least `1`. -/
theorem one_le_meanRadius_iteratedSteinerSymmetral [Nontrivial E] {K : ConvexBody E}
    (hvol : volume.real (K : Set E) = volume.real (Metric.closedBall (0 : E) 1))
    (u : ℕ → E) (n : ℕ) :
    1 ≤ (K.iteratedSteinerSymmetral u n).meanRadius :=
  one_le_meanRadius_of_volume_eq_unitBall ((K.volume_iteratedSteinerSymmetral u n).trans hvol)

end UrysohnInequality

section OneDimensionalMeanRadius

/-- In dimension `1`, the mean radius of any convex body equals half its Lebesgue length. -/
theorem meanRadius_eq_half_volume_finOne (K : ConvexBody (EuclideanSpace ℝ (Fin 1))) :
    K.meanRadius = volume.real (K : Set (EuclideanSpace ℝ (Fin 1))) / 2 := by
  let e : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ :=
    { toFun := fun x ↦ x 0
      invFun := fun t ↦ EuclideanSpace.single 0 t
      left_inv := fun x ↦ by ext i; fin_cases i; simp [EuclideanSpace.single]
      right_inv := fun t ↦ by simp [EuclideanSpace.single]
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      norm_map' := fun x ↦ by
        change ‖x 0‖ = ‖x‖
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _)] }
  let S : Set ℝ := e '' (K : Set (EuclideanSpace ℝ (Fin 1)))
  have hS_cpt : IsCompact S := K.isCompact.image e.continuous
  have hS_ne : S.Nonempty := K.nonempty.image e
  have hS_Icc : S = Icc (sInf S) (sSup S) :=
    eq_Icc_of_connected_compact ⟨hS_ne, (K.convex.linear_image e.toLinearMap).isPreconnected⟩ hS_cpt
  have hvol_eq : volume.real (K : Set (EuclideanSpace ℝ (Fin 1))) = sSup S - sInf S := by
    have hmeas : volume (K : Set (EuclideanSpace ℝ (Fin 1))) = volume S := by
      rw [← Set.preimage_image_eq (K : Set _) e.injective,
        e.measurePreserving.measure_preimage hS_cpt.isClosed.measurableSet.nullMeasurableSet]
    have hlen : volume S = ENNReal.ofReal (sSup S - sInf S) := by
      conv_lhs => rw [hS_Icc]
      exact Real.volume_Icc
    obtain ⟨t₀, ht₀⟩ := hS_ne
    have hle : sInf S ≤ sSup S :=
      (csInf_le hS_cpt.bddBelow ht₀).trans (le_csSup hS_cpt.bddAbove ht₀)
    rw [measureReal_def, hmeas, hlen, ENNReal.toReal_ofReal (sub_nonneg.mpr hle)]
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  let θ₀ : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 :=
    ⟨e₀, mem_sphere_zero_iff_norm.mpr he₀_norm⟩
  have hσ_eq := TauCeti.Probability.uniformSphereMeasure_eq_of_finrank_eq_one
    (E := EuclideanSpace ℝ (Fin 1)) (by simp) θ₀
  have he_inner : ∀ x : EuclideanSpace ℝ (Fin 1), ⟪x, e₀⟫_ℝ = e x := fun x ↦ by
    change ⟪x, EuclideanSpace.single 0 1⟫_ℝ = x 0; simp [EuclideanSpace.inner_single_right]
  have hsup_pos : K.innerSupportFun e₀ = sSup S := by
    rw [innerSupportFun_def]; congr 1; ext r; simp only [mem_image, S, he_inner]
  have hsup_neg : K.innerSupportFun (-e₀) = -sInf S := by
    rw [innerSupportFun_def]
    have himg : ((fun x : EuclideanSpace ℝ (Fin 1) ↦ ⟪x, -e₀⟫_ℝ) '' (K : Set _)) =
        (fun t : ℝ ↦ -t) '' S := by
      ext r; simp only [mem_image, inner_neg_right, he_inner, S]
      exact ⟨fun ⟨x, hx, hr⟩ ↦ ⟨e x, ⟨x, hx, rfl⟩, hr⟩,
        fun ⟨_, ⟨x, hx, rfl⟩, hr⟩ ↦ ⟨x, hx, hr⟩⟩
    rw [himg]
    refine le_antisymm (csSup_le (hS_ne.image _) fun _ ⟨t, ht, h⟩ ↦
      h ▸ neg_le_neg (csInf_le hS_cpt.bddBelow ht)) (neg_le.mpr <| le_csInf hS_ne fun t ht ↦ ?_)
    have hbdd : BddAbove ((fun t : ℝ ↦ -t) '' S) :=
      ⟨-sInf S, by rintro _ ⟨u, hu, rfl⟩; exact neg_le_neg (csInf_le hS_cpt.bddBelow hu)⟩
    exact neg_le.mp (le_csSup hbdd ⟨t, ht, rfl⟩)
  have hneg_coe : ((-θ₀ : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) : _) = -e₀ := rfl
  rw [meanRadius_def, hσ_eq,
    integral_add_measure
      ((integrable_dirac (by finiteness)).smul_measure (by finiteness))
      ((integrable_dirac (by finiteness)).smul_measure (by finiteness)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac, hneg_coe]
  simp only [smul_eq_mul, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat,
    θ₀, hsup_pos, hsup_neg, hvol_eq]
  ring

/-- Unconditional `d = 1` identity: every iterated Steiner symmetral of a unit-volume convex body
in `EuclideanSpace ℝ (Fin 1)` has mean radius equal to `1`. -/
theorem meanRadius_iteratedSteinerSymmetral_one_eq_one
    {K : ConvexBody (EuclideanSpace ℝ (Fin 1))}
    (hvol : volume.real (K : Set (EuclideanSpace ℝ (Fin 1))) =
      volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1))
    (u : ℕ → EuclideanSpace ℝ (Fin 1)) (n : ℕ) :
    (K.iteratedSteinerSymmetral u n).meanRadius = 1 := by
  rw [meanRadius_eq_half_volume_finOne, K.volume_iteratedSteinerSymmetral u n, hvol,
    volume_real_closedBall_finOne_one]
  norm_num

end OneDimensionalMeanRadius

end ConvexBody
