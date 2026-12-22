module

public import PaperLib.Analysis.HyperbolicHarmonic.PoissonKernel

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Algebra.Module.Multilinear.Topology

/-!
# Invariant (Hyperbolic) Poisson Integral, Regularity, and Möbius Gradient Formula

Theory of the invariant (hyperbolic) Poisson integral operator `Real.hyperbolicPoissonIntegral` on
the Euclidean unit ball `Metric.ball 0 1` in `EuclideanSpace ℝ (Fin n)`: basic linearity,
reproduction of constants, `L^∞` contraction, quasi-measure-preserving boundary transport, Möbius
and orthogonal equivariance, parametric differentiation (`ContDiffOn ℝ 2`, Euclidean gradient, and
`Δ_h`-harmonicity), and the origin and Möbius gradient representation formulas.

## Main declarations

* `Real.hyperbolicPoissonIntegral`, `Real.hyperbolicPoissonIntegral_def`,
  `Real.integrable_hyperbolicPoissonKernel_mul`, `Real.hyperbolicPoissonIntegral_zero`,
  `Real.hyperbolicPoissonIntegral_zero_apply`, `Real.hyperbolicPoissonIntegral_const`,
  `Real.hyperbolicPoissonIntegral_add`, `Real.hyperbolicPoissonIntegral_sub`,
  `Real.hyperbolicPoissonIntegral_neg`, `Real.hyperbolicPoissonIntegral_smul`,
  `Real.hyperbolicPoissonIntegral_congr_ae`, `Real.abs_hyperbolicPoissonIntegral_le`: definition,
  integrability, algebraic identities, constant reproduction, and `L^∞` contraction bound.
* `Real.quasiMeasurePreserving_unitBallMobiusSphere`, `Real.integrable_comp_unitBallMobiusSphere`,
  `Real.hyperbolicPoissonIntegral_comp_unitBallMobius`,
  `Real.hyperbolicPoissonIntegral_comp_linearIsometryEquiv`: boundary integrability preservation
  and Möbius and orthogonal equivariance of the hyperbolic Poisson integral.
* `Real.contDiffOn_hyperbolicPoissonIntegral`, `Real.hasGradientAt_hyperbolicPoissonIntegral`,
  `Real.gradient_hyperbolicPoissonIntegral`, `Real.inner_gradient_hyperbolicPoissonIntegral`,
  `Real.isHyperbolicHarmonic_hyperbolicPoissonIntegral`: `C²` regularity, differentiation under the
  integral sign, and hyperbolic harmonicity on `Metric.ball 0 1`.
* `Real.gradient_hyperbolicPoissonIntegral_zero`,
  `Real.inner_gradient_hyperbolicPoissonIntegral_zero`,
  `Real.hasGradientAt_comp_unitBallMobius_zero`, `Real.gradient_comp_unitBallMobius_zero`,
  `Real.gradient_hyperbolicPoissonIntegral_eq_mobius`,
  `Real.inner_gradient_hyperbolicPoissonIntegral_eq_mobius`,
  `Real.norm_gradient_hyperbolicPoissonIntegral_zero_le_of_abs_le`,
  `Real.norm_gradient_hyperbolicPoissonIntegral_le_of_abs_le`: origin gradient, Möbius pullback
  gradient formula, general interior Möbius gradient representation, and Schwarz–Pick gradient
  bounds.
* `Real.integral_coord_sq_uniformSphereMeasure`,
  `Real.hyperbolicPoissonIntegral_coord_zero_fin_three_witness`: spherical coordinate second-moment
  identity and three-dimensional non-vacuity witness.

## References

* Adel Khalfallah, Fathi Haggui, Miodrag Mateljević, *Khavinson conjecture for hyperbolic
  harmonic functions on the unit ball*, arXiv:2103.00638 (2021) (source licensed under CC BY
  4.0).
-/

public section

open Filter Function InnerProductSpace Laplacian MeasureTheory Metric Set
open scoped ContDiff ENNReal Gradient Topology

namespace Real

private abbrev Rn (n : ℕ) := EuclideanSpace ℝ (Fin n)

private noncomputable abbrev Sn (n : ℕ) := Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1

private lemma nontrivial_Rn {n : ℕ} [NeZero n] : Nontrivial (Rn n) :=
  Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; exact NeZero.pos n)

private lemma exists_ball_lt_one {n : ℕ} {x : Rn n} (hx : x ∈ Metric.ball (0 : Rn n) 1) :
    ∃ r : ℝ, r < 1 ∧ x ∈ Metric.ball (0 : Rn n) r :=
  ⟨(1 + ‖x‖) / 2, by rw [mem_ball_zero_iff] at hx; linarith,
    by rw [mem_ball_zero_iff] at hx ⊢; linarith⟩

private lemma integrable_compact {α : Type*} [TopologicalSpace α] [CompactSpace α]
    [MeasurableSpace α] [BorelSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma integral_uniformSphere_comp_linearIsometryEquiv {n : ℕ}
    (U : Rn n ≃ₗᵢ[ℝ] Rn n) (f : Sn n → ℝ) :
    ∫ ζ : Sn n, f ζ ∂TauCeti.Probability.uniformSphereMeasure (Rn n) =
      ∫ ζ : Sn n, f ⟨U ζ, by simp [U.norm_map]⟩
        ∂TauCeti.Probability.uniformSphereMeasure (Rn n) := by
  have hU : ∀ x ∈ Metric.sphere (0 : Rn n) 1, U x ∈ Metric.sphere (0 : Rn n) 1 :=
    fun _ hx ↦ by simpa using hx
  have hU_s : ∀ x ∈ Metric.sphere (0 : Rn n) 1, U.symm x ∈ Metric.sphere (0 : Rn n) 1 :=
    fun _ hx ↦ by simpa using hx
  let eU : Sn n ≃ᵐ Sn n :=
    { toFun := Subtype.map U hU
      invFun := Subtype.map U.symm hU_s
      left_inv := fun x ↦ Subtype.ext (U.symm_apply_apply x)
      right_inv := fun x ↦ Subtype.ext (U.apply_symm_apply x)
      measurable_toFun := U.continuous.measurable.subtype_map hU
      measurable_invFun := U.symm.continuous.measurable.subtype_map hU_s }
  conv_lhs => rw [← U.map_uniformSphereMeasure]
  exact eU.measurableEmbedding.integral_map f

/-! ### Part 1: Invariant (hyperbolic) Poisson integral and basic properties -/

section BasicProperties

/-- The invariant (hyperbolic) Poisson integral of a real boundary function `φ` on the unit sphere
of `EuclideanSpace ℝ (Fin n)` at `x`, integrating `hyperbolicPoissonKernel x ζ * φ ζ` against
`TauCeti.Probability.uniformSphereMeasure`. -/
noncomputable def hyperbolicPoissonIntegral {n : ℕ}
    (φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ ζ, hyperbolicPoissonKernel x ζ * φ ζ
    ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))

/-- Unfolding equation for `Real.hyperbolicPoissonIntegral`. -/
theorem hyperbolicPoissonIntegral_def {n : ℕ}
    (φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    hyperbolicPoissonIntegral φ x =
      ∫ ζ, hyperbolicPoissonKernel x ζ * φ ζ
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) := by
  rfl

/-- If `φ` is integrable on the unit sphere and `x ∈ Metric.ball 0 1`, then
`ζ ↦ hyperbolicPoissonKernel x ζ * φ ζ` is integrable against `uniformSphereMeasure`. -/
theorem integrable_hyperbolicPoissonKernel_mul {n : ℕ}
    {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hφ : Integrable φ (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball 0 1) :
    Integrable (fun ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        hyperbolicPoissonKernel x ζ * φ ζ)
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) := by
  have hcont := continuous_hyperbolicPoissonKernel_sphere hx
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
  refine (hφ.norm.const_mul C).mono' (hcont.aestronglyMeasurable.mul hφ.aestronglyMeasurable) ?_
  filter_upwards with ζ
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hC ζ (mem_univ ζ)) (norm_nonneg _)

/-- The hyperbolic Poisson integral of the zero function vanishes everywhere. -/
@[simp] theorem hyperbolicPoissonIntegral_zero {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    hyperbolicPoissonIntegral (0 : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ) x = 0 := by
  simp [hyperbolicPoissonIntegral_def]

/-- At the origin `0`, the hyperbolic Poisson integral equals the spherical mean of `φ`. -/
@[simp] theorem hyperbolicPoissonIntegral_zero_apply {n : ℕ}
    (φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ) :
    hyperbolicPoissonIntegral φ 0 =
      ∫ ζ, φ ζ ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) := by
  rw [hyperbolicPoissonIntegral_def]
  congr 1; ext ζ
  rw [hyperbolicPoissonKernel_zero_left ζ.property, one_mul]

/-- The hyperbolic Poisson integral reproduces constant functions on `Metric.ball 0 1`. -/
theorem hyperbolicPoissonIntegral_const {n : ℕ} [NeZero n] (c : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball 0 1) :
    hyperbolicPoissonIntegral (fun _ ↦ c) x = c := by
  rw [hyperbolicPoissonIntegral_def, integral_mul_const, integral_hyperbolicPoissonKernel hx,
    one_mul]

/-- Additivity of `Real.hyperbolicPoissonIntegral` for integrable boundary data at
`x ∈ Metric.ball 0 1`. -/
theorem hyperbolicPoissonIntegral_add {n : ℕ}
    {φ ψ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hφ : Integrable φ (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))))
    (hψ : Integrable ψ (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball 0 1) :
    hyperbolicPoissonIntegral (φ + ψ) x =
      hyperbolicPoissonIntegral φ x + hyperbolicPoissonIntegral ψ x := by
  simp only [hyperbolicPoissonIntegral_def, Pi.add_apply, mul_add]
  exact integral_add (integrable_hyperbolicPoissonKernel_mul hφ hx)
    (integrable_hyperbolicPoissonKernel_mul hψ hx)

/-- Subtraction law for `Real.hyperbolicPoissonIntegral` on integrable boundary data at
`x ∈ Metric.ball 0 1`. -/
theorem hyperbolicPoissonIntegral_sub {n : ℕ}
    {φ ψ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hφ : Integrable φ (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))))
    (hψ : Integrable ψ (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball 0 1) :
    hyperbolicPoissonIntegral (φ - ψ) x =
      hyperbolicPoissonIntegral φ x - hyperbolicPoissonIntegral ψ x := by
  simp only [hyperbolicPoissonIntegral_def, Pi.sub_apply, mul_sub]
  exact integral_sub (integrable_hyperbolicPoissonKernel_mul hφ hx)
    (integrable_hyperbolicPoissonKernel_mul hψ hx)

/-- Negation law for `Real.hyperbolicPoissonIntegral`. -/
@[simp] theorem hyperbolicPoissonIntegral_neg {n : ℕ}
    (φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    hyperbolicPoissonIntegral (-φ) x = -hyperbolicPoissonIntegral φ x := by
  simp [hyperbolicPoissonIntegral_def, integral_neg]

/-- Real scalar homogeneity of `Real.hyperbolicPoissonIntegral`. -/
@[simp] theorem hyperbolicPoissonIntegral_smul {n : ℕ} (c : ℝ)
    (φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    hyperbolicPoissonIntegral (c • φ) x = c * hyperbolicPoissonIntegral φ x := by
  simp only [hyperbolicPoissonIntegral_def, Pi.smul_apply, smul_eq_mul,
    show ∀ ζ : Sn n, hyperbolicPoissonKernel x ζ * (c * φ ζ) =
        c * (hyperbolicPoissonKernel x ζ * φ ζ) from fun _ ↦ by ring,
    integral_const_mul]

/-- Almost-everywhere congruence for `Real.hyperbolicPoissonIntegral`. -/
theorem hyperbolicPoissonIntegral_congr_ae {n : ℕ}
    {φ ψ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hφψ : φ =ᵐ[TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))] ψ)
    (x : EuclideanSpace ℝ (Fin n)) :
    hyperbolicPoissonIntegral φ x = hyperbolicPoissonIntegral ψ x :=
  integral_congr_ae (hφψ.mono fun _ hζ ↦ by dsimp only; rw [hζ])

/-- `L^∞` contraction bound for the hyperbolic Poisson integral: if `|φ ζ| ≤ M` a.e. with `0 ≤ M`,
then `|hyperbolicPoissonIntegral φ x| ≤ M` for every `x ∈ Metric.ball 0 1`. -/
theorem abs_hyperbolicPoissonIntegral_le {n : ℕ} [NeZero n]
    {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hφ : ∀ᵐ ζ ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)), |φ ζ| ≤ M)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball 0 1) :
    |hyperbolicPoissonIntegral φ x| ≤ M := by
  let σ := TauCeti.Probability.uniformSphereMeasure (Rn n)
  rw [hyperbolicPoissonIntegral_def]
  by_cases hint : Integrable (fun ζ : Sn n ↦ hyperbolicPoissonKernel x ζ * φ ζ) σ
  · have hP_nn : ∀ ζ : Sn n, 0 ≤ hyperbolicPoissonKernel x ζ :=
      fun _ ↦ hyperbolicPoissonKernel_nonneg (ball_subset_closedBall hx)
    have hP_int : Integrable (fun ζ : Sn n ↦ hyperbolicPoissonKernel x ζ) σ :=
      integrable_compact (continuous_hyperbolicPoissonKernel_sphere hx)
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae hint.norm
      (hP_int.mul_const M) ?_).trans (by rw [integral_mul_const,
        integral_hyperbolicPoissonKernel hx, one_mul]))
    filter_upwards [hφ] with ζ hζ
    rw [norm_mul, Real.norm_of_nonneg (hP_nn ζ), Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hζ (hP_nn ζ)
  · rw [integral_undef hint, abs_zero]; exact hM

end BasicProperties

/-! ### Part 2: Möbius and orthogonal equivariance -/

section Equivariance

/-- The boundary Möbius involution `unitBallMobiusSphere ha` is quasi-measure-preserving with
respect to `uniformSphereMeasure`. -/
theorem quasiMeasurePreserving_unitBallMobiusSphere {n : ℕ} [NeZero n]
    {a : EuclideanSpace ℝ (Fin n)} (ha : a ∈ Metric.ball 0 1) :
    QuasiMeasurePreserving (unitBallMobiusSphere ha)
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)))
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) := by
  let σ := TauCeti.Probability.uniformSphereMeasure (Rn n)
  let w : Sn n → ℝ≥0∞ := fun η ↦ ENNReal.ofReal (hyperbolicPoissonKernel a η)
  have hw_meas : Measurable w :=
    (continuous_hyperbolicPoissonKernel_sphere ha).measurable.ennreal_ofReal
  have hσ_ac : σ ≪ σ.withDensity w := by
    refine Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_
    rw [withDensity_apply _ hs, lintegral_eq_zero_iff hw_meas] at h0
    have hpos : ∀ η : Sn n, w η ≠ 0 := fun η ↦
      (ENNReal.ofReal_pos.mpr (hyperbolicPoissonKernel_pos ha η.property)).ne'
    have hnull : ∀ᵐ η ∂σ.restrict s, False := h0.mono fun η hη ↦ hpos η hη
    rwa [ae_iff, not_false_eq_true, ofPred_true, Measure.restrict_apply_univ] at hnull
  refine ⟨(measurable_unitBallMobiusSphere ha).aemeasurable, ?_⟩
  have h := hσ_ac.map (measurable_unitBallMobiusSphere ha)
  rwa [map_withDensity_hyperbolicPoissonKernel_unitBallMobius ha] at h

/-- Integrability on the unit sphere is preserved under composition with `unitBallMobiusSphere`. -/
theorem integrable_comp_unitBallMobiusSphere {n : ℕ} [NeZero n]
    {a : EuclideanSpace ℝ (Fin n)} (ha : a ∈ Metric.ball 0 1)
    {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hφ : Integrable φ (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)))) :
    Integrable (φ ∘ unitBallMobiusSphere ha)
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) := by
  have hint_mul :=
    (integrable_comp_unitBallMobiusSphere_mul_hyperbolicPoissonKernel_iff ha).mpr hφ
  have hinv_cont : Continuous (fun η : Sn n ↦ (hyperbolicPoissonKernel a η)⁻¹) :=
    (continuous_hyperbolicPoissonKernel_sphere ha).inv₀ fun η ↦
      (hyperbolicPoissonKernel_pos ha η.property).ne'
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hinv_cont.continuousOn
  have hprod : Integrable (fun η : Sn n ↦
      (φ (unitBallMobiusSphere ha η) * hyperbolicPoissonKernel a η) *
        (hyperbolicPoissonKernel a η)⁻¹)
      (TauCeti.Probability.uniformSphereMeasure (Rn n)) := by
    refine (hint_mul.norm.mul_const C).mono'
      (hint_mul.aestronglyMeasurable.mul hinv_cont.aestronglyMeasurable) ?_
    filter_upwards with η
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hC η (mem_univ η)) (norm_nonneg _)
  refine hprod.congr (ae_of_all _ fun η ↦ ?_)
  exact mul_inv_cancel_right₀ (hyperbolicPoissonKernel_pos ha η.property).ne' _

/-- Möbius equivariance of `Real.hyperbolicPoissonIntegral`:
`P_h[φ](φ_a(x)) = P_h[φ ∘ φ_a](x)` for all `a, x ∈ Metric.ball 0 1`. -/
theorem hyperbolicPoissonIntegral_comp_unitBallMobius {n : ℕ} [NeZero n]
    {a x : EuclideanSpace ℝ (Fin n)} (ha : a ∈ Metric.ball 0 1) (hx : x ∈ Metric.ball 0 1)
    (φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ) :
    hyperbolicPoissonIntegral φ (unitBallMobius a x) =
      hyperbolicPoissonIntegral (φ ∘ unitBallMobiusSphere ha) x := by
  rw [hyperbolicPoissonIntegral_def, hyperbolicPoissonIntegral_def,
    integral_comp_unitBallMobiusSphere_mul_hyperbolicPoissonKernel ha
      (fun ζ ↦ hyperbolicPoissonKernel (unitBallMobius a x) ζ * φ ζ)]
  congr 1; ext η
  simp only [Function.comp_apply, coe_unitBallMobiusSphere]
  rw [mul_right_comm, hyperbolicPoissonKernel_unitBallMobius ha
      (ball_subset_closedBall hx) η.property]

/-- Orthogonal equivariance of `Real.hyperbolicPoissonIntegral`: for every surjective linear
isometry `U`, `P_h[φ](U x) = P_h[ζ ↦ φ (U ζ)](x)`. -/
theorem hyperbolicPoissonIntegral_comp_linearIsometryEquiv {n : ℕ}
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    hyperbolicPoissonIntegral φ (U x) =
      hyperbolicPoissonIntegral (fun ζ ↦ φ ⟨U ζ, by simp⟩) x := by
  rw [hyperbolicPoissonIntegral_def, hyperbolicPoissonIntegral_def,
    integral_uniformSphere_comp_linearIsometryEquiv U]
  congr 1; ext ζ
  change hyperbolicPoissonKernel (U x) (U ζ) * φ ⟨U ζ, _⟩ =
    hyperbolicPoissonKernel x ζ * φ ⟨U ζ, _⟩
  rw [hyperbolicPoissonKernel_linearIsometryEquiv]

end Equivariance

/-! ### Part 3: Regularity, differentiation under the integral sign, and Möbius gradient formula -/

section RegularityAndGradient

private lemma contDiffOn_fderiv_and_hyperbolicLaplacian_integral_mul {n : ℕ} {α : Type*}
    [MeasurableSpace α] {μ : Measure α} {K : Rn n → α → ℝ} {w : α → ℝ} {s : Set (Rn n)}
    (hs : IsOpen s) (hw_int : Integrable w μ)
    (hK_cd : ∀ a : α, ContDiffOn ℝ 2 (fun x ↦ K x a) s)
    (hK_meas : ∀ x ∈ s, ∀ i : ℕ, i ≤ 2 →
      AEStronglyMeasurable (fun a ↦ iteratedFDeriv ℝ i (fun y ↦ K y a) x) μ)
    (hK_bdd : ∃ C : ℕ → ℝ, ∀ a : α, ∀ x ∈ s, ∀ i : ℕ, i ≤ 2 →
      ‖iteratedFDeriv ℝ i (fun y ↦ K y a) x‖ ≤ C i) :
    ContDiffOn ℝ 2 (fun x ↦ ∫ a, K x a * w a ∂μ) s ∧
    (∀ x ∈ s, fderiv ℝ (fun y ↦ ∫ a, K y a * w a ∂μ) x =
      ∫ a, w a • fderiv ℝ (fun y ↦ K y a) x ∂μ) ∧
    (∀ x ∈ s, hyperbolicLaplacian (fun y ↦ ∫ a, K y a * w a ∂μ) x =
      ∫ a, w a * hyperbolicLaplacian (fun y ↦ K y a) x ∂μ) := by
  obtain ⟨C, hC⟩ := hK_bdd
  have hts : HasFTaylorSeriesUpToOn 2 (fun x ↦ ∫ a, K x a * w a ∂μ)
      (fun x i ↦ ∫ a, w a • iteratedFDeriv ℝ i (fun y ↦ K y a) x ∂μ) s := by
    refine hasFTaylorSeriesUpToOn_integral_of_le_bound (𝕜 := ℝ) (μ := μ) (n := (2 : ℕ∞ω))
      (F := fun x a ↦ K x a * w a)
      (p := fun x a i ↦ w a • iteratedFDeriv ℝ i (fun y ↦ K y a) x)
      (bound := fun i a ↦ ‖w a‖ * max (C i) 0) hs
      (fun x hx i hi ↦ hw_int.aestronglyMeasurable.smul (hK_meas x hx i (by exact_mod_cast hi)))
      (ae_of_all _ fun a x hx i hi ↦ by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left
          ((hC a x hx i (by exact_mod_cast hi)).trans (le_max_left _ _)) (norm_nonneg _))
      (fun _ _ ↦ hw_int.norm.mul_const _) (ae_of_all _ fun a ↦ ?_)
    have h2 : HasFTaylorSeriesUpToOn (2 : ℕ∞ω) (fun x ↦ K x a)
        (fun x i ↦ iteratedFDeriv ℝ i (fun y ↦ K y a) x) s :=
      ((hK_cd a).ftaylorSeriesWithin hs.uniqueDiffOn).congr_series fun i _ x hx ↦
        iteratedFDerivWithin_of_isOpen i hs hx
    let L : ℝ →L[ℝ] ℝ := w a • ContinuousLinearMap.id ℝ ℝ
    have h3 := h2.continuousLinearMap_comp L
    rw [show L ∘ (fun x ↦ K x a) = fun x ↦ K x a * w a by ext x; simp [L, mul_comm]] at h3
    exact h3.congr_series fun i _ x _ ↦ by ext v; simp [L, smul_eq_mul]
  have hint_iter : ∀ x ∈ s, ∀ i : ℕ, i ≤ 2 →
      Integrable (fun a ↦ w a • iteratedFDeriv ℝ i (fun y ↦ K y a) x) μ := fun x hx i hi ↦ by
    refine (hw_int.norm.mul_const (max (C i) 0)).mono'
      (hw_int.aestronglyMeasurable.smul (hK_meas x hx i hi)) (ae_of_all _ fun a ↦ ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left ((hC a x hx i hi).trans (le_max_left _ _)) (norm_nonneg _)
  have hiter_eq : ∀ x ∈ s, ∀ i : ℕ, i ≤ 2 →
      iteratedFDeriv ℝ i (fun y ↦ ∫ a, K y a * w a ∂μ) x =
        ∫ a, w a • iteratedFDeriv ℝ i (fun y ↦ K y a) x ∂μ := fun x hx i hi ↦ by
    rw [← iteratedFDerivWithin_of_isOpen i hs hx,
      ← hts.eq_iteratedFDerivWithin_of_uniqueDiffOn (by exact_mod_cast hi) hs.uniqueDiffOn hx]
  have hfderiv : ∀ x ∈ s, fderiv ℝ (fun y ↦ ∫ a, K y a * w a ∂μ) x =
      ∫ a, w a • fderiv ℝ (fun y ↦ K y a) x ∂μ := fun x hx ↦ by
    let e := (continuousMultilinearCurryFin1 ℝ (Rn n) ℝ).toContinuousLinearEquiv
    have h1 : ∀ f : Rn n → ℝ, fderiv ℝ f x = e (iteratedFDeriv ℝ 1 f x) := fun f ↦ by
      ext v; simp [e, iteratedFDeriv_one_apply]
    rw [h1, hiter_eq x hx 1 (by norm_num), ← e.integral_comp_comm]
    congr 1; ext a; simp [map_smul, h1]
  refine ⟨hts.contDiffOn, hfderiv, fun x hx ↦ ?_⟩
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hdiag : ∀ i : Fin n,
      iteratedFDeriv ℝ 2 (fun y ↦ ∫ a, K y a * w a ∂μ) x ![b i, b i] =
        ∫ a, w a * iteratedFDeriv ℝ 2 (fun y ↦ K y a) x ![b i, b i] ∂μ := fun i ↦ by
    rw [hiter_eq x hx 2 le_rfl,
      ContinuousMultilinearMap.integral_apply (hint_iter x hx 2 le_rfl)]
    rfl
  have hint_diag : ∀ i : Fin n,
      Integrable (fun a ↦ w a * iteratedFDeriv ℝ 2 (fun y ↦ K y a) x ![b i, b i]) μ := fun i ↦ by
    simpa [smul_eq_mul] using
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ Rn n) ℝ ![b i, b i]).integrable_comp
        (hint_iter x hx 2 le_rfl)
  have hlap : Δ (fun y ↦ ∫ a, K y a * w a ∂μ) x = ∫ a, w a * Δ (fun y ↦ K y a) x ∂μ := by
    rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis _ b) x]
    simp_rw [hdiag]
    rw [← integral_finsetSum Finset.univ (fun i _ ↦ hint_diag i)]
    congr 1; ext a
    rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis (fun y ↦ K y a) b) x,
      Finset.mul_sum]
  have hint_lap : Integrable (fun a ↦ w a * Δ (fun y ↦ K y a) x) μ :=
    (integrable_finsetSum Finset.univ fun i _ ↦ hint_diag i).congr (ae_of_all _ fun a ↦ by
      dsimp only
      rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis (fun y ↦ K y a) b) x,
        Finset.mul_sum])
  let e := (continuousMultilinearCurryFin1 ℝ (Rn n) ℝ).toContinuousLinearEquiv
  have hint_fd : Integrable (fun a ↦ w a • fderiv ℝ (fun y ↦ K y a) x) μ := by
    have h1 : ∀ a, fderiv ℝ (fun y ↦ K y a) x = e (iteratedFDeriv ℝ 1 (fun y ↦ K y a) x) :=
      fun a ↦ by ext v; simp [e, iteratedFDeriv_one_apply]
    simpa [h1, map_smul] using e.toContinuousLinearMap.integrable_comp
      (hint_iter x hx 1 (by norm_num))
  have hgrad : inner ℝ x (gradient (fun y ↦ ∫ a, K y a * w a ∂μ) x) =
      ∫ a, w a * inner ℝ x (gradient (fun y ↦ K y a) x) ∂μ := by
    simp only [inner_gradient_right, RCLike.conj_to_real]
    rw [hfderiv x hx]
    change (ContinuousLinearMap.apply ℝ ℝ x) (∫ a, w a • fderiv ℝ (fun y ↦ K y a) x ∂μ) = _
    rw [← (ContinuousLinearMap.apply ℝ ℝ x).integral_comp_comm hint_fd]
    rfl
  have hint_grad : Integrable (fun a ↦ w a * inner ℝ x (gradient (fun y ↦ K y a) x)) μ := by
    simpa [inner_gradient_right, RCLike.conj_to_real, smul_eq_mul] using
      (ContinuousLinearMap.apply ℝ ℝ x).integrable_comp hint_fd
  rw [hyperbolicLaplacian_def, hlap, hgrad, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hint_lap.const_mul _) (hint_grad.const_mul _)]
  congr 1; ext a
  rw [hyperbolicLaplacian_def]; ring

private lemma hyperbolicPoissonKernel_iteratedFDeriv_props {n : ℕ} {r : ℝ} (hr1 : r < 1) :
    (∀ ζ : Sn n, ContDiffOn ℝ 2 (fun x : Rn n ↦ hyperbolicPoissonKernel x (ζ : Rn n))
      (Metric.ball 0 r)) ∧
    (∀ x ∈ Metric.ball (0 : Rn n) r, ∀ i : ℕ, i ≤ 2 →
      AEStronglyMeasurable (fun ζ : Sn n ↦
        iteratedFDeriv ℝ i (fun y : Rn n ↦ hyperbolicPoissonKernel y (ζ : Rn n)) x)
        (TauCeti.Probability.uniformSphereMeasure (Rn n))) ∧
    (∃ C : ℕ → ℝ, ∀ ζ : Sn n, ∀ x ∈ Metric.ball (0 : Rn n) r, ∀ i : ℕ, i ≤ 2 →
      ‖iteratedFDeriv ℝ i (fun y : Rn n ↦ hyperbolicPoissonKernel y (ζ : Rn n)) x‖ ≤ C i) := by
  let Ω : Set (Rn n × Rn n) := {p | 0 < ‖p.1 - p.2‖}
  have hΩ_open : IsOpen Ω := isOpen_lt continuous_const (continuous_fst.sub continuous_snd).norm
  let G : Rn n × Rn n → ℝ := fun p ↦ hyperbolicPoissonKernel p.1 p.2
  have hG_cd : ContDiffOn ℝ 2 G Ω := by
    rw [show G = fun q : Rn n × Rn n ↦ ((1 - ‖q.1‖ ^ 2) / ‖q.1 - q.2‖ ^ 2) ^ (n - 1) from
      funext fun q ↦ hyperbolicPoissonKernel_def q.1 q.2]
    intro p hp
    have hnum : ContDiffAt ℝ 2 (fun q : Rn n × Rn n ↦ 1 - ‖q.1‖ ^ 2) p :=
      contDiffAt_const.sub ((contDiff_norm_sq ℝ).comp contDiff_fst).contDiffAt
    have hden : ContDiffAt ℝ 2 (fun q : Rn n × Rn n ↦ ‖q.1 - q.2‖ ^ 2) p :=
      ((contDiff_norm_sq ℝ).comp (contDiff_fst.sub contDiff_snd)).contDiffAt
    have hne : ‖p.1 - p.2‖ ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hp)
    exact ((hnum.div hden hne).pow (n - 1)).contDiffWithinAt
  have hmem_Ω_ball : ∀ {x : Rn n} {ζ : Sn n}, x ∈ Metric.ball (0 : Rn n) 1 → (x, (ζ : Rn n)) ∈ Ω :=
    fun {x} {ζ} hx ↦ norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ by
      have h1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
      have h2 : ‖(ζ : Rn n)‖ = 1 := norm_eq_of_mem_sphere ζ
      have hxζ : x = (ζ : Rn n) := h
      linarith [hxζ ▸ h2])
  have hmem_Ω : ∀ {x : Rn n} {ζ : Sn n},
      x ∈ Metric.closedBall (0 : Rn n) r → (x, (ζ : Rn n)) ∈ Ω :=
    fun {x} {ζ} hx ↦ hmem_Ω_ball (by
      rw [mem_ball_zero_iff]; exact (mem_closedBall_zero_iff.mp hx).trans_lt hr1)
  have hiter_eq : ∀ (ζ : Sn n) (x : Rn n), x ∈ Metric.closedBall (0 : Rn n) r → ∀ i : ℕ, i ≤ 2 →
      iteratedFDeriv ℝ i (fun y ↦ hyperbolicPoissonKernel y ζ) x =
        (iteratedFDeriv ℝ i G (x, (ζ : Rn n))).compContinuousLinearMap
          (fun _ ↦ ContinuousLinearMap.inl ℝ (Rn n) (Rn n)) := fun ζ x hx i hi ↦ by
    let g : Rn n →ᴬ[ℝ] Rn n × Rn n :=
      { toFun := fun y ↦ (y, (ζ : Rn n))
        linear := LinearMap.inl ℝ (Rn n) (Rn n)
        map_vadd' := fun _ _ ↦ by simp
        cont := continuous_id.prodMk continuous_const }
    have hx1 : x ∈ Metric.ball (0 : Rn n) 1 := by
      rw [mem_ball_zero_iff]; exact (mem_closedBall_zero_iff.mp hx).trans_lt hr1
    have h_eq := (((hG_cd.ftaylorSeriesWithin hΩ_open.uniqueDiffOn).comp_continuousAffineMap g).mono
      (fun y hy ↦ hmem_Ω_ball hy : Metric.ball (0 : Rn n) 1 ⊆ g ⁻¹' Ω)
      ).eq_iteratedFDerivWithin_of_uniqueDiffOn (m := i) (by exact_mod_cast hi)
        isOpen_ball.uniqueDiffOn hx1
    have hg_lin : g.contLinear = ContinuousLinearMap.inl ℝ (Rn n) (Rn n) := by ext v <;> simp [g]
    rw [iteratedFDerivWithin_of_isOpen i isOpen_ball hx1] at h_eq
    simpa only [ftaylorSeriesWithin, iteratedFDerivWithin_of_isOpen i hΩ_open (hmem_Ω hx),
      hg_lin, ContinuousAffineMap.coe_mk, AffineMap.coe_mk, g, G, Function.comp_def] using h_eq.symm
  have hcont_iter : ∀ i : ℕ, i ≤ 2 →
      ContinuousOn (fun p : Rn n × Sn n ↦
        (iteratedFDeriv ℝ i G (p.1, (p.2 : Rn n))).compContinuousLinearMap
          (fun _ ↦ ContinuousLinearMap.inl ℝ (Rn n) (Rn n)))
        (Metric.closedBall (0 : Rn n) r ×ˢ univ) := fun i hi ↦ by
    have hG_i : ContinuousOn (iteratedFDeriv ℝ i G) Ω :=
      (hG_cd.continuousOn_iteratedFDerivWithin (by exact_mod_cast hi) hΩ_open.uniqueDiffOn).congr
        fun p hp ↦ (iteratedFDerivWithin_of_isOpen i hΩ_open hp).symm
    exact (ContinuousMultilinearMap.compContinuousLinearMapL
      (fun _ : Fin i ↦ ContinuousLinearMap.inl ℝ (Rn n) (Rn n))).continuous.comp_continuousOn
      (hG_i.comp (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)).continuousOn
        (fun p (hp : p ∈ Metric.closedBall (0 : Rn n) r ×ˢ univ) ↦ hmem_Ω hp.1))
  refine ⟨fun ζ x hx ↦ (contDiffAt_hyperbolicPoissonKernel_left
    (ball_subset_ball hr1.le hx) ζ.property).contDiffWithinAt, ?_, ?_⟩
  · intro x hx i hi
    have hx_cl := ball_subset_closedBall hx
    rw [show (fun ζ : Sn n ↦ iteratedFDeriv ℝ i (fun y ↦ hyperbolicPoissonKernel y ζ) x) = _ from
      funext fun ζ ↦ hiter_eq ζ x hx_cl i hi]
    exact ((hcont_iter i hi).comp_continuous (continuous_const.prodMk continuous_id)
      fun ζ ↦ ⟨hx_cl, mem_univ ζ⟩).aestronglyMeasurable
  · have hex : ∀ i : ℕ, ∃ B : ℝ, ∀ ζ : Sn n, ∀ x ∈ Metric.ball (0 : Rn n) r, i ≤ 2 →
        ‖iteratedFDeriv ℝ i (fun y ↦ hyperbolicPoissonKernel y ζ) x‖ ≤ B := fun i ↦ by
      by_cases hi : i ≤ 2
      · obtain ⟨B, hB⟩ := ((isCompact_closedBall (0 : Rn n) r).prod
          isCompact_univ).exists_bound_of_continuousOn (hcont_iter i hi)
        exact ⟨B, fun ζ x hx _ ↦ by
          rw [hiter_eq ζ x (ball_subset_closedBall hx) i hi]
          exact hB (x, ζ) ⟨ball_subset_closedBall hx, mem_univ ζ⟩⟩
      · exact ⟨0, fun _ _ _ h ↦ False.elim (hi h)⟩
    choose C hC using hex
    exact ⟨C, fun ζ x hx i hi ↦ hC i ζ x hx hi⟩

/-- `Real.hyperbolicPoissonIntegral φ` is `C²` on `Metric.ball 0 1` for every integrable boundary
function `φ`. -/
theorem contDiffOn_hyperbolicPoissonIntegral {n : ℕ}
    {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hφ : Integrable φ (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)))) :
    ContDiffOn ℝ 2 (hyperbolicPoissonIntegral φ) (Metric.ball 0 1) := by
  intro x hx
  obtain ⟨r, hr1, hx_r⟩ := exists_ball_lt_one hx
  obtain ⟨hcd, hmeas, hbdd⟩ := hyperbolicPoissonKernel_iteratedFDeriv_props (n := n) hr1
  exact ((contDiffOn_fderiv_and_hyperbolicLaplacian_integral_mul isOpen_ball hφ hcd hmeas hbdd).1
    |>.contDiffAt (isOpen_ball.mem_nhds hx_r)).contDiffWithinAt

/-- Differentiation under the integral sign for `Real.hyperbolicPoissonIntegral`: the Euclidean
gradient at `x ∈ Metric.ball 0 1` is given by integrating
`φ ζ • gradient (fun y ↦ hyperbolicPoissonKernel y ζ) x` against `uniformSphereMeasure`. -/
theorem hasGradientAt_hyperbolicPoissonIntegral {n : ℕ}
    {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hφ : Integrable φ (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball 0 1) :
    HasGradientAt (hyperbolicPoissonIntegral φ)
      (∫ ζ, φ ζ • gradient (fun y ↦ hyperbolicPoissonKernel y ζ) x
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) x := by
  obtain ⟨r, hr1, hx_r⟩ := exists_ball_lt_one hx
  obtain ⟨hcd, hmeas, hbdd⟩ := hyperbolicPoissonKernel_iteratedFDeriv_props (n := n) hr1
  have ⟨hP_cd, hP_fd, _⟩ :=
    contDiffOn_fderiv_and_hyperbolicLaplacian_integral_mul isOpen_ball hφ hcd hmeas hbdd
  rw [hasGradientAt_iff_hasFDerivAt]
  refine ((hP_cd.contDiffAt (isOpen_ball.mem_nhds hx_r)).differentiableAt
    (by norm_num)).hasFDerivAt.congr_fderiv ?_
  rw [hP_fd x hx_r]
  let ψ := (InnerProductSpace.toDual ℝ (Rn n)).symm.toContinuousLinearEquiv
  have hcomm : ψ (∫ ζ, φ ζ • fderiv ℝ (fun y ↦ hyperbolicPoissonKernel y ζ) x
      ∂TauCeti.Probability.uniformSphereMeasure (Rn n)) =
      ∫ ζ, φ ζ • gradient (fun y ↦ hyperbolicPoissonKernel y ζ) x
      ∂TauCeti.Probability.uniformSphereMeasure (Rn n) := by
    rw [← ψ.integral_comp_comm]
    congr 1; ext ζ; simp [map_smul, ψ, gradient]
  simpa [ψ] using congrArg (InnerProductSpace.toDual ℝ (Rn n)) hcomm

/-- Explicit Euclidean gradient of `Real.hyperbolicPoissonIntegral φ` at `x ∈ Metric.ball 0 1`. -/
theorem gradient_hyperbolicPoissonIntegral {n : ℕ}
    {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hφ : Integrable φ (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball 0 1) :
    gradient (hyperbolicPoissonIntegral φ) x =
      ∫ ζ, φ ζ • gradient (fun y ↦ hyperbolicPoissonKernel y ζ) x
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) :=
  (hasGradientAt_hyperbolicPoissonIntegral hφ hx).gradient

/-- Directional derivative formula for `Real.hyperbolicPoissonIntegral φ` at `x ∈ Metric.ball 0 1`:
`⟪∇ P_h[φ](x), l⟫_ℝ = ∫ ζ, ⟪∇_x P_h(x, ζ), l⟫_ℝ * φ ζ ∂σ`. -/
theorem inner_gradient_hyperbolicPoissonIntegral {n : ℕ}
    {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hφ : Integrable φ (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball 0 1)
    (l : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (gradient (hyperbolicPoissonIntegral φ) x) l =
      ∫ ζ, inner ℝ (gradient (fun y ↦ hyperbolicPoissonKernel y ζ) x) l * φ ζ
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) := by
  obtain ⟨r, hr1, hx_r⟩ := exists_ball_lt_one hx
  obtain ⟨_, hmeas, C, hC⟩ := hyperbolicPoissonKernel_iteratedFDeriv_props (n := n) hr1
  have hint_grad : Integrable
      (fun ζ : Sn n ↦ φ ζ • gradient (fun y ↦ hyperbolicPoissonKernel y ζ) x)
      (TauCeti.Probability.uniformSphereMeasure (Rn n)) := by
    let e := (continuousMultilinearCurryFin1 ℝ (Rn n) ℝ).toContinuousLinearEquiv
    let ψ := (InnerProductSpace.toDual ℝ (Rn n)).symm.toContinuousLinearEquiv.toContinuousLinearMap
    have h1 : ∀ ζ : Sn n, gradient (fun y ↦ hyperbolicPoissonKernel y ζ) x =
        ψ (e (iteratedFDeriv ℝ 1 (fun y ↦ hyperbolicPoissonKernel y ζ) x)) := fun ζ ↦
      congrArg (InnerProductSpace.toDual ℝ (Rn n)).symm
        (by ext v; simp [e, iteratedFDeriv_one_apply])
    have hiter_int : Integrable (fun ζ : Sn n ↦
        φ ζ • iteratedFDeriv ℝ 1 (fun y ↦ hyperbolicPoissonKernel y ζ) x)
        (TauCeti.Probability.uniformSphereMeasure (Rn n)) := by
      refine (hφ.norm.mul_const (max (C 1) 0)).mono'
        (hφ.aestronglyMeasurable.smul (hmeas x hx_r 1 (by norm_num))) (ae_of_all _ fun ζ ↦ ?_)
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left ((hC ζ x hx_r 1 (by norm_num)).trans (le_max_left _ _))
        (norm_nonneg _)
    simpa [h1, map_smul] using (ψ.comp e.toContinuousLinearMap).integrable_comp hiter_int
  rw [gradient_hyperbolicPoissonIntegral hφ hx, real_inner_comm]
  change (innerSL ℝ l) (∫ ζ : Sn n, φ ζ • gradient (fun y ↦ hyperbolicPoissonKernel y ζ) x
      ∂TauCeti.Probability.uniformSphereMeasure (Rn n)) = _
  rw [← (innerSL ℝ l).integral_comp_comm hint_grad]
  congr 1; ext ζ
  rw [innerSL_apply_apply, real_inner_comm, real_inner_smul_left, mul_comm]

/-- Every hyperbolic Poisson integral of an integrable boundary function is hyperbolic harmonic on
`Metric.ball 0 1`. -/
theorem isHyperbolicHarmonic_hyperbolicPoissonIntegral {n : ℕ}
    {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hφ : Integrable φ (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)))) :
    IsHyperbolicHarmonic (hyperbolicPoissonIntegral φ) := by
  rw [isHyperbolicHarmonic_iff]
  refine ⟨contDiffOn_hyperbolicPoissonIntegral hφ, fun x hx ↦ ?_⟩
  obtain ⟨r, hr1, hx_r⟩ := exists_ball_lt_one hx
  obtain ⟨hcd, hmeas, hbdd⟩ := hyperbolicPoissonKernel_iteratedFDeriv_props (n := n) hr1
  rw [show hyperbolicPoissonIntegral φ = fun y ↦ ∫ ζ, hyperbolicPoissonKernel y ζ * φ ζ
      ∂TauCeti.Probability.uniformSphereMeasure (Rn n) from rfl,
    (contDiffOn_fderiv_and_hyperbolicLaplacian_integral_mul isOpen_ball hφ hcd hmeas hbdd).2.2
      x hx_r]
  simp [hyperbolicLaplacian_hyperbolicPoissonKernel hx]

/-! #### Origin and Möbius gradient representation formulas -/

/-- Origin gradient formula for `Real.hyperbolicPoissonIntegral φ`:
`∇ P_h[φ](0) = (2 * (n - 1)) • ∫ ζ, φ ζ • ζ ∂σ`. -/
theorem gradient_hyperbolicPoissonIntegral_zero {n : ℕ}
    {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hφ : Integrable φ (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)))) :
    gradient (hyperbolicPoissonIntegral φ) 0 =
      (2 * ((n - 1 : ℕ) : ℝ)) • ∫ ζ, φ ζ • (ζ : EuclideanSpace ℝ (Fin n))
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) := by
  rw [gradient_hyperbolicPoissonIntegral hφ (mem_ball_self zero_lt_one), ← integral_smul]
  congr 1; ext ζ
  rw [gradient_hyperbolicPoissonKernel_zero ζ.property, smul_comm]

/-- Origin directional derivative formula for `Real.hyperbolicPoissonIntegral φ`:
`⟪∇ P_h[φ](0), l⟫_ℝ = 2 * (n - 1) * ∫ ζ, ⟪ζ, l⟫_ℝ * φ ζ ∂σ`. -/
theorem inner_gradient_hyperbolicPoissonIntegral_zero {n : ℕ}
    {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hφ : Integrable φ (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))))
    (l : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (gradient (hyperbolicPoissonIntegral φ) 0) l =
      (2 * ((n - 1 : ℕ) : ℝ)) * ∫ ζ, inner ℝ (ζ : EuclideanSpace ℝ (Fin n)) l * φ ζ
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) := by
  rw [inner_gradient_hyperbolicPoissonIntegral hφ (mem_ball_self zero_lt_one) l,
    ← integral_const_mul]
  congr 1; ext ζ
  rw [gradient_hyperbolicPoissonKernel_zero ζ.property, real_inner_smul_left, mul_assoc]

/-- Chain-rule gradient at `0` for `u ∘ unitBallMobius a`:
`HasGradientAt (u ∘ unitBallMobius a) (-(1 - ‖a‖²) • gradient u a) 0`. -/
theorem hasGradientAt_comp_unitBallMobius_zero {n : ℕ} {a : EuclideanSpace ℝ (Fin n)}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : DifferentiableAt ℝ u a) :
    HasGradientAt (u ∘ unitBallMobius a) (-(1 - ‖a‖ ^ 2) • gradient u a) 0 := by
  have h1 : HasFDerivAt u (toDual ℝ (Rn n) (gradient u a)) (unitBallMobius a 0) := by
    rw [unitBallMobius_zero_right]; exact hu.hasGradientAt.hasFDerivAt
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (h1.comp 0 (hasFDerivAt_unitBallMobius_zero a)).congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
    toDual_apply_apply, real_inner_smul_right, real_inner_smul_left]

/-- Explicit gradient at `0` for `u ∘ unitBallMobius a`:
`gradient (u ∘ unitBallMobius a) 0 = -(1 - ‖a‖²) • gradient u a`. -/
theorem gradient_comp_unitBallMobius_zero {n : ℕ} {a : EuclideanSpace ℝ (Fin n)}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : DifferentiableAt ℝ u a) :
    gradient (u ∘ unitBallMobius a) 0 = -(1 - ‖a‖ ^ 2) • gradient u a :=
  (hasGradientAt_comp_unitBallMobius_zero hu).gradient

/-- **Möbius gradient representation formula** for `Real.hyperbolicPoissonIntegral φ` at any
interior point `x ∈ Metric.ball 0 1`:
`∇ P_h[φ](x) = -(2 * (n - 1) / (1 - ‖x‖²)) • ∫ η, φ (φ_x(η)) • η ∂σ`. -/
theorem gradient_hyperbolicPoissonIntegral_eq_mobius {n : ℕ} [NeZero n]
    {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hφ : Integrable φ (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball 0 1) :
    gradient (hyperbolicPoissonIntegral φ) x =
      -((2 * ((n - 1 : ℕ) : ℝ)) / (1 - ‖x‖ ^ 2)) •
        ∫ η, φ (unitBallMobiusSphere hx η) • (η : EuclideanSpace ℝ (Fin n))
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) := by
  have hx1 : 1 - ‖x‖ ^ 2 ≠ 0 := by rw [mem_ball_zero_iff] at hx; nlinarith [norm_nonneg x]
  have hev : (hyperbolicPoissonIntegral φ) ∘ unitBallMobius x =ᶠ[𝓝 (0 : Rn n)]
      hyperbolicPoissonIntegral (φ ∘ unitBallMobiusSphere hx) := by
    filter_upwards [ball_mem_nhds (0 : Rn n) zero_lt_one] with w hw
    exact hyperbolicPoissonIntegral_comp_unitBallMobius hx hw φ
  have hgrad_eq := hev.gradient_eq
  have hdiff := (hasGradientAt_hyperbolicPoissonIntegral hφ hx).differentiableAt
  rw [gradient_comp_unitBallMobius_zero hdiff,
    gradient_hyperbolicPoissonIntegral_zero (integrable_comp_unitBallMobiusSphere hx hφ)]
    at hgrad_eq
  have hinv := congrArg (fun v : Rn n ↦ (-(1 - ‖x‖ ^ 2))⁻¹ • v) hgrad_eq
  rw [smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr hx1), one_smul, smul_smul] at hinv
  rw [hinv]
  congr 1; field_simp [hx1]

/-- **Möbius directional derivative formula** for `Real.hyperbolicPoissonIntegral φ` at any
interior point `x ∈ Metric.ball 0 1`:
`⟪∇ P_h[φ](x), l⟫_ℝ = -(2 * (n - 1) / (1 - ‖x‖²)) * ∫ η, ⟪η, l⟫_ℝ * φ (φ_x(η)) ∂σ`. -/
theorem inner_gradient_hyperbolicPoissonIntegral_eq_mobius {n : ℕ} [NeZero n]
    {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hφ : Integrable φ (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball 0 1)
    (l : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (gradient (hyperbolicPoissonIntegral φ) x) l =
      -((2 * ((n - 1 : ℕ) : ℝ)) / (1 - ‖x‖ ^ 2)) *
        ∫ η, inner ℝ (η : EuclideanSpace ℝ (Fin n)) l * φ (unitBallMobiusSphere hx η)
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) := by
  have hint_comp := integrable_comp_unitBallMobiusSphere hx hφ
  have hint_vec : Integrable (fun η : Sn n ↦ φ (unitBallMobiusSphere hx η) • (η : Rn n))
      (TauCeti.Probability.uniformSphereMeasure (Rn n)) := by
    refine hint_comp.norm.mono'
      (hint_comp.aestronglyMeasurable.smul continuous_subtypeVal.aestronglyMeasurable)
      (ae_of_all _ fun η ↦ ?_)
    rw [norm_smul, norm_eq_of_mem_sphere η, mul_one]; rfl
  rw [gradient_hyperbolicPoissonIntegral_eq_mobius hφ hx, real_inner_smul_left, real_inner_comm]
  congr 1
  change (innerSL ℝ l) (∫ η : Sn n, φ (unitBallMobiusSphere hx η) • (η : Rn n)
      ∂TauCeti.Probability.uniformSphereMeasure (Rn n)) = _
  rw [← (innerSL ℝ l).integral_comp_comm hint_vec]
  congr 1; ext η
  rw [innerSL_apply_apply, real_inner_comm, real_inner_smul_left, mul_comm]

/-- Origin gradient norm bound under an `L^∞` boundary bound: if `|φ ζ| ≤ M` a.e., then
`‖∇ P_h[φ](0)‖ ≤ 2 * (n - 1) * M`. -/
theorem norm_gradient_hyperbolicPoissonIntegral_zero_le_of_abs_le {n : ℕ} [NeZero n]
    {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hφ : Integrable φ (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))))
    {M : ℝ}
    (hbound : ∀ᵐ ζ ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)),
      |φ ζ| ≤ M) :
    ‖gradient (hyperbolicPoissonIntegral φ) 0‖ ≤ (2 * ((n - 1 : ℕ) : ℝ)) * M := by
  have := nontrivial_Rn (n := n)
  let σ := TauCeti.Probability.uniformSphereMeasure (Rn n)
  have hint_vec : Integrable (fun ζ : Sn n ↦ φ ζ • (ζ : Rn n)) σ := by
    refine hφ.norm.mono'
      (hφ.aestronglyMeasurable.smul continuous_subtypeVal.aestronglyMeasurable)
      (ae_of_all _ fun ζ ↦ ?_)
    rw [norm_smul, norm_eq_of_mem_sphere ζ, mul_one]
  rw [gradient_hyperbolicPoissonIntegral_zero hφ, norm_smul,
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * ((n - 1 : ℕ) : ℝ))]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae hint_vec.norm
    (integrable_const M) ?_).trans (by simp [measureReal_def]))
  filter_upwards [hbound] with ζ hζ
  rw [norm_smul, Real.norm_eq_abs, norm_eq_of_mem_sphere ζ, mul_one]
  exact hζ

/-- Interior Schwarz–Pick gradient bound under an `L^∞` boundary bound: if `|φ ζ| ≤ M` a.e., then
`‖∇ P_h[φ](x)‖ ≤ 2 * (n - 1) * M / (1 - ‖x‖²)` for every `x ∈ Metric.ball 0 1`. -/
theorem norm_gradient_hyperbolicPoissonIntegral_le_of_abs_le {n : ℕ} [NeZero n]
    {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hφ : Integrable φ (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))))
    {M : ℝ}
    (hbound : ∀ᵐ ζ ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)),
      |φ ζ| ≤ M)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball 0 1) :
    ‖gradient (hyperbolicPoissonIntegral φ) x‖ ≤
      (2 * ((n - 1 : ℕ) : ℝ)) * M / (1 - ‖x‖ ^ 2) := by
  have hx1 : 0 < 1 - ‖x‖ ^ 2 := by rw [mem_ball_zero_iff] at hx; nlinarith [norm_nonneg x]
  have hcomp_bound : ∀ᵐ η ∂TauCeti.Probability.uniformSphereMeasure (Rn n),
      |(φ ∘ unitBallMobiusSphere hx) η| ≤ M :=
    (quasiMeasurePreserving_unitBallMobiusSphere hx).ae hbound
  have h0 := norm_gradient_hyperbolicPoissonIntegral_zero_le_of_abs_le
    (integrable_comp_unitBallMobiusSphere hx hφ) hcomp_bound
  have hev : (hyperbolicPoissonIntegral φ) ∘ unitBallMobius x =ᶠ[𝓝 (0 : Rn n)]
      hyperbolicPoissonIntegral (φ ∘ unitBallMobiusSphere hx) := by
    filter_upwards [ball_mem_nhds (0 : Rn n) zero_lt_one] with w hw
    exact hyperbolicPoissonIntegral_comp_unitBallMobius hx hw φ
  have hdiff := (hasGradientAt_hyperbolicPoissonIntegral hφ hx).differentiableAt
  rw [← hev.gradient_eq, gradient_comp_unitBallMobius_zero hdiff,
    norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hx1] at h0
  exact (le_div_iff₀ hx1).mpr (by linarith)

end RegularityAndGradient

/-! ### Part 4: Spherical coordinate second moment and three-dimensional witness -/

section Witnesses

/-- Second moment of a coordinate function on the unit sphere of `EuclideanSpace ℝ (Fin n)`
(`n ≥ 1`): `∫ ζ, (ζ i)² ∂σ = 1 / n`. -/
theorem integral_coord_sq_uniformSphereMeasure {n : ℕ} [NeZero n] (i : Fin n) :
    ∫ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      ((ζ : EuclideanSpace ℝ (Fin n)) i) ^ 2
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) = (n : ℝ)⁻¹ := by
  have := nontrivial_Rn (n := n)
  let σ := TauCeti.Probability.uniformSphereMeasure (Rn n)
  have hsymm : ∀ j : Fin n,
      ∫ ζ : Sn n, ((ζ : Rn n) i) ^ 2 ∂σ = ∫ ζ : Sn n, ((ζ : Rn n) j) ^ 2 ∂σ := fun j ↦ by
    let U : Rn n ≃ₗᵢ[ℝ] Rn n := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j)
    rw [integral_uniformSphere_comp_linearIsometryEquiv U]
    congr 1; ext ζ
    simp [U, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft']
  have hint : ∀ j : Fin n, Integrable (fun ζ : Sn n ↦ ((ζ : Rn n) j) ^ 2) σ := fun j ↦
    integrable_compact (((EuclideanSpace.proj j).continuous.comp continuous_subtypeVal).pow 2)
  have hsum : (n : ℝ) * ∫ ζ : Sn n, ((ζ : Rn n) i) ^ 2 ∂σ = 1 := by
    calc
      (n : ℝ) * ∫ ζ : Sn n, ((ζ : Rn n) i) ^ 2 ∂σ
          = ∑ j : Fin n, ∫ ζ : Sn n, ((ζ : Rn n) j) ^ 2 ∂σ := by
            simp_rw [← hsymm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = ∫ ζ : Sn n, ∑ j : Fin n, ((ζ : Rn n) j) ^ 2 ∂σ :=
            (integral_finsetSum Finset.univ fun j _ ↦ hint j).symm
      _ = ∫ ζ : Sn n, (1 : ℝ) ∂σ := by
            congr 1; ext ζ
            have hnorm := EuclideanSpace.norm_sq_eq (ζ : Rn n)
            rw [norm_eq_of_mem_sphere ζ, one_pow] at hnorm
            simpa only [Real.norm_eq_abs, sq_abs] using hnorm.symm
      _ = 1 := by simp [measureReal_def]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  exact eq_inv_of_mul_eq_one_right (by linarith)

/-- Three-dimensional non-vacuity witness on `EuclideanSpace ℝ (Fin 3)` for the first coordinate
function `φ(ζ) = ζ 0`: `hyperbolicPoissonIntegral φ` is hyperbolic harmonic on `Metric.ball 0 1`,
vanishes at the origin, and has directional derivative `4 / 3` along `e₀ = (1, 0, 0)` at `0`. -/
theorem hyperbolicPoissonIntegral_coord_zero_fin_three_witness :
    let φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ :=
      fun ζ ↦ (ζ : EuclideanSpace ℝ (Fin 3)) 0
    let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    IsHyperbolicHarmonic (hyperbolicPoissonIntegral φ) ∧
      hyperbolicPoissonIntegral φ 0 = 0 ∧
      inner ℝ (gradient (hyperbolicPoissonIntegral φ) 0) e₀ = 4 / 3 := by
  intro φ e₀
  let σ := TauCeti.Probability.uniformSphereMeasure (Rn 3)
  have hφ_cont : Continuous φ := (EuclideanSpace.proj (0 : Fin 3)).continuous.comp
    continuous_subtypeVal
  have hφ_int : Integrable φ σ := integrable_compact hφ_cont
  have hval0 : hyperbolicPoissonIntegral φ 0 = 0 := by
    rw [hyperbolicPoissonIntegral_zero_apply]
    have hvec : Integrable (fun ζ : Sn 3 ↦ (ζ : Rn 3)) σ :=
      continuous_subtypeVal.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hcomm := (EuclideanSpace.proj (0 : Fin 3)).integral_comp_comm hvec
    rw [TauCeti.Probability.integral_coe_uniformSphereMeasure, map_zero] at hcomm
    exact hcomm
  have hgrad0 : inner ℝ (gradient (hyperbolicPoissonIntegral φ) 0) e₀ = 4 / 3 := by
    rw [inner_gradient_hyperbolicPoissonIntegral_zero hφ_int e₀]
    have hinner : ∀ ζ : Sn 3, inner ℝ (ζ : Rn 3) e₀ * φ ζ = ((ζ : Rn 3) 0) ^ 2 := fun ζ ↦ by
      simp [e₀, φ, EuclideanSpace.inner_single_right, sq]
    simp_rw [hinner]
    rw [integral_coord_sq_uniformSphereMeasure (0 : Fin 3)]
    norm_num
  exact ⟨isHyperbolicHarmonic_hyperbolicPoissonIntegral hφ_int, hval0, hgrad0⟩

end Witnesses

end Real

end
