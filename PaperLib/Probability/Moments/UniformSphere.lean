module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Probability.Distributions.Dirichlet.Moments
import TauCeti.Probability.Distributions.Uniform.Sphere.Dirichlet

/-!
# Isometry Invariance, Moments, and Concentration on the Unit Sphere

This module develops orthogonal, permutation, and sign-reflection invariance for the uniform
probability measure `TauCeti.Probability.uniformSphereMeasure` on unit spheres, compactness-based
Bochner integrability of continuous observables, exact second and fourth coordinate moments on
`EuclideanSpace ℝ ι`, strict domination and polar concentration of higher even-power moments, and
existence of strictly positive, bounded, coordinate-even continuous densities matching arbitrary
strictly positive second-moment profiles.

## Main declarations

* `ProbabilityTheory.sphereMeasurableEquiv`, `ProbabilityTheory.sphereMeasurableEquiv_def`,
  `ProbabilityTheory.coe_sphereMeasurableEquiv_apply`,
  `ProbabilityTheory.coe_sphereMeasurableEquiv_symm_apply`,
  `ProbabilityTheory.continuous_sphereMeasurableEquiv`,
  `ProbabilityTheory.map_sphereMeasurableEquiv_uniformSphereMeasure`,
  `ProbabilityTheory.integral_sphereMeasurableEquiv_uniformSphereMeasure`: restriction of a real
  linear isometric equivalence to a measurable equivalence of unit spheres, preserving
  `uniformSphereMeasure` and Bochner integrals of arbitrary observables.
* `ProbabilityTheory.spherePermEquiv`, `ProbabilityTheory.spherePermEquiv_def`,
  `ProbabilityTheory.spherePermEquiv_apply`, `ProbabilityTheory.spherePermEquiv_symm_apply`,
  `ProbabilityTheory.continuous_spherePermEquiv`,
  `ProbabilityTheory.map_spherePermEquiv_uniformSphereMeasure`,
  `ProbabilityTheory.integral_spherePermEquiv_uniformSphereMeasure`: coordinate permutation
  invariance on `Metric.sphere (0 : EuclideanSpace ℝ ι) 1`.
* `ProbabilityTheory.signLinearIsometryEquiv`, `ProbabilityTheory.signLinearIsometryEquiv_def`,
  `ProbabilityTheory.signLinearIsometryEquiv_apply`,
  `ProbabilityTheory.signLinearIsometryEquiv_symm_apply`,
  `ProbabilityTheory.sphereSignEquiv`, `ProbabilityTheory.sphereSignEquiv_def`,
  `ProbabilityTheory.sphereSignEquiv_apply`, `ProbabilityTheory.sphereSignEquiv_symm_apply`,
  `ProbabilityTheory.continuous_sphereSignEquiv`,
  `ProbabilityTheory.map_sphereSignEquiv_uniformSphereMeasure`,
  `ProbabilityTheory.integral_sphereSignEquiv_uniformSphereMeasure`: coordinate sign-reflection
  invariance on `Metric.sphere (0 : EuclideanSpace ℝ ι) 1`.
* `ProbabilityTheory.isOpenPosMeasure_uniformSphereMeasure`,
  `ProbabilityTheory.integrable_of_continuous_uniformSphereMeasure`: open-set positivity and
  Bochner integrability of every continuous observable on `Metric.sphere (0 : E) 1`.
* `ProbabilityTheory.integral_sq_eval_uniformSphereMeasure`,
  `ProbabilityTheory.integral_mul_eval_uniformSphereMeasure_of_ne`,
  `ProbabilityTheory.integral_pow_four_eval_uniformSphereMeasure`,
  `ProbabilityTheory.integral_sq_mul_sq_eval_uniformSphereMeasure_of_ne`: exact second and fourth
  coordinate moments `1 / d`, `0`, `3 / (d * (d + 2))`, and `1 / (d * (d + 2))`.
* `ProbabilityTheory.integral_pow_even_eval_pos_uniformSphereMeasure`,
  `ProbabilityTheory.integral_pow_even_mul_sq_lt_uniformSphereMeasure`,
  `ProbabilityTheory.tendsto_ratio_pow_even_mul_sq_uniformSphereMeasure`: positivity, strict
  domination, and asymptotic polar concentration of higher even-power spherical moments.
* `ProbabilityTheory.exists_pos_continuous_even_integral_mul_sq_eq`: existence of a strictly
  positive, bounded, coordinate-even continuous weight `η` matching any strictly positive vector
  `C : ι → ℝ` via `∫ u, η u * (u.val i) ^ 2 ∂uniformSphereMeasure (EuclideanSpace ℝ ι) = C i`.
* `ProbabilityTheory.integral_sq_eval_uniformSphereMeasure_fin_two`,
  `ProbabilityTheory.integral_pow_four_eval_uniformSphereMeasure_fin_two`,
  `ProbabilityTheory.integral_sq_mul_sq_eval_uniformSphereMeasure_fin_two`,
  `ProbabilityTheory.exists_pos_continuous_even_integral_mul_sq_eq_fin_two`,
  `ProbabilityTheory.exists_pos_continuous_even_integral_mul_sq_eq_fin_two_three_one`: concrete
  low-dimensional witnesses on `Fin 2`.

## References

* Weijie Su, *Isotropic Curvature Model for Understanding Deep Learning Optimization: Is
  Gradient Orthogonalization Optimal?*, arXiv:2511.00674 (2025) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators Topology

namespace ProbabilityTheory

/-! ### Isometry, permutation, and sign invariance on unit spheres -/

section IsometryEquiv

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- Restriction of a real linear isometric equivalence `T : E ≃ₗᵢ[ℝ] F` to a measurable
equivalence between the unit spheres `Metric.sphere (0 : E) 1` and `Metric.sphere (0 : F) 1`. -/
def sphereMeasurableEquiv (T : E ≃ₗᵢ[ℝ] F) :
    Metric.sphere (0 : E) 1 ≃ᵐ Metric.sphere (0 : F) 1 :=
  (T.toHomeomorph.subtype fun x ↦ by simp).toMeasurableEquiv

/-- Definitional expansion of `ProbabilityTheory.sphereMeasurableEquiv`. -/
theorem sphereMeasurableEquiv_def (T : E ≃ₗᵢ[ℝ] F) :
    sphereMeasurableEquiv T =
      (T.toHomeomorph.subtype fun x ↦ by simp).toMeasurableEquiv := by rfl

/-- Forward coercion evaluation of `ProbabilityTheory.sphereMeasurableEquiv`. -/
@[simp, grind =]
theorem coe_sphereMeasurableEquiv_apply (T : E ≃ₗᵢ[ℝ] F) (u : Metric.sphere (0 : E) 1) :
    ((sphereMeasurableEquiv T u : Metric.sphere (0 : F) 1) : F) = T (u : E) := by rfl

/-- Inverse coercion evaluation of `ProbabilityTheory.sphereMeasurableEquiv`. -/
@[simp, grind =]
theorem coe_sphereMeasurableEquiv_symm_apply (T : E ≃ₗᵢ[ℝ] F) (v : Metric.sphere (0 : F) 1) :
    (((sphereMeasurableEquiv T).symm v : Metric.sphere (0 : E) 1) : E) = T.symm (v : F) := by rfl

/-- Continuity of the unit-sphere measurable equivalence `ProbabilityTheory.sphereMeasurableEquiv`.
-/
@[fun_prop]
theorem continuous_sphereMeasurableEquiv (T : E ≃ₗᵢ[ℝ] F) :
    Continuous (sphereMeasurableEquiv T) :=
  Continuous.subtype_mk (T.continuous.comp continuous_subtypeVal) _

end IsometryEquiv

section IsometryMeasure

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- Pushing forward `uniformSphereMeasure E` along `sphereMeasurableEquiv T` yields
`uniformSphereMeasure F`. -/
@[simp]
theorem map_sphereMeasurableEquiv_uniformSphereMeasure (T : E ≃ₗᵢ[ℝ] F) :
    (uniformSphereMeasure E).map (sphereMeasurableEquiv T) = uniformSphereMeasure F :=
  T.map_uniformSphereMeasure

/-- Change of variables under a linear isometric equivalence for Bochner integrals on unit spheres,
valid for arbitrary functions without measurability hypotheses. -/
theorem integral_sphereMeasurableEquiv_uniformSphereMeasure
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (T : E ≃ₗᵢ[ℝ] F) (f : Metric.sphere (0 : F) 1 → G) :
    ∫ y, f y ∂uniformSphereMeasure F =
      ∫ x, f (sphereMeasurableEquiv T x) ∂uniformSphereMeasure E := by
  rw [← map_sphereMeasurableEquiv_uniformSphereMeasure T,
    integral_map_equiv (sphereMeasurableEquiv T) f]

end IsometryMeasure

section ContinuousIntegrable

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Every nonempty open subset of `Metric.sphere (0 : E) 1` has positive `uniformSphereMeasure`. -/
theorem isOpenPosMeasure_uniformSphereMeasure :
    (uniformSphereMeasure E).IsOpenPosMeasure := by
  constructor
  intro u hu
  rintro ⟨x, hx⟩
  have hsupp : x ∈ (uniformSphereMeasure E).support := by
    rw [support_uniformSphereMeasure]
    exact Set.mem_univ x
  rw [Measure.support_eq_forall_isOpen] at hsupp
  exact (hsupp u hx hu).ne'

/-- Every continuous function on the unit sphere of a finite-dimensional real inner product space
is Bochner integrable against `uniformSphereMeasure E`. -/
theorem integrable_of_continuous_uniformSphereMeasure
    {G : Type*} [NormedAddCommGroup G]
    {f : Metric.sphere (0 : E) 1 → G} (hf : Continuous f) :
    Integrable f (uniformSphereMeasure E) := by
  have hcomp : CompactSpace (Metric.sphere (0 : E) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E) 1)
  exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

end ContinuousIntegrable

section EuclideanSymmetries

variable {ι : Type*} [Fintype ι]

/-- Measurable equivalence of the Euclidean unit sphere induced by a coordinate permutation. -/
def spherePermEquiv (σ : Equiv.Perm ι) :
    Metric.sphere (0 : EuclideanSpace ℝ ι) 1 ≃ᵐ
      Metric.sphere (0 : EuclideanSpace ℝ ι) 1 :=
  sphereMeasurableEquiv (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ)

/-- Definitional expansion of `ProbabilityTheory.spherePermEquiv`. -/
theorem spherePermEquiv_def (σ : Equiv.Perm ι) :
    spherePermEquiv σ =
      sphereMeasurableEquiv (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ) := by rfl

/-- Forward coordinate evaluation of `ProbabilityTheory.spherePermEquiv`. -/
@[simp, grind =]
theorem spherePermEquiv_apply (σ : Equiv.Perm ι)
    (u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1) (i : ι) :
    (spherePermEquiv σ u).val i = u.val (σ.symm i) := by rfl

/-- Inverse coordinate evaluation of `ProbabilityTheory.spherePermEquiv`. -/
@[simp, grind =]
theorem spherePermEquiv_symm_apply (σ : Equiv.Perm ι)
    (u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1) (i : ι) :
    ((spherePermEquiv σ).symm u).val i = u.val (σ i) := by
  simp [spherePermEquiv]

/-- Continuity of `ProbabilityTheory.spherePermEquiv`. -/
@[fun_prop]
theorem continuous_spherePermEquiv (σ : Equiv.Perm ι) :
    Continuous (spherePermEquiv σ) :=
  continuous_sphereMeasurableEquiv _

/-- Coordinate permutations preserve `uniformSphereMeasure (EuclideanSpace ℝ ι)`. -/
@[simp]
theorem map_spherePermEquiv_uniformSphereMeasure (σ : Equiv.Perm ι) :
    (uniformSphereMeasure (EuclideanSpace ℝ ι)).map (spherePermEquiv σ) =
      uniformSphereMeasure (EuclideanSpace ℝ ι) :=
  map_sphereMeasurableEquiv_uniformSphereMeasure _

/-- Bochner integrals on the Euclidean unit sphere are invariant under coordinate permutations. -/
theorem integral_spherePermEquiv_uniformSphereMeasure
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (σ : Equiv.Perm ι) (f : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 → G) :
    ∫ u, f u ∂uniformSphereMeasure (EuclideanSpace ℝ ι) =
      ∫ u, f (spherePermEquiv σ u) ∂uniformSphereMeasure (EuclideanSpace ℝ ι) :=
  integral_sphereMeasurableEquiv_uniformSphereMeasure
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ) f

/-- Linear isometric equivalence of `EuclideanSpace ℝ ι` multiplying each coordinate `i` by a
sign `ε i ∈ {1, -1}`. -/
def signLinearIsometryEquiv (ε : ι → ℝ) (hε : ∀ i, ε i = 1 ∨ ε i = -1) :
    EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι where
  toFun x := WithLp.toLp 2 (fun i ↦ ε i * x i)
  invFun x := WithLp.toLp 2 (fun i ↦ ε i * x i)
  left_inv x := by
    ext i
    rcases hε i with h | h <;> simp [h]
  right_inv x := by
    ext i
    rcases hε i with h | h <;> simp [h]
  map_add' x y := by
    ext i
    simp [mul_add]
  map_smul' c x := by
    ext i
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring
  norm_map' x := by
    simp only [EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases hε i with h | h <;> simp [h]

/-- Definitional expansion of `ProbabilityTheory.signLinearIsometryEquiv`. -/
theorem signLinearIsometryEquiv_def (ε : ι → ℝ) (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (x : EuclideanSpace ℝ ι) :
    signLinearIsometryEquiv ε hε x = WithLp.toLp 2 (fun i ↦ ε i * x i) := by rfl

/-- Forward coordinate evaluation of `ProbabilityTheory.signLinearIsometryEquiv`. -/
@[simp, grind =]
theorem signLinearIsometryEquiv_apply (ε : ι → ℝ) (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (x : EuclideanSpace ℝ ι) (i : ι) :
    signLinearIsometryEquiv ε hε x i = ε i * x i := by rfl

/-- Inverse coordinate evaluation of `ProbabilityTheory.signLinearIsometryEquiv`. -/
@[simp, grind =]
theorem signLinearIsometryEquiv_symm_apply (ε : ι → ℝ) (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (x : EuclideanSpace ℝ ι) (i : ι) :
    (signLinearIsometryEquiv ε hε).symm x i = ε i * x i := by rfl

/-- Measurable equivalence of the Euclidean unit sphere induced by a coordinate sign reflection
`u ↦ (ε i * u i)` with `ε i ∈ {1, -1}`. -/
def sphereSignEquiv (ε : ι → ℝ) (hε : ∀ i, ε i = 1 ∨ ε i = -1) :
    Metric.sphere (0 : EuclideanSpace ℝ ι) 1 ≃ᵐ
      Metric.sphere (0 : EuclideanSpace ℝ ι) 1 :=
  sphereMeasurableEquiv (signLinearIsometryEquiv ε hε)

/-- Definitional expansion of `ProbabilityTheory.sphereSignEquiv`. -/
theorem sphereSignEquiv_def (ε : ι → ℝ) (hε : ∀ i, ε i = 1 ∨ ε i = -1) :
    sphereSignEquiv ε hε =
      sphereMeasurableEquiv (signLinearIsometryEquiv ε hε) := by rfl

/-- Forward coordinate evaluation of `ProbabilityTheory.sphereSignEquiv`. -/
@[simp, grind =]
theorem sphereSignEquiv_apply (ε : ι → ℝ) (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1) (i : ι) :
    (sphereSignEquiv ε hε u).val i = ε i * u.val i := by rfl

/-- Inverse coordinate evaluation of `ProbabilityTheory.sphereSignEquiv`. -/
@[simp, grind =]
theorem sphereSignEquiv_symm_apply (ε : ι → ℝ) (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1) (i : ι) :
    ((sphereSignEquiv ε hε).symm u).val i = ε i * u.val i := by rfl

/-- Continuity of `ProbabilityTheory.sphereSignEquiv`. -/
@[fun_prop]
theorem continuous_sphereSignEquiv (ε : ι → ℝ) (hε : ∀ i, ε i = 1 ∨ ε i = -1) :
    Continuous (sphereSignEquiv ε hε) :=
  continuous_sphereMeasurableEquiv _

/-- Coordinate sign reflections preserve `uniformSphereMeasure (EuclideanSpace ℝ ι)`. -/
@[simp]
theorem map_sphereSignEquiv_uniformSphereMeasure (ε : ι → ℝ) (hε : ∀ i, ε i = 1 ∨ ε i = -1) :
    (uniformSphereMeasure (EuclideanSpace ℝ ι)).map (sphereSignEquiv ε hε) =
      uniformSphereMeasure (EuclideanSpace ℝ ι) :=
  map_sphereMeasurableEquiv_uniformSphereMeasure _

/-- Bochner integrals on the Euclidean unit sphere are invariant under coordinate sign
reflections. -/
theorem integral_sphereSignEquiv_uniformSphereMeasure
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (ε : ι → ℝ) (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (f : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 → G) :
    ∫ u, f u ∂uniformSphereMeasure (EuclideanSpace ℝ ι) =
      ∫ u, f (sphereSignEquiv ε hε u) ∂uniformSphereMeasure (EuclideanSpace ℝ ι) :=
  integral_sphereMeasurableEquiv_uniformSphereMeasure (signLinearIsometryEquiv ε hε) f

end EuclideanSymmetries

/-! ### Second and fourth moments on the Euclidean unit sphere -/

section LowMoments

variable {ι : Type*} [Fintype ι]

private lemma sum_sq_eval_eq_one (u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1) :
    ∑ i : ι, (u.val i) ^ 2 = 1 := by
  have hnorm : ‖(u : EuclideanSpace ℝ ι)‖ = 1 := norm_eq_of_mem_sphere u
  rw [← EuclideanSpace.real_norm_sq_eq (u : EuclideanSpace ℝ ι), hnorm, one_pow]

/-- Second moment of a coordinate on the Euclidean unit sphere: `∫ u, uᵢ² = 1 / d`. -/
theorem integral_sq_eval_uniformSphereMeasure [Nonempty ι] (i : ι) :
    ∫ u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1, (u.val i) ^ 2
      ∂uniformSphereMeasure (EuclideanSpace ℝ ι) = 1 / (Fintype.card ι : ℝ) := by
  have ha : ∀ k : ι, (0 : ℝ) < 1 / 2 := fun _ ↦ by norm_num
  have hmap := integral_map (μ := uniformSphereMeasure (EuclideanSpace ℝ ι))
    (φ := fun u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 ↦
      WithLp.toLp 2 (fun k ↦ (u.val k) ^ 2))
    (by fun_prop) (f := fun x : EuclideanSpace ℝ ι ↦ x i) (by fun_prop)
  rw [TauCeti.Probability.map_sq_uniformSphereMeasure, integral_eval_dirichletMeasure ha i] at hmap
  have hd : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [← hmap]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

/-- Mixed second moment of two distinct coordinates on the Euclidean unit sphere vanishes. -/
theorem integral_mul_eval_uniformSphereMeasure_of_ne {i j : ι} (hij : i ≠ j) :
    ∫ u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1, u.val i * u.val j
      ∂uniformSphereMeasure (EuclideanSpace ℝ ι) = 0 := by
  classical
  let ε : ι → ℝ := fun k ↦ if k = i then -1 else 1
  have hε : ∀ k, ε k = 1 ∨ ε k = -1 := fun k ↦ by
    dsimp [ε]
    split_ifs <;> simp
  have h := integral_sphereSignEquiv_uniformSphereMeasure ε hε (fun u ↦ u.val i * u.val j)
  have hneg : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1,
      (sphereSignEquiv ε hε u).val i * (sphereSignEquiv ε hε u).val j =
        -(u.val i * u.val j) := fun u ↦ by
    simp [ε, hij.symm]
  simp_rw [hneg, integral_neg] at h
  linarith

/-- Fourth moment of a coordinate on the Euclidean unit sphere: `∫ u, uᵢ⁴ = 3 / (d * (d + 2))`. -/
theorem integral_pow_four_eval_uniformSphereMeasure [Nonempty ι] (i : ι) :
    ∫ u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1, (u.val i) ^ 4
      ∂uniformSphereMeasure (EuclideanSpace ℝ ι) =
      3 / ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 2)) := by
  have ha : ∀ k : ι, (0 : ℝ) < 1 / 2 := fun _ ↦ by norm_num
  have hmap := integral_map (μ := uniformSphereMeasure (EuclideanSpace ℝ ι))
    (φ := fun u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 ↦
      WithLp.toLp 2 (fun k ↦ (u.val k) ^ 2))
    (by fun_prop) (f := fun x : EuclideanSpace ℝ ι ↦ x i * x i) (by fun_prop)
  rw [TauCeti.Probability.map_sq_uniformSphereMeasure, integral_mul_eval_dirichletMeasure ha i i,
    covariance_self (by fun_prop), variance_eval_dirichletMeasure ha i] at hmap
  have hpow : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1,
      (u.val i) ^ 4 = (u.val i) ^ 2 * (u.val i) ^ 2 := fun u ↦ by ring
  simp_rw [hpow, ← hmap]
  have hd : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp
  ring

/-- Mixed fourth moment of two distinct coordinates on the Euclidean unit sphere:
`∫ u, uᵢ² * uⱼ² = 1 / (d * (d + 2))`. -/
theorem integral_sq_mul_sq_eval_uniformSphereMeasure_of_ne {i j : ι} (hij : i ≠ j) :
    ∫ u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1, (u.val i) ^ 2 * (u.val j) ^ 2
      ∂uniformSphereMeasure (EuclideanSpace ℝ ι) =
      1 / ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 2)) := by
  have hne : Nonempty ι := ⟨i⟩
  have ha : ∀ k : ι, (0 : ℝ) < 1 / 2 := fun _ ↦ by norm_num
  have hmap := integral_map (μ := uniformSphereMeasure (EuclideanSpace ℝ ι))
    (φ := fun u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 ↦
      WithLp.toLp 2 (fun k ↦ (u.val k) ^ 2))
    (by fun_prop) (f := fun x : EuclideanSpace ℝ ι ↦ x i * x j) (by fun_prop)
  rw [TauCeti.Probability.map_sq_uniformSphereMeasure, integral_mul_eval_dirichletMeasure ha i j,
    covariance_eval_dirichletMeasure_of_ne ha hij] at hmap
  have hd : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [← hmap]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp
  ring

end LowMoments

/-! ### Higher even moments and positive continuous moment matching -/

section HigherEvenMoments

variable {ι : Type*} [Fintype ι]

/-- Every even-power coordinate moment `∫ u, uᵢ ^ (2 * m)` is strictly positive for every
coordinate `i : ι` and `m : ℕ`. -/
theorem integral_pow_even_eval_pos_uniformSphereMeasure (i : ι) (m : ℕ) :
    0 < ∫ u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1, (u.val i) ^ (2 * m)
      ∂uniformSphereMeasure (EuclideanSpace ℝ ι) := by
  classical
  have : (uniformSphereMeasure (EuclideanSpace ℝ ι)).IsOpenPosMeasure :=
    isOpenPosMeasure_uniformSphereMeasure
  let f : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 → ℝ := fun u ↦ (u.val i) ^ (2 * m)
  have hf_cont : Continuous f := by fun_prop
  have hf_int : Integrable f (uniformSphereMeasure (EuclideanSpace ℝ ι)) :=
    integrable_of_continuous_uniformSphereMeasure hf_cont
  have hf_nonneg : 0 ≤ f := fun u ↦ by
    dsimp [f]
    rw [mul_comm 2 m, pow_mul]
    exact sq_nonneg _
  let e : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 := ⟨EuclideanSpace.single i 1, by simp⟩
  have hne : f e ≠ 0 := by simp [f, e]
  exact integral_pos_of_integrable_nonneg_ne_zero hf_cont hf_int hf_nonneg hne

/-- For distinct coordinates `i ≠ j` and `m ≥ 1`, `∫ u, uᵢ ^ (2 * m) * uⱼ² < ∫ u, uᵢ ^ (2 * m + 2)`.
-/
theorem integral_pow_even_mul_sq_lt_uniformSphereMeasure
    {i j : ι} (hij : i ≠ j) {m : ℕ} (hm : 1 ≤ m) :
    ∫ u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1, (u.val i) ^ (2 * m) * (u.val j) ^ 2
      ∂uniformSphereMeasure (EuclideanSpace ℝ ι) <
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1, (u.val i) ^ (2 * m + 2)
        ∂uniformSphereMeasure (EuclideanSpace ℝ ι) := by
  classical
  have : (uniformSphereMeasure (EuclideanSpace ℝ ι)).IsOpenPosMeasure :=
    isOpenPosMeasure_uniformSphereMeasure
  let μ := uniformSphereMeasure (EuclideanSpace ℝ ι)
  let σ : Equiv.Perm ι := Equiv.swap i j
  have hI : ∫ u, (u.val i) ^ (2 * m + 2) ∂μ = ∫ u, (u.val j) ^ (2 * m + 2) ∂μ := by
    have h := integral_spherePermEquiv_uniformSphereMeasure σ (fun u ↦ (u.val i) ^ (2 * m + 2))
    simp_rw [spherePermEquiv_apply] at h
    have hi : σ.symm i = j := by simp [σ]
    rwa [hi] at h
  have hJ : ∫ u, (u.val i) ^ (2 * m) * (u.val j) ^ 2 ∂μ =
      ∫ u, (u.val j) ^ (2 * m) * (u.val i) ^ 2 ∂μ := by
    have h := integral_spherePermEquiv_uniformSphereMeasure σ
      (fun u ↦ (u.val i) ^ (2 * m) * (u.val j) ^ 2)
    simp_rw [spherePermEquiv_apply] at h
    have hi : σ.symm i = j := by simp [σ]
    have hj : σ.symm j = i := by simp [σ]
    rwa [hi, hj] at h
  let g : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 → ℝ := fun u ↦
    ((u.val i) ^ (2 * m) - (u.val j) ^ (2 * m)) * ((u.val i) ^ 2 - (u.val j) ^ 2)
  have hg_cont : Continuous g := by fun_prop
  have hg_int : Integrable g μ := integrable_of_continuous_uniformSphereMeasure hg_cont
  have hg_nonneg : 0 ≤ g := fun u ↦ by
    dsimp [g]
    rw [pow_mul (u.val i) 2 m, pow_mul (u.val j) 2 m]
    rcases le_total ((u.val i) ^ 2) ((u.val j) ^ 2) with hle | hle
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (pow_le_pow_left₀ (sq_nonneg _) hle m)) (sub_nonpos.mpr hle)
    · exact mul_nonneg
        (sub_nonneg.mpr (pow_le_pow_left₀ (sq_nonneg _) hle m)) (sub_nonneg.mpr hle)
  let e : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 := ⟨EuclideanSpace.single i 1, by simp⟩
  have hm2 : 2 * m ≠ 0 := by omega
  have hne : g e ≠ 0 := by simp [g, e, hij.symm, hm2]
  have hg_pos : 0 < ∫ u, g u ∂μ :=
    integral_pos_of_integrable_nonneg_ne_zero hg_cont hg_int hg_nonneg hne
  have hexp : ∀ u, g u = (u.val i) ^ (2 * m + 2) - (u.val i) ^ (2 * m) * (u.val j) ^ 2 -
      (u.val j) ^ (2 * m) * (u.val i) ^ 2 + (u.val j) ^ (2 * m + 2) := fun u ↦ by
    dsimp [g]
    ring
  have hint1 : Integrable (fun u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 ↦
      (u.val i) ^ (2 * m + 2)) μ := integrable_of_continuous_uniformSphereMeasure (by fun_prop)
  have hint2 : Integrable (fun u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 ↦
      (u.val i) ^ (2 * m) * (u.val j) ^ 2) μ :=
    integrable_of_continuous_uniformSphereMeasure (by fun_prop)
  have hint3 : Integrable (fun u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 ↦
      (u.val j) ^ (2 * m) * (u.val i) ^ 2) μ :=
    integrable_of_continuous_uniformSphereMeasure (by fun_prop)
  have hint4 : Integrable (fun u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 ↦
      (u.val j) ^ (2 * m + 2)) μ := integrable_of_continuous_uniformSphereMeasure (by fun_prop)
  simp_rw [hexp] at hg_pos
  have h12 : ∫ u, ((u.val i) ^ (2 * m + 2) - (u.val i) ^ (2 * m) * (u.val j) ^ 2) ∂μ =
      (∫ u, (u.val i) ^ (2 * m + 2) ∂μ) - (∫ u, (u.val i) ^ (2 * m) * (u.val j) ^ 2 ∂μ) :=
    integral_sub hint1 hint2
  have h123 : ∫ u, ((u.val i) ^ (2 * m + 2) - (u.val i) ^ (2 * m) * (u.val j) ^ 2 -
      (u.val j) ^ (2 * m) * (u.val i) ^ 2) ∂μ =
      (∫ u, (u.val i) ^ (2 * m + 2) ∂μ) - (∫ u, (u.val i) ^ (2 * m) * (u.val j) ^ 2 ∂μ) -
        (∫ u, (u.val j) ^ (2 * m) * (u.val i) ^ 2 ∂μ) := by
    rw [← h12]
    exact integral_sub (hint1.sub hint2) hint3
  have h1234 : ∫ u, ((u.val i) ^ (2 * m + 2) - (u.val i) ^ (2 * m) * (u.val j) ^ 2 -
      (u.val j) ^ (2 * m) * (u.val i) ^ 2 + (u.val j) ^ (2 * m + 2)) ∂μ =
      (∫ u, (u.val i) ^ (2 * m + 2) ∂μ) - (∫ u, (u.val i) ^ (2 * m) * (u.val j) ^ 2 ∂μ) -
        (∫ u, (u.val j) ^ (2 * m) * (u.val i) ^ 2 ∂μ) + (∫ u, (u.val j) ^ (2 * m + 2) ∂μ) := by
    rw [← h123]
    exact integral_add ((hint1.sub hint2).sub hint3) hint4
  rw [h1234] at hg_pos
  linarith

/-- As `m → ∞`, the ratio `∫ u, uᵢ ^ (2 * m) * uⱼ² / ∫ u, uᵢ ^ (2 * m)` tends to `0` for any
distinct coordinates `i ≠ j`. -/
theorem tendsto_ratio_pow_even_mul_sq_uniformSphereMeasure {i j : ι} (hij : i ≠ j) :
    Filter.Tendsto
      (fun m : ℕ ↦
        (∫ u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1, (u.val i) ^ (2 * m) * (u.val j) ^ 2
          ∂uniformSphereMeasure (EuclideanSpace ℝ ι)) /
        (∫ u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1, (u.val i) ^ (2 * m)
          ∂uniformSphereMeasure (EuclideanSpace ℝ ι)))
      Filter.atTop (nhds 0) := by
  classical
  have : (uniformSphereMeasure (EuclideanSpace ℝ ι)).IsOpenPosMeasure :=
    isOpenPosMeasure_uniformSphereMeasure
  have hne : Nonempty ι := ⟨i⟩
  let μ := uniformSphereMeasure (EuclideanSpace ℝ ι)
  let M : ℕ → ℝ := fun m ↦ ∫ u, (u.val i) ^ (2 * m) ∂μ
  let J : ℕ → ℝ := fun m ↦ ∫ u, (u.val i) ^ (2 * m) * (u.val j) ^ 2 ∂μ
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ : ℝ := min (ε / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
  have hδ_le_eps : δ ≤ ε / 2 := min_le_left _ _
  have hpt : ∀ (m : ℕ) (u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1),
      (u.val i) ^ (2 * m) * (u.val j) ^ 2 ≤ δ * (u.val i) ^ (2 * m) + (1 - δ) ^ m := by
    intro m u
    have hsum_ij : (u.val i) ^ 2 + (u.val j) ^ 2 ≤ 1 := by
      have hsub : ({i, j} : Finset ι) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ sq_nonneg (u.val k)
      rw [Finset.sum_pair hij, sum_sq_eval_eq_one u] at hle
      exact hle
    have hui_nonneg : 0 ≤ (u.val i) ^ 2 := sq_nonneg (u.val i)
    have huj_nonneg : 0 ≤ (u.val j) ^ 2 := sq_nonneg (u.val j)
    have huj_le_one : (u.val j) ^ 2 ≤ 1 := by linarith
    have hp_nonneg : 0 ≤ (u.val i) ^ (2 * m) := by
      rw [mul_comm 2 m, pow_mul]
      exact sq_nonneg _
    have h1δ_nonneg : 0 ≤ 1 - δ := by linarith
    rcases le_total (1 - δ) ((u.val i) ^ 2) with hge | hlt
    · have huj_le_δ : (u.val j) ^ 2 ≤ δ := by linarith
      have hmul : (u.val i) ^ (2 * m) * (u.val j) ^ 2 ≤ δ * (u.val i) ^ (2 * m) := by
        rw [mul_comm δ]
        exact mul_le_mul_of_nonneg_left huj_le_δ hp_nonneg
      exact hmul.trans (le_add_of_nonneg_right (pow_nonneg h1δ_nonneg m))
    · have hp_le : (u.val i) ^ (2 * m) ≤ (1 - δ) ^ m := by
        rw [pow_mul (u.val i) 2 m]
        exact pow_le_pow_left₀ hui_nonneg hlt m
      have hmul : (u.val i) ^ (2 * m) * (u.val j) ^ 2 ≤ (1 - δ) ^ m := by
        calc
          (u.val i) ^ (2 * m) * (u.val j) ^ 2 ≤ (1 - δ) ^ m * 1 :=
            mul_le_mul hp_le huj_le_one huj_nonneg (pow_nonneg h1δ_nonneg m)
          _ = (1 - δ) ^ m := mul_one _
      exact hmul.trans (le_add_of_nonneg_left (mul_nonneg hδ_pos.le hp_nonneg))
  have hJ_le : ∀ m : ℕ, J m ≤ δ * M m + (1 - δ) ^ m := by
    intro m
    have hintL : Integrable (fun u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 ↦
        (u.val i) ^ (2 * m) * (u.val j) ^ 2) μ :=
      integrable_of_continuous_uniformSphereMeasure (by fun_prop)
    have hintM : Integrable (fun u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 ↦
        (u.val i) ^ (2 * m)) μ :=
      integrable_of_continuous_uniformSphereMeasure (by fun_prop)
    have hintR : Integrable (fun u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 ↦
        δ * (u.val i) ^ (2 * m) + (1 - δ) ^ m) μ :=
      (hintM.const_mul δ).add (integrable_const _)
    have hadd : ∫ u, (δ * (u.val i) ^ (2 * m) + (1 - δ) ^ m) ∂μ =
        (∫ u, δ * (u.val i) ^ (2 * m) ∂μ) +
          ∫ _ : Metric.sphere (0 : EuclideanSpace ℝ ι) 1, (1 - δ) ^ m ∂μ :=
      integral_add (hintM.const_mul δ) (integrable_const _)
    calc
      J m ≤ ∫ u, (δ * (u.val i) ^ (2 * m) + (1 - δ) ^ m) ∂μ :=
        integral_mono hintL hintR (hpt m)
      _ = δ * M m + (1 - δ) ^ m := by
        rw [hadd, integral_const_mul, integral_const, probReal_univ, one_smul]
  set r : ℝ := 1 - δ / 2
  have hr_pos : 0 < r := by dsimp [r]; linarith
  have h1δ_lt_r : 1 - δ < r := by dsimp [r]; linarith
  let U : Set (Metric.sphere (0 : EuclideanSpace ℝ ι) 1) := {u | r < (u.val i) ^ 2}
  have hU_open : IsOpen U := isOpen_lt continuous_const (by fun_prop)
  let e : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 := ⟨EuclideanSpace.single i 1, by simp⟩
  have heU : e ∈ U := by
    have heval : (e.val i) ^ 2 = 1 := by simp [e]
    change r < (e.val i) ^ 2
    rw [heval]
    dsimp [r]
    linarith
  have hc_pos : 0 < μ.real U :=
    ENNReal.toReal_pos (hU_open.measure_pos μ ⟨e, heU⟩).ne' (measure_ne_top μ U)
  have hM_ge : ∀ m : ℕ, μ.real U * r ^ m ≤ M m := by
    intro m
    have hintM : Integrable (fun u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 ↦
        (u.val i) ^ (2 * m)) μ :=
      integrable_of_continuous_uniformSphereMeasure (by fun_prop)
    have hset : μ.real U * r ^ m ≤
        ∫ u in U, (u.val i) ^ (2 * m) ∂μ := by
      have hconst : ∫ _ in U, r ^ m ∂μ = μ.real U * r ^ m := by
        rw [setIntegral_const, smul_eq_mul]
      rw [← hconst]
      refine setIntegral_mono_on (integrableOn_const (measure_ne_top μ U)) hintM.integrableOn
        hU_open.measurableSet fun u hu ↦ ?_
      have hu_ge : r ≤ (u.val i) ^ 2 := le_of_lt hu
      rw [pow_mul (u.val i) 2 m]
      exact pow_le_pow_left₀ hr_pos.le hu_ge m
    exact hset.trans (setIntegral_le_integral hintM (ae_of_all μ fun u ↦ by
      change 0 ≤ (u.val i) ^ (2 * m)
      rw [mul_comm 2 m, pow_mul]
      exact sq_nonneg _))
  have hratio_tendsto : Tendsto (fun m : ℕ ↦ (μ.real U)⁻¹ * ((1 - δ) / r) ^ m) atTop (nhds 0) := by
    have hq_nonneg : 0 ≤ (1 - δ) / r := div_nonneg (by linarith) hr_pos.le
    have hq_lt_one : (1 - δ) / r < 1 := (div_lt_one hr_pos).mpr h1δ_lt_r
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hq_nonneg hq_lt_one
    simpa using hpow.const_mul (μ.real U)⁻¹
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hratio_tendsto) (ε / 2) (half_pos hε)
  refine ⟨N, fun m hm ↦ ?_⟩
  have hMm_pos : 0 < M m := integral_pow_even_eval_pos_uniformSphereMeasure i m
  have hJm_nonneg : 0 ≤ J m := integral_nonneg fun u ↦ by
    dsimp
    rw [mul_comm 2 m, pow_mul]
    exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hratio_nonneg : 0 ≤ J m / M m := div_nonneg hJm_nonneg hMm_pos.le
  have hpow_le : (1 - δ) ^ m / M m ≤ (μ.real U)⁻¹ * ((1 - δ) / r) ^ m := by
    have hdiv : (1 - δ) ^ m / M m ≤ (1 - δ) ^ m / (μ.real U * r ^ m) :=
      div_le_div_of_nonneg_left (pow_nonneg (by linarith) m)
        (mul_pos hc_pos (pow_pos hr_pos m)) (hM_ge m)
    have heq : (1 - δ) ^ m / (μ.real U * r ^ m) = (μ.real U)⁻¹ * ((1 - δ) / r) ^ m := by
      rw [div_pow]
      ring
    exact hdiv.trans_eq heq
  have hratio_le : J m / M m ≤ δ + (μ.real U)⁻¹ * ((1 - δ) / r) ^ m := by
    calc
      J m / M m ≤ (δ * M m + (1 - δ) ^ m) / M m :=
        div_le_div_of_nonneg_right (hJ_le m) hMm_pos.le
      _ = δ + (1 - δ) ^ m / M m := by
        rw [add_div, mul_div_cancel_right₀ _ hMm_pos.ne']
      _ ≤ δ + (μ.real U)⁻¹ * ((1 - δ) / r) ^ m := add_le_add_right hpow_le δ
  have htail_lt : (μ.real U)⁻¹ * ((1 - δ) / r) ^ m < ε / 2 := by
    have h := hN m hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (mul_nonneg (inv_nonneg.mpr hc_pos.le) (pow_nonneg (div_nonneg (by linarith) hr_pos.le) m))]
      at h
    exact h
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hratio_nonneg]
  linarith

private lemma integral_pow_even_eq_of_perm (i₀ i : ι) (m : ℕ) :
    ∫ u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1, (u.val i) ^ (2 * m)
      ∂uniformSphereMeasure (EuclideanSpace ℝ ι) =
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1, (u.val i₀) ^ (2 * m)
        ∂uniformSphereMeasure (EuclideanSpace ℝ ι) := by
  classical
  have h := integral_spherePermEquiv_uniformSphereMeasure (Equiv.swap i₀ i)
    (fun u ↦ (u.val i) ^ (2 * m))
  simp_rw [spherePermEquiv_apply] at h
  have hi : (Equiv.swap i₀ i).symm i = i₀ := by rw [Equiv.symm_swap, Equiv.swap_apply_right]
  rwa [hi] at h

private lemma integral_pow_even_mul_sq_eq_of_ne
    {i₀ j₀ k i : ι} (hij₀ : i₀ ≠ j₀) (hki : k ≠ i) (m : ℕ) :
    ∫ u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1, (u.val k) ^ (2 * m) * (u.val i) ^ 2
      ∂uniformSphereMeasure (EuclideanSpace ℝ ι) =
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1, (u.val i₀) ^ (2 * m) * (u.val j₀) ^ 2
        ∂uniformSphereMeasure (EuclideanSpace ℝ ι) := by
  classical
  let σ₁ : Equiv.Perm ι := Equiv.swap k i₀
  have h1 : ∫ u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1,
      (u.val k) ^ (2 * m) * (u.val i) ^ 2 ∂uniformSphereMeasure (EuclideanSpace ℝ ι) =
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1,
        (u.val i₀) ^ (2 * m) * (u.val (σ₁ i)) ^ 2 ∂uniformSphereMeasure (EuclideanSpace ℝ ι) := by
    have h := integral_spherePermEquiv_uniformSphereMeasure σ₁
      (fun u ↦ (u.val k) ^ (2 * m) * (u.val i) ^ 2)
    simp_rw [spherePermEquiv_apply] at h
    have hk' : σ₁.symm k = i₀ := by rw [Equiv.symm_swap, Equiv.swap_apply_left]
    have hi' : σ₁.symm i = σ₁ i := by rw [Equiv.symm_swap]
    rwa [hk', hi'] at h
  have hi₀_ne : i₀ ≠ σ₁ i := by
    intro heq
    have hinj : σ₁ k = σ₁ i := by
      dsimp [σ₁]
      rw [Equiv.swap_apply_left]
      exact heq
    exact hki (σ₁.injective hinj)
  let σ₂ : Equiv.Perm ι := Equiv.swap (σ₁ i) j₀
  have h2 : ∫ u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1,
      (u.val i₀) ^ (2 * m) * (u.val j₀) ^ 2 ∂uniformSphereMeasure (EuclideanSpace ℝ ι) =
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1,
        (u.val i₀) ^ (2 * m) * (u.val (σ₁ i)) ^ 2 ∂uniformSphereMeasure (EuclideanSpace ℝ ι) := by
    have h := integral_spherePermEquiv_uniformSphereMeasure σ₂
      (fun u ↦ (u.val i₀) ^ (2 * m) * (u.val j₀) ^ 2)
    simp_rw [spherePermEquiv_apply] at h
    have hi₀' : σ₂.symm i₀ = i₀ := by
      rw [Equiv.symm_swap]
      exact Equiv.swap_apply_of_ne_of_ne hi₀_ne hij₀
    have hj₀' : σ₂.symm j₀ = σ₁ i := by rw [Equiv.symm_swap, Equiv.swap_apply_right]
    rwa [hi₀', hj₀'] at h
  exact h1.trans h2.symm

/-- **Positive continuous density matching for spherical second moments.** For any nonempty finite
index type `ι` and strictly positive target vector `C : ι → ℝ`, there exist `0 < a < b` and a
continuous function `η : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 → ℝ` satisfying `a ≤ η u ≤ b`
everywhere, invariance under all coordinate sign reflections, and
`∫ u, η u * (u.val i) ^ 2 ∂uniformSphereMeasure (EuclideanSpace ℝ ι) = C i` for every `i : ι`. -/
theorem exists_pos_continuous_even_integral_mul_sq_eq
    [Nonempty ι] {C : ι → ℝ} (hC : ∀ i, 0 < C i) :
    ∃ (a b : ℝ) (η : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 → ℝ),
      0 < a ∧ a < b ∧ Continuous η ∧ (∀ u, a ≤ η u ∧ η u ≤ b) ∧
      (∀ (ε : ι → ℝ) (hε : ∀ k, ε k = 1 ∨ ε k = -1) (u), η (sphereSignEquiv ε hε u) = η u) ∧
      (∀ i, ∫ u, η u * (u.val i) ^ 2 ∂uniformSphereMeasure (EuclideanSpace ℝ ι) = C i) := by
  classical
  let μ := uniformSphereMeasure (EuclideanSpace ℝ ι)
  rcases subsingleton_or_nontrivial ι with hsub | hnontriv
  · obtain ⟨i₀⟩ := ‹Nonempty ι›
    refine ⟨C i₀ / 2, 2 * C i₀, fun _ ↦ C i₀, half_pos (hC i₀), by linarith [hC i₀],
      continuous_const, fun _ ↦ ⟨by linarith [hC i₀], by linarith [hC i₀]⟩,
      fun _ _ _ ↦ rfl, fun i ↦ ?_⟩
    obtain rfl : i = i₀ := Subsingleton.elim i i₀
    have husq : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1, (u.val i) ^ 2 = 1 := fun u ↦ by
      have h := sum_sq_eval_eq_one u
      rwa [Fintype.sum_subsingleton (fun k ↦ (u.val k) ^ 2) i] at h
    simp_rw [husq, mul_one, integral_const, probReal_univ, one_smul]
  · obtain ⟨i₀⟩ := ‹Nonempty ι›
    obtain ⟨j₀, hij₀⟩ := exists_ne i₀
    have hij₀' : i₀ ≠ j₀ := hij₀.symm
    let d : ℕ := Fintype.card ι
    have hd2 : 2 ≤ d := Fintype.one_lt_card
    have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
    let M : ℕ → ℝ := fun m ↦ ∫ u, (u.val i₀) ^ (2 * m) ∂μ
    let I : ℕ → ℝ := fun m ↦ ∫ u, (u.val i₀) ^ (2 * m + 2) ∂μ
    let J : ℕ → ℝ := fun m ↦ ∫ u, (u.val i₀) ^ (2 * m) * (u.val j₀) ^ 2 ∂μ
    have hM_sum : ∀ m : ℕ, M m = I m + ((d : ℝ) - 1) * J m := by
      intro m
      have hpt : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1,
          (u.val i₀) ^ (2 * m) = ∑ k : ι, (u.val i₀) ^ (2 * m) * (u.val k) ^ 2 := fun u ↦ by
        rw [← Finset.mul_sum, sum_sq_eval_eq_one u, mul_one]
      have hint : ∀ k : ι, Integrable (fun u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 ↦
          (u.val i₀) ^ (2 * m) * (u.val k) ^ 2) μ := fun _ ↦
        integrable_of_continuous_uniformSphereMeasure (by fun_prop)
      calc
        M m = ∫ u, ∑ k : ι, (u.val i₀) ^ (2 * m) * (u.val k) ^ 2 ∂μ :=
          integral_congr_ae (ae_of_all μ hpt)
        _ = ∑ k : ι, ∫ u, (u.val i₀) ^ (2 * m) * (u.val k) ^ 2 ∂μ :=
          integral_finsetSum Finset.univ fun k _ ↦ hint k
        _ = (∫ u, (u.val i₀) ^ (2 * m) * (u.val i₀) ^ 2 ∂μ) +
            ∑ k ∈ Finset.univ.erase i₀,
              ∫ u, (u.val i₀) ^ (2 * m) * (u.val k) ^ 2 ∂μ :=
          (Finset.add_sum_erase Finset.univ
            (fun k ↦ ∫ u, (u.val i₀) ^ (2 * m) * (u.val k) ^ 2 ∂μ) (Finset.mem_univ i₀)).symm
        _ = I m + ∑ _k ∈ Finset.univ.erase i₀, J m := by
          congr 1
          · refine integral_congr_ae (ae_of_all μ fun u ↦ ?_)
            ring
          · refine Finset.sum_congr rfl fun k hk ↦ ?_
            exact integral_pow_even_mul_sq_eq_of_ne hij₀' (Finset.ne_of_mem_erase hk).symm m
        _ = I m + ((d : ℝ) - 1) * J m := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ,
            nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
    let cmin : ℝ := Finset.univ.inf' Finset.univ_nonempty C
    have hcmin_pos : 0 < cmin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ ↦ hC k
    have hcmin_le : ∀ k : ι, cmin ≤ C k := fun k ↦ Finset.inf'_le C (Finset.mem_univ k)
    set ε : ℝ := cmin / 2
    have hε_pos : 0 < ε := half_pos hcmin_pos
    let C' : ι → ℝ := fun k ↦ C k - ε / (d : ℝ)
    have hC'_ge : ∀ k : ι, 3 / 4 * cmin ≤ C' k := fun k ↦ by
      dsimp [C', ε]
      have hdiv : cmin / 2 / (d : ℝ) ≤ cmin / 4 := by
        have hd_ge : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
        rw [div_div]
        exact div_le_div_of_nonneg_left hcmin_pos.le (by norm_num) (by linarith)
      linarith [hcmin_le k]
    let S' : ℝ := ∑ k : ι, C' k
    have hS'_pos : 0 < S' :=
      Finset.sum_pos (fun k _ ↦ by linarith [hC'_ge k]) Finset.univ_nonempty
    have htend := Metric.tendsto_atTop.mp
      (tendsto_ratio_pow_even_mul_sq_uniformSphereMeasure hij₀')
      (cmin / (4 * S')) (by positivity)
    obtain ⟨N, hN⟩ := htend
    let m : ℕ := max N 1
    have hm1 : 1 ≤ m := le_max_right N 1
    have hmN : N ≤ m := le_max_left N 1
    have hMm_pos : 0 < M m := integral_pow_even_eval_pos_uniformSphereMeasure i₀ m
    have hJm_nonneg : 0 ≤ J m := integral_nonneg fun u ↦ by
      dsimp
      rw [mul_comm 2 m, pow_mul]
      exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have hratio_bound : (J m / M m) * S' ≤ cmin / 4 := by
      have hdist := hN m hmN
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hJm_nonneg hMm_pos.le)] at hdist
      calc
        (J m / M m) * S' ≤ (cmin / (4 * S')) * S' :=
          mul_le_mul_of_nonneg_right hdist.le hS'_pos.le
        _ = cmin / 4 := by field_simp
    have hJm_lt_Im : J m < I m := integral_pow_even_mul_sq_lt_uniformSphereMeasure hij₀' hm1
    have hIJ_pos : 0 < I m - J m := sub_pos.mpr hJm_lt_Im
    let w : ι → ℝ := fun k ↦ (I m - J m)⁻¹ * (C' k - (J m / M m) * S')
    have hw_pos : ∀ k : ι, 0 < w k := fun k ↦ by
      refine mul_pos (inv_pos.mpr hIJ_pos) ?_
      linarith [hC'_ge k, hratio_bound]
    have hw_sum : ∑ k : ι, w k = S' / M m := by
      have hMm_eq : M m = I m + ((d : ℝ) - 1) * J m := hM_sum m
      calc
        ∑ k : ι, w k = (I m - J m)⁻¹ * ∑ k : ι, (C' k - (J m / M m) * S') :=
          (Finset.mul_sum Finset.univ (fun k ↦ C' k - (J m / M m) * S') (I m - J m)⁻¹).symm
        _ = (I m - J m)⁻¹ * (S' - (d : ℝ) * ((J m / M m) * S')) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = S' / M m := by
          have hIJ_ne : I m - J m ≠ 0 := hIJ_pos.ne'
          have hMm_ne : M m ≠ 0 := hMm_pos.ne'
          field_simp
          rw [hMm_eq]
          ring
    let η : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 → ℝ :=
      fun u ↦ ε + ∑ k : ι, w k * (u.val k) ^ (2 * m)
    refine ⟨ε, ε + ∑ k : ι, w k, η, hε_pos, ?_, by fun_prop, fun u ↦ ⟨?_, ?_⟩,
      fun ε' hε' u ↦ ?_, fun i ↦ ?_⟩
    · rw [lt_add_iff_pos_right, hw_sum]
      exact div_pos hS'_pos hMm_pos
    · have hsum_nonneg : 0 ≤ ∑ k : ι, w k * (u.val k) ^ (2 * m) :=
        Finset.sum_nonneg fun k _ ↦ by
          rw [mul_comm 2 m, pow_mul]
          exact mul_nonneg (hw_pos k).le (sq_nonneg _)
      linarith
    · have hsum_le : ∑ k : ι, w k * (u.val k) ^ (2 * m) ≤ ∑ k : ι, w k := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have huk_sq_le : (u.val k) ^ 2 ≤ 1 := by
          calc
            (u.val k) ^ 2 ≤ ∑ l : ι, (u.val l) ^ 2 :=
              Finset.single_le_sum (fun l _ ↦ sq_nonneg (u.val l)) (Finset.mem_univ k)
            _ = 1 := sum_sq_eval_eq_one u
        have huk_pow_le : (u.val k) ^ (2 * m) ≤ 1 := by
          rw [pow_mul (u.val k) 2 m]
          exact pow_le_one₀ (sq_nonneg _) huk_sq_le
        calc
          w k * (u.val k) ^ (2 * m) ≤ w k * 1 :=
            mul_le_mul_of_nonneg_left huk_pow_le (hw_pos k).le
          _ = w k := mul_one _
      linarith
    · dsimp [η]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change w k * (ε' k * u.val k) ^ (2 * m) = w k * (u.val k) ^ (2 * m)
      rw [mul_pow, pow_mul (ε' k) 2 m]
      have hsq1 : (ε' k) ^ 2 = 1 := by rcases hε' k with h | h <;> simp [h]
      rw [hsq1, one_pow, one_mul]
    · have hexp : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1,
          η u * (u.val i) ^ 2 =
            ε * (u.val i) ^ 2 + ∑ k : ι, w k * ((u.val k) ^ (2 * m) * (u.val i) ^ 2) := by
        intro u
        dsimp [η]
        rw [add_mul, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring
      have hint_sq : Integrable (fun u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 ↦
          (u.val i) ^ 2) μ := integrable_of_continuous_uniformSphereMeasure (by fun_prop)
      have hint_term : ∀ k : ι, Integrable (fun u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 ↦
          w k * ((u.val k) ^ (2 * m) * (u.val i) ^ 2)) μ := fun _ ↦
        integrable_of_continuous_uniformSphereMeasure (by fun_prop)
      simp_rw [hexp]
      have hadd : ∫ u, (ε * (u.val i) ^ 2 +
            ∑ k : ι, w k * ((u.val k) ^ (2 * m) * (u.val i) ^ 2)) ∂μ =
          (∫ u, ε * (u.val i) ^ 2 ∂μ) +
            ∫ u, (∑ k : ι, w k * ((u.val k) ^ (2 * m) * (u.val i) ^ 2)) ∂μ :=
        integral_add (hint_sq.const_mul ε) (integrable_finsetSum Finset.univ fun k _ ↦ hint_term k)
      rw [hadd, integral_const_mul, integral_sq_eval_uniformSphereMeasure i,
        integral_finsetSum Finset.univ fun k _ ↦ hint_term k]
      simp_rw [integral_const_mul]
      have hsplit : ∑ k : ι, w k * ∫ u, (u.val k) ^ (2 * m) * (u.val i) ^ 2 ∂μ =
          w i * ∫ u, (u.val i) ^ (2 * m) * (u.val i) ^ 2 ∂μ +
            ∑ k ∈ Finset.univ.erase i,
              w k * ∫ u, (u.val k) ^ (2 * m) * (u.val i) ^ 2 ∂μ :=
        (Finset.add_sum_erase Finset.univ
          (fun k ↦ w k * ∫ u, (u.val k) ^ (2 * m) * (u.val i) ^ 2 ∂μ) (Finset.mem_univ i)).symm
      have hdiag : ∫ u, (u.val i) ^ (2 * m) * (u.val i) ^ 2 ∂μ = I m := by
        calc
          ∫ u, (u.val i) ^ (2 * m) * (u.val i) ^ 2 ∂μ =
              ∫ u, (u.val i) ^ (2 * m + 2) ∂μ :=
            integral_congr_ae (ae_of_all μ fun u ↦ by ring)
          _ = I m := integral_pow_even_eq_of_perm i₀ i (m + 1)
      have hoff : ∑ k ∈ Finset.univ.erase i,
          w k * ∫ u, (u.val k) ^ (2 * m) * (u.val i) ^ 2 ∂μ =
          ((∑ k : ι, w k) - w i) * J m := by
        have hcongr : ∑ k ∈ Finset.univ.erase i,
            w k * ∫ u, (u.val k) ^ (2 * m) * (u.val i) ^ 2 ∂μ =
            ∑ k ∈ Finset.univ.erase i, w k * J m :=
          Finset.sum_congr rfl fun k hk ↦ by
            rw [integral_pow_even_mul_sq_eq_of_ne hij₀' (Finset.ne_of_mem_erase hk) m]
        rw [hcongr, ← Finset.sum_mul, Finset.sum_erase_eq_sub (Finset.mem_univ i)]
      rw [hsplit, hdiag, hoff, hw_sum]
      have hwi : (I m - J m) * w i = C' i - (J m / M m) * S' := by
        dsimp [w]
        rw [← mul_assoc, mul_inv_cancel₀ hIJ_pos.ne', one_mul]
      calc
        ε * (1 / (d : ℝ)) + (w i * I m + (S' / M m - w i) * J m) =
            ε / (d : ℝ) + ((I m - J m) * w i + J m * (S' / M m)) := by ring
        _ = ε / (d : ℝ) + (C' i - (J m / M m) * S' + J m * (S' / M m)) := by rw [hwi]
        _ = ε / (d : ℝ) + C' i := by ring
        _ = C i := by dsimp [C']; ring

end HigherEvenMoments

/-! ### Low-dimensional witnesses on `Fin 2` -/

section Witnesses

/-- Second coordinate moment on the unit circle `S¹ ⊂ ℝ²` equals `1 / 2`. -/
theorem integral_sq_eval_uniformSphereMeasure_fin_two (i : Fin 2) :
    ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, (u.val i) ^ 2
      ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) = 1 / 2 := by
  rw [integral_sq_eval_uniformSphereMeasure i]
  norm_num

/-- Fourth coordinate moment on the unit circle `S¹ ⊂ ℝ²` equals `3 / 8`. -/
theorem integral_pow_four_eval_uniformSphereMeasure_fin_two (i : Fin 2) :
    ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, (u.val i) ^ 4
      ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) = 3 / 8 := by
  rw [integral_pow_four_eval_uniformSphereMeasure i]
  norm_num

/-- Mixed fourth coordinate moment `∫ u, u₀² * u₁²` on the unit circle `S¹ ⊂ ℝ²` equals `1 / 8`. -/
theorem integral_sq_mul_sq_eval_uniformSphereMeasure_fin_two :
    ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, (u.val 0) ^ 2 * (u.val 1) ^ 2
      ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) = 1 / 8 := by
  rw [integral_sq_mul_sq_eval_uniformSphereMeasure_of_ne (by decide : (0 : Fin 2) ≠ 1)]
  norm_num

/-- Positive continuous even moment matching on the unit circle `S¹ ⊂ ℝ²` for any positive
target pair `(c₀, c₁)`. -/
theorem exists_pos_continuous_even_integral_mul_sq_eq_fin_two
    {c₀ c₁ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) :
    ∃ (a b : ℝ) (η : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ),
      0 < a ∧ a < b ∧ Continuous η ∧ (∀ u, a ≤ η u ∧ η u ≤ b) ∧
      (∀ (ε : Fin 2 → ℝ) (hε : ∀ k, ε k = 1 ∨ ε k = -1) (u),
        η (sphereSignEquiv ε hε u) = η u) ∧
      (∫ u, η u * (u.val 0) ^ 2 ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) = c₀) ∧
      (∫ u, η u * (u.val 1) ^ 2 ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) = c₁) := by
  let C : Fin 2 → ℝ := ![c₀, c₁]
  have hC : ∀ i : Fin 2, 0 < C i := fun i ↦ by
    fin_cases i
    · exact hc₀
    · exact hc₁
  obtain ⟨a, b, η, ha, hab, hcont, hbounds, heven, hint⟩ :=
    exists_pos_continuous_even_integral_mul_sq_eq hC
  exact ⟨a, b, η, ha, hab, hcont, hbounds, heven,
    by simpa [C] using hint 0, by simpa [C] using hint 1⟩

/-- Concrete `(3, 1)` positive continuous even moment-matching witness on the unit circle
`S¹ ⊂ ℝ²`. -/
theorem exists_pos_continuous_even_integral_mul_sq_eq_fin_two_three_one :
    ∃ (a b : ℝ) (η : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ),
      0 < a ∧ a < b ∧ Continuous η ∧ (∀ u, a ≤ η u ∧ η u ≤ b) ∧
      (∀ (ε : Fin 2 → ℝ) (hε : ∀ k, ε k = 1 ∨ ε k = -1) (u),
        η (sphereSignEquiv ε hε u) = η u) ∧
      (∫ u, η u * (u.val 0) ^ 2 ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) = 3) ∧
      (∫ u, η u * (u.val 1) ^ 2 ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) = 1) :=
  exists_pos_continuous_even_integral_mul_sq_eq_fin_two (by norm_num) (by norm_num)

end Witnesses

end ProbabilityTheory
