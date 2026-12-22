/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.MeasureTheory.Integral.SphereMonomial
public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.Probability.Distributions.Dirichlet.Basic
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import TauCeti.Analysis.InnerProductSpace.PiL2
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.Probability.Distributions.Dirichlet.Aggregation
import TauCeti.Probability.Distributions.Uniform.Sphere.Dirichlet

/-!
# Invariance, Monomial Orthogonality, and Directional / Rayleigh Moments on Complex Spheres

This module extends the normalized surface measure `MeasureTheory.complexSphereMeasure n` on the
complex unit sphere $S^{2n-1} \subset \mathbb{C}^n$ (`EuclideanSpace ℂ (Fin n)`) under standard Lean
axioms by bridging it across the canonical real-linear isometric equivalence
$\mathbb{C}^n \simeq_{\mathbb{R}} \mathbb{R}^{n \times 2}$ to
`TauCeti.Probability.uniformSphereMeasure`, and deriving unitary invariance, phase-rotation
invariance, symmetric Dirichlet pushforward of squared coordinate norms, Folland's complex monomial
orthogonality formula, exact directional inner-product moments, and the multinomial Rayleigh power
expansion.

## Main declarations

* `MeasureTheory.complexToRealEuclidean`, `MeasureTheory.complexToRealSphereEquiv`,
  `MeasureTheory.complexSphereMeasure_eq_map_uniformSphereMeasure`,
  `MeasureTheory.map_complexToRealSphereEquiv_complexSphereMeasure`: real-linear isometric
  identification $\mathbb{C}^n \simeq_{\mathbb{R}} \mathbb{R}^{n \times 2}$, induced sphere
  homeomorphism, and pushforward bridge between `MeasureTheory.complexSphereMeasure` and
  `TauCeti.Probability.uniformSphereMeasure`.
* `MeasureTheory.instIsFiniteMeasureComplexSphereMeasure`,
  `MeasureTheory.integrable_complexSphereMeasure_of_continuous`: finite-measure instance for all
  $n \in \mathbb{N}$ and Bochner integrability of continuous functions on $S^{2n-1}$.
* `MeasureTheory.map_linearIsometryEquiv_complexSphereMeasure`, `MeasureTheory.unitarySphere`,
  `MeasureTheory.map_unitaryGroup_complexSphereMeasure`, `MeasureTheory.phaseRotSphere`,
  `MeasureTheory.map_phaseRotSphere_complexSphereMeasure`, `MeasureTheory.sqNormSphere`,
  `MeasureTheory.map_sqNorm_complexSphereMeasure`: complex linear isometry / unitary group
  invariance, coordinatewise phase-rotation invariance, and pushforward of squared coordinate norms
  to `TauCeti.Probability.dirichletMeasure (fun _ : Fin n ↦ 1)`.
* `MeasureTheory.integral_complexSphere_prod_pow_mul_conj_pow`: complex monomial orthogonality and
  exact Beta-factorial evaluation on $S^{2n-1}$.
* `MeasureTheory.sphereNormConst`, `MeasureTheory.sphereNormConst_pos`,
  `MeasureTheory.sphereNormConst_eq_factorial`,
  `MeasureTheory.integral_complexSphere_abs_inner_pow_two_mul`,
  `MeasureTheory.integral_complexSphere_abs_inner_right_pow_two_mul`: complex sphere normalization
  constant $c_{n,k} = \binom{n+k-1}{k}$ and exact directional moment identity
  $c_{n,k} \int_{S^{2n-1}} \lvert \langle z, \xi \rangle \rvert^{2k} \, \mathrm{d}\sigma(\xi) =
  \lVert z \rVert^{2k}$.
* `MeasureTheory.integral_complexSphere_rayleigh_pow_eq_sum`,
  `MeasureTheory.integral_complexSphere_fin_two_monomial_orthogonal`,
  `MeasureTheory.integral_complexSphere_fin_two_rayleigh_sq`: multinomial matrix-entry expansion of
  $\int_{S^{2n-1}} \langle \xi, A \xi \rangle^k \, \mathrm{d}\sigma(\xi)$ and concrete `Fin 2`
  evaluations.

## References

* H. A. Issa, B. Mourad, H. Abbas, *New applications to combinatorics and invariant matrix norms
  of an integral representation of natural powers of the numerical values*, arXiv:2106.03810
  (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Metric Set TauCeti TauCeti.Probability
open scoped ENNReal InnerProductSpace Matrix

namespace MeasureTheory

/-! ### Complex-to-real isometric identification and bridge to `uniformSphereMeasure` -/

section RealBridge

/-- The canonical real-linear isometric equivalence identifying `EuclideanSpace ℂ (Fin n)` with
`EuclideanSpace ℝ (Fin n × Fin 2)` by splitting each complex coordinate into its real and imaginary
parts. -/
def complexToRealEuclidean (n : ℕ) :
    EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n × Fin 2) where
  toFun z := WithLp.toLp 2 fun p : Fin n × Fin 2 ↦ if p.2 = 0 then (z p.1).re else (z p.1).im
  invFun x := WithLp.toLp 2 fun i : Fin n ↦ ⟨x (i, 0), x (i, 1)⟩
  map_add' z w := by
    ext ⟨i, j⟩
    fin_cases j <;> simp
  map_smul' r z := by
    ext ⟨i, j⟩
    fin_cases j <;> simp
  left_inv z := by
    ext i
    exact Complex.ext (by simp) (by simp)
  right_inv x := by
    ext ⟨i, j⟩
    fin_cases j <;> rfl
  norm_map' z := by
    change ‖WithLp.toLp 2 (fun p : Fin n × Fin 2 ↦
      if p.2 = 0 then (z p.1).re else (z p.1).im)‖ = ‖z‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fin.sum_univ_two]
    simp [Complex.sq_norm, Complex.normSq_apply]
    ring

@[simp, grind =]
theorem complexToRealEuclidean_apply (n : ℕ) (z : EuclideanSpace ℂ (Fin n))
    (p : Fin n × Fin 2) :
    complexToRealEuclidean n z p = if p.2 = 0 then (z p.1).re else (z p.1).im := by
  rfl

@[simp, grind =]
theorem complexToRealEuclidean_symm_apply (n : ℕ) (x : EuclideanSpace ℝ (Fin n × Fin 2))
    (i : Fin n) :
    (complexToRealEuclidean n).symm x i = ⟨x (i, 0), x (i, 1)⟩ := by
  rfl

/-- Real part of coordinate `i` under `(complexToRealEuclidean n).symm`. -/
theorem complexToRealEuclidean_symm_apply_re (n : ℕ) (x : EuclideanSpace ℝ (Fin n × Fin 2))
    (i : Fin n) :
    ((complexToRealEuclidean n).symm x i).re = x (i, 0) := by
  rfl

/-- Imaginary part of coordinate `i` under `(complexToRealEuclidean n).symm`. -/
theorem complexToRealEuclidean_symm_apply_im (n : ℕ) (x : EuclideanSpace ℝ (Fin n × Fin 2))
    (i : Fin n) :
    ((complexToRealEuclidean n).symm x i).im = x (i, 1) := by
  rfl

/-- Homeomorphism between the unit sphere in `EuclideanSpace ℂ (Fin n)` and the unit sphere in
`EuclideanSpace ℝ (Fin n × Fin 2)` induced by `complexToRealEuclidean n`. -/
def complexToRealSphereEquiv (n : ℕ) :
    Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin n × Fin 2)) 1 where
  toFun := Subtype.map (complexToRealEuclidean n) fun z hz ↦ by simpa using hz
  invFun := Subtype.map (complexToRealEuclidean n).symm fun x hx ↦ by simpa using hx
  left_inv ξ := Subtype.ext ((complexToRealEuclidean n).left_inv ξ.val)
  right_inv u := Subtype.ext ((complexToRealEuclidean n).right_inv u.val)
  continuous_toFun := (complexToRealEuclidean n).continuous.subtype_map _
  continuous_invFun := (complexToRealEuclidean n).symm.continuous.subtype_map _

@[simp, grind =]
theorem complexToRealSphereEquiv_val (n : ℕ)
    (ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :
    (complexToRealSphereEquiv n ξ).val = complexToRealEuclidean n ξ.val := by
  rfl

@[simp, grind =]
theorem complexToRealSphereEquiv_symm_val (n : ℕ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n × Fin 2)) 1) :
    ((complexToRealSphereEquiv n).symm u).val = (complexToRealEuclidean n).symm u.val := by
  rfl

/-- `MeasureTheory.complexSphereMeasure n` coincides with the pushforward of
`TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n × Fin 2))` along
`(complexToRealSphereEquiv n).symm`. -/
theorem complexSphereMeasure_eq_map_uniformSphereMeasure (n : ℕ) :
    complexSphereMeasure n =
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin n × Fin 2))).map
        (complexToRealSphereEquiv n).symm := by
  rcases Nat.eq_zero_or_pos n with rfl | _hn
  · have hempty : IsEmpty (Metric.sphere (0 : EuclideanSpace ℂ (Fin 0)) 1) :=
      ⟨fun ξ ↦ by
        have h := mem_sphere_zero_iff_norm.mp ξ.property
        rw [Subsingleton.elim ξ.val 0, norm_zero] at h
        norm_num at h⟩
    ext s
    rw [Set.eq_empty_of_isEmpty s, measure_empty, measure_empty]
  · let f : EuclideanSpace ℝ (Fin n × Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin n) :=
      (complexToRealEuclidean n).symm
    have hfun : ⇑(complexToRealSphereEquiv n).symm =
        Subtype.map f (fun x hx ↦ by simpa using hx) := by
      ext u
      simp [f]
    have hmap_toSphere :
        (volume : Measure (EuclideanSpace ℝ (Fin n × Fin 2))).toSphere.map
            (complexToRealSphereEquiv n).symm =
          (volume : Measure (EuclideanSpace ℂ (Fin n))).toSphere := by
      rw [hfun, LinearIsometryEquiv.map_toSphere f volume, f.measurePreserving.map_eq]
    have huniv :
        (volume : Measure (EuclideanSpace ℝ (Fin n × Fin 2))).toSphere Set.univ =
          (volume : Measure (EuclideanSpace ℂ (Fin n))).toSphere Set.univ := by
      rw [← hmap_toSphere,
        Measure.map_apply (complexToRealSphereEquiv n).symm.continuous.measurable
          MeasurableSet.univ,
        Set.preimage_univ]
    rw [complexSphereMeasure_def, uniformSphereMeasure_def, Measure.map_smul, hmap_toSphere, huniv]
    exact (complexToRealSphereEquiv n).symm.continuous.aemeasurable

/-- Pushing `complexSphereMeasure n` forward along `complexToRealSphereEquiv n` recovers
`uniformSphereMeasure (EuclideanSpace ℝ (Fin n × Fin 2))`. -/
@[simp]
theorem map_complexToRealSphereEquiv_complexSphereMeasure (n : ℕ) :
    (complexSphereMeasure n).map (complexToRealSphereEquiv n) =
      uniformSphereMeasure (EuclideanSpace ℝ (Fin n × Fin 2)) := by
  rw [complexSphereMeasure_eq_map_uniformSphereMeasure,
    Measure.map_map (complexToRealSphereEquiv n).continuous.measurable
      (complexToRealSphereEquiv n).symm.continuous.measurable]
  simp

/-- For every $n \in \mathbb{N}$, `complexSphereMeasure n` is a finite Borel measure (vanishing at
$n = 0$ and a probability measure for $n \ge 1$). -/
instance instIsFiniteMeasureComplexSphereMeasure (n : ℕ) :
    IsFiniteMeasure (complexSphereMeasure n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [complexSphereMeasure_zero]
    infer_instance
  · have : NeZero n := ⟨hn.ne'⟩
    infer_instance

@[fun_prop]
private lemma continuous_sphere_coord {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι] (i : ι) :
    Continuous (fun ξ : Metric.sphere (0 : EuclideanSpace 𝕜 ι) 1 ↦ ξ.val i) :=
  (PiLp.continuous_apply 2 (fun _ : ι ↦ 𝕜) i).comp continuous_subtypeVal

/-- Every continuous map on the complex unit sphere $S^{2n-1} \subset \mathbb{C}^n$ into a normed
additive group is integrable with respect to `complexSphereMeasure n`. -/
theorem integrable_complexSphereMeasure_of_continuous {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    {f : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 → E}
    (hf : Continuous f) : Integrable f (complexSphereMeasure n) := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ fun ξ ↦ hC ξ (mem_univ ξ))

end RealBridge

/-! ### Unitary, phase-rotation, and Dirichlet pushforward invariance -/

section Invariance

private def restrictComplexToRealLinearIsometryEquiv {n : ℕ}
    (U : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n)) :
    EuclideanSpace ℝ (Fin n × Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n × Fin 2) :=
  let Uℝ : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin n) :=
    { toFun := U
      invFun := U.symm
      map_add' := U.map_add
      map_smul' := fun r x ↦ U.map_smul (r : ℂ) x
      left_inv := U.left_inv
      right_inv := U.right_inv
      norm_map' := U.norm_map }
  (complexToRealEuclidean n).symm.trans (Uℝ.trans (complexToRealEuclidean n))

private lemma restrictComplexToRealLinearIsometryEquiv_apply {n : ℕ}
    (U : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n))
    (x : EuclideanSpace ℝ (Fin n × Fin 2)) :
    restrictComplexToRealLinearIsometryEquiv U x =
      complexToRealEuclidean n (U ((complexToRealEuclidean n).symm x)) :=
  rfl

/-- Every complex linear isometry equivalence of `EuclideanSpace ℂ (Fin n)` preserves
`complexSphereMeasure n`. -/
theorem map_linearIsometryEquiv_complexSphereMeasure {n : ℕ}
    (U : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n)) :
    (complexSphereMeasure n).map (Subtype.map U fun x hx ↦ by simpa using hx) =
      complexSphereMeasure n := by
  let Uℝ := restrictComplexToRealLinearIsometryEquiv U
  let gℂ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 →
      Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 :=
    Subtype.map U fun x hx ↦ by simpa using hx
  let gℝ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n × Fin 2)) 1 →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin n × Fin 2)) 1 :=
    Subtype.map Uℝ fun x hx ↦ by simpa using hx
  have hcomm : gℂ ∘ (complexToRealSphereEquiv n).symm =
      (complexToRealSphereEquiv n).symm ∘ gℝ := by
    ext u i
    simp [gℂ, gℝ, Uℝ, restrictComplexToRealLinearIsometryEquiv_apply]
  rw [complexSphereMeasure_eq_map_uniformSphereMeasure,
    Measure.map_map (U.continuous.subtype_map _).measurable
      (complexToRealSphereEquiv n).symm.continuous.measurable,
    hcomm,
    ← Measure.map_map (complexToRealSphereEquiv n).symm.continuous.measurable
      (Uℝ.continuous.subtype_map _).measurable,
    Uℝ.map_uniformSphereMeasure]

private def unitaryLinearIsometryEquiv {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) :
    EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n) where
  toLinearEquiv :=
    { toFun := fun x ↦ WithLp.toLp 2 (U.val *ᵥ x)
      invFun := fun x ↦ WithLp.toLp 2 ((star U.val) *ᵥ x)
      map_add' := fun x y ↦ by
        ext i
        simp [Matrix.mulVec_add]
      map_smul' := fun c x ↦ by
        ext i
        simp [Matrix.mulVec_smul]
      left_inv := fun x ↦ by
        ext i
        change ((star U.val) *ᵥ (U.val *ᵥ x)) i = x i
        rw [Matrix.mulVec_mulVec, U.property.1, Matrix.one_mulVec]
      right_inv := fun x ↦ by
        ext i
        change (U.val *ᵥ ((star U.val) *ᵥ x)) i = x i
        rw [Matrix.mulVec_mulVec, U.property.2, Matrix.one_mulVec] }
  norm_map' := fun x ↦ by
    change ‖WithLp.toLp 2 (U.val *ᵥ x)‖ = ‖x‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← RCLike.ofReal_inj (K := ℂ)]
    push_cast
    rw [← inner_self_eq_norm_sq_to_K, ← inner_self_eq_norm_sq_to_K,
      EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      WithLp.ofLp_toLp, dotProduct_comm, Matrix.star_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_vecMul, ← Matrix.star_eq_conjTranspose, U.property.1, Matrix.vecMul_one,
      dotProduct_comm]

/-- Unit-sphere self-map on $S^{2n-1} \subset \mathbb{C}^n$ induced by a unitary matrix
`U : Matrix.unitaryGroup (Fin n) ℂ`. -/
def unitarySphere {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) :
    Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 →
      Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 :=
  Subtype.map (unitaryLinearIsometryEquiv U) fun x hx ↦ by
    simp only [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map] at hx ⊢
    exact hx

@[simp, grind =]
theorem unitarySphere_val {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ)
    (ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :
    (unitarySphere U ξ).val = WithLp.toLp 2 (U.val *ᵥ ξ.val) := by
  rfl

/-- Continuity of the unitary sphere action `unitarySphere U`. -/
@[fun_prop]
theorem continuous_unitarySphere {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) :
    Continuous (unitarySphere U) :=
  (unitaryLinearIsometryEquiv U).continuous.subtype_map _

/-- Every unitary matrix `U : Matrix.unitaryGroup (Fin n) ℂ` preserves
`complexSphereMeasure n`. -/
theorem map_unitaryGroup_complexSphereMeasure {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) :
    (complexSphereMeasure n).map (unitarySphere U) = complexSphereMeasure n :=
  map_linearIsometryEquiv_complexSphereMeasure (unitaryLinearIsometryEquiv U)

private def phaseRotLinearIsometryEquiv {n : ℕ} (θ : Fin n → ℝ) :
    EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n) where
  toLinearEquiv :=
    { toFun := fun z ↦ WithLp.toLp 2 fun i ↦ Complex.exp (θ i * Complex.I) * z i
      invFun := fun z ↦ WithLp.toLp 2 fun i ↦ Complex.exp (-θ i * Complex.I) * z i
      map_add' := fun z w ↦ by
        ext i
        simp [mul_add]
      map_smul' := fun c z ↦ by
        ext i
        simp [mul_left_comm]
      left_inv := fun z ↦ by
        ext i
        simp [← mul_assoc, ← Complex.exp_add]
      right_inv := fun z ↦ by
        ext i
        simp [← mul_assoc, ← Complex.exp_add] }
  norm_map' := fun z ↦ by
    change ‖WithLp.toLp 2 (fun i ↦ Complex.exp (θ i * Complex.I) * z i)‖ = ‖z‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Complex.norm_exp_ofReal_mul_I]

/-- Unit-sphere self-map on $S^{2n-1} \subset \mathbb{C}^n$ rotating coordinate `i` by
`Complex.exp (θ i * Complex.I)`. -/
def phaseRotSphere {n : ℕ} (θ : Fin n → ℝ) :
    Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 →
      Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 :=
  Subtype.map (phaseRotLinearIsometryEquiv θ) fun x hx ↦ by simpa using hx

@[simp, grind =]
theorem phaseRotSphere_val {n : ℕ} (θ : Fin n → ℝ)
    (ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :
    (phaseRotSphere θ ξ).val =
      WithLp.toLp 2 fun i ↦ Complex.exp (θ i * Complex.I) * ξ.val i := by
  rfl

/-- Coordinatewise evaluation of `phaseRotSphere θ ξ`. -/
theorem phaseRotSphere_val_apply {n : ℕ} (θ : Fin n → ℝ)
    (ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1) (i : Fin n) :
    (phaseRotSphere θ ξ).val i = Complex.exp (θ i * Complex.I) * ξ.val i := by
  rfl

/-- Continuity of the coordinatewise phase rotation `phaseRotSphere θ`. -/
@[fun_prop]
theorem continuous_phaseRotSphere {n : ℕ} (θ : Fin n → ℝ) :
    Continuous (phaseRotSphere θ) :=
  (phaseRotLinearIsometryEquiv θ).continuous.subtype_map _

/-- Rotating each coordinate `i` by `Complex.exp (θ i * Complex.I)` preserves
`complexSphereMeasure n`. -/
theorem map_phaseRotSphere_complexSphereMeasure {n : ℕ} (θ : Fin n → ℝ) :
    (complexSphereMeasure n).map (phaseRotSphere θ) = complexSphereMeasure n :=
  map_linearIsometryEquiv_complexSphereMeasure (phaseRotLinearIsometryEquiv θ)

/-- Squared-coordinate-modulus map $\xi \mapsto (\lVert \xi_i \rVert^2)_{i < n}$ from the complex
unit sphere $S^{2n-1}$ into `EuclideanSpace ℝ (Fin n)`. -/
def sqNormSphere {n : ℕ} (ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦ ‖ξ.val i‖ ^ 2

/-- Definitional expansion of `sqNormSphere`. -/
theorem sqNormSphere_def (n : ℕ) :
    (sqNormSphere (n := n)) = fun ξ ↦ WithLp.toLp 2 fun i : Fin n ↦ ‖ξ.val i‖ ^ 2 := by
  rfl

@[simp, grind =]
theorem sqNormSphere_apply {n : ℕ}
    (ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1) (i : Fin n) :
    sqNormSphere ξ i = ‖ξ.val i‖ ^ 2 := by
  rfl

/-- Continuity of `sqNormSphere`. -/
@[fun_prop]
theorem continuous_sqNormSphere (n : ℕ) : Continuous (sqNormSphere (n := n)) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ (continuous_sphere_coord i).norm.pow 2)

/-- `sqNormSphere` pushes `complexSphereMeasure n` forward to the uniform symmetric Dirichlet
distribution `dirichletMeasure (fun _ : Fin n ↦ (1 : ℝ))`. -/
@[simp]
theorem map_sqNorm_complexSphereMeasure (n : ℕ) :
    (complexSphereMeasure n).map (sqNormSphere (n := n)) =
      dirichletMeasure (fun _ : Fin n ↦ (1 : ℝ)) := by
  let sqReal : Metric.sphere (0 : EuclideanSpace ℝ (Fin n × Fin 2)) 1 →
      EuclideanSpace ℝ (Fin n × Fin 2) :=
    fun u ↦ WithLp.toLp 2 (fun p : Fin n × Fin 2 ↦ (u.val p) ^ 2)
  have hsqReal_cont : Continuous sqReal :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun p ↦ (continuous_sphere_coord p).pow 2)
  have hcomp : (sqNormSphere (n := n)) ∘ (complexToRealSphereEquiv n).symm =
      euclideanFiberSum (Prod.fst : Fin n × Fin 2 → Fin n) ∘ sqReal := by
    ext u i
    simp only [Function.comp_apply, sqNormSphere_apply, sqReal, euclideanFiberSum_apply]
    rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Fin.sum_univ_two]
    rw [Complex.sq_norm, Complex.normSq_apply, complexToRealSphereEquiv_symm_val,
      complexToRealEuclidean_symm_apply_re, complexToRealEuclidean_symm_apply_im]
    ring
  have hsurj : Function.Surjective (Prod.fst : Fin n × Fin 2 → Fin n) :=
    fun i ↦ ⟨(i, 0), rfl⟩
  have hdir := map_euclideanFiberSum_dirichletMeasure hsurj
    (fun _ : Fin n × Fin 2 ↦ half_pos one_pos)
  have hparam : (fun i : Fin n ↦ ∑ p : Fin n × Fin 2 with p.1 = i, (1 / 2 : ℝ)) =
      fun _ ↦ (1 : ℝ) := by
    ext i
    rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_comm]
    simp
  rw [complexSphereMeasure_eq_map_uniformSphereMeasure,
    Measure.map_map (continuous_sqNormSphere n).measurable
      (complexToRealSphereEquiv n).symm.continuous.measurable,
    hcomp,
    ← Measure.map_map (measurable_euclideanFiberSum _) hsqReal_cont.measurable,
    map_sq_uniformSphereMeasure, hdir, hparam]

end Invariance

/-! ### Complex monomial orthogonality, directional moments, and Rayleigh expansion -/

section MonomialAndRayleighMoments

/-- Complex monomial orthogonality and exact Beta-factorial formula on $S^{2n-1} \subset
\mathbb{C}^n$ ($n > 0$):
$$\int_{S^{2n-1}} \prod_{i=0}^{n-1} \xi_i^{\alpha_i} \overline{\xi_i}^{\beta_i} \,
  \mathrm{d}\sigma(\xi)
  = \delta_{\alpha,\beta}\,
    \frac{(n-1)! \prod_{i=0}^{n-1} \alpha_i!}{(n - 1 + \sum_{i=0}^{n-1} \alpha_i)!}.$$ -/
theorem integral_complexSphere_prod_pow_mul_conj_pow {n : ℕ} (hn : 0 < n) (α β : Fin n → ℕ) :
    ∫ ξ, (∏ i : Fin n, ξ.val i ^ α i * star (ξ.val i ^ β i)) ∂(complexSphereMeasure n) =
      if α = β then
        ((Nat.factorial (n - 1) * ∏ i, Nat.factorial (α i) : ℕ) : ℂ) /
          (Nat.factorial (n - 1 + ∑ i, α i) : ℂ)
      else 0 := by
  by_cases hαβ : α = β
  · subst β
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    have hint_eq : (fun ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
        ∏ i : Fin n, ξ.val i ^ α i * star (ξ.val i ^ α i)) =
        fun ξ ↦ ((∏ i : Fin n, ‖ξ.val i‖ ^ (2 * α i) : ℝ) : ℂ) := by
      ext ξ
      push_cast
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [star_pow, ← mul_pow, pow_mul]
      congr 1
      rw [Complex.star_def, RCLike.mul_conj]
      rfl
    rw [hint_eq, integral_complex_ofReal, integral_complexSphere_monomial hn α]
    have hidx : (∑ j : Fin n, α j) + n - 1 = n - 1 + ∑ i : Fin n, α i := by omega
    rw [hidx]
    push_cast
    rfl
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hαβ]
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, α i₀ ≠ β i₀ := Function.ne_iff.mp hαβ
    let θ : Fin n → ℝ := fun i ↦ if i = i₀ then Real.pi / ((α i₀ : ℝ) - (β i₀ : ℝ)) else 0
    let f : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 → ℂ :=
      fun ξ ↦ ∏ i : Fin n, ξ.val i ^ α i * star (ξ.val i ^ β i)
    have hf_cont : Continuous f := by fun_prop
    have hrot : ∀ ξ, f (phaseRotSphere θ ξ) = -f ξ := by
      intro ξ
      have hfactor : ∀ i : Fin n,
          (phaseRotSphere θ ξ).val i ^ α i * star ((phaseRotSphere θ ξ).val i ^ β i) =
            (if i = i₀ then (-1 : ℂ) else 1) * (ξ.val i ^ α i * star (ξ.val i ^ β i)) := by
        intro i
        have hexp_star : star (Complex.exp ((θ i : ℂ) * Complex.I)) =
            Complex.exp (-((θ i : ℂ) * Complex.I)) := by
          change starRingEnd ℂ (Complex.exp ((θ i : ℂ) * Complex.I)) = _
          rw [← Complex.exp_conj]
          simp
        have hmul : Complex.exp ((α i : ℂ) * ((θ i : ℂ) * Complex.I)) *
            Complex.exp ((β i : ℂ) * -((θ i : ℂ) * Complex.I)) =
            Complex.exp (((α i : ℂ) - (β i : ℂ)) * (θ i : ℂ) * Complex.I) := by
          rw [← Complex.exp_add]
          congr 1
          ring
        have hcoeff : Complex.exp ((α i : ℂ) * ((θ i : ℂ) * Complex.I)) *
            Complex.exp ((β i : ℂ) * -((θ i : ℂ) * Complex.I)) =
            if i = i₀ then (-1 : ℂ) else 1 := by
          rw [hmul]
          by_cases hi : i = i₀
          · subst hi
            rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
            have hne : ((α i : ℝ) - (β i : ℝ)) ≠ 0 :=
              sub_ne_zero.mpr (Nat.cast_injective.ne hi₀)
            have hdiv : ((α i : ℂ) - (β i : ℂ)) *
                ((Real.pi / ((α i : ℝ) - (β i : ℝ)) : ℝ) : ℂ) = (Real.pi : ℂ) := by
              have hneC : ((α i : ℂ) - (β i : ℂ)) ≠ 0 := by exact_mod_cast hne
              push_cast
              exact mul_div_cancel₀ _ hneC
            simp only [θ, ↓reduceIte]
            rw [hdiv, Complex.exp_pi_mul_I]
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi]
            simp [θ, hi]
        rw [phaseRotSphere_val_apply, mul_pow, mul_pow, star_mul, star_pow, star_pow, hexp_star,
          ← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul]
        have hrearr : Complex.exp ((α i : ℂ) * ((θ i : ℂ) * Complex.I)) * ξ.val i ^ α i *
            (star (ξ.val i) ^ β i * Complex.exp ((β i : ℂ) * -((θ i : ℂ) * Complex.I))) =
            (Complex.exp ((α i : ℂ) * ((θ i : ℂ) * Complex.I)) *
              Complex.exp ((β i : ℂ) * -((θ i : ℂ) * Complex.I))) *
              (ξ.val i ^ α i * star (ξ.val i) ^ β i) := by ring
        rw [hrearr, hcoeff, ← star_pow]
      dsimp only [f]
      simp_rw [hfactor]
      rw [Finset.prod_mul_distrib, Finset.prod_ite_eq',
        ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_univ _) h), neg_one_mul]
    have hint_eq : ∫ ξ, f ξ ∂(complexSphereMeasure n) = -∫ ξ, f ξ ∂(complexSphereMeasure n) := by
      calc
        ∫ ξ, f ξ ∂(complexSphereMeasure n)
          = ∫ ξ, f ξ ∂((complexSphereMeasure n).map (phaseRotSphere θ)) := by
              rw [map_phaseRotSphere_complexSphereMeasure]
        _ = ∫ ξ, f (phaseRotSphere θ ξ) ∂(complexSphereMeasure n) :=
              integral_map (continuous_phaseRotSphere θ).aemeasurable hf_cont.aestronglyMeasurable
        _ = ∫ ξ, -f ξ ∂(complexSphereMeasure n) := by simp_rw [hrot]
        _ = -∫ ξ, f ξ ∂(complexSphereMeasure n) := integral_neg f
    exact CharZero.eq_neg_self_iff.mp hint_eq

/-- The complex unit-sphere moment normalization constant
$$c_{n,k} = \binom{n + k - 1}{k}.$$ -/
def sphereNormConst (n k : ℕ) : ℕ :=
  Nat.choose (n + k - 1) k

/-- Definitional unfolding of `MeasureTheory.sphereNormConst`. -/
theorem sphereNormConst_def (n k : ℕ) :
    sphereNormConst n k = Nat.choose (n + k - 1) k := by
  rfl

@[simp, grind =]
theorem sphereNormConst_zero_right (n : ℕ) :
    sphereNormConst n 0 = 1 := by
  simp [sphereNormConst_def]

@[simp, grind =]
theorem sphereNormConst_one_right (n : ℕ) :
    sphereNormConst n 1 = n := by
  simp [sphereNormConst_def]

@[simp, grind =]
theorem sphereNormConst_one_left (k : ℕ) :
    sphereNormConst 1 k = 1 := by
  simp [sphereNormConst_def, add_comm]

/-- For $n > 0$, `sphereNormConst n k` is strictly positive. -/
theorem sphereNormConst_pos {n : ℕ} (hn : 0 < n) (k : ℕ) :
    0 < sphereNormConst n k := by
  rw [sphereNormConst_def]
  exact Nat.choose_pos (by omega)

/-- Factorial representation of `sphereNormConst n k` for $n > 0$:
$$c_{n,k} = \frac{(n - 1 + k)!}{(n - 1)!\, k!}.$$ -/
theorem sphereNormConst_eq_factorial {n : ℕ} (hn : 0 < n) (k : ℕ) :
    (sphereNormConst n k : ℝ) =
      (Nat.factorial (n - 1 + k) : ℝ) /
        ((Nat.factorial (n - 1) : ℝ) * (Nat.factorial k : ℝ)) := by
  have hchoose : sphereNormConst n k * Nat.factorial k * Nat.factorial (n - 1) =
      Nat.factorial (n - 1 + k) := by
    rw [sphereNormConst_def, show n + k - 1 = (n - 1) + k by omega]
    have h := Nat.choose_mul_factorial_mul_factorial (n := (n - 1) + k) (k := k) (by omega)
    rwa [add_tsub_cancel_right] at h
  have hden : ((Nat.factorial (n - 1) : ℝ) * (Nat.factorial k : ℝ)) ≠ 0 := by positivity
  rw [eq_div_iff hden]
  exact_mod_cast (show sphereNormConst n k * (Nat.factorial (n - 1) * Nat.factorial k) =
    Nat.factorial (n - 1 + k) by linarith)

/-- Complex sphere directional moment identity: for $n > 0$, $k \in \mathbb{N}$, and
`z : EuclideanSpace ℂ (Fin n)`,
$$c_{n,k} \int_{S^{2n-1}} \lvert \langle z, \xi \rangle \rvert^{2k} \, \mathrm{d}\sigma(\xi)
  = \lVert z \rVert^{2k}.$$ -/
theorem integral_complexSphere_abs_inner_pow_two_mul {n : ℕ} (hn : 0 < n) (k : ℕ)
    (z : EuclideanSpace ℂ (Fin n)) :
    (sphereNormConst n k : ℝ) *
        ∫ ξ, ‖⟪z, ξ.val⟫_ℂ‖ ^ (2 * k) ∂(complexSphereMeasure n) =
      ‖z‖ ^ (2 * k) := by
  rw [← Complex.ofReal_inj]
  push_cast
  have hint_eq : ((∫ ξ, ‖⟪z, ξ.val⟫_ℂ‖ ^ (2 * k) ∂(complexSphereMeasure n) : ℝ) : ℂ) =
      ∫ ξ, (⟪z, ξ.val⟫_ℂ ^ k * (star ⟪z, ξ.val⟫_ℂ) ^ k) ∂(complexSphereMeasure n) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    dsimp only
    rw [pow_mul, Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    simp [mul_pow]
  rw [hint_eq]
  have hexp_inner (ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :
      ⟪z, ξ.val⟫_ℂ ^ k =
        ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin n)) k,
          (Nat.multinomial Finset.univ α : ℂ) *
            ((∏ i : Fin n, star (z i) ^ α i) * (∏ i : Fin n, ξ.val i ^ α i)) := by
    rw [PiLp.inner_apply, Finset.sum_pow_eq_sum_piAntidiag]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    simp only [RCLike.inner_apply, mul_pow, Finset.prod_mul_distrib]
    rw [mul_comm (∏ i : Fin n, _)]
    rfl
  have hexp_conj (ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :
      (star ⟪z, ξ.val⟫_ℂ) ^ k =
        ∑ β ∈ Finset.piAntidiag (Finset.univ : Finset (Fin n)) k,
          (Nat.multinomial Finset.univ β : ℂ) *
            ((∏ i : Fin n, z i ^ β i) * (∏ i : Fin n, star (ξ.val i ^ β i))) := by
    rw [PiLp.inner_apply, star_sum, Finset.sum_pow_eq_sum_piAntidiag]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    have hss : ∀ w : ℂ, star (starRingEnd ℂ w) = w := star_star
    simp only [RCLike.inner_apply, star_mul, mul_pow, Finset.prod_mul_distrib, star_pow]
    simp_rw [hss]
  have hprod_expand (ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :
      ⟪z, ξ.val⟫_ℂ ^ k * (star ⟪z, ξ.val⟫_ℂ) ^ k =
        ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin n)) k,
          ∑ β ∈ Finset.piAntidiag (Finset.univ : Finset (Fin n)) k,
            ((Nat.multinomial Finset.univ α : ℂ) * (Nat.multinomial Finset.univ β : ℂ) *
              (∏ i : Fin n, star (z i) ^ α i * z i ^ β i)) *
              (∏ i : Fin n, ξ.val i ^ α i * star (ξ.val i ^ β i)) := by
    rw [hexp_inner ξ, hexp_conj ξ, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
    simp_rw [Finset.prod_mul_distrib]
    ring
  simp_rw [hprod_expand]
  have hint_mon (α β : Fin n → ℕ) :
      Integrable (fun ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
        ((Nat.multinomial Finset.univ α : ℂ) * (Nat.multinomial Finset.univ β : ℂ) *
          (∏ i : Fin n, star (z i) ^ α i * z i ^ β i)) *
          (∏ i : Fin n, ξ.val i ^ α i * star (ξ.val i ^ β i))) (complexSphereMeasure n) :=
    integrable_complexSphereMeasure_of_continuous (by fun_prop)
  rw [integral_finsetSum _ fun α _ ↦ integrable_finsetSum _ fun β _ ↦ hint_mon α β]
  simp_rw [integral_finsetSum _ fun β _ ↦ hint_mon _ β, integral_const_mul,
    integral_complexSphere_prod_pow_mul_conj_pow hn]
  have hdiag : (∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin n)) k,
      ∑ β ∈ Finset.piAntidiag (Finset.univ : Finset (Fin n)) k,
        ((Nat.multinomial Finset.univ α : ℂ) * (Nat.multinomial Finset.univ β : ℂ) *
          (∏ i : Fin n, star (z i) ^ α i * z i ^ β i)) *
          (if α = β then
            ((Nat.factorial (n - 1) * ∏ i, Nat.factorial (α i) : ℕ) : ℂ) /
              (Nat.factorial (n - 1 + ∑ i, α i) : ℂ)
          else 0)) =
      ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin n)) k,
        (Nat.multinomial Finset.univ α : ℂ) ^ 2 *
          (∏ i : Fin n, ((‖z i‖ ^ 2 : ℝ) : ℂ) ^ α i) *
          (((Nat.factorial (n - 1) * ∏ i, Nat.factorial (α i) : ℕ) : ℂ) /
            (Nat.factorial (n - 1 + k) : ℂ)) := by
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    have hsum_k : ∑ i : Fin n, α i = k := (Finset.mem_piAntidiag.1 hα).1
    have hcollapse : (∑ β ∈ Finset.piAntidiag (Finset.univ : Finset (Fin n)) k,
        if α = β then
          ((Nat.multinomial Finset.univ α : ℂ) * (Nat.multinomial Finset.univ β : ℂ) *
            (∏ i : Fin n, star (z i) ^ α i * z i ^ β i)) *
            (((Nat.factorial (n - 1) * ∏ i, Nat.factorial (α i) : ℕ) : ℂ) /
              (Nat.factorial (n - 1 + ∑ i, α i) : ℂ))
        else 0) =
        ((Nat.multinomial Finset.univ α : ℂ) * (Nat.multinomial Finset.univ α : ℂ) *
          (∏ i : Fin n, star (z i) ^ α i * z i ^ α i)) *
          (((Nat.factorial (n - 1) * ∏ i, Nat.factorial (α i) : ℕ) : ℂ) /
            (Nat.factorial (n - 1 + ∑ i, α i) : ℂ)) := by
      rw [Finset.sum_ite_eq, ite_eq_left_iff.mpr fun h ↦ absurd hα h]
    have hcongr_ite : (∑ β ∈ Finset.piAntidiag (Finset.univ : Finset (Fin n)) k,
        ((Nat.multinomial Finset.univ α : ℂ) * (Nat.multinomial Finset.univ β : ℂ) *
          (∏ i : Fin n, star (z i) ^ α i * z i ^ β i)) *
          (if α = β then
            ((Nat.factorial (n - 1) * ∏ i, Nat.factorial (α i) : ℕ) : ℂ) /
              (Nat.factorial (n - 1 + ∑ i, α i) : ℂ)
          else 0)) =
        ∑ β ∈ Finset.piAntidiag (Finset.univ : Finset (Fin n)) k,
          if α = β then
            ((Nat.multinomial Finset.univ α : ℂ) * (Nat.multinomial Finset.univ β : ℂ) *
              (∏ i : Fin n, star (z i) ^ α i * z i ^ β i)) *
              (((Nat.factorial (n - 1) * ∏ i, Nat.factorial (α i) : ℕ) : ℂ) /
                (Nat.factorial (n - 1 + ∑ i, α i) : ℂ))
          else 0 := by
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      split_ifs <;> simp
    rw [hcongr_ite, hcollapse, hsum_k, ← sq]
    congr 2
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← mul_pow]
    congr 1
    rw [Complex.star_def, mul_comm, RCLike.mul_conj]
    push_cast
    rfl
  rw [hdiag, Finset.mul_sum]
  have hnorm_cancel : (∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin n)) k,
      (sphereNormConst n k : ℂ) *
        ((Nat.multinomial Finset.univ α : ℂ) ^ 2 *
          (∏ i : Fin n, ((‖z i‖ ^ 2 : ℝ) : ℂ) ^ α i) *
          (((Nat.factorial (n - 1) * ∏ i, Nat.factorial (α i) : ℕ) : ℂ) /
            (Nat.factorial (n - 1 + k) : ℂ)))) =
      ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin n)) k,
        (Nat.multinomial Finset.univ α : ℂ) * (∏ i : Fin n, ((‖z i‖ ^ 2 : ℝ) : ℂ) ^ α i) := by
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    have hsum_k : ∑ i : Fin n, α i = k := (Finset.mem_piAntidiag.1 hα).1
    have hchoose : sphereNormConst n k * Nat.factorial k * Nat.factorial (n - 1) =
        Nat.factorial (n - 1 + k) := by
      rw [sphereNormConst_def, show n + k - 1 = (n - 1) + k by omega]
      have h := Nat.choose_mul_factorial_mul_factorial (n := (n - 1) + k) (k := k) (by omega)
      rwa [add_tsub_cancel_right] at h
    have hmult : (∏ i : Fin n, Nat.factorial (α i)) * Nat.multinomial Finset.univ α =
        Nat.factorial k := by
      simpa [hsum_k] using Nat.multinomial_spec (Finset.univ : Finset (Fin n)) α
    have hnat_id : sphereNormConst n k * Nat.multinomial Finset.univ α ^ 2 *
        (Nat.factorial (n - 1) * ∏ i : Fin n, Nat.factorial (α i)) =
        Nat.factorial (n - 1 + k) * Nat.multinomial Finset.univ α := by
      calc
        sphereNormConst n k * Nat.multinomial Finset.univ α ^ 2 *
            (Nat.factorial (n - 1) * ∏ i : Fin n, Nat.factorial (α i))
          = sphereNormConst n k *
              ((∏ i : Fin n, Nat.factorial (α i)) * Nat.multinomial Finset.univ α) *
              Nat.factorial (n - 1) * Nat.multinomial Finset.univ α := by ring
        _ = (sphereNormConst n k * Nat.factorial k * Nat.factorial (n - 1)) *
              Nat.multinomial Finset.univ α := by rw [hmult]
        _ = Nat.factorial (n - 1 + k) * Nat.multinomial Finset.univ α := by rw [hchoose]
    have hden_ne : (Nat.factorial (n - 1 + k) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hcast_id : (sphereNormConst n k : ℂ) * (Nat.multinomial Finset.univ α : ℂ) ^ 2 *
        ((Nat.factorial (n - 1) * ∏ i : Fin n, Nat.factorial (α i) : ℕ) : ℂ) =
        (Nat.factorial (n - 1 + k) : ℂ) * (Nat.multinomial Finset.univ α : ℂ) := by
      exact_mod_cast hnat_id
    calc
      (sphereNormConst n k : ℂ) *
          ((Nat.multinomial Finset.univ α : ℂ) ^ 2 *
            (∏ i : Fin n, ((‖z i‖ ^ 2 : ℝ) : ℂ) ^ α i) *
            (((Nat.factorial (n - 1) * ∏ i, Nat.factorial (α i) : ℕ) : ℂ) /
              (Nat.factorial (n - 1 + k) : ℂ)))
        = (((sphereNormConst n k : ℂ) * (Nat.multinomial Finset.univ α : ℂ) ^ 2 *
            ((Nat.factorial (n - 1) * ∏ i, Nat.factorial (α i) : ℕ) : ℂ)) /
            (Nat.factorial (n - 1 + k) : ℂ)) *
            (∏ i : Fin n, ((‖z i‖ ^ 2 : ℝ) : ℂ) ^ α i) := by ring
      _ = (((Nat.factorial (n - 1 + k) : ℂ) * (Nat.multinomial Finset.univ α : ℂ)) /
            (Nat.factorial (n - 1 + k) : ℂ)) *
            (∏ i : Fin n, ((‖z i‖ ^ 2 : ℝ) : ℂ) ^ α i) := by rw [hcast_id]
      _ = (Nat.multinomial Finset.univ α : ℂ) *
            (∏ i : Fin n, ((‖z i‖ ^ 2 : ℝ) : ℂ) ^ α i) := by
          rw [mul_div_cancel_left₀ _ hden_ne]
  rw [hnorm_cancel, ← Finset.sum_pow_eq_sum_piAntidiag, ← Complex.ofReal_sum,
    ← EuclideanSpace.norm_sq_eq, Complex.ofReal_pow, ← pow_mul]

/-- Right-slot variant of the complex sphere directional moment identity: for $n > 0$,
$k \in \mathbb{N}$, and `z : EuclideanSpace ℂ (Fin n)`,
$$c_{n,k} \int_{S^{2n-1}} \lvert \langle \xi, z \rangle \rvert^{2k} \, \mathrm{d}\sigma(\xi)
  = \lVert z \rVert^{2k}.$$ -/
theorem integral_complexSphere_abs_inner_right_pow_two_mul {n : ℕ} (hn : 0 < n) (k : ℕ)
    (z : EuclideanSpace ℂ (Fin n)) :
    (sphereNormConst n k : ℝ) *
        ∫ ξ, ‖⟪ξ.val, z⟫_ℂ‖ ^ (2 * k) ∂(complexSphereMeasure n) =
      ‖z‖ ^ (2 * k) := by
  simp_rw [norm_inner_symm]
  exact integral_complexSphere_abs_inner_pow_two_mul hn k z

private lemma inner_toLp_mulVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (z : EuclideanSpace ℂ (Fin n)) :
    ⟪z, WithLp.toLp 2 (A *ᵥ z)⟫_ℂ =
      ∑ p : Fin n × Fin n, A p.1 p.2 * (z p.2 * star (z p.1)) := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [RCLike.inner_apply]
  change (∑ j : Fin n, A i j * z j) * star (z i) = _
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Multinomial matrix-entry expansion of Rayleigh powers on the complex unit sphere: for $n > 0$,
`A : Matrix (Fin n) (Fin n) ℂ`, and $k \in \mathbb{N}$,
$\int_{S^{2n-1}} \langle \xi, A \xi \rangle^k \, \mathrm{d}\sigma(\xi)$ expands as a finite sum over
`α ∈ Finset.piAntidiag Finset.univ k` supported on row/column sum-balanced multi-indices
`∑ r, α (r, i) = ∑ c, α (i, c)`. -/
theorem integral_complexSphere_rayleigh_pow_eq_sum {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    ∫ ξ, ⟪ξ.val, WithLp.toLp 2 (A *ᵥ ξ.val)⟫_ℂ ^ k ∂(complexSphereMeasure n) =
      ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin n × Fin n)) k,
        if (fun i ↦ ∑ r : Fin n, α (r, i)) = (fun i ↦ ∑ c : Fin n, α (i, c)) then
          (Nat.multinomial Finset.univ α : ℂ) * (∏ p : Fin n × Fin n, A p.1 p.2 ^ α p) *
            (((Nat.factorial (n - 1) *
              ∏ i : Fin n, Nat.factorial (∑ r : Fin n, α (r, i)) : ℕ) : ℂ) /
              (Nat.factorial (n - 1 + k) : ℂ))
        else 0 := by
  have hexp : ∀ ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
      ⟪ξ.val, WithLp.toLp 2 (A *ᵥ ξ.val)⟫_ℂ ^ k =
        ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin n × Fin n)) k,
          ((Nat.multinomial Finset.univ α : ℂ) * (∏ p : Fin n × Fin n, A p.1 p.2 ^ α p)) *
            (∏ i : Fin n,
              ξ.val i ^ (∑ r : Fin n, α (r, i)) *
                star (ξ.val i ^ (∑ c : Fin n, α (i, c)))) := by
    intro ξ
    rw [inner_toLp_mulVec, Finset.sum_pow_eq_sum_piAntidiag]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    simp_rw [mul_pow, Finset.prod_mul_distrib]
    have hprod_z : (∏ p : Fin n × Fin n, ξ.val p.2 ^ α p) =
        ∏ i : Fin n, ξ.val i ^ (∑ r : Fin n, α (r, i)) := by
      rw [Fintype.prod_prod_type, Finset.prod_comm]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      dsimp only
      rw [Finset.prod_pow_eq_pow_sum]
    have hprod_star : (∏ p : Fin n × Fin n, star (ξ.val p.1) ^ α p) =
        ∏ i : Fin n, star (ξ.val i ^ (∑ c : Fin n, α (i, c))) := by
      rw [Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      dsimp only
      rw [Finset.prod_pow_eq_pow_sum, star_pow]
    rw [hprod_z, hprod_star, ← Finset.prod_mul_distrib, mul_assoc]
  simp_rw [hexp]
  have hint_term (α : Fin n × Fin n → ℕ) :
      Integrable (fun ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
        ((Nat.multinomial Finset.univ α : ℂ) * (∏ p : Fin n × Fin n, A p.1 p.2 ^ α p)) *
          (∏ i : Fin n,
            ξ.val i ^ (∑ r : Fin n, α (r, i)) *
              star (ξ.val i ^ (∑ c : Fin n, α (i, c))))) (complexSphereMeasure n) :=
    integrable_complexSphereMeasure_of_continuous (by fun_prop)
  rw [integral_finsetSum _ fun α _ ↦ hint_term α]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  rw [integral_const_mul, integral_complexSphere_prod_pow_mul_conj_pow hn]
  have hsum_col : (∑ i : Fin n, ∑ r : Fin n, α (r, i)) = k := by
    rw [Finset.sum_comm, ← Fintype.sum_prod_type]
    exact (Finset.mem_piAntidiag.1 hα).1
  rw [hsum_col]
  split_ifs <;> simp

end MonomialAndRayleighMoments

/-! ### Concrete `Fin 2` witnesses -/

section Witnesses

/-- Concrete `Fin 2` orthogonality witness for distinct complex monomials on $S^3 \subset
\mathbb{C}^2$:
$$\int_{S^3} \xi_0^2 \xi_1 \overline{\xi_0 \xi_1^2} \, \mathrm{d}\sigma(\xi) = 0.$$ -/
theorem integral_complexSphere_fin_two_monomial_orthogonal :
    ∫ ξ, (ξ.val 0 ^ 2 * ξ.val 1 * star (ξ.val 0 * ξ.val 1 ^ 2))
        ∂(complexSphereMeasure 2) = 0 := by
  have heq : (fun ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 ↦
      ξ.val 0 ^ 2 * ξ.val 1 * star (ξ.val 0 * ξ.val 1 ^ 2)) =
      fun ξ ↦ ∏ i : Fin 2, ξ.val i ^ (![2, 1] i) * star (ξ.val i ^ (![1, 2] i)) := by
    ext ξ
    rw [Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, pow_one, star_mul]
    ring
  rw [heq, integral_complexSphere_prod_pow_mul_conj_pow two_pos ![2, 1] ![1, 2],
    ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide))]

private def finTwoBal00 : Fin 2 × Fin 2 → ℕ := fun p ↦ if p = (0, 0) then 2 else 0

private def finTwoBal11 : Fin 2 × Fin 2 → ℕ := fun p ↦ if p = (1, 1) then 2 else 0

private def finTwoBalDiag : Fin 2 × Fin 2 → ℕ :=
  fun p ↦ if p = (0, 0) ∨ p = (1, 1) then 1 else 0

private def finTwoBalOff : Fin 2 × Fin 2 → ℕ :=
  fun p ↦ if p = (0, 1) ∨ p = (1, 0) then 1 else 0

private lemma finTwo_balanced_filter_eq :
    (Finset.piAntidiag (Finset.univ : Finset (Fin 2 × Fin 2)) 2).filter
      (fun α ↦ (fun i ↦ ∑ r : Fin 2, α (r, i)) = (fun i ↦ ∑ c : Fin 2, α (i, c))) =
      {finTwoBal00, finTwoBal11, finTwoBalDiag, finTwoBalOff} := by
  ext α
  simp only [Finset.mem_filter, Finset.mem_piAntidiag, Finset.mem_univ, implies_true, and_true,
    Finset.mem_insert, Finset.mem_singleton]
  rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, funext_iff,
    Fin.forall_fin_two]
  simp only [Fin.sum_univ_two]
  constructor
  · rintro ⟨hsum, h0, _⟩
    have hcases :
        (α (0, 0) = 2 ∧ α (0, 1) = 0 ∧ α (1, 0) = 0 ∧ α (1, 1) = 0) ∨
        (α (0, 0) = 0 ∧ α (0, 1) = 0 ∧ α (1, 0) = 0 ∧ α (1, 1) = 2) ∨
        (α (0, 0) = 1 ∧ α (0, 1) = 0 ∧ α (1, 0) = 0 ∧ α (1, 1) = 1) ∨
        (α (0, 0) = 0 ∧ α (0, 1) = 1 ∧ α (1, 0) = 1 ∧ α (1, 1) = 0) := by omega
    rcases hcases with ⟨h00, h01, h10', h11⟩ | ⟨h00, h01, h10', h11⟩ |
      ⟨h00, h01, h10', h11⟩ | ⟨h00, h01, h10', h11⟩
    · left
      ext ⟨i, j⟩
      fin_cases i <;> fin_cases j <;> simp [finTwoBal00, h00, h01, h10', h11]
    · right; left
      ext ⟨i, j⟩
      fin_cases i <;> fin_cases j <;> simp [finTwoBal11, h00, h01, h10', h11]
    · right; right; left
      ext ⟨i, j⟩
      fin_cases i <;> fin_cases j <;> simp [finTwoBalDiag, h00, h01, h10', h11]
    · right; right; right
      ext ⟨i, j⟩
      fin_cases i <;> fin_cases j <;> simp [finTwoBalOff, h00, h01, h10', h11]
  · rintro (rfl | rfl | rfl | rfl) <;> decide

/-- Closed-form second Rayleigh moment on $S^3 \subset \mathbb{C}^2$: for any
`A : Matrix (Fin 2) (Fin 2) ℂ`,
$$\int_{S^3} \langle \xi, A \xi \rangle^2 \, \mathrm{d}\sigma(\xi)
  = \frac{A_{00}^2 + A_{11}^2 + A_{00} A_{11} + A_{01} A_{10}}{3}.$$ -/
theorem integral_complexSphere_fin_two_rayleigh_sq (A : Matrix (Fin 2) (Fin 2) ℂ) :
    ∫ ξ, ⟪ξ.val, WithLp.toLp 2 (A *ᵥ ξ.val)⟫_ℂ ^ 2 ∂(complexSphereMeasure 2) =
      (A 0 0 ^ 2 + A 1 1 ^ 2 + A 0 0 * A 1 1 + A 0 1 * A 1 0) / 3 := by
  rw [integral_complexSphere_rayleigh_pow_eq_sum two_pos A 2, ← Finset.sum_filter,
    finTwo_balanced_filter_eq]
  have hne1 : finTwoBal00 ∉ ({finTwoBal11, finTwoBalDiag, finTwoBalOff} :
      Finset (Fin 2 × Fin 2 → ℕ)) := by decide
  have hne2 : finTwoBal11 ∉ ({finTwoBalDiag, finTwoBalOff} :
      Finset (Fin 2 × Fin 2 → ℕ)) := by decide
  have hne3 : finTwoBalDiag ∉ ({finTwoBalOff} : Finset (Fin 2 × Fin 2 → ℕ)) := by decide
  rw [Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_insert hne3,
    Finset.sum_singleton]
  have hm1 : Nat.multinomial Finset.univ finTwoBal00 = 1 := by decide
  have hm2 : Nat.multinomial Finset.univ finTwoBal11 = 1 := by decide
  have hm3 : Nat.multinomial Finset.univ finTwoBalDiag = 2 := by decide
  have hm4 : Nat.multinomial Finset.univ finTwoBalOff = 2 := by decide
  have hf1 : (∏ i : Fin 2, Nat.factorial (∑ r : Fin 2, finTwoBal00 (r, i))) = 2 := by decide
  have hf2 : (∏ i : Fin 2, Nat.factorial (∑ r : Fin 2, finTwoBal11 (r, i))) = 2 := by decide
  have hf3 : (∏ i : Fin 2, Nat.factorial (∑ r : Fin 2, finTwoBalDiag (r, i))) = 1 := by decide
  have hf4 : (∏ i : Fin 2, Nat.factorial (∑ r : Fin 2, finTwoBalOff (r, i))) = 1 := by decide
  rw [hm1, hm2, hm3, hm4, hf1, hf2, hf3, hf4]
  simp only [Fintype.prod_prod_type, Fin.prod_univ_two, finTwoBal00, finTwoBal11, finTwoBalDiag,
    finTwoBalOff]
  norm_num
  ring

end Witnesses

end MeasureTheory

end
