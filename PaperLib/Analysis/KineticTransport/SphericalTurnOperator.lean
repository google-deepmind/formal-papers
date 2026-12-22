/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Geometry.Sphere.LinearIsometry

import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Columns
import TauCeti.Analysis.InnerProductSpace.L2.Product
import TauCeti.Analysis.InnerProductSpace.Spectrum
import TauCeti.Probability.Distributions.Uniform.Sphere.Moments

/-!
# Spherical Surface Measure, Isotropic Moments, and Chordal Turn-Angle Operators

Surface measure, reflection symmetry, isotropic moments, compact self-adjoint chordal turn-angle
integral operators, spectral gap, and unique orthogonal `P₁` hydrodynamic decompositions on
`S^{n-1} = Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1`.

## Main declarations

- Surface measure & moments: `UnitSphere`, `sphereMeasure`, `sphereArea`, `sphereArea_eq`,
  `sphereReflection`, `sphereReflectionMap`, `integral_sphere_inner_eq_zero`,
  `integral_sphere_inner_sq`, `integral_sphere_inner_mul_inner`.
- Chordal turn-angle operator & spectral gap: `turnAngleFun`, `turnAngleOp`,
  `isSymmetric_turnAngleOp`, `isCompactOperator_turnAngleOp`,
  `exists_hilbertBasis_eigenvectors_turnAngleOp`, `firstTurnEigenvalue`, `turnAngleFun_const`,
  `turnAngleFun_inner`, `firstTurnEigenvalue_lt_one`, `firstTurnEigenvalue_eq_one_dim_one_witness`.
- Hydrodynamic `P₁` decomposition: `sphereZerothMoment`, `sphereFirstMoment`, `hydrodynamicProj`,
  `hydrodynamicRemainder`, `hydrodynamicDecomp_unique`, `integral_sub_turnAngleFun_smul_eq`.

## References

* Olivier Pironneau, Pierre-Henri Tournier, *Simulation of the 3D Radiative Transfer with
  Anisotropic Scattering for Convective Trails*, arXiv:2306.05833 (2023) (source licensed under
  CC BY 4.0).
-/

public section
noncomputable section
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal InnerProductSpace
namespace KineticTransport

/-! ### 1. Unit-sphere surface measure and exact area formula -/

/-- The unit sphere `S^{n-1} ⊆ ℝⁿ`. -/
abbrev UnitSphere (n : ℕ) := Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1

/-- Surface measure on `S^{n-1} ⊆ ℝⁿ` induced from ambient Lebesgue measure (`Measure.toSphere`). -/
def sphereMeasure (n : ℕ) : Measure (UnitSphere n) :=
  (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere

/-- Unfolding lemma for `sphereMeasure`. -/
theorem sphereMeasure_def (n : ℕ) :
    sphereMeasure n = (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  rw [sphereMeasure]

/-- `sphereMeasure n` is a finite measure on `S^{n-1}`. -/
instance instIsFiniteMeasureSphereMeasure (n : ℕ) : IsFiniteMeasure (sphereMeasure n) := by
  rw [sphereMeasure_def]; infer_instance

/-- `sphereMeasure n` assigns positive measure to every nonempty open subset of `S^{n-1}`. -/
instance instIsOpenPosMeasureSphereMeasure (n : ℕ) : (sphereMeasure n).IsOpenPosMeasure := by
  rw [sphereMeasure_def]; infer_instance

private theorem integrable_of_continuous_sphere {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    {f : UnitSphere n → E} (hf : Continuous f) : Integrable f (sphereMeasure n) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem continuous_chordalKernel {n : ℕ} {ℓ : ℝ → ℝ} (hℓ : Continuous ℓ) :
    Continuous fun p : UnitSphere n × UnitSphere n ↦ ℓ ‖p.1.val - p.2.val‖ :=
  hℓ.comp ((continuous_subtypeVal.comp continuous_fst).sub
    (continuous_subtypeVal.comp continuous_snd)).norm

/-- Total surface area `|S^{n-1}|` of the unit sphere in `ℝⁿ`. -/
def sphereArea (n : ℕ) : ℝ := (sphereMeasure n).real Set.univ

/-- Unfolding lemma for `sphereArea`. -/
theorem sphereArea_def (n : ℕ) : sphereArea n = (sphereMeasure n).real Set.univ := by
  rw [sphereArea]

/-- Exact surface area formula `|S^{n-1}| = 2 π^{n/2} / Γ(n/2)` for all `1 ≤ n`. -/
theorem sphereArea_eq {n : ℕ} (hn : 1 ≤ n) :
    sphereArea n = 2 * Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2) := by
  have : 0 < Real.Gamma ((n : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  rw [sphereArea_def, sphereMeasure_def, Measure.real, TauCeti.toSphere_volume_apply_univ,
    finrank_euclideanSpace_fin, ENNReal.toReal_ofReal (by positivity)]

/-- The unit sphere in `ℝⁿ` has strictly positive surface area for all `1 ≤ n`. -/
theorem sphereArea_pos {n : ℕ} (hn : 1 ≤ n) : 0 < sphereArea n := by
  rw [sphereArea_eq hn]
  have : 0 < Real.Gamma ((n : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity); positivity

/-- The unit 0-sphere `S⁰ = {-1, 1} ⊆ ℝ¹` has surface area `2`. -/
@[simp] theorem sphereArea_one : sphereArea 1 = 2 := by
  rw [sphereArea_eq (by omega)]
  have : √Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  norm_num [Real.Gamma_one_half_eq, ← Real.sqrt_eq_rpow]; field_simp

/-- The unit circle `S¹ ⊆ ℝ²` has surface area `2π`. -/
@[simp] theorem sphereArea_two : sphereArea 2 = 2 * Real.pi := by
  rw [sphereArea_eq (by omega)]; norm_num [Real.Gamma_one]

/-- The unit 2-sphere `S² ⊆ ℝ³` has surface area `4π`. -/
@[simp] theorem sphereArea_three : sphereArea 3 = 4 * Real.pi := by
  rw [sphereArea_eq (by omega)]
  have h32 : ((3 : ℕ) : ℝ) / 2 = 1 / 2 + 1 := by norm_num
  have hpi : Real.pi ^ (((3 : ℕ) : ℝ) / 2) = Real.pi * √Real.pi := by
    rw [h32, Real.rpow_add Real.pi_pos, Real.rpow_one, ← Real.sqrt_eq_rpow, mul_comm]
  have : √Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  rw [hpi, h32, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]; field_simp; ring

private theorem sphereArea_add_two {n : ℕ} (hn : 1 ≤ n) :
    sphereArea (n + 2) = (2 * Real.pi / (n : ℝ)) * sphereArea n := by
  rw [sphereArea_eq (by omega), sphereArea_eq hn]
  have hpos : (0 : ℝ) < (n : ℝ) / 2 := by positivity
  have hcast : ((n + 2 : ℕ) : ℝ) / 2 = (n : ℝ) / 2 + 1 := by push_cast; ring
  have : Real.Gamma ((n : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hpos).ne'
  have : (n : ℝ) ≠ 0 := by positivity
  rw [hcast, Real.rpow_add Real.pi_pos, Real.rpow_one, Real.Gamma_add_one hpos.ne']; field_simp

/-- For every dimension `1 ≤ n`, `|S^{n-1}| ≠ 1` (`> 1` for `1 ≤ n ≤ 18` and `< 1` for `n ≥ 19`). -/
theorem sphereArea_ne_one {n : ℕ} (hn : 1 ≤ n) : sphereArea n ≠ 1 := by
  have hpi_lo : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_hi : Real.pi < 3.15 := Real.pi_lt_d2
  have heven : ∀ k, sphereArea (2 * (k + 1)) = 2 * Real.pi ^ (k + 1) / (k.factorial : ℝ) := by
    intro k; induction k with
    | zero => simp
    | succ m ih =>
      rw [show 2 * (m + 1 + 1) = 2 * (m + 1) + 2 by omega, sphereArea_add_two (by omega), ih,
        Nat.factorial_succ]; push_cast
      have : (m : ℝ) + 1 ≠ 0 := by positivity
      have : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      field_simp; ring
  have hodd : ∀ k, sphereArea (2 * k + 1) =
      2 * (2 * Real.pi) ^ k / ∏ i ∈ Finset.range k, (2 * (i : ℝ) + 1) := by
    intro k; induction k with
    | zero => simp
    | succ m ih =>
      rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, sphereArea_add_two (by omega), ih,
        Finset.prod_range_succ, pow_succ]; push_cast
      have : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
      have : (∏ i ∈ Finset.range m, (2 * (i : ℝ) + 1)) ≠ 0 :=
        (Finset.prod_pos fun _ _ ↦ by positivity).ne'
      field_simp
  by_cases h19 : 19 ≤ n
  · refine ne_of_lt ?_
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases eq_or_lt_of_le h19 with rfl | hn20
      · rw [show (19 : ℕ) = 2 * 9 + 1 from rfl, hodd 9,
          div_lt_one (Finset.prod_pos fun _ _ ↦ by positivity)]
        exact (show 2 * (2 * Real.pi) ^ 9 ≤ 2 * (2 * (3.15 : ℝ)) ^ 9 by gcongr).trans_lt
          (by norm_num [Finset.prod_range_succ])
      rcases eq_or_lt_of_le (show 20 ≤ n by omega) with rfl | hn21
      · rw [show (20 : ℕ) = 2 * (9 + 1) from rfl, heven 9, div_lt_one (by positivity)]
        exact (show 2 * Real.pi ^ (9 + 1) ≤ 2 * (3.15 : ℝ) ^ (9 + 1) by gcongr).trans_lt
          (by norm_num [Nat.factorial])
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      rw [sphereArea_add_two (by omega)]
      have hm19 : (19 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 19 ≤ m by omega)
      have hratio : 2 * Real.pi / (m : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      nlinarith [ih m (by omega) (by omega) (by omega), sphereArea_pos (by omega : 1 ≤ m)]
  · refine ne_of_gt ?_
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [← two_mul]; obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      rw [heven m, one_lt_div (by positivity)]
      refine lt_of_lt_of_le ?_ (show 2 * (3.14 : ℝ) ^ (m + 1) ≤ 2 * Real.pi ^ (m + 1) by gcongr)
      have hm : m ≤ 8 := by omega
      interval_cases m <;> norm_num [Nat.factorial]
    · rw [hodd k, one_lt_div (Finset.prod_pos fun _ _ ↦ by positivity)]
      refine lt_of_lt_of_le ?_ (show 2 * (2 * (3.14 : ℝ)) ^ k ≤ 2 * (2 * Real.pi) ^ k by gcongr)
      have hk : k ≤ 8 := by omega
      interval_cases k <;> norm_num [Finset.prod_range_succ]

/-- Every linear isometry equivalence of `ℝⁿ` preserves `sphereMeasure n` on `S^{n-1}`. -/
theorem measurePreserving_unitSphereEquiv {n : ℕ}
    (e : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    MeasurePreserving e.unitSphereEquiv (sphereMeasure n) (sphereMeasure n) := by
  refine ⟨e.isometry_unitSphereEquiv.continuous.measurable, ?_⟩
  have hfun : (e.unitSphereEquiv : UnitSphere n → UnitSphere n) =
      Subtype.map e (fun x hx ↦ by simpa using hx) := funext fun _ ↦ Subtype.ext (by simp)
  rw [sphereMeasure_def, hfun, e.map_toSphere, e.measurePreserving.map_eq]

private theorem integral_comp_unitSphereEquiv {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (e : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (f : UnitSphere n → E) :
    ∫ v, f (e.unitSphereEquiv v) ∂sphereMeasure n = ∫ v, f v ∂sphereMeasure n := by
  let me : UnitSphere n ≃ᵐ UnitSphere n := e.unitSphereIsometryEquiv.toHomeomorph.toMeasurableEquiv
  have hcoe : (me : UnitSphere n → UnitSphere n) = e.unitSphereEquiv :=
    funext fun _ ↦ Subtype.ext (by simp [me])
  simpa only [hcoe] using (hcoe ▸ measurePreserving_unitSphereEquiv e :
    MeasurePreserving me (sphereMeasure n) (sphereMeasure n)).integral_comp' f

/-! ### 2. Hyperplane reflection on the unit sphere -/

/-- Hyperplane reflection of a unit vector `v` across `νᗮ`: `v ↦ v - 2 ⟪ν, v⟫ ν`. -/
def sphereReflection {n : ℕ} (ν : EuclideanSpace ℝ (Fin n)) (v : UnitSphere n) :
    EuclideanSpace ℝ (Fin n) := v.val - (2 * ⟪ν, v.val⟫_ℝ) • ν

/-- Unfolding lemma for `sphereReflection`. -/
theorem sphereReflection_def {n : ℕ} (ν : EuclideanSpace ℝ (Fin n)) (v : UnitSphere n) :
    sphereReflection ν v = v.val - (2 * ⟪ν, v.val⟫_ℝ) • ν := by rw [sphereReflection]

/-- For a unit normal `ν`, `sphereReflection ν` agrees with `(Submodule.span ℝ {ν})ᗮ.reflection`. -/
theorem sphereReflection_eq_reflection {n : ℕ} {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1)
    (v : UnitSphere n) : sphereReflection ν v = (Submodule.span ℝ {ν})ᗮ.reflection v.val := by
  rw [sphereReflection_def]; exact (TauCeti.reflection_orthogonal_singleton_apply hν v.val).symm

/-- For a unit normal `ν`, `sphereReflection ν v` lies on the unit sphere. -/
theorem norm_sphereReflection {n : ℕ} {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1)
    (v : UnitSphere n) : ‖sphereReflection ν v‖ = 1 := by
  rw [sphereReflection_eq_reflection hν v, LinearIsometryEquiv.norm_map,
    mem_sphere_zero_iff_norm.mp v.property]

/-- Bundled unit-sphere equivalence induced by reflection across `νᗮ` for unit `ν`. -/
def sphereReflectionMap {n : ℕ} {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1) :
    UnitSphere n ≃ UnitSphere n where
  toFun v := ⟨sphereReflection ν v, mem_sphere_zero_iff_norm.mpr (norm_sphereReflection hν v)⟩
  invFun v := ⟨sphereReflection ν v, mem_sphere_zero_iff_norm.mpr (norm_sphereReflection hν v)⟩
  left_inv v := Subtype.ext (by simp [sphereReflection_eq_reflection hν])
  right_inv v := Subtype.ext (by simp [sphereReflection_eq_reflection hν])

/-- Unfolding lemma relating `sphereReflectionMap` to `(Submodule.span ℝ {ν})ᗮ.reflection`. -/
theorem sphereReflectionMap_def {n : ℕ} {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1) :
    sphereReflectionMap hν = ((Submodule.span ℝ {ν})ᗮ.reflection).unitSphereEquiv := by
  ext v; simp [sphereReflectionMap, sphereReflection_eq_reflection hν]

/-- Coercing `sphereReflectionMap hν v` to `ℝⁿ` yields `sphereReflection ν v`. -/
@[simp, grind =] theorem coe_sphereReflectionMap_apply {n : ℕ} {ν : EuclideanSpace ℝ (Fin n)}
    (hν : ‖ν‖ = 1) (v : UnitSphere n) :
    (sphereReflectionMap hν v : EuclideanSpace ℝ (Fin n)) = sphereReflection ν v := by
  simp [sphereReflectionMap]

/-- `sphereReflectionMap` is self-inverse. -/
@[simp, grind =] theorem sphereReflectionMap_symm {n : ℕ} {ν : EuclideanSpace ℝ (Fin n)}
    (hν : ‖ν‖ = 1) : (sphereReflectionMap hν).symm = sphereReflectionMap hν := by
  ext v; simp [sphereReflectionMap]

/-- Hyperplane reflection on the unit sphere is an involution. -/
theorem sphereReflection_involutive {n : ℕ} {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1) :
    Function.Involutive (sphereReflectionMap hν) := (sphereReflectionMap hν).left_inv

/-- Reflecting across `νᗮ` negates the inner product with the unit normal `ν`. -/
theorem inner_sphereReflection_self {n : ℕ} {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1)
    (v : UnitSphere n) : ⟪sphereReflection ν v, ν⟫_ℝ = -⟪v.val, ν⟫_ℝ := by
  rw [sphereReflection_eq_reflection hν v, real_inner_comm ν,
    TauCeti.inner_reflection_orthogonal_singleton, real_inner_comm v.val]

/-- Hyperplane reflection preserves the spherical surface measure `sphereMeasure n`. -/
theorem measurePreserving_sphereReflection {n : ℕ} {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1) :
    MeasurePreserving (sphereReflectionMap hν) (sphereMeasure n) (sphereMeasure n) := by
  rw [sphereReflectionMap_def hν]
  exact measurePreserving_unitSphereEquiv (Submodule.span ℝ {ν})ᗮ.reflection

/-! ### 3. Isotropic spherical moment identities -/

/-- The spherical surface integral of every linear functional `v ↦ ⟪v, w⟫` vanishes. -/
theorem integral_sphere_inner_eq_zero {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) :
    ∫ v, ⟪v.val, w⟫_ℝ ∂sphereMeasure n = 0 := by
  have h := integral_comp_unitSphereEquiv
    (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin n))) (fun v ↦ ⟪v.val, w⟫_ℝ)
  simp only [LinearIsometryEquiv.coe_unitSphereEquiv_apply, LinearIsometryEquiv.coe_neg,
    inner_neg_left, integral_neg] at h
  linarith

/-- The spherical surface integral of every coordinate function `v ↦ vⱼ` vanishes. -/
theorem integral_sphere_coord_eq_zero {n : ℕ} (j : Fin n) :
    ∫ v, v.val.ofLp j ∂sphereMeasure n = 0 := by
  simpa [EuclideanSpace.inner_single_right] using
    integral_sphere_inner_eq_zero (EuclideanSpace.single j (1 : ℝ))

/-- Isotropic second moment (`1 ≤ n`): `∫ ⟪v, u⟫ ⟪v, w⟫ dσ = (|S^{n-1}| / n) ⟪u, w⟫`. -/
theorem integral_sphere_inner_mul_inner {n : ℕ} (hn : 1 ≤ n) (u w : EuclideanSpace ℝ (Fin n)) :
    ∫ v, ⟪v.val, u⟫_ℝ * ⟪v.val, w⟫_ℝ ∂sphereMeasure n = (sphereArea n / (n : ℝ)) * ⟪u, w⟫_ℝ := by
  have h := TauCeti.Probability.integral_inner_mul_inner_uniformSphereMeasure u w
  rw [TauCeti.Probability.uniformSphereMeasure_def, integral_smul_measure, ENNReal.toReal_inv,
    smul_eq_mul, finrank_euclideanSpace_fin, ← sphereMeasure_def, ← Measure.real,
    ← sphereArea_def] at h
  have hcomm : ∫ v, ⟪v.val, u⟫_ℝ * ⟪v.val, w⟫_ℝ ∂sphereMeasure n =
      ∫ v, ⟪u, v.val⟫_ℝ * ⟪w, v.val⟫_ℝ ∂sphereMeasure n :=
    integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only; rw [real_inner_comm u, real_inner_comm w])
  rw [hcomm, (inv_mul_eq_iff_eq_mul₀ (sphereArea_pos hn).ne').mp h]; ring

/-- Coordinate second moment (`1 ≤ n`): `∫ vᵢ vⱼ dσ = δᵢⱼ |S^{n-1}| / n`. -/
theorem integral_sphere_coord_mul_coord {n : ℕ} (hn : 1 ≤ n) (i j : Fin n) :
    ∫ v, v.val.ofLp i * v.val.ofLp j ∂sphereMeasure n =
      if i = j then sphereArea n / (n : ℝ) else 0 := by
  have hinner : ⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)⟫_ℝ =
      if i = j then 1 else 0 := by simp [EuclideanSpace.inner_single_left, PiLp.single_apply]
  simpa [EuclideanSpace.inner_single_right, hinner, mul_ite] using integral_sphere_inner_mul_inner
    hn (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))

/-- Quadratic spherical moment (`1 ≤ n`): `∫ ⟪v, ν⟫² dσ = (|S^{n-1}| / n) ‖ν‖²`. -/
theorem integral_sphere_inner_sq {n : ℕ} (hn : 1 ≤ n) (ν : EuclideanSpace ℝ (Fin n)) :
    ∫ v, ⟪v.val, ν⟫_ℝ ^ 2 ∂sphereMeasure n = (sphereArea n / (n : ℝ)) * ‖ν‖ ^ 2 := by
  have h := integral_sphere_inner_mul_inner hn ν ν
  rw [real_inner_self_eq_norm_sq] at h; simpa only [sq] using h

/-! ### 4. Continuous chordal turn-angle integral operator on `S^{n-1}` -/

/-- Pointwise chordal turn-angle operator: `(T_ℓ φ)(η) = ∫ ℓ(‖η - v‖) φ(v) dσ(v)`. -/
def turnAngleFun {n : ℕ} (ℓ : ℝ → ℝ) (φ : UnitSphere n → ℝ) (η : UnitSphere n) : ℝ :=
  ∫ v, ℓ ‖η.val - v.val‖ * φ v ∂sphereMeasure n

/-- Function-level unfolding lemma for `turnAngleFun`. -/
theorem turnAngleFun_def {n : ℕ} (ℓ : ℝ → ℝ) (φ : UnitSphere n → ℝ) :
    turnAngleFun ℓ φ = fun η ↦ ∫ v, ℓ ‖η.val - v.val‖ * φ v ∂sphereMeasure n :=
  funext fun _ ↦ by rw [turnAngleFun]

/-- Pointwise evaluation lemma for `turnAngleFun`. -/
theorem turnAngleFun_apply {n : ℕ} (ℓ : ℝ → ℝ) (φ : UnitSphere n → ℝ) (η : UnitSphere n) :
    turnAngleFun ℓ φ η = ∫ v, ℓ ‖η.val - v.val‖ * φ v ∂sphereMeasure n := by rw [turnAngleFun]

@[simp] theorem turnAngleFun_zero {n : ℕ} (ℓ : ℝ → ℝ) (η : UnitSphere n) :
    turnAngleFun ℓ (fun _ ↦ 0) η = 0 := by simp [turnAngleFun_apply]

@[simp] theorem turnAngleFun_smul {n : ℕ} (ℓ : ℝ → ℝ) (c : ℝ) (φ : UnitSphere n → ℝ)
    (η : UnitSphere n) : turnAngleFun ℓ (fun v ↦ c * φ v) η = c * turnAngleFun ℓ φ η := by
  simp_rw [turnAngleFun_apply, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)

@[simp] theorem turnAngleFun_neg {n : ℕ} (ℓ : ℝ → ℝ) (φ : UnitSphere n → ℝ) (η : UnitSphere n) :
    turnAngleFun ℓ (fun v ↦ -φ v) η = -turnAngleFun ℓ φ η := by
  simp_rw [turnAngleFun_apply, mul_neg, integral_neg]

private theorem exists_bound_chordalKernel {n : ℕ} {ℓ : ℝ → ℝ} (hℓ : Continuous ℓ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ η v : UnitSphere n, ‖ℓ ‖η.val - v.val‖‖ ≤ M := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_chordalKernel (n := n) hℓ).continuousOn
  exact ⟨max C 0, le_max_right _ _, fun η v ↦ (hC (η, v) (mem_univ _)).trans (le_max_left _ _)⟩

private theorem integrable_chordal_mul {n : ℕ} {ℓ : ℝ → ℝ} (hℓ : Continuous ℓ)
    {φ : UnitSphere n → ℝ} (hφ : Integrable φ (sphereMeasure n)) (η : UnitSphere n) :
    Integrable (fun v ↦ ℓ ‖η.val - v.val‖ * φ v) (sphereMeasure n) := by
  obtain ⟨M, _, hM⟩ := exists_bound_chordalKernel (n := n) hℓ
  exact (hφ.norm.const_mul M).mono'
    ((hℓ.comp (continuous_const.sub continuous_subtypeVal).norm).aestronglyMeasurable.mul
      hφ.aestronglyMeasurable)
    (ae_of_all _ fun v ↦ by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hM η v) (norm_nonneg _))

/-- Additivity of `turnAngleFun` for integrable inputs and continuous kernels. -/
theorem turnAngleFun_add {n : ℕ} {ℓ : ℝ → ℝ} (hℓ : Continuous ℓ)
    {φ ψ : UnitSphere n → ℝ} (hφ : Integrable φ (sphereMeasure n))
    (hψ : Integrable ψ (sphereMeasure n)) (η : UnitSphere n) :
    turnAngleFun ℓ (fun v ↦ φ v + ψ v) η = turnAngleFun ℓ φ η + turnAngleFun ℓ ψ η := by
  simp_rw [turnAngleFun_apply, mul_add]
  exact integral_add (integrable_chordal_mul hℓ hφ η) (integrable_chordal_mul hℓ hψ η)

/-- Subtractivity of `turnAngleFun` for integrable inputs and continuous kernels. -/
theorem turnAngleFun_sub {n : ℕ} {ℓ : ℝ → ℝ} (hℓ : Continuous ℓ)
    {φ ψ : UnitSphere n → ℝ} (hφ : Integrable φ (sphereMeasure n))
    (hψ : Integrable ψ (sphereMeasure n)) (η : UnitSphere n) :
    turnAngleFun ℓ (fun v ↦ φ v - ψ v) η = turnAngleFun ℓ φ η - turnAngleFun ℓ ψ η := by
  simp_rw [turnAngleFun_apply, mul_sub]
  exact integral_sub (integrable_chordal_mul hℓ hφ η) (integrable_chordal_mul hℓ hψ η)

/-- Almost-everywhere congruence of `turnAngleFun`. -/
theorem turnAngleFun_congr_ae {n : ℕ} (ℓ : ℝ → ℝ) {φ ψ : UnitSphere n → ℝ}
    (h : φ =ᵐ[sphereMeasure n] ψ) (η : UnitSphere n) :
    turnAngleFun ℓ φ η = turnAngleFun ℓ ψ η := by
  rw [turnAngleFun_apply, turnAngleFun_apply]
  exact integral_congr_ae (h.mono fun _ hv ↦ by simp only [hv])

/-- For continuous `ℓ` and integrable `φ`, `turnAngleFun ℓ φ` is continuous on `S^{n-1}`. -/
theorem continuous_turnAngleFun {n : ℕ} {ℓ : ℝ → ℝ} (hℓ : Continuous ℓ)
    {φ : UnitSphere n → ℝ} (hφ : Integrable φ (sphereMeasure n)) :
    Continuous (turnAngleFun ℓ φ) := by
  obtain ⟨M, _, hM⟩ := exists_bound_chordalKernel (n := n) hℓ
  rw [turnAngleFun_def]
  exact continuous_of_dominated (bound := fun v ↦ M * ‖φ v‖)
    (fun η ↦ (integrable_chordal_mul hℓ hφ η).aestronglyMeasurable)
    (fun η ↦ ae_of_all _ fun v ↦ by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hM η v) (norm_nonneg _))
    (hφ.norm.const_mul M)
    (ae_of_all _ fun _ ↦
      (hℓ.comp (continuous_subtypeVal.sub continuous_const).norm).mul continuous_const)

private theorem memLp_turnAngleFun {n : ℕ} {ℓ : ℝ → ℝ} (hℓ : Continuous ℓ)
    (φ : Lp ℝ 2 (sphereMeasure n)) : MemLp (turnAngleFun ℓ φ) 2 (sphereMeasure n) :=
  (continuous_turnAngleFun hℓ ((Lp.memLp φ).integrable one_le_two)).memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private theorem norm_toLp_turnAngleFun_le {n : ℕ} {ℓ : ℝ → ℝ} (hℓ : Continuous ℓ)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ η v : UnitSphere n, ‖ℓ ‖η.val - v.val‖‖ ≤ M)
    (φ : Lp ℝ 2 (sphereMeasure n)) :
    ‖(memLp_turnAngleFun hℓ φ).toLp (turnAngleFun ℓ φ)‖ ≤ M * sphereArea n * ‖φ‖ := by
  have harea : 0 ≤ sphereArea n := by rw [sphereArea_def]; exact ENNReal.toReal_nonneg
  have hcs : ∫ v, ‖φ v‖ ∂sphereMeasure n ≤ √(sphereArea n) * ‖φ‖ := by
    have hh := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
      (ae_of_all _ fun _ ↦ zero_le_one) (ae_of_all _ fun _ ↦ norm_nonneg _)
      (memLp_const (μ := sphereMeasure n) (1 : ℝ)) (by
        rw [show (ENNReal.ofReal 2 : ℝ≥0∞) = 2 by norm_num]; exact (Lp.memLp φ).norm)
    simp only [one_mul, Real.rpow_two, one_pow, integral_const, smul_eq_mul, mul_one] at hh
    have hsq : ‖φ‖ ^ 2 = ∫ v, ‖φ v‖ ^ 2 ∂sphereMeasure n := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ by simp [sq])
    rwa [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← hsq, Real.sqrt_sq (norm_nonneg φ),
      ← sphereArea_def] at hh
  have hpt : ∀ η : UnitSphere n, ‖turnAngleFun ℓ φ η‖ ≤ M * √(sphereArea n) * ‖φ‖ := fun η ↦
    ((norm_integral_le_integral_norm _).trans <| (integral_mono_of_nonneg
      (ae_of_all _ fun _ ↦ norm_nonneg _) (((Lp.memLp φ).integrable one_le_two).norm.const_mul M)
      (ae_of_all _ fun v ↦ by
        dsimp only; rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hM η v) (norm_nonneg _))).trans
      (by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hcs hM0)).trans_eq
      (mul_assoc _ _ _).symm
  set Tφ := (memLp_turnAngleFun hℓ φ).toLp (turnAngleFun ℓ φ)
  have hle := integral_mono (integrable_of_continuous_sphere
      ((continuous_turnAngleFun hℓ ((Lp.memLp φ).integrable one_le_two)).norm.pow 2))
    (integrable_const _) (fun η ↦ pow_le_pow_left₀ (norm_nonneg _) (hpt η) 2)
  rw [integral_const, smul_eq_mul, ← sphereArea_def] at hle
  have hinner : ‖Tφ‖ ^ 2 = ∫ η, ‖turnAngleFun ℓ φ η‖ ^ 2 ∂sphereMeasure n := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae ((memLp_turnAngleFun hℓ φ).coeFn_toLp.mono fun η hη ↦ by
      dsimp only [Tφ]; rw [hη, real_inner_self_eq_norm_sq])
  have hsq : ‖Tφ‖ ^ 2 ≤ (M * sphereArea n * ‖φ‖) ^ 2 :=
    (hinner ▸ hle).trans_eq (by rw [mul_pow, mul_pow, Real.sq_sqrt harea]; ring)
  nlinarith [norm_nonneg Tφ, mul_nonneg (mul_nonneg hM0 harea) (norm_nonneg φ)]

/-- Bounded `L²(S^{n-1})` chordal turn-angle operator induced by a continuous kernel `ℓ`. -/
def turnAngleOp (n : ℕ) (ℓ : ℝ → ℝ) (hℓ : Continuous ℓ) :
    Lp ℝ 2 (sphereMeasure n) →L[ℝ] Lp ℝ 2 (sphereMeasure n) :=
  LinearMap.mkContinuous
    { toFun := fun φ ↦ (memLp_turnAngleFun hℓ φ).toLp (turnAngleFun ℓ φ)
      map_add' := fun φ ψ ↦ by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (ae_of_all _ fun η ↦ by
          rw [Pi.add_apply, turnAngleFun_congr_ae ℓ (Lp.coeFn_add φ ψ) η]
          exact turnAngleFun_add hℓ ((Lp.memLp φ).integrable one_le_two)
            ((Lp.memLp ψ).integrable one_le_two) η)
      map_smul' := fun c φ ↦ by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (ae_of_all _ fun η ↦ by
          rw [Pi.smul_apply, smul_eq_mul, turnAngleFun_congr_ae ℓ (Lp.coeFn_smul c φ) η]
          exact turnAngleFun_smul ℓ c φ η) }
    ((exists_bound_chordalKernel (n := n) hℓ).choose * sphereArea n)
    (fun φ ↦ norm_toLp_turnAngleFun_le hℓ (exists_bound_chordalKernel (n := n) hℓ).choose_spec.1
      (exists_bound_chordalKernel (n := n) hℓ).choose_spec.2 φ)

/-- `turnAngleOp n ℓ hℓ φ` agrees almost everywhere with `turnAngleFun ℓ φ`. -/
theorem turnAngleOp_ae_eq (n : ℕ) (ℓ : ℝ → ℝ) (hℓ : Continuous ℓ)
    (φ : Lp ℝ 2 (sphereMeasure n)) :
    (turnAngleOp n ℓ hℓ φ : UnitSphere n → ℝ) =ᵐ[sphereMeasure n] turnAngleFun ℓ φ :=
  (memLp_turnAngleFun hℓ φ).coeFn_toLp

private theorem integrable_prod_chordal_mul {n : ℕ} {ℓ : ℝ → ℝ} (hℓ : Continuous ℓ)
    {f g : UnitSphere n → ℝ} (hf : Integrable f (sphereMeasure n))
    (hg : Integrable g (sphereMeasure n)) :
    Integrable (fun p : UnitSphere n × UnitSphere n ↦ ℓ ‖p.1.val - p.2.val‖ * f p.1 * g p.2)
      ((sphereMeasure n).prod (sphereMeasure n)) := by
  obtain ⟨M, _, hM⟩ := exists_bound_chordalKernel (n := n) hℓ
  exact ((hf.norm.mul_prod hg.norm).const_mul M).mono'
    (((continuous_chordalKernel hℓ).aestronglyMeasurable.mul hf.aestronglyMeasurable.comp_fst).mul
      hg.aestronglyMeasurable.comp_snd)
    (ae_of_all _ fun p ↦ by
      rw [norm_mul, norm_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_right (hM p.1 p.2) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))

private theorem inner_turnAngleOp_right {n : ℕ} {ℓ : ℝ → ℝ} (hℓ : Continuous ℓ)
    (φ ψ : Lp ℝ 2 (sphereMeasure n)) :
    ⟪ψ, turnAngleOp n ℓ hℓ φ⟫_ℝ =
      ∫ p, ℓ ‖p.1.val - p.2.val‖ * ψ p.1 * φ p.2 ∂((sphereMeasure n).prod (sphereMeasure n)) := by
  rw [L2.inner_def, integral_prod _ (integrable_prod_chordal_mul hℓ
    ((Lp.memLp ψ).integrable one_le_two) ((Lp.memLp φ).integrable one_le_two))]
  exact integral_congr_ae ((turnAngleOp_ae_eq n ℓ hℓ φ).mono fun η hη ↦ by
    dsimp only; rw [hη, turnAngleFun_apply, RCLike.inner_apply, conj_trivial, mul_comm _ (ψ η),
      ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring))

/-- The chordal turn-angle operator is symmetric on `L²(S^{n-1})`. -/
theorem isSymmetric_turnAngleOp (n : ℕ) (ℓ : ℝ → ℝ) (hℓ : Continuous ℓ) :
    (turnAngleOp n ℓ hℓ).toLinearMap.IsSymmetric := fun φ ψ ↦ by
  change ⟪turnAngleOp n ℓ hℓ φ, ψ⟫_ℝ = ⟪φ, turnAngleOp n ℓ hℓ ψ⟫_ℝ
  rw [real_inner_comm ψ (turnAngleOp n ℓ hℓ φ), inner_turnAngleOp_right hℓ φ ψ,
    inner_turnAngleOp_right hℓ ψ φ, ← integral_prod_swap]
  exact integral_congr_ae (ae_of_all _ fun p ↦ by
    simp only [Prod.fst_swap, Prod.snd_swap, norm_sub_rev p.2.val p.1.val]; ring)

/-- The chordal turn-angle operator is Hilbert–Schmidt and therefore compact on `L²(S^{n-1})`. -/
theorem isCompactOperator_turnAngleOp (n : ℕ) (ℓ : ℝ → ℝ) (hℓ : Continuous ℓ) :
    IsCompactOperator (turnAngleOp n ℓ hℓ) := by
  set μ := sphereMeasure n
  obtain ⟨ι, b, -⟩ := exists_hilbertBasis ℝ (Lp ℝ 2 μ)
  have hKmem : MemLp (fun p : UnitSphere n × UnitSphere n ↦ ℓ ‖p.1.val - p.2.val‖) 2 (μ.prod μ) :=
    (continuous_chordalKernel hℓ).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  set K : Lp ℝ 2 (μ.prod μ) := hKmem.toLp _
  have hinner : ∀ i j : ι, ⟪b j, turnAngleOp n ℓ hℓ (b i)⟫_ℝ = ⟪(b.prod b) (j, i), K⟫_ℝ :=
    fun i j ↦ by
      rw [inner_turnAngleOp_right hℓ (b i) (b j), L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [HilbertBasis.coeFn_prod b b (j, i), hKmem.coeFn_toLp] with p hp hKp
      rw [hp, hKp, RCLike.inner_apply, conj_trivial]; ring
  refine ContinuousLinearMap.isCompactOperator_of_hilbertSchmidtEnergy_ne_top (b := b) ?_
  rw [ContinuousLinearMap.hilbertSchmidtEnergy_eq_tsum_tsum _ b b]; simp_rw [hinner]
  rw [_root_.tsum_comm, ← _root_.tsum_prod' (f := fun p : ι × ι ↦ ‖⟪(b.prod b) p, K⟫_ℝ‖ₑ ^ 2),
    (b.prod b).tsum_eNorm_inner_sq K]
  exact ENNReal.pow_ne_top eNorm_ne_top

/-- Spectral theorem: `L²(S^{n-1})` admits a Hilbert basis of eigenvectors of `turnAngleOp`. -/
theorem exists_hilbertBasis_eigenvectors_turnAngleOp (n : ℕ) (ℓ : ℝ → ℝ) (hℓ : Continuous ℓ) :
    ∃ (s : Set (Lp ℝ 2 (sphereMeasure n)))
      (b : HilbertBasis s ℝ (Lp ℝ 2 (sphereMeasure n))) (ν : s → ℝ),
      ⇑b = ((↑) : s → Lp ℝ 2 (sphereMeasure n)) ∧
      ∀ x : s, Module.End.HasEigenvector
        ((turnAngleOp n ℓ hℓ : Lp ℝ 2 (sphereMeasure n) →L[ℝ] Lp ℝ 2 (sphereMeasure n)) :
          Module.End ℝ (Lp ℝ 2 (sphereMeasure n)))
        (ν x) (x : Lp ℝ 2 (sphereMeasure n)) :=
  ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector
    (isCompactOperator_turnAngleOp n ℓ hℓ) (isSymmetric_turnAngleOp n ℓ hℓ)

/-- By `O(n)`-transitivity on `S^{n-1}`, `∫ ℓ(‖η - v‖) dσ(v)` is independent of `η`. -/
theorem integral_chordal_eq_of_unit {n : ℕ} [NeZero n] (ℓ : ℝ → ℝ) (η : UnitSphere n) :
    ∫ v, ℓ ‖η.val - v.val‖ ∂sphereMeasure n =
      ∫ u, ℓ ‖u.val - EuclideanSpace.single 0 1‖ ∂sphereMeasure n := by
  let e₀ : UnitSphere n := ⟨EuclideanSpace.single 0 1, by simp⟩
  obtain ⟨R, hR⟩ := MulAction.exists_smul_eq (M := EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ]
    EuclideanSpace ℝ (Fin n)) e₀ η
  have hRe₀ : R (EuclideanSpace.single 0 1) = η.val := by simpa [e₀] using congrArg Subtype.val hR
  rw [← integral_comp_unitSphereEquiv R (fun v ↦ ℓ ‖η.val - v.val‖)]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by
    dsimp only
    rw [LinearIsometryEquiv.coe_unitSphereEquiv_apply, ← hRe₀, ← map_sub, R.norm_map, norm_sub_rev])

/-- If the chordal kernel has unit integral, constants are fixed points of `turnAngleFun ℓ`. -/
theorem turnAngleFun_const {n : ℕ} [NeZero n] {ℓ : ℝ → ℝ}
    (hnorm : ∫ u, ℓ ‖u.val - EuclideanSpace.single 0 1‖ ∂sphereMeasure n = 1) (c : ℝ)
    (η : UnitSphere n) : turnAngleFun ℓ (fun _ ↦ c) η = c := by
  rw [turnAngleFun_apply, integral_mul_const, integral_chordal_eq_of_unit, hnorm, one_mul]

/-- Mass conservation for the normalized turn-angle operator: `∫ (φ - T_ℓ φ) dσ = 0`. -/
theorem integral_sub_turnAngleFun_eq_zero {n : ℕ} [NeZero n] {ℓ : ℝ → ℝ} (hℓ : Continuous ℓ)
    (hnorm : ∫ u, ℓ ‖u.val - EuclideanSpace.single 0 1‖ ∂sphereMeasure n = 1)
    {φ : UnitSphere n → ℝ} (hφ : Integrable φ (sphereMeasure n)) :
    ∫ η, (φ η - turnAngleFun ℓ φ η) ∂sphereMeasure n = 0 := by
  have hprod : Integrable (fun p : UnitSphere n × UnitSphere n ↦ ℓ ‖p.1.val - p.2.val‖ * φ p.2)
      ((sphereMeasure n).prod (sphereMeasure n)) := by
    simpa only [mul_one] using integrable_prod_chordal_mul hℓ (integrable_const (1 : ℝ)) hφ
  have hEq : ∫ η, turnAngleFun ℓ φ η ∂sphereMeasure n = ∫ v, φ v ∂sphereMeasure n :=
    ((integral_prod _ hprod).symm.trans (integral_prod_symm _ hprod)).trans
      (integral_congr_ae (ae_of_all _ fun v ↦ by
        dsimp only; rw [integral_mul_const,
          show ∫ η, ℓ ‖η.val - v.val‖ ∂sphereMeasure n =
            ∫ η, ℓ ‖v.val - η.val‖ ∂sphereMeasure n from
            integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only; rw [norm_sub_rev]),
          integral_chordal_eq_of_unit, hnorm, one_mul]))
  rw [integral_sub hφ (integrable_of_continuous_sphere (continuous_turnAngleFun hℓ hφ)), hEq,
    sub_self]

/-- The first-harmonic eigenvalue `ν₁ = ∫ ℓ(‖u - e₀‖) u₀ dσ(u)` of `turnAngleFun ℓ`. -/
def firstTurnEigenvalue (n : ℕ) [NeZero n] (ℓ : ℝ → ℝ) : ℝ :=
  ∫ u, ℓ ‖u.val - EuclideanSpace.single 0 1‖ * u.val.ofLp 0 ∂sphereMeasure n

/-- Unfolding lemma for `firstTurnEigenvalue`. -/
theorem firstTurnEigenvalue_def (n : ℕ) [NeZero n] (ℓ : ℝ → ℝ) :
    firstTurnEigenvalue n ℓ =
      ∫ u, ℓ ‖u.val - EuclideanSpace.single 0 1‖ * u.val.ofLp 0 ∂sphereMeasure n := by
  rw [firstTurnEigenvalue]

private theorem integrable_const_mul_inner {n : ℕ} (c : ℝ) (w : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun v : UnitSphere n ↦ c * ⟪v.val, w⟫_ℝ) (sphereMeasure n) :=
  integrable_of_continuous_sphere
    (continuous_const.mul (continuous_subtypeVal.inner continuous_const))

/-- Every linear observable `v ↦ ⟪v, w⟫` is an eigenfunction with eigenvalue `ν₁`. -/
theorem turnAngleFun_inner {n : ℕ} [NeZero n] {ℓ : ℝ → ℝ} (hℓ : Continuous ℓ)
    (w : EuclideanSpace ℝ (Fin n)) (η : UnitSphere n) :
    turnAngleFun ℓ (fun v ↦ ⟪v.val, w⟫_ℝ) η = firstTurnEigenvalue n ℓ * ⟪η.val, w⟫_ℝ := by
  set wperp : EuclideanSpace ℝ (Fin n) := w - ⟪η.val, w⟫_ℝ • η.val
  have horth : ⟪η.val, wperp⟫_ℝ = 0 := by
    simp [wperp, inner_sub_right, inner_smul_right, mem_sphere_zero_iff_norm.mp η.property]
  have hperp_zero : turnAngleFun ℓ (fun v ↦ ⟪v.val, wperp⟫_ℝ) η = 0 := by
    by_cases hw : wperp = 0
    · simp [hw, turnAngleFun_apply]
    · set ν : EuclideanSpace ℝ (Fin n) := ‖wperp‖⁻¹ • wperp
      let R := (Submodule.span ℝ {ν})ᗮ.reflection
      have hRη : R η.val = η.val := TauCeti.reflection_orthogonal_singleton_eq_self_iff.mpr
        (by rw [real_inner_comm, inner_smul_right, horth, mul_zero])
      have hwp : wperp = ‖wperp‖ • ν := by
        simp [ν, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw)]
      have hchange := integral_comp_unitSphereEquiv R (fun v ↦ ℓ ‖η.val - v.val‖ * ⟪v.val, wperp⟫_ℝ)
      have hneg : ∀ v : UnitSphere n,
          ℓ ‖η.val - (R.unitSphereEquiv v).val‖ * ⟪(R.unitSphereEquiv v).val, wperp⟫_ℝ =
            -(ℓ ‖η.val - v.val‖ * ⟪v.val, wperp⟫_ℝ) := fun v ↦ by
        rw [LinearIsometryEquiv.coe_unitSphereEquiv_apply,
          show ‖η.val - R v.val‖ =
            ‖η.val - v.val‖ by rw [← R.norm_map (η.val - v.val), map_sub, hRη]]
        have hinner : ⟪R v.val, wperp⟫_ℝ = -⟪v.val, wperp⟫_ℝ :=
          calc ⟪R v.val, wperp⟫_ℝ = ‖wperp‖ * ⟪ν, R v.val⟫_ℝ := by
                rw [congrArg (⟪R v.val, ·⟫_ℝ) hwp, inner_smul_right, real_inner_comm ν]
            _ = -⟪v.val, ‖wperp‖ • ν⟫_ℝ := by
                rw [TauCeti.inner_reflection_orthogonal_singleton, inner_smul_right,
                  real_inner_comm ν]; ring
            _ = -⟪v.val, wperp⟫_ℝ := congrArg (fun x ↦ -⟪v.val, x⟫_ℝ) hwp.symm
        rw [hinner, mul_neg]
      simp_rw [hneg, integral_neg] at hchange; rw [turnAngleFun_apply]; linarith
  have hpar : turnAngleFun ℓ (fun v ↦ ⟪v.val, η.val⟫_ℝ) η = firstTurnEigenvalue n ℓ := by
    let e₀ : UnitSphere n := ⟨EuclideanSpace.single 0 1, by simp⟩
    obtain ⟨Q, hQ⟩ := MulAction.exists_smul_eq (M := EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin n)) e₀ η
    have hQe₀ : Q (EuclideanSpace.single 0 1) = η.val := by simpa [e₀] using congrArg Subtype.val hQ
    rw [turnAngleFun_apply, firstTurnEigenvalue_def,
      ← integral_comp_unitSphereEquiv Q (fun v ↦ ℓ ‖η.val - v.val‖ * ⟪v.val, η.val⟫_ℝ)]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by
      dsimp only
      rw [LinearIsometryEquiv.coe_unitSphereEquiv_apply, ← hQe₀, ← map_sub, Q.norm_map,
        norm_sub_rev, Q.inner_map_map, EuclideanSpace.inner_single_right]; simp)
  have hdecomp : (fun v : UnitSphere n ↦ ⟪v.val, w⟫_ℝ) =
      fun v ↦ ⟪η.val, w⟫_ℝ * ⟪v.val, η.val⟫_ℝ + ⟪v.val, wperp⟫_ℝ := funext fun _ ↦ by
    simp only [wperp, inner_sub_right, inner_smul_right]; ring
  rw [hdecomp, turnAngleFun_add hℓ (integrable_const_mul_inner ⟪η.val, w⟫_ℝ η.val)
      (integrable_of_continuous_sphere (continuous_subtypeVal.inner continuous_const)) η,
    turnAngleFun_smul, hpar, hperp_zero, add_zero, mul_comm]

/-- Each coordinate `v ↦ vⱼ` is an eigenfunction of `turnAngleFun ℓ` with eigenvalue `ν₁`. -/
theorem turnAngleFun_coord {n : ℕ} [NeZero n] {ℓ : ℝ → ℝ} (hℓ : Continuous ℓ)
    (j : Fin n) (η : UnitSphere n) :
    turnAngleFun ℓ (fun v ↦ v.val.ofLp j) η = firstTurnEigenvalue n ℓ * η.val.ofLp j := by
  simpa [EuclideanSpace.inner_single_right] using
    turnAngleFun_inner hℓ (EuclideanSpace.single j (1 : ℝ)) η

/-- **Spectral gap (`n ≥ 2`)**: every continuous nonnegative normalized kernel has `ν₁ < 1`. -/
theorem firstTurnEigenvalue_lt_one {n : ℕ} [NeZero n] (hn : 2 ≤ n) {ℓ : ℝ → ℝ}
    (hℓ : Continuous ℓ) (hℓ_nn : ∀ r, 0 ≤ ℓ r)
    (hnorm : ∫ u, ℓ ‖u.val - EuclideanSpace.single 0 1‖ ∂sphereMeasure n = 1) :
    firstTurnEigenvalue n ℓ < 1 := by
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hℓc : Continuous fun u : UnitSphere n ↦ ℓ ‖u.val - e₀‖ :=
    hℓ.comp (continuous_subtypeVal.sub continuous_const).norm
  have hc0 : Continuous fun u : UnitSphere n ↦ u.val.ofLp 0 :=
    (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) 0).comp continuous_subtypeVal
  let g : UnitSphere n → ℝ := fun u ↦ ℓ ‖u.val - e₀‖ * (1 - u.val.ofLp 0)
  have hg_cont : Continuous g := hℓc.mul (continuous_const.sub hc0)
  have hu0_le : ∀ u : UnitSphere n, u.val.ofLp 0 ≤ 1 := fun u ↦ by
    rw [show u.val.ofLp 0 = ⟪u.val, e₀⟫_ℝ by simp [e₀, EuclideanSpace.inner_single_right]]
    exact (real_inner_le_norm _ _).trans (by rw [mem_sphere_zero_iff_norm.mp u.property, he₀,
      mul_one])
  have hdiff : 1 - firstTurnEigenvalue n ℓ = ∫ u, g u ∂sphereMeasure n := by
    rw [← hnorm, firstTurnEigenvalue_def]
    exact (integral_sub (integrable_of_continuous_sphere hℓc) (integrable_of_continuous_sphere
      (show Continuous fun u : UnitSphere n ↦ ℓ ‖u.val - e₀‖ * u.val.ofLp 0 from hℓc.mul hc0))).symm
      |>.trans (integral_congr_ae (ae_of_all _ fun _ ↦ by simp only [g]; ring))
  suffices hne : ∃ u₀ : UnitSphere n, g u₀ ≠ 0 by
    obtain ⟨u₀, hu₀⟩ := hne
    linarith [integral_pos_of_integrable_nonneg_ne_zero hg_cont
      (integrable_of_continuous_sphere hg_cont)
      (fun u ↦ mul_nonneg (hℓ_nn _) (sub_nonneg.mpr (hu0_le u))) hu₀]
  by_contra hzero; push Not at hzero
  have hℓ0 : 0 < ℓ 0 := lt_of_le_of_ne (hℓ_nn 0) fun h0 ↦ by
    have hall : ∀ u : UnitSphere n, ℓ ‖u.val - e₀‖ = 0 := fun u ↦ by
      rcases mul_eq_zero.mp (hzero u) with hl | h1
      · exact hl
      · have hsq : ‖u.val - e₀‖ ^ 2 = 0 := by
          rw [norm_sub_sq_real, mem_sphere_zero_iff_norm.mp u.property, he₀,
            show ⟪u.val, e₀⟫_ℝ = 1 by simp [e₀, EuclideanSpace.inner_single_right]; linarith]; ring
        rw [sq_eq_zero_iff.mp hsq, ← h0]
    exact zero_ne_one ((show ∫ u, ℓ ‖u.val - e₀‖ ∂sphereMeasure n = 0 by
      rw [integral_congr_ae (ae_of_all _ hall), integral_zero]).symm.trans hnorm)
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi₀₁ : (0 : Fin n) ≠ i₁ := fun h ↦ by simpa [i₁] using congrArg Fin.val h
  let e₁ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₁ 1
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun θ ↦ Real.cos θ • e₀ + Real.sin θ • e₁
  have hγ_norm : ∀ θ, ‖γ θ‖ = 1 := fun θ ↦ by
    have hsq : ‖γ θ‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, he₀, show ‖e₁‖ = 1 by simp [e₁], mul_one, mul_one,
        Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, inner_smul_left, inner_smul_right,
        show ⟪e₀, e₁⟫_ℝ = 0 by simp [e₀, e₁, EuclideanSpace.inner_single_left, hi₀₁]]
      linarith [Real.cos_sq_add_sin_sq θ]
    nlinarith [norm_nonneg (γ θ)]
  have hγ_cont : Continuous fun θ ↦ ℓ ‖γ θ - e₀‖ := hℓ.comp (((Real.continuous_cos.smul
    continuous_const).add (Real.continuous_sin.smul continuous_const)).sub continuous_const).norm
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp ((hγ_cont.continuousAt (x := (0 : ℝ)))
    |>.eventually (lt_mem_nhds (by simpa [γ] using hℓ0 : 0 < ℓ ‖γ 0 - e₀‖)))
  let θ : ℝ := min (δ / 2) 1
  have hθ_pos : 0 < θ := lt_min (by linarith) zero_lt_one
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos
    ((min_le_right _ _).trans_lt (by linarith [Real.pi_gt_three]))
  have hcos_lt : Real.cos θ < 1 := by nlinarith [Real.cos_sq_add_sin_sq θ]
  have hℓθ : 0 < ℓ ‖γ θ - e₀‖ :=
    hball (by rw [Real.dist_eq, sub_zero, abs_of_pos hθ_pos]; linarith [min_le_left (δ / 2) 1])
  let u₀ : UnitSphere n := ⟨γ θ, mem_sphere_zero_iff_norm.mpr (hγ_norm θ)⟩
  exact mul_ne_zero hℓθ.ne' (by
    rw [show u₀.val.ofLp 0 = Real.cos θ by simp [u₀, γ, e₀, e₁, hi₀₁]]; linarith) (hzero u₀)

/-- Sharpness of `2 ≤ n` in `firstTurnEigenvalue_lt_one`: at `n = 1`, `ν₁ = 1` is attained. -/
theorem firstTurnEigenvalue_eq_one_dim_one_witness :
    ∃ ℓ : ℝ → ℝ, Continuous ℓ ∧ (∀ r, 0 ≤ ℓ r) ∧
      (∫ u, ℓ ‖u.val - EuclideanSpace.single 0 1‖ ∂sphereMeasure 1 = 1) ∧
      firstTurnEigenvalue 1 ℓ = 1 := by
  let e₀ : UnitSphere 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  let neg_e₀ : UnitSphere 1 := ⟨-EuclideanSpace.single 0 1, by simp⟩
  have hne : e₀ ≠ neg_e₀ := fun h ↦ by
    have := congrArg (fun x : UnitSphere 1 ↦ x.val.ofLp 0) h; norm_num [e₀, neg_e₀] at this
  have huniv : (Set.univ : Set (UnitSphere 1)) = {e₀} ∪ {neg_e₀} := by
    ext u; simp only [mem_univ, mem_union, mem_singleton_iff, true_iff]
    have h1 : ‖u.val‖ = 1 := mem_sphere_zero_iff_norm.mp u.property
    rw [EuclideanSpace.norm_eq] at h1
    rcases (abs_eq zero_le_one).mp (by simpa [Real.sqrt_sq_eq_abs] using h1) with h1 | h1
    · left; exact Subtype.ext (by ext j; fin_cases j; simpa [e₀] using h1)
    · right; exact Subtype.ext (by ext j; fin_cases j; simpa [neg_e₀] using h1)
  have hmeas_eq : sphereMeasure 1 {e₀} = sphereMeasure 1 {neg_e₀} := by
    let negE : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) :=
      LinearIsometryEquiv.neg ℝ
    rw [← show negE.unitSphereEquiv ⁻¹' {neg_e₀} = {e₀} by
      ext u; simp [negE, e₀, neg_e₀, Subtype.ext_iff]]
    exact (measurePreserving_unitSphereEquiv negE).measure_preimage
      (measurableSet_singleton _).nullMeasurableSet
  have hmeas_e₀ : sphereMeasure 1 {e₀} = 1 := by
    have htot : sphereMeasure 1 Set.univ = 2 := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top _ _),
        show (sphereMeasure 1 Set.univ).toReal = 2 by
          simpa [sphereArea_def, Measure.real] using sphereArea_one]; norm_num
    rw [huniv, measure_union (disjoint_singleton.mpr hne) (measurableSet_singleton _),
      ← hmeas_eq, ← two_mul] at htot
    have hr := congrArg ENNReal.toReal htot
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at hr
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _),
      show (sphereMeasure 1 {e₀}).toReal = 1 by linarith, ENNReal.ofReal_one]
  have hint_s0 : ∀ f : UnitSphere 1 → ℝ, ∫ u, f u ∂sphereMeasure 1 = f e₀ + f neg_e₀ := fun f ↦ by
    rw [← setIntegral_univ, huniv,
      setIntegral_union (disjoint_singleton.mpr hne) (measurableSet_singleton _)
        integrableOn_singleton integrableOn_singleton,
      integral_singleton, integral_singleton, Measure.real, Measure.real, ← hmeas_eq, hmeas_e₀]
    simp
  have hd0 : ‖e₀.val - EuclideanSpace.single 0 (1 : ℝ)‖ = 0 := by simp [e₀]
  have hd1 : ‖neg_e₀.val - EuclideanSpace.single 0 (1 : ℝ)‖ = 2 := by
    rw [show neg_e₀.val - EuclideanSpace.single 0 (1 : ℝ) =
        (-2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ) by simp only [neg_e₀]; module, norm_smul]
    norm_num
  exact ⟨fun r ↦ max (1 - r) 0, (continuous_const.sub continuous_id).max continuous_const,
    fun _ ↦ le_max_right _ _, by rw [hint_s0, hd0, hd1]; norm_num,
    by rw [firstTurnEigenvalue_def, hint_s0, hd0, hd1]; norm_num [e₀, neg_e₀]⟩

/-! ### 5. Unique orthogonal hydrodynamic (`P₁`) decomposition -/

/-- Zeroth spherical velocity moment (macroscopic density) `∫ f(v) dσ(v)`. -/
def sphereZerothMoment {n : ℕ} (f : UnitSphere n → ℝ) : ℝ := ∫ v, f v ∂sphereMeasure n

/-- Unfolding lemma for `sphereZerothMoment`. -/
theorem sphereZerothMoment_def {n : ℕ} (f : UnitSphere n → ℝ) :
    sphereZerothMoment f = ∫ v, f v ∂sphereMeasure n := by rw [sphereZerothMoment]

/-- First spherical velocity moment (macroscopic flux) `∫ f(v) v dσ(v) ∈ ℝⁿ`. -/
def sphereFirstMoment {n : ℕ} (f : UnitSphere n → ℝ) : EuclideanSpace ℝ (Fin n) :=
  ∫ v, f v • v.val ∂sphereMeasure n

/-- Unfolding lemma for `sphereFirstMoment`. -/
theorem sphereFirstMoment_def {n : ℕ} (f : UnitSphere n → ℝ) :
    sphereFirstMoment f = ∫ v, f v • v.val ∂sphereMeasure n := by rw [sphereFirstMoment]

private theorem integrable_mul_inner {n : ℕ} {g : UnitSphere n → ℝ}
    (hg : Integrable g (sphereMeasure n)) (ξ : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun v ↦ g v * ⟪v.val, ξ⟫_ℝ) (sphereMeasure n) :=
  (hg.norm.const_mul ‖ξ‖).mono'
    (hg.aestronglyMeasurable.mul
      (continuous_subtypeVal.inner continuous_const).aestronglyMeasurable)
    (ae_of_all _ fun v ↦ by
      rw [norm_mul, mul_comm ‖ξ‖]
      exact mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans
        (by rw [mem_sphere_zero_iff_norm.mp v.property, one_mul])) (norm_nonneg _))

/-- Pairing `sphereFirstMoment f` with `ξ ∈ ℝⁿ` integrates `v ↦ f(v) ⟪v, ξ⟫`. -/
theorem inner_sphereFirstMoment {n : ℕ} {f : UnitSphere n → ℝ}
    (hf : Integrable f (sphereMeasure n)) (ξ : EuclideanSpace ℝ (Fin n)) :
    ⟪sphereFirstMoment f, ξ⟫_ℝ = ∫ v, f v * ⟪v.val, ξ⟫_ℝ ∂sphereMeasure n := by
  have hsmul : Integrable (fun v : UnitSphere n ↦ f v • v.val) (sphereMeasure n) :=
    hf.norm.mono' (hf.aestronglyMeasurable.smul continuous_subtypeVal.aestronglyMeasurable)
      (ae_of_all _ fun v ↦ by rw [norm_smul, mem_sphere_zero_iff_norm.mp v.property, mul_one])
  rw [sphereFirstMoment_def, real_inner_comm ξ, ← integral_inner hsmul]
  exact integral_congr_ae (ae_of_all _ fun v ↦ by
    dsimp only; rw [inner_smul_right, real_inner_comm v.val])

/-- Orthogonal `P₁` projection: `Π₁ f(v) = |S^{n-1}|⁻¹ (M₀(f) + n ⟪v, M₁(f)⟫)`. -/
def hydrodynamicProj {n : ℕ} (f : UnitSphere n → ℝ) (v : UnitSphere n) : ℝ :=
  (sphereArea n)⁻¹ * (sphereZerothMoment f + (n : ℝ) * ⟪v.val, sphereFirstMoment f⟫_ℝ)

/-- Unfolding lemma for `hydrodynamicProj`. -/
theorem hydrodynamicProj_def {n : ℕ} (f : UnitSphere n → ℝ) (v : UnitSphere n) :
    hydrodynamicProj f v =
      (sphereArea n)⁻¹ * (sphereZerothMoment f + (n : ℝ) * ⟪v.val, sphereFirstMoment f⟫_ℝ) := by
  rw [hydrodynamicProj]

/-- Orthogonal non-hydrodynamic remainder `f - Π₁ f`. -/
def hydrodynamicRemainder {n : ℕ} (f : UnitSphere n → ℝ) (v : UnitSphere n) : ℝ :=
  f v - hydrodynamicProj f v

/-- Unfolding lemma for `hydrodynamicRemainder`. -/
theorem hydrodynamicRemainder_def {n : ℕ} (f : UnitSphere n → ℝ) (v : UnitSphere n) :
    hydrodynamicRemainder f v = f v - hydrodynamicProj f v := by rw [hydrodynamicRemainder]

private theorem integrable_p1_poly {n : ℕ} (u : ℝ) (w : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun v : UnitSphere n ↦ (sphereArea n)⁻¹ * (u + (n : ℝ) * ⟪v.val, w⟫_ℝ))
      (sphereMeasure n) :=
  integrable_of_continuous_sphere (continuous_const.mul (continuous_const.add
    (continuous_const.mul (continuous_subtypeVal.inner continuous_const))))

private theorem integral_p1_poly {n : ℕ} (hn : 1 ≤ n) (u : ℝ) (w : EuclideanSpace ℝ (Fin n)) :
    ∫ v : UnitSphere n, (sphereArea n)⁻¹ * (u + (n : ℝ) * ⟪v.val, w⟫_ℝ) ∂sphereMeasure n = u := by
  rw [integral_const_mul, integral_add (integrable_const u) (integrable_const_mul_inner (n : ℝ) w),
    integral_const, smul_eq_mul, ← sphereArea_def, integral_const_mul,
    integral_sphere_inner_eq_zero, mul_zero, add_zero,
    inv_mul_cancel_left₀ (sphereArea_pos hn).ne']

private theorem integral_p1_poly_mul_inner {n : ℕ} (hn : 1 ≤ n) (u : ℝ)
    (w ξ : EuclideanSpace ℝ (Fin n)) :
    ∫ v : UnitSphere n,
      ((sphereArea n)⁻¹ * (u + (n : ℝ) * ⟪v.val, w⟫_ℝ)) * ⟪v.val, ξ⟫_ℝ ∂sphereMeasure n =
        ⟪w, ξ⟫_ℝ := by
  have hrew : (fun v : UnitSphere n ↦
      ((sphereArea n)⁻¹ * (u + (n : ℝ) * ⟪v.val, w⟫_ℝ)) * ⟪v.val, ξ⟫_ℝ) =
      fun v ↦ (sphereArea n)⁻¹ * (u * ⟪v.val, ξ⟫_ℝ + (n : ℝ) * (⟪v.val, w⟫_ℝ * ⟪v.val, ξ⟫_ℝ)) :=
    funext fun _ ↦ by ring
  have hquad : Integrable (fun v : UnitSphere n ↦ (n : ℝ) * (⟪v.val, w⟫_ℝ * ⟪v.val, ξ⟫_ℝ))
      (sphereMeasure n) := integrable_of_continuous_sphere (continuous_const.mul
    ((continuous_subtypeVal.inner continuous_const).mul
      (continuous_subtypeVal.inner continuous_const)))
  rw [hrew, integral_const_mul, integral_add (integrable_const_mul_inner u ξ) hquad,
    integral_const_mul, integral_sphere_inner_eq_zero, mul_zero, zero_add, integral_const_mul,
    integral_sphere_inner_mul_inner hn w ξ]
  have hA : sphereArea n ≠ 0 := (sphereArea_pos hn).ne'
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  field_simp

/-- The hydrodynamic remainder `f - Π₁ f` has zero integral (is orthogonal to constants). -/
theorem integral_hydrodynamicRemainder_eq_zero {n : ℕ} (hn : 1 ≤ n)
    {f : UnitSphere n → ℝ} (hf : Integrable f (sphereMeasure n)) :
    ∫ v, hydrodynamicRemainder f v ∂sphereMeasure n = 0 := by
  simp_rw [hydrodynamicRemainder_def, hydrodynamicProj_def]
  rw [integral_sub hf (integrable_p1_poly _ _),
    integral_p1_poly hn (sphereZerothMoment f) (sphereFirstMoment f),
    sphereZerothMoment_def, sub_self]

/-- The hydrodynamic remainder `f - Π₁ f` is orthogonal to every linear functional `v ↦ ⟪v, ξ⟫`. -/
theorem integral_hydrodynamicRemainder_mul_inner_eq_zero {n : ℕ} (hn : 1 ≤ n)
    {f : UnitSphere n → ℝ} (hf : Integrable f (sphereMeasure n))
    (ξ : EuclideanSpace ℝ (Fin n)) :
    ∫ v, hydrodynamicRemainder f v * ⟪v.val, ξ⟫_ℝ ∂sphereMeasure n = 0 := by
  simp_rw [hydrodynamicRemainder_def, hydrodynamicProj_def, sub_mul]
  rw [integral_sub (integrable_mul_inner hf ξ) (integrable_mul_inner (integrable_p1_poly _ _) ξ),
    ← inner_sphereFirstMoment hf ξ,
    integral_p1_poly_mul_inner hn (sphereZerothMoment f) (sphereFirstMoment f) ξ, sub_self]

/-- **Uniqueness of the orthogonal `P₁` hydrodynamic decomposition**: if `f =ᵐ Π₁(u, w) + z` with
`z` orthogonal to constants and linear functions, then `u`, `w`, `z` are uniquely determined. -/
theorem hydrodynamicDecomp_unique {n : ℕ} (hn : 1 ≤ n) {f z : UnitSphere n → ℝ}
    {u : ℝ} {w : EuclideanSpace ℝ (Fin n)}
    (hf : Integrable f (sphereMeasure n)) (hz : Integrable z (sphereMeasure n))
    (hdecomp : f =ᵐ[sphereMeasure n] fun v ↦
      (sphereArea n)⁻¹ * (u + (n : ℝ) * ⟪v.val, w⟫_ℝ) + z v)
    (hz0 : ∫ v, z v ∂sphereMeasure n = 0)
    (hz1 : ∀ ξ : EuclideanSpace ℝ (Fin n), ∫ v, z v * ⟪v.val, ξ⟫_ℝ ∂sphereMeasure n = 0) :
    u = sphereZerothMoment f ∧ w = sphereFirstMoment f ∧
      z =ᵐ[sphereMeasure n] hydrodynamicRemainder f := by
  have hu : u = sphereZerothMoment f := by
    rw [sphereZerothMoment_def, integral_congr_ae hdecomp, integral_add (integrable_p1_poly u w) hz,
      integral_p1_poly hn u w, hz0, add_zero]
  have hw : w = sphereFirstMoment f := by
    refine ext_inner_right ℝ fun ξ ↦ ?_
    have hmul : (fun v ↦ f v * ⟪v.val, ξ⟫_ℝ) =ᵐ[sphereMeasure n]
        fun v ↦ ((sphereArea n)⁻¹ * (u + (n : ℝ) * ⟪v.val, w⟫_ℝ)) * ⟪v.val, ξ⟫_ℝ +
          z v * ⟪v.val, ξ⟫_ℝ := hdecomp.mono fun _ hv ↦ by dsimp only; rw [hv, add_mul]
    rw [inner_sphereFirstMoment hf ξ, integral_congr_ae hmul,
      integral_add (integrable_mul_inner (integrable_p1_poly u w) ξ)
        (integrable_mul_inner hz ξ),
      integral_p1_poly_mul_inner hn u w ξ, hz1 ξ, add_zero]
  exact ⟨hu, hw, hdecomp.mono fun _ hv ↦ by
    rw [hydrodynamicRemainder_def, hydrodynamicProj_def, ← hu, ← hw, hv]; ring⟩

/-- Exact first-moment action: `∫ (φ - T_ℓ φ) v dσ = (1 - ν₁) • sphereFirstMoment φ`. -/
theorem integral_sub_turnAngleFun_smul_eq {n : ℕ} [NeZero n] {ℓ : ℝ → ℝ} (hℓ : Continuous ℓ)
    {φ : UnitSphere n → ℝ} (hφ : Integrable φ (sphereMeasure n)) :
    ∫ v, (φ v - turnAngleFun ℓ φ v) • v.val ∂sphereMeasure n =
      (1 - firstTurnEigenvalue n ℓ) • sphereFirstMoment φ := by
  have hTφ : Integrable (turnAngleFun ℓ φ) (sphereMeasure n) :=
    integrable_of_continuous_sphere (continuous_turnAngleFun hℓ hφ)
  refine ext_inner_right ℝ fun w ↦ ?_
  have hprod : Integrable (fun p : UnitSphere n × UnitSphere n ↦
      ℓ ‖p.1.val - p.2.val‖ * ⟪p.1.val, w⟫_ℝ * φ p.2) ((sphereMeasure n).prod (sphereMeasure n)) :=
    integrable_prod_chordal_mul hℓ
      (integrable_of_continuous_sphere (continuous_subtypeVal.inner continuous_const)) hφ
  have hT_moment : ∫ η, turnAngleFun ℓ φ η * ⟪η.val, w⟫_ℝ ∂sphereMeasure n =
      firstTurnEigenvalue n ℓ * ∫ v, φ v * ⟪v.val, w⟫_ℝ ∂sphereMeasure n :=
    ((integral_congr_ae (ae_of_all _ fun η ↦ by
      dsimp only; rw [turnAngleFun_apply, ← integral_mul_const]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring))).trans
      ((integral_prod _ hprod).symm.trans (integral_prod_symm _ hprod))).trans <|
      (integral_congr_ae (ae_of_all _ fun v ↦ by
        dsimp only
        rw [integral_mul_const, show ∫ η, ℓ ‖η.val - v.val‖ * ⟪η.val, w⟫_ℝ ∂sphereMeasure n =
          turnAngleFun ℓ (fun η ↦ ⟪η.val, w⟫_ℝ) v from by
          rw [turnAngleFun_apply]
          exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only; rw [norm_sub_rev]),
          turnAngleFun_inner hℓ w v]; ring)).trans (integral_const_mul _ _)
  have h1 : ⟪∫ v, (φ v - turnAngleFun ℓ φ v) • v.val ∂sphereMeasure n, w⟫_ℝ =
      ∫ v, (φ v - turnAngleFun ℓ φ v) * ⟪v.val, w⟫_ℝ ∂sphereMeasure n :=
    inner_sphereFirstMoment (hφ.sub hTφ) w
  rw [h1, show (fun v ↦ (φ v - turnAngleFun ℓ φ v) * ⟪v.val, w⟫_ℝ) =
      fun v ↦ φ v * ⟪v.val, w⟫_ℝ -
        turnAngleFun ℓ φ v * ⟪v.val, w⟫_ℝ from funext fun _ ↦ sub_mul _ _ _,
    integral_sub (integrable_mul_inner hφ w) (integrable_mul_inner hTφ w), hT_moment,
    inner_smul_left, inner_sphereFirstMoment hφ w]
  simp only [RCLike.conj_to_real]; ring

/-! ### 6. Concrete nontrivial witnesses -/

/-- Positive witness: uniform isotropic kernel `ℓ(r) = |S^{n-1}|⁻¹` has `ν₁ = 0 < 1`. -/
theorem firstTurnEigenvalue_const_inv_sphereArea (n : ℕ) [NeZero n] :
    Continuous (fun _ : ℝ ↦ (sphereArea n)⁻¹) ∧ (0 ≤ (sphereArea n)⁻¹) ∧
      (∫ _ : UnitSphere n, (sphereArea n)⁻¹ ∂sphereMeasure n = 1) ∧
      firstTurnEigenvalue n (fun _ ↦ (sphereArea n)⁻¹) = 0 := by
  have hA : 0 < sphereArea n := sphereArea_pos (Nat.pos_of_ne_zero (NeZero.ne n))
  refine ⟨continuous_const, inv_nonneg.mpr hA.le, ?_, ?_⟩
  · rw [integral_const, smul_eq_mul, ← sphereArea_def, mul_inv_cancel₀ hA.ne']
  · rw [firstTurnEigenvalue_def, integral_const_mul, integral_sphere_coord_eq_zero, mul_zero]

/-- Sharpness witness for nonnegativity in `firstTurnEigenvalue_lt_one` (`2 ≤ n`): a signed
normalized continuous kernel attains `ν₁ = 1`. -/
theorem firstTurnEigenvalue_signed_normalized_witness {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    ∃ ℓ : ℝ → ℝ, Continuous ℓ ∧ (∃ r, ℓ r < 0) ∧
      (∫ u, ℓ ‖u.val - EuclideanSpace.single 0 1‖ ∂sphereMeasure n = 1) ∧
      firstTurnEigenvalue n ℓ = 1 := by
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single 0 1
  let ℓ : ℝ → ℝ := fun r ↦ (sphereArea n)⁻¹ * (1 + (n : ℝ) * (1 - r ^ 2 / 2))
  have heval : ∀ u : UnitSphere n,
      ℓ ‖u.val - e₀‖ = (sphereArea n)⁻¹ * (1 + (n : ℝ) * ⟪u.val, e₀⟫_ℝ) := fun u ↦ by
    have hsq : ‖u.val - e₀‖ ^ 2 = 2 - 2 * ⟪u.val, e₀⟫_ℝ := by
      rw [norm_sub_sq_real, mem_sphere_zero_iff_norm.mp u.property, show ‖e₀‖ =
        1 by simp [e₀]]; ring
    simp only [ℓ, hsq]; ring
  refine ⟨ℓ, by fun_prop, ⟨2, ?_⟩, ?_, ?_⟩
  · have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact mul_neg_of_pos_of_neg (inv_pos.mpr (sphereArea_pos (by omega))) (by linarith)
  · exact (integral_congr_ae (ae_of_all _ heval)).trans (integral_p1_poly (by omega) 1 e₀)
  · rw [firstTurnEigenvalue_def]
    have hrew : (fun u : UnitSphere n ↦ ℓ ‖u.val - e₀‖ * u.val.ofLp 0) =
        fun u ↦ ((sphereArea n)⁻¹ * (1 + (n : ℝ) * ⟪u.val, e₀⟫_ℝ)) * ⟪u.val, e₀⟫_ℝ :=
          funext fun u ↦ by
      rw [heval u, show u.val.ofLp 0 =
        ⟪u.val, e₀⟫_ℝ by simp [e₀, EuclideanSpace.inner_single_right]]
    simpa [e₀, hrew] using integral_p1_poly_mul_inner (by omega) 1 e₀ e₀

end KineticTransport
