/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.SpaceForm.ModelMetric
public import PaperLib.Topology.Algebra.OrbitSpaceCompact.OrbitalMetric

import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.Normed.Affine.MazurUlam

/-!
# Euclidean Reflection Groups, Model Chambers, and Spherical Billiards

Linear and affine hyperplane reflection groups in real inner product spaces, the Mazur--Ulam
rotational-part homomorphism, orbital-metric spherical model chambers
$\Delta_{\mathrm{mod}} = \mathbb{S}^n / W$, rigidity and classification of locally unit-speed
spherical geodesics, global great-circle lifting for spherical billiards paths, and the period
quantization theorem $\lambda = 2\pi j / k$ with $k \mid |W|$.

## Main declarations

* **Rotational Part & Reflections**: `EuclideanGeometry.isometryLinearPart`,
  `EuclideanGeometry.isometryLinearPart_apply`, `EuclideanGeometry.isometryLinearPart_mul`,
  `EuclideanGeometry.isometryLinearPart_one`, `EuclideanGeometry.hyperplaneReflection`,
  `EuclideanGeometry.hyperplaneReflection_apply_self`,
  `EuclideanGeometry.hyperplaneReflection_involutive`,
  `EuclideanGeometry.orderOf_hyperplaneReflection`, `EuclideanGeometry.affineReflection`,
  `EuclideanGeometry.isometryLinearPart_affineReflection`,
  `EuclideanGeometry.IsLinearReflectionGroup`, `EuclideanGeometry.IsAffineReflectionGroup`,
  `EuclideanGeometry.IsAffineReflectionGroup.isLinearReflectionGroup_map`,
  `EuclideanGeometry.two_dvd_natCard_of_isLinearReflectionGroup`.
* **Model Chamber & Great-Circle Geodesics**: `EuclideanGeometry.ModelChamber`,
  `EuclideanGeometry.modelChamberProj`, `EuclideanGeometry.greatCircleCurve`,
  `EuclideanGeometry.dist_greatCircleCurve_of_abs_sub_le_pi`,
  `EuclideanGeometry.greatCircleCurve_eq_of_eqOn_Ioo`, `EuclideanGeometry.IsUnitSpeedOn`,
  `EuclideanGeometry.eq_greatCircleCurve_of_isUnitSpeedOn`.
* **Spherical Billiards**: `EuclideanGeometry.IsBilliardsPath`,
  `EuclideanGeometry.IsClosedBilliardsPath`,
  `EuclideanGeometry.eq_smul_of_modelChamberProj_eqOn_Ioo`,
  `EuclideanGeometry.IsBilliardsPath.exists_greatCircleCurve_lift`,
  `EuclideanGeometry.IsBilliardsPath.exists_period_eq_two_pi_mul_div`,
  `EuclideanGeometry.IsClosedBilliardsPath.period_eq`.
* **Witnesses**: `EuclideanGeometry.unitReflectionGroupOne`,
  `EuclideanGeometry.unitAffineReflectionGroupOne`, `EuclideanGeometry.unitReflectionGroupTwo`,
  `EuclideanGeometry.unitEquatorBilliardsPath`, `EuclideanGeometry.dihedralTwoReflectionGroup`,
  `EuclideanGeometry.rot120Group`, `EuclideanGeometry.translationGroupOne`, and negative witnesses
  for `IsLinearReflectionGroup`, `IsAffineReflectionGroup`, `IsUnitSpeedOn`, `IsBilliardsPath`,
  and `IsClosedBilliardsPath`.

## References

* Christine Breiner, Ben K. Dees, *On the Possible Orders of Harmonic Maps into Euclidean
  Buildings*, arXiv:2604.16608 (2026) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter Function Metric Set Topology
open scoped RealInnerProductSpace

namespace EuclideanGeometry

/-! ### Rotational Part, Hyperplane Reflections, and Reflection Groups -/

section Reflections

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private lemma isometryLinearPart_fun_apply (e : V ≃ᵢ V) (x : V) :
    e.toRealAffineIsometryEquiv.linearIsometryEquiv x = e x - e 0 := by
  have h := e.toRealAffineIsometryEquiv.map_vsub x (0 : V)
  simp only [vsub_eq_sub, sub_zero, IsometryEquiv.coeFn_toRealAffineIsometryEquiv] at h
  exact h

/-- The Mazur--Ulam rotational-part group homomorphism `(V ≃ᵢ V) →* (V ≃ₗᵢ[ℝ] V)` sending an
isometry `e` to its underlying linear isometry `x ↦ e x - e 0`. -/
def isometryLinearPart : (V ≃ᵢ V) →* (V ≃ₗᵢ[ℝ] V) where
  toFun e := e.toRealAffineIsometryEquiv.linearIsometryEquiv
  map_one' := LinearIsometryEquiv.ext fun x ↦ by
    rw [isometryLinearPart_fun_apply]; simp
  map_mul' e₁ e₂ := LinearIsometryEquiv.ext fun x ↦ by
    rw [isometryLinearPart_fun_apply, LinearIsometryEquiv.coe_mul, comp_apply,
      isometryLinearPart_fun_apply, isometryLinearPart_fun_apply, IsometryEquiv.mul_apply,
      IsometryEquiv.mul_apply, ← isometryLinearPart_fun_apply e₁, map_sub,
      isometryLinearPart_fun_apply, isometryLinearPart_fun_apply]
    abel

/-- Evaluation formula for `isometryLinearPart`: `isometryLinearPart e x = e x - e 0`. -/
@[simp, grind =]
theorem isometryLinearPart_apply (e : V ≃ᵢ V) (x : V) :
    isometryLinearPart e x = e x - e 0 :=
  isometryLinearPart_fun_apply e x

/-- Multiplicativity of `isometryLinearPart`. -/
theorem isometryLinearPart_mul (e₁ e₂ : V ≃ᵢ V) :
    isometryLinearPart (e₁ * e₂) = isometryLinearPart e₁ * isometryLinearPart e₂ :=
  map_mul isometryLinearPart e₁ e₂

/-- Identity preservation of `isometryLinearPart`. -/
theorem isometryLinearPart_one :
    isometryLinearPart (1 : V ≃ᵢ V) = 1 :=
  map_one isometryLinearPart

/-- Linear hyperplane reflection across the orthogonal complement `(ℝ ∙ u)ᗮ` of a nonzero
vector `u : V`. -/
@[expose]
def hyperplaneReflection (u : V) (hu : u ≠ 0) : V ≃ₗᵢ[ℝ] V where
  toFun x := x - (2 * ⟪u, x⟫ / ‖u‖ ^ 2) • u
  invFun x := x - (2 * ⟪u, x⟫ / ‖u‖ ^ 2) • u
  map_add' x y := by simp only [inner_add_right, mul_add, add_div, add_smul]; module
  map_smul' r x := by
    simp only [real_inner_smul_right, RingHom.id_apply, smul_sub, smul_smul]
    congr 2; ring
  left_inv x := by
    dsimp only
    have hnorm : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
    have hinner : ⟪u, x - (2 * ⟪u, x⟫ / ‖u‖ ^ 2) • u⟫ = -⟪u, x⟫ := by
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [hnorm]
      ring
    rw [hinner, mul_neg, neg_div, neg_smul, sub_neg_eq_add, sub_add_cancel]
  right_inv x := by
    dsimp only
    have hnorm : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
    have hinner : ⟪u, x - (2 * ⟪u, x⟫ / ‖u‖ ^ 2) • u⟫ = -⟪u, x⟫ := by
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [hnorm]
      ring
    rw [hinner, mul_neg, neg_div, neg_smul, sub_neg_eq_add, sub_add_cancel]
  norm_map' x := by
    change ‖x - (2 * ⟪u, x⟫ / ‖u‖ ^ 2) • u‖ = ‖x‖
    have hnorm : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right, real_inner_comm x u]
    field_simp [hnorm]
    ring

/-- Explicit reflection formula `hyperplaneReflection u hu x = x - (2 * ⟪u, x⟫ / ‖u‖ ^ 2) • u`. -/
@[simp, grind =]
theorem hyperplaneReflection_apply (u : V) (hu : u ≠ 0) (x : V) :
    hyperplaneReflection u hu x = x - (2 * ⟪u, x⟫ / ‖u‖ ^ 2) • u := by rfl

/-- Agreement of `hyperplaneReflection u hu` with `Submodule.reflection (ℝ ∙ u)ᗮ`. -/
theorem hyperplaneReflection_eq_submodule_reflection (u : V) (hu : u ≠ 0) :
    hyperplaneReflection u hu = Submodule.reflection (ℝ ∙ u)ᗮ := by
  ext x
  rw [hyperplaneReflection_apply, Submodule.reflection_orthogonal_apply,
    Submodule.reflection_singleton_apply, neg_sub]
  simp only [two_smul, RCLike.ofReal_real_eq_id, id_eq]
  congr 1
  rw [← two_smul ℝ, smul_smul]
  congr 1
  ring

/-- Reflecting the normal vector `u` across `(ℝ ∙ u)ᗮ` yields `-u`. -/
@[grind =]
theorem hyperplaneReflection_apply_self (u : V) (hu : u ≠ 0) :
    hyperplaneReflection u hu u = -u := by
  rw [hyperplaneReflection_eq_submodule_reflection]
  exact Submodule.reflection_orthogonalComplement_singleton_eq_neg u

/-- Vectors orthogonal to `u` are fixed by `hyperplaneReflection u hu`. -/
theorem hyperplaneReflection_apply_of_inner_eq_zero {u x : V} (hu : u ≠ 0)
    (hux : ⟪u, x⟫ = 0) : hyperplaneReflection u hu x = x := by
  rw [hyperplaneReflection_apply, hux, mul_zero, zero_div, zero_smul, sub_zero]

/-- `hyperplaneReflection u hu` is involutive. -/
theorem hyperplaneReflection_involutive (u : V) (hu : u ≠ 0) :
    Function.Involutive (hyperplaneReflection u hu) := by
  rw [hyperplaneReflection_eq_submodule_reflection]
  exact Submodule.reflection_involutive _

/-- `hyperplaneReflection u hu` is its own inverse. -/
@[simp]
theorem hyperplaneReflection_symm (u : V) (hu : u ≠ 0) :
    (hyperplaneReflection u hu).symm = hyperplaneReflection u hu := by rfl

/-- Squaring `hyperplaneReflection u hu` gives the identity linear isometry. -/
@[simp]
theorem hyperplaneReflection_mul_self (u : V) (hu : u ≠ 0) :
    hyperplaneReflection u hu * hyperplaneReflection u hu = 1 :=
  LinearIsometryEquiv.ext fun x ↦ hyperplaneReflection_involutive u hu x

/-- A hyperplane reflection is never the identity linear isometry. -/
theorem hyperplaneReflection_ne_one (u : V) (hu : u ≠ 0) :
    hyperplaneReflection u hu ≠ 1 := by
  intro h
  have h1 := congrArg (fun f : V ≃ₗᵢ[ℝ] V ↦ f u) h
  rw [hyperplaneReflection_apply_self, LinearIsometryEquiv.coe_one, id_eq] at h1
  have h2 : (2 : ℝ) • u = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp h1.symm
  exact hu ((smul_eq_zero.mp h2).resolve_left two_ne_zero)

/-- Every linear hyperplane reflection has order `2`. -/
@[simp]
theorem orderOf_hyperplaneReflection (u : V) (hu : u ≠ 0) :
    orderOf (hyperplaneReflection u hu) = 2 :=
  orderOf_eq_prime (by rw [sq, hyperplaneReflection_mul_self]) (hyperplaneReflection_ne_one u hu)

/-- Affine hyperplane reflection across `p + (ℝ ∙ u)ᗮ` defined by
`x ↦ p + hyperplaneReflection u hu (x - p)`. -/
@[expose]
def affineReflection (p u : V) (hu : u ≠ 0) : V ≃ᵢ V where
  toFun x := p + hyperplaneReflection u hu (x - p)
  invFun x := p + hyperplaneReflection u hu (x - p)
  left_inv x := by
    simp only [add_sub_cancel_left]
    rw [hyperplaneReflection_involutive u hu (x - p), add_sub_cancel]
  right_inv x := by
    simp only [add_sub_cancel_left]
    rw [hyperplaneReflection_involutive u hu (x - p), add_sub_cancel]
  isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
    simp only [dist_eq_norm]
    have hsub : p + hyperplaneReflection u hu (x - p) - (p + hyperplaneReflection u hu (y - p)) =
        hyperplaneReflection u hu (x - y) := by
      rw [add_sub_add_left_eq_sub, ← map_sub, sub_sub_sub_cancel_right]
    rw [hsub, LinearIsometryEquiv.norm_map]

/-- Evaluation formula for `affineReflection`. -/
@[simp, grind =]
theorem affineReflection_apply (p u : V) (hu : u ≠ 0) (x : V) :
    affineReflection p u hu x = p + hyperplaneReflection u hu (x - p) := by rfl

/-- `affineReflection p u hu` is involutive. -/
theorem affineReflection_involutive (p u : V) (hu : u ≠ 0) :
    Function.Involutive (affineReflection p u hu) :=
  (affineReflection p u hu).left_inv

/-- `affineReflection p u hu` is its own inverse. -/
@[simp]
theorem affineReflection_symm (p u : V) (hu : u ≠ 0) :
    (affineReflection p u hu).symm = affineReflection p u hu := by rfl

/-- Squaring `affineReflection p u hu` gives the identity isometry. -/
@[simp]
theorem affineReflection_mul_self (p u : V) (hu : u ≠ 0) :
    affineReflection p u hu * affineReflection p u hu = 1 :=
  IsometryEquiv.ext fun x ↦ affineReflection_involutive p u hu x

/-- The rotational part of `affineReflection p u hu` is `hyperplaneReflection u hu`. -/
@[simp, grind =]
theorem isometryLinearPart_affineReflection (p u : V) (hu : u ≠ 0) :
    isometryLinearPart (affineReflection p u hu) = hyperplaneReflection u hu := by
  ext x
  rw [isometryLinearPart_apply, affineReflection_apply, affineReflection_apply,
    add_sub_add_left_eq_sub, ← map_sub, zero_sub, sub_neg_eq_add, sub_add_cancel]

/-- Every affine hyperplane reflection has order `2`. -/
@[simp]
theorem orderOf_affineReflection (p u : V) (hu : u ≠ 0) :
    orderOf (affineReflection p u hu) = 2 := by
  refine orderOf_eq_prime (by rw [sq, affineReflection_mul_self]) fun h ↦ ?_
  have hlin := congrArg isometryLinearPart h
  rw [isometryLinearPart_affineReflection, isometryLinearPart_one] at hlin
  exact hyperplaneReflection_ne_one u hu hlin

/-- A subgroup `W ≤ (V ≃ₗᵢ[ℝ] V)` is a linear reflection group if it is generated by a set of
linear hyperplane reflections. -/
def IsLinearReflectionGroup (W : Subgroup (V ≃ₗᵢ[ℝ] V)) : Prop :=
  ∃ S : Set (V ≃ₗᵢ[ℝ] V), (∀ r ∈ S, ∃ u hu, r = hyperplaneReflection u hu) ∧
    Subgroup.closure S = W

/-- Definitional characterization of `IsLinearReflectionGroup`. -/
theorem isLinearReflectionGroup_iff (W : Subgroup (V ≃ₗᵢ[ℝ] V)) :
    IsLinearReflectionGroup W ↔ ∃ S : Set (V ≃ₗᵢ[ℝ] V),
      (∀ r ∈ S, ∃ u hu, r = hyperplaneReflection u hu) ∧ Subgroup.closure S = W :=
  Iff.rfl

/-- A subgroup `Waff ≤ (V ≃ᵢ V)` is an affine reflection group if it is generated by a set of
affine hyperplane reflections. -/
def IsAffineReflectionGroup (Waff : Subgroup (V ≃ᵢ V)) : Prop :=
  ∃ S : Set (V ≃ᵢ V), (∀ r ∈ S, ∃ p u hu, r = affineReflection p u hu) ∧
    Subgroup.closure S = Waff

/-- Definitional characterization of `IsAffineReflectionGroup`. -/
theorem isAffineReflectionGroup_iff (Waff : Subgroup (V ≃ᵢ V)) :
    IsAffineReflectionGroup Waff ↔ ∃ S : Set (V ≃ᵢ V),
      (∀ r ∈ S, ∃ p u hu, r = affineReflection p u hu) ∧ Subgroup.closure S = Waff :=
  Iff.rfl

/-- The rotational image `Waff.map isometryLinearPart` of an affine reflection group is a linear
reflection group. -/
theorem IsAffineReflectionGroup.isLinearReflectionGroup_map {Waff : Subgroup (V ≃ᵢ V)}
    (hW : IsAffineReflectionGroup Waff) :
    IsLinearReflectionGroup (Waff.map isometryLinearPart) := by
  rcases hW with ⟨S, hS, hcl⟩
  refine ⟨isometryLinearPart '' S, ?_, ?_⟩
  · rintro _ ⟨r, hrS, rfl⟩
    rcases hS r hrS with ⟨p, u, hu, rfl⟩
    exact ⟨u, hu, isometryLinearPart_affineReflection p u hu⟩
  · rw [← MonoidHom.map_closure, hcl]

/-- Every nontrivial linear reflection group satisfies `2 ∣ Nat.card W`. -/
theorem two_dvd_natCard_of_isLinearReflectionGroup {W : Subgroup (V ≃ₗᵢ[ℝ] V)}
    [Nontrivial W] (hW : IsLinearReflectionGroup W) :
    2 ∣ Nat.card W := by
  rcases hW with ⟨S, hS, hcl⟩
  have hSne : S.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty.mp hempty, Subgroup.closure_empty] at hcl
    have : Subsingleton W := by rw [← hcl]; infer_instance
    exact false_of_nontrivial_of_subsingleton W
  rcases hSne with ⟨r, hrS⟩
  rcases hS r hrS with ⟨u, hu, rfl⟩
  have hrW : hyperplaneReflection u hu ∈ W := hcl ▸ Subgroup.subset_closure hrS
  have hord : orderOf (⟨hyperplaneReflection u hu, hrW⟩ : W) = 2 := by
    rw [Subgroup.orderOf_mk, orderOf_hyperplaneReflection]
  rw [← hord]
  exact orderOf_dvd_natCard _

end Reflections

/-! ### Isometric Action on `SphereSpace` and the Model Chamber -/

section ModelChamber

/-- Linear isometries of `EuclideanSpace ℝ (Fin (n + 1))` act on `SpaceForm.SphereSpace n c` via
`SpaceForm.SphereSpace.ofLinearIsometryEquiv`. -/
instance instMulActionLinearIsometryEquivSphereSpace (n : ℕ) (c : ℝ) :
    MulAction (EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
      (SpaceForm.SphereSpace n c) where
  smul e x := SpaceForm.SphereSpace.ofLinearIsometryEquiv e x
  one_smul x := SpaceForm.SphereSpace.ext (Subtype.ext (by
    change ((SpaceForm.SphereSpace.ofLinearIsometryEquiv 1 x).val :
      EuclideanSpace ℝ (Fin (n + 1))) = _
    rw [SpaceForm.SphereSpace.coe_val_ofLinearIsometryEquiv]
    rfl))
  mul_smul e₁ e₂ x := SpaceForm.SphereSpace.ext (Subtype.ext (by
    change ((SpaceForm.SphereSpace.ofLinearIsometryEquiv (e₁ * e₂) x).val :
      EuclideanSpace ℝ (Fin (n + 1))) =
      ((SpaceForm.SphereSpace.ofLinearIsometryEquiv e₁
        (SpaceForm.SphereSpace.ofLinearIsometryEquiv e₂ x)).val :
        EuclideanSpace ℝ (Fin (n + 1)))
    simp [SpaceForm.SphereSpace.coe_val_ofLinearIsometryEquiv]))

/-- Linear isometries act by isometries on `SpaceForm.SphereSpace n c`. -/
instance instIsIsometricSMulLinearIsometryEquivSphereSpace (n : ℕ) (c : ℝ) :
    IsIsometricSMul (EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
      (SpaceForm.SphereSpace n c) where
  isometry_smul e := (SpaceForm.SphereSpace.ofLinearIsometryEquiv e).isometry

/-- Any subgroup `W` of linear isometries acts by isometries on `SpaceForm.SphereSpace n c`. -/
instance instIsIsometricSMulSubgroupSphereSpace {n : ℕ} {c : ℝ}
    (W : Subgroup (EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))) :
    IsIsometricSMul W (SpaceForm.SphereSpace n c) where
  isometry_smul w := (SpaceForm.SphereSpace.ofLinearIsometryEquiv w.val).isometry

/-- Ambient vector formula for the action of a linear isometry on `SpaceForm.SphereSpace n c`. -/
@[simp, grind =]
theorem coe_val_smul_sphereSpace {n : ℕ} {c : ℝ}
    (e : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (x : SpaceForm.SphereSpace n c) :
    ((e • x).val : EuclideanSpace ℝ (Fin (n + 1))) =
      e (x.val : EuclideanSpace ℝ (Fin (n + 1))) :=
  SpaceForm.SphereSpace.coe_val_ofLinearIsometryEquiv e x

/-- Ambient vector formula for the action of a subgroup element on `SpaceForm.SphereSpace n c`. -/
@[simp, grind =]
theorem coe_val_subgroup_smul_sphereSpace {n : ℕ} {c : ℝ}
    {W : Subgroup (EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))}
    (w : W) (x : SpaceForm.SphereSpace n c) :
    ((w • x).val : EuclideanSpace ℝ (Fin (n + 1))) =
      w.val (x.val : EuclideanSpace ℝ (Fin (n + 1))) :=
  SpaceForm.SphereSpace.coe_val_ofLinearIsometryEquiv w.val x

/-- The spherical model chamber $\Delta_{\mathrm{mod}} = \mathbb{S}^n / W$, defined as the orbit
quotient of `SpaceForm.SphereSpace n 1` by `W`. -/
@[expose]
def ModelChamber {n : ℕ}
    (W : Subgroup (EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))) :
    Type :=
  MulAction.orbitRel.Quotient W (SpaceForm.SphereSpace n 1)

/-- For finite `W`, equip `ModelChamber W` with the orbital metric space structure via
`PaperLib.MulAction.orbitRelQuotientMetricSpace`. -/
noncomputable instance instMetricSpaceModelChamber {n : ℕ}
    (W : Subgroup (EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1))))
    [Finite W] : MetricSpace (ModelChamber W) :=
  let _ : TopologicalSpace W := ⊥
  have _ : DiscreteTopology W := ⟨rfl⟩
  have _ : CompactSpace W := Finite.compactSpace
  have _ : ContinuousSMul W (SpaceForm.SphereSpace n 1) :=
    ⟨continuous_prod_of_discrete_left.mpr fun w ↦ continuous_const_smul w⟩
  @PaperLib.MulAction.orbitRelQuotientMetricSpace W (SpaceForm.SphereSpace n 1) _ ⊥
    Finite.compactSpace _ _ ‹_› _

/-- Canonical quotient projection `SpaceForm.SphereSpace n 1 → ModelChamber W`. -/
@[expose]
def modelChamberProj {n : ℕ}
    (W : Subgroup (EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))) :
    SpaceForm.SphereSpace n 1 → ModelChamber W :=
  Quotient.mk (MulAction.orbitRel W (SpaceForm.SphereSpace n 1))

/-- Definitional unfolding of `modelChamberProj`. -/
theorem modelChamberProj_def {n : ℕ}
    (W : Subgroup (EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1))))
    (x : SpaceForm.SphereSpace n 1) :
    modelChamberProj W x =
      Quotient.mk (MulAction.orbitRel W (SpaceForm.SphereSpace n 1)) x := by rfl

/-- Two points on `SpaceForm.SphereSpace n 1` have the same projection in `ModelChamber W` iff
they lie in the same `W`-orbit. -/
@[simp, grind =]
theorem modelChamberProj_eq_iff {n : ℕ}
    (W : Subgroup (EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1))))
    {x y : SpaceForm.SphereSpace n 1} :
    modelChamberProj W x = modelChamberProj W y ↔ ∃ w : W, w • x = y := by
  refine ⟨fun h ↦ ?_, fun ⟨w, hw⟩ ↦ ?_⟩
  · exact Quotient.exact h.symm
  · rw [← hw]; exact (Quotient.sound (MulAction.mem_orbit x w)).symm

/-- `modelChamberProj W` is invariant under the action of `W`. -/
@[simp]
theorem modelChamberProj_smul {n : ℕ}
    (W : Subgroup (EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1))))
    (w : W) (x : SpaceForm.SphereSpace n 1) :
    modelChamberProj W (w • x) = modelChamberProj W x :=
  (modelChamberProj_eq_iff W).mpr ⟨w⁻¹, inv_smul_smul w x⟩

/-- `modelChamberProj W` is 1-Lipschitz with respect to the orbital metric when `[Finite W]`. -/
theorem dist_modelChamberProj_le {n : ℕ}
    (W : Subgroup (EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1))))
    [Finite W] (x y : SpaceForm.SphereSpace n 1) :
    dist (modelChamberProj W x) (modelChamberProj W y) ≤ dist x y := by
  let _ : TopologicalSpace W := ⊥
  have _ : DiscreteTopology W := ⟨rfl⟩
  have _ : CompactSpace W := Finite.compactSpace
  have _ : ContinuousSMul W (SpaceForm.SphereSpace n 1) :=
    ⟨continuous_prod_of_discrete_left.mpr fun w ↦ continuous_const_smul w⟩
  exact PaperLib.MulAction.orbitDist_mk_le_dist x y

/-- `modelChamberProj W` is continuous when `[Finite W]`. -/
theorem continuous_modelChamberProj {n : ℕ}
    (W : Subgroup (EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1))))
    [Finite W] : Continuous (modelChamberProj W) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ by
    simpa only [NNReal.coe_one, one_mul] using dist_modelChamberProj_le W x y).continuous

end ModelChamber

/-! ### Great-Circle Curves and Locally Unit-Speed Spherical Geodesics -/

section GreatCircles

/-- Unit-norm preservation for great-circle linear combinations `cos t • p + sin t • v` of
orthonormal vectors `p, v`. -/
theorem norm_cos_smul_add_sin_smul_eq_one {n : ℕ}
    (p v : EuclideanSpace ℝ (Fin (n + 1))) (hp : ‖p‖ = 1) (hv : ‖v‖ = 1)
    (hpv : ⟪p, v⟫ = 0) (t : ℝ) :
    ‖Real.cos t • p + Real.sin t • v‖ = 1 := by
  have hvp : ⟪v, p⟫ = 0 := by rwa [real_inner_comm]
  have hsq : ‖Real.cos t • p + Real.sin t • v‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right]
    simp only [real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hp, hv, hpv, hvp]
    nlinarith [Real.cos_sq_add_sin_sq t]
  nlinarith [norm_nonneg (Real.cos t • p + Real.sin t • v)]

/-- Parametrized unit-speed great circle `t ↦ cos t • p + sin t • v` in `SpaceForm.SphereSpace n 1`
for an orthonormal pair `p, v`. -/
def greatCircleCurve {n : ℕ} (p v : EuclideanSpace ℝ (Fin (n + 1)))
    (hp : ‖p‖ = 1) (hv : ‖v‖ = 1) (hpv : ⟪p, v⟫ = 0) :
    ℝ → SpaceForm.SphereSpace n 1 :=
  fun t ↦ ⟨⟨Real.cos t • p + Real.sin t • v,
    mem_sphere_zero_iff_norm.mpr (norm_cos_smul_add_sin_smul_eq_one p v hp hv hpv t)⟩⟩

/-- Definitional unfolding of `greatCircleCurve`. -/
theorem greatCircleCurve_def {n : ℕ} (p v : EuclideanSpace ℝ (Fin (n + 1)))
    (hp : ‖p‖ = 1) (hv : ‖v‖ = 1) (hpv : ⟪p, v⟫ = 0) (t : ℝ) :
    greatCircleCurve p v hp hv hpv t =
      ⟨⟨Real.cos t • p + Real.sin t • v,
        mem_sphere_zero_iff_norm.mpr (norm_cos_smul_add_sin_smul_eq_one p v hp hv hpv t)⟩⟩ := by rfl

/-- Ambient Euclidean coordinate evaluation of `greatCircleCurve`. -/
@[simp, grind =]
theorem coe_val_greatCircleCurve {n : ℕ} (p v : EuclideanSpace ℝ (Fin (n + 1)))
    (hp : ‖p‖ = 1) (hv : ‖v‖ = 1) (hpv : ⟪p, v⟫ = 0) (t : ℝ) :
    ((greatCircleCurve p v hp hv hpv t).val : EuclideanSpace ℝ (Fin (n + 1))) =
      Real.cos t • p + Real.sin t • v := by rfl

/-- Inner product of two points on the same `greatCircleCurve`. -/
theorem inner_greatCircleCurve {n : ℕ} (p v : EuclideanSpace ℝ (Fin (n + 1)))
    (hp : ‖p‖ = 1) (hv : ‖v‖ = 1) (hpv : ⟪p, v⟫ = 0) (s t : ℝ) :
    ⟪((greatCircleCurve p v hp hv hpv s).val : EuclideanSpace ℝ (Fin (n + 1))),
      ((greatCircleCurve p v hp hv hpv t).val : EuclideanSpace ℝ (Fin (n + 1)))⟫ =
      Real.cos (s - t) := by
  have hvp : ⟪v, p⟫ = 0 := by rwa [real_inner_comm]
  simp only [coe_val_greatCircleCurve, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_self_eq_norm_sq, hp, hv, hpv, hvp]
  rw [Real.cos_sub]
  ring

/-- Along a `greatCircleCurve`, the spherical distance between parameters with `|s - t| ≤ π`
equals `|s - t|`. -/
theorem dist_greatCircleCurve_of_abs_sub_le_pi {n : ℕ} (p v : EuclideanSpace ℝ (Fin (n + 1)))
    (hp : ‖p‖ = 1) (hv : ‖v‖ = 1) (hpv : ⟪p, v⟫ = 0) {s t : ℝ} (hst : |s - t| ≤ Real.pi) :
    dist (greatCircleCurve p v hp hv hpv s) (greatCircleCurve p v hp hv hpv t) = |s - t| := by
  rw [SpaceForm.SphereSpace.dist_eq_of_pos zero_lt_one, Real.sqrt_one, div_one,
    inner_greatCircleCurve, ← Real.cos_abs (s - t), Real.arccos_cos (abs_nonneg _) hst]

/-- A `greatCircleCurve` is `2π`-periodic. -/
theorem greatCircleCurve_add_two_pi {n : ℕ} (p v : EuclideanSpace ℝ (Fin (n + 1)))
    (hp : ‖p‖ = 1) (hv : ‖v‖ = 1) (hpv : ⟪p, v⟫ = 0) (t : ℝ) :
    greatCircleCurve p v hp hv hpv (t + 2 * Real.pi) = greatCircleCurve p v hp hv hpv t :=
  SpaceForm.SphereSpace.ext (Subtype.ext (by simp [Real.cos_add_two_pi, Real.sin_add_two_pi]))

/-- Linear isometries send a `greatCircleCurve` to another `greatCircleCurve`. -/
theorem smul_greatCircleCurve {n : ℕ}
    (e : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (p v : EuclideanSpace ℝ (Fin (n + 1))) (hp : ‖p‖ = 1) (hv : ‖v‖ = 1) (hpv : ⟪p, v⟫ = 0)
    (t : ℝ) :
    e • greatCircleCurve p v hp hv hpv t =
      greatCircleCurve (e p) (e v) (by simpa [e.norm_map] using hp)
        (by simpa [e.norm_map] using hv) (by simpa [e.inner_map_map] using hpv) t :=
  SpaceForm.SphereSpace.ext (Subtype.ext (by simp [map_add, map_smul]))

/-- Reparametrizing a `greatCircleCurve` by an additive shift `t ↦ t + a` yields another
`greatCircleCurve`. -/
theorem greatCircleCurve_add {n : ℕ} (p v : EuclideanSpace ℝ (Fin (n + 1)))
    (hp : ‖p‖ = 1) (hv : ‖v‖ = 1) (hpv : ⟪p, v⟫ = 0) (a : ℝ) :
    ∃ (p' v' : EuclideanSpace ℝ (Fin (n + 1))) (hp' : ‖p'‖ = 1) (hv' : ‖v'‖ = 1)
      (hpv' : ⟪p', v'⟫ = 0),
      ∀ t : ℝ, greatCircleCurve p v hp hv hpv (t + a) = greatCircleCurve p' v' hp' hv' hpv' t := by
  let p' : EuclideanSpace ℝ (Fin (n + 1)) := Real.cos a • p + Real.sin a • v
  let v' : EuclideanSpace ℝ (Fin (n + 1)) := -Real.sin a • p + Real.cos a • v
  have hp' : ‖p'‖ = 1 := norm_cos_smul_add_sin_smul_eq_one p v hp hv hpv a
  have hv' : ‖v'‖ = 1 := by
    have h := norm_cos_smul_add_sin_smul_eq_one p v hp hv hpv (a + Real.pi / 2)
    simpa [p', v', Real.cos_add_pi_div_two, Real.sin_add_pi_div_two] using h
  have hpv' : ⟪p', v'⟫ = 0 := by
    have hvp : ⟪v, p⟫ = 0 := by rwa [real_inner_comm]
    simp only [p', v', inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hp, hv, hpv, hvp]
    ring
  refine ⟨p', v', hp', hv', hpv', fun t ↦ SpaceForm.SphereSpace.ext (Subtype.ext ?_)⟩
  simp only [coe_val_greatCircleCurve, p', v', smul_add, smul_smul, Real.cos_add, Real.sin_add]
  module

/-- **Great-circle rigidity**: if two `greatCircleCurve`s agree on a nonempty open interval
`Ioo a b`, they agree for all `t : ℝ`. -/
theorem greatCircleCurve_eq_of_eqOn_Ioo {n : ℕ}
    {p₁ v₁ p₂ v₂ : EuclideanSpace ℝ (Fin (n + 1))}
    {hp₁ : ‖p₁‖ = 1} {hv₁ : ‖v₁‖ = 1} {hpv₁ : ⟪p₁, v₁⟫ = 0}
    {hp₂ : ‖p₂‖ = 1} {hv₂ : ‖v₂‖ = 1} {hpv₂ : ⟪p₂, v₂⟫ = 0}
    {a b : ℝ} (hab : a < b)
    (heq : EqOn (greatCircleCurve p₁ v₁ hp₁ hv₁ hpv₁) (greatCircleCurve p₂ v₂ hp₂ hv₂ hpv₂)
      (Ioo a b)) :
    ∀ t : ℝ, greatCircleCurve p₁ v₁ hp₁ hv₁ hpv₁ t = greatCircleCurve p₂ v₂ hp₂ hv₂ hpv₂ t := by
  let t₀ : ℝ := (a + b) / 2
  let δ : ℝ := min ((b - a) / 4) 1
  let t₁ : ℝ := t₀ + δ
  have hδpos : 0 < δ := lt_min (by linarith) one_pos
  have hδpi : δ < Real.pi := (min_le_right _ _).trans_lt (by linarith [Real.two_le_pi])
  have ht₀mem : t₀ ∈ Ioo a b := by dsimp only [t₀]; exact ⟨by linarith, by linarith⟩
  have ht₁mem : t₁ ∈ Ioo a b := by
    dsimp only [t₁, t₀]
    have : δ ≤ (b - a) / 4 := min_le_left _ _
    exact ⟨by linarith, by linarith⟩
  have h0 : Real.cos t₀ • (p₁ - p₂) + Real.sin t₀ • (v₁ - v₂) = 0 := by
    have hval := congrArg (fun x : SpaceForm.SphereSpace n 1 ↦
      (x.val : EuclideanSpace ℝ (Fin (n + 1)))) (heq ht₀mem)
    simp only [coe_val_greatCircleCurve] at hval
    rw [smul_sub, smul_sub, sub_add_sub_comm, sub_eq_zero]
    exact hval
  have h1 : Real.cos t₁ • (p₁ - p₂) + Real.sin t₁ • (v₁ - v₂) = 0 := by
    have hval := congrArg (fun x : SpaceForm.SphereSpace n 1 ↦
      (x.val : EuclideanSpace ℝ (Fin (n + 1)))) (heq ht₁mem)
    simp only [coe_val_greatCircleCurve] at hval
    rw [smul_sub, smul_sub, sub_add_sub_comm, sub_eq_zero]
    exact hval
  have hsin : Real.sin (t₁ - t₀) ≠ 0 := by
    rw [show t₁ - t₀ = δ by simp [t₁]]
    exact (Real.sin_pos_of_pos_of_lt_pi hδpos hδpi).ne'
  have hp_eq : p₁ = p₂ := by
    have hdiff := congrArg₂ (· - ·) (congrArg (Real.sin t₁ • ·) h0) (congrArg (Real.sin t₀ • ·) h1)
    simp only [smul_add, smul_smul, smul_zero, sub_zero] at hdiff
    have hsimp : Real.sin (t₁ - t₀) • (p₁ - p₂) = 0 := by rw [← hdiff, Real.sin_sub]; module
    rw [← sub_eq_zero]
    exact (smul_eq_zero.mp hsimp).resolve_left hsin
  have hv_eq : v₁ = v₂ := by
    have hdiff := congrArg₂ (· - ·) (congrArg (Real.cos t₀ • ·) h1) (congrArg (Real.cos t₁ • ·) h0)
    simp only [smul_add, smul_smul, smul_zero, sub_zero] at hdiff
    have hsimp : Real.sin (t₁ - t₀) • (v₁ - v₂) = 0 := by rw [← hdiff, Real.sin_sub]; module
    rw [← sub_eq_zero]
    exact (smul_eq_zero.mp hsimp).resolve_left hsin
  subst hp_eq hv_eq
  intro t
  rfl

/-- A curve `γ : ℝ → X` into a pseudometric space is locally unit-speed on `s : Set ℝ` if every
`x ∈ s` has a neighborhood on which `γ` is isometric on `s`. -/
def IsUnitSpeedOn {X : Type*} [PseudoMetricSpace X] (γ : ℝ → X) (s : Set ℝ) : Prop :=
  ∀ x ∈ s, ∃ δ > 0, ∀ t₁ ∈ s, ∀ t₂ ∈ s,
    |t₁ - x| < δ → |t₂ - x| < δ → dist (γ t₁) (γ t₂) = |t₁ - t₂|

/-- Definitional characterization of `IsUnitSpeedOn`. -/
theorem isUnitSpeedOn_iff {X : Type*} [PseudoMetricSpace X] (γ : ℝ → X) (s : Set ℝ) :
    IsUnitSpeedOn γ s ↔ ∀ x ∈ s, ∃ δ > 0, ∀ t₁ ∈ s, ∀ t₂ ∈ s,
      |t₁ - x| < δ → |t₂ - x| < δ → dist (γ t₁) (γ t₂) = |t₁ - t₂| :=
  Iff.rfl

/-- Every `greatCircleCurve` is locally unit-speed on any subset `s : Set ℝ`. -/
theorem isUnitSpeedOn_greatCircleCurve {n : ℕ} (p v : EuclideanSpace ℝ (Fin (n + 1)))
    (hp : ‖p‖ = 1) (hv : ‖v‖ = 1) (hpv : ⟪p, v⟫ = 0) (s : Set ℝ) :
    IsUnitSpeedOn (greatCircleCurve p v hp hv hpv) s := fun x _ ↦
  ⟨Real.pi / 2, half_pos Real.pi_pos, fun t₁ _ t₂ _ ht₁ ht₂ ↦
    dist_greatCircleCurve_of_abs_sub_le_pi p v hp hv hpv (by
      have htri : |t₁ - t₂| ≤ |t₁ - x| + |t₂ - x| := by
        rw [show t₁ - t₂ = (t₁ - x) - (t₂ - x) by ring]
        exact abs_sub _ _
      linarith)⟩

private lemma sphere_midpoint_collinear_on_greatCircle {n : ℕ}
    {x y z : EuclideanSpace ℝ (Fin (n + 1))} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1)
    {θ₁ θ₂ : ℝ} (hLpos : 0 < θ₁ + θ₂) (hLlt : θ₁ + θ₂ < Real.pi)
    (hxy : ⟪x, y⟫ = Real.cos θ₁) (hyz : ⟪y, z⟫ = Real.cos θ₂)
    (hxz : ⟪x, z⟫ = Real.cos (θ₁ + θ₂)) :
    y = (Real.sin θ₂ / Real.sin (θ₁ + θ₂)) • x +
      (Real.sin θ₁ / Real.sin (θ₁ + θ₂)) • z := by
  have hsinL : Real.sin (θ₁ + θ₂) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hLpos hLlt).ne'
  set α := Real.sin θ₂ / Real.sin (θ₁ + θ₂)
  set β := Real.sin θ₁ / Real.sin (θ₁ + θ₂)
  have hy_inner : ⟪y, α • x + β • z⟫ = 1 := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm x y,
      hxy, hyz]
    dsimp only [α, β]
    rw [show Real.sin θ₂ / Real.sin (θ₁ + θ₂) * Real.cos θ₁ +
        Real.sin θ₁ / Real.sin (θ₁ + θ₂) * Real.cos θ₂ =
        (Real.sin θ₁ * Real.cos θ₂ + Real.cos θ₁ * Real.sin θ₂) / Real.sin (θ₁ + θ₂) by ring,
      ← Real.sin_add, div_self hsinL]
  have hw_sq : ‖α • x + β • z‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right]
    simp only [real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hx, hz, real_inner_comm x z, hxz]
    dsimp only [α, β]
    have htrig : Real.sin θ₂ ^ 2 + Real.sin θ₁ ^ 2 +
        2 * Real.sin θ₁ * Real.sin θ₂ * Real.cos (θ₁ + θ₂) = Real.sin (θ₁ + θ₂) ^ 2 := by
      rw [Real.cos_add, Real.sin_add]
      nlinarith [Real.cos_sq_add_sin_sq θ₁, Real.cos_sq_add_sin_sq θ₂]
    field_simp [hsinL]
    nlinarith
  have hdiff : ‖y - (α • x + β • z)‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, hy, hy_inner, hw_sq]; ring
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff))

private lemma eq_greatCircleCurve_of_isometryOn_Icc {n : ℕ}
    {c : ℝ → SpaceForm.SphereSpace n 1} {s w : ℝ} (hsw : s < w) (hswpi : w - s < Real.pi)
    (hiso : ∀ t₁ ∈ Icc s w, ∀ t₂ ∈ Icc s w, dist (c t₁) (c t₂) = |t₁ - t₂|) :
    ∃ (p q : EuclideanSpace ℝ (Fin (n + 1))) (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
      (hpq : ⟪p, q⟫ = 0), ∀ t ∈ Icc s w, c t = greatCircleCurve p q hp hq hpq t := by
  let L : ℝ := w - s
  have hLpos : 0 < L := sub_pos.mpr hsw
  have hsinL_pos : 0 < Real.sin L := Real.sin_pos_of_pos_of_lt_pi hLpos hswpi
  have hs_mem : s ∈ Icc s w := ⟨le_rfl, hsw.le⟩
  have hw_mem : w ∈ Icc s w := ⟨hsw.le, le_rfl⟩
  let x₀ : EuclideanSpace ℝ (Fin (n + 1)) := (c s).val
  let z₀ : EuclideanSpace ℝ (Fin (n + 1)) := (c w).val
  have hx₀ : ‖x₀‖ = 1 := (c s).norm_val
  have hz₀ : ‖z₀‖ = 1 := (c w).norm_val
  have hxz_inner : ⟪x₀, z₀⟫ = Real.cos L := by
    have hcos := SpaceForm.SphereSpace.cos_sqrt_mul_dist zero_lt_one (c s) (c w)
    rw [Real.sqrt_one, one_mul, hiso s hs_mem w hw_mem,
      abs_of_neg (by linarith : s - w < 0), neg_sub] at hcos
    exact hcos.symm
  let q₀ : EuclideanSpace ℝ (Fin (n + 1)) := (Real.sin L)⁻¹ • (z₀ - Real.cos L • x₀)
  have hq₀_norm : ‖q₀‖ = 1 := by
    have hsq : ‖q₀‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      dsimp only [q₀]
      simp only [real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right]
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hx₀, hz₀,
        real_inner_comm x₀ z₀, hxz_inner]
      have hsc := Real.cos_sq_add_sin_sq L
      field_simp [hsinL_pos.ne']
      nlinarith
    nlinarith [norm_nonneg q₀]
  have hxq₀ : ⟪x₀, q₀⟫ = 0 := by
    dsimp only [q₀]
    rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hx₀, hxz_inner]
    ring
  have hz₀_eq : z₀ = Real.cos L • x₀ + Real.sin L • q₀ := by
    dsimp only [q₀]
    rw [smul_smul, mul_inv_cancel₀ hsinL_pos.ne', one_smul, add_sub_cancel]
  have h_Icc : ∀ t ∈ Icc s w, c t = greatCircleCurve x₀ q₀ hx₀ hq₀_norm hxq₀ (t - s) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | hst
    · exact SpaceForm.SphereSpace.ext (Subtype.ext (by simp [x₀]))
    rcases eq_or_lt_of_le ht.2 with rfl | htw
    · exact SpaceForm.SphereSpace.ext (Subtype.ext (by simpa [L] using hz₀_eq))
    have hxy : ⟪x₀, ((c t).val : EuclideanSpace ℝ (Fin (n + 1)))⟫ = Real.cos (t - s) := by
      have hcos := SpaceForm.SphereSpace.cos_sqrt_mul_dist zero_lt_one (c s) (c t)
      rw [Real.sqrt_one, one_mul, hiso s hs_mem t ht,
        abs_of_neg (by linarith : s - t < 0), neg_sub] at hcos
      exact hcos.symm
    have hyz : ⟪((c t).val : EuclideanSpace ℝ (Fin (n + 1))), z₀⟫ = Real.cos (w - t) := by
      have hcos := SpaceForm.SphereSpace.cos_sqrt_mul_dist zero_lt_one (c t) (c w)
      rw [Real.sqrt_one, one_mul, hiso t ht w hw_mem,
        abs_of_neg (by linarith : t - w < 0), neg_sub] at hcos
      exact hcos.symm
    have hy_eq := sphere_midpoint_collinear_on_greatCircle hx₀ (c t).norm_val hz₀
      (by linarith : 0 < (t - s) + (w - t)) (by linarith : (t - s) + (w - t) < Real.pi)
      hxy hyz (by rw [show (t - s) + (w - t) = L by ring]; exact hxz_inner)
    rw [show (t - s) + (w - t) = L by ring, show w - t = L - (t - s) by ring,
      hz₀_eq] at hy_eq
    refine SpaceForm.SphereSpace.ext (Subtype.ext ?_)
    rw [coe_val_greatCircleCurve, hy_eq, smul_add, smul_smul, smul_smul]
    have h1 : Real.sin (L - (t - s)) / Real.sin L +
        Real.sin (t - s) / Real.sin L * Real.cos L = Real.cos (t - s) := by
      rw [Real.sin_sub]; field_simp [hsinL_pos.ne']; ring
    have h2 : Real.sin (t - s) / Real.sin L * Real.sin L = Real.sin (t - s) := by
      field_simp [hsinL_pos.ne']
    rw [← add_assoc, ← add_smul, h1, h2]
  obtain ⟨p, q, hp, hq, hpq, hshift⟩ := greatCircleCurve_add x₀ q₀ hx₀ hq₀_norm hxq₀ (-s)
  exact ⟨p, q, hp, hq, hpq, fun t ht ↦ by
    rw [h_Icc t ht, show t - s = t + (-s) by ring]
    exact hshift t⟩

private lemma eq_greatCircleCurve_of_isometryOn_Ioo {n : ℕ}
    {c : ℝ → SpaceForm.SphereSpace n 1} {u v : ℝ} (huv : u < v) (huvpi : v - u < Real.pi)
    (hiso : ∀ t₁ ∈ Ioo u v, ∀ t₂ ∈ Ioo u v, dist (c t₁) (c t₂) = |t₁ - t₂|) :
    ∃ (p q : EuclideanSpace ℝ (Fin (n + 1))) (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
      (hpq : ⟪p, q⟫ = 0), ∀ t ∈ Ioo u v, c t = greatCircleCurve p q hp hq hpq t := by
  let s₀ : ℝ := u + (v - u) / 4
  let w₀ : ℝ := v - (v - u) / 4
  have hs₀w₀ : s₀ < w₀ := by dsimp [s₀, w₀]; linarith
  have hsub₀ : Icc s₀ w₀ ⊆ Ioo u v := fun r hr ↦
    ⟨by dsimp [s₀] at hr; linarith [hr.1], by dsimp [w₀] at hr; linarith [hr.2]⟩
  obtain ⟨p, q, hp, hq, hpq, heq₀⟩ := eq_greatCircleCurve_of_isometryOn_Icc hs₀w₀
    (by dsimp [s₀, w₀]; linarith) fun t₁ ht₁ t₂ ht₂ ↦ hiso t₁ (hsub₀ ht₁) t₂ (hsub₀ ht₂)
  refine ⟨p, q, hp, hq, hpq, fun t ht ↦ ?_⟩
  rcases le_or_gt t s₀ with ht_left | ht_gt
  · have hsub₁ : Icc t w₀ ⊆ Ioo u v := fun r hr ↦
      ⟨by linarith [ht.1, hr.1], by dsimp [w₀] at hr; linarith [hr.2]⟩
    obtain ⟨p₁, q₁, hp₁, hq₁, hpq₁, heq₁⟩ := eq_greatCircleCurve_of_isometryOn_Icc
      (lt_of_le_of_lt ht_left hs₀w₀) (by dsimp [w₀]; linarith [ht.1])
      fun t₁ ht₁ t₂ ht₂ ↦ hiso t₁ (hsub₁ ht₁) t₂ (hsub₁ ht₂)
    have hglob := greatCircleCurve_eq_of_eqOn_Ioo (p₁ := p₁) (v₁ := q₁) (p₂ := p) (v₂ := q)
      hs₀w₀ fun r hr ↦ by
      rw [← heq₁ r ⟨ht_left.trans hr.1.le, hr.2.le⟩, heq₀ r ⟨hr.1.le, hr.2.le⟩]
    rw [heq₁ t ⟨le_rfl, ht_left.trans hs₀w₀.le⟩, hglob t]
  · rcases le_or_gt w₀ t with ht_right | ht_lt
    · have hsub₁ : Icc s₀ t ⊆ Ioo u v := fun r hr ↦
        ⟨by dsimp [s₀] at hr; linarith [hr.1], by linarith [ht.2, hr.2]⟩
      obtain ⟨p₁, q₁, hp₁, hq₁, hpq₁, heq₁⟩ := eq_greatCircleCurve_of_isometryOn_Icc
        (lt_of_lt_of_le hs₀w₀ ht_right) (by dsimp [s₀]; linarith [ht.2])
        fun t₁ ht₁ t₂ ht₂ ↦ hiso t₁ (hsub₁ ht₁) t₂ (hsub₁ ht₂)
      have hglob := greatCircleCurve_eq_of_eqOn_Ioo (p₁ := p₁) (v₁ := q₁) (p₂ := p) (v₂ := q)
        hs₀w₀ fun r hr ↦ by
        rw [← heq₁ r ⟨hr.1.le, hr.2.le.trans ht_right⟩, heq₀ r ⟨hr.1.le, hr.2.le⟩]
      rw [heq₁ t ⟨hs₀w₀.le.trans ht_right, le_rfl⟩, hglob t]
    · exact heq₀ t ⟨ht_gt.le, ht_lt.le⟩

/-- **Classification of locally unit-speed spherical geodesics**: every curve
`cLift : ℝ → SpaceForm.SphereSpace n 1` that is locally unit-speed on a nonempty open interval
`Ioo a b` agrees on `Ioo a b` with a single `greatCircleCurve`. -/
theorem eq_greatCircleCurve_of_isUnitSpeedOn {n : ℕ} {cLift : ℝ → SpaceForm.SphereSpace n 1}
    {a b : ℝ} (hab : a < b) (hc : IsUnitSpeedOn cLift (Ioo a b)) :
    ∃ (p v : EuclideanSpace ℝ (Fin (n + 1))) (hp : ‖p‖ = 1) (hv : ‖v‖ = 1)
      (hpv : ⟪p, v⟫ = 0), ∀ t ∈ Ioo a b, cLift t = greatCircleCurve p v hp hv hpv t := by
  have hloc : ∀ x ∈ Ioo a b, ∃ u v, x ∈ Ioo u v ∧ Ioo u v ⊆ Ioo a b ∧
      ∃ (p q : EuclideanSpace ℝ (Fin (n + 1))) (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
        (hpq : ⟪p, q⟫ = 0), ∀ t ∈ Ioo u v, cLift t = greatCircleCurve p q hp hq hpq t := by
    intro x hx
    obtain ⟨δ, hδ, hiso⟩ := hc x hx
    let δ' := min (min δ (Real.pi / 4)) (min (x - a) (b - x))
    have hδ'pos : 0 < δ' := lt_min (lt_min hδ (by linarith [Real.pi_pos]))
      (lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2))
    have hδ'δ : δ' ≤ δ := (min_le_left (min δ (Real.pi / 4)) (min (x - a) (b - x))).trans
      (min_le_left δ (Real.pi / 4))
    have hδ'a : δ' ≤ x - a := (min_le_right (min δ (Real.pi / 4)) (min (x - a) (b - x))).trans
      (min_le_left (x - a) (b - x))
    have hδ'b : δ' ≤ b - x := (min_le_right (min δ (Real.pi / 4)) (min (x - a) (b - x))).trans
      (min_le_right (x - a) (b - x))
    have hsub : Ioo (x - δ') (x + δ') ⊆ Ioo a b := fun t ht ↦
      ⟨by linarith [ht.1, hδ'a], by linarith [ht.2, hδ'b]⟩
    have hiso' : ∀ t₁ ∈ Ioo (x - δ') (x + δ'), ∀ t₂ ∈ Ioo (x - δ') (x + δ'),
        dist (cLift t₁) (cLift t₂) = |t₁ - t₂| := fun t₁ ht₁ t₂ ht₂ ↦
      hiso t₁ (hsub ht₁) t₂ (hsub ht₂)
        (abs_sub_lt_iff.mpr ⟨by linarith [ht₁.2, hδ'δ], by linarith [ht₁.1, hδ'δ]⟩)
        (abs_sub_lt_iff.mpr ⟨by linarith [ht₂.2, hδ'δ], by linarith [ht₂.1, hδ'δ]⟩)
    obtain ⟨p, q, hp, hq, hpq, heq⟩ := eq_greatCircleCurve_of_isometryOn_Ioo
      (by linarith) (by
        have hpi4 : δ' ≤ Real.pi / 4 :=
          (min_le_left (min δ (Real.pi / 4)) (min (x - a) (b - x))).trans
            (min_le_right δ (Real.pi / 4))
        linarith [Real.pi_pos, hpi4]) hiso'
    exact ⟨x - δ', x + δ', ⟨by linarith, by linarith⟩, hsub, p, q, hp, hq, hpq, heq⟩
  let x₀ : ℝ := (a + b) / 2
  have hx₀_ab : x₀ ∈ Ioo a b := by dsimp only [x₀]; exact ⟨by linarith, by linarith⟩
  obtain ⟨u₀, v₀, hx₀, _, p₀, q₀, hp₀, hq₀, hpq₀, heq₀⟩ := hloc x₀ hx₀_ab
  let γ₀ := greatCircleCurve p₀ q₀ hp₀ hq₀ hpq₀
  let U : Set ℝ := {t ∈ Ioo a b | ∃ u v, t ∈ Ioo u v ∧ EqOn cLift γ₀ (Ioo u v)}
  have hU_open : IsOpen U := isOpen_iff_forall_mem_open.mpr fun t ⟨ht_ab, u, v, ht_uv, hEq⟩ ↦
    ⟨Ioo a b ∩ Ioo u v, fun _ hs ↦ ⟨hs.1, u, v, hs.2, hEq⟩,
      isOpen_Ioo.inter isOpen_Ioo, ht_ab, ht_uv⟩
  have hUc_open : IsOpen (Ioo a b \ U) := isOpen_iff_forall_mem_open.mpr fun t ⟨ht_ab, ht_notU⟩ ↦ by
    obtain ⟨u, v, ht_uv, hsub, p, q, hp, hq, hpq, hEq⟩ := hloc t ht_ab
    refine ⟨Ioo u v, fun s hs ↦ ⟨hsub hs, fun hsU ↦ ?_⟩, isOpen_Ioo, ht_uv⟩
    rcases hsU with ⟨_, u', v', hs_uv', hEq'⟩
    have hI_nonempty : (Ioo u v ∩ Ioo u' v').Nonempty := ⟨s, hs, hs_uv'⟩
    rw [Ioo_inter_Ioo] at hI_nonempty
    obtain ⟨t', ht'⟩ := hI_nonempty
    have hglob := greatCircleCurve_eq_of_eqOn_Ioo (p₁ := p) (v₁ := q) (p₂ := p₀) (v₂ := q₀)
      (ht'.1.trans ht'.2) fun r hr ↦ by
      rw [Ioo_inter_Ioo.symm] at hr
      exact (hEq r hr.1).symm.trans (hEq' hr.2)
    exact ht_notU ⟨ht_ab, u, v, ht_uv, fun r hr ↦ (hEq r hr).trans (hglob r)⟩
  have h_all : Ioo a b ⊆ U := isPreconnected_Ioo.subset_left_of_subset_union hU_open hUc_open
    (Set.disjoint_left.mpr fun _ hxU hxUc ↦ hxUc.2 hxU)
    (fun t ht ↦ by by_cases h : t ∈ U <;> [exact Or.inl h; exact Or.inr ⟨ht, h⟩])
    ⟨x₀, hx₀_ab, ⟨hx₀_ab, u₀, v₀, hx₀, heq₀⟩⟩
  refine ⟨p₀, q₀, hp₀, hq₀, hpq₀, fun t ht ↦ ?_⟩
  rcases h_all ht with ⟨_, u, v, ht_uv, hEq⟩
  exact hEq ht_uv

end GreatCircles

/-! ### Spherical Billiards and Period Quantization -/

section Billiards

variable {n : ℕ}
  {W : Subgroup (EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))}

/-- A curve `c : ℝ → ModelChamber W` is a billiards path if around every parameter `x : ℝ`, it
locally lifts to a locally unit-speed geodesic `cLift : ℝ → SpaceForm.SphereSpace n 1`. -/
def IsBilliardsPath (c : ℝ → ModelChamber W) : Prop :=
  ∀ x : ℝ, ∃ a b : ℝ, x ∈ Ioo a b ∧ ∃ cLift : ℝ → SpaceForm.SphereSpace n 1,
    IsUnitSpeedOn cLift (Ioo a b) ∧ ∀ t ∈ Ioo a b, c t = modelChamberProj W (cLift t)

/-- Definitional characterization of `IsBilliardsPath`. -/
theorem isBilliardsPath_iff (c : ℝ → ModelChamber W) :
    IsBilliardsPath c ↔ ∀ x : ℝ, ∃ a b : ℝ, x ∈ Ioo a b ∧
      ∃ cLift : ℝ → SpaceForm.SphereSpace n 1,
        IsUnitSpeedOn cLift (Ioo a b) ∧ ∀ t ∈ Ioo a b, c t = modelChamberProj W (cLift t) :=
  Iff.rfl

/-- Any projected `greatCircleCurve` is a billiards path in `ModelChamber W`. -/
theorem isBilliardsPath_of_greatCircleCurve
    (p v : EuclideanSpace ℝ (Fin (n + 1))) (hp : ‖p‖ = 1) (hv : ‖v‖ = 1) (hpv : ⟪p, v⟫ = 0) :
    IsBilliardsPath (fun t ↦ modelChamberProj W (greatCircleCurve p v hp hv hpv t)) := fun x ↦
  ⟨x - 1, x + 1, ⟨by linarith, by linarith⟩, greatCircleCurve p v hp hv hpv,
    isUnitSpeedOn_greatCircleCurve p v hp hv hpv _, fun _ _ ↦ rfl⟩

/-- A curve `c : ℝ → ModelChamber W` is a closed billiards path of period `lam` if `0 < lam`,
`c` is a billiards path, `c` is `lam`-periodic, and `lam` is minimal positive among periods. -/
def IsClosedBilliardsPath (c : ℝ → ModelChamber W) (lam : ℝ) : Prop :=
  0 < lam ∧ IsBilliardsPath c ∧ (∀ x : ℝ, c (x + lam) = c x) ∧
    (∀ lam' ∈ Ioo 0 lam, ¬ ∀ x : ℝ, c (x + lam') = c x)

/-- Definitional characterization of `IsClosedBilliardsPath`. -/
theorem isClosedBilliardsPath_iff (c : ℝ → ModelChamber W) (lam : ℝ) :
    IsClosedBilliardsPath c lam ↔
      0 < lam ∧ IsBilliardsPath c ∧ (∀ x : ℝ, c (x + lam) = c x) ∧
        (∀ lam' ∈ Ioo 0 lam, ¬ ∀ x : ℝ, c (x + lam') = c x) :=
  Iff.rfl

private lemma exists_mem_open_diff_biUnion_closed_of_empty_interior {α : Type*} [Finite α]
    {E : α → Set ℝ} (hclosed : ∀ a, IsClosed (E a)) (hempty : ∀ a, interior (E a) = ∅)
    {U : Set ℝ} (hUopen : IsOpen U) (hUne : U.Nonempty) :
    (U \ ⋃ a : α, E a).Nonempty := by
  classical
  have _ : Fintype α := Fintype.ofFinite α
  have hgen : ∀ t : Finset α, (U \ ⋃ a ∈ t, E a).Nonempty := by
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using hUne
    | @insert a t _ ih =>
      let V : Set ℝ := U \ ⋃ b ∈ t, E b
      have hVopen : IsOpen V :=
        hUopen.sdiff (isClosed_biUnion_finset fun b _ ↦ hclosed b)
      have hnot : ¬ V ⊆ E a := fun hsub ↦ by
        have hinter : V ⊆ interior (E a) := interior_maximal hsub hVopen
        rw [hempty a, subset_empty_iff] at hinter
        exact ih.ne_empty hinter
      rcases Set.not_subset.mp hnot with ⟨x, hxV, hxnot⟩
      refine ⟨x, ?_⟩
      simpa [V, Finset.biUnion_insert, Set.mem_sdiff, Set.mem_union] using
        ⟨hxV.1, hxnot, fun b hb hxb ↦ hxV.2 (mem_biUnion hb hxb)⟩
  simpa using hgen Finset.univ

/-- **Orbit gluing lemma**: if two `greatCircleCurve`s have equal projections to
`ModelChamber W` (with `[Finite W]`) on a nonempty open interval `Ioo a b`, then they differ
globally by a single group element `w : W`. -/
theorem eq_smul_of_modelChamberProj_eqOn_Ioo [Finite W]
    {p₁ v₁ p₂ v₂ : EuclideanSpace ℝ (Fin (n + 1))}
    {hp₁ : ‖p₁‖ = 1} {hv₁ : ‖v₁‖ = 1} {hpv₁ : ⟪p₁, v₁⟫ = 0}
    {hp₂ : ‖p₂‖ = 1} {hv₂ : ‖v₂‖ = 1} {hpv₂ : ⟪p₂, v₂⟫ = 0}
    {a b : ℝ} (hab : a < b)
    (heq : ∀ t ∈ Ioo a b,
      modelChamberProj W (greatCircleCurve p₁ v₁ hp₁ hv₁ hpv₁ t) =
        modelChamberProj W (greatCircleCurve p₂ v₂ hp₂ hv₂ hpv₂ t)) :
    ∃ w : W, ∀ t : ℝ,
      greatCircleCurve p₂ v₂ hp₂ hv₂ hpv₂ t = w • greatCircleCurve p₁ v₁ hp₁ hv₁ hpv₁ t := by
  let γ₁ := greatCircleCurve p₁ v₁ hp₁ hv₁ hpv₁
  let γ₂ := greatCircleCurve p₂ v₂ hp₂ hv₂ hpv₂
  let E : W → Set ℝ := fun w ↦ {t : ℝ | γ₂ t = w • γ₁ t}
  have hcont : ∀ (p v : EuclideanSpace ℝ (Fin (n + 1))) (hp : ‖p‖ = 1) (hv : ‖v‖ = 1)
      (hpv : ⟪p, v⟫ = 0), Continuous (greatCircleCurve p v hp hv hpv) := fun p v hp hv hpv ↦ by
    have hfun : (fun t : ℝ ↦ (SpaceForm.SphereSpace.toSphereHomeomorph n 1).symm
        ⟨Real.cos t • p + Real.sin t • v,
          mem_sphere_zero_iff_norm.mpr (norm_cos_smul_add_sin_smul_eq_one p v hp hv hpv t)⟩) =
        greatCircleCurve p v hp hv hpv := funext fun t ↦ by
      rw [SpaceForm.SphereSpace.toSphereHomeomorph_symm_apply, greatCircleCurve_def]
    rw [← hfun]
    exact (SpaceForm.SphereSpace.toSphereHomeomorph n 1).symm.continuous.comp
      (Continuous.subtype_mk
        (Continuous.add (Real.continuous_cos.smul continuous_const)
          (Real.continuous_sin.smul continuous_const))
        fun t ↦ mem_sphere_zero_iff_norm.mpr (norm_cos_smul_add_sin_smul_eq_one p v hp hv hpv t))
  have hclosed : ∀ w : W, IsClosed (E w) := fun w ↦
    isClosed_eq (hcont _ _ _ _ _) ((continuous_const_smul w).comp (hcont _ _ _ _ _))
  have hcov : Ioo a b ⊆ ⋃ w : W, E w := fun t ht ↦ by
    obtain ⟨w, hw⟩ := (modelChamberProj_eq_iff W).mp (heq t ht)
    exact mem_iUnion.mpr ⟨w, hw.symm⟩
  have hne_int : ∃ w : W, (interior (E w)).Nonempty := by
    by_contra hnone
    push Not at hnone
    obtain ⟨t, htU, htnot⟩ := exists_mem_open_diff_biUnion_closed_of_empty_interior
      hclosed hnone (U := Ioo a b) isOpen_Ioo ⟨(a + b) / 2, by linarith, by linarith⟩
    exact htnot (hcov htU)
  rcases hne_int with ⟨w, t₀, ht₀⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior t₀ ht₀
  refine ⟨w, ?_⟩
  have heq_on : EqOn γ₂ (fun t ↦
      greatCircleCurve (w.val p₁) (w.val v₁) (by simpa [w.val.norm_map] using hp₁)
        (by simpa [w.val.norm_map] using hv₁) (by simpa [w.val.inner_map_map] using hpv₁) t)
      (Ioo (t₀ - ε) (t₀ + ε)) := fun t ht ↦ by
    have ht_int : t ∈ interior (E w) := hball (Metric.mem_ball.mpr (by
      rw [Real.dist_eq, abs_sub_lt_iff]; exact ⟨by linarith [ht.2], by linarith [ht.1]⟩))
    have htE : γ₂ t = w • γ₁ t := interior_subset ht_int
    rw [htE]
    exact smul_greatCircleCurve w.val p₁ v₁ hp₁ hv₁ hpv₁ t
  have hglob := greatCircleCurve_eq_of_eqOn_Ioo (by linarith) heq_on
  intro t
  rw [hglob t]
  exact (smul_greatCircleCurve w.val p₁ v₁ hp₁ hv₁ hpv₁ t).symm

/-- **Global great-circle lifting**: every billiards path `c : ℝ → ModelChamber W` lifts globally
to a single `greatCircleCurve`. -/
theorem IsBilliardsPath.exists_greatCircleCurve_lift [Finite W] {c : ℝ → ModelChamber W}
    (hc : IsBilliardsPath c) :
    ∃ (p v : EuclideanSpace ℝ (Fin (n + 1))) (hp : ‖p‖ = 1) (hv : ‖v‖ = 1)
      (hpv : ⟪p, v⟫ = 0), ∀ t : ℝ, c t = modelChamberProj W (greatCircleCurve p v hp hv hpv t) := by
  obtain ⟨a₀, b₀, hx₀, cLift₀, hcLift₀, hlift₀⟩ := hc 0
  obtain ⟨p₀, v₀, hp₀, hv₀, hpv₀, hγ₀⟩ := eq_greatCircleCurve_of_isUnitSpeedOn
    (hx₀.1.trans hx₀.2) hcLift₀
  let γ₀ := greatCircleCurve p₀ v₀ hp₀ hv₀ hpv₀
  let U : Set ℝ := {t : ℝ | ∃ a b : ℝ, t ∈ Ioo a b ∧ ∀ s ∈ Ioo a b, c s = modelChamberProj W (γ₀ s)}
  have hU_open : IsOpen U := isOpen_iff_forall_mem_open.mpr fun _ ⟨a, b, ht, h⟩ ↦
    ⟨Ioo a b, fun _ hs ↦ ⟨a, b, hs, h⟩, isOpen_Ioo, ht⟩
  have hUc_open : IsOpen Uᶜ := isOpen_iff_forall_mem_open.mpr fun t ht ↦ by
    obtain ⟨a, b, htab, cLift, hcLift, hlift⟩ := hc t
    obtain ⟨p, v, hp, hv, hpv, hγ⟩ := eq_greatCircleCurve_of_isUnitSpeedOn
      (htab.1.trans htab.2) hcLift
    refine ⟨Ioo a b, fun s hs ⟨a', b', hs', hlift'⟩ ↦ ?_, isOpen_Ioo, htab⟩
    have hI : (Ioo a b ∩ Ioo a' b').Nonempty := ⟨s, hs, hs'⟩
    rw [Ioo_inter_Ioo] at hI
    obtain ⟨r, hr⟩ := hI
    have hproj : ∀ u ∈ Ioo (max a a') (min b b'),
        modelChamberProj W (γ₀ u) = modelChamberProj W (greatCircleCurve p v hp hv hpv u) := by
      intro u hu
      rw [Ioo_inter_Ioo.symm] at hu
      rw [← hlift' u hu.2, hlift u hu.1, hγ u hu.1]
    obtain ⟨w, hw⟩ := eq_smul_of_modelChamberProj_eqOn_Ioo (hr.1.trans hr.2) hproj
    exact ht ⟨a, b, htab, fun u hu ↦ by rw [hlift u hu, hγ u hu, hw u, modelChamberProj_smul]⟩
  have h0U : (0 : ℝ) ∈ U := ⟨a₀, b₀, hx₀, fun s hs ↦ by rw [hlift₀ s hs, hγ₀ s hs]⟩
  have hU_closed : IsClosed U := by simpa only [compl_compl] using hUc_open.isClosed_compl
  have hUniv : U = Set.univ :=
    isClopen_iff.mp ⟨hU_closed, hU_open⟩ |>.resolve_left
      (Set.ne_empty_iff_nonempty.mpr ⟨0, h0U⟩)
  refine ⟨p₀, v₀, hp₀, hv₀, hpv₀, fun t ↦ ?_⟩
  rcases hUniv ▸ mem_univ t with ⟨a, b, htab, hlift⟩
  exact hlift t htab

/-- Every billiards path in `ModelChamber W` is `2π`-periodic. -/
theorem IsBilliardsPath.periodic_two_pi [Finite W] {c : ℝ → ModelChamber W}
    (hc : IsBilliardsPath c) (x : ℝ) : c (x + 2 * Real.pi) = c x := by
  obtain ⟨p, v, hp, hv, hpv, hlift⟩ := hc.exists_greatCircleCurve_lift
  rw [hlift (x + 2 * Real.pi), hlift x, greatCircleCurve_add_two_pi]

/-- **General period quantization for periodic billiards paths** (without minimality of `lam`):
if `c` is a billiards path with `0 < lam` and `c (x + lam) = c x` for all `x`, then
`lam = 2 * Real.pi * j / k` for positive naturals `j, k` with `k ∣ Nat.card W`. -/
theorem IsBilliardsPath.exists_period_eq_two_pi_mul_div [Finite W] {c : ℝ → ModelChamber W}
    {lam : ℝ} (hlam : 0 < lam) (hc : IsBilliardsPath c) (hper : ∀ x : ℝ, c (x + lam) = c x) :
    ∃ j k : ℕ, 0 < j ∧ 0 < k ∧ k ∣ Nat.card W ∧ lam = 2 * Real.pi * j / k := by
  obtain ⟨p, v, hp, hv, hpv, hlift⟩ := hc.exists_greatCircleCurve_lift
  let γ := greatCircleCurve p v hp hv hpv
  obtain ⟨p', v', hp', hv', hpv', hshift⟩ := greatCircleCurve_add p v hp hv hpv lam
  have hproj : ∀ t ∈ Ioo (0 : ℝ) 1,
      modelChamberProj W (γ t) =
        modelChamberProj W (greatCircleCurve p' v' hp' hv' hpv' t) := fun t _ ↦ by
    rw [← hshift t, ← hlift t, ← hlift (t + lam), hper t]
  obtain ⟨w, hw⟩ := eq_smul_of_modelChamberProj_eqOn_Ioo zero_lt_one hproj
  have hw' : ∀ t : ℝ, γ (t + lam) = w • γ t := fun t ↦ (hshift t).trans (hw t)
  have hpow : ∀ m : ℕ, ∀ t : ℝ, γ (t + m * lam) = (w ^ m) • γ t := fun m ↦ by
    induction m with
    | zero => intro t; simp
    | succ m ih =>
      intro t
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc, hw', ih, pow_succ', mul_smul]
  let k : ℕ := orderOf w
  have hk_pos : 0 < k := orderOf_pos w
  have hper_k : γ (k * lam) = γ 0 := by
    have h := hpow k 0
    rw [zero_add, pow_orderOf_eq_one, one_smul] at h
    exact h
  have hcos : Real.cos (k * lam) = 1 := by
    have hin := congrArg (fun x : SpaceForm.SphereSpace n 1 ↦
      ⟪(x.val : EuclideanSpace ℝ (Fin (n + 1))), p⟫) hper_k
    dsimp only [γ] at hin
    simp only [coe_val_greatCircleCurve, Real.cos_zero, Real.sin_zero, one_smul, zero_smul,
      add_zero, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hp] at hin
    rw [real_inner_comm p v, hpv] at hin
    linarith
  obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff (k * lam)).mp hcos
  have hm_pos : (0 : ℤ) < m := by
    have hkl_pos : (0 : ℝ) < (m : ℝ) * (2 * Real.pi) :=
      hm ▸ mul_pos (Nat.cast_pos.mpr hk_pos) hlam
    exact Int.cast_pos.mp (pos_of_mul_pos_left hkl_pos (by positivity [Real.pi_pos]))
  refine ⟨m.toNat, k, Int.lt_toNat.mpr hm_pos, hk_pos, orderOf_dvd_natCard w, ?_⟩
  have hm_cast : ((m.toNat : ℕ) : ℝ) = (m : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hm_pos.le
  rw [hm_cast]
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
  field_simp [hk_ne]
  linarith [hm]

/-- **Spherical billiards period quantization (`lem:sph-bill`)**: for any closed billiards path
`c` of period `lam` in `ModelChamber W` with `[Finite W]`, there exist positive `j, k : ℕ` with
`k ∣ Nat.card W` and `lam = 2 * Real.pi * j / k`. -/
theorem IsClosedBilliardsPath.period_eq [Finite W] {c : ℝ → ModelChamber W} {lam : ℝ}
    (hc : IsClosedBilliardsPath c lam) :
    ∃ j k : ℕ, 0 < j ∧ 0 < k ∧ k ∣ Nat.card W ∧ lam = 2 * Real.pi * j / k :=
  hc.2.1.exists_period_eq_two_pi_mul_div hc.1 hc.2.2.1

end Billiards

/-! ### Concrete `[Nontrivial]` Positive and Negative Witnesses -/

section Witnesses

private lemma single_zero_ne_zero_one :
    (EuclideanSpace.single (0 : Fin 1) 1 : EuclideanSpace ℝ (Fin 1)) ≠ 0 := fun h ↦ by
  have := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h; simp at this

private lemma single_zero_ne_zero_two :
    (EuclideanSpace.single (0 : Fin 2) 1 : EuclideanSpace ℝ (Fin 2)) ≠ 0 := fun h ↦ by
  have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; simp at this

private lemma single_one_ne_zero_two :
    (EuclideanSpace.single (1 : Fin 2) 1 : EuclideanSpace ℝ (Fin 2)) ≠ 0 := fun h ↦ by
  have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h; simp at this

private lemma norm_single_zero_two :
    ‖(EuclideanSpace.single (0 : Fin 2) 1 : EuclideanSpace ℝ (Fin 2))‖ = 1 := by simp

private lemma norm_single_one_two :
    ‖(EuclideanSpace.single (1 : Fin 2) 1 : EuclideanSpace ℝ (Fin 2))‖ = 1 := by simp

private lemma inner_single_zero_one_two :
    ⟪(EuclideanSpace.single (0 : Fin 2) 1 : EuclideanSpace ℝ (Fin 2)),
      (EuclideanSpace.single (1 : Fin 2) 1 : EuclideanSpace ℝ (Fin 2))⟫ = 0 := by
  simp [PiLp.inner_apply]

/-- The `ℤ/2ℤ` linear reflection group on `ℝ¹` generated by `x ↦ -x`. -/
def unitReflectionGroupOne :
    Subgroup (EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1)) :=
  Subgroup.closure {hyperplaneReflection (EuclideanSpace.single 0 1) single_zero_ne_zero_one}

/-- `unitReflectionGroupOne` is a linear reflection group. -/
theorem isLinearReflectionGroup_unitReflectionGroupOne :
    IsLinearReflectionGroup unitReflectionGroupOne :=
  ⟨{hyperplaneReflection (EuclideanSpace.single 0 1) single_zero_ne_zero_one},
    fun _ hr ↦ ⟨EuclideanSpace.single 0 1, single_zero_ne_zero_one, hr⟩, rfl⟩

/-- `unitReflectionGroupOne` is finite. -/
instance instFiniteUnitReflectionGroupOne : Finite unitReflectionGroupOne := by
  rw [unitReflectionGroupOne, ← Subgroup.zpowers_eq_closure]
  exact (isOfFinOrder_iff_pow_eq_one.mpr
    ⟨2, by norm_num, by rw [sq, hyperplaneReflection_mul_self]⟩).finite_zpowers

/-- `unitReflectionGroupOne` is nontrivial. -/
instance instNontrivialUnitReflectionGroupOne : Nontrivial unitReflectionGroupOne := by
  refine ⟨1, ⟨hyperplaneReflection (EuclideanSpace.single 0 1) single_zero_ne_zero_one,
    Subgroup.subset_closure rfl⟩, fun h ↦ ?_⟩
  exact hyperplaneReflection_ne_one _ single_zero_ne_zero_one (congrArg Subtype.val h.symm)

/-- The cardinality of `unitReflectionGroupOne` is `2` (hence `2 ∣ Nat.card`). -/
theorem natCard_unitReflectionGroupOne : Nat.card unitReflectionGroupOne = 2 := by
  rw [unitReflectionGroupOne, ← Subgroup.zpowers_eq_closure, Nat.card_zpowers,
    orderOf_hyperplaneReflection]

/-- The affine reflection group on `ℝ¹` generated by reflection across `1/2`. -/
def unitAffineReflectionGroupOne :
    Subgroup (EuclideanSpace ℝ (Fin 1) ≃ᵢ EuclideanSpace ℝ (Fin 1)) :=
  Subgroup.closure
    {affineReflection (EuclideanSpace.single 0 (1 / 2 : ℝ)) (EuclideanSpace.single 0 1)
      single_zero_ne_zero_one}

/-- `unitAffineReflectionGroupOne` is an affine reflection group whose rotational image is a
linear reflection group. -/
theorem isAffineReflectionGroup_unitAffineReflectionGroupOne :
    IsAffineReflectionGroup unitAffineReflectionGroupOne ∧
      IsLinearReflectionGroup (unitAffineReflectionGroupOne.map isometryLinearPart) :=
  let haff : IsAffineReflectionGroup unitAffineReflectionGroupOne :=
    ⟨_, fun _ hr ↦ ⟨_, _, single_zero_ne_zero_one, hr⟩, rfl⟩
  ⟨haff, haff.isLinearReflectionGroup_map⟩

/-- The `ℤ/2ℤ` linear reflection group on `ℝ²` reflecting across the first coordinate axis. -/
def unitReflectionGroupTwo :
    Subgroup (EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) :=
  Subgroup.closure {hyperplaneReflection (EuclideanSpace.single 1 1) single_one_ne_zero_two}

/-- `unitReflectionGroupTwo` is finite. -/
instance instFiniteUnitReflectionGroupTwo : Finite unitReflectionGroupTwo := by
  rw [unitReflectionGroupTwo, ← Subgroup.zpowers_eq_closure]
  exact (isOfFinOrder_iff_pow_eq_one.mpr
    ⟨2, by norm_num, by rw [sq, hyperplaneReflection_mul_self]⟩).finite_zpowers

/-- `unitReflectionGroupTwo` is nontrivial. -/
instance instNontrivialUnitReflectionGroupTwo : Nontrivial unitReflectionGroupTwo := by
  refine ⟨1, ⟨hyperplaneReflection (EuclideanSpace.single 1 1) single_one_ne_zero_two,
    Subgroup.subset_closure rfl⟩, fun h ↦ ?_⟩
  exact hyperplaneReflection_ne_one _ single_one_ne_zero_two (congrArg Subtype.val h.symm)

/-- `unitReflectionGroupTwo` is a linear reflection group of cardinality `2`. -/
theorem isLinearReflectionGroup_unitReflectionGroupTwo :
    IsLinearReflectionGroup unitReflectionGroupTwo ∧ Nat.card unitReflectionGroupTwo = 2 :=
  ⟨⟨_, fun _ hr ↦ ⟨_, single_one_ne_zero_two, hr⟩, rfl⟩, by
    rw [unitReflectionGroupTwo, ← Subgroup.zpowers_eq_closure, Nat.card_zpowers,
      orderOf_hyperplaneReflection]⟩

/-- Projected unit equator in `ModelChamber unitReflectionGroupTwo` (`n = 1`). -/
def unitEquatorBilliardsPath : ℝ → ModelChamber unitReflectionGroupTwo :=
  fun t ↦ modelChamberProj unitReflectionGroupTwo
    (greatCircleCurve (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)
      (by simp) (by simp) (by simp [PiLp.inner_apply]) t)

/-- `unitEquatorBilliardsPath` is a closed billiards path of minimal period `2π` in
`ModelChamber unitReflectionGroupTwo`. -/
theorem isClosedBilliardsPath_unitEquatorBilliardsPath :
    IsClosedBilliardsPath unitEquatorBilliardsPath (2 * Real.pi) := by
  refine ⟨by positivity [Real.pi_pos],
    isBilliardsPath_of_greatCircleCurve _ _ (by simp) (by simp) (by simp [PiLp.inner_apply]),
    fun x ↦ by simp only [unitEquatorBilliardsPath, greatCircleCurve_add_two_pi],
    fun lam' hlam' hper ↦ ?_⟩
  have h0 := hper 0
  rw [zero_add] at h0
  obtain ⟨w, hw⟩ := (modelChamberProj_eq_iff unitReflectionGroupTwo).mp h0.symm
  have hfix : ∀ g ∈ unitReflectionGroupTwo,
      g (EuclideanSpace.single (0 : Fin 2) 1) = EuclideanSpace.single 0 1 := by
    intro g hg
    change g ∈ Subgroup.closure _ at hg
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl
      exact hyperplaneReflection_apply_of_inner_eq_zero single_one_ne_zero_two
        (by rw [real_inner_comm]; exact inner_single_zero_one_two)
    | one => rfl
    | mul x y _ _ hx hy => simp [hx, hy]
    | inv x _ hx => exact x.symm_apply_eq.mpr hx.symm
  have hval := congrArg (fun x : SpaceForm.SphereSpace 1 1 ↦
    (x.val : EuclideanSpace ℝ (Fin 2))) hw
  simp only [coe_val_greatCircleCurve, coe_val_subgroup_smul_sphereSpace, Real.cos_zero,
    Real.sin_zero, one_smul, zero_smul, add_zero, hfix w.val w.property] at hval
  have hcos : Real.cos lam' = 1 := by
    have hin := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦
      ⟪(EuclideanSpace.single (0 : Fin 2) 1 : EuclideanSpace ℝ (Fin 2)), v⟫) hval
    simp only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      norm_single_zero_two] at hin
    rw [inner_single_zero_one_two] at hin
    linarith
  obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff lam').mp hcos
  have hk_pos : (0 : ℤ) < k := Int.cast_pos.mp
    (pos_of_mul_pos_left (hk.symm ▸ hlam'.1) (by positivity [Real.pi_pos]))
  have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
  nlinarith [Real.pi_pos, hlam'.2]

/-- Dihedral group $D_2 \le \mathrm{O}(\mathbb{R}^2)$ generated by reflections across both
coordinate axes, yielding a period-`π` closed billiards path. -/
def dihedralTwoReflectionGroup :
    Subgroup (EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) :=
  Subgroup.closure
    {hyperplaneReflection (EuclideanSpace.single 0 1) single_zero_ne_zero_two,
     hyperplaneReflection (EuclideanSpace.single 1 1) single_one_ne_zero_two}

private lemma dihedralTwo_r0_mul_r1 :
    hyperplaneReflection (EuclideanSpace.single (0 : Fin 2) 1) single_zero_ne_zero_two *
      hyperplaneReflection (EuclideanSpace.single (1 : Fin 2) 1) single_one_ne_zero_two =
      LinearIsometryEquiv.neg ℝ := by
  ext x i
  fin_cases i <;> simp [hyperplaneReflection_apply, PiLp.inner_apply] <;> ring

private lemma mem_dihedralTwo_cases {g : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hg : g ∈ dihedralTwoReflectionGroup) :
    g = 1 ∨ g = hyperplaneReflection (EuclideanSpace.single 0 1) single_zero_ne_zero_two ∨
      g = hyperplaneReflection (EuclideanSpace.single 1 1) single_one_ne_zero_two ∨
      g = LinearIsometryEquiv.neg ℝ := by
  let r₀ := hyperplaneReflection (EuclideanSpace.single (0 : Fin 2) 1) single_zero_ne_zero_two
  let r₁ := hyperplaneReflection (EuclideanSpace.single (1 : Fin 2) 1) single_one_ne_zero_two
  change g = 1 ∨ g = r₀ ∨ g = r₁ ∨ g = LinearIsometryEquiv.neg ℝ
  have hcomm : Commute r₀ r₁ := by
    ext x i; fin_cases i <;> simp [r₀, r₁, hyperplaneReflection_apply, PiLp.inner_apply]
  have hr00 : r₀ * r₀ = 1 := hyperplaneReflection_mul_self _ _
  have hr11 : r₁ * r₁ = 1 := hyperplaneReflection_mul_self _ _
  have hr01 : r₀ * r₁ = LinearIsometryEquiv.neg ℝ := dihedralTwo_r0_mul_r1
  have hr10 : r₁ * r₀ = LinearIsometryEquiv.neg ℝ := by rw [← hcomm.eq, hr01]
  have hneg2 : (LinearIsometryEquiv.neg ℝ :
      EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) *
      LinearIsometryEquiv.neg ℝ = 1 := by ext v i; simp
  have hnegi : (LinearIsometryEquiv.neg ℝ :
      EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))⁻¹ =
      LinearIsometryEquiv.neg ℝ := by ext v i; simp
  change g ∈ Subgroup.closure {r₀, r₁} at hg
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
  | one => exact Or.inl rfl
  | mul x y _ _ hx hy =>
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
    · exact Or.inl (mul_one _)
    · exact Or.inr (Or.inl (one_mul _))
    · exact Or.inr (Or.inr (Or.inl (one_mul _)))
    · exact Or.inr (Or.inr (Or.inr (one_mul _)))
    · exact Or.inr (Or.inl (mul_one _))
    · exact Or.inl hr00
    · exact Or.inr (Or.inr (Or.inr hr01))
    · exact Or.inr (Or.inr (Or.inl (by rw [← hr01, ← mul_assoc, hr00, one_mul])))
    · exact Or.inr (Or.inr (Or.inl (mul_one _)))
    · exact Or.inr (Or.inr (Or.inr hr10))
    · exact Or.inl hr11
    · exact Or.inr (Or.inl (by rw [← hr10, ← mul_assoc, hr11, one_mul]))
    · exact Or.inr (Or.inr (Or.inr (mul_one _)))
    · exact Or.inr (Or.inr (Or.inl (by rw [← hr10, mul_assoc, hr00, mul_one])))
    · exact Or.inr (Or.inl (by rw [← hr01, mul_assoc, hr11, mul_one]))
    · exact Or.inl hneg2
  | inv x _ hx =>
    rcases hx with rfl | rfl | rfl | rfl
    · exact Or.inl inv_one
    · exact Or.inr (Or.inl (hyperplaneReflection_symm _ _))
    · exact Or.inr (Or.inr (Or.inl (hyperplaneReflection_symm _ _)))
    · exact Or.inr (Or.inr (Or.inr hnegi))

/-- `dihedralTwoReflectionGroup` is finite (consisting of `1`, `r₀`, `r₁`, and `-1`). -/
instance instFiniteDihedralTwoReflectionGroup : Finite dihedralTwoReflectionGroup := by
  let S : Set (EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) :=
    {1, hyperplaneReflection (EuclideanSpace.single 0 1) single_zero_ne_zero_two,
      hyperplaneReflection (EuclideanSpace.single 1 1) single_one_ne_zero_two,
      LinearIsometryEquiv.neg ℝ}
  have hfin : S.Finite := (((Set.finite_singleton _).insert _).insert _).insert _
  exact Finite.Set.subset S fun g hg ↦ by
    rcases mem_dihedralTwo_cases hg with rfl | rfl | rfl | rfl <;> simp [S]

/-- The projected equator in `ModelChamber dihedralTwoReflectionGroup` is a closed billiards path
of minimal period `π`. -/
theorem isClosedBilliardsPath_dihedralTwo_pi :
    IsClosedBilliardsPath
      (fun t ↦ modelChamberProj dihedralTwoReflectionGroup
        (greatCircleCurve (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)
          (by simp) (by simp) (by simp [PiLp.inner_apply]) t))
      Real.pi := by
  refine ⟨Real.pi_pos,
    isBilliardsPath_of_greatCircleCurve _ _ (by simp) (by simp) (by simp [PiLp.inner_apply]),
    fun x ↦ ?_, fun lam' hlam' hper ↦ ?_⟩
  · have hneg_mem : (LinearIsometryEquiv.neg ℝ :
        EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) ∈ dihedralTwoReflectionGroup := by
      rw [← dihedralTwo_r0_mul_r1]
      exact dihedralTwoReflectionGroup.mul_mem
        (Subgroup.subset_closure (Or.inl rfl)) (Subgroup.subset_closure (Or.inr rfl))
    refine (modelChamberProj_eq_iff dihedralTwoReflectionGroup).mpr
      ⟨⟨LinearIsometryEquiv.neg ℝ, hneg_mem⟩, SpaceForm.SphereSpace.ext (Subtype.ext ?_)⟩
    simp [Real.cos_add_pi, Real.sin_add_pi]
    module
  · have h0 := hper 0
    rw [zero_add] at h0
    obtain ⟨w, hw⟩ := (modelChamberProj_eq_iff dihedralTwoReflectionGroup).mp h0.symm
    have hw_sq : ((w.val (EuclideanSpace.single (0 : Fin 2) 1)) 0) ^ 2 = 1 := by
      rcases mem_dihedralTwo_cases w.property with h | h | h | h <;> rw [h]
      · simp
      · simp; norm_num
      · rw [hyperplaneReflection_apply_of_inner_eq_zero single_one_ne_zero_two
          (by rw [real_inner_comm]; exact inner_single_zero_one_two)]
        simp
      · simp
    have hval := congrArg (fun x : SpaceForm.SphereSpace 1 1 ↦
      (x.val : EuclideanSpace ℝ (Fin 2)) 0) hw
    simp only [coe_val_greatCircleCurve, coe_val_subgroup_smul_sphereSpace, Real.cos_zero,
      Real.sin_zero, one_smul, zero_smul, add_zero, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul] at hval
    have hcos_sq : Real.cos lam' ^ 2 = 1 := by
      have h00 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) 0 = 1 := by
        simp
      have h10 : (EuclideanSpace.single (1 : Fin 2) (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) 0 = 0 := by
        simp
      rw [h00, h10, mul_one, mul_zero, add_zero] at hval
      rw [← hval]
      exact hw_sq
    have hsin_zero : Real.sin lam' = 0 := by nlinarith [Real.cos_sq_add_sin_sq lam']
    exact (Real.sin_pos_of_pos_of_lt_pi hlam'.1 hlam'.2).ne' hsin_zero

private lemma norm_sq_eucl2 (x : EuclideanSpace ℝ (Fin 2)) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs]

/-- Order-3 planar rotation by `2π / 3` as a linear isometry equivalence of `ℝ²`. -/
def rot120 : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := !₂[-x 0 / 2 - Real.sqrt 3 / 2 * x 1, Real.sqrt 3 / 2 * x 0 - x 1 / 2]
  invFun x := !₂[-x 0 / 2 + Real.sqrt 3 / 2 * x 1, -Real.sqrt 3 / 2 * x 0 - x 1 / 2]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r x := by ext i; fin_cases i <;> simp <;> ring
  left_inv x := by
    ext i; fin_cases i <;> simp <;> ring_nf <;>
      simp [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)] <;> ring
  right_inv x := by
    ext i; fin_cases i <;> simp <;> ring_nf <;>
      simp [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)] <;> ring
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eucl2, norm_sq_eucl2]
    dsimp only
    change (-x 0 / 2 - Real.sqrt 3 / 2 * x 1) ^ 2 + (Real.sqrt 3 / 2 * x 0 - x 1 / 2) ^ 2 =
      x 0 ^ 2 + x 1 ^ 2
    ring_nf
    simp [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
    ring

/-- The cyclic rotation group of order `3` in `SO(2) ≤ O(ℝ²)`. -/
def rot120Group : Subgroup (EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) :=
  Subgroup.closure {rot120}

private lemma rot120_pow_three : rot120 ^ 3 = 1 := by
  rw [pow_three]
  ext x i
  fin_cases i <;> simp [rot120] <;> ring_nf <;>
    rw [show Real.sqrt 3 ^ 3 = Real.sqrt 3 ^ 2 * Real.sqrt 3 by ring,
      Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)] <;> ring

private lemma orderOf_rot120 : orderOf rot120 = 3 := by
  have hne1 : rot120 ≠ 1 := fun h ↦ by
    have := congrArg (fun f : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) ↦
      f (EuclideanSpace.single 0 1) 0) h
    simp [rot120] at this
    norm_num at this
  exact orderOf_eq_prime rot120_pow_three hne1

/-- `rot120Group` is finite. -/
instance instFiniteRot120Group : Finite rot120Group := by
  rw [rot120Group, ← Subgroup.zpowers_eq_closure]
  exact (isOfFinOrder_iff_pow_eq_one.mpr ⟨3, by norm_num, rot120_pow_three⟩).finite_zpowers

/-- `rot120Group` is nontrivial. -/
instance instNontrivialRot120Group : Nontrivial rot120Group := by
  refine ⟨1, ⟨rot120, Subgroup.subset_closure rfl⟩, fun h ↦ ?_⟩
  have hord := congrArg (fun x : rot120Group ↦ orderOf x.val) h
  simp [orderOf_rot120] at hord

/-- **Negative witness for `IsLinearReflectionGroup`**: the order-3 rotation subgroup `rot120Group`
in `SO(2)` has cardinality `3`, so it cannot be a linear reflection group. -/
theorem not_isLinearReflectionGroup_rot120Group :
    ¬ IsLinearReflectionGroup rot120Group := by
  intro hW
  have hdvd := two_dvd_natCard_of_isLinearReflectionGroup hW
  have hcard : Nat.card rot120Group = 3 := by
    rw [rot120Group, ← Subgroup.zpowers_eq_closure, Nat.card_zpowers, orderOf_rot120]
  rw [hcard] at hdvd
  norm_num at hdvd

/-- Pure translation group on `ℝ¹` generated by `x ↦ x + e₀`. -/
def translationGroupOne : Subgroup (EuclideanSpace ℝ (Fin 1) ≃ᵢ EuclideanSpace ℝ (Fin 1)) :=
  Subgroup.closure {IsometryEquiv.addRight (EuclideanSpace.single 0 1)}

/-- **Negative witness for `IsAffineReflectionGroup`**: `translationGroupOne` has trivial
rotational image, hence is not an affine reflection group. -/
theorem not_isAffineReflectionGroup_translationGroupOne :
    ¬ IsAffineReflectionGroup translationGroupOne := by
  rintro ⟨S, hS, hcl⟩
  have hmap_bot : translationGroupOne.map isometryLinearPart = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨g, hg, rfl⟩
    change g ∈ Subgroup.closure _ at hg
    induction hg using Subgroup.closure_induction with
    | mem x hx => rcases hx with rfl; ext v; simp [isometryLinearPart_apply]
    | one => simp [isometryLinearPart_one]
    | mul x y _ _ hx hy =>
      rw [isometryLinearPart_mul, Subgroup.mem_bot.mp hx, Subgroup.mem_bot.mp hy, mul_one]; rfl
    | inv x _ hx =>
      have : isometryLinearPart x⁻¹ = (isometryLinearPart x)⁻¹ := map_inv _ _
      rw [this, Subgroup.mem_bot.mp hx, inv_one]; rfl
  have hSne : S.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty.mp hempty, Subgroup.closure_empty] at hcl
    have hmem : IsometryEquiv.addRight (EuclideanSpace.single (0 : Fin 1) 1) ∈
        translationGroupOne := Subgroup.subset_closure rfl
    rw [← hcl, Subgroup.mem_bot] at hmem
    have h0 := congrArg (fun f : EuclideanSpace ℝ (Fin 1) ≃ᵢ EuclideanSpace ℝ (Fin 1) ↦ f 0 0) hmem
    simp at h0
  rcases hSne with ⟨r, hrS⟩
  rcases hS r hrS with ⟨p, u, hu, rfl⟩
  have hlin : hyperplaneReflection u hu ∈ translationGroupOne.map isometryLinearPart :=
    ⟨affineReflection p u hu, hcl ▸ Subgroup.subset_closure hrS,
      isometryLinearPart_affineReflection p u hu⟩
  rw [hmap_bot, Subgroup.mem_bot] at hlin
  exact hyperplaneReflection_ne_one u hu hlin

/-- **Negative witness for `IsUnitSpeedOn`**: the constant curve at `northPole` in
`SpaceForm.SphereSpace 1 1` is not locally unit-speed on `Ioo 0 1`. -/
theorem not_isUnitSpeedOn_const_sphereSpace :
    ¬ IsUnitSpeedOn (fun _ : ℝ ↦ (SpaceForm.SphereSpace.northPole : SpaceForm.SphereSpace 1 1))
      (Ioo 0 1) := by
  intro h
  obtain ⟨δ, hδ, hiso⟩ := h (1 / 2) ⟨by norm_num, by norm_num⟩
  let ε : ℝ := min (δ / 2) (1 / 4)
  have hεpos : 0 < ε := lt_min (half_pos hδ) (by norm_num)
  have hεlt : ε < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have ht_mem : (1 / 2 + ε) ∈ Ioo (0 : ℝ) 1 :=
    ⟨by positivity, by have : ε ≤ 1 / 4 := min_le_right _ _; linarith⟩
  have hdist := hiso (1 / 2) ⟨by norm_num, by norm_num⟩ (1 / 2 + ε) ht_mem
    (by simp [hδ]) (by simpa [abs_of_pos hεpos] using hεlt)
  rw [dist_self, show (1 / 2 : ℝ) - (1 / 2 + ε) = -ε by ring, abs_neg, abs_of_pos hεpos] at hdist
  linarith

/-- **Negative witness for `IsBilliardsPath`**: the constant curve at
`modelChamberProj unitReflectionGroupTwo northPole` is not a billiards path. -/
theorem not_isBilliardsPath_const :
    ¬ IsBilliardsPath (fun _ : ℝ ↦ modelChamberProj unitReflectionGroupTwo
      (SpaceForm.SphereSpace.northPole : SpaceForm.SphereSpace 1 1)) := by
  intro hc
  obtain ⟨p, v, hp, hv, hpv, hlift⟩ :=
    @IsBilliardsPath.exists_greatCircleCurve_lift 1 unitReflectionGroupTwo
      instFiniteUnitReflectionGroupTwo _ hc
  let γ := greatCircleCurve p v hp hv hpv
  have hrange : ∀ t : ℝ, γ t ∈ Set.range (fun w : unitReflectionGroupTwo ↦
      w • (SpaceForm.SphereSpace.northPole : SpaceForm.SphereSpace 1 1)) := fun t ↦ by
    obtain ⟨w, hw⟩ := (modelChamberProj_eq_iff unitReflectionGroupTwo).mp (hlift t)
    exact ⟨w, hw⟩
  have hinj : InjOn γ (Ioo (0 : ℝ) 1) := fun s hs t ht hst ↦ by
    have hdist := dist_greatCircleCurve_of_abs_sub_le_pi p v hp hv hpv (by
      have : |s - t| ≤ 1 := abs_sub_le_iff.mpr ⟨by linarith [hs.2, ht.1], by linarith [hs.1, ht.2]⟩
      linarith [Real.two_le_pi])
    dsimp only [γ] at hst
    rw [hst, dist_self] at hdist
    exact sub_eq_zero.mp (abs_eq_zero.mp hdist.symm)
  have himg : (γ '' Ioo (0 : ℝ) 1).Finite :=
    (Set.finite_range _).subset fun _ ⟨t, _, ht⟩ ↦ ht ▸ hrange t
  have hfin : (Ioo (0 : ℝ) 1).Finite := himg.of_finite_image hinj
  exact Set.Ioo_infinite (by norm_num : (0 : ℝ) < 1) hfin

/-- **Negative witness for `IsClosedBilliardsPath`**: `4π` is not a minimal period of
`unitEquatorBilliardsPath`. -/
theorem not_isClosedBilliardsPath_four_pi :
    ¬ IsClosedBilliardsPath unitEquatorBilliardsPath (4 * Real.pi) := by
  intro h
  refine h.2.2.2 (2 * Real.pi) ⟨by positivity [Real.pi_pos], by linarith [Real.pi_pos]⟩ ?_
  exact isClosedBilliardsPath_unitEquatorBilliardsPath.2.2.1

end Witnesses

end EuclideanGeometry
