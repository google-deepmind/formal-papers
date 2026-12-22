module

public import PaperLib.Geometry.SubRiemannian.CarnotGroup
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Carnot Homomorphisms, Uniform Sphere Metric `d_HHom`, and Pansu Differentiability

This module develops continuous homogeneous group homomorphisms (`CarnotHom`) between Carnot groups,
their operator norm over the unit ball and unit sphere, the equivalence between continuity and
Lipschitz regularity, the Polish metric space structure `d_HHom` on `CarnotHom G H`, induced
horizontal linear maps, one-parameter horizontal lines, Pansu differentiability of maps and curves,
and a non-homogeneous continuous group homomorphism witness on the first Heisenberg group.

## Main declarations

- `CarnotHom`, `CarnotHom.opNorm`, `CarnotHom.opNorm_eq_sSup_sphere`,
  `CarnotHom.continuous_iff_exists_lipschitzWith`: continuous homogeneous group homomorphisms,
  equivalence of continuity and global Lipschitz regularity, and operator norm API.
- `CarnotHom.instMetricSpace`, `CarnotHom.dist_eq_sSup_sphere`, `CarnotHom.instCompleteSpace`,
  `CarnotHom.instSeparableSpace`, `CarnotHom.instPolishSpace`: uniform sphere metric `d_HHom` and
  complete separable (`PolishSpace`) topology on `CarnotHom G H`.
- `CarnotHom.horizontalLinearMap`, `CarnotHom.piOne_apply_eq_horizontalLinearMap`,
  `CarnotHom.horizontalLine`, `CarnotHom.opNorm_horizontalLine`: horizontal-layer continuous linear
  map and isometric one-parameter horizontal line homomorphisms.
- `HasPansuDerivWithinAt`, `PansuDifferentiableWithinAt`, `HasCurvePansuDerivWithinAt`,
  `CurvePansuDifferentiableWithinAt`, `curvePansuDerivWithin`,
  `HasCurvePansuDerivWithinAt.hasDerivWithinAt_piOne`, `HasCurvePansuDerivWithinAt.unique`: Pansu
  differentiability of maps and curves, classical horizontal derivative compatibility, and
  uniqueness at accumulation points.
- `CarnotGroup.verticalHomHeisenbergOne`, `CarnotGroup.continuous_verticalHomHeisenbergOne`,
  `CarnotGroup.not_map_dilation_verticalHomHeisenbergOne`: continuous group homomorphism witness
  between nontrivial Carnot groups that fails positive dilation equivariance.
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology commutatorElement

/-! ### 1. Carnot Homomorphisms and Operator Norm -/

/-- A **Carnot homomorphism** (continuous homogeneous group homomorphism) between Carnot groups `G`
and `H`: a group homomorphism `G →* H` commuting with all positive dilations (`r > 0`) that is
continuous. -/
structure CarnotHom (G H : Type*) [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [CarnotGroup G]
    [Group H] [MetricSpace H] [IsTopologicalGroup H]
    [MeasurableSpace H] [BorelSpace H] [CarnotGroup H] extends G →* H where
  /-- Equivariance under positive Carnot dilations (`r > 0`). -/
  map_dilation' : ∀ {r : ℝ}, 0 < r → ∀ x : G,
    toFun (HomogeneousGroup.dilation r x) = HomogeneousGroup.dilation r (toFun x)
  /-- Continuity of the group homomorphism. -/
  continuous_toFun : Continuous toFun

namespace CarnotHom

section Core

variable {G H : Type*}
  [Group G] [MetricSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CarnotGroup G]
  [Group H] [MetricSpace H] [IsTopologicalGroup H]
  [MeasurableSpace H] [BorelSpace H] [CarnotGroup H]

/-- `FunLike` instance coercing `CarnotHom G H` to functions `G → H`. -/
instance instFunLike : FunLike (CarnotHom G H) G H where
  coe L := L.toFun
  coe_injective L₁ L₂ h := by
    cases L₁; cases L₂; congr; exact DFunLike.coe_injective h

/-- `MonoidHomClass` instance providing `map_one`, `map_mul`, and `map_inv` for `CarnotHom G H`. -/
instance instMonoidHomClass : MonoidHomClass (CarnotHom G H) G H where
  map_mul L := L.map_mul'
  map_one L := L.map_one'

/-- `ContinuousMapClass` instance for `CarnotHom G H`. -/
instance instContinuousMapClass : ContinuousMapClass (CarnotHom G H) G H where
  map_continuous L := L.continuous_toFun

@[simp, grind =]
theorem coe_toMonoidHom (L : CarnotHom G H) : ⇑L.toMonoidHom = L := rfl

@[simp]
theorem toMonoidHom_eq_coe (L : CarnotHom G H) : (L.toMonoidHom : G → H) = L := rfl

/-- Pointwise extensionality for `CarnotHom G H`. -/
@[ext]
theorem ext {L₁ L₂ : CarnotHom G H} (h : ∀ x : G, L₁ x = L₂ x) : L₁ = L₂ :=
  DFunLike.ext L₁ L₂ h

/-- Every `CarnotHom` commutes with nonnegative dilations `r ≥ 0`. -/
@[simp, grind =]
theorem map_dilation (L : CarnotHom G H) {r : ℝ} (hr : 0 ≤ r) (x : G) :
    L (HomogeneousGroup.dilation r x) = HomogeneousGroup.dilation r (L x) := by
  rcases hr.eq_or_lt with rfl | hpos
  · simp
  · exact L.map_dilation' hpos x

variable (G) in
/-- Identity Carnot homomorphism `G → G`. -/
def id : CarnotHom G G where
  toMonoidHom := MonoidHom.id G
  map_dilation' _ _ := rfl
  continuous_toFun := continuous_id

@[simp, grind =]
theorem id_apply (x : G) : CarnotHom.id G x = x := rfl

/-- Trivial Carnot homomorphism sending every element to `1`. -/
instance instOne : One (CarnotHom G H) where
  one :=
    { toMonoidHom := 1
      map_dilation' := fun _ _ ↦ by simp
      continuous_toFun := continuous_const }

@[simp, grind =]
theorem one_apply (x : G) : (1 : CarnotHom G H) x = 1 := rfl

/-- Restriction of a Carnot homomorphism `L : CarnotHom G H` to the closed unit ball
`closedBall (1 : G) 1` as a continuous map. -/
def restrictClosedUnitBall (L : CarnotHom G H) : C(closedBall (1 : G) 1, H) :=
  ⟨fun x ↦ L x.val, L.continuous_toFun.comp continuous_subtypeVal⟩

@[simp, grind =]
theorem restrictClosedUnitBall_apply (L : CarnotHom G H) (x : closedBall (1 : G) 1) :
    L.restrictClosedUnitBall x = L x.val := rfl

/-- The **operator norm** `‖L‖` of a Carnot homomorphism `L : CarnotHom G H`, defined as the
supremum of `homNorm (L x)` over the closed unit ball `{x : G | homNorm x ≤ 1}`. -/
noncomputable def opNorm (L : CarnotHom G H) : ℝ :=
  sSup ((fun x : G ↦ CarnotGroup.homNorm (L x)) '' closedBall (1 : G) 1)

/-- Definitional unfolding of `CarnotHom.opNorm`. -/
theorem opNorm_def (L : CarnotHom G H) :
    L.opNorm = sSup ((fun x : G ↦ CarnotGroup.homNorm (L x)) '' closedBall (1 : G) 1) := rfl

private theorem bddAbove_image_closedUnitBall (f : G → ℝ) (hf : Continuous f) :
    BddAbove (f '' closedBall (1 : G) 1) :=
  ((isCompact_closedBall (1 : G) 1).image hf).bddAbove

/-- Nonnegativity of `CarnotHom.opNorm`. -/
theorem opNorm_nonneg (L : CarnotHom G H) : 0 ≤ L.opNorm := by
  have h1 : (1 : G) ∈ closedBall (1 : G) 1 := mem_closedBall_self zero_le_one
  have h0 : (0 : ℝ) ∈ (fun x : G ↦ CarnotGroup.homNorm (L x)) '' closedBall (1 : G) 1 :=
    ⟨1, h1, by simp⟩
  exact le_csSup (bddAbove_image_closedUnitBall _
    (CarnotGroup.continuous_homNorm.comp L.continuous_toFun)) h0

/-- Fundamental homogeneous bound `homNorm (L x) ≤ opNorm L * homNorm x` for all `x : G`. -/
theorem homNorm_apply_le (L : CarnotHom G H) (x : G) :
    CarnotGroup.homNorm (L x) ≤ L.opNorm * CarnotGroup.homNorm x := by
  by_cases hx : x = 1
  · simp [hx]
  · have hpos : 0 < CarnotGroup.homNorm x := CarnotGroup.homNorm_pos_iff.mpr hx
    let u : G := HomogeneousGroup.dilation (CarnotGroup.homNorm x)⁻¹ x
    have hu : u ∈ closedBall (1 : G) 1 := by
      rw [mem_closedBall, CarnotGroup.dist_one_right,
        CarnotGroup.homNorm_dilation (inv_pos.mpr hpos).le, inv_mul_cancel₀ hpos.ne']
    have hle : CarnotGroup.homNorm (L u) ≤ L.opNorm :=
      le_csSup (bddAbove_image_closedUnitBall _
        (CarnotGroup.continuous_homNorm.comp L.continuous_toFun)) ⟨u, hu, rfl⟩
    have hx_eq : x = HomogeneousGroup.dilation (CarnotGroup.homNorm x) u :=
      (HomogeneousGroup.dilation_dilation_inv hpos x).symm
    calc CarnotGroup.homNorm (L x)
      _ = CarnotGroup.homNorm (L (HomogeneousGroup.dilation (CarnotGroup.homNorm x) u)) := by
          rw [← hx_eq]
      _ = CarnotGroup.homNorm x * CarnotGroup.homNorm (L u) := by
          rw [L.map_dilation hpos.le, CarnotGroup.homNorm_dilation hpos.le]
      _ ≤ CarnotGroup.homNorm x * L.opNorm := mul_le_mul_of_nonneg_left hle hpos.le
      _ = L.opNorm * CarnotGroup.homNorm x := mul_comm _ _

/-- Equivalence with the unit-sphere supremum formula `sup_{‖x‖_G = 1} ‖L x‖_H`. -/
theorem opNorm_eq_sSup_sphere (L : CarnotHom G H) :
    L.opNorm = sSup ((fun x : G ↦ CarnotGroup.homNorm (L x)) '' sphere (1 : G) 1) := by
  obtain ⟨x₁, hx₁⟩ := CarnotGroup.exists_homNorm_eq (G := G) zero_le_one
  have hne_sph : (sphere (1 : G) 1).Nonempty :=
    ⟨x₁, by rw [mem_sphere, CarnotGroup.dist_one_right, hx₁]⟩
  have hcont : Continuous (fun x : G ↦ CarnotGroup.homNorm (L x)) :=
    CarnotGroup.continuous_homNorm.comp L.continuous_toFun
  have hbdd_sph : BddAbove ((fun x : G ↦ CarnotGroup.homNorm (L x)) '' sphere (1 : G) 1) :=
    ((isCompact_sphere (1 : G) 1).image hcont).bddAbove
  apply le_antisymm
  · refine csSup_le ⟨0, 1, mem_closedBall_self zero_le_one, by simp⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    dsimp only
    by_cases hx0 : x = 1
    · rw [hx0, map_one, CarnotGroup.homNorm_one]
      exact (CarnotGroup.homNorm_nonneg (L x₁)).trans
        (le_csSup hbdd_sph ⟨x₁, by rw [mem_sphere, CarnotGroup.dist_one_right, hx₁], rfl⟩)
    · have hpos : 0 < CarnotGroup.homNorm x := CarnotGroup.homNorm_pos_iff.mpr hx0
      have hle1 : CarnotGroup.homNorm x ≤ 1 := by
        rw [← CarnotGroup.dist_one_right]; exact mem_closedBall.mp hx
      let u : G := HomogeneousGroup.dilation (CarnotGroup.homNorm x)⁻¹ x
      have hu_sph : u ∈ sphere (1 : G) 1 := by
        rw [mem_sphere, CarnotGroup.dist_one_right,
          CarnotGroup.homNorm_dilation (inv_pos.mpr hpos).le, inv_mul_cancel₀ hpos.ne']
      have hx_eq : x = HomogeneousGroup.dilation (CarnotGroup.homNorm x) u :=
        (HomogeneousGroup.dilation_dilation_inv hpos x).symm
      calc CarnotGroup.homNorm (L x)
        _ = CarnotGroup.homNorm x * CarnotGroup.homNorm (L u) := by
            conv_lhs => rw [hx_eq]
            rw [L.map_dilation hpos.le, CarnotGroup.homNorm_dilation hpos.le]
        _ ≤ 1 * CarnotGroup.homNorm (L u) :=
            mul_le_mul_of_nonneg_right hle1 (CarnotGroup.homNorm_nonneg _)
        _ ≤ sSup ((fun y : G ↦ CarnotGroup.homNorm (L y)) '' sphere (1 : G) 1) := by
            rw [one_mul]; exact le_csSup hbdd_sph ⟨u, hu_sph, rfl⟩
  · exact csSup_le_csSup (bddAbove_image_closedUnitBall _ hcont) (hne_sph.image _)
      (image_mono sphere_subset_closedBall)

/-- `NNReal`-valued operator norm of `L : CarnotHom G H`. -/
noncomputable def nnOpNorm (L : CarnotHom G H) : ℝ≥0 := ⟨L.opNorm, L.opNorm_nonneg⟩

@[simp, grind =]
theorem coe_nnOpNorm (L : CarnotHom G H) : (L.nnOpNorm : ℝ) = L.opNorm := rfl

/-- Every `CarnotHom` is globally `LipschitzWith L.nnOpNorm`. -/
theorem lipschitzWith (L : CarnotHom G H) : LipschitzWith L.nnOpNorm L :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [coe_nnOpNorm, CarnotGroup.dist_eq_homNorm (L x) (L y), CarnotGroup.dist_eq_homNorm x y,
      ← map_inv, ← map_mul]
    exact L.homNorm_apply_le (x⁻¹ * y)

/-- **Continuity ↔ Lipschitz equivalence** for homogeneous group homomorphisms between Carnot
groups: a group homomorphism commuting with positive dilations is continuous if and only if it is
globally Lipschitz. -/
theorem continuous_iff_exists_lipschitzWith (f : G →* H)
    (hdil : ∀ {r : ℝ}, 0 < r → ∀ x : G,
      f (HomogeneousGroup.dilation r x) = HomogeneousGroup.dilation r (f x)) :
    Continuous f ↔ ∃ K : ℝ≥0, LipschitzWith K f :=
  ⟨fun hc ↦
    let L : CarnotHom G H := ⟨f, hdil, hc⟩
    ⟨L.nnOpNorm, L.lipschitzWith⟩,
   fun ⟨_, hK⟩ ↦ hK.continuous⟩

@[simp, grind =]
theorem opNorm_one : (1 : CarnotHom G H).opNorm = 0 := by
  rw [opNorm_def]
  have himg : ((fun x : G ↦ CarnotGroup.homNorm ((1 : CarnotHom G H) x)) ''
      closedBall (1 : G) 1) = {0} := by
    ext r; simp only [mem_image, one_apply, CarnotGroup.homNorm_one, mem_singleton_iff]
    exact ⟨by rintro ⟨_, _, rfl⟩; rfl, fun hr ↦ ⟨1, mem_closedBall_self zero_le_one, hr.symm⟩⟩
  rw [himg, csSup_singleton]

@[simp, grind =]
theorem opNorm_id : (CarnotHom.id G).opNorm = 1 := by
  rw [opNorm_eq_sSup_sphere]
  obtain ⟨x₁, hx₁⟩ := CarnotGroup.exists_homNorm_eq (G := G) zero_le_one
  have himg : ((fun x : G ↦ CarnotGroup.homNorm (CarnotHom.id G x)) ''
      sphere (1 : G) 1) = {1} := by
    ext r; simp only [mem_image, id_apply, mem_sphere, CarnotGroup.dist_one_right,
      mem_singleton_iff]
    exact ⟨by rintro ⟨_, hx, rfl⟩; exact hx,
      fun hr ↦ ⟨x₁, hx₁, hr.symm ▸ hx₁⟩⟩
  rw [himg, csSup_singleton]

/-! ### 2. Uniform Sphere Metric `d_HHom` and Polish Space Structure on `CarnotHom G H` -/

/-- Canonical `MetricSpace` structure `d_HHom` on `CarnotHom G H`, induced by uniform distance on
`closedBall (1 : G) 1` (equivalently on the unit sphere `sphere (1 : G) 1`). -/
noncomputable instance instMetricSpace : MetricSpace (CarnotHom G H) :=
  MetricSpace.induced restrictClosedUnitBall
    (fun L₁ L₂ h ↦ by
      ext x
      by_cases hx : x = 1
      · simp [hx]
      · have hpos : 0 < CarnotGroup.homNorm x := CarnotGroup.homNorm_pos_iff.mpr hx
        let u : closedBall (1 : G) 1 :=
          ⟨HomogeneousGroup.dilation (CarnotGroup.homNorm x)⁻¹ x, by
            rw [mem_closedBall, CarnotGroup.dist_one_right,
              CarnotGroup.homNorm_dilation (inv_pos.mpr hpos).le, inv_mul_cancel₀ hpos.ne']⟩
        have hu := congrArg (fun f : C(closedBall (1 : G) 1, H) ↦ f u) h
        dsimp [restrictClosedUnitBall, u] at hu
        have hx_eq : x = HomogeneousGroup.dilation (CarnotGroup.homNorm x) u.val :=
          (HomogeneousGroup.dilation_dilation_inv hpos x).symm
        rw [hx_eq, L₁.map_dilation hpos.le, L₂.map_dilation hpos.le, hu])
    inferInstance

/-- `restrictClosedUnitBall` is an isometry from `CarnotHom G H` into `C(closedBall 1 1, H)`. -/
theorem isometry_restrictClosedUnitBall :
    Isometry (restrictClosedUnitBall : CarnotHom G H → C(closedBall (1 : G) 1, H)) :=
  Isometry.of_dist_eq fun _ _ ↦ rfl

/-- Pointwise homogeneous distance bound `dist (L₁ x) (L₂ x) ≤ dist L₁ L₂ * homNorm x`. -/
theorem dist_apply_le (L₁ L₂ : CarnotHom G H) (x : G) :
    dist (L₁ x) (L₂ x) ≤ dist L₁ L₂ * CarnotGroup.homNorm x := by
  by_cases hx : x = 1
  · simp [hx]
  · have hpos : 0 < CarnotGroup.homNorm x := CarnotGroup.homNorm_pos_iff.mpr hx
    let u : closedBall (1 : G) 1 :=
      ⟨HomogeneousGroup.dilation (CarnotGroup.homNorm x)⁻¹ x, by
        rw [mem_closedBall, CarnotGroup.dist_one_right,
          CarnotGroup.homNorm_dilation (inv_pos.mpr hpos).le, inv_mul_cancel₀ hpos.ne']⟩
    have hu : dist (L₁ u.val) (L₂ u.val) ≤ dist L₁ L₂ :=
      ContinuousMap.dist_apply_le_dist (f := L₁.restrictClosedUnitBall)
        (g := L₂.restrictClosedUnitBall) u
    have hx_eq : x = HomogeneousGroup.dilation (CarnotGroup.homNorm x) u.val :=
      (HomogeneousGroup.dilation_dilation_inv hpos x).symm
    calc dist (L₁ x) (L₂ x)
      _ = dist (L₁ (HomogeneousGroup.dilation (CarnotGroup.homNorm x) u.val))
            (L₂ (HomogeneousGroup.dilation (CarnotGroup.homNorm x) u.val)) := by rw [← hx_eq]
      _ = CarnotGroup.homNorm x * dist (L₁ u.val) (L₂ u.val) := by
          rw [L₁.map_dilation hpos.le, L₂.map_dilation hpos.le, CarnotGroup.dist_dilation hpos.le]
      _ ≤ CarnotGroup.homNorm x * dist L₁ L₂ := mul_le_mul_of_nonneg_left hu hpos.le
      _ = dist L₁ L₂ * CarnotGroup.homNorm x := mul_comm _ _

/-- Distance characterization `dist L₁ L₂ ≤ C` (`C ≥ 0`) via pointwise bounds on the unit ball. -/
theorem dist_le_iff {L₁ L₂ : CarnotHom G H} {C : ℝ} (hC : 0 ≤ C) :
    dist L₁ L₂ ≤ C ↔ ∀ x : G, CarnotGroup.homNorm x ≤ 1 → dist (L₁ x) (L₂ x) ≤ C := by
  change dist L₁.restrictClosedUnitBall L₂.restrictClosedUnitBall ≤ C ↔ _
  rw [ContinuousMap.dist_le hC]
  exact ⟨fun h x hx ↦ h ⟨x, by rwa [mem_closedBall, CarnotGroup.dist_one_right]⟩,
    fun h u ↦ h u.val (by
      have hu := u.property
      rwa [mem_closedBall, CarnotGroup.dist_one_right] at hu)⟩

/-- Unit-sphere supremum formula `dist L₁ L₂ = sSup {dist (L₁ x) (L₂ x) | homNorm x = 1}`. -/
theorem dist_eq_sSup_sphere (L₁ L₂ : CarnotHom G H) :
    dist L₁ L₂ = sSup ((fun x : G ↦ dist (L₁ x) (L₂ x)) '' sphere (1 : G) 1) := by
  obtain ⟨x₁, hx₁⟩ := CarnotGroup.exists_homNorm_eq (G := G) zero_le_one
  have hne : (sphere (1 : G) 1).Nonempty :=
    ⟨x₁, by rw [mem_sphere, CarnotGroup.dist_one_right, hx₁]⟩
  have hcont : Continuous (fun x : G ↦ dist (L₁ x) (L₂ x)) :=
    L₁.continuous_toFun.dist L₂.continuous_toFun
  have hbdd : BddAbove ((fun x : G ↦ dist (L₁ x) (L₂ x)) '' sphere (1 : G) 1) :=
    ((isCompact_sphere (1 : G) 1).image hcont).bddAbove
  have hs_nn : 0 ≤ sSup ((fun x : G ↦ dist (L₁ x) (L₂ x)) '' sphere (1 : G) 1) :=
    dist_nonneg.trans
      (le_csSup hbdd ⟨x₁, by rw [mem_sphere, CarnotGroup.dist_one_right, hx₁], rfl⟩)
  apply le_antisymm
  · rw [dist_le_iff hs_nn]
    intro x hx
    by_cases hx0 : x = 1
    · simp [hx0, hs_nn]
    · have hpos : 0 < CarnotGroup.homNorm x := CarnotGroup.homNorm_pos_iff.mpr hx0
      let u : G := HomogeneousGroup.dilation (CarnotGroup.homNorm x)⁻¹ x
      have hu_sph : u ∈ sphere (1 : G) 1 := by
        rw [mem_sphere, CarnotGroup.dist_one_right,
          CarnotGroup.homNorm_dilation (inv_pos.mpr hpos).le, inv_mul_cancel₀ hpos.ne']
      have hx_eq : x = HomogeneousGroup.dilation (CarnotGroup.homNorm x) u :=
        (HomogeneousGroup.dilation_dilation_inv hpos x).symm
      calc dist (L₁ x) (L₂ x)
        _ = CarnotGroup.homNorm x * dist (L₁ u) (L₂ u) := by
            conv_lhs => rw [hx_eq]
            rw [L₁.map_dilation hpos.le, L₂.map_dilation hpos.le, CarnotGroup.dist_dilation hpos.le]
        _ ≤ 1 * dist (L₁ u) (L₂ u) := mul_le_mul_of_nonneg_right hx dist_nonneg
        _ ≤ sSup ((fun y : G ↦ dist (L₁ y) (L₂ y)) '' sphere (1 : G) 1) := by
            rw [one_mul]; exact le_csSup hbdd ⟨u, hu_sph, rfl⟩
  · refine csSup_le (hne.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    have hx1 : CarnotGroup.homNorm x = 1 := by
      rwa [mem_sphere, CarnotGroup.dist_one_right] at hx
    simpa [hx1] using dist_apply_le L₁ L₂ x

@[simp, grind =]
theorem dist_one_right_eq_opNorm (L : CarnotHom G H) : dist L 1 = L.opNorm := by
  rw [dist_eq_sSup_sphere, opNorm_eq_sSup_sphere]
  congr 1; ext r; simp [CarnotGroup.dist_one_right]

private theorem isClosed_range_restrictClosedUnitBall :
    IsClosed (range (restrictClosedUnitBall : CarnotHom G H → C(closedBall (1 : G) 1, H))) := by
  let B₁ : Type _ := closedBall (1 : G) 1
  have hcont_ev : ∀ u : B₁, Continuous (fun f : C(B₁, H) ↦ f u) := fun u ↦
    (LipschitzWith.of_dist_le_mul (K := 1) fun f g ↦ by
      simpa using ContinuousMap.dist_apply_le_dist u).continuous
  let e1 : B₁ := ⟨1, mem_closedBall_self zero_le_one⟩
  have hdil_in : ∀ {r : ℝ}, 0 < r → r ≤ 1 → ∀ u : B₁,
      HomogeneousGroup.dilation r u.val ∈ closedBall (1 : G) 1 := fun {r} hr _ u ↦ by
    have hu1 : CarnotGroup.homNorm u.val ≤ 1 := by
      have h := u.property; rwa [mem_closedBall, CarnotGroup.dist_one_right] at h
    rw [mem_closedBall, CarnotGroup.dist_one_right, CarnotGroup.homNorm_dilation hr.le]
    nlinarith [CarnotGroup.homNorm_nonneg u.val]
  let S : Set C(B₁, H) := {f | f e1 = 1} ∩
    (⋂ (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) (u : B₁),
      {f | f ⟨HomogeneousGroup.dilation r u.val, hdil_in hr hr1 u⟩ =
        HomogeneousGroup.dilation r (f u)}) ∩
    (⋂ (x : B₁) (y : B₁) (hxy : x.val * y.val ∈ closedBall (1 : G) 1),
      {f | f ⟨x.val * y.val, hxy⟩ = f x * f y})
  have hS_closed : IsClosed S :=
    ((isClosed_eq (hcont_ev e1) continuous_const).inter <|
      isClosed_iInter fun r ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
        isClosed_iInter fun u ↦ isClosed_eq (hcont_ev _)
          ((HomogeneousGroup.continuous_dilation r).comp (hcont_ev u))).inter <|
      isClosed_iInter fun x ↦ isClosed_iInter fun y ↦ isClosed_iInter fun _ ↦
        isClosed_eq (hcont_ev _) ((hcont_ev x).mul (hcont_ev y))
  suffices range (restrictClosedUnitBall : CarnotHom G H → C(B₁, H)) = S by rwa [this]
  ext f; constructor
  · rintro ⟨L, rfl⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · change L 1 = 1; exact map_one L
    · simp only [mem_iInter, mem_ofPred_eq]; intro r hr _ u; exact L.map_dilation hr.le u.val
    · simp only [mem_iInter, mem_ofPred_eq]; intro x y _; exact map_mul L x.val y.val
  · rintro ⟨⟨hf1, hfdil⟩, hfmul⟩
    simp only [mem_iInter, mem_ofPred_eq] at hfdil hfmul
    have hscaled_mem : ∀ (x : G) {R : ℝ}, 0 < R → CarnotGroup.homNorm x ≤ R →
        HomogeneousGroup.dilation R⁻¹ x ∈ closedBall (1 : G) 1 := fun x {R} hR hxR ↦ by
      rw [mem_closedBall, CarnotGroup.dist_one_right,
        CarnotGroup.homNorm_dilation (inv_pos.mpr hR).le, inv_mul_le_iff₀ hR, mul_one]
      exact hxR
    let F_scale : ∀ (x : G) (R : ℝ), 0 < R → CarnotGroup.homNorm x ≤ R → H := fun x R hR hxR ↦
      HomogeneousGroup.dilation R (f ⟨HomogeneousGroup.dilation R⁻¹ x, hscaled_mem x hR hxR⟩)
    have hle_case : ∀ (x : G) {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hx₁ : CarnotGroup.homNorm x ≤ R₁)
        (hR₂ : 0 < R₂) (hx₂ : CarnotGroup.homNorm x ≤ R₂), R₁ ≤ R₂ →
        F_scale x R₁ hR₁ hx₁ = F_scale x R₂ hR₂ hx₂ := by
      intro x R₁ R₂ hR₁ hx₁ hR₂ hx₂ hle
      let θ : ℝ := R₁ / R₂
      have hθ_pos : 0 < θ := div_pos hR₁ hR₂
      let u : B₁ := ⟨HomogeneousGroup.dilation R₁⁻¹ x, hscaled_mem x hR₁ hx₁⟩
      have hd_eq : HomogeneousGroup.dilation θ u.val = HomogeneousGroup.dilation R₂⁻¹ x := by
        dsimp [u]
        rw [HomogeneousGroup.dilation_dilation hθ_pos (inv_pos.mpr hR₁)]
        dsimp [θ]
        rw [div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ hR₁.ne', one_mul]
      have hf_θ' : f ⟨HomogeneousGroup.dilation R₂⁻¹ x, hscaled_mem x hR₂ hx₂⟩ =
          HomogeneousGroup.dilation θ (f u) :=
        (congrArg f (Subtype.ext hd_eq.symm)).trans (hfdil θ hθ_pos ((div_le_one hR₂).mpr hle) u)
      dsimp [F_scale]
      rw [hf_θ', HomogeneousGroup.dilation_dilation hR₂ hθ_pos]
      dsimp [θ]; rw [mul_div_cancel₀ _ hR₂.ne']
    let R_of : G → ℝ := fun x ↦ max 1 (CarnotGroup.homNorm x + 1)
    have hR_pos : ∀ x : G, 0 < R_of x := fun x ↦ lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hR_ge : ∀ x : G, CarnotGroup.homNorm x ≤ R_of x := fun x ↦
      (le_add_of_nonneg_right zero_le_one).trans (le_max_right 1 _)
    let F : G → H := fun x ↦ F_scale x (R_of x) (hR_pos x) (hR_ge x)
    have hF_eq : ∀ (x : G) {R : ℝ} (hR : 0 < R) (hxR : CarnotGroup.homNorm x ≤ R),
        F x = F_scale x R hR hxR := fun x {R} hR hxR ↦ by
      rcases le_total (R_of x) R with hle | hge
      · exact hle_case x (hR_pos x) (hR_ge x) hR hxR hle
      · exact (hle_case x hR hxR (hR_pos x) (hR_ge x) hge).symm
    have hF_on_B : ∀ u : B₁, F u.val = f u := fun u ↦ by
      rw [hF_eq u.val zero_lt_one (by
        have h := u.property
        rwa [mem_closedBall, CarnotGroup.dist_one_right] at h)]
      dsimp [F_scale]; simp
    have hF_mul : ∀ x y : G, F (x * y) = F x * F y := fun x y ↦ by
      let R : ℝ := CarnotGroup.homNorm x + CarnotGroup.homNorm y + 1
      have hR : 0 < R := by linarith [CarnotGroup.homNorm_nonneg x, CarnotGroup.homNorm_nonneg y]
      have hxR : CarnotGroup.homNorm x ≤ R := by linarith [CarnotGroup.homNorm_nonneg y]
      have hyR : CarnotGroup.homNorm y ≤ R := by linarith [CarnotGroup.homNorm_nonneg x]
      have hxyR : CarnotGroup.homNorm (x * y) ≤ R :=
        (CarnotGroup.homNorm_mul_le x y).trans (by linarith)
      rw [hF_eq (x * y) hR hxyR, hF_eq x hR hxR, hF_eq y hR hyR]
      dsimp [F_scale]
      let ux : B₁ := ⟨HomogeneousGroup.dilation R⁻¹ x, hscaled_mem x hR hxR⟩
      let uy : B₁ := ⟨HomogeneousGroup.dilation R⁻¹ y, hscaled_mem y hR hyR⟩
      have hprod_eq : HomogeneousGroup.dilation R⁻¹ (x * y) = ux.val * uy.val :=
        HomogeneousGroup.dilation_mul (inv_pos.mpr hR) x y
      have hprod_mem : ux.val * uy.val ∈ closedBall (1 : G) 1 :=
        hprod_eq ▸ hscaled_mem (x * y) hR hxyR
      rw [show (⟨HomogeneousGroup.dilation R⁻¹ (x * y), hscaled_mem (x * y) hR hxyR⟩ : B₁) =
        ⟨ux.val * uy.val, hprod_mem⟩ from Subtype.ext hprod_eq,
        hfmul ux uy hprod_mem, HomogeneousGroup.dilation_mul hR]
    have hF_dil : ∀ {r : ℝ}, 0 < r → ∀ x : G,
        F (HomogeneousGroup.dilation r x) = HomogeneousGroup.dilation r (F x) := fun {r} hr x ↦ by
      let R : ℝ := CarnotGroup.homNorm x + 1
      have hR : 0 < R := by linarith [CarnotGroup.homNorm_nonneg x]
      have hxR : CarnotGroup.homNorm x ≤ R := by linarith
      have hrxR : CarnotGroup.homNorm (HomogeneousGroup.dilation r x) ≤ r * R := by
        rw [CarnotGroup.homNorm_dilation hr.le]; exact mul_le_mul_of_nonneg_left hxR hr.le
      rw [hF_eq (HomogeneousGroup.dilation r x) (mul_pos hr hR) hrxR, hF_eq x hR hxR]
      dsimp [F_scale]
      have hd_eq : HomogeneousGroup.dilation (r * R)⁻¹ (HomogeneousGroup.dilation r x) =
          HomogeneousGroup.dilation R⁻¹ x := by
        rw [HomogeneousGroup.dilation_dilation (inv_pos.mpr (mul_pos hr hR)) hr,
          mul_inv, mul_right_comm, inv_mul_cancel₀ hr.ne', one_mul]
      rw [show (⟨HomogeneousGroup.dilation (r * R)⁻¹ (HomogeneousGroup.dilation r x),
        hscaled_mem _ (mul_pos hr hR) hrxR⟩ : B₁) =
        ⟨HomogeneousGroup.dilation R⁻¹ x, hscaled_mem x hR hxR⟩ from Subtype.ext hd_eq,
        HomogeneousGroup.dilation_dilation hr hR]
    have hF_cont : Continuous F := by
      rw [continuous_iff_continuousAt]; intro x₀
      let R : ℝ := CarnotGroup.homNorm x₀ + 2
      have hR : 0 < R := by linarith [CarnotGroup.homNorm_nonneg x₀]
      let U : Set G := ball (1 : G) R
      let G_loc : U → H := fun z ↦
        HomogeneousGroup.dilation R (f ⟨HomogeneousGroup.dilation R⁻¹ z.val,
          hscaled_mem z.val hR (by
            have hz := z.property
            rw [mem_ball, CarnotGroup.dist_one_right] at hz
            exact hz.le)⟩)
      have hG_cont : Continuous G_loc :=
        (HomogeneousGroup.continuous_dilation R).comp <| f.continuous.comp <|
          Continuous.subtype_mk
            ((HomogeneousGroup.continuous_dilation R⁻¹).comp continuous_subtypeVal) _
      have hFrestr : U.domRestrict F = G_loc := by
        ext z; exact hF_eq z.val hR (by
          have hz := z.property
          rw [mem_ball, CarnotGroup.dist_one_right] at hz
          exact hz.le)
      exact (continuousOn_iff_continuous_domRestrict.mpr (hFrestr ▸ hG_cont)).continuousAt
        (isOpen_ball.mem_nhds (by rw [mem_ball, CarnotGroup.dist_one_right]; linarith))
    exact ⟨⟨⟨⟨F, (hF_on_B e1).trans hf1⟩, hF_mul⟩, hF_dil, hF_cont⟩, by ext u; exact hF_on_B u⟩

/-- `CarnotHom G H` is a complete metric space under `d_HHom`. -/
instance instCompleteSpace : CompleteSpace (CarnotHom G H) :=
  isometry_restrictClosedUnitBall.isUniformInducing.completeSpace
    isClosed_range_restrictClosedUnitBall.isComplete

/-- `CarnotHom G H` is second countable under `d_HHom`. -/
instance instSecondCountableTopology : SecondCountableTopology (CarnotHom G H) :=
  isometry_restrictClosedUnitBall.isEmbedding.isInducing.secondCountableTopology

/-- `CarnotHom G H` is separable under `d_HHom`. -/
instance instSeparableSpace : SeparableSpace (CarnotHom G H) := inferInstance

/-- `CarnotHom G H` is a `PolishSpace` under `d_HHom`. -/
instance instPolishSpace : PolishSpace (CarnotHom G H) := inferInstance

private theorem piOne_apply_eq_zero_of_mem_commutator (L : CarnotHom G H) {z : G}
    (hz : z ∈ commutator G) : CarnotGroup.piOne (L z) = 0 := by
  let φ : G →* Multiplicative (EuclideanSpace ℝ (Fin (CarnotGroup.horDim H))) :=
    (CarnotGroup.piOneMonoidHom (G := H)).comp L.toMonoidHom
  have hsub : commutator G ≤ φ.ker := by
    rw [commutator_eq_closure, Subgroup.closure_le]
    rintro _ ⟨a, b, rfl⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker, commutatorElement_def, map_mul, map_mul,
      map_mul, map_inv, map_inv, mul_right_comm (φ a) (φ b) (φ a)⁻¹, mul_inv_cancel,
      one_mul, mul_inv_cancel]
  have hker := hsub hz
  rw [MonoidHom.mem_ker] at hker
  have hadd := congrArg Multiplicative.toAdd hker
  simpa [φ] using hadd

/-- Every Carnot homomorphism annihilates `ker piOne` after applying `piOne` on the target:
`piOne x = 0 → piOne (L x) = 0`. -/
theorem piOne_apply_eq_zero_of_piOne_eq_zero (L : CarnotHom G H) {x : G}
    (hx : CarnotGroup.piOne x = 0) : CarnotGroup.piOne (L x) = 0 :=
  piOne_apply_eq_zero_of_mem_commutator L (CarnotGroup.ker_piOne_le_commutator hx)

/-- If `piOne x = piOne y`, then `piOne (L x) = piOne (L y)`. -/
theorem piOne_apply_eq_of_piOne_eq (L : CarnotHom G H) {x y : G}
    (h : CarnotGroup.piOne x = CarnotGroup.piOne y) :
    CarnotGroup.piOne (L x) = CarnotGroup.piOne (L y) := by
  have hker : CarnotGroup.piOne (x⁻¹ * y) = 0 := by
    rw [CarnotGroup.piOne_mul, CarnotGroup.piOne_inv, h, neg_add_cancel]
  have h0 := L.piOne_apply_eq_zero_of_piOne_eq_zero hker
  rw [map_mul, map_inv, CarnotGroup.piOne_mul, CarnotGroup.piOne_inv, neg_add_eq_zero] at h0
  exact h0

/-- Continuous linear map
`EuclideanSpace ℝ (Fin (horDim G)) →L[ℝ] EuclideanSpace ℝ (Fin (horDim H))` induced on the
horizontal layer by a Carnot homomorphism `L : CarnotHom G H`. -/
noncomputable def horizontalLinearMap (L : CarnotHom G H) :
    EuclideanSpace ℝ (Fin (CarnotGroup.horDim G)) →L[ℝ]
      EuclideanSpace ℝ (Fin (CarnotGroup.horDim H)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ CarnotGroup.piOne (L (CarnotGroup.horizontalEmbed v))
      map_add' := fun u v ↦ by
        have hpi : CarnotGroup.piOne (CarnotGroup.horizontalEmbed (u + v)) =
            CarnotGroup.piOne (CarnotGroup.horizontalEmbed u *
              CarnotGroup.horizontalEmbed v) := by
          rw [CarnotGroup.piOne_horizontalEmbed, CarnotGroup.piOne_mul,
            CarnotGroup.piOne_horizontalEmbed, CarnotGroup.piOne_horizontalEmbed]
        rw [L.piOne_apply_eq_of_piOne_eq hpi, map_mul, CarnotGroup.piOne_mul]
      map_smul' := fun r v ↦ by
        dsimp
        rcases le_or_gt 0 r with hr | hr
        · rw [CarnotGroup.horizontalEmbed_smul hr, L.map_dilation hr,
            CarnotGroup.piOne_dilation hr]
        · have hneg : 0 ≤ -r := by linarith
          have hr_eq : r • v = -((-r) • v) := by simp
          rw [hr_eq, CarnotGroup.horizontalEmbed_neg, map_inv, CarnotGroup.piOne_inv,
            CarnotGroup.horizontalEmbed_smul hneg, L.map_dilation hneg,
            CarnotGroup.piOne_dilation hneg, neg_smul, neg_neg] }

@[simp, grind =]
theorem horizontalLinearMap_apply (L : CarnotHom G H)
    (v : EuclideanSpace ℝ (Fin (CarnotGroup.horDim G))) :
    L.horizontalLinearMap v = CarnotGroup.piOne (L (CarnotGroup.horizontalEmbed v)) := rfl

/-- Commutation of `CarnotHom` with horizontal projections:
`piOne (L x) = L.horizontalLinearMap (piOne x)`. -/
theorem piOne_apply_eq_horizontalLinearMap (L : CarnotHom G H) (x : G) :
    CarnotGroup.piOne (L x) = L.horizontalLinearMap (CarnotGroup.piOne x) := by
  apply L.piOne_apply_eq_of_piOne_eq
  rw [CarnotGroup.piOne_horizontalEmbed]

end Core

section CompSection

variable {G H K : Type*}
  [Group G] [MetricSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CarnotGroup G]
  [Group H] [MetricSpace H] [IsTopologicalGroup H]
  [MeasurableSpace H] [BorelSpace H] [CarnotGroup H]
  [Group K] [MetricSpace K] [IsTopologicalGroup K]
  [MeasurableSpace K] [BorelSpace K] [CarnotGroup K]

/-- Composition of Carnot homomorphisms. -/
def comp (L₂ : CarnotHom H K) (L₁ : CarnotHom G H) : CarnotHom G K where
  toMonoidHom := L₂.toMonoidHom.comp L₁.toMonoidHom
  map_dilation' {r} hr x := by
    change L₂ (L₁ (HomogeneousGroup.dilation r x)) = HomogeneousGroup.dilation r (L₂ (L₁ x))
    rw [L₁.map_dilation hr.le, L₂.map_dilation hr.le]
  continuous_toFun := L₂.continuous_toFun.comp L₁.continuous_toFun

@[simp, grind =]
theorem comp_apply (L₂ : CarnotHom H K) (L₁ : CarnotHom G H) (x : G) :
    CarnotHom.comp L₂ L₁ x = L₂ (L₁ x) := rfl

/-- Submultiplicativity `opNorm (L₂.comp L₁) ≤ opNorm L₂ * opNorm L₁`. -/
theorem opNorm_comp_le (L₂ : CarnotHom H K) (L₁ : CarnotHom G H) :
    (CarnotHom.comp L₂ L₁).opNorm ≤ L₂.opNorm * L₁.opNorm := by
  rw [opNorm_def]
  refine csSup_le ⟨0, 1, mem_closedBall_self zero_le_one, by simp⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  have h1 : CarnotGroup.homNorm x ≤ 1 := by
    rw [← CarnotGroup.dist_one_right]; exact mem_closedBall.mp hx
  calc CarnotGroup.homNorm (CarnotHom.comp L₂ L₁ x)
    _ ≤ L₂.opNorm * CarnotGroup.homNorm (L₁ x) := L₂.homNorm_apply_le (L₁ x)
    _ ≤ L₂.opNorm * (L₁.opNorm * CarnotGroup.homNorm x) :=
        mul_le_mul_of_nonneg_left (L₁.homNorm_apply_le x) L₂.opNorm_nonneg
    _ ≤ L₂.opNorm * (L₁.opNorm * 1) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left h1 L₁.opNorm_nonneg) L₂.opNorm_nonneg
    _ = L₂.opNorm * L₁.opNorm := by ring

end CompSection

section HorizontalLines

variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CarnotGroup G]

/-- Canonical `Fact (1 ≤ 1)` instance enabling `Multiplicative (EuclideanSpace ℝ (Fin 1))` as a
1D Carnot group. -/
instance instFactOneLeOne : Fact (1 ≤ 1) := ⟨le_rfl⟩

/-- Canonical 1D Carnot homomorphism `ℝ → G` tracing the horizontal line generated by
`v : EuclideanSpace ℝ (Fin (horDim G))`. -/
noncomputable def horizontalLine (v : EuclideanSpace ℝ (Fin (CarnotGroup.horDim G))) :
    CarnotHom (Multiplicative (EuclideanSpace ℝ (Fin 1))) G where
  toFun u := CarnotGroup.horizontalEmbed ((Multiplicative.toAdd u 0) • v)
  map_one' := by
    change CarnotGroup.horizontalEmbed (((0 : EuclideanSpace ℝ (Fin 1)) 0) • v) = 1
    simp
  map_mul' u₁ u₂ := by
    change CarnotGroup.horizontalEmbed
      (((Multiplicative.toAdd u₁ + Multiplicative.toAdd u₂) 0) • v) = _
    rw [PiLp.add_apply, CarnotGroup.horizontalEmbed_add_smul]
  map_dilation' {r} hr u := by
    rw [show Multiplicative.toAdd (HomogeneousGroup.dilation r u) 0 =
        r * Multiplicative.toAdd u 0 by
      rw [CarnotGroup.toAdd_dilation_euclidean, PiLp.smul_apply, smul_eq_mul],
      mul_smul, CarnotGroup.horizontalEmbed_smul hr.le]
  continuous_toFun := CarnotGroup.continuous_horizontalEmbed.comp
    ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).smul continuous_const)

@[simp, grind =]
theorem horizontalLine_apply (v : EuclideanSpace ℝ (Fin (CarnotGroup.horDim G)))
    (u : Multiplicative (EuclideanSpace ℝ (Fin 1))) :
    horizontalLine v u = CarnotGroup.horizontalEmbed ((Multiplicative.toAdd u 0) • v) := rfl

/-- `horizontalLine` preserves norms: `opNorm (horizontalLine v) = ‖v‖`. -/
@[simp, grind =]
theorem opNorm_horizontalLine (v : EuclideanSpace ℝ (Fin (CarnotGroup.horDim G))) :
    (horizontalLine v).opNorm = ‖v‖ := by
  rw [opNorm_eq_sSup_sphere]
  let u₁ : Multiplicative (EuclideanSpace ℝ (Fin 1)) :=
    Multiplicative.ofAdd (EuclideanSpace.single 0 1)
  have hu₁ : u₁ ∈ sphere (1 : Multiplicative (EuclideanSpace ℝ (Fin 1))) 1 := by
    rw [mem_sphere, CarnotGroup.dist_one_right]
    change dist (0 : EuclideanSpace ℝ (Fin 1)) (EuclideanSpace.single 0 1) = 1
    rw [dist_zero_left, PiLp.norm_single, Real.norm_eq_abs, abs_one]
  apply le_antisymm
  · refine csSup_le ⟨_, u₁, hu₁, rfl⟩ ?_
    rintro _ ⟨u, hu, rfl⟩
    have hnorm_u : ‖Multiplicative.toAdd u‖ = 1 := by
      rw [mem_sphere, CarnotGroup.dist_one_right, CarnotGroup.homNorm_def] at hu
      change dist (0 : EuclideanSpace ℝ (Fin 1)) (Multiplicative.toAdd u) = 1 at hu
      rwa [dist_zero_left] at hu
    have habs : |Multiplicative.toAdd u 0| = 1 := by
      have hsq : Multiplicative.toAdd u 0 ^ 2 = 1 := by
        have h := congrArg (· ^ 2) hnorm_u
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, one_pow] at h
        simpa [Real.norm_eq_abs, sq_abs] using h
      exact (sq_eq_one_iff.mp hsq).elim (fun h ↦ by simp [h]) (fun h ↦ by simp [h])
    simp [horizontalLine_apply, norm_smul, Real.norm_eq_abs, habs]
  · have hbdd : BddAbove
        ((fun u : Multiplicative (EuclideanSpace ℝ (Fin 1)) ↦
          CarnotGroup.homNorm (horizontalLine v u)) '' sphere 1 1) :=
      ((isCompact_sphere 1 1).image
        (CarnotGroup.continuous_homNorm.comp (horizontalLine v).continuous_toFun)).bddAbove
    have hval : CarnotGroup.homNorm (horizontalLine v u₁) = ‖v‖ := by
      simp [u₁, horizontalLine_apply]
    exact hval ▸ le_csSup hbdd ⟨u₁, hu₁, rfl⟩

end HorizontalLines

end CarnotHom

/-! ### 3. Pansu Differentiability of Maps and Curves -/

section PansuDifferentiability

variable {G H : Type*}
  [Group G] [MetricSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CarnotGroup G]
  [Group H] [MetricSpace H] [IsTopologicalGroup H]
  [MeasurableSpace H] [BorelSpace H] [CarnotGroup H]

/-- **Pansu differentiability of a map** `f : G → H` at `x₀ : G` within `s : Set G` with Pansu
differential `L : CarnotHom G H`: the first-order Carnot metric remainder
`dist (f x) (f x₀ * L (x₀⁻¹ * x)) / dist x x₀` converges to `0` as `x → x₀` in `𝓝[s \ {x₀}] x₀`. -/
def HasPansuDerivWithinAt (f : G → H) (L : CarnotHom G H) (s : Set G) (x₀ : G) : Prop :=
  Tendsto (fun x ↦ dist (f x) (f x₀ * L (x₀⁻¹ * x)) / dist x x₀) (𝓝[s \ {x₀}] x₀) (𝓝 0)

/-- Definitional unfolding of `HasPansuDerivWithinAt`. -/
theorem hasPansuDerivWithinAt_def (f : G → H) (L : CarnotHom G H) (s : Set G) (x₀ : G) :
    HasPansuDerivWithinAt f L s x₀ ↔
      Tendsto (fun x ↦ dist (f x) (f x₀ * L (x₀⁻¹ * x)) / dist x x₀) (𝓝[s \ {x₀}] x₀) (𝓝 0) :=
  Iff.rfl

/-- Equivalence between the metric formulation `dist (f x) (f x₀ * L (x₀⁻¹ * x)) / dist x x₀ → 0`
and the homogeneous-norm quotient
`homNorm ((L (x₀⁻¹ * x))⁻¹ * ((f x₀)⁻¹ * f x)) / homNorm (x₀⁻¹ * x) → 0`. -/
theorem hasPansuDerivWithinAt_iff_homNorm (f : G → H) (L : CarnotHom G H) (s : Set G) (x₀ : G) :
    HasPansuDerivWithinAt f L s x₀ ↔
      Tendsto
        (fun x ↦ CarnotGroup.homNorm ((L (x₀⁻¹ * x))⁻¹ * ((f x₀)⁻¹ * f x)) /
          CarnotGroup.homNorm (x₀⁻¹ * x))
        (𝓝[s \ {x₀}] x₀) (𝓝 0) := by
  refine tendsto_congr fun x ↦ ?_
  have hnum : dist (f x) (f x₀ * L (x₀⁻¹ * x)) =
      CarnotGroup.homNorm ((L (x₀⁻¹ * x))⁻¹ * ((f x₀)⁻¹ * f x)) := by
    rw [dist_comm, CarnotGroup.dist_eq_homNorm, mul_inv_rev, mul_assoc]
  rw [hnum, dist_comm x x₀, CarnotGroup.dist_eq_homNorm x₀ x]

/-- A map `f : G → H` is **Pansu differentiable within `s` at `x₀`** if it admits a Pansu
differential `L : CarnotHom G H` at `x₀` within `s`. -/
def PansuDifferentiableWithinAt (f : G → H) (s : Set G) (x₀ : G) : Prop :=
  ∃ L : CarnotHom G H, HasPansuDerivWithinAt f L s x₀

/-- Definitional unfolding of `PansuDifferentiableWithinAt`. -/
theorem pansuDifferentiableWithinAt_iff (f : G → H) (s : Set G) (x₀ : G) :
    PansuDifferentiableWithinAt f s x₀ ↔ ∃ L : CarnotHom G H, HasPansuDerivWithinAt f L s x₀ :=
  Iff.rfl

/-- Every `CarnotHom` `L : CarnotHom G H` has itself as exact Pansu differential on every set `s` at
every point `x₀ : G`. -/
theorem CarnotHom.hasPansuDerivWithinAt (L : CarnotHom G H) (s : Set G) (x₀ : G) :
    HasPansuDerivWithinAt L L s x₀ := by
  rw [hasPansuDerivWithinAt_def]
  have hzero : (fun x : G ↦ dist (L x) (L x₀ * L (x₀⁻¹ * x)) / dist x x₀) = fun _ ↦ 0 := by
    ext x
    rw [← map_mul, mul_inv_cancel_left, dist_self, zero_div]
  rw [hzero]
  exact tendsto_const_nhds

/-- **Curve Pansu differentiability** of `γ : ℝ → G` at `t₀ : ℝ` within `dom : Set ℝ` with
horizontal Pansu velocity `v : EuclideanSpace ℝ (Fin (horDim G))`: the Carnot metric remainder
`dist ((γ t₀)⁻¹ * γ t) (horizontalEmbed ((t - t₀) • v)) / |t - t₀|` tends to `0` along
`𝓝[dom \ {t₀}] t₀`. -/
def HasCurvePansuDerivWithinAt (γ : ℝ → G)
    (v : EuclideanSpace ℝ (Fin (CarnotGroup.horDim G))) (dom : Set ℝ) (t₀ : ℝ) : Prop :=
  Tendsto
    (fun t ↦ dist ((γ t₀)⁻¹ * γ t) (CarnotGroup.horizontalEmbed ((t - t₀) • v)) / |t - t₀|)
    (𝓝[dom \ {t₀}] t₀) (𝓝 0)

/-- Definitional unfolding of `HasCurvePansuDerivWithinAt`. -/
theorem hasCurvePansuDerivWithinAt_def (γ : ℝ → G)
    (v : EuclideanSpace ℝ (Fin (CarnotGroup.horDim G))) (dom : Set ℝ) (t₀ : ℝ) :
    HasCurvePansuDerivWithinAt γ v dom t₀ ↔
      Tendsto
        (fun t ↦ dist ((γ t₀)⁻¹ * γ t) (CarnotGroup.horizontalEmbed ((t - t₀) • v)) / |t - t₀|)
        (𝓝[dom \ {t₀}] t₀) (𝓝 0) :=
  Iff.rfl

/-- A curve `γ : ℝ → G` is **Pansu differentiable within `dom` at `t₀`** if it admits a horizontal
Pansu velocity `v` at `t₀` within `dom`. -/
def CurvePansuDifferentiableWithinAt (γ : ℝ → G) (dom : Set ℝ) (t₀ : ℝ) : Prop :=
  ∃ v : EuclideanSpace ℝ (Fin (CarnotGroup.horDim G)), HasCurvePansuDerivWithinAt γ v dom t₀

/-- Definitional unfolding of `CurvePansuDifferentiableWithinAt`. -/
theorem curvePansuDifferentiableWithinAt_iff (γ : ℝ → G) (dom : Set ℝ) (t₀ : ℝ) :
    CurvePansuDifferentiableWithinAt γ dom t₀ ↔
      ∃ v : EuclideanSpace ℝ (Fin (CarnotGroup.horDim G)), HasCurvePansuDerivWithinAt γ v dom t₀ :=
  Iff.rfl

/-- Selected curve Pansu derivative `Dγ(t₀)` within `dom`, returning `0` when `γ` is not Pansu
differentiable within `dom` at `t₀`. -/
noncomputable def curvePansuDerivWithin (γ : ℝ → G) (dom : Set ℝ) (t₀ : ℝ) :
    EuclideanSpace ℝ (Fin (CarnotGroup.horDim G)) :=
  @dite _ (CurvePansuDifferentiableWithinAt γ dom t₀) (Classical.propDecidable _)
    (fun h ↦ Classical.choose h) (fun _ ↦ 0)

/-- Right-sided difference-quotient limit: for `t → t₀` within `dom ∩ Ioi t₀`,
`dilation (t - t₀)⁻¹ ((γ t₀)⁻¹ * γ t) → horizontalEmbed v`. -/
theorem HasCurvePansuDerivWithinAt.tendsto_dilation_Ioi {γ : ℝ → G}
    {v : EuclideanSpace ℝ (Fin (CarnotGroup.horDim G))} {dom : Set ℝ} {t₀ : ℝ}
    (hγ : HasCurvePansuDerivWithinAt γ v dom t₀) :
    Tendsto (fun t ↦ HomogeneousGroup.dilation (t - t₀)⁻¹ ((γ t₀)⁻¹ * γ t))
      (𝓝[dom ∩ Ioi t₀] t₀) (𝓝 (CarnotGroup.horizontalEmbed v)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hsub : dom ∩ Ioi t₀ ⊆ dom \ {t₀} := fun t ⟨htd, hti⟩ ↦ ⟨htd, ne_of_gt hti⟩
  have hlim := (Metric.tendsto_nhds.mp (hγ.mono_left (nhdsWithin_mono t₀ hsub))) ε hε
  filter_upwards [hlim, self_mem_nhdsWithin] with t ht ⟨_, ht_gt⟩
  have hpos : 0 < t - t₀ := sub_pos.mpr ht_gt
  have heq : dist (HomogeneousGroup.dilation (t - t₀)⁻¹ ((γ t₀)⁻¹ * γ t))
      (CarnotGroup.horizontalEmbed v) =
      dist ((γ t₀)⁻¹ * γ t) (CarnotGroup.horizontalEmbed ((t - t₀) • v)) / |t - t₀| := by
    have hv : CarnotGroup.horizontalEmbed v =
        HomogeneousGroup.dilation (t - t₀)⁻¹
          (CarnotGroup.horizontalEmbed ((t - t₀) • v)) := by
      rw [CarnotGroup.horizontalEmbed_smul hpos.le,
        HomogeneousGroup.dilation_dilation (inv_pos.mpr hpos) hpos,
        inv_mul_cancel₀ hpos.ne', HomogeneousGroup.dilation_one]
    conv_lhs => rw [hv]
    rw [CarnotGroup.dist_dilation (inv_pos.mpr hpos).le, abs_of_pos hpos, div_eq_inv_mul]
  rw [heq]
  have hnn : 0 ≤ dist ((γ t₀)⁻¹ * γ t) (CarnotGroup.horizontalEmbed ((t - t₀) • v)) / |t - t₀| :=
    div_nonneg dist_nonneg (abs_nonneg _)
  rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at ht

/-- Compatibility of the curve Pansu derivative with the horizontal projection: if `γ` has curve
Pansu derivative `v` within `dom` at `t₀`, then `piOne ∘ γ` has classical derivative `v` within
`dom` at `t₀`. -/
theorem HasCurvePansuDerivWithinAt.hasDerivWithinAt_piOne {γ : ℝ → G}
    {v : EuclideanSpace ℝ (Fin (CarnotGroup.horDim G))} {dom : Set ℝ} {t₀ : ℝ}
    (hγ : HasCurvePansuDerivWithinAt γ v dom t₀) :
    HasDerivWithinAt (CarnotGroup.piOne ∘ γ) v dom t₀ := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hzero : Tendsto (fun t ↦ ‖slope (CarnotGroup.piOne ∘ γ) t₀ t - v‖)
      (𝓝[dom \ {t₀}] t₀) (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hγ
    filter_upwards [self_mem_nhdsWithin] with t ⟨_, hne⟩
    have hsub_ne : t - t₀ ≠ 0 := sub_ne_zero.mpr hne
    have hsl : slope (CarnotGroup.piOne ∘ γ) t₀ t - v =
        (t - t₀)⁻¹ • (CarnotGroup.piOne ((γ t₀)⁻¹ * γ t) -
          CarnotGroup.piOne (CarnotGroup.horizontalEmbed ((t - t₀) • v))) := by
      rw [slope_def_module, Function.comp_apply, Function.comp_apply, CarnotGroup.piOne_mul,
        CarnotGroup.piOne_inv, CarnotGroup.piOne_horizontalEmbed, neg_add_eq_sub, smul_sub,
        smul_sub, smul_sub, inv_smul_smul₀ hsub_ne]
    rw [hsl, norm_smul, norm_inv, Real.norm_eq_abs, div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (abs_nonneg _))
    have hlip := CarnotGroup.lipschitzWith_piOne.dist_le_mul ((γ t₀)⁻¹ * γ t)
      (CarnotGroup.horizontalEmbed ((t - t₀) • v))
    rwa [NNReal.coe_one, one_mul, dist_eq_norm] at hlip
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hzero

/-- Uniqueness of the curve Pansu derivative at any accumulation point `t₀` of `dom`. -/
theorem HasCurvePansuDerivWithinAt.unique {γ : ℝ → G}
    {v₁ v₂ : EuclideanSpace ℝ (Fin (CarnotGroup.horDim G))} {dom : Set ℝ} {t₀ : ℝ}
    (h₁ : HasCurvePansuDerivWithinAt γ v₁ dom t₀)
    (h₂ : HasCurvePansuDerivWithinAt γ v₂ dom t₀)
    (hacc : AccPt t₀ (𝓟 dom)) : v₁ = v₂ := by
  have hnb : (𝓝[dom \ {t₀}] t₀).NeBot := by
    rwa [accPt_principal_iff_clusterPt] at hacc
  exact tendsto_nhds_unique' hnb
    (hasDerivWithinAt_iff_tendsto_slope.mp h₁.hasDerivWithinAt_piOne)
    (hasDerivWithinAt_iff_tendsto_slope.mp h₂.hasDerivWithinAt_piOne)

end PansuDifferentiability

/-! ### 4. Negative Witness: Non-Homogeneous Continuous Group Homomorphism -/

namespace CarnotGroup

/-- Vertical continuous group homomorphism `ℝ →* HeisenbergGroupN 1` sending `t ↦ ⟨0, 0, t 0⟩`,
used as a negative witness showing that a continuous group homomorphism between Carnot groups need
not be a `CarnotHom`. -/
def verticalHomHeisenbergOne :
    Multiplicative (EuclideanSpace ℝ (Fin 1)) →* HeisenbergGroupN 1 where
  toFun u := ⟨0, 0, Multiplicative.toAdd u 0⟩
  map_one' := by ext j <;> simp
  map_mul' _ _ := by
    ext j
    · simp
    · simp
    · simp

/-- Continuity of `verticalHomHeisenbergOne`. -/
theorem continuous_verticalHomHeisenbergOne : Continuous verticalHomHeisenbergOne := by
  rw [← HeisenbergGroupN.homeomorphProd.comp_continuous_iff]
  refine continuous_const.prodMk (continuous_const.prodMk ?_)
  exact PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0

/-- Negative witness: `verticalHomHeisenbergOne` is a continuous group homomorphism between
nontrivial Carnot groups that fails positive dilation equivariance at `r = 2`. -/
theorem not_map_dilation_verticalHomHeisenbergOne :
    ¬ ∀ (r : ℝ), 0 < r → ∀ u : Multiplicative (EuclideanSpace ℝ (Fin 1)),
      verticalHomHeisenbergOne (HomogeneousGroup.dilation r u) =
        HomogeneousGroup.dilation r (verticalHomHeisenbergOne u) := by
  intro hdil
  let u₁ : Multiplicative (EuclideanSpace ℝ (Fin 1)) :=
    Multiplicative.ofAdd (EuclideanSpace.single 0 1)
  have h2 := congrArg HeisenbergGroupN.τ (hdil 2 zero_lt_two u₁)
  rw [HeisenbergGroupN.homogeneousGroup_dilation_eq] at h2
  have hlhs : (verticalHomHeisenbergOne (HomogeneousGroup.dilation 2 u₁)).τ = 2 := by
    change Multiplicative.toAdd (HomogeneousGroup.dilation 2 u₁) 0 = 2
    rw [toAdd_dilation_euclidean]
    simp [u₁]
  have hrhs : (HeisenbergGroupN.dilation 2 (verticalHomHeisenbergOne u₁)).τ = 4 := by
    simp [verticalHomHeisenbergOne, u₁]
    norm_num
  linarith

end CarnotGroup
