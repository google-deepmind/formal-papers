module

public import Mathlib.Analysis.Complex.Circle
public import PaperLib.Analysis.CoronaCauchyBeltrami.RiemannUniformization
public import PaperLib.Topology.GeometricManifolds.Developing

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TauCeti.Geometry.Manifold.PullbackGroupoid
import TauCeti.Geometry.Manifold.Topology

/-!
# Orientation-Preserving Euclidean Motions and Euclidean Cone Surfaces

This module develops orientation-preserving planar Euclidean motions $\mathrm{SE}(2) =
\mathbb{C} \rtimes S^1$, cyclic rotation subgroups $C_n \le S^1$, and the foundational theory
of Euclidean cone surfaces on Riemann surfaces together with their flat developing maps and
rotational holonomy.

## Main declarations

- `TauCeti.EuclideanMotion2D`, `TauCeti.EuclideanMotion2D.rotPart`,
  `TauCeti.EuclideanMotion2D.translation`, `TauCeti.EuclideanMotion2D.rotationAbout`,
  `TauCeti.EuclideanMotion2D.rotationAbout_mul_inv`,
  `TauCeti.EuclideanMotion2D.rotationAbout_mul_inv_ne_one`,
  `TauCeti.EuclideanMotion2D.commutator_eq_translation`,
  `TauCeti.EuclideanMotion2D.rotPart_commutator`,
  `TauCeti.EuclideanMotion2D.commutator_eq_one_iff_same_fixedPoint`,
  `TauCeti.EuclideanMotion2D.mem_smulGroupoid_euclideanMotion2D_contMDiff`,
  `TauCeti.EuclideanMotion2D.mem_smulGroupoid_euclideanMotion2D_analyticAt`
- `TauCeti.cyclicCircleSubgroup`, `TauCeti.mem_cyclicCircleSubgroup_iff`,
  `TauCeti.cyclicCircleSubgroup_one`, `TauCeti.circleExp_mem_cyclicCircleSubgroup`,
  `TauCeti.cyclicCircleSubgroup_le_iff`, `TauCeti.cyclicCircleSubgroup_strictMono_of_dvd`,
  `TauCeti.cyclicCircleSubgroup_lcm_le`
- `TauCeti.pullbackChart`, `TauCeti.EuclideanConeSurface`,
  `TauCeti.EuclideanConeSurface.curvature`, `TauCeti.EuclideanConeSurface.totalCurvature`,
  `TauCeti.EuclideanConeSurface.SmoothLocus`, `TauCeti.EuclideanConeSurface.pullbackFlatChart`,
  `TauCeti.EuclideanConeSurface.hasDerivAt_pullbackFlatChart_ambient`,
  `TauCeti.EuclideanConeSurface.developingMap`, `TauCeti.EuclideanConeSurface.affineHolonomyHom`,
  `TauCeti.EuclideanConeSurface.rotHolonomyHom`, `TauCeti.EuclideanConeSurface.rotHolonomyGroup`,
  `TauCeti.EuclideanConeSurface.rotHolonomyGroup_eq_of_path`,
  `TauCeti.EuclideanConeSurface.circleExp_curvature_mem_rotHolonomyGroup`,
  `TauCeti.EuclideanConeSurface.circleExp_neg_curvature_mem_rotHolonomyGroup`
- `TauCeti.emptyConeHomeomorph`, `TauCeti.flatMarkedComplexTorusConeSurface`,
  `TauCeti.flatMarkedComplexTorusConeSurface_coneSet`,
  `TauCeti.flatMarkedComplexTorusConeSurface_totalCurvature`,
  `TauCeti.flatMarkedComplexTorusConeSurface_rotHolonomyGroup`
-/

public section
noncomputable section

open Set Filter Topology ChartedSpace StructureGroupoid
open scoped Manifold unitInterval UpperHalfPlane ContDiff

namespace TauCeti

/-! ### Part 1: Orientation-Preserving Planar Euclidean Motions $\mathrm{SE}(2)$ -/

/-- Orientation-preserving planar Euclidean motions $\mathrm{SE}(2) = \mathbb{C} \rtimes S^1$,
represented by pairs `(rot, trans)` acting on `ℂ` via $z \mapsto \mathrm{rot} \cdot z +
\mathrm{trans}$. -/
@[ext]
structure EuclideanMotion2D where
  /-- The rotational part in the unit circle $S^1$. -/
  rot : Circle
  /-- The complex translation vector in $\mathbb{C}$. -/
  trans : ℂ

namespace EuclideanMotion2D

/-- Identity orientation-preserving Euclidean motion `⟨1, 0⟩`. -/
instance instOne : One EuclideanMotion2D := ⟨⟨1, 0⟩⟩

/-- Composition of orientation-preserving Euclidean motions. -/
instance instMul : Mul EuclideanMotion2D :=
  ⟨fun g₁ g₂ ↦ ⟨g₁.rot * g₂.rot, (g₁.rot : ℂ) * g₂.trans + g₁.trans⟩⟩

/-- Inverse of an orientation-preserving Euclidean motion. -/
instance instInv : Inv EuclideanMotion2D :=
  ⟨fun g ↦ ⟨g.rot⁻¹, -((g.rot⁻¹ : ℂ) * g.trans)⟩⟩

@[simp, grind =] theorem one_rot : (1 : EuclideanMotion2D).rot = 1 := by rfl

@[simp, grind =] theorem one_trans : (1 : EuclideanMotion2D).trans = 0 := by rfl

@[simp, grind =] theorem mul_rot (g₁ g₂ : EuclideanMotion2D) :
    (g₁ * g₂).rot = g₁.rot * g₂.rot := by rfl

@[simp, grind =] theorem mul_trans (g₁ g₂ : EuclideanMotion2D) :
    (g₁ * g₂).trans = (g₁.rot : ℂ) * g₂.trans + g₁.trans := by rfl

@[simp, grind =] theorem inv_rot (g : EuclideanMotion2D) : g⁻¹.rot = g.rot⁻¹ := by rfl

@[simp, grind =] theorem inv_trans (g : EuclideanMotion2D) :
    g⁻¹.trans = -((g.rot⁻¹ : ℂ) * g.trans) := by rfl

/-- Group structure on `EuclideanMotion2D` corresponding to composition of affine Euclidean
isometries $z \mapsto u z + t$. -/
instance instGroup : Group EuclideanMotion2D where
  mul_assoc g₁ g₂ g₃ := EuclideanMotion2D.ext (mul_assoc g₁.rot g₂.rot g₃.rot) <| by
    change ((g₁.rot * g₂.rot : Circle) : ℂ) * g₃.trans +
        ((g₁.rot : ℂ) * g₂.trans + g₁.trans) =
      (g₁.rot : ℂ) * ((g₂.rot : ℂ) * g₃.trans + g₂.trans) + g₁.trans
    rw [Circle.coe_mul]; ring
  one_mul g := EuclideanMotion2D.ext (one_mul g.rot) <| by
    change ((1 : Circle) : ℂ) * g.trans + 0 = g.trans; rw [Circle.coe_one, one_mul, add_zero]
  mul_one g := EuclideanMotion2D.ext (mul_one g.rot) <| by
    change (g.rot : ℂ) * 0 + g.trans = g.trans; rw [mul_zero, zero_add]
  inv_mul_cancel g := EuclideanMotion2D.ext (inv_mul_cancel g.rot) <| by
    change (g.rot⁻¹ : ℂ) * g.trans + -((g.rot⁻¹ : ℂ) * g.trans) = 0
    exact add_neg_cancel _

/-- Scalar action of `EuclideanMotion2D` on `ℂ` via $g \cdot z = g.\mathrm{rot} \cdot z +
g.\mathrm{trans}$. -/
instance instSMul : SMul EuclideanMotion2D ℂ := ⟨fun g z ↦ (g.rot : ℂ) * z + g.trans⟩

@[simp, grind =]
theorem smul_def (g : EuclideanMotion2D) (z : ℂ) : g • z = (g.rot : ℂ) * z + g.trans := by rfl

/-- Left action of `EuclideanMotion2D` on `ℂ` given by $g \cdot z = g.\mathrm{rot} \cdot z +
g.\mathrm{trans}$. -/
instance instMulAction : MulAction EuclideanMotion2D ℂ where
  one_smul z := by change ((1 : Circle) : ℂ) * z + 0 = z; rw [Circle.coe_one, one_mul, add_zero]
  mul_smul g₁ g₂ z := by
    change ((g₁.rot * g₂.rot : Circle) : ℂ) * z +
        ((g₁.rot : ℂ) * g₂.trans + g₁.trans) =
      (g₁.rot : ℂ) * ((g₂.rot : ℂ) * z + g₂.trans) + g₁.trans
    rw [Circle.coe_mul]; ring

/-- Every orientation-preserving Euclidean motion acts continuously on `ℂ`. -/
instance instContinuousConstSMul : ContinuousConstSMul EuclideanMotion2D ℂ :=
  ⟨fun g ↦ (continuous_const (y := (g.rot : ℂ)).mul continuous_id).add
    (continuous_const (y := g.trans))⟩

/-- Every motion in `EuclideanMotion2D` has constant complex derivative `(g.rot : ℂ)`. -/
theorem hasDerivAt_smul (g : EuclideanMotion2D) (z : ℂ) :
    HasDerivAt (fun w : ℂ ↦ g • w) (g.rot : ℂ) z := by
  have h1 := (hasDerivAt_id z).const_mul (g.rot : ℂ)
  rw [mul_one] at h1; exact h1.add_const g.trans

@[grind =] theorem deriv_smul (g : EuclideanMotion2D) (z : ℂ) :
    deriv (fun w : ℂ ↦ g • w) z = (g.rot : ℂ) := (hasDerivAt_smul g z).deriv

/-- Every orientation-preserving Euclidean motion is complex-analytic at every point of `ℂ`. -/
theorem analyticAt_smul (g : EuclideanMotion2D) (z : ℂ) :
    AnalyticAt ℂ (fun w : ℂ ↦ g • w) z :=
  ((analyticAt_const (v := (g.rot : ℂ))).mul analyticAt_id).add (analyticAt_const (v := g.trans))

/-- Every Euclidean motion in `EuclideanMotion2D` acts $C^n$-holomorphically on `ℂ`. -/
instance instContMDiffConstSMul (n : ℕ∞ω) :
    ContMDiffConstSMul 𝓘(ℂ) n EuclideanMotion2D ℂ where
  contMDiff_const_smul g := contMDiff_iff_contDiff.mpr
    (((contDiff_const (c := (g.rot : ℂ))).mul contDiff_id).add (contDiff_const (c := g.trans)))

/-- The action of `EuclideanMotion2D` on `ℂ` is locally rigid (analytical): two motions agreeing
on a nonempty open subset of `ℂ` are equal. -/
instance instIsAnalyticalSMul : IsAnalyticalSMul EuclideanMotion2D ℂ where
  eq_of_eqOn_isOpen {g₁ g₂ U} hU hne heq := by
    obtain ⟨z₀, hz₀⟩ := hne
    have hrot_coe : (g₁.rot : ℂ) = (g₂.rot : ℂ) := by
      simpa only [deriv_smul] using (Filter.eventuallyEq_of_mem (hU.mem_nhds hz₀) heq).deriv_eq
    have hval : (g₁.rot : ℂ) * z₀ + g₁.trans =
        (g₂.rot : ℂ) * z₀ + g₂.trans := heq hz₀
    rw [hrot_coe] at hval
    exact EuclideanMotion2D.ext (Circle.coe_injective hrot_coe) (add_left_cancel hval)

/-- `EuclideanMotion2D` is nontrivial (contains non-identity translations). -/
instance instNontrivial : Nontrivial EuclideanMotion2D :=
  ⟨⟨1, ⟨1, 1⟩, fun h ↦ zero_ne_one (congrArg trans h)⟩⟩

/-- The rotational-part homomorphism `EuclideanMotion2D →* Circle`, sending `g` to `g.rot`. -/
def rotPart : EuclideanMotion2D →* Circle where
  toFun g := g.rot
  map_one' := by rfl
  map_mul' _ _ := by rfl

/-- Definitional unfolding of `EuclideanMotion2D.rotPart`. -/
theorem rotPart_def (g : EuclideanMotion2D) : rotPart g = g.rot := by rfl

@[simp, grind =] theorem rotPart_apply (g : EuclideanMotion2D) : rotPart g = g.rot := by rfl

/-- Pure translation by `v : ℂ` in `EuclideanMotion2D`. -/
def translation (v : ℂ) : EuclideanMotion2D := ⟨1, v⟩

/-- Definitional unfolding of `EuclideanMotion2D.translation`. -/
theorem translation_def (v : ℂ) : translation v = ⟨1, v⟩ := by rfl

@[simp, grind =] theorem translation_rot (v : ℂ) : (translation v).rot = 1 := by rfl

@[simp, grind =] theorem translation_trans (v : ℂ) : (translation v).trans = v := by rfl

@[simp] theorem translation_zero : translation 0 = 1 := by rfl

/-- Composition of pure translations adds their translation vectors. -/
theorem translation_add (v w : ℂ) : translation (v + w) = translation v * translation w :=
  EuclideanMotion2D.ext (one_mul 1).symm <| by
    change v + w = ((1 : Circle) : ℂ) * w + v; rw [Circle.coe_one, one_mul, add_comm]

/-- Inversion of a pure translation negates its translation vector. -/
theorem translation_neg (v : ℂ) : translation (-v) = (translation v)⁻¹ :=
  EuclideanMotion2D.ext inv_one.symm <| by
    change -v = -(((1 : Circle)⁻¹ : Circle) * v); rw [inv_one, Circle.coe_one, one_mul]

/-- `EuclideanMotion2D.translation` is injective. -/
theorem translation_injective : Function.Injective translation :=
  fun _ _ h ↦ congrArg EuclideanMotion2D.trans h

@[grind =] theorem translation_smul (v z : ℂ) : translation v • z = z + v := by
  change ((1 : Circle) : ℂ) * z + v = z + v; rw [Circle.coe_one, one_mul]

/-- A Euclidean motion has trivial rotational part if and only if it is a pure translation. -/
theorem rotPart_eq_one_iff {g : EuclideanMotion2D} :
    rotPart g = 1 ↔ ∃ v : ℂ, g = translation v :=
  ⟨fun h ↦ ⟨g.trans, EuclideanMotion2D.ext h rfl⟩,
    fun ⟨v, hv⟩ ↦ by rw [hv, rotPart_apply, translation_rot]⟩

/-- Rotation by `u : Circle` about center `c : ℂ`, acting by $z \mapsto u (z - c) + c$. -/
def rotationAbout (c : ℂ) (u : Circle) : EuclideanMotion2D := ⟨u, (1 - (u : ℂ)) * c⟩

/-- Definitional unfolding of `EuclideanMotion2D.rotationAbout`. -/
theorem rotationAbout_def (c : ℂ) (u : Circle) :
    rotationAbout c u = ⟨u, (1 - (u : ℂ)) * c⟩ := by rfl

@[simp, grind =] theorem rotationAbout_rot (c : ℂ) (u : Circle) :
    (rotationAbout c u).rot = u := by rfl

@[simp, grind =] theorem rotationAbout_trans (c : ℂ) (u : Circle) :
    (rotationAbout c u).trans = (1 - (u : ℂ)) * c := by rfl

@[simp] theorem rotationAbout_one (c : ℂ) : rotationAbout c 1 = 1 :=
  EuclideanMotion2D.ext rfl <| by
    change (1 - ((1 : Circle) : ℂ)) * c = 0; rw [Circle.coe_one]; ring

/-- Pointwise action of `rotationAbout c u` on `ℂ`. -/
theorem rotationAbout_smul (c : ℂ) (u : Circle) (z : ℂ) :
    rotationAbout c u • z = (u : ℂ) * (z - c) + c := by
  change (u : ℂ) * z + (1 - (u : ℂ)) * c = (u : ℂ) * (z - c) + c; ring

/-- `rotationAbout c u` fixes its center `c`. -/
theorem rotationAbout_smul_self (c : ℂ) (u : Circle) : rotationAbout c u • c = c := by
  rw [rotationAbout_smul, sub_self, mul_zero, zero_add]

/-- Composition of two rotations about the same center multiplies their rotation angles. -/
theorem rotationAbout_mul_same_center (c : ℂ) (u v : Circle) :
    rotationAbout c u * rotationAbout c v = rotationAbout c (u * v) :=
  EuclideanMotion2D.ext rfl <| by
    change (u : ℂ) * ((1 - (v : ℂ)) * c) + (1 - (u : ℂ)) * c =
      (1 - ((u * v : Circle) : ℂ)) * c
    rw [Circle.coe_mul]; ring

/-- The inverse of a rotation about `c` is the rotation by the inverse angle about `c`. -/
theorem rotationAbout_inv (c : ℂ) (u : Circle) :
    (rotationAbout c u)⁻¹ = rotationAbout c u⁻¹ :=
  EuclideanMotion2D.ext rfl <| by
    change -((u⁻¹ : Circle) * ((1 - (u : ℂ)) * c)) = (1 - ((u⁻¹ : Circle) : ℂ)) * c
    have hu : (u : ℂ) ≠ 0 := u.coe_ne_zero
    rw [Circle.coe_inv]; field_simp [hu]; ring

/-- **Burgers vector identity**: composing opposite rotations about centers `c₁` and `c₂` yields
the pure translation by `(1 - u) * (c₁ - c₂)`. -/
theorem rotationAbout_mul_inv (c₁ c₂ : ℂ) (u : Circle) :
    rotationAbout c₁ u * rotationAbout c₂ u⁻¹ =
      translation ((1 - (u : ℂ)) * (c₁ - c₂)) :=
  EuclideanMotion2D.ext (mul_inv_cancel u) <| by
    change (u : ℂ) * ((1 - ((u⁻¹ : Circle) : ℂ)) * c₂) + (1 - (u : ℂ)) * c₁ =
      (1 - (u : ℂ)) * (c₁ - c₂)
    have hu : (u : ℂ) ≠ 0 := u.coe_ne_zero
    rw [Circle.coe_inv]; field_simp [hu]; ring

/-- Composing opposite nontrivial rotations about distinct centers is non-trivial. -/
theorem rotationAbout_mul_inv_ne_one {c₁ c₂ : ℂ} {u : Circle} (hu : u ≠ 1) (hc : c₁ ≠ c₂) :
    rotationAbout c₁ u * rotationAbout c₂ u⁻¹ ≠ 1 := by
  rw [rotationAbout_mul_inv, ← translation_zero]; intro h
  rcases mul_eq_zero.mp (translation_injective h) with h1 | h2
  · exact hu (Circle.coe_eq_one.mp (sub_eq_zero.mp h1).symm)
  · exact hc (sub_eq_zero.mp h2)

/-- **Commutator translation identity**: the group commutator of any two elements of
`EuclideanMotion2D` is a pure translation. -/
theorem commutator_eq_translation (g₁ g₂ : EuclideanMotion2D) :
    g₁ * g₂ * g₁⁻¹ * g₂⁻¹ =
      translation ((1 - (g₂.rot : ℂ)) * g₁.trans - (1 - (g₁.rot : ℂ)) * g₂.trans) := by
  refine EuclideanMotion2D.ext ?_ ?_
  · change g₁.rot * g₂.rot * g₁.rot⁻¹ * g₂.rot⁻¹ = 1
    rw [mul_right_comm g₁.rot g₂.rot g₁.rot⁻¹, mul_inv_cancel, one_mul, mul_inv_cancel]
  · change (((g₁.rot * g₂.rot * g₁.rot⁻¹ : Circle) : ℂ) *
        (-((g₂.rot⁻¹ : Circle) * g₂.trans)) +
      (((g₁.rot * g₂.rot : Circle) : ℂ) * (-((g₁.rot⁻¹ : Circle) * g₁.trans)) +
        ((g₁.rot : ℂ) * g₂.trans + g₁.trans))) =
      (1 - (g₂.rot : ℂ)) * g₁.trans - (1 - (g₁.rot : ℂ)) * g₂.trans
    rw [Circle.coe_mul, Circle.coe_mul, Circle.coe_inv, Circle.coe_inv]
    have h₁ : (g₁.rot : ℂ) ≠ 0 := g₁.rot.coe_ne_zero
    have h₂ : (g₂.rot : ℂ) ≠ 0 := g₂.rot.coe_ne_zero
    field_simp [h₁, h₂]; ring

/-- The rotational part of any group commutator in `EuclideanMotion2D` is trivial. -/
theorem rotPart_commutator (g₁ g₂ : EuclideanMotion2D) :
    rotPart (g₁ * g₂ * g₁⁻¹ * g₂⁻¹) = 1 := by
  rw [commutator_eq_translation, rotPart_apply, translation_rot]

private theorem mul_comm_iff_commutator_eq_one {G : Type*} [Group G] (a b : G) :
    a * b = b * a ↔ a * b * a⁻¹ * b⁻¹ = 1 := by
  rw [← mul_inv_eq_one (b := b * a), mul_inv_rev, ← mul_assoc]

/-- Two non-translational Euclidean motions commute if and only if they share a fixed point in
`ℂ`. -/
theorem commutator_eq_one_iff_same_fixedPoint {g₁ g₂ : EuclideanMotion2D}
    (h₁ : g₁.rot ≠ 1) (h₂ : g₂.rot ≠ 1) :
    g₁ * g₂ = g₂ * g₁ ↔ ∃ c : ℂ, g₁ • c = c ∧ g₂ • c = c := by
  have hu₁ : (1 : ℂ) - (g₁.rot : ℂ) ≠ 0 :=
    sub_ne_zero.mpr (Ne.symm (mt Circle.coe_eq_one.mp h₁))
  have hu₂ : (1 : ℂ) - (g₂.rot : ℂ) ≠ 0 :=
    sub_ne_zero.mpr (Ne.symm (mt Circle.coe_eq_one.mp h₂))
  rw [mul_comm_iff_commutator_eq_one, commutator_eq_translation, ← translation_zero,
    translation_injective.eq_iff, sub_eq_zero]
  refine ⟨fun h ↦ ⟨g₁.trans / (1 - (g₁.rot : ℂ)),
    by rw [smul_def]; field_simp [hu₁]; ring, ?_⟩, fun ⟨c, hc₁, hc₂⟩ ↦ ?_⟩
  · have hdiv : g₁.trans / (1 - (g₁.rot : ℂ)) = g₂.trans / (1 - (g₂.rot : ℂ)) := by
      rw [div_eq_div_iff hu₁ hu₂]; linear_combination h
    rw [hdiv, smul_def]; field_simp [hu₂]; ring
  · rw [smul_def] at hc₁ hc₂
    rw [show g₁.trans = (1 - (g₁.rot : ℂ)) * c by linear_combination hc₁,
      show g₂.trans = (1 - (g₂.rot : ℂ)) * c by linear_combination hc₂]; ring

/-- Every open partial homeomorphism in `smulGroupoid EuclideanMotion2D ℂ` is locally `g • ·`,
hence complex-analytic at each point of its source with constant derivative `(g.rot : ℂ)`. -/
theorem mem_smulGroupoid_euclideanMotion2D_analyticAt {e : OpenPartialHomeomorph ℂ ℂ}
    (he : e ∈ smulGroupoid EuclideanMotion2D ℂ) {z : ℂ} (hz : z ∈ e.source) :
    ∃ g : EuclideanMotion2D, e =ᶠ[𝓝 z] (g • ·) ∧ AnalyticAt ℂ e z ∧
      HasDerivAt e (g.rot : ℂ) z := by
  obtain ⟨g, hg⟩ := mem_smulGroupoid_iff.mp he z hz
  exact ⟨g, hg, (analyticAt_smul g z).congr hg.symm,
    (hasDerivAt_smul g z).congr_of_eventuallyEq hg⟩

/-- Every open partial homeomorphism in `smulGroupoid EuclideanMotion2D ℂ` is $C^n$-holomorphic
on its source for every regularity `n : ℕ∞ω`. -/
theorem mem_smulGroupoid_euclideanMotion2D_contMDiff {e : OpenPartialHomeomorph ℂ ℂ}
    (he : e ∈ smulGroupoid EuclideanMotion2D ℂ) (n : ℕ∞ω) :
    ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) n e e.source := contMDiffOn_of_mem_smulGroupoid he

end EuclideanMotion2D

/-! ### Part 2: Cyclic Subgroups of the Unit Circle $C_n \le S^1$ -/

/-- The subgroup $C_n = \{u \in S^1 \mid u^n = 1\}$ of $n$-th roots of unity in `Circle`. -/
def cyclicCircleSubgroup (n : ℕ) : Subgroup Circle where
  carrier := {u : Circle | u ^ n = 1}
  one_mem' := one_pow n
  mul_mem' {u v} hu hv := by
    simp only [Set.mem_ofPred_eq] at hu hv ⊢; rw [mul_pow, hu, hv, one_mul]
  inv_mem' {u} hu := by simp only [Set.mem_ofPred_eq] at hu ⊢; rw [inv_pow, hu, inv_one]

/-- Definitional unfolding of `cyclicCircleSubgroup`. -/
theorem cyclicCircleSubgroup_def (n : ℕ) :
    (cyclicCircleSubgroup n : Set Circle) = {u : Circle | u ^ n = 1} := (rfl)

/-- Membership in `cyclicCircleSubgroup n` is characterized by `u ^ n = 1`. -/
@[simp, grind =] theorem mem_cyclicCircleSubgroup_iff {n : ℕ} {u : Circle} :
    u ∈ cyclicCircleSubgroup n ↔ u ^ n = 1 := (Iff.rfl)

/-- The $1$-st cyclic subgroup of `Circle` is trivial. -/
@[simp] theorem cyclicCircleSubgroup_one : cyclicCircleSubgroup 1 = ⊥ := by ext u; simp

/-- The $0$-th cyclic subgroup of `Circle` is all of `Circle`. -/
@[simp] theorem cyclicCircleSubgroup_zero : cyclicCircleSubgroup 0 = ⊤ := by ext u; simp

/-- `-1` belongs to `cyclicCircleSubgroup 2`, witnessing nontriviality of $C_2$. -/
theorem neg_one_mem_cyclicCircleSubgroup_two :
    (-1 : Circle) ∈ cyclicCircleSubgroup 2 ∧ (-1 : Circle) ≠ 1 :=
  ⟨by rw [mem_cyclicCircleSubgroup_iff]; exact Circle.coe_injective (by simp),
    Circle.neg_ne_self 1⟩

/-- For every integer `k` and positive `n`, `Circle.exp (2 * π * k / n)` lies in
`cyclicCircleSubgroup n`. -/
theorem circleExp_mem_cyclicCircleSubgroup (k : ℤ) {n : ℕ} (hn : 0 < n) :
    Circle.exp (2 * Real.pi * k / n) ∈ cyclicCircleSubgroup n := by
  rw [mem_cyclicCircleSubgroup_iff, ← Circle.exp_natCast_mul]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [show (n : ℝ) * (2 * Real.pi * (k : ℝ) / (n : ℝ)) = (k : ℝ) * (2 * Real.pi) by
    field_simp [hn_ne], Circle.exp_intCast_mul, Circle.exp_two_pi, one_zpow]

/-- For `m > 0`, `cyclicCircleSubgroup m ≤ cyclicCircleSubgroup n` if and only if `m ∣ n`. -/
theorem cyclicCircleSubgroup_le_iff {m n : ℕ} (hm : 0 < m) :
    cyclicCircleSubgroup m ≤ cyclicCircleSubgroup n ↔ m ∣ n := by
  refine ⟨fun hle ↦ ?_, fun ⟨k, hk⟩ u hu ↦ ?_⟩
  · have hmem := hle (circleExp_mem_cyclicCircleSubgroup 1 hm)
    rw [mem_cyclicCircleSubgroup_iff, ← Circle.exp_natCast_mul] at hmem
    have hcoe :
        Complex.exp (((n : ℝ) * (2 * Real.pi * (1 : ℤ) / m) : ℝ) * Complex.I) = 1 := by
      simpa only [Circle.coe_exp, Circle.coe_one] using congrArg ((↑) : Circle → ℂ) hmem
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hcoe
    have hpi : (2 * Real.pi : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    rw [show ((n : ℝ) * (2 * Real.pi * (1 : ℤ) / m) : ℝ) * Complex.I =
      ((n : ℝ) / (m : ℝ) : ℂ) * ((2 * Real.pi : ℂ) * Complex.I) by push_cast; ring] at hk
    have hdiv_r : (n : ℝ) / (m : ℝ) = (k : ℝ) := by exact_mod_cast mul_right_cancel₀ hpi hk
    have hmul_r : (n : ℝ) = (m : ℝ) * (k : ℝ) := by rw [← hdiv_r, mul_div_cancel₀ _ hm_ne]
    exact Int.natCast_dvd_natCast.mp ⟨k, by exact_mod_cast hmul_r⟩
  · subst hk; rw [mem_cyclicCircleSubgroup_iff] at hu ⊢; rw [pow_mul, hu, one_pow]

/-- Strict monotonicity of `cyclicCircleSubgroup` along proper divisibility `m ∣ n` with
`m ≠ n`. -/
theorem cyclicCircleSubgroup_strictMono_of_dvd {m n : ℕ} (hd : m ∣ n) (hne : m ≠ n) :
    cyclicCircleSubgroup m < cyclicCircleSubgroup n := by
  have hm : 0 < m := Nat.pos_of_ne_zero fun h ↦ hne (h ▸ (zero_dvd_iff.mp (h ▸ hd)).symm)
  refine lt_of_le_of_ne ((cyclicCircleSubgroup_le_iff hm).mpr hd) fun heq ↦ ?_
  by_cases hn : n = 0
  · subst hn
    have hmem : Circle.exp (Real.pi / m) ∈ cyclicCircleSubgroup m := by
      rw [heq, cyclicCircleSubgroup_zero]; trivial
    rw [mem_cyclicCircleSubgroup_iff, ← Circle.exp_natCast_mul,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hm.ne')] at hmem
    exact Circle.exp_pi_ne_one hmem
  · exact hne (Nat.dvd_antisymm hd
      ((cyclicCircleSubgroup_le_iff (Nat.pos_of_ne_zero hn)).mp heq.ge))

/-- If a subgroup `H ≤ Circle` contains both $C_m$ and $C_n$, then it contains
$C_{\mathrm{lcm}(m, n)}$. -/
theorem cyclicCircleSubgroup_lcm_le {m n : ℕ} {H : Subgroup Circle}
    (hm : cyclicCircleSubgroup m ≤ H) (hn : cyclicCircleSubgroup n ≤ H) :
    cyclicCircleSubgroup (Nat.lcm m n) ≤ H := by
  by_cases hm0 : m = 0; · subst hm0; simpa using hm
  by_cases hn0 : n = 0; · subst hn0; simpa using hn
  let d := Nat.gcd m n; let m' := m / d; let n' := n / d
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left n (Nat.pos_of_ne_zero hm0)
  have hcop : Nat.Coprime m' n' := Nat.coprime_div_gcd_div_gcd hd_pos
  have hlcm_m : m' * n = Nat.lcm m n := Nat.eq_of_mul_eq_mul_left hd_pos <| by
    rw [← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_left m n), Nat.gcd_mul_lcm]
  have hlcm_n : n' * m = Nat.lcm m n := Nat.eq_of_mul_eq_mul_left hd_pos <| by
    rw [← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_right m n), mul_comm n m, Nat.gcd_mul_lcm]
  intro u hu; rw [mem_cyclicCircleSubgroup_iff] at hu
  have hum' : u ^ m' ∈ H := hn (by rw [mem_cyclicCircleSubgroup_iff, ← pow_mul, hlcm_m, hu])
  have hun' : u ^ n' ∈ H := hm (by rw [mem_cyclicCircleSubgroup_iff, ← pow_mul, hlcm_n, hu])
  have hbez : (1 : ℤ) = (m' : ℤ) * Nat.gcdA m' n' + (n' : ℤ) * Nat.gcdB m' n' := by
    have h := Nat.gcd_eq_gcd_ab m' n'; rw [hcop.gcd_eq_one] at h; exact_mod_cast h
  have hu_eq : u = (u ^ m') ^ (Nat.gcdA m' n') * (u ^ n') ^ (Nat.gcdB m' n') := by
    calc u = u ^ (1 : ℤ) := (zpow_one u).symm
      _ = u ^ ((m' : ℤ) * Nat.gcdA m' n' + (n' : ℤ) * Nat.gcdB m' n') := by rw [← hbez]
      _ = (u ^ m') ^ (Nat.gcdA m' n') * (u ^ n') ^ (Nat.gcdB m' n') := by
        rw [zpow_add, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
  rw [hu_eq]; exact H.mul_mem (H.zpow_mem hum' _) (H.zpow_mem hun' _)

/-! ### Part 3: Canonical `EuclideanConeSurface` Structure -/

/-- Pullback of a function on `{x : M // x ∉ s}` along `e.symm : ℂ → M` for a complex chart `e`,
returning `0` whenever `e.symm w ∈ s`. -/
def pullbackChart {M : Type*} [TopologicalSpace M] (s : Finset M)
    (e : OpenPartialHomeomorph M ℂ) (f : {x : M // x ∉ s} → ℂ) (w : ℂ) : ℂ :=
  by classical exact if h : e.symm w ∉ s then f ⟨e.symm w, h⟩ else 0

/-- Definitional unfolding of `pullbackChart`. -/
theorem pullbackChart_def {M : Type*} [TopologicalSpace M] [DecidableEq M] (s : Finset M)
    (e : OpenPartialHomeomorph M ℂ) (f : {x : M // x ∉ s} → ℂ) (w : ℂ) :
    pullbackChart s e f w = if h : e.symm w ∉ s then f ⟨e.symm w, h⟩ else 0 := by
  classical simp only [pullbackChart]; split_ifs <;> rfl

@[simp, grind =] theorem pullbackChart_apply_of_not_mem {M : Type*} [TopologicalSpace M]
    {s : Finset M} {e : OpenPartialHomeomorph M ℂ} {f : {x : M // x ∉ s} → ℂ} {w : ℂ}
    (h : e.symm w ∉ s) : pullbackChart s e f w = f ⟨e.symm w, h⟩ := by
  classical simp [pullbackChart, h]

@[simp, grind =] theorem pullbackChart_apply_of_mem {M : Type*} [TopologicalSpace M]
    {s : Finset M} {e : OpenPartialHomeomorph M ℂ} {f : {x : M // x ∉ s} → ℂ} {w : ℂ}
    (h : e.symm w ∈ s) : pullbackChart s e f w = 0 := by
  classical simp [pullbackChart, h]

/-- A **Euclidean cone surface** on a complex $1$-manifold (Riemann surface) `M`: a finite set
`coneSet` of cone points with positive cone angles `coneAngle p` (`= 2π` outside `coneSet` and
`≠ 2π` on `coneSet`), a flat `(EuclideanMotion2D, ℂ)`-atlas on `{x : M // x ∉ coneSet}`, and
local holomorphic cone coordinates around every `p : M` in which flat charts have complex
derivative $c \cdot z^{\omega_p / (2\pi) - 1}$ (constant $c \ne 0$ near $0$ at regular points). -/
structure EuclideanConeSurface (M : Type*) [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] where
  /-- The finite set $\Sigma \subseteq M$ of conical singularities. -/
  coneSet : Finset M
  /-- The cone angle $\omega_p > 0$ at each point $p \in M$. -/
  coneAngle : M → ℝ
  /-- Every cone angle is strictly positive. -/
  coneAngle_pos : ∀ p, 0 < coneAngle p
  /-- Regular points outside `coneSet` have cone angle $2\pi$. -/
  coneAngle_eq_two_pi_of_not_mem : ∀ p, p ∉ coneSet → coneAngle p = 2 * Real.pi
  /-- Cone points in `coneSet` have cone angle distinct from $2\pi$. -/
  coneAngle_ne_two_pi_of_mem : ∀ p, p ∈ coneSet → coneAngle p ≠ 2 * Real.pi
  /-- The flat atlas on the punctured locus $M \setminus \Sigma$. -/
  flatAtlas : ChartedSpace ℂ {x : M // x ∉ coneSet}
  /-- Transition maps of `flatAtlas` lie in `smulGroupoid EuclideanMotion2D ℂ`. -/
  hasGroupoid_flat :
    @HasGroupoid ℂ _ {x : M // x ∉ coneSet} _ flatAtlas (smulGroupoid EuclideanMotion2D ℂ)
  /-- Around every point $p \in M$, there exists a holomorphic coordinate chart $e$ centered at
  $p$ mapping onto an open ball $B(0, r)$ ($r > 0$) avoiding all other cone points, in which
  every flat chart has derivative $c \cdot \exp((\omega_p/(2\pi) - 1) \log w)$ near punctured
  points $x \ne p$ and constant nonzero derivative $c$ near $0$ when $x = p$. -/
  hasConeChart : ∀ p : M, ∃ (r : ℝ) (e : OpenPartialHomeomorph M ℂ),
    0 < r ∧ e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 M ∧ p ∈ e.source ∧ e p = 0 ∧
    e.target = Metric.ball (0 : ℂ) r ∧ (∀ q ∈ e.source, q ∈ coneSet → q = p) ∧
    (∀ x : {x : M // x ∉ coneSet}, x.val ∈ e.source →
      let φ := @chartAt ℂ _ {x : M // x ∉ coneSet} _ flatAtlas x
      (x.val ≠ p → ∃ (c : ℂ) (logBranch : ℂ → ℂ), c ≠ 0 ∧
        ∀ᶠ w in 𝓝 (e x.val), DifferentiableAt ℂ logBranch w ∧
          Complex.exp (logBranch w) = w ∧
          HasDerivAt (pullbackChart coneSet e φ)
            (c * Complex.exp (((coneAngle p / (2 * Real.pi) - 1 : ℝ) : ℂ) * logBranch w)) w) ∧
      (x.val = p → ∃ c : ℂ, c ≠ 0 ∧
        ∀ᶠ w in 𝓝 (0 : ℂ), HasDerivAt (pullbackChart coneSet e φ) c w))

namespace EuclideanConeSurface

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]

/-! ### Part 4: Curvature, Smooth Locus, Holonomy, and Local Cone Monodromy -/

/-- The discrete Gaussian curvature (angle defect) $K_p = 2\pi - \omega_p$ at `p : M`. -/
def curvature (S : EuclideanConeSurface M) (p : M) : ℝ := 2 * Real.pi - S.coneAngle p

/-- Definitional unfolding of `EuclideanConeSurface.curvature`. -/
theorem curvature_def (S : EuclideanConeSurface M) (p : M) :
    S.curvature p = 2 * Real.pi - S.coneAngle p := (rfl)

@[simp, grind =] theorem curvature_of_not_mem (S : EuclideanConeSurface M) {p : M}
    (hp : p ∉ S.coneSet) : S.curvature p = 0 := by
  rw [curvature_def, S.coneAngle_eq_two_pi_of_not_mem p hp, sub_self]

/-- Cone points in `S.coneSet` have nonzero curvature. -/
theorem curvature_ne_zero_of_mem (S : EuclideanConeSurface M) {p : M} (hp : p ∈ S.coneSet) :
    S.curvature p ≠ 0 := by
  rw [curvature_def, sub_ne_zero]; exact (S.coneAngle_ne_two_pi_of_mem p hp).symm

/-- Every point has curvature strictly less than $2\pi$. -/
theorem curvature_lt_two_pi (S : EuclideanConeSurface M) (p : M) :
    S.curvature p < 2 * Real.pi := by rw [curvature_def]; linarith [S.coneAngle_pos p]

/-- The total curvature $\sum_{p \in \Sigma} K_p$ of a Euclidean cone surface. -/
def totalCurvature (S : EuclideanConeSurface M) : ℝ := ∑ p ∈ S.coneSet, S.curvature p

/-- Definitional unfolding of `EuclideanConeSurface.totalCurvature`. -/
theorem totalCurvature_def (S : EuclideanConeSurface M) :
    S.totalCurvature = ∑ p ∈ S.coneSet, S.curvature p := (rfl)

/-- The complement of `S.coneSet` is open in `M` (from the isolation property of cone charts). -/
theorem isOpen_compl_coneSet (S : EuclideanConeSurface M) : IsOpen (S.coneSet : Set M)ᶜ := by
  rw [isOpen_iff_mem_nhds]; intro p hp
  obtain ⟨_, e, _, _, hp_src, _, _, h_iso, _⟩ := S.hasConeChart p
  exact Filter.mem_of_superset (e.open_source.mem_nhds hp_src) fun q hq hq_mem ↦
    hp (h_iso q hq hq_mem ▸ hq_mem)

/-- The smooth (punctured) locus $M \setminus \Sigma$ of a Euclidean cone surface `S`, carrying
the flat `(EuclideanMotion2D, ℂ)`-manifold structure induced by `S.flatAtlas`. -/
abbrev SmoothLocus (S : EuclideanConeSurface M) : Type _ := {x : M // x ∉ S.coneSet}

/-- Flat `ChartedSpace ℂ` structure on `S.SmoothLocus`. -/
instance instChartedSpaceSmoothLocus (S : EuclideanConeSurface M) :
    ChartedSpace ℂ S.SmoothLocus := S.flatAtlas

/-- Flat `(EuclideanMotion2D, ℂ)`-structure groupoid on `S.SmoothLocus`. -/
instance instHasGroupoidSmoothLocus (S : EuclideanConeSurface M) :
    HasGroupoid S.SmoothLocus (smulGroupoid EuclideanMotion2D ℂ) := S.hasGroupoid_flat

/-- `S.SmoothLocus` is locally path-connected (being charted over `ℂ`). -/
instance instLocallyPathConnectedSpaceSmoothLocus (S : EuclideanConeSurface M) :
    LocallyPathConnectedSpace S.SmoothLocus :=
  𝓘(ℂ).locallyPathConnectedSpace_of_chartedSpace S.SmoothLocus

/-- `S.SmoothLocus` is semilocally simply connected (being charted over `ℂ`). -/
instance instSemilocallySimplyConnectedSpaceSmoothLocus (S : EuclideanConeSurface M) :
    SemilocallySimplyConnectedSpace S.SmoothLocus :=
  𝓘(ℂ).semilocallySimplyConnectedSpace S.SmoothLocus

/-- Pullback of the flat chart `chartAt ℂ x` on `S.SmoothLocus` along `e.symm : ℂ → M`. -/
def pullbackFlatChart (S : EuclideanConeSurface M) (e : OpenPartialHomeomorph M ℂ)
    (x : S.SmoothLocus) (w : ℂ) : ℂ := pullbackChart S.coneSet e (chartAt ℂ x) w

/-- Definitional unfolding of `pullbackFlatChart` (pointwise). -/
theorem pullbackFlatChart_def (S : EuclideanConeSurface M) (e : OpenPartialHomeomorph M ℂ)
    (x : S.SmoothLocus) (w : ℂ) :
    S.pullbackFlatChart e x w = pullbackChart S.coneSet e (chartAt ℂ x) w := (rfl)

/-- Definitional unfolding of `pullbackFlatChart` as a function `ℂ → ℂ`. -/
theorem pullbackFlatChart_eq (S : EuclideanConeSurface M) (e : OpenPartialHomeomorph M ℂ)
    (x : S.SmoothLocus) :
    S.pullbackFlatChart e x = pullbackChart S.coneSet e (chartAt ℂ x) := (rfl)

@[simp, grind =] theorem pullbackFlatChart_apply_of_not_mem (S : EuclideanConeSurface M)
    (e : OpenPartialHomeomorph M ℂ) (x : S.SmoothLocus) {w : ℂ} (hw : e.symm w ∉ S.coneSet) :
    S.pullbackFlatChart e x w = chartAt ℂ x ⟨e.symm w, hw⟩ := by
  rw [pullbackFlatChart_def, pullbackChart_apply_of_not_mem hw]

/-- Near `z ∈ e.target` with `e.symm z ∉ S.coneSet`, overlapping flat charts pulled back along
`e.symm` differ by the Euclidean motion `chartTransitionAt`. -/
theorem pullbackFlatChart_eventuallyEq_smul (S : EuclideanConeSurface M)
    (e : OpenPartialHomeomorph M ℂ) {a b : S.SmoothLocus} {z : ℂ} (hz : z ∈ e.target)
    (hnot : e.symm z ∉ S.coneSet)
    (ha : (⟨e.symm z, hnot⟩ : S.SmoothLocus) ∈ (chartAt ℂ a).source)
    (hb : (⟨e.symm z, hnot⟩ : S.SmoothLocus) ∈ (chartAt ℂ b).source) :
    S.pullbackFlatChart e b =ᶠ[𝓝 z]
      fun w ↦ chartTransitionAt EuclideanMotion2D ℂ a b ha hb •
        S.pullbackFlatChart e a w := by
  obtain ⟨U, hU_eq, hU_open, hyU⟩ :=
    eventually_nhds_iff.mp (chartTransitionAt_spec (G := EuclideanMotion2D) (X := ℂ) ha hb)
  obtain ⟨V, hV_open, hVU⟩ := isOpen_induced_iff.mp hU_open
  have hyV : e.symm z ∈ V := by
    have : (⟨e.symm z, hnot⟩ : S.SmoothLocus) ∈ Subtype.val ⁻¹' V := hVU.symm ▸ hyU
    exact this
  filter_upwards [(e.continuousAt_symm hz).eventually (S.isOpen_compl_coneSet.mem_nhds hnot),
    (e.continuousAt_symm hz).eventually (hV_open.mem_nhds hyV)] with w hw_not hw_V
  rw [S.pullbackFlatChart_apply_of_not_mem e b hw_not,
    S.pullbackFlatChart_apply_of_not_mem e a hw_not]
  exact hU_eq ⟨e.symm w, hw_not⟩ (hVU ▸ hw_V)

/-- On overlaps of flat charts pulled back along `e.symm`, the complex derivative transforms by
multiplication by the rotational part of `chartTransitionAt`. -/
theorem deriv_pullbackFlatChart_eq_rot_mul (S : EuclideanConeSurface M)
    (e : OpenPartialHomeomorph M ℂ) {a b : S.SmoothLocus} {z : ℂ} (hz : z ∈ e.target)
    (hnot : e.symm z ∉ S.coneSet)
    (ha : (⟨e.symm z, hnot⟩ : S.SmoothLocus) ∈ (chartAt ℂ a).source)
    (hb : (⟨e.symm z, hnot⟩ : S.SmoothLocus) ∈ (chartAt ℂ b).source)
    (hdiff : DifferentiableAt ℂ (S.pullbackFlatChart e a) z) :
    deriv (S.pullbackFlatChart e b) z =
      ((chartTransitionAt EuclideanMotion2D ℂ a b ha hb).rot : ℂ) *
        deriv (S.pullbackFlatChart e a) z := by
  set g := chartTransitionAt EuclideanMotion2D ℂ a b ha hb
  exact (((EuclideanMotion2D.hasDerivAt_smul g (S.pullbackFlatChart e a z)).comp z
    hdiff.hasDerivAt).congr_of_eventuallyEq
      (S.pullbackFlatChart_eventuallyEq_smul e hz hnot ha hb)).deriv

/-- Every flat chart on `S.SmoothLocus` is holomorphic with nonzero complex derivative in the
ambient Riemann surface chart `chartAt ℂ x.1` of `M`. -/
theorem hasDerivAt_pullbackFlatChart_ambient (S : EuclideanConeSurface M) (x : S.SmoothLocus) :
    ∃ c : ℂ, c ≠ 0 ∧
      HasDerivAt (S.pullbackFlatChart (chartAt ℂ x.val) x) c (chartAt ℂ x.val x.val) := by
  obtain ⟨_, e, _, he_max, hx_e, hex, _, _, h_deriv⟩ := S.hasConeChart x.val
  obtain ⟨c₁, hc₁_ne, hc₁_ev⟩ := (h_deriv x hx_e).2 rfl
  set τ := (chartAt ℂ x.val).symm.trans e; set z₀ := chartAt ℂ x.val x.val
  have hτ_mem : τ ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 ℂ :=
    (contDiffGroupoid 1 𝓘(ℂ)).mem_maximalAtlas_of_mem_groupoid
      (IsManifold.compatible_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x.val) he_max)
  have hz₀_src : z₀ ∈ τ.source := by simp [τ, z₀, mem_chart_source, hx_e]
  have hτz₀ : τ z₀ = 0 := by
    simp [τ, z₀, (chartAt ℂ x.val).left_inv (mem_chart_source ℂ x.val), hex]
  have hτ_diff : DifferentiableAt ℂ τ z₀ :=
    (contMDiffAt_iff_contDiffAt.mp (contMDiffAt_of_mem_maximalAtlas hτ_mem hz₀_src))
      |>.differentiableAt one_ne_zero
  have hτs_diff : DifferentiableAt ℂ τ.symm (τ z₀) :=
    (contMDiffAt_iff_contDiffAt.mp
      (contMDiffAt_symm_of_mem_maximalAtlas hτ_mem (τ.map_source hz₀_src)))
      |>.differentiableAt one_ne_zero
  have hderiv_τ_ne : deriv τ z₀ ≠ 0 := fun h0 ↦ zero_ne_one <| by
    have hinv : (fun w ↦ τ.symm (τ w)) =ᶠ[𝓝 z₀] id := τ.eventually_left_inverse hz₀_src
    have hcomp := (hτs_diff.hasDerivAt.comp z₀ hτ_diff.hasDerivAt).congr_of_eventuallyEq hinv.symm
    have h1 : deriv τ.symm (τ z₀) * deriv τ z₀ = 1 := hcomp.unique (hasDerivAt_id z₀)
    rwa [h0, mul_zero] at h1
  have hflat_deriv : HasDerivAt (S.pullbackFlatChart e x) c₁ (τ z₀) := by
    rw [hτz₀, pullbackFlatChart_eq]; exact hc₁_ev.self_of_nhds
  have hev_eq : S.pullbackFlatChart (chartAt ℂ x.val) x =ᶠ[𝓝 z₀]
      fun w ↦ S.pullbackFlatChart e x (τ w) := by
    have hx_left : (chartAt ℂ x.val).symm z₀ ∉ S.coneSet := by
      simpa [z₀, (chartAt ℂ x.val).left_inv (mem_chart_source ℂ x.val)] using x.property
    filter_upwards [τ.open_source.mem_nhds hz₀_src,
      ((chartAt ℂ x.val).continuousAt_symm (mem_chart_target ℂ x.val)).eventually
        (S.isOpen_compl_coneSet.mem_nhds hx_left)] with w hwτ hwnot
    have hsymm : e.symm (τ w) = (chartAt ℂ x.val).symm w := e.left_inv hwτ.2
    rw [S.pullbackFlatChart_apply_of_not_mem (chartAt ℂ x.val) x hwnot,
      S.pullbackFlatChart_apply_of_not_mem e x (hsymm ▸ hwnot)]
    exact congrArg (chartAt ℂ x) (Subtype.ext hsymm.symm)
  exact ⟨c₁ * deriv τ z₀, mul_ne_zero hc₁_ne hderiv_τ_ne,
    (hflat_deriv.comp z₀ hτ_diff.hasDerivAt).congr_of_eventuallyEq hev_eq⟩

/-- Universal-cover developing map on `UniversalCover x₀` of `S.SmoothLocus` into `ℂ`. -/
def developingMap (S : EuclideanConeSurface M) (x₀ : S.SmoothLocus) :
    UniversalCover x₀ → ℂ := universalDevelopingMap EuclideanMotion2D ℂ x₀

/-- Definitional unfolding of `EuclideanConeSurface.developingMap`. -/
theorem developingMap_def (S : EuclideanConeSurface M) (x₀ : S.SmoothLocus) :
    S.developingMap x₀ = universalDevelopingMap EuclideanMotion2D ℂ x₀ := (rfl)

/-- Affine holonomy homomorphism `FundamentalGroup S.SmoothLocus x₀ →* EuclideanMotion2D`. -/
def affineHolonomyHom (S : EuclideanConeSurface M) (x₀ : S.SmoothLocus) :
    FundamentalGroup S.SmoothLocus x₀ →* EuclideanMotion2D :=
  holonomyHom EuclideanMotion2D ℂ x₀

/-- Definitional unfolding of `EuclideanConeSurface.affineHolonomyHom`. -/
theorem affineHolonomyHom_def (S : EuclideanConeSurface M) (x₀ : S.SmoothLocus) :
    S.affineHolonomyHom x₀ = holonomyHom EuclideanMotion2D ℂ x₀ := (rfl)

/-- Pointwise evaluation of `EuclideanConeSurface.affineHolonomyHom`. -/
theorem affineHolonomyHom_apply (S : EuclideanConeSurface M) (x₀ : S.SmoothLocus)
    (g : FundamentalGroup S.SmoothLocus x₀) :
    S.affineHolonomyHom x₀ g = holonomyHom EuclideanMotion2D ℂ x₀ g := (rfl)

@[simp, grind =] theorem developingMap_smul (S : EuclideanConeSurface M) (x₀ : S.SmoothLocus)
    (g : FundamentalGroup S.SmoothLocus x₀) (u : UniversalCover x₀) :
    S.developingMap x₀ (g • u) = S.affineHolonomyHom x₀ g • S.developingMap x₀ u := by
  rw [developingMap_def, affineHolonomyHom_apply, universalDevelopingMap_smul]

/-- The rotational holonomy homomorphism `FundamentalGroup S.SmoothLocus x₀ →* Circle`. -/
def rotHolonomyHom (S : EuclideanConeSurface M) (x₀ : S.SmoothLocus) :
    FundamentalGroup S.SmoothLocus x₀ →* Circle :=
  EuclideanMotion2D.rotPart.comp (S.affineHolonomyHom x₀)

/-- Definitional unfolding of `EuclideanConeSurface.rotHolonomyHom`. -/
theorem rotHolonomyHom_def (S : EuclideanConeSurface M) (x₀ : S.SmoothLocus) :
    S.rotHolonomyHom x₀ = EuclideanMotion2D.rotPart.comp (S.affineHolonomyHom x₀) := (rfl)

@[simp, grind =] theorem rotHolonomyHom_apply (S : EuclideanConeSurface M) (x₀ : S.SmoothLocus)
    (g : FundamentalGroup S.SmoothLocus x₀) :
    S.rotHolonomyHom x₀ g = (S.affineHolonomyHom x₀ g).rot := by
  rw [rotHolonomyHom_def, MonoidHom.comp_apply, EuclideanMotion2D.rotPart_apply]

/-- The rotational holonomy group (range of `S.rotHolonomyHom x₀` in `Circle`). -/
def rotHolonomyGroup (S : EuclideanConeSurface M) (x₀ : S.SmoothLocus) : Subgroup Circle :=
  (S.rotHolonomyHom x₀).range

/-- Definitional unfolding of `EuclideanConeSurface.rotHolonomyGroup`. -/
theorem rotHolonomyGroup_def (S : EuclideanConeSurface M) (x₀ : S.SmoothLocus) :
    S.rotHolonomyGroup x₀ = (S.rotHolonomyHom x₀).range := (rfl)

@[simp, grind =] theorem mem_rotHolonomyGroup_iff (S : EuclideanConeSurface M)
    (x₀ : S.SmoothLocus) {u : Circle} :
    u ∈ S.rotHolonomyGroup x₀ ↔
      ∃ g : FundamentalGroup S.SmoothLocus x₀, S.rotHolonomyHom x₀ g = u := by
  rw [rotHolonomyGroup_def]; rfl

private theorem rotHolonomyGroup_le_of_path (S : EuclideanConeSurface M)
    {x₀ x₁ : S.SmoothLocus} (γ : Path x₀ x₁) :
    S.rotHolonomyGroup x₀ ≤ S.rotHolonomyGroup x₁ := by
  rintro u hmem; obtain ⟨α, rfl⟩ := (S.mem_rotHolonomyGroup_iff x₀).mp hmem
  rw [S.mem_rotHolonomyGroup_iff x₁]
  let q : Path.Homotopic.Quotient x₀ x₁ := Path.Homotopic.Quotient.mk γ
  let β : FundamentalGroup S.SmoothLocus x₁ :=
    FundamentalGroup.fromPath (q.symm.trans (α.toPath.trans q))
  refine ⟨β, ?_⟩
  have hβ : S.affineHolonomyHom x₁ β =
      (pathTransport EuclideanMotion2D ℂ (q.symm.trans (α.toPath.trans q)))⁻¹ :=
    holonomyHom_fromPath EuclideanMotion2D ℂ x₁ _
  have hα : S.affineHolonomyHom x₀ α = (pathTransport EuclideanMotion2D ℂ α.toPath)⁻¹ :=
    holonomyHom_fromPath EuclideanMotion2D ℂ x₀ α.toPath
  rw [rotHolonomyHom_apply, rotHolonomyHom_apply, hβ, hα, pathTransport_trans,
    pathTransport_trans, pathTransport_symm]
  change ((((pathTransport EuclideanMotion2D ℂ q)⁻¹ *
      (pathTransport EuclideanMotion2D ℂ α.toPath *
        pathTransport EuclideanMotion2D ℂ q))⁻¹).rot : Circle) =
    ((pathTransport EuclideanMotion2D ℂ α.toPath)⁻¹).rot
  simp only [EuclideanMotion2D.inv_rot, EuclideanMotion2D.mul_rot]
  rw [mul_left_comm, inv_mul_cancel, mul_one]

/-- **Basepoint-independence of rotational holonomy**: since `Circle` is abelian, any path
`γ : Path x₀ x₁` in `S.SmoothLocus` yields `S.rotHolonomyGroup x₀ = S.rotHolonomyGroup x₁`. -/
theorem rotHolonomyGroup_eq_of_path (S : EuclideanConeSurface M)
    {x₀ x₁ : S.SmoothLocus} (γ : Path x₀ x₁) :
    S.rotHolonomyGroup x₀ = S.rotHolonomyGroup x₁ :=
  le_antisymm (S.rotHolonomyGroup_le_of_path γ) (S.rotHolonomyGroup_le_of_path γ.symm)

/-- On a path-connected smooth locus, `S.rotHolonomyGroup` is independent of the basepoint. -/
theorem rotHolonomyGroup_eq_of_pathConnected (S : EuclideanConeSurface M)
    [PathConnectedSpace S.SmoothLocus] (x₀ x₁ : S.SmoothLocus) :
    S.rotHolonomyGroup x₀ = S.rotHolonomyGroup x₁ :=
  S.rotHolonomyGroup_eq_of_path (PathConnectedSpace.somePath x₀ x₁)

private def circleParam (ρ : ℝ) (t : I) : ℂ :=
  (ρ : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (t : ℝ))

private theorem logBranch_sub_eq_two_pi_I_mul_sub {ρ : ℝ} (hρ : 0 < ρ)
    {a b : I} (hab : a ≤ b) {logBranch : ℂ → ℂ}
    (hlog : ∀ t ∈ Icc a b, DifferentiableAt ℂ logBranch (circleParam ρ t) ∧
      Complex.exp (logBranch (circleParam ρ t)) = circleParam ρ t) :
    logBranch (circleParam ρ b) - logBranch (circleParam ρ a) =
      2 * Real.pi * Complex.I * ((b : ℝ) - (a : ℝ)) := by
  have hz_cont : Continuous (circleParam ρ) := continuous_const.mul
    (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp continuous_subtypeVal)))
  let c2piI : ℂ := 2 * Real.pi * Complex.I
  have hc2piI_ne : c2piI ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  let q : Icc a b → ℂ := fun t ↦
    (logBranch (circleParam ρ t.val) - ((Real.log ρ : ℂ) + c2piI * (t.val : ℝ))) / c2piI
  have hq_cont : Continuous q := by
    refine Continuous.div_const (Continuous.sub ?_ (continuous_const.add
      (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_subtypeVal.comp continuous_subtypeVal))))) c2piI
    exact continuous_iff_continuousAt.mpr fun t ↦
      ContinuousAt.comp (g := logBranch) (f := fun s : Icc a b ↦ circleParam ρ s.val)
        (hlog t.val t.property).1.continuousAt (hz_cont.comp continuous_subtypeVal).continuousAt
  have hq_int : ∀ t : Icc a b, ∃ k : ℤ, q t = (k : ℂ) := fun t ↦ by
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp <|
      show Complex.exp (logBranch (circleParam ρ t.val)) =
          Complex.exp ((Real.log ρ : ℂ) + c2piI * (t.val : ℝ)) by
        rw [(hlog t.val t.property).2, circleParam, Complex.exp_add, ← Complex.ofReal_exp,
          Real.exp_log hρ]
    refine ⟨k, ?_⟩; dsimp only [q]
    have hsub : logBranch (circleParam ρ t.val) - ((Real.log ρ : ℂ) + c2piI * (t.val : ℝ)) =
        (k : ℂ) * c2piI := by rw [hk]; ring
    rw [hsub, mul_div_cancel_right₀ _ hc2piI_ne]
  have hq_lc : IsLocallyConstant q := by
    rw [IsLocallyConstant.iff_exists_open]; intro t₀
    obtain ⟨k₀, hk₀⟩ := hq_int t₀
    refine ⟨q ⁻¹' Metric.ball (q t₀) (1 / 2), Metric.isOpen_ball.preimage hq_cont,
      Metric.mem_ball_self (by norm_num), fun t ht ↦ ?_⟩
    obtain ⟨k, hk⟩ := hq_int t
    have hdist : ‖((k - k₀ : ℤ) : ℂ)‖ < 1 / 2 := by
      have : ‖(k : ℂ) - (k₀ : ℂ)‖ < 1 / 2 := by
        simpa only [mem_preimage, Metric.mem_ball, dist_eq_norm, hk, hk₀] using ht
      simpa only [Int.cast_sub] using this
    rw [Complex.norm_intCast] at hdist
    have hk_eq : k = k₀ := by
      by_contra hne
      have hge : (1 : ℝ) ≤ |((k - k₀ : ℤ) : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hne)
      linarith
    rw [hk, hk₀, hk_eq]
  let _ : PreconnectedSpace (Icc a b) := Subtype.preconnectedSpace isPreconnected_Icc
  linear_combination (div_left_inj₀ hc2piI_ne).mp
    (hq_lc.apply_eq_of_preconnectedSpace ⟨b, ⟨hab, le_rfl⟩⟩ ⟨a, ⟨le_rfl, hab⟩⟩)

private def phaseFactor (α a b : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * α * (b - a) : ℝ) : ℂ) * Complex.I)

private theorem phaseFactor_self (α a : ℝ) : phaseFactor α a a = 1 := by
  simp [phaseFactor]

private theorem phaseFactor_mul (α a b c : ℝ) :
    phaseFactor α a b * phaseFactor α b c = phaseFactor α a c := by
  simp only [phaseFactor, ← Complex.exp_add]; congr 1; push_cast; ring

private theorem telescoping_ratio_prod {m : ℕ} {α : ℝ} (part : unitInterval.Partition m)
    {D : Fin (m + 2) → I → ℂ}
    (hne : ∀ i : Fin m, D i.castSucc.succ (part.t i.castSucc) ≠ 0)
    (hedge : ∀ i : Fin m, D i.castSucc.succ (part.t i.succ) =
      D i.castSucc.succ (part.t i.castSucc) *
        phaseFactor α (part.t i.castSucc) (part.t i.succ)) :
    (List.ofFn fun k : Fin (m + 1) ↦ D k.castSucc (part.t k) / D k.succ (part.t k)).prod =
      D 0 (part.t 0) / D (Fin.last (m + 1)) (part.t (Fin.last m)) *
        phaseFactor α (part.t 0) (part.t (Fin.last m)) := by
  suffices h : ∀ (r : ℕ) (hr : r ≤ m),
      (List.ofFn fun j : Fin (r + 1) ↦
        let kj : Fin (m + 1) := ⟨j.val, by omega⟩
        D kj.castSucc (part.t kj) / D kj.succ (part.t kj)).prod =
      D 0 (part.t 0) / D (⟨r, Nat.lt_succ_of_le hr⟩ : Fin (m + 1)).succ
        (part.t ⟨r, Nat.lt_succ_of_le hr⟩) *
        phaseFactor α (part.t 0) (part.t ⟨r, Nat.lt_succ_of_le hr⟩) by
    simpa [Fin.last] using h m le_rfl
  intro r hr; induction r with
  | zero =>
    have h0 : (⟨0, Nat.lt_succ_of_le hr⟩ : Fin (m + 1)) = 0 := rfl
    simp [List.ofFn_succ, h0, phaseFactor_self]
  | succ r ih =>
    let kr : Fin (m + 1) := ⟨r, by omega⟩
    let kr1 : Fin (m + 1) := ⟨r + 1, Nat.lt_succ_of_le hr⟩
    let ir : Fin m := ⟨r, hr⟩
    rw [List.ofFn_succ', List.prod_concat]; simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih (Nat.le_of_succ_le hr)]
    have h1 : kr.succ = ir.castSucc.succ := rfl
    have h2 : kr1.castSucc = ir.castSucc.succ := rfl
    have hkr_eq : kr = ir.castSucc := rfl
    have hkr1_eq : kr1 = ir.succ := rfl
    change D 0 (part.t 0) / D kr.succ (part.t kr) * _ *
      (D kr1.castSucc (part.t kr1) / D kr1.succ (part.t kr1)) = _
    rw [h1, h2, hkr1_eq, hedge ir, ← hkr_eq]
    have hne_r : D ir.castSucc.succ (part.t kr) ≠ 0 := hne ir
    calc D 0 (part.t 0) / D ir.castSucc.succ (part.t kr) *
          phaseFactor α (part.t 0) (part.t kr) *
          (D ir.castSucc.succ (part.t kr) * phaseFactor α (part.t kr) (part.t ir.succ) /
            D kr1.succ (part.t ir.succ))
        = D 0 (part.t 0) / D kr1.succ (part.t kr1) *
            (phaseFactor α (part.t 0) (part.t kr) *
              phaseFactor α (part.t kr) (part.t ir.succ)) := by
          rw [← hkr1_eq]; field_simp [hne_r]
      _ = _ := by rw [phaseFactor_mul, ← hkr1_eq]

private theorem rot_prod_ofFn_circle_eq_one {n : ℕ} (f : Fin n → EuclideanMotion2D)
    (hf : ∀ k, (f k).rot = 1) : ((List.ofFn f).prod).rot = 1 := by
  induction n with
  | zero => exact EuclideanMotion2D.one_rot
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, EuclideanMotion2D.mul_rot, hf 0, one_mul,
      ih (fun k ↦ f k.succ) (fun k ↦ hf k.succ)]

private theorem rot_prod_ofFn {n : ℕ} (f : Fin n → EuclideanMotion2D) :
    (((List.ofFn f).prod).rot : ℂ) = (List.ofFn fun k ↦ ((f k).rot : ℂ)).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, EuclideanMotion2D.mul_rot, Circle.coe_mul,
      ih (fun k ↦ f k.succ), List.ofFn_succ, List.prod_cons]

/-- **Local cone holonomy**: around any cone point `p ∈ S.coneSet`, a small positively oriented
loop realizes `Circle.exp (S.curvature p)` in `S.rotHolonomyGroup x₀`, assuming `S.SmoothLocus`
is path-connected. -/
theorem circleExp_curvature_mem_rotHolonomyGroup (S : EuclideanConeSurface M)
    [PathConnectedSpace S.SmoothLocus] (x₀ : S.SmoothLocus) {p : M} (hp : p ∈ S.coneSet) :
    Circle.exp (S.curvature p) ∈ S.rotHolonomyGroup x₀ := by
  obtain ⟨r, e, hr_pos, _, _, hep, he_tgt, h_iso, h_deriv⟩ := S.hasConeChart p
  set ρ : ℝ := r / 2
  have hρ_pos : 0 < ρ := half_pos hr_pos
  let zLoop : I → ℂ := circleParam ρ
  have hz_cont : Continuous zLoop := continuous_const.mul
    (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp continuous_subtypeVal)))
  have hz_norm : ∀ t : I, ‖zLoop t‖ = ρ := fun t ↦ by
    have hre : (2 * Real.pi * Complex.I * (t : ℝ)) =
        ((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    change ‖(ρ : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (t : ℝ))‖ = ρ
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le, hre,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hz_tgt : ∀ t : I, zLoop t ∈ e.target := fun t ↦ by
    rw [he_tgt, Metric.mem_ball, dist_zero_right, hz_norm t]; exact half_lt_self hr_pos
  have hz_not_mem : ∀ t : I, e.symm (zLoop t) ∉ S.coneSet := fun t hmem ↦ by
    have h0 : zLoop t = 0 := by
      calc zLoop t = e (e.symm (zLoop t)) := (e.right_inv (hz_tgt t)).symm
        _ = e p := congrArg e (h_iso _ (e.map_target (hz_tgt t)) hmem)
        _ = 0 := hep
    have := hz_norm t; rw [h0, norm_zero] at this; linarith
  have hz0 : zLoop 0 = (ρ : ℂ) := by simp [zLoop, circleParam]
  have hz1 : zLoop 1 = (ρ : ℂ) := by
    simp only [zLoop, circleParam, Set.Icc.coe_one, Complex.ofReal_one, mul_one,
      Complex.exp_two_pi_mul_I]
  let x₁ : S.SmoothLocus := ⟨e.symm (ρ : ℂ), hz0 ▸ hz_not_mem 0⟩
  let γ : Path x₁ x₁ :=
    { toContinuousMap := ⟨fun t ↦ ⟨e.symm (zLoop t), hz_not_mem t⟩,
        Continuous.subtype_mk (e.continuousOn_symm.comp_continuous hz_cont hz_tgt) _⟩
      source' := Subtype.ext (by simp [x₁, hz0])
      target' := Subtype.ext (by simp [x₁, hz1]) }
  rw [S.rotHolonomyGroup_eq_of_pathConnected x₀ x₁, mem_rotHolonomyGroup_iff]
  refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ), ?_⟩
  have hhol : S.affineHolonomyHom x₁ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      (pathTransport EuclideanMotion2D ℂ (Path.Homotopic.Quotient.mk γ))⁻¹ :=
    holonomyHom_fromPath EuclideanMotion2D ℂ x₁ _
  rw [rotHolonomyHom_apply, hhol, EuclideanMotion2D.inv_rot]
  suffices hrot :
      (pathTransport EuclideanMotion2D ℂ (Path.Homotopic.Quotient.mk γ)).rot =
        Circle.exp (-S.curvature p) by rw [hrot, ← Circle.exp_neg, neg_neg]
  set α : ℝ := S.coneAngle p / (2 * Real.pi) - 1
  have h2piα : 2 * Real.pi * α = -S.curvature p := by
    rw [curvature_def]; dsimp only [α]
    field_simp [mul_ne_zero (two_ne_zero (α := ℝ)) Real.pi_ne_zero]; ring
  have hloc : ∀ s : I, ∃ (c : ℂ) (logBranch : ℂ → ℂ) (W : Set ℂ),
      c ≠ 0 ∧ IsOpen W ∧ zLoop s ∈ W ∧
      ∀ w ∈ W, DifferentiableAt ℂ logBranch w ∧ Complex.exp (logBranch w) = w ∧
        HasDerivAt (S.pullbackFlatChart e (γ s))
          (c * Complex.exp (((α : ℝ) : ℂ) * logBranch w)) w := fun s ↦ by
    obtain ⟨c, logBranch, hc_ne, hev⟩ :=
      (h_deriv (γ s) (e.map_target (hz_tgt s))).1 fun h ↦ (γ s).property (h ▸ hp)
    rw [show e (γ s).val = zLoop s from e.right_inv (hz_tgt s)] at hev
    obtain ⟨W, hW_prop, hW_open, hzW⟩ := eventually_nhds_iff.mp hev
    exact ⟨c, logBranch, W, hc_ne, hW_open, hzW, fun w hw ↦ by
      rw [pullbackFlatChart_eq]; exact hW_prop w hw⟩
  choose cLoc logLoc WLoc hcLoc_ne hWLoc_open hzWLoc hWLoc_prop using hloc
  let Ucov : I → Set S.SmoothLocus := fun s ↦
    (chartAt ℂ (γ s)).source ∩ (Subtype.val ⁻¹' (e.source ∩ e ⁻¹' WLoc s))
  have hUcov_nhds : ∀ s : I, ∃ i : I, γ ⁻¹' Ucov i ∈ 𝓝 s := fun s ↦ ⟨s, by
    have hopen : IsOpen (Ucov s) := (chartAt ℂ (γ s)).open_source.inter
      ((e.continuousOn.isOpen_inter_preimage e.open_source (hWLoc_open s)).preimage
        continuous_subtypeVal)
    refine (hopen.preimage γ.continuous).mem_nhds ⟨mem_chart_source ℂ (γ s),
      e.map_target (hz_tgt s), ?_⟩
    change e (γ s).val ∈ WLoc s
    rw [show e (γ s).val = zLoop s from e.right_inv (hz_tgt s)]; exact hzWLoc s⟩
  obtain ⟨m, tSeq, ht0, htm, hmono, hcov⟩ := γ.exists_monotone_range_subpath_subset hUcov_nhds
  choose idx hidx using hcov
  let part : unitInterval.Partition m := ⟨tSeq, hmono, ht0, htm⟩
  let b : Fin m → S.SmoothLocus := fun i ↦ γ (idx i)
  have hsub_mem : ∀ (i : Fin m) (s : I),
      s ∈ Icc (part.t i.castSucc) (part.t i.succ) → γ s ∈ Ucov (idx i) := fun i s hs ↦ by
    have hi := hidx i
    rw [Path.range_subpath_of_le _ _ _ (hmono i.castSucc_le_succ)] at hi; exact hi ⟨s, hs, rfl⟩
  have hb : ∀ i : Fin m,
      MapsTo γ (Icc (part.t i.castSucc) (part.t i.succ)) (chartAt ℂ (b i)).source :=
    fun i s hs ↦ (hsub_mem i s hs).1
  have hzW_sub : ∀ (i : Fin m) (s : I),
      s ∈ Icc (part.t i.castSucc) (part.t i.succ) → zLoop s ∈ WLoc (idx i) :=
    fun i s hs ↦ by
      have hmem : e (γ s).val ∈ WLoc (idx i) := (hsub_mem i s hs).2.2
      rwa [show e (γ s).val = zLoop s from e.right_inv (hz_tgt s)] at hmem
  rw [pathTransport_eq_subdivisionTransport EuclideanMotion2D ℂ γ part b hb,
    subdivisionTransport_def]
  apply Circle.coe_injective; rw [rot_prod_ofFn]
  let D : Fin (m + 2) → I → ℂ := fun j t ↦
    deriv (S.pullbackFlatChart e (subdivCenter x₁ x₁ b j)) (zLoop t)
  have hD_x1_0 : HasDerivAt (S.pullbackFlatChart e x₁)
      (cLoc 0 * Complex.exp (((α : ℝ) : ℂ) * logLoc 0 (zLoop 0))) (zLoop 0) := by
    rw [← γ.source]; exact (hWLoc_prop 0 (zLoop 0) (hzWLoc 0)).2.2
  have hD_x1_ne : deriv (S.pullbackFlatChart e x₁) (zLoop 0) ≠ 0 := by
    rw [hD_x1_0.deriv]; exact mul_ne_zero (hcLoc_ne 0) (Complex.exp_ne_zero _)
  have hD_b_hasDeriv : ∀ (i : Fin m) (s : I),
      s ∈ Icc (part.t i.castSucc) (part.t i.succ) →
      HasDerivAt (S.pullbackFlatChart e (b i))
        (cLoc (idx i) * Complex.exp (((α : ℝ) : ℂ) * logLoc (idx i) (zLoop s))) (zLoop s) :=
    fun i s hs ↦ (hWLoc_prop (idx i) (zLoop s) (hzW_sub i s hs)).2.2
  have hD_b_ne : ∀ (i : Fin m) (s : I),
      s ∈ Icc (part.t i.castSucc) (part.t i.succ) →
      deriv (S.pullbackFlatChart e (b i)) (zLoop s) ≠ 0 := fun i s hs ↦ by
    rw [(hD_b_hasDeriv i s hs).deriv]; exact mul_ne_zero (hcLoc_ne (idx i)) (Complex.exp_ne_zero _)
  have hD_right_diff_ne : ∀ k : Fin (m + 1),
      DifferentiableAt ℂ (S.pullbackFlatChart e (subdivCenter x₁ x₁ b k.succ))
        (zLoop (part.t k)) ∧ D k.succ (part.t k) ≠ 0 := fun k ↦ by
    refine Fin.lastCases ?_ (fun i ↦ ?_) k
    · dsimp only [D]; rw [Fin.succ_last, subdivCenter_last, part.t_last, hz1, ← hz0]
      exact ⟨hD_x1_0.differentiableAt, hD_x1_ne⟩
    · dsimp only [D]; rw [subdivCenter_succ_castSucc]
      have hs := (⟨le_rfl, part.t_castSucc_le_succ i⟩ :
        part.t i.castSucc ∈ Icc (part.t i.castSucc) (part.t i.succ))
      exact ⟨(hD_b_hasDeriv i _ hs).differentiableAt, hD_b_ne i _ hs⟩
  have hlist_eq :
      (List.ofFn fun k : Fin (m + 1) ↦
        ((chartTransitionAt EuclideanMotion2D ℂ (subdivCenter x₁ x₁ b k.succ)
          (subdivCenter x₁ x₁ b k.castSucc)
          (mem_subdivCenter_right (X := ℂ) γ part b hb k)
          (mem_subdivCenter_left (X := ℂ) γ part b hb k)).rot : ℂ)) =
      (List.ofFn fun k : Fin (m + 1) ↦ D k.castSucc (part.t k) / D k.succ (part.t k)) := by
    congr 1; funext k
    exact eq_div_of_mul_eq (hD_right_diff_ne k).2
      (S.deriv_pullbackFlatChart_eq_rot_mul e (hz_tgt (part.t k)) (hz_not_mem (part.t k))
        (mem_subdivCenter_right (X := ℂ) γ part b hb k)
        (mem_subdivCenter_left (X := ℂ) γ part b hb k) (hD_right_diff_ne k).1).symm
  rw [hlist_eq, telescoping_ratio_prod (α := α) part
    (fun i ↦ by
      dsimp only [D]; rw [subdivCenter_succ_castSucc]
      exact hD_b_ne i _ ⟨le_rfl, part.t_castSucc_le_succ i⟩)
    (fun i ↦ by
      dsimp only [D, phaseFactor]; rw [subdivCenter_succ_castSucc]
      have hlog_sub := logBranch_sub_eq_two_pi_I_mul_sub hρ_pos (part.t_castSucc_le_succ i)
        fun t ht ↦ ⟨(hWLoc_prop (idx i) (zLoop t) (hzW_sub i t ht)).1,
          (hWLoc_prop (idx i) (zLoop t) (hzW_sub i t ht)).2.1⟩
      rw [(hD_b_hasDeriv i _ ⟨part.t_castSucc_le_succ i, le_rfl⟩).deriv,
        (hD_b_hasDeriv i _ ⟨le_rfl, part.t_castSucc_le_succ i⟩).deriv, mul_assoc,
        ← Complex.exp_add]
      congr 2; rw [eq_add_of_sub_eq' hlog_sub]; push_cast; ring)]
  dsimp only [D, phaseFactor]
  rw [subdivCenter_zero, subdivCenter_last, part.t_zero, part.t_last, hz1, ← hz0,
    div_self hD_x1_ne, one_mul, Set.Icc.coe_one, Set.Icc.coe_zero, sub_zero, mul_one, h2piα,
    Circle.coe_exp]

/-- Around any cone point `p ∈ S.coneSet`, `Circle.exp (-S.curvature p)` also belongs to
`S.rotHolonomyGroup x₀` (as the inverse of `Circle.exp (S.curvature p)`). -/
theorem circleExp_neg_curvature_mem_rotHolonomyGroup (S : EuclideanConeSurface M)
    [PathConnectedSpace S.SmoothLocus] (x₀ : S.SmoothLocus) {p : M} (hp : p ∈ S.coneSet) :
    Circle.exp (-S.curvature p) ∈ S.rotHolonomyGroup x₀ := by
  rw [Circle.exp_neg]
  exact (S.rotHolonomyGroup x₀).inv_mem (S.circleExp_curvature_mem_rotHolonomyGroup x₀ hp)

end EuclideanConeSurface

/-! ### Part 5: Non-Vacuity Witness — Flat Marked Complex Torus -/

private theorem exists_local_logBranch {z₀ : ℂ} (hz₀ : z₀ ≠ 0) :
    ∃ logBranch : ℂ → ℂ, ∀ᶠ w in 𝓝 z₀,
      DifferentiableAt ℂ logBranch w ∧ Complex.exp (logBranch w) = w := by
  refine ⟨fun w ↦ Complex.log (z₀⁻¹ * w) + Complex.log z₀, ?_⟩
  have hmem1 : z₀⁻¹ * z₀ ∈ Complex.slitPlane := by
    rw [inv_mul_cancel₀ hz₀]; exact Complex.one_mem_slitPlane
  filter_upwards [(continuousAt_const.mul continuousAt_id).eventually
    (Complex.isOpen_slitPlane.mem_nhds hmem1)] with w hw
  have hw_slit : z₀⁻¹ * w ∈ Complex.slitPlane := hw
  refine ⟨((Complex.differentiableAt_log hw_slit).comp w
    (differentiableAt_const _ |>.mul differentiableAt_id)).add (differentiableAt_const _), ?_⟩
  rw [Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero hw_slit), Complex.exp_log hz₀,
    mul_comm (z₀⁻¹ * w) z₀, ← mul_assoc, mul_inv_cancel₀ hz₀, one_mul]

private theorem hasGroupoid_markedComplexTorus_translation (τ : ℍ) :
    HasGroupoid (Complex.MarkedComplexTorus τ) (smulGroupoid (Multiplicative ℂ) ℂ) :=
  (isLocalHomeomorph_quotientMk_of_properlyDiscontinuousVAdd
    (G := Complex.periodLattice τ) (E := ℂ))
    |>.hasGroupoid_smulGroupoid_chartedSpaceOfRightInverse
      Quotient.out_eq fun z w h ↦ by
        obtain ⟨γ, hγ⟩ := Quotient.exact h.symm
        exact ⟨Multiplicative.ofAdd (γ : ℂ), hγ,
          Eventually.of_forall fun y ↦ Quotient.sound ⟨γ, rfl⟩⟩

private theorem hasGroupoid_markedComplexTorus_euclidean (τ : ℍ) :
    HasGroupoid (Complex.MarkedComplexTorus τ) (smulGroupoid EuclideanMotion2D ℂ) :=
  hasGroupoid_of_le (hasGroupoid_markedComplexTorus_translation τ) <|
    smulGroupoid_le fun g ↦ ⟨EuclideanMotion2D.translation g.toAdd, fun z ↦ by
      rw [EuclideanMotion2D.translation_smul]; exact add_comm _ _⟩

/-- Homeomorphism between the punctured locus `{x : M // x ∉ (∅ : Finset M)}` and `M`. -/
def emptyConeHomeomorph (M : Type*) [TopologicalSpace M] :
    {x : M // x ∉ (∅ : Finset M)} ≃ₜ M where
  toFun := Subtype.val
  invFun x := ⟨x, Finset.notMem_empty x⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtypeVal
  continuous_invFun := continuous_id.subtype_mk _

@[simp, grind =] theorem emptyConeHomeomorph_apply {M : Type*} [TopologicalSpace M]
    (x : {x : M // x ∉ (∅ : Finset M)}) : emptyConeHomeomorph M x = x.val := (rfl)

@[simp, grind =] theorem emptyConeHomeomorph_symm_apply {M : Type*} [TopologicalSpace M]
    (x : M) : (emptyConeHomeomorph M).symm x = ⟨x, Finset.notMem_empty x⟩ := (rfl)

/-- Canonical flat `EuclideanConeSurface` structure on the marked complex torus
`Complex.MarkedComplexTorus τ` ($\tau \in \mathbb{H}$), with empty cone set, zero total
curvature, and trivial rotational holonomy. -/
def flatMarkedComplexTorusConeSurface (τ : ℍ) :
    EuclideanConeSurface (Complex.MarkedComplexTorus τ) where
  coneSet := ∅
  coneAngle _ := 2 * Real.pi
  coneAngle_pos _ := by positivity
  coneAngle_eq_two_pi_of_not_mem _ _ := rfl
  coneAngle_ne_two_pi_of_mem _ hp := (Finset.notMem_empty _ hp).elim
  flatAtlas := (emptyConeHomeomorph (Complex.MarkedComplexTorus τ)).pullbackChartedSpace
  hasGroupoid_flat :=
    letI := hasGroupoid_markedComplexTorus_euclidean τ
    (emptyConeHomeomorph (Complex.MarkedComplexTorus τ)).pullback_hasGroupoid
      (smulGroupoid EuclideanMotion2D ℂ)
  hasConeChart p := by
    let pHomeo := emptyConeHomeomorph (Complex.MarkedComplexTorus τ)
    let c := chartAt ℂ p
    obtain ⟨r, hr_pos, hball⟩ :=
      Metric.isOpen_iff.mp c.open_target (c p) (mem_chart_target ℂ p)
    let shiftHomeo : ℂ ≃ₜ ℂ :=
      { toFun := fun z ↦ z - c p, invFun := fun z ↦ z + c p
        left_inv := fun z ↦ sub_add_cancel z (c p)
        right_inv := fun z ↦ add_sub_cancel_right z (c p)
        continuous_toFun := continuous_id.sub continuous_const
        continuous_invFun := continuous_id.add continuous_const }
    let shift : OpenPartialHomeomorph ℂ ℂ := shiftHomeo.toOpenPartialHomeomorph
    let e0 : OpenPartialHomeomorph (Complex.MarkedComplexTorus τ) ℂ := c.trans shift
    let U : Set (Complex.MarkedComplexTorus τ) := e0.source ∩ e0 ⁻¹' Metric.ball (0 : ℂ) r
    have hU_open : IsOpen U :=
      e0.continuousOn.isOpen_inter_preimage e0.open_source Metric.isOpen_ball
    let e : OpenPartialHomeomorph (Complex.MarkedComplexTorus τ) ℂ := e0.restr U
    have he0_max : e0 ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 (Complex.MarkedComplexTorus τ) := by
      have hshift_mem : shift ∈ contDiffGroupoid 1 𝓘(ℂ) := by
        rw [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid]
        exact ⟨(contDiff_id.sub contDiff_const).contDiffOn,
          (contDiff_id.add contDiff_const).contDiffOn⟩
      rw [IsManifold.mem_maximalAtlas_iff, mem_maximalAtlas_iff]; intro e' he'
      refine ⟨?_, ?_⟩
      · rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.trans_assoc]
        exact (contDiffGroupoid 1 𝓘(ℂ)).trans ((contDiffGroupoid 1 𝓘(ℂ)).symm hshift_mem)
          (StructureGroupoid.compatible _ (chart_mem_atlas ℂ p) he')
      · rw [← OpenPartialHomeomorph.trans_assoc]
        exact (contDiffGroupoid 1 𝓘(ℂ)).trans
          (StructureGroupoid.compatible _ he' (chart_mem_atlas ℂ p)) hshift_mem
    have he_max : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 (Complex.MarkedComplexTorus τ) :=
      restr_mem_maximalAtlas (contDiffGroupoid 1 𝓘(ℂ)) he0_max hU_open
    have hep : e p = 0 := by simp [e, e0, shift, shiftHomeo, c]
    have hp_src : p ∈ e.source := by
      have hpU : p ∈ U :=
        ⟨by simp [e0, shift, c, mem_chart_source], by simp [e0, shift, shiftHomeo, c, hr_pos]⟩
      rw [OpenPartialHomeomorph.restr_source, interior_eq_iff_isOpen.mpr hU_open]
      exact ⟨hpU.1, hpU⟩
    have he_tgt : e.target = Metric.ball (0 : ℂ) r := by
      ext w; rw [OpenPartialHomeomorph.restr_target, interior_eq_iff_isOpen.mpr hU_open]
      constructor
      · rintro ⟨hw1, -, hw2⟩; simpa [e0.right_inv hw1] using hw2
      · intro hw
        have hw_e0 : w ∈ e0.target := by
          simp only [e0, shift, shiftHomeo, OpenPartialHomeomorph.trans_target,
            Homeomorph.toOpenPartialHomeomorph_target, univ_inter, mem_preimage]
          exact hball (by simpa [Metric.mem_ball, dist_eq_norm] using hw)
        exact ⟨hw_e0, e0.map_target hw_e0, by simpa [e0.right_inv hw_e0] using hw⟩
    refine ⟨r, e, hr_pos, he_max, hp_src, hep, he_tgt,
      fun _ _ hq ↦ (Finset.notMem_empty _ hq).elim, fun x hx ↦ ?_⟩
    have htrans_ev : ∀ᶠ w in 𝓝 (e x.val),
        HasDerivAt (pullbackChart ∅ e
          (@chartAt ℂ _ {y : Complex.MarkedComplexTorus τ // y ∉ (∅ : Finset _)} _
            pHomeo.pullbackChartedSpace x)) 1 w := by
      have hx_c : x.val ∈ c.source := hx.1.1
      obtain ⟨g, hg⟩ := hasGroupoid_smulGroupoid_iff.mp
        (hasGroupoid_markedComplexTorus_translation τ) c (chart_mem_atlas ℂ p)
        (chartAt ℂ x.val) (chart_mem_atlas ℂ x.val) (c x.val) (by simp [c, mem_chart_source, hx_c])
      have hshift_tendsto : Tendsto (fun w : ℂ ↦ w + c p) (𝓝 (e x.val)) (𝓝 (c x.val)) := by
        rw [show c x.val = e x.val + c p by simp [e, e0, shift, shiftHomeo, c]]
        exact (continuousAt_id.add continuousAt_const).tendsto
      have hev_eq :
          pullbackChart ∅ e
            (@chartAt ℂ _ {y : Complex.MarkedComplexTorus τ // y ∉ (∅ : Finset _)} _
              pHomeo.pullbackChartedSpace x)
            =ᶠ[𝓝 (e x.val)] fun w ↦ w + (c p + g.toAdd) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds (he_tgt ▸ e.map_source hx),
          hshift_tendsto.eventually hg] with w _ hgw
        rw [pullbackChart_apply_of_not_mem (Finset.notMem_empty _)]
        change chartAt ℂ x.val (e.symm w) = w + (c p + g.toAdd)
        rw [show e.symm w = c.symm (w + c p) by simp [e, e0, shift, shiftHomeo]]
        have hgw' : chartAt ℂ x.val (c.symm (w + c p)) = g.toAdd + (w + c p) := hgw
        rw [hgw']; ring
      obtain ⟨W, hW_eq, hW_open, hexW⟩ := eventually_nhds_iff.mp hev_eq
      filter_upwards [hW_open.mem_nhds hexW] with w hw
      exact ((hasDerivAt_id w).add_const (c p + g.toAdd)).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (hW_open.mem_nhds hw) hW_eq)
    refine ⟨fun hne ↦ ?_, fun heq ↦ ?_⟩
    · obtain ⟨logBranch, hlog⟩ := exists_local_logBranch (z₀ := e x.val) fun h0 ↦ hne <| by
        calc x.val = e.symm (e x.val) := (e.left_inv hx).symm
          _ = e.symm (e p) := by rw [h0, hep]
          _ = p := e.left_inv hp_src
      refine ⟨1, logBranch, one_ne_zero, ?_⟩
      filter_upwards [hlog, htrans_ev] with w ⟨hdiff, hexp⟩ hderiv
      have hzero : (2 * Real.pi / (2 * Real.pi) - 1 : ℝ) = 0 := by
        rw [div_self (mul_ne_zero two_ne_zero Real.pi_ne_zero), sub_self]
      exact ⟨hdiff, hexp, by
        simpa only [hzero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one] using hderiv⟩
    · exact ⟨1, one_ne_zero, by simpa only [heq, hep] using htrans_ev⟩

/-- The cone set of `flatMarkedComplexTorusConeSurface τ` is empty. -/
@[simp] theorem flatMarkedComplexTorusConeSurface_coneSet (τ : ℍ) :
    (flatMarkedComplexTorusConeSurface τ).coneSet = ∅ := (rfl)

/-- The total curvature of `flatMarkedComplexTorusConeSurface τ` is zero. -/
@[simp] theorem flatMarkedComplexTorusConeSurface_totalCurvature (τ : ℍ) :
    (flatMarkedComplexTorusConeSurface τ).totalCurvature = 0 := by
  rw [EuclideanConeSurface.totalCurvature_def, flatMarkedComplexTorusConeSurface_coneSet,
    Finset.sum_empty]

private theorem flatMarkedComplexTorusConeSurface_mem_chart_source (τ : ℍ)
    {a z : (flatMarkedComplexTorusConeSurface τ).SmoothLocus} (ha : z ∈ (chartAt ℂ a).source) :
    z.val ∈ (chartAt ℂ a.val).source :=
  ha

private theorem flatMarkedComplexTorusConeSurface_chart_apply (τ : ℍ)
    (a w : (flatMarkedComplexTorusConeSurface τ).SmoothLocus) :
    chartAt ℂ a w = chartAt ℂ a.val w.val :=
  rfl

/-- The flat marked complex torus has trivial rotational holonomy (`⊥ ≤ Circle`). -/
theorem flatMarkedComplexTorusConeSurface_rotHolonomyGroup (τ : ℍ)
    (x₀ : (flatMarkedComplexTorusConeSurface τ).SmoothLocus) :
    (flatMarkedComplexTorusConeSurface τ).rotHolonomyGroup x₀ = ⊥ := by
  let S := flatMarkedComplexTorusConeSurface τ
  have htrans_rot : ∀ (a b : S.SmoothLocus) {z : S.SmoothLocus}
      (ha : z ∈ (chartAt ℂ a).source) (hb : z ∈ (chartAt ℂ b).source),
      (chartTransitionAt EuclideanMotion2D ℂ a b ha hb).rot = 1 := fun a b {z} ha hb ↦ by
    have ha_c := flatMarkedComplexTorusConeSurface_mem_chart_source τ ha
    have hb_c := flatMarkedComplexTorusConeSurface_mem_chart_source τ hb
    obtain ⟨g, hg⟩ := hasGroupoid_smulGroupoid_iff.mp
      (hasGroupoid_markedComplexTorus_translation τ)
      (chartAt ℂ a.val) (chart_mem_atlas ℂ a.val)
      (chartAt ℂ b.val) (chart_mem_atlas ℂ b.val) (chartAt ℂ a.val z.val) (by simp [ha_c, hb_c])
    have hev : chartAt ℂ b =ᶠ[𝓝 z]
        fun w ↦ EuclideanMotion2D.translation g.toAdd • chartAt ℂ a w := by
      have hopen := ((chartAt ℂ a.val).open_source.preimage continuous_subtypeVal).mem_nhds ha_c
      filter_upwards [(((chartAt ℂ a.val).continuousAt ha_c).comp
        continuous_subtypeVal.continuousAt).eventually hg, hopen] with w hgw hwa
      have hgw' : chartAt ℂ b.val ((chartAt ℂ a.val).symm (chartAt ℂ a.val w.val)) =
          g.toAdd + chartAt ℂ a.val w.val := hgw
      rw [(chartAt ℂ a.val).left_inv hwa] at hgw'
      rw [EuclideanMotion2D.translation_smul, flatMarkedComplexTorusConeSurface_chart_apply τ b w,
        flatMarkedComplexTorusConeSurface_chart_apply τ a w, hgw', add_comm]
    rw [(chartTransitionAt_eq_iff (G := EuclideanMotion2D) (X := ℂ) ha hb).mpr hev,
      EuclideanMotion2D.translation_rot]
  rw [eq_bot_iff]; rintro u hmem
  obtain ⟨g, rfl⟩ := (S.mem_rotHolonomyGroup_iff x₀).mp hmem
  rw [Subgroup.mem_bot, EuclideanConeSurface.rotHolonomyHom_apply,
    EuclideanConeSurface.affineHolonomyHom_apply, holonomyHom_apply]
  induction g⁻¹.toPath using Path.Homotopic.Quotient.ind with
  | mk γ =>
    obtain ⟨m, part, b, hb⟩ := exists_adapted_subdivision (X := ℂ) γ
    rw [pathTransport_eq_subdivisionTransport EuclideanMotion2D ℂ γ part b hb,
      subdivisionTransport_def]
    exact EuclideanConeSurface.rot_prod_ofFn_circle_eq_one _ fun _ ↦ htrans_rot _ _ _ _

end TauCeti
