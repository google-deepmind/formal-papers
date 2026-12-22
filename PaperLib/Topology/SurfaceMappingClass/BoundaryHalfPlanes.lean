module

public import PaperLib.Topology.SurfaceMappingClass.BoundaryOrientation
public import TauCeti.Analysis.Complex.UpperHalfPlane.HalfPlane

import PaperLib.Topology.SurfaceMappingClass.HyperbolicAxes
import PaperLib.Topology.SurfaceMappingClass.HyperbolicEndpoint
import PaperLib.Topology.SurfaceMappingClass.HyperbolicHexagon
import Mathlib.Topology.Compactification.OnePoint.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Endpoint
import TauCeti.Topology.Compactification.OnePoint.ProjectiveLine

/-!
# Ideal Boundary Half-Planes, Orientation-Preserving Maps, and Twist Shears

This module develops under standard Lean axioms hyperbolic geometry on ideal boundary half-planes
`boundaryRightHalfPlane g` in `OnePoint ℝ` and hyperbolic twist shears `twistShear h t`:

1. **Boundary half-planes (`boundaryRightHalfPlane`)**:
   * Equivariance, `pslS`-duality, dilation invariance, disjointness from `boundaryLeftHalfPlane`,
     openness, ideal-boundary partition, and half-plane separation of intersecting geodesic lines
     (`axesIntersect_boundary_sides`).
   * Closure inclusion `closure_boundaryRightHalfPlane_subset_boundaryLeftHalfPlane_of_disjoint`
     when a geodesic line and its right half-plane lie in `leftHalfPlane h₁` with disjoint
     ideal endpoints.
2. **Orientation-preserving boundary homeomorphisms**:
   * `onePoint_homeomorph_strictMono_pos` and `boundaryRightHalfPlane_image_of_eq_endpoints`.
3. **Hyperbolic twist shears (`twistShear`)**:
   * Definition, group-action algebraic laws, endpoint fixation, and ideal-boundary dilation
     formula (`twistShear_smul_coe`).

## References

* Greg McShane, *Geodesic intersections and isoxial Fuchsian groups*, arXiv:1709.08958 (2017)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MulAction OnePoint Real Set TauCeti TauCeti.UpperHalfPlane Topology UpperHalfPlane
open scoped MatrixGroups Pointwise Real Topology

namespace Fuchsian

namespace TeichmullerSpace

section BoundaryHalfPlanes

/-- Ideal boundary of the right half-plane `rightHalfPlane g` in `OnePoint ℝ`. -/
def boundaryRightHalfPlane (g : PSL(2, ℝ)) : Set (OnePoint ℝ) :=
  boundaryLeftHalfPlane (g * TauCeti.pslS)

/-- Definitional unfolding of `boundaryRightHalfPlane`. -/
theorem boundaryRightHalfPlane_def (g : PSL(2, ℝ)) :
    boundaryRightHalfPlane g = boundaryLeftHalfPlane (g * TauCeti.pslS) := by rfl

/-- Left `PSL(2, ℝ)` equivariance of `boundaryRightHalfPlane`. -/
theorem smul_boundaryRightHalfPlane (h g : PSL(2, ℝ)) :
    h • boundaryRightHalfPlane g = boundaryRightHalfPlane (h * g) := by
  rw [boundaryRightHalfPlane_def, boundaryRightHalfPlane_def, smul_boundaryLeftHalfPlane,
    mul_assoc]

/-- `boundaryRightHalfPlane (g * pslS) = boundaryLeftHalfPlane g`. -/
@[simp]
theorem boundaryRightHalfPlane_mul_pslS (g : PSL(2, ℝ)) :
    boundaryRightHalfPlane (g * TauCeti.pslS) = boundaryLeftHalfPlane g := by
  rw [boundaryRightHalfPlane_def, mul_assoc, TauCeti.pslS_mul_self, mul_one]

/-- `boundaryLeftHalfPlane (g * pslS) = boundaryRightHalfPlane g`. -/
@[simp]
theorem boundaryLeftHalfPlane_mul_pslS (g : PSL(2, ℝ)) :
    boundaryLeftHalfPlane (g * TauCeti.pslS) = boundaryRightHalfPlane g := by
  rw [boundaryRightHalfPlane_def]

/-- `boundaryRightHalfPlane` is invariant under right multiplication by dilations. -/
theorem boundaryRightHalfPlane_mul_dilation (g : PSL(2, ℝ)) (s : ℝ) :
    boundaryRightHalfPlane (g * ↑(Matrix.SpecialLinearGroup.dilation s)) =
      boundaryRightHalfPlane g := by
  have heq : g * ↑(Matrix.SpecialLinearGroup.dilation s) * TauCeti.pslS =
      g * TauCeti.pslS * ↑(Matrix.SpecialLinearGroup.dilation (-s)) := by
    have hconj : TauCeti.pslS * ↑(Matrix.SpecialLinearGroup.dilation s) * TauCeti.pslS =
        ↑(Matrix.SpecialLinearGroup.dilation (-s)) := pslS_mul_dilation_mul_pslS s
    calc g * ↑(Matrix.SpecialLinearGroup.dilation s) * TauCeti.pslS
        = g * (TauCeti.pslS * TauCeti.pslS) * ↑(Matrix.SpecialLinearGroup.dilation s) *
            TauCeti.pslS := by rw [TauCeti.pslS_mul_self, mul_one]
      _ = g * TauCeti.pslS * (TauCeti.pslS * ↑(Matrix.SpecialLinearGroup.dilation s) *
            TauCeti.pslS) := by group
      _ = g * TauCeti.pslS * ↑(Matrix.SpecialLinearGroup.dilation (-s)) := by rw [hconj]
  rw [boundaryRightHalfPlane_def, boundaryRightHalfPlane_def, heq,
    boundaryLeftHalfPlane_mul_dilation]

/-- `g • (0 : OnePoint ℝ)` is not in `boundaryRightHalfPlane g`. -/
theorem smul_zero_notMem_boundaryRightHalfPlane (g : PSL(2, ℝ)) :
    g • ((0 : ℝ) : OnePoint ℝ) ∉ boundaryRightHalfPlane g := by
  rw [boundaryRightHalfPlane_def]
  simpa [mul_smul, pslS_smul_infty] using smul_infty_notMem_boundaryLeftHalfPlane (g * TauCeti.pslS)

/-- `g • (∞ : OnePoint ℝ)` is not in `boundaryRightHalfPlane g`. -/
theorem smul_infty_notMem_boundaryRightHalfPlane (g : PSL(2, ℝ)) :
    g • (∞ : OnePoint ℝ) ∉ boundaryRightHalfPlane g := by
  rw [boundaryRightHalfPlane_def]
  simpa [mul_smul, pslS_smul_zero] using smul_zero_notMem_boundaryLeftHalfPlane (g * TauCeti.pslS)

private lemma mem_boundaryLeftHalfPlane_one_iff (ξ : OnePoint ℝ) :
    ξ ∈ boundaryLeftHalfPlane 1 ↔ ∃ x : ℝ, x < 0 ∧ ξ = (x : OnePoint ℝ) := by
  rw [boundaryLeftHalfPlane_def, one_smul]
  exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨x, hx, h.symm⟩, fun ⟨x, hx, h⟩ ↦ ⟨x, hx, h.symm⟩⟩

private lemma mem_boundaryRightHalfPlane_one_iff (ξ : OnePoint ℝ) :
    ξ ∈ boundaryRightHalfPlane 1 ↔ ∃ x : ℝ, 0 < x ∧ ξ = (x : OnePoint ℝ) := by
  cases ξ with
  | infty =>
    have hns : (∞ : OnePoint ℝ) ∉ boundaryRightHalfPlane 1 := by
      simpa using smul_infty_notMem_boundaryRightHalfPlane 1
    exact ⟨fun h ↦ absurd h hns, fun ⟨_, _, h⟩ ↦ absurd h (OnePoint.infty_ne_coe _)⟩
  | coe x =>
    rw [boundaryRightHalfPlane_def, one_mul, coe_mem_boundaryLeftHalfPlane_iff, sideForm_pslS,
      Complex.ofReal_re, neg_lt_zero]
    exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨y, hy, hxy⟩ ↦ by
      have : x = y := OnePoint.coe_eq_coe.mp hxy; simpa [this] using hy⟩

/-- `boundaryLeftHalfPlane g` and `boundaryRightHalfPlane g` are disjoint. -/
theorem disjoint_boundaryLeftHalfPlane_boundaryRightHalfPlane (g : PSL(2, ℝ)) :
    Disjoint (boundaryLeftHalfPlane g) (boundaryRightHalfPlane g) := by
  rw [Set.disjoint_left]; intro ξ hL hR
  have hL1 : g⁻¹ • ξ ∈ boundaryLeftHalfPlane 1 := by
    have hsm : g⁻¹ • boundaryLeftHalfPlane g = boundaryLeftHalfPlane 1 := by
      rw [smul_boundaryLeftHalfPlane, inv_mul_cancel]
    rw [← hsm]; exact Set.smul_mem_smul_set hL
  have hR1 : g⁻¹ • ξ ∈ boundaryRightHalfPlane 1 := by
    have hsm : g⁻¹ • boundaryRightHalfPlane g = boundaryRightHalfPlane 1 := by
      rw [smul_boundaryRightHalfPlane, inv_mul_cancel]
    rw [← hsm]; exact Set.smul_mem_smul_set hR
  obtain ⟨x, hx, h1⟩ := (mem_boundaryLeftHalfPlane_one_iff _).mp hL1
  obtain ⟨y, hy, h2⟩ := (mem_boundaryRightHalfPlane_one_iff _).mp hR1
  have : x = y := OnePoint.coe_eq_coe.mp (h1.symm.trans h2)
  linarith

/-- Partition of `OnePoint ℝ` into `boundaryLeftHalfPlane g`, endpoints, and
`boundaryRightHalfPlane g`. -/
theorem boundaryLeftHalfPlane_union_boundaryRightHalfPlane (g : PSL(2, ℝ)) :
    boundaryLeftHalfPlane g ∪ {g • ((0 : ℝ) : OnePoint ℝ), g • ∞} ∪
      boundaryRightHalfPlane g = Set.univ := by
  ext ξ
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
  rcases hξ : g⁻¹ • ξ with _ | x
  · left; right; right; exact inv_smul_eq_iff.mp hξ
  · rcases lt_trichotomy x 0 with hx | rfl | hx
    · left; left
      rw [show ξ = g • (x : OnePoint ℝ) from inv_smul_eq_iff.mp hξ,
        show boundaryLeftHalfPlane g = g • boundaryLeftHalfPlane 1 by
          rw [smul_boundaryLeftHalfPlane, mul_one]]
      exact Set.smul_mem_smul_set ((mem_boundaryLeftHalfPlane_one_iff _).mpr ⟨x, hx, rfl⟩)
    · left; right; left; exact inv_smul_eq_iff.mp hξ
    · right
      rw [show ξ = g • (x : OnePoint ℝ) from inv_smul_eq_iff.mp hξ,
        show boundaryRightHalfPlane g = g • boundaryRightHalfPlane 1 by
          rw [smul_boundaryRightHalfPlane, mul_one]]
      exact Set.smul_mem_smul_set ((mem_boundaryRightHalfPlane_one_iff _).mpr ⟨x, hx, rfl⟩)

/-- `boundaryLeftHalfPlane g` is open in `OnePoint ℝ`. -/
theorem isOpen_boundaryLeftHalfPlane (g : PSL(2, ℝ)) : IsOpen (boundaryLeftHalfPlane g) := by
  have h1 : IsOpen (boundaryLeftHalfPlane 1) := by
    rw [boundaryLeftHalfPlane_def, one_smul]
    exact OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_Iio
  have heq : boundaryLeftHalfPlane g = pslOnePointHomeomorph g '' boundaryLeftHalfPlane 1 := by
    ext ξ; rw [Set.mem_image]
    simp only [pslOnePointHomeomorph_apply]
    have hsm := smul_boundaryLeftHalfPlane g 1
    rw [mul_one] at hsm; rw [← hsm]; rfl
  rw [heq]; exact (pslOnePointHomeomorph g).isOpenMap _ h1

/-- `boundaryRightHalfPlane g` is open in `OnePoint ℝ`. -/
theorem isOpen_boundaryRightHalfPlane (g : PSL(2, ℝ)) : IsOpen (boundaryRightHalfPlane g) := by
  rw [boundaryRightHalfPlane_def]; exact isOpen_boundaryLeftHalfPlane _

/-- Two distinct intersecting geodesic lines separate each other's ideal endpoints into opposite
boundary half-planes. -/
theorem axesIntersect_boundary_sides {h₁ h₂ : PSL(2, ℝ)}
    (hne : Set.range (geodesicLine h₁) ≠ Set.range (geodesicLine h₂))
    (hint : (Set.range (geodesicLine h₁) ∩ Set.range (geodesicLine h₂)).Nonempty) :
    (h₂ • ((0 : ℝ) : OnePoint ℝ) ∈ boundaryLeftHalfPlane h₁ ∧
      h₂ • (∞ : OnePoint ℝ) ∈ boundaryRightHalfPlane h₁) ∨
    (h₂ • ((0 : ℝ) : OnePoint ℝ) ∈ boundaryRightHalfPlane h₁ ∧
      h₂ • (∞ : OnePoint ℝ) ∈ boundaryLeftHalfPlane h₁) := by
  have hlink := (TopologicalSpace.geodesicLine_inter_nonempty_iff_endpointsLink hne).mp hint
  rw [← TopologicalSpace.endpointsLink_cayleySphereHomeo h₁⁻¹] at hlink
  simp only [TopologicalSpace.cayleySphereHomeo_onePointCayleyEquiv, inv_smul_smul] at hlink
  obtain ⟨x, y, hx, hy, hxy⟩ := TopologicalSpace.endpointsLink_zero_infty_iff.mp hlink
  have h0 : h₂ • ((0 : ℝ) : OnePoint ℝ) = h₁ • (x : OnePoint ℝ) := by
    rw [← hx, smul_inv_smul]
  have hi : h₂ • (∞ : OnePoint ℝ) = h₁ • (y : OnePoint ℝ) := by
    rw [← hy, smul_inv_smul]
  have hL : ∀ {z : ℝ}, z < 0 → h₁ • (z : OnePoint ℝ) ∈ boundaryLeftHalfPlane h₁ := fun {z} hz ↦ by
    rw [← mul_one h₁, ← smul_boundaryLeftHalfPlane, mul_one]
    exact Set.smul_mem_smul_set ((mem_boundaryLeftHalfPlane_one_iff _).mpr ⟨z, hz, rfl⟩)
  have hR : ∀ {z : ℝ}, 0 < z → h₁ • (z : OnePoint ℝ) ∈ boundaryRightHalfPlane h₁ := fun {z} hz ↦ by
    rw [← mul_one h₁, ← smul_boundaryRightHalfPlane, mul_one]
    exact Set.smul_mem_smul_set ((mem_boundaryRightHalfPlane_one_iff _).mpr ⟨z, hz, rfl⟩)
  rcases mul_neg_iff.mp hxy with ⟨hxpos, hyneg⟩ | ⟨hxneg, hypos⟩
  · exact Or.inr ⟨h0 ▸ hR hxpos, hi ▸ hL hyneg⟩
  · exact Or.inl ⟨h0 ▸ hL hxneg, hi ▸ hR hypos⟩

/-- A geodesic line whose endpoints both lie in `boundaryLeftHalfPlane h` is contained in
`leftHalfPlane h`. -/
theorem range_geodesicLine_subset_leftHalfPlane_of_endpoints {g h : PSL(2, ℝ)}
    (h0 : g • ((0 : ℝ) : OnePoint ℝ) ∈ boundaryLeftHalfPlane h)
    (hi : g • (∞ : OnePoint ℝ) ∈ boundaryLeftHalfPlane h) :
    Set.range (geodesicLine g) ⊆ leftHalfPlane h := by
  have h0' : (h⁻¹ * g) • ((0 : ℝ) : OnePoint ℝ) ∈ boundaryLeftHalfPlane 1 := by
    rw [← inv_mul_cancel h, ← smul_boundaryLeftHalfPlane, mul_smul]
    exact Set.smul_mem_smul_set h0
  have hi' : (h⁻¹ * g) • (∞ : OnePoint ℝ) ∈ boundaryLeftHalfPlane 1 := by
    rw [← inv_mul_cancel h, ← smul_boundaryLeftHalfPlane, mul_smul]
    exact Set.smul_mem_smul_set hi
  obtain ⟨x₀, hx₀, hgx₀⟩ := (mem_boundaryLeftHalfPlane_one_iff _).mp h0'
  obtain ⟨x₁, hx₁, hgx₁⟩ := (mem_boundaryLeftHalfPlane_one_iff _).mp hi'
  have hne : x₀ ≠ x₁ := fun heq ↦ OnePoint.coe_ne_infty 0
    (MulAction.injective (h⁻¹ * g) (hgx₀.trans (heq ▸ hgx₁.symm)))
  rintro _ ⟨t, rfl⟩
  rw [show geodesicLine g t = h • geodesicLine (h⁻¹ * g) t by
    rw [smul_geodesicLine, mul_inv_cancel_left], ← mul_one h, ← smul_leftHalfPlane, mul_one,
    Set.mem_smul_set_iff_inv_smul_mem, inv_smul_smul, mem_leftHalfPlane_iff, inv_one, one_smul]
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact (re_geodesicLine_lt hgx₀ hgx₁ hlt t).trans hx₁
  · have h0s : ((h⁻¹ * g) * TauCeti.pslS) • ((0 : ℝ) : OnePoint ℝ) = (x₁ : OnePoint ℝ) := by
      rw [mul_smul, pslS_smul_zero, hgx₁]
    have his : ((h⁻¹ * g) * TauCeti.pslS) • (∞ : OnePoint ℝ) = (x₀ : OnePoint ℝ) := by
      rw [mul_smul, pslS_smul_infty, hgx₀]
    rw [show geodesicLine (h⁻¹ * g) t = geodesicLine ((h⁻¹ * g) * TauCeti.pslS) (-t) by
      rw [geodesicLine_mul_pslS, neg_neg]]
    exact (re_geodesicLine_lt h0s his hlt (-t)).trans hx₀

/-- A geodesic line whose endpoints both lie in `boundaryRightHalfPlane h` is contained in
`rightHalfPlane h`. -/
theorem range_geodesicLine_subset_rightHalfPlane_of_endpoints {g h : PSL(2, ℝ)}
    (h0 : g • ((0 : ℝ) : OnePoint ℝ) ∈ boundaryRightHalfPlane h)
    (hi : g • (∞ : OnePoint ℝ) ∈ boundaryRightHalfPlane h) :
    Set.range (geodesicLine g) ⊆ rightHalfPlane h := by
  rw [← leftHalfPlane_mul_pslS]
  exact range_geodesicLine_subset_leftHalfPlane_of_endpoints h0 hi

/-- An orientation-preserving homeomorphism `F : OnePoint ℝ ≃ₜ OnePoint ℝ` fixing `0` and `∞`
maps positive reals into positive reals and is strictly increasing on `(0, ∞)`. -/
theorem onePoint_homeomorph_strictMono_pos {F : OnePoint ℝ ≃ₜ OnePoint ℝ}
    (hF : IsOrientationPreservingBoundary F)
    (h0 : F ((0 : ℝ) : OnePoint ℝ) = ((0 : ℝ) : OnePoint ℝ)) (hi : F ∞ = ∞) :
    (∀ x : ℝ, 0 < x → ∃ y : ℝ, 0 < y ∧ F (x : OnePoint ℝ) = (y : OnePoint ℝ)) ∧
      (∀ {x₁ x₂ y₁ y₂ : ℝ}, 0 < x₁ → x₁ < x₂ →
        F (x₁ : OnePoint ℝ) = (y₁ : OnePoint ℝ) → F (x₂ : OnePoint ℝ) = (y₂ : OnePoint ℝ) →
        y₁ < y₂) := by
  have hpair : ∀ {x₁ x₂ : ℝ}, 0 < x₁ → x₁ < x₂ →
      ∃ y₁ y₂ : ℝ, 0 < y₁ ∧ y₁ < y₂ ∧
        F (x₁ : OnePoint ℝ) = (y₁ : OnePoint ℝ) ∧ F (x₂ : OnePoint ℝ) = (y₂ : OnePoint ℝ) := by
    intro x₁ x₂ hx₁ h12
    obtain ⟨g₁, hg₁0, hg₁i⟩ := OnePoint.exists_psl_smul_zero_infty_eq
      (OnePoint.coe_eq_coe.not.mpr h12.ne)
    obtain ⟨g₂, hg₂0, hg₂i⟩ := OnePoint.exists_psl_smul_zero_infty_eq
      (OnePoint.coe_eq_coe.not.mpr (by linarith : x₂ + 1 ≠ x₂ + 2))
    obtain ⟨g₁', hg₁0', hg₁i'⟩ := OnePoint.exists_psl_smul_zero_infty_eq
      (F.injective.ne (OnePoint.coe_eq_coe.not.mpr h12.ne))
    obtain ⟨g₂', hg₂0', hg₂i'⟩ := OnePoint.exists_psl_smul_zero_infty_eq
      (F.injective.ne (OnePoint.coe_eq_coe.not.mpr (by linarith : x₂ + 1 ≠ x₂ + 2)))
    have hccw : IsCCWInwardTriple TauCeti.pslS g₁ g₂ :=
      (isCCWInwardTriple_def TauCeti.pslS g₁ g₂).mpr
        ⟨1, x₁, x₂, x₂ + 1, x₂ + 2, hx₁, h12, by linarith, by linarith,
          one_mul _, by simpa using hg₁0, by simpa using hg₁i,
          by simpa using hg₂0, by simpa using hg₂i⟩
    have hccw' := isCCWInwardTriple_of_boundaryHomeomorph (g₀' := TauCeti.pslS)
      (g₁' := g₁') (g₂' := g₂') hF hccw
      (by simp [pslS_smul_zero, hi]) (by simp [pslS_smul_infty, h0])
      (hg₁0'.trans (congrArg F hg₁0).symm) (hg₁i'.trans (congrArg F hg₁i).symm)
      (hg₂0'.trans (congrArg F hg₂0).symm) (hg₂i'.trans (congrArg F hg₂i).symm)
    obtain ⟨h', a₁', b₁', _, _, ha₁', hab₁', _, _, hh', ha₁eq, hb₁eq, _, _⟩ :=
      (isCCWInwardTriple_def TauCeti.pslS g₁' g₂').mp hccw'
    have hh1 : h' = 1 := mul_right_cancel (hh'.trans (one_mul TauCeti.pslS).symm)
    subst hh1
    rw [one_mul, hg₁0'] at ha₁eq
    rw [one_mul, hg₁i'] at hb₁eq
    exact ⟨a₁', b₁', ha₁', hab₁', ha₁eq, hb₁eq⟩
  refine ⟨fun x hx ↦ ?_, fun {x₁ x₂ y₁ y₂} hx₁ h12 hy₁ hy₂ ↦ ?_⟩
  · obtain ⟨y₁, _, hy₁, _, hfx, _⟩ := hpair hx (lt_add_one x)
    exact ⟨y₁, hy₁, hfx⟩
  · obtain ⟨a₁, b₁, _, hab, hfx₁, hfx₂⟩ := hpair hx₁ h12
    have ha : a₁ = y₁ := OnePoint.coe_eq_coe.mp (hfx₁.symm.trans hy₁)
    have hb : b₁ = y₂ := OnePoint.coe_eq_coe.mp (hfx₂.symm.trans hy₂)
    simpa [ha, hb] using hab

/-- Any orientation-preserving boundary homeomorphism fixing `h • 0` and `h • ∞` maps
`boundaryRightHalfPlane h` onto `boundaryRightHalfPlane h`. -/
theorem boundaryRightHalfPlane_image_of_eq_endpoints {F : OnePoint ℝ ≃ₜ OnePoint ℝ}
    (hF : IsOrientationPreservingBoundary F) {h : PSL(2, ℝ)}
    (h0 : F (h • ((0 : ℝ) : OnePoint ℝ)) = h • ((0 : ℝ) : OnePoint ℝ))
    (hi : F (h • (∞ : OnePoint ℝ)) = h • (∞ : OnePoint ℝ)) :
    F '' boundaryRightHalfPlane h = boundaryRightHalfPlane h := by
  let G : OnePoint ℝ ≃ₜ OnePoint ℝ :=
    (pslOnePointHomeomorph h).trans (F.trans (pslOnePointHomeomorph h).symm)
  have hG : IsOrientationPreservingBoundary G :=
    isOrientationPreservingBoundary_trans (isOrientationPreservingBoundary_psl h)
      (isOrientationPreservingBoundary_trans hF
        (isOrientationPreservingBoundary_symm (isOrientationPreservingBoundary_psl h)))
  have hG0 : G ((0 : ℝ) : OnePoint ℝ) = ((0 : ℝ) : OnePoint ℝ) := by
    simp only [G, Homeomorph.trans_apply, pslOnePointHomeomorph_apply, h0]
    rw [← pslOnePointHomeomorph_apply h ((0 : ℝ) : OnePoint ℝ)]
    exact (pslOnePointHomeomorph h).symm_apply_apply ((0 : ℝ) : OnePoint ℝ)
  have hGi : G ∞ = ∞ := by
    simp only [G, Homeomorph.trans_apply, pslOnePointHomeomorph_apply, hi]
    rw [← pslOnePointHomeomorph_apply h ∞]
    exact (pslOnePointHomeomorph h).symm_apply_apply ∞
  have hGpos := (onePoint_homeomorph_strictMono_pos hG hG0 hGi).1
  have hGi_pos := (onePoint_homeomorph_strictMono_pos (isOrientationPreservingBoundary_symm hG)
    ((Equiv.symm_apply_eq G.toEquiv).mpr hG0.symm)
    ((Equiv.symm_apply_eq G.toEquiv).mpr hGi.symm)).1
  have himg1 : G '' boundaryRightHalfPlane 1 = boundaryRightHalfPlane 1 := by
    ext ξ; constructor
    · rintro ⟨η, hη, rfl⟩
      obtain ⟨x, hx, rfl⟩ := (mem_boundaryRightHalfPlane_one_iff η).mp hη
      obtain ⟨y, hy, hxy⟩ := hGpos x hx
      rw [hxy]; exact (mem_boundaryRightHalfPlane_one_iff _).mpr ⟨y, hy, rfl⟩
    · intro hξ
      obtain ⟨y, hy, rfl⟩ := (mem_boundaryRightHalfPlane_one_iff ξ).mp hξ
      obtain ⟨x, hx, hyx⟩ := hGi_pos y hy
      refine ⟨(x : OnePoint ℝ), (mem_boundaryRightHalfPlane_one_iff _).mpr ⟨x, hx, rfl⟩, ?_⟩
      change G.symm (y : OnePoint ℝ) = (x : OnePoint ℝ) at hyx
      calc G (x : OnePoint ℝ) = G (G.symm (y : OnePoint ℝ)) := by rw [← hyx]
        _ = (y : OnePoint ℝ) := G.apply_symm_apply _
  have hbh : boundaryRightHalfPlane h = pslOnePointHomeomorph h '' boundaryRightHalfPlane 1 := by
    ext ξ
    simp only [Set.mem_image, pslOnePointHomeomorph_apply, ← Set.mem_smul_set]
    rw [smul_boundaryRightHalfPlane, mul_one]
  rw [hbh, ← Set.image_comp]
  have hcomp : F ∘ pslOnePointHomeomorph h = pslOnePointHomeomorph h ∘ G := by
    ext η; simp [G, Function.comp_apply]
  rw [hcomp, Set.image_comp, himg1]

private lemma normSq_real_sub_eq {x m y : ℝ} :
    Complex.normSq (((x : ℝ) + y * Complex.I : ℂ) - (m : ℂ)) = (x - m) ^ 2 + y ^ 2 := by
  have h : ((x : ℂ) + (y : ℂ) * Complex.I - (m : ℂ)) =
      ((x - m : ℝ) : ℂ) + (y : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
    Complex.mul_im, zero_add]
  ring

private lemma onePoint_eq_infty_or_coe (ξ : OnePoint ℝ) :
    ξ = ∞ ∨ ∃ x : ℝ, ξ = (x : OnePoint ℝ) := by
  cases ξ with
  | infty => exact Or.inl rfl
  | coe x => exact Or.inr ⟨x, rfl⟩

/-- If `geodesicLine h₂` and `rightHalfPlane h₂` both lie inside `leftHalfPlane h₁`, and `h₁, h₂`
have disjoint ideal endpoints, then
`closure (boundaryRightHalfPlane h₂) ⊆ boundaryLeftHalfPlane h₁`. -/
theorem closure_boundaryRightHalfPlane_subset_boundaryLeftHalfPlane_of_disjoint
    {h₁ h₂ : PSL(2, ℝ)} (h_range : Set.range (geodesicLine h₂) ⊆ leftHalfPlane h₁)
    (h_right : rightHalfPlane h₂ ⊆ leftHalfPlane h₁)
    (h_disj : Disjoint ({h₁ • ((0 : ℝ) : OnePoint ℝ), h₁ • ∞} : Set (OnePoint ℝ))
      {h₂ • ((0 : ℝ) : OnePoint ℝ), h₂ • ∞}) :
    closure (boundaryRightHalfPlane h₂) ⊆ boundaryLeftHalfPlane h₁ := by
  let g := h₁⁻¹ * h₂
  have h1 : ∀ z : ℍ, 0 < sideForm g ↑z → z.re < 0 := fun z hz ↦ by
    have hzR : h₁ • z ∈ rightHalfPlane h₂ := by
      rw [← mul_inv_cancel_left h₁ h₂, ← smul_rightHalfPlane]
      exact Set.smul_mem_smul_set ((mem_rightHalfPlane_iff_sideForm_pos g z).mpr hz)
    have hzL := h_right hzR
    rw [← mul_one h₁, ← smul_leftHalfPlane, mul_one, Set.mem_smul_set_iff_inv_smul_mem,
      inv_smul_smul, mem_leftHalfPlane_iff, inv_one, one_smul] at hzL
    exact hzL
  have h2 : ∀ z : ℍ, sideForm g ↑z = 0 → z.re < 0 := fun z hz ↦ by
    have hzL : h₁ • z ∈ Set.range (geodesicLine h₂) := by
      rw [← mul_inv_cancel_left h₁ h₂, ← smul_range_geodesicLine]
      exact Set.smul_mem_smul_set ((mem_range_geodesicLine_iff_sideForm_eq_zero g z).mpr hz)
    have hzL' := h_range hzL
    rw [← mul_one h₁, ← smul_leftHalfPlane, mul_one, Set.mem_smul_set_iff_inv_smul_mem,
      inv_smul_smul, mem_leftHalfPlane_iff, inv_one, one_smul] at hzL'
    exact hzL'
  have hg_ne : ∀ {ξ η : OnePoint ℝ},
      ξ = ((0 : ℝ) : OnePoint ℝ) ∨ ξ = ∞ → η = ((0 : ℝ) : OnePoint ℝ) ∨ η = ∞ → g • ξ ≠ η := by
    intro ξ η hξ hη heq
    have hh : h₂ • ξ = h₁ • η := by
      have := congrArg (h₁ • ·) heq
      rwa [← mul_smul, mul_inv_cancel_left] at this
    exact Set.disjoint_left.mp h_disj
      (show h₁ • η ∈ ({h₁ • ((0 : ℝ) : OnePoint ℝ), h₁ • ∞} : Set (OnePoint ℝ)) by
        rcases hη with rfl | rfl <;> simp)
      (by rw [← hh]; rcases hξ with rfl | rfl <;> simp)
  have ⟨e₀, he₀0, hge₀⟩ : ∃ e₀ : ℝ, e₀ ≠ 0 ∧ g • ((0 : ℝ) : OnePoint ℝ) = (e₀ : OnePoint ℝ) := by
    rcases onePoint_eq_infty_or_coe (g • ((0 : ℝ) : OnePoint ℝ)) with h | ⟨e₀, h⟩
    · exact False.elim (hg_ne (Or.inl rfl) (Or.inr rfl) h)
    · exact ⟨e₀, fun h0 ↦ hg_ne (Or.inl rfl) (Or.inl rfl) (h.trans (by simp [h0])), h⟩
  have ⟨e₁, he₁0, hge₁⟩ : ∃ e₁ : ℝ, e₁ ≠ 0 ∧ g • (∞ : OnePoint ℝ) = (e₁ : OnePoint ℝ) := by
    rcases onePoint_eq_infty_or_coe (g • (∞ : OnePoint ℝ)) with h | ⟨e₁, h⟩
    · exact False.elim (hg_ne (Or.inr rfl) (Or.inr rfl) h)
    · exact ⟨e₁, fun h0 ↦ hg_ne (Or.inr rfl) (Or.inl rfl) (h.trans (by simp [h0])), h⟩
  have he01 : e₀ ≠ e₁ := fun heq ↦ OnePoint.coe_ne_infty 0
    (MulAction.injective g (hge₀.trans (heq ▸ hge₁.symm)))
  obtain ⟨κ, hκ, hsf⟩ := exists_sideForm_eq_of_smul_zero_of_smul_infty hge₀ hge₁
  let m := (e₀ + e₁) / 2
  let r := |e₁ - e₀| / 2
  have hr_pos : 0 < r := half_pos (abs_pos.mpr (sub_ne_zero.mpr he01.symm))
  have hm_add : m + r = max e₀ e₁ := by
    dsimp [m, r]; rcases le_total e₀ e₁ with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_right h]; ring
    · rw [abs_of_nonpos (sub_nonpos.mpr h), max_eq_left h]; ring
  have hmax_le : max e₀ e₁ ≤ 0 := by
    by_contra hmax; push Not at hmax
    let a := max 0 (m - r)
    have ha_lt : a < m + r := max_lt (hm_add ▸ hmax) (by linarith)
    let x := (a + (m + r)) / 2
    have hx_pos : 0 < x := by
      have ha0 : 0 ≤ a := le_max_left 0 _
      have hb0 : 0 < m + r := hm_add ▸ hmax
      dsimp only [x]; linarith
    have hx_dist : (x - m) ^ 2 < r ^ 2 := by
      have h1 : m - r < x := by
        have : m - r ≤ a := le_max_right 0 _
        dsimp only [x]; linarith
      have h2 : x < m + r := by dsimp only [x]; linarith
      nlinarith
    have hr_sq : r ^ 2 = ((e₁ - e₀) / 2) ^ 2 := by
      dsimp [r]; rw [div_pow, sq_abs, ← div_pow]
    let y := Real.sqrt (((e₁ - e₀) / 2) ^ 2 - (x - m) ^ 2)
    have hy_pos : 0 < y := Real.sqrt_pos.mpr (by linarith)
    let z : ℍ := ⟨(x : ℂ) + (y : ℂ) * Complex.I, by
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, mul_zero,
        Complex.I_im, mul_one, zero_add, add_zero]; exact hy_pos⟩
    have hns : Complex.normSq ((z : ℂ) - (m : ℂ)) = ((e₁ - e₀) / 2) ^ 2 := by
      have hz_coe : (z : ℂ) = (x : ℂ) + (y : ℂ) * Complex.I := rfl
      rw [hz_coe, normSq_real_sub_eq]
      dsimp [y]
      rw [Real.sq_sqrt (by linarith)]
      ring
    have hz0 : sideForm g ↑z = 0 := by rw [hsf ↑z, hns, sub_self, mul_zero]
    have hre := h2 z hz0
    have hz_re : z.re = x := by simp [z]
    linarith
  have he₀_neg : e₀ < 0 := lt_of_le_of_ne ((le_max_left e₀ e₁).trans hmax_le) he₀0
  have he₁_neg : e₁ < 0 := lt_of_le_of_ne ((le_max_right e₀ e₁).trans hmax_le) he₁0
  have he₀_lt_e₁ : e₀ < e₁ := by
    refine lt_of_le_of_ne (le_of_not_gt fun hlt ↦ ?_) he01
    let R := |e₁ - e₀| + 1
    have hR : 0 < R := by positivity
    let z : ℍ := ⟨(R : ℂ) * Complex.I, by simp [hR]⟩
    have hns : Complex.normSq ((z : ℂ) - (m : ℂ)) = m ^ 2 + R ^ 2 := by
      have hz_coe : (z : ℂ) = ((0 : ℝ) : ℂ) + (R : ℂ) * Complex.I := by simp [z]
      rw [hz_coe, normSq_real_sub_eq]
      ring
    have hlt_sq : ((e₁ - e₀) / 2) ^ 2 < m ^ 2 + R ^ 2 := by
      have h1 : ((e₁ - e₀) / 2) ^ 2 ≤ (e₁ - e₀) ^ 2 := by nlinarith
      have h2 : (e₁ - e₀) ^ 2 < R ^ 2 := by
        dsimp [R]; nlinarith [sq_abs (e₁ - e₀), abs_nonneg (e₁ - e₀)]
      nlinarith [sq_nonneg m]
    have hpos_sf : 0 < sideForm g ↑z := by
      rw [hsf ↑z, hns]
      exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hκ (sub_neg.mpr hlt)) (sub_neg.mpr hlt_sq)
    have hre := h1 z hpos_sf
    have hz_re : z.re = 0 := by simp [z]
    linarith
  have hgs0 : (g * TauCeti.pslS) • ((0 : ℝ) : OnePoint ℝ) = (e₁ : OnePoint ℝ) := by
    rw [mul_smul, pslS_smul_zero, hge₁]
  have hgsi : (g * TauCeti.pslS) • (∞ : OnePoint ℝ) = (e₀ : OnePoint ℝ) := by
    rw [mul_smul, pslS_smul_infty, hge₀]
  obtain ⟨κ', hκ', hsf'⟩ := exists_sideForm_eq_of_smul_zero_of_smul_infty hgs0 hgsi
  have hR_sub : boundaryRightHalfPlane g ⊆ boundaryLeftHalfPlane 1 := by
    intro ξ hξ
    rcases onePoint_eq_infty_or_coe ξ with rfl | ⟨x, rfl⟩
    · rw [boundaryRightHalfPlane_def, infty_mem_boundaryLeftHalfPlane_iff hgs0 hgsi] at hξ
      linarith
    · rw [boundaryRightHalfPlane_def, coe_mem_boundaryLeftHalfPlane_iff] at hξ
      have hx_neg : x < 0 := by
        by_contra hx0; push Not at hx0
        have hgt : ((e₀ - e₁) / 2) ^ 2 < (x - (e₁ + e₀) / 2) ^ 2 := by
          have hxe₁ : (e₁ - e₀) / 2 < x - (e₁ + e₀) / 2 := by linarith
          nlinarith
        have hns : Complex.normSq ((x : ℂ) - (((e₁ + e₀) / 2 : ℝ) : ℂ)) =
            (x - (e₁ + e₀) / 2) ^ 2 := by
          rw [← Complex.ofReal_sub, Complex.normSq_ofReal]; ring
        have hpos' : 0 < sideForm (g * TauCeti.pslS) ↑x := by
          rw [hsf' ↑x, hns]
          exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hκ' (sub_neg.mpr he₀_lt_e₁))
            (sub_neg.mpr hgt)
        linarith
      exact (mem_boundaryLeftHalfPlane_one_iff _).mpr ⟨x, hx_neg, rfl⟩
  have hcl_g : closure (boundaryRightHalfPlane g) ⊆ boundaryLeftHalfPlane 1 := by
    have hcomp_cl : IsClosed (boundaryLeftHalfPlane g)ᶜ :=
      (isOpen_boundaryLeftHalfPlane g).isClosed_compl
    have hsub_compl : boundaryRightHalfPlane g ⊆ (boundaryLeftHalfPlane g)ᶜ :=
      (disjoint_boundaryLeftHalfPlane_boundaryRightHalfPlane g).subset_compl_left
    have hcl_sub : closure (boundaryRightHalfPlane g) ⊆ (boundaryLeftHalfPlane g)ᶜ :=
      hcomp_cl.closure_subset_iff.mpr hsub_compl
    refine hcl_sub.trans fun ξ hξ ↦ ?_
    have hu := (Set.ext_iff.mp (boundaryLeftHalfPlane_union_boundaryRightHalfPlane g) ξ).mpr
      (Set.mem_univ _)
    rcases hu with (hL | hpt) | hR
    · exact absurd hL hξ
    · rcases hpt with rfl | rfl
      · exact (mem_boundaryLeftHalfPlane_one_iff _).mpr ⟨e₀, he₀_neg, hge₀⟩
      · exact (mem_boundaryLeftHalfPlane_one_iff _).mpr ⟨e₁, he₁_neg, hge₁⟩
    · exact hR_sub hR
  have h_eq : boundaryRightHalfPlane h₂ =
      pslOnePointHomeomorph h₁ '' boundaryRightHalfPlane g := by
    ext ξ
    simp only [Set.mem_image, pslOnePointHomeomorph_apply, ← Set.mem_smul_set]
    rw [smul_boundaryRightHalfPlane, mul_inv_cancel_left]
  rw [h_eq, ← (pslOnePointHomeomorph h₁).image_closure]
  rintro _ ⟨ξ, hξ, rfl⟩
  have hξ1 := hcl_g hξ
  have hsmL : h₁ • boundaryLeftHalfPlane 1 = boundaryLeftHalfPlane h₁ := by
    rw [smul_boundaryLeftHalfPlane, mul_one]
  rw [← hsmL, pslOnePointHomeomorph_apply]
  exact Set.smul_mem_smul_set hξ1

end BoundaryHalfPlanes

section TwistShears

/-- Hyperbolic twist shear of translation distance `t` along geodesic axis `h : PSL(2, ℝ)`. -/
def twistShear (h : PSL(2, ℝ)) (t : ℝ) : PSL(2, ℝ) :=
  h * ↑(Matrix.SpecialLinearGroup.dilation t) * h⁻¹

/-- Definitional unfolding of `twistShear`. -/
theorem twistShear_def (h : PSL(2, ℝ)) (t : ℝ) :
    twistShear h t = h * ↑(Matrix.SpecialLinearGroup.dilation t) * h⁻¹ := by rfl

/-- `twistShear h 0 = 1`. -/
@[simp]
theorem twistShear_zero (h : PSL(2, ℝ)) : twistShear h 0 = 1 := by
  simp [twistShear_def, Matrix.SpecialLinearGroup.dilation_zero]

/-- Additivity of `twistShear h` in the twist parameter. -/
theorem twistShear_add (h : PSL(2, ℝ)) (t₁ t₂ : ℝ) :
    twistShear h (t₁ + t₂) = twistShear h t₁ * twistShear h t₂ := by
  rw [twistShear_def, twistShear_def, twistShear_def, Matrix.SpecialLinearGroup.dilation_add,
    QuotientGroup.mk_mul]
  group

/-- Inversion of `twistShear h t`. -/
@[simp]
theorem twistShear_inv (h : PSL(2, ℝ)) (t : ℝ) : (twistShear h t)⁻¹ = twistShear h (-t) := by
  apply inv_eq_of_mul_eq_one_right
  rw [← twistShear_add, add_neg_cancel, twistShear_zero]

/-- Left `PSL(2, ℝ)` equivariance of `twistShear`. -/
theorem twistShear_mul_left (k h : PSL(2, ℝ)) (t : ℝ) :
    k * twistShear h t * k⁻¹ = twistShear (k * h) t := by
  simp only [twistShear_def, mul_inv_rev, mul_assoc]

/-- Action of `twistShear h t` on an ideal point `h • (x : OnePoint ℝ)`. -/
@[simp]
theorem twistShear_smul_coe (h : PSL(2, ℝ)) (t x : ℝ) :
    twistShear h t • (h • (x : OnePoint ℝ)) = h • ((Real.exp t * x : ℝ) : OnePoint ℝ) := by
  rw [twistShear_def, mul_assoc, mul_smul, mul_smul, inv_smul_smul, dilation_smul_coe]

/-- `twistShear h t` fixes `h • 0`. -/
theorem twistShear_smul_zero (h : PSL(2, ℝ)) (t : ℝ) :
    twistShear h t • (h • ((0 : ℝ) : OnePoint ℝ)) = h • ((0 : ℝ) : OnePoint ℝ) := by
  simp [twistShear_smul_coe]

/-- `twistShear h t` fixes `h • ∞`. -/
@[simp]
theorem twistShear_smul_infty (h : PSL(2, ℝ)) (t : ℝ) :
    twistShear h t • (h • (∞ : OnePoint ℝ)) = h • (∞ : OnePoint ℝ) := by
  rw [twistShear_def, mul_assoc, mul_smul, mul_smul, inv_smul_smul, dilation_smul_infty]

/-- Re-orienting the axis by `h * pslS` negates the twist shear parameter. -/
@[simp]
theorem twistShear_mul_pslS (h : PSL(2, ℝ)) (t : ℝ) :
    twistShear (h * TauCeti.pslS) t = twistShear h (-t) := by
  rw [twistShear_def, twistShear_def, mul_inv_rev,
    inv_eq_of_mul_eq_one_right TauCeti.pslS_mul_self]
  calc h * TauCeti.pslS * ↑(Matrix.SpecialLinearGroup.dilation t) * (TauCeti.pslS * h⁻¹)
      = h * (TauCeti.pslS * ↑(Matrix.SpecialLinearGroup.dilation t) * TauCeti.pslS) * h⁻¹ := by
        group
    _ = h * ↑(Matrix.SpecialLinearGroup.dilation (-t)) * h⁻¹ := by
        rw [pslS_mul_dilation_mul_pslS]

end TwistShears

end TeichmullerSpace

end Fuchsian
