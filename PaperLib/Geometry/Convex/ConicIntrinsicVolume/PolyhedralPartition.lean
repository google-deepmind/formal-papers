module

public import PaperLib.Optimization.Conic.FinitelyGenerated
public import PaperLib.Optimization.Conic.ProperCone
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Geometry.Convex.Cone.Face.Lattice
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Geometry.Convex.Cone.Face.Exposed
import TauCeti.Geometry.Convex.Cone.Face.Finite

/-!
# Polyhedral Cone Face Partition, Relative Interiors, Normal Cones, and Moreau Decomposition

This module develops the topological, linear-algebraic, measurable, and Hilbert-space partition
theory of the face lattice of a finitely generated pointed cone `P : PointedCone ℝ E` in a
finite-dimensional real inner product space `E`:

1. **Closedness and `ProperCone` promotion of faces**: building on `PointedCone.isClosed_of_fg` and
   `ProperCone.ofFG` (`PaperLib.Optimization.Conic.FinitelyGenerated`), every face of any closed
   cone (and in particular every face of a finitely generated cone) is closed and promotes to a
   `ProperCone ℝ E` (`PointedCone.IsFaceOf.isClosed`, `PointedCone.Face.fg`,
   `PointedCone.Face.isClosed`, `PointedCone.Face.toProperCone`).
2. **Span, relative interior, and normal cone of a face**: for each `F : P.Face`, its linear span
   `F.spanSubmodule`, pullback cone `F.inSpan hP : ProperCone ℝ F.spanSubmodule`, relative interior
   `F.relintInSpan` and `F.relint`, and the normal cone `ProperCone.normalCone P hP F` together with
   its subspace form `F.normalConeInOrth hP : Set F.spanSubmoduleᗮ`.
3. **Relative-interior and Moreau face partitions**: every face has nonempty relative interior
   (`PointedCone.Face.relintInSpan_nonempty`), distinct faces have disjoint relative interiors
   (`PointedCone.Face.relint_disjoint`), every `p ∈ P` lies in the relative interior of a unique
   face (`PointedCone.FG.existsUnique_face_mem_relint`), and every `z : E` projects orthogonally
   onto a unique face-normal pair `(F.relintInSpan, F.normalConeInOrth hP)` realizing
   `(ProperCone.ofFG P hP).proj z` and `(ProperCone.ofFG P hP).polar.proj z`
   (`PointedCone.FG.moreau_face_partition`).
4. **Measurability and positive-scaling invariance**: Borel measurability of `F.relintInSpan`,
   `F.relint`, and `F.normalConeInOrth hP`, positive-homogeneity invariance, and characterization of
   `0 ∈ F.relintInSpan` (unconditionally and under salience).
5. **Non-vacuity witnesses**: explicit verification of the Moreau face partition across faces of
   dimensions `0`, `1`, and `2` of `ProperCone.nonnegOrthant (Fin 2)`, plus a non-salient sharpness
   witness on `ProperCone.planarHalfspace`.

## Main declarations

- `PointedCone.IsFaceOf.isClosed`, `PointedCone.Face.fg`, `PointedCone.Face.isClosed`,
  `PointedCone.Face.toProperCone`, `ProperCone.ofFG_fg_nonnegOrthant`.
- `PointedCone.Face.spanSubmodule`, `PointedCone.Face.inSpan`, `PointedCone.Face.relintInSpan`,
  `PointedCone.Face.relint`, `ProperCone.normalCone`, `PointedCone.Face.normalConeInOrth`.
- `PointedCone.Face.relintInSpan_nonempty`, `PointedCone.Face.relint_subset`,
  `PointedCone.Face.le_of_mem_relint`, `PointedCone.Face.relint_disjoint`,
  `PointedCone.FG.existsUnique_face_mem_relint`, `PointedCone.FG.moreau_face_partition`.
- `PointedCone.Face.measurableSet_relintInSpan`, `PointedCone.Face.measurableSet_normalConeInOrth`,
  `PointedCone.Face.smul_mem_relintInSpan_iff`,
  `PointedCone.Face.zero_mem_relintInSpan_iff_spanSubmodule_eq_bot`,
  `PointedCone.Face.smul_mem_normalConeInOrth`.

## References

* Houshan Fu, Suijie Wang, *Log-Concavity of Conic Intrinsic Volumes*, arXiv:2607.17278 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set
open scoped InnerProductSpace

/-! ### 1. Closedness of faces of finitely generated cones -/

namespace PointedCone

section Closedness

private lemma span_preimage_coe_eq_top {E : Type*} [AddCommGroup E] [Module ℝ E]
    (C : PointedCone ℝ E) :
    Submodule.span ℝ ((Submodule.span ℝ (C : Set E)).subtype ⁻¹' (C : Set E)) = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨x, hx⟩ -
  induction hx using Submodule.span_induction with
  | mem y hy =>
    exact Submodule.subset_span hy
  | zero =>
    exact Submodule.zero_mem _
  | add y z _ _ ihy ihz =>
    exact Submodule.add_mem _ ihy ihz
  | smul a y _ ihy =>
    exact Submodule.smul_mem _ a ihy

private lemma interior_preimage_span_nonempty {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (C : PointedCone ℝ E) :
    (interior ((Submodule.span ℝ (C : Set E)).subtype ⁻¹' (C : Set E))).Nonempty := by
  let W : Submodule ℝ E := Submodule.span ℝ (C : Set E)
  have hconv : Convex ℝ (W.subtype ⁻¹' (C : Set E)) := C.convex.linear_preimage W.subtype
  have h0 : (0 : W) ∈ affineSpan ℝ (W.subtype ⁻¹' (C : Set E)) :=
    subset_affineSpan ℝ _ C.zero_mem
  rw [hconv.interior_nonempty_iff_affineSpan_eq_top, affineSpan_eq_span_of_zero_mem h0]
  exact congrArg Submodule.toAffineSubspace (span_preimage_coe_eq_top C)

section NormedFG
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Every face of a closed pointed cone in a finite-dimensional real normed space is closed. -/
theorem IsFaceOf.isClosed {P F : PointedCone ℝ E} (hP : IsClosed (P : Set E))
    (hF : F.IsFaceOf P) : IsClosed (F : Set E) := by
  rw [← closure_eq_iff_isClosed]
  refine Subset.antisymm (fun x hx ↦ ?_) subset_closure
  have hxP : x ∈ P := (hP.closure_subset_iff.mpr hF.le) hx
  let W : Submodule ℝ E := Submodule.span ℝ (F : Set E)
  have hWcl : IsClosed (W : Set E) := W.isClosed_of_finiteDimensional
  have hxW : x ∈ W := (hWcl.closure_subset_iff.mpr (Submodule.subset_span : (F : Set E) ⊆ W)) hx
  obtain ⟨y₀, hy₀⟩ := interior_preimage_span_nonempty F
  let xW : W := ⟨x, hxW⟩
  let γ : ℝ → W := fun t ↦ y₀ + t • (y₀ - xW)
  have hcont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have hnhds : ∀ᶠ t : ℝ in nhds 0, γ t ∈ interior (W.subtype ⁻¹' (F : Set E)) :=
    hcont.continuousAt.preimage_mem_nhds
      (by simpa [γ] using isOpen_interior.mem_nhds hy₀)
  obtain ⟨t, ht_int, ht_pos⟩ :=
    ((hnhds.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  replace ht_pos : 0 < t := mem_Ioi.mp ht_pos
  have hzF : (γ t : E) ∈ F := (interior_subset ht_int : γ t ∈ W.subtype ⁻¹' (F : Set E))
  have hyF : (y₀ : E) ∈ F := (interior_subset hy₀ : y₀ ∈ W.subtype ⁻¹' (F : Set E))
  have hsum : t • x + (γ t : E) = (1 + t) • (y₀ : E) := by
    change t • x + ((y₀ : E) + t • ((y₀ : E) - x)) = (1 + t) • (y₀ : E)
    rw [smul_sub, add_smul, one_smul]
    abel
  exact hF.mem_of_smul_add_mem hxP (hF.le hzF) ht_pos
    (hsum ▸ F.smul_mem (by positivity) hyF)

end NormedFG

section FaceFG
variable {R M : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]
  [AddCommGroup M] [Module R M]

/-- Every face of a finitely generated pointed cone is finitely generated. -/
theorem Face.fg {P : PointedCone R M} (hP : P.FG) (F : P.Face) : F.toPointedCone.FG := by
  classical
  obtain ⟨s, hs⟩ := hP
  have hEq := F.isFaceOf.eq_hull_inter_of_eq_hull hs.symm
  change Submodule.FG F.toSubmodule
  rw [hEq]
  exact Submodule.fg_span (s.finite_toSet.inter_of_left _)

end FaceFG

section FaceProper
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Every face of a finitely generated pointed cone in a finite-dimensional real normed space is
closed. -/
theorem Face.isClosed {P : PointedCone ℝ E} (hP : P.FG) (F : P.Face) : IsClosed (F : Set E) :=
  PointedCone.isClosed_of_fg (F.fg hP)

/-- Promotes a face `F : P.Face` of a finitely generated pointed cone to a `ProperCone ℝ E`. -/
def Face.toProperCone {P : PointedCone ℝ E} (hP : P.FG) (F : P.Face) : ProperCone ℝ E :=
  ProperCone.ofFG F.toPointedCone (F.fg hP)

/-- Definitional equality for `PointedCone.Face.toProperCone`. -/
lemma Face.toProperCone_def {P : PointedCone ℝ E} (hP : P.FG) (F : P.Face) :
    F.toProperCone hP = ProperCone.ofFG F.toPointedCone (F.fg hP) := rfl

/-- Underlying set coercion of `F.toProperCone hP` equals `(F : Set E)`. -/
@[simp, grind =] lemma Face.coe_toProperCone {P : PointedCone ℝ E} (hP : P.FG) (F : P.Face) :
    (F.toProperCone hP : Set E) = (F : Set E) := rfl

/-- Membership in `F.toProperCone hP` agrees with membership in `F`. -/
@[simp, grind =] lemma Face.mem_toProperCone {P : PointedCone ℝ E} (hP : P.FG) (F : P.Face)
    {x : E} : x ∈ F.toProperCone hP ↔ x ∈ F := .rfl

end FaceProper

end Closedness

/-! ### 2. Linear span, relative interior, and normal cone of a face -/

namespace Face

section SpanAndRelint
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : PointedCone ℝ E}

/-- The linear span of a face `F : P.Face` inside the ambient space `E`. -/
def spanSubmodule (F : P.Face) : Submodule ℝ E := Submodule.span ℝ (F : Set E)

/-- Definitional equality for `PointedCone.Face.spanSubmodule`. -/
lemma spanSubmodule_def (F : P.Face) : F.spanSubmodule = Submodule.span ℝ (F : Set E) := rfl

/-- Membership in `F.spanSubmodule` means membership in `Submodule.span ℝ (F : Set E)`. -/
@[simp, grind =] lemma mem_spanSubmodule_iff {F : P.Face} {x : E} :
    x ∈ F.spanSubmodule ↔ x ∈ Submodule.span ℝ (F : Set E) := .rfl

/-- Every face is contained in its linear span `F.spanSubmodule`. -/
theorem subset_spanSubmodule (F : P.Face) : (F : Set E) ⊆ F.spanSubmodule :=
  Submodule.subset_span

/-- Elements of `F` lie in `F.spanSubmodule`. -/
theorem mem_spanSubmodule_of_mem {F : P.Face} {x : E} (hx : x ∈ F) : x ∈ F.spanSubmodule :=
  Submodule.subset_span hx

/-- Taking linear span of faces is monotone. -/
theorem spanSubmodule_mono {F₁ F₂ : P.Face} (h : F₁ ≤ F₂) :
    F₁.spanSubmodule ≤ F₂.spanSubmodule :=
  Submodule.span_mono h

/-- Because `0 ∈ F`, the affine span of `F` agrees with `F.spanSubmodule`. -/
theorem affineSpan_eq_spanSubmodule (F : P.Face) :
    affineSpan ℝ (F : Set E) = F.spanSubmodule.toAffineSubspace :=
  affineSpan_eq_span_of_zero_mem (subset_affineSpan ℝ (F : Set E) F.toPointedCone.zero_mem)

/-- The relative interior of a face `F : P.Face`, realized as an open subset of
`F.spanSubmodule`. -/
def relintInSpan (F : P.Face) : Set F.spanSubmodule :=
  interior (F.spanSubmodule.subtype ⁻¹' (F : Set E))

/-- Definitional equality for `PointedCone.Face.relintInSpan`. -/
lemma relintInSpan_def (F : P.Face) :
    F.relintInSpan = interior (F.spanSubmodule.subtype ⁻¹' (F : Set E)) := rfl

/-- Membership characterization of `PointedCone.Face.relintInSpan`. -/
@[simp, grind =] lemma mem_relintInSpan_iff {F : P.Face} {x : F.spanSubmodule} :
    x ∈ F.relintInSpan ↔ x ∈ interior (F.spanSubmodule.subtype ⁻¹' (F : Set E)) := .rfl

/-- `F.relintInSpan` is contained in `F.spanSubmodule.subtype ⁻¹' (F : Set E)`. -/
theorem relintInSpan_subset (F : P.Face) :
    F.relintInSpan ⊆ F.spanSubmodule.subtype ⁻¹' (F : Set E) :=
  interior_subset

/-- Every element of `F.relintInSpan` coerces into `F`. -/
theorem coe_mem_of_mem_relintInSpan {F : P.Face} {x : F.spanSubmodule}
    (hx : x ∈ F.relintInSpan) : (x : E) ∈ F :=
  (interior_subset hx : x ∈ F.spanSubmodule.subtype ⁻¹' (F : Set E))

/-- `F.relintInSpan` is open in `F.spanSubmodule`. -/
theorem isOpen_relintInSpan (F : P.Face) : IsOpen F.relintInSpan := isOpen_interior

/-- `F.relintInSpan` is convex in `F.spanSubmodule`. -/
theorem convex_relintInSpan (F : P.Face) : Convex ℝ F.relintInSpan :=
  (F.toPointedCone.convex.linear_preimage F.spanSubmodule.subtype).interior

/-- The relative interior of a face `F : P.Face`, embedded in the ambient space `E`. -/
def relint (F : P.Face) : Set E := (↑) '' F.relintInSpan

/-- Definitional equality for `PointedCone.Face.relint`. -/
lemma relint_def (F : P.Face) : F.relint = (↑) '' F.relintInSpan := rfl

/-- Membership characterization of `PointedCone.Face.relint`. -/
@[simp, grind =] lemma mem_relint_iff {F : P.Face} {p : E} :
    p ∈ F.relint ↔ ∃ x ∈ F.relintInSpan, (x : E) = p := .rfl

/-- Subtype membership characterization of `PointedCone.Face.relint`. -/
theorem mem_relint_iff_subtype {F : P.Face} {p : E} :
    p ∈ F.relint ↔ ∃ hp : p ∈ F.spanSubmodule, (⟨p, hp⟩ : F.spanSubmodule) ∈ F.relintInSpan :=
  ⟨fun ⟨x, hx, hxp⟩ ↦ hxp ▸ ⟨x.property, hx⟩, fun ⟨hp, hxp⟩ ↦ ⟨⟨p, hp⟩, hxp, rfl⟩⟩

/-- Coercion of an element of `F.relintInSpan` belongs to `F.relint`. -/
theorem mem_relint_of_mem_relintInSpan {F : P.Face} {x : F.spanSubmodule}
    (hx : x ∈ F.relintInSpan) : (x : E) ∈ F.relint :=
  ⟨x, hx, rfl⟩

/-- The relative interior `F.relint` is contained in `F`. -/
theorem relint_subset (F : P.Face) : F.relint ⊆ (F : Set E) := by
  rintro p ⟨x, hx, rfl⟩
  exact F.coe_mem_of_mem_relintInSpan hx

/-- The relative interior `F.relint` is contained in `F.spanSubmodule`. -/
theorem relint_subset_spanSubmodule (F : P.Face) : F.relint ⊆ (F.spanSubmodule : Set E) := by
  rintro p ⟨x, _, rfl⟩
  exact x.property

section InSpan
variable [FiniteDimensional ℝ E]

/-- Pullback of a face `F : P.Face` to a `ProperCone ℝ F.spanSubmodule` along
`F.spanSubmodule.subtypeL`. -/
def inSpan (hP : P.FG) (F : P.Face) : ProperCone ℝ F.spanSubmodule :=
  (F.toProperCone hP).comap F.spanSubmodule.subtypeL

/-- Definitional equality for `PointedCone.Face.inSpan`. -/
lemma inSpan_def (hP : P.FG) (F : P.Face) :
    F.inSpan hP = (F.toProperCone hP).comap F.spanSubmodule.subtypeL := rfl

/-- Underlying set of `F.inSpan hP` inside `F.spanSubmodule`. -/
@[simp, grind =] lemma coe_inSpan (hP : P.FG) (F : P.Face) :
    (F.inSpan hP : Set F.spanSubmodule) = F.spanSubmodule.subtype ⁻¹' (F : Set E) := by
  rw [inSpan_def, ProperCone.coe_comap, Submodule.coe_subtypeL, Face.coe_toProperCone]

/-- Membership in `F.inSpan hP` means the coerced vector lies in `F`. -/
@[simp, grind =] lemma mem_inSpan_iff (hP : P.FG) {F : P.Face} {x : F.spanSubmodule} :
    x ∈ F.inSpan hP ↔ (x : E) ∈ F := by
  rw [← SetLike.mem_coe, coe_inSpan]; rfl

/-- `F.relintInSpan` equals the topological interior of `F.inSpan hP` in `F.spanSubmodule`. -/
theorem relintInSpan_eq_interior_inSpan (hP : P.FG) (F : P.Face) :
    F.relintInSpan = interior (F.inSpan hP : Set F.spanSubmodule) := by
  rw [relintInSpan_def, coe_inSpan]

end InSpan

end SpanAndRelint

end Face

end PointedCone

namespace ProperCone

section NormalCone
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The normal cone to a finitely generated cone `P : PointedCone ℝ E` along a face `F : P.Face`,
defined as the intersection of `(ProperCone.ofFG P hP).polar` with `F.spanSubmoduleᗮ`. -/
noncomputable def normalCone (P : PointedCone ℝ E) (hP : P.FG) (F : P.Face) : Set E :=
  ((ProperCone.ofFG P hP).polar : Set E) ∩ (F.spanSubmoduleᗮ : Set E)

/-- Definitional equality for `ProperCone.normalCone`. -/
lemma normalCone_def (P : PointedCone ℝ E) (hP : P.FG) (F : P.Face) :
    normalCone P hP F =
      ((ProperCone.ofFG P hP).polar : Set E) ∩ (F.spanSubmoduleᗮ : Set E) := rfl

/-- Membership characterization of `ProperCone.normalCone`. -/
@[simp, grind =] lemma mem_normalCone_iff {P : PointedCone ℝ E} {hP : P.FG} {F : P.Face} {y : E} :
    y ∈ normalCone P hP F ↔
      y ∈ (ProperCone.ofFG P hP).polar ∧ y ∈ F.spanSubmoduleᗮ := .rfl

/-- Inner-product characterization of `ProperCone.normalCone`: `y ∈ normalCone P hP F` iff
`⟪x, y⟫_ℝ ≤ 0` for all `x ∈ P` and `⟪x, y⟫_ℝ = 0` for all `x ∈ F`. -/
theorem mem_normalCone_iff_forall {P : PointedCone ℝ E} {hP : P.FG} {F : P.Face} {y : E} :
    y ∈ normalCone P hP F ↔ (∀ x ∈ P, ⟪x, y⟫_ℝ ≤ 0) ∧ (∀ x ∈ F, ⟪x, y⟫_ℝ = 0) := by
  rw [mem_normalCone_iff, mem_polar_iff]
  refine and_congr Iff.rfl ⟨fun hy x hx ↦ ?_, fun hy x hx ↦ ?_⟩
  · rw [real_inner_comm]
    exact (Submodule.mem_orthogonal' F.spanSubmodule y).mp hy x (F.mem_spanSubmodule_of_mem hx)
  · change x ∈ Submodule.span ℝ (F : Set E) at hx
    induction hx using Submodule.span_induction with
    | mem z hz => exact hy z hz
    | zero => simp
    | add a b _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
    | smul c a _ ha => rw [inner_smul_left, ha, mul_zero]

/-- `ProperCone.normalCone P hP F` is closed in `E`. -/
theorem isClosed_normalCone (P : PointedCone ℝ E) (hP : P.FG) (F : P.Face) :
    IsClosed (normalCone P hP F) :=
  (ProperCone.ofFG P hP).polar.isClosed.inter F.spanSubmoduleᗮ.isClosed_of_finiteDimensional

/-- `ProperCone.normalCone P hP F` is convex in `E`. -/
theorem convex_normalCone (P : PointedCone ℝ E) (hP : P.FG) (F : P.Face) :
    Convex ℝ (normalCone P hP F) :=
  (ProperCone.ofFG P hP).polar.convex.inter F.spanSubmoduleᗮ.convex

/-- `0` lies in `ProperCone.normalCone P hP F`. -/
theorem zero_mem_normalCone (P : PointedCone ℝ E) (hP : P.FG) (F : P.Face) :
    (0 : E) ∈ normalCone P hP F :=
  ⟨(ProperCone.ofFG P hP).polar.zero_mem, F.spanSubmoduleᗮ.zero_mem⟩

end NormalCone

end ProperCone

namespace PointedCone.Face

section NormalConeInOrth
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {P : PointedCone ℝ E}

/-- The normal cone to `P` along `F : P.Face` viewed inside the orthogonal subspace
`F.spanSubmoduleᗮ`. -/
noncomputable def normalConeInOrth (hP : P.FG) (F : P.Face) : Set F.spanSubmoduleᗮ :=
  F.spanSubmoduleᗮ.subtype ⁻¹' ((ProperCone.ofFG P hP).polar : Set E)

/-- Definitional equality for `PointedCone.Face.normalConeInOrth`. -/
lemma normalConeInOrth_def (hP : P.FG) (F : P.Face) :
    F.normalConeInOrth hP =
      F.spanSubmoduleᗮ.subtype ⁻¹' ((ProperCone.ofFG P hP).polar : Set E) := rfl

/-- Membership in `F.normalConeInOrth hP` means the coerced vector belongs to
`(ProperCone.ofFG P hP).polar`. -/
@[simp, grind =] lemma mem_normalConeInOrth_iff (hP : P.FG) {F : P.Face}
    {y : F.spanSubmoduleᗮ} :
    y ∈ F.normalConeInOrth hP ↔ (y : E) ∈ (ProperCone.ofFG P hP).polar := .rfl

/-- Membership in `F.normalConeInOrth hP` is equivalent to membership of `(y : E)` in
`ProperCone.normalCone P hP F`. -/
theorem mem_normalConeInOrth_iff_mem_normalCone (hP : P.FG) {F : P.Face}
    {y : F.spanSubmoduleᗮ} :
    y ∈ F.normalConeInOrth hP ↔ (y : E) ∈ ProperCone.normalCone P hP F :=
  ⟨fun hy ↦ ⟨hy, y.property⟩, fun hy ↦ hy.1⟩

/-- Inner-product characterization of `PointedCone.Face.normalConeInOrth`. -/
theorem mem_normalConeInOrth_iff_forall (hP : P.FG) {F : P.Face} {y : F.spanSubmoduleᗮ} :
    y ∈ F.normalConeInOrth hP ↔ ∀ x ∈ P, ⟪x, (y : E)⟫_ℝ ≤ 0 := by
  rw [mem_normalConeInOrth_iff, ProperCone.mem_polar_iff]; rfl

/-- The image of `F.normalConeInOrth hP` in `E` is `ProperCone.normalCone P hP F`. -/
theorem coe_image_normalConeInOrth (hP : P.FG) (F : P.Face) :
    ((↑) : F.spanSubmoduleᗮ → E) '' F.normalConeInOrth hP = ProperCone.normalCone P hP F := by
  ext y
  simp only [mem_image, mem_normalConeInOrth_iff, ProperCone.mem_normalCone_iff]
  exact ⟨fun ⟨w, hw, hwy⟩ ↦ hwy ▸ ⟨hw, w.property⟩, fun ⟨hw, hy⟩ ↦ ⟨⟨y, hy⟩, hw, rfl⟩⟩

/-- `F.normalConeInOrth hP` is closed in `F.spanSubmoduleᗮ`. -/
theorem isClosed_normalConeInOrth (hP : P.FG) (F : P.Face) : IsClosed (F.normalConeInOrth hP) :=
  (ProperCone.ofFG P hP).polar.isClosed.preimage F.spanSubmoduleᗮ.subtypeL.continuous

/-- `F.normalConeInOrth hP` is convex in `F.spanSubmoduleᗮ`. -/
theorem convex_normalConeInOrth (hP : P.FG) (F : P.Face) : Convex ℝ (F.normalConeInOrth hP) :=
  (ProperCone.ofFG P hP).polar.convex.linear_preimage F.spanSubmoduleᗮ.subtype

/-- `0` belongs to `F.normalConeInOrth hP`. -/
theorem zero_mem_normalConeInOrth (hP : P.FG) (F : P.Face) : (0 : F.spanSubmoduleᗮ) ∈
    F.normalConeInOrth hP :=
  (ProperCone.ofFG P hP).polar.zero_mem

end NormalConeInOrth

end PointedCone.Face

/-! ### 3. Key structural theorems: face partition and Moreau decomposition -/

namespace PointedCone

section PartitionTheorems

namespace Face

section FaceRelint
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If a face `F₂` meets the relative interior of `F₁`, then `F₁ ≤ F₂`. -/
theorem le_of_mem_relint {P : PointedCone ℝ E} {F₁ F₂ : P.Face} {p : E}
    (hp₁ : p ∈ F₁.relint) (hp₂ : p ∈ F₂) : F₁ ≤ F₂ := by
  obtain ⟨p₀, hp₀, rfl⟩ := hp₁
  intro q hq
  let q₀ : F₁.spanSubmodule := ⟨q, F₁.mem_spanSubmodule_of_mem hq⟩
  let γ : ℝ → F₁.spanSubmodule := fun t ↦ p₀ - t • q₀
  have hcont : Continuous γ := continuous_const.sub (continuous_id.smul continuous_const)
  have hnhds : ∀ᶠ t : ℝ in nhds 0, γ t ∈ F₁.relintInSpan :=
    hcont.continuousAt.preimage_mem_nhds
      (by simpa [γ] using F₁.isOpen_relintInSpan.mem_nhds hp₀)
  obtain ⟨ε, hε_rel, hε_pos⟩ :=
    ((hnhds.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  replace hε_pos : 0 < ε := mem_Ioi.mp hε_pos
  have hr₁ : (γ ε : E) ∈ F₁ := F₁.coe_mem_of_mem_relintInSpan hε_rel
  have hsum : ε • q + (γ ε : E) = (p₀ : E) := by
    change ε • q + ((p₀ : E) - ε • q) = (p₀ : E)
    abel
  exact F₂.isFaceOf.mem_of_smul_add_mem (F₁.isFaceOf.le hq) (F₁.isFaceOf.le hr₁) hε_pos
    (hsum ▸ hp₂)

/-- Distinct faces of a pointed cone have disjoint relative interiors. -/
theorem relint_disjoint {P : PointedCone ℝ E} {F₁ F₂ : P.Face} (hne : F₁ ≠ F₂) :
    Disjoint F₁.relint F₂.relint := by
  rw [Set.disjoint_left]
  intro p hp₁ hp₂
  exact hne (le_antisymm (le_of_mem_relint hp₁ (F₂.relint_subset hp₂))
    (le_of_mem_relint hp₂ (F₁.relint_subset hp₁)))

end FaceRelint

section FaceRelintNonempty
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Every face of a finitely generated cone has nonempty relative interior in its linear span. -/
theorem relintInSpan_nonempty {P : PointedCone ℝ E} (hP : P.FG) (F : P.Face) :
    F.relintInSpan.Nonempty := by
  rw [relintInSpan_eq_interior_inSpan hP]
  have h0 : (0 : F.spanSubmodule) ∈ affineSpan ℝ (F.inSpan hP : Set F.spanSubmodule) :=
    subset_affineSpan ℝ _ (F.inSpan hP).zero_mem
  rw [(F.inSpan hP).convex.interior_nonempty_iff_affineSpan_eq_top,
    affineSpan_eq_span_of_zero_mem h0, coe_inSpan]
  exact congrArg Submodule.toAffineSubspace (span_preimage_coe_eq_top F.toPointedCone)

/-- Every face of a finitely generated cone has nonempty relative interior in `E`. -/
theorem relint_nonempty {P : PointedCone ℝ E} (hP : P.FG) (F : P.Face) : F.relint.Nonempty :=
  (F.relintInSpan_nonempty hP).image _

end FaceRelintNonempty

end Face

namespace FG
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Every element of a finitely generated pointed cone lies in the relative interior of a unique
face. -/
theorem existsUnique_face_mem_relint {P : PointedCone ℝ E} (hP : P.FG) {p : E} (hp : p ∈ P) :
    ∃! F : P.Face, p ∈ F.relint := by
  let S : Set P.Face := {G : P.Face | p ∈ G}
  let F : P.Face := sInf S
  have hpF : p ∈ F := by
    change p ∈ P ⊓ sInf {K : PointedCone ℝ E | ∃ G : P.Face, G ∈ S ∧ G.toSubmodule = K}
    refine ⟨hp, ?_⟩
    exact Submodule.mem_sInf.mpr fun K ⟨G, hGS, hEq⟩ ↦ hEq ▸ hGS
  have hFrel : p ∈ F.relint := by
    refine F.mem_relint_of_mem_relintInSpan (x := ⟨p, F.mem_spanSubmodule_of_mem hpF⟩) ?_
    rw [Face.relintInSpan_eq_interior_inSpan hP]
    by_contra hnot
    rw [ProperCone.mem_interior_iff_forall_innerDual_pos] at hnot
    push Not at hnot
    obtain ⟨y₀, hy₀_dual, hy₀_ne, hy₀_le⟩ := hnot
    have hp₀_in : (⟨p, F.mem_spanSubmodule_of_mem hpF⟩ : F.spanSubmodule) ∈ F.inSpan hP :=
      (F.mem_inSpan_iff hP).mpr hpF
    have hy₀_ge : 0 ≤ ⟪(⟨p, F.mem_spanSubmodule_of_mem hpF⟩ : F.spanSubmodule), y₀⟫_ℝ :=
      hy₀_dual hp₀_in
    have hy₀_eq : ⟪(⟨p, F.mem_spanSubmodule_of_mem hpF⟩ : F.spanSubmodule), y₀⟫_ℝ = 0 :=
      le_antisymm hy₀_le hy₀_ge
    let ψ : Module.Dual ℝ E := (innerSL ℝ (y₀ : E) : E →ₗ[ℝ] ℝ)
    have hψ_nonneg : ∀ x ∈ F.toPointedCone, 0 ≤ ψ x := by
      intro x hx
      have hx_in : (⟨x, F.mem_spanSubmodule_of_mem hx⟩ : F.spanSubmodule) ∈ F.inSpan hP :=
        (F.mem_inSpan_iff hP).mpr hx
      have hnn := hy₀_dual hx_in
      simpa [ψ, real_inner_comm] using hnn
    let Gcone : PointedCone ℝ E := F.toPointedCone ⊓ PointedCone.ofSubmodule (LinearMap.ker ψ)
    have hGF : Gcone.IsFaceOf F.toPointedCone := PointedCone.isFaceOf_inf_ker hψ_nonneg
    let G : P.Face := ⟨Gcone, hGF.trans F.isFaceOf⟩
    have hpG : p ∈ G := by
      refine ⟨hpF, ?_⟩
      change ⟪(y₀ : E), p⟫_ℝ = 0
      rw [real_inner_comm]
      exact hy₀_eq
    have hFG : F ≤ G := sInf_le hpG
    have hy₀_orth : (y₀ : E) ∈ F.spanSubmoduleᗮ := by
      rw [Submodule.mem_orthogonal']
      intro x hxspan
      change x ∈ Submodule.span ℝ (F : Set E) at hxspan
      induction hxspan using Submodule.span_induction with
      | mem z hz =>
        have hzG : z ∈ G := hFG hz
        have hker : ψ z = 0 := hzG.2
        simpa [ψ] using hker
      | zero => simp
      | add a b _ _ ha hb => rw [inner_add_right, ha, hb, add_zero]
      | smul c a _ ha => rw [inner_smul_right, ha, mul_zero]
    have hy₀_zero : (y₀ : E) = 0 :=
      Submodule.disjoint_def.mp F.spanSubmodule.orthogonal_disjoint _ y₀.property hy₀_orth
    exact hy₀_ne (Subtype.ext hy₀_zero)
  refine ⟨F, hFrel, fun F' hF' ↦ ?_⟩
  by_contra hne
  exact (Face.relint_disjoint hne).notMem_of_mem_left hF' hFrel

private lemma moreau_pair_eq_proj {P : PointedCone ℝ E} (hP : P.FG) {F : P.Face} {z : E}
    (hp : F.spanSubmodule.orthogonalProjectionOnto z ∈ F.relintInSpan)
    (hq : F.spanSubmoduleᗮ.orthogonalProjectionOnto z ∈ F.normalConeInOrth hP) :
    (ProperCone.ofFG P hP).proj z = (F.spanSubmodule.orthogonalProjectionOnto z : E) ∧
      (ProperCone.ofFG P hP).polar.proj z = (F.spanSubmoduleᗮ.orthogonalProjectionOnto z : E) := by
  let p : E := (F.spanSubmodule.orthogonalProjectionOnto z : E)
  let q : E := (F.spanSubmoduleᗮ.orthogonalProjectionOnto z : E)
  have hp_mem : p ∈ ProperCone.ofFG P hP := F.isFaceOf.le (F.coe_mem_of_mem_relintInSpan hp)
  have hq_mem : q ∈ (ProperCone.ofFG P hP).polar := (F.mem_normalConeInOrth_iff hP).mp hq
  have horth : ⟪p, q⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal' F.spanSubmodule q).mp (Submodule.coe_mem _) p
      (Submodule.coe_mem _)
  have hsum : z = p + q := by
    have hq_val : q = z - p := by
      simp [p, q, Submodule.coe_orthogonalProjectionOnto_apply]
    rw [hq_val, add_sub_cancel]
  have hpair := ProperCone.eq_proj_and_polar_proj_iff.mpr ⟨hp_mem, hq_mem, horth, hsum⟩
  exact ⟨hpair.1.symm, hpair.2.symm⟩

/-- If the orthogonal projections of `z` onto `F.spanSubmodule` and `F.spanSubmoduleᗮ` lie in
`F.relintInSpan` and `F.normalConeInOrth hP`, then they equal `(ProperCone.ofFG P hP).proj z`. -/
theorem proj_eq_coe_orthogonalProjectionOnto {P : PointedCone ℝ E} (hP : P.FG) {F : P.Face}
    {z : E} (hp : F.spanSubmodule.orthogonalProjectionOnto z ∈ F.relintInSpan)
    (hq : F.spanSubmoduleᗮ.orthogonalProjectionOnto z ∈ F.normalConeInOrth hP) :
    (ProperCone.ofFG P hP).proj z = (F.spanSubmodule.orthogonalProjectionOnto z : E) :=
  (moreau_pair_eq_proj hP hp hq).1

/-- Companion polar-projection equality for `PointedCone.FG.proj_eq_coe_orthogonalProjectionOnto`.
-/
theorem polar_proj_eq_coe_orthogonalProjectionOnto {P : PointedCone ℝ E} (hP : P.FG) {F : P.Face}
    {z : E} (hp : F.spanSubmodule.orthogonalProjectionOnto z ∈ F.relintInSpan)
    (hq : F.spanSubmoduleᗮ.orthogonalProjectionOnto z ∈ F.normalConeInOrth hP) :
    (ProperCone.ofFG P hP).polar.proj z = (F.spanSubmoduleᗮ.orthogonalProjectionOnto z : E) :=
  (moreau_pair_eq_proj hP hp hq).2

/-- Bundle of the Moreau projection identities for any face satisfying the partition condition. -/
theorem moreau_face_partition_proj {P : PointedCone ℝ E} (hP : P.FG) {F : P.Face} {z : E}
    (hp : F.spanSubmodule.orthogonalProjectionOnto z ∈ F.relintInSpan)
    (hq : F.spanSubmoduleᗮ.orthogonalProjectionOnto z ∈ F.normalConeInOrth hP) :
    (ProperCone.ofFG P hP).proj z = (F.spanSubmodule.orthogonalProjectionOnto z : E) ∧
      (ProperCone.ofFG P hP).polar.proj z = (F.spanSubmoduleᗮ.orthogonalProjectionOnto z : E) :=
  moreau_pair_eq_proj hP hp hq

/-- **Moreau face partition** for a finitely generated pointed cone: every `z : E` projects
orthogonally onto `F.relintInSpan` and `F.normalConeInOrth hP` for a unique face `F : P.Face`. -/
theorem moreau_face_partition {P : PointedCone ℝ E} (hP : P.FG) (z : E) :
    ∃! F : P.Face,
      F.spanSubmodule.orthogonalProjectionOnto z ∈ F.relintInSpan ∧
        F.spanSubmoduleᗮ.orthogonalProjectionOnto z ∈ F.normalConeInOrth hP := by
  let p : E := (ProperCone.ofFG P hP).proj z
  let q : E := (ProperCone.ofFG P hP).polar.proj z
  have hpP : p ∈ P := (ProperCone.ofFG P hP).proj_mem z
  have hq_pol : q ∈ (ProperCone.ofFG P hP).polar := (ProperCone.ofFG P hP).polar.proj_mem z
  have horth : ⟪p, q⟫_ℝ = 0 := (ProperCone.ofFG P hP).inner_proj_polar_proj z
  have hsum : p + q = z := (ProperCone.ofFG P hP).add_polar_proj_eq_self z
  obtain ⟨F, hpF_rel, -⟩ := FG.existsUnique_face_mem_relint hP hpP
  let φ : Module.Dual ℝ E := -(innerSL ℝ q : E →ₗ[ℝ] ℝ)
  have hφ_nonneg : ∀ x ∈ P, 0 ≤ φ x := by
    intro x hx
    have hle := (ProperCone.mem_polar_iff.mp hq_pol) x hx
    change 0 ≤ -⟪q, x⟫_ℝ
    rw [real_inner_comm]
    exact neg_nonneg.mpr hle
  let G : P.Face := ⟨P ⊓ PointedCone.ofSubmodule (LinearMap.ker φ),
    PointedCone.isFaceOf_inf_ker hφ_nonneg⟩
  have hpG : p ∈ G := by
    refine ⟨hpP, ?_⟩
    change -⟪q, p⟫_ℝ = 0
    rw [real_inner_comm, horth, neg_zero]
  have hFG : F ≤ G := Face.le_of_mem_relint hpF_rel hpG
  have hq_orth : q ∈ F.spanSubmoduleᗮ := by
    rw [Submodule.mem_orthogonal']
    intro x hxspan
    change x ∈ Submodule.span ℝ (F : Set E) at hxspan
    induction hxspan using Submodule.span_induction with
    | mem w hw =>
      have hwG : w ∈ G := hFG hw
      have hker : φ w = 0 := hwG.2
      change -⟪q, w⟫_ℝ = 0 at hker
      exact neg_eq_zero.mp hker
    | zero => simp
    | add a b _ _ ha hb => rw [inner_add_right, ha, hb, add_zero]
    | smul c a _ ha => rw [inner_smul_right, ha, mul_zero]
  have hp_span : p ∈ F.spanSubmodule := F.relint_subset_spanSubmodule hpF_rel
  have hproj_p : F.spanSubmodule.orthogonalProjectionOnto z = ⟨p, hp_span⟩ := by
    ext
    rw [Submodule.coe_orthogonalProjectionOnto_apply]
    exact F.spanSubmodule.eq_starProjection_of_mem_orthogonal' hp_span hq_orth hsum.symm
  have hproj_q : F.spanSubmoduleᗮ.orthogonalProjectionOnto z = ⟨q, hq_orth⟩ := by
    ext
    rw [Submodule.coe_orthogonalProjectionOnto_apply, F.spanSubmodule.starProjection_orthogonal_val,
      ← Submodule.coe_orthogonalProjectionOnto_apply, hproj_p]
    exact (eq_sub_of_add_eq' hsum).symm
  refine ⟨F, ⟨?_, ?_⟩, fun F' ⟨hp', hq'⟩ ↦ ?_⟩
  · rw [hproj_p]
    exact (Face.mem_relint_iff_subtype.mp hpF_rel).2
  · rw [hproj_q]
    exact hq_pol
  · have hp_eq : p = (F'.spanSubmodule.orthogonalProjectionOnto z : E) :=
      FG.proj_eq_coe_orthogonalProjectionOnto hP hp' hq'
    have hpF' : p ∈ F'.relint := hp_eq ▸ F'.mem_relint_of_mem_relintInSpan hp'
    by_contra hne
    exact (Face.relint_disjoint hne).notMem_of_mem_left hpF' hpF_rel

/-- Characterization of the Moreau face region: `z` projects into `(F.relintInSpan,
F.normalConeInOrth hP)` if and only if `(ProperCone.ofFG P hP).proj z ∈ F.relint`. -/
theorem mem_relintInSpan_and_mem_normalConeInOrth_iff {P : PointedCone ℝ E} (hP : P.FG)
    (F : P.Face) (z : E) :
    (F.spanSubmodule.orthogonalProjectionOnto z ∈ F.relintInSpan ∧
      F.spanSubmoduleᗮ.orthogonalProjectionOnto z ∈ F.normalConeInOrth hP) ↔
      (ProperCone.ofFG P hP).proj z ∈ F.relint := by
  constructor
  · rintro ⟨hp, hq⟩
    rw [FG.proj_eq_coe_orthogonalProjectionOnto hP hp hq]
    exact F.mem_relint_of_mem_relintInSpan hp
  · intro hproj
    obtain ⟨F', hF', -⟩ := FG.moreau_face_partition hP z
    have hproj' : (ProperCone.ofFG P hP).proj z ∈ F'.relint := by
      rw [FG.proj_eq_coe_orthogonalProjectionOnto hP hF'.1 hF'.2]
      exact F'.mem_relint_of_mem_relintInSpan hF'.1
    have heq : F' = F := by
      by_contra hne
      exact (Face.relint_disjoint hne).notMem_of_mem_left hproj' hproj
    exact heq ▸ hF'

end FG

end PartitionTheorems

/-! ### 4. Measurability and positive-scaling cone invariance -/

section MeasurabilityAndScaling

namespace Face

section RelintScaling
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : PointedCone ℝ E}

/-- `F.relintInSpan` is Borel measurable in `F.spanSubmodule`. -/
theorem measurableSet_relintInSpan [MeasurableSpace E] [BorelSpace E] (F : P.Face) :
    MeasurableSet F.relintInSpan :=
  F.isOpen_relintInSpan.measurableSet

/-- `F.relint` is Borel measurable in `E`. -/
theorem measurableSet_relint [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (F : P.Face) : MeasurableSet F.relint := by
  obtain ⟨U, hUopen, hUeq⟩ := isOpen_induced_iff.mp F.isOpen_relintInSpan
  have himg : F.relint = (F.spanSubmodule : Set E) ∩ U := by
    ext p
    simp only [relint_def, mem_image, mem_inter_iff, SetLike.mem_coe]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hxU : x ∈ F.spanSubmodule.subtype ⁻¹' U := hUeq ▸ hx
      exact ⟨x.property, hxU⟩
    · rintro ⟨hp, hpU⟩
      exact ⟨⟨p, hp⟩, hUeq ▸ hpU, rfl⟩
  rw [himg]
  exact F.spanSubmodule.isClosed_of_finiteDimensional.measurableSet.inter hUopen.measurableSet

/-- Positive scalar multiplication preserves `F.relintInSpan`. -/
theorem smul_mem_relintInSpan_iff (F : P.Face) {c : ℝ} (hc : 0 < c)
    {x : F.spanSubmodule} : c • x ∈ F.relintInSpan ↔ x ∈ F.relintInSpan := by
  let e : F.spanSubmodule ≃ₜ F.spanSubmodule := Homeomorph.smulOfNeZero c hc.ne'
  have hpre : e ⁻¹' (F.spanSubmodule.subtype ⁻¹' (F : Set E)) =
      F.spanSubmodule.subtype ⁻¹' (F : Set E) := by
    ext y
    exact F.toPointedCone.smul_mem_iff hc
  change e x ∈ interior (F.spanSubmodule.subtype ⁻¹' (F : Set E)) ↔
    x ∈ interior (F.spanSubmodule.subtype ⁻¹' (F : Set E))
  rw [← mem_preimage, e.preimage_interior, hpre]

/-- Positive scalar multiplication preserves `F.relint`. -/
theorem smul_mem_relint_iff (F : P.Face) {c : ℝ} (hc : 0 < c) {p : E} :
    c • p ∈ F.relint ↔ p ∈ F.relint := by
  constructor
  · rintro ⟨x, hx, hxp⟩
    refine ⟨c⁻¹ • x, (F.smul_mem_relintInSpan_iff (inv_pos.mpr hc)).mpr hx, ?_⟩
    change c⁻¹ • (x : E) = p
    rw [hxp, inv_smul_smul₀ hc.ne']
  · rintro ⟨x, hx, rfl⟩
    exact ⟨c • x, (F.smul_mem_relintInSpan_iff hc).mpr hx, rfl⟩

/-- `0` lies in `F.relintInSpan` if and only if `(F : Set E) = F.spanSubmodule`. -/
theorem zero_mem_relintInSpan_iff_eq_spanSubmodule (F : P.Face) :
    (0 : F.spanSubmodule) ∈ F.relintInSpan ↔ (F : Set E) = (F.spanSubmodule : Set E) := by
  constructor
  · intro h0
    refine Subset.antisymm F.subset_spanSubmodule fun x hx ↦ ?_
    let xW : F.spanSubmodule := ⟨x, hx⟩
    let γ : ℝ → F.spanSubmodule := fun t ↦ t • xW
    have hcont : Continuous γ := continuous_id.smul continuous_const
    have hnhds : ∀ᶠ t : ℝ in nhds 0, γ t ∈ F.relintInSpan :=
      hcont.continuousAt.preimage_mem_nhds
        (by simpa [γ] using F.isOpen_relintInSpan.mem_nhds h0)
    obtain ⟨t, ht_rel, ht_pos⟩ :=
      ((hnhds.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    replace ht_pos : 0 < t := mem_Ioi.mp ht_pos
    have htx : t • x ∈ F := F.coe_mem_of_mem_relintInSpan ht_rel
    exact (F.toPointedCone.smul_mem_iff ht_pos).mp htx
  · intro hEq
    have hpre : F.spanSubmodule.subtype ⁻¹' (F : Set E) = Set.univ := by
      ext x
      simp only [mem_preimage, Submodule.coe_subtype, SetLike.mem_coe, mem_univ, iff_true]
      rw [← SetLike.mem_coe, hEq]
      exact x.property
    rw [relintInSpan_def, hpre, interior_univ]
    trivial

/-- When `P` is salient, `0 ∈ F.relintInSpan` if and only if `F.spanSubmodule = ⊥`. -/
theorem zero_mem_relintInSpan_iff_spanSubmodule_eq_bot {P : PointedCone ℝ E}
    (hsal : (P : ConvexCone ℝ E).Salient) (F : P.Face) :
    (0 : F.spanSubmodule) ∈ F.relintInSpan ↔ F.spanSubmodule = ⊥ := by
  rw [F.zero_mem_relintInSpan_iff_eq_spanSubmodule]
  constructor
  · intro hEq
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_bot]
    have hxF : x ∈ F := by rw [← SetLike.mem_coe, hEq]; exact hx
    have hnxF : -x ∈ F := by
      rw [← SetLike.mem_coe, hEq]; exact F.spanSubmodule.neg_mem hx
    by_contra hx0
    exact hsal x (F.isFaceOf.le hxF) hx0 (F.isFaceOf.le hnxF)
  · intro hbot
    ext x
    simp only [SetLike.mem_coe, hbot, Submodule.mem_bot]
    exact ⟨fun hx ↦ (Submodule.eq_bot_iff F.spanSubmodule).mp hbot x
        (F.mem_spanSubmodule_of_mem hx),
      fun hx ↦ hx ▸ F.toPointedCone.zero_mem⟩

/-- When `P` is salient, `0 ∈ F.relint` if and only if `F.spanSubmodule = ⊥`. -/
theorem zero_mem_relint_iff_spanSubmodule_eq_bot {P : PointedCone ℝ E}
    (hsal : (P : ConvexCone ℝ E).Salient) (F : P.Face) :
    (0 : E) ∈ F.relint ↔ F.spanSubmodule = ⊥ := by
  rw [← F.zero_mem_relintInSpan_iff_spanSubmodule_eq_bot hsal]
  exact ⟨fun ⟨x, hx, hx0⟩ ↦ by rwa [show x = 0 from Subtype.ext hx0] at hx,
    fun h0 ↦ ⟨0, h0, rfl⟩⟩

end RelintScaling

section NormalScaling
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {P : PointedCone ℝ E}

/-- `F.normalConeInOrth hP` is Borel measurable in `F.spanSubmoduleᗮ`. -/
theorem measurableSet_normalConeInOrth [MeasurableSpace E] [BorelSpace E] (hP : P.FG)
    (F : P.Face) : MeasurableSet (F.normalConeInOrth hP) :=
  (F.isClosed_normalConeInOrth hP).measurableSet

/-- Nonnegative scaling preserves `F.normalConeInOrth hP`. -/
theorem smul_mem_normalConeInOrth (hP : P.FG) (F : P.Face) {c : ℝ} (hc : 0 ≤ c)
    {y : F.spanSubmoduleᗮ} (hy : y ∈ F.normalConeInOrth hP) :
    c • y ∈ F.normalConeInOrth hP := by
  rw [F.mem_normalConeInOrth_iff hP] at hy ⊢
  exact (ProperCone.ofFG P hP).polar.smul_mem hy hc

/-- Positive scalar multiplication preserves `F.normalConeInOrth hP`. -/
theorem smul_mem_normalConeInOrth_iff (hP : P.FG) (F : P.Face) {c : ℝ} (hc : 0 < c)
    {y : F.spanSubmoduleᗮ} :
    c • y ∈ F.normalConeInOrth hP ↔ y ∈ F.normalConeInOrth hP :=
  ⟨fun hcy ↦ inv_smul_smul₀ hc.ne' y ▸
      F.smul_mem_normalConeInOrth hP (inv_pos.mpr hc).le hcy,
    fun hy ↦ F.smul_mem_normalConeInOrth hP hc.le hy⟩

end NormalScaling

end Face

end MeasurabilityAndScaling

end PointedCone

namespace ProperCone

section MeasurabilityAndScalingNormalCone
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- `ProperCone.normalCone P hP F` is Borel measurable in `E`. -/
theorem measurableSet_normalCone [MeasurableSpace E] [BorelSpace E] (P : PointedCone ℝ E)
    (hP : P.FG) (F : P.Face) : MeasurableSet (normalCone P hP F) :=
  (isClosed_normalCone P hP F).measurableSet

/-- Nonnegative scaling preserves `ProperCone.normalCone P hP F`. -/
theorem smul_mem_normalCone (P : PointedCone ℝ E) (hP : P.FG) (F : P.Face) {c : ℝ}
    (hc : 0 ≤ c) {y : E} (hy : y ∈ normalCone P hP F) : c • y ∈ normalCone P hP F :=
  ⟨(ProperCone.ofFG P hP).polar.smul_mem hy.1 hc, F.spanSubmoduleᗮ.smul_mem c hy.2⟩

/-- Positive scaling preserves `ProperCone.normalCone P hP F`. -/
theorem smul_mem_normalCone_iff (P : PointedCone ℝ E) (hP : P.FG) (F : P.Face) {c : ℝ}
    (hc : 0 < c) {y : E} : c • y ∈ normalCone P hP F ↔ y ∈ normalCone P hP F :=
  ⟨fun hcy ↦ inv_smul_smul₀ hc.ne' y ▸
      smul_mem_normalCone P hP F (inv_pos.mpr hc).le hcy,
    fun hy ↦ smul_mem_normalCone P hP F hc.le hy⟩

end MeasurabilityAndScalingNormalCone

end ProperCone

/-! ### 5. Non-vacuity witnesses on `EuclideanSpace ℝ (Fin 2)` -/

namespace ProperCone

section NonnegOrthantWitnesses

/-- For every finite index type `n`, the nonnegative orthant `ProperCone.nonnegOrthant n` has a
finitely generated underlying `PointedCone`, spanned by the standard coordinate unit vectors. -/
theorem fg_nonnegOrthant (n : Type*) [Finite n] :
    (nonnegOrthant n).toPointedCone.FG := by
  classical
  let _ := Fintype.ofFinite n
  refine ⟨Finset.univ.image (fun i : n ↦ EuclideanSpace.single i (1 : ℝ)), ?_⟩
  apply le_antisymm
  · change Submodule.span (Nonneg ℝ) _ ≤ _
    rw [Submodule.span_le]
    intro x hx k
    simp only [Finset.coe_image, Finset.coe_univ, image_univ, mem_range] at hx
    obtain ⟨i, rfl⟩ := hx
    by_cases hk : k = i
    · subst hk; simp
    · simp [hk]
  · intro x hx
    have hxsum : ∑ i : n, x.ofLp i • EuclideanSpace.single i (1 : ℝ) = x := by
      ext k
      simp [Pi.single_apply]
    rw [← hxsum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    change (⟨x.ofLp i, hx i⟩ : Nonneg ℝ) • EuclideanSpace.single i (1 : ℝ) ∈ _
    exact Submodule.smul_mem _ _ (PointedCone.subset_hull (by simp))

/-- Promoting `(nonnegOrthant n).toPointedCone` via `ProperCone.ofFG` recovers
`nonnegOrthant n`. -/
@[simp] theorem ofFG_fg_nonnegOrthant (n : Type*) [Fintype n] :
    ProperCone.ofFG (nonnegOrthant n).toPointedCone (fg_nonnegOrthant n) = nonnegOrthant n := by
  ext x; rfl

end NonnegOrthantWitnesses

end ProperCone

namespace PointedCone

section PlanarWitnesses

/-- The nonnegative horizontal ray face of `(ProperCone.nonnegOrthant (Fin 2)).toPointedCone`. -/
noncomputable def nonnegOrthantFin2FaceX :
    (ProperCone.nonnegOrthant (Fin 2)).toPointedCone.Face where
  toSubmodule :=
    (ProperCone.nonnegOrthant (Fin 2)).toPointedCone ⊓
      PointedCone.ofSubmodule
        (LinearMap.ker (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).toLinearMap)
  isFaceOf := by
    exact PointedCone.isFaceOf_inf_ker fun _ hx ↦ (ProperCone.mem_nonnegOrthant_iff.mp hx) 1

/-- Definitional equality for `PointedCone.nonnegOrthantFin2FaceX`. -/
lemma nonnegOrthantFin2FaceX_def :
    nonnegOrthantFin2FaceX.toPointedCone =
      (ProperCone.nonnegOrthant (Fin 2)).toPointedCone ⊓
        PointedCone.ofSubmodule
          (LinearMap.ker (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).toLinearMap) := rfl

/-- Membership in `PointedCone.nonnegOrthantFin2FaceX` means `0 ≤ x.ofLp 0` and `x.ofLp 1 = 0`. -/
@[simp, grind =] lemma mem_nonnegOrthantFin2FaceX_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ nonnegOrthantFin2FaceX ↔ 0 ≤ x.ofLp 0 ∧ x.ofLp 1 = 0 := by
  rw [← Face.mem_toPointedCone, nonnegOrthantFin2FaceX_def, Submodule.mem_inf,
    PointedCone.mem_ofSubmodule_iff, LinearMap.mem_ker]
  change ((∀ i, 0 ≤ x.ofLp i) ∧ x.ofLp 1 = 0) ↔ 0 ≤ x.ofLp 0 ∧ x.ofLp 1 = 0
  refine ⟨fun ⟨h0, h1⟩ ↦ ⟨h0 0, h1⟩, fun ⟨h0, h1⟩ ↦ ⟨fun i ↦ ?_, h1⟩⟩
  fin_cases i
  · exact h0
  · exact h1.ge

private lemma mem_polar_nonnegOrthantFin2_iff {y : EuclideanSpace ℝ (Fin 2)} :
    y ∈ (ProperCone.ofFG (ProperCone.nonnegOrthant (Fin 2)).toPointedCone
        (ProperCone.fg_nonnegOrthant (Fin 2))).polar ↔
      ∀ i : Fin 2, y.ofLp i ≤ 0 := by
  rw [ProperCone.ofFG_fg_nonnegOrthant, ProperCone.mem_polar_iff_neg_mem_innerDual,
    (ProperCone.isSelfDual_nonnegOrthant (Fin 2)).innerDual_eq, ProperCone.mem_nonnegOrthant_iff]
  simp only [WithLp.ofLp_neg, Pi.neg_apply, neg_nonneg]

private lemma mem_span_nonnegOrthantFin2FaceX_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ nonnegOrthantFin2FaceX.spanSubmodule ↔ x.ofLp 1 = 0 := by
  rw [Face.mem_spanSubmodule_iff]
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · induction hx using Submodule.span_induction with
    | mem y hy => exact (mem_nonnegOrthantFin2FaceX_iff.mp hy).2
    | zero => simp
    | add a b _ _ ha hb => simp [ha, hb]
    | smul c a _ ha => simp [ha]
  · have heq : x = x.ofLp 0 • !₂[(1 : ℝ), 0] := by
      ext i
      fin_cases i <;> simp [hx]
    have hmem : (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ∈ nonnegOrthantFin2FaceX :=
      mem_nonnegOrthantFin2FaceX_iff.mpr ⟨zero_le_one, by simp⟩
    rw [heq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span hmem)

private lemma mem_orth_span_nonnegOrthantFin2FaceX_iff {y : EuclideanSpace ℝ (Fin 2)} :
    y ∈ nonnegOrthantFin2FaceX.spanSubmoduleᗮ ↔ y.ofLp 0 = 0 := by
  rw [Submodule.mem_orthogonal']
  refine ⟨fun hy ↦ ?_, fun hy0 x hx ↦ ?_⟩
  · have h1 : (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ∈ nonnegOrthantFin2FaceX.spanSubmodule :=
      mem_span_nonnegOrthantFin2FaceX_iff.mpr (by simp)
    simpa [PiLp.inner_apply, Fin.sum_univ_two] using hy !₂[1, 0] h1
  · rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [hy0, mem_span_nonnegOrthantFin2FaceX_iff.mp hx]

/-- Witness on `EuclideanSpace ℝ (Fin 2)`: `!₂[1, 2]` projects under `moreau_face_partition` onto
the top `2`-dimensional face of the nonnegative orthant, with `proj = !₂[1, 2]` and
`polar.proj = 0`. -/
theorem moreau_face_partition_nonnegOrthantFin2_top :
    let P := (ProperCone.nonnegOrthant (Fin 2)).toPointedCone
    let hP := ProperCone.fg_nonnegOrthant (Fin 2)
    let F : P.Face := ⊤
    let z : EuclideanSpace ℝ (Fin 2) := !₂[1, 2]
    (F.spanSubmodule.orthogonalProjectionOnto z ∈ F.relintInSpan ∧
      F.spanSubmoduleᗮ.orthogonalProjectionOnto z ∈ F.normalConeInOrth hP) ∧
    (ProperCone.ofFG P hP).proj z = (F.spanSubmodule.orthogonalProjectionOnto z : _) ∧
    (ProperCone.ofFG P hP).polar.proj z = (F.spanSubmoduleᗮ.orthogonalProjectionOnto z : _) := by
  intro P hP F z
  have hspan : F.spanSubmodule = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x = x.ofLp 0 • !₂[(1 : ℝ), 0] + x.ofLp 1 • !₂[0, 1] := by
      ext i; fin_cases i <;> simp
    rw [hx]
    have h0 : (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ∈ F := fun i ↦ by
      fin_cases i <;> norm_num
    have h1 : (!₂[(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) ∈ F := fun i ↦ by
      fin_cases i <;> norm_num
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span h0))
      (Submodule.smul_mem _ _ (Submodule.subset_span h1))
  have hU : (F.spanSubmodule.subtype ⁻¹' (F : Set (EuclideanSpace ℝ (Fin 2)))) =
      F.spanSubmodule.subtype ⁻¹' (ProperCone.nonnegOrthant (Fin 2) : Set _) := rfl
  have hz_int : z ∈ interior (ProperCone.nonnegOrthant (Fin 2) : Set _) := by
    rw [ProperCone.mem_interior_nonnegOrthant_iff]
    intro i
    dsimp [z]
    fin_cases i <;> norm_num
  have hp_mem : F.spanSubmodule.orthogonalProjectionOnto z ∈ F.relintInSpan := by
    rw [Face.mem_relintInSpan_iff, hU]
    refine mem_interior.mpr ⟨F.spanSubmodule.subtype ⁻¹'
      interior (ProperCone.nonnegOrthant (Fin 2) : Set _),
      fun _ hw ↦ mem_preimage.mpr (interior_subset (mem_preimage.mp hw)),
      isOpen_interior.preimage F.spanSubmodule.subtypeL.continuous, ?_⟩
    change (F.spanSubmodule.orthogonalProjectionOnto z : EuclideanSpace ℝ (Fin 2)) ∈
      interior (ProperCone.nonnegOrthant (Fin 2) : Set _)
    rw [Submodule.coe_orthogonalProjectionOnto_apply,
      F.spanSubmodule.starProjection_eq_self_iff.mpr (hspan ▸ trivial)]
    exact hz_int
  have hq_mem : F.spanSubmoduleᗮ.orthogonalProjectionOnto z ∈ F.normalConeInOrth hP := by
    rw [Face.mem_normalConeInOrth_iff, Submodule.coe_orthogonalProjectionOnto_apply,
      F.spanSubmodule.starProjection_orthogonal_val,
      F.spanSubmodule.starProjection_eq_self_iff.mpr (hspan ▸ trivial), sub_self]
    exact (ProperCone.ofFG P hP).polar.zero_mem
  exact ⟨⟨hp_mem, hq_mem⟩, FG.moreau_face_partition_proj hP hp_mem hq_mem⟩

/-- Witness on `EuclideanSpace ℝ (Fin 2)`: `!₂[2, -3]` projects under `moreau_face_partition` onto
the `1`-dimensional horizontal ray face `nonnegOrthantFin2FaceX`, with `proj = !₂[2, 0]` and
`polar.proj = !₂[0, -3]`. -/
theorem moreau_face_partition_nonnegOrthantFin2_faceX :
    let P := (ProperCone.nonnegOrthant (Fin 2)).toPointedCone
    let hP := ProperCone.fg_nonnegOrthant (Fin 2)
    let z : EuclideanSpace ℝ (Fin 2) := !₂[2, -3]
    (nonnegOrthantFin2FaceX.spanSubmodule.orthogonalProjectionOnto z ∈
        nonnegOrthantFin2FaceX.relintInSpan ∧
      nonnegOrthantFin2FaceX.spanSubmoduleᗮ.orthogonalProjectionOnto z ∈
        nonnegOrthantFin2FaceX.normalConeInOrth hP) ∧
    (ProperCone.ofFG P hP).proj z = !₂[2, 0] ∧
    (ProperCone.ofFG P hP).polar.proj z = !₂[0, -3] := by
  intro P hP z
  have hp_mem_span : (!₂[(2 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ∈
      nonnegOrthantFin2FaceX.spanSubmodule :=
    mem_span_nonnegOrthantFin2FaceX_iff.mpr (by simp)
  have hq_mem_orth : (!₂[(0 : ℝ), -3] : EuclideanSpace ℝ (Fin 2)) ∈
      nonnegOrthantFin2FaceX.spanSubmoduleᗮ :=
    mem_orth_span_nonnegOrthantFin2FaceX_iff.mpr (by simp)
  have hsum : z = !₂[2, 0] + !₂[0, -3] := by
    ext i; fin_cases i <;> norm_num [z]
  have hproj_p : nonnegOrthantFin2FaceX.spanSubmodule.starProjection z = !₂[2, 0] :=
    nonnegOrthantFin2FaceX.spanSubmodule.eq_starProjection_of_mem_orthogonal'
      hp_mem_span hq_mem_orth hsum
  have hproj_q : nonnegOrthantFin2FaceX.spanSubmoduleᗮ.starProjection z = !₂[0, -3] := by
    rw [nonnegOrthantFin2FaceX.spanSubmodule.starProjection_orthogonal_val, hproj_p]
    ext i; fin_cases i <;> norm_num [z]
  have hp_rel : nonnegOrthantFin2FaceX.spanSubmodule.orthogonalProjectionOnto z ∈
      nonnegOrthantFin2FaceX.relintInSpan := by
    rw [Face.mem_relintInSpan_iff]
    refine mem_interior.mpr ⟨nonnegOrthantFin2FaceX.spanSubmodule.subtype ⁻¹' {x | 0 < x.ofLp 0},
      fun w hw ↦ mem_nonnegOrthantFin2FaceX_iff.mpr
        ⟨(mem_preimage.mp hw : 0 < (w : EuclideanSpace ℝ (Fin 2)).ofLp 0).le,
          mem_span_nonnegOrthantFin2FaceX_iff.mp w.property⟩,
      isOpen_Ioi.preimage ((PiLp.continuous_apply 2 _ 0).comp
        nonnegOrthantFin2FaceX.spanSubmodule.subtypeL.continuous), ?_⟩
    change (nonnegOrthantFin2FaceX.spanSubmodule.starProjection z).ofLp 0 > 0
    rw [hproj_p]; norm_num
  have hq_norm : nonnegOrthantFin2FaceX.spanSubmoduleᗮ.orthogonalProjectionOnto z ∈
      nonnegOrthantFin2FaceX.normalConeInOrth hP := by
    rw [Face.mem_normalConeInOrth_iff, Submodule.coe_orthogonalProjectionOnto_apply, hproj_q,
      mem_polar_nonnegOrthantFin2_iff]
    intro i; fin_cases i <;> norm_num
  have hproj := FG.moreau_face_partition_proj hP hp_rel hq_norm
  rw [Submodule.coe_orthogonalProjectionOnto_apply, hproj_p,
    Submodule.coe_orthogonalProjectionOnto_apply, hproj_q] at hproj
  exact ⟨⟨hp_rel, hq_norm⟩, hproj⟩

/-- Witness on `EuclideanSpace ℝ (Fin 2)`: `!₂[-1, -2]` projects under `moreau_face_partition` onto
the `0`-dimensional bottom face `⊥`, with `proj = 0` and `polar.proj = !₂[-1, -2]`. -/
theorem moreau_face_partition_nonnegOrthantFin2_bot :
    let P := (ProperCone.nonnegOrthant (Fin 2)).toPointedCone
    let hP := ProperCone.fg_nonnegOrthant (Fin 2)
    let F : P.Face := ⊥
    let z : EuclideanSpace ℝ (Fin 2) := !₂[-1, -2]
    (F.spanSubmodule.orthogonalProjectionOnto z ∈ F.relintInSpan ∧
      F.spanSubmoduleᗮ.orthogonalProjectionOnto z ∈ F.normalConeInOrth hP) ∧
    (ProperCone.ofFG P hP).proj z = 0 ∧
    (ProperCone.ofFG P hP).polar.proj z = z := by
  intro P hP F z
  have hsal : ((ProperCone.nonnegOrthant (Fin 2)).toPointedCone :
      ConvexCone ℝ (EuclideanSpace ℝ (Fin 2))).Salient :=
    ProperCone.isSalient_iff_salient_toConvexCone.mp
      (ProperCone.isRegular_nonnegOrthant (Fin 2)).isSalient
  have hFbot : F.toPointedCone = ⊥ := by
    change (⊥ : (ProperCone.nonnegOrthant (Fin 2)).toPointedCone.Face).toPointedCone = ⊥
    rw [Face.lineal_eq_bot]
    exact eq_bot_iff.mpr fun x ⟨hx, hnx⟩ ↦
      by_contra fun hx0 ↦ hsal x hx hx0 hnx
  have hspan_bot : F.spanSubmodule = ⊥ := by
    rw [Face.spanSubmodule_def, Submodule.span_eq_bot]
    intro x hx
    have hx' : x ∈ F.toPointedCone := hx
    rw [hFbot] at hx'
    exact hx'
  have hp_zero : (F.spanSubmodule.orthogonalProjectionOnto z : EuclideanSpace ℝ (Fin 2)) = 0 := by
    have hmem : (F.spanSubmodule.orthogonalProjectionOnto z : EuclideanSpace ℝ (Fin 2)) ∈
        (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) :=
      hspan_bot ▸ (F.spanSubmodule.orthogonalProjectionOnto z).property
    rwa [Submodule.mem_bot] at hmem
  have hp_rel : F.spanSubmodule.orthogonalProjectionOnto z ∈ F.relintInSpan := by
    have heq : F.spanSubmodule.orthogonalProjectionOnto z = 0 := Subtype.ext hp_zero
    rw [heq, F.zero_mem_relintInSpan_iff_spanSubmodule_eq_bot hsal]
    exact hspan_bot
  have hq_eq : (F.spanSubmoduleᗮ.orthogonalProjectionOnto z : EuclideanSpace ℝ (Fin 2)) = z := by
    rw [Submodule.coe_orthogonalProjectionOnto_apply, F.spanSubmodule.starProjection_orthogonal_val,
      ← Submodule.coe_orthogonalProjectionOnto_apply, hp_zero, sub_zero]
  have hq_norm : F.spanSubmoduleᗮ.orthogonalProjectionOnto z ∈ F.normalConeInOrth hP := by
    rw [Face.mem_normalConeInOrth_iff, hq_eq, mem_polar_nonnegOrthantFin2_iff]
    intro i
    dsimp [z]
    fin_cases i <;> norm_num
  have hproj := FG.moreau_face_partition_proj hP hp_rel hq_norm
  rw [hp_zero, hq_eq] at hproj
  exact ⟨⟨hp_rel, hq_norm⟩, hproj⟩

/-- Sharpness witness for salience in `zero_mem_relintInSpan_iff_spanSubmodule_eq_bot`: on the
non-salient half-plane `ProperCone.planarHalfspace`, the bottom face `⊥` (its vertical lineality
axis) has `0` in its relative interior while `F.spanSubmodule ≠ ⊥`. -/
theorem zero_mem_relintInSpan_planarHalfspace_bot_and_span_ne_bot :
    let P := ProperCone.planarHalfspace.toPointedCone
    let F : P.Face := ⊥
    (0 : F.spanSubmodule) ∈ F.relintInSpan ∧ F.spanSubmodule ≠ ⊥ := by
  intro P F
  have hmem_axis : (!₂[(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) ∈ F := by
    change (!₂[(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) ∈ (⊥ : P.Face).toPointedCone
    rw [Face.lineal_eq_bot]
    refine ⟨?_, ?_⟩ <;> (change (0 : ℝ) ≤ _; simp)
  refine ⟨?_, ?_⟩
  · rw [Face.zero_mem_relintInSpan_iff_eq_spanSubmodule]
    refine Subset.antisymm F.subset_spanSubmodule fun x hx ↦ ?_
    have h0 : ∀ y ∈ F, y.ofLp 0 = 0 := by
      intro y hy
      change y ∈ (⊥ : P.Face).toPointedCone at hy
      rw [Face.lineal_eq_bot] at hy
      have hy0 : 0 ≤ y.ofLp 0 := hy.1
      have hny0 : 0 ≤ (-y).ofLp 0 := hy.2
      simp only [WithLp.ofLp_neg, Pi.neg_apply, neg_nonneg] at hny0
      exact le_antisymm hny0 hy0
    have hx0 : x.ofLp 0 = 0 := by
      change x ∈ Submodule.span ℝ (F : Set (EuclideanSpace ℝ (Fin 2))) at hx
      induction hx using Submodule.span_induction with
      | mem y hy => exact h0 y hy
      | zero => simp
      | add a b _ _ ha hb => simp [ha, hb]
      | smul c a _ ha => simp [ha]
    change x ∈ (⊥ : P.Face).toPointedCone
    rw [Face.lineal_eq_bot]
    refine ⟨?_, ?_⟩
    · change (0 : ℝ) ≤ x.ofLp 0; exact hx0.ge
    · change (0 : ℝ) ≤ (-x).ofLp 0; simp [hx0]
  · intro hbot
    have h0 : (!₂[(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) = 0 :=
      (Submodule.eq_bot_iff F.spanSubmodule).mp hbot _ (F.mem_spanSubmodule_of_mem hmem_axis)
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) h0
    norm_num at hc

end PlanarWitnesses

end PointedCone
