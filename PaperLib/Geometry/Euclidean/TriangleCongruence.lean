module

public import PaperLib.Geometry.Euclidean.TwoDistance.Basic
public import PaperLib.Geometry.Polygon.SignedArea
public import Mathlib.Geometry.Euclidean.Congruence
public import Mathlib.Geometry.Euclidean.Projection

import Mathlib.Geometry.Euclidean.Volume.Triangle
import TauCeti.Analysis.InnerProductSpace.Gram.Rigidity

/-!
# Euclidean Isometry Extension, Planar Pair Symmetries, and Set-Level Triangle Congruence

Foundational bridge between metric congruence of indexed point families (`Congruent`), set-level
congruence of subsets (`Set.AreCongruent`), ambient Euclidean rigid motions (`P ≃ᵃⁱ[ℝ] P`), planar
rigid symmetries fixing or swapping a point pair, and three-point side-length multiset and area
invariants:

* **Witt isometry extension**: polarization (`Congruent.inner_vsub_eq`,
  `Congruent.iff_inner_vsub_eq`), ambient Euclidean affine isometric extension
  (`Congruent.exists_affineIsometryEquiv`, `Congruent.iff_exists_affineIsometryEquiv`), uniqueness
  on affinely spanning families, and subset extension
  `Set.AreCongruent.iff_exists_affineIsometryEquiv`.
* **Perpendicular bisectors and planar pair symmetries**: orthogonal-complement presentation
  `EuclideanGeometry.perpBisector_eq_mk_orthogonal`, general-dimension reflection product
  `EuclideanGeometry.reflection_affineSpan_pair_trans_reflection_perpBisector`, and the
  two-dimensional classifications `EuclideanGeometry.eq_refl_or_reflection_of_fixes_pair` and
  `EuclideanGeometry.eq_pointReflection_or_reflection_perpBisector_of_swaps_pair`.
* **Three-point set congruence, side-length multisets, and area invariance**:
  `Set.areCongruent_triple_iff_perm`, `Set.areCongruent_triple_iff_multiset_dist`,
  `Set.AreCongruent.volume_triangle_eq`, and planar unsigned area invariance
  `EuclideanGeometry.abs_areaForm_vsub_eq_of_areCongruent_triple` and
  `EuclideanGeometry.abs_stdPlaneOrientation_areaForm_sub_eq_of_areCongruent_triple`, plus planar
  $3$-$4$-$5$ vs. $3$-$5$-$\sqrt{34}$ witnesses.

## Main declarations

* `Congruent.inner_vsub_eq`, `Congruent.iff_inner_vsub_eq`, `Congruent.of_affineIsometry`,
  `Congruent.of_affineIsometryEquiv`, `Congruent.exists_affineIsometryEquiv`,
  `Congruent.iff_exists_affineIsometryEquiv`,
  `Congruent.existsUnique_affineIsometryEquiv_of_affineSpan_eq_top`.
* `Set.AreCongruent.of_congruent_range`, `Set.AreCongruent.exists_affineIsometryEquiv`,
  `Set.AreCongruent.iff_exists_affineIsometryEquiv`.
* `EuclideanGeometry.perpBisector_eq_mk_orthogonal`,
  `EuclideanGeometry.reflection_affineSpan_pair_left`,
  `EuclideanGeometry.reflection_affineSpan_pair_right`,
  `EuclideanGeometry.reflection_affineSpan_pair_trans_reflection_perpBisector`,
  `EuclideanGeometry.eq_refl_or_reflection_of_fixes_pair`,
  `EuclideanGeometry.fixes_pair_iff_eq_refl_or_reflection`,
  `EuclideanGeometry.eq_affinePointReflection_or_reflection_perpBisector_of_swaps_pair`,
  `EuclideanGeometry.eq_pointReflection_or_reflection_perpBisector_of_swaps_pair`,
  `EuclideanGeometry.swaps_pair_iff_eq_pointReflection_or_reflection_perpBisector`.
* `Congruent.exists_perm_fin_three_iff_multiset_dist`, `Set.areCongruent_triple_iff_perm`,
  `Set.areCongruent_triple_iff_multiset_dist`, `Set.AreCongruent.volume_triangle_eq`,
  `Set.AreCongruent.volume_triangle_eq_of_range`,
  `EuclideanGeometry.abs_areaForm_vsub_eq_of_areCongruent_triple`,
  `EuclideanGeometry.abs_stdPlaneOrientation_areaForm_sub_eq_of_areCongruent_triple`.
* `EuclideanGeometry.pythagoreanTripleA`, `EuclideanGeometry.pythagoreanTripleB`,
  `EuclideanGeometry.nonCongruentTripleC`,
  `EuclideanGeometry.areCongruent_pythagoreanTripleA_pythagoreanTripleB`,
  `EuclideanGeometry.exists_affineIsometryEquiv_pythagoreanTripleA_pythagoreanTripleB`,
  `EuclideanGeometry.not_areCongruent_pythagoreanTripleA_nonCongruentTripleC`.

## References

* Eyvindur A. Palsson, Edward Yu, *On Optimal Point Sets Determining Distinct Triangles*,
  arXiv:2308.13107 (2023) (source licensed under CC BY 4.0).
-/

public section

open AffineSubspace Module
open scoped Congruent RealInnerProductSpace

/-! ### Section 1: Witt Isometry Extension for Indexed Families and Subsets -/

namespace Congruent

section Polarization

variable {ι V₁ V₂ P₁ P₂ : Type*}
  [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [MetricSpace P₁] [NormedAddTorsor V₁ P₁]
  [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂] [MetricSpace P₂] [NormedAddTorsor V₂ P₂]

include V₁ V₂ in
/-- Polarization identity for congruent point families in Euclidean affine torsors: equal pairwise
distances preserve all displacement inner products relative to any index `k`. -/
theorem inner_vsub_eq {v₁ : ι → P₁} {v₂ : ι → P₂} (h : Congruent v₁ v₂) (i j k : ι) :
    ⟪v₁ i -ᵥ v₁ k, v₁ j -ᵥ v₁ k⟫ = ⟪v₂ i -ᵥ v₂ k, v₂ j -ᵥ v₂ k⟫ := by
  have hsub : ‖(v₁ i -ᵥ v₁ k) - (v₁ j -ᵥ v₁ k)‖ ^ 2 =
      ‖(v₂ i -ᵥ v₂ k) - (v₂ j -ᵥ v₂ k)‖ ^ 2 := by
    rw [vsub_sub_vsub_cancel_right, vsub_sub_vsub_cancel_right,
      ← dist_eq_norm_vsub V₁, ← dist_eq_norm_vsub V₂, h.dist_eq i j]
  have hi : ‖v₁ i -ᵥ v₁ k‖ ^ 2 = ‖v₂ i -ᵥ v₂ k‖ ^ 2 := by
    rw [← dist_eq_norm_vsub V₁, ← dist_eq_norm_vsub V₂, h.dist_eq i k]
  have hj : ‖v₁ j -ᵥ v₁ k‖ ^ 2 = ‖v₂ j -ᵥ v₂ k‖ ^ 2 := by
    rw [← dist_eq_norm_vsub V₁, ← dist_eq_norm_vsub V₂, h.dist_eq j k]
  rw [norm_sub_sq_real, norm_sub_sq_real] at hsub
  linarith

include V₁ V₂ in
/-- Two indexed families in Euclidean affine torsors are congruent if and only if their
displacement vectors from a chosen base index `i₀` have equal pairwise inner products. -/
theorem iff_inner_vsub_eq {v₁ : ι → P₁} {v₂ : ι → P₂} (i₀ : ι) :
    Congruent v₁ v₂ ↔
      ∀ i j : ι, ⟪v₁ i -ᵥ v₁ i₀, v₁ j -ᵥ v₁ i₀⟫ = ⟪v₂ i -ᵥ v₂ i₀, v₂ j -ᵥ v₂ i₀⟫ := by
  refine ⟨fun h i j ↦ h.inner_vsub_eq i j i₀, fun h ↦ congruent_iff_dist_eq.mpr fun i j ↦ ?_⟩
  have hsq : ‖(v₁ i -ᵥ v₁ i₀) - (v₁ j -ᵥ v₁ i₀)‖ ^ 2 =
      ‖(v₂ i -ᵥ v₂ i₀) - (v₂ j -ᵥ v₂ i₀)‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_sub_sq_real, ← real_inner_self_eq_norm_sq (v₁ i -ᵥ v₁ i₀),
      ← real_inner_self_eq_norm_sq (v₁ j -ᵥ v₁ i₀), ← real_inner_self_eq_norm_sq (v₂ i -ᵥ v₂ i₀),
      ← real_inner_self_eq_norm_sq (v₂ j -ᵥ v₂ i₀), h i i, h i j, h j j]
  rw [vsub_sub_vsub_cancel_right, vsub_sub_vsub_cancel_right,
    ← dist_eq_norm_vsub V₁, ← dist_eq_norm_vsub V₂] at hsq
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp hsq

include V₁ V₂ in
/-- Composing a point family with a Euclidean affine isometry yields a congruent family. -/
theorem of_affineIsometry (f : P₁ →ᵃⁱ[ℝ] P₂) (v : ι → P₁) : Congruent v (f ∘ v) :=
  Congruent.comp_right f.isometry (.refl v)

include V₁ V₂ in
/-- Composing a point family with a Euclidean affine isometric equivalence yields a congruent
family. -/
theorem of_affineIsometryEquiv (e : P₁ ≃ᵃⁱ[ℝ] P₂) (v : ι → P₁) : Congruent v (e ∘ v) :=
  of_affineIsometry e.toAffineIsometry v

private lemma eq_of_affineIsometryEquiv_apply_eq_of_affineSpan_eq_top
    {v₁ : ι → P₁} (hspan : affineSpan ℝ (Set.range v₁) = ⊤) {e₁ e₂ : P₁ ≃ᵃⁱ[ℝ] P₂}
    (h : ∀ i : ι, e₁ (v₁ i) = e₂ (v₁ i)) : e₁ = e₂ := by
  obtain ⟨_, ⟨i₀, rfl⟩⟩ := AffineSubspace.nonempty_of_affineSpan_eq_top ℝ V₁ P₁ hspan
  have hdir : Submodule.span ℝ (Set.range fun i : ι ↦ v₁ i -ᵥ v₁ i₀) = ⊤ := by
    have hd := congrArg AffineSubspace.direction hspan
    rwa [direction_affineSpan, vectorSpan_range_eq_span_range_vsub_right ℝ v₁ i₀,
      AffineSubspace.direction_top] at hd
  have hlin : ∀ u : V₁, e₁.linearIsometryEquiv u = e₂.linearIsometryEquiv u := fun u ↦ by
    refine Submodule.span_induction (fun w hw ↦ ?_) (by simp)
      (fun _ _ _ _ ih₁ ih₂ ↦ by rw [map_add, map_add, ih₁, ih₂])
      (fun r _ _ ih ↦ by rw [map_smul, map_smul, ih]) (hdir ▸ Submodule.mem_top : u ∈ _)
    obtain ⟨i, rfl⟩ := hw
    rw [e₁.map_vsub, e₂.map_vsub, h i, h i₀]
  ext x
  rw [← vsub_vadd x (v₁ i₀), e₁.map_vadd, e₂.map_vadd, hlin, h i₀]

end Polarization

section WittExtension

variable {ι V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

include V in
/-- **Euclidean Witt extension for indexed point families**: in a finite-dimensional Euclidean
affine space `P`, every congruence `Congruent v₁ v₂` extends to an ambient Euclidean affine
isometric equivalence `e : P ≃ᵃⁱ[ℝ] P` mapping `v₁ i` to `v₂ i` for all `i`. -/
theorem exists_affineIsometryEquiv {v₁ v₂ : ι → P} (h : Congruent v₁ v₂) :
    ∃ e : P ≃ᵃⁱ[ℝ] P, ∀ i : ι, e (v₁ i) = v₂ i := by
  by_cases hι : IsEmpty ι
  · exact ⟨AffineIsometryEquiv.refl ℝ P, fun i ↦ (hι.false i).elim⟩
  · obtain ⟨i₀⟩ := not_isEmpty_iff.mp hι
    obtain ⟨L, hL⟩ := TauCeti.exists_linearIsometryEquiv_of_inner_eq
      (v := fun i : ι ↦ v₁ i -ᵥ v₁ i₀) (w := fun i : ι ↦ v₂ i -ᵥ v₂ i₀)
      (fun i j ↦ h.inner_vsub_eq i j i₀)
    refine ⟨(AffineIsometryEquiv.vaddConst ℝ (v₁ i₀)).symm.trans
      (L.toAffineIsometryEquiv.trans (AffineIsometryEquiv.vaddConst ℝ (v₂ i₀))), fun i ↦ ?_⟩
    change L (v₁ i -ᵥ v₁ i₀) +ᵥ v₂ i₀ = v₂ i
    rw [hL i, vsub_vadd]

include V in
/-- Two indexed families in a finite-dimensional Euclidean affine space `P` are congruent if and
only if there exists an ambient Euclidean affine isometric equivalence sending `v₁` to `v₂`
pointwise. -/
theorem iff_exists_affineIsometryEquiv {v₁ v₂ : ι → P} :
    Congruent v₁ v₂ ↔ ∃ e : P ≃ᵃⁱ[ℝ] P, ∀ i : ι, e (v₁ i) = v₂ i :=
  ⟨exists_affineIsometryEquiv, fun ⟨e, he⟩ ↦ by
    simpa [Function.comp_def, he] using of_affineIsometryEquiv e v₁⟩

include V in
/-- When `v₁ : ι → P` affinely spans `P`, the ambient Euclidean affine isometric equivalence
realizing `Congruent v₁ v₂` is unique. -/
theorem existsUnique_affineIsometryEquiv_of_affineSpan_eq_top {v₁ v₂ : ι → P}
    (hspan : affineSpan ℝ (Set.range v₁) = ⊤) (h : Congruent v₁ v₂) :
    ∃! e : P ≃ᵃⁱ[ℝ] P, ∀ i : ι, e (v₁ i) = v₂ i := by
  obtain ⟨e, he⟩ := h.exists_affineIsometryEquiv
  exact ⟨e, he, fun e' he' ↦ eq_of_affineIsometryEquiv_apply_eq_of_affineSpan_eq_top hspan
    fun i ↦ (he' i).trans (he i).symm⟩

end WittExtension

end Congruent

namespace Set

section RangeCongruence

variable {E F : Type*} [MetricSpace E] [MetricSpace F]

/-- In metric spaces, congruent indexed families have congruent ranges as subsets. -/
theorem AreCongruent.of_congruent_range {ι : Type*} {v₁ : ι → E} {v₂ : ι → F}
    (h : Congruent v₁ v₂) : (Set.range v₁).AreCongruent (Set.range v₂) := by
  classical
  let f : Set.range v₁ → Set.range v₂ := fun x ↦ ⟨v₂ x.property.choose, ⟨x.property.choose, rfl⟩⟩
  let g : Set.range v₂ → Set.range v₁ := fun y ↦ ⟨v₁ y.property.choose, ⟨y.property.choose, rfl⟩⟩
  have hf_eq : ∀ (x : Set.range v₁) (i : ι), v₁ i = x.val → (f x).val = v₂ i := fun x i hi ↦
    dist_eq_zero.mp (by rw [← h.dist_eq x.property.choose i, x.property.choose_spec, hi, dist_self])
  have hg_eq : ∀ (y : Set.range v₂) (j : ι), v₂ j = y.val → (g y).val = v₁ j := fun y j hj ↦
    dist_eq_zero.mp (by rw [h.dist_eq y.property.choose j, y.property.choose_spec, hj, dist_self])
  refine ⟨⟨f, g, fun x ↦ Subtype.ext ((hg_eq
      (f x) x.property.choose rfl).trans x.property.choose_spec),
    fun y ↦ Subtype.ext ((hf_eq (g y) y.property.choose rfl).trans y.property.choose_spec)⟩,
    Congruent.of_dist_eq fun x₁ x₂ ↦ ?_⟩
  change dist x₁.val x₂.val = dist (f x₁).val (f x₂).val
  rw [hf_eq x₁ x₁.property.choose x₁.property.choose_spec, hf_eq x₂ x₂.property.choose
      x₂.property.choose_spec,
    ← h.dist_eq, x₁.property.choose_spec, x₂.property.choose_spec]

end RangeCongruence

section SubsetWittExtension

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

include V in
/-- **Euclidean Witt extension for subsets**: in a finite-dimensional Euclidean affine space `P`,
any two congruent subsets `X, Y ⊆ P` are related by an ambient Euclidean affine isometric
equivalence `e : P ≃ᵃⁱ[ℝ] P` with `e '' X = Y`. -/
theorem AreCongruent.exists_affineIsometryEquiv {X Y : Set P} (h : X.AreCongruent Y) :
    ∃ e : P ≃ᵃⁱ[ℝ] P, e '' X = Y := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨e, he⟩ := hφ.exists_affineIsometryEquiv
  refine ⟨e, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩; rw [he ⟨x, hx⟩]; exact (φ ⟨x, hx⟩).property
  · intro y hy
    exact ⟨(φ.symm ⟨y, hy⟩ : P), (φ.symm ⟨y, hy⟩).property,
      by rw [he (φ.symm ⟨y, hy⟩), φ.apply_symm_apply]⟩

include V in
/-- Two subsets of a finite-dimensional Euclidean affine space `P` are congruent if and only if
some ambient Euclidean affine isometric equivalence maps one onto the other. -/
theorem AreCongruent.iff_exists_affineIsometryEquiv {X Y : Set P} :
    X.AreCongruent Y ↔ ∃ e : P ≃ᵃⁱ[ℝ] P, e '' X = Y :=
  ⟨AreCongruent.exists_affineIsometryEquiv,
    fun ⟨e, he⟩ ↦ he ▸ AreCongruent.of_isometry e.isometry e.injective⟩

end SubsetWittExtension

end Set

/-! ### Section 2: Perpendicular Bisectors and Planar Pair Symmetries -/

namespace EuclideanGeometry

section GeneralDimension

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

include V in
/-- Orthogonal-complement presentation of `AffineSubspace.perpBisector`: the affine subspace
through `midpoint ℝ a b` with direction `(ℝ ∙ (b -ᵥ a))ᗮ`. -/
theorem perpBisector_eq_mk_orthogonal (a b : P) :
    perpBisector a b = AffineSubspace.mk' (midpoint ℝ a b) (ℝ ∙ (b -ᵥ a))ᗮ :=
  AffineSubspace.ext_of_direction_eq
    ((direction_perpBisector a b).trans (direction_mk' _ _).symm)
    ⟨midpoint ℝ a b, midpoint_mem_perpBisector a b, self_mem_mk' _ _⟩

include V in
/-- Orthogonal reflection across `affineSpan ℝ {a, b}` fixes `a`. -/
theorem reflection_affineSpan_pair_left (a b : P) :
    reflection (affineSpan ℝ ({a, b} : Set P)) a = a :=
  (reflection_eq_self_iff a).mpr (left_mem_affineSpan_pair ℝ a b)

include V in
/-- Orthogonal reflection across `affineSpan ℝ {a, b}` fixes `b`. -/
theorem reflection_affineSpan_pair_right (a b : P) :
    reflection (affineSpan ℝ ({a, b} : Set P)) b = b :=
  (reflection_eq_self_iff b).mpr (right_mem_affineSpan_pair ℝ a b)

private lemma direction_affineSpan_pair_eq_span_vsub (a b : P) :
    (affineSpan ℝ ({a, b} : Set P)).direction = (ℝ ∙ (b -ᵥ a)) := by
  rw [direction_affineSpan, vectorSpan_pair, ← neg_vsub_eq_vsub_rev b a]
  refine le_antisymm ?_ ?_ <;> rw [Submodule.span_singleton_le_iff_mem]
  · exact Submodule.neg_mem _ (Submodule.mem_span_singleton_self _)
  · simpa using Submodule.neg_mem _ (Submodule.mem_span_singleton_self (-(b -ᵥ a)))

include V in
/-- Composing reflection across `affineSpan ℝ {a, b}` with reflection across `perpBisector a b`
yields point reflection across `midpoint ℝ a b` in any Euclidean affine space. -/
theorem reflection_affineSpan_pair_trans_reflection_perpBisector (a b : P) :
    (reflection (affineSpan ℝ ({a, b} : Set P))).trans (reflection (perpBisector a b)) =
      AffineIsometryEquiv.pointReflection ℝ (midpoint ℝ a b) := by
  set m : P := midpoint ℝ a b
  have hm_span : m ∈ affineSpan ℝ ({a, b} : Set P) := by
    have hdir : m -ᵥ a ∈ (affineSpan ℝ ({a, b} : Set P)).direction := by
      rw [direction_affineSpan_pair_eq_span_vsub, midpoint_vsub_left, invOf_eq_inv]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    simpa [vsub_vadd] using vadd_mem_of_mem_direction hdir (left_mem_affineSpan_pair ℝ a b)
  have hm_perp : m ∈ perpBisector a b := midpoint_mem_perpBisector a b
  ext x
  change reflection (perpBisector a b) (reflection (affineSpan ℝ ({a, b} : Set P)) x) =
    (m -ᵥ x) +ᵥ m
  rw [reflection_apply_of_mem _ x hm_span, reflection_apply_of_mem _ _ hm_perp, vadd_vsub]
  set K : Submodule ℝ V := (affineSpan ℝ ({a, b} : Set P)).direction
  set N : Submodule ℝ V := (perpBisector a b).direction
  have hNK : N = Kᗮ := by
    rw [show N = (perpBisector a b).direction from rfl, direction_perpBisector,
      show K = (affineSpan ℝ ({a, b} : Set P)).direction from rfl,
      direction_affineSpan_pair_eq_span_vsub]
  have hcomp : ∀ w : V, N.reflection w = -K.reflection w := fun w ↦ by
    set w₁ : V := K.starProjection w
    set w₂ : V := w - w₁
    have hw : w = w₁ + w₂ := by simp [w₂]
    have hw₁_K : w₁ ∈ K := Submodule.starProjection_apply_mem K w
    have hw₂_orth : w₂ ∈ Kᗮ := K.sub_starProjection_mem_orthogonal w
    have hw₂_N : w₂ ∈ N := hNK ▸ hw₂_orth
    have hw₁_North : w₁ ∈ Nᗮ := hNK ▸ K.le_orthogonal_orthogonal hw₁_K
    conv_lhs => rw [hw]
    conv_rhs => rw [hw]
    rw [map_add, map_add, N.reflection_mem_subspace_orthogonalComplement_eq_neg hw₁_North,
      N.reflection_mem_subspace_eq_self hw₂_N, K.reflection_mem_subspace_eq_self hw₁_K,
      K.reflection_mem_subspace_orthogonalComplement_eq_neg hw₂_orth]
    abel
  rw [hcomp, Submodule.reflection_reflection, neg_vsub_eq_vsub_rev]

end GeneralDimension

section TwoDimensionalPair

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 2)]
  [MetricSpace P] [NormedAddTorsor V P]

include V in
/-- **Classification of planar rigid isometries fixing two distinct points**: in a
two-dimensional Euclidean affine plane, any `e : P ≃ᵃⁱ[ℝ] P` fixing `a ≠ b` is either the identity
or the orthogonal reflection across the affine line `affineSpan ℝ {a, b}`. -/
theorem eq_refl_or_reflection_of_fixes_pair {a b : P} (hab : a ≠ b) (e : P ≃ᵃⁱ[ℝ] P)
    (ha : e a = a) (hb : e b = b) :
    e = AffineIsometryEquiv.refl ℝ P ∨ e = reflection (affineSpan ℝ ({a, b} : Set P)) := by
  have : FiniteDimensional ℝ V := .of_fact_finrank_eq_two
  set u : V := b -ᵥ a
  have hu : u ≠ 0 := vsub_ne_zero.mpr hab.symm
  set s : AffineSubspace ℝ P := affineSpan ℝ ({a, b} : Set P)
  set K : Submodule ℝ V := s.direction
  have hK_eq : K = (ℝ ∙ u) := direction_affineSpan_pair_eq_span_vsub a b
  let L : V ≃ₗᵢ[ℝ] V := e.linearIsometryEquiv
  have hLu : L u = u := by
    change e.linearIsometryEquiv (b -ᵥ a) = b -ᵥ a; rw [e.map_vsub, ha, hb]
  have hLK : ∀ v ∈ K, L v = v := fun v hv ↦ by
    rw [hK_eq, Submodule.mem_span_singleton] at hv; obtain ⟨r, rfl⟩ := hv; rw [map_smul, hLu]
  have hL_orth : ∀ w ∈ Kᗮ, L w ∈ Kᗮ := fun w hw v hv ↦ by
    rw [← hLK v hv, L.inner_map_map]; exact hw v hv
  have hfin_orth : finrank ℝ Kᗮ = 1 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal K
    have hK_dim : finrank ℝ K = 1 := by rw [hK_eq, finrank_span_singleton hu]
    have hV_dim : finrank ℝ V = 2 := Fact.out
    omega
  obtain ⟨⟨n₀, hn₀_mem⟩, hn₀_ne, hn₀_span⟩ := finrank_eq_one_iff'.mp hfin_orth
  have hn₀_val_ne : n₀ ≠ 0 := fun h ↦ hn₀_ne (Subtype.ext h)
  obtain ⟨c, hc⟩ := hn₀_span ⟨L n₀, hL_orth n₀ hn₀_mem⟩
  have hLn₀ : L n₀ = c • n₀ := (congrArg Subtype.val hc).symm
  have hc_abs : |c| = 1 := by
    have hnorm : ‖L n₀‖ = ‖n₀‖ := L.norm_map n₀
    rw [hLn₀, norm_smul, Real.norm_eq_abs] at hnorm
    exact mul_right_cancel₀ (norm_ne_zero_iff.mpr hn₀_val_ne) (hnorm.trans (one_mul ‖n₀‖).symm)
  rcases abs_eq (by positivity : (0 : ℝ) ≤ 1) |>.mp hc_abs with rfl | rfl
  · left
    have hL_orth_id : ∀ w ∈ Kᗮ, L w = w := fun w hw ↦ by
      obtain ⟨r, hr⟩ := hn₀_span ⟨w, hw⟩
      have hw_eq : w = r • n₀ := (congrArg Subtype.val hr).symm
      rw [hw_eq, map_smul, hLn₀, one_smul]
    ext x
    rw [← vsub_vadd x a, e.map_vadd, ha]
    have hv : x -ᵥ a = K.starProjection (x -ᵥ a) + (x -ᵥ a - K.starProjection (x -ᵥ a)) := by
      abel
    have hLv : L (x -ᵥ a) = x -ᵥ a := by
      conv_lhs => rw [hv]
      rw [map_add, hLK _ (Submodule.starProjection_apply_mem K (x -ᵥ a)),
        hL_orth_id _ (K.sub_starProjection_mem_orthogonal (x -ᵥ a)), ← hv]
    simp [L, hLv]
  · right
    have hL_orth_neg : ∀ w ∈ Kᗮ, L w = -w := fun w hw ↦ by
      obtain ⟨r, hr⟩ := hn₀_span ⟨w, hw⟩
      have hw_eq : w = r • n₀ := (congrArg Subtype.val hr).symm
      rw [hw_eq, map_smul, hLn₀, neg_one_smul, smul_neg]
    ext x
    rw [reflection_apply_of_mem s x (left_mem_affineSpan_pair ℝ a b)]
    conv_lhs => rw [← vsub_vadd x a, e.map_vadd, ha]
    congr 1
    have hv : x -ᵥ a = K.starProjection (x -ᵥ a) + (x -ᵥ a - K.starProjection (x -ᵥ a)) := by
      abel
    have h1 := Submodule.starProjection_apply_mem K (x -ᵥ a)
    have h2 := K.sub_starProjection_mem_orthogonal (x -ᵥ a)
    calc
      L (x -ᵥ a)
        = L (K.starProjection (x -ᵥ a)) + L (x -ᵥ a - K.starProjection (x -ᵥ a)) := by
            conv_lhs => rw [hv]; exact map_add L _ _
      _ = K.starProjection (x -ᵥ a) - (x -ᵥ a - K.starProjection (x -ᵥ a)) := by
            rw [hLK _ h1, hL_orth_neg _ h2, ← sub_eq_add_neg]
      _ = 2 • K.starProjection (x -ᵥ a) - (x -ᵥ a) := by rw [two_smul]; abel
      _ = K.reflection (x -ᵥ a) := (Submodule.reflection_apply _).symm

include V in
/-- Bidirectional characterization of planar rigid isometries fixing distinct points `a ≠ b`. -/
theorem fixes_pair_iff_eq_refl_or_reflection {a b : P} (hab : a ≠ b) (e : P ≃ᵃⁱ[ℝ] P) :
    (e a = a ∧ e b = b) ↔
      e = AffineIsometryEquiv.refl ℝ P ∨ e = reflection (affineSpan ℝ ({a, b} : Set P)) := by
  refine ⟨fun ⟨ha, hb⟩ ↦ eq_refl_or_reflection_of_fixes_pair hab e ha hb, ?_⟩
  rintro (rfl | rfl)
  · exact ⟨rfl, rfl⟩
  · exact ⟨reflection_affineSpan_pair_left a b, reflection_affineSpan_pair_right a b⟩

include V in
/-- **Classification of planar rigid isometries swapping two distinct points** (bundled form): in
a two-dimensional Euclidean affine plane, any `e : P ≃ᵃⁱ[ℝ] P` swapping `a ≠ b` (`e a = b`,
`e b = a`) is either point reflection in `midpoint ℝ a b` or orthogonal reflection across
`perpBisector a b`. -/
theorem eq_affinePointReflection_or_reflection_perpBisector_of_swaps_pair {a b : P} (hab : a ≠ b)
    (e : P ≃ᵃⁱ[ℝ] P) (ha : e a = b) (hb : e b = a) :
    e = AffineIsometryEquiv.pointReflection ℝ (midpoint ℝ a b) ∨
      e = reflection (perpBisector a b) := by
  set r : P ≃ᵃⁱ[ℝ] P := reflection (perpBisector a b)
  have hfa : (e.trans r) a = a := by simp [r, ha]
  have hfb : (e.trans r) b = b := by simp [r, hb]
  rcases eq_refl_or_reflection_of_fixes_pair hab (e.trans r) hfa hfb with h | h
  · right; ext x; simpa [r] using congrArg r (DFunLike.congr_fun h x)
  · left
    rw [← reflection_affineSpan_pair_trans_reflection_perpBisector a b]
    ext x; simpa [r] using congrArg r (DFunLike.congr_fun h x)

include V in
/-- **Classification of planar rigid isometries swapping two distinct points**: in a
two-dimensional Euclidean affine plane, any `e : P ≃ᵃⁱ[ℝ] P` with `e a = b` and `e b = a`
(`a ≠ b`) coincides as a map with `Equiv.pointReflection (midpoint ℝ a b)` or equals
`reflection (perpBisector a b)`. -/
theorem eq_pointReflection_or_reflection_perpBisector_of_swaps_pair {a b : P} (hab : a ≠ b)
    (e : P ≃ᵃⁱ[ℝ] P) (ha : e a = b) (hb : e b = a) :
    (e : P → P) = Equiv.pointReflection (midpoint ℝ a b) ∨ e = reflection (perpBisector a b) :=
  (eq_affinePointReflection_or_reflection_perpBisector_of_swaps_pair hab e ha hb).imp_left
    fun h ↦ by subst h; rfl

include V in
/-- Bidirectional characterization of planar rigid isometries swapping two distinct points. -/
theorem swaps_pair_iff_eq_pointReflection_or_reflection_perpBisector {a b : P} (hab : a ≠ b)
    (e : P ≃ᵃⁱ[ℝ] P) :
    (e a = b ∧ e b = a) ↔
      e = AffineIsometryEquiv.pointReflection ℝ (midpoint ℝ a b) ∨
        e = reflection (perpBisector a b) := by
  refine ⟨fun ⟨ha, hb⟩ ↦
    eq_affinePointReflection_or_reflection_perpBisector_of_swaps_pair hab e ha hb, ?_⟩
  rintro (rfl | rfl)
  · exact ⟨AffineIsometryEquiv.pointReflection_midpoint_left a b,
      AffineIsometryEquiv.pointReflection_midpoint_right a b⟩
  · exact ⟨reflection_perpBisector_left a b, reflection_perpBisector_right b a⟩

end TwoDimensionalPair

end EuclideanGeometry

/-! ### Section 3: Three-Point Set Congruence, Side-Length Multisets, and Triangle Area -/

namespace Congruent

private lemma fin_three_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> simp

private lemma multiset_pair_eq_iff {α : Type*} {a b x y : α} :
    ({a, b} : Multiset α) = {x, y} ↔ (a = x ∧ b = y) ∨ (a = y ∧ b = x) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have h' : (a ::ₘ {b} : Multiset α) = x ::ₘ {y} := by simpa [Multiset.insert_eq_cons] using h
    have ha : a ∈ (x ::ₘ {y} : Multiset α) := h' ▸ Multiset.mem_cons_self a {b}
    rcases Multiset.mem_cons.mp ha with rfl | ha'
    · exact Or.inl ⟨rfl, Multiset.singleton_inj.mp ((Multiset.cons_inj_right a).mp h')⟩
    · have hay : a = y := Multiset.mem_singleton.mp ha'
      have hswap : (x ::ₘ {y} : Multiset α) = y ::ₘ {x} := by
        simp only [← Multiset.singleton_add]; ac_rfl
      rw [hay] at h' ⊢
      exact Or.inr
        ⟨rfl, Multiset.singleton_inj.mp ((Multiset.cons_inj_right y).mp (h'.trans hswap))⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl

private lemma multiset_triple_eq_iff {α : Type*} {a b c x y z : α} :
    ({a, b, c} : Multiset α) = {x, y, z} ↔
      (a = x ∧ b = y ∧ c = z) ∨ (a = x ∧ b = z ∧ c = y) ∨
      (a = y ∧ b = x ∧ c = z) ∨ (a = y ∧ b = z ∧ c = x) ∨
      (a = z ∧ b = x ∧ c = y) ∨ (a = z ∧ b = y ∧ c = x) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have h' : (a ::ₘ {b, c} : Multiset α) = x ::ₘ y ::ₘ {z} := by
      simpa only [Multiset.insert_eq_cons] using h
    have ha : a ∈ (x ::ₘ y ::ₘ {z} : Multiset α) := h' ▸ Multiset.mem_cons_self a _
    simp only [Multiset.mem_cons, Multiset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · rcases multiset_pair_eq_iff.mp ((Multiset.cons_inj_right a).mp h') with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
    · have hs : (x ::ₘ a ::ₘ {z} : Multiset α) = a ::ₘ {x, z} := by
        simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl
      rcases multiset_pair_eq_iff.mp ((Multiset.cons_inj_right a).mp (h'.trans hs)) with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
    · have hs : (x ::ₘ y ::ₘ {a} : Multiset α) = a ::ₘ {x, y} := by
        simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl
      rcases multiset_pair_eq_iff.mp ((Multiset.cons_inj_right a).mp (h'.trans hs)) with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · rfl
    all_goals simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl

private lemma congruent_perm_of_dist_edges {E F : Type*} [PseudoMetricSpace E]
    [PseudoMetricSpace F] {a b c : E} {a' b' c' : F} (σ : Equiv.Perm (Fin 3))
    (h01 : dist a b = dist (![a', b', c'] (σ 0)) (![a', b', c'] (σ 1)))
    (h12 : dist b c = dist (![a', b', c'] (σ 1)) (![a', b', c'] (σ 2)))
    (h20 : dist c a = dist (![a', b', c'] (σ 2)) (![a', b', c'] (σ 0))) :
    Congruent ![a, b, c] (![a', b', c'] ∘ σ) := by
  refine Congruent.of_dist_eq fun i j ↦ ?_
  rcases fin_three_cases i with rfl | rfl | rfl <;>
    rcases fin_three_cases j with rfl | rfl | rfl <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Function.comp_apply,
      dist_self]
  · exact h01
  · rw [dist_comm a c, h20, dist_comm]
  · rw [dist_comm b a, h01, dist_comm]
  · exact h12
  · exact h20
  · rw [dist_comm c b, h12, dist_comm]

/-- Two triples of points in pseudo-metric spaces are congruent up to a permutation of `Fin 3` if
and only if their multisets of three side lengths coincide. -/
theorem exists_perm_fin_three_iff_multiset_dist {E F : Type*} [PseudoMetricSpace E]
    [PseudoMetricSpace F] {a b c : E} {a' b' c' : F} :
    (∃ σ : Equiv.Perm (Fin 3), Congruent ![a, b, c] (![a', b', c'] ∘ σ)) ↔
      ({dist a b, dist b c, dist c a} : Multiset ℝ) =
        {dist a' b', dist b' c', dist c' a'} := by
  rw [multiset_triple_eq_iff]
  refine ⟨fun ⟨σ, hσ⟩ ↦ ?_, ?_⟩
  · have hab : dist a b = dist (![a', b', c'] (σ 0)) (![a', b', c'] (σ 1)) := hσ.dist_eq 0 1
    have hbc : dist b c = dist (![a', b', c'] (σ 1)) (![a', b', c'] (σ 2)) := hσ.dist_eq 1 2
    have hca : dist c a = dist (![a', b', c'] (σ 2)) (![a', b', c'] (σ 0)) := hσ.dist_eq 2 0
    have h01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
    have h02 : σ 0 ≠ σ 2 := σ.injective.ne (by decide)
    have h12 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
    rcases fin_three_cases (σ 0) with hi₀ | hi₀ | hi₀ <;>
      rcases fin_three_cases (σ 1) with hi₁ | hi₁ | hi₁ <;>
      rcases fin_three_cases (σ 2) with hi₂ | hi₂ | hi₂
    all_goals rw [hi₀, hi₁] at hab h01; rw [hi₁, hi₂] at hbc h12; rw [hi₂, hi₀] at hca h02
    all_goals try contradiction
    · exact Or.inl ⟨hab, hbc, hca⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨hab.trans (dist_comm _ _), hbc.trans (dist_comm _ _), hca.trans (dist_comm _ _)⟩))))
    · exact Or.inr (Or.inl
        ⟨hab.trans (dist_comm _ _), hbc.trans (dist_comm _ _), hca.trans (dist_comm _ _)⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hab, hbc, hca⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hab, hbc, hca⟩))))
    · exact Or.inr (Or.inr (Or.inl
        ⟨hab.trans (dist_comm _ _), hbc.trans (dist_comm _ _), hca.trans (dist_comm _ _)⟩))
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
      ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · exact ⟨1, congruent_perm_of_dist_edges 1 h1 h2 h3⟩
    · let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
      have hs : σ 0 = 1 ∧ σ 1 = 0 ∧ σ 2 = 2 := by decide
      exact ⟨σ, congruent_perm_of_dist_edges σ
        (by rw [hs.1, hs.2.1]; exact h1.trans (dist_comm _ _))
        (by rw [hs.2.1, hs.2.2]; exact h2.trans (dist_comm _ _))
        (by rw [hs.2.2, hs.1]; exact h3.trans (dist_comm _ _))⟩
    · let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 2
      have hs : σ 0 = 2 ∧ σ 1 = 1 ∧ σ 2 = 0 := by decide
      exact ⟨σ, congruent_perm_of_dist_edges σ
        (by rw [hs.1, hs.2.1]; exact h1.trans (dist_comm _ _))
        (by rw [hs.2.1, hs.2.2]; exact h2.trans (dist_comm _ _))
        (by rw [hs.2.2, hs.1]; exact h3.trans (dist_comm _ _))⟩
    · let σ : Equiv.Perm (Fin 3) := (Equiv.swap 0 1).trans (Equiv.swap 0 2)
      have hs : σ 0 = 1 ∧ σ 1 = 2 ∧ σ 2 = 0 := by decide
      exact ⟨σ, congruent_perm_of_dist_edges σ
        (by rw [hs.1, hs.2.1]; exact h1)
        (by rw [hs.2.1, hs.2.2]; exact h2)
        (by rw [hs.2.2, hs.1]; exact h3)⟩
    · let σ : Equiv.Perm (Fin 3) := (Equiv.swap 0 2).trans (Equiv.swap 0 1)
      have hs : σ 0 = 2 ∧ σ 1 = 0 ∧ σ 2 = 1 := by decide
      exact ⟨σ, congruent_perm_of_dist_edges σ
        (by rw [hs.1, hs.2.1]; exact h1)
        (by rw [hs.2.1, hs.2.2]; exact h2)
        (by rw [hs.2.2, hs.1]; exact h3)⟩
    · let σ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
      have hs : σ 0 = 0 ∧ σ 1 = 2 ∧ σ 2 = 1 := by decide
      exact ⟨σ, congruent_perm_of_dist_edges σ
        (by rw [hs.1, hs.2.1]; exact h1.trans (dist_comm _ _))
        (by rw [hs.2.1, hs.2.2]; exact h2.trans (dist_comm _ _))
        (by rw [hs.2.2, hs.1]; exact h3.trans (dist_comm _ _))⟩

end Congruent

namespace Set

section TripleCongruence

variable {E F : Type*} [MetricSpace E] [MetricSpace F]

private lemma range_fin_three {X : Type*} (a b c : X) :
    Set.range ![a, b, c] = ({a, b, c} : Set X) := by
  ext x
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨i, rfl⟩; fin_cases i <;> simp
  · rintro (rfl | rfl | rfl)
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]

private lemma multiset_dist_dup_pair {X : Type*} [PseudoMetricSpace X] {u v x y z : X}
    (hset : ({x, y, z} : Set X) = {u, v}) :
    ({dist x y, dist y z, dist z x} : Multiset ℝ) = {0, dist u v, dist u v} := by
  have hmem := Set.ext_iff.mp hset
  have hx : x = u ∨ x = v := by simpa using (hmem x).mp (by simp)
  have hy : y = u ∨ y = v := by simpa using (hmem y).mp (by simp)
  have hz : z = u ∨ z = v := by simpa using (hmem z).mp (by simp)
  have hu : u = x ∨ u = y ∨ u = z := by simpa using (hmem u).mpr (by simp)
  have hv : v = x ∨ v = y ∨ v = z := by simpa using (hmem v).mpr (by simp)
  rcases hx with hxu | hxv <;> rcases hy with hyu | hyv <;> rcases hz with hzu | hzv
  · rcases hv with hvx | hvy | hvz
    · have hvu : v = u := hvx.trans hxu; simp [hxu, hyu, hzu, hvu]
    · have hvu : v = u := hvy.trans hyu; simp [hxu, hyu, hzu, hvu]
    · have hvu : v = u := hvz.trans hzu; simp [hxu, hyu, hzu, hvu]
  · rw [hxu, hyu, hzv]
    simp only [dist_self, dist_comm v u, Multiset.insert_eq_cons, ← Multiset.singleton_add]
  · rw [hxu, hyv, hzu]
    simp only [dist_self, dist_comm v u, Multiset.insert_eq_cons, ← Multiset.singleton_add]
    ac_rfl
  · rw [hxu, hyv, hzv]
    simp only [dist_self, dist_comm v u, Multiset.insert_eq_cons, ← Multiset.singleton_add]
    ac_rfl
  · rw [hxv, hyu, hzu]
    simp only [dist_self, dist_comm v u, Multiset.insert_eq_cons, ← Multiset.singleton_add]
    ac_rfl
  · rw [hxv, hyu, hzv]
    simp only [dist_self, dist_comm v u, Multiset.insert_eq_cons, ← Multiset.singleton_add]
    ac_rfl
  · rw [hxv, hyv, hzu]
    simp only [dist_self, dist_comm v u, Multiset.insert_eq_cons, ← Multiset.singleton_add]
  · rcases hu with hux | huy | huz
    · have huv : u = v := hux.trans hxv; simp [hxv, hyv, hzv, huv]
    · have huv : u = v := huy.trans hyv; simp [hxv, hyv, hzv, huv]
    · have huv : u = v := huz.trans hzv; simp [hxv, hyv, hzv, huv]

private lemma areCongruent_dup_multiset_eq {u v : E} {a' b' c' : F}
    (h : ({u, v} : Set E).AreCongruent {a', b', c'}) :
    ({0, dist u v, dist u v} : Multiset ℝ) = {dist a' b', dist b' c', dist c' a'} := by
  obtain ⟨φ, hφ⟩ := h
  let u₀ : ({u, v} : Set E) := ⟨u, by simp⟩
  let v₀ : ({u, v} : Set E) := ⟨v, by simp⟩
  have hd : dist u v = dist (φ u₀).val (φ v₀).val := hφ.dist_eq u₀ v₀
  have hset : ({a', b', c'} : Set F) = {(φ u₀).val, (φ v₀).val} := by
    ext z
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun hz ↦ ?_, ?_⟩
    · have hz' : z ∈ ({a', b', c'} : Set F) := by simpa using hz
      rcases (φ.symm ⟨z, hz'⟩).property with h1 | h2
      · left
        have heq := congrArg φ (Subtype.ext h1 : φ.symm ⟨z, hz'⟩ = u₀)
        simpa using congrArg Subtype.val heq
      · right
        have heq := congrArg φ (Subtype.ext (Set.mem_singleton_iff.mp h2) : φ.symm ⟨z, hz'⟩ = v₀)
        simpa using congrArg Subtype.val heq
    · rintro (rfl | rfl)
      · have hmem := (φ u₀).property
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
        exact hmem
      · have hmem := (φ v₀).property
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
        exact hmem
  rw [hd, (multiset_dist_dup_pair hset).symm]

/-- **Three-point set congruence via vertex permutations**: in any metric spaces `E` and `F`, two
three-element set expressions `{a, b, c}` and `{a', b', c'}` are congruent (including when points
coincide) if and only if some permutation of `Fin 3` makes `![a, b, c]` congruent to
`![a', b', c'] ∘ σ`. -/
theorem areCongruent_triple_iff_perm {a b c : E} {a' b' c' : F} :
    ({a, b, c} : Set E).AreCongruent {a', b', c'} ↔
      ∃ σ : Equiv.Perm (Fin 3), Congruent ![a, b, c] (![a', b', c'] ∘ σ) := by
  refine ⟨fun h ↦ ?_, fun ⟨σ, hσ⟩ ↦ ?_⟩
  · by_cases hab : a = b
    · subst hab
      have hset : ({a, a, c} : Set E) = {a, c} := by ext; simp
      exact Congruent.exists_perm_fin_three_iff_multiset_dist.mpr
        ((multiset_dist_dup_pair hset).trans (areCongruent_dup_multiset_eq (hset ▸ h)))
    · by_cases hbc : b = c
      · subst hbc
        have hset : ({a, b, b} : Set E) = {a, b} := by ext; simp
        exact Congruent.exists_perm_fin_three_iff_multiset_dist.mpr
          ((multiset_dist_dup_pair hset).trans (areCongruent_dup_multiset_eq (hset ▸ h)))
      · by_cases hac : a = c
        · subst hac
          have hset : ({a, b, a} : Set E) = {a, b} := by ext; simp [or_comm]
          exact Congruent.exists_perm_fin_three_iff_multiset_dist.mpr
            ((multiset_dist_dup_pair hset).trans (areCongruent_dup_multiset_eq (hset ▸ h)))
        · obtain ⟨φ, hφ⟩ := h
          let u : Fin 3 → ({a, b, c} : Set E) := ![⟨a, by simp⟩, ⟨b, by simp⟩, ⟨c, by simp⟩]
          have hu_inj : Function.Injective u := fun i j hij ↦ by
            have hv := congrArg Subtype.val hij
            fin_cases i <;> fin_cases j <;> simp_all [u]
          have hu_surj : Function.Surjective u := by
            rintro ⟨z, hz⟩
            rcases (by simpa using hz : z = a ∨ z = b ∨ z = c) with rfl | rfl | rfl
            exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
          let e₁ : Fin 3 ≃ ({a, b, c} : Set E) := Equiv.ofBijective u ⟨hu_inj, hu_surj⟩
          let v : Fin 3 → ({a', b', c'} : Set F) := ![⟨a', by simp⟩, ⟨b', by simp⟩, ⟨c', by simp⟩]
          have hv_surj : Function.Surjective v := by
            rintro ⟨z, hz⟩
            rcases (by simpa using hz : z = a' ∨ z = b' ∨ z = c') with rfl | rfl | rfl
            exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
          have hv_inj : Function.Injective v :=
            Function.Injective.of_comp
              (Finite.injective_iff_surjective.mpr ((e₁.trans φ).symm.surjective.comp hv_surj))
          let e₂ : Fin 3 ≃ ({a', b', c'} : Set F) := Equiv.ofBijective v ⟨hv_inj, hv_surj⟩
          let σ : Equiv.Perm (Fin 3) := (e₁.trans φ).trans e₂.symm
          refine ⟨σ, Congruent.of_dist_eq fun i j ↦ ?_⟩
          have he₁ : ∀ k : Fin 3, (e₁ k).val = ![a, b, c] k := fun k ↦ by fin_cases k <;> rfl
          have he₂ : ∀ k : Fin 3, ![a', b', c'] (σ k) = (φ (e₁ k)).val := fun k ↦ by
            have hk : e₂ (σ k) = φ (e₁ k) := e₂.apply_symm_apply (φ (e₁ k))
            have hvk : (e₂ (σ k)).val = ![a', b', c'] (σ k) := by
              change (v (σ k)).val = ![a', b', c'] (σ k); generalize σ k = m; fin_cases m <;> rfl
            exact hvk.symm.trans (congrArg Subtype.val hk)
          simp only [Function.comp_apply, he₂, ← he₁]
          exact hφ.dist_eq (e₁ i) (e₁ j)
  · have hr₂ : Set.range (![a', b', c'] ∘ σ) = ({a', b', c'} : Set F) := by
      rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ, range_fin_three]
    rw [← range_fin_three a b c, ← hr₂]
    exact AreCongruent.of_congruent_range hσ

/-- **Three-point set congruence via side-length multisets**: in any metric spaces `E` and `F`,
`{a, b, c}` and `{a', b', c'}` are congruent as subsets if and only if their multisets of three
pairwise distances coincide. -/
theorem areCongruent_triple_iff_multiset_dist {a b c : E} {a' b' c' : F} :
    ({a, b, c} : Set E).AreCongruent {a', b', c'} ↔
      ({dist a b, dist b c, dist c a} : Multiset ℝ) =
        {dist a' b', dist b' c', dist c' a'} :=
  areCongruent_triple_iff_perm.trans Congruent.exists_perm_fin_three_iff_multiset_dist

end TripleCongruence

section TriangleVolume

variable {V₁ P₁ V₂ P₂ : Type*}
  [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [MetricSpace P₁] [NormedAddTorsor V₁ P₁]
  [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂] [MetricSpace P₂] [NormedAddTorsor V₂ P₂]

include V₁ V₂ in
/-- **Triangle area invariance under set congruence**: if the vertex sets of two Euclidean
triangles `t₁ : Affine.Triangle ℝ P₁` and `t₂ : Affine.Triangle ℝ P₂` are congruent, then
`t₁.volume = t₂.volume`. -/
theorem AreCongruent.volume_triangle_eq {t₁ : Affine.Triangle ℝ P₁} {t₂ : Affine.Triangle ℝ P₂}
    (h : ({t₁.points 0, t₁.points 1, t₁.points 2} : Set P₁).AreCongruent
      {t₂.points 0, t₂.points 1, t₂.points 2}) :
    t₁.volume = t₂.volume := by
  obtain ⟨σ, hσ⟩ := areCongruent_triple_iff_perm.mp h
  have ht₁ : ![t₁.points 0, t₁.points 1, t₁.points 2] = t₁.points := by ext i; fin_cases i <;> rfl
  have ht₂ : ![t₂.points 0, t₂.points 1, t₂.points 2] = t₂.points := by ext i; fin_cases i <;> rfl
  rw [ht₁, ht₂] at hσ
  have h01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  have h02 : σ 0 ≠ σ 2 := σ.injective.ne (by decide)
  have h12 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
  rw [t₁.volume_eq_mul_sin (i₁ := 0) (i₂ := 1) (i₃ := 2) (by decide) (by decide) (by decide),
    t₂.volume_eq_mul_sin h01 h02 h12, hσ.dist_eq 0 1, hσ.dist_eq 1 2,
    EuclideanGeometry.angle_eq_of_congruent hσ 0 1 2]
  rfl

include V₁ V₂ in
/-- Range-set formulation of `Set.AreCongruent.volume_triangle_eq`. -/
theorem AreCongruent.volume_triangle_eq_of_range {t₁ : Affine.Triangle ℝ P₁}
    {t₂ : Affine.Triangle ℝ P₂}
    (h : (Set.range t₁.points).AreCongruent (Set.range t₂.points)) :
    t₁.volume = t₂.volume := by
  have hr₁ : Set.range t₁.points = {t₁.points 0, t₁.points 1, t₁.points 2} := by
    simpa [show ![t₁.points 0, t₁.points 1, t₁.points 2] = t₁.points by
      ext i; fin_cases i <;> rfl] using range_fin_three (t₁.points 0) (t₁.points 1) (t₁.points 2)
  have hr₂ : Set.range t₂.points = {t₂.points 0, t₂.points 1, t₂.points 2} := by
    simpa [show ![t₂.points 0, t₂.points 1, t₂.points 2] = t₂.points by
      ext i; fin_cases i <;> rfl] using range_fin_three (t₂.points 0) (t₂.points 1) (t₂.points 2)
  exact AreCongruent.volume_triangle_eq (hr₁ ▸ hr₂ ▸ h)

end TriangleVolume

end Set

namespace EuclideanGeometry

section PlanarAreaInvariance

private lemma abs_areaForm_perm_fin_three {E P : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)] [AddTorsor E P]
    (o : Orientation ℝ E (Fin 2)) (p : Fin 3 → P) (σ : Equiv.Perm (Fin 3)) :
    |o.areaForm (p (σ 1) -ᵥ p (σ 0)) (p (σ 2) -ᵥ p (σ 0))| =
      |o.areaForm (p 1 -ᵥ p 0) (p 2 -ᵥ p 0)| := by
  have h01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  have h02 : σ 0 ≠ σ 2 := σ.injective.ne (by decide)
  have h12 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
  have h10 : p 0 -ᵥ p 1 = -(p 1 -ᵥ p 0) := (neg_vsub_eq_vsub_rev _ _).symm
  have h20 : p 0 -ᵥ p 2 = -(p 2 -ᵥ p 0) := (neg_vsub_eq_vsub_rev _ _).symm
  have h21 : p 2 -ᵥ p 1 = (p 2 -ᵥ p 0) - (p 1 -ᵥ p 0) := (vsub_sub_vsub_cancel_right _ _ _).symm
  have h12_v : p 1 -ᵥ p 2 = (p 1 -ᵥ p 0) - (p 2 -ᵥ p 0) := (vsub_sub_vsub_cancel_right _ _ _).symm
  rcases Congruent.fin_three_cases (σ 0) with hi₀ | hi₀ | hi₀ <;>
    rcases Congruent.fin_three_cases (σ 1) with hi₁ | hi₁ | hi₁ <;>
    rcases Congruent.fin_three_cases (σ 2) with hi₂ | hi₂ | hi₂
  all_goals rw [hi₀, hi₁] at h01; rw [hi₁, hi₂] at h12; rw [hi₀, hi₂] at h02
  all_goals try contradiction
  all_goals rw [hi₀, hi₁, hi₂]
  · rw [o.areaForm_swap, abs_neg]
  · rw [h10, h21, map_neg, LinearMap.neg_apply, map_sub, o.areaForm_apply_self, sub_zero, abs_neg]
  · rw [h21, h10, map_sub, LinearMap.sub_apply, map_neg, map_neg, o.areaForm_apply_self,
      neg_zero, sub_zero, o.areaForm_swap, neg_neg]
  · rw [h20, h12_v, map_neg, LinearMap.neg_apply, map_sub, o.areaForm_apply_self, sub_zero,
      o.areaForm_swap, neg_neg]
  · rw [h12_v, h20, map_sub, LinearMap.sub_apply, map_neg, map_neg, o.areaForm_apply_self,
      neg_zero, sub_zero, abs_neg]

/-- **Planar unsigned area-form invariance under three-point set congruence**: in an oriented
two-dimensional Euclidean affine plane `(E, P, o)`, if `{a, b, c}` and `{a', b', c'}` are
congruent as subsets (even if collinear or degenerate), then
`|o.areaForm (b -ᵥ a) (c -ᵥ a)| = |o.areaForm (b' -ᵥ a') (c' -ᵥ a')|`. -/
theorem abs_areaForm_vsub_eq_of_areCongruent_triple {E P : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)] [MetricSpace P] [NormedAddTorsor E P]
    (o : Orientation ℝ E (Fin 2)) {a b c a' b' c' : P}
    (h : ({a, b, c} : Set P).AreCongruent {a', b', c'}) :
    |o.areaForm (b -ᵥ a) (c -ᵥ a)| = |o.areaForm (b' -ᵥ a') (c' -ᵥ a')| := by
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_two
  obtain ⟨σ, hσ⟩ := Set.areCongruent_triple_iff_perm.mp h
  obtain ⟨e, he⟩ := hσ.exists_affineIsometryEquiv
  have hiso : |o.areaForm (e b -ᵥ e a) (e c -ᵥ e a)| = |o.areaForm (b -ᵥ a) (c -ᵥ a)| := by
    rw [← e.map_vsub, ← e.map_vsub]
    exact o.abs_areaForm_comp_linearIsometryEquiv e.linearIsometryEquiv (b -ᵥ a) (c -ᵥ a)
  rw [← hiso, show e a = ![a', b', c'] (σ 0) from he 0,
    show e b = ![a', b', c'] (σ 1) from he 1, show e c = ![a', b', c'] (σ 2) from he 2]
  exact abs_areaForm_perm_fin_three o ![a', b', c'] σ

/-- **Planar unsigned cross-product invariance on `EuclideanSpace ℝ (Fin 2)`**: if `{a, b, c}` and
`{a', b', c'}` are congruent subsets of `EuclideanSpace ℝ (Fin 2)` (even if collinear or
degenerate), then
`|stdPlaneOrientation.areaForm (b - a) (c - a)| =
|stdPlaneOrientation.areaForm (b' - a') (c' - a')|`. -/
theorem abs_stdPlaneOrientation_areaForm_sub_eq_of_areCongruent_triple
    {a b c a' b' c' : EuclideanSpace ℝ (Fin 2)}
    (h : ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))).AreCongruent {a', b', c'}) :
    |stdPlaneOrientation.areaForm (b - a) (c - a)| =
      |stdPlaneOrientation.areaForm (b' - a') (c' - a')| :=
  abs_areaForm_vsub_eq_of_areCongruent_triple stdPlaneOrientation h

end PlanarAreaInvariance

/-! ### Section 4: Planar Right-Triangle Benchmark Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

/-- Planar $3$-$4$-$5$ right-triangle vertex set $\{(0, 0), (3, 0), (0, 4)\}$ in
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def pythagoreanTripleA : Set (EuclideanSpace ℝ (Fin 2)) :=
  {!₂[0, 0], !₂[3, 0], !₂[0, 4]}

/-- Definitional unfolding of `EuclideanGeometry.pythagoreanTripleA`. -/
theorem pythagoreanTripleA_def :
    pythagoreanTripleA = ({!₂[0, 0], !₂[3, 0], !₂[0, 4]} : Set (EuclideanSpace ℝ (Fin 2))) := by
  rfl

/-- Membership characterization for `EuclideanGeometry.pythagoreanTripleA`. -/
@[simp] theorem mem_pythagoreanTripleA_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ pythagoreanTripleA ↔ x = !₂[0, 0] ∨ x = !₂[3, 0] ∨ x = !₂[0, 4] := by
  simp [pythagoreanTripleA]

/-- Reflected, translated, and cyclically relabelled $3$-$4$-$5$ right-triangle vertex set
$\{(1, 4), (5, 1), (1, 1)\}$ in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def pythagoreanTripleB : Set (EuclideanSpace ℝ (Fin 2)) :=
  {!₂[1, 4], !₂[5, 1], !₂[1, 1]}

/-- Definitional unfolding of `EuclideanGeometry.pythagoreanTripleB`. -/
theorem pythagoreanTripleB_def :
    pythagoreanTripleB = ({!₂[1, 4], !₂[5, 1], !₂[1, 1]} : Set (EuclideanSpace ℝ (Fin 2))) := by
  rfl

/-- Membership characterization for `EuclideanGeometry.pythagoreanTripleB`. -/
@[simp] theorem mem_pythagoreanTripleB_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ pythagoreanTripleB ↔ x = !₂[1, 4] ∨ x = !₂[5, 1] ∨ x = !₂[1, 1] := by
  simp [pythagoreanTripleB]

/-- Planar $3$-$5$-$\sqrt{34}$ right-triangle vertex set $\{(0, 0), (3, 0), (0, 5)\}$ in
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def nonCongruentTripleC : Set (EuclideanSpace ℝ (Fin 2)) :=
  {!₂[0, 0], !₂[3, 0], !₂[0, 5]}

/-- Definitional unfolding of `EuclideanGeometry.nonCongruentTripleC`. -/
theorem nonCongruentTripleC_def :
    nonCongruentTripleC = ({!₂[0, 0], !₂[3, 0], !₂[0, 5]} : Set (EuclideanSpace ℝ (Fin 2))) := by
  rfl

/-- Membership characterization for `EuclideanGeometry.nonCongruentTripleC`. -/
@[simp] theorem mem_nonCongruentTripleC_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ nonCongruentTripleC ↔ x = !₂[0, 0] ∨ x = !₂[3, 0] ∨ x = !₂[0, 5] := by
  simp [nonCongruentTripleC]

private lemma norm_sq_fin_two (x y : EuclideanSpace ℝ (Fin 2)) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

/-- Positive congruence witness: `pythagoreanTripleA` ($\{(0,0),(3,0),(0,4)\}$) is congruent to
`pythagoreanTripleB` ($\{(1,4),(5,1),(1,1)\}$). -/
theorem areCongruent_pythagoreanTripleA_pythagoreanTripleB :
    pythagoreanTripleA.AreCongruent pythagoreanTripleB := by
  rw [pythagoreanTripleA_def, pythagoreanTripleB_def, Set.areCongruent_triple_iff_perm]
  let σ : Equiv.Perm (Fin 3) := (Equiv.swap 0 2).trans (Equiv.swap 0 1)
  have hcomp :
      (![!₂[1, 4], !₂[5, 1], !₂[1, 1]] : Fin 3 → EuclideanSpace ℝ (Fin 2)) ∘ σ =
        ![!₂[1, 1], !₂[1, 4], !₂[5, 1]] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  refine ⟨σ, ?_⟩
  rw [hcomp]
  refine side_side_side ?_ ?_ ?_ <;>
    exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (by
      rw [norm_sq_fin_two, norm_sq_fin_two]
      simp
      norm_num)

/-- Ambient Euclidean rigid-motion witness mapping `pythagoreanTripleA` onto
`pythagoreanTripleB`. -/
theorem exists_affineIsometryEquiv_pythagoreanTripleA_pythagoreanTripleB :
    ∃ e : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2),
      e '' pythagoreanTripleA = pythagoreanTripleB :=
  areCongruent_pythagoreanTripleA_pythagoreanTripleB.exists_affineIsometryEquiv

/-- Negative congruence witness: `pythagoreanTripleA` ($\{(0,0),(3,0),(0,4)\}$, area $6$) is not
congruent to `nonCongruentTripleC` ($\{(0,0),(3,0),(0,5)\}$, area $15/2$). -/
theorem not_areCongruent_pythagoreanTripleA_nonCongruentTripleC :
    ¬ pythagoreanTripleA.AreCongruent nonCongruentTripleC := by
  intro h
  rw [pythagoreanTripleA_def, nonCongruentTripleC_def] at h
  have harea := abs_stdPlaneOrientation_areaForm_sub_eq_of_areCongruent_triple h
  simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one] at harea
  norm_num at harea

end Witnesses

end EuclideanGeometry
