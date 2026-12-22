module

public import PaperLib.Analysis.RadonTransform.HyperplaneSlice
public import PaperLib.Analysis.RadonTransform.PaleyWiener
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Affine $d$-Planes and the $d$-Plane Radon Transform on $\mathbb{R}^n$

This module develops the geometry of affine $d$-planes $\xi = \sigma + x''$ in Euclidean space
$\mathbb{R}^n$ (`MeasureTheory.AffineDPlane`) and the $d$-plane Radon transform
$R_d f(\xi) = \int_\sigma f(y + x'')\,dy$ (`MeasureTheory.dPlaneTransform` and
`MeasureTheory.dPlaneTransformC`), establishing:
1. Canonical parametrization of affine $d$-planes by $d$-dimensional linear subspaces
   $\sigma \le \mathbb{R}^n$ and orthogonal offsets $x'' \in \sigma^\perp$, together with carrier
   sets, orthogonal-projection construction, linear-isometry action, translations, dilations, and
   specialization to hyperplanes ($d = n - 1$).
2. Linearity of the $d$-plane Radon transform, slice integrability for continuous compactly
   supported functions, and covariance under orthogonal transformations, translations, and
   nonzero dilations.
3. Exact agreement with the hyperplane Radon transform `MeasureTheory.radonTransform` when
   $d = n - 1$.
4. The $d$-plane Fourier-slice projection identity via orthogonal subspace decomposition
   $\mathbb{R}^n \simeq_{\ell i} \sigma \oplus_2 \sigma^\perp$, global injectivity on
   $C_c(\mathbb{R}^n, \mathbb{R})$ for $0 < d < n$, and a non-vacuity witness for every $d \le n$.

## Main declarations

- `MeasureTheory.AffineDPlane`, `MeasureTheory.AffineDPlane.carrier`,
  `MeasureTheory.AffineDPlane.mem_carrier_iff`, `MeasureTheory.AffineDPlane.ofSubmoduleOffset`,
  `MeasureTheory.AffineDPlane.mapIsometry`, `MeasureTheory.AffineDPlane.translate`,
  `MeasureTheory.AffineDPlane.scale`, `MeasureTheory.AffineDPlane.ofHyperplane`:
  affine $d$-planes in $\mathbb{R}^n$ and their geometric operations.
- `MeasureTheory.dPlaneTransform`, `MeasureTheory.dPlaneTransformC`,
  `MeasureTheory.integrable_dPlane_of_continuous_hasCompactSupport`,
  `MeasureTheory.dPlaneTransform_zero`, `MeasureTheory.dPlaneTransform_add`,
  `MeasureTheory.dPlaneTransform_smul`: real and complex $d$-plane Radon transforms, slice
  integrability, and linearity.
- `MeasureTheory.dPlaneTransform_mapIsometry`, `MeasureTheory.dPlaneTransform_translate`,
  `MeasureTheory.dPlaneTransform_scale`, `MeasureTheory.dPlaneTransformC_ofHyperplane`,
  `MeasureTheory.ofReal_dPlaneTransform_ofHyperplane`: Euclidean group and dilation covariance, and
  hyperplane Radon transform bridge.
- `MeasureTheory.fourier_dPlaneTransformC`, `MeasureTheory.eq_zero_of_dPlaneTransform_eq_zero`,
  `MeasureTheory.exists_dPlaneTransform_ne_zero`: $d$-plane Fourier-slice identity, global
  injectivity for $0 < d < n$, and non-vacuity witness.

## References

* Divyansh Agrawal, Nisha Singhal, *d-plane transform: unique and non-unique continuation*,
  arXiv:2502.07249 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace MeasureTheory

section AffineDPlaneGeometry

open InnerProductSpace Module

variable {n d : ℕ}

/-- An affine $d$-plane $\xi = \sigma + x''$ in $\mathbb{R}^n$, uniquely parametrized by its
$d$-dimensional direction subspace $\sigma \le \mathbb{R}^n$ and its orthogonal offset
$x'' \in \sigma^\perp$. -/
@[ext]
structure AffineDPlane (n d : ℕ) where
  /-- The $d$-dimensional linear direction subspace $\sigma \le \mathbb{R}^n$. -/
  dir : Submodule ℝ (EuclideanSpace ℝ (Fin n))
  /-- The dimension condition $\dim_{\mathbb{R}} \sigma = d$. -/
  finrank_dir : Module.finrank ℝ dir = d
  /-- The unique closest-point offset $x'' \in \sigma^\perp$ from the origin. -/
  offset : EuclideanSpace ℝ (Fin n)
  /-- Orthogonality of the offset $x''$ to the direction subspace $\sigma$. -/
  offset_mem_orthogonal : offset ∈ dirᗮ

/-- The underlying point set $\xi = \{x \in \mathbb{R}^n \mid x - x'' \in \sigma\}$ of an
affine $d$-plane $\xi = \sigma + x''$. -/
def AffineDPlane.carrier (ξ : AffineDPlane n d) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | x - ξ.offset ∈ ξ.dir}

/-- Definitional unfolding of `MeasureTheory.AffineDPlane.carrier`. -/
lemma AffineDPlane.carrier_def (ξ : AffineDPlane n d) :
    ξ.carrier = {x | x - ξ.offset ∈ ξ.dir} := rfl

/-- Membership in `AffineDPlane.carrier`: $x \in \xi \iff x - x'' \in \sigma$. -/
@[simp, grind =]
theorem AffineDPlane.mem_carrier_iff (ξ : AffineDPlane n d) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ ξ.carrier ↔ x - ξ.offset ∈ ξ.dir := by
  simp [AffineDPlane.carrier]

/-- The orthogonal offset $x''$ belongs to the affine $d$-plane $\xi = \sigma + x''$. -/
theorem AffineDPlane.offset_mem_carrier (ξ : AffineDPlane n d) :
    ξ.offset ∈ ξ.carrier := by
  rw [AffineDPlane.mem_carrier_iff, sub_self]
  exact ξ.dir.zero_mem

/-- Every translated direction vector $y + x''$ ($y \in \sigma$) lies in $\xi = \sigma + x''$. -/
theorem AffineDPlane.add_offset_mem_carrier (ξ : AffineDPlane n d) (y : ↥ξ.dir) :
    y.val + ξ.offset ∈ ξ.carrier := by
  rw [AffineDPlane.mem_carrier_iff, add_sub_cancel_right]
  exact y.property

/-- Parametric characterization of `AffineDPlane.carrier`: $x \in \xi$ iff $x = y + x''$ for some
$y \in \sigma$. -/
theorem AffineDPlane.mem_carrier_iff_exists (ξ : AffineDPlane n d) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ ξ.carrier ↔ ∃ y : ↥ξ.dir, x = y.val + ξ.offset := by
  refine ⟨fun hx ↦ ⟨⟨x - ξ.offset, (ξ.mem_carrier_iff x).mp hx⟩,
    (sub_add_cancel x ξ.offset).symm⟩, ?_⟩
  rintro ⟨y, rfl⟩
  exact ξ.add_offset_mem_carrier y

/-- Every affine $d$-plane in $\mathbb{R}^n$ is nonempty. -/
theorem AffineDPlane.nonempty_carrier (ξ : AffineDPlane n d) : ξ.carrier.Nonempty :=
  ⟨ξ.offset, ξ.offset_mem_carrier⟩

/-- Construct the affine $d$-plane $\sigma + \mathrm{proj}_{\sigma^\perp}(x)$ passing through
$x \in \mathbb{R}^n$ with $d$-dimensional direction subspace $\sigma \le \mathbb{R}^n$. -/
noncomputable def AffineDPlane.ofSubmoduleOffset
    (σ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (hσ : Module.finrank ℝ σ = d)
    (x : EuclideanSpace ℝ (Fin n)) : AffineDPlane n d where
  dir := σ
  finrank_dir := hσ
  offset := σᗮ.starProjection x
  offset_mem_orthogonal := Submodule.starProjection_apply_mem σᗮ x

/-- Direction subspace of `MeasureTheory.AffineDPlane.ofSubmoduleOffset`. -/
@[simp, grind =]
theorem AffineDPlane.ofSubmoduleOffset_dir
    (σ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (hσ : Module.finrank ℝ σ = d)
    (x : EuclideanSpace ℝ (Fin n)) :
    (AffineDPlane.ofSubmoduleOffset σ hσ x).dir = σ := by
  simp [AffineDPlane.ofSubmoduleOffset]

/-- Orthogonal offset of `MeasureTheory.AffineDPlane.ofSubmoduleOffset`. -/
@[simp, grind =]
theorem AffineDPlane.ofSubmoduleOffset_offset
    (σ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (hσ : Module.finrank ℝ σ = d)
    (x : EuclideanSpace ℝ (Fin n)) :
    (AffineDPlane.ofSubmoduleOffset σ hσ x).offset = σᗮ.starProjection x := by
  simp [AffineDPlane.ofSubmoduleOffset]

/-- The basepoint $x \in \mathbb{R}^n$ belongs to `AffineDPlane.ofSubmoduleOffset σ hσ x`. -/
theorem AffineDPlane.mem_ofSubmoduleOffset_carrier
    (σ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (hσ : Module.finrank ℝ σ = d)
    (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ (AffineDPlane.ofSubmoduleOffset σ hσ x).carrier := by
  rw [AffineDPlane.mem_carrier_iff, AffineDPlane.ofSubmoduleOffset_dir,
    AffineDPlane.ofSubmoduleOffset_offset]
  have hx := DFunLike.congr_fun
    (Submodule.id_eq_sum_starProjection_self_orthogonalComplement (K := σ)) x
  simp only [ContinuousLinearMap.id_apply, add_apply] at hx
  have hsub : x - σᗮ.starProjection x = σ.starProjection x := by
    calc
      x - σᗮ.starProjection x =
          (σ.starProjection x + σᗮ.starProjection x) - σᗮ.starProjection x := by
        rw [← hx]
      _ = σ.starProjection x := add_sub_cancel_right _ _
  rw [hsub]
  exact Submodule.starProjection_apply_mem σ x

/-- Reconstructing an affine $d$-plane from its direction subspace and orthogonal offset returns
the original plane. -/
@[simp]
theorem AffineDPlane.ofSubmoduleOffset_self (ξ : AffineDPlane n d) :
    AffineDPlane.ofSubmoduleOffset ξ.dir ξ.finrank_dir ξ.offset = ξ := by
  refine AffineDPlane.ext (AffineDPlane.ofSubmoduleOffset_dir _ _ _) ?_
  rw [AffineDPlane.ofSubmoduleOffset_offset]
  exact Submodule.starProjection_eq_self_iff.mpr ξ.offset_mem_orthogonal

/-- Image of an affine $d$-plane $\xi = \sigma + x''$ under a linear isometry
$A : \mathbb{R}^n \simeq_{\ell i}[\mathbb{R}] \mathbb{R}^n$, given by $A(\sigma) + A x''$. -/
noncomputable def AffineDPlane.mapIsometry
    (A : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (ξ : AffineDPlane n d) : AffineDPlane n d where
  dir := ξ.dir.map A.toLinearEquiv.toLinearMap
  finrank_dir := by
    rw [(Submodule.equivMapOfInjective _ A.injective ξ.dir).symm.finrank_eq, ξ.finrank_dir]
  offset := A ξ.offset
  offset_mem_orthogonal := by
    rw [Submodule.mem_orthogonal]
    rintro w ⟨y, hy, rfl⟩
    change ⟪A y, A ξ.offset⟫_ℝ = 0
    rw [A.inner_map_map]
    exact (Submodule.mem_orthogonal ξ.dir ξ.offset).mp ξ.offset_mem_orthogonal y hy

/-- Direction subspace of `MeasureTheory.AffineDPlane.mapIsometry`. -/
@[simp, grind =]
theorem AffineDPlane.mapIsometry_dir
    (A : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (ξ : AffineDPlane n d) :
    (ξ.mapIsometry A).dir = ξ.dir.map A.toLinearEquiv.toLinearMap := by
  simp [AffineDPlane.mapIsometry]

/-- Orthogonal offset of `MeasureTheory.AffineDPlane.mapIsometry`. -/
@[simp, grind =]
theorem AffineDPlane.mapIsometry_offset
    (A : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (ξ : AffineDPlane n d) :
    (ξ.mapIsometry A).offset = A ξ.offset := by
  simp [AffineDPlane.mapIsometry]

/-- Membership in `(ξ.mapIsometry A).carrier`: $x \in A(\xi) \iff A^{-1} x \in \xi$. -/
theorem AffineDPlane.mem_mapIsometry_carrier_iff
    (A : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (ξ : AffineDPlane n d) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ (ξ.mapIsometry A).carrier ↔ A.symm x ∈ ξ.carrier := by
  rw [AffineDPlane.mem_carrier_iff, AffineDPlane.mapIsometry_dir, AffineDPlane.mapIsometry_offset,
    AffineDPlane.mem_carrier_iff, Submodule.mem_map]
  refine ⟨?_, fun h ↦ ⟨A.symm x - ξ.offset, h, by simp⟩⟩
  rintro ⟨y, hy, hyx⟩
  have h1 : A.symm (A y) = A.symm (x - A ξ.offset) := congr_arg A.symm hyx
  rw [A.symm_apply_apply, map_sub, A.symm_apply_apply] at h1
  rwa [← h1]

/-- Set-theoretic image characterization `(ξ.mapIsometry A).carrier = A '' ξ.carrier`. -/
theorem AffineDPlane.carrier_mapIsometry
    (A : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (ξ : AffineDPlane n d) :
    (ξ.mapIsometry A).carrier = A '' ξ.carrier := by
  ext x
  rw [AffineDPlane.mem_mapIsometry_carrier_iff]
  exact ⟨fun hx ↦ ⟨A.symm x, hx, A.apply_symm_apply x⟩,
    fun ⟨y, hy, hyx⟩ ↦ by rw [← hyx, A.symm_apply_apply]; exact hy⟩

/-- The identity linear isometry acts trivially on `AffineDPlane`. -/
@[simp]
theorem AffineDPlane.mapIsometry_refl (ξ : AffineDPlane n d) :
    ξ.mapIsometry (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin n))) = ξ := by
  refine AffineDPlane.ext ?_ (AffineDPlane.mapIsometry_offset _ _)
  rw [AffineDPlane.mapIsometry_dir]
  ext x
  simp

/-- Composition of linear isometries acts functorially on `AffineDPlane`. -/
theorem AffineDPlane.mapIsometry_trans
    (A B : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (ξ : AffineDPlane n d) :
    (ξ.mapIsometry A).mapIsometry B = ξ.mapIsometry (A.trans B) := by
  refine AffineDPlane.ext ?_ ?_
  · simp only [AffineDPlane.mapIsometry_dir]
    ext x
    simp
  · simp only [AffineDPlane.mapIsometry_offset, LinearIsometryEquiv.trans_apply]

/-- Translate an affine $d$-plane $\xi = \sigma + x''$ by $v \in \mathbb{R}^n$, yielding
$\sigma + \mathrm{proj}_{\sigma^\perp}(x'' + v)$. -/
noncomputable def AffineDPlane.translate
    (v : EuclideanSpace ℝ (Fin n)) (ξ : AffineDPlane n d) : AffineDPlane n d where
  dir := ξ.dir
  finrank_dir := ξ.finrank_dir
  offset := ξ.dirᗮ.starProjection (ξ.offset + v)
  offset_mem_orthogonal := Submodule.starProjection_apply_mem ξ.dirᗮ (ξ.offset + v)

/-- Direction subspace of `MeasureTheory.AffineDPlane.translate`. -/
@[simp, grind =]
theorem AffineDPlane.translate_dir
    (v : EuclideanSpace ℝ (Fin n)) (ξ : AffineDPlane n d) :
    (ξ.translate v).dir = ξ.dir := by
  simp [AffineDPlane.translate]

/-- Orthogonal offset of `MeasureTheory.AffineDPlane.translate`. -/
@[simp, grind =]
theorem AffineDPlane.translate_offset
    (v : EuclideanSpace ℝ (Fin n)) (ξ : AffineDPlane n d) :
    (ξ.translate v).offset = ξ.dirᗮ.starProjection (ξ.offset + v) := by
  simp [AffineDPlane.translate]

private lemma translate_offset_eq_add_starProjection
    (v : EuclideanSpace ℝ (Fin n)) (ξ : AffineDPlane n d) :
    (ξ.translate v).offset = ξ.offset + ξ.dirᗮ.starProjection v := by
  rw [AffineDPlane.translate_offset, map_add,
    Submodule.starProjection_eq_self_iff.mpr ξ.offset_mem_orthogonal]

private lemma sub_starProjection_orthogonal_eq_starProjection
    (σ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (v : EuclideanSpace ℝ (Fin n)) :
    v - σᗮ.starProjection v = σ.starProjection v := by
  have hv := DFunLike.congr_fun
    (Submodule.id_eq_sum_starProjection_self_orthogonalComplement (K := σ)) v
  simp only [ContinuousLinearMap.id_apply, add_apply] at hv
  calc
    v - σᗮ.starProjection v =
        (σ.starProjection v + σᗮ.starProjection v) - σᗮ.starProjection v := by
      rw [← hv]
    _ = σ.starProjection v := add_sub_cancel_right _ _

/-- Membership in `(ξ.translate v).carrier`: $x \in \xi + v \iff x - v \in \xi$. -/
theorem AffineDPlane.mem_translate_carrier_iff
    (v : EuclideanSpace ℝ (Fin n)) (ξ : AffineDPlane n d) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ (ξ.translate v).carrier ↔ x - v ∈ ξ.carrier := by
  rw [AffineDPlane.mem_carrier_iff, AffineDPlane.translate_dir,
    translate_offset_eq_add_starProjection, AffineDPlane.mem_carrier_iff]
  have hdiff : (x - (ξ.offset + ξ.dirᗮ.starProjection v)) - (x - v - ξ.offset) =
      ξ.dir.starProjection v := by
    rw [← sub_starProjection_orthogonal_eq_starProjection ξ.dir v]
    abel
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · have hsub := ξ.dir.sub_mem hx (Submodule.starProjection_apply_mem ξ.dir v)
    rw [← hdiff, sub_sub_cancel] at hsub
    exact hsub
  · have hadd := ξ.dir.add_mem hx (Submodule.starProjection_apply_mem ξ.dir v)
    rw [← hdiff, add_sub_cancel] at hadd
    exact hadd

/-- Set-theoretic translation characterization `(ξ.translate v).carrier = (· + v) '' ξ.carrier`. -/
theorem AffineDPlane.carrier_translate
    (v : EuclideanSpace ℝ (Fin n)) (ξ : AffineDPlane n d) :
    (ξ.translate v).carrier = (fun x ↦ x + v) '' ξ.carrier := by
  ext x
  rw [AffineDPlane.mem_translate_carrier_iff]
  exact ⟨fun hx ↦ ⟨x - v, hx, sub_add_cancel x v⟩,
    fun ⟨y, hy, hyx⟩ ↦ by rw [← hyx, add_sub_cancel_right]; exact hy⟩

/-- Translation by $0$ acts trivially on `AffineDPlane`. -/
@[simp]
theorem AffineDPlane.translate_zero (ξ : AffineDPlane n d) :
    ξ.translate 0 = ξ := by
  refine AffineDPlane.ext (AffineDPlane.translate_dir 0 ξ) ?_
  simp [Submodule.starProjection_eq_self_iff.mpr ξ.offset_mem_orthogonal]

/-- Translations compose additively on `AffineDPlane`. -/
theorem AffineDPlane.translate_add
    (u v : EuclideanSpace ℝ (Fin n)) (ξ : AffineDPlane n d) :
    (ξ.translate u).translate v = ξ.translate (u + v) := by
  refine AffineDPlane.ext ?_ ?_
  · simp only [AffineDPlane.translate_dir]
  · simp only [translate_offset_eq_add_starProjection, AffineDPlane.translate_dir, map_add,
      add_assoc]

/-- Dilate an affine $d$-plane $\xi = \sigma + x''$ by a real scalar $c \in \mathbb{R}$, yielding
$\sigma + c x''$. -/
def AffineDPlane.scale (c : ℝ) (ξ : AffineDPlane n d) : AffineDPlane n d where
  dir := ξ.dir
  finrank_dir := ξ.finrank_dir
  offset := c • ξ.offset
  offset_mem_orthogonal := Submodule.smul_mem ξ.dirᗮ c ξ.offset_mem_orthogonal

/-- Direction subspace of `MeasureTheory.AffineDPlane.scale`. -/
@[simp, grind =]
theorem AffineDPlane.scale_dir (c : ℝ) (ξ : AffineDPlane n d) :
    (ξ.scale c).dir = ξ.dir := by
  simp [AffineDPlane.scale]

/-- Orthogonal offset of `MeasureTheory.AffineDPlane.scale`. -/
@[simp, grind =]
theorem AffineDPlane.scale_offset (c : ℝ) (ξ : AffineDPlane n d) :
    (ξ.scale c).offset = c • ξ.offset := by
  simp [AffineDPlane.scale]

/-- Membership in `(ξ.scale c).carrier` for $c \neq 0$: $x \in c\xi \iff c^{-1} x \in \xi$. -/
theorem AffineDPlane.mem_scale_carrier_iff
    {c : ℝ} (hc : c ≠ 0) (ξ : AffineDPlane n d) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ (ξ.scale c).carrier ↔ c⁻¹ • x ∈ ξ.carrier := by
  rw [AffineDPlane.mem_carrier_iff, AffineDPlane.scale_dir, AffineDPlane.scale_offset,
    AffineDPlane.mem_carrier_iff]
  have hsmul : c⁻¹ • (x - c • ξ.offset) = c⁻¹ • x - ξ.offset := by
    rw [smul_sub, inv_smul_smul₀ hc]
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · rw [← hsmul]
    exact ξ.dir.smul_mem c⁻¹ hx
  · have h := ξ.dir.smul_mem c hx
    rw [smul_sub, smul_inv_smul₀ hc] at h
    exact h

/-- Set-theoretic dilation characterization `(ξ.scale c).carrier = (c • ·) '' ξ.carrier` for
$c \neq 0$. -/
theorem AffineDPlane.carrier_scale
    {c : ℝ} (hc : c ≠ 0) (ξ : AffineDPlane n d) :
    (ξ.scale c).carrier = (fun x ↦ c • x) '' ξ.carrier := by
  ext x
  rw [AffineDPlane.mem_scale_carrier_iff hc]
  exact ⟨fun hx ↦ ⟨c⁻¹ • x, hx, smul_inv_smul₀ hc x⟩,
    fun ⟨y, hy, hyx⟩ ↦ by rw [← hyx, inv_smul_smul₀ hc]; exact hy⟩

/-- Dilation by $1$ acts trivially on `AffineDPlane`. -/
@[simp]
theorem AffineDPlane.scale_one (ξ : AffineDPlane n d) :
    ξ.scale 1 = ξ := by
  refine AffineDPlane.ext (AffineDPlane.scale_dir 1 ξ) ?_
  simp

/-- Dilations compose multiplicatively on `AffineDPlane`. -/
theorem AffineDPlane.scale_mul (a b : ℝ) (ξ : AffineDPlane n d) :
    (ξ.scale a).scale b = ξ.scale (b * a) := by
  refine AffineDPlane.ext ?_ ?_
  · simp only [AffineDPlane.scale_dir]
  · simp only [AffineDPlane.scale_offset, mul_smul]

/-- View the affine hyperplane $\{x \in \mathbb{R}^n \mid \langle x, \omega \rangle = s\} =
H_\omega + s\omega$ orthogonal to a unit vector $\omega \in \mathbb{R}^n$ ($\|\omega\| = 1$) at
signed offset $s \in \mathbb{R}$ as an `AffineDPlane n (n - 1)`. -/
noncomputable def AffineDPlane.ofHyperplane
    (ω : EuclideanSpace ℝ (Fin n)) (hω : ‖ω‖ = 1) (s : ℝ) : AffineDPlane n (n - 1) where
  dir := orthogonalHyperplane ω
  finrank_dir := by
    have hne : ω ≠ 0 := norm_ne_zero_iff.mp (by rw [hω]; exact one_ne_zero)
    have hspan : Module.finrank ℝ (ℝ ∙ ω) = 1 := finrank_span_singleton hne
    have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ ω)
    rw [hspan, finrank_euclideanSpace_fin] at hsum
    rw [orthogonalHyperplane_def]
    omega
  offset := s • ω
  offset_mem_orthogonal := by
    rw [orthogonalHyperplane_def]
    exact Submodule.le_orthogonal_orthogonal (ℝ ∙ ω)
      (Submodule.smul_mem _ s (Submodule.mem_span_singleton_self ω))

/-- Direction subspace of `MeasureTheory.AffineDPlane.ofHyperplane`. -/
@[simp, grind =]
theorem AffineDPlane.ofHyperplane_dir
    (ω : EuclideanSpace ℝ (Fin n)) (hω : ‖ω‖ = 1) (s : ℝ) :
    (AffineDPlane.ofHyperplane ω hω s).dir = orthogonalHyperplane ω := by
  simp [AffineDPlane.ofHyperplane]

/-- Orthogonal offset of `MeasureTheory.AffineDPlane.ofHyperplane`. -/
@[simp, grind =]
theorem AffineDPlane.ofHyperplane_offset
    (ω : EuclideanSpace ℝ (Fin n)) (hω : ‖ω‖ = 1) (s : ℝ) :
    (AffineDPlane.ofHyperplane ω hω s).offset = s • ω := by
  simp [AffineDPlane.ofHyperplane]

/-- Membership in `(AffineDPlane.ofHyperplane ω hω s).carrier`:
$x \in H_\omega + s\omega \iff \langle x, \omega \rangle = s$. -/
theorem AffineDPlane.mem_ofHyperplane_carrier_iff
    (ω : EuclideanSpace ℝ (Fin n)) (hω : ‖ω‖ = 1) (s : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ (AffineDPlane.ofHyperplane ω hω s).carrier ↔ ⟪x, ω⟫_ℝ = s := by
  rw [AffineDPlane.mem_carrier_iff, AffineDPlane.ofHyperplane_dir,
    AffineDPlane.ofHyperplane_offset, mem_orthogonalHyperplane_iff, inner_sub_left,
    inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, hω, one_pow, mul_one,
    sub_eq_zero]

/-- Reversing both $\omega$ and $s$ leaves `AffineDPlane.ofHyperplane ω hω s` invariant. -/
theorem AffineDPlane.ofHyperplane_neg
    (ω : EuclideanSpace ℝ (Fin n)) (hω : ‖ω‖ = 1) (s : ℝ) :
    AffineDPlane.ofHyperplane (-ω) (by rwa [norm_neg]) (-s) =
      AffineDPlane.ofHyperplane ω hω s := by
  refine AffineDPlane.ext ?_ ?_
  · simp only [AffineDPlane.ofHyperplane_dir, orthogonalHyperplane_neg]
  · simp only [AffineDPlane.ofHyperplane_offset, neg_smul, smul_neg, neg_neg]

end AffineDPlaneGeometry

section DPlaneRadonTransform

open InnerProductSpace Module

variable {n d : ℕ}

/-- The real $d$-plane Radon transform $R_d f(\xi) = \int_\sigma f(y + x'')\,dy$ of
$f \colon \mathbb{R}^n \to \mathbb{R}$ over an affine $d$-plane $\xi = \sigma + x''$. -/
noncomputable def dPlaneTransform {n d : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (ξ : AffineDPlane n d) : ℝ :=
  ∫ y : ↥ξ.dir, f (y.val + ξ.offset)

/-- Function-level unfolding of `MeasureTheory.dPlaneTransform`. -/
lemma dPlaneTransform_def (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    dPlaneTransform f = fun ξ : AffineDPlane n d ↦ ∫ y : ↥ξ.dir, f (y.val + ξ.offset) := rfl

/-- Pointwise evaluation of `MeasureTheory.dPlaneTransform`. -/
@[simp, grind =]
theorem dPlaneTransform_apply (f : EuclideanSpace ℝ (Fin n) → ℝ) (ξ : AffineDPlane n d) :
    dPlaneTransform f ξ = ∫ y : ↥ξ.dir, f (y.val + ξ.offset) := by
  simp [dPlaneTransform]

/-- The complex $d$-plane Radon transform $R_d f(\xi) = \int_\sigma f(y + x'')\,dy$ of
$f \colon \mathbb{R}^n \to \mathbb{C}$ over an affine $d$-plane $\xi = \sigma + x''$. -/
noncomputable def dPlaneTransformC {n d : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℂ) (ξ : AffineDPlane n d) : ℂ :=
  ∫ y : ↥ξ.dir, f (y.val + ξ.offset)

/-- Function-level unfolding of `MeasureTheory.dPlaneTransformC`. -/
lemma dPlaneTransformC_def (f : EuclideanSpace ℝ (Fin n) → ℂ) :
    dPlaneTransformC f = fun ξ : AffineDPlane n d ↦ ∫ y : ↥ξ.dir, f (y.val + ξ.offset) := rfl

/-- Pointwise evaluation of `MeasureTheory.dPlaneTransformC`. -/
@[simp, grind =]
theorem dPlaneTransformC_apply (f : EuclideanSpace ℝ (Fin n) → ℂ) (ξ : AffineDPlane n d) :
    dPlaneTransformC f ξ = ∫ y : ↥ξ.dir, f (y.val + ξ.offset) := by
  simp [dPlaneTransformC]

/-- Compatibility of `dPlaneTransform` and `dPlaneTransformC` under complexification
$\mathbb{R} \hookrightarrow \mathbb{C}$. -/
theorem ofReal_dPlaneTransform (f : EuclideanSpace ℝ (Fin n) → ℝ) (ξ : AffineDPlane n d) :
    ((dPlaneTransform f ξ : ℝ) : ℂ) = dPlaneTransformC (fun x ↦ (f x : ℂ)) ξ := by
  rw [dPlaneTransform_apply, dPlaneTransformC_apply]
  exact integral_ofReal.symm

/-- Every continuous compactly supported function $f \colon \mathbb{R}^n \to E$ is Bochner
integrable along every affine $d$-plane $\xi = \sigma + x''$. -/
theorem integrable_dPlane_of_continuous_hasCompactSupport
    {E : Type*} [NormedAddCommGroup E]
    {f : EuclideanSpace ℝ (Fin n) → E} (hf_cont : Continuous f) (hf_cpt : HasCompactSupport f)
    (ξ : AffineDPlane n d) :
    Integrable (fun y : ↥ξ.dir ↦ f (y.val + ξ.offset)) volume := by
  let ι : ↥ξ.dir → EuclideanSpace ℝ (Fin n) := fun y ↦ y.val + ξ.offset
  have hι : Topology.IsClosedEmbedding ι :=
    (Homeomorph.addRight ξ.offset).isClosedEmbedding.comp
      ξ.dir.isClosed_of_finiteDimensional.isClosedEmbedding_subtypeVal
  exact (hf_cont.comp hι.continuous).integrable_of_hasCompactSupport
    (hf_cpt.comp_isClosedEmbedding hι)

/-- The real $d$-plane Radon transform of the identically zero function vanishes everywhere. -/
theorem dPlaneTransform_zero (ξ : AffineDPlane n d) :
    dPlaneTransform (0 : EuclideanSpace ℝ (Fin n) → ℝ) ξ = 0 := by
  simp [dPlaneTransform_apply]

/-- Additivity $R_d(f + g)(\xi) = R_d f(\xi) + R_d g(\xi)$ for real functions Bochner integrable
along $\xi$. -/
theorem dPlaneTransform_add {f g : EuclideanSpace ℝ (Fin n) → ℝ} (ξ : AffineDPlane n d)
    (hf : Integrable (fun y : ↥ξ.dir ↦ f (y.val + ξ.offset)) volume)
    (hg : Integrable (fun y : ↥ξ.dir ↦ g (y.val + ξ.offset)) volume) :
    dPlaneTransform (f + g) ξ = dPlaneTransform f ξ + dPlaneTransform g ξ := by
  simp only [dPlaneTransform_apply, Pi.add_apply]
  exact integral_add hf hg

/-- Real homogeneity $R_d(c \cdot f)(\xi) = c \, R_d f(\xi)$ of `dPlaneTransform`. -/
theorem dPlaneTransform_smul (c : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (ξ : AffineDPlane n d) :
    dPlaneTransform (c • f) ξ = c * dPlaneTransform f ξ := by
  simp only [dPlaneTransform_apply, Pi.smul_apply, smul_eq_mul, integral_const_mul]

/-- The complex $d$-plane Radon transform of the identically zero function vanishes everywhere. -/
theorem dPlaneTransformC_zero (ξ : AffineDPlane n d) :
    dPlaneTransformC (0 : EuclideanSpace ℝ (Fin n) → ℂ) ξ = 0 := by
  simp [dPlaneTransformC_apply]

/-- Additivity $R_d(f + g)(\xi) = R_d f(\xi) + R_d g(\xi)$ for complex functions Bochner integrable
along $\xi$. -/
theorem dPlaneTransformC_add {f g : EuclideanSpace ℝ (Fin n) → ℂ} (ξ : AffineDPlane n d)
    (hf : Integrable (fun y : ↥ξ.dir ↦ f (y.val + ξ.offset)) volume)
    (hg : Integrable (fun y : ↥ξ.dir ↦ g (y.val + ξ.offset)) volume) :
    dPlaneTransformC (f + g) ξ = dPlaneTransformC f ξ + dPlaneTransformC g ξ := by
  simp only [dPlaneTransformC_apply, Pi.add_apply]
  exact integral_add hf hg

/-- Complex homogeneity $R_d(c \cdot f)(\xi) = c \, R_d f(\xi)$ of `dPlaneTransformC`. -/
theorem dPlaneTransformC_smul (c : ℂ) (f : EuclideanSpace ℝ (Fin n) → ℂ) (ξ : AffineDPlane n d) :
    dPlaneTransformC (c • f) ξ = c * dPlaneTransformC f ξ := by
  simp only [dPlaneTransformC_apply, Pi.smul_apply, smul_eq_mul, integral_const_mul]

private noncomputable def subspaceMapIsometryEquiv
    (A : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (σ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    ↥σ ≃ₗᵢ[ℝ] ↥(σ.map A.toLinearEquiv.toLinearMap) where
  toFun y := ⟨A y.val, Submodule.mem_map_of_mem y.property⟩
  map_add' _ _ := Subtype.ext (A.map_add _ _)
  map_smul' c _ := Subtype.ext (A.map_smul c _)
  invFun z := ⟨A.symm z.val, by
    rcases Submodule.mem_map.mp z.property with ⟨y, hy, hyz⟩
    have h : A.symm (A y) = A.symm z.val := congr_arg A.symm hyz
    rw [A.symm_apply_apply] at h
    rwa [← h]⟩
  left_inv y := Subtype.ext (A.symm_apply_apply y.val)
  right_inv z := Subtype.ext (A.apply_symm_apply z.val)
  norm_map' y := A.norm_map y.val

private lemma integral_subspace_eq_of_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {σ₁ σ₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))} (hσ : σ₁ = σ₂)
    (g : EuclideanSpace ℝ (Fin n) → E) :
    (∫ y : ↥σ₁, g y.val) = ∫ y : ↥σ₂, g y.val := by
  subst hσ
  rfl

private theorem dPlaneTransformE_mapIsometry
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → E) (ξ : AffineDPlane n d) :
    (∫ z : ↥(ξ.mapIsometry A).dir, f (A.symm (z.val + (ξ.mapIsometry A).offset))) =
      ∫ y : ↥ξ.dir, f (y.val + ξ.offset) := by
  rw [integral_subspace_eq_of_eq (AffineDPlane.mapIsometry_dir A ξ)
    (fun z ↦ f (A.symm (z + (ξ.mapIsometry A).offset)))]
  let e := (subspaceMapIsometryEquiv A ξ.dir).toHomeomorph.toMeasurableEquiv
  have hmp : MeasurePreserving e volume volume :=
    (subspaceMapIsometryEquiv A ξ.dir).measurePreserving
  rw [← hmp.integral_comp'
    (fun z : ↥(ξ.dir.map A.toLinearEquiv.toLinearMap) ↦
      f (A.symm (z.val + (ξ.mapIsometry A).offset)))]
  congr 1 with y
  have hvec : (e y).val + (ξ.mapIsometry A).offset = A (y.val + ξ.offset) := by
    rw [AffineDPlane.mapIsometry_offset]
    change A y.val + A ξ.offset = A (y.val + ξ.offset)
    exact (A.map_add y.val ξ.offset).symm
  change f (A.symm ((e y).val + (ξ.mapIsometry A).offset)) = f (y.val + ξ.offset)
  rw [hvec, A.symm_apply_apply]

/-- Orthogonal covariance of `dPlaneTransform`:
$R_d(f \circ A^{-1})(A\xi) = R_d f(\xi)$ for every linear isometry
$A : \mathbb{R}^n \simeq_{\ell i}[\mathbb{R}] \mathbb{R}^n$. -/
theorem dPlaneTransform_mapIsometry
    (A : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (ξ : AffineDPlane n d) :
    dPlaneTransform (f ∘ A.symm) (ξ.mapIsometry A) = dPlaneTransform f ξ := by
  rw [dPlaneTransform_apply, dPlaneTransform_apply]
  exact dPlaneTransformE_mapIsometry A f ξ

/-- Orthogonal covariance of `dPlaneTransformC`:
$R_d(f \circ A^{-1})(A\xi) = R_d f(\xi)$ for every linear isometry
$A : \mathbb{R}^n \simeq_{\ell i}[\mathbb{R}] \mathbb{R}^n$. -/
theorem dPlaneTransformC_mapIsometry
    (A : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → ℂ) (ξ : AffineDPlane n d) :
    dPlaneTransformC (f ∘ A.symm) (ξ.mapIsometry A) = dPlaneTransformC f ξ := by
  rw [dPlaneTransformC_apply, dPlaneTransformC_apply]
  exact dPlaneTransformE_mapIsometry A f ξ

private theorem dPlaneTransformE_translate
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → E) (ξ : AffineDPlane n d) :
    (∫ y : ↥(ξ.translate v).dir, f (y.val + (ξ.translate v).offset)) =
      ∫ y : ↥ξ.dir, f (y.val + ξ.offset + v) := by
  rw [integral_subspace_eq_of_eq (AffineDPlane.translate_dir v ξ)
    (fun y ↦ f (y + (ξ.translate v).offset))]
  let y₀ : ↥ξ.dir :=
    ⟨-ξ.dir.starProjection v, ξ.dir.neg_mem (Submodule.starProjection_apply_mem ξ.dir v)⟩
  have hshift : ∀ y : ↥ξ.dir,
      y.val + (ξ.translate v).offset = (y + y₀).val + ξ.offset + v := fun y ↦ by
    rw [translate_offset_eq_add_starProjection]
    change y.val + (ξ.offset + ξ.dirᗮ.starProjection v) =
      (y.val + -ξ.dir.starProjection v) + ξ.offset + v
    rw [← sub_starProjection_orthogonal_eq_starProjection ξ.dir v]
    abel
  simp_rw [hshift]
  have hmp : MeasurePreserving (MeasurableEquiv.addRight y₀) volume volume :=
    measurePreserving_add_right volume y₀
  exact hmp.integral_comp' (fun y : ↥ξ.dir ↦ f (y.val + ξ.offset + v))

/-- Translation covariance of `dPlaneTransform`:
$R_d f(\xi + v) = R_d(f(\cdot + v))(\xi)$. -/
theorem dPlaneTransform_translate
    (v : EuclideanSpace ℝ (Fin n)) (f : EuclideanSpace ℝ (Fin n) → ℝ) (ξ : AffineDPlane n d) :
    dPlaneTransform f (ξ.translate v) = dPlaneTransform (fun x ↦ f (x + v)) ξ := by
  rw [dPlaneTransform_apply, dPlaneTransform_apply]
  exact dPlaneTransformE_translate v f ξ

/-- Translation covariance of `dPlaneTransformC`:
$R_d f(\xi + v) = R_d(f(\cdot + v))(\xi)$. -/
theorem dPlaneTransformC_translate
    (v : EuclideanSpace ℝ (Fin n)) (f : EuclideanSpace ℝ (Fin n) → ℂ) (ξ : AffineDPlane n d) :
    dPlaneTransformC f (ξ.translate v) = dPlaneTransformC (fun x ↦ f (x + v)) ξ := by
  rw [dPlaneTransformC_apply, dPlaneTransformC_apply]
  exact dPlaneTransformE_translate v f ξ

private theorem dPlaneTransformE_scale
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : ℝ} (hc : c ≠ 0)
    (f : EuclideanSpace ℝ (Fin n) → E) (ξ : AffineDPlane n d) :
    (∫ y : ↥(ξ.scale c).dir, f (y.val + (ξ.scale c).offset)) =
      (|c| ^ d) • ∫ y : ↥ξ.dir, f (c • (y.val + ξ.offset)) := by
  rw [integral_subspace_eq_of_eq (AffineDPlane.scale_dir c ξ)
    (fun y ↦ f (y + (ξ.scale c).offset))]
  simp only [AffineDPlane.scale_offset]
  have hcomp := Measure.integral_comp_inv_smul (volume : Measure ↥ξ.dir)
    (fun y : ↥ξ.dir ↦ f (c • (y.val + ξ.offset))) c
  rw [ξ.finrank_dir, abs_pow] at hcomp
  rw [← hcomp]
  congr 1 with y
  have hy : c • ((c⁻¹ • y).val + ξ.offset) = y.val + c • ξ.offset := by
    change c • (c⁻¹ • y.val + ξ.offset) = y.val + c • ξ.offset
    rw [smul_add, smul_inv_smul₀ hc]
  rw [hy]

/-- Dilation covariance of `dPlaneTransform`: for $c \neq 0$,
$R_d f(c\xi) = |c|^d R_d(f(c\,\cdot))(\xi)$. -/
theorem dPlaneTransform_scale
    {c : ℝ} (hc : c ≠ 0) (f : EuclideanSpace ℝ (Fin n) → ℝ) (ξ : AffineDPlane n d) :
    dPlaneTransform f (ξ.scale c) = |c| ^ d * dPlaneTransform (fun x ↦ f (c • x)) ξ := by
  rw [dPlaneTransform_apply, dPlaneTransform_apply, dPlaneTransformE_scale hc f ξ, smul_eq_mul]

/-- Dilation covariance of `dPlaneTransformC`: for $c \neq 0$,
$R_d f(c\xi) = |c|^d R_d(f(c\,\cdot))(\xi)$. -/
theorem dPlaneTransformC_scale
    {c : ℝ} (hc : c ≠ 0) (f : EuclideanSpace ℝ (Fin n) → ℂ) (ξ : AffineDPlane n d) :
    dPlaneTransformC f (ξ.scale c) =
      ((|c| ^ d : ℝ) : ℂ) * dPlaneTransformC (fun x ↦ f (c • x)) ξ := by
  rw [dPlaneTransformC_apply, dPlaneTransformC_apply, dPlaneTransformE_scale hc f ξ,
    Complex.real_smul]

/-- Hyperplane bridge ($d = n - 1$): for a unit vector $\omega \in \mathbb{R}^n$ ($\|\omega\| = 1$)
and signed offset $s \in \mathbb{R}$, the $(n - 1)$-plane Radon transform on
`AffineDPlane.ofHyperplane ω hω s` coincides with `MeasureTheory.radonTransform`. -/
theorem dPlaneTransformC_ofHyperplane
    (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (ω : EuclideanSpace ℝ (Fin n)) (hω : ‖ω‖ = 1) (s : ℝ) :
    dPlaneTransformC f (AffineDPlane.ofHyperplane ω hω s) = radonTransform f ω s := by
  rw [dPlaneTransformC_apply, radonTransform_apply,
    integral_subspace_eq_of_eq (AffineDPlane.ofHyperplane_dir ω hω s)
      (fun y ↦ f (y + (AffineDPlane.ofHyperplane ω hω s).offset))]
  simp only [AffineDPlane.ofHyperplane_offset]
  congr 1 with y
  exact congr_arg f (add_comm y.val (s • ω))

/-- Real hyperplane bridge ($d = n - 1$): complexifying `dPlaneTransform` along
`AffineDPlane.ofHyperplane ω hω s` agrees with `MeasureTheory.radonTransform` of
$x \mapsto (f(x) : \mathbb{C})$. -/
theorem ofReal_dPlaneTransform_ofHyperplane
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (ω : EuclideanSpace ℝ (Fin n)) (hω : ‖ω‖ = 1) (s : ℝ) :
    ((dPlaneTransform f (AffineDPlane.ofHyperplane ω hω s) : ℝ) : ℂ) =
      radonTransform (fun x ↦ (f x : ℂ)) ω s := by
  rw [ofReal_dPlaneTransform, dPlaneTransformC_ofHyperplane]

end DPlaneRadonTransform

section DPlaneFourierSliceAndInjectivity

open InnerProductSpace Module
open scoped FourierTransform

variable {n d : ℕ}

private lemma starProjection_eq_zero_of_mem_orthogonal
    {σ : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ σᗮ) :
    σ.starProjection z = 0 := by
  have horth := Submodule.starProjection_orthogonal_val (K := σ) z
  have hself : σᗮ.starProjection z = z := Submodule.starProjection_eq_self_iff.mpr hz
  rw [hself] at horth
  exact sub_eq_self.mp horth.symm

private lemma starProjection_orthogonal_eq_zero_of_mem
    {σ : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ σ) :
    σᗮ.starProjection y = 0 := by
  rw [Submodule.starProjection_orthogonal_val,
    Submodule.starProjection_eq_self_iff.mpr hy, sub_self]

/-- Orthogonal subspace slice equivalence
$\sigma \oplus_2 \sigma^\perp \simeq_{\ell i}[\mathbb{R}] \mathbb{R}^n$ sending
$(y, z) \mapsto y + z$. -/
noncomputable def orthogonalSubspaceSliceLinearEquiv
    (σ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    WithLp 2 (↥σ × ↥σᗮ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun yz := (WithLp.ofLp yz).1.val + (WithLp.ofLp yz).2.val
  map_add' p q := by
    simp only [WithLp.ofLp_add, Prod.fst_add, Prod.snd_add, Submodule.coe_add]
    abel
  map_smul' c p := by
    simp only [WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul_of_tower,
      RingHom.id_apply, smul_add]
  invFun x := WithLp.toLp 2
    (⟨σ.starProjection x, Submodule.starProjection_apply_mem σ x⟩,
     ⟨σᗮ.starProjection x, Submodule.starProjection_apply_mem σᗮ x⟩)
  left_inv yz := by
    apply WithLp.ofLp_injective 2
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · dsimp only
      rw [map_add, Submodule.starProjection_eq_self_iff.mpr (WithLp.ofLp yz).1.property,
        starProjection_eq_zero_of_mem_orthogonal (WithLp.ofLp yz).2.property, add_zero]
    · dsimp only
      rw [map_add, starProjection_orthogonal_eq_zero_of_mem (WithLp.ofLp yz).1.property,
        Submodule.starProjection_eq_self_iff.mpr (WithLp.ofLp yz).2.property, zero_add]
  right_inv x := (DFunLike.congr_fun
    (Submodule.id_eq_sum_starProjection_self_orthogonalComplement (K := σ)) x).symm
  norm_map' yz := by
    have horth : ⟪(WithLp.ofLp yz).1.val, (WithLp.ofLp yz).2.val⟫_ℝ = 0 :=
      Submodule.inner_right_of_mem_orthogonal (WithLp.ofLp yz).1.property
          (WithLp.ofLp yz).2.property
    have h1 : ‖(WithLp.ofLp yz).1.val + (WithLp.ofLp yz).2.val‖ ^ 2 =
        ‖(WithLp.ofLp yz).1‖ ^ 2 + ‖(WithLp.ofLp yz).2‖ ^ 2 := by
      rw [norm_add_sq_real, horth, mul_zero, add_zero, Submodule.norm_coe, Submodule.norm_coe]
    have h2 : ‖yz‖ ^ 2 = ‖(WithLp.ofLp yz).1‖ ^ 2 + ‖(WithLp.ofLp yz).2‖ ^ 2 := by
      simpa using WithLp.prod_norm_sq_eq_of_L2 (x := yz)
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (h1.trans h2.symm)

/-- Pointwise evaluation of `MeasureTheory.orthogonalSubspaceSliceLinearEquiv`. -/
@[simp, grind =]
theorem orthogonalSubspaceSliceLinearEquiv_apply
    (σ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (yz : WithLp 2 (↥σ × ↥σᗮ)) :
    orthogonalSubspaceSliceLinearEquiv σ yz = (WithLp.ofLp yz).1.val + (WithLp.ofLp yz).2.val := by
  simp [orthogonalSubspaceSliceLinearEquiv]

/-- Measurable orthogonal subspace slice equivalence
$(\sigma \times \sigma^\perp) \simeq_m \mathbb{R}^n$ sending $(y, z) \mapsto y + z$. -/
noncomputable def orthogonalSubspaceSliceMeasurableEquiv
    (σ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    (↥σ × ↥σᗮ) ≃ᵐ EuclideanSpace ℝ (Fin n) :=
  (MeasurableEquiv.toLp 2 (↥σ × ↥σᗮ)).trans
    (orthogonalSubspaceSliceLinearEquiv σ).toHomeomorph.toMeasurableEquiv

/-- Pointwise evaluation of `MeasureTheory.orthogonalSubspaceSliceMeasurableEquiv`. -/
@[simp, grind =]
theorem orthogonalSubspaceSliceMeasurableEquiv_apply
    (σ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (yz : ↥σ × ↥σᗮ) :
    orthogonalSubspaceSliceMeasurableEquiv σ yz = yz.1.val + yz.2.val := by
  simp [orthogonalSubspaceSliceMeasurableEquiv]

/-- The orthogonal subspace slice bijection $\sigma \times \sigma^\perp \simeq_m \mathbb{R}^n$
preserves Lebesgue product volume and $n$-dimensional Lebesgue volume. -/
theorem measurePreserving_orthogonalSubspaceSliceMeasurableEquiv
    (σ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    MeasurePreserving (orthogonalSubspaceSliceMeasurableEquiv σ) (volume.prod volume) volume :=
  (WithLp.volume_preserving_toLp ↥σ ↥σᗮ).trans
    (orthogonalSubspaceSliceLinearEquiv σ).measurePreserving

private lemma integrable_comp_orthogonalSubspaceSliceMeasurableEquiv
    {E : Type*} [NormedAddCommGroup E]
    (σ : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    {f : EuclideanSpace ℝ (Fin n) → E} (hf : Integrable f volume) :
    Integrable (fun yz : ↥σ × ↥σᗮ ↦ f (orthogonalSubspaceSliceMeasurableEquiv σ yz))
      (volume.prod volume) :=
  ((measurePreserving_orthogonalSubspaceSliceMeasurableEquiv σ).integrable_comp_emb
    (orthogonalSubspaceSliceMeasurableEquiv σ).measurableEmbedding).mpr hf

/-- Orthogonal subspace Fubini decomposition: for any submodule $\sigma \le \mathbb{R}^n$ and
Bochner integrable $f \colon \mathbb{R}^n \to E$,
$\int_{\mathbb{R}^n} f(x)\,dx = \int_{\sigma^\perp} \int_\sigma f(y + z)\,dy\,dz$. -/
theorem integral_comp_orthogonalSubspaceSlice
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (σ : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    {f : EuclideanSpace ℝ (Fin n) → E} (hf : Integrable f volume) :
    ∫ x, f x = ∫ z : ↥σᗮ, ∫ y : ↥σ, f (y.val + z.val) := by
  rw [← (measurePreserving_orthogonalSubspaceSliceMeasurableEquiv σ).integral_comp' f,
    integral_prod_symm _ (integrable_comp_orthogonalSubspaceSliceMeasurableEquiv σ hf)]
  simp only [orthogonalSubspaceSliceMeasurableEquiv_apply]

/-- $d$-Plane Fourier-slice identity: for every $d$-dimensional subspace $\sigma \le \mathbb{R}^n$,
every $f \in L^1(\mathbb{R}^n; \mathbb{C})$, and every frequency $\eta \in \sigma^\perp$,
$(\mathcal{F} f)(\eta) = \int_{\sigma^\perp} \mathbf{e}(-\langle z, \eta \rangle) \,
R_d f(\sigma + z)\,dz$. -/
theorem fourier_dPlaneTransformC
    (σ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (hσ : Module.finrank ℝ σ = d)
    {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf : Integrable f volume)
    {η : EuclideanSpace ℝ (Fin n)} (hη : η ∈ σᗮ) :
    𝓕 f η = ∫ z : ↥σᗮ, 𝐞 (-⟪z.val, η⟫_ℝ) • dPlaneTransformC f ⟨σ, hσ, z.val, z.property⟩ := by
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ 𝐞 (-⟪x, η⟫_ℝ) • f x) volume := by
    have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ (𝐞 (-⟪x, η⟫_ℝ) : ℂ)) := by
      fun_prop
    simpa [Circle.smul_def] using
      hf.bdd_mul hcont.aestronglyMeasurable
        (Filter.Eventually.of_forall fun x ↦ le_of_eq (Circle.norm_coe _))
  rw [Real.fourier_eq, integral_comp_orthogonalSubspaceSlice σ hint]
  congr 1 with z
  rw [dPlaneTransformC_apply]
  dsimp only
  simp_rw [Circle.smul_def]
  have hinner : ∀ y : ↥σ, ⟪y.val + z.val, η⟫_ℝ = ⟪z.val, η⟫_ℝ := fun y ↦ by
    rw [inner_add_left, Submodule.inner_right_of_mem_orthogonal y.property hη, zero_add]
  simp_rw [hinner]
  exact integral_const_mul (↑(𝐞 (-⟪z.val, η⟫_ℝ)) : ℂ) (fun y : ↥σ ↦ f (y.val + z.val))

private lemma exists_submodule_le_finrank_eq
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin n))) {k : ℕ} (hk : k ≤ Module.finrank ℝ W) :
    ∃ σ : Submodule ℝ (EuclideanSpace ℝ (Fin n)), σ ≤ W ∧ Module.finrank ℝ σ = k := by
  let b := Module.finBasis ℝ W
  let σ' : Submodule ℝ W := Submodule.span ℝ (Set.range (b ∘ Fin.castLE hk))
  have hσ'_dim : Module.finrank ℝ σ' = k := by
    rw [finrank_span_eq_card (b.linearIndependent.comp (Fin.castLE hk) (Fin.castLE_injective hk)),
      Fintype.card_fin]
  refine ⟨σ'.map W.subtype, Submodule.map_subtype_le W σ', ?_⟩
  rw [(Submodule.equivMapOfInjective W.subtype W.injective_subtype σ').symm.finrank_eq, hσ'_dim]

/-- For every $d < n$ and every vector $\eta \in \mathbb{R}^n$, there exists a $d$-dimensional
subspace $\sigma \le \mathbb{R}^n$ orthogonal to $\eta$. -/
theorem exists_submodule_finrank_eq_of_mem_orthogonal (hd : d < n)
    (η : EuclideanSpace ℝ (Fin n)) :
    ∃ σ : Submodule ℝ (EuclideanSpace ℝ (Fin n)), Module.finrank ℝ σ = d ∧ η ∈ σᗮ := by
  have hspan : Module.finrank ℝ (ℝ ∙ η) ≤ 1 := by
    by_cases hη : η = 0
    · rw [hη, Submodule.span_zero_singleton, finrank_bot]
      exact zero_le_one
    · rw [finrank_span_singleton hη]
  have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ η)
  rw [finrank_euclideanSpace_fin] at hsum
  have hle : d ≤ Module.finrank ℝ (ℝ ∙ η)ᗮ := by omega
  obtain ⟨σ, hσ_le, hσ_dim⟩ := exists_submodule_le_finrank_eq (ℝ ∙ η)ᗮ hle
  refine ⟨σ, hσ_dim, ?_⟩
  exact Submodule.orthogonal_le hσ_le
    (Submodule.le_orthogonal_orthogonal (ℝ ∙ η) (Submodule.mem_span_singleton_self η))

/-- Almost-everywhere $L^1$ injectivity of the complex $d$-plane Radon transform for $d < n$:
if $f \in L^1(\mathbb{R}^n; \mathbb{C})$ satisfies $R_d f(\xi) = 0$ for every affine $d$-plane
$\xi$, then $f = 0$ almost everywhere on $\mathbb{R}^n$. -/
theorem ae_eq_zero_of_integrable_of_dPlaneTransformC_eq_zero (hd : d < n)
    {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf : Integrable f volume)
    (h0 : ∀ ξ : AffineDPlane n d, dPlaneTransformC f ξ = 0) :
    f =ᵐ[volume] 0 := by
  refine ae_eq_zero_of_integrable_of_fourier_eq_zero hf fun η ↦ ?_
  obtain ⟨σ, hσ, hη⟩ := exists_submodule_finrank_eq_of_mem_orthogonal hd η
  rw [fourier_dPlaneTransformC σ hσ hf hη]
  simp_rw [h0]
  simp

/-- Global injectivity of the real $d$-plane Radon transform on $C_c(\mathbb{R}^n, \mathbb{R})$ for
$d < n$: if $f \colon \mathbb{R}^n \to \mathbb{R}$ is continuous with compact support and
$R_d f(\xi) = 0$ for every affine $d$-plane $\xi$, then $f = 0$. -/
theorem eq_zero_of_dPlaneTransform_eq_zero (hdn : d < n)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_cont : Continuous f) (hf_cpt : HasCompactSupport f)
    (h0 : ∀ ξ : AffineDPlane n d, dPlaneTransform f ξ = 0) :
    f = 0 := by
  let fC : EuclideanSpace ℝ (Fin n) → ℂ := fun x ↦ (f x : ℂ)
  have hfC_cont : Continuous fC := Complex.continuous_ofReal.comp hf_cont
  have hfC_cpt : HasCompactSupport fC := hf_cpt.comp_left Complex.ofReal_zero
  have hfC_int : Integrable fC volume := hfC_cont.integrable_of_hasCompactSupport hfC_cpt
  have h0C : ∀ ξ : AffineDPlane n d, dPlaneTransformC fC ξ = 0 := fun ξ ↦ by
    rw [← ofReal_dPlaneTransform, h0 ξ, Complex.ofReal_zero]
  have hae : fC =ᵐ[volume] 0 := ae_eq_zero_of_integrable_of_dPlaneTransformC_eq_zero hdn hfC_int h0C
  have hzeroC : fC = 0 := (hfC_cont.ae_eq_iff_eq volume continuous_zero).mp hae
  ext x
  exact Complex.ofReal_eq_zero.mp (congr_fun hzeroC x)

/-- Non-vacuity witness: for every $d \le n$, there exist a continuous compactly supported function
$f \colon \mathbb{R}^n \to \mathbb{R}$ and an affine $d$-plane $\xi$ in $\mathbb{R}^n$ with
$R_d f(\xi) \neq 0$. -/
theorem exists_dPlaneTransform_ne_zero (hd : d ≤ n) :
    ∃ (f : EuclideanSpace ℝ (Fin n) → ℝ) (ξ : AffineDPlane n d),
      Continuous f ∧ HasCompactSupport f ∧ dPlaneTransform f ξ ≠ 0 := by
  have hle : d ≤ Module.finrank ℝ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) := by
    rw [finrank_top, finrank_euclideanSpace_fin]
    exact hd
  obtain ⟨σ, _, hσ⟩ := exists_submodule_le_finrank_eq
    (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) hle
  let ξ : AffineDPlane n d := ⟨σ, hσ, 0, σᗮ.zero_mem⟩
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ max (1 - ‖x‖) 0
  have hf_cont : Continuous f := (continuous_const.sub continuous_norm).max continuous_const
  have hf_cpt : HasCompactSupport f := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1) fun x hx ↦ ?_
    rw [Function.mem_support] at hx
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt
    push Not at hgt
    exact hx (max_eq_right (by linarith))
  have hslice_pos : 0 < dPlaneTransform f ξ := by
    rw [dPlaneTransform_apply]
    have hsub_cont : Continuous (fun y : ↥σ ↦ f (y.val + (0 : EuclideanSpace ℝ (Fin n)))) :=
      hf_cont.comp (continuous_subtypeVal.add continuous_const)
    have hsub_cpt : HasCompactSupport (fun y : ↥σ ↦ f (y.val +
        (0 : EuclideanSpace ℝ (Fin n)))) := by
      have hι : Topology.IsClosedEmbedding (fun y : ↥σ ↦ y.val + (0 : EuclideanSpace ℝ (Fin n))) :=
        (Homeomorph.addRight (0 : EuclideanSpace ℝ (Fin n))).isClosedEmbedding.comp
          σ.isClosed_of_finiteDimensional.isClosedEmbedding_subtypeVal
      exact hf_cpt.comp_isClosedEmbedding hι
    exact hsub_cont.integral_pos_of_hasCompactSupport_nonneg_ne_zero hsub_cpt
      (fun _ ↦ le_max_right _ 0) (x := 0) (by dsimp only [ξ]; simp [f])
  exact ⟨f, ξ, hf_cont, hf_cpt, hslice_pos.ne'⟩

end DPlaneFourierSliceAndInjectivity

end MeasureTheory
