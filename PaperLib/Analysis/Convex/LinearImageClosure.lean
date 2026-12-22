/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.Intrinsic
public import TauCeti.Analysis.Convex.Recession.Basic

import PaperLib.Analysis.Convex.Straszewicz
import PaperLib.Analysis.PolyhedralBanach.FacePoly
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Relative Interiors, Recession Cones, and Closedness of Linear Images

Finite-dimensional real convex analysis governing how closures, relative (`intrinsic`) interiors,
and recession cones interact with intersections, affine slices, and linear maps:
1. **Intersections and affine slices via relative interiors**: every affine subspace coincides
   with its intrinsic interior (`AffineSubspace.intrinsicInterior_coe`). When the intrinsic
   interiors of two convex sets in a finite-dimensional real normed space meet, closure commutes
   with intersection (`Convex.closure_inter_eq_inter_closure`). Consequently, if an affine slice
   `{η ∈ U | B η = b}` of a convex set `U` meets `intrinsicInterior ℝ U`, then both
   `intrinsicInterior` and `closure` commute with slicing
   (`Convex.intrinsicInterior_inter_affine_eq`, `Convex.closure_inter_affine_eq`).
2. **Commutation of relative interior with linear maps**: any linear map out of a
   finite-dimensional real normed space sends `intrinsicInterior ℝ S` into
   `intrinsicInterior ℝ (A '' S)` (`LinearMap.image_intrinsicInterior_subset`), and on convex sets
   commutes with `intrinsicInterior` (`Convex.intrinsicInterior_linear_image`).
3. **Closedness and recession cones of linear images**: if `C` is closed and convex in a
   finite-dimensional real normed space and `Set.recessionCone ℝ C` meets `LinearMap.ker A`
   trivially whenever `C` is nonempty, then `A '' C` is closed
   (`Convex.isClosed_linear_image_of_recessionCone_ker`, `Convex.isClosed_linear_image`),
   `Set.recessionCone ℝ (A '' C) = (Set.recessionCone ℝ C).map A` when `C` is nonempty
   (`Convex.recessionCone_linear_image_eq`), and `closure (A '' D) = A '' closure D` for general
   convex `D` (`Convex.closure_linear_image_eq_image_closure`).
4. **Projected affine slices of convex sets**: combining affine-slice closure with linear-image
   closedness yields the exact closure formula for `{μ | ∃ η ∈ U, A η = μ ∧ B η = b}` under either
   kernel-recession triviality on `{η ∈ closure U | B η = b}`
   (`Convex.closure_linear_image_inter_affine_eq`) or recession triviality on the zero-slice
   `{η ∈ closure U | A η = 0 ∧ B η = b}`
   (`Convex.closure_linear_image_inter_affine_eq_of_zero_slice`).
5. **Planar sharpness and non-vacuity witnesses**: the planar hyperbola epigraph branch
   `Convex.hyperbolaBranch` witnesses failure of closedness when `(0, 1)` lies in the recession
   kernel (`Convex.not_isClosed_fst_image_hyperbolaBranch`), an open-quadrant simplex slice
   provides a non-vacuous witness (`Convex.closure_linear_image_quadrant_slice_eq_Icc`), and a
   punctured-boundary square witnesses sharpness of the relative-interior qualification
   (`Convex.exists_closure_inter_affine_ne_without_intrinsicInterior`).

## Main declarations

* `AffineSubspace.intrinsicInterior_coe`, `Convex.intrinsicInterior_inter_affine_eq`,
  `Convex.closure_inter_eq_inter_closure`, `Convex.closure_inter_affine_eq`: intrinsic interiors of
  affine subspaces and commutation of `intrinsicInterior` and `closure` with convex intersections
  and affine slices.
* `LinearMap.closure_image_closure_of_finiteDimensional`,
  `LinearMap.image_intrinsicInterior_subset`,
  `LinearMap.intrinsicInterior_subset_preimage_intrinsicInterior_image`,
  `Convex.intrinsicInterior_linear_image`: commutation of `intrinsicInterior` with linear maps.
* `Set.map_recessionCone_le`, `Convex.isClosed_linear_image_of_recessionCone_ker`,
  `Convex.isClosed_linear_image`, `Convex.recessionCone_linear_image_eq`,
  `Convex.closure_linear_image_eq_image_closure`: closedness and recession cones of linear images.
* `Convex.closure_linear_image_inter_affine_eq`,
  `Convex.closure_linear_image_inter_affine_eq_of_zero_slice`: closure of projected affine slices
  of convex sets.
* `Convex.hyperbolaBranch`, `Convex.hyperbolaBranch_def`, `Convex.mem_hyperbolaBranch_iff`,
  `Convex.nonempty_hyperbolaBranch`, `Convex.convex_hyperbolaBranch`,
  `Convex.isClosed_hyperbolaBranch`, `Convex.zero_one_mem_recessionCone_hyperbolaBranch`,
  `Convex.fst_image_hyperbolaBranch_eq_Ioi`, `Convex.not_isClosed_fst_image_hyperbolaBranch`,
  `Convex.closure_linear_image_quadrant_slice_eq_Icc`,
  `Convex.exists_closure_inter_affine_ne_without_intrinsicInterior`: planar sharpness and
  non-vacuity witnesses.

## References

* Soroosh Shafiee, Fatma Kılınç-Karzan, *Constrained Optimization of Rank-One Functions with
  Indicator Variables*, arXiv:2303.18158 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology

/-! ### Section 1: Closure of Intersections and Affine Slices via Relative Interiors -/

namespace AffineSubspace

section IntrinsicInteriorCoe

variable {𝕜 V P : Type*} [Ring 𝕜] [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace P]
  [AddTorsor V P]

/-- Every affine subspace coincides with its own intrinsic interior. -/
@[simp, grind =]
theorem intrinsicInterior_coe (s : AffineSubspace 𝕜 P) :
    intrinsicInterior 𝕜 (s : Set P) = (s : Set P) := by
  refine Subset.antisymm intrinsicInterior_subset fun x hx ↦ ?_
  rw [TauCeti.mem_intrinsicInterior_iff_eventually, affineSpan_coe]
  exact ⟨hx, Eventually.of_forall fun _ hy ↦ hy⟩

end IntrinsicInteriorCoe

end AffineSubspace

namespace Convex

section AffineSlice

/-- Helper expressing a linear fibre `{η : E | B η = b}` as an affine subspace of `E`. -/
private def affineFibre {E G : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup G] [Module ℝ G]
    (B : E →ₗ[ℝ] G) (b : G) : AffineSubspace ℝ E :=
  (affineSpan ℝ ({b} : Set G)).comap B.toAffineMap

private lemma coe_affineFibre {E G : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup G] [Module ℝ G] (B : E →ₗ[ℝ] G) (b : G) :
    (affineFibre B b : Set E) = {η : E | B η = b} := by
  ext η
  simp [affineFibre]

/-- If the intrinsic interior of a convex set `U` in a real normed space meets an affine fibre
`{η | B η = b}`, then taking `intrinsicInterior` commutes with intersecting `U` with that fibre. -/
theorem intrinsicInterior_inter_affine_eq {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup G] [Module ℝ G] {U : Set E} (hU : Convex ℝ U) (B : E →ₗ[ℝ] G) (b : G)
    (hri : ∃ η ∈ intrinsicInterior ℝ U, B η = b) :
    intrinsicInterior ℝ {η ∈ U | B η = b} = {η ∈ intrinsicInterior ℝ U | B η = b} := by
  let M : AffineSubspace ℝ E := affineFibre B b
  have hM_coe : (M : Set E) = {η : E | B η = b} := coe_affineFibre B b
  have hU_inter : {η ∈ U | B η = b} = U ∩ (M : Set E) := by
    ext η; simp [hM_coe]
  have hriU_inter : {η ∈ intrinsicInterior ℝ U | B η = b} =
      intrinsicInterior ℝ U ∩ (M : Set E) := by
    ext η; simp [hM_coe]
  obtain ⟨η₀, hη₀U, hη₀B⟩ := hri
  have hne : (intrinsicInterior ℝ U ∩ intrinsicInterior ℝ (M : Set E)).Nonempty := by
    rw [M.intrinsicInterior_coe, hM_coe]
    exact ⟨η₀, hη₀U, hη₀B⟩
  rw [hU_inter, hriU_inter, TauCeti.intrinsicInterior_inter hU M.convex hne,
    M.intrinsicInterior_coe]

/-- In a finite-dimensional real normed space, if the intrinsic interiors of two convex sets `C`
and `D` have nonempty intersection, then `closure (C ∩ D) = closure C ∩ closure D`. -/
theorem closure_inter_eq_inter_closure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {C D : Set E} (hC : Convex ℝ C) (hD : Convex ℝ D)
    (h : (intrinsicInterior ℝ C ∩ intrinsicInterior ℝ D).Nonempty) :
    closure (C ∩ D) = closure C ∩ closure D := by
  have hcl_ne : (intrinsicInterior ℝ (closure C) ∩ intrinsicInterior ℝ (closure D)).Nonempty := by
    rwa [hC.intrinsicInterior_closure_eq, hD.intrinsicInterior_closure_eq]
  have hri_eq : intrinsicInterior ℝ (C ∩ D) = intrinsicInterior ℝ (closure C ∩ closure D) := by
    rw [TauCeti.intrinsicInterior_inter hC hD h,
      TauCeti.intrinsicInterior_inter hC.closure hD.closure hcl_ne,
      hC.intrinsicInterior_closure_eq, hD.intrinsicInterior_closure_eq]
  calc
    closure (C ∩ D) = closure (intrinsicInterior ℝ (C ∩ D)) :=
      (hC.inter hD).closure_intrinsicInterior_eq_closure.symm
    _ = closure (intrinsicInterior ℝ (closure C ∩ closure D)) := by rw [hri_eq]
    _ = closure C ∩ closure D :=
      (hC.closure.inter hD.closure).closure_intrinsicInterior_eq_of_isClosed
        (isClosed_closure.inter isClosed_closure)

/-- In a finite-dimensional real normed space `E`, if a convex set `U` contains an
intrinsic-interior point satisfying `B η = b` for a linear map `B : E →ₗ[ℝ] G`, then closure
commutes with slicing by `B η = b`. -/
theorem closure_inter_affine_eq {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [AddCommGroup G] [Module ℝ G] {U : Set E} (hU : Convex ℝ U)
    (B : E →ₗ[ℝ] G) (b : G) (hri : ∃ η ∈ intrinsicInterior ℝ U, B η = b) :
    closure {η ∈ U | B η = b} = {η ∈ closure U | B η = b} := by
  let M : AffineSubspace ℝ E := affineFibre B b
  have hM_coe : (M : Set E) = {η : E | B η = b} := coe_affineFibre B b
  have hU_inter : {η ∈ U | B η = b} = U ∩ (M : Set E) := by
    ext η; simp [hM_coe]
  have hclU_inter : {η ∈ closure U | B η = b} = closure U ∩ (M : Set E) := by
    ext η; simp [hM_coe]
  obtain ⟨η₀, hη₀U, hη₀B⟩ := hri
  have hne : (intrinsicInterior ℝ U ∩ intrinsicInterior ℝ (M : Set E)).Nonempty := by
    rw [M.intrinsicInterior_coe, hM_coe]
    exact ⟨η₀, hη₀U, hη₀B⟩
  rw [hU_inter, hclU_inter, hU.closure_inter_eq_inter_closure M.convex hne,
    M.isClosed_of_finiteDimensional.closure_eq]

end AffineSlice

end Convex

/-! ### Section 2: Commutation of Relative Interior with Linear Maps -/

namespace LinearMap

section IntrinsicInteriorLinearImage

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- On a finite-dimensional real normed space, the closure of `A '' closure S` equals
`closure (A '' S)` for every linear map `A : E →ₗ[ℝ] F` and subset `S ⊆ E`. -/
theorem closure_image_closure_of_finiteDimensional (A : E →ₗ[ℝ] F) (S : Set E) :
    closure (A '' closure S) = closure (A '' S) :=
  closure_image_closure A.continuous_of_finiteDimensional

/-- Any linear map from a finite-dimensional real normed space maps `intrinsicInterior ℝ S` into
`intrinsicInterior ℝ (A '' S)`. -/
theorem image_intrinsicInterior_subset (A : E →ₗ[ℝ] F) (S : Set E) :
    A '' intrinsicInterior ℝ S ⊆ intrinsicInterior ℝ (A '' S) := by
  rintro _ ⟨x, hx, rfl⟩
  let V : Submodule ℝ E := (affineSpan ℝ S).direction
  let W : Submodule ℝ F := (affineSpan ℝ (A '' S)).direction
  have hWV : W = V.map A := by
    dsimp only [V, W]
    rw [← LinearMap.coe_toAffineMap (f := A), ← AffineSubspace.map_span A.toAffineMap S,
      AffineSubspace.map_direction]
    rfl
  have hW_fin : FiniteDimensional ℝ W := by
    rw [hWV]
    infer_instance
  let L : V →ₗ[ℝ] W :=
    { toFun := fun v ↦ ⟨A v.val, hWV ▸ Submodule.mem_map_of_mem v.property⟩
      map_add' := fun u v ↦ Subtype.ext (map_add A u.val v.val)
      map_smul' := fun c v ↦ Subtype.ext (map_smul A c v.val) }
  have hL_surj : Function.Surjective L := by
    rintro ⟨w, hw⟩
    obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp (hWV ▸ hw)
    exact ⟨⟨v, hv⟩, rfl⟩
  have hL_open : IsOpenMap L := L.isOpenMap_of_finiteDimensional hL_surj
  have h0_nhds : L '' {v : V | x + (v : E) ∈ S} ∈ 𝓝 (⟨0, W.zero_mem⟩ : (W : Set F)) := by
    change L '' {v : V | x + (v : E) ∈ S} ∈ 𝓝 (0 : W)
    simpa only [map_zero] using
      hL_open.image_mem_nhds (TauCeti.setOf_add_mem_mem_nhds_of_mem_intrinsicInterior hx)
  obtain ⟨U₀, hU₀_nhds, hU₀_sub⟩ := (mem_nhds_subtype (W : Set F) ⟨0, W.zero_mem⟩ _).mp h0_nhds
  have hxS : x ∈ S := intrinsicInterior_subset hx
  have hAx_aff : A x ∈ affineSpan ℝ (A '' S) := subset_affineSpan ℝ _ ⟨x, hxS, rfl⟩
  rw [TauCeti.mem_intrinsicInterior_iff_eventually]
  refine ⟨hAx_aff, ?_⟩
  have hev : ∀ᶠ y in 𝓝 (A x), y - A x ∈ U₀ :=
    ((continuous_id.sub continuous_const).tendsto' (A x) 0 (sub_self (A x))).eventually hU₀_nhds
  filter_upwards [hev] with y hyU₀ hy_aff
  have hyW : y - A x ∈ W := AffineSubspace.vsub_mem_direction hy_aff hAx_aff
  obtain ⟨v, hvS, hv_eq⟩ := hU₀_sub (a := ⟨y - A x, hyW⟩) hyU₀
  have hAv : A v.val = y - A x := congrArg Subtype.val hv_eq
  refine ⟨x + v.val, hvS, ?_⟩
  rw [map_add, hAv, add_sub_cancel]

/-- For any linear map `A : E →ₗ[ℝ] F` from a finite-dimensional real normed space and any subset
`S ⊆ E`, `intrinsicInterior ℝ S ⊆ A ⁻¹' intrinsicInterior ℝ (A '' S) ∩ S`. -/
theorem intrinsicInterior_subset_preimage_intrinsicInterior_image (A : E →ₗ[ℝ] F) (S : Set E) :
    intrinsicInterior ℝ S ⊆ A ⁻¹' intrinsicInterior ℝ (A '' S) ∩ S := fun x hx ↦
  ⟨A.image_intrinsicInterior_subset S ⟨x, hx, rfl⟩, intrinsicInterior_subset hx⟩

end IntrinsicInteriorLinearImage

end LinearMap

namespace Convex

section IntrinsicInteriorLinearImage

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- On a finite-dimensional real normed space, intrinsic interior commutes with any linear map on a
convex set: `intrinsicInterior ℝ (A '' C) = A '' intrinsicInterior ℝ C`. -/
theorem intrinsicInterior_linear_image {C : Set E} (hC : Convex ℝ C) (A : E →ₗ[ℝ] F) :
    intrinsicInterior ℝ (A '' C) = A '' intrinsicInterior ℝ C := by
  refine Subset.antisymm (fun y hy ↦ ?_) (A.image_intrinsicInterior_subset C)
  have hy_mem : y ∈ A '' C := intrinsicInterior_subset hy
  have ⟨w₀, hx_mem, _⟩ := hy_mem
  obtain ⟨x₀, hx₀⟩ := Set.Nonempty.intrinsicInterior hC ⟨w₀, hx_mem⟩
  have hAx₀_aff : A x₀ ∈ affineSpan ℝ (A '' C) :=
    subset_affineSpan ℝ _ ⟨x₀, intrinsicInterior_subset hx₀, rfl⟩
  have hy_aff : y ∈ affineSpan ℝ (A '' C) := subset_affineSpan ℝ _ hy_mem
  have hv : y - A x₀ ∈ (affineSpan ℝ (A '' C)).direction :=
    AffineSubspace.vsub_mem_direction hy_aff hAx₀_aff
  have hev := TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hy hv
  obtain ⟨ε, hε_img, hε_pos⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi 0))).exists
  replace hε_pos : 0 < ε := mem_Ioi.mp hε_pos
  obtain ⟨x₁, hx₁C, hAx₁⟩ := hε_img
  let x : E := (ε / (1 + ε)) • x₀ + (1 / (1 + ε)) • x₁
  have hx_ri : x ∈ intrinsicInterior ℝ C :=
    hC.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior hx₀
      (subset_intrinsicClosure hx₁C)
      ⟨ε / (1 + ε), 1 / (1 + ε), by positivity, by positivity, by field_simp; ring, rfl⟩
  refine ⟨x, hx_ri, ?_⟩
  dsimp only [x]
  rw [map_add, map_smul, map_smul, hAx₁]
  match_scalars
  · field_simp; ring
  · field_simp

end IntrinsicInteriorLinearImage

end Convex

/-! ### Section 3: Closedness and Recession Cones of Linear Images -/

namespace Set

section MapRecessionCone

variable {R E F : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]
  [AddCommMonoid E] [Module R E] [AddCommMonoid F] [Module R F]

/-- Any linear map sends recession directions of a set `S` into recession directions of `A '' S`. -/
theorem map_recessionCone_le (A : E →ₗ[R] F) (S : Set E) :
    (Set.recessionCone R S).map A ≤ Set.recessionCone R (A '' S) := by
  intro w hw
  obtain ⟨v, hv, rfl⟩ := PointedCone.mem_map.mp hw
  rw [Set.mem_recessionCone] at hv ⊢
  rintro _ ⟨x, hx, rfl⟩ t ht
  exact ⟨x + t • v, hv x hx t ht, by rw [map_add, map_smul]⟩

end MapRecessionCone

end Set

namespace Convex

section LinearImageClosedness

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Helper: if `x k ∈ C` for a closed convex set `C`, `0 ≤ r k`, `r k → 0`, and `r k • x k → v`,
then `v ∈ Set.recessionCone ℝ C`. -/
private lemma mem_recessionCone_of_tendsto_smul {C : Set E} (hC : Convex ℝ C) (hCcl : IsClosed C)
    {x : ℕ → E} (hx : ∀ k, x k ∈ C) {r : ℕ → ℝ} (hr_nonneg : ∀ᶠ k in atTop, 0 ≤ r k)
    (hr0 : Tendsto r atTop (𝓝 0)) {v : E} (hv : Tendsto (fun k ↦ r k • x k) atTop (𝓝 v)) :
    v ∈ Set.recessionCone ℝ C := by
  rw [Set.mem_recessionCone]
  intro z hz t ht
  let w : ℕ → ℝ := fun k ↦ t * r k
  have hw0 : Tendsto w atTop (𝓝 0) := by
    simpa only [w, mul_zero] using hr0.const_mul t
  have hw_lt : ∀ᶠ k in atTop, w k < 1 := hw0.eventually (Iio_mem_nhds zero_lt_one)
  have hw_nonneg : ∀ᶠ k in atTop, 0 ≤ w k := hr_nonneg.mono fun k hk ↦ mul_nonneg ht hk
  have hcomb_mem : ∀ᶠ k in atTop, (1 - w k) • z + t • (r k • x k) ∈ C := by
    filter_upwards [hw_nonneg, hw_lt] with k hk0 hk1
    rw [← mul_smul]
    exact hC hz (hx k) (sub_nonneg.mpr hk1.le) hk0 (sub_add_cancel 1 (w k))
  have hcomb_lim : Tendsto (fun k ↦ (1 - w k) • z + t • (r k • x k)) atTop (𝓝 (z + t • v)) := by
    have h1 : Tendsto (fun k ↦ (1 - w k) • z) atTop (𝓝 z) := by
      simpa only [sub_zero, one_smul] using
        ((tendsto_const_nhds (x := (1 : ℝ))).sub hw0).smul_const z
    exact h1.add (hv.const_smul t)
  exact hCcl.mem_of_tendsto hcomb_lim hcomb_mem

/-- Helper: `k ↦ ((k : ℝ) + 1)⁻¹` tends to `0` as `k → ∞`. -/
private lemma tendsto_inv_natCast_add_one :
    Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

variable [FiniteDimensional ℝ E]

/-- Asymptotic compactness helper: if `C` is closed and convex with
`Set.recessionCone ℝ C ∩ ker A = {0}`, `x n ∈ C`, `1 ≤ s n`, and `‖(s n)⁻¹ • A (x n)‖ ≤ K`, then
`‖(s n)⁻¹ • x n‖` is bounded. -/
private lemma exists_norm_smul_le_of_recessionCone_ker {C : Set E} (hC : Convex ℝ C)
    (hCcl : IsClosed C) (A : E →ₗ[ℝ] F) (hrec : ∀ η ∈ Set.recessionCone ℝ C, A η = 0 → η = 0)
    {x : ℕ → E} (hx : ∀ n, x n ∈ C) {s : ℕ → ℝ} (hs : ∀ n, 1 ≤ s n) {K : ℝ}
    (hK : ∀ n, ‖(s n)⁻¹ • A (x n)‖ ≤ K) :
    ∃ M : ℝ, ∀ n, ‖(s n)⁻¹ • x n‖ ≤ M := by
  by_contra hunb
  push Not at hunb
  choose φ hφ using fun k : ℕ ↦ hunb ((k : ℝ) + 1)
  have hs_pos : ∀ n, 0 < s n := fun n ↦ zero_lt_one.trans_le (hs n)
  have hs_inv_le : ∀ n, (s n)⁻¹ ≤ 1 := fun n ↦ inv_le_one_of_one_le₀ (hs n)
  have hx_gt : ∀ k : ℕ, (k : ℝ) + 1 < ‖x (φ k)‖ := fun k ↦ by
    have hle : ‖(s (φ k))⁻¹ • x (φ k)‖ ≤ ‖x (φ k)‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hs_pos (φ k)).le)]
      exact mul_le_of_le_one_left (norm_nonneg _) (hs_inv_le (φ k))
    exact (hφ k).trans_le hle
  have hx_ne : ∀ k : ℕ, x (φ k) ≠ 0 := fun k hk0 ↦ by
    have := hx_gt k
    rw [hk0, norm_zero] at this
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  let d : ℕ → E := fun k ↦ ‖x (φ k)‖⁻¹ • x (φ k)
  have hd_sphere : ∀ k, d k ∈ Metric.sphere (0 : E) 1 := fun k ↦ by
    rw [mem_sphere_zero_iff_norm]
    exact norm_smul_inv_norm (hx_ne k)
  obtain ⟨η, hη_sphere, ψ, hψ_mono, hd_lim⟩ := (isCompact_sphere (0 : E) 1).tendsto_subseq hd_sphere
  have hr_nonneg : ∀ᶠ j in atTop, 0 ≤ ‖x (φ (ψ j))‖⁻¹ :=
    Eventually.of_forall fun j ↦ inv_nonneg.mpr (norm_nonneg _)
  have hr0 : Tendsto (fun j ↦ ‖x (φ (ψ j))‖⁻¹) atTop (𝓝 0) := by
    refine squeeze_zero (fun j ↦ inv_nonneg.mpr (norm_nonneg _)) (fun j ↦ ?_)
      (tendsto_inv_natCast_add_one.comp hψ_mono.tendsto_atTop)
    exact inv_anti₀ (by positivity) (hx_gt (ψ j)).le
  have hη_rec : η ∈ Set.recessionCone ℝ C :=
    mem_recessionCone_of_tendsto_smul hC hCcl (fun j ↦ hx (φ (ψ j))) hr_nonneg hr0 hd_lim
  have hAd_bound : ∀ k : ℕ, ‖A (d k)‖ ≤ ((k : ℝ) + 1)⁻¹ * max K 0 := fun k ↦ by
    let u_k : E := (s (φ k))⁻¹ • x (φ k)
    have hxk_eq : x (φ k) = s (φ k) • u_k := (smul_inv_smul₀ (hs_pos (φ k)).ne' (x (φ k))).symm
    have hdk_eq : d k = ‖u_k‖⁻¹ • u_k := by
      dsimp only [d]
      rw [hxk_eq, norm_smul, Real.norm_of_nonneg (hs_pos (φ k)).le, mul_inv, mul_comm, mul_smul,
        inv_smul_smul₀ (hs_pos (φ k)).ne']
    have hAu_eq : A u_k = (s (φ k))⁻¹ • A (x (φ k)) := map_smul A (s (φ k))⁻¹ (x (φ k))
    rw [hdk_eq, map_smul, hAu_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    refine mul_le_mul (inv_anti₀ (by positivity) (hφ k).le)
      ((hK (φ k)).trans (le_max_left K 0)) (norm_nonneg _) (by positivity)
  have hAd_zero : Tendsto (fun j ↦ A (d (ψ j))) atTop (𝓝 0) := by
    have hlim_rhs : Tendsto (fun j ↦ ((ψ j : ℝ) + 1)⁻¹ * max K 0) atTop (𝓝 (0 * max K 0)) :=
      Tendsto.mul_const (max K 0) (tendsto_inv_natCast_add_one.comp hψ_mono.tendsto_atTop)
    rw [zero_mul] at hlim_rhs
    exact tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ hAd_bound (ψ j)) hlim_rhs)
  have hAd_lim : Tendsto (fun j ↦ A (d (ψ j))) atTop (𝓝 (A η)) :=
    (A.continuous_of_finiteDimensional.tendsto η).comp hd_lim
  have hη0 : η = 0 := hrec η hη_rec (tendsto_nhds_unique hAd_lim hAd_zero)
  have hnorm1 : ‖η‖ = 1 := mem_sphere_zero_iff_norm.mp hη_sphere
  rw [hη0, norm_zero] at hnorm1
  exact zero_ne_one hnorm1

/-- If `C` is a closed convex subset of a finite-dimensional real normed space `E`, `A : E →ₗ[ℝ] F`
is linear into a real normed space `F`, and whenever `C` is nonempty every recession direction of
`C` in `ker A` is `0`, then `A '' C` is closed in `F`. -/
theorem isClosed_linear_image_of_recessionCone_ker {C : Set E} (hC : Convex ℝ C)
    (hCcl : IsClosed C) (A : E →ₗ[ℝ] F)
    (hrec : C.Nonempty → ∀ η ∈ Set.recessionCone ℝ C, A η = 0 → η = 0) :
    IsClosed (A '' C) := by
  rcases C.eq_empty_or_nonempty with rfl | hne
  · simp
  refine IsSeqClosed.isClosed fun y z hy hlim ↦ ?_
  choose x hxC hAx using hy
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim 1 zero_lt_one
  have hK' : ∀ n, ‖(1 : ℝ)⁻¹ • A (x (n + N))‖ ≤ ‖z‖ + 1 := fun n ↦ by
    rw [inv_one, one_smul, hAx (n + N)]
    have hdist : ‖y (n + N) - z‖ < 1 := by
      simpa only [dist_eq_norm] using hN (n + N) (Nat.le_add_left N n)
    linarith [norm_sub_norm_le (y (n + N)) z]
  obtain ⟨M, hM⟩ := exists_norm_smul_le_of_recessionCone_ker hC hCcl A (hrec hne)
    (fun n ↦ hxC (n + N)) (fun _ ↦ le_rfl) hK'
  have hx_ball : ∀ n, x (n + N) ∈ Metric.closedBall (0 : E) (max M 0) := fun n ↦ by
    rw [mem_closedBall_zero_iff]
    exact (by simpa using hM n : ‖x (n + N)‖ ≤ M).trans (le_max_left M 0)
  obtain ⟨x₀, -, ψ, hψ_mono, hx_lim⟩ :=
    (isCompact_closedBall (0 : E) (max M 0)).tendsto_subseq hx_ball
  have hx₀C : x₀ ∈ C :=
    hCcl.mem_of_tendsto hx_lim (Eventually.of_forall fun j ↦ hxC (ψ j + N))
  have hAx_lim : Tendsto (fun j ↦ y (ψ j + N)) atTop (𝓝 (A x₀)) := by
    have hcomp : (fun j ↦ y (ψ j + N)) = fun j ↦ A (x (ψ j + N)) :=
      funext fun j ↦ (hAx (ψ j + N)).symm
    rw [hcomp]
    exact (A.continuous_of_finiteDimensional.tendsto x₀).comp hx_lim
  have hy_sub_lim : Tendsto (fun j ↦ y (ψ j + N)) atTop (𝓝 z) :=
    (tendsto_add_atTop_iff_nat N).mpr hlim |>.comp hψ_mono.tendsto_atTop
  exact ⟨x₀, hx₀C, tendsto_nhds_unique hAx_lim hy_sub_lim⟩

/-- If `C` is a closed convex subset of a finite-dimensional real normed space `E` and every
`η ∈ Set.recessionCone ℝ C` with `A η = 0` satisfies `η = 0`, then `A '' C` is closed in `F`. -/
theorem isClosed_linear_image {C : Set E} (hC : Convex ℝ C) (hCcl : IsClosed C) (A : E →ₗ[ℝ] F)
    (hrec : ∀ η ∈ Set.recessionCone ℝ C, A η = 0 → η = 0) :
    IsClosed (A '' C) :=
  hC.isClosed_linear_image_of_recessionCone_ker hCcl A fun _ ↦ hrec

/-- For a nonempty closed convex subset `C` of a finite-dimensional real normed space `E` and a
linear map `A : E →ₗ[ℝ] F` such that `Set.recessionCone ℝ C` meets `ker A` trivially, the recession
cone of `A '' C` equals `(Set.recessionCone ℝ C).map A`. -/
theorem recessionCone_linear_image_eq {C : Set E} (hC : Convex ℝ C) (hCcl : IsClosed C)
    (hne : C.Nonempty) (A : E →ₗ[ℝ] F)
    (hrec : ∀ η ∈ Set.recessionCone ℝ C, A η = 0 → η = 0) :
    Set.recessionCone ℝ (A '' C) = (Set.recessionCone ℝ C).map A := by
  refine le_antisymm (fun w hw ↦ ?_) (Set.map_recessionCone_le A C)
  obtain ⟨x₀, hx₀⟩ := hne
  let s : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  have hs1 : ∀ n, 1 ≤ s n := fun n ↦ by
    dsimp only [s]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hs_pos : ∀ n, 0 < s n := fun n ↦ zero_lt_one.trans_le (hs1 n)
  have hmem : ∀ n, A x₀ + s n • w ∈ A '' C := fun n ↦
    Set.mem_recessionCone.mp hw (A x₀) ⟨x₀, hx₀, rfl⟩ (s n) (hs_pos n).le
  choose x hxC hAx using hmem
  have hAu_eq : ∀ n, (s n)⁻¹ • A (x n) = (s n)⁻¹ • A x₀ + w := fun n ↦ by
    rw [hAx n, smul_add, smul_smul, inv_mul_cancel₀ (hs_pos n).ne', one_smul]
  have hAu_bound : ∀ n, ‖(s n)⁻¹ • A (x n)‖ ≤ ‖A x₀‖ + ‖w‖ := fun n ↦ by
    rw [hAu_eq n]
    have hle : ‖(s n)⁻¹ • A x₀‖ ≤ ‖A x₀‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hs_pos n).le)]
      exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (hs1 n))
    linarith [norm_add_le ((s n)⁻¹ • A x₀) w]
  obtain ⟨M, hM⟩ := exists_norm_smul_le_of_recessionCone_ker hC hCcl A hrec hxC hs1 hAu_bound
  let u : ℕ → E := fun n ↦ (s n)⁻¹ • x n
  have hu_ball : ∀ n, u n ∈ Metric.closedBall (0 : E) (max M 0) := fun n ↦
    mem_closedBall_zero_iff.mpr ((hM n).trans (le_max_left M 0))
  obtain ⟨v, -, ψ, hψ_mono, hu_lim⟩ :=
    (isCompact_closedBall (0 : E) (max M 0)).tendsto_subseq hu_ball
  have hr_nonneg : ∀ᶠ j in atTop, 0 ≤ (s (ψ j))⁻¹ :=
    Eventually.of_forall fun j ↦ inv_nonneg.mpr (hs_pos (ψ j)).le
  have hr0 : Tendsto (fun j ↦ (s (ψ j))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_natCast_add_one.comp hψ_mono.tendsto_atTop
  have hv_rec : v ∈ Set.recessionCone ℝ C :=
    mem_recessionCone_of_tendsto_smul hC hCcl (fun j ↦ hxC (ψ j)) hr_nonneg hr0 hu_lim
  have hAu_lim₁ : Tendsto (fun j ↦ A (u (ψ j))) atTop (𝓝 (A v)) :=
    (A.continuous_of_finiteDimensional.tendsto v).comp hu_lim
  have hAu_lim₂ : Tendsto (fun j ↦ A (u (ψ j))) atTop (𝓝 w) := by
    have hcomp : (fun j ↦ A (u (ψ j))) = fun j ↦ (s (ψ j))⁻¹ • A x₀ + w :=
      funext fun j ↦ by dsimp only [u]; rw [map_smul, hAu_eq (ψ j)]
    rw [hcomp]
    simpa only [zero_smul, zero_add] using (hr0.smul_const (A x₀)).add_const w
  exact PointedCone.mem_map.mpr ⟨v, hv_rec, tendsto_nhds_unique hAu_lim₁ hAu_lim₂⟩

/-- If `D` is convex in a finite-dimensional real normed space `E` and whenever `D` is nonempty
every recession direction of `closure D` in `ker A` is `0`, then
`closure (A '' D) = A '' closure D`. -/
theorem closure_linear_image_eq_image_closure {D : Set E} (hD : Convex ℝ D) (A : E →ₗ[ℝ] F)
    (hrec : D.Nonempty → ∀ η ∈ Set.recessionCone ℝ (closure D), A η = 0 → η = 0) :
    closure (A '' D) = A '' closure D := by
  rw [← A.closure_image_closure_of_finiteDimensional D]
  refine (hD.closure.isClosed_linear_image_of_recessionCone_ker isClosed_closure A ?_).closure_eq
  intro hcl_ne
  exact hrec (closure_nonempty_iff.mp hcl_ne)

end LinearImageClosedness

end Convex

/-! ### Section 4: Closure of Projected Affine Slices of Convex Sets -/

namespace Convex

section ProjectedAffineSlice

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [AddCommGroup G] [Module ℝ G]

/-- Closure formula for a projected affine slice of a convex set: if `U ⊆ E` is convex in a
finite-dimensional real normed space `E`, `∃ η ∈ intrinsicInterior ℝ U, B η = b`, and every
recession direction of `{η ∈ closure U | B η = b}` in `ker A` is `0`, then
`closure {μ : F | ∃ η ∈ U, A η = μ ∧ B η = b} = {μ : F | ∃ η ∈ closure U, A η = μ ∧ B η = b}`. -/
theorem closure_linear_image_inter_affine_eq {U : Set E} (hU : Convex ℝ U)
    (A : E →ₗ[ℝ] F) (B : E →ₗ[ℝ] G) (b : G)
    (hri : ∃ η ∈ intrinsicInterior ℝ U, B η = b)
    (hrec : ∀ η ∈ Set.recessionCone ℝ {η ∈ closure U | B η = b}, A η = 0 → η = 0) :
    closure {μ : F | ∃ η ∈ U, A η = μ ∧ B η = b} =
      {μ : F | ∃ η ∈ closure U, A η = μ ∧ B η = b} := by
  set S₀ : Set E := {η ∈ U | B η = b}
  set S : Set E := {η ∈ closure U | B η = b}
  have hS₀_img : {μ : F | ∃ η ∈ U, A η = μ ∧ B η = b} = A '' S₀ := by
    ext μ; simp [S₀, and_left_comm, and_comm]
  have hS_img : {μ : F | ∃ η ∈ closure U, A η = μ ∧ B η = b} = A '' S := by
    ext μ; simp [S, and_left_comm, and_comm]
  have hS₀_conv : Convex ℝ S₀ := hU.inter ((convex_singleton b).linear_preimage B)
  have hcl_S₀ : closure S₀ = S := hU.closure_inter_affine_eq B b hri
  rw [hS₀_img, hS_img, ← hcl_S₀]
  refine hS₀_conv.closure_linear_image_eq_image_closure A fun _ η hη ↦ ?_
  rw [hcl_S₀] at hη
  exact hrec η hη

/-- Zero-slice recession variant of `Convex.closure_linear_image_inter_affine_eq`: if `U ⊆ E` is
convex in a finite-dimensional real normed space `E`, `∃ η ∈ intrinsicInterior ℝ U, B η = b`, and
every vector in `Set.recessionCone ℝ {η ∈ closure U | A η = 0 ∧ B η = b}` vanishes (under the
convention `Set.recessionCone ℝ ∅ = ⊤`), then
`closure {μ : F | ∃ η ∈ U, A η = μ ∧ B η = b} = {μ : F | ∃ η ∈ closure U, A η = μ ∧ B η = b}`. -/
theorem closure_linear_image_inter_affine_eq_of_zero_slice {U : Set E} (hU : Convex ℝ U)
    (A : E →ₗ[ℝ] F) (B : E →ₗ[ℝ] G) (b : G)
    (hri : ∃ η ∈ intrinsicInterior ℝ U, B η = b)
    (hrec₀ : ∀ η ∈ Set.recessionCone ℝ {η ∈ closure U | A η = 0 ∧ B η = b}, η = 0) :
    closure {μ : F | ∃ η ∈ U, A η = μ ∧ B η = b} =
      {μ : F | ∃ η ∈ closure U, A η = μ ∧ B η = b} := by
  refine hU.closure_linear_image_inter_affine_eq A B b hri fun η hη hAη ↦ hrec₀ η ?_
  rw [Set.mem_recessionCone] at hη ⊢
  rintro x ⟨hxU, hxA, hxB⟩ t ht
  obtain ⟨hxtU, hxtB⟩ := hη x ⟨hxU, hxB⟩ t ht
  exact ⟨hxtU, by rw [map_add, map_smul, hxA, hAη, smul_zero, add_zero], hxtB⟩

end ProjectedAffineSlice

end Convex

/-! ### Section 5: Planar Hyperbola Sharpness and Non-Vacuity Witnesses -/

namespace Convex

section Witnesses

/-- The upper-right planar hyperbola epigraph branch
`{(x₁, x₂) ∈ ℝ × ℝ | 0 < x₁ ∧ 0 ≤ x₂ ∧ 1 ≤ x₁ * x₂}`, used as a sharpness counterexample for
closedness of linear projections when `Set.recessionCone ℝ C ∩ ker A ≠ {0}`. -/
def hyperbolaBranch : Set (ℝ × ℝ) :=
  {x : ℝ × ℝ | 0 < x.1 ∧ 0 ≤ x.2 ∧ 1 ≤ x.1 * x.2}

/-- Defining set presentation of `Convex.hyperbolaBranch`. -/
theorem hyperbolaBranch_def :
    hyperbolaBranch = {x : ℝ × ℝ | 0 < x.1 ∧ 0 ≤ x.2 ∧ 1 ≤ x.1 * x.2} := by
  rfl

@[simp, grind =]
theorem mem_hyperbolaBranch_iff {x : ℝ × ℝ} :
    x ∈ hyperbolaBranch ↔ 0 < x.1 ∧ 0 ≤ x.2 ∧ 1 ≤ x.1 * x.2 := by
  rfl

/-- The planar hyperbola branch `Convex.hyperbolaBranch` is nonempty, containing `(1, 1)`. -/
theorem nonempty_hyperbolaBranch : hyperbolaBranch.Nonempty :=
  ⟨(1, 1), by norm_num [mem_hyperbolaBranch_iff]⟩

/-- The planar hyperbola branch `Convex.hyperbolaBranch` is convex in `ℝ × ℝ`. -/
theorem convex_hyperbolaBranch : Convex ℝ hyperbolaBranch := by
  rintro ⟨x₁, x₂⟩ hx ⟨y₁, y₂⟩ hy a b ha hb hab
  rw [mem_hyperbolaBranch_iff] at hx hy ⊢
  dsimp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hx hy ⊢
  obtain ⟨hx1, hx2, hx3⟩ := hx
  obtain ⟨hy1, hy2, hy3⟩ := hy
  have haxby_pos : 0 < a * x₁ + b * y₁ := by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [zero_add] at hab; subst hab; linarith
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hx1) (mul_nonneg hb hy1.le)
  have hprod : 1 ≤ (x₁ * x₂) * (y₁ * y₂) := by nlinarith
  have hcross : 2 ≤ x₁ * y₂ + y₁ * x₂ := by
    nlinarith [sq_nonneg (x₁ * y₂ - y₁ * x₂), mul_nonneg hx1.le hy2, mul_nonneg hy1.le hx2]
  refine ⟨haxby_pos, by positivity, ?_⟩
  have hexpand :
      (a * x₁ + b * y₁) * (a * x₂ + b * y₂) =
        a ^ 2 * (x₁ * x₂) + a * b * (x₁ * y₂ + y₁ * x₂) + b ^ 2 * (y₁ * y₂) := by ring
  have hsq : a ^ 2 + 2 * (a * b) + b ^ 2 = 1 := by nlinarith [hab]
  nlinarith [sq_nonneg a, sq_nonneg b, mul_nonneg ha hb]

/-- The planar hyperbola branch `Convex.hyperbolaBranch` is closed in `ℝ × ℝ`. -/
theorem isClosed_hyperbolaBranch : IsClosed hyperbolaBranch := by
  have heq : hyperbolaBranch = {x : ℝ × ℝ | 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ 1 ≤ x.1 * x.2} := by
    ext ⟨x₁, x₂⟩
    rw [mem_hyperbolaBranch_iff, Set.mem_ofPred_eq]
    refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1.le, h2, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨?_, h2, h3⟩⟩
    exact h1.lt_of_ne' fun h0 ↦ by rw [h0, zero_mul] at h3; norm_num at h3
  rw [heq]
  exact (isClosed_le continuous_const continuous_fst).inter
    ((isClosed_le continuous_const continuous_snd).inter
      (isClosed_le continuous_const (continuous_fst.mul continuous_snd)))

/-- The vertical ray direction `(0, 1)` belongs to `Set.recessionCone ℝ hyperbolaBranch` and lies
in the kernel of `LinearMap.fst ℝ ℝ ℝ`. -/
theorem zero_one_mem_recessionCone_hyperbolaBranch :
    ((0 : ℝ), (1 : ℝ)) ∈ Set.recessionCone ℝ hyperbolaBranch ∧
      LinearMap.fst ℝ ℝ ℝ (0, 1) = 0 ∧ ((0 : ℝ), (1 : ℝ)) ≠ 0 := by
  refine ⟨?_, rfl, fun h ↦ zero_ne_one (congrArg Prod.snd h).symm⟩
  rw [Set.mem_recessionCone]
  rintro ⟨x₁, x₂⟩ hx t ht
  rw [mem_hyperbolaBranch_iff] at hx ⊢
  dsimp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hx ⊢
  obtain ⟨hx1, hx2, hx3⟩ := hx
  exact ⟨by linarith, by linarith, by nlinarith⟩

/-- Projecting `Convex.hyperbolaBranch` onto the first coordinate yields the open ray `Ioi 0`. -/
theorem fst_image_hyperbolaBranch_eq_Ioi :
    LinearMap.fst ℝ ℝ ℝ '' hyperbolaBranch = Ioi 0 := by
  ext t
  simp only [mem_image, Prod.exists, mem_hyperbolaBranch_iff, LinearMap.fst_apply, mem_Ioi]
  refine ⟨fun ⟨x₁, _, ⟨hx1, _, _⟩, htx⟩ ↦ htx ▸ hx1, fun ht ↦ ⟨t, t⁻¹, ?_, rfl⟩⟩
  exact ⟨ht, inv_nonneg.mpr ht.le, le_of_eq (mul_inv_cancel₀ ht.ne').symm⟩

/-- Sharpness of `Convex.isClosed_linear_image`: `Convex.hyperbolaBranch` is closed and convex in
`ℝ × ℝ`, yet its first-coordinate linear projection `Ioi 0` is not closed in `ℝ`, and its zero-fibre
`{x ∈ hyperbolaBranch | x.1 = 0}` is empty so `Set.recessionCone ℝ {x ∈ hyperbolaBranch | x.1 = 0}`
equals `⊤`. -/
theorem not_isClosed_fst_image_hyperbolaBranch :
    ¬ IsClosed (LinearMap.fst ℝ ℝ ℝ '' hyperbolaBranch) ∧
      {x ∈ hyperbolaBranch | LinearMap.fst ℝ ℝ ℝ x = 0} = ∅ := by
  refine ⟨?_, ?_⟩
  · rw [fst_image_hyperbolaBranch_eq_Ioi]
    intro hcl
    have h0 : (0 : ℝ) ∈ Ioi (0 : ℝ) := by
      have : closure (Ioi (0 : ℝ)) = Ioi 0 := hcl.closure_eq
      rw [← this, closure_Ioi]
      exact self_mem_Ici
    exact lt_irrefl 0 h0
  · ext ⟨x₁, x₂⟩
    simp only [Set.mem_ofPred_eq, mem_hyperbolaBranch_iff, LinearMap.fst_apply,
      mem_empty_iff_false, iff_false, not_and]
    rintro ⟨hx1, _, _⟩ hx0
    linarith

/-- Positive non-vacuous witness on the nontrivial space `ℝ × ℝ`: for the open first quadrant
`U = Ioi 0 ×ˢ Ioi 0` (which is convex and not closed), `A = fst`, `B = fst + snd`, and `b = 1`,
all hypotheses of both `Convex.closure_linear_image_inter_affine_eq` and
`Convex.closure_linear_image_inter_affine_eq_of_zero_slice` hold non-vacuously and evaluate
`closure {μ : ℝ | ∃ η ∈ Ioi 0 ×ˢ Ioi 0, η.1 = μ ∧ η.1 + η.2 = 1} = Icc 0 1`. -/
theorem closure_linear_image_quadrant_slice_eq_Icc :
    Nontrivial (ℝ × ℝ) ∧
      (∃ η ∈ intrinsicInterior ℝ (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)),
        (LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ) η = 1) ∧
      (∀ η ∈ Set.recessionCone ℝ
        {η ∈ closure (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) |
          LinearMap.fst ℝ ℝ ℝ η = 0 ∧ (LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ) η = 1},
        η = 0) ∧
      closure {μ : ℝ | ∃ η ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), η.1 = μ ∧ η.1 + η.2 = 1} = Icc 0 1 := by
  let U : Set (ℝ × ℝ) := Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)
  let A : (ℝ × ℝ) →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ ℝ
  let B : (ℝ × ℝ) →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ
  have hU_conv : Convex ℝ U := (convex_Ioi 0).prod (convex_Ioi 0)
  have hU_open : IsOpen U := isOpen_Ioi.prod isOpen_Ioi
  have hhalf_ri : ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∈ intrinsicInterior ℝ U :=
    interior_subset_intrinsicInterior (hU_open.interior_eq.symm ▸ ⟨by norm_num, by norm_num⟩)
  have hri : ∃ η ∈ intrinsicInterior ℝ U, B η = 1 :=
    ⟨(1 / 2, 1 / 2), hhalf_ri, by simp [B]; ring⟩
  have hclU : closure U = Ici (0 : ℝ) ×ˢ Ici (0 : ℝ) := by
    dsimp only [U]; rw [closure_prod_eq, closure_Ioi]
  have hrec₀ : ∀ η ∈ Set.recessionCone ℝ {η ∈ closure U | A η = 0 ∧ B η = 1}, η = 0 := by
    rintro ⟨d₁, d₂⟩ hd
    have h01 : ((0 : ℝ), (1 : ℝ)) ∈ {η ∈ closure U | A η = 0 ∧ B η = 1} := by
      rw [Set.mem_ofPred_eq, hclU]
      exact ⟨⟨le_rfl, zero_le_one⟩, rfl, by simp [B]⟩
    have hstep := Set.mem_recessionCone.mp hd (0, 1) h01 1 zero_le_one
    rw [Set.mem_ofPred_eq] at hstep
    obtain ⟨-, hdA, hdB⟩ := hstep
    simp only [A, B, LinearMap.fst_apply, LinearMap.add_apply, LinearMap.snd_apply, one_smul,
      Prod.mk_add_mk] at hdA hdB
    exact Prod.ext (by dsimp; linarith) (by dsimp; linarith)
  refine ⟨inferInstance, hri, hrec₀, ?_⟩
  have hmain := hU_conv.closure_linear_image_inter_affine_eq_of_zero_slice A B 1 hri hrec₀
  have hgoal_eq :
      {μ : ℝ | ∃ η ∈ U, η.1 = μ ∧ η.1 + η.2 = 1} =
        {μ : ℝ | ∃ η ∈ U, A η = μ ∧ B η = 1} := rfl
  rw [hgoal_eq, hmain, hclU]
  ext μ
  simp only [Set.mem_ofPred_eq, Prod.exists, mem_prod, mem_Ici, A, B, LinearMap.fst_apply,
    LinearMap.add_apply, LinearMap.snd_apply]
  refine ⟨fun ⟨η₁, η₂, ⟨hη1, hη2⟩, hμ, hsum⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨hμ0, hμ1⟩ ↦ ⟨μ, 1 - μ, ⟨hμ0, sub_nonneg.mpr hμ1⟩, rfl, add_sub_cancel μ 1⟩⟩

/-- Sharpness of the relative-interior qualification in `Convex.closure_inter_affine_eq`: on
`ℝ × ℝ`, the set `W = (Ioo 0 1 ×ˢ Ioo 0 1) ∪ {0}` is convex and meets `{η | η.2 = 0}` at `0`, yet
`intrinsicInterior ℝ W` misses `{η | η.2 = 0}` and
`closure {η ∈ W | η.2 = 0} ≠ {η ∈ closure W | η.2 = 0}`. -/
theorem exists_closure_inter_affine_ne_without_intrinsicInterior :
    ∃ W : Set (ℝ × ℝ), Convex ℝ W ∧
      (∃ η ∈ W, LinearMap.snd ℝ ℝ ℝ η = 0) ∧
      (¬ ∃ η ∈ intrinsicInterior ℝ W, LinearMap.snd ℝ ℝ ℝ η = 0) ∧
      closure {η ∈ W | LinearMap.snd ℝ ℝ ℝ η = 0} ≠
        {η ∈ closure W | LinearMap.snd ℝ ℝ ℝ η = 0} := by
  let Q : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1
  let W : Set (ℝ × ℝ) := Q ∪ {(0 : ℝ × ℝ)}
  have hQ_conv : Convex ℝ Q := (convex_Ioo (0 : ℝ) 1).prod (convex_Ioo (0 : ℝ) 1)
  have hsmul_Q : ∀ p ∈ Q, ∀ a : ℝ, 0 < a → a ≤ 1 → a • p ∈ Q := by
    rintro ⟨x₁, x₂⟩ hp a ha0 ha1
    obtain ⟨⟨hx10, hx11⟩, ⟨hx20, hx21⟩⟩ := hp
    dsimp only at hx10 hx11 hx20 hx21
    exact ⟨⟨mul_pos ha0 hx10, by dsimp; nlinarith⟩, ⟨mul_pos ha0 hx20, by dsimp; nlinarith⟩⟩
  have hW_conv : Convex ℝ W := by
    intro x hx y hy a b ha hb hab
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [zero_add] at hab; subst hab; simpa using hy
    rcases eq_or_lt_of_le hb with rfl | hb_pos
    · rw [add_zero] at hab; subst hab; simpa using hx
    rcases hx with hxQ | hx0
    · rcases hy with hyQ | hy0
      · exact Or.inl (hQ_conv hxQ hyQ ha hb hab)
      · rw [mem_singleton_iff.mp hy0, smul_zero, add_zero]
        exact Or.inl (hsmul_Q x hxQ a ha_pos (by linarith))
    · rw [mem_singleton_iff.mp hx0, smul_zero, zero_add]
      rcases hy with hyQ | hy0
      · exact Or.inl (hsmul_Q y hyQ b hb_pos (by linarith))
      · rw [mem_singleton_iff.mp hy0, smul_zero]
        exact Or.inr rfl
  have hclQ : closure Q = Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
    dsimp only [Q]; rw [closure_prod_eq, closure_Ioo zero_ne_one]
  have hclW : closure W = Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
    refine Subset.antisymm (closure_minimal ?_ (isClosed_Icc.prod isClosed_Icc)) ?_
    · rintro p (hpQ | hp0)
      · exact hclQ ▸ subset_closure hpQ
      · rw [mem_singleton_iff.mp hp0]
        exact ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩
    · rw [← hclQ]
      exact closure_mono subset_union_left
  have hsliceW : {η ∈ W | LinearMap.snd ℝ ℝ ℝ η = 0} = {(0 : ℝ × ℝ)} := by
    ext ⟨x₁, x₂⟩
    simp only [Set.mem_ofPred_eq, LinearMap.snd_apply, mem_singleton_iff, Prod.ext_iff, W, Q,
      mem_union, mem_prod, Prod.fst_zero, Prod.snd_zero]
    refine ⟨fun ⟨hW, hx2⟩ ↦ ?_, fun ⟨hx1, hx2⟩ ↦ ⟨Or.inr ⟨hx1, hx2⟩, hx2⟩⟩
    rcases hW with ⟨_, hx20, _⟩ | h0
    · linarith
    · exact h0
  refine ⟨W, hW_conv, ⟨(0, 0), Or.inr rfl, rfl⟩, ?_, ?_⟩
  · rintro ⟨η, hη_ri, hη2⟩
    have hη_mem : η ∈ {p ∈ W | LinearMap.snd ℝ ℝ ℝ p = 0} :=
      ⟨intrinsicInterior_subset hη_ri, hη2⟩
    rw [hsliceW, mem_singleton_iff] at hη_mem
    subst hη_mem
    have hhalf_W : ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∈ W :=
      Or.inl ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
    have hv : ((0 : ℝ), (0 : ℝ)) - (1 / 2, 1 / 2) ∈ (affineSpan ℝ W).direction := by
      rw [direction_affineSpan]
      exact vsub_mem_vectorSpan ℝ (Or.inr rfl) hhalf_W
    have hev := TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hη_ri hv
    obtain ⟨ε, hεW, hε_pos⟩ :=
      ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi 0))).exists
    replace hε_pos : 0 < ε := mem_Ioi.mp hε_pos
    rcases hεW with ⟨⟨h1, _⟩, _⟩ | h0
    · simp only [zero_add, Prod.mk_sub_mk, Prod.smul_mk, smul_eq_mul] at h1
      linarith
    · have h1 := congrArg Prod.fst (mem_singleton_iff.mp h0)
      simp only [zero_add, Prod.mk_sub_mk, Prod.smul_mk, smul_eq_mul, Prod.fst_zero] at h1
      linarith
  · rw [hsliceW, isClosed_singleton.closure_eq]
    intro heq
    have hmem10 : ((1 : ℝ), (0 : ℝ)) ∈ {η ∈ closure W | LinearMap.snd ℝ ℝ ℝ η = 0} := by
      rw [Set.mem_ofPred_eq, hclW]
      exact ⟨⟨⟨zero_le_one, le_rfl⟩, ⟨le_rfl, zero_le_one⟩⟩, rfl⟩
    rw [← heq, mem_singleton_iff] at hmem10
    exact one_ne_zero (congrArg Prod.fst hmem10)

end Witnesses

end Convex
