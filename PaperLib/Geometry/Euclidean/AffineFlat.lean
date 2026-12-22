/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Affine $k$-Flats, Hyperplanes, and Connected Separation

Reusable foundational theory for affine $k$-flats and affine hyperplanes in real vector and inner
product spaces, explicit normal-equation and orthonormal-frame characterizations, hyperplane
separation of connected sets and convex hulls, and low-dimensional Euclidean witnesses.

## Main declarations

- **Affine $k$-flats and hyperplanes (`AffineSubspace`)**:
  - `AffineSubspace.IsKFlat`, `AffineSubspace.isKFlat_def`, `AffineSubspace.IsKFlat.nonempty`,
    `AffineSubspace.IsKFlat.rank_direction`, `AffineSubspace.isKFlat_iff_finrank`,
    `AffineSubspace.IsKFlat.finrank_direction`, `AffineSubspace.isKFlat_zero_iff`
  - `AffineSubspace.IsAffineHyperplane`, `AffineSubspace.isAffineHyperplane_def`,
    `AffineSubspace.IsAffineHyperplane.nonempty`,
    `AffineSubspace.IsAffineHyperplane.isCoatom_direction`,
    `AffineSubspace.isAffineHyperplane_iff_finrank_quotient`,
    `AffineSubspace.isAffineHyperplane_iff_isKFlat_pred`,
    `AffineSubspace.exists_isAffineHyperplane_containing_fin_points`
  - `AffineSubspace.hyperplaneOfNormal`, `AffineSubspace.hyperplaneOfNormal_def`,
    `AffineSubspace.mem_hyperplaneOfNormal`, `AffineSubspace.coe_hyperplaneOfNormal`,
    `AffineSubspace.direction_hyperplaneOfNormal`,
    `AffineSubspace.isAffineHyperplane_hyperplaneOfNormal`,
    `AffineSubspace.isAffineHyperplane_iff_exists_normal`,
    `AffineSubspace.isAffineHyperplane_iff_exists_unit_normal`
  - `AffineSubspace.kFlatOfOrthonormal`, `AffineSubspace.kFlatOfOrthonormal_def`,
    `AffineSubspace.mem_kFlatOfOrthonormal`, `AffineSubspace.coe_kFlatOfOrthonormal`,
    `AffineSubspace.isKFlat_kFlatOfOrthonormal`, `AffineSubspace.isKFlat_iff_exists_orthonormal_eq`
- **Hyperplane separation of connected sets (`EuclideanGeometry`)**:
  - `EuclideanGeometry.isConnected_subset_halfspace_of_disjoint_hyperplane`
  - `EuclideanGeometry.nonempty_inter_hyperplane_iff_convexHull`
- **Planar witnesses (`EuclideanGeometry`)**:
  - `EuclideanGeometry.isAffineHyperplane_verticalLine_r2`,
    `EuclideanGeometry.isKFlat_zero_singleton_r2`,
    `EuclideanGeometry.not_isAffineHyperplane_singleton_r2`

## References

* Sutanoya Chakraborty, Arijit Ghosh, Soumi Nandi, *A geometric proof of the infinite $(p,
  q)$-theorem for hyperplane piercing*, arXiv:2402.10012 (2024) (source licensed under CC BY
  4.0).
-/

public section

open scoped InnerProductSpace

/-! ### 1. Affine $k$-flats and hyperplanes -/

namespace AffineSubspace

section RealModule

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- An affine subspace `H` of a real vector space `E` is a $k$-flat if it is nonempty and its
direction submodule has rank `k`. -/
def IsKFlat (k : ℕ) (H : AffineSubspace ℝ E) : Prop :=
  (H : Set E).Nonempty ∧ Module.rank ℝ H.direction = (k : Cardinal)

lemma isKFlat_def {k : ℕ} {H : AffineSubspace ℝ E} :
    H.IsKFlat k = ((H : Set E).Nonempty ∧ Module.rank ℝ H.direction = (k : Cardinal)) := by rfl

lemma IsKFlat.nonempty {k : ℕ} {H : AffineSubspace ℝ E} (hH : H.IsKFlat k) :
    (H : Set E).Nonempty :=
  hH.1

lemma IsKFlat.rank_direction {k : ℕ} {H : AffineSubspace ℝ E} (hH : H.IsKFlat k) :
    Module.rank ℝ H.direction = (k : Cardinal) :=
  hH.2

/-- In a finite-dimensional real vector space, an affine subspace is a $k$-flat iff it is nonempty
and its direction has `Module.finrank` equal to `k`. -/
theorem isKFlat_iff_finrank [FiniteDimensional ℝ E] {k : ℕ} {H : AffineSubspace ℝ E} :
    H.IsKFlat k ↔ (H : Set E).Nonempty ∧ Module.finrank ℝ H.direction = k := by
  rw [isKFlat_def]; refine and_congr_right fun _ ↦ ?_; rw [← Module.finrank_eq_rank, Nat.cast_inj]

lemma IsKFlat.finrank_direction [FiniteDimensional ℝ E] {k : ℕ} {H : AffineSubspace ℝ E}
    (hH : H.IsKFlat k) : Module.finrank ℝ H.direction = k :=
  (isKFlat_iff_finrank.mp hH).2

/-- An affine subspace is a $0$-flat iff its carrier is a singleton `{x}`. -/
theorem isKFlat_zero_iff {H : AffineSubspace ℝ E} :
    H.IsKFlat 0 ↔ ∃ x : E, (H : Set E) = {x} := by
  rw [isKFlat_def]
  constructor
  · rintro ⟨⟨x, hx⟩, hrank⟩
    have hbot : H.direction = ⊥ := by
      rw [Nat.cast_zero, rank_zero_iff, Submodule.subsingleton_iff_eq_bot] at hrank; exact hrank
    refine ⟨x, Set.ext fun y ↦ ?_⟩
    simp only [SetLike.mem_coe, Set.mem_singleton_iff]
    refine ⟨fun hy ↦ ?_, fun h ↦ h ▸ hx⟩
    have hsub : y - x ∈ H.direction := by simpa [vsub_eq_sub] using vsub_mem_direction hy hx
    rwa [hbot, Submodule.mem_bot, sub_eq_zero] at hsub
  · rintro ⟨x, hx⟩
    have hH : H = mk' x ⊥ := SetLike.coe_injective (by
      rw [hx]; ext y; simp [vsub_eq_sub, sub_eq_zero])
    rw [hH]; exact ⟨mk'_nonempty x ⊥, by simp⟩

/-- An affine subspace `H` of a real vector space `E` is an affine hyperplane if it is nonempty and
its direction is a coatom (codimension-1 submodule) of `E`. -/
def IsAffineHyperplane (H : AffineSubspace ℝ E) : Prop :=
  (H : Set E).Nonempty ∧ IsCoatom H.direction

lemma isAffineHyperplane_def {H : AffineSubspace ℝ E} :
    H.IsAffineHyperplane = ((H : Set E).Nonempty ∧ IsCoatom H.direction) := by rfl

lemma IsAffineHyperplane.nonempty {H : AffineSubspace ℝ E} (hH : H.IsAffineHyperplane) :
    (H : Set E).Nonempty := hH.1

lemma IsAffineHyperplane.isCoatom_direction {H : AffineSubspace ℝ E}
    (hH : H.IsAffineHyperplane) :
    IsCoatom H.direction := hH.2

private lemma isCoatom_iff_finrank_quotient_eq_one [FiniteDimensional ℝ E] (W : Submodule ℝ E) :
    IsCoatom W ↔ Module.finrank ℝ (E ⧸ W) = 1 := by
  have hsum := W.finrank_quotient_add_finrank
  constructor
  · intro hW
    have hlt_dim : Module.finrank ℝ W < Module.finrank ℝ E := Submodule.finrank_lt hW.1
    by_contra hne
    obtain ⟨v, hv⟩ : ∃ v : E, v ∉ W := by
      by_contra h; push Not at h; exact hW.1 (eq_top_iff.mpr fun x _ ↦ h x)
    have hWlt : W < W ⊔ (ℝ ∙ v) := lt_of_le_of_ne le_sup_left fun heq ↦
      hv (heq ▸ (le_sup_right : (ℝ ∙ v) ≤ W ⊔ (ℝ ∙ v)) (Submodule.mem_span_singleton_self v))
    have htop : W ⊔ (ℝ ∙ v) = ⊤ := hW.2 _ hWlt
    have hvne : v ≠ 0 := fun h0 ↦ hv (h0 ▸ W.zero_mem)
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq W (ℝ ∙ v)
    rw [htop, finrank_top, finrank_span_singleton hvne] at hsup; omega
  · intro hq
    refine ⟨fun htop ↦ ?_, fun T hWT ↦ ?_⟩
    · subst htop; rw [finrank_top ℝ E] at hsum
      have h0 : Module.finrank ℝ (E ⧸ (⊤ : Submodule ℝ E)) = 0 := by omega
      exact absurd (hq.symm.trans h0) one_ne_zero
    · have hlt_dim : Module.finrank ℝ W < Module.finrank ℝ T :=
        Submodule.finrank_lt_finrank_of_lt hWT
      have hTle : Module.finrank ℝ T ≤ Module.finrank ℝ E := Submodule.finrank_le T
      exact Submodule.eq_top_of_finrank_eq (by omega)

/-- In a finite-dimensional real vector space, an affine subspace is an affine hyperplane iff it is
nonempty and the quotient by its direction has `Module.finrank` equal to `1`. -/
theorem isAffineHyperplane_iff_finrank_quotient [FiniteDimensional ℝ E]
    {H : AffineSubspace ℝ E} :
    H.IsAffineHyperplane ↔ (H : Set E).Nonempty ∧ Module.finrank ℝ (E ⧸ H.direction) = 1 := by
  rw [isAffineHyperplane_def, isCoatom_iff_finrank_quotient_eq_one]

/-- In a positive-dimensional finite-dimensional real vector space `E`, an affine subspace is an
affine hyperplane iff it is a `(Module.finrank ℝ E - 1)`-flat. -/
theorem isAffineHyperplane_iff_isKFlat_pred [FiniteDimensional ℝ E]
    (hd : 0 < Module.finrank ℝ E) {H : AffineSubspace ℝ E} :
    H.IsAffineHyperplane ↔ H.IsKFlat (Module.finrank ℝ E - 1) := by
  rw [isAffineHyperplane_iff_finrank_quotient, isKFlat_iff_finrank]
  have hsum := H.direction.finrank_quotient_add_finrank
  exact and_congr_right fun _ ↦ by omega

/-- Any `Module.finrank ℝ E` points in a positive-dimensional finite-dimensional real vector space
`E` are contained in some affine hyperplane. -/
theorem exists_isAffineHyperplane_containing_fin_points [FiniteDimensional ℝ E]
    (hd : 0 < Module.finrank ℝ E) (x : Fin (Module.finrank ℝ E) → E) :
    ∃ H : AffineSubspace ℝ E, H.IsAffineHyperplane ∧ ∀ i, x i ∈ H := by
  let S : AffineSubspace ℝ E := affineSpan ℝ (Set.range x)
  have hS_lt_top : S.direction < ⊤ := by
    have hdir : S.direction = vectorSpan ℝ (Set.range x) := direction_affineSpan ℝ _
    have hle : Module.finrank ℝ (vectorSpan ℝ (Set.range x)) + 1 ≤
        Fintype.card (Fin (Module.finrank ℝ E)) := by
      have : Nonempty (Fin (Module.finrank ℝ E)) := ⟨⟨0, hd⟩⟩
      exact finrank_vectorSpan_range_add_one_le ℝ x
    rw [Fintype.card_fin] at hle; rw [lt_top_iff_ne_top]; intro htop
    rw [hdir] at htop; rw [htop, finrank_top] at hle; omega
  obtain ⟨f, hf_ne, hSf⟩ := S.direction.exists_le_ker_of_lt_top hS_lt_top
  have hker_dim : Module.finrank ℝ (E ⧸ LinearMap.ker f) = 1 := by
    obtain ⟨v, hv⟩ : ∃ v : E, f v ≠ 0 := by
      by_contra h; push Not at h; exact hf_ne (LinearMap.ext h)
    have hrange_top : LinearMap.range f = ⊤ := by
      rw [eq_top_iff]; intro r _; exact ⟨(r / f v) • v, by simp [hv]⟩
    rw [LinearEquiv.finrank_eq f.quotKerEquivRange, hrange_top, finrank_top, Module.finrank_self]
  refine ⟨mk' (x ⟨0, hd⟩) (LinearMap.ker f), ?_, fun i ↦ ?_⟩
  · rw [isAffineHyperplane_iff_finrank_quotient]
    exact ⟨mk'_nonempty _ _, by rw [direction_mk']; exact hker_dim⟩
  · rw [mem_mk']
    exact hSf (vsub_mem_direction (subset_affineSpan ℝ _ ⟨i, rfl⟩)
      (subset_affineSpan ℝ _ ⟨⟨0, hd⟩, rfl⟩))

end RealModule

section InnerProductBasic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The affine hyperplane `{x : E | ⟪u, x⟫_ℝ = c}` with normal vector `u` and offset `c`
(a genuine affine hyperplane whenever `u ≠ 0`). -/
noncomputable def hyperplaneOfNormal (u : E) (c : ℝ) : AffineSubspace ℝ E :=
  mk' ((c / ‖u‖ ^ 2) • u) (ℝ ∙ u)ᗮ

/-- Definitional unfolding of `hyperplaneOfNormal`. -/
lemma hyperplaneOfNormal_def (u : E) (c : ℝ) :
    hyperplaneOfNormal u c = mk' ((c / ‖u‖ ^ 2) • u) (ℝ ∙ u)ᗮ := by rfl

@[simp]
lemma mem_hyperplaneOfNormal {u : E} (hu : u ≠ 0) (c : ℝ) {x : E} :
    x ∈ hyperplaneOfNormal u c ↔ ⟪u, x⟫_ℝ = c := by
  have hu2 : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  rw [hyperplaneOfNormal_def, mem_mk', vsub_eq_sub,
    Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, inner_smul_right,
    real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hu2, sub_eq_zero]

lemma coe_hyperplaneOfNormal {u : E} (hu : u ≠ 0) (c : ℝ) :
    (hyperplaneOfNormal u c : Set E) = {x : E | ⟪u, x⟫_ℝ = c} := by
  ext x; exact mem_hyperplaneOfNormal hu c

lemma direction_hyperplaneOfNormal (u : E) (c : ℝ) :
    (hyperplaneOfNormal u c).direction = (ℝ ∙ u)ᗮ := by
  rw [hyperplaneOfNormal_def, direction_mk']

/-- The affine subspace `{x : E | ∀ i, ⟪U i, x⟫_ℝ = c i}` defined by `r` constraint vectors
`U : Fin r → E` and offsets `c : Fin r → ℝ` (a `(dim E - r)`-flat whenever `U` is orthonormal). -/
noncomputable def kFlatOfOrthonormal {r : ℕ} (U : Fin r → E) (c : Fin r → ℝ) :
    AffineSubspace ℝ E :=
  mk' (∑ j : Fin r, c j • U j) (Submodule.span ℝ (Set.range U))ᗮ

/-- Definitional unfolding of `kFlatOfOrthonormal`. -/
lemma kFlatOfOrthonormal_def {r : ℕ} (U : Fin r → E) (c : Fin r → ℝ) :
    kFlatOfOrthonormal U c = mk' (∑ j : Fin r, c j • U j) (Submodule.span ℝ (Set.range U))ᗮ := by
  rfl

@[simp]
lemma mem_kFlatOfOrthonormal {r : ℕ} {U : Fin r → E} (hU : Orthonormal ℝ U) (c : Fin r → ℝ)
    {x : E} : x ∈ kFlatOfOrthonormal U c ↔ ∀ i : Fin r, ⟪U i, x⟫_ℝ = c i := by
  have hsum : ∀ i : Fin r, (∑ j : Fin r, ⟪U i, c j • U j⟫_ℝ) = c i := fun i ↦ by
    simp_rw [inner_smul_right, orthonormal_iff_ite.mp hU, mul_ite, mul_one, mul_zero]; simp
  rw [kFlatOfOrthonormal_def, mem_mk', vsub_eq_sub, Submodule.mem_orthogonal]
  constructor
  · intro hx i
    have hi : ⟪U i, x - ∑ j : Fin r, c j • U j⟫_ℝ = 0 :=
      hx (U i) (Submodule.subset_span ⟨i, rfl⟩)
    rw [inner_sub_right, sub_eq_zero, inner_sum] at hi; exact hi.trans (hsum i)
  · intro hx v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨i, rfl⟩; rw [inner_sub_right, inner_sum, hx i, hsum i, sub_self]
    · simp
    · intro _ _ _ _ ha hb; rw [inner_add_left, ha, hb, add_zero]
    · intro _ _ _ hb; rw [inner_smul_left, hb, mul_zero]

lemma coe_kFlatOfOrthonormal {r : ℕ} {U : Fin r → E} (hU : Orthonormal ℝ U) (c : Fin r → ℝ) :
    (kFlatOfOrthonormal U c : Set E) = {x : E | ∀ i : Fin r, ⟪U i, x⟫_ℝ = c i} := by
  ext x; exact mem_kFlatOfOrthonormal hU c

end InnerProductBasic

section InnerProductFinDim

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Every `hyperplaneOfNormal u c` with `u ≠ 0` is an affine hyperplane. -/
theorem isAffineHyperplane_hyperplaneOfNormal {u : E} (hu : u ≠ 0) (c : ℝ) :
    (hyperplaneOfNormal u c).IsAffineHyperplane := by
  have hsum := (ℝ ∙ u).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton hu] at hsum
  have hd : 0 < Module.finrank ℝ E := by omega
  rw [isAffineHyperplane_iff_isKFlat_pred hd, isKFlat_iff_finrank, direction_hyperplaneOfNormal]
  exact ⟨mk'_nonempty _ _, by omega⟩

/-- In a finite-dimensional real inner product space, an affine subspace is an affine hyperplane
iff it is the level set `{x | ⟪u, x⟫_ℝ = c}` of a nonzero inner-product functional. -/
theorem isAffineHyperplane_iff_exists_normal {H : AffineSubspace ℝ E} :
    H.IsAffineHyperplane ↔
      ∃ (u : E) (c : ℝ), u ≠ 0 ∧ (H : Set E) = {x : E | ⟪u, x⟫_ℝ = c} := by
  constructor
  · intro hH; obtain ⟨x0, hx0⟩ := hH.nonempty
    have hq : Module.finrank ℝ (E ⧸ H.direction) = 1 :=
      (isAffineHyperplane_iff_finrank_quotient.mp hH).2
    have hsum1 := H.direction.finrank_quotient_add_finrank
    have hsum2 := H.direction.finrank_add_finrank_orthogonal
    have horth : Module.finrank ℝ H.directionᗮ = 1 := by omega
    obtain ⟨u, hu_mem, hu_ne⟩ : ∃ u ∈ H.directionᗮ, u ≠ 0 :=
      (Submodule.ne_bot_iff _).mp fun hbot ↦ by rw [hbot, finrank_bot] at horth; omega
    have hspan : H.directionᗮ = ℝ ∙ u :=
      eq_span_singleton_of_mem_of_finrank_eq_one horth hu_mem hu_ne
    have hdir : H.direction = (ℝ ∙ u)ᗮ := by
      rw [← hspan, H.direction.orthogonal_orthogonal]
    refine ⟨u, ⟪u, x0⟫_ℝ, hu_ne, ?_⟩
    have hH_eq : H = hyperplaneOfNormal u ⟪u, x0⟫_ℝ :=
      ext_of_direction_eq (by rw [direction_hyperplaneOfNormal, hdir])
        ⟨x0, hx0, (mem_hyperplaneOfNormal hu_ne ⟪u, x0⟫_ℝ).mpr rfl⟩
    rw [hH_eq, coe_hyperplaneOfNormal hu_ne]
  · rintro ⟨u, c, hu, hH⟩
    rw [SetLike.coe_injective (hH.trans (coe_hyperplaneOfNormal hu c).symm)]
    exact isAffineHyperplane_hyperplaneOfNormal hu c

/-- In a finite-dimensional real inner product space, an affine subspace is an affine hyperplane
iff it is the level set `{x | ⟪u, x⟫_ℝ = c}` for a unit normal vector `u`. -/
theorem isAffineHyperplane_iff_exists_unit_normal {H : AffineSubspace ℝ E} :
    H.IsAffineHyperplane ↔
      ∃ (u : E) (c : ℝ), ‖u‖ = 1 ∧ (H : Set E) = {x : E | ⟪u, x⟫_ℝ = c} := by
  rw [isAffineHyperplane_iff_exists_normal]
  constructor
  · rintro ⟨u, c, hu, hH⟩; have hnu : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
    refine ⟨‖u‖⁻¹ • u, c / ‖u‖, ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hnu]
    · rw [hH]; ext x; simp only [Set.mem_ofPred_eq, real_inner_smul_left]
      exact ⟨fun hx ↦ by rw [hx, div_eq_inv_mul], fun hx ↦ by
        have hmul : ‖u‖ * (‖u‖⁻¹ * ⟪u, x⟫_ℝ) = ‖u‖ * (c / ‖u‖) := congrArg (‖u‖ * ·) hx
        rwa [← mul_assoc, mul_inv_cancel₀ hnu, one_mul, mul_div_cancel₀ _ hnu] at hmul⟩
  · rintro ⟨u, c, hu, hH⟩
    exact ⟨u, c, fun h0 ↦ by rw [h0, norm_zero] at hu; norm_num at hu, hH⟩

/-- When `r ≤ Module.finrank ℝ E` and `U` is orthonormal, `kFlatOfOrthonormal U c` is a
`(Module.finrank ℝ E - r)`-flat. -/
theorem isKFlat_kFlatOfOrthonormal {r : ℕ} {U : Fin r → E} (hU : Orthonormal ℝ U)
    (c : Fin r → ℝ) (hr : r ≤ Module.finrank ℝ E) :
    (kFlatOfOrthonormal U c).IsKFlat (Module.finrank ℝ E - r) := by
  rw [isKFlat_iff_finrank, kFlatOfOrthonormal_def, direction_mk']
  have hspan : Module.finrank ℝ (Submodule.span ℝ (Set.range U)) = r := by
    rw [finrank_span_eq_card hU.linearIndependent, Fintype.card_fin]
  have hsum := (Submodule.span ℝ (Set.range U)).finrank_add_finrank_orthogonal
  exact ⟨mk'_nonempty _ _, by omega⟩

/-- In a finite-dimensional real inner product space `E`, for `k ≤ Module.finrank ℝ E`, an affine
subspace is a $k$-flat iff it is the common level set `{x | ∀ i, ⟪U i, x⟫_ℝ = c i}` of
`Module.finrank ℝ E - k` orthonormal linear equations. -/
theorem isKFlat_iff_exists_orthonormal_eq {k : ℕ} (hk : k ≤ Module.finrank ℝ E)
    {H : AffineSubspace ℝ E} :
    H.IsKFlat k ↔
      ∃ (U : Fin (Module.finrank ℝ E - k) → E) (c : Fin (Module.finrank ℝ E - k) → ℝ),
        Orthonormal ℝ U ∧ (H : Set E) = {x : E | ∀ i, ⟪U i, x⟫_ℝ = c i} := by
  constructor
  · intro hH; obtain ⟨x0, hx0⟩ := hH.nonempty
    have hdim : Module.finrank ℝ H.direction = k := hH.finrank_direction
    have hsum := H.direction.finrank_add_finrank_orthogonal
    have horth_dim : Module.finrank ℝ H.directionᗮ = Module.finrank ℝ E - k := by omega
    let b := (stdOrthonormalBasis ℝ H.directionᗮ).reindex (finCongr horth_dim)
    let U : Fin (Module.finrank ℝ E - k) → E := fun i ↦ (b i : E)
    have hU : Orthonormal ℝ U := ⟨fun i ↦ b.orthonormal.1 i, fun {i j} hij ↦ b.orthonormal.2 hij⟩
    have hspan : Submodule.span ℝ (Set.range U) = H.directionᗮ := by
      have hle : Submodule.span ℝ (Set.range U) ≤ H.directionᗮ :=
        Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact (b i).property)
      apply Submodule.eq_of_le_of_finrank_eq hle
      rw [finrank_span_eq_card hU.linearIndependent, Fintype.card_fin, horth_dim]
    have hdir : H.direction = (Submodule.span ℝ (Set.range U))ᗮ := by
      rw [hspan, H.direction.orthogonal_orthogonal]
    refine ⟨U, fun i ↦ ⟪U i, x0⟫_ℝ, hU, ?_⟩
    have hH_eq : H = kFlatOfOrthonormal U (fun i ↦ ⟪U i, x0⟫_ℝ) :=
      ext_of_direction_eq (by rw [kFlatOfOrthonormal_def, direction_mk', hdir])
        ⟨x0, hx0, (mem_kFlatOfOrthonormal hU _).mpr fun _ ↦ rfl⟩
    rw [hH_eq, coe_kFlatOfOrthonormal hU]
  · rintro ⟨U, c, hU, hH⟩
    rw [SetLike.coe_injective (hH.trans (coe_kFlatOfOrthonormal hU c).symm)]
    have hk_eq : Module.finrank ℝ E - (Module.finrank ℝ E - k) = k := by omega
    simpa only [hk_eq] using isKFlat_kFlatOfOrthonormal hU c (Nat.sub_le _ _)

end InnerProductFinDim

end AffineSubspace

/-! ### 2. Hyperplane separation of connected sets -/

namespace EuclideanGeometry

section ConnectedSeparation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A connected set `B` in a real inner product space disjoint from a level set
`{x | ⟪u, x⟫_ℝ = c}` lies strictly in one of the two open half-spaces. -/
theorem isConnected_subset_halfspace_of_disjoint_hyperplane {B : Set E} (hB : IsConnected B)
    (u : E) (c : ℝ) (hdisj : Disjoint B {x : E | ⟪u, x⟫_ℝ = c}) :
    (∀ x ∈ B, ⟪u, x⟫_ℝ < c) ∨ (∀ x ∈ B, c < ⟪u, x⟫_ℝ) := by
  have himg : IsConnected ((fun x : E ↦ ⟪u, x⟫_ℝ) '' B) :=
    hB.image (fun x ↦ ⟪u, x⟫_ℝ) (continuous_const.inner continuous_id).continuousOn
  have hc_notMem : c ∉ (fun x : E ↦ ⟪u, x⟫_ℝ) '' B := fun ⟨x, hxB, hxu⟩ ↦
    Set.disjoint_left.mp hdisj hxB hxu
  obtain ⟨x0, hx0B⟩ := hB.nonempty
  rcases lt_trichotomy ⟪u, x0⟫_ℝ c with hlt | heq | hgt
  · left; intro x hxB; by_contra hge; push Not at hge
    exact hc_notMem (himg.Icc_subset ⟨x0, hx0B, rfl⟩ ⟨x, hxB, rfl⟩ ⟨hlt.le, hge⟩)
  · exact False.elim (hc_notMem ⟨x0, hx0B, heq⟩)
  · right; intro x hxB; by_contra hle; push Not at hle
    exact hc_notMem (himg.Icc_subset ⟨x, hxB, rfl⟩ ⟨x0, hx0B, rfl⟩ ⟨hle, hgt.le⟩)

/-- In a finite-dimensional real inner product space, an affine hyperplane `H` meets a connected
set `B` iff it meets `convexHull ℝ B`. -/
theorem nonempty_inter_hyperplane_iff_convexHull [FiniteDimensional ℝ E] {B : Set E}
    (hB : IsConnected B) {H : AffineSubspace ℝ E} (hH : H.IsAffineHyperplane) :
    (B ∩ (H : Set E)).Nonempty ↔ (convexHull ℝ B ∩ (H : Set E)).Nonempty := by
  constructor
  · exact fun ⟨x, hxB, hxH⟩ ↦ ⟨x, subset_convexHull ℝ B hxB, hxH⟩
  · intro hconv; by_contra hnot
    have hdisj : Disjoint B (H : Set E) := Set.disjoint_iff_inter_eq_empty.mpr
      (Set.not_nonempty_iff_eq_empty.mp hnot)
    obtain ⟨u, c, _, hHeq⟩ := AffineSubspace.isAffineHyperplane_iff_exists_normal.mp hH
    rw [hHeq] at hdisj hconv
    have hlin : IsLinearMap ℝ (fun x : E ↦ ⟪u, x⟫_ℝ) :=
      { map_add := inner_add_right u, map_smul := fun r x ↦ real_inner_smul_right u x r }
    obtain ⟨x, hxconv, hxeq⟩ := hconv
    rcases isConnected_subset_halfspace_of_disjoint_hyperplane hB u c hdisj with hlt | hgt
    · exact ne_of_lt (convexHull_min (fun x hx ↦ hlt x hx) (convex_halfSpace_lt hlin c) hxconv)
        hxeq
    · exact ne_of_gt (convexHull_min (fun x hx ↦ hgt x hx) (convex_halfSpace_gt hlin c) hxconv)
        hxeq

end ConnectedSeparation

/-! ### 3. Planar affine flat witnesses on `ℝ²` -/

section PlanarWitnesses

/-- The vertical line `{x : EuclideanSpace ℝ (Fin 2) | x 0 = 0}` is an affine hyperplane (1-flat)
in `ℝ²`. -/
theorem isAffineHyperplane_verticalLine_r2 :
    (AffineSubspace.hyperplaneOfNormal
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0).IsAffineHyperplane :=
  have he0 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; simp at h0
  AffineSubspace.isAffineHyperplane_hyperplaneOfNormal he0 0

/-- The singleton `{0}` in `ℝ²` is a $0$-flat. -/
theorem isKFlat_zero_singleton_r2 :
    (AffineSubspace.mk' (0 : EuclideanSpace ℝ (Fin 2)) ⊥).IsKFlat 0 := by
  rw [AffineSubspace.isKFlat_zero_iff]; exact ⟨0, Set.ext fun x ↦ by simp [vsub_eq_sub]⟩

/-- The singleton `{0}` in `ℝ²` is not an affine hyperplane. -/
theorem not_isAffineHyperplane_singleton_r2 :
    ¬ (AffineSubspace.mk' (0 : EuclideanSpace ℝ (Fin 2)) ⊥).IsAffineHyperplane := by
  have hd : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by simp
  rw [AffineSubspace.isAffineHyperplane_iff_isKFlat_pred hd, AffineSubspace.isKFlat_iff_finrank,
    AffineSubspace.direction_mk']; simp

end PlanarWitnesses

end EuclideanGeometry
