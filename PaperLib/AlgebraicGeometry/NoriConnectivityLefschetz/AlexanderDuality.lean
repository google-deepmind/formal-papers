/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.NoriConnectivityLefschetz.OpenDuality
public import PaperLib.AlgebraicGeometry.NoriConnectivityLefschetz.NeighborhoodCohomology
public import PaperLib.AlgebraicGeometry.NoriConnectivityLefschetz.NbhdMayerVietoris
public import Mathlib.Analysis.InnerProductSpace.Defs
import TauCeti.AlgebraicTopology.Cohomology.Sphere.Basic
import TauCeti.AlgebraicTopology.Cohomology.Point
import TauCeti.AlgebraicTopology.Disk
import TauCeti.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

/-!
# Sphere compactification, Alexander duality, and convex projection

This module constructs the stereographic sphere compactification `SphereComp E` of a real normed
vector space `E`, establishes the isomorphism between compact-support cohomology of open subsets
`U ⊆ E` and neighborhood cohomology in `SphereComp E`, proves Alexander duality
`ℋ^p(SphereComp E; closedCompactify E Uᶜ, {∞}) ≅ H^{p+1}_c(U; ℚ)` (for `p + 2 ≤ dim_ℝ E`) and its
relative-homology vanishing criterion, and provides the 1-Lipschitz nearest-point retraction onto
closed convex subsets of complete real inner product spaces.

## Main declarations

* `AlgebraicGeometry.SphereComp`, `AlgebraicGeometry.instCompactSpaceSphereComp`,
  `AlgebraicGeometry.nontrivial_sphereComp`, `AlgebraicGeometry.stereoIncl`,
  `AlgebraicGeometry.closedCompactify`: stereographic one-point compactification of `E`.
* `AlgebraicGeometry.compactSupportNbhdIso`: natural isomorphism
  `H^m_c(U; ℚ) ≅ ℋ^m(SphereComp E; Set.univ, closedCompactify E Uᶜ)`.
* `AlgebraicGeometry.alexanderDualityIso`: natural Alexander duality isomorphism
  `ℋ^p(SphereComp E; closedCompactify E Uᶜ, {∞}) ≅ H^{p+1}_c(U; ℚ)` for `p + 2 ≤ dim_ℝ E`.
* `AlgebraicGeometry.isZero_nbhdCohomology_of_isZero_relHomology` and
  `AlgebraicGeometry.isZero_nbhdCohomology_of_isCompact_of_isZero_relHomology`: vanishing of
  neighborhood cohomology from vanishing of relative singular homology `H_{n-p}(E, E \ Z; ℚ)`.
* `AlgebraicGeometry.convexNearestRetract`: 1-Lipschitz nearest-point retraction onto a nonempty
  closed convex subset of a complete real inner product space.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Topology AlgebraicTopology
open scoped Topology
open TauCeti

namespace AlgebraicGeometry

section SphereCompactification

/-- The sphere compactification `{(v, t) ∈ E × ℝ | ‖v‖² + t² = 1}` of a normed abelian group `E`.
Uses only the norm on `E` (no inner product required), so it works uniformly for product norms. -/
abbrev SphereComp (E : Type 0) [NormedAddCommGroup E] : Type 0 :=
  { p : E × ℝ // ‖p.1‖ ^ 2 + p.2 ^ 2 = 1 }

/-- The sphere compactification `SphereComp E` of a finite-dimensional real normed space is
compact. -/
scoped instance instCompactSpaceSphereComp {E : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : CompactSpace (SphereComp E) := by
  have hcl : IsClosed { p : E × ℝ | ‖p.1‖ ^ 2 + p.2 ^ 2 = 1 } :=
    isClosed_eq (by fun_prop) continuous_const
  have hsub : { p : E × ℝ | ‖p.1‖ ^ 2 + p.2 ^ 2 = 1 } ⊆ Metric.closedBall (0 : E × ℝ) 1 := by
    intro p hp
    have hp' : ‖p.1‖ ^ 2 + p.2 ^ 2 = 1 := hp
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
    refine max_le ?_ ?_
    · have h1 : ‖p.1‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg p.2]
      nlinarith [norm_nonneg p.1]
    · rw [Real.norm_eq_abs, abs_le]
      have h2 : p.2 ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖p.1‖]
      exact ⟨by nlinarith, by nlinarith⟩
  exact isCompact_iff_compactSpace.1 (IsCompact.of_isClosed_subset (isCompact_closedBall 0 1)
    hcl hsub)

/-- The point at infinity `(0, 1)` in `SphereComp E`. -/
def sphereInfty (E : Type 0) [NormedAddCommGroup E] : SphereComp E :=
  ⟨(0, 1), by simp⟩

/-- The underlying coordinates of `sphereInfty E` in `E × ℝ` are `(0, 1)`. -/
@[simp]
lemma sphereInfty_val (E : Type 0) [NormedAddCommGroup E] :
    (sphereInfty E : E × ℝ) = (0, 1) := by
  rfl

/-- The sphere compactification `SphereComp E` is nontrivial, containing both `(0, -1)` and
`sphereInfty E = (0, 1)`. -/
theorem nontrivial_sphereComp (E : Type 0) [NormedAddCommGroup E] :
    Nontrivial (SphereComp E) := by
  refine ⟨⟨⟨(0, -1), by simp⟩, sphereInfty E, fun h ↦ ?_⟩⟩
  have hs := congrArg (fun p : SphereComp E ↦ (p : E × ℝ).2) h
  norm_num [sphereInfty_val] at hs

private lemma sphereComp_snd_le_one {E : Type 0} [NormedAddCommGroup E]
    (p : SphereComp E) : p.val.2 ≤ 1 := by
  have h := p.property
  nlinarith [sq_nonneg ‖p.val.1‖]

private lemma sphereComp_snd_eq_one_iff {E : Type 0} [NormedAddCommGroup E]
    (p : SphereComp E) : p.val.2 = 1 ↔ p = sphereInfty E := by
  constructor
  · intro ht
    apply Subtype.ext
    have h := p.property
    rw [ht] at h
    have hv : ‖p.val.1‖ = 0 := by nlinarith [norm_nonneg p.val.1]
    rw [norm_eq_zero] at hv
    exact Prod.ext hv ht
  · rintro rfl; rfl

private lemma sphereComp_snd_lt_one {E : Type 0} [NormedAddCommGroup E]
    {p : SphereComp E} (hp : p ≠ sphereInfty E) : p.val.2 < 1 :=
  lt_of_le_of_ne (sphereComp_snd_le_one p) fun h ↦ hp ((sphereComp_snd_eq_one_iff p).1 h)

private lemma sphereComp_norm_pos {E : Type 0} [NormedAddCommGroup E]
    (p : SphereComp E) : 0 < ‖p.val‖ := by
  by_contra h
  push Not at h
  have hz : p.val = 0 := norm_eq_zero.1 (le_antisymm h (norm_nonneg _))
  have h1 := p.property
  rw [hz] at h1
  norm_num at h1

private lemma unitSphere_quad_pos {E : Type 0} [NormedAddCommGroup E]
    (q : Metric.sphere (0 : E × ℝ) 1) : 0 < ‖q.val.1‖ ^ 2 + q.val.2 ^ 2 := by
  have h1 : ‖q.val‖ = 1 := by simp
  rw [Prod.norm_def] at h1
  rcases max_cases ‖q.val.1‖ ‖q.val.2‖ with ⟨hm, _⟩ | ⟨hm, _⟩
  · have : ‖q.val.1‖ = 1 := hm.symm.trans h1
    rw [this]; positivity
  · have : |q.val.2| = 1 := by simpa [Real.norm_eq_abs] using hm.symm.trans h1
    have : q.val.2 ^ 2 = 1 := by rw [← sq_abs, this, one_pow]
    rw [this]; positivity

variable (E : Type 0) [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma stereo_norm_eq_one (x : E) :
    ‖(2 / (1 + ‖x‖ ^ 2)) • x‖ ^ 2 + ((‖x‖ ^ 2 - 1) / (1 + ‖x‖ ^ 2)) ^ 2 = 1 := by
  have hpos : 0 < 1 + ‖x‖ ^ 2 := by positivity
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  field_simp
  ring

/-- Stereographic open embedding `E ⟶ SphereComp E` sending `x` to
`((2 / (1 + ‖x‖²)) • x, (‖x‖² - 1) / (1 + ‖x‖²))`. -/
def stereoIncl : TopCat.of E ⟶ TopCat.of (SphereComp E) :=
  TopCat.ofHom
    ⟨fun x ↦ ⟨((2 / (1 + ‖x‖ ^ 2)) • x, (‖x‖ ^ 2 - 1) / (1 + ‖x‖ ^ 2)), stereo_norm_eq_one E x⟩,
      Continuous.subtype_mk (Continuous.prodMk
        ((continuous_const.div (continuous_const.add (continuous_norm.pow 2))
          fun x ↦ (by positivity : (0 : ℝ) < 1 + ‖x‖ ^ 2).ne').smul continuous_id)
        (((continuous_norm.pow 2).sub continuous_const).div
          (continuous_const.add (continuous_norm.pow 2))
          fun x ↦ (by positivity : (0 : ℝ) < 1 + ‖x‖ ^ 2).ne')) _⟩

/-- The `E`-coordinate of `stereoIncl E x` is `(2 / (1 + ‖x‖ ^ 2)) • x`. -/
@[simp]
lemma stereoIncl_val_fst (x : E) :
    ((stereoIncl E x : E × ℝ)).1 = (2 / (1 + ‖x‖ ^ 2)) • x := by
  rfl

/-- The `ℝ`-coordinate of `stereoIncl E x` is `(‖x‖ ^ 2 - 1) / (1 + ‖x‖ ^ 2)`. -/
@[simp]
lemma stereoIncl_val_snd (x : E) :
    ((stereoIncl E x : E × ℝ)).2 = (‖x‖ ^ 2 - 1) / (1 + ‖x‖ ^ 2) := by
  rfl

/-- No finite point `stereoIncl E x` equals `sphereInfty E`. -/
lemma stereoIncl_ne_infty (x : E) : stereoIncl E x ≠ sphereInfty E := by
  intro h
  have hs := congrArg (fun p : SphereComp E ↦ (p : E × ℝ).2) h
  rw [stereoIncl_val_snd, sphereInfty_val] at hs
  have hpos : (1 + ‖x‖ ^ 2 : ℝ) ≠ 0 := by positivity
  have h2 := (div_eq_one_iff_eq hpos).1 hs
  linarith

/-- Stereographic homeomorphism `E ≃ₜ ({sphereInfty E}ᶜ : Set (SphereComp E))`. -/
def stereoHomeo : E ≃ₜ ({sphereInfty E}ᶜ : Set (SphereComp E)) where
  toFun x := ⟨stereoIncl E x, stereoIncl_ne_infty E x⟩
  invFun p := (1 / (1 - (p.val : E × ℝ).2)) • (p.val : E × ℝ).1
  left_inv x := by
    dsimp only
    rw [stereoIncl_val_snd, stereoIncl_val_fst, smul_smul]
    have hpos : (1 + ‖x‖ ^ 2 : ℝ) ≠ 0 := by positivity
    have hc : 1 / (1 - (‖x‖ ^ 2 - 1) / (1 + ‖x‖ ^ 2)) * (2 / (1 + ‖x‖ ^ 2)) = 1 := by
      field_simp; ring
    rw [hc, one_smul]
  right_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    dsimp only
    have hlt : (p.val : E × ℝ).2 < 1 := sphereComp_snd_lt_one p.property
    have h1 : 0 < 1 - (p.val : E × ℝ).2 := sub_pos.2 hlt
    have hv : ‖(p.val : E × ℝ).1‖ ^ 2 = 1 - (p.val : E × ℝ).2 ^ 2 := by linarith [p.val.property]
    have hnx : ‖(1 / (1 - (p.val : E × ℝ).2)) • (p.val : E × ℝ).1‖ ^ 2 =
        (1 + (p.val : E × ℝ).2) / (1 - (p.val : E × ℝ).2) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), mul_pow, hv]
      field_simp; ring
    apply Prod.ext
    · rw [stereoIncl_val_fst, hnx, smul_smul]
      have hc : 2 / (1 + (1 + (p.val : E × ℝ).2) / (1 - (p.val : E × ℝ).2)) *
          (1 / (1 - (p.val : E × ℝ).2)) = 1 := by
        field_simp; ring
      rw [hc, one_smul]
    · rw [stereoIncl_val_snd, hnx]
      field_simp; ring
  continuous_toFun := Continuous.subtype_mk (stereoIncl E).hom.continuous _
  continuous_invFun := by
    have hc1 : Continuous (fun p : ({sphereInfty E}ᶜ : Set (SphereComp E)) ↦ (p.val : E × ℝ).2) :=
      continuous_snd.comp (continuous_subtypeVal.comp continuous_subtypeVal)
    have hc2 : Continuous (fun p : ({sphereInfty E}ᶜ : Set (SphereComp E)) ↦ (p.val : E × ℝ).1) :=
      continuous_fst.comp (continuous_subtypeVal.comp continuous_subtypeVal)
    exact (continuous_const.div (continuous_const.sub hc1)
      fun p ↦ sub_ne_zero.2 (sphereComp_snd_lt_one p.property).ne').smul hc2

/-- The stereographic map `stereoIncl E : E ⟶ SphereComp E` is an open embedding. -/
lemma isOpenEmbedding_stereoIncl : IsOpenEmbedding (stereoIncl E) := by
  have hcomp : (stereoIncl E : E → SphereComp E) = Subtype.val ∘ stereoHomeo E := rfl
  rw [hcomp]
  exact isClosed_singleton.isOpen_compl.isOpenEmbedding_subtypeVal.comp
    (stereoHomeo E).isOpenEmbedding

/-- The range of `stereoIncl E` is the complement of `{sphereInfty E}` in `SphereComp E`. -/
lemma range_stereoIncl : Set.range (stereoIncl E) = {sphereInfty E}ᶜ := by
  ext p
  constructor
  · rintro ⟨x, rfl⟩; exact stereoIncl_ne_infty E x
  · intro hp
    refine ⟨(stereoHomeo E).symm ⟨p, hp⟩, ?_⟩
    exact congrArg Subtype.val ((stereoHomeo E).apply_symm_apply ⟨p, hp⟩)

/-- One-point compactification of a subset `Z ⊆ E` inside `SphereComp E`:
`stereoIncl E '' Z ∪ {sphereInfty E}`. -/
def closedCompactify (Z : Set E) : Set (SphereComp E) :=
  stereoIncl E '' Z ∪ {sphereInfty E}

/-- Membership characterization for `closedCompactify E Z`. -/
@[simp]
lemma mem_closedCompactify {Z : Set E} {p : SphereComp E} :
    p ∈ closedCompactify E Z ↔ p ∈ stereoIncl E '' Z ∨ p = sphereInfty E :=
  Iff.rfl

/-- The point at infinity `sphereInfty E` belongs to `closedCompactify E Z`. -/
lemma sphereInfty_mem_closedCompactify (Z : Set E) :
    sphereInfty E ∈ closedCompactify E Z :=
  Or.inr rfl

/-- `closedCompactify E` is monotone with respect to subset inclusion. -/
lemma closedCompactify_mono {Z₁ Z₂ : Set E} (h : Z₁ ⊆ Z₂) :
    closedCompactify E Z₁ ⊆ closedCompactify E Z₂ :=
  Set.union_subset_union_left _ (Set.image_mono h)

/-- The complement of `closedCompactify E Z` in `SphereComp E` is `stereoIncl E '' Zᶜ`. -/
lemma compl_closedCompactify (Z : Set E) :
    (closedCompactify E Z)ᶜ = stereoIncl E '' Zᶜ := by
  ext p
  constructor
  · intro hp
    have hne : p ≠ sphereInfty E := fun h ↦ hp (Or.inr h)
    have hmem : p ∈ Set.range (stereoIncl E) := by rw [range_stereoIncl]; exact hne
    obtain ⟨x, rfl⟩ := hmem
    exact ⟨x, fun hx ↦ hp (Or.inl ⟨x, hx, rfl⟩), rfl⟩
  · rintro ⟨x, hx, rfl⟩ (⟨y, hy, hyx⟩ | hinf)
    · exact hx ((isOpenEmbedding_stereoIncl E).injective hyx ▸ hy)
    · exact stereoIncl_ne_infty E x hinf

/-- If `Z ⊆ E` is closed, then `closedCompactify E Z` is closed in `SphereComp E`. -/
lemma isClosed_closedCompactify {Z : Set E} (hZ : IsClosed Z) :
    IsClosed (closedCompactify E Z) := by
  rw [← isOpen_compl_iff, compl_closedCompactify]
  exact (isOpenEmbedding_stereoIncl E).isOpenMap _ hZ.isOpen_compl

/-- Homeomorphism between `SphereComp E` and the unit sphere `Metric.sphere (0 : E × ℝ) 1`. -/
private def sphereCompEquivUnitSphere : SphereComp E ≃ₜ Metric.sphere (0 : E × ℝ) 1 where
  toFun p := ⟨‖p.val‖⁻¹ • p.val, by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 (sphereComp_norm_pos p)), inv_mul_cancel₀ (sphereComp_norm_pos p).ne']⟩
  invFun q := ⟨(Real.sqrt (‖q.val.1‖ ^ 2 + q.val.2 ^ 2))⁻¹ • q.val, by
    have hq := unitSphere_quad_pos q
    have hr : 0 < Real.sqrt (‖q.val.1‖ ^ 2 + q.val.2 ^ 2) := Real.sqrt_pos.2 hq
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 hr), mul_pow, inv_pow, Real.sq_sqrt hq.le]
    rw [← mul_add, inv_mul_cancel₀ hq.ne']⟩
  left_inv p := by
    apply Subtype.ext
    dsimp only
    have hp := sphereComp_norm_pos p
    have hq : ‖(‖p.val‖⁻¹ • p.val).1‖ ^ 2 + (‖p.val‖⁻¹ • p.val).2 ^ 2 = (‖p.val‖⁻¹) ^ 2 := by
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.2 hp), mul_pow]
      rw [← mul_add, p.property, mul_one]
    rw [hq, Real.sqrt_sq (inv_pos.2 hp).le, smul_smul, inv_inv, mul_inv_cancel₀ hp.ne', one_smul]
  right_inv q := by
    apply Subtype.ext
    dsimp only
    have hq := unitSphere_quad_pos q
    have hr : 0 < Real.sqrt (‖q.val.1‖ ^ 2 + q.val.2 ^ 2) := Real.sqrt_pos.2 hq
    have h1 : ‖q.val‖ = 1 := by simp
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr), h1, mul_one,
      smul_smul, inv_inv, mul_inv_cancel₀ hr.ne', one_smul]
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact ((continuous_norm.comp continuous_subtypeVal).inv₀
      (fun p ↦ (sphereComp_norm_pos p).ne')).smul continuous_subtypeVal
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    have hf : Continuous (fun q : Metric.sphere (0 : E × ℝ) 1 ↦
        Real.sqrt (‖q.val.1‖ ^ 2 + q.val.2 ^ 2)) :=
      Real.continuous_sqrt.comp <|
        ((continuous_norm.comp (continuous_fst.comp continuous_subtypeVal)).pow 2).add
          ((continuous_snd.comp continuous_subtypeVal).pow 2)
    have hf0 : ∀ q : Metric.sphere (0 : E × ℝ) 1,
        Real.sqrt (‖q.val.1‖ ^ 2 + q.val.2 ^ 2) ≠ 0 :=
      fun q ↦ (Real.sqrt_pos.2 (unitSphere_quad_pos q)).ne'
    exact (hf.inv₀ hf0).smul continuous_subtypeVal

/-- Homeomorphism between `SphereComp E` and `TopCat.sphere.{0} (Module.finrank ℝ E)`. -/
def sphereCompHomeoTopCatSphere [FiniteDimensional ℝ E] :
    SphereComp E ≃ₜ TopCat.sphere.{0} (Module.finrank ℝ E) :=
  (sphereCompEquivUnitSphere E).trans <|
    (TauCeti.sphereHomeomorphOfFinrankEq (E := E × ℝ)
      (F := EuclideanSpace ℝ (ULift.{0} (Fin (Module.finrank ℝ E + 1))))
      (by simp [Module.finrank_prod])).trans
      (TauCeti.diskBoundaryHomeomorph (Module.finrank ℝ E + 1)).symm

end SphereCompactification

section CompactSupportComparison

variable {E : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Canonical open embedding `U ⟶ SphereComp E` induced by `stereoIncl E`. -/
def stereoOpenIncl (U : Set E) : TopCat.of ↥U ⟶ TopCat.of (SphereComp E) :=
  TopCat.ofHom ⟨fun x ↦ stereoIncl E x.val,
    (stereoIncl E).hom.continuous.comp continuous_subtypeVal⟩

/-- Evaluation of `stereoOpenIncl U` at a point `x : ↥U` agrees with `stereoIncl E x.1`. -/
@[simp]
lemma stereoOpenIncl_apply (U : Set E) (x : ↥U) :
    stereoOpenIncl U x = stereoIncl E x.val := by
  rfl

/-- For an open subset `U ⊆ E`, `stereoOpenIncl U` is an open embedding into `SphereComp E`. -/
lemma isOpenEmbedding_stereoOpenIncl {U : Set E} (hU : IsOpen U) :
    IsOpenEmbedding (stereoOpenIncl U) :=
  (isOpenEmbedding_stereoIncl E).comp hU.isOpenEmbedding_subtypeVal

/-- The inclusion `U' ⟶ U` between open subsets `U' ⊆ U ⊆ E` is an open embedding. -/
lemma isOpenEmbedding_openInclusion {U' U : Set E} (hU' : IsOpen U') (hU : IsOpen U)
    (hU'U : U' ⊆ U) :
    IsOpenEmbedding (TopCat.ofHom (ContinuousMap.inclusion hU'U) : TopCat.of ↥U' ⟶ TopCat.of ↥U) :=
  ((isOpenEmbedding_stereoOpenIncl hU).of_comp_iff _).1 (isOpenEmbedding_stereoOpenIncl hU')

/-- The range of `stereoOpenIncl U` is the complement of `closedCompactify E Uᶜ`. -/
lemma range_stereoOpenIncl (U : Set E) :
    Set.range (stereoOpenIncl U) = (closedCompactify E Uᶜ)ᶜ := by
  rw [compl_closedCompactify, compl_compl]
  ext p
  constructor
  · rintro ⟨⟨x, hx⟩, rfl⟩; exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩

/-- Canonical isomorphism `TopPair.ofSubset V ≅ TopPair.ofInclusion (Set.subset_univ V)`. -/
def ofSubsetIsoOfInclusionUniv {X : TopCat.{0}} (V : Set X) :
    TopPair.ofSubset V ≅ TopPair.ofInclusion (Set.subset_univ V) where
  hom := TopPair.ofHom (TopCat.ofHom ⟨fun x ↦ ⟨x, trivial⟩, by fun_prop⟩) (𝟙 _)
  inv := TopPair.ofHom (TopCat.ofHom ⟨fun x ↦ x.val, by fun_prop⟩) (𝟙 _)
  hom_inv_id := by ext x : 2 <;> rfl
  inv_hom_id := by ext x : 2 <;> rfl

/-- Evaluation of the ambient map of `(ofSubsetIsoOfInclusionUniv V).hom`. -/
@[simp]
lemma ofSubsetIsoOfInclusionUniv_hom_fst_apply {X : TopCat.{0}} (V : Set X) (x : X) :
    TopPair.Hom.fst (ofSubsetIsoOfInclusionUniv V).hom x = ⟨x, trivial⟩ := by rfl

/-- Evaluation of the ambient map of `(ofSubsetIsoOfInclusionUniv V).inv`. -/
@[simp]
lemma ofSubsetIsoOfInclusionUniv_inv_fst_apply {X : TopCat.{0}} (V : Set X)
    (x : (Set.univ : Set X)) :
    TopPair.Hom.fst (ofSubsetIsoOfInclusionUniv V).inv x = x.val := by rfl

/-- Open neighborhood pair `(Set.univ, (stereoOpenIncl U '' K)ᶜ)` of `(Set.univ, compactify Uᶜ)`. -/
abbrev nbhdPairOfCompact {U : Set E} (K : Compacts (TopCat.of ↥U)) :
    OpenNhdPair (TopCat.of (SphereComp E)) Set.univ (closedCompactify E Uᶜ) where
  U := Set.univ
  V := ((K.map (stereoOpenIncl U) (stereoOpenIncl U).hom.continuous : Set (SphereComp E)))ᶜ
  isOpen_U := isOpen_univ
  isOpen_V := (K.map (stereoOpenIncl U) (stereoOpenIncl U).hom.continuous).isCompact.isClosed
    |>.isOpen_compl
  subset_U := Set.Subset.rfl
  subset_V := fun p hp ⟨x, _, hxp⟩ ↦ by
    have hmem : p ∈ (closedCompactify E Uᶜ)ᶜ := by
      rw [← range_stereoOpenIncl]; exact ⟨x, hxp⟩
    exact hmem hp
  V_subset_U := Set.subset_univ _

private lemma nbhdPairOfCompact_mono {U : Set E} {K L : Compacts (TopCat.of ↥U)} (hKL : K ≤ L) :
    nbhdPairOfCompact K ≤ nbhdPairOfCompact L :=
  ⟨Set.Subset.rfl, Set.compl_subset_compl.2 (Set.image_mono hKL)⟩

variable [FiniteDimensional ℝ E]

private def compactOfNbhdPair {U : Set E} (hU : IsOpen U)
    (P : OpenNhdPair (TopCat.of (SphereComp E)) Set.univ (closedCompactify E Uᶜ)) :
    Compacts (TopCat.of ↥U) where
  carrier := (stereoOpenIncl U) ⁻¹' P.Vᶜ
  isCompact' := by
    refine (isOpenEmbedding_stereoOpenIncl hU).isInducing.isCompact_preimage'
      P.isOpen_V.isClosed_compl.isCompact ?_
    rw [range_stereoOpenIncl]
    exact Set.compl_subset_compl.2 P.subset_V

private lemma compactOfNbhdPair_mono {U : Set E} (hU : IsOpen U)
    {P Q : OpenNhdPair (TopCat.of (SphereComp E)) Set.univ (closedCompactify E Uᶜ)}
    (hPQ : P ≤ Q) : compactOfNbhdPair hU P ≤ compactOfNbhdPair hU Q :=
  Set.preimage_mono (Set.compl_subset_compl.2 hPQ.2)

private lemma compactOfNbhdPair_nbhdPairOfCompact {U : Set E} (hU : IsOpen U)
    (K : Compacts (TopCat.of ↥U)) :
    compactOfNbhdPair hU (nbhdPairOfCompact K) = K := by
  ext x
  change stereoOpenIncl U x ∈ ((stereoOpenIncl U '' (K : Set ↥U))ᶜ)ᶜ ↔ x ∈ (K : Set ↥U)
  rw [compl_compl]
  exact (isOpenEmbedding_stereoOpenIncl hU).injective.mem_set_image

private lemma nbhdPairOfCompact_compactOfNbhdPair {U : Set E} (hU : IsOpen U)
    (P : OpenNhdPair (TopCat.of (SphereComp E)) Set.univ (closedCompactify E Uᶜ)) :
    nbhdPairOfCompact (compactOfNbhdPair hU P) = P := by
  have hUeq : P.U = Set.univ := Set.eq_univ_of_univ_subset P.subset_U
  have hVeq : ((compactOfNbhdPair hU P).map (stereoOpenIncl U)
      (stereoOpenIncl U).hom.continuous : Set (SphereComp E))ᶜ = P.V := by
    change (stereoOpenIncl U '' (stereoOpenIncl U ⁻¹' P.Vᶜ))ᶜ = P.V
    rw [Set.image_preimage_eq_inter_range, range_stereoOpenIncl,
      Set.inter_eq_left.2 (Set.compl_subset_compl.2 P.subset_V), compl_compl]
  exact OpenNhdPair.ext hUeq.symm hVeq

private def ofInclusionIsoUnivEq {X : TopCat.{0}} {U V : Set X}
    (hU : U = Set.univ) (hVU : V ⊆ U) :
    TopPair.ofSubset V ≅ TopPair.ofInclusion hVU where
  hom := TopPair.ofHom (TopCat.ofHom ⟨fun x ↦ ⟨x, hU ▸ trivial⟩, by fun_prop⟩) (𝟙 _)
  inv := TopPair.ofHom (TopCat.ofHom ⟨fun x ↦ x.val, by fun_prop⟩) (𝟙 _)
  hom_inv_id := by ext x : 2 <;> rfl
  inv_hom_id := by ext x : 2 <;> rfl

private lemma compacts_map_mono {X Y : TopCat.{0}} (f : X ⟶ Y) {K L : Compacts X} (hKL : K ≤ L) :
    K.map f f.hom.continuous ≤ L.map f f.hom.continuous :=
  Set.image_mono hKL

private lemma nbhdPairOfCompact_V_eq {U : Set E} (hU : IsOpen U)
    (P : OpenNhdPair (TopCat.of (SphereComp E)) Set.univ (closedCompactify E Uᶜ)) :
    ((compactOfNbhdPair hU P).map (stereoOpenIncl U)
      (stereoOpenIncl U).hom.continuous : Set (SphereComp E))ᶜ = P.V :=
  congrArg OpenNhdPair.V (nbhdPairOfCompact_compactOfNbhdPair hU P)

/-- Natural isomorphism between compact-support cohomology `H^m_c(U; ℚ)` of an open subset `U ⊆ E`
and neighborhood cohomology `ℋ^m(SphereComp E; Set.univ, closedCompactify E Uᶜ)`. -/
def compactSupportNbhdIso {U : Set E} (hU : IsOpen U) (m : ℕ) :
    (TopCat.of ↥U).compactSupportCohomology ratMod ℚ ratMod m ≅
      nbhdCohomology (TopCat.of (SphereComp E)) Set.univ (closedCompactify E Uᶜ) m where
  hom := TopCat.compactSupportCohomologyDesc
    (fun K ↦ (TopCat.singularCohomologyComplCompactsMapIso ratMod ℚ ratMod
        (isOpenEmbedding_stereoOpenIncl hU) K m).inv ≫
      TopPair.singularCohomologyMap (ofSubsetIsoOfInclusionUniv (nbhdPairOfCompact K).V).inv m ≫
      nbhdCohomologyι m (nbhdPairOfCompact K))
    (fun K L hKL ↦ by
      rw [← Category.assoc, ← Category.assoc,
        TopCat.singularCohomologyComplCompactsMapIso_inv_naturality
          (isOpenEmbedding_stereoOpenIncl hU) hKL m, Category.assoc]
      have hcomm : TopPair.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
            (TopPair.ofSubsetMap (𝟙 _)
              (TopCat.mapsTo_id_compl_compacts (compacts_map_mono (stereoOpenIncl U) hKL)))
            m ≫
          TopPair.singularCohomologyMap (ofSubsetIsoOfInclusionUniv (nbhdPairOfCompact L).V).inv
            m =
          TopPair.singularCohomologyMap (ofSubsetIsoOfInclusionUniv (nbhdPairOfCompact K).V).inv
            m ≫
          TopPair.singularCohomologyMap (OpenNhdPair.inclMap (nbhdPairOfCompact_mono hKL)) m := by
        rw [← TopPair.singularCohomologyMap_comp, ← TopPair.singularCohomologyMap_comp]
        congr 1
        refine TopPair.hom_ext_of_fst _ (by
          ext x
          have h1 := TopPair.ofSubsetMap_fst_apply (𝟙 (TopCat.of (SphereComp E)))
            (TopCat.mapsTo_id_compl_compacts (compacts_map_mono (stereoOpenIncl U) hKL)) x.val
          have h2 := OpenNhdPair.inclMap_fst_apply (nbhdPairOfCompact_mono hKL) x
          exact h1.trans h2.symm)
      rw [Category.assoc, ← Category.assoc (TopPair.singularCohomologyMap _ m), hcomm,
        Category.assoc, singularCohomologyMap_comp_nbhdCohomologyι])
  inv := nbhdCohomologyDesc
    (fun P ↦ TopPair.singularCohomologyMap (ofInclusionIsoUnivEq
          (Set.eq_univ_of_univ_subset P.subset_U) P.V_subset_U).hom m ≫
        TopPair.singularCohomologyMap
          (TopPair.ofSubsetMap (𝟙 _) (mapsTo_id_of_subset (nbhdPairOfCompact_V_eq hU P).le)) m ≫
        (TopCat.singularCohomologyComplCompactsMapIso ratMod ℚ ratMod
          (isOpenEmbedding_stereoOpenIncl hU) (compactOfNbhdPair hU P) m).hom ≫
        TopCat.compactSupportCohomologyι m (compactOfNbhdPair hU P))
    (fun P Q hPQ ↦ by
      have hKL := compactOfNbhdPair_mono hU hPQ
      have hnat := TopCat.singularCohomologyComplCompactsMapIso_hom_naturality
        (R := ratMod) (k := ℚ) (M := ratMod) (isOpenEmbedding_stereoOpenIncl hU) hKL m
      have hpair : TopPair.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
            (OpenNhdPair.inclMap hPQ) m ≫
          TopPair.singularCohomologyMap (ofInclusionIsoUnivEq
            (Set.eq_univ_of_univ_subset Q.subset_U) Q.V_subset_U).hom m ≫
          TopPair.singularCohomologyMap
            (TopPair.ofSubsetMap (𝟙 _) (mapsTo_id_of_subset (nbhdPairOfCompact_V_eq hU Q).le)) m =
          TopPair.singularCohomologyMap (ofInclusionIsoUnivEq
            (Set.eq_univ_of_univ_subset P.subset_U) P.V_subset_U).hom m ≫
          TopPair.singularCohomologyMap
            (TopPair.ofSubsetMap (𝟙 _) (mapsTo_id_of_subset (nbhdPairOfCompact_V_eq hU P).le)) m ≫
          TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 _)
            (TopCat.mapsTo_id_compl_compacts (compacts_map_mono (stereoOpenIncl U) hKL))) m := by
        simp only [← TopPair.singularCohomologyMap_comp]
        congr 1
        refine TopPair.hom_ext_of_fst _ (by
          ext x
          apply Subtype.ext
          have h1 := OpenNhdPair.inclMap_fst_apply hPQ
            (⟨TopPair.Hom.fst (TopPair.ofSubsetMap (𝟙 _)
              (mapsTo_id_of_subset (nbhdPairOfCompact_V_eq hU Q).le)) x,
              Q.subset_U trivial⟩ : ↥Q.U)
          have h2 := TopPair.ofSubsetMap_fst_apply (𝟙 (TopCat.of (SphereComp E)))
            (mapsTo_id_of_subset (nbhdPairOfCompact_V_eq hU Q).le) x
          have h3 := TopPair.ofSubsetMap_fst_apply (𝟙 (TopCat.of (SphereComp E)))
            (TopCat.mapsTo_id_compl_compacts (compacts_map_mono (stereoOpenIncl U) hKL)) x
          have h4 := TopPair.ofSubsetMap_fst_apply (𝟙 (TopCat.of (SphereComp E)))
            (mapsTo_id_of_subset (nbhdPairOfCompact_V_eq hU P).le) x
          exact h1.trans (h2.trans (h4.symm.trans (congrArg _ h3.symm))))
      rw [← Category.assoc, ← Category.assoc,
        Category.assoc (TopPair.singularCohomologyMap (OpenNhdPair.inclMap hPQ) m),
        hpair, Category.assoc, Category.assoc,
        ← Category.assoc (TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 _)
          (TopCat.mapsTo_id_compl_compacts (compacts_map_mono (stereoOpenIncl U) hKL))) m),
        hnat, Category.assoc, TopCat.singularCohomologyMap_comp_compactSupportCohomologyι m hKL])
  hom_inv_id := by
    refine TopCat.compactSupportCohomology_hom_ext fun K ↦ ?_
    rw [Category.comp_id, TopCat.compactSupportCohomologyι_desc_assoc, Category.assoc,
      Category.assoc, nbhdCohomologyι_desc]
    have hKeq := compactOfNbhdPair_nbhdPairOfCompact hU K
    have hK_le : compactOfNbhdPair hU (nbhdPairOfCompact K) ≤ K := hKeq.le
    have hnat := TopCat.singularCohomologyComplCompactsMapIso_hom_naturality
      (R := ratMod) (k := ℚ) (M := ratMod) (isOpenEmbedding_stereoOpenIncl hU) hK_le m
    have hloop : TopPair.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
          (ofSubsetIsoOfInclusionUniv (nbhdPairOfCompact K).V).inv m ≫
        TopPair.singularCohomologyMap (ofInclusionIsoUnivEq
          (Set.eq_univ_of_univ_subset (nbhdPairOfCompact K).subset_U)
          (nbhdPairOfCompact K).V_subset_U).hom m ≫
        TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 _)
          (mapsTo_id_of_subset (nbhdPairOfCompact_V_eq hU (nbhdPairOfCompact K)).le)) m ≫
        TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 _)
          (TopCat.mapsTo_id_compl_compacts (compacts_map_mono (stereoOpenIncl U) hK_le))) m =
          𝟙 _ := by
      simp only [← TopPair.singularCohomologyMap_comp]
      rw [← TopPair.singularCohomologyMap_id]
      congr 1
      refine TopPair.hom_ext_of_fst _ (by
        ext x
        have h1 := TopPair.ofSubsetMap_fst_apply (𝟙 (TopCat.of (SphereComp E)))
          (TopCat.mapsTo_id_compl_compacts (compacts_map_mono (stereoOpenIncl U) hK_le)) x
        have h2 := TopPair.ofSubsetMap_fst_apply (𝟙 (TopCat.of (SphereComp E)))
          (mapsTo_id_of_subset (nbhdPairOfCompact_V_eq hU (nbhdPairOfCompact K)).le) x
        exact (congrArg _ h1).trans h2)
    have hmid : TopPair.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
          (ofSubsetIsoOfInclusionUniv (nbhdPairOfCompact K).V).inv m ≫
        TopPair.singularCohomologyMap (ofInclusionIsoUnivEq
          (Set.eq_univ_of_univ_subset (nbhdPairOfCompact K).subset_U)
          (nbhdPairOfCompact K).V_subset_U).hom m ≫
        TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 _)
          (mapsTo_id_of_subset (nbhdPairOfCompact_V_eq hU (nbhdPairOfCompact K)).le)) m ≫
        (TopCat.singularCohomologyComplCompactsMapIso ratMod ℚ ratMod
          (isOpenEmbedding_stereoOpenIncl hU) (compactOfNbhdPair hU (nbhdPairOfCompact K)) m).hom ≫
        TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 _)
          (TopCat.mapsTo_id_compl_compacts hK_le)) m =
        (TopCat.singularCohomologyComplCompactsMapIso ratMod ℚ ratMod
          (isOpenEmbedding_stereoOpenIncl hU) K m).hom := by
      rw [← hnat, ← Category.assoc (TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 _)
          (mapsTo_id_of_subset (nbhdPairOfCompact_V_eq hU (nbhdPairOfCompact K)).le)) m),
        ← Category.assoc (TopPair.singularCohomologyMap (ofInclusionIsoUnivEq _ _).hom m),
        ← Category.assoc (TopPair.singularCohomologyMap (ofSubsetIsoOfInclusionUniv _).inv m),
        hloop, Category.id_comp]
    rw [← TopCat.singularCohomologyMap_comp_compactSupportCohomologyι m hK_le]
    simpa only [Category.assoc] using
      congrArg (fun φ ↦ (TopCat.singularCohomologyComplCompactsMapIso ratMod ℚ ratMod
        (isOpenEmbedding_stereoOpenIncl hU) K m).inv ≫ φ ≫ TopCat.compactSupportCohomologyι m K)
        hmid |>.trans (by rw [Iso.inv_hom_id_assoc])
  inv_hom_id := by
    refine nbhdCohomology_hom_ext fun P ↦ ?_
    rw [Category.comp_id, nbhdCohomologyι_desc_assoc, Category.assoc, Category.assoc,
      Category.assoc, TopCat.compactSupportCohomologyι_desc, Iso.hom_inv_id_assoc]
    have hPeq := nbhdPairOfCompact_compactOfNbhdPair hU P
    have hPle : P ≤ nbhdPairOfCompact (compactOfNbhdPair hU P) := hPeq.ge
    rw [← singularCohomologyMap_comp_nbhdCohomologyι m hPle, ← Category.assoc, ← Category.assoc]
    congr 1
    simp only [← TopPair.singularCohomologyMap_comp]
    congr 1
    refine TopPair.hom_ext_of_fst _ (by
      ext x
      apply Subtype.ext
      have h1 := TopPair.ofSubsetMap_fst_apply (𝟙 (TopCat.of (SphereComp E)))
        (mapsTo_id_of_subset (nbhdPairOfCompact_V_eq hU P).le) x.val
      have h2 := OpenNhdPair.inclMap_fst_apply hPle x
      exact h1.trans h2.symm)

/-- Action of `(compactSupportNbhdIso hU m).hom` on the canonical map from compact-support
cohomology supported on a compact subset `K ⊆ U`. -/
@[reassoc]
lemma compactSupportCohomologyι_comp_compactSupportNbhdIso_hom {U : Set E} (hU : IsOpen U) (m : ℕ)
    (K : Compacts (TopCat.of ↥U)) :
    TopCat.compactSupportCohomologyι m K ≫ (compactSupportNbhdIso hU m).hom =
      (TopCat.singularCohomologyComplCompactsMapIso ratMod ℚ ratMod
          (isOpenEmbedding_stereoOpenIncl hU) K m).inv ≫
        TopPair.singularCohomologyMap (ofSubsetIsoOfInclusionUniv (nbhdPairOfCompact K).V).inv m ≫
        nbhdCohomologyι m (nbhdPairOfCompact K) :=
  TopCat.compactSupportCohomologyι_desc _ _ K

/-- Naturality of `compactSupportNbhdIso` under open inclusions `U' ⊆ U`. -/
@[reassoc]
lemma compactSupportNbhdIso_hom_naturality {U' U : Set E} (hU' : IsOpen U') (hU : IsOpen U)
    (hU'U : U' ⊆ U) (m : ℕ) :
    TopCat.compactSupportCohomologyExtend
        (f := TopCat.ofHom (ContinuousMap.inclusion hU'U))
        (isOpenEmbedding_openInclusion hU' hU hU'U) m ≫
      (compactSupportNbhdIso hU m).hom =
    (compactSupportNbhdIso hU' m).hom ≫
      nbhdCohomologyRes Set.Subset.rfl (closedCompactify_mono E (Set.compl_subset_compl.2 hU'U))
        m := by
  let i : TopCat.of ↥U' ⟶ TopCat.of ↥U := TopCat.ofHom (ContinuousMap.inclusion hU'U)
  have hi : IsOpenEmbedding i := isOpenEmbedding_openInclusion hU' hU hU'U
  have hcomp_eq : i ≫ stereoOpenIncl U = stereoOpenIncl U' := by
    apply TopCat.ext; intro x; rfl
  refine TopCat.compactSupportCohomology_hom_ext fun K ↦ ?_
  rw [TopCat.compactSupportCohomologyι_comp_extend_assoc,
    compactSupportCohomologyι_comp_compactSupportNbhdIso_hom,
    compactSupportCohomologyι_comp_compactSupportNbhdIso_hom_assoc]
  have hle : K.map (i ≫ stereoOpenIncl U) (i ≫ stereoOpenIncl U).hom.continuous ≤
      (K.map i i.hom.continuous).map (stereoOpenIncl U) (stereoOpenIncl U).hom.continuous :=
    fun p hp ↦ by
      obtain ⟨x, hx, rfl⟩ := hp
      exact ⟨i x, ⟨x, hx, rfl⟩, rfl⟩
  have hinv := TopCat.singularCohomologyComplCompactsMapIso_inv_comp
    (R := ratMod) (k := ℚ) (M := ratMod) hi (isOpenEmbedding_stereoOpenIncl hU)
    (by rw [hcomp_eq]; exact isOpenEmbedding_stereoOpenIncl hU') K hle m
  have hV_eq : ((K.map i i.hom.continuous).map (stereoOpenIncl U)
      (stereoOpenIncl U).hom.continuous : Set (SphereComp E))ᶜ =
      (K.map (stereoOpenIncl U') (stereoOpenIncl U').hom.continuous : Set (SphereComp E))ᶜ := by
    refine congrArg compl (Set.ext fun p ↦ ⟨?_, ?_⟩)
    · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨i x, ⟨x, hx, rfl⟩, rfl⟩
  rw [nbhdCohomologyι_res]
  let Q' : OpenNhdPair (TopCat.of (SphereComp E)) Set.univ (closedCompactify E Uᶜ) :=
    ⟨(nbhdPairOfCompact K).U, (nbhdPairOfCompact K).V, (nbhdPairOfCompact K).isOpen_U,
      (nbhdPairOfCompact K).isOpen_V, Set.Subset.rfl.trans (nbhdPairOfCompact K).subset_U,
      (closedCompactify_mono E (Set.compl_subset_compl.2 hU'U)).trans
        (nbhdPairOfCompact K).subset_V, (nbhdPairOfCompact K).V_subset_U⟩
  have hleP : Q' ≤ nbhdPairOfCompact (K.map i i.hom.continuous) :=
    ⟨Set.Subset.rfl, hV_eq.le⟩
  change _ = (TopCat.singularCohomologyComplCompactsMapIso ratMod ℚ ratMod
      (isOpenEmbedding_stereoOpenIncl hU') K m).inv ≫
    TopPair.singularCohomologyMap (ofSubsetIsoOfInclusionUniv (nbhdPairOfCompact K).V).inv m ≫
    nbhdCohomologyι m Q'
  rw [← singularCohomologyMap_comp_nbhdCohomologyι m hleP]
  have hiso_eq : (TopCat.singularCohomologyComplCompactsMapIso ratMod ℚ ratMod hi K m).inv ≫
      (TopCat.singularCohomologyComplCompactsMapIso ratMod ℚ ratMod
        (isOpenEmbedding_stereoOpenIncl hU) (K.map i i.hom.continuous) m).inv ≫
      TopPair.singularCohomologyMap
        (ofSubsetIsoOfInclusionUniv (nbhdPairOfCompact (K.map i i.hom.continuous)).V).inv m =
      (TopCat.singularCohomologyComplCompactsMapIso ratMod ℚ ratMod
        (isOpenEmbedding_stereoOpenIncl hU') K m).inv ≫
      TopPair.singularCohomologyMap
        (ofSubsetIsoOfInclusionUniv (nbhdPairOfCompact K).V).inv m ≫
      TopPair.singularCohomologyMap (OpenNhdPair.inclMap hleP) m := by
    rw [← Category.assoc _ _ (TopPair.singularCohomologyMap _ m), hinv, Category.assoc]
    have hVcomp : (K.map (i ≫ stereoOpenIncl U)
        (i ≫ stereoOpenIncl U).hom.continuous : Set (SphereComp E))ᶜ =
        (K.map (stereoOpenIncl U') (stereoOpenIncl U').hom.continuous : Set (SphereComp E))ᶜ :=
      congrArg compl (by ext p; simp [hcomp_eq])
    have hcongr : (TopCat.singularCohomologyComplCompactsMapIso ratMod ℚ ratMod
          (show IsOpenEmbedding (i ≫ stereoOpenIncl U) from
            hcomp_eq ▸ isOpenEmbedding_stereoOpenIncl hU') K m).inv =
        (TopCat.singularCohomologyComplCompactsMapIso ratMod ℚ ratMod
          (isOpenEmbedding_stereoOpenIncl hU') K m).inv ≫
        TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 _)
          (mapsTo_id_of_subset hVcomp.le)) m := by
      let e1 := TopCat.singularCohomologyComplCompactsMapIso ratMod ℚ ratMod
        (show IsOpenEmbedding (i ≫ stereoOpenIncl U) from
          hcomp_eq ▸ isOpenEmbedding_stereoOpenIncl hU') K m
      let e2 := TopCat.singularCohomologyComplCompactsMapIso ratMod ℚ ratMod
        (isOpenEmbedding_stereoOpenIncl hU') K m
      change e1.inv = e2.inv ≫ _
      rw [← cancel_mono e1.hom, Iso.inv_hom_id, Category.assoc, ← cancel_epi e2.hom,
        Iso.hom_inv_id_assoc, Category.comp_id]
      simp only [e1, e2, TopCat.singularCohomologyComplCompactsMapIso_hom,
        ← TopPair.singularCohomologyMap_comp]
      congr 1
      refine TopPair.hom_ext_of_fst _ (by
        ext x
        have h1 := TopPair.ofSubsetMap_fst_apply (i ≫ stereoOpenIncl U)
          (TopCat.mapsTo_compl_compacts_map
            (show IsOpenEmbedding (i ≫ stereoOpenIncl U) from
              hcomp_eq ▸ isOpenEmbedding_stereoOpenIncl hU').injective K) x
        have h2 := TopPair.ofSubsetMap_fst_apply (𝟙 (TopCat.of (SphereComp E)))
          (mapsTo_id_of_subset hVcomp.le) ((i ≫ stereoOpenIncl U) x)
        have h3 := TopPair.ofSubsetMap_fst_apply (stereoOpenIncl U')
          (TopCat.mapsTo_compl_compacts_map (isOpenEmbedding_stereoOpenIncl hU').injective K) x
        exact h3.trans ((ConcreteCategory.congr_hom hcomp_eq x).symm.trans
          (h2.symm.trans (congrArg _ h1.symm))))
    rw [hcongr, Category.assoc]
    congr 1
    simp only [← TopPair.singularCohomologyMap_comp]
    congr 1
    refine TopPair.hom_ext_of_fst _ (by
      ext x
      have h1 := TopPair.ofSubsetMap_fst_apply (𝟙 (TopCat.of (SphereComp E)))
        (TopCat.mapsTo_id_compl_compacts hle) x.val
      have h2 := TopPair.ofSubsetMap_fst_apply (𝟙 (TopCat.of (SphereComp E)))
        (mapsTo_id_of_subset hVcomp.le) x.val
      have h3 := OpenNhdPair.inclMap_fst_apply hleP x
      exact ((congrArg _ h1).trans h2).trans h3.symm)
  simpa only [Category.assoc] using
    congrArg (· ≫ nbhdCohomologyι m (nbhdPairOfCompact (K.map i i.hom.continuous))) hiso_eq

end CompactSupportComparison

section AlexanderDuality

variable {E : Type 0} [NormedAddCommGroup E]

/-- Open polar cap `{ p ∈ SphereComp E | r < p.1.2 }` around `sphereInfty E`. -/
private def capOpen (r : ℝ) : Set (SphereComp E) :=
  { p | r < (p : E × ℝ).2 }

private lemma isOpen_capOpen (r : ℝ) : IsOpen (capOpen (E := E) r) :=
  isOpen_lt continuous_const (continuous_snd.comp continuous_subtypeVal)

private lemma sphereInfty_mem_capOpen {r : ℝ} (hr : r < 1) :
    sphereInfty E ∈ capOpen (E := E) r :=
  hr

variable [NormedSpace ℝ E]

private lemma exists_capOpen_subset [FiniteDimensional ℝ E] {V : Set (SphereComp E)} (hV : IsOpen V)
    (hinf : sphereInfty E ∈ V) :
    ∃ r ∈ Set.Ioo (0 : ℝ) 1, capOpen (E := E) r ⊆ V := by
  by_cases hne : Vᶜ.Nonempty
  · obtain ⟨p₀, hp₀, hmax⟩ := hV.isClosed_compl.isCompact.exists_isMaxOn hne
      (continuous_snd.comp continuous_subtypeVal).continuousOn
    have hlt : (p₀ : E × ℝ).2 < 1 := sphereComp_snd_lt_one fun h ↦ hp₀ (h ▸ hinf)
    refine ⟨max (1 / 2) (((p₀ : E × ℝ).2 + 1) / 2),
      ⟨by positivity, max_lt (by norm_num) (by linarith)⟩, fun p hp ↦ ?_⟩
    by_contra hpV
    have hle : (p : E × ℝ).2 ≤ (p₀ : E × ℝ).2 := hmax hpV
    have hgt : ((p₀ : E × ℝ).2 + 1) / 2 < (p : E × ℝ).2 := lt_of_le_of_lt (le_max_right _ _) hp
    linarith
  · rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hne
    exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, hne ▸ Set.subset_univ _⟩

private lemma capOpen_homotopy_aux {r s t : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hs : r < s)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < ((1 - r ^ 2) * ((1 - t) * s + t) ^ 2 - r ^ 2 * (1 - t) ^ 2 * (1 - s ^ 2)) := by
  have hid : (1 - r ^ 2) * ((1 - t) * s + t) ^ 2 - r ^ 2 * (1 - t) ^ 2 * (1 - s ^ 2) =
      (1 - t) ^ 2 * (s ^ 2 - r ^ 2) + (1 - r ^ 2) * (2 * (1 - t) * t * s + t ^ 2) := by ring
  rw [hid]
  have h1r : 0 < 1 - r ^ 2 := by nlinarith
  have hsr : 0 < s ^ 2 - r ^ 2 := by nlinarith
  have hterm1 : 0 ≤ (1 - t) ^ 2 * (s ^ 2 - r ^ 2) := by positivity
  have hterm2 : 0 ≤ (1 - r ^ 2) * (2 * (1 - t) * t * s + t ^ 2) := by
    have : 0 ≤ 1 - t := sub_nonneg.2 ht1
    have : 0 ≤ s := by linarith
    positivity
  rcases eq_or_lt_of_le ht1 with rfl | hlt
  · have : 0 < (1 - r ^ 2) * (2 * (1 - 1) * 1 * s + 1 ^ 2) := by simpa using h1r
    linarith
  · have : 0 < (1 - t) ^ 2 * (s ^ 2 - r ^ 2) := mul_pos (sq_pos_of_pos (sub_pos.2 hlt)) hsr
    linarith

private lemma contractibleSpace_capOpen {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    ContractibleSpace ↥(capOpen (E := E) r) := by
  rw [contractible_iff_id_nullhomotopic]
  let x₀ : ↥(capOpen (E := E) r) := ⟨sphereInfty E, hr.2⟩
  let w : unitInterval × ↥(capOpen (E := E) r) → E × ℝ := fun tp ↦
    ((1 - (tp.1 : ℝ)) • tp.2.val.val.1, (1 - (tp.1 : ℝ)) * tp.2.val.val.2 + (tp.1 : ℝ))
  have hw_cont : Continuous w := Continuous.prodMk
    ((continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).smul
      (continuous_fst.comp (continuous_subtypeVal.comp (continuous_subtypeVal.comp
        continuous_snd))))
    (((continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).mul
      (continuous_snd.comp (continuous_subtypeVal.comp (continuous_subtypeVal.comp
        continuous_snd)))).add (continuous_subtypeVal.comp continuous_fst))
  have hw2_pos : ∀ tp, 0 < (w tp).2 := fun tp ↦ by
    have ht0 : 0 ≤ (tp.1 : ℝ) := tp.1.property.1
    have ht1 : (tp.1 : ℝ) ≤ 1 := tp.1.property.2
    have hs : 0 < tp.2.val.val.2 := hr.1.trans tp.2.property
    change 0 < (1 - (tp.1 : ℝ)) * tp.2.val.val.2 + (tp.1 : ℝ)
    rcases eq_or_lt_of_le ht1 with h1 | hlt
    · rw [h1]; linarith
    · have : 0 < (1 - (tp.1 : ℝ)) * tp.2.val.val.2 := mul_pos (sub_pos.2 hlt) hs
      linarith
  have hquad_pos : ∀ tp, 0 < ‖(w tp).1‖ ^ 2 + (w tp).2 ^ 2 := fun tp ↦ by
    have := hw2_pos tp
    positivity
  have hmem : ∀ tp, r < ((Real.sqrt (‖(w tp).1‖ ^ 2 + (w tp).2 ^ 2))⁻¹ • w tp).2 := fun tp ↦ by
    have hq := hquad_pos tp
    have hρ : 0 < Real.sqrt (‖(w tp).1‖ ^ 2 + (w tp).2 ^ 2) := Real.sqrt_pos.2 hq
    change r < (Real.sqrt (‖(w tp).1‖ ^ 2 + (w tp).2 ^ 2))⁻¹ * (w tp).2
    rw [inv_mul_eq_div, lt_div_iff₀ hρ]
    have hsq : r ^ 2 * (‖(w tp).1‖ ^ 2 + (w tp).2 ^ 2) < (w tp).2 ^ 2 := by
      have hv : ‖(w tp).1‖ ^ 2 = (1 - (tp.1 : ℝ)) ^ 2 * (1 - tp.2.val.val.2 ^ 2) := by
        change ‖(1 - (tp.1 : ℝ)) • tp.2.val.val.1‖ ^ 2 = _
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 tp.1.property.2), mul_pow]
        have := tp.2.val.property
        nlinarith
      rw [hv]
      have haux := capOpen_homotopy_aux hr.1 hr.2 tp.2.property tp.1.property.1 tp.1.property.2
      change r ^ 2 * ((1 - (tp.1 : ℝ)) ^ 2 * (1 - tp.2.val.val.2 ^ 2) +
          ((1 - (tp.1 : ℝ)) * tp.2.val.val.2 + (tp.1 : ℝ)) ^ 2) <
        ((1 - (tp.1 : ℝ)) * tp.2.val.val.2 + (tp.1 : ℝ)) ^ 2
      linarith
    have hmul : (r * Real.sqrt (‖(w tp).1‖ ^ 2 + (w tp).2 ^ 2)) ^ 2 < (w tp).2 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hq.le]; exact hsq
    nlinarith [mul_pos hr.1 hρ, hw2_pos tp]
  have hsph : ∀ tp, ‖((Real.sqrt (‖(w tp).1‖ ^ 2 + (w tp).2 ^ 2))⁻¹ • w tp).1‖ ^ 2 +
      ((Real.sqrt (‖(w tp).1‖ ^ 2 + (w tp).2 ^ 2))⁻¹ • w tp).2 ^ 2 = 1 := fun tp ↦ by
    have hq := hquad_pos tp
    have hρ : 0 < Real.sqrt (‖(w tp).1‖ ^ 2 + (w tp).2 ^ 2) := Real.sqrt_pos.2 hq
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 hρ), mul_pow, inv_pow, Real.sq_sqrt hq.le]
    rw [← mul_add, inv_mul_cancel₀ hq.ne']
  let f : unitInterval × ↥(capOpen (E := E) r) → ℝ :=
    fun tp ↦ Real.sqrt (‖(w tp).1‖ ^ 2 + (w tp).2 ^ 2)
  have hf_cont : Continuous f := Real.continuous_sqrt.comp <|
    ((continuous_norm.comp (continuous_fst.comp hw_cont)).pow 2).add
      ((continuous_snd.comp hw_cont).pow 2)
  have hf0 : ∀ tp, f tp ≠ 0 := fun tp ↦ (Real.sqrt_pos.2 (hquad_pos tp)).ne'
  refine ⟨x₀, ⟨⟨⟨fun tp ↦ ⟨⟨(f tp)⁻¹ • w tp, hsph tp⟩, hmem tp⟩,
    Continuous.subtype_mk (Continuous.subtype_mk ((hf_cont.inv₀ hf0).smul hw_cont) _) _⟩, ?_, ?_⟩⟩⟩
  · intro p
    apply Subtype.ext; apply Subtype.ext
    have hw0 : w (0, p) = p.val.val := by
      change ((1 - (0 : ℝ)) • p.val.val.1, (1 - (0 : ℝ)) * p.val.val.2 + (0 : ℝ)) = p.val.val
      simp
    change (Real.sqrt (‖(w (0, p)).1‖ ^ 2 + (w (0, p)).2 ^ 2))⁻¹ • w (0, p) = p.val.val
    rw [hw0, p.val.property, Real.sqrt_one, inv_one, one_smul]
  · intro p
    apply Subtype.ext; apply Subtype.ext
    have hw1 : w (1, p) = (0, 1) := by
      change ((1 - (1 : ℝ)) • p.val.val.1, (1 - (1 : ℝ)) * p.val.val.2 + (1 : ℝ)) = (0, 1)
      simp
    change (Real.sqrt (‖(w (1, p)).1‖ ^ 2 + (w (1, p)).2 ^ 2))⁻¹ • w (1, p) = (0, 1)
    rw [hw1]; simp

private lemma pathConnectedSpace_sphereComp (hpos : 0 < Module.finrank ℝ E) :
    PathConnectedSpace (SphereComp E) := by
  have hnt : Nontrivial E := Module.nontrivial_of_finrank_pos hpos
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  let e : E := ‖v₀‖⁻¹ • v₀
  have he : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (norm_pos_iff.2 hv₀)),
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hv₀)]
  have hjoined_inf : Joined (stereoIncl E 0) (sphereInfty E) := by
    let γ : Path (stereoIncl E 0) (sphereInfty E) :=
      { toFun := fun t ↦ ⟨(Real.sin (Real.pi * (t : ℝ)) • e, -Real.cos (Real.pi * (t : ℝ))), by
          rw [norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs, neg_sq]
          exact Real.sin_sq_add_cos_sq _⟩
        continuous_toFun := by
          refine Continuous.subtype_mk ?_ _
          exact Continuous.prodMk
            ((Real.continuous_sin.comp (continuous_const.mul continuous_subtypeVal)).smul
              continuous_const)
            (Real.continuous_cos.comp (continuous_const.mul continuous_subtypeVal)).neg
        source' := by
          apply Subtype.ext; apply Prod.ext
          · rw [stereoIncl_val_fst E 0]; simp
          · rw [stereoIncl_val_snd E 0]; simp
        target' := by
          apply Subtype.ext; apply Prod.ext <;> simp }
    exact ⟨γ⟩
  have hjoined_to_zero : ∀ p : SphereComp E, Joined p (stereoIncl E 0) := fun p ↦ by
    by_cases hp : p = sphereInfty E
    · exact hp ▸ hjoined_inf.symm
    · have hp' : p ∈ Set.range (stereoIncl E) := by rw [range_stereoIncl]; exact hp
      obtain ⟨x, rfl⟩ := hp'
      exact (PathConnectedSpace.joined x 0).map (stereoIncl E).hom.continuous
  exact ⟨⟨sphereInfty E⟩, fun p q ↦ (hjoined_to_zero p).trans (hjoined_to_zero q).symm⟩

private lemma nbhdCohomologyRes_eq_map_id {X : TopCat.{0}} {A B A' B' : Set X}
    (hA : A ⊆ A') (hB : B ⊆ B') (n : ℕ) :
    nbhdCohomologyRes hA hB n =
      nbhdCohomologyMap (𝟙 X) (mapsTo_id_of_subset hA) (mapsTo_id_of_subset hB) n := by
  have h1 := nbhdCohomologyMap_comp_res (𝟙 X) (mapsTo_id_of_subset (Set.Subset.rfl : A' ⊆ A'))
    (mapsTo_id_of_subset (Set.Subset.rfl : B' ⊆ B')) hA hB n
  rw [nbhdCohomologyMap_id, Category.id_comp] at h1
  exact h1.trans (nbhdCohomologyMap_congr rfl _ _ _ _ n)

variable [FiniteDimensional ℝ E]

private lemma isZero_singularCohomology_sphereComp_capOpen {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    {k : ℕ} (hk : k ≠ Module.finrank ℝ E) :
    IsZero ((TopPair.ofSubset (X := TopCat.of (SphereComp E))
      (capOpen (E := E) r)).singularCohomology ratMod ℚ ratMod k) := by
  let P := TopPair.ofSubset (X := TopCat.of (SphereComp E)) (capOpen (E := E) r)
  have : ContractibleSpace P.snd := contractibleSpace_capOpen hr
  cases k with
  | zero =>
    have hpos : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero hk.symm
    have : PathConnectedSpace P.fst := pathConnectedSpace_sphereComp hpos
    have : Nonempty P.snd := ⟨⟨sphereInfty E, hr.2⟩⟩
    exact P.isZero_singularCohomology_of_isZero_singularHomology ratMod ratMod 0 fun j hj ↦ by
      rw [Nat.le_zero.1 hj]
      exact P.isZero_singularHomology_zero ratMod
  | succ q =>
    have hcap_zero : IsZero (P.snd.singularCohomology ratMod ℚ ratMod (q + 1)) :=
      TauCeti.isZero_singularCohomology_of_contractibleSpace ratMod ℚ ratMod P.snd
        (Nat.succ_ne_zero q)
    have hmono : Mono (P.singularCohomologyπ ratMod ℚ ratMod (q + 1)) := by
      have hδ0 : P.singularCohomologyδ ratMod ℚ ratMod q (q + 1) = 0 := by
        cases q with
        | zero =>
          obtain ⟨x₀, ⟨H⟩⟩ := id_nullhomotopic P.snd
          let c : P.fst ⟶ P.snd := TopCat.ofHom (ContinuousMap.const _ x₀)
          have hhom : ContinuousMap.Homotopy (P.map ≫ c).hom (ContinuousMap.id P.snd) := H.symm
          have hcomp : TopCat.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod) c 0 ≫
              TopCat.singularCohomologyMap P.map 0 = 𝟙 _ := by
            rw [← TopCat.singularCohomologyMap_comp,
              TopCat.Homotopy.congr_singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
                hhom 0]
            exact TopCat.singularCohomologyMap_id P.snd 0
          have : Epi (TopCat.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod) P.map 0) :=
            epi_of_epi_fac hcomp
          exact (cancel_epi (TopCat.singularCohomologyMap P.map 0)).1 <| by
            rw [P.singularCohomologyMap_comp_singularCohomologyδ ratMod ℚ ratMod 0 1 rfl, comp_zero]
        | succ q' =>
          exact (TauCeti.isZero_singularCohomology_of_contractibleSpace ratMod ℚ ratMod P.snd
            (Nat.succ_ne_zero q')).eq_of_src _ _
      exact (P.singularCohomology_exact_relative ratMod ℚ ratMod q (q + 1)).mono_g hδ0
    have hepi : Epi (P.singularCohomologyπ ratMod ℚ ratMod (q + 1)) :=
      (P.singularCohomology_exact_space ratMod ℚ ratMod (q + 1)).epi_f (hcap_zero.eq_of_tgt _ _)
    have hpi_iso : IsIso (P.singularCohomologyπ ratMod ℚ ratMod (q + 1)) := isIso_of_mono_of_epi _
    have hs_zero : IsZero ((TopCat.sphere.{0} (Module.finrank ℝ E)).singularCohomology
        ratMod ℚ ratMod (q + 1)) :=
      TauCeti.isZero_singularCohomology_topCatSphere_of_ne ℚ ratMod (Module.finrank ℝ E) q hk
    let e : TopCat.of (SphereComp E) ≅ TopCat.sphere.{0} (Module.finrank ℝ E) :=
      TopCat.isoOfHomeo (sphereCompHomeoTopCatSphere E)
    have hiso_sp : (TopCat.of (SphereComp E)).singularCohomology ratMod ℚ ratMod (q + 1) ≅
        (TopCat.sphere.{0} (Module.finrank ℝ E)).singularCohomology ratMod ℚ ratMod (q + 1) :=
      { hom := TopCat.singularCohomologyMap e.inv (q + 1)
        inv := TopCat.singularCohomologyMap e.hom (q + 1)
        hom_inv_id := by
          rw [← TopCat.singularCohomologyMap_comp, e.hom_inv_id, TopCat.singularCohomologyMap_id]
        inv_hom_id := by
          rw [← TopCat.singularCohomologyMap_comp, e.inv_hom_id, TopCat.singularCohomologyMap_id] }
    exact (hs_zero.of_iso hiso_sp).of_iso
      (@asIso _ _ _ _ (P.singularCohomologyπ ratMod ℚ ratMod (q + 1)) hpi_iso)

/-- Neighborhood cohomology `ℋ^k(SphereComp E; Set.univ, {sphereInfty E})` vanishes for
`k ≠ dim_ℝ E`. -/
theorem isZero_nbhdCohomology_sphere_infty {k : ℕ} (hk : k ≠ Module.finrank ℝ E) :
    IsZero (nbhdCohomology (TopCat.of (SphereComp E)) Set.univ {sphereInfty E} k) := by
  rw [IsZero.iff_id_eq_zero]
  refine nbhdCohomology_hom_ext fun P ↦ ?_
  rw [Category.comp_id, comp_zero]
  obtain ⟨r, hr, hsub⟩ := exists_capOpen_subset P.isOpen_V (P.subset_V rfl)
  let Q : OpenNhdPair (TopCat.of (SphereComp E)) Set.univ {sphereInfty E} :=
    ⟨Set.univ, capOpen r, isOpen_univ, isOpen_capOpen r, Set.Subset.rfl,
      Set.singleton_subset_iff.2 (sphereInfty_mem_capOpen hr.2), Set.subset_univ _⟩
  have hPQ : P ≤ Q := ⟨P.subset_U, hsub⟩
  rw [← singularCohomologyMap_comp_nbhdCohomologyι k hPQ]
  have hQ0 : IsZero ((TopPair.ofInclusion Q.V_subset_U).singularCohomology ratMod ℚ ratMod k) :=
    (isZero_singularCohomology_sphereComp_capOpen hr hk).of_iso
      ((TopPair.singularCohomologyFunctor ratMod ℚ ratMod k).mapIso
        (ofSubsetIsoOfInclusionUniv (X := TopCat.of (SphereComp E)) (capOpen (E := E) r)).op)
  rw [hQ0.eq_of_tgt (TopPair.singularCohomologyMap (OpenNhdPair.inclMap hPQ) k) 0, zero_comp]

/-- **Alexander duality** in neighborhood cohomology: for open `U ⊆ E` and `p + 2 ≤ dim_ℝ E`,
`ℋ^p(SphereComp E; closedCompactify E Uᶜ, {∞}) ≅ H^{p+1}_c(U; ℚ)`. -/
def alexanderDualityIso {U : Set E} (hU : IsOpen U) {p : ℕ}
    (hp : p + 2 ≤ Module.finrank ℝ E) :
    nbhdCohomology (TopCat.of (SphereComp E)) (closedCompactify E Uᶜ) {sphereInfty E} p ≅
      (TopCat.of ↥U).compactSupportCohomology ratMod ℚ ratMod (p + 1) :=
  have : IsIso (nbhdTripleδ (X := TopCat.of (SphereComp E)) (A := Set.univ)
      (B := closedCompactify E Uᶜ) (C := {sphereInfty E}) p (p + 1) rfl) :=
    isIso_nbhdTripleδ_of_isZero (Set.subset_univ _)
      (Set.singleton_subset_iff.2 (sphereInfty_mem_closedCompactify E Uᶜ)) p (p + 1)
      (isZero_nbhdCohomology_sphere_infty (by omega))
      (isZero_nbhdCohomology_sphere_infty (by omega)) rfl
  asIso (nbhdTripleδ (X := TopCat.of (SphereComp E)) (A := Set.univ)
      (B := closedCompactify E Uᶜ) (C := {sphereInfty E}) p (p + 1) rfl) ≪≫
    (compactSupportNbhdIso hU (p + 1)).symm

/-- Composing `(alexanderDualityIso hU hp).hom` with `(compactSupportNbhdIso hU (p + 1)).hom`
recovers the neighborhood cohomology triple connecting homomorphism `nbhdTripleδ`. -/
@[reassoc]
lemma alexanderDualityIso_hom_comp_compactSupportNbhdIso_hom {U : Set E} (hU : IsOpen U) {p : ℕ}
    (hp : p + 2 ≤ Module.finrank ℝ E) :
    (alexanderDualityIso hU hp).hom ≫ (compactSupportNbhdIso hU (p + 1)).hom =
      nbhdTripleδ (X := TopCat.of (SphereComp E)) (A := Set.univ)
        (B := closedCompactify E Uᶜ) (C := {sphereInfty E}) p (p + 1) rfl := by
  simp [alexanderDualityIso]

/-- Naturality of `alexanderDualityIso` under open inclusions `U' ⊆ U`. -/
@[reassoc]
lemma alexanderDualityIso_hom_naturality {U' U : Set E} (hU' : IsOpen U') (hU : IsOpen U)
    (hU'U : U' ⊆ U) {p : ℕ} (hp : p + 2 ≤ Module.finrank ℝ E) :
    (alexanderDualityIso hU' hp).hom ≫
        TopCat.compactSupportCohomologyExtend
          (f := TopCat.ofHom (ContinuousMap.inclusion hU'U))
          (isOpenEmbedding_openInclusion hU' hU hU'U) (p + 1) =
      nbhdCohomologyRes (closedCompactify_mono E (Set.compl_subset_compl.2 hU'U))
          Set.Subset.rfl p ≫
        (alexanderDualityIso hU hp).hom := by
  rw [← cancel_mono (compactSupportNbhdIso hU (p + 1)).hom, Category.assoc, Category.assoc,
    alexanderDualityIso_hom_comp_compactSupportNbhdIso_hom,
    compactSupportNbhdIso_hom_naturality hU' hU hU'U (p + 1),
    alexanderDualityIso_hom_comp_compactSupportNbhdIso_hom_assoc,
    nbhdCohomologyRes_eq_map_id, nbhdCohomologyRes_eq_map_id]
  exact nbhdTripleδ_naturality (X := TopCat.of (SphereComp E)) (Y := TopCat.of (SphereComp E))
    (A := Set.univ) (B := closedCompactify E Uᶜ) (C := {sphereInfty E})
    (A' := Set.univ) (B' := closedCompactify E U'ᶜ) (C' := {sphereInfty E})
    (𝟙 _) (fun _ hx ↦ hx)
    (fun _ hx ↦ closedCompactify_mono E (Set.compl_subset_compl.2 hU'U) hx)
    (fun _ hx ↦ hx) p (p + 1) rfl

/-- **Alexander duality vanishing bridge**: for a closed subset `Z ⊆ E` and `p + 2 ≤ dim_ℝ E`,
if `H_{dim E - p}(E, E \ Z; ℚ) = 0`, then `ℋ^p(SphereComp E; closedCompactify E Z, {∞}) = 0`. -/
theorem isZero_nbhdCohomology_of_isZero_relHomology {Z : Set E} (hZ : IsClosed Z) {p : ℕ}
    (hp : p + 2 ≤ Module.finrank ℝ E)
    (hH : IsZero ((TopPair.ofSubset (Zᶜ : Set (TopCat.of E))).singularHomology ratMod
      (Module.finrank ℝ E - p))) :
    IsZero (nbhdCohomology (TopCat.of (SphereComp E)) (closedCompactify E Z)
      {sphereInfty E} p) := by
  let n := Module.finrank ℝ E
  have hn : p + 2 ≤ n := hp
  have hnp : (n - p - 1) + 1 = n - p := by omega
  let P := TopPair.ofSubset (Zᶜ : Set (TopCat.of E))
  have hcontr : ContractibleSpace P.fst := inferInstanceAs (ContractibleSpace E)
  have hE1 : IsZero (((singularHomologyFunctor (ModuleCat.{0} ℚ) (n - p)).obj ratMod).obj P.fst) :=
    TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace ratMod P.fst (by omega)
  have hE2 : IsZero (((singularHomologyFunctor (ModuleCat.{0} ℚ)
      (n - p - 1)).obj ratMod).obj P.fst) :=
    TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace ratMod P.fst (by omega)
  have hsub_zero : IsZero (((singularHomologyFunctor (ModuleCat.{0} ℚ)
      (n - p - 1)).obj ratMod).obj P.snd) := by
    have hepi : Epi (P.singularHomologyδ ratMod (n - p) (n - p - 1) hnp) :=
      (P.singularHomology_exact_subspace ratMod (n - p) (n - p - 1) hnp).epi_f
        (hE2.eq_of_tgt _ _)
    have hmono : Mono (P.singularHomologyδ ratMod (n - p) (n - p - 1) hnp) :=
      (P.singularHomology_exact_relative ratMod (n - p) (n - p - 1) hnp).mono_g
        (hE1.eq_of_src _ _)
    have hiso_δ : IsIso (P.singularHomologyδ ratMod (n - p) (n - p - 1) hnp) :=
      isIso_of_mono_of_epi _
    exact hH.of_iso
      (@asIso _ _ _ _ (P.singularHomologyδ ratMod (n - p) (n - p - 1) hnp) hiso_δ).symm
  let j : TopCat.of ↥(Zᶜ) ⟶ TopCat.of E := TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩
  have hj : IsOpenEmbedding j := hZ.isOpen_compl.isOpenEmbedding_subtypeVal
  have hpq : (p + 1) + (n - p - 1) = Module.finrank ℝ E := by omega
  have hiso_d : IsIso (openDualityMap hj (p + 1) (n - p - 1) hpq) :=
    isIso_openDualityMap hj (p + 1) (n - p - 1) hpq
  have hcs_zero : IsZero ((TopCat.of ↥(Zᶜ)).compactSupportCohomology ratMod ℚ ratMod (p + 1)) :=
    hsub_zero.of_iso (@asIso _ _ _ _ (openDualityMap hj (p + 1) (n - p - 1) hpq) hiso_d)
  have hcc : closedCompactify E (Zᶜ)ᶜ = closedCompactify E Z := by rw [compl_compl]
  exact (hcs_zero.of_iso (alexanderDualityIso hZ.isOpen_compl hp)).of_iso
    { hom := nbhdCohomologyRes hcc.le Set.Subset.rfl p
      inv := nbhdCohomologyRes hcc.ge Set.Subset.rfl p
      hom_inv_id := by rw [nbhdCohomologyRes_comp, nbhdCohomologyRes_self]
      inv_hom_id := by rw [nbhdCohomologyRes_comp, nbhdCohomologyRes_self] }

/-- **Compact Alexander duality vanishing**: for a compact subset `Z ⊆ E` and `p + 2 ≤ dim_ℝ E`,
if `H_{dim E - p}(E, E \ Z; ℚ) = 0`, then `ℋ^p(E; Z, ∅) = 0`. -/
theorem isZero_nbhdCohomology_of_isCompact_of_isZero_relHomology {Z : Set E} (hZ : IsCompact Z)
    {p : ℕ} (hp : p + 2 ≤ Module.finrank ℝ E)
    (hH : IsZero ((TopPair.ofSubset (Zᶜ : Set (TopCat.of E))).singularHomology ratMod
      (Module.finrank ℝ E - p))) :
    IsZero (nbhdCohomology (TopCat.of E) Z ∅ p) := by
  have hsph : IsZero (nbhdCohomology (TopCat.of (SphereComp E)) (closedCompactify E Z)
      {sphereInfty E} p) :=
    isZero_nbhdCohomology_of_isZero_relHomology hZ.isClosed hp hH
  have hA : IsClosed (stereoIncl E '' Z) :=
    (hZ.image (stereoIncl E).hom.continuous).isClosed
  have hdisj : stereoIncl E '' Z ∩ {sphereInfty E} ⊆ (∅ : Set (SphereComp E)) := by
    rintro _ ⟨⟨x, _, rfl⟩, hinf⟩
    exact stereoIncl_ne_infty E x hinf
  have hexc : IsIso (nbhdCohomologyRes (X := TopCat.of (SphereComp E))
      (A := stereoIncl E '' Z) (B := ∅)
      (A' := stereoIncl E '' Z ∪ {sphereInfty E}) (B' := ∅ ∪ {sphereInfty E})
      Set.subset_union_left Set.subset_union_left p) :=
    isIso_nbhdCohomologyMap_excision hA isClosed_empty isClosed_singleton
      (Set.empty_subset _) hdisj p
  have h0_img : IsZero (nbhdCohomology (TopCat.of (SphereComp E)) (stereoIncl E '' Z) ∅ p) := by
    have hcl_eq : closedCompactify E Z = stereoIncl E '' Z ∪ {sphereInfty E} := rfl
    have hiso_eq : nbhdCohomology (TopCat.of (SphereComp E)) (closedCompactify E Z)
          {sphereInfty E} p ≅
        nbhdCohomology (TopCat.of (SphereComp E))
          (stereoIncl E '' Z ∪ {sphereInfty E}) (∅ ∪ {sphereInfty E}) p :=
      { hom := nbhdCohomologyRes hcl_eq.ge (Set.empty_union _).le p
        inv := nbhdCohomologyRes hcl_eq.le (Set.empty_union _).ge p
        hom_inv_id := by rw [nbhdCohomologyRes_comp, nbhdCohomologyRes_self]
        inv_hom_id := by rw [nbhdCohomologyRes_comp, nbhdCohomologyRes_self] }
    exact (hsph.of_iso hiso_eq.symm).of_iso (@asIso _ _ _ _ _ hexc).symm
  have hopen : IsIso (nbhdCohomologyMap (stereoIncl E) (Set.mapsTo_image (stereoIncl E) Z)
      (Set.mapsTo_image (stereoIncl E) ∅) p) :=
    isIso_nbhdCohomologyMap_of_isOpenEmbedding (stereoIncl E) (isOpenEmbedding_stereoIncl E) p
  have hempty : (stereoIncl E '' (∅ : Set E)) = ∅ := Set.image_empty _
  have hiso_em : nbhdCohomology (TopCat.of (SphereComp E)) (stereoIncl E '' Z)
        (stereoIncl E '' ∅) p ≅
      nbhdCohomology (TopCat.of (SphereComp E)) (stereoIncl E '' Z) ∅ p :=
    { hom := nbhdCohomologyRes Set.Subset.rfl hempty.ge p
      inv := nbhdCohomologyRes Set.Subset.rfl hempty.le p
      hom_inv_id := by rw [nbhdCohomologyRes_comp, nbhdCohomologyRes_self]
      inv_hom_id := by rw [nbhdCohomologyRes_comp, nbhdCohomologyRes_self] }
  exact (h0_img.of_iso hiso_em).of_iso (@asIso _ _ _ _ _ hopen).symm

end AlexanderDuality

section ConvexRetract

variable {E : Type 0} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private def convexNearestRaw {K : Set E} (hKne : K.Nonempty) (hKcl : IsClosed K)
    (hKconv : Convex ℝ K) (u : E) : ↥K :=
  let h := exists_norm_eq_iInf_of_complete_convex hKne hKcl.isComplete hKconv u
  ⟨h.choose, h.choose_spec.1⟩

private lemma lipschitzWith_convexNearestRaw {K : Set E} (hKne : K.Nonempty) (hKcl : IsClosed K)
    (hKconv : Convex ℝ K) :
    LipschitzWith 1 (convexNearestRaw hKne hKcl hKconv) := by
  refine LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ ?_
  simp only [NNReal.coe_one, one_mul, Subtype.dist_eq, dist_eq_norm]
  let r := convexNearestRaw hKne hKcl hKconv
  have hspec₁ := (exists_norm_eq_iInf_of_complete_convex hKne hKcl.isComplete hKconv u₁).choose_spec
  have hspec₂ := (exists_norm_eq_iInf_of_complete_convex hKne hKcl.isComplete hKconv u₂).choose_spec
  have hi₁ : inner ℝ (u₁ - (r u₁ : E)) ((r u₂ : E) - (r u₁ : E)) ≤ 0 :=
    (norm_eq_iInf_iff_real_inner_le_zero hKconv hspec₁.1).1 hspec₁.2 (r u₂) hspec₂.1
  have hi₂ : inner ℝ (u₂ - (r u₂ : E)) ((r u₁ : E) - (r u₂ : E)) ≤ 0 :=
    (norm_eq_iInf_iff_real_inner_le_zero hKconv hspec₂.1).1 hspec₂.2 (r u₁) hspec₁.1
  have hsum : ‖(r u₁ : E) - (r u₂ : E)‖ ^ 2 ≤ inner ℝ (u₁ - u₂) ((r u₁ : E) - (r u₂ : E)) := by
    have hflip : inner ℝ (u₁ - (r u₁ : E)) ((r u₂ : E) - (r u₁ : E)) =
        -inner ℝ (u₁ - (r u₁ : E)) ((r u₁ : E) - (r u₂ : E)) := by
      rw [← inner_neg_right, neg_sub]
    have hsub : inner ℝ ((r u₁ : E) - (r u₂ : E)) ((r u₁ : E) - (r u₂ : E)) -
        inner ℝ (u₁ - u₂) ((r u₁ : E) - (r u₂ : E)) =
        inner ℝ (u₁ - (r u₁ : E)) ((r u₂ : E) - (r u₁ : E)) +
        inner ℝ (u₂ - (r u₂ : E)) ((r u₁ : E) - (r u₂ : E)) := by
      rw [hflip, inner_sub_left, inner_sub_left, inner_sub_left, inner_sub_left]
      ring
    rw [real_inner_self_eq_norm_sq] at hsub
    linarith
  have hcs : inner ℝ (u₁ - u₂) ((r u₁ : E) - (r u₂ : E)) ≤
      ‖u₁ - u₂‖ * ‖(r u₁ : E) - (r u₂ : E)‖ :=
    real_inner_le_norm _ _
  nlinarith [norm_nonneg ((r u₁ : E) - (r u₂ : E)), norm_nonneg (u₁ - u₂)]

/-- Nearest-point retraction onto a nonempty closed convex subset `K` of a complete real inner
product space. It is 1-Lipschitz and fixes every point of `K`. -/
def convexNearestRetract {K : Set E} (hKne : K.Nonempty) (hKcl : IsClosed K)
    (hKconv : Convex ℝ K) : C(E, ↥K) :=
  ⟨convexNearestRaw hKne hKcl hKconv, (lipschitzWith_convexNearestRaw hKne hKcl hKconv).continuous⟩

/-- The nearest-point retraction `convexNearestRetract` fixes every point of `K`. -/
@[simp]
lemma convexNearestRetract_apply_of_mem {K : Set E} (hKne : K.Nonempty) (hKcl : IsClosed K)
    (hKconv : Convex ℝ K) {u : E} (hu : u ∈ K) :
    (convexNearestRetract hKne hKcl hKconv u : E) = u := by
  have hspec := (exists_norm_eq_iInf_of_complete_convex hKne hKcl.isComplete hKconv u).choose_spec
  have hle : ‖u - (convexNearestRetract hKne hKcl hKconv u : E)‖ ≤ ‖u - u‖ := by
    change ‖u - (exists_norm_eq_iInf_of_complete_convex hKne hKcl.isComplete hKconv u).choose‖ ≤ _
    rw [hspec.2]
    exact ciInf_le ⟨0, Set.forall_mem_range.2 fun _ ↦ norm_nonneg _⟩ (⟨u, hu⟩ : ↥K)
  rw [sub_self, norm_zero] at hle
  exact (sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm hle (norm_nonneg _)))).symm

/-- The nearest-point retraction `convexNearestRetract` is `1`-Lipschitz. -/
lemma lipschitzWith_convexNearestRetract {K : Set E} (hKne : K.Nonempty) (hKcl : IsClosed K)
    (hKconv : Convex ℝ K) :
    LipschitzWith 1 (convexNearestRetract hKne hKcl hKconv) :=
  lipschitzWith_convexNearestRaw hKne hKcl hKconv

end ConvexRetract

end AlgebraicGeometry
