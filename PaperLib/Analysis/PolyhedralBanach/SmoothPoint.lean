module

public import PaperLib.Analysis.NormedSpace.Polyhedral
public import PaperLib.Analysis.NormedSpace.Smoothness
public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import PaperLib.Analysis.PolyhedralBanach.UnitBall
public import TauCeti.Analysis.Normed.Module.DualitySet

import PaperLib.Analysis.PolyhedralBanach.ExtremeContraction
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Module.WeakDual
import TauCeti.Analysis.Convex.Exposed

/-!
# Pointwise Smoothness, Extreme Hahn--Banach Extensions, and Polyhedral Subspaces

Pointwise smooth points on the unit sphere, absolute norm-attainment sets of continuous linear
functionals, Singer's extreme Hahn--Banach extension theorem, Rockafellar's relative-interior
characterization for polytopes, finite-dimensional dual smoothness, and polyhedral subspace,
unit-sphere, facet, and smooth-point characterizations built on
`PaperLib.Analysis.NormedSpace.Smoothness`, `PaperLib.Analysis.PolyhedralBanach.Polytope`,
`PaperLib.Analysis.PolyhedralBanach.UnitBall`, and `TauCeti.Analysis.Normed.Module.DualitySet`.

## Main declarations

- `NormedSpace`: `smoothPoints` (`_def`, `mem_smoothPoints_iff`, `smoothPoints_subset_sphere`,
  `mem_smoothPoints_iff_existsUnique_dual`, `mem_smoothPoints_iff_exists_hasDerivAt`,
  `neg_mem_smoothPoints_iff`, `smoothPoints_neg`, `isSmoothNorm_iff_smoothPoints_eq_sphere`),
  `LinearIsometryEquiv.{mem_smoothPoints_iff,image_smoothPoints}`.
- `StrongDual`: `absNormAttainmentSet` (`_def`, `mem_absNormAttainmentSet_iff`,
  `_subset_sphere`, `_subset_closedBall`, `_eq_normExposedFace_of_norm_eq_one`, `_smul_of_pos`,
  `_nonempty`, `_subset_of_comp_subtypeL`),
  `mem_extremePoints_of_absNormAttainmentSet_eq_singleton`,
  `exists_extremePoints_extension`, `exists_extremePoints_extension_norm_eq`.
- `Convex`: `IsPolytope.mem_intrinsicInterior_iff_exists_pos_combo`,
  `IsPolytope.mem_intrinsicInterior_iff_exists_fin_pos_combo`.
- `NormedSpace`: `mem_smoothPoints_strongDual_iff_exists_absNormAttainmentSet_eq_singleton`,
  `mem_smoothPoints_strongDual_iff`, `dualitySet_subsingleton_strongDual_iff`,
  `IsPolyhedral.submodule`, `IsPolyhedral.mem_closedBall_iff_forall_extremePoints_dual`,
  `IsPolyhedral.mem_closedBall_iff_forall_extremePoints_dual_le`,
  `IsPolyhedral.mem_sphere_iff_sSup_extremePoints_dual`,
  `IsPolyhedral.mem_sphere_iff_sup'_extremePoints_dual`,
  `IsPolyhedral.isFacet_iff_existsUnique_absNormAttainmentSet`,
  `IsPolyhedral.mem_smoothPoints_iff_exists_isFacet_intrinsicInterior`, and concrete `Fin 2 → ℝ`
  smooth/non-smooth witnesses.

## References

* Saikat Roy, *Polyhedral norms and smooth Hahn-Banach extension*, arXiv:2606.03701 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open Metric Set
open scoped Pointwise

/-! ### Pointwise smooth points on the unit sphere -/

namespace NormedSpace

/-- The set of **smooth points** on the unit sphere of a real seminormed space `E`: unit vectors
admitting a unique normalized supporting functional in `TauCeti.dualitySet ℝ x`. -/
def smoothPoints (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E] : Set E :=
  {x ∈ Metric.sphere (0 : E) 1 | (TauCeti.dualitySet ℝ x).Subsingleton}

theorem smoothPoints_def (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    smoothPoints E = {x ∈ Metric.sphere (0 : E) 1 | (TauCeti.dualitySet ℝ x).Subsingleton} := by
  rfl

section SmoothPoints

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

@[simp, grind =]
theorem mem_smoothPoints_iff {x : E} :
    x ∈ smoothPoints E ↔ ‖x‖ = 1 ∧ (TauCeti.dualitySet ℝ x).Subsingleton := by
  simp [smoothPoints]

/-- Every smooth point lies on the unit sphere. -/
theorem smoothPoints_subset_sphere : smoothPoints E ⊆ Metric.sphere (0 : E) 1 :=
  fun _ hx ↦ hx.1

/-- A vector `x : E` is a smooth point on the unit sphere iff `‖x‖ = 1` and there is a unique unit
functional `f : StrongDual ℝ E` attaining `f x = 1`. -/
theorem mem_smoothPoints_iff_existsUnique_dual {x : E} :
    x ∈ smoothPoints E ↔ ‖x‖ = 1 ∧ ∃! f : StrongDual ℝ E, ‖f‖ = 1 ∧ f x = 1 := by
  rw [mem_smoothPoints_iff]
  refine and_congr_right fun hx ↦ ?_
  have hmem : ∀ f : StrongDual ℝ E, f ∈ TauCeti.dualitySet ℝ x ↔ ‖f‖ = 1 ∧ f x = 1 := fun f ↦ by
    rw [TauCeti.mem_dualitySet_iff, hx]; simp [and_comm]
  constructor
  · intro hsub
    obtain ⟨f, hf⟩ := TauCeti.dualitySet_nonempty ℝ x
    exact ⟨f, (hmem f).mp hf, fun g hg ↦ hsub ((hmem g).mpr hg) hf⟩
  · rintro ⟨f, -, huniq⟩ g₁ hg₁ g₂ hg₂
    exact (huniq g₁ ((hmem g₁).mp hg₁)).trans (huniq g₂ ((hmem g₂).mp hg₂)).symm

/-- Gâteaux differentiability characterization of smooth points on the unit sphere. -/
theorem mem_smoothPoints_iff_exists_hasDerivAt {x : E} :
    x ∈ smoothPoints E ↔
      ‖x‖ = 1 ∧ ∃ g : StrongDual ℝ E, ∀ y : E, HasDerivAt (fun t : ℝ ↦ ‖x + t • y‖) (g y) 0 := by
  rw [mem_smoothPoints_iff]
  exact and_congr_right fun hx ↦
    dualitySet_subsingleton_iff_exists_hasDerivAt (by rw [hx]; exact zero_lt_one)

theorem neg_mem_smoothPoints_iff {x : E} : -x ∈ smoothPoints E ↔ x ∈ smoothPoints E := by
  simp only [mem_smoothPoints_iff, norm_neg, TauCeti.dualitySet_neg]
  exact and_congr_right fun _ ↦
    ⟨fun h f₁ hf₁ f₂ hf₂ ↦ neg_inj.mp (h (Set.neg_mem_neg.mpr hf₁) (Set.neg_mem_neg.mpr hf₂)),
     fun h f₁ hf₁ f₂ hf₂ ↦ neg_inj.mp (h (Set.mem_neg.mp hf₁) (Set.mem_neg.mp hf₂))⟩

/-- The set of smooth points on the unit sphere is symmetric under negation. -/
theorem smoothPoints_neg : -smoothPoints E = smoothPoints E := by
  ext x; exact neg_mem_smoothPoints_iff

end SmoothPoints

/-- A real normed space has a smooth norm iff every point of its unit sphere is a smooth point. -/
theorem isSmoothNorm_iff_smoothPoints_eq_sphere {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] :
    IsSmoothNorm E ↔ smoothPoints E = Metric.sphere (0 : E) 1 := by
  rw [isSmoothNorm_iff]
  refine ⟨fun h ↦ by ext x; simp [h x], fun h x ↦ ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · rw [TauCeti.dualitySet_zero]; exact Set.subsingleton_singleton
  · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hu : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : E) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
        inv_mul_cancel₀ hpos.ne']
    rw [← h, mem_smoothPoints_iff, TauCeti.dualitySet_smul] at hu
    intro f₁ hf₁ f₂ hf₂
    exact smul_right_injective (StrongDual ℝ E) (by simpa using inv_ne_zero hpos.ne')
      (hu.2 (Set.smul_mem_smul_set hf₁) (Set.smul_mem_smul_set hf₂))

end NormedSpace

namespace LinearIsometryEquiv

section SmoothPoints

variable {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup F] [NormedSpace ℝ F]

/-- Real linear isometric equivalences preserve and reflect smooth points on the unit sphere. -/
theorem mem_smoothPoints_iff (e : E ≃ₗᵢ[ℝ] F) {x : E} :
    e x ∈ NormedSpace.smoothPoints F ↔ x ∈ NormedSpace.smoothPoints E := by
  rw [NormedSpace.mem_smoothPoints_iff, NormedSpace.mem_smoothPoints_iff, e.norm_map]
  refine and_congr_right fun _ ↦ ?_
  let eL : E →L[ℝ] F := e.toContinuousLinearEquiv.toContinuousLinearMap
  let eL' : F →L[ℝ] E := e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hopNorm : ∀ g : StrongDual ℝ F, ‖g.comp eL‖ = ‖g‖ := fun g ↦
    le_antisymm
      (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg g) fun y ↦ by
        simpa [eL, e.norm_map] using g.le_opNorm (e y))
      (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ by
        simpa [eL, e.symm.norm_map] using (g.comp eL).le_opNorm (e.symm y))
  have hcomp : ∀ f : StrongDual ℝ F,
      f ∈ TauCeti.dualitySet ℝ (e x) ↔ f.comp eL ∈ TauCeti.dualitySet ℝ x := fun f ↦ by
    rw [TauCeti.mem_dualitySet_iff, TauCeti.mem_dualitySet_iff, e.norm_map, hopNorm f]
    rfl
  constructor
  · intro h f₁ hf₁ f₂ hf₂
    have h1 : f₁.comp eL' ∈ TauCeti.dualitySet ℝ (e x) := by
      rw [hcomp]
      have : (f₁.comp eL').comp eL = f₁ := by ext y; simp [eL, eL']
      rwa [this]
    have h2 : f₂.comp eL' ∈ TauCeti.dualitySet ℝ (e x) := by
      rw [hcomp]
      have : (f₂.comp eL').comp eL = f₂ := by ext y; simp [eL, eL']
      rwa [this]
    have heq := h h1 h2
    ext y; simpa [eL'] using congrArg (fun l : StrongDual ℝ F ↦ l (e y)) heq
  · intro h g₁ hg₁ g₂ hg₂
    have heq := h ((hcomp g₁).mp hg₁) ((hcomp g₂).mp hg₂)
    ext y; simpa [eL] using congrArg (fun l : StrongDual ℝ E ↦ l (e.symm y)) heq

/-- Real linear isometric equivalences map `smoothPoints E` onto `smoothPoints F`. -/
theorem image_smoothPoints (e : E ≃ₗᵢ[ℝ] F) :
    e '' NormedSpace.smoothPoints E = NormedSpace.smoothPoints F := by
  ext y
  exact ⟨by rintro ⟨x, hx, rfl⟩; exact (e.mem_smoothPoints_iff).mpr hx,
    fun hy ↦ ⟨e.symm y, (e.mem_smoothPoints_iff).mp (by simpa using hy), e.apply_symm_apply y⟩⟩

end SmoothPoints

end LinearIsometryEquiv

/-! ### Absolute norm-attainment sets and Singer's extreme extension theorem -/

namespace StrongDual

section AbsNormAttainment

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- The **absolute (signed) norm-attainment set** of a real continuous linear functional
`f : StrongDual ℝ X`: unit vectors `x` at which `f x = ‖f‖`. -/
def absNormAttainmentSet (f : StrongDual ℝ X) : Set X :=
  {x ∈ Metric.sphere (0 : X) 1 | f x = ‖f‖}

theorem absNormAttainmentSet_def (f : StrongDual ℝ X) :
    f.absNormAttainmentSet = {x ∈ Metric.sphere (0 : X) 1 | f x = ‖f‖} := by rfl

@[simp, grind =]
theorem mem_absNormAttainmentSet_iff {f : StrongDual ℝ X} {x : X} :
    x ∈ f.absNormAttainmentSet ↔ ‖x‖ = 1 ∧ f x = ‖f‖ := by
  simp [absNormAttainmentSet]

/-- Every element of `f.absNormAttainmentSet` lies on the unit sphere. -/
theorem absNormAttainmentSet_subset_sphere (f : StrongDual ℝ X) :
    f.absNormAttainmentSet ⊆ Metric.sphere (0 : X) 1 :=
  fun _ hx ↦ hx.1

/-- Every element of `f.absNormAttainmentSet` lies in the closed unit ball. -/
theorem absNormAttainmentSet_subset_closedBall (f : StrongDual ℝ X) :
    f.absNormAttainmentSet ⊆ Metric.closedBall (0 : X) 1 :=
  (absNormAttainmentSet_subset_sphere f).trans Metric.sphere_subset_closedBall

/-- For a unit functional `f`, its absolute norm-attainment set coincides with its norm-exposed
face `f.normExposedFace`. -/
theorem absNormAttainmentSet_eq_normExposedFace_of_norm_eq_one {f : StrongDual ℝ X}
    (hf : ‖f‖ = 1) : f.absNormAttainmentSet = f.normExposedFace := by
  ext x
  rw [mem_absNormAttainmentSet_iff, mem_normExposedFace_iff, hf]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.le, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨?_, h2⟩⟩
  exact mem_sphere_zero_iff_norm.mp
    (normExposedFace_subset_sphere hf (mem_normExposedFace_iff.mpr ⟨h1, h2⟩))

/-- Positive scalar rescaling preserves the absolute norm-attainment set of a functional. -/
theorem absNormAttainmentSet_smul_of_pos (f : StrongDual ℝ X) {c : ℝ} (hc : 0 < c) :
    (c • f).absNormAttainmentSet = f.absNormAttainmentSet := by
  ext x
  simp only [mem_absNormAttainmentSet_iff, smul_apply, smul_eq_mul,
    norm_smul, Real.norm_of_nonneg hc.le, mul_eq_mul_left_iff, hc.ne', or_false]

/-- If `g` extends `f` from a subspace `Y` to `X` with `‖g‖ = ‖f‖`, then `f.absNormAttainmentSet`
maps into `g.absNormAttainmentSet` under inclusion. -/
theorem absNormAttainmentSet_subset_of_comp_subtypeL {Y : Submodule ℝ X} {g : StrongDual ℝ X}
    {f : StrongDual ℝ Y} (hcomp : g.comp Y.subtypeL = f) (hnorm : ‖g‖ = ‖f‖) :
    Subtype.val '' f.absNormAttainmentSet ⊆ g.absNormAttainmentSet := by
  rintro _ ⟨y, hy, rfl⟩
  rw [mem_absNormAttainmentSet_iff] at hy ⊢
  refine ⟨by simpa using hy.1, ?_⟩
  have hgy : g y = f y := by
    simpa [ContinuousLinearMap.comp_apply] using congrArg (fun l : StrongDual ℝ Y ↦ l y) hcomp
  rw [hgy, hy.2, hnorm]

/-- If a nonzero functional `f : StrongDual ℝ X` attains its norm at a unique point `x₀` of the
unit sphere, then `x₀` is an extreme point of the closed unit ball. -/
theorem mem_extremePoints_of_absNormAttainmentSet_eq_singleton {f : StrongDual ℝ X}
    (hf : f ≠ 0) {x₀ : X} (huniq : f.absNormAttainmentSet = {x₀}) :
    x₀ ∈ (Metric.closedBall (0 : X) 1).extremePoints ℝ := by
  obtain ⟨hx₀_norm, hx₀_val⟩ := mem_absNormAttainmentSet_iff.mp (huniq ▸ Set.mem_singleton x₀)
  have hfn_pos : 0 < ‖f‖ := lt_of_le_of_ne (norm_nonneg f) fun h0 ↦
    hf (ContinuousLinearMap.ext fun y ↦ norm_le_zero_iff.mp (by simpa [← h0] using f.le_opNorm y))
  refine mem_extremePoints_iff_left.mpr ⟨mem_closedBall_zero_iff.mpr hx₀_norm.le,
    fun y hy z hz ⟨a, b, ha, hb, hab, hcomb⟩ ↦ ?_⟩
  have hfy_le : f y ≤ ‖f‖ := (Real.le_norm_self _).trans <| (f.le_opNorm y).trans <|
    mul_le_of_le_one_right (norm_nonneg f) (mem_closedBall_zero_iff.mp hy)
  have hfz_le : f z ≤ ‖f‖ := (Real.le_norm_self _).trans <| (f.le_opNorm z).trans <|
    mul_le_of_le_one_right (norm_nonneg f) (mem_closedBall_zero_iff.mp hz)
  have hf_combo : a * f y + b * f z = ‖f‖ := by
    simpa [map_add, map_smul, smul_eq_mul, hx₀_val] using congrArg f hcomb
  have hfy : f y = ‖f‖ := by
    have h1 : 0 ≤ a * (‖f‖ - f y) := mul_nonneg ha.le (sub_nonneg.mpr hfy_le)
    have h2 : 0 ≤ b * (‖f‖ - f z) := mul_nonneg hb.le (sub_nonneg.mpr hfz_le)
    have hsum0 : a * (‖f‖ - f y) + b * (‖f‖ - f z) = 0 := by nlinarith
    have : ‖f‖ - f y = 0 := (mul_eq_zero.mp (by linarith)).resolve_left ha.ne'
    linarith
  have hy_norm : ‖y‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp hy) <| by
    have hop := f.le_opNorm y
    rw [hfy, Real.norm_of_nonneg hfn_pos.le] at hop
    exact le_of_mul_le_mul_left (by simpa using hop) hfn_pos
  exact Set.mem_singleton_iff.mp (huniq ▸ mem_absNormAttainmentSet_iff.mpr ⟨hy_norm, hfy⟩)

end AbsNormAttainment

/-- On a proper nontrivial real normed space, every continuous linear functional attains its norm
with positive sign at some point of the unit sphere. -/
theorem absNormAttainmentSet_nonempty {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [ProperSpace X] [Nontrivial X] (f : StrongDual ℝ X) :
    f.absNormAttainmentSet.Nonempty := by
  obtain ⟨x, hx⟩ := f.normAttainmentSet_nonempty
  obtain ⟨hx_norm, hfx_abs⟩ := (ContinuousLinearMap.mem_normAttainmentSet_iff f).mp hx
  rw [Real.norm_eq_abs, abs_eq (norm_nonneg f)] at hfx_abs
  rcases hfx_abs with hpos | hneg
  · exact ⟨x, mem_absNormAttainmentSet_iff.mpr ⟨hx_norm, hpos⟩⟩
  · exact ⟨-x, mem_absNormAttainmentSet_iff.mpr ⟨by simp [hx_norm], by simp [map_neg, hneg]⟩⟩

/-! ### Singer's extreme Hahn--Banach extension theorem -/

section Singer

variable {𝕜 Z : Type*} [RCLike 𝕜] [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]

/-- **Singer's theorem (1956, 1965)**: every real extreme point `f` of the dual closed unit ball of
a subspace `Y ≤ Z` admits an extension `g : StrongDual 𝕜 Z` that is a real extreme point of the
dual closed unit ball of `Z`. -/
theorem exists_extremePoints_extension (Y : Submodule 𝕜 Z) {f : StrongDual 𝕜 Y}
    (hf : f ∈ (Metric.closedBall (0 : StrongDual 𝕜 Y) 1).extremePoints ℝ) :
    ∃ g ∈ (Metric.closedBall (0 : StrongDual 𝕜 Z) 1).extremePoints ℝ,
      g.comp Y.subtypeL = f := by
  have : LocallyConvexSpace ℝ (WeakDual 𝕜 Z) :=
    (WeakDual.withSeminorms (𝕜 := 𝕜) (E := Z)).toLocallyConvexSpace
  let B : Set (WeakDual 𝕜 Z) := WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual 𝕜 Z) 1
  let K : Set (WeakDual 𝕜 Z) :=
    {g : WeakDual 𝕜 Z | g ∈ B ∧ (WeakDual.toStrongDual g).comp Y.subtypeL = f}
  have hK_closed : IsClosed {g : WeakDual 𝕜 Z | (WeakDual.toStrongDual g).comp Y.subtypeL = f} := by
    have heq : {g : WeakDual 𝕜 Z | (WeakDual.toStrongDual g).comp Y.subtypeL = f} =
        ⋂ y : Y, {g : WeakDual 𝕜 Z | g (y : Z) = f y} := by
      ext g; simp only [mem_ofPred_eq, mem_iInter]
      refine ⟨fun h y ↦ ?_, fun h ↦ ContinuousLinearMap.ext fun y ↦ ?_⟩
      · have hy := congrArg (fun l : StrongDual 𝕜 Y ↦ l y) h
        simpa [ContinuousLinearMap.comp_apply] using hy
      · simpa [ContinuousLinearMap.comp_apply] using h y
    rw [heq]
    exact isClosed_iInter fun y ↦
      isClosed_eq (WeakDual.continuous_eval continuous_id (y : Z)) continuous_const
  have hK_cpt : IsCompact K :=
    (WeakDual.isCompact_closedBall (0 : StrongDual 𝕜 Z) 1).inter_right hK_closed
  have hK_ne : K.Nonempty := by
    obtain ⟨g, hgy, hgn⟩ := exists_extension_norm_eq Y f
    refine ⟨StrongDual.toWeakDual g, ?_, ContinuousLinearMap.ext fun y ↦ hgy y⟩
    change g ∈ Metric.closedBall (0 : StrongDual 𝕜 Z) 1
    rw [mem_closedBall_zero_iff, hgn]
    exact mem_closedBall_zero_iff.mp (extremePoints_subset hf)
  have hres_ball : ∀ g ∈ B,
      (WeakDual.toStrongDual g).comp Y.subtypeL ∈ Metric.closedBall (0 : StrongDual 𝕜 Y) 1 := by
    intro g hg
    rw [mem_closedBall_zero_iff]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ ?_
    have hle : ‖WeakDual.toStrongDual g‖ ≤ 1 := mem_closedBall_zero_iff.mp hg
    simpa using ((WeakDual.toStrongDual g).le_opNorm (y : Z)).trans
      (mul_le_mul_of_nonneg_right hle (norm_nonneg (y : Z)))
  have hK_ext : IsExtreme ℝ B K := by
    refine ⟨fun _ hg ↦ hg.1, fun g₁ hg₁ g₂ hg₂ g hg ⟨a, b, ha, hb, hab, hcomb⟩ ↦ ?_⟩
    have hf_open : f ∈ openSegment ℝ ((WeakDual.toStrongDual g₁).comp Y.subtypeL)
        ((WeakDual.toStrongDual g₂).comp Y.subtypeL) := by
      refine ⟨a, b, ha, hb, hab, ?_⟩
      rw [← hg.2]; ext y
      have hval := congrArg (fun l : WeakDual 𝕜 Z ↦ l (y : Z)) hcomb
      change (a • WeakDual.toStrongDual g₁ + b • WeakDual.toStrongDual g₂) (y : Z) = g (y : Z)
      exact hval
    exact ⟨hg₁, (mem_extremePoints_iff_left.mp hf).2 _ (hres_ball g₁ hg₁) _
      (hres_ball g₂ hg₂) hf_open⟩
  obtain ⟨g₀, hg₀_extK⟩ := hK_cpt.extremePoints_nonempty hK_ne
  have hg₀_extB : g₀ ∈ B.extremePoints ℝ := hK_ext.extremePoints_subset_extremePoints hg₀_extK
  let e : WeakDual 𝕜 Z ≃ₗ[ℝ] StrongDual 𝕜 Z :=
    (WeakDual.toStrongDual (𝕜 := 𝕜) (E := Z)).restrictScalars ℝ
  have heB : e '' B = Metric.closedBall (0 : StrongDual 𝕜 Z) 1 := by
    ext l; exact ⟨by rintro ⟨w, hw, rfl⟩; exact hw, fun hl ↦ ⟨StrongDual.toWeakDual l, hl, rfl⟩⟩
  have hg₀_extS : WeakDual.toStrongDual g₀ ∈
      (Metric.closedBall (0 : StrongDual 𝕜 Z) 1).extremePoints ℝ := by
    have himg := image_extremePoints e B; rw [heB] at himg; exact himg ▸ ⟨g₀, hg₀_extB, rfl⟩
  exact ⟨WeakDual.toStrongDual g₀, hg₀_extS, (extremePoints_subset hg₀_extK).2⟩

/-- Norm-preserving form of Singer's theorem for a nontrivial subspace `Y ≤ Z`. -/
theorem exists_extremePoints_extension_norm_eq (Y : Submodule 𝕜 Z) [Nontrivial Y]
    {f : StrongDual 𝕜 Y}
    (hf : f ∈ (Metric.closedBall (0 : StrongDual 𝕜 Y) 1).extremePoints ℝ) :
    ∃ g ∈ (Metric.closedBall (0 : StrongDual 𝕜 Z) 1).extremePoints ℝ,
      g.comp Y.subtypeL = f ∧ ‖g‖ = ‖f‖ := by
  obtain ⟨g, hg_ext, hg_comp⟩ := exists_extremePoints_extension Y hf
  have hfn : ‖f‖ = 1 := mem_sphere_zero_iff_norm.mp (extremePoints_closedBall_subset_sphere hf)
  have hgn : ‖g‖ = 1 := by
    have : Nontrivial Z := by
      obtain ⟨y, hy⟩ := exists_ne (0 : Y)
      exact ⟨⟨(y : Z), 0, fun h ↦ hy (Subtype.ext h)⟩⟩
    exact mem_sphere_zero_iff_norm.mp (extremePoints_closedBall_subset_sphere hg_ext)
  exact ⟨g, hg_ext, hg_comp, hgn.trans hfn.symm⟩

end Singer

end StrongDual

/-! ### Rockafellar's relative-interior characterization for polytopes -/

namespace Convex

section PolytopeRelint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Rockafellar's relative-interior characterization for polytopes**: a point `x` lies in the
intrinsic interior of a polytope `P` iff `x` is a strictly positive convex combination of all
extreme points of `P`. -/
theorem IsPolytope.mem_intrinsicInterior_iff_exists_pos_combo {P : Set E} (hP : IsPolytope P)
    {x : E} :
    x ∈ intrinsicInterior ℝ P ↔
      ∃ w : E → ℝ,
        (∀ v ∈ hP.extremePoints_finite.toFinset, 0 < w v) ∧
        (∑ v ∈ hP.extremePoints_finite.toFinset, w v = 1) ∧
        ∑ v ∈ hP.extremePoints_finite.toFinset, w v • v = x := by
  classical
  set S : Finset E := hP.extremePoints_finite.toFinset
  have hPeq : P = convexHull ℝ (S : Set E) := by
    rw [Set.Finite.coe_toFinset]; exact hP.convexHull_extremePoints
  constructor
  · intro hxint
    have hSne : S.Nonempty := by
      by_contra hSe; rw [Finset.not_nonempty_iff_eq_empty] at hSe
      have hxP : x ∈ P := intrinsicInterior_subset hxint
      rw [hPeq, hSe, Finset.coe_empty, convexHull_empty] at hxP; exact hxP
    have hcard_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hSne.card_pos
    let c : E := ∑ v ∈ S, (S.card : ℝ)⁻¹ • v
    have hcP : c ∈ P := hPeq ▸ (convex_convexHull ℝ (S : Set E)).sum_mem
      (fun _ _ ↦ inv_nonneg.mpr hcard_pos.le)
      (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne'])
      (fun v hv ↦ subset_convexHull ℝ (S : Set E) hv)
    have hv_dir : x - c ∈ (affineSpan ℝ P).direction := by
      rw [direction_affineSpan]; exact vsub_mem_vectorSpan ℝ (intrinsicInterior_subset hxint) hcP
    obtain ⟨ε, hε_mem, hε_pos⟩ :=
      (((TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hxint hv_dir).filter_mono
        nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    replace hε_pos : 0 < ε := mem_Ioi.mp hε_pos
    let y : E := x + ε • (x - c)
    obtain ⟨u, hu_nn, hu_sum, hu_eq⟩ := Finset.mem_convexHull'.mp (hPeq ▸ hε_mem : y ∈ _)
    let t : ℝ := ε / (1 + ε)
    have ht_pos : 0 < t := div_pos hε_pos (by linarith)
    have h1t_pos : 0 < 1 - t := by
      rw [show 1 - t = 1 / (1 + ε) by dsimp [t]; field_simp; ring]; positivity
    refine ⟨fun v ↦ t * (S.card : ℝ)⁻¹ + (1 - t) * u v,
      fun v hv ↦ add_pos_of_pos_of_nonneg (mul_pos ht_pos (inv_pos.mpr hcard_pos))
        (mul_nonneg h1t_pos.le (hu_nn v hv)), ?_, ?_⟩
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const,
        nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne', hu_sum]; ring
    · have hsum_eq :
          ∑ v ∈ S, (t * (S.card : ℝ)⁻¹ + (1 - t) * u v) • v = t • c + (1 - t) • y := by
        simp_rw [add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum]; rw [hu_eq]
      rw [hsum_eq]; dsimp [y, t]; match_scalars <;> (field_simp; ring)
  · rintro ⟨w, hw_pos, hw_sum, hw_eq⟩
    have hxP : x ∈ P := hPeq ▸ hw_eq ▸ (convex_convexHull ℝ (S : Set E)).sum_mem
      (fun v hv ↦ (hw_pos v hv).le) hw_sum (fun v hv ↦ subset_convexHull ℝ (S : Set E) hv)
    set M := minimalFace P x
    have hMface : IsFace P M := isFace_minimalFace hP hxP
    obtain ⟨l, hl⟩ := hMface (minimalFace_nonempty P x)
    have hS_sub : (S : Set E) ⊆ M := fun v hvS ↦ by
      have hvP : v ∈ P := extremePoints_subset (hP.extremePoints_finite.mem_toFinset.mp hvS)
      have hxM : x ∈ M := mem_minimalFace P x
      rw [hl] at hxM ⊢
      refine ⟨hvP, fun y hyP ↦ ?_⟩
      have hle : ∀ u ∈ S, l u ≤ l x := fun u hu ↦
        hxM.2 u (extremePoints_subset (hP.extremePoints_finite.mem_toFinset.mp hu))
      have hsum_eq : ∑ u ∈ S, w u * (l x - l u) = 0 := by
        have hlin : ∑ u ∈ S, w u * l u = l x := by
          rw [← hw_eq, map_sum]; exact Finset.sum_congr rfl fun u _ ↦ by rw [map_smul, smul_eq_mul]
        calc ∑ u ∈ S, w u * (l x - l u)
            = (∑ u ∈ S, w u) * l x - ∑ u ∈ S, w u * l u := by
                simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
          _ = 0 := by rw [hw_sum, one_mul, hlin, sub_self]
      have hterm0 : w v * (l x - l v) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun u hu ↦
          mul_nonneg (hw_pos u hu).le (sub_nonneg.mpr (hle u hu))).mp hsum_eq v hvS
      have hlv : l v = l x := by
        linarith [(mul_eq_zero.mp hterm0).resolve_left (hw_pos v hvS).ne']
      rw [hlv]; exact hxM.2 y hyP
    have hPM : P = M :=
      Subset.antisymm (hPeq ▸ convexHull_min hS_sub (hMface.convex hP.convex)) hMface.subset
    rw [hPM]; exact mem_intrinsicInterior_minimalFace hP hxP

/-- `Fin n`-indexed version of Rockafellar's relative-interior characterization when the extreme
points of a polytope `P` are enumerated without repetition by `v : Fin n → E`. -/
theorem IsPolytope.mem_intrinsicInterior_iff_exists_fin_pos_combo {P : Set E} (hP : IsPolytope P)
    {n : ℕ} {v : Fin n → E} (hv_inj : Function.Injective v)
    (hv_range : P.extremePoints ℝ = Set.range v) {x : E} :
    x ∈ intrinsicInterior ℝ P ↔
      ∃ w : Fin n → ℝ, (∀ i, 0 < w i) ∧ (∑ i, w i = 1) ∧ ∑ i, w i • v i = x := by
  classical
  rw [hP.mem_intrinsicInterior_iff_exists_pos_combo]
  have hS : hP.extremePoints_finite.toFinset = Finset.univ.image v := by
    ext y; simp [hv_range]
  rw [hS]
  constructor
  · rintro ⟨w, hw_pos, hw_sum, hw_eq⟩
    refine ⟨fun i ↦ w (v i), fun i ↦ hw_pos (v i) (Finset.mem_image_of_mem v (Finset.mem_univ i)),
      ?_, ?_⟩
    · rwa [Finset.sum_image (fun i _ j _ h ↦ hv_inj h)] at hw_sum
    · rwa [Finset.sum_image (fun i _ j _ h ↦ hv_inj h)] at hw_eq
  · rintro ⟨w, hw_pos, hw_sum, hw_eq⟩
    let w' : E → ℝ := fun y ↦ if h : ∃ i, v i = y then w h.choose else 0
    have hw'_apply : ∀ i : Fin n, w' (v i) = w i := fun i ↦ by
      have hex : ∃ j, v j = v i := ⟨i, rfl⟩
      simp only [w', hex, ↓reduceDIte]; rw [hv_inj hex.choose_spec]
    refine ⟨w', fun y hy ↦ ?_, ?_, ?_⟩
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy; rw [hw'_apply]; exact hw_pos i
    · rw [Finset.sum_image (fun i _ j _ h ↦ hv_inj h)]; simpa [hw'_apply] using hw_sum
    · rw [Finset.sum_image (fun i _ j _ h ↦ hv_inj h)]; simpa [hw'_apply] using hw_eq

end PolytopeRelint

end Convex

/-! ### Finite-dimensional dual smoothness and polyhedral subspace / smooth-point geometry -/

namespace NormedSpace

section HelpersFD

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

private noncomputable def strongDualEquivDual : StrongDual ℝ Z ≃ₗ[ℝ] Module.Dual ℝ Z :=
  { toFun := ContinuousLinearMap.toLinearMap, invFun := LinearMap.toContinuousLinearMap,
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
    left_inv := fun _ ↦ ContinuousLinearMap.ext fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

private lemma finrank_strongDual :
    Module.finrank ℝ (StrongDual ℝ Z) = Module.finrank ℝ Z := by
  rw [(strongDualEquivDual (Z := Z)).finrank_eq, Subspace.dual_finrank_eq]

private lemma finiteDim_strongDual : FiniteDimensional ℝ (StrongDual ℝ Z) :=
  (strongDualEquivDual (Z := Z)).symm.finiteDimensional

private noncomputable def doubleDualEquiv : Z ≃ₗᵢ[ℝ] StrongDual ℝ (StrongDual ℝ Z) :=
  let inc : Z →ₗᵢ[ℝ] StrongDual ℝ (StrongDual ℝ Z) := NormedSpace.inclusionInDoubleDualLi ℝ
  have : FiniteDimensional ℝ (StrongDual ℝ Z) := finiteDim_strongDual
  have : FiniteDimensional ℝ (StrongDual ℝ (StrongDual ℝ Z)) := finiteDim_strongDual
  { LinearEquiv.ofBijective inc.toLinearMap
      ⟨inc.injective, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (by rw [finrank_strongDual, finrank_strongDual])).mp inc.injective⟩ with
    norm_map' := inc.norm_map }

private lemma doubleDualEquiv_apply (z : Z) (f : StrongDual ℝ Z) :
    doubleDualEquiv z f = f z := rfl

private lemma nontrivial_strongDual [Nontrivial Z] : Nontrivial (StrongDual ℝ Z) :=
  Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_strongDual]; exact Module.finrank_pos)

private lemma convex_abs_apply_le (x : Z) (M : ℝ) :
    Convex ℝ {l : StrongDual ℝ Z | |l x| ≤ M} := by
  rw [show {l : StrongDual ℝ Z | |l x| ≤ M} =
      {l : StrongDual ℝ Z | l x ≤ M} ∩ {l : StrongDual ℝ Z | (-l) x ≤ M} by
    ext l
    simp only [mem_ofPred_eq, mem_inter_iff, neg_apply, abs_le]
    exact ⟨fun ⟨_, h2⟩ ↦ ⟨h2, by linarith⟩, fun ⟨h1, _⟩ ↦ ⟨by linarith, h1⟩⟩]
  exact ((convex_Iic M).linear_preimage (doubleDualEquiv x).toLinearMap).inter
    ((convex_Iic M).linear_preimage (-(doubleDualEquiv x).toLinearMap))

end HelpersFD

section DualSmoothness

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

/-- A unit functional `f` on a finite-dimensional real normed space `Z` is a smooth point of the
dual unit sphere iff `f` attains its norm at a unique point of the unit sphere of `Z`. -/
theorem mem_smoothPoints_strongDual_iff_exists_absNormAttainmentSet_eq_singleton
    {f : StrongDual ℝ Z} (hf : ‖f‖ = 1) :
    f ∈ smoothPoints (StrongDual ℝ Z) ↔
      ∃ z₀ ∈ Metric.sphere (0 : Z) 1, f.absNormAttainmentSet = {z₀} := by
  have : Nontrivial Z := by
    by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub
    have hf0 : f = 0 := Subsingleton.elim _ _; simp [hf0] at hf
  let e := doubleDualEquiv (Z := Z)
  have hmem_iff : ∀ z : Z, e z ∈ TauCeti.dualitySet ℝ f ↔ z ∈ f.absNormAttainmentSet := fun z ↦ by
    rw [TauCeti.mem_dualitySet_iff, StrongDual.mem_absNormAttainmentSet_iff, doubleDualEquiv_apply,
      e.norm_map, hf]; simp [and_comm]
  rw [mem_smoothPoints_iff, and_iff_right hf]
  constructor
  · intro hsub
    obtain ⟨z₀, hz₀⟩ := f.absNormAttainmentSet_nonempty
    refine ⟨z₀, f.absNormAttainmentSet_subset_sphere hz₀, ?_⟩
    ext z; simp only [mem_singleton_iff]
    exact ⟨fun hz ↦ e.injective (hsub ((hmem_iff z).mpr hz) ((hmem_iff z₀).mpr hz₀)),
      fun h ↦ h ▸ hz₀⟩
  · rintro ⟨z₀, -, huniq⟩ Φ₁ hΦ₁ Φ₂ hΦ₂
    have h1 : e.symm Φ₁ ∈ f.absNormAttainmentSet := by
      rw [← hmem_iff, e.apply_symm_apply]; exact hΦ₁
    have h2 : e.symm Φ₂ ∈ f.absNormAttainmentSet := by
      rw [← hmem_iff, e.apply_symm_apply]; exact hΦ₂
    rw [huniq] at h1 h2
    exact e.symm.injective ((Set.mem_singleton_iff.mp h1).trans (Set.mem_singleton_iff.mp h2).symm)

/-- Smooth points of the strong dual of a finite-dimensional real normed space are precisely the
unit functionals attaining their norm at a unique point of the primal unit sphere. -/
theorem mem_smoothPoints_strongDual_iff {f : StrongDual ℝ Z} :
    f ∈ smoothPoints (StrongDual ℝ Z) ↔
      ‖f‖ = 1 ∧ ∃ z₀ ∈ Metric.sphere (0 : Z) 1, f.absNormAttainmentSet = {z₀} :=
  ⟨fun hf ↦ let hfn := (mem_smoothPoints_iff.mp hf).1
      ⟨hfn, (mem_smoothPoints_strongDual_iff_exists_absNormAttainmentSet_eq_singleton hfn).mp hf⟩,
   fun ⟨hfn, hex⟩ ↦
      (mem_smoothPoints_strongDual_iff_exists_absNormAttainmentSet_eq_singleton hfn).mpr hex⟩

/-- For any nonzero functional `f` on a finite-dimensional real normed space `Z`, its duality set
is a subsingleton iff `f` attains its norm at a unique point of the unit sphere of `Z`. -/
theorem dualitySet_subsingleton_strongDual_iff {f : StrongDual ℝ Z} (hf : f ≠ 0) :
    (TauCeti.dualitySet ℝ f).Subsingleton ↔
      ∃ z₀ ∈ Metric.sphere (0 : Z) 1, f.absNormAttainmentSet = {z₀} := by
  have hfn_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf
  let u : StrongDual ℝ Z := ‖f‖⁻¹ • f
  have hun : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hfn_pos.le), inv_mul_cancel₀ hfn_pos.ne']
  have hatt : u.absNormAttainmentSet = f.absNormAttainmentSet :=
    StrongDual.absNormAttainmentSet_smul_of_pos f (inv_pos.mpr hfn_pos)
  have hsub_iff :
      (TauCeti.dualitySet ℝ f).Subsingleton ↔ (TauCeti.dualitySet ℝ u).Subsingleton := by
    rw [show u = ‖f‖⁻¹ • f from rfl, TauCeti.dualitySet_smul]
    refine ⟨fun h a ha b hb ↦ ?_, fun h a ha b hb ↦ ?_⟩
    · rcases ha with ⟨a', ha', rfl⟩; rcases hb with ⟨b', hb', rfl⟩; rw [h ha' hb']
    · exact smul_right_injective (StrongDual ℝ (StrongDual ℝ Z))
        (by simpa using inv_ne_zero hfn_pos.ne')
        (h (Set.smul_mem_smul_set ha) (Set.smul_mem_smul_set hb))
  rw [hsub_iff, ← hatt,
    ← mem_smoothPoints_strongDual_iff_exists_absNormAttainmentSet_eq_singleton hun,
    mem_smoothPoints_iff, and_iff_right hun]

end DualSmoothness

section PolyhedralGeometry

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma unique_dual_mem_extremePoints {x : X} {f : StrongDual ℝ X}
    (hx_norm : ‖x‖ = 1) (hfn : ‖f‖ = 1) (hfx : f x = 1)
    (hf_uniq : ∀ g : StrongDual ℝ X, ‖g‖ = 1 ∧ g x = 1 → g = f) :
    f ∈ (Metric.closedBall (0 : StrongDual ℝ X) 1).extremePoints ℝ := by
  refine mem_extremePoints_iff_left.mpr ⟨mem_closedBall_zero_iff.mpr hfn.le,
    fun g₁ hg₁ g₂ hg₂ ⟨a, b, ha, hb, hab, hcomb⟩ ↦ ?_⟩
  have h1_le : g₁ x ≤ 1 := (Real.le_norm_self _).trans <| (g₁.le_opNorm x).trans <| by
    rw [hx_norm, mul_one]; exact mem_closedBall_zero_iff.mp hg₁
  have h2_le : g₂ x ≤ 1 := (Real.le_norm_self _).trans <| (g₂.le_opNorm x).trans <| by
    rw [hx_norm, mul_one]; exact mem_closedBall_zero_iff.mp hg₂
  have hsum : a * g₁ x + b * g₂ x = 1 := by
    simpa [hfx] using congrArg (fun l : StrongDual ℝ X ↦ l x) hcomb
  have h1_eq : g₁ x = 1 := by
    have ha1 : 0 ≤ a * (1 - g₁ x) := mul_nonneg ha.le (sub_nonneg.mpr h1_le)
    have hb1 : 0 ≤ b * (1 - g₂ x) := mul_nonneg hb.le (sub_nonneg.mpr h2_le)
    have h0 : a * (1 - g₁ x) + b * (1 - g₂ x) = 0 := by nlinarith
    have : 1 - g₁ x = 0 := (mul_eq_zero.mp (by linarith)).resolve_left ha.ne'
    linarith
  have h1_norm : ‖g₁‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp hg₁) <| by
    have := g₁.le_opNorm x; rw [h1_eq, hx_norm, mul_one, Real.norm_eq_abs, abs_one] at this
    exact this
  exact hf_uniq g₁ ⟨h1_norm, h1_eq⟩

variable [FiniteDimensional ℝ X]

/-- Every subspace of a finite-dimensional polyhedral real Banach space is polyhedral. -/
theorem IsPolyhedral.submodule (hX : IsPolyhedral X) (Y : Submodule ℝ X) : IsPolyhedral Y := by
  have hfin : ((Metric.closedBall (0 : StrongDual ℝ X) 1).extremePoints ℝ).Finite :=
    isPolyhedral_iff.mp hX.dual
  let res : StrongDual ℝ X → StrongDual ℝ Y := fun g ↦ g.comp Y.subtypeL
  have hsub : (Metric.closedBall (0 : StrongDual ℝ Y) 1).extremePoints ℝ ⊆
      res '' ((Metric.closedBall (0 : StrongDual ℝ X) 1).extremePoints ℝ) := fun f hf ↦ by
    obtain ⟨g, hg_ext, hg_comp⟩ := StrongDual.exists_extremePoints_extension Y hf
    exact ⟨g, hg_ext, hg_comp⟩
  have hYdual : IsPolyhedral (StrongDual ℝ Y) := isPolyhedral_iff.mpr ((hfin.image res).subset hsub)
  exact ((isPolyhedral_tfae (X := Y)).out 4 1).mp hYdual

/-- In a finite-dimensional polyhedral real Banach space, `x` lies in the closed unit ball iff
`|f x| ≤ 1` for every extreme point `f` of the dual closed unit ball. -/
theorem IsPolyhedral.mem_closedBall_iff_forall_extremePoints_dual (hX : IsPolyhedral X) {x : X} :
    x ∈ Metric.closedBall (0 : X) 1 ↔
      ∀ f ∈ (Metric.closedBall (0 : StrongDual ℝ X) 1).extremePoints ℝ, |f x| ≤ 1 := by
  have : FiniteDimensional ℝ (StrongDual ℝ X) := finiteDim_strongDual
  constructor
  · intro hx f hf
    have hfn : ‖f‖ ≤ 1 := mem_closedBall_zero_iff.mp (extremePoints_subset hf)
    have hxn : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx
    exact (Real.norm_eq_abs _).symm.le.trans <| (f.le_opNorm x).trans <| by
      simpa using mul_le_mul hfn hxn (norm_nonneg x) zero_le_one
  · intro h
    rw [mem_closedBall_zero_iff]
    obtain ⟨g, hg_le, hgx⟩ := exists_dual_vector'' ℝ x
    have hg_hull :
        g ∈ convexHull ℝ ((Metric.closedBall (0 : StrongDual ℝ X) 1).extremePoints ℝ) := by
      rw [hX.dual.convexHull_extremePoints_closedBall]; exact mem_closedBall_zero_iff.mpr hg_le
    have hgx_le : |g x| ≤ 1 :=
      convexHull_min (s := (Metric.closedBall (0 : StrongDual ℝ X) 1).extremePoints ℝ)
        (t := {l : StrongDual ℝ X | |l x| ≤ 1}) (fun f hf ↦ h f hf) (convex_abs_apply_le x 1)
        hg_hull
    simpa [hgx, abs_norm] using hgx_le

/-- One-sided form of `IsPolyhedral.mem_closedBall_iff_forall_extremePoints_dual` using `f x ≤ 1`
(valid by antipodal symmetry of the dual extreme points). -/
theorem IsPolyhedral.mem_closedBall_iff_forall_extremePoints_dual_le (hX : IsPolyhedral X)
    {x : X} :
    x ∈ Metric.closedBall (0 : X) 1 ↔
      ∀ f ∈ (Metric.closedBall (0 : StrongDual ℝ X) 1).extremePoints ℝ, f x ≤ 1 := by
  rw [hX.mem_closedBall_iff_forall_extremePoints_dual]
  refine ⟨fun h f hf ↦ (abs_le.mp (h f hf)).2, fun h f hf ↦ abs_le.mpr ⟨?_, h f hf⟩⟩
  let e : StrongDual ℝ X ≃ₗ[ℝ] StrongDual ℝ X := LinearEquiv.neg ℝ
  have himg : e '' Metric.closedBall (0 : StrongDual ℝ X) 1 =
      Metric.closedBall (0 : StrongDual ℝ X) 1 := by
    ext l
    exact ⟨by rintro ⟨u, hu, rfl⟩; simpa [e] using hu,
      fun hl ↦ ⟨-l, by simpa using hl, by simp [e]⟩⟩
  have hneg_ext : -f ∈ (Metric.closedBall (0 : StrongDual ℝ X) 1).extremePoints ℝ := by
    have hext := image_extremePoints e (Metric.closedBall (0 : StrongDual ℝ X) 1)
    rw [himg] at hext; exact hext ▸ ⟨f, hf, rfl⟩
  have hneg : -f x ≤ 1 := by simpa using h (-f) hneg_ext
  linarith

private lemma extremePoints_dual_toFinset_nonempty (hX : IsPolyhedral X) :
    (isPolyhedral_iff.mp hX.dual).toFinset.Nonempty := by
  have : FiniteDimensional ℝ (StrongDual ℝ X) := finiteDim_strongDual
  exact (isPolyhedral_iff.mp hX.dual).toFinset_nonempty.mpr
    ((isCompact_closedBall (0 : StrongDual ℝ X) 1).extremePoints_nonempty
      ⟨0, mem_closedBall_self zero_le_one⟩)

private lemma norm_eq_sup'_extremePoints_dual (hX : IsPolyhedral X) (x : X) :
    ‖x‖ = (isPolyhedral_iff.mp hX.dual).toFinset.sup'
      (extremePoints_dual_toFinset_nonempty hX) (fun f ↦ |f x|) := by
  have : FiniteDimensional ℝ (StrongDual ℝ X) := finiteDim_strongDual
  set hfin := isPolyhedral_iff.mp hX.dual
  set hne := extremePoints_dual_toFinset_nonempty hX
  refine le_antisymm ?_ ?_
  · obtain ⟨g, hg_le, hgx⟩ := exists_dual_vector'' ℝ x
    have hg_hull :
        g ∈ convexHull ℝ ((Metric.closedBall (0 : StrongDual ℝ X) 1).extremePoints ℝ) := by
      rw [hX.dual.convexHull_extremePoints_closedBall]; exact mem_closedBall_zero_iff.mpr hg_le
    let M : ℝ := hfin.toFinset.sup' hne (fun f ↦ |f x|)
    have hgx_le : |g x| ≤ M :=
      convexHull_min (s := (Metric.closedBall (0 : StrongDual ℝ X) 1).extremePoints ℝ)
        (t := {l : StrongDual ℝ X | |l x| ≤ M})
        (fun f hf ↦ Finset.le_sup' (fun l : StrongDual ℝ X ↦ |l x|) (hfin.mem_toFinset.mpr hf))
        (convex_abs_apply_le x M) hg_hull
    have hnx : ‖x‖ ≤ M := by simpa [hgx, abs_norm] using hgx_le
    exact hnx
  · refine Finset.sup'_le hne _ fun f hf ↦ ?_
    have hfn : ‖f‖ ≤ 1 :=
      mem_closedBall_zero_iff.mp (extremePoints_subset (hfin.mem_toFinset.mp hf))
    exact (Real.norm_eq_abs _).symm.le.trans <| (f.le_opNorm x).trans <| by
      simpa using mul_le_mul_of_nonneg_right hfn (norm_nonneg x)

/-- In a finite-dimensional polyhedral real Banach space, `x` lies on the unit sphere iff the
maximum (`Finset.sup'`) of `|f x|` over the extreme points of the dual closed unit ball equals
`1`. -/
theorem IsPolyhedral.mem_sphere_iff_sup'_extremePoints_dual (hX : IsPolyhedral X)
    {x : X} (hne : (isPolyhedral_iff.mp hX.dual).toFinset.Nonempty) :
    x ∈ Metric.sphere (0 : X) 1 ↔
      (isPolyhedral_iff.mp hX.dual).toFinset.sup' hne (fun f ↦ |f x|) = 1 := by
  rw [mem_sphere_zero_iff_norm, norm_eq_sup'_extremePoints_dual hX x]

/-- In a finite-dimensional polyhedral real Banach space, `x` lies on the unit sphere iff
`sSup ((fun f ↦ |f x|) '' extremePoints ℝ (closedBall 0 1)) = 1`. -/
theorem IsPolyhedral.mem_sphere_iff_sSup_extremePoints_dual (hX : IsPolyhedral X)
    {x : X} :
    x ∈ Metric.sphere (0 : X) 1 ↔
      sSup ((fun f : StrongDual ℝ X ↦ |f x|) ''
        (Metric.closedBall (0 : StrongDual ℝ X) 1).extremePoints ℝ) = 1 := by
  have hfin := isPolyhedral_iff.mp hX.dual
  have hne := extremePoints_dual_toFinset_nonempty hX
  have hEq : sSup ((fun f : StrongDual ℝ X ↦ |f x|) ''
      (Metric.closedBall (0 : StrongDual ℝ X) 1).extremePoints ℝ) =
      hfin.toFinset.sup' hne (fun f ↦ |f x|) := by
    rw [Finset.sup'_eq_csSup_image]
    congr 1; ext r; simp
  rw [hEq, ← hX.mem_sphere_iff_sup'_extremePoints_dual hne]

/-- In a nontrivial finite-dimensional polyhedral real Banach space, `F` is a facet of the closed
unit ball iff `F` is the absolute norm-attainment set of a unique extreme point of the dual closed
unit ball. -/
theorem IsPolyhedral.isFacet_iff_existsUnique_absNormAttainmentSet [Nontrivial X]
    (hX : IsPolyhedral X) {F : Set X} :
    Convex.IsFacet (Metric.closedBall (0 : X) 1) F ↔
      ∃! f : StrongDual ℝ X,
        f ∈ (Metric.closedBall (0 : StrongDual ℝ X) 1).extremePoints ℝ ∧
          F = f.absNormAttainmentSet := by
  have : Nontrivial (StrongDual ℝ X) := nontrivial_strongDual
  have hatt : ∀ f : StrongDual ℝ X,
      f ∈ (Metric.closedBall (0 : StrongDual ℝ X) 1).extremePoints ℝ →
        f.absNormAttainmentSet = f.normExposedFace := fun f hf ↦
    StrongDual.absNormAttainmentSet_eq_normExposedFace_of_norm_eq_one
      (mem_sphere_zero_iff_norm.mp (extremePoints_closedBall_subset_sphere hf))
  constructor
  · intro hF
    obtain ⟨f, ⟨hf_ext, hf_eq⟩, huniq⟩ := existsUnique_dual_of_isFacet hX hF
    refine ⟨f, ⟨hf_ext, by rw [hatt f hf_ext, hf_eq]⟩, fun g ⟨hg_ext, hg_eq⟩ ↦
      huniq g ⟨hg_ext, by rw [← hatt g hg_ext, ← hg_eq]⟩⟩
  · rintro ⟨f, ⟨hf_ext, rfl⟩, -⟩
    rw [hatt f hf_ext]
    exact (normExposedFace_isFacet_iff_mem_extremePoints_dual hX
      (extremePoints_closedBall_subset_sphere hf_ext)).mpr hf_ext

/-- In a nontrivial finite-dimensional polyhedral real Banach space, a vector `x` is a smooth point
of the unit sphere iff `x` lies in the intrinsic interior of some facet of the closed unit ball. -/
theorem IsPolyhedral.mem_smoothPoints_iff_exists_isFacet_intrinsicInterior [Nontrivial X]
    (hX : IsPolyhedral X) {x : X} :
    x ∈ smoothPoints X ↔
      ∃ F : Set X, Convex.IsFacet (Metric.closedBall (0 : X) 1) F ∧ x ∈ intrinsicInterior ℝ F := by
  have : Nontrivial (StrongDual ℝ X) := nontrivial_strongDual
  have hB_poly : Convex.IsPolytope (Metric.closedBall (0 : X) 1) := hX.isPolytope_closedBall
  constructor
  · intro hx
    obtain ⟨hx_norm, f, ⟨hfn, hfx⟩, hf_uniq⟩ := mem_smoothPoints_iff_existsUnique_dual.mp hx
    have hf_ext := unique_dual_mem_extremePoints hx_norm hfn hfx hf_uniq
    have hF_facet : Convex.IsFacet (Metric.closedBall (0 : X) 1) f.normExposedFace :=
      (normExposedFace_isFacet_iff_mem_extremePoints_dual hX
        (mem_sphere_zero_iff_norm.mpr hfn)).mpr hf_ext
    have hxB : x ∈ Metric.closedBall (0 : X) 1 := mem_closedBall_zero_iff.mpr hx_norm.le
    refine ⟨f.normExposedFace, hF_facet, ?_⟩
    rw [← Convex.eq_minimalFace_iff_mem_intrinsicInterior hB_poly hF_facet.1 hxB]
    have hxF : x ∈ f.normExposedFace := StrongDual.mem_normExposedFace_iff.mpr ⟨hx_norm.le, hfx⟩
    have hM_face := Convex.isFace_minimalFace hB_poly hxB
    have hM_ne_ball : Convex.minimalFace (Metric.closedBall (0 : X) 1) x ≠
        Metric.closedBall (0 : X) 1 := fun hEq ↦
      hF_facet.2.2.1 (Subset.antisymm hF_facet.1.subset
        (hEq ▸ Convex.minimalFace_subset hF_facet.1 hxF))
    obtain ⟨h, hh⟩ := hM_face (Convex.minimalFace_nonempty (Metric.closedBall (0 : X) 1) x)
    have hxM' : x ∈ {y ∈ Metric.closedBall (0 : X) 1 |
        ∀ z ∈ Metric.closedBall (0 : X) 1, h z ≤ h y} :=
      hh ▸ Convex.mem_minimalFace (Metric.closedBall (0 : X) 1) x
    have hhx_pos : 0 < h x := by
      have h0le : 0 ≤ h x := by simpa using hxM'.2 0 (mem_closedBall_self zero_le_one)
      refine lt_of_le_of_ne h0le fun h0 ↦ hM_ne_ball ?_
      rw [hh]; ext z; refine ⟨fun hz ↦ hz.1, fun hz ↦ ⟨hz, fun w hw ↦ ?_⟩⟩
      have hneg := hxM'.2 (-z) (by simpa using hz)
      have hz_eq : h z = 0 := le_antisymm (h0 ▸ hxM'.2 z hz) (by simpa [map_neg, ← h0] using hneg)
      linarith [hxM'.2 w hw]
    have hh_abs : ∀ z ∈ Metric.closedBall (0 : X) 1, |h z| ≤ h x := fun z hz ↦
      abs_le.mpr ⟨by have := hxM'.2 (-z) (by simpa using hz); simp [map_neg] at this; linarith,
        hxM'.2 z hz⟩
    have hh_norm : ‖h‖ = h x := le_antisymm
      (ContinuousLinearMap.opNorm_le_bound h hhx_pos.le fun z ↦ by
        by_cases hz0 : z = 0
        · simp [hz0]
        · have hzp : 0 < ‖z‖ := norm_pos_iff.mpr hz0
          have hle := hh_abs (‖z‖⁻¹ • z) (by simp [norm_smul, inv_mul_cancel₀ hzp.ne'])
          rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hzp),
            inv_mul_le_iff₀ hzp] at hle
          simpa [Real.norm_eq_abs, mul_comm] using hle)
      (by have hop := h.le_opNorm x
          rwa [hx_norm, mul_one, Real.norm_eq_abs, abs_of_pos hhx_pos] at hop)
    let g : StrongDual ℝ X := (h x)⁻¹ • h
    have hgf : g = f := hf_uniq g ⟨by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hhx_pos.le), hh_norm,
          inv_mul_cancel₀ hhx_pos.ne'], by simp [g, inv_mul_cancel₀ hhx_pos.ne']⟩
    rw [← hgf, hh]; ext z
    simp only [StrongDual.mem_normExposedFace_iff, mem_ofPred_eq, g, smul_apply, smul_eq_mul,
      ← mem_closedBall_zero_iff]
    refine and_congr_right fun hz ↦ ?_
    rw [inv_mul_eq_one₀ hhx_pos.ne']
    exact ⟨fun heq w hw ↦ heq ▸ hxM'.2 w hw, fun hmax ↦ le_antisymm (hmax x hxB) (hxM'.2 z hz)⟩
  · rintro ⟨F, hF, hxint⟩
    obtain ⟨f, ⟨hf_ext, hf_eq⟩, -⟩ := existsUnique_dual_of_isFacet hX hF
    have hfn : ‖f‖ = 1 :=
      mem_sphere_zero_iff_norm.mp (extremePoints_closedBall_subset_sphere hf_ext)
    have hxF : x ∈ f.normExposedFace := hf_eq.symm ▸ intrinsicInterior_subset hxint
    have hx_norm : ‖x‖ = 1 :=
      mem_sphere_zero_iff_norm.mp (StrongDual.normExposedFace_subset_sphere hfn hxF)
    rw [mem_smoothPoints_iff_existsUnique_dual]
    refine ⟨hx_norm, f, ⟨hfn, (StrongDual.mem_normExposedFace_iff.mp hxF).2⟩, fun g ⟨hgn, hgx⟩ ↦ ?_⟩
    have hgle : ∀ y ∈ F, g y ≤ 1 := fun y hy ↦ (Real.le_norm_self _).trans <|
      (g.le_opNorm y).trans <| by
        rw [hgn, one_mul]; exact mem_closedBall_zero_iff.mp (hF.1.subset hy)
    have hg_eq_on_F : ∀ y ∈ F, g y = 1 := fun y hy ↦ by
      have h0 := TauCeti.eq_zero_of_nonneg_of_mem_intrinsicInterior
        (g := AffineMap.const ℝ X (1 : ℝ) - g.toLinearMap.toAffineMap)
        (fun z hz ↦ by simpa [sub_nonneg] using hgle z hz) hxint (by simp [hgx]) hy
      simp only [FunLike.coe_sub, Pi.sub_apply, AffineMap.const_apply, sub_eq_zero] at h0
      exact h0.symm
    obtain ⟨v, hv_li, hv_mem⟩ := exists_linearIndependent_extremePoints_of_isFacet hX hF
    have htop : Submodule.span ℝ (Set.range v) = ⊤ := Submodule.eq_top_of_finrank_eq <| by
      rw [finrank_span_eq_card hv_li, Fintype.card_fin]
    ext y
    exact Submodule.span_induction (p := fun z _ ↦ g z = f z)
      (by rintro _ ⟨i, rfl⟩
          rw [hg_eq_on_F (v i) (hv_mem i).2,
            (StrongDual.mem_normExposedFace_iff.mp (hf_eq.symm ▸ (hv_mem i).2)).2])
      (by simp) (fun _ _ _ _ h1 h2 ↦ by simp [map_add, h1, h2])
      (fun r _ _ h1 ↦ by simp [map_smul, h1]) (htop ▸ Submodule.mem_top)

end PolyhedralGeometry

/-! ### Concrete smooth and non-smooth witnesses on `Fin 2 → ℝ` -/

section Witnesses

private lemma norm_proj_finTwo (i : Fin 2) :
    ‖(ContinuousLinearMap.proj (R := ℝ) i : StrongDual ℝ (Fin 2 → ℝ))‖ = 1 :=
  le_antisymm
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ by simpa using norm_le_pi_norm y i)
    (by have hop := (ContinuousLinearMap.proj (R := ℝ) i :
          StrongDual ℝ (Fin 2 → ℝ)).le_opNorm (fun _ : Fin 2 ↦ (1 : ℝ))
        simpa using hop)

/-- Positive witness on `(Fin 2 → ℝ, ‖·‖_∞)`: `![1, 0]` is a smooth point of the unit sphere. -/
theorem finTwo_e0_mem_smoothPoints : (![(1 : ℝ), 0] : Fin 2 → ℝ) ∈ smoothPoints (Fin 2 → ℝ) := by
  let x : Fin 2 → ℝ := ![(1 : ℝ), 0]
  have hx_norm : ‖x‖ = 1 := le_antisymm
    ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by fin_cases i <;> simp [x])
    (by simpa [x] using norm_le_pi_norm x 0)
  rw [mem_smoothPoints_iff_existsUnique_dual]
  refine ⟨hx_norm, ContinuousLinearMap.proj (0 : Fin 2), ⟨norm_proj_finTwo 0, by simp⟩,
    fun g ⟨hgn, hgx⟩ ↦ ?_⟩
  let e₁ : Fin 2 → ℝ := ![(0 : ℝ), 1]
  have hge1 : g e₁ = 0 := by
    have hbd : ∀ s : ℝ, |s| = 1 → g (x + s • e₁) ≤ 1 := fun s hs ↦
      (Real.le_norm_self _).trans <| (g.le_opNorm _).trans <| by
        rw [hgn, one_mul, pi_norm_le_iff_of_nonneg zero_le_one]
        intro i; fin_cases i <;> simp [x, e₁, hs]
    have h1 := hbd 1 (by norm_num); have h2 := hbd (-1) (by norm_num)
    have hgx' : g x = 1 := hgx
    simp only [map_add, map_smul, smul_eq_mul, one_mul, neg_mul, hgx'] at h1 h2; linarith
  ext y
  have hy : y = y 0 • x + y 1 • e₁ := by ext i; fin_cases i <;> simp [x, e₁]
  conv_lhs => rw [hy]
  have hgx' : g x = 1 := hgx
  simp [map_add, map_smul, hgx', hge1]

/-- Negative witness on `(Fin 2 → ℝ, ‖·‖_∞)`: the corner `![1, 1]` is not a smooth point of the
unit sphere. -/
theorem finTwo_ones_notMem_smoothPoints :
    (![(1 : ℝ), 1] : Fin 2 → ℝ) ∉ smoothPoints (Fin 2 → ℝ) := by
  intro hx
  obtain ⟨-, f, -, huniq⟩ := mem_smoothPoints_iff_existsUnique_dual.mp hx
  let p₀ : StrongDual ℝ (Fin 2 → ℝ) := ContinuousLinearMap.proj (0 : Fin 2)
  let p₁ : StrongDual ℝ (Fin 2 → ℝ) := ContinuousLinearMap.proj (1 : Fin 2)
  have heq : p₀ = p₁ :=
    (huniq p₀ ⟨norm_proj_finTwo 0, by simp [p₀]⟩).trans
      (huniq p₁ ⟨norm_proj_finTwo 1, by simp [p₁]⟩).symm
  have hval := congrArg (fun l : StrongDual ℝ (Fin 2 → ℝ) ↦ l ![(1 : ℝ), 0]) heq
  simp [p₀, p₁] at hval

end Witnesses

end NormedSpace
