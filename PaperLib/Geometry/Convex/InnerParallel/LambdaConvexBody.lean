module

public import PaperLib.Geometry.Convex.BlaschkeRolling
public import PaperLib.Geometry.Convex.RadialArea
public import PaperLib.Geometry.SpaceForm.LambdaBall

import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.Normed.Affine.MazurUlam

/-!
# Euclidean $\lambda$-Convex Bodies, Polytopes, and Lenses

This module defines the Euclidean $\lambda$-convex hierarchy (`Convex.IsLambdaConvexBody`,
`Convex.IsLambdaPolytope`, `Convex.IsLambdaLens`, `Convex.euclideanLens`) in
`EuclideanSpace ℝ (Fin n)`, establishes isometry and positive-homothety scaling laws, and proves
sharp inradius bounds, closed-ball rigidity at $r(K) = 1 / \lambda$, and canonical lens
classification.

## Main declarations

- `Convex.IsLambdaConvexBody`, `Convex.IsLambdaPolytope`, `Convex.IsLambdaLens`,
  `Convex.euclideanLens` (with `_def`, `_iff`, `mem_euclideanLens`,
  `Convex.IsLambdaLens.isLambdaPolytope`, `Convex.isLambdaPolytope_biInter_closedBall`, and
  equivalences with `SpaceForm.euclideanLambdaBall`).
- `Convex.isLambdaConvexBody_image_isometryEquiv`,
  `Convex.isLambdaPolytope_image_isometryEquiv`, `Convex.isLambdaLens_image_isometryEquiv`,
  `Convex.isLambdaConvexBody_smul_pos`, `Convex.isLambdaPolytope_smul_pos`,
  `Convex.isLambdaLens_smul_pos`, `Convex.euclideanLens_smul_pos`, `Convex.inradius_smul_pos`.
- `Convex.exists_inscribed_ball_euclidean`, `Convex.inradius_pos_of_isLambdaConvexBody`,
  `Convex.inradius_le_one_div_of_isLambdaConvexBody`,
  `Convex.inradius_eq_one_div_iff_exists_closedBall`, `Convex.isLambdaLens_closedBall`,
  `Convex.isLambdaLens_euclideanLens`, `Convex.closedBall_subset_euclideanLens`,
  `Convex.inradius_euclideanLens`, `Convex.isLambdaLens_iff_exists_euclideanLens`,
  `Convex.exists_euclideanLens_of_isLambdaLens`,
  `Convex.exists_isometryEquiv_euclideanLens_of_isLambdaLens`.

## References

* Kostiantyn Drach, Kateryna Tatarko, *Stability of reverse isoperimetric inequalities in the
  plane: Area, Cheeger, and inradius*, arXiv:2410.06096 (2026) (source licensed under CC BY
  4.0).
-/

public section
noncomputable section

open MeasureTheory Metric Set Filter Module Function
open scoped Topology ENNReal RealInnerProductSpace Pointwise

namespace Convex

/-! ### Section 1: Euclidean $\lambda$-convex bodies, polytopes, and lenses -/

section Defs

variable {n : ℕ}

/-- A compact convex subset $K \subseteq \mathbb{R}^n$ with nonempty interior that is locally
$\lambda$-convex. -/
@[expose] def IsLambdaConvexBody (lam : ℝ) (K : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty ∧ IsLocallyLambdaConvex lam K

/-- Definitional unfolding of `Convex.IsLambdaConvexBody`. -/
theorem isLambdaConvexBody_def (lam : ℝ) (K : Set (EuclideanSpace ℝ (Fin n))) :
    IsLambdaConvexBody lam K =
      (IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty ∧ IsLocallyLambdaConvex lam K) := rfl

/-- Characterization of `Convex.IsLambdaConvexBody`. -/
theorem isLambdaConvexBody_iff {lam : ℝ} {K : Set (EuclideanSpace ℝ (Fin n))} :
    IsLambdaConvexBody lam K ↔
      IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty ∧ IsLocallyLambdaConvex lam K := Iff.rfl

/-- By Blaschke's rolling theorem, every $\lambda$-convex body in $\mathbb{R}^n$ ($n \ge 2$,
$\lambda > 0$) is globally $\lambda$-convex. -/
theorem IsLambdaConvexBody.isGloballyLambdaConvex (hn : 2 ≤ n) {lam : ℝ} (hlam : 0 < lam)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsLambdaConvexBody lam K) :
    IsGloballyLambdaConvex lam K :=
  blaschke_rolling_euclidean hn hlam hK.1 hK.2.1 hK.2.2.1 hK.2.2.2

/-- For $n \ge 2$ and $\lambda > 0$, `Convex.IsLambdaConvexBody` is equivalent to compactness,
convexity, nonempty interior, and global $\lambda$-convexity. -/
theorem isLambdaConvexBody_iff_isGloballyLambdaConvex (hn : 2 ≤ n) {lam : ℝ} (hlam : 0 < lam)
    {K : Set (EuclideanSpace ℝ (Fin n))} :
    IsLambdaConvexBody lam K ↔
      IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty ∧ IsGloballyLambdaConvex lam K :=
  ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.isGloballyLambdaConvex hn hlam⟩,
    fun ⟨hc, hcv, hi, hg⟩ ↦ ⟨hc, hcv, hi, hg.isLocallyLambdaConvex hc.isClosed⟩⟩

/-- A Euclidean $\lambda$-convex polytope: a $\lambda$-convex body expressible as a finite nonempty
intersection of closed balls of radius $1 / \lambda$. -/
@[expose] def IsLambdaPolytope (lam : ℝ) (K : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsLambdaConvexBody lam K ∧
    ∃ S : Finset (EuclideanSpace ℝ (Fin n)), S.Nonempty ∧
      K = ⋂ z ∈ S, Metric.closedBall z (1 / lam)

/-- Definitional unfolding of `Convex.IsLambdaPolytope`. -/
theorem isLambdaPolytope_def (lam : ℝ) (K : Set (EuclideanSpace ℝ (Fin n))) :
    IsLambdaPolytope lam K =
      (IsLambdaConvexBody lam K ∧
        ∃ S : Finset (EuclideanSpace ℝ (Fin n)), S.Nonempty ∧
          K = ⋂ z ∈ S, Metric.closedBall z (1 / lam)) := rfl

/-- Characterization of `Convex.IsLambdaPolytope`. -/
theorem isLambdaPolytope_iff {lam : ℝ} {K : Set (EuclideanSpace ℝ (Fin n))} :
    IsLambdaPolytope lam K ↔
      IsLambdaConvexBody lam K ∧
        ∃ S : Finset (EuclideanSpace ℝ (Fin n)), S.Nonempty ∧
          K = ⋂ z ∈ S, Metric.closedBall z (1 / lam) := Iff.rfl

/-- Every $\lambda$-convex polytope is a $\lambda$-convex body. -/
theorem IsLambdaPolytope.isLambdaConvexBody {lam : ℝ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsLambdaPolytope lam K) : IsLambdaConvexBody lam K := hK.1

/-- Equivalence of `Convex.IsLambdaPolytope` with finite intersections of
`SpaceForm.euclideanLambdaBall`. -/
theorem isLambdaPolytope_iff_euclideanLambdaBall {lam : ℝ}
    {K : Set (EuclideanSpace ℝ (Fin n))} :
    IsLambdaPolytope lam K ↔
      IsLambdaConvexBody lam K ∧
        ∃ S : Finset (EuclideanSpace ℝ (Fin n)), S.Nonempty ∧
          K = ⋂ z ∈ S, SpaceForm.euclideanLambdaBall lam z := by
  simp_rw [isLambdaPolytope_iff, SpaceForm.euclideanLambdaBall_def,
    SpaceForm.euclideanLambdaRadius_def]

/-- Any finite nonempty intersection of closed balls of radius $1 / \lambda$ ($\lambda > 0$) with
nonempty interior is a $\lambda$-convex polytope. -/
theorem isLambdaPolytope_biInter_closedBall {lam : ℝ} (hlam : 0 < lam)
    {S : Finset (EuclideanSpace ℝ (Fin n))} (hS : S.Nonempty)
    (hint : (interior (⋂ z ∈ S, Metric.closedBall z (1 / lam))).Nonempty) :
    IsLambdaPolytope lam (⋂ z ∈ S, Metric.closedBall z (1 / lam)) := by
  set R : ℝ := 1 / lam
  have hR : 0 < R := one_div_pos.mpr hlam
  set K := ⋂ z ∈ S, Metric.closedBall z R
  have ⟨z₀, hz₀⟩ := hS
  have hcl : IsClosed K := isClosed_biInter fun z _ ↦ isClosed_closedBall
  have hcpt : IsCompact K := (isCompact_closedBall z₀ R).of_isClosed_subset hcl
    (biInter_subset_of_mem hz₀)
  have hconv : Convex ℝ K := convex_iInter fun z ↦ convex_iInter fun _ ↦ convex_closedBall z R
  have hglob : IsGloballyLambdaConvex lam K := fun p hp ↦ by
    have hpK : p ∈ K := frontier_subset_iff_isClosed.mpr hcl hp
    have hp_not_int : p ∉ interior K := hp.2
    rw [show K = ⋂ z ∈ (S : Set _), Metric.closedBall z R by simp [K],
      S.finite_toSet.interior_biInter] at hp_not_int
    simp only [mem_iInter, not_forall] at hp_not_int
    rcases hp_not_int with ⟨z, hz, hpz⟩
    rw [interior_closedBall z hR.ne', mem_ball, not_lt] at hpz
    have hzS : z ∈ S := Finset.mem_coe.mp hz
    exact ⟨z, mem_sphere.mpr (le_antisymm (mem_iInter₂.mp hpK z hzS) hpz),
      biInter_subset_of_mem hzS⟩
  exact ⟨⟨hcpt, hconv, hint, hglob.isLocallyLambdaConvex hcl⟩, S, hS, rfl⟩

/-- A Euclidean $\lambda$-convex lens: a $\lambda$-convex body expressible as the intersection of
two (possibly equal) closed balls of radius $1 / \lambda$. -/
@[expose] def IsLambdaLens (lam : ℝ) (L : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsLambdaConvexBody lam L ∧
    ∃ z₁ z₂ : EuclideanSpace ℝ (Fin n),
      L = Metric.closedBall z₁ (1 / lam) ∩ Metric.closedBall z₂ (1 / lam)

/-- Definitional unfolding of `Convex.IsLambdaLens`. -/
theorem isLambdaLens_def (lam : ℝ) (L : Set (EuclideanSpace ℝ (Fin n))) :
    IsLambdaLens lam L =
      (IsLambdaConvexBody lam L ∧
        ∃ z₁ z₂ : EuclideanSpace ℝ (Fin n),
          L = Metric.closedBall z₁ (1 / lam) ∩ Metric.closedBall z₂ (1 / lam)) := rfl

/-- Characterization of `Convex.IsLambdaLens`. -/
theorem isLambdaLens_iff {lam : ℝ} {L : Set (EuclideanSpace ℝ (Fin n))} :
    IsLambdaLens lam L ↔
      IsLambdaConvexBody lam L ∧
        ∃ z₁ z₂ : EuclideanSpace ℝ (Fin n),
          L = Metric.closedBall z₁ (1 / lam) ∩ Metric.closedBall z₂ (1 / lam) := Iff.rfl

/-- Every $\lambda$-convex lens is a $\lambda$-convex body. -/
theorem IsLambdaLens.isLambdaConvexBody {lam : ℝ} {L : Set (EuclideanSpace ℝ (Fin n))}
    (hL : IsLambdaLens lam L) : IsLambdaConvexBody lam L := hL.1

/-- Equivalence of `Convex.IsLambdaLens` with two-ball intersections of
`SpaceForm.euclideanLambdaBall`. -/
theorem isLambdaLens_iff_euclideanLambdaBall {lam : ℝ}
    {L : Set (EuclideanSpace ℝ (Fin n))} :
    IsLambdaLens lam L ↔
      IsLambdaConvexBody lam L ∧
        ∃ z₁ z₂ : EuclideanSpace ℝ (Fin n),
          L = SpaceForm.euclideanLambdaBall lam z₁ ∩ SpaceForm.euclideanLambdaBall lam z₂ := by
  simp_rw [isLambdaLens_iff, SpaceForm.euclideanLambdaBall_def,
    SpaceForm.euclideanLambdaRadius_def]

/-- Every $\lambda$-convex lens is a $\lambda$-convex polytope. -/
theorem IsLambdaLens.isLambdaPolytope {lam : ℝ} {L : Set (EuclideanSpace ℝ (Fin n))}
    (hL : IsLambdaLens lam L) : IsLambdaPolytope lam L := by
  classical
  rcases hL with ⟨hbody, z₁, z₂, hEq⟩
  exact ⟨hbody, {z₁, z₂}, Finset.insert_nonempty z₁ {z₂}, by rw [hEq]; ext x; simp⟩

/-- Canonical $\lambda$-convex lens of center `o`, unit axis `e`, and inradius `r`. -/
@[expose] def euclideanLens (lam : ℝ) (o : EuclideanSpace ℝ (Fin n))
    (e : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (r : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  Metric.closedBall (o + (1 / lam - r) • (e : EuclideanSpace ℝ (Fin n))) (1 / lam) ∩
    Metric.closedBall (o - (1 / lam - r) • (e : EuclideanSpace ℝ (Fin n))) (1 / lam)

/-- Definitional unfolding of `Convex.euclideanLens`. -/
theorem euclideanLens_def (lam : ℝ) (o : EuclideanSpace ℝ (Fin n))
    (e : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (r : ℝ) :
    euclideanLens lam o e r =
      Metric.closedBall (o + (1 / lam - r) • (e : EuclideanSpace ℝ (Fin n))) (1 / lam) ∩
        Metric.closedBall (o - (1 / lam - r) • (e : EuclideanSpace ℝ (Fin n))) (1 / lam) := rfl

/-- Representation of `Convex.euclideanLens` via `SpaceForm.euclideanLambdaBall`. -/
theorem euclideanLens_eq_euclideanLambdaBall (lam : ℝ) (o : EuclideanSpace ℝ (Fin n))
    (e : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (r : ℝ) :
    euclideanLens lam o e r =
      SpaceForm.euclideanLambdaBall lam (o + (1 / lam - r) • (e : EuclideanSpace ℝ (Fin n))) ∩
        SpaceForm.euclideanLambdaBall lam (o - (1 / lam - r) • (e : EuclideanSpace ℝ (Fin n))) := by
  rw [euclideanLens_def, SpaceForm.euclideanLambdaBall_def, SpaceForm.euclideanLambdaBall_def,
    SpaceForm.euclideanLambdaRadius_def]

/-- Membership characterization for `Convex.euclideanLens`. -/
@[simp, grind =]
theorem mem_euclideanLens {lam : ℝ} {o x : EuclideanSpace ℝ (Fin n)}
    {e : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1} {r : ℝ} :
    x ∈ euclideanLens lam o e r ↔
      dist x (o + (1 / lam - r) • (e : EuclideanSpace ℝ (Fin n))) ≤ 1 / lam ∧
        dist x (o - (1 / lam - r) • (e : EuclideanSpace ℝ (Fin n))) ≤ 1 / lam := Iff.rfl

end Defs

/-! ### Section 2: Isometry and positive-scaling invariance -/

section ScalingAndIsometry

private lemma isometryEquiv_image_closedBall {E : Type*} [PseudoMetricSpace E]
    (Φ : E ≃ᵢ E) (z : E) (r : ℝ) : Φ '' Metric.closedBall z r = Metric.closedBall (Φ z) r := by
  ext y
  refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_, fun hy ↦ ⟨Φ.symm y, ?_, Φ.apply_symm_apply y⟩⟩
  · rw [← hxy, mem_closedBall, Φ.dist_eq]; exact mem_closedBall.mp hx
  · rw [mem_closedBall, ← Φ.dist_eq, Φ.apply_symm_apply]; exact mem_closedBall.mp hy

private lemma isometryEquiv_image_frontier {E : Type*} [PseudoMetricSpace E]
    (Φ : E ≃ᵢ E) (K : Set E) : Φ '' frontier K = frontier (Φ '' K) :=
  Φ.toHomeomorph.image_frontier K

private lemma isometryEquiv_image_interior {E : Type*} [PseudoMetricSpace E]
    (Φ : E ≃ᵢ E) (K : Set E) : Φ '' interior K = interior (Φ '' K) :=
  Φ.toHomeomorph.image_interior K

private lemma isometryEquiv_image_isLocallyLambdaConvex {n : ℕ}
    (Φ : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n)) {lam : ℝ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsLocallyLambdaConvex lam K) :
    IsLocallyLambdaConvex lam (Φ '' K) := by
  have hmem_fr : ∀ x ∈ frontier (Φ '' K), Φ.symm x ∈ frontier K := fun x hx ↦ by
    rw [← isometryEquiv_image_frontier Φ K] at hx
    rcases hx with ⟨q, hq, hqx⟩; rwa [← hqx, Φ.symm_apply_apply]
  intro p hp
  obtain ⟨z, U, hU, hqz, hUsub⟩ := hK (Φ.symm p) (hmem_fr p hp)
  refine ⟨Φ z, Φ.symm ⁻¹' U, Φ.symm.continuous.continuousAt.preimage_mem_nhds hU,
    by rw [mem_sphere, ← Φ.symm.dist_eq, Φ.symm_apply_apply]; exact mem_sphere.mp hqz,
    fun x ⟨hxU, hxfr⟩ ↦ ?_⟩
  rw [mem_closedBall, ← Φ.symm.dist_eq, Φ.symm_apply_apply]
  exact mem_closedBall.mp (hUsub ⟨hxU, hmem_fr x hxfr⟩)

private lemma isLambdaConvexBody_image_isometryEquiv_imp {n : ℕ}
    (Φ : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n)) {lam : ℝ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsLambdaConvexBody lam K) :
    IsLambdaConvexBody lam (Φ '' K) := by
  refine ⟨hK.1.image Φ.continuous, ?_,
    by rw [← isometryEquiv_image_interior Φ K]; exact hK.2.2.1.image _,
    isometryEquiv_image_isLocallyLambdaConvex Φ hK.2.2.2⟩
  change Convex ℝ (⇑Φ.toRealAffineIsometryEquiv '' K)
  exact hK.2.1.affine_image Φ.toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap

/-- Euclidean isometries preserve $\lambda$-convex bodies. -/
theorem isLambdaConvexBody_image_isometryEquiv {n : ℕ}
    (Φ : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n)) {lam : ℝ}
    {K : Set (EuclideanSpace ℝ (Fin n))} :
    IsLambdaConvexBody lam (Φ '' K) ↔ IsLambdaConvexBody lam K :=
  ⟨fun h ↦ by simpa [image_image] using isLambdaConvexBody_image_isometryEquiv_imp Φ.symm h,
    isLambdaConvexBody_image_isometryEquiv_imp Φ⟩

private lemma isLambdaPolytope_image_isometryEquiv_imp {n : ℕ}
    (Φ : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n)) {lam : ℝ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsLambdaPolytope lam K) :
    IsLambdaPolytope lam (Φ '' K) := by
  classical
  rcases hK with ⟨hbody, S, hS, rfl⟩
  refine ⟨(isLambdaConvexBody_image_isometryEquiv Φ).mpr hbody, S.image Φ, hS.image Φ, ?_⟩
  ext y
  simp only [mem_image, mem_iInter, Finset.mem_image]
  refine ⟨fun ⟨x, hx, hxy⟩ w ⟨z, hz, hzw⟩ ↦ ?_, fun hy ↦ ⟨Φ.symm y, fun z hz ↦ ?_,
    Φ.apply_symm_apply y⟩⟩
  · rw [← hxy, ← hzw, mem_closedBall, Φ.dist_eq]; exact mem_closedBall.mp (hx z hz)
  · have h1 := hy (Φ z) ⟨z, hz, rfl⟩
    rw [mem_closedBall, ← Φ.dist_eq, Φ.apply_symm_apply]; exact mem_closedBall.mp h1

/-- Euclidean isometries preserve $\lambda$-convex polytopes. -/
theorem isLambdaPolytope_image_isometryEquiv {n : ℕ}
    (Φ : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n)) {lam : ℝ}
    {K : Set (EuclideanSpace ℝ (Fin n))} :
    IsLambdaPolytope lam (Φ '' K) ↔ IsLambdaPolytope lam K :=
  ⟨fun h ↦ by simpa [image_image] using isLambdaPolytope_image_isometryEquiv_imp Φ.symm h,
    isLambdaPolytope_image_isometryEquiv_imp Φ⟩

private lemma isLambdaLens_image_isometryEquiv_imp {n : ℕ}
    (Φ : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n)) {lam : ℝ}
    {L : Set (EuclideanSpace ℝ (Fin n))} (hL : IsLambdaLens lam L) :
    IsLambdaLens lam (Φ '' L) := by
  rcases hL with ⟨hbody, z₁, z₂, rfl⟩
  refine ⟨(isLambdaConvexBody_image_isometryEquiv Φ).mpr hbody, Φ z₁, Φ z₂, ?_⟩
  rw [image_inter Φ.injective, isometryEquiv_image_closedBall, isometryEquiv_image_closedBall]

/-- Euclidean isometries preserve $\lambda$-convex lenses. -/
theorem isLambdaLens_image_isometryEquiv {n : ℕ}
    (Φ : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n)) {lam : ℝ}
    {L : Set (EuclideanSpace ℝ (Fin n))} :
    IsLambdaLens lam (Φ '' L) ↔ IsLambdaLens lam L :=
  ⟨fun h ↦ by simpa [image_image] using isLambdaLens_image_isometryEquiv_imp Φ.symm h,
    isLambdaLens_image_isometryEquiv_imp Φ⟩

private lemma smul_closedBall_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : ℝ} (hc : 0 < c) (z : E) (r : ℝ) :
    c • Metric.closedBall z r = Metric.closedBall (c • z) (c * r) := by
  ext y
  rw [mem_smul_set_iff_inv_smul_mem₀ hc.ne', mem_closedBall, mem_closedBall, dist_eq_norm,
    dist_eq_norm, show c⁻¹ • y - z = c⁻¹ • (y - c • z) by rw [smul_sub, inv_smul_smul₀ hc.ne'],
    norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le), inv_mul_le_iff₀ hc]

private lemma dist_smul_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : ℝ} (hc : 0 < c) (x y : E) : dist (c • x) (c • y) = c * dist x y := by
  rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hc.le]

private lemma isLambdaConvexBody_smul_pos_imp {n : ℕ} {c : ℝ} (hc : 0 < c) {lam : ℝ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsLambdaConvexBody lam K) :
    IsLambdaConvexBody (lam / c) (c • K) := by
  let E := EuclideanSpace ℝ (Fin n)
  let H : E ≃ₜ E := Homeomorph.smulOfNeZero c hc.ne'
  have himg : (H : E → E) '' K = c • K := by
    change (fun x : E ↦ c • x) '' K = c • K; exact image_smul
  have hdiv : 1 / (lam / c) = c * (1 / lam) := by rw [one_div_div, div_eq_mul_one_div]
  refine ⟨himg ▸ hK.1.image H.continuous, hK.2.1.smul c, ?_, fun p hp ↦ ?_⟩
  · rw [← himg, ← H.image_interior]; exact hK.2.2.1.image _
  · have hp_fr : c⁻¹ • p ∈ frontier K := by
      rw [← himg, ← H.image_frontier] at hp
      rcases hp with ⟨q, hq, rfl⟩
      change c⁻¹ • (c • q) ∈ frontier K
      rwa [inv_smul_smul₀ hc.ne']
    obtain ⟨z, U, hU, hqz, hUsub⟩ := hK.2.2.2 (c⁻¹ • p) hp_fr
    refine ⟨c • z, (fun y : E ↦ c⁻¹ • y) ⁻¹' U,
      (continuous_const_smul c⁻¹).continuousAt.preimage_mem_nhds hU, ?_, fun x ⟨hxU, hxfr⟩ ↦ ?_⟩
    · rw [mem_sphere, hdiv, show p = c • (c⁻¹ • p) by rw [smul_inv_smul₀ hc.ne'],
        dist_smul_pos hc, mem_sphere.mp hqz]
    · have hx_fr : c⁻¹ • x ∈ frontier K := by
        rw [← himg, ← H.image_frontier] at hxfr
        rcases hxfr with ⟨q, hq, rfl⟩
        change c⁻¹ • (c • q) ∈ frontier K
        rwa [inv_smul_smul₀ hc.ne']
      rw [mem_closedBall, hdiv, show x = c • (c⁻¹ • x) by rw [smul_inv_smul₀ hc.ne'],
        dist_smul_pos hc]
      exact mul_le_mul_of_nonneg_left (mem_closedBall.mp (hUsub ⟨hxU, hx_fr⟩)) hc.le

/-- Positive homothety scaling law for $\lambda$-convex bodies: for $c > 0$, $c \cdot K$ is a
$(\lambda / c)$-convex body if and only if $K$ is a $\lambda$-convex body. -/
theorem isLambdaConvexBody_smul_pos {n : ℕ} {c : ℝ} (hc : 0 < c) {lam : ℝ}
    {K : Set (EuclideanSpace ℝ (Fin n))} :
    IsLambdaConvexBody (lam / c) (c • K) ↔ IsLambdaConvexBody lam K := by
  refine ⟨fun h ↦ ?_, isLambdaConvexBody_smul_pos_imp hc⟩
  have h1 := isLambdaConvexBody_smul_pos_imp (inv_pos.mpr hc) h
  rwa [div_inv_eq_mul, div_mul_cancel₀ _ hc.ne', inv_smul_smul₀ hc.ne'] at h1

private lemma isLambdaPolytope_smul_pos_imp {n : ℕ} {c : ℝ} (hc : 0 < c) {lam : ℝ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsLambdaPolytope lam K) :
    IsLambdaPolytope (lam / c) (c • K) := by
  classical
  rcases hK with ⟨hbody, S, hS, rfl⟩
  have hdiv : 1 / (lam / c) = c * (1 / lam) := by rw [one_div_div, div_eq_mul_one_div]
  refine ⟨(isLambdaConvexBody_smul_pos hc).mpr hbody, S.image (c • ·), hS.image _, ?_⟩
  ext y
  simp only [mem_smul_set_iff_inv_smul_mem₀ hc.ne', mem_iInter, Finset.mem_image]
  refine ⟨fun hy w ⟨z, hz, hzw⟩ ↦ ?_, fun hy z hz ↦ ?_⟩
  · subst hzw
    have hmem : y ∈ c • Metric.closedBall z (1 / lam) := by
      rw [mem_smul_set_iff_inv_smul_mem₀ hc.ne']; exact hy z hz
    rwa [smul_closedBall_pos hc, ← hdiv] at hmem
  · have hmem : y ∈ Metric.closedBall (c • z) (1 / (lam / c)) := hy (c • z) ⟨z, hz, rfl⟩
    rw [hdiv, ← smul_closedBall_pos hc, mem_smul_set_iff_inv_smul_mem₀ hc.ne'] at hmem
    exact hmem

/-- Positive homothety scaling law for $\lambda$-convex polytopes: for $c > 0$, $c \cdot K$ is a
$(\lambda / c)$-convex polytope if and only if $K$ is a $\lambda$-convex polytope. -/
theorem isLambdaPolytope_smul_pos {n : ℕ} {c : ℝ} (hc : 0 < c) {lam : ℝ}
    {K : Set (EuclideanSpace ℝ (Fin n))} :
    IsLambdaPolytope (lam / c) (c • K) ↔ IsLambdaPolytope lam K := by
  refine ⟨fun h ↦ ?_, isLambdaPolytope_smul_pos_imp hc⟩
  have h1 := isLambdaPolytope_smul_pos_imp (inv_pos.mpr hc) h
  rwa [div_inv_eq_mul, div_mul_cancel₀ _ hc.ne', inv_smul_smul₀ hc.ne'] at h1

private lemma isLambdaLens_smul_pos_imp {n : ℕ} {c : ℝ} (hc : 0 < c) {lam : ℝ}
    {L : Set (EuclideanSpace ℝ (Fin n))} (hL : IsLambdaLens lam L) :
    IsLambdaLens (lam / c) (c • L) := by
  rcases hL with ⟨hbody, z₁, z₂, rfl⟩
  have hdiv : 1 / (lam / c) = c * (1 / lam) := by rw [one_div_div, div_eq_mul_one_div]
  refine ⟨(isLambdaConvexBody_smul_pos hc).mpr hbody, c • z₁, c • z₂, ?_⟩
  rw [← image_smul, image_inter (smul_right_injective _ hc.ne'), image_smul, image_smul,
    smul_closedBall_pos hc, smul_closedBall_pos hc, hdiv]

/-- Positive homothety scaling law for $\lambda$-convex lenses: for $c > 0$, $c \cdot L$ is a
$(\lambda / c)$-convex lens if and only if $L$ is a $\lambda$-convex lens. -/
theorem isLambdaLens_smul_pos {n : ℕ} {c : ℝ} (hc : 0 < c) {lam : ℝ}
    {L : Set (EuclideanSpace ℝ (Fin n))} :
    IsLambdaLens (lam / c) (c • L) ↔ IsLambdaLens lam L := by
  refine ⟨fun h ↦ ?_, isLambdaLens_smul_pos_imp hc⟩
  have h1 := isLambdaLens_smul_pos_imp (inv_pos.mpr hc) h
  rwa [div_inv_eq_mul, div_mul_cancel₀ _ hc.ne', inv_smul_smul₀ hc.ne'] at h1

/-- Positive homothety scaling of `Convex.euclideanLens`. -/
theorem euclideanLens_smul_pos {n : ℕ} {c : ℝ} (hc : 0 < c) (lam : ℝ)
    (o : EuclideanSpace ℝ (Fin n)) (e : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (r : ℝ) :
    c • euclideanLens lam o e r = euclideanLens (lam / c) (c • o) e (c * r) := by
  have hdiv : 1 / (lam / c) = c * (1 / lam) := by rw [one_div_div, div_eq_mul_one_div]
  rw [euclideanLens_def, euclideanLens_def, ← image_smul,
    image_inter (smul_right_injective _ hc.ne'), image_smul, image_smul,
    smul_closedBall_pos hc, smul_closedBall_pos hc, hdiv, smul_add, smul_sub, smul_smul,
    mul_sub]

private lemma inradius_smul_pos_le {n : ℕ} {c : ℝ} (hc : 0 < c)
    (K : Set (EuclideanSpace ℝ (Fin n))) :
    SpaceForm.inradius (c • K) ≤ c * SpaceForm.inradius K := by
  set Sc := {r : ℝ | 0 ≤ r ∧ ∃ x, Metric.closedBall x r ⊆ c • K}
  set S := {s : ℝ | 0 ≤ s ∧ ∃ y, Metric.closedBall y s ⊆ K}
  have hmem : ∀ r ∈ Sc, c⁻¹ * r ∈ S := fun r ⟨hr, x, hx⟩ ↦
    ⟨mul_nonneg (inv_nonneg.mpr hc.le) hr, c⁻¹ • x, fun y hy ↦ by
      have h1 := smul_mem_smul_set (a := c) hy
      rw [smul_closedBall_pos hc, smul_inv_smul₀ hc.ne', mul_inv_cancel_left₀ hc.ne'] at h1
      have h2 := hx h1
      rwa [smul_mem_smul_set_iff₀ hc.ne'] at h2⟩
  have hmem' : ∀ s ∈ S, c * s ∈ Sc := fun s ⟨hs, y, hy⟩ ↦
    ⟨mul_nonneg hc.le hs, c • y, by rw [← smul_closedBall_pos hc]; exact smul_set_mono hy⟩
  rcases Sc.eq_empty_or_nonempty with hSc | hSc
  · rw [SpaceForm.inradius_def, show {r : ℝ | 0 ≤ r ∧ ∃ x, Metric.closedBall x r ⊆ c • K} = Sc
        from rfl, hSc, Real.sSup_empty]
    exact mul_nonneg hc.le (SpaceForm.inradius_nonneg K)
  · by_cases hbdd : BddAbove S
    · rw [SpaceForm.inradius_def, SpaceForm.inradius_def]
      refine csSup_le hSc fun r hr ↦ ?_
      exact (inv_mul_le_iff₀ hc).mp (le_csSup hbdd (hmem r hr))
    · have hnb : ¬ BddAbove Sc := fun ⟨M, hM⟩ ↦ hbdd ⟨c⁻¹ * M, fun s hs ↦
        (le_inv_mul_iff₀ hc).mpr (hM (hmem' s hs))⟩
      rw [SpaceForm.inradius_def, SpaceForm.inradius_def, Real.sSup_of_not_bddAbove hnb,
        Real.sSup_of_not_bddAbove hbdd, mul_zero]

/-- Positive homothety scaling of `SpaceForm.inradius`: `inradius (c • K) = c * inradius K` for
$c > 0$. -/
theorem inradius_smul_pos {n : ℕ} {c : ℝ} (hc : 0 < c)
    (K : Set (EuclideanSpace ℝ (Fin n))) :
    SpaceForm.inradius (c • K) = c * SpaceForm.inradius K := by
  refine le_antisymm (inradius_smul_pos_le hc K) ?_
  have h1 := inradius_smul_pos_le (inv_pos.mpr hc) (c • K)
  rw [inv_smul_smul₀ hc.ne'] at h1
  exact (le_inv_mul_iff₀ hc).mp h1

end ScalingAndIsometry

/-! ### Section 3: Inradius bounds, equality rigidity, and canonical lens classification -/

section CanonicalLenses

private lemma ne_zero_of_sphere {E : Type*} [NormedAddCommGroup E] (u : sphere (0 : E) 1) :
    (u : E) ≠ 0 := fun h ↦ by
  have h1 := norm_eq_of_mem_sphere u
  simp [h] at h1

private def translateIso {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n) := IsometryEquiv.addLeft v

private lemma translateIso_apply {n : ℕ} (v x : EuclideanSpace ℝ (Fin n)) :
    translateIso v x = v + x := rfl

private lemma bddAbove_inradius_euclidean {n : ℕ} (hn : 1 ≤ n)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) :
    BddAbove {r : ℝ | 0 ≤ r ∧ ∃ x : EuclideanSpace ℝ (Fin n), closedBall x r ⊆ K} := by
  obtain ⟨R, hR_pos, hKR⟩ := hK.isBounded.exists_pos_norm_le
  let z₀ : EuclideanSpace ℝ (Fin n) := (R + 1) • EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
  have hz₀ : z₀ ∉ K := fun hmem ↦ by
    have h1 := hKR z₀ hmem
    have h2 : ‖z₀‖ = R + 1 := by
      simp [z₀, norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ R + 1)]
    linarith
  exact SpaceForm.bddAbove_inradius_set_of_ne_univ hK.isBounded hz₀

/-- For $n \ge 1$, every compact set $K \subseteq \mathbb{R}^n$ with nonempty interior has positive
inradius and admits an inscribed closed ball $\overline{B}(o, r(K)) \subseteq K$. -/
theorem exists_inscribed_ball_euclidean {n : ℕ} (hn : 1 ≤ n)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) (hint : (interior K).Nonempty) :
    0 < SpaceForm.inradius K ∧
      ∃ o ∈ K, closedBall o (SpaceForm.inradius K) ⊆ K := by
  obtain ⟨x₀, hx₀⟩ := hint
  obtain ⟨r₀, hr₀, hball₀⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hx₀)
  have hbdd := bddAbove_inradius_euclidean hn hK
  have hr_pos : 0 < SpaceForm.inradius K :=
    lt_of_lt_of_le hr₀ (SpaceForm.le_inradius_of_closedBall_subset hr₀.le hball₀ hbdd)
  have hcl : ∀ o : EuclideanSpace ℝ (Fin n),
      closure (ball o (SpaceForm.inradius K)) = closedBall o (SpaceForm.inradius K) :=
    fun o ↦ closure_ball o hr_pos.ne'
  exact ⟨hr_pos, SpaceForm.exists_inscribed_ball hK ⟨x₀, interior_subset hx₀⟩ hcl⟩

/-- Every $\lambda$-convex body in $\mathbb{R}^n$ ($n \ge 1$) has strictly positive inradius. -/
theorem inradius_pos_of_isLambdaConvexBody {n : ℕ} (hn : 1 ≤ n) {lam : ℝ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsLambdaConvexBody lam K) :
    0 < SpaceForm.inradius K :=
  (exists_inscribed_ball_euclidean hn hK.1 hK.2.2.1).1

private lemma frontier_nonempty_of_isLambdaConvexBody {n : ℕ} (hn : 1 ≤ n) {lam : ℝ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsLambdaConvexBody lam K) :
    (frontier K).Nonempty := by
  obtain ⟨hr_pos, o, -, hball⟩ := exists_inscribed_ball_euclidean hn hK.1 hK.2.2.1
  let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
  have he : ‖e‖ = 1 := by simp [e]
  have h0_int : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior ((translateIso (-o)) '' K) := by
    rw [show (0 : EuclideanSpace ℝ (Fin n)) = translateIso (-o) o by simp [translateIso_apply],
      ← isometryEquiv_image_interior]
    exact mem_image_of_mem _ (interior_mono hball
      (mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds o hr_pos)))
  have hK0 := range_radialBoundaryMap (hK.1.image (translateIso (-o)).continuous)
    (hK.2.1.translate (-o)) h0_int
  have hne_fr : (frontier ((translateIso (-o)) '' K)).Nonempty := by
    rw [← hK0]
    exact ⟨radialBoundaryMap _ ⟨e, mem_sphere_zero_iff_norm.mpr he⟩, mem_range_self _⟩
  rw [← isometryEquiv_image_frontier] at hne_fr
  exact hne_fr.of_image

/-- Every $\lambda$-convex body $K \subseteq \mathbb{R}^n$ ($n \ge 2$, $\lambda > 0$) satisfies
$r(K) \le 1 / \lambda$. -/
theorem inradius_le_one_div_of_isLambdaConvexBody {n : ℕ} (hn : 2 ≤ n) {lam : ℝ} (hlam : 0 < lam)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsLambdaConvexBody lam K) :
    SpaceForm.inradius K ≤ 1 / lam := by
  obtain ⟨hr_pos, o, -, hball⟩ := exists_inscribed_ball_euclidean (by omega) hK.1 hK.2.2.1
  obtain ⟨p, hp⟩ := frontier_nonempty_of_isLambdaConvexBody (by omega) hK
  obtain ⟨z, -, hKz⟩ := hK.isGloballyLambdaConvex hn hlam p hp
  have hsub : closedBall o (SpaceForm.inradius K) ⊆ closedBall z (1 / lam) := hball.trans hKz
  let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
  have he : ‖e‖ = 1 := by simp [e]
  by_contra hgt
  push Not at hgt
  have hp1 : dist (o + SpaceForm.inradius K • e) z ≤ 1 / lam :=
    hsub (by rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hr_pos.le, he, mul_one])
  have hp2 : dist (o - SpaceForm.inradius K • e) z ≤ 1 / lam :=
    hsub (by rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg hr_pos.le, he, mul_one])
  have htri := dist_triangle (o + SpaceForm.inradius K • e) z (o - SpaceForm.inradius K • e)
  rw [dist_comm z, dist_eq_norm,
    show o + SpaceForm.inradius K • e - (o - SpaceForm.inradius K • e) =
      (2 * SpaceForm.inradius K) • e by module,
    norm_smul, Real.norm_of_nonneg (by positivity), he, mul_one] at htri
  linarith

private lemma eq_closedBall_of_closedBall_subset {n : ℕ} (hn : 2 ≤ n) {lam : ℝ} (hlam : 0 < lam)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsLambdaConvexBody lam K)
    {o : EuclideanSpace ℝ (Fin n)} (hball : closedBall o (1 / lam) ⊆ K) :
    K = closedBall o (1 / lam) := by
  let E := EuclideanSpace ℝ (Fin n)
  set R : ℝ := 1 / lam
  have hR : 0 < R := one_div_pos.mpr hlam
  have hglob := hK.isGloballyLambdaConvex hn hlam
  refine Subset.antisymm (fun x hx ↦ ?_) hball
  by_contra hxB
  have hx_norm : R < ‖x - o‖ := by simpa [mem_closedBall, dist_eq_norm] using hxB
  have hK0_cpt : IsCompact ((translateIso (-o)) '' K) := hK.1.image (translateIso (-o)).continuous
  have hK0_conv : Convex ℝ ((translateIso (-o)) '' K) := hK.2.1.translate (-o)
  have h0_int : (0 : E) ∈ interior ((translateIso (-o)) '' K) := by
    rw [show (0 : E) = translateIso (-o) o by simp [translateIso_apply],
      ← isometryEquiv_image_interior]
    exact mem_image_of_mem _ (interior_mono hball
      (mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds o hR)))
  have hne : x - o ≠ 0 := norm_pos_iff.mp (hR.trans hx_norm)
  let u : sphere (0 : E) 1 := ⟨‖x - o‖⁻¹ • (x - o), by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]⟩
  have hfr0 : radialBoundaryMap ((translateIso (-o)) '' K) u ∈
      frontier ((translateIso (-o)) '' K) := by
    rw [← range_radialBoundaryMap hK0_cpt hK0_conv h0_int]; exact mem_range_self u
  set ρ := radialFun ((translateIso (-o)) '' K) (u : E)
  have hρ_ge : ‖x - o‖ ≤ ρ := le_csSup (bddAbove_radialSet hK0_cpt (ne_zero_of_sphere u))
    ⟨norm_nonneg _, x, hx, by
      change (-o) + x = ‖x - o‖ • (‖x - o‖⁻¹ • (x - o))
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hne), one_smul]; abel⟩
  let p : E := o + ρ • (u : E)
  have hp_fr : p ∈ frontier K := by
    rw [← isometryEquiv_image_frontier] at hfr0
    rcases hfr0 with ⟨q, hq, hqp⟩
    have h1 : (-o) + q = ρ • (u : E) := hqp
    have : q = p := by calc q = o + ((-o) + q) := by abel
      _ = p := by rw [h1]
    rwa [← this]
  obtain ⟨z, hpz, hKz⟩ := hglob p hp_fr
  have hzo : z = o := by
    by_contra hne_zo
    have hnorm_pos : 0 < ‖z - o‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne_zo)
    let w : E := o - (R / ‖z - o‖) • (z - o)
    have hwB : w ∈ closedBall o R := by
      rw [mem_closedBall, dist_eq_norm, show w - o = -((R / ‖z - o‖) • (z - o)) by simp [w],
        norm_neg, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hnorm_pos.ne']
    have hwz : dist w z ≤ R := hKz (hball hwB)
    rw [dist_eq_norm, show w - z = -((1 + R / ‖z - o‖) • (z - o)) by simp only [w]; module,
      norm_neg, norm_smul, Real.norm_of_nonneg (by positivity), add_mul, one_mul,
      div_mul_cancel₀ _ hnorm_pos.ne'] at hwz
    linarith
  have hpo : dist p o = R := by rw [← hzo]; exact mem_sphere.mp hpz
  rw [dist_eq_norm, show p - o = ρ • (u : E) by simp [p], norm_smul,
    Real.norm_of_nonneg (radialFun_nonneg _ _), norm_eq_of_mem_sphere u, mul_one] at hpo
  linarith

/-- Every closed ball of radius $1 / \lambda$ ($\lambda > 0$) in $\mathbb{R}^n$ is a
$\lambda$-convex lens. -/
theorem isLambdaLens_closedBall {n : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (o : EuclideanSpace ℝ (Fin n)) :
    IsLambdaLens lam (Metric.closedBall o (1 / lam)) := by
  have hR : 0 < 1 / lam := one_div_pos.mpr hlam
  exact ⟨⟨isCompact_closedBall o (1 / lam), convex_closedBall o (1 / lam),
      ⟨o, by rw [interior_closedBall o hR.ne']; exact mem_ball_self hR⟩,
      isLocallyLambdaConvex_closedBall o hlam⟩,
    o, o, (inter_self _).symm⟩

/-- The canonical Euclidean lens `euclideanLens lam o e r` is a $\lambda$-convex lens whenever
$\lambda > 0$ and $0 < r \le 1 / \lambda$. -/
theorem isLambdaLens_euclideanLens {n : ℕ} {lam r : ℝ} (hlam : 0 < lam)
    (hr0 : 0 < r) (hr : r ≤ 1 / lam) (o : EuclideanSpace ℝ (Fin n))
    (e : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    IsLambdaLens lam (euclideanLens lam o e r) := by
  classical
  set R : ℝ := 1 / lam
  have hR : 0 < R := one_div_pos.mpr hlam
  set z₁ := o + (R - r) • (e : EuclideanSpace ℝ (Fin n))
  set z₂ := o - (R - r) • (e : EuclideanSpace ℝ (Fin n))
  have hbi : euclideanLens lam o e r = ⋂ z ∈ ({z₁, z₂} : Finset _), Metric.closedBall z R := by
    rw [euclideanLens_def]; ext x; simp [z₁, z₂, R]
  have hint : (interior (euclideanLens lam o e r)).Nonempty := by
    refine ⟨o, ?_⟩
    rw [euclideanLens_def, interior_inter, interior_closedBall z₁ hR.ne',
      interior_closedBall z₂ hR.ne']
    have hnorm : ‖(R - r) • (e : EuclideanSpace ℝ (Fin n))‖ = R - r := by
      rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hr), norm_eq_of_mem_sphere e, mul_one]
    exact ⟨by rw [mem_ball, dist_eq_norm, show o - z₁ = -((R - r) • (e : EuclideanSpace ℝ (Fin n)))
        by simp only [z₁]; abel, norm_neg, hnorm]; linarith,
      by rw [mem_ball, dist_eq_norm, show o - z₂ = (R - r) • (e : EuclideanSpace ℝ (Fin n))
        by simp only [z₂]; abel, hnorm]; linarith⟩
  have hpoly := isLambdaPolytope_biInter_closedBall hlam (Finset.insert_nonempty z₁ {z₂})
    (hbi ▸ hint)
  exact ⟨hbi.symm ▸ hpoly.1, z₁, z₂, rfl⟩

/-- The closed ball $\overline{B}(o, r)$ is contained in `euclideanLens lam o e r` whenever
$r \le 1 / \lambda$. -/
theorem closedBall_subset_euclideanLens {n : ℕ} {lam r : ℝ} (hr : r ≤ 1 / lam)
    (o : EuclideanSpace ℝ (Fin n)) (e : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    Metric.closedBall o r ⊆ euclideanLens lam o e r := by
  intro x hx
  have hxo : ‖x - o‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using hx
  have hshift : ‖(1 / lam - r) • (e : EuclideanSpace ℝ (Fin n))‖ = 1 / lam - r := by
    rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hr), norm_eq_of_mem_sphere e, mul_one]
  rw [mem_euclideanLens, dist_eq_norm, dist_eq_norm]
  refine ⟨?_, ?_⟩
  · rw [show x - (o + (1 / lam - r) • (e : EuclideanSpace ℝ (Fin n))) =
      (x - o) - (1 / lam - r) • (e : EuclideanSpace ℝ (Fin n)) by abel]
    exact (norm_sub_le _ _).trans (by linarith)
  · rw [show x - (o - (1 / lam - r) • (e : EuclideanSpace ℝ (Fin n))) =
      (x - o) + (1 / lam - r) • (e : EuclideanSpace ℝ (Fin n)) by abel]
    exact (norm_add_le _ _).trans (by linarith)

/-- The inradius of `euclideanLens lam o e r` equals `r` for $n \ge 1$, $\lambda > 0$, and
$0 < r \le 1 / \lambda$. -/
theorem inradius_euclideanLens {n : ℕ} (hn : 1 ≤ n) {lam r : ℝ} (hlam : 0 < lam)
    (hr0 : 0 < r) (hr : r ≤ 1 / lam) (o : EuclideanSpace ℝ (Fin n))
    (e : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    SpaceForm.inradius (euclideanLens lam o e r) = r := by
  have hL_lens := isLambdaLens_euclideanLens hlam hr0 hr o e
  have hbdd := bddAbove_inradius_euclidean hn hL_lens.1.1
  refine le_antisymm ?_ (SpaceForm.le_inradius_of_closedBall_subset hr0.le
    (closedBall_subset_euclideanLens hr o e) hbdd)
  rw [SpaceForm.inradius_def]
  refine csSup_le ⟨r, hr0.le, o, closedBall_subset_euclideanLens hr o e⟩ ?_
  rintro s ⟨hs0, x, hxs⟩
  let E := EuclideanSpace ℝ (Fin n)
  set R : ℝ := 1 / lam
  have hxs1 : x + s • (e : E) ∈ closedBall x s := by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hs0, norm_eq_of_mem_sphere e, mul_one]
  have hxs2 : x - s • (e : E) ∈ closedBall x s := by
    rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg hs0, norm_eq_of_mem_sphere e, mul_one]
  have hmem1 : ‖(x - o) + (s + (R - r)) • (e : E)‖ ≤ R := by
    have h := (mem_euclideanLens.mp (hxs hxs1)).2
    rw [dist_eq_norm] at h
    rwa [show x + s • (e : E) - (o - (R - r) • (e : E)) =
      (x - o) + (s + (R - r)) • (e : E) by module] at h
  have hmem2 : ‖(x - o) - (s + (R - r)) • (e : E)‖ ≤ R := by
    have h := (mem_euclideanLens.mp (hxs hxs2)).1
    rw [dist_eq_norm] at h
    rwa [show x - s • (e : E) - (o + (R - r) • (e : E)) =
      (x - o) - (s + (R - r)) • (e : E) by module] at h
  have hin1 : ⟪x - o, (e : E)⟫ + s + (R - r) ≤ R := by
    have hcs := real_inner_le_norm ((x - o) + (s + (R - r)) • (e : E)) (e : E)
    rw [norm_eq_of_mem_sphere e, mul_one, inner_add_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere e, one_pow, mul_one] at hcs
    linarith
  have hin2 : -⟪x - o, (e : E)⟫ + s + (R - r) ≤ R := by
    have hcs := real_inner_le_norm ((x - o) - (s + (R - r)) • (e : E)) (-(e : E))
    rw [norm_neg, norm_eq_of_mem_sphere e, mul_one, inner_neg_right, inner_sub_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere e, one_pow,
      mul_one] at hcs
    linarith
  linarith

/-- For $n \ge 2$ and $\lambda > 0$, a $\lambda$-convex body $K \subseteq \mathbb{R}^n$ satisfies
$r(K) = 1 / \lambda$ if and only if $K = \overline{B}(o, 1 / \lambda)$ for some
$o \in \mathbb{R}^n$. -/
theorem inradius_eq_one_div_iff_exists_closedBall {n : ℕ} (hn : 2 ≤ n) {lam : ℝ} (hlam : 0 < lam)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsLambdaConvexBody lam K) :
    SpaceForm.inradius K = 1 / lam ↔
      ∃ o : EuclideanSpace ℝ (Fin n), K = Metric.closedBall o (1 / lam) := by
  constructor
  · intro heq
    obtain ⟨_, o, -, hball⟩ := exists_inscribed_ball_euclidean (by omega) hK.1 hK.2.2.1
    exact ⟨o, eq_closedBall_of_closedBall_subset hn hlam hK (heq ▸ hball)⟩
  · rintro ⟨o, rfl⟩
    let e₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
      ⟨EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ), by simp⟩
    have heq : Metric.closedBall o (1 / lam) = euclideanLens lam o e₀ (1 / lam) := by
      rw [euclideanLens_def, sub_self, zero_smul, add_zero, sub_zero, inter_self]
    rw [heq]
    exact inradius_euclideanLens (by omega) hlam (one_div_pos.mpr hlam) le_rfl o e₀

/-- For $n \ge 1$ and $\lambda > 0$, a subset $L \subseteq \mathbb{R}^n$ is a $\lambda$-convex lens
if and only if $L = L_\lambda(o, e, r)$ for some center $o$, unit axis $e$, and
$r \in (0, 1 / \lambda]$. -/
theorem isLambdaLens_iff_exists_euclideanLens {n : ℕ} (hn : 1 ≤ n) {lam : ℝ}
    (hlam : 0 < lam) {L : Set (EuclideanSpace ℝ (Fin n))} :
    IsLambdaLens lam L ↔
      ∃ (o : EuclideanSpace ℝ (Fin n)) (e : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
        (r : ℝ), 0 < r ∧ r ≤ 1 / lam ∧ L = euclideanLens lam o e r := by
  constructor
  · rintro ⟨hbody, z₁, z₂, hEq⟩
    set R : ℝ := 1 / lam
    have hR : 0 < R := one_div_pos.mpr hlam
    set o : EuclideanSpace ℝ (Fin n) := (1 / 2 : ℝ) • (z₁ + z₂)
    set d : EuclideanSpace ℝ (Fin n) := (1 / 2 : ℝ) • (z₁ - z₂)
    have hz₁ : z₁ = o + d := by simp only [o, d]; module
    have hz₂ : z₂ = o - d := by simp only [o, d]; module
    have hd_lt : ‖d‖ < R := by
      obtain ⟨x₀, hx₀⟩ := hbody.2.2.1
      rw [hEq, interior_inter, interior_closedBall z₁ hR.ne',
        interior_closedBall z₂ hR.ne'] at hx₀
      have htri := dist_triangle z₁ x₀ z₂
      rw [dist_comm z₁ x₀, dist_eq_norm, show z₁ - z₂ = (2 : ℝ) • d by simp only [d]; module,
        norm_smul, Real.norm_of_nonneg two_pos.le] at htri
      linarith [mem_ball.mp hx₀.1, mem_ball.mp hx₀.2]
    set r : ℝ := R - ‖d‖
    have hr0 : 0 < r := sub_pos.mpr hd_lt
    have hr : r ≤ R := sub_le_self R (norm_nonneg d)
    by_cases hd0 : d = 0
    · let e : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
        ⟨EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ), by simp⟩
      refine ⟨o, e, r, hr0, hr, ?_⟩
      have hRr : R - r = 0 := by simp [r, hd0]
      rw [hEq, euclideanLens_def, hz₁, hz₂, hd0, hRr, zero_smul]
    · have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd0
      let e : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
        ⟨‖d‖⁻¹ • d, by
          rw [mem_sphere_zero_iff_norm, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.mpr hd_pos.le), inv_mul_cancel₀ hd_pos.ne']⟩
      refine ⟨o, e, r, hr0, hr, ?_⟩
      have hRr : (R - r) • (e : EuclideanSpace ℝ (Fin n)) = d := by
        change (R - (R - ‖d‖)) • (‖d‖⁻¹ • d) = d
        rw [sub_sub_cancel, smul_smul, mul_inv_cancel₀ hd_pos.ne', one_smul]
      rw [hEq, euclideanLens_def, hz₁, hz₂, hRr]
  · rintro ⟨o, e, r, hr0, hr, rfl⟩
    exact isLambdaLens_euclideanLens hlam hr0 hr o e

/-- Canonical representation of any $\lambda$-convex lens $L \subseteq \mathbb{R}^n$ ($n \ge 1$,
$\lambda > 0$) in terms of its own inradius $r(L) \in (0, 1 / \lambda]$. -/
theorem exists_euclideanLens_of_isLambdaLens {n : ℕ} (hn : 1 ≤ n) {lam : ℝ}
    (hlam : 0 < lam) {L : Set (EuclideanSpace ℝ (Fin n))} (hL : IsLambdaLens lam L) :
    0 < SpaceForm.inradius L ∧ SpaceForm.inradius L ≤ 1 / lam ∧
      ∃ (o : EuclideanSpace ℝ (Fin n)) (e : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1),
        L = euclideanLens lam o e (SpaceForm.inradius L) := by
  obtain ⟨o, e, r, hr0, hr, hEq⟩ := (isLambdaLens_iff_exists_euclideanLens hn hlam).mp hL
  have hinr : SpaceForm.inradius L = r := hEq ▸ inradius_euclideanLens hn hlam hr0 hr o e
  exact ⟨hinr ▸ hr0, hinr ▸ hr, o, e, hinr ▸ hEq⟩

/-- Every $\lambda$-convex lens $L \subseteq \mathbb{R}^n$ ($n \ge 1$, $\lambda > 0$) is isometric
to the origin-centered canonical lens $L_\lambda(0, e_0, r(L))$ along any unit axis $e_0$. -/
theorem exists_isometryEquiv_euclideanLens_of_isLambdaLens {n : ℕ} (hn : 1 ≤ n) {lam : ℝ}
    (hlam : 0 < lam) {L : Set (EuclideanSpace ℝ (Fin n))} (hL : IsLambdaLens lam L)
    (e₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ∃ Φ : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n),
      L = Φ '' euclideanLens lam 0 e₀ (SpaceForm.inradius L) := by
  let E := EuclideanSpace ℝ (Fin n)
  obtain ⟨_, _, o, e, hEq⟩ := exists_euclideanLens_of_isLambdaLens hn hlam hL
  set r := SpaceForm.inradius L
  let R : E ≃ₗᵢ[ℝ] E := Submodule.reflection (ℝ ∙ ((e₀ : E) - (e : E)))ᗮ
  have hRe : R (e₀ : E) = (e : E) :=
    Submodule.reflection_sub (by rw [norm_eq_of_mem_sphere, norm_eq_of_mem_sphere])
  let Φ : E ≃ᵢ E := R.toIsometryEquiv.trans (translateIso o)
  refine ⟨Φ, ?_⟩
  rw [hEq, show ⇑Φ = ⇑(translateIso o) ∘ ⇑R.toIsometryEquiv from rfl, image_comp,
    euclideanLens_def]
  change closedBall (o + (1 / lam - r) • (e : E)) (1 / lam) ∩
      closedBall (o - (1 / lam - r) • (e : E)) (1 / lam) =
    ⇑(translateIso o) '' (⇑R.toIsometryEquiv ''
      (closedBall (0 + (1 / lam - r) • (e₀ : E)) (1 / lam) ∩
        closedBall (0 - (1 / lam - r) • (e₀ : E)) (1 / lam)))
  rw [image_inter R.toIsometryEquiv.injective,
    isometryEquiv_image_closedBall, isometryEquiv_image_closedBall]
  have h1 : R.toIsometryEquiv (0 + (1 / lam - r) • (e₀ : E)) = 0 + (1 / lam - r) • (e : E) := by
    change R (0 + (1 / lam - r) • (e₀ : E)) = 0 + (1 / lam - r) • (e : E)
    rw [zero_add, zero_add, map_smul, hRe]
  have h2 : R.toIsometryEquiv (0 - (1 / lam - r) • (e₀ : E)) = 0 - (1 / lam - r) • (e : E) := by
    change R (0 - (1 / lam - r) • (e₀ : E)) = 0 - (1 / lam - r) • (e : E)
    rw [zero_sub, zero_sub, map_neg, map_smul, hRe]
  rw [h1, h2, image_inter (translateIso o).injective,
    isometryEquiv_image_closedBall, isometryEquiv_image_closedBall]
  simp [translateIso_apply, sub_eq_add_neg]

end CanonicalLenses

end Convex

end
