/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.EllipsoidGeometry
public import TauCeti.Geometry.Manifold.Orientation.Cover.Smooth
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Pullback

import TauCeti.Geometry.Manifold.Riemannian.Gradient.Isometry
import TauCeti.Geometry.Manifold.Riemannian.Lichnerowicz.Basic
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Isometry
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.WithMetric
import TauCeti.Geometry.Sphere.Connected

/-!
# Orientation Double Cover Spectrum and Unoriented Lichnerowicz Estimate

This module equips the orientation double cover `OrientationCover I M` of a smooth Riemannian
manifold `(M, g)` with its pullback Riemannian metric `orientationCoverMetric I M`, proves the
two-sheeted volume pushforward law `π_* vol_W = 2 • vol_M`, establishes covering monotonicity of
both `firstLaplaceEigenvalue` and all variational Courant–Fischer eigenvalues `laplaceEigenvalue`,
and removes the orientability hypothesis from the Lichnerowicz first-eigenvalue bound:

1. **Pullback metric, projection, and deck isometry**:
   `orientationCoverMetric`, `OrientationCoverWithMetric`, `orientationCoverProj`,
   `isLocalRiemannianIsometry_orientationCoverProj`, `orientationCoverOrientation`, and
   `orientationCoverDeckIsometry`.
2. **Two-sheeted covering volume and integral identities**:
   `measure_map_orientationCoverProj_riemannianVolume` and `integral_comp_orientationCoverProj`.
3. **Covering eigenvalue monotonicity**:
   `firstLaplaceEigenvalue_orientationCover_le` and `laplaceEigenvalue_orientationCover_le`.
4. **Unoriented Lichnerowicz first-eigenvalue estimate**:
   `firstLaplaceEigenvalue_ge_of_ricciTensor_ge`, `laplaceEigenvalue_one_ge_of_ricciTensor_ge`,
   and `lichnerowicz_firstLaplaceEigenvalue_unoriented`.
5. **Sphere and orientation-cover witnesses**:
   `unitSphereTwo_orientationCover_witness`.

## Main declarations

* `TauCeti.Manifold.orientationCoverMetric`, `TauCeti.Manifold.OrientationCoverWithMetric`,
  `TauCeti.Manifold.orientationCoverProj`,
  `TauCeti.Manifold.isLocalRiemannianIsometry_orientationCoverProj`,
  `TauCeti.Manifold.orientationCoverOrientation`,
  `TauCeti.Manifold.orientationCoverDeckIsometry`.
* `TauCeti.Manifold.measure_map_orientationCoverProj_riemannianVolume`,
  `TauCeti.Manifold.integral_comp_orientationCoverProj`.
* `TauCeti.Manifold.firstLaplaceEigenvalue_orientationCover_le`,
  `TauCeti.Manifold.laplaceEigenvalue_orientationCover_le`.
* `TauCeti.Manifold.firstLaplaceEigenvalue_ge_of_ricciTensor_ge`,
  `TauCeti.Manifold.laplaceEigenvalue_one_ge_of_ricciTensor_ge`,
  `TauCeti.Manifold.lichnerowicz_firstLaplaceEigenvalue_unoriented`.
* `TauCeti.Manifold.unitSphereTwo_orientationCover_witness`.

## References

* Anandateertha Mangasuli, Aditya Tiwari, *On the eigenvalues of the Laplacian on ellipsoids
  obtained as perturbation of unit sphere*, arXiv:2201.07015 (2022) (source licensed under CC0
  1.0).
-/

@[expose] public section

noncomputable section

open Bundle CovariantDerivative Filter Function Manifold MeasureTheory Metric Module Set Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal RealInnerProductSpace TauCeti

namespace TauCeti.Manifold

/-! ### 1. Pullback Metric, Projection, and Deck Isometry on the Orientation Double Cover -/

section OrientationCoverMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Smooth pullback Riemannian metric on `OrientationCover I M` induced along the two-sheeted
covering projection `VectorBundleOrientationCover.proj : OrientationCover I M → M`. -/
def orientationCoverMetric :
    ContMDiffRiemannianMetric I ∞ E (fun y : OrientationCover I M ↦ TangentSpace I y) :=
  (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)).pullback
    VectorBundleOrientationCover.proj
    (OrientationCover.contMDiff_proj (I := I) (M := M) (n := (∞ : ℕ∞ω) + 1))
    fun y ↦ ((OrientationCover.isLocalDiffeomorph_proj (I := I) (M := M)
      (n := (∞ : ℕ∞ω))).isInvertible_mfderiv (by simp) y).injective

/-- Definitional expansion of `orientationCoverMetric`. -/
theorem orientationCoverMetric_def :
    orientationCoverMetric I M =
      (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
        (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)).pullback
        VectorBundleOrientationCover.proj
        (OrientationCover.contMDiff_proj (I := I) (M := M) (n := (∞ : ℕ∞ω) + 1))
        fun y ↦ ((OrientationCover.isLocalDiffeomorph_proj (I := I) (M := M)
          (n := (∞ : ℕ∞ω))).isInvertible_mfderiv (by simp) y).injective :=
  (rfl)

/-- The orientation double cover of `M` equipped with the pullback Riemannian metric
`orientationCoverMetric I M`. -/
abbrev OrientationCoverWithMetric : Type _ :=
  TauCeti.WithMetric (orientationCoverMetric I M)

/-- Smooth covering projection `OrientationCoverWithMetric I M → M`. -/
def orientationCoverProj : OrientationCoverWithMetric I M → M :=
  VectorBundleOrientationCover.proj ∘ WithMetric.ofWithMetric

/-- Definitional factorization `orientationCoverProj = proj ∘ WithMetric.ofWithMetric`. -/
theorem orientationCoverProj_def :
    (orientationCoverProj I M : OrientationCoverWithMetric I M → M) =
      VectorBundleOrientationCover.proj ∘ WithMetric.ofWithMetric :=
  (rfl)

@[simp]
theorem orientationCoverProj_toWithMetric (y : OrientationCover I M) :
    orientationCoverProj I M (WithMetric.toWithMetric (orientationCoverMetric I M) y) = y.proj :=
  (rfl)

/-- The covering projection `orientationCoverProj I M` is surjective. -/
theorem orientationCoverProj_surjective :
    Function.Surjective (orientationCoverProj I M) := by
  intro x
  obtain ⟨y, hy⟩ := VectorBundleOrientationCover.surjective_proj
    (E := fun z : M ↦ TangentSpace I z) (Fintype.card_fin (Module.finrank ℝ E)) x
  exact ⟨WithMetric.toWithMetric (orientationCoverMetric I M) y, hy⟩

/-- Smoothness (`C^∞`) of `orientationCoverProj I M`. -/
theorem contMDiff_orientationCoverProj :
    ContMDiff I I ∞ (orientationCoverProj I M) :=
  (OrientationCover.contMDiff_proj (I := I) (M := M) (n := (∞ : ℕ∞ω))).comp
    WithMetric.contMDiff_ofWithMetric

/-- `orientationCoverProj I M` is a smooth local Riemannian isometry from
`OrientationCoverWithMetric I M` to `M`. -/
theorem isLocalRiemannianIsometry_orientationCoverProj :
    IsLocalRiemannianIsometry I I (orientationCoverProj I M) := by
  let gCov := orientationCoverMetric I M
  let gM := ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  have hcomp_inner (y : OrientationCoverWithMetric I M) (v w : TangentSpace I y) :
      inner ℝ (mfderiv I I (orientationCoverProj I M) y v)
          (mfderiv I I (orientationCoverProj I M) y w) =
        inner ℝ v w := by
    have hmd1 : MDifferentiableAt I I
        (VectorBundleOrientationCover.proj : OrientationCover I M → M) y.ofWithMetric :=
      ((OrientationCover.contMDiff_proj (I := I) (M := M) (n := (∞ : ℕ∞ω))).mdifferentiable
        (by simp)) y.ofWithMetric
    have hmd2 : MDifferentiableAt I I
        (WithMetric.ofWithMetric : OrientationCoverWithMetric I M → OrientationCover I M) y :=
      (WithMetric.contMDiff_ofWithMetric (g := gCov) (k := (∞ : ℕ∞ω))).mdifferentiable (by simp) y
    have hmf (z : TangentSpace I y) :
        mfderiv I I (orientationCoverProj I M) y z =
          mfderiv I I VectorBundleOrientationCover.proj y.ofWithMetric
            (mfderiv I I WithMetric.ofWithMetric y z) := by
      rw [orientationCoverProj_def, mfderiv_comp_apply y hmd1 hmd2 z]
    have hlhs :
        inner ℝ (mfderiv I I (orientationCoverProj I M) y v)
            (mfderiv I I (orientationCoverProj I M) y w) =
          gM.inner y.ofWithMetric.proj
            (mfderiv I I VectorBundleOrientationCover.proj y.ofWithMetric
              (mfderiv I I WithMetric.ofWithMetric y v))
            (mfderiv I I VectorBundleOrientationCover.proj y.ofWithMetric
              (mfderiv I I WithMetric.ofWithMetric y w)) := by
      rw [hmf v, hmf w]
      exact (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner
        (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
        y.ofWithMetric.proj _ _).symm
    have hrhs :
        inner ℝ v w =
          gM.inner y.ofWithMetric.proj
            (mfderiv I I VectorBundleOrientationCover.proj y.ofWithMetric
              (mfderiv I I WithMetric.ofWithMetric y v))
            (mfderiv I I VectorBundleOrientationCover.proj y.ofWithMetric
              (mfderiv I I WithMetric.ofWithMetric y w)) := by
      rw [WithMetric.inner_def]
      dsimp only [gCov, orientationCoverMetric]
      rw [ContMDiffRiemannianMetric.pullback_inner]
    exact hlhs.trans hrhs.symm
  refine
    { contMDiff := contMDiff_orientationCoverProj I M
      isInvertible_mfderiv := fun y ↦ ?_
      inner_mfderiv := hcomp_inner }
  have hmd1 : MDifferentiableAt I I
      (VectorBundleOrientationCover.proj : OrientationCover I M → M) y.ofWithMetric :=
    ((OrientationCover.contMDiff_proj (I := I) (M := M) (n := (∞ : ℕ∞ω))).mdifferentiable
      (by simp)) y.ofWithMetric
  have hmd2 : MDifferentiableAt I I
      (WithMetric.ofWithMetric : OrientationCoverWithMetric I M → OrientationCover I M) y :=
    (WithMetric.contMDiff_ofWithMetric (g := gCov) (k := (∞ : ℕ∞ω))).mdifferentiable (by simp) y
  have hm (v : TangentSpace I y) :
      mfderiv I I (orientationCoverProj I M) y v =
        mfderiv I I VectorBundleOrientationCover.proj y.ofWithMetric v := by
    rw [orientationCoverProj_def, mfderiv_comp_apply y hmd1 hmd2 v,
      WithMetric.mfderiv_ofWithMetric_apply]
  obtain ⟨A, hA⟩ := (OrientationCover.isLocalDiffeomorph_proj (I := I) (M := M)
    (n := (∞ : ℕ∞ω))).isInvertible_mfderiv (by simp) y.ofWithMetric
  exact ⟨A, ContinuousLinearMap.ext fun v ↦ (DFunLike.congr_fun hA v).trans (hm v).symm⟩

/-- Canonical orientation on `OrientationCoverWithMetric I M` pulled back from
`OrientationCover.canonicalOrientation`. -/
def orientationCoverOrientation :
    Manifold.Orientation I (OrientationCoverWithMetric I M) (Fin (Module.finrank ℝ E)) :=
  TauCeti.Manifold.Orientation.pullback
    (OrientationCover.canonicalOrientation (I := I) (M := M))
    (WithMetric.contMDiff_ofWithMetric (g := orientationCoverMetric I M))
    (fun x ↦ ⟨ContinuousLinearEquiv.refl ℝ (TangentSpace I x), by
      rw [WithMetric.mfderiv_ofWithMetric]; rfl⟩)
    (by simp)

/-- Definitional formula for `orientationCoverOrientation`. -/
theorem orientationCoverOrientation_def :
    orientationCoverOrientation I M =
      TauCeti.Manifold.Orientation.pullback
        (OrientationCover.canonicalOrientation (I := I) (M := M))
        (WithMetric.contMDiff_ofWithMetric (g := orientationCoverMetric I M))
        (fun x ↦ ⟨ContinuousLinearEquiv.refl ℝ (TangentSpace I x), by
          rw [WithMetric.mfderiv_ofWithMetric]; rfl⟩)
        (by simp) :=
  (rfl)

/-- The orientation double cover `OrientationCoverWithMetric I M` of a compact manifold is
compact. -/
instance instCompactSpaceOrientationCoverWithMetric [CompactSpace M] :
    CompactSpace (OrientationCoverWithMetric I M) :=
  let _ : CompactSpace (OrientationCover I M) :=
    VectorBundleOrientationCover.compactSpace (Fintype.card_fin (Module.finrank ℝ E))
  (WithMetric.homeomorph (orientationCoverMetric I M)).symm.compactSpace

/-- The orientation double cover `OrientationCoverWithMetric I M` of a Hausdorff manifold is
Hausdorff (`T2Space`). -/
instance instT2SpaceOrientationCoverWithMetric [T2Space M] :
    T2Space (OrientationCoverWithMetric I M) :=
  (WithMetric.homeomorph (orientationCoverMetric I M)).symm.t2Space

/-- The orientation double cover `OrientationCoverWithMetric I M` of a nonempty manifold is
nonempty. -/
instance instNonemptyOrientationCoverWithMetric [Nonempty M] :
    Nonempty (OrientationCoverWithMetric I M) :=
  let ⟨x⟩ := ‹Nonempty M›
  let ⟨y, _⟩ := orientationCoverProj_surjective I M x
  ⟨y⟩

/-- The orientation-reversing deck involution lifted to a smooth Riemannian isometry on
`OrientationCoverWithMetric I M`. -/
def orientationCoverDeckIsometry :
    RiemannianIsometry I I (OrientationCoverWithMetric I M) (OrientationCoverWithMetric I M) :=
  let g := orientationCoverMetric I M
  let d : OrientationCoverWithMetric I M ≃ₘ^∞⟮I, I⟯ OrientationCoverWithMetric I M :=
    (WithMetric.diffeomorph g ∞).trans
      ((OrientationCover.deckDiffeomorph (I := I) (M := M) ∞).trans
        (WithMetric.diffeomorph g ∞).symm)
  { toDiffeomorph := d
    inner_mfderiv' := fun y v w ↦ by
      have hloc := isLocalRiemannianIsometry_orientationCoverProj I M
      have hcomp_proj : orientationCoverProj I M ∘ ⇑d = orientationCoverProj I M := by
        ext z
        simp only [Function.comp_apply, d, Diffeomorph.coe_trans, WithMetric.coe_diffeomorph_symm,
          OrientationCover.deckDiffeomorph_apply, WithMetric.coe_diffeomorph]
        exact VectorBundleOrientationCover.proj_deck z.ofWithMetric
      have hmd1 : MDifferentiableAt I I (orientationCoverProj I M) (d y) :=
        hloc.mdifferentiableAt (d y)
      have hmd2 : MDifferentiableAt I I (⇑d) y :=
        (d.contMDiff.mdifferentiable (by simp)) y
      have hchain (z : TangentSpace I y) :
          mfderiv I I (orientationCoverProj I M) (d y) (mfderiv I I (⇑d) y z) =
            mfderiv I I (orientationCoverProj I M) y z := by
        rw [← mfderiv_comp_apply y hmd1 hmd2 z, hcomp_proj]
      have haux : ∀ (z₁ z₂ : M), z₁ = z₂ →
          ∀ (u₁ v₁ : TangentSpace I z₁) (u₂ v₂ : TangentSpace I z₂),
            u₁ = u₂ → v₁ = v₂ → inner ℝ u₁ v₁ = inner ℝ u₂ v₂ := by
        rintro z₁ _ rfl u₁ v₁ u₂ v₂ rfl rfl; rfl
      change inner ℝ (mfderiv I I (⇑d) y v) (mfderiv I I (⇑d) y w) = inner ℝ v w
      rw [← hloc.inner_mfderiv (d y), ← hloc.inner_mfderiv y]
      exact haux _ _ (congrFun hcomp_proj y) _ _ _ _ (hchain v) (hchain w) }

@[simp]
theorem orientationCoverDeckIsometry_apply (y : OrientationCoverWithMetric I M) :
    orientationCoverDeckIsometry I M y =
      WithMetric.toWithMetric (orientationCoverMetric I M)
        (VectorBundleOrientationCover.deck y.ofWithMetric) := by
  change ((WithMetric.diffeomorph (orientationCoverMetric I M) (∞ : ℕ∞ω)).trans
    ((OrientationCover.deckDiffeomorph (I := I) (M := M) (∞ : ℕ∞ω)).trans
      (WithMetric.diffeomorph (orientationCoverMetric I M) (∞ : ℕ∞ω)).symm)) y = _
  simp only [Diffeomorph.coe_trans, Function.comp_apply, WithMetric.coe_diffeomorph_symm,
    OrientationCover.deckDiffeomorph_apply, WithMetric.coe_diffeomorph]

/-- The covering projection `orientationCoverProj I M` is invariant under the deck involution. -/
theorem orientationCoverProj_deck (y : OrientationCoverWithMetric I M) :
    orientationCoverProj I M (orientationCoverDeckIsometry I M y) = orientationCoverProj I M y := by
  rw [orientationCoverDeckIsometry_apply, orientationCoverProj_toWithMetric]
  exact VectorBundleOrientationCover.proj_deck y.ofWithMetric

/-- The deck isometry `orientationCoverDeckIsometry I M` is an involution. -/
theorem orientationCoverDeckIsometry_involutive (y : OrientationCoverWithMetric I M) :
    orientationCoverDeckIsometry I M (orientationCoverDeckIsometry I M y) = y := by
  rw [orientationCoverDeckIsometry_apply, orientationCoverDeckIsometry_apply]
  ext1
  simp [VectorBundleOrientationCover.deck_deck]

/-- The deck isometry `orientationCoverDeckIsometry I M` has no fixed points. -/
theorem orientationCoverDeckIsometry_ne_self (y : OrientationCoverWithMetric I M) :
    orientationCoverDeckIsometry I M y ≠ y := fun h ↦ by
  rw [orientationCoverDeckIsometry_apply] at h
  exact VectorBundleOrientationCover.deck_ne_self y.ofWithMetric
    (by simpa using congrArg WithMetric.ofWithMetric h)

end OrientationCoverMetric

/-! ### 2. Two-Sheeted Covering Volume Pushforward and Integral Identities -/

section CoveringMeasure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- **Covering volume pushforward identity**: pushing the Riemannian volume measure of
`OrientationCoverWithMetric I M` forward along `orientationCoverProj I M` gives
`2 • riemannianVolume I M`. -/
theorem measure_map_orientationCoverProj_riemannianVolume :
    Measure.map (orientationCoverProj I M)
        (riemannianVolume I (OrientationCoverWithMetric I M)) =
      (2 : ℝ≥0∞) • riemannianVolume I M := by
  classical
  let g := orientationCoverMetric I M
  let W := OrientationCoverWithMetric I M
  let proj := orientationCoverProj I M
  let deck := orientationCoverDeckIsometry I M
  let hloc := isLocalRiemannianIsometry_orientationCoverProj I M
  let _ : LindelofSpace W := isLindelof_univ_iff.mp isCompact_univ.isLindelof
  let _ : LindelofSpace M := isLindelof_univ_iff.mp isCompact_univ.isLindelof
  have hproj_cont : Continuous proj := hloc.contMDiff.continuous
  have hproj_meas : Measurable proj := hproj_cont.measurable
  have hdeck_mp : MeasurePreserving deck (riemannianVolume I W) (riemannianVolume I W) :=
    deck.measurePreserving_riemannianVolume
  have hlocal : ∀ x : M, ∃ V : Set M, IsOpen V ∧ x ∈ V ∧
      (Measure.map proj (riemannianVolume I W)).restrict V =
        ((2 : ℝ≥0∞) • riemannianVolume I M).restrict V := by
    intro x
    obtain ⟨q₀, hq₀⟩ := orientationCoverProj_surjective I M x
    obtain ⟨φ, hφ_src, hφ_eq⟩ :=
      (OrientationCover.isCoveringMap_proj I M).isLocalHomeomorph q₀.ofWithMetric
    obtain ⟨O₁, O₂, hO₁_open, hO₂_open, hq₀_O₁, hdeckq₀_O₂, hdisj⟩ :=
      t2_separation (orientationCoverDeckIsometry_ne_self I M q₀).symm
    let U₀ : Set W :=
      O₁ ∩ (deck ⁻¹' O₂) ∩ (chartAt H q₀).source ∩
        (WithMetric.ofWithMetric ⁻¹' φ.source) ∩ (proj ⁻¹' (chartAt H x).source)
    have hU₀_open : IsOpen U₀ :=
      (((hO₁_open.inter (hO₂_open.preimage deck.continuous)).inter
        (chartAt H q₀).open_source).inter
        (φ.open_source.preimage WithMetric.continuous_ofWithMetric)).inter
        ((chartAt H x).open_source.preimage hproj_cont)
    have hq₀_U₀ : q₀ ∈ U₀ := by
      refine ⟨⟨⟨⟨hq₀_O₁, ?_⟩, mem_chart_source H q₀⟩, hφ_src⟩, ?_⟩
      · simpa only [mem_preimage] using hdeckq₀_O₂
      · dsimp only [proj]; rw [mem_preimage, hq₀]; exact mem_chart_source H x
    let U₁ : Set (OrientationCover I M) := WithMetric.homeomorph g '' U₀
    have hU₁_open : IsOpen U₁ :=
      (WithMetric.homeomorph g).isOpenMap U₀ hU₀_open
    have hU₁_sub : U₁ ⊆ φ.source := by
      rintro _ ⟨z, hz, rfl⟩
      rw [WithMetric.coe_homeomorph]
      exact hz.1.2
    let V : Set M := φ '' U₁
    have hV_open : IsOpen V := φ.isOpen_image_of_subset_source hU₁_open hU₁_sub
    have hV_eq_proj : V = proj '' U₀ := by
      ext z
      simp only [V, U₁, mem_image, exists_exists_and_eq_and]
      constructor <;> rintro ⟨w, hw, rfl⟩
      · exact ⟨w, hw, by simp [proj, orientationCoverProj, WithMetric.coe_homeomorph, hφ_eq]⟩
      · exact ⟨w, hw, by simp [proj, orientationCoverProj, WithMetric.coe_homeomorph, hφ_eq]⟩
    have hxV : x ∈ V := by
      rw [hV_eq_proj]
      exact ⟨q₀, hq₀_U₀, hq₀⟩
    refine ⟨V, hV_open, hxV, ?_⟩
    ext A hA
    rw [Measure.restrict_apply hA, Measure.restrict_apply hA,
      Measure.map_apply hproj_meas (hA.inter hV_open.measurableSet)]
    let B : Set M := A ∩ V
    have hB_meas : MeasurableSet B := hA.inter hV_open.measurableSet
    have hBV : B ⊆ V := inter_subset_right
    let S₁ : Set W := U₀ ∩ proj ⁻¹' B
    let S₂ : Set W := deck '' S₁
    have hS₁_meas : MeasurableSet S₁ := hU₀_open.measurableSet.inter (hB_meas.preimage hproj_meas)
    have hS₂_eq_pre : S₂ = deck ⁻¹' S₁ := by
      ext y
      simp only [S₂, mem_image, mem_preimage]
      constructor
      · rintro ⟨z, hz, rfl⟩
        dsimp only [deck]
        rwa [orientationCoverDeckIsometry_involutive]
      · intro hy
        exact ⟨deck y, hy, orientationCoverDeckIsometry_involutive I M y⟩
    have hS₂_meas : MeasurableSet S₂ := hS₂_eq_pre ▸ hS₁_meas.preimage deck.continuous.measurable
    have hS_disj : Disjoint S₁ S₂ := by
      refine Set.disjoint_left.mpr fun y hy₁ hy₂ ↦ ?_
      have h1 : y ∈ O₁ := hy₁.1.1.1.1.1
      rw [hS₂_eq_pre] at hy₂
      have h2 : y ∈ O₂ := by
        have hdecky : deck y ∈ deck ⁻¹' O₂ := hy₂.1.1.1.1.2
        rwa [mem_preimage, orientationCoverDeckIsometry_involutive] at hdecky
      exact hdisj.le_bot ⟨h1, h2⟩
    have hpre_eq : proj ⁻¹' B = S₁ ∪ S₂ := by
      ext y
      constructor
      · intro hyB
        have hyV : proj y ∈ V := hBV hyB
        rw [hV_eq_proj] at hyV
        obtain ⟨z, hzU, hzy⟩ := hyV
        rcases VectorBundleOrientationCover.eq_or_eq_deck
            (Fintype.card_fin (Module.finrank ℝ E)) hzy.symm with hyz | hyz
        · have hy_eq : y = z := WithMetric.ofWithMetric_injective hyz
          subst hy_eq
          exact Or.inl ⟨hzU, hyB⟩
        · have hy_eq : y = deck z :=
            WithMetric.ofWithMetric_injective (by simpa [deck] using hyz)
          subst hy_eq
          refine Or.inr ⟨z, ⟨hzU, ?_⟩, rfl⟩
          dsimp only [proj, deck]
          rw [mem_preimage, ← orientationCoverProj_deck (I := I) (M := M) z]
          exact hyB
      · rintro (hy₁ | ⟨z, hz₁, rfl⟩)
        · exact hy₁.2
        · dsimp only [proj, deck]
          rw [mem_preimage, orientationCoverProj_deck]
          exact hz₁.2
    have hproj_inj : InjOn proj U₀ := by
      intro a ha b hb hab
      have hab' : φ a.ofWithMetric = φ b.ofWithMetric := by
        simpa [proj, orientationCoverProj, hφ_eq] using hab
      exact WithMetric.ofWithMetric_injective (φ.injOn ha.1.2 hb.1.2 hab')
    have hprojS₁ : proj '' S₁ = B := by
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩; exact hw.2
      · intro hzB
        obtain ⟨w, hwU, hwz⟩ := hV_eq_proj ▸ hBV hzB
        exact ⟨w, ⟨hwU, by rw [mem_preimage, hwz]; exact hzB⟩, hwz⟩
    have hS₁_chart : S₁ ⊆ (chartAt H q₀).source := fun _ hw ↦ hw.1.1.1.2
    have hB_chart : B ⊆ (chartAt H x).source := by
      rw [← hprojS₁]
      rintro _ ⟨w, hw, rfl⟩
      exact hw.1.2
    have hvol_S₁ : riemannianVolume I W S₁ = riemannianVolume I M B := by
      rw [riemannianVolume_apply_of_subset hS₁_chart, riemannianVolume_apply_of_subset hB_chart,
        ← hprojS₁, chartRiemannianVolume_image_of_inner_mfderiv hS₁_meas
          (hproj_inj.mono inter_subset_left) hS₁_chart (fun w hw ↦ hw.1.2)
          (fun w _ ↦ hloc.inner_mfderiv w) rfl]
    have hvol_S₂ : riemannianVolume I W S₂ = riemannianVolume I M B := by
      rw [hS₂_eq_pre, hdeck_mp.measure_preimage hS₁_meas.nullMeasurableSet, hvol_S₁]
    rw [hpre_eq, measure_union hS_disj hS₂_meas, hvol_S₁, hvol_S₂,
      smul_apply, smul_eq_mul, two_mul]
  choose V hV_open hxV hV_res using hlocal
  obtain ⟨t, ht_cnt, hcov⟩ :=
    LindelofSpace.elim_nhds_subcover V fun x ↦ (hV_open x).mem_nhds (hxV x)
  exact Measure.ext_of_biUnion_eq_univ ht_cnt hcov fun x _ ↦ hV_res x

/-- **Covering integral identity**: for every continuous function `φ : M → ℝ`,
`∫ y, φ (orientationCoverProj I M y) dV = 2 * ∫ x, φ x dV`. -/
theorem integral_comp_orientationCoverProj (φ : M → ℝ) (hφ : Continuous φ) :
    ∫ y : OrientationCoverWithMetric I M, φ (orientationCoverProj I M y)
        ∂riemannianVolume I (OrientationCoverWithMetric I M) =
      2 * ∫ x : M, φ x ∂riemannianVolume I M := by
  have hproj_meas : Measurable (orientationCoverProj I M) :=
    (contMDiff_orientationCoverProj I M).continuous.measurable
  have hsm : AEStronglyMeasurable φ
      (Measure.map (orientationCoverProj I M)
        (riemannianVolume I (OrientationCoverWithMetric I M))) :=
    hφ.aestronglyMeasurable
  rw [← integral_map hproj_meas.aemeasurable hsm,
    measure_map_orientationCoverProj_riemannianVolume]
  simp [integral_smul_measure, smul_eq_mul]

end CoveringMeasure

/-! ### 3. Covering Monotonicity of First and Variational Eigenvalues -/

section CoveringEigenvalueMonotonicity

section PullbackForms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private def pullbackSmoothLinearMap :
    C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, OrientationCoverWithMetric I M; ℝ⟯ where
  toFun u := ⟨u ∘ orientationCoverProj I M, u.contMDiff.comp (contMDiff_orientationCoverProj I M)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma pullbackSmoothLinearMap_injective :
    Function.Injective (pullbackSmoothLinearMap (I := I) (M := M)) := by
  intro u v huv
  ext x
  obtain ⟨y, rfl⟩ := orientationCoverProj_surjective I M x
  exact DFunLike.congr_fun huv y

variable [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

private lemma closedMassBilinForm_pullbackSmooth (u v : C^∞⟮I, M; ℝ⟯) :
    closedMassBilinForm I (OrientationCoverWithMetric I M)
        (pullbackSmoothLinearMap (I := I) (M := M) u)
        (pullbackSmoothLinearMap (I := I) (M := M) v) =
      2 * closedMassBilinForm I M u v := by
  rw [closedMassBilinForm_apply, closedMassBilinForm_apply]
  exact integral_comp_orientationCoverProj (fun x ↦ u x * v x)
    ((map_continuous u).mul (map_continuous v))

private lemma closedDirichletBilinForm_pullbackSmooth (u v : C^∞⟮I, M; ℝ⟯) :
    closedDirichletBilinForm I (OrientationCoverWithMetric I M)
        (pullbackSmoothLinearMap (I := I) (M := M) u)
        (pullbackSmoothLinearMap (I := I) (M := M) v) =
      2 * closedDirichletBilinForm I M u v := by
  let hloc := isLocalRiemannianIsometry_orientationCoverProj I M
  let u' : OrientationCoverWithMetric I M → ℝ :=
    (pullbackSmoothLinearMap (I := I) (M := M) u : OrientationCoverWithMetric I M → ℝ)
  let v' : OrientationCoverWithMetric I M → ℝ :=
    (pullbackSmoothLinearMap (I := I) (M := M) v : OrientationCoverWithMetric I M → ℝ)
  have hu' : u' = (u : M → ℝ) ∘ orientationCoverProj I M := rfl
  have hv' : v' = (v : M → ℝ) ∘ orientationCoverProj I M := rfl
  have hpt : ∀ y : OrientationCoverWithMetric I M,
      ⟪mgradient I u' y, mgradient I v' y⟫_ℝ =
        ⟪mgradient I (u : M → ℝ) (orientationCoverProj I M y),
          mgradient I (v : M → ℝ) (orientationCoverProj I M y)⟫_ℝ := fun y ↦ by
    have hu_md : MDiffAt (u : M → ℝ) (orientationCoverProj I M y) :=
      (u.contMDiff.mdifferentiable (by simp)) (orientationCoverProj I M y)
    have hv_md : MDiffAt (v : M → ℝ) (orientationCoverProj I M y) :=
      (v.contMDiff.mdifferentiable (by simp)) (orientationCoverProj I M y)
    rw [← hloc.inner_mfderiv y (mgradient I u' y) (mgradient I v' y), hu', hv',
      hloc.mfderiv_mgradient_comp hu_md, hloc.mfderiv_mgradient_comp hv_md]
  have hcont : Continuous fun x : M ↦ ⟪mgradient I (u : M → ℝ) x, mgradient I (v : M → ℝ) x⟫_ℝ :=
    continuous_inner_mgradient (u.contMDiff.of_le (by simp)) (v.contMDiff.of_le (by simp))
  simp only [closedDirichletBilinForm_apply]
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt)]
  exact integral_comp_orientationCoverProj _ hcont

end PullbackForms

section SmoothBumps

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

private lemma exists_disjoint_smooth_bumps [Nonempty M] (hdim : 0 < Module.finrank ℝ E)
    (k : ℕ) :
    ∃ g : Fin (k + 1) → C^∞⟮I, M; ℝ⟯,
      LinearIndependent ℝ g := by
  classical
  obtain ⟨x₀⟩ := ‹Nonempty M›
  let _ : Nontrivial E := Module.nontrivial_of_finrank_pos hdim
  let e := extChartAt I x₀
  obtain ⟨r, hr_pos, hr_sub⟩ :=
    Metric.isOpen_iff.mp (isOpen_extChartAt_target x₀) (e x₀) (mem_extChartAt_target x₀)
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  let v : E := (‖v₀‖⁻¹) • v₀
  have hv_norm : ‖v‖ = 1 := norm_smul_inv_norm hv₀
  let h : ℝ := r / ((k : ℝ) + 2)
  have hh_pos : 0 < h := div_pos hr_pos (by positivity)
  let c : Fin (k + 1) → E := fun i ↦ e x₀ + (((i.val : ℝ) + 1 / 2) * h) • v
  let b : ∀ i : Fin (k + 1), ContDiffBump (c i) := fun i ↦
    { rIn := h / 4
      rOut := h / 3
      rIn_pos := by linarith
      rIn_lt_rOut := by linarith }
  have hsupp_sub : ∀ i, tsupport (b i) ⊆ e.target := fun i z hz ↦ by
    rw [(b i).tsupport_eq, Metric.mem_closedBall] at hz
    have hci_dist : dist (c i) (e x₀) = ((i.val : ℝ) + 1 / 2) * h := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hv_norm, mul_one, Real.norm_of_nonneg]
      positivity
    have hi_le : (i.val : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp i.isLt
    have hbd : dist z (e x₀) < r := by
      calc dist z (e x₀) ≤ dist z (c i) + dist (c i) (e x₀) := dist_triangle z (c i) (e x₀)
        _ ≤ h / 3 + ((i.val : ℝ) + 1 / 2) * h := add_le_add hz hci_dist.le
        _ ≤ ((k : ℝ) + 5 / 6) * h := by nlinarith
        _ < ((k : ℝ) + 2) * h := by nlinarith
        _ = r := by dsimp [h]; field_simp
    exact hr_sub (Metric.mem_ball.mpr hbd)
  let gf : Fin (k + 1) → M → ℝ := fun i x ↦ if x ∈ e.source then b i (e x) else 0
  have hgf_smooth : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (gf i) := fun i ↦ by
    have hclosed : IsClosed (e.symm '' tsupport (b i)) :=
      ((b i).hasCompactSupport.isCompact.image_of_continuousOn
        ((continuousOn_extChartAt_symm x₀).mono (hsupp_sub i))).isClosed
    intro x
    by_cases hx : x ∈ e.source
    · refine ((b i).contDiff.comp_contMDiffAt
        (contMDiffAt_extChartAt' (I := I) (by simpa only [e, extChartAt_source] using hx))
        ).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_extChartAt_source x₀).mem_nhds hx] with z hz
      simp only [gf, e, hz, ↓reduceIte, Function.comp_apply]
    · have hnot : x ∉ e.symm '' tsupport (b i) :=
        fun ⟨y, hy, hyx⟩ ↦ hx (hyx ▸ e.map_target (hsupp_sub i hy))
      refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hclosed.isOpen_compl.mem_nhds hnot] with z hz
      by_cases hzs : z ∈ e.source
      · have hnot_b : e z ∉ tsupport (b i) := fun hmem ↦ hz ⟨e z, hmem, e.left_inv hzs⟩
        simp [gf, hzs, image_eq_zero_of_notMem_tsupport hnot_b]
      · simp [gf, hzs]
  let g : Fin (k + 1) → C^∞⟮I, M; ℝ⟯ := fun i ↦ ⟨gf i, hgf_smooth i⟩
  have hci_tgt : ∀ i, c i ∈ e.target := fun i ↦
    hsupp_sub i (by
      rw [(b i).tsupport_eq]
      exact Metric.mem_closedBall_self (by dsimp only [b]; linarith))
  have hg_diag : ∀ i, g i (e.symm (c i)) = 1 := fun i ↦ by
    simp [g, gf, e.map_target (hci_tgt i), e.right_inv (hci_tgt i),
      (b i).one_of_mem_closedBall (Metric.mem_closedBall_self (by dsimp only [b]; linarith))]
  have hg_off : ∀ i j, i ≠ j → g i (e.symm (c j)) = 0 := fun i j hij ↦ by
    have hci_src : e.symm (c j) ∈ e.source := e.map_target (hci_tgt j)
    have hnot : c j ∉ tsupport (b i) := by
      rw [(b i).tsupport_eq, Metric.mem_closedBall]
      have hdiff : c j - c i = (((j.val : ℝ) - (i.val : ℝ)) * h) • v := by
        dsimp only [c]
        rw [add_sub_add_left_eq_sub, ← sub_smul]
        congr 1
        ring
      have hdist : dist (c j) (c i) = |(j.val : ℝ) - (i.val : ℝ)| * h := by
        rw [dist_eq_norm, hdiff, norm_smul, hv_norm, mul_one, Real.norm_eq_abs,
          abs_mul, abs_of_pos hh_pos]
      have hne_val : (j.val : ℝ) ≠ (i.val : ℝ) := by
        intro hEq
        have hnat : j.val = i.val := Nat.cast_injective hEq
        exact hij (Fin.ext hnat).symm
      have habs_ge : 1 ≤ |(j.val : ℝ) - (i.val : ℝ)| := by
        rcases lt_or_gt_of_ne hne_val with hlt | hgt
        · have : (j.val : ℕ) + 1 ≤ i.val := by exact_mod_cast hlt
          have : (j.val : ℝ) + 1 ≤ (i.val : ℝ) := by exact_mod_cast this
          rw [abs_of_neg (by linarith)]; linarith
        · have : (i.val : ℕ) + 1 ≤ j.val := by exact_mod_cast hgt
          have : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast this
          rw [abs_of_pos (by linarith)]; linarith
      rw [hdist]
      dsimp only [b]
      nlinarith
    simp [g, gf, hci_src, e.right_inv (hci_tgt j), image_eq_zero_of_notMem_tsupport hnot]
  refine ⟨g, Fintype.linearIndependent_iff.mpr fun w hw j ↦ ?_⟩
  let eval : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] ℝ :=
    { toFun := fun f ↦ f (e.symm (c j))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hval := congrArg eval hw
  rw [map_sum, map_zero, Finset.sum_eq_single j] at hval
  · rw [map_smul, smul_eq_mul] at hval
    have hdiag : eval (g j) = 1 := hg_diag j
    rw [hdiag, mul_one] at hval
    exact hval
  · intro i _ hij
    rw [map_smul, smul_eq_mul]
    have hoff : eval (g i) = 0 := hg_off i j hij
    rw [hoff, mul_zero]
  · intro hj; exact absurd (Finset.mem_univ j) hj

end SmoothBumps

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- **Covering monotonicity of `firstLaplaceEigenvalue`**:
`firstLaplaceEigenvalue I (OrientationCoverWithMetric I M) ≤ firstLaplaceEigenvalue I M`. -/
theorem firstLaplaceEigenvalue_orientationCover_le :
    firstLaplaceEigenvalue I (OrientationCoverWithMetric I M) ≤ firstLaplaceEigenvalue I M := by
  let _ : LindelofSpace (OrientationCoverWithMetric I M) :=
    isLindelof_univ_iff.mp isCompact_univ.isLindelof
  let _ : LindelofSpace M := isLindelof_univ_iff.mp isCompact_univ.isLindelof
  let hloc := isLocalRiemannianIsometry_orientationCoverProj I M
  let S_M : Set ℝ := { r : ℝ | ∃ (f : M → ℝ), ContMDiff I 𝓘(ℝ) ∞ f ∧
    (∫ x, f x ∂riemannianVolume I M = 0) ∧ (∃ x, f x ≠ 0) ∧
    r = (∫ x, ‖mgradient I f x‖ ^ 2 ∂riemannianVolume I M) /
          (∫ x, f x ^ 2 ∂riemannianVolume I M) }
  let S_W : Set ℝ := { r : ℝ | ∃ (f : OrientationCoverWithMetric I M → ℝ),
    ContMDiff I 𝓘(ℝ) ∞ f ∧
    (∫ y, f y ∂riemannianVolume I (OrientationCoverWithMetric I M) = 0) ∧ (∃ y, f y ≠ 0) ∧
    r = (∫ y, ‖mgradient I f y‖ ^ 2 ∂riemannianVolume I (OrientationCoverWithMetric I M)) /
          (∫ y, f y ^ 2 ∂riemannianVolume I (OrientationCoverWithMetric I M)) }
  have hsub : S_M ⊆ S_W := by
    rintro r ⟨f, hf, hmean, ⟨x₀, hx₀⟩, rfl⟩
    let f' : OrientationCoverWithMetric I M → ℝ := f ∘ orientationCoverProj I M
    have hf' : ContMDiff I 𝓘(ℝ) ∞ f' := hf.comp (contMDiff_orientationCoverProj I M)
    have hmean' :
        ∫ y : OrientationCoverWithMetric I M, f' y
            ∂riemannianVolume I (OrientationCoverWithMetric I M) = 0 := by
      change ∫ y : OrientationCoverWithMetric I M, f (orientationCoverProj I M y)
          ∂riemannianVolume I (OrientationCoverWithMetric I M) = 0
      rw [integral_comp_orientationCoverProj f hf.continuous, hmean, mul_zero]
    obtain ⟨y₀, hy₀⟩ := orientationCoverProj_surjective I M x₀
    have hnz' : ∃ y, f' y ≠ 0 := ⟨y₀, by simpa [f', hy₀] using hx₀⟩
    have hnum :
        ∫ y : OrientationCoverWithMetric I M, ‖mgradient I f' y‖ ^ 2
            ∂riemannianVolume I (OrientationCoverWithMetric I M) =
          2 * ∫ x : M, ‖mgradient I f x‖ ^ 2 ∂riemannianVolume I M := by
      have hpt : ∀ y : OrientationCoverWithMetric I M,
          ‖mgradient I f' y‖ ^ 2 =
            ‖mgradient I f (orientationCoverProj I M y)‖ ^ 2 := fun y ↦ by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
          ← hloc.inner_mfderiv y (mgradient I f' y) (mgradient I f' y),
          hloc.mfderiv_mgradient_comp ((hf.mdifferentiable (by simp)) (orientationCoverProj I M y))]
      rw [integral_congr_ae (Filter.Eventually.of_forall hpt)]
      exact integral_comp_orientationCoverProj _
        ((continuous_norm_mgradient (hf.of_le (by simp))).pow 2)
    have hden :
        ∫ y : OrientationCoverWithMetric I M, f' y ^ 2
            ∂riemannianVolume I (OrientationCoverWithMetric I M) =
          2 * ∫ x : M, f x ^ 2 ∂riemannianVolume I M :=
      integral_comp_orientationCoverProj (fun x ↦ f x ^ 2) (hf.continuous.pow 2)
    refine ⟨f', hf', hmean', hnz', ?_⟩
    rw [hnum, hden, mul_div_mul_left _ _ two_ne_zero]
  have hbdd : BddBelow S_W :=
    ⟨0, fun _ ⟨_, _, _, _, hr⟩ ↦ hr ▸ div_nonneg
      (integral_nonneg fun _ ↦ sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)⟩
  rw [firstLaplaceEigenvalue_def, firstLaplaceEigenvalue_def]
  change sInf S_W ≤ sInf S_M
  rcases S_M.eq_empty_or_nonempty with hM_empty | hM_ne
  · rw [hM_empty, Real.sInf_empty]
    rcases isEmpty_or_nonempty M with hE_M | hNE_M
    · have hW_empty : S_W = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨_, _, _, ⟨y, _⟩, _⟩ ↦
        IsEmpty.false (orientationCoverProj I M y)
      rw [hW_empty, Real.sInf_empty]
    · have hfin0 : Module.finrank ℝ E = 0 := by
        by_contra hpos
        obtain ⟨f, hf, hmean, hnz⟩ :=
          exists_smooth_mean_zero_ne_zero (I := I) (M := M) (Nat.pos_of_ne_zero hpos)
        have hmem : (∫ x, ‖mgradient I f x‖ ^ 2 ∂riemannianVolume I M) /
            (∫ x, f x ^ 2 ∂riemannianVolume I M) ∈ S_M := ⟨f, hf, hmean, hnz, rfl⟩
        rw [hM_empty] at hmem
        exact hmem
      have hSubE : Subsingleton E := Module.finrank_zero_iff.mp hfin0
      rcases S_W.eq_empty_or_nonempty with hW_empty | ⟨r, hr⟩
      · rw [hW_empty, Real.sInf_empty]
      · have hle_r : sInf S_W ≤ r := csInf_le hbdd hr
        rcases hr with ⟨f', _, _, _, rfl⟩
        have hgrad0 : ∀ y : OrientationCoverWithMetric I M, ‖mgradient I f' y‖ ^ 2 = 0 :=
          fun y ↦ by
            let _ : Subsingleton (TangentSpace I y) := hSubE
            have h0 : mgradient I f' y = 0 := Subsingleton.elim _ _
            simp [h0]
        have hnum0 :
            (∫ y : OrientationCoverWithMetric I M, ‖mgradient I f' y‖ ^ 2
                ∂riemannianVolume I (OrientationCoverWithMetric I M)) /
              (∫ y : OrientationCoverWithMetric I M, f' y ^ 2
                ∂riemannianVolume I (OrientationCoverWithMetric I M)) = 0 := by
          simp [hgrad0]
        exact hle_r.trans_eq hnum0
  · exact csInf_le_csInf hbdd hM_ne hsub

/-- **Covering monotonicity of variational Laplace–Beltrami eigenvalues**:
`laplaceEigenvalue I (OrientationCoverWithMetric I M) k ≤ laplaceEigenvalue I M k` for all
`k : ℕ`. -/
theorem laplaceEigenvalue_orientationCover_le (k : ℕ) :
    laplaceEigenvalue I (OrientationCoverWithMetric I M) k ≤ laplaceEigenvalue I M k := by
  let W := OrientationCoverWithMetric I M
  by_cases hcond : Nonempty M ∧ 0 < Module.finrank ℝ E
  · obtain ⟨hNE, hdim⟩ := hcond
    let _ : Nonempty M := hNE
    let _ : LindelofSpace W := isLindelof_univ_iff.mp isCompact_univ.isLindelof
    let _ : LindelofSpace M := isLindelof_univ_iff.mp isCompact_univ.isLindelof
    obtain ⟨g, hg_li⟩ := exists_disjoint_smooth_bumps (I := I) (M := M) hdim k
    let VM : Submodule ℝ C^∞⟮I, M; ℝ⟯ := Submodule.span ℝ (Set.range g)
    have hdim_VM : Module.finrank ℝ VM = k + 1 := by
      rw [finrank_span_eq_card hg_li, Fintype.card_fin]
    let _ : Module.Finite ℝ VM := Module.Finite.span_of_finite ℝ (Set.finite_range g)
    have hne_M :
        ((closedDirichletBilinForm I M).courantFischerSet
          (closedMassBilinForm I M) ⊤ k).Nonempty :=
      ⟨_, VM, ⟨le_top, inferInstance, hdim_VM⟩, rfl⟩
    let P := pullbackSmoothLinearMap (I := I) (M := M)
    have hP_inj := pullbackSmoothLinearMap_injective (I := I) (M := M)
    let eV : VM ≃ₗ[ℝ] VM.map P := Submodule.equivMapOfInjective P hP_inj VM
    let TopM : Submodule ℝ C^∞⟮I, M; ℝ⟯ := ⊤
    have hne_W_map :
        ((closedDirichletBilinForm I W).courantFischerSet
          (closedMassBilinForm I W) (TopM.map P) k).Nonempty :=
      ⟨_, VM.map P,
        ⟨Submodule.map_mono le_top, Module.Finite.equiv eV, by rw [← eV.finrank_eq, hdim_VM]⟩,
        rfl⟩
    have hne_W :
        ((closedDirichletBilinForm I W).courantFischerSet
          (closedMassBilinForm I W) ⊤ k).Nonempty :=
      hne_W_map.mono (LinearMap.BilinForm.courantFischerSet_mono le_top k)
    have hcomp_d :
        (closedDirichletBilinForm I W).comp P P = (2 : ℝ) • closedDirichletBilinForm I M := by
      ext u v; exact closedDirichletBilinForm_pullbackSmooth u v
    have hcomp_m :
        (closedMassBilinForm I W).comp P P = (2 : ℝ) • closedMassBilinForm I M := by
      ext u v; exact closedMassBilinForm_pullbackSmooth u v
    rw [laplaceEigenvalue_eq_smooth hne_W, laplaceEigenvalue_eq_smooth hne_M]
    have hle1 :
        (closedDirichletBilinForm I W).courantFischer (closedMassBilinForm I W) ⊤ k ≤
          (closedDirichletBilinForm I W).courantFischer (closedMassBilinForm I W) (TopM.map P) k :=
      LinearMap.BilinForm.courantFischer_le_of_le le_top hne_W_map
        (LinearMap.BilinForm.bddBelow_courantFischerSet_of_nonneg
          closedDirichletBilinForm_isNonnegOn isPosDefOn_closedMassBilinForm k)
    have heq2 :
        (closedDirichletBilinForm I W).courantFischer (closedMassBilinForm I W) (TopM.map P) k =
          (closedDirichletBilinForm I M).courantFischer (closedMassBilinForm I M) ⊤ k := by
      rw [← LinearMap.BilinForm.courantFischer_comp_of_injective _ _ hP_inj TopM k,
        hcomp_d, hcomp_m,
        LinearMap.BilinForm.courantFischer_smul_both two_pos two_pos
          closedDirichletBilinForm_isNonnegOn isPosDefOn_closedMassBilinForm hne_M,
        div_self two_ne_zero, one_mul]
    exact hle1.trans_eq heq2
  · suffices hW0 : laplaceEigenvalue I W k ≤ 0 from hW0.trans (laplaceEigenvalue_nonneg k)
    let _ : LindelofSpace W := isLindelof_univ_iff.mp isCompact_univ.isLindelof
    rcases isEmpty_or_nonempty M with hEM | hNEM
    · have hSubW : ∀ w : SobolevH1 I W, w = 0 := fun w ↦ by
        refine SobolevH1.induction_on w (isClosed_eq continuous_id continuous_const) fun u ↦ ?_
        have hu0 : u = 0 :=
          DFunLike.ext _ _ fun y ↦ (IsEmpty.false (orientationCoverProj I M y)).elim
        rw [hu0, map_zero]
      have hset_empty :
          ((SobolevH1.dirichletForm (I := I) (M := W)).toBilinForm.courantFischerSet
            (SobolevH1.massForm (I := I) (M := W)).toBilinForm ⊤ k) = ∅ := by
        refine Set.eq_empty_iff_forall_notMem.mpr ?_
        rintro _ ⟨U, ⟨_, _, hdim⟩, _⟩
        have hU0 : U = ⊥ := Submodule.ext fun w ↦ by simp [hSubW w]
        rw [hU0, finrank_bot] at hdim
        omega
      rw [laplaceEigenvalue_def, LinearMap.BilinForm.courantFischer_def, hset_empty,
        Real.sInf_empty]
    · have hfin0 : Module.finrank ℝ E = 0 := by
        by_contra hpos
        exact hcond ⟨hNEM, Nat.pos_of_ne_zero hpos⟩
      have hSubE : Subsingleton E := Module.finrank_zero_iff.mp hfin0
      have hdir0 : ∀ w : SobolevH1 I W, SobolevH1.dirichletForm w w = 0 := fun w ↦ by
        refine SobolevH1.induction_on w (isClosed_eq (by fun_prop) continuous_const) fun u ↦ ?_
        rw [SobolevH1.dirichletForm_ofSmooth]
        have hgrad : ∀ y : W, mgradient I (u : W → ℝ) y = 0 := fun y ↦ by
          let _ : Subsingleton (TangentSpace I y) := hSubE
          exact Subsingleton.elim _ _
        simp [hgrad]
      rcases ((SobolevH1.dirichletForm (I := I) (M := W)).toBilinForm.courantFischerSet
          (SobolevH1.massForm (I := I) (M := W)).toBilinForm ⊤ k).eq_empty_or_nonempty with
          hEmpty | ⟨r, hr⟩
      · rw [laplaceEigenvalue_def, LinearMap.BilinForm.courantFischer_def, hEmpty,
          Real.sInf_empty]
      · rcases hr with ⟨U, ⟨_, hFin, hDim⟩, rfl⟩
        have hsup :
            (SobolevH1.dirichletForm (I := I) (M := W)).toBilinForm.subspaceRayleighSup
              (SobolevH1.massForm (I := I) (M := W)).toBilinForm U ≤ 0 := by
          refine LinearMap.BilinForm.subspaceRayleighSup_le_of_forall_le (by omega)
            fun w _ _ ↦ ?_
          rw [LinearMap.BilinForm.rayleighQuotient_def, ContinuousLinearMap.toBilinForm_apply,
            hdir0 w, zero_div]
        have hbdd := LinearMap.BilinForm.bddBelow_courantFischerSet_of_nonneg
          (SobolevH1.dirichletForm_isNonnegOn (I := I) (M := W))
          (SobolevH1.isPosDefOn_massForm (I := I) (M := W)) k
        rw [laplaceEigenvalue_def]
        exact (csInf_le hbdd ⟨U, ⟨le_top, hFin, hDim⟩, rfl⟩).trans hsup

end CoveringEigenvalueMonotonicity

/-! ### 4. Unoriented Lichnerowicz First-Eigenvalue Estimate -/

section UnorientedLichnerowicz

private lemma lichnerowicz_oriented
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
    [T2Space N] [CompactSpace N] [ConnectedSpace N] [IsManifold I ∞ N]
    [MeasurableSpace N] [BorelSpace N]
    [RiemannianBundle (fun x : N ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : N ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : N ↦ TangentSpace I x)]
    (o : Manifold.Orientation I N (Fin (Module.finrank ℝ E)))
    (hn : 2 ≤ Module.finrank ℝ E) (k : ℝ)
    (hRic : ∀ (x : N) (v : TangentSpace I x),
      k * ‖v‖ ^ 2 ≤ (CovariantDerivative.leviCivitaConnection I N).ricciTensor x v v) :
    ((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 1)) * k ≤
        firstLaplaceEigenvalue I N ∧
      ((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 1)) * k ≤
        laplaceEigenvalue I N 1 := by
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  obtain ⟨hlam, f, hf, hne, -, heig⟩ := exists_firstEigenfunction_laplaceBeltrami o
  have hn1 : (0 : ℝ) < (Module.finrank ℝ E : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast hn
    linarith
  have hlich := TauCeti.Manifold.finrank_mul_le_of_laplaceBeltrami_eq_neg_mul
    (k := k / ((Module.finrank ℝ E : ℝ) - 1)) hn hf hlam heig hne
    fun x v ↦ by
      have heq : ((Module.finrank ℝ E : ℝ) - 1) * (k / ((Module.finrank ℝ E : ℝ) - 1)) = k :=
        mul_div_cancel₀ k hn1.ne'
      rw [heq]
      exact hRic x v
  have hbound : ((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 1)) * k ≤
      firstLaplaceEigenvalue I N := by
    calc ((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 1)) * k
        = (Module.finrank ℝ E : ℝ) * (k / ((Module.finrank ℝ E : ℝ) - 1)) := by ring
      _ ≤ firstLaplaceEigenvalue I N := hlich
  refine ⟨hbound, ?_⟩
  rwa [← firstLaplaceEigenvalue_eq_laplaceEigenvalue_one o]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [I.Boundaryless]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- **Unoriented Lichnerowicz first-eigenvalue estimate**: on a compact connected boundaryless
smooth Riemannian manifold `(M, g)` of dimension `n ≥ 2` (without assuming orientability) satisfying
`Ric_g(x)(v, v) ≥ k ‖v‖²` for some `k : ℝ`, both `firstLaplaceEigenvalue I M` and
`laplaceEigenvalue I M 1` are at least `(n / (n - 1)) * k`. -/
theorem lichnerowicz_firstLaplaceEigenvalue_unoriented
    (hn : 2 ≤ Module.finrank ℝ E) (k : ℝ)
    (hRic : ∀ (x : M) (v : TangentSpace I x),
      k * ‖v‖ ^ 2 ≤ (CovariantDerivative.leviCivitaConnection I M).ricciTensor x v v) :
    ((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 1)) * k ≤
        firstLaplaceEigenvalue I M ∧
      ((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 1)) * k ≤
        laplaceEigenvalue I M 1 := by
  by_cases hor : TauCeti.Orientable I M
  · obtain ⟨o⟩ := hor.nonempty_orientation
    exact lichnerowicz_oriented o hn k hRic
  · have hconn_cov : ConnectedSpace (OrientationCover I M) := by
      by_contra hnot
      exact hor (OrientationCover.orientable_iff_not_connectedSpace.mpr hnot)
    let W := OrientationCoverWithMetric I M
    let _ : ConnectedSpace W :=
      (WithMetric.homeomorph (orientationCoverMetric I M)).symm.connectedSpace_iff.mp hconn_cov
    have hloc := isLocalRiemannianIsometry_orientationCoverProj I M
    have hRic_W : ∀ (y : W) (v : TangentSpace I y),
        k * ‖v‖ ^ 2 ≤ (CovariantDerivative.leviCivitaConnection I W).ricciTensor y v v :=
      fun y v ↦ by
        have hnorm : ‖mfderiv I I (orientationCoverProj I M) y v‖ ^ 2 = ‖v‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hloc.inner_mfderiv]
        rw [← hloc.ricciTensor_mfderiv y v v, ← hnorm]
        exact hRic (orientationCoverProj I M y) (mfderiv I I (orientationCoverProj I M) y v)
    obtain ⟨h1, h2⟩ := lichnerowicz_oriented (orientationCoverOrientation I M) hn k hRic_W
    exact ⟨h1.trans firstLaplaceEigenvalue_orientationCover_le,
      h2.trans (laplaceEigenvalue_orientationCover_le 1)⟩

/-- Unoriented Lichnerowicz lower bound for `firstLaplaceEigenvalue`. -/
theorem firstLaplaceEigenvalue_ge_of_ricciTensor_ge
    (hn : 2 ≤ Module.finrank ℝ E) (k : ℝ)
    (hRic : ∀ (x : M) (v : TangentSpace I x),
      k * ‖v‖ ^ 2 ≤ (CovariantDerivative.leviCivitaConnection I M).ricciTensor x v v) :
    ((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 1)) * k ≤
      firstLaplaceEigenvalue I M :=
  (lichnerowicz_firstLaplaceEigenvalue_unoriented hn k hRic).1

/-- Unoriented Lichnerowicz lower bound for the first variational eigenvalue
`laplaceEigenvalue I M 1`. -/
theorem laplaceEigenvalue_one_ge_of_ricciTensor_ge
    (hn : 2 ≤ Module.finrank ℝ E) (k : ℝ)
    (hRic : ∀ (x : M) (v : TangentSpace I x),
      k * ‖v‖ ^ 2 ≤ (CovariantDerivative.leviCivitaConnection I M).ricciTensor x v v) :
    ((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 1)) * k ≤
      laplaceEigenvalue I M 1 :=
  (lichnerowicz_firstLaplaceEigenvalue_unoriented hn k hRic).2

end UnorientedLichnerowicz

/-! ### 5. Sphere and Orientation-Cover Spectral Witnesses -/

section OrientationCoverWitnesses

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-- **Sphere and orientation-cover spectral witness**: on `UnitSphereTwo`, the unoriented
Lichnerowicz theorem with `n = 2` and `k = 1` yields
`2 ≤ firstLaplaceEigenvalue (𝓡 2) UnitSphereTwo` and
`2 ≤ laplaceEigenvalue (𝓡 2) UnitSphereTwo 1`, while the orientation cover satisfies
`firstLaplaceEigenvalue (𝓡 2) (OrientationCoverWithMetric (𝓡 2) UnitSphereTwo) ≤
  firstLaplaceEigenvalue (𝓡 2) UnitSphereTwo` and
`laplaceEigenvalue (𝓡 2) (OrientationCoverWithMetric (𝓡 2) UnitSphereTwo) 1 ≤
  laplaceEigenvalue (𝓡 2) UnitSphereTwo 1`. -/
theorem unitSphereTwo_orientationCover_witness :
    (2 : ℝ) ≤ firstLaplaceEigenvalue (𝓡 2) UnitSphereTwo ∧
      (2 : ℝ) ≤ laplaceEigenvalue (𝓡 2) UnitSphereTwo 1 ∧
      firstLaplaceEigenvalue (𝓡 2) (OrientationCoverWithMetric (𝓡 2) UnitSphereTwo) ≤
        firstLaplaceEigenvalue (𝓡 2) UnitSphereTwo ∧
      laplaceEigenvalue (𝓡 2) (OrientationCoverWithMetric (𝓡 2) UnitSphereTwo) 1 ≤
        laplaceEigenvalue (𝓡 2) UnitSphereTwo 1 := by
  let _ : ConnectedSpace UnitSphereTwo := TauCeti.connectedSpace_sphere (n := 2)
  have hn : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [finrank_euclideanSpace_fin]
  have hRic : ∀ (x : UnitSphereTwo) (v : TangentSpace (𝓡 2) x),
      1 * ‖v‖ ^ 2 ≤
        (CovariantDerivative.leviCivitaConnection (𝓡 2) UnitSphereTwo).ricciTensor x v v :=
    fun x v ↦ by
      rw [TauCeti.ricciTensor_sphere x v v, real_inner_self_eq_norm_sq]
      norm_num
  have hdim : ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) /
      ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) - 1)) * 1 = 2 := by
    rw [finrank_euclideanSpace_fin]; norm_num
  obtain ⟨h1, h2⟩ := lichnerowicz_firstLaplaceEigenvalue_unoriented hn 1 hRic
  rw [hdim] at h1 h2
  exact ⟨h1, h2, firstLaplaceEigenvalue_orientationCover_le,
    laplaceEigenvalue_orientationCover_le 1⟩

end OrientationCoverWitnesses

end TauCeti.Manifold
