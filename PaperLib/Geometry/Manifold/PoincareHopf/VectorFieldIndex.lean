/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorField.Pullback
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Smooth
public import TauCeti.Geometry.Manifold.Orientation.Cover.Smooth
public import TauCeti.Topology.VectorBundle.Orientation.SectionIndex

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Linear.Basic
import TauCeti.Data.SignType.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Manifold.Orientation.OpenSubset
import TauCeti.Topology.VectorBundle.Orientation.SectionIndex.Degree

/-!
# Intrinsic Local Index of a Tangent Vector Field

Defines the intrinsic integer-valued local index `PaperLib.PoincareHopf.vectorFieldIndex` of a
continuous tangent vector field on any Hausdorff boundaryless `C¹` manifold `M` (orientable or
non-orientable) modelled on an `(n + 1)`-dimensional real inner product space `E`.

## Main declarations

- `PaperLib.PoincareHopf.mfderiv_mpullback_apply`,
  `PaperLib.PoincareHopf.mpullback_eq_zero_iff`,
  `PaperLib.PoincareHopf.mpullback_eq_iff`,
  `PaperLib.PoincareHopf.mpullback_comp`,
  `PaperLib.PoincareHopf.continuous_mpullback`,
  `PaperLib.PoincareHopf.mpullback_deck_orientationCover_proj`: properties of Mathlib's
  `VectorField.mpullback` along `C¹` local diffeomorphisms and the orientation double cover.
- `PaperLib.PoincareHopf.sectionIndex_pullback_eq_of_isLocalDiffeomorph`: local diffeomorphism
  invariance of the oriented section index (both orientation-preserving and orientation-reversing).
- `PaperLib.PoincareHopf.vectorFieldIndex`,
  `PaperLib.PoincareHopf.vectorFieldIndex_eq_sectionIndex_orientationCover`,
  `PaperLib.PoincareHopf.vectorFieldIndex_eq_sectionIndex`,
  `PaperLib.PoincareHopf.vectorFieldIndex_pullback`: intrinsic index via `OrientationCover`,
  sheet independence, global orientation agreement, and local diffeomorphism invariance.
- `PaperLib.PoincareHopf.vectorFieldIndex_of_ne_zero`,
  `PaperLib.PoincareHopf.vectorFieldIndex_of_not_isolated`,
  `PaperLib.PoincareHopf.vectorFieldIndex_congr_nhds`: vanishing off isolated zeros and germ
  invariance.
- `PaperLib.PoincareHopf.vectorFieldIndex_eq_sign_det_of_hasFDerivAt`,
  `PaperLib.PoincareHopf.vectorFieldIndex_model_linear`,
  `PaperLib.PoincareHopf.vectorFieldIndex_model_sub_self`,
  `PaperLib.PoincareHopf.vectorFieldIndex_model_neg_sub_self`: transverse zero Jacobian formula and
  model-space witnesses.
-/

public section

noncomputable section

open Bundle CategoryTheory Filter Module Set TauCeti TauCeti.Manifold TopologicalSpace Topology
open scoped Manifold Topology

namespace PaperLib.PoincareHopf

/-! ### Section 1: Pullback of a tangent vector field along a local diffeomorphism -/

section Pullback

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]

/-- Along a `C¹` local diffeomorphism `f`, `VectorField.mpullback` applies `(df_y)⁻¹` to
`v (f y)`. -/
theorem mpullback_eq_mfderivToContinuousLinearEquiv_symm {f : N → M}
    (hf : IsLocalDiffeomorph I' I 1 f) (v : (x : M) → TangentSpace I x) (y : N) :
    VectorField.mpullback I' I f v y =
      (hf.mfderivToContinuousLinearEquiv one_ne_zero y).symm (v (f y)) := by
  rw [VectorField.mpullback_apply, ← hf.mfderivToContinuousLinearEquiv_coe one_ne_zero y,
    ContinuousLinearMap.inverse_equiv]
  rfl

/-- The differential of a `C¹` local diffeomorphism `f` pushes `VectorField.mpullback I' I f v`
forward to `v` along `f`. -/
theorem mfderiv_mpullback_apply {f : N → M} (hf : IsLocalDiffeomorph I' I 1 f)
    (v : (x : M) → TangentSpace I x) (y : N) :
    mfderiv I' I f y (VectorField.mpullback I' I f v y) = v (f y) := by
  rw [mpullback_eq_mfderivToContinuousLinearEquiv_symm hf,
    ← hf.mfderivToContinuousLinearEquiv_coe one_ne_zero y]
  exact (hf.mfderivToContinuousLinearEquiv one_ne_zero y).apply_symm_apply (v (f y))

/-- The pulled-back vector field along a `C¹` local diffeomorphism vanishes at `y` if and only if
`v` vanishes at `f y`. -/
theorem mpullback_eq_zero_iff {f : N → M} (hf : IsLocalDiffeomorph I' I 1 f)
    (v : (x : M) → TangentSpace I x) (y : N) :
    VectorField.mpullback I' I f v y = 0 ↔ v (f y) = 0 := by
  rw [mpullback_eq_mfderivToContinuousLinearEquiv_symm hf]
  simp

/-- Characterization of `VectorField.mpullback` along a `C¹` local diffeomorphism by its image
under `mfderiv I' I f y`. -/
theorem mpullback_eq_iff {f : N → M} (hf : IsLocalDiffeomorph I' I 1 f)
    (v : (x : M) → TangentSpace I x) (y : N) (w : TangentSpace I' y) :
    VectorField.mpullback I' I f v y = w ↔ mfderiv I' I f y w = v (f y) := by
  rw [mpullback_eq_mfderivToContinuousLinearEquiv_symm hf, ContinuousLinearEquiv.symm_apply_eq,
    ← hf.mfderivToContinuousLinearEquiv_coe one_ne_zero y, eq_comm]
  rfl

/-- Pulling back a vector field along a composite of `C¹` local diffeomorphisms equals successive
pullback. -/
theorem mpullback_comp {E'' H'' P : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
    [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''} [TopologicalSpace P]
    [ChartedSpace H'' P] {f : N → M} (hf : IsLocalDiffeomorph I' I 1 f)
    {g : P → N} (hg : IsLocalDiffeomorph I'' I' 1 g) (v : (x : M) → TangentSpace I x) (p : P) :
    VectorField.mpullback I'' I (f ∘ g) v p =
      VectorField.mpullback I'' I' g (VectorField.mpullback I' I f v) p := by
  rw [← VectorField.mpullbackWithin_univ (I := I'') (I' := I),
    ← VectorField.mpullbackWithin_univ (I := I'') (I' := I'),
    ← VectorField.mpullbackWithin_univ (I := I') (I' := I)]
  exact VectorField.mpullbackWithin_comp_of_left
    (hg.mdifferentiable one_ne_zero p).mdifferentiableWithinAt (mapsTo_univ g univ)
    (uniqueMDiffWithinAt_univ I'')
    (by
      rw [mfderivWithin_univ]
      exact ⟨hf.mfderivToContinuousLinearEquiv one_ne_zero (g p),
        hf.mfderivToContinuousLinearEquiv_coe one_ne_zero (g p)⟩)

/-- The pullback of a continuous tangent vector field along a `C¹` local diffeomorphism is
continuous (without requiring completeness of the model spaces). -/
theorem continuous_mpullback [IsManifold I 1 M] [IsManifold I' 1 N]
    {f : N → M} (hf : IsLocalDiffeomorph I' I 1 f)
    {v : (x : M) → TangentSpace I x} (hv : Continuous fun x ↦ TotalSpace.mk' E x (v x)) :
    Continuous fun y ↦ TotalSpace.mk' E' y (VectorField.mpullback I' I f v y) := by
  rw [continuous_iff_continuousAt]; intro y₀
  let g := (hf y₀).localInverse
  refine (ContinuousAt.comp (f := fun y ↦ TotalSpace.mk' E (f y) (v (f y)))
    ((hf y₀).contMDiffAt_localInverse.continuousAt_tangentMap le_rfl)
    (hv.comp hf.contMDiff.continuous).continuousAt).congr ?_
  filter_upwards [(g.open_target.inter (g.open_source.preimage hf.contMDiff.continuous)).mem_nhds
      ⟨(hf y₀).localInverse_mem_target, (hf y₀).localInverse_mem_source⟩] with y hy
  have hcomp := (mfderiv_comp y
    ((g.contMDiffOn_toFun.contMDiffAt (g.open_source.mem_nhds hy.2)).mdifferentiableAt one_ne_zero)
    (hf.mdifferentiable one_ne_zero y)).symm.trans
    ((Filter.eventuallyEq_of_mem (g.open_target.mem_nhds hy.1)
      (hf y₀).localInverse_eqOn_left).mfderiv_eq.trans mfderiv_id)
  refine TotalSpace.ext ((hf y₀).localInverse_left_inv hy.1) (heq_of_eq ?_)
  change mfderiv I I' g (f y) (v (f y)) = VectorField.mpullback I' I f v y
  have h1 := congrArg (fun L ↦ L (VectorField.mpullback I' I f v y)) hcomp
  simp only [ContinuousLinearMap.comp_apply, mfderiv_mpullback_apply hf] at h1; exact h1

private theorem tangentMap_symm_self (Φ : PartialDiffeomorph I' I N M 1)
    {p : TangentBundle I' N} (hp : p.proj ∈ Φ.source) :
    tangentMap I I' Φ.symm (tangentMap I' I Φ p) = p := by
  have hcomp := (mfderiv_comp p.proj (Φ.symm.mdifferentiableAt one_ne_zero (Φ.map_source hp))
    (Φ.mdifferentiableAt one_ne_zero hp)).symm.trans ((Filter.eventuallyEq_of_mem
    (Φ.open_source.mem_nhds hp) fun _ hx ↦ Φ.left_inv hx).mfderiv_eq.trans mfderiv_id)
  exact TotalSpace.ext (Φ.left_inv hp) (heq_of_eq (congrArg (fun L ↦ L p.snd) hcomp))

private theorem exists_isolating_nhds_mpullback_iff {f : N → M} (hf : IsLocalDiffeomorph I' I 1 f)
    {v : (x : M) → TangentSpace I x} {y : N} :
    (∃ U, IsOpen U ∧ y ∈ U ∧ ∀ x ∈ U, VectorField.mpullback I' I f v x = 0 → x = y) ↔
      (∃ V, IsOpen V ∧ f y ∈ V ∧ ∀ z ∈ V, v z = 0 → z = f y) := by
  obtain ⟨Φ, hyΦ, -, hEq⟩ := (hf y).exists_partialDiffeomorph_eqOn univ_mem
  refine ⟨fun ⟨U, hU, hyU, hUy⟩ ↦ ⟨Φ '' (U ∩ Φ.source),
      Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source (hU.inter Φ.open_source)
        inter_subset_right, ⟨y, ⟨hyU, hyΦ⟩, (hEq hyΦ).symm⟩, ?_⟩,
    fun ⟨V, hV, hfyV, hVz⟩ ↦ ⟨Φ.source ∩ f ⁻¹' V,
      Φ.open_source.inter (hV.preimage hf.contMDiff.continuous), ⟨hyΦ, hfyV⟩, fun x hx hvx ↦
        Φ.injOn hx.1 hyΦ (by
          rw [← hEq hx.1, ← hEq hyΦ]
          exact hVz (f x) hx.2 ((mpullback_eq_zero_iff hf v x).1 hvx))⟩⟩
  rintro _ ⟨x, ⟨hxU, hxΦ⟩, rfl⟩ hvx
  rw [← hEq hxΦ] at hvx
  rw [hUy x hxU ((mpullback_eq_zero_iff hf v x).2 hvx), hEq hyΦ]

end Pullback

section OrientationCoverPullback

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- The pullback of a vector field to the orientation double cover is invariant under the deck
involution. -/
theorem mpullback_deck_orientationCover_proj (v : (x : M) → TangentSpace I x)
    (p : OrientationCover I M) :
    VectorField.mpullback I I (OrientationCover.deckDiffeomorph (I := I) (M := M) 1)
      (VectorField.mpullback I I VectorBundleOrientationCover.proj v) p =
      VectorField.mpullback I I VectorBundleOrientationCover.proj v p := by
  rw [← mpullback_comp
    (OrientationCover.isLocalDiffeomorph_proj (I := I) (M := M) (n := 1))
    (OrientationCover.deckDiffeomorph (I := I) (M := M) 1).isLocalDiffeomorph v p]
  have hcomp :
      (VectorBundleOrientationCover.proj : OrientationCover I M → M) ∘
        (OrientationCover.deckDiffeomorph (I := I) (M := M) 1) =
      VectorBundleOrientationCover.proj := funext fun q ↦ by
    rw [Function.comp_apply, OrientationCover.deckDiffeomorph_apply,
      VectorBundleOrientationCover.proj_deck]
  rw [hcomp]

end OrientationCoverPullback

/-! ### Section 2: Local diffeomorphism invariance of oriented section indices -/

section OrientedInvariance

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ} {M N : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) 1 M] [TopologicalSpace N] [T2Space N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) 1 N]

/-- Pullback of a linear trivialization `eM` of `TM` along a `C¹` partial diffeomorphism
`Φ : N → M`, defined over `Φ.source ∩ Φ ⁻¹' eM.baseSet`. -/
private def pullbackTangentTrivialization (Φ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) N M 1)
    (eM : Trivialization E (π E (TangentSpace 𝓘(ℝ, E) : M → Type))) :
    Trivialization E (π E (TangentSpace 𝓘(ℝ, E) : N → Type)) where
  toFun p := (p.proj, (eM (tangentMap 𝓘(ℝ, E) 𝓘(ℝ, E) Φ p)).2)
  invFun q := tangentMap 𝓘(ℝ, E) 𝓘(ℝ, E) Φ.symm (eM.invFun (Φ q.1, q.2))
  source := π E (TangentSpace 𝓘(ℝ, E)) ⁻¹' (Φ.source ∩ Φ ⁻¹' eM.baseSet)
  target := (Φ.source ∩ Φ ⁻¹' eM.baseSet) ×ˢ Set.univ
  baseSet := Φ.source ∩ Φ ⁻¹' eM.baseSet
  open_baseSet := Φ.toOpenPartialHomeomorph.isOpen_inter_preimage eM.open_baseSet
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl
  map_source' _ hp := ⟨hp, mem_univ _⟩
  map_target' q hq := by
    have hproj : (eM.invFun (Φ q.1, q.2)).proj = Φ q.1 := eM.proj_symm_apply' hq.1.2
    have hleft : Φ.symm (Φ q.1) = q.1 := Φ.left_inv hq.1.1
    change Φ.symm (eM.invFun (Φ q.1, q.2)).proj ∈ Φ.source ∩ Φ ⁻¹' eM.baseSet
    rw [hproj, hleft]; exact hq.1
  left_inv' p hp := by
    have hsrc : tangentMap 𝓘(ℝ, E) 𝓘(ℝ, E) Φ p ∈ eM.source := eM.mem_source.2 hp.2
    have h1 : (Φ p.proj, (eM (tangentMap 𝓘(ℝ, E) 𝓘(ℝ, E) Φ p)).2) =
        eM (tangentMap 𝓘(ℝ, E) 𝓘(ℝ, E) Φ p) := Prod.ext (eM.coe_fst hsrc).symm rfl
    have heM : eM.invFun (Φ p.proj, (eM (tangentMap 𝓘(ℝ, E) 𝓘(ℝ, E) Φ p)).2) =
        tangentMap 𝓘(ℝ, E) 𝓘(ℝ, E) Φ p := by rw [h1]; exact eM.left_inv hsrc
    rw [heM]; exact tangentMap_symm_self Φ hp.1
  right_inv' q hq := by
    have hproj : (eM.invFun (Φ q.1, q.2)).proj = Φ q.1 := eM.proj_symm_apply' hq.1.2
    have hleft : Φ.symm (Φ q.1) = q.1 := Φ.left_inv hq.1.1
    have hbase : Φ.symm (eM.invFun (Φ q.1, q.2)).proj = q.1 := by rw [hproj, hleft]
    refine Prod.ext hbase ?_
    have htg : tangentMap 𝓘(ℝ, E) 𝓘(ℝ, E) Φ
        (tangentMap 𝓘(ℝ, E) 𝓘(ℝ, E) Φ.symm (eM.invFun (Φ q.1, q.2))) =
        eM.invFun (Φ q.1, q.2) :=
      tangentMap_symm_self Φ.symm (by rw [hproj]; exact Φ.map_source hq.1.1)
    rw [htg]
    exact (congrArg Prod.snd (eM.right_inv (eM.mem_target.2
      (show (Φ q.1, q.2).1 ∈ eM.baseSet from hq.1.2))) : (eM (eM.invFun (Φ q.1, q.2))).2 = q.2)
  open_source := (Φ.toOpenPartialHomeomorph.isOpen_inter_preimage eM.open_baseSet).preimage
    (FiberBundle.continuous_proj E (TangentSpace 𝓘(ℝ, E)))
  open_target := (Φ.toOpenPartialHomeomorph.isOpen_inter_preimage eM.open_baseSet).prod isOpen_univ
  continuousOn_toFun p hp :=
    ((FiberBundle.continuous_proj E (TangentSpace 𝓘(ℝ, E))).continuousAt.prodMk
      (continuous_snd.continuousAt.comp ((eM.continuousOn.continuousAt (eM.open_source.mem_nhds
        ((eM.mem_source (x := tangentMap 𝓘(ℝ, E) 𝓘(ℝ, E) Φ p)).2 hp.2))).comp
          ((Φ.contMDiffOn_toFun.contMDiffAt
            (Φ.open_source.mem_nhds hp.1)).continuousAt_tangentMap le_rfl)))).continuousWithinAt
  continuousOn_invFun q hq := by
    have hpair : ContinuousAt (fun r : N × E ↦ (Φ r.1, r.2)) q :=
      ((Φ.contMDiffOn_toFun.continuousOn.continuousAt
        (Φ.open_source.mem_nhds hq.1.1)).comp continuous_fst.continuousAt).prodMk
        continuous_snd.continuousAt
    have heM : ContinuousAt eM.invFun (Φ q.1, q.2) :=
      eM.toOpenPartialHomeomorph.continuousOn_invFun.continuousAt (eM.open_target.mem_nhds
        (eM.mem_target.2 (show (Φ q.1, q.2).1 ∈ eM.baseSet from hq.1.2)))
    have hproj : (eM.invFun (Φ q.1, q.2)).proj = Φ q.1 := eM.proj_symm_apply' hq.1.2
    have htg : ContinuousAt (tangentMap 𝓘(ℝ, E) 𝓘(ℝ, E) Φ.symm)
        (eM.invFun (Φ q.1, q.2)) :=
      (Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds
        (by rw [hproj]; exact Φ.map_source hq.1.1))).continuousAt_tangentMap le_rfl
    exact (ContinuousAt.comp (f := fun r : N × E ↦ eM.invFun (Φ r.1, r.2)) htg
      (ContinuousAt.comp (f := fun r : N × E ↦ (Φ r.1, r.2)) heM hpair)).continuousWithinAt

private instance pullbackTangentTrivialization_isLinear
    (Φ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) N M 1)
    (eM : Trivialization E (π E (TangentSpace 𝓘(ℝ, E) : M → Type))) [eM.IsLinear ℝ] :
    (pullbackTangentTrivialization Φ eM).IsLinear ℝ where
  linear x hx :=
    { map_add := fun u v ↦ by
        change (eM (TotalSpace.mk' E (Φ x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ x (u + v)))).2 = _
        rw [map_add]; exact (eM.linear ℝ hx.2).map_add _ _
      map_smul := fun c u ↦ by
        change (eM (TotalSpace.mk' E (Φ x)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ x (c • u)))).2 = _
        rw [map_smul]; exact (eM.linear ℝ hx.2).map_smul c _ }

omit [T2Space M] [T2Space N] in
/-- On a point where `f = Φ` preserves orientations, the pullback trivialization reads `oN x` as
the same model orientation that `eM` reads `oM (f x)` as. -/
private theorem pullbackTangentTrivialization_mapOrientation {f : N → M}
    (Φ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) N M 1) (hEq : EqOn f Φ Φ.source)
    (eM : Trivialization E (π E (TangentSpace 𝓘(ℝ, E) : M → Type))) [eM.IsLinear ℝ]
    (oN : Manifold.Orientation 𝓘(ℝ, E) N (Fin (n + 1)))
    (oM : Manifold.Orientation 𝓘(ℝ, E) M (Fin (n + 1)))
    {x : N} (hx : x ∈ (pullbackTangentTrivialization Φ eM).baseSet)
    (hpres : Manifold.Orientation.IsOrientationPreservingAt oN oM f x) :
    (pullbackTangentTrivialization Φ eM).mapOrientation (Fin (n + 1)) hx (oN.orientationAt x) =
      eM.mapOrientation (Fin (n + 1)) (hEq hx.1 ▸ hx.2) (oM.orientationAt (f x)) := by
  obtain ⟨D, hD, hmap⟩ := (Manifold.Orientation.isOrientationPreservingAt_iff oN oM f x).1 hpres
  have hmf : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ x :=
    (Filter.eventuallyEq_of_mem (Φ.open_source.mem_nhds hx.1) hEq).mfderiv_eq
      (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E))
  rw [Trivialization.mapOrientation_apply, Trivialization.mapOrientation_apply, ← hmap,
    ← _root_.Orientation.map_trans]
  refine congrArg (fun L ↦ _root_.Orientation.map (Fin (n + 1)) L (oN.orientationAt x)) ?_
  ext w
  change (eM (TotalSpace.mk' E (Φ x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ x w))).2 =
    (eM (TotalSpace.mk' E (f x) (D w))).2
  have hDw : D w = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x w := congrArg (fun L ↦ L w) hD
  rw [hDw, hmf, hEq hx.1]

/-- An orientation-preserving local diffeomorphism carries the local orientation of `N` at `y`
(read in `U`) to the local orientation of `M` at `f y` (read in `V`). -/
private theorem localHomologyMap_toHomologicalOrientation_of_isOrientationPreservingAt
    (hE : finrank ℝ E = n + 1)
    (oN : Manifold.Orientation 𝓘(ℝ, E) N (Fin (n + 1)))
    (oM : Manifold.Orientation 𝓘(ℝ, E) M (Fin (n + 1)))
    {f : N → M} (hf : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) 1 f)
    {y : N} (hpres : Manifold.Orientation.IsOrientationPreservingAt oN oM f y)
    {U : Set N} (hUo : IsOpen U) (hyU : y ∈ U) {V : Set M} (hVo : IsOpen V) (hfyV : f y ∈ V)
    (hfUV : MapsTo f U V) (hUinj : ∀ x ∈ U, f x = f y → x = y) :
    let fUV : C(U, V) := ⟨fun x ↦ ⟨f x.val, hfUV x.property⟩,
      (hf.contMDiff.continuous.comp continuous_subtypeVal).subtype_mk _⟩
    localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) fUV
        (S := {⟨y, hyU⟩}) (T := {⟨f y, hfyV⟩})
        (fun x hx ↦ Subtype.ext (hUinj x.val x.property (congrArg Subtype.val hx))) (n + 1)
        ((hUo.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨y, hyU⟩ (n + 1)).symm
          (oN.toHomologicalOrientation hE y)).val =
      ((hVo.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨f y, hfyV⟩ (n + 1)).symm
        (oM.toHomologicalOrientation hE (f y))).val := by
  intro fUV
  set Z := ModuleCat.of ℤ (ULift.{0} ℤ); set φ := chartAt E y; set χ := chartAt E (f y)
  let f' : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f y
  have hdiff : HasFDerivAt (χ ∘ f ∘ φ.symm) f' (φ y) := by
    have h2 : HasFDerivAt (χ ∘ f ∘ φ.symm)
        ((tangentSpaceCastModel 𝓘(ℝ, E) (f y) : _ →L[ℝ] E).comp
          ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f y).comp
            (tangentSpaceCastModel 𝓘(ℝ, E) y).symm.toContinuousLinearMap)) (φ y) := by
      simpa [writtenInExtChartAt, extChartAt, φ, χ, hasFDerivWithinAt_univ] using
        (hf.mdifferentiable one_ne_zero y).hasMFDerivAt.2
    convert h2 using 1; ext w; rfl
  obtain ⟨D, hD, hmap⟩ := (Manifold.Orientation.isOrientationPreservingAt_iff oN oM f y).1 hpres
  let D' : E ≃L[ℝ] E := D
  have hD' : (D' : E →L[ℝ] E) = f' := hD
  have hdet : f'.det ≠ 0 := hD' ▸ (LinearEquiv.isUnit_det' D'.toLinearEquiv).ne_zero
  have hcard : Fintype.card (Fin (n + 1)) = finrank ℝ E := by rw [Fintype.card_fin, hE]
  let ωN : _root_.Orientation ℝ E (Fin (n + 1)) := oN.orientationAt y
  let ωM : _root_.Orientation ℝ E (Fin (n + 1)) := oM.orientationAt (f y)
  have horient : (SignType.sign f'.det : ℤ) •
      (χ.localOrientationOfOrientedChart (mem_chart_source E (f y)) ωN hE).val =
      (χ.localOrientationOfOrientedChart (mem_chart_source E (f y)) ωM hE).val := by
    have hdet' : LinearMap.det (D'.toLinearEquiv : E →ₗ[ℝ] E) = f'.det := by rw [← hD']; rfl
    rcases hdet.lt_or_gt with hneg | hpos
    · have hω : ωM = -ωN := hmap.symm.trans ((_root_.Orientation.map_eq_neg_iff_det_neg ωN
        D'.toLinearEquiv hcard).2 (hdet'.symm ▸ hneg))
      rw [hω, OpenPartialHomeomorph.localOrientationOfOrientedChart_neg, LocalOrientation.coe_neg,
        sign_neg hneg]; simp
    · have hω : ωM = ωN := hmap.symm.trans ((_root_.Orientation.map_eq_iff_det_pos ωN
        D'.toLinearEquiv hcard).2 (hdet'.symm ▸ hpos))
      rw [hω, sign_pos hpos]; simp
  have hrestrict := φ.localHomologyMap_restrict_localOrientationOfOrientedChart ωN hE χ
    ⟨f, hf.contMDiff.continuous⟩ (mem_chart_source E y) (mem_chart_source E (f y))
    hUo hyU hUinj hdiff hdet
  rw [horient, ← localOrientationOfManifoldOrientation_eq oN hE y,
    ← localOrientationOfManifoldOrientation_eq oM hE (f y)] at hrestrict
  apply (ConcreteCategory.bijective_of_isIso (localHomologyIsoOfIsOpenEmbedding Z
    hVo.isOpenEmbedding_subtypeVal ⟨f y, hfyV⟩ (n + 1)).hom).1
  rw [localHomologyIsoOfIsOpenEmbedding_hom,
    hVo.isOpenEmbedding_subtypeVal.localHomologyMap_localOrientationEquiv_symm,
    ← ConcreteCategory.comp_apply, Manifold.Orientation.toHomologicalOrientation_apply,
    Manifold.Orientation.toHomologicalOrientation_apply]
  have hfUV_pre : fUV ⁻¹' {⟨f y, hfyV⟩} ⊆ {⟨y, hyU⟩} :=
    fun x hx ↦ Subtype.ext (hUinj x.val x.property (congrArg Subtype.val hx))
  have hsub_pre : (ContinuousMap.subtypeVal V) ⁻¹' {f y} ⊆ {⟨f y, hfyV⟩} :=
    fun _ hx ↦ Subtype.ext hx
  exact (ConcreteCategory.congr_hom (localHomologyMap_comp Z fUV (ContinuousMap.subtypeVal V)
    hfUV_pre hsub_pre (n + 1)) _).trans hrestrict

/-- **Local diffeomorphism invariance of the oriented section index.** For oriented boundaryless
`C¹` manifolds `(N, oN)` and `(M, oM)` of dimension `n + 1` and any `C¹` local diffeomorphism
`f : N → M` (whether orientation-preserving or orientation-reversing at `y`), the local section
index of the pulled-back vector field `f^* v` at `y` equals that of `v` at `f y`. -/
theorem sectionIndex_pullback_eq_of_isLocalDiffeomorph (hE : finrank ℝ E = n + 1)
    (oN : Manifold.Orientation 𝓘(ℝ, E) N (Fin (n + 1)))
    (oM : Manifold.Orientation 𝓘(ℝ, E) M (Fin (n + 1)))
    {f : N → M} (hf : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) 1 f)
    {v : (x : M) → TangentSpace 𝓘(ℝ, E) x}
    (hv : Continuous fun x ↦ TotalSpace.mk' E x (v x)) (y : N) :
    oN.toVectorBundleOrientation.sectionIndex hE (oN.toHomologicalOrientation hE)
        (continuous_mpullback hf hv) y =
      oM.toVectorBundleOrientation.sectionIndex hE (oM.toHomologicalOrientation hE) hv (f y) := by
  suffices hmain : ∀ oN' : Manifold.Orientation 𝓘(ℝ, E) N (Fin (n + 1)),
      Manifold.Orientation.IsOrientationPreservingAt oN' oM f y →
      oN'.toVectorBundleOrientation.sectionIndex hE (oN'.toHomologicalOrientation hE)
          (continuous_mpullback hf hv) y =
        oM.toVectorBundleOrientation.sectionIndex hE (oM.toHomologicalOrientation hE) hv (f y) by
    rcases (hf y).isOrientationPreservingAt_or_isOrientationReversingAt one_ne_zero oN oM with
      hpres | hrev
    · exact hmain oN hpres
    · simpa only [Manifold.Orientation.toVectorBundleOrientation_neg,
        Manifold.Orientation.toHomologicalOrientation_neg, VectorBundleOrientation.sectionIndex_neg,
        VectorBundleOrientation.sectionIndex_neg_manifold, neg_neg] using
        hmain (-oN) ((Manifold.Orientation.isOrientationPreservingAt_neg_left oN oM f y).2 hrev)
  intro oN' hpres
  by_cases hiso : ∃ V, IsOpen V ∧ f y ∈ V ∧ ∀ z ∈ V, v z = 0 → z = f y
  · obtain ⟨V₀, hV₀o, hfyV₀, hV₀z⟩ := hiso
    obtain ⟨Φ, hyΦ, -, hEq⟩ := (hf y).exists_partialDiffeomorph_eqOn univ_mem
    set eM := trivializationAt E (TangentSpace 𝓘(ℝ, E)) (f y)
    have hfy_eM : f y ∈ eM.baseSet := FiberBundle.mem_baseSet_trivializationAt' (f y)
    set ω := eM.mapOrientation (Fin (n + 1)) hfy_eM (oM.toVectorBundleOrientation (f y))
    obtain ⟨W₁, hW₁sub, hW₁o, hfyW₁⟩ := mem_nhds_iff.1
      (oM.toVectorBundleOrientation.eventually_mapOrientation_eq (by rw [Fintype.card_fin, hE])
        eM hfy_eM)
    obtain ⟨W₂, hW₂sub, hW₂o, hyW₂⟩ := mem_nhds_iff.1
      (Manifold.Orientation.eventually_isOrientationPreservingAt (hf.contMDiff y) hpres)
    set U : Set N := Φ.source ∩ W₂ ∩ f ⁻¹' (V₀ ∩ eM.baseSet ∩ W₁)
    have hUo : IsOpen U := (Φ.open_source.inter hW₂o).inter
      (((hV₀o.inter eM.open_baseSet).inter hW₁o).preimage hf.contMDiff.continuous)
    have hyU : y ∈ U := ⟨⟨hyΦ, hyW₂⟩, ⟨⟨hfyV₀, hfy_eM⟩, hfyW₁⟩⟩
    set V : Set M := Φ '' U
    have hUΦ : U ⊆ Φ.source := fun _ hx ↦ hx.1.1
    have hVo : IsOpen V := Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source hUo hUΦ
    have hfyV : f y ∈ V := ⟨y, hyU, (hEq hyΦ).symm⟩
    have hfUV : MapsTo f U V := fun x hx ↦ ⟨x, hx, (hEq (hUΦ hx)).symm⟩
    have hVeM : V ⊆ eM.baseSet := fun _ ⟨x, hx, h⟩ ↦
      h ▸ (hEq (hUΦ hx)).symm ▸ hx.2.1.2
    have hVz : ∀ z ∈ V, v z = 0 → z = f y := fun _ ⟨x, hx, h⟩ hvx ↦ by
      subst h; rw [← hEq (hUΦ hx)] at hvx ⊢; exact hV₀z (f x) hx.2.1.1 hvx
    have hUinj : ∀ x ∈ U, f x = f y → x = y := fun x hx hfx ↦
      Φ.injOn (hUΦ hx) hyΦ (by rw [← hEq (hUΦ hx), ← hEq hyΦ, hfx])
    have hoM_V : ∀ z (hz : z ∈ V), eM.mapOrientation (Fin (n + 1)) (hVeM hz)
        (oM.toVectorBundleOrientation z) = ω := fun _ ⟨x, hx, h⟩ ↦ by
      subst h; exact hW₁sub ((hEq (hUΦ hx)).symm ▸ hx.2.2) (hVeM ⟨x, hx, rfl⟩)
    set eN := pullbackTangentTrivialization Φ eM
    have hUeN : U ⊆ eN.baseSet := fun x hx ↦
      ⟨hx.1.1, show Φ x ∈ eM.baseSet by rw [← hEq hx.1.1]; exact hx.2.1.2⟩
    have hoN_U : ∀ x (hx : x ∈ U), eN.mapOrientation (Fin (n + 1)) (hUeN hx)
        (oN'.toVectorBundleOrientation x) = ω := fun x hx ↦ by
      rw [Manifold.Orientation.toVectorBundleOrientation_apply,
        pullbackTangentTrivialization_mapOrientation Φ hEq eM oN' oM (hUeN hx) (hW₂sub hx.1.2),
        ← Manifold.Orientation.toVectorBundleOrientation_apply]
      exact hoM_V (f x) (hfUV hx)
    let fUV : C(U, V) := ⟨fun x ↦ ⟨f x.val, hfUV x.property⟩,
      (hf.contMDiff.continuous.comp continuous_subtypeVal).subtype_mk _⟩
    let σM : C(V, E) := ⟨fun z ↦ (eM (TotalSpace.mk' E z.val (v z.val))).2,
      continuous_snd.comp (eM.continuousOn.comp_continuous (hv.comp continuous_subtypeVal)
        fun z ↦ eM.mem_source.2 (hVeM z.property))⟩
    have hσMz : σM ⁻¹' ({0} : Set E) ⊆ {(⟨f y, hfyV⟩ : V)} := fun z hz ↦ Subtype.ext
      (hVz z.val z.property (not_ne_iff.1 ((eM.snd_apply_ne_zero_iff ℝ (hVeM z.property)).not.1
        (not_not.2 hz))))
    have hfUVz : fUV ⁻¹' {(⟨f y, hfyV⟩ : V)} ⊆ {(⟨y, hyU⟩ : U)} := fun x hx ↦
      Subtype.ext (hUinj x.val x.property (congrArg Subtype.val hx))
    have hσN_eq : ∀ x : U, (σM.comp fUV) x =
        (eN (TotalSpace.mk' E x.val
          (VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) f v x.val))).2 := fun x ↦ by
      have hmf : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ x.val =
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x.val :=
        (Filter.eventuallyEq_of_mem (Φ.open_source.mem_nhds (hUΦ x.property)) hEq).symm.mfderiv_eq
          (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E))
      have hval : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ x.val
            (VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) f v x.val) : E) =
          v (f x.val) := by rw [hmf]; exact mfderiv_mpullback_apply hf v x.val
      change (eM (TotalSpace.mk' E (f x.val) (v (f x.val)))).2 =
        (eM (TotalSpace.mk' E (Φ x.val)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ x.val
            (VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) f v x.val)))).2
      have hpt : TotalSpace.mk' E (f x.val) (v (f x.val)) =
          TotalSpace.mk' E (Φ x.val) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ x.val
            (VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) f v x.val)) :=
        TotalSpace.ext (hEq (hUΦ x.property)) (heq_of_eq hval.symm)
      rw [hpt]
    have hN := oN'.toVectorBundleOrientation.localHomologyMap_eq_sectionIndex_smul hE
      (oN'.toHomologicalOrientation hE) (continuous_mpullback hf hv) eN hUo hyU
      (fun x hx hvx ↦ hUinj x hx
        (hV₀z (f x) hx.2.1.1 ((mpullback_eq_zero_iff hf v x).1 hvx)))
      hUeN hoN_U (σM.comp fUV) hσN_eq ((preimage_mono hσMz).trans hfUVz)
    rw [← localHomologyMap_comp _ fUV σM hfUVz hσMz, ConcreteCategory.comp_apply,
      localHomologyMap_toHomologicalOrientation_of_isOrientationPreservingAt hE oN' oM hf hpres
        hUo hyU hVo hfyV hfUV hUinj,
      oM.toVectorBundleOrientation.localHomologyMap_eq_sectionIndex_smul hE
        (oM.toHomologicalOrientation hE) hv eM hVo hfyV hVz hVeM hoM_V σM
        (fun _ ↦ rfl) hσMz] at hN
    rw [← ω.kronecker_localCohomologyClass_zsmul hE
        (oN'.toVectorBundleOrientation.sectionIndex hE (oN'.toHomologicalOrientation hE)
          (continuous_mpullback hf hv) y),
      ← hN, ω.kronecker_localCohomologyClass_zsmul hE]
  · rw [VectorBundleOrientation.sectionIndex_of_not_isolated _ _ _ _
        ((exists_isolating_nhds_mpullback_iff hf).not.2 hiso),
      VectorBundleOrientation.sectionIndex_of_not_isolated _ _ _ _ hiso]

/-- Local section indices depend only on the germ of the section near the point. -/
private theorem sectionIndex_congr_nhds (hE : finrank ℝ E = n + 1)
    (o : VectorBundleOrientation E (TangentSpace 𝓘(ℝ, E) : M → Type) (Fin (n + 1)))
    (oM : HomologicalOrientation M E (n + 1))
    {v₁ v₂ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
    (hv₁ : Continuous fun x ↦ TotalSpace.mk' E x (v₁ x))
    (hv₂ : Continuous fun x ↦ TotalSpace.mk' E x (v₂ x))
    {z : M} (hfg : v₁ =ᶠ[𝓝 z] v₂) :
    o.sectionIndex hE oM hv₁ z = o.sectionIndex hE oM hv₂ z := by
  obtain ⟨W, hWsub, hWo, hzW⟩ := mem_nhds_iff.1 hfg
  have hiso_iff : (∃ U, IsOpen U ∧ z ∈ U ∧ ∀ x ∈ U, v₁ x = 0 → x = z) ↔
      (∃ U, IsOpen U ∧ z ∈ U ∧ ∀ x ∈ U, v₂ x = 0 → x = z) :=
    ⟨fun ⟨U, hUo, hzU, hUz⟩ ↦ ⟨U ∩ W, hUo.inter hWo, ⟨hzU, hzW⟩,
        fun x hx h ↦ hUz x hx.1 ((hWsub hx.2).trans h)⟩,
     fun ⟨U, hUo, hzU, hUz⟩ ↦ ⟨U ∩ W, hUo.inter hWo, ⟨hzU, hzW⟩,
        fun x hx h ↦ hUz x hx.1 ((hWsub hx.2).symm.trans h)⟩⟩
  by_cases h1 : ∃ U, IsOpen U ∧ z ∈ U ∧ ∀ x ∈ U, v₁ x = 0 → x = z
  · obtain ⟨U, hUo, hzU, hUz⟩ := h1
    set V := U ∩ W
    have hVz₁ : ∀ x ∈ V, v₁ x = 0 → x = z := fun x hx h ↦ hUz x hx.1 h
    have hVz₂ : ∀ x ∈ V, v₂ x = 0 → x = z :=
      fun x hx h ↦ hUz x hx.1 ((hWsub hx.2).trans h)
    rw [VectorBundleOrientation.sectionIndex_eq o hE oM hv₁ (hUo.inter hWo) ⟨hzU, hzW⟩ hVz₁,
      VectorBundleOrientation.sectionIndex_eq o hE oM hv₂ (hUo.inter hWo) ⟨hzU, hzW⟩ hVz₂]
    congr 1; congr 1; congr 1; congr 1; congr 1; congr 1; congr 1
    apply TopPair.hom_ext_of_fst; ext x
    erw [thomPairMapOfNeZero_fst_apply, thomPairMapOfNeZero_fst_apply]
    exact congrArg (TotalSpace.mk' E x.val) (hWsub x.property.2)
  · rw [VectorBundleOrientation.sectionIndex_of_not_isolated _ _ _ _ h1,
      VectorBundleOrientation.sectionIndex_of_not_isolated _ _ _ _ (hiso_iff.not.1 h1)]

end OrientedInvariance

/-! ### Section 3: Intrinsic local index of a tangent vector field -/

section IntrinsicIndex

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ} {M N : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) 1 M] [TopologicalSpace N] [T2Space N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) 1 N]

/-- The canonical `Fin (n + 1)`-indexed orientation of the orientation double cover of `M`. -/
private abbrev canonicalOrientationFin (hE : finrank ℝ E = n + 1) :
    Manifold.Orientation 𝓘(ℝ, E) (OrientationCover 𝓘(ℝ, E) M) (Fin (n + 1)) :=
  (OrientationCover.canonicalOrientation (I := 𝓘(ℝ, E)) (M := M)).reindex (finCongr hE)

/-- **Intrinsic local index of a continuous tangent vector field.** Defined on any Hausdorff
boundaryless `C¹` manifold `M` (orientable or non-orientable) of dimension `n + 1` by pulling back
to the orientation double cover and taking the oriented section index at a lift over `z`. -/
def vectorFieldIndex (hE : finrank ℝ E = n + 1) {v : (x : M) → TangentSpace 𝓘(ℝ, E) x}
    (hv : Continuous fun x ↦ TotalSpace.mk' E x (v x)) (z : M) : ℤ :=
  (canonicalOrientationFin (M := M) hE).toVectorBundleOrientation.sectionIndex hE
    ((canonicalOrientationFin (M := M) hE).toHomologicalOrientation hE)
    (continuous_mpullback
      (OrientationCover.isLocalDiffeomorph_proj (I := 𝓘(ℝ, E)) (M := M) (n := 1)) hv)
    ⟨z, (Module.finBasis ℝ E).orientation⟩

/-- **Sheet independence.** The intrinsic local index at `p.proj` equals the oriented section index
of the pulled-back vector field on the orientation double cover at every lift `p`. -/
theorem vectorFieldIndex_eq_sectionIndex_orientationCover (hE : finrank ℝ E = n + 1)
    {v : (x : M) → TangentSpace 𝓘(ℝ, E) x}
    (hv : Continuous fun x ↦ TotalSpace.mk' E x (v x)) (p : OrientationCover 𝓘(ℝ, E) M) :
    vectorFieldIndex hE hv p.proj =
      ((OrientationCover.canonicalOrientation (I := 𝓘(ℝ, E)) (M := M)).reindex (finCongr hE)
        ).toVectorBundleOrientation.sectionIndex hE
        (((OrientationCover.canonicalOrientation (I := 𝓘(ℝ, E)) (M := M)).reindex (finCongr hE)
          ).toHomologicalOrientation hE)
        (continuous_mpullback
          (OrientationCover.isLocalDiffeomorph_proj (I := 𝓘(ℝ, E)) (M := M) (n := 1)) hv) p := by
  let p₀ : OrientationCover 𝓘(ℝ, E) M := ⟨p.proj, (Module.finBasis ℝ E).orientation⟩
  change (canonicalOrientationFin (M := M) hE).toVectorBundleOrientation.sectionIndex hE
    ((canonicalOrientationFin (M := M) hE).toHomologicalOrientation hE)
    (continuous_mpullback
      (OrientationCover.isLocalDiffeomorph_proj (I := 𝓘(ℝ, E)) (M := M) (n := 1)) hv) p₀ = _
  rcases _root_.Orientation.eq_or_eq_neg p.orientation (Module.finBasis ℝ E).orientation
      (by simp) with h | h
  · rw [show p = p₀ from VectorBundleOrientationCover.ext rfl (heq_of_eq h)]
  · have hdeck := sectionIndex_pullback_eq_of_isLocalDiffeomorph hE
      (canonicalOrientationFin (M := M) hE) (canonicalOrientationFin (M := M) hE)
      (OrientationCover.deckDiffeomorph (I := 𝓘(ℝ, E)) (M := M) 1).isLocalDiffeomorph
      (continuous_mpullback
        (OrientationCover.isLocalDiffeomorph_proj (I := 𝓘(ℝ, E)) (M := M) (n := 1)) hv) p₀
    rw [OrientationCover.deckDiffeomorph_apply] at hdeck
    rw [show p = VectorBundleOrientationCover.deck p₀ from by
        rw [VectorBundleOrientationCover.deck_apply]
        exact VectorBundleOrientationCover.ext rfl (heq_of_eq h), ← hdeck]
    exact sectionIndex_congr_nhds hE _ _ _ _
      (.of_forall fun q ↦ (mpullback_deck_orientationCover_proj v q).symm)

/-- **Global orientation agreement.** For any global orientation `o` on `M`, the intrinsic local
index of `v` at `z` coincides with the oriented section index determined by `o`. -/
theorem vectorFieldIndex_eq_sectionIndex (hE : finrank ℝ E = n + 1)
    (o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (n + 1)))
    {v : (x : M) → TangentSpace 𝓘(ℝ, E) x}
    (hv : Continuous fun x ↦ TotalSpace.mk' E x (v x)) (z : M) :
    vectorFieldIndex hE hv z =
      o.toVectorBundleOrientation.sectionIndex hE (o.toHomologicalOrientation hE) hv z :=
  sectionIndex_pullback_eq_of_isLocalDiffeomorph hE (canonicalOrientationFin (M := M) hE) o
    (OrientationCover.isLocalDiffeomorph_proj (I := 𝓘(ℝ, E)) (M := M) (n := 1)) hv
    ⟨z, (Module.finBasis ℝ E).orientation⟩

/-- **Local diffeomorphism invariance of the intrinsic index.** For any `C¹` local diffeomorphism
`f : N → M` between boundaryless `C¹` manifolds, `vectorFieldIndex` of `f^* v` at `y` equals
`vectorFieldIndex` of `v` at `f y`. -/
theorem vectorFieldIndex_pullback (hE : finrank ℝ E = n + 1) {f : N → M}
    (hf : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) 1 f)
    {v : (x : M) → TangentSpace 𝓘(ℝ, E) x}
    (hv : Continuous fun x ↦ TotalSpace.mk' E x (v x)) (y : N) :
    vectorFieldIndex hE (continuous_mpullback hf hv) y =
      vectorFieldIndex hE hv (f y) := by
  let q : OrientationCover 𝓘(ℝ, E) N := ⟨y, (Module.finBasis ℝ E).orientation⟩
  let p : OrientationCover 𝓘(ℝ, E) M := ⟨f y, (Module.finBasis ℝ E).orientation⟩
  let hprojM := isLocalDiffeomorph_iff.1
    (OrientationCover.isLocalDiffeomorph_proj (I := 𝓘(ℝ, E)) (M := M) (n := 1))
  let hprojN := isLocalDiffeomorph_iff.1
    (OrientationCover.isLocalDiffeomorph_proj (I := 𝓘(ℝ, E)) (M := N) (n := 1))
  let σ := (hprojM p).localInverse
  let W : Opens (OrientationCover 𝓘(ℝ, E) N) :=
    ⟨(f ∘ VectorBundleOrientationCover.proj) ⁻¹' σ.source, σ.open_source.preimage
      (hf.contMDiff.continuous.comp VectorBundleOrientationCover.continuous_proj)⟩
  have hqW : q ∈ W := (hprojM p).localInverse_mem_source
  let oW := (canonicalOrientationFin (M := N) hE).restrict W
  let h : W → OrientationCover 𝓘(ℝ, E) M := fun w ↦ σ (f w.val.proj)
  have hι : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) 1
      (Subtype.val : W → OrientationCover 𝓘(ℝ, E) N) := isLocalDiffeomorph_subtype_val
  have hprojN_W : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) 1
      ((VectorBundleOrientationCover.proj : OrientationCover 𝓘(ℝ, E) N → N) ∘
        (Subtype.val : W → OrientationCover 𝓘(ℝ, E) N)) := isLocalDiffeomorph_iff.2 fun w ↦
    (isLocalDiffeomorph_iff.1 hι w).comp (K := 𝓘(ℝ, E)) (P := N) (hprojN w.val)
  have hh : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) 1 h := isLocalDiffeomorph_iff.2 fun w ↦
    ((isLocalDiffeomorph_iff.1 hprojN_W w).comp (K := 𝓘(ℝ, E)) (P := M)
      (isLocalDiffeomorph_iff.1 hf w.val.proj)).comp (K := 𝓘(ℝ, E))
      (P := OrientationCover 𝓘(ℝ, E) M)
      (σ.isLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) 1 w.property)
  have hproj_h : (VectorBundleOrientationCover.proj : OrientationCover 𝓘(ℝ, E) M → M) ∘ h =
      f ∘ (VectorBundleOrientationCover.proj : OrientationCover 𝓘(ℝ, E) N → N) ∘
        Subtype.val := funext fun w ↦ (hprojM p).localInverse_right_inv w.property
  have hvf : VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : W → OrientationCover 𝓘(ℝ, E) N)
      (VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) VectorBundleOrientationCover.proj
        (VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) f v)) =
      VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) h
        (VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) VectorBundleOrientationCover.proj v) := by
    funext w
    rw [← mpullback_comp (OrientationCover.isLocalDiffeomorph_proj (n := 1)) hι,
      ← mpullback_comp hf hprojN_W,
      ← mpullback_comp (OrientationCover.isLocalDiffeomorph_proj (n := 1)) hh,
      hproj_h]
  rw [vectorFieldIndex, ← sectionIndex_pullback_eq_of_isLocalDiffeomorph hE oW
      (canonicalOrientationFin (M := N) hE) hι _ ⟨q, hqW⟩,
    sectionIndex_congr_nhds hE oW.toVectorBundleOrientation (oW.toHomologicalOrientation hE) _
      (continuous_mpullback hh (continuous_mpullback
        (OrientationCover.isLocalDiffeomorph_proj (I := 𝓘(ℝ, E)) (M := M) (n := 1)) hv))
      (z := ⟨q, hqW⟩) (.of_forall fun w ↦ congrFun hvf w),
    sectionIndex_pullback_eq_of_isLocalDiffeomorph hE oW (canonicalOrientationFin (M := M) hE) hh
      (continuous_mpullback
        (OrientationCover.isLocalDiffeomorph_proj (I := 𝓘(ℝ, E)) (M := M) (n := 1)) hv) ⟨q, hqW⟩,
    ← vectorFieldIndex_eq_sectionIndex_orientationCover hE hv (h ⟨q, hqW⟩),
    show (h ⟨q, hqW⟩).proj = f y from (hprojM p).localInverse_right_inv hqW]

/-- At a non-zero of `v`, the intrinsic local index is `0`. -/
theorem vectorFieldIndex_of_ne_zero (hE : finrank ℝ E = n + 1)
    {v : (x : M) → TangentSpace 𝓘(ℝ, E) x}
    (hv : Continuous fun x ↦ TotalSpace.mk' E x (v x)) {z : M} (hz : v z ≠ 0) :
    vectorFieldIndex hE hv z = 0 :=
  VectorBundleOrientation.sectionIndex_of_ne_zero _ _ _ _
    ((mpullback_eq_zero_iff
      (OrientationCover.isLocalDiffeomorph_proj (I := 𝓘(ℝ, E)) (M := M) (n := 1)) v
      ⟨z, (Module.finBasis ℝ E).orientation⟩).not.2 hz)

/-- At a non-isolated zero, the intrinsic local index is `0`. -/
theorem vectorFieldIndex_of_not_isolated (hE : finrank ℝ E = n + 1)
    {v : (x : M) → TangentSpace 𝓘(ℝ, E) x}
    (hv : Continuous fun x ↦ TotalSpace.mk' E x (v x))
    {z : M} (h : ¬ ∃ U, IsOpen U ∧ z ∈ U ∧ ∀ x ∈ U, v x = 0 → x = z) :
    vectorFieldIndex hE hv z = 0 :=
  VectorBundleOrientation.sectionIndex_of_not_isolated _ _ _ _
    ((exists_isolating_nhds_mpullback_iff
      (OrientationCover.isLocalDiffeomorph_proj (I := 𝓘(ℝ, E)) (M := M) (n := 1))).not.2 h)

/-- **Germ invariance.** Vector fields agreeing near `z` have the same intrinsic index at `z`. -/
theorem vectorFieldIndex_congr_nhds (hE : finrank ℝ E = n + 1)
    {v₁ v₂ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
    (hv₁ : Continuous fun x ↦ TotalSpace.mk' E x (v₁ x))
    (hv₂ : Continuous fun x ↦ TotalSpace.mk' E x (v₂ x))
    {z : M} (hfg : v₁ =ᶠ[𝓝 z] v₂) :
    vectorFieldIndex hE hv₁ z = vectorFieldIndex hE hv₂ z := by
  refine sectionIndex_congr_nhds hE _ _ _ _ ?_
  have hcont : ContinuousAt
      (VectorBundleOrientationCover.proj : OrientationCover 𝓘(ℝ, E) M → M)
      ⟨z, (Module.finBasis ℝ E).orientation⟩ :=
    VectorBundleOrientationCover.continuous_proj.continuousAt
  filter_upwards [hcont.eventually hfg] with p hp
  rw [VectorField.mpullback_apply, VectorField.mpullback_apply, hp]

end IntrinsicIndex

/-! ### Section 4: Transverse zero Jacobian formula and model-space witnesses -/

section TransverseAndModel

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

private theorem mem_refl_source {F : Type} [TopologicalSpace F] (x : F) :
    x ∈ (OpenPartialHomeomorph.refl F).source := by
  rw [OpenPartialHomeomorph.refl_source]; exact mem_univ x

/-- A continuous map `v : E → E` defines a continuous tangent vector field on the model
space `E`. -/
theorem continuous_totalSpaceMk_model {v : E → E} (hv : Continuous v) :
    Continuous fun x : E ↦ (TotalSpace.mk' E x (v x) : TangentBundle 𝓘(ℝ, E) E) :=
  (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, E)).symm.continuous.comp (continuous_id.prodMk hv)

variable [FiniteDimensional ℝ E] {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) 1 M]

/-- On an open submanifold `U : Opens E`, a vector field with a transverse zero at `y₀` has
intrinsic index `SignType.sign A.det`. -/
private theorem vectorFieldIndex_opens_eq_sign_det_of_hasFDerivAt (hE : finrank ℝ E = n + 1)
    (U : Opens E) {v : (y : U) → TangentSpace 𝓘(ℝ, E) y}
    (hv : Continuous fun y ↦ TotalSpace.mk' E y (v y)) {y₀ : U} (hv0 : v y₀ = 0)
    {g : E → E} (hvg : ∀ y : U, (v y : E) = g y.val)
    {A : E →L[ℝ] E} (hA : HasFDerivAt g A y₀.val) (hdet : A.det ≠ 0) :
    vectorFieldIndex hE hv y₀ = SignType.sign A.det := by
  let ω := (Module.finBasisOfFinrankEq ℝ E hE).orientation
  let oE := Manifold.Orientation.model (I := 𝓘(ℝ, E)) ω (by rw [Fintype.card_fin, hE])
  let oU := oE.restrict U
  rw [vectorFieldIndex_eq_sectionIndex hE oU hv y₀]
  set ψ := chartAt E y₀
  set e := trivializationAt E (TangentSpace 𝓘(ℝ, E)) y₀
  have he_snd : ∀ (y : U) (w : TangentSpace 𝓘(ℝ, E) y), (e (TotalSpace.mk' E y w)).2 = w :=
    fun y w ↦ by
      rw [TangentBundle.trivializationAt_apply,
        ModelWithCorners.range_eq_univ, fderivWithin_univ]
      have hcomp : (extChartAt 𝓘(ℝ, E) y₀ ∘ (extChartAt 𝓘(ℝ, E) y).symm) =ᶠ[
          𝓝 (extChartAt 𝓘(ℝ, E) y y)] id :=
        Filter.eventuallyEq_of_mem ((chartAt E y).open_target.mem_nhds (mem_chart_target E y))
          fun _ hx ↦ (chartAt E y).right_inv hx
      change (fderiv ℝ (extChartAt 𝓘(ℝ, E) y₀ ∘ (extChartAt 𝓘(ℝ, E) y).symm)
        (extChartAt 𝓘(ℝ, E) y y)) w = w
      rw [hcomp.fderiv_eq, fderiv_id]; rfl
  have hoU_at : ∀ y : U, oU.orientationAt y = ω := fun y ↦ by
    rw [Manifold.Orientation.orientationAt_restrict, Manifold.Orientation.orientationAt_model]
  have ho_y₀ : e.mapOrientation (Fin (n + 1)) (FiberBundle.mem_baseSet_trivializationAt' y₀)
      (oU.toVectorBundleOrientation y₀) = ω := by
    erw [Manifold.Orientation.toVectorBundleOrientation_apply, hoU_at y₀,
      Trivialization.mapOrientation_apply]
    have hlid : e.linearEquivAt ℝ y₀ (FiberBundle.mem_baseSet_trivializationAt' y₀) =
        LinearEquiv.refl ℝ E := by
      ext w; exact he_snd y₀ w
    erw [hlid, _root_.Orientation.map_refl]; rfl
  have hderiv : HasFDerivAt
      (fun y ↦ (e (TotalSpace.mk' E (ψ.symm y) (v (ψ.symm y)))).2) A (ψ y₀) :=
    hA.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem
      (ψ.open_target.mem_nhds (mem_chart_target E y₀)) fun y hy ↦ by
        rw [he_snd, hvg]; exact congrArg g (ψ.right_inv hy))
  have hanti : ∃ C, AntilipschitzWith C A := by
    let eA : E ≃L[ℝ] E := (LinearMap.equivOfDetNeZero A.toLinearMap hdet).toContinuousLinearEquiv
    exact ⟨_, eA.antilipschitzWith⟩
  obtain ⟨V, hVo, hy₀V, hVz, hVe, hVψ, ho_V'⟩ :=
    oU.toVectorBundleOrientation.exists_isolating_nhds_of_hasFDerivAt hE e ψ
      (FiberBundle.mem_baseSet_trivializationAt' y₀) (mem_chart_source E y₀) hv0 hderiv hanti
  have ho_V : ∀ y (hy : y ∈ V), e.mapOrientation (Fin (n + 1)) (hVe hy)
      (oU.toVectorBundleOrientation y) = ω := fun y hy ↦ (ho_V' y hy).trans ho_y₀
  have hψ_hom : localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ))
      (⟨fun x : ψ.source ↦ ψ x - ψ y₀,
        ψ.continuousOn.domRestrict.sub continuous_const⟩ : C(ψ.source, E))
      (S := {⟨y₀, mem_chart_source E y₀⟩}) (T := {0})
      (fun x hx ↦ mem_singleton_iff.2 (Subtype.ext (ψ.injOn x.property (mem_chart_source E y₀)
        (sub_eq_zero.1 (show ψ x - ψ y₀ = 0 from hx))))) (n + 1)
      ((ψ.open_source.isOpenEmbedding_subtypeVal.localOrientationEquiv
        ⟨y₀, mem_chart_source E y₀⟩ (n + 1)).symm
        (oU.toHomologicalOrientation hE y₀)).val = (ω.localOrientation hE).val := by
    rw [Manifold.Orientation.toHomologicalOrientation_apply,
      localOrientationOfManifoldOrientation_eq oU hE y₀, hoU_at y₀,
      _root_.Orientation.localOrientation_eq_localOrientationOfOrientedChart_refl ω hE]
    let f : C(U, E) := ⟨fun x : U ↦ x.val - y₀.val, continuous_subtypeVal.sub continuous_const⟩
    have hdiff : HasFDerivAt ((OpenPartialHomeomorph.refl E) ∘ f ∘ ψ.symm)
        (ContinuousLinearMap.id ℝ E) (ψ y₀) :=
      ((hasFDerivAt_id (ψ y₀)).sub_const y₀.val).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (ψ.open_target.mem_nhds (mem_chart_target E y₀))
          fun _ hx ↦ congrArg (· - y₀.val) (ψ.right_inv hx))
    have hres := ψ.localHomologyMap_restrict_localOrientationOfOrientedChart ω hE
      (OpenPartialHomeomorph.refl E) f (mem_chart_source E y₀) (mem_refl_source (f y₀))
      ψ.open_source (mem_chart_source E y₀) (fun _ _ hx ↦ Subtype.ext (sub_left_inj.1 hx))
      hdiff (by simp [ContinuousLinearMap.det])
    have hzero : ∀ (c : E) (_ : c = f y₀)
        (hpre : (f.restrict ψ.source) ⁻¹' {c} ⊆ {⟨y₀, mem_chart_source E y₀⟩}),
        localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) (f.restrict ψ.source)
          (S := {⟨y₀, mem_chart_source E y₀⟩}) (T := {c}) hpre (n + 1)
          ((ψ.open_source.isOpenEmbedding_subtypeVal.localOrientationEquiv
            ⟨y₀, mem_chart_source E y₀⟩ (n + 1)).symm
            (ψ.localOrientationOfOrientedChart (mem_chart_source E y₀) ω hE)).val =
          ((OpenPartialHomeomorph.refl E).localOrientationOfOrientedChart
            (mem_refl_source c) ω hE).val := by
      rintro _ rfl hpre; simpa [ContinuousLinearMap.det] using hres
    erw [localHomologyMap_congr (ModuleCat.of ℤ (ULift.{0} ℤ))
      (show (⟨fun x : ψ.source ↦ ψ x - ψ y₀,
          ψ.continuousOn.domRestrict.sub continuous_const⟩ : C(ψ.source, E)) =
        f.restrict ψ.source from ContinuousMap.ext fun _ ↦ rfl)]
    exact hzero 0 (sub_self y₀.val).symm _
  exact oU.toVectorBundleOrientation.sectionIndex_eq_sign_det_of_hasFDerivAt hE
    (oU.toHomologicalOrientation hE) hv e ψ hVo hy₀V hVz hv0 hVe hVψ ho_V hψ_hom hderiv hdet

/-- **Transverse zero Jacobian formula.** For a chart `φ` in the `C¹` maximal atlas around a zero
`z` of `v`, if the principal part of `v` in `φ` has Fréchet derivative `A` at `φ z` with
`A.det ≠ 0`, then `vectorFieldIndex hE hv z = SignType.sign A.det`. -/
theorem vectorFieldIndex_eq_sign_det_of_hasFDerivAt (hE : finrank ℝ E = n + 1)
    {v : (x : M) → TangentSpace 𝓘(ℝ, E) x}
    (hv : Continuous fun x ↦ TotalSpace.mk' E x (v x)) {z : M} (hvz : v z = 0)
    (φ : OpenPartialHomeomorph M E) (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M)
    (hz : z ∈ φ.source) {A : E →L[ℝ] E}
    (hA : HasFDerivAt
      (fun y ↦ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ (φ.symm y) (v (φ.symm y))) A (φ z))
    (hdet : A.det ≠ 0) : vectorFieldIndex hE hv z = SignType.sign A.det := by
  let U : Opens E := ⟨φ.target, φ.open_target⟩
  let f : U → M := fun y ↦ φ.symm y.val
  have hf : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) 1 f := isLocalDiffeomorph_iff.2 fun y ↦
    (isLocalDiffeomorph_iff.1 (isLocalDiffeomorph_subtype_val (I := 𝓘(ℝ, E)) (U := U) (n := 1))
      y).comp (K := 𝓘(ℝ, E)) (P := M)
      (φ.isLocalDiffeomorphAt_symm_of_mem_maximalAtlas hφ y.property)
  let y₀ : U := ⟨φ z, φ.map_source hz⟩
  have hfy₀ : f y₀ = z := φ.left_inv hz
  rw [← hfy₀, ← vectorFieldIndex_pullback hE hf hv y₀]
  have hpull : ∀ y : U, (VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) f v y : E) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ (φ.symm y.val) (v (φ.symm y.val)) := fun y ↦ by
    let w : TangentSpace 𝓘(ℝ, E) y :=
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ (φ.symm y.val) (v (φ.symm y.val)) : E)
    change VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) f v y = w
    rw [mpullback_eq_iff hf v y w]
    change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ.symm ∘ Subtype.val) y w = v (φ.symm y.val)
    rw [mfderiv_comp_subtype_val_apply]
    set x := φ.symm y.val; have hx : x ∈ φ.source := φ.map_target y.property
    have hcomp := (mfderiv_comp x
      ((contMDiffAt_symm_of_mem_maximalAtlas hφ (φ.map_source hx)).mdifferentiableAt one_ne_zero)
      ((contMDiffAt_of_mem_maximalAtlas hφ hx).mdifferentiableAt one_ne_zero)).symm.trans
      ((Filter.eventuallyEq_of_mem (φ.open_source.mem_nhds hx)
        fun _ hp ↦ φ.left_inv hp).mfderiv_eq.trans mfderiv_id)
    have hstep : ∀ y' : E, y' = φ x → mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm y'
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x (v x)) = v x := by
      rintro _ rfl; exact congrArg (fun L ↦ L (v x)) hcomp
    exact hstep y.val (φ.right_inv y.property).symm
  exact vectorFieldIndex_opens_eq_sign_det_of_hasFDerivAt hE U
    (continuous_mpullback hf hv)
    (by rw [mpullback_eq_zero_iff hf, hfy₀, hvz]) hpull hA hdet

/-- **Transverse zero formula on `E`.** If `v : E → E` vanishes at `z` with derivative `A` and
`A.det ≠ 0`, then its intrinsic index at `z` equals `SignType.sign A.det`. -/
theorem vectorFieldIndex_model_of_hasFDerivAt (hE : finrank ℝ E = n + 1) {v : E → E}
    (hv : Continuous fun x : E ↦ (TotalSpace.mk' E x (v x) : TangentBundle 𝓘(ℝ, E) E))
    {z : E} (hvz : v z = 0) {A : E →L[ℝ] E} (hA : HasFDerivAt v A z) (hdet : A.det ≠ 0) :
    vectorFieldIndex hE (v := fun x : E ↦ (v x : TangentSpace 𝓘(ℝ, E) x)) hv z =
      SignType.sign A.det := by
  have hfun : (fun y ↦ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (OpenPartialHomeomorph.refl E)
      ((OpenPartialHomeomorph.refl E).symm y) (v ((OpenPartialHomeomorph.refl E).symm y))) = v := by
    funext y; change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) id y (v y) = v y; rw [mfderiv_id]; rfl
  exact vectorFieldIndex_eq_sign_det_of_hasFDerivAt hE hv hvz (OpenPartialHomeomorph.refl E)
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, E)) (0 : E)) (mem_univ z)
    (hfun.symm ▸ hA) hdet

/-- **Linear vector field on `E`.** For invertible `A`, `x ↦ A x` has index `SignType.sign A.det`
at `0`. -/
theorem vectorFieldIndex_model_linear (hE : finrank ℝ E = n + 1) (A : E →L[ℝ] E)
    (hdet : A.det ≠ 0) :
    vectorFieldIndex hE (v := fun x : E ↦ (A x : TangentSpace 𝓘(ℝ, E) x))
        (continuous_totalSpaceMk_model A.continuous) (0 : E) = SignType.sign A.det :=
  vectorFieldIndex_model_of_hasFDerivAt hE _ (map_zero A) A.hasFDerivAt hdet

/-- **Outward radial vector field on `E`.** `x ↦ x - z` has intrinsic index `+1` at `z`. -/
theorem vectorFieldIndex_model_sub_self (hE : finrank ℝ E = n + 1) (z : E) :
    vectorFieldIndex hE (v := fun x : E ↦ ((x - z : E) : TangentSpace 𝓘(ℝ, E) x))
        (continuous_totalSpaceMk_model (continuous_id.sub continuous_const)) z = 1 := by
  simpa [ContinuousLinearMap.det] using vectorFieldIndex_model_of_hasFDerivAt hE
    (continuous_totalSpaceMk_model (v := fun x : E ↦ x - z) (continuous_id.sub continuous_const))
    (sub_self z) ((hasFDerivAt_id z).sub_const z) (by simp [ContinuousLinearMap.det])

/-- **Inward radial vector field on `E`.** `x ↦ -(x - z)` has index `(-1) ^ (n + 1)` at `z`. -/
theorem vectorFieldIndex_model_neg_sub_self (hE : finrank ℝ E = n + 1) (z : E) :
    vectorFieldIndex hE (v := fun x : E ↦ ((-(x - z) : E) : TangentSpace 𝓘(ℝ, E) x))
        (continuous_totalSpaceMk_model (v := fun x : E ↦ -(x - z))
          (continuous_id.sub continuous_const).neg) z = (-1 : ℤ) ^ (n + 1) := by
  have hdet_eq : (-ContinuousLinearMap.id ℝ E).det = (-1 : ℝ) ^ (n + 1) := by
    have hid : (ContinuousLinearMap.id ℝ E).toLinearMap = LinearMap.id := rfl
    rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_neg, hid,
      ← neg_one_smul ℝ (LinearMap.id : E →ₗ[ℝ] E), LinearMap.det_smul, LinearMap.det_id,
      mul_one, hE]
  rw [vectorFieldIndex_model_of_hasFDerivAt hE _ (by simp) (((hasFDerivAt_id z).sub_const z).neg)
      (by rw [hdet_eq]; exact pow_ne_zero _ (by norm_num)),
    hdet_eq, sign_pow, sign_neg (by norm_num : (-1 : ℝ) < 0)]
  induction (n + 1) with | zero => simp | succ k ih => simp [pow_succ, ih]

/-- Non-vacuity witness on `ℝ`: radial fields at `0` have indices `+1` and `-1`. -/
private theorem vectorFieldIndex_real_witness :
    vectorFieldIndex (E := ℝ) (n := 0) (by simp)
      (v := fun x : ℝ ↦ ((x - 0 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) x))
      (continuous_totalSpaceMk_model (continuous_id.sub continuous_const)) (0 : ℝ) = 1 ∧
    vectorFieldIndex (E := ℝ) (n := 0) (by simp)
      (v := fun x : ℝ ↦ ((-(x - 0) : ℝ) : TangentSpace 𝓘(ℝ, ℝ) x))
      (continuous_totalSpaceMk_model (v := fun x : ℝ ↦ -(x - 0))
        (continuous_id.sub continuous_const).neg) (0 : ℝ) = -1 :=
  ⟨vectorFieldIndex_model_sub_self (E := ℝ) (n := 0) (by simp) 0,
   by simpa using vectorFieldIndex_model_neg_sub_self (E := ℝ) (n := 0) (by simp) 0⟩

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin (m + 1))`. -/
private theorem vectorFieldIndex_euclidean_witness (m : ℕ) :
    vectorFieldIndex (E := EuclideanSpace ℝ (Fin (m + 1))) (n := m) (by simp)
      (v := fun x ↦ ((x - 0 : EuclideanSpace ℝ (Fin (m + 1))) :
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) x))
      (continuous_totalSpaceMk_model (continuous_id.sub continuous_const)) 0 = 1 ∧
    vectorFieldIndex (E := EuclideanSpace ℝ (Fin (m + 1))) (n := m) (by simp)
      (v := fun x ↦ ((-(x - 0) : EuclideanSpace ℝ (Fin (m + 1))) :
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) x))
      (continuous_totalSpaceMk_model (v := fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦ -(x - 0))
        (continuous_id.sub continuous_const).neg) 0 = (-1 : ℤ) ^ (m + 1) :=
  ⟨vectorFieldIndex_model_sub_self (E := EuclideanSpace ℝ (Fin (m + 1))) (n := m) (by simp) 0,
   vectorFieldIndex_model_neg_sub_self
     (E := EuclideanSpace ℝ (Fin (m + 1))) (n := m) (by simp) 0⟩

end TransverseAndModel

end PaperLib.PoincareHopf
