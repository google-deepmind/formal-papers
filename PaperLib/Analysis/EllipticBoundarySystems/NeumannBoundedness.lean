/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.MixedPoincareTrace
public import PaperLib.Analysis.PolyhedralSteklovRegularity.TraceCompactness
public import PaperLib.Analysis.PolyhedralSteklovRegularity.TraceLinfty

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Frontier
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.Analysis.SpecificLimits.Stampacchia
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Supercritical Boundary Traces, Compactness, and Global $L^\infty$ Neumann Bounds

Under standard Lean axioms, this module transports the Lipschitz-domain boundary trace
truncation, supercritical $L^q(\partial\Omega)$ ($q > 2$) integrability, and Rellich--Kondrachov
trace compactness from `PaperLib.Analysis.PolyhedralSteklovRegularity` to Euclidean domains
$\Omega \subseteq \mathbb{R}^d$ ($0 < d$) via `TauCeti.PDE.euclideanSplitEquiv`, and establishes a
global Stampacchia $L^\infty$ a priori bound for weak Neumann solutions with zero boundary mean.

## Main declarations

* `EllipticBoundarySystems.frontierTraceEuclidL_posPartAbove_ae`: commutation of
  `frontierTraceEuclidL` with nonnegative truncations `W1p.posPartAbove`.
* `EllipticBoundarySystems.exists_supercritical_frontierTraceEuclidL_bound`: supercritical boundary
  trace bound in $L^q(\partial\Omega, \sigma_\partial)$ for $q = 2 + 1 / (2 d) > 2$.
* `EllipticBoundarySystems.isCompactOperator_frontierTraceEuclidL`: compactness of
  `frontierTraceEuclidL : W^{1,2}(\Omega) \to L^2(\partial\Omega, \sigma_\partial)`.
* `EllipticBoundarySystems.exists_ae_abs_le_of_weakNeumann`: uniform $L^\infty(\partial\Omega)$ and
  $L^\infty(\Omega)$ a priori bound
  $\|u\|_{L^\infty(\Omega)} + \|\gamma u\|_{L^\infty(\partial\Omega)} \le C_\infty M$
  for every zero-boundary-mean weak solution of $-\Delta u = 0$ in $\Omega$,
  $\partial_\nu u = \psi$ on $\partial\Omega$ with $\|\psi\|_{L^\infty(\partial\Omega)} \le M$.

## References

* ALzaki Fadlallah, *Linear elliptic system with nonlinear boundary conditions without
  Landesman-Lazer conditions*, arXiv:1411.3184 (2014) (source licensed under CC BY 3.0).
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TauCeti TauCeti.PDE TopologicalSpace Topology
open scoped ENNReal InnerProductSpace NNReal

namespace EllipticBoundarySystems

/-! ### Private Euclidean Split Transport Helpers -/

section SplitHelpers

private def splitOpens {d : ℕ} (hd : 0 < d) (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) :=
  ⟨euclideanSplitEquiv hd '' (Ω : Set (EuclideanSpace ℝ (Fin d))),
    (euclideanSplitEquiv hd).toHomeomorph.isOpenMap _ Ω.isOpen⟩

private theorem splitOpens_coe {d : ℕ} (hd : 0 < d) (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    (splitOpens hd Ω : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))) =
      euclideanSplitEquiv hd '' (Ω : Set (EuclideanSpace ℝ (Fin d))) := rfl

private theorem splitOpens_eq_preimage {d : ℕ} (hd : 0 < d)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    (splitOpens hd Ω : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))) =
      (euclideanSplitEquiv hd).toAffineIsometryEquiv.symm ⁻¹'
        (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
  (euclideanSplitEquiv hd).toEquiv.image_eq_preimage_symm _

private theorem splitOpens_symm_eq_preimage {d : ℕ} (hd : 0 < d)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    (Ω : Set (EuclideanSpace ℝ (Fin d))) =
      (euclideanSplitEquiv hd).toAffineIsometryEquiv ⁻¹'
        (splitOpens hd Ω : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))) :=
  ((euclideanSplitEquiv hd).toEquiv.preimage_image _).symm

private theorem measurePreserving_euclideanSplitEquiv_surface {d : ℕ} (hd : 0 < d)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    MeasurePreserving (euclideanSplitEquiv hd)
      (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))
      (PaperLib.frontierSurfaceMeasure
        (splitOpens hd Ω : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))))) := by
  have hmp_all : MeasurePreserving (euclideanSplitEquiv hd)
      (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))
      (μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin (d - 1)))] :
        Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))) := by
    refine ⟨(euclideanSplitEquiv hd).continuous.measurable, ?_⟩
    ext s hs
    rw [Measure.map_apply (euclideanSplitEquiv hd).continuous.measurable hs,
      finrank_euclideanSpace_fin]
    have hpre : euclideanSplitEquiv hd ⁻¹' s = (euclideanSplitEquiv hd).symm '' s := by
      ext x
      exact ⟨fun hx ↦ ⟨euclideanSplitEquiv hd x, hx, (euclideanSplitEquiv hd).symm_apply_apply x⟩,
        fun ⟨y, hy, hyx⟩ ↦ by
          rw [← hyx, Set.mem_preimage, (euclideanSplitEquiv hd).apply_symm_apply]; exact hy⟩
    rw [hpre]
    exact (euclideanSplitEquiv hd).symm.isometry.euclideanHausdorffMeasure_image s
  have hfr : (euclideanSplitEquiv hd) ⁻¹'
      frontier (splitOpens hd Ω : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))) =
      frontier (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [splitOpens_coe]
    change (euclideanSplitEquiv hd) ⁻¹'
        frontier ((euclideanSplitEquiv hd).toHomeomorph '' (Ω : Set _)) =
      frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))
    rw [← (euclideanSplitEquiv hd).toHomeomorph.image_frontier]
    exact (euclideanSplitEquiv hd).injective.preimage_image _
  rw [euclideanSurfaceMeasure_def, ← hfr]
  exact hmp_all.restrict_preimage isClosed_frontier.measurableSet

private theorem measurePreserving_euclideanSplitEquiv_symm_surface {d : ℕ} (hd : 0 < d)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    MeasurePreserving (euclideanSplitEquiv hd).symm
      (PaperLib.frontierSurfaceMeasure
        (splitOpens hd Ω : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))))
      (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  have hmp_surf := measurePreserving_euclideanSplitEquiv_surface hd Ω
  refine ⟨(euclideanSplitEquiv hd).symm.continuous.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (euclideanSplitEquiv hd).symm.continuous.measurable hs]
  have hpre : (euclideanSplitEquiv hd).symm ⁻¹' s = (euclideanSplitEquiv hd) '' s := by
    ext y
    exact ⟨fun hy ↦ ⟨(euclideanSplitEquiv hd).symm y, hy,
        (euclideanSplitEquiv hd).apply_symm_apply y⟩,
      fun ⟨x, hx, hyx⟩ ↦ by rw [← hyx]; simpa using hx⟩
  have hmap : Measure.map (euclideanSplitEquiv hd)
      (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) =
      PaperLib.frontierSurfaceMeasure
        (splitOpens hd Ω : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))) :=
    hmp_surf.map_eq
  have hs_img : MeasurableSet ((euclideanSplitEquiv hd) '' s) :=
    (euclideanSplitEquiv hd).toHomeomorph.measurableEmbedding.measurableSet_image.mpr hs
  rw [hpre, ← hmap, Measure.map_apply (euclideanSplitEquiv hd).continuous.measurable hs_img,
    (euclideanSplitEquiv hd).injective.preimage_image]

private def splitPullL {d : ℕ} (hd : 0 < d) (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    W1p volume Ω 2 →L[ℝ] W1p volume (splitOpens hd Ω) 2 :=
  W1p.compAffineIsometryEquivL (p := 2) (euclideanSplitEquiv hd).toAffineIsometryEquiv.symm
    (splitOpens_eq_preimage hd Ω)

private def splitFrontierTraceL {d : ℕ} (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    W1p volume (splitOpens hd Ω) 2 →L[ℝ]
      Lp ℝ 2 (PaperLib.frontierSurfaceMeasure
        (splitOpens hd Ω : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))))) :=
  let hLD := IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hd
  W1p.frontierTrace (Ω := splitOpens hd Ω) (p := 2) ENNReal.ofNat_ne_top
    hLD.choose_spec.1 hLD.choose_spec.2

private def splitBackLI {d : ℕ} (hd : 0 < d) (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    Lp ℝ 2 (PaperLib.frontierSurfaceMeasure
        (splitOpens hd Ω : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))))) →ₗᵢ[ℝ]
      Lp ℝ 2 (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ (euclideanSplitEquiv hd)
    (measurePreserving_euclideanSplitEquiv_surface hd Ω)

private theorem splitBackLI_coeFn {d : ℕ} (hd : 0 < d) (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (g : Lp ℝ 2 (PaperLib.frontierSurfaceMeasure
      (splitOpens hd Ω : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))))) :
    (splitBackLI hd Ω g : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
        euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ (g : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) → ℝ)
        (euclideanSplitEquiv hd x) :=
  Lp.coeFn_compMeasurePreserving (E := ℝ) (p := 2) g
    (measurePreserving_euclideanSplitEquiv_surface hd Ω)

private def splitBackInvLI {d : ℕ} (hd : 0 < d) (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    Lp ℝ 2 (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) →ₗᵢ[ℝ]
      Lp ℝ 2 (PaperLib.frontierSurfaceMeasure
        (splitOpens hd Ω : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))))) :=
  Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ (euclideanSplitEquiv hd).symm
    (measurePreserving_euclideanSplitEquiv_symm_surface hd Ω)

private theorem splitBackInvLI_coeFn {d : ℕ} (hd : 0 < d) (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (f : Lp ℝ 2 (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    (splitBackInvLI hd Ω f : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) → ℝ) =ᵐ[
        PaperLib.frontierSurfaceMeasure
          (splitOpens hd Ω : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))))]
      fun y ↦ (f : EuclideanSpace ℝ (Fin d) → ℝ) ((euclideanSplitEquiv hd).symm y) :=
  Lp.coeFn_compMeasurePreserving (E := ℝ) (p := 2) f
    (measurePreserving_euclideanSplitEquiv_symm_surface hd Ω)

private theorem splitBackLI_splitBackInvLI {d : ℕ} (hd : 0 < d)
    (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (f : Lp ℝ 2 (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    splitBackLI hd Ω (splitBackInvLI hd Ω f) = f := by
  refine Lp.ext ?_
  have h1 := splitBackLI_coeFn hd Ω (splitBackInvLI hd Ω f)
  have h2 := (measurePreserving_euclideanSplitEquiv_surface hd Ω).quasiMeasurePreserving.ae
    (splitBackInvLI_coeFn hd Ω f)
  filter_upwards [h1, h2] with x hx1 hx2
  rw [hx1, hx2, (euclideanSplitEquiv hd).symm_apply_apply]

private theorem splitPullInvPull {d : ℕ} (hd : 0 < d) (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (u : W1p volume Ω 2) :
    W1p.compAffineIsometryEquivL (p := 2) (euclideanSplitEquiv hd).toAffineIsometryEquiv
        (splitOpens_symm_eq_preimage hd Ω) (splitPullL hd Ω u) = u :=
  W1p.compAffineIsometryEquivL_symm_compAffineIsometryEquivL
    (euclideanSplitEquiv hd).toAffineIsometryEquiv.symm (splitOpens_eq_preimage hd Ω)
    (splitOpens_symm_eq_preimage hd Ω) u

private theorem frontierTraceEuclidL_eq_comp {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (u : W1p volume Ω 2) :
    frontierTraceEuclidL hd hΩ u =
      splitBackLI hd Ω (splitFrontierTraceL hd hΩ (splitPullL hd Ω u)) := by
  let hLD := IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hd
  let e := (euclideanSplitEquiv hd).toAffineIsometryEquiv
  let pullInvL := W1p.compAffineIsometryEquivL (p := 2) e (splitOpens_symm_eq_preimage hd Ω)
  let T_split := (splitBackInvLI hd Ω).toContinuousLinearMap.comp
    ((frontierTraceEuclidL hd hΩ).comp pullInvL)
  have hT_eq : T_split = splitFrontierTraceL hd hΩ := by
    refine W1p.eq_frontierTrace ENNReal.ofNat_ne_top hLD.choose_spec.1 hLD.choose_spec.2 T_split
      fun φ ↦ ?_
    let v := W1p.restrictL (le_top : splitOpens hd Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 φ)
    have hval_v : (W1p.value v : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) → ℝ) =ᵐ[
        volume.restrict (splitOpens hd Ω : Set _)] φ :=
      W1p.value_restrictL_ofTestFunctionₗ_ae le_top φ
    have hmp_vol : MeasurePreserving e
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
        (volume.restrict (splitOpens hd Ω : Set _)) := by
      have h1 := e.measurePreserving.restrict_preimage (splitOpens hd Ω).isOpen.measurableSet
      rwa [← splitOpens_symm_eq_preimage hd Ω] at h1
    have hval_pull : (W1p.value (pullInvL v) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] fun x ↦ φ (e x) :=
      (W1p.value_compAffineIsometryEquivL_ae e (splitOpens_symm_eq_preimage hd Ω) v).trans
        (hmp_vol.quasiMeasurePreserving.ae hval_v)
    have hcl : MapsTo e (closure (Ω : Set (EuclideanSpace ℝ (Fin d))))
        (closure (splitOpens hd Ω : Set _)) := fun x hx ↦ by
      rw [splitOpens_coe]
      change e x ∈ closure ((euclideanSplitEquiv hd).toHomeomorph '' (Ω : Set _))
      rw [← (euclideanSplitEquiv hd).toHomeomorph.image_closure]
      exact mem_image_of_mem _ hx
    have htr_euclid := frontierTraceEuclidL_ae_eq_of_continuousOn hd hΩ
      (φ.continuous.continuousOn.comp e.continuous.continuousOn hcl) hval_pull
    have hmp_inv := measurePreserving_euclideanSplitEquiv_symm_surface hd Ω
    have hback_ae := splitBackInvLI_coeFn hd Ω (frontierTraceEuclidL hd hΩ (pullInvL v))
    have htr_symm : (fun y ↦ (frontierTraceEuclidL hd hΩ (pullInvL v) :
        EuclideanSpace ℝ (Fin d) → ℝ) (e.symm y)) =ᵐ[
        PaperLib.frontierSurfaceMeasure
          (splitOpens hd Ω : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))))]
        fun y ↦ φ (e (e.symm y)) :=
      hmp_inv.quasiMeasurePreserving.ae htr_euclid
    filter_upwards [hback_ae, htr_symm] with y hy1 hy2
    exact (hy1.trans hy2).trans (congrArg φ (e.apply_symm_apply y))
  have hT_app : T_split (splitPullL hd Ω u) = splitFrontierTraceL hd hΩ (splitPullL hd Ω u) :=
    DFunLike.congr_fun hT_eq (splitPullL hd Ω u)
  have hcomp : splitBackLI hd Ω (splitBackInvLI hd Ω
      (frontierTraceEuclidL hd hΩ (pullInvL (splitPullL hd Ω u)))) =
      splitBackLI hd Ω (splitFrontierTraceL hd hΩ (splitPullL hd Ω u)) :=
    congrArg (splitBackLI hd Ω) hT_app
  have hpulleq : pullInvL (splitPullL hd Ω u) = u := splitPullInvPull hd Ω u
  calc frontierTraceEuclidL hd hΩ u
      = splitBackLI hd Ω (splitBackInvLI hd Ω (frontierTraceEuclidL hd hΩ u)) :=
        (splitBackLI_splitBackInvLI hd Ω _).symm
    _ = splitBackLI hd Ω (splitBackInvLI hd Ω
          (frontierTraceEuclidL hd hΩ (pullInvL (splitPullL hd Ω u)))) :=
        congrArg (fun w ↦ splitBackLI hd Ω (splitBackInvLI hd Ω (frontierTraceEuclidL hd hΩ w)))
          hpulleq.symm
    _ = splitBackLI hd Ω (splitFrontierTraceL hd hΩ (splitPullL hd Ω u)) := hcomp

private theorem posPartAbove_compAffineIsometryEquivL {F F' : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    [NormedAddCommGroup F'] [InnerProductSpace ℝ F'] [FiniteDimensional ℝ F']
    [MeasurableSpace F'] [BorelSpace F']
    (g : F ≃ᵃⁱ[ℝ] F') {U : Opens F} {V : Opens F'}
    (hUV : (U : Set F) = g ⁻¹' (V : Set F')) {k : ℝ} (hk : 0 ≤ k) (u : W1p volume V 2) :
    W1p.compAffineIsometryEquivL (p := 2) g hUV
        (W1p.posPartAbove ENNReal.ofNat_ne_top hk u) =
      W1p.posPartAbove ENNReal.ofNat_ne_top hk
        (W1p.compAffineIsometryEquivL (p := 2) g hUV u) := by
  have hmp : MeasurePreserving g (volume.restrict (U : Set F)) (volume.restrict (V : Set F')) := by
    have h1 := g.measurePreserving.restrict_preimage V.isOpen.measurableSet
    rwa [← hUV] at h1
  refine W1p.ext_value (Lp.ext ?_)
  filter_upwards [W1p.value_compAffineIsometryEquivL_ae (p := 2) g hUV
      (W1p.posPartAbove ENNReal.ofNat_ne_top hk u),
    hmp.quasiMeasurePreserving.ae (W1p.value_posPartAbove_ae ENNReal.ofNat_ne_top hk u),
    W1p.value_posPartAbove_ae ENNReal.ofNat_ne_top hk
      (W1p.compAffineIsometryEquivL (p := 2) g hUV u),
    W1p.value_compAffineIsometryEquivL_ae (p := 2) g hUV u] with x h1 h2 h3 h4
  change (W1p.value (W1p.compAffineIsometryEquivL (p := 2) g hUV
    (W1p.posPartAbove ENNReal.ofNat_ne_top hk u)) : F → ℝ) x =
    (W1p.value (W1p.posPartAbove ENNReal.ofNat_ne_top hk
      (W1p.compAffineIsometryEquivL (p := 2) g hUV u)) : F → ℝ) x
  rw [h1, h2, h3, h4]

private theorem splitFrontierTraceL_posPartAbove_ae {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {k : ℝ} (hk : 0 ≤ k) (v : W1p volume (splitOpens hd Ω) 2) :
    (splitFrontierTraceL hd hΩ (W1p.posPartAbove ENNReal.ofNat_ne_top hk v) :
        WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) → ℝ) =ᵐ[
        PaperLib.frontierSurfaceMeasure
          (splitOpens hd Ω : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))))]
      fun y ↦ max ((splitFrontierTraceL hd hΩ v :
        WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) → ℝ) y - k) 0 := by
  let hLD := IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hd
  exact frontierTrace_posPartAbove_ae hLD.choose_spec.1 hLD.choose_spec.2 hk v

private theorem splitFrontierTraceL_supercritical_bound {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    let q : ℝ := 2 + 1 / (2 * (d : ℝ))
    ∃ K : ℝ, 0 < K ∧ ∀ v : W1p volume (splitOpens hd Ω) 2,
      ∫⁻ y, ENNReal.ofReal (|(splitFrontierTraceL hd hΩ v :
          WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) → ℝ) y| ^ q)
        ∂PaperLib.frontierSurfaceMeasure
          (splitOpens hd Ω : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))) ≤
        ENNReal.ofReal (K * ‖v‖ ^ q) := by
  let hLD := IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hd
  let X := WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))
  have hfin : finrank ℝ X = d :=
    (euclideanSplitEquiv hd).toLinearEquiv.finrank_eq.symm.trans
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d))
  let q : ℝ := 2 + 1 / (2 * (d : ℝ))
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 hd
  have hq_gt2 : 2 < q := by
    dsimp only [q]; linarith [show (0 : ℝ) < 1 / (2 * (d : ℝ)) by positivity]
  have hq_sub : (2 : ℝ≥0∞)⁻¹ < (ENNReal.ofReal (2 * (q - 1)))⁻¹ + (finrank ℝ X : ℝ≥0∞)⁻¹ := by
    rw [hfin]
    have hs_pos : 0 < 2 * (q - 1) := by linarith
    have h2_eq : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) := by
      rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two]; simp
    have hs_eq : (ENNReal.ofReal (2 * (q - 1)))⁻¹ = ENNReal.ofReal (1 / (2 * (q - 1))) := by
      rw [one_div, ENNReal.ofReal_inv_of_pos hs_pos]
    have hd_eq : (d : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / (d : ℝ)) := by
      rw [one_div, ENNReal.ofReal_inv_of_pos hd_pos, ENNReal.ofReal_natCast]
    rw [h2_eq, hs_eq, hd_eq,
      ← ENNReal.ofReal_add (div_nonneg zero_le_one hs_pos.le) (div_nonneg zero_le_one hd_pos.le),
      ENNReal.ofReal_lt_ofReal_iff
        (add_pos (div_pos zero_lt_one hs_pos) (div_pos zero_lt_one hd_pos))]
    have hq_eq : 2 * (q - 1) = 2 + 1 / (d : ℝ) := by dsimp only [q]; field_simp; ring
    rw [hq_eq]
    have hdenom : (0 : ℝ) < 2 * (2 + 1 / (d : ℝ)) * (d : ℝ) := by positivity
    have hnum : (0 : ℝ) < 3 + 2 / (d : ℝ) := by positivity
    have hdiff : 1 / (2 + 1 / (d : ℝ)) + 1 / (d : ℝ) - 1 / 2 =
        (3 + 2 / (d : ℝ)) / (2 * (2 + 1 / (d : ℝ)) * (d : ℝ)) := by
      field_simp; ring
    linarith [div_pos hnum hdenom]
  exact PaperLib.exists_supercritical_frontierTrace_lintegral_bound (Ω := splitOpens hd Ω)
    hLD.choose_spec.1 hLD.choose_spec.2 hq_gt2 hq_sub

end SplitHelpers

/-! ### Section 1: Euclidean Trace Truncation, Supercritical Integrability, and Compactness -/

section TraceProperties

private theorem splitPullL_posPartAbove {d : ℕ} (hd : 0 < d)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) {k : ℝ} (hk : 0 ≤ k) (u : W1p volume Ω 2) :
    splitPullL hd Ω (W1p.posPartAbove ENNReal.ofNat_ne_top hk u) =
      W1p.posPartAbove ENNReal.ofNat_ne_top hk (splitPullL hd Ω u) := by
  dsimp only [splitPullL]
  exact posPartAbove_compAffineIsometryEquivL
    (euclideanSplitEquiv hd).toAffineIsometryEquiv.symm (splitOpens_eq_preimage hd Ω) hk u

/-- **Euclidean trace-truncation commutation**: for `k ≥ 0` and `u ∈ W^{1,2}(Ω)`,
`frontierTraceEuclidL hd hΩ (W1p.posPartAbove hk u) = max (frontierTraceEuclidL hd hΩ u - k) 0`
almost everywhere with respect to `euclideanSurfaceMeasure Ω`. -/
theorem frontierTraceEuclidL_posPartAbove_ae {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {k : ℝ} (hk : 0 ≤ k) (u : W1p volume Ω 2) :
    (frontierTraceEuclidL hd hΩ (W1p.posPartAbove ENNReal.ofNat_ne_top hk u) :
        EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
        euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ max ((frontierTraceEuclidL hd hΩ u : EuclideanSpace ℝ (Fin d) → ℝ) x - k) 0 := by
  have hcomm : splitPullL hd Ω (W1p.posPartAbove ENNReal.ofNat_ne_top hk u) =
      W1p.posPartAbove ENNReal.ofNat_ne_top hk (splitPullL hd Ω u) :=
    splitPullL_posPartAbove hd Ω hk u
  have heq1 : frontierTraceEuclidL hd hΩ (W1p.posPartAbove ENNReal.ofNat_ne_top hk u) =
      splitBackLI hd Ω (splitFrontierTraceL hd hΩ
        (W1p.posPartAbove ENNReal.ofNat_ne_top hk (splitPullL hd Ω u))) :=
    (frontierTraceEuclidL_eq_comp hd hΩ (W1p.posPartAbove ENNReal.ofNat_ne_top hk u)).trans
      (congrArg (fun v ↦ splitBackLI hd Ω (splitFrontierTraceL hd hΩ v)) hcomm)
  have heq2 := frontierTraceEuclidL_eq_comp hd hΩ u
  have h1 := Lp.ext_iff.mp heq1
  have h2 := Lp.ext_iff.mp heq2
  have htr_trunc := splitFrontierTraceL_posPartAbove_ae hd hΩ hk (splitPullL hd Ω u)
  have hb1 := splitBackLI_coeFn hd Ω (splitFrontierTraceL hd hΩ
    (W1p.posPartAbove ENNReal.ofNat_ne_top hk (splitPullL hd Ω u)))
  have hb2 := splitBackLI_coeFn hd Ω (splitFrontierTraceL hd hΩ (splitPullL hd Ω u))
  have htr_pull := (measurePreserving_euclideanSplitEquiv_surface hd Ω).quasiMeasurePreserving.ae
    htr_trunc
  filter_upwards [h1, h2, hb1, hb2, htr_pull] with x hx1 hx2 hxb1 hxb2 hx3
  exact (hx1.trans hxb1).trans (hx3.trans (congrArg (fun t ↦ max (t - k) 0)
    (hx2.trans hxb2).symm))

/-- **Supercritical Euclidean boundary trace estimate**: on any bounded Lipschitz domain
`Ω ⊆ ℝ^d` (`0 < d`), for `q = 2 + 1 / (2 d) > 2`, there exists `K > 0` such that every
`u ∈ W^{1,2}(Ω)` satisfies
`∫⁻ x, ENNReal.ofReal (|γ u x|^q) ∂σ_∂ ≤ ENNReal.ofReal (K * ‖u‖^q)`. -/
theorem exists_supercritical_frontierTraceEuclidL_bound {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    let q : ℝ := 2 + 1 / (2 * (d : ℝ))
    ∃ K : ℝ, 0 < K ∧ ∀ u : W1p volume Ω 2,
      ∫⁻ x, ENNReal.ofReal
          (|(frontierTraceEuclidL hd hΩ u : EuclideanSpace ℝ (Fin d) → ℝ) x| ^ q)
        ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) ≤
        ENNReal.ofReal (K * ‖u‖ ^ q) := by
  obtain ⟨K, hKpos, hK⟩ := splitFrontierTraceL_supercritical_bound hd hΩ
  refine ⟨K, hKpos, fun u ↦ ?_⟩
  let q : ℝ := 2 + 1 / (2 * (d : ℝ))
  have hqnn : 0 ≤ q := by positivity
  have hb_ae : (frontierTraceEuclidL hd hΩ u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
      euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ (splitFrontierTraceL hd hΩ (splitPullL hd Ω u) :
        WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) → ℝ) (euclideanSplitEquiv hd x) :=
    (Lp.ext_iff.mp (frontierTraceEuclidL_eq_comp hd hΩ u)).trans
      (splitBackLI_coeFn hd Ω (splitFrontierTraceL hd hΩ (splitPullL hd Ω u)))
  let F : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) → ℝ≥0∞ :=
    fun y ↦ ENNReal.ofReal (|(splitFrontierTraceL hd hΩ (splitPullL hd Ω u) :
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) → ℝ) y| ^ q)
  have hlint_eq : ∫⁻ x, ENNReal.ofReal
      (|(frontierTraceEuclidL hd hΩ u : EuclideanSpace ℝ (Fin d) → ℝ) x| ^ q)
      ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) =
      ∫⁻ y, F y ∂PaperLib.frontierSurfaceMeasure (splitOpens hd Ω : Set _) := by
    have h1 : ∫⁻ x, ENNReal.ofReal
        (|(frontierTraceEuclidL hd hΩ u : EuclideanSpace ℝ (Fin d) → ℝ) x| ^ q)
        ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) =
        ∫⁻ x, F (euclideanSplitEquiv hd x)
          ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
      lintegral_congr_ae (hb_ae.mono fun x hx ↦ by dsimp only [F]; rw [hx])
    have h2 : ∫⁻ x, F (euclideanSplitEquiv hd x)
          ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) =
        ∫⁻ y, F y ∂PaperLib.frontierSurfaceMeasure (splitOpens hd Ω : Set _) :=
      (measurePreserving_euclideanSplitEquiv_surface hd Ω).lintegral_comp_emb
        (euclideanSplitEquiv hd).toHomeomorph.measurableEmbedding F
    exact h1.trans h2
  rw [hlint_eq]
  have hpull_norm : ‖splitPullL hd Ω u‖ ≤ ‖u‖ := W1p.norm_compAffineIsometryEquivL_le _ _ u
  have hrpow : K * ‖splitPullL hd Ω u‖ ^ q ≤ K * ‖u‖ ^ q :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hpull_norm hqnn) hKpos.le
  exact (hK (splitPullL hd Ω u)).trans (ENNReal.ofReal_le_ofReal hrpow)

/-- **Compactness of the Euclidean boundary trace operator**: on any bounded Lipschitz domain
`Ω ⊆ ℝ^d` (`0 < d`), `frontierTraceEuclidL hd hΩ : W^{1,2}(Ω) →L[ℝ] L²(∂Ω, σ_∂)` is a compact
linear operator. -/
theorem isCompactOperator_frontierTraceEuclidL {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    IsCompactOperator (frontierTraceEuclidL hd hΩ) := by
  let hLD := IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hd
  have heq : frontierTraceEuclidL hd hΩ =
      (splitBackLI hd Ω).toContinuousLinearMap.comp
        ((splitFrontierTraceL hd hΩ).comp (splitPullL hd Ω)) := by
    ext1 u
    exact frontierTraceEuclidL_eq_comp hd hΩ u
  rw [heq]
  have htr_comp : IsCompactOperator (splitFrontierTraceL hd hΩ) :=
    W1p.isCompactOperator_frontierTrace hLD.choose_spec.1 hLD.choose_spec.2
  exact (htr_comp.comp_clm (splitPullL hd Ω)).clm_comp (splitBackLI hd Ω).toContinuousLinearMap

end TraceProperties

/-! ### Section 2: Global Stampacchia `L^\infty` Bound for Weak Neumann Solutions -/

section WeakNeumannLinfty

private lemma integral_norm_sq_eq_norm_sq_lp'
    {α F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (f : Lp F 2 μ) :
    ∫ x, ‖f x‖ ^ 2 ∂μ = ‖f‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ (real_inner_self_eq_norm_sq _).symm)

private lemma l2_abs_integral_le_sqrt_measure_mul_norm {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] (f : Lp ℝ 2 μ) :
    ∫ x, |f x| ∂μ ≤ Real.sqrt (μ univ).toReal * ‖f‖ := by
  have hint1 : MemLp (fun _ : α ↦ (1 : ℝ)) (ENNReal.ofReal 2) μ := by
    simpa only [ENNReal.ofReal_ofNat] using memLp_const (1 : ℝ) (p := (2 : ℝ≥0∞)) (μ := μ)
  have hint2 : MemLp (fun x ↦ |f x|) (ENNReal.ofReal 2) μ := by
    simpa only [ENNReal.ofReal_ofNat, Real.norm_eq_abs] using (Lp.memLp f).norm
  have hholder := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg
    Real.HolderConjugate.two_two (Eventually.of_forall fun _ ↦ zero_le_one)
    (Eventually.of_forall fun x ↦ abs_nonneg (f x)) hint1 hint2
  have h1 : (∫ _ : α, (1 : ℝ) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) = Real.sqrt (μ univ).toReal := by
    simp only [Real.one_rpow, integral_const, smul_eq_mul, mul_one, Measure.real_def,
      ← Real.sqrt_eq_rpow]
  have h2 : (∫ x, |f x| ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) = ‖f‖ := by
    simp only [Real.rpow_two]
    have hsq : ∫ x, |f x| ^ 2 ∂μ = ‖f‖ ^ 2 := by
      simpa only [Real.norm_eq_abs] using integral_norm_sq_eq_norm_sq_lp' f
    rw [hsq, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)]
  simpa only [one_mul, h1, h2] using hholder

private lemma l2_abs_setIntegral_le_sqrt_measure_mul_norm {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {A : Set α} (hA : MeasurableSet A) (f : Lp ℝ 2 μ) :
    ∫ x in A, |f x| ∂μ ≤ Real.sqrt (μ A).toReal * ‖f‖ := by
  have hint1 : MemLp (A.indicator fun _ : α ↦ (1 : ℝ)) (ENNReal.ofReal 2) μ := by
    simpa only [ENNReal.ofReal_ofNat] using
      (memLp_const (1 : ℝ) (p := (2 : ℝ≥0∞)) (μ := μ)).indicator hA.nullMeasurableSet
  have hint2 : MemLp (fun x ↦ |f x|) (ENNReal.ofReal 2) μ := by
    simpa only [ENNReal.ofReal_ofNat, Real.norm_eq_abs] using (Lp.memLp f).norm
  have hholder := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg
    Real.HolderConjugate.two_two
    (Eventually.of_forall fun x ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) x)
    (Eventually.of_forall fun x ↦ abs_nonneg (f x)) hint1 hint2
  have h1 : (∫ x, (A.indicator fun _ : α ↦ (1 : ℝ)) x ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) =
      Real.sqrt (μ A).toReal := by
    have hind : ∀ x, (A.indicator fun _ : α ↦ (1 : ℝ)) x ^ (2 : ℝ) =
        A.indicator (fun _ ↦ (1 : ℝ)) x := fun x ↦ by
      by_cases hx : x ∈ A
      · rw [indicator_of_mem hx, Real.one_rpow]
      · rw [indicator_of_notMem hx, Real.zero_rpow two_ne_zero]
    simp_rw [hind, integral_indicator hA, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real_def, ← Real.sqrt_eq_rpow]
  have h2 : (∫ x, |f x| ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) = ‖f‖ := by
    simp only [Real.rpow_two]
    have hsq : ∫ x, |f x| ^ 2 ∂μ = ‖f‖ ^ 2 := by
      simpa only [Real.norm_eq_abs] using integral_norm_sq_eq_norm_sq_lp' f
    rw [hsq, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)]
  have hLHS : ∫ x in A, |f x| ∂μ = ∫ x, (A.indicator fun _ : α ↦ (1 : ℝ)) x * |f x| ∂μ := by
    rw [← integral_indicator hA]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx, indicator_of_mem hx, one_mul]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, zero_mul]
  rw [hLHS]
  exact hholder.trans_eq (by rw [h1, h2])

private lemma integral_mul_le_mul_integral_abs {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {ψ : α → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hψ : ∀ᵐ x ∂μ, |ψ x| ≤ M) (f : Lp ℝ 2 μ) :
    ∫ x, ψ x * f x ∂μ ≤ M * ∫ x, |f x| ∂μ := by
  by_cases hint : Integrable (fun x ↦ ψ x * f x) μ
  · have hnorm_int : Integrable (fun x ↦ M * |f x|) μ :=
      ((Lp.memLp f).integrable one_le_two).abs.const_mul M
    calc ∫ x, ψ x * f x ∂μ
        ≤ ∫ x, |ψ x * f x| ∂μ := by
          refine integral_mono_ae hint hint.abs ?_
          exact Eventually.of_forall fun x ↦ le_abs_self _
      _ ≤ ∫ x, M * |f x| ∂μ := by
          refine integral_mono_ae hint.abs hnorm_int ?_
          filter_upwards [hψ] with x hx
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
      _ = M * ∫ x, |f x| ∂μ := integral_const_mul M _
  · rw [integral_undef hint]
    exact mul_nonneg hM (integral_nonneg fun _ ↦ abs_nonneg _)

private lemma measure_superlevel_toReal_le_norm_sq_div {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (f : Lp ℝ 2 μ) {k : ℝ} (hk : 0 < k) :
    (μ {x | k < (f : α → ℝ) x}).toReal ≤ ‖f‖ ^ 2 / k ^ 2 := by
  have hmeas : NullMeasurableSet {x | k < (f : α → ℝ) x} μ :=
    (Lp.aestronglyMeasurable f).aemeasurable.nullMeasurable measurableSet_Ioi
  have h1 : ENNReal.ofReal (k ^ 2) * μ {x | k < (f : α → ℝ) x} ≤ ENNReal.ofReal (‖f‖ ^ 2) := by
    have hsq : ENNReal.ofReal (‖f‖ ^ 2) = ∫⁻ x, ENNReal.ofReal (|(f : α → ℝ) x| ^ 2) ∂μ := by
      have hInt : Integrable (fun x ↦ |(f : α → ℝ) x| ^ 2) μ := by
        simpa only [Real.norm_eq_abs] using (Lp.memLp f).norm.integrable_sq
      rw [← integral_norm_sq_eq_norm_sq_lp' f]
      have heq : ∫ x, ‖(f : α → ℝ) x‖ ^ 2 ∂μ = ∫ x, |(f : α → ℝ) x| ^ 2 ∂μ :=
        integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only; rw [Real.norm_eq_abs])
      rw [heq, ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    rw [hsq, ← setLIntegral_const, ← lintegral_indicator₀ hmeas]
    refine lintegral_mono fun x ↦ ?_
    by_cases hx : k < (f : α → ℝ) x
    · rw [indicator_of_mem hx]
      refine ENNReal.ofReal_le_ofReal ?_
      have habs : k ≤ |(f : α → ℝ) x| := hx.le.trans (le_abs_self _)
      exact (sq_le_sq₀ hk.le (abs_nonneg _)).2 habs
    · rw [indicator_of_notMem hx]
      exact zero_le
  have hk2 : 0 < k ^ 2 := sq_pos_of_pos hk
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hk2.le, ENNReal.toReal_ofReal (sq_nonneg _)] at hto
  exact (le_div_iff₀ hk2).2 (by linarith)

private lemma inner_gradient_posPartAbove_eq_norm_sq {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {k : ℝ} (hk : 0 ≤ k) (u : W1p volume Ω 2) :
    ‖W1p.gradient (W1p.posPartAbove ENNReal.ofNat_ne_top hk u)‖ ^ 2 =
      ⟪W1p.gradient u, W1p.gradient (W1p.posPartAbove ENNReal.ofNat_ne_top hk u)⟫_ℝ := by
  let w := W1p.posPartAbove ENNReal.ofNat_ne_top hk u
  rw [← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [W1p.gradient_posPartAbove_ae ENNReal.ofNat_ne_top hk u] with x hx
  rw [hx]
  by_cases hx' : k < W1p.value u x
  · rw [Set.indicator_of_mem (show x ∈ {y | k < W1p.value u y} from hx'),
      real_inner_self_eq_norm_sq]
  · rw [Set.indicator_of_notMem (show x ∉ {y | k < W1p.value u y} from hx'),
      norm_zero, zero_pow two_ne_zero, inner_zero_right]

private lemma stampacchia_k0_bound {cm C2 M S gam guNorm φk0 k0 : ℝ}
    (hcm_pos : 0 < cm) (hk0_pos : 0 < k0) (hS_inv : 0 ≤ S⁻¹) (hgam : 0 ≤ gam)
    (hC2M : 0 ≤ C2 * M) (hgu_nn : 0 ≤ guNorm) (hgu_le : guNorm ≤ C2 * M)
    (hk0_ge : C2 * M * S⁻¹ * gam * Real.sqrt (2 / cm) ≤ k0)
    (hcheb : φk0 ≤ guNorm ^ 2 / k0 ^ 2) :
    S⁻¹ ^ 2 * gam ^ 2 * φk0 ≤ cm / 2 := by
  have hsqrt2 : Real.sqrt (2 / cm) ^ 2 = 2 / cm := Real.sq_sqrt (by positivity)
  have hsq_k0 : (C2 * M * S⁻¹ * gam) ^ 2 * (2 / cm) ≤ k0 ^ 2 := by
    have h1 : (C2 * M * S⁻¹ * gam * Real.sqrt (2 / cm)) ^ 2 ≤ k0 ^ 2 :=
      (sq_le_sq₀ (by positivity) hk0_pos.le).2 hk0_ge
    rwa [mul_pow, hsqrt2] at h1
  have hnum : (C2 * M) ^ 2 * (S⁻¹ ^ 2 * gam ^ 2) * (2 / cm) ≤ k0 ^ 2 := by
    linarith only [hsq_k0, show (C2 * M * S⁻¹ * gam) ^ 2 * (2 / cm) =
      (C2 * M) ^ 2 * (S⁻¹ ^ 2 * gam ^ 2) * (2 / cm) by ring]
  have hgu_sq : guNorm ^ 2 ≤ (C2 * M) ^ 2 := (sq_le_sq₀ hgu_nn hC2M).2 hgu_le
  have h1 : guNorm ^ 2 * (S⁻¹ ^ 2 * gam ^ 2) ≤ (C2 * M) ^ 2 * (S⁻¹ ^ 2 * gam ^ 2) :=
    mul_le_mul_of_nonneg_right hgu_sq (by positivity)
  have h2 : (C2 * M) ^ 2 * (S⁻¹ ^ 2 * gam ^ 2) ≤ (cm / 2) * k0 ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hnum (half_pos hcm_pos).le
    have hcm2 : (cm / 2) * (2 / cm) = 1 := by field_simp [hcm_pos.ne']
    have hcancel : (cm / 2) * ((C2 * M) ^ 2 * (S⁻¹ ^ 2 * gam ^ 2) * (2 / cm)) =
        (C2 * M) ^ 2 * (S⁻¹ ^ 2 * gam ^ 2) := by
      calc (cm / 2) * ((C2 * M) ^ 2 * (S⁻¹ ^ 2 * gam ^ 2) * (2 / cm))
          = ((cm / 2) * (2 / cm)) * ((C2 * M) ^ 2 * (S⁻¹ ^ 2 * gam ^ 2)) := by ring
        _ = (C2 * M) ^ 2 * (S⁻¹ ^ 2 * gam ^ 2) := by rw [hcm2, one_mul]
    linarith only [hmul, hcancel]
  have hdiv := (div_le_iff₀ (sq_pos_of_pos hk0_pos)).mpr (h1.trans h2)
  calc S⁻¹ ^ 2 * gam ^ 2 * φk0
      ≤ S⁻¹ ^ 2 * gam ^ 2 * (guNorm ^ 2 / k0 ^ 2) :=
        mul_le_mul_of_nonneg_left hcheb (by positivity)
    _ = guNorm ^ 2 * (S⁻¹ ^ 2 * gam ^ 2) / k0 ^ 2 := by ring
    _ ≤ cm / 2 := hdiv

private lemma weakNeumann_mean_trunc_sq {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {cm : ℝ}
    (hS_pos : 0 < (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))
      (frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal)
    (hσ_restr : (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict
      (frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))) =
      euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (u : W1p volume Ω 2) {k : ℝ} (hk0 : 0 ≤ k)
    (hcoeff : (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))
          (frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal⁻¹ ^ 2 *
        ‖frontierTraceEuclidL hd hΩ‖ ^ 2 *
        (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) {x | k <
          (frontierTraceEuclidL hd hΩ u : EuclideanSpace ℝ (Fin d) → ℝ) x}).toReal ≤
        cm / 2) :
    (boundaryMeanL hd hΩ (frontier Ω) (W1p.posPartAbove ENNReal.ofNat_ne_top hk0 u)) ^ 2 ≤
      (cm / 2) * ‖W1p.posPartAbove ENNReal.ofNat_ne_top hk0 u‖ ^ 2 := by
  let σ := euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))
  let γ := frontierTraceEuclidL hd hΩ
  have hsurf_fin : IsFiniteMeasure σ :=
    isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedLipschitzDomain hΩ
  let A : Set (EuclideanSpace ℝ (Fin d)) := {x | k < (γ u : EuclideanSpace ℝ (Fin d) → ℝ) x}
  have hA_meas : MeasurableSet A := (Lp.stronglyMeasurable (γ u)).measurable measurableSet_Ioi
  let w := W1p.posPartAbove ENNReal.ofNat_ne_top hk0 u
  have htr_w := frontierTraceEuclidL_posPartAbove_ae hd hΩ hk0 u
  have hpart_w := partialBoundaryTraceL_ae_eq hd hΩ (frontier Ω) w
  have hint_eq : ∫ x, (partialBoundaryTraceL hd hΩ (frontier Ω) w :
      EuclideanSpace ℝ (Fin d) → ℝ) x ∂(σ.restrict
        (frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))) =
      ∫ x in A, (γ w : EuclideanSpace ℝ (Fin d) → ℝ) x ∂σ := by
    have h1 : ∫ x, (partialBoundaryTraceL hd hΩ (frontier Ω) w :
        EuclideanSpace ℝ (Fin d) → ℝ) x ∂(σ.restrict
          (frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))) =
        ∫ x, (γ w : EuclideanSpace ℝ (Fin d) → ℝ) x ∂σ :=
      (integral_congr_ae hpart_w).trans
        (congrArg (fun μ ↦ ∫ x, (γ w : EuclideanSpace ℝ (Fin d) → ℝ) x ∂μ) hσ_restr)
    have h2 : ∫ x, (γ w : EuclideanSpace ℝ (Fin d) → ℝ) x ∂σ =
        ∫ x in A, (γ w : EuclideanSpace ℝ (Fin d) → ℝ) x ∂σ := by
      rw [← integral_indicator hA_meas]
      refine integral_congr_ae (htr_w.mono fun x hx ↦ ?_)
      dsimp only at hx ⊢
      by_cases hxA : x ∈ A
      · rw [indicator_of_mem hxA]
      · have hle : (γ u : EuclideanSpace ℝ (Fin d) → ℝ) x ≤ k := not_lt.mp hxA
        have h0 : (γ w : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 := by
          rw [hx, max_eq_right (sub_nonpos.mpr hle)]
        rw [indicator_of_notMem hxA, h0]
    exact h1.trans h2
  have hmean_abs : |boundaryMeanL hd hΩ (frontier Ω) w| ≤
      (σ (frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal⁻¹ *
        Real.sqrt (σ A).toReal * ‖γ‖ * ‖w‖ := by
    rw [boundaryMeanL_apply, hint_eq, abs_mul, abs_of_pos (inv_pos.mpr hS_pos)]
    have habs_int : |∫ x in A, (γ w : EuclideanSpace ℝ (Fin d) → ℝ) x ∂σ| ≤
        ∫ x in A, |(γ w : EuclideanSpace ℝ (Fin d) → ℝ) x| ∂σ :=
      abs_integral_le_integral_abs
    have hcs := l2_abs_setIntegral_le_sqrt_measure_mul_norm hA_meas (γ w)
    have hnorm : ‖γ w‖ ≤ ‖γ‖ * ‖w‖ := γ.le_opNorm w
    have h1 : ∫ x in A, |(γ w : EuclideanSpace ℝ (Fin d) → ℝ) x| ∂σ ≤
        Real.sqrt (σ A).toReal * (‖γ‖ * ‖w‖) :=
      hcs.trans (mul_le_mul_of_nonneg_left hnorm (Real.sqrt_nonneg _))
    exact (mul_le_mul_of_nonneg_left (habs_int.trans h1) (inv_nonneg.mpr hS_pos.le)).trans_eq
      (by ring)
  have hmean_sq : (boundaryMeanL hd hΩ (frontier Ω) w) ^ 2 ≤
      ((σ (frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal⁻¹ ^ 2 *
        ‖γ‖ ^ 2 * (σ A).toReal) * ‖w‖ ^ 2 := by
    rw [← sq_abs (boundaryMeanL hd hΩ (frontier Ω) w)]
    have hsq := (sq_le_sq₀ (abs_nonneg _) (by positivity)).2 hmean_abs
    have hsqrt_sq : Real.sqrt (σ A).toReal ^ 2 = (σ A).toReal := Real.sq_sqrt ENNReal.toReal_nonneg
    calc |boundaryMeanL hd hΩ (frontier Ω) w| ^ 2
        ≤ ((σ (frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal⁻¹ *
            Real.sqrt (σ A).toReal * ‖γ‖ * ‖w‖) ^ 2 := hsq
      _ = ((σ (frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal⁻¹ ^ 2 * ‖γ‖ ^ 2 *
            Real.sqrt (σ A).toReal ^ 2) * ‖w‖ ^ 2 := by ring
      _ = ((σ (frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal⁻¹ ^ 2 * ‖γ‖ ^ 2 *
            (σ A).toReal) * ‖w‖ ^ 2 := by rw [hsqrt_sq]
  exact hmean_sq.trans (mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _))

private lemma weakNeumann_trunc_norm_le {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {cm M : ℝ} (hcm_pos : 0 < cm) (hM_pos : 0 < M)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : ∀ᵐ x ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))), |ψ x| ≤ M)
    {u : W1p volume Ω 2}
    (hweak : ∀ v : W1p volume Ω 2,
      ⟪W1p.gradient u, W1p.gradient v⟫_ℝ =
        ∫ x, ψ x * (frontierTraceEuclidL hd hΩ v : EuclideanSpace ℝ (Fin d) → ℝ) x
          ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hcoerc : ∀ w : W1p volume Ω 2,
      cm * ‖w‖ ^ 2 ≤ ‖W1p.gradient w‖ ^ 2 + (boundaryMeanL hd hΩ (frontier Ω) w) ^ 2)
    {k : ℝ} (hk0 : 0 ≤ k)
    (hm : (boundaryMeanL hd hΩ (frontier Ω) (W1p.posPartAbove ENNReal.ofNat_ne_top hk0 u)) ^ 2 ≤
      (cm / 2) * ‖W1p.posPartAbove ENNReal.ofNat_ne_top hk0 u‖ ^ 2) :
    ‖W1p.posPartAbove ENNReal.ofNat_ne_top hk0 u‖ ≤
      (2 * ‖frontierTraceEuclidL hd hΩ‖ / cm) * M *
        Real.sqrt ((euclideanSurfaceMeasure (Ω : Set _) {x | k <
          (frontierTraceEuclidL hd hΩ u : EuclideanSpace ℝ (Fin d) → ℝ) x}).toReal) := by
  let σ := euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))
  let γ := frontierTraceEuclidL hd hΩ
  have hsurf_fin : IsFiniteMeasure σ :=
    isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedLipschitzDomain hΩ
  let A : Set (EuclideanSpace ℝ (Fin d)) := {x | k < (γ u : EuclideanSpace ℝ (Fin d) → ℝ) x}
  have hA_meas : MeasurableSet A := (Lp.stronglyMeasurable (γ u)).measurable measurableSet_Ioi
  let w := W1p.posPartAbove ENNReal.ofNat_ne_top hk0 u
  have hco := hcoerc w
  have hgrad_lb : (cm / 2) * ‖w‖ ^ 2 ≤ ‖W1p.gradient w‖ ^ 2 := by linarith only [hco, hm]
  have htr_w := frontierTraceEuclidL_posPartAbove_ae hd hΩ hk0 u
  have hint_abs : ∫ x, |(γ w : EuclideanSpace ℝ (Fin d) → ℝ) x| ∂σ =
      ∫ x in A, |(γ w : EuclideanSpace ℝ (Fin d) → ℝ) x| ∂σ := by
    rw [← integral_indicator hA_meas]
    refine integral_congr_ae (htr_w.mono fun x hx ↦ ?_)
    dsimp only at hx ⊢
    by_cases hxA : x ∈ A
    · rw [indicator_of_mem hxA]
    · have hle : (γ u : EuclideanSpace ℝ (Fin d) → ℝ) x ≤ k := not_lt.mp hxA
      have h0 : (γ w : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 := by
        rw [hx, max_eq_right (sub_nonpos.mpr hle)]
      rw [indicator_of_notMem hxA, h0, abs_zero]
  have hgrad_ub : ‖W1p.gradient w‖ ^ 2 ≤ M * (Real.sqrt (σ A).toReal * (‖γ‖ * ‖w‖)) := by
    rw [inner_gradient_posPartAbove_eq_norm_sq hk0 u, hweak w]
    have hb := integral_mul_le_mul_integral_abs hM_pos.le hψ (γ w)
    rw [hint_abs] at hb
    have hcs := l2_abs_setIntegral_le_sqrt_measure_mul_norm hA_meas (γ w)
    have hnorm : ‖γ w‖ ≤ ‖γ‖ * ‖w‖ := γ.le_opNorm w
    exact hb.trans (mul_le_mul_of_nonneg_left
      (hcs.trans (mul_le_mul_of_nonneg_left hnorm (Real.sqrt_nonneg _))) hM_pos.le)
  have hcombined : (cm / 2) * ‖w‖ ^ 2 ≤ M * Real.sqrt (σ A).toReal * ‖γ‖ * ‖w‖ := by
    linarith only [hgrad_lb, hgrad_ub]
  rcases eq_or_lt_of_le (norm_nonneg w) with hw0 | hw_pos
  · rw [← hw0]; positivity
  · have h1 : (cm / 2) * ‖w‖ ≤ M * Real.sqrt (σ A).toReal * ‖γ‖ := by
      nlinarith only [hcombined, hw_pos]
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 / cm)
    have hcancel : (2 / cm) * ((cm / 2) * ‖w‖) = ‖w‖ := by field_simp [hcm_pos.ne']
    rw [hcancel] at h2
    exact h2.trans_eq (by ring)

private lemma weakNeumann_superlevel_rec {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {cm M Kq : ℝ} (hcm_pos : 0 < cm) (hM_pos : 0 < M) (hKq_pos : 0 < Kq)
    (hKq : ∀ u : W1p volume Ω 2,
      ∫⁻ x, ENNReal.ofReal (|(frontierTraceEuclidL hd hΩ u :
          EuclideanSpace ℝ (Fin d) → ℝ) x| ^ (2 + 1 / (2 * (d : ℝ))))
        ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) ≤
        ENNReal.ofReal (Kq * ‖u‖ ^ (2 + 1 / (2 * (d : ℝ)))))
    {u : W1p volume Ω 2} {k h : ℝ} (hk0 : 0 ≤ k) (hkh : k < h)
    (hw_norm_le : ‖W1p.posPartAbove ENNReal.ofNat_ne_top hk0 u‖ ≤
      (2 * ‖frontierTraceEuclidL hd hΩ‖ / cm) * M *
        Real.sqrt ((euclideanSurfaceMeasure (Ω : Set _) {x | k <
          (frontierTraceEuclidL hd hΩ u : EuclideanSpace ℝ (Fin d) → ℝ) x}).toReal)) :
    (euclideanSurfaceMeasure (Ω : Set _) {x | h <
        (frontierTraceEuclidL hd hΩ u : EuclideanSpace ℝ (Fin d) → ℝ) x}).toReal ≤
      ((Kq ^ (1 / (2 + 1 / (2 * (d : ℝ)))) * (2 * ‖frontierTraceEuclidL hd hΩ‖ / cm) + 1) * M /
          (h - k)) ^ (2 + 1 / (2 * (d : ℝ))) *
        (euclideanSurfaceMeasure (Ω : Set _) {x | k <
          (frontierTraceEuclidL hd hΩ u : EuclideanSpace ℝ (Fin d) → ℝ) x}).toReal ^
          ((2 + 1 / (2 * (d : ℝ))) / 2) := by
  let σ := euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))
  let γ := frontierTraceEuclidL hd hΩ
  let q : ℝ := 2 + 1 / (2 * (d : ℝ))
  let β : ℝ := q / 2
  let Mst : ℝ := Kq ^ (1 / q) * (2 * ‖γ‖ / cm) + 1
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 hd
  have hq_pos : 0 < q := by dsimp only [q]; positivity
  have hA_meas (t : ℝ) : MeasurableSet {x | t < (γ u : EuclideanSpace ℝ (Fin d) → ℝ) x} :=
    (Lp.stronglyMeasurable (γ u)).measurable measurableSet_Ioi
  let w := W1p.posPartAbove ENNReal.ofNat_ne_top hk0 u
  have htr_w := frontierTraceEuclidL_posPartAbove_ae hd hΩ hk0 u
  have hgap : 0 < h - k := sub_pos.mpr hkh
  have hlow : ENNReal.ofReal ((h - k) ^ q) *
      σ {x | h < (γ u : EuclideanSpace ℝ (Fin d) → ℝ) x} ≤
      ∫⁻ x, ENNReal.ofReal (|(γ w : EuclideanSpace ℝ (Fin d) → ℝ) x| ^ q) ∂σ := by
    rw [← setLIntegral_const, ← lintegral_indicator (hA_meas h)]
    refine lintegral_mono_ae (htr_w.mono fun x hx ↦ ?_)
    dsimp only at hx ⊢
    by_cases hxA : h < (γ u : EuclideanSpace ℝ (Fin d) → ℝ) x
    · rw [indicator_of_mem hxA]
      refine ENNReal.ofReal_le_ofReal ?_
      have hw_eq : (γ w : EuclideanSpace ℝ (Fin d) → ℝ) x =
          (γ u : EuclideanSpace ℝ (Fin d) → ℝ) x - k := by
        rw [hx, max_eq_left (by linarith only [hxA, hkh])]
      have hgt : h - k ≤ |(γ w : EuclideanSpace ℝ (Fin d) → ℝ) x| := by
        rw [hw_eq, abs_of_nonneg (by linarith only [hxA, hkh])]
        linarith only [hxA]
      exact Real.rpow_le_rpow hgap.le hgt hq_pos.le
    · rw [indicator_of_notMem hxA]
      exact zero_le
  have hup := hlow.trans (hKq w)
  have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hup
  have hqnn_mul : 0 ≤ Kq * ‖w‖ ^ q :=
    mul_nonneg hKq_pos.le (Real.rpow_nonneg (norm_nonneg _) q)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hgap.le q),
    ENNReal.toReal_ofReal hqnn_mul] at htoReal
  have hw_rpow : ‖w‖ ^ q ≤ ((2 * ‖γ‖ / cm) * M *
      Real.sqrt (σ {x | k < (γ u : EuclideanSpace ℝ (Fin d) → ℝ) x}).toReal) ^ q :=
    Real.rpow_le_rpow (norm_nonneg _) hw_norm_le hq_pos.le
  have hsqrt_rpow : Real.sqrt (σ {x | k < (γ u : EuclideanSpace ℝ (Fin d) → ℝ) x}).toReal ^ q =
      (σ {x | k < (γ u : EuclideanSpace ℝ (Fin d) → ℝ) x}).toReal ^ β := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ENNReal.toReal_nonneg]
    congr 1; dsimp only [β]; ring
  have hKq_eq : Kq = (Kq ^ (1 / q)) ^ q := by
    rw [← Real.rpow_mul hKq_pos.le, one_div_mul_cancel hq_pos.ne', Real.rpow_one]
  have hrhs1 : Kq * ‖w‖ ^ q ≤ (Kq ^ (1 / q) * ((2 * ‖γ‖ / cm) * M)) ^ q *
      (σ {x | k < (γ u : EuclideanSpace ℝ (Fin d) → ℝ) x}).toReal ^ β := by
    calc Kq * ‖w‖ ^ q
        ≤ Kq * ((2 * ‖γ‖ / cm) * M *
            Real.sqrt (σ {x | k < (γ u : EuclideanSpace ℝ (Fin d) → ℝ) x}).toReal) ^ q :=
          mul_le_mul_of_nonneg_left hw_rpow hKq_pos.le
      _ = Kq * (((2 * ‖γ‖ / cm) * M) ^ q *
            (σ {x | k < (γ u : EuclideanSpace ℝ (Fin d) → ℝ) x}).toReal ^ β) := by
          rw [Real.mul_rpow (by positivity) (Real.sqrt_nonneg _), hsqrt_rpow]
      _ = ((Kq ^ (1 / q)) ^ q * ((2 * ‖γ‖ / cm) * M) ^ q) *
            (σ {x | k < (γ u : EuclideanSpace ℝ (Fin d) → ℝ) x}).toReal ^ β := by
          nth_rw 1 [hKq_eq]; ring
      _ = (Kq ^ (1 / q) * ((2 * ‖γ‖ / cm) * M)) ^ q *
            (σ {x | k < (γ u : EuclideanSpace ℝ (Fin d) → ℝ) x}).toReal ^ β := by
          rw [← Real.mul_rpow (by positivity) (by positivity)]
  have hbase : Kq ^ (1 / q) * ((2 * ‖γ‖ / cm) * M) ≤ Mst * M := by
    have hle : Kq ^ (1 / q) * (2 * ‖γ‖ / cm) ≤ Mst := by dsimp only [Mst]; linarith only
    calc Kq ^ (1 / q) * ((2 * ‖γ‖ / cm) * M)
        = (Kq ^ (1 / q) * (2 * ‖γ‖ / cm)) * M := by ring
      _ ≤ Mst * M := mul_le_mul_of_nonneg_right hle hM_pos.le
  have hrhs : Kq * ‖w‖ ^ q ≤ (Mst * M) ^ q *
      (σ {x | k < (γ u : EuclideanSpace ℝ (Fin d) → ℝ) x}).toReal ^ β :=
    hrhs1.trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (by positivity) hbase hq_pos.le)
      (Real.rpow_nonneg ENNReal.toReal_nonneg _))
  have hdiv := (le_div_iff₀' (Real.rpow_pos_of_pos hgap q)).mpr (htoReal.trans hrhs)
  calc (σ {x | h < (γ u : EuclideanSpace ℝ (Fin d) → ℝ) x}).toReal
      ≤ (Mst * M) ^ q *
          (σ {x | k < (γ u : EuclideanSpace ℝ (Fin d) → ℝ) x}).toReal ^ β / (h - k) ^ q := hdiv
    _ = (Mst * M / (h - k)) ^ q *
          (σ {x | k < (γ u : EuclideanSpace ℝ (Fin d) → ℝ) x}).toReal ^ β := by
        rw [Real.div_rpow (by positivity) hgap.le]; ring

private theorem exists_ae_frontierTraceEuclidL_le_of_weakNeumann {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty) :
    ∃ C : ℝ, 0 < C ∧ ∀ {M : ℝ} (_hM : 0 ≤ M) {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
      (_hψ : ∀ᵐ x ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))), |ψ x| ≤ M)
      {u : W1p volume Ω 2} (_hmean : boundaryMeanL hd hΩ (frontier Ω) u = 0)
      (_hweak : ∀ v : W1p volume Ω 2,
        ⟪W1p.gradient u, W1p.gradient v⟫_ℝ =
          ∫ x, ψ x * (frontierTraceEuclidL hd hΩ v : EuclideanSpace ℝ (Fin d) → ℝ) x
            ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))),
      ∀ᵐ x ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))),
        (frontierTraceEuclidL hd hΩ u : EuclideanSpace ℝ (Fin d) → ℝ) x ≤ C * M := by
  let σ := euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))
  let γ := frontierTraceEuclidL hd hΩ
  have hsurf_fin : IsFiniteMeasure σ :=
    isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedLipschitzDomain hΩ
  have hσ_pos : 0 < σ (frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    euclideanSurfaceMeasure_frontier_pos_of_isBoundedLipschitzDomain hΩ hne
  have hS_pos : 0 < (σ (frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal :=
    ENNReal.toReal_pos hσ_pos.ne' (measure_lt_top _ _).ne
  have hσ_univ_eq : σ univ = σ (frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
    rw [euclideanSurfaceMeasure_univ,
      euclideanSurfaceMeasure_apply _ isClosed_frontier.measurableSet, inter_self]
  have hS_univ : (σ univ).toReal = (σ (frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal :=
    congrArg ENNReal.toReal hσ_univ_eq
  have hσ_restr : σ.restrict (frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))) = σ := by
    dsimp only [σ]
    rw [euclideanSurfaceMeasure_def, Measure.restrict_restrict isClosed_frontier.measurableSet,
      inter_self]
  obtain ⟨cm, hcm_pos, hcm⟩ := isCoercive_meanAugmentedEnergyForm hd hΩ (frontier Ω) hconn hσ_pos
  have hcoerc (w : W1p volume Ω 2) :
      cm * ‖w‖ ^ 2 ≤ ‖W1p.gradient w‖ ^ 2 + (boundaryMeanL hd hΩ (frontier Ω) w) ^ 2 := by
    have h := hcm w
    rw [meanAugmentedEnergyForm_self] at h
    linarith only [h, show cm * ‖w‖ * ‖w‖ = cm * ‖w‖ ^ 2 by ring]
  let q : ℝ := 2 + 1 / (2 * (d : ℝ))
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 hd
  have hq_gt2 : 2 < q := by
    have h1 : (0 : ℝ) < 1 / (2 * (d : ℝ)) := by positivity
    dsimp only [q]; linarith only [h1]
  have hq_pos : 0 < q := by linarith only [hq_gt2]
  obtain ⟨Kq, hKq_pos, hKq⟩ := exists_supercritical_frontierTraceEuclidL_bound hd hΩ
  let S : ℝ := (σ (frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal
  let C1 : ℝ := cm⁻¹ * Real.sqrt S * ‖γ‖
  let C2 : ℝ := ‖γ‖ * C1
  let C3 : ℝ := 1 + C2 * S⁻¹ * ‖γ‖ * Real.sqrt (2 / cm)
  have hC1_nn : 0 ≤ C1 := by positivity
  have hC2_nn : 0 ≤ C2 := by positivity
  have hC3_pos : 0 < C3 := by
    have hnn : 0 ≤ C2 * S⁻¹ * ‖γ‖ * Real.sqrt (2 / cm) := by positivity
    dsimp only [C3]; linarith only [hnn]
  let Mst_coeff : ℝ := Kq ^ (1 / q) * (2 * ‖γ‖ / cm) + 1
  have hMst_coeff_pos : 0 < Mst_coeff := by
    have hnn : 0 ≤ Kq ^ (1 / q) * (2 * ‖γ‖ / cm) := by positivity
    dsimp only [Mst_coeff]; linarith only [hnn]
  let β : ℝ := q / 2
  have hβ_gt1 : 1 < β := by dsimp only [β]; linarith only [hq_gt2]
  let C4 : ℝ := Mst_coeff * S ^ ((β - 1) / q) * (2 : ℝ) ^ (β / (β - 1))
  have hC4_pos : 0 < C4 := by positivity
  let C : ℝ := C3 + C4
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun {M} hM {ψ} hψ {u} hmean hweak ↦ ?_⟩
  rcases eq_or_lt_of_le hM with rfl | hM_pos
  · have hgrad0 : ‖W1p.gradient u‖ ^ 2 ≤ 0 := by
      rw [← real_inner_self_eq_norm_sq, hweak u]
      have hb := integral_mul_le_mul_integral_abs le_rfl hψ (γ u)
      simpa only [zero_mul] using hb
    have hu0 : cm * ‖u‖ ^ 2 ≤ 0 := by
      have h1 := hcoerc u
      rw [hmean, zero_pow two_ne_zero, add_zero] at h1
      linarith only [h1, hgrad0]
    have hu_norm0 : ‖u‖ = 0 := by
      by_contra hne0
      have hpos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hne0)
      linarith only [hu0, mul_pos hcm_pos (sq_pos_of_pos hpos)]
    have hu_zero : u = 0 := norm_eq_zero.mp hu_norm0
    have htr0 : γ u = 0 := by rw [hu_zero, map_zero]
    filter_upwards [htr0 ▸ Lp.coeFn_zero ℝ 2 σ] with x hx
    rw [hx, Pi.zero_apply, mul_zero]
  · -- Case `0 < M`: establish `‖γ u‖ ≤ C2 * M`, then apply Stampacchia from `k₀ = C3 * M`.
    have hu_norm_le : ‖u‖ ≤ C1 * M := by
      have h1 : cm * ‖u‖ ^ 2 ≤ M * (Real.sqrt S * (‖γ‖ * ‖u‖)) := by
        have hc := hcoerc u
        rw [hmean, zero_pow two_ne_zero, add_zero] at hc
        rw [← real_inner_self_eq_norm_sq (W1p.gradient u), hweak u] at hc
        have hb := integral_mul_le_mul_integral_abs hM_pos.le hψ (γ u)
        have hcs := l2_abs_integral_le_sqrt_measure_mul_norm (γ u)
        rw [hS_univ] at hcs
        have hgam := γ.le_opNorm u
        have h2 : M * ∫ x, |(γ u : EuclideanSpace ℝ (Fin d) → ℝ) x| ∂σ ≤
            M * (Real.sqrt S * (‖γ‖ * ‖u‖)) :=
          mul_le_mul_of_nonneg_left
            (hcs.trans (mul_le_mul_of_nonneg_left hgam (Real.sqrt_nonneg _)))
            hM_pos.le
        exact hc.trans (hb.trans h2)
      rcases eq_or_lt_of_le (norm_nonneg u) with hu0 | hu_pos
      · rw [← hu0]; positivity
      · have h2 : cm * ‖u‖ ≤ M * Real.sqrt S * ‖γ‖ := by
          nlinarith only [h1, hu_pos]
        have h3 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hcm_pos.le)
        rw [← mul_assoc, inv_mul_cancel₀ hcm_pos.ne', one_mul] at h3
        have h4 : cm⁻¹ * (M * Real.sqrt S * ‖γ‖) = C1 * M := by dsimp only [C1]; ring
        linarith only [h3, h4]
    have hγu_le : ‖γ u‖ ≤ C2 * M :=
      (γ.le_opNorm u).trans ((mul_le_mul_of_nonneg_left hu_norm_le (norm_nonneg γ)).trans_eq
        (by dsimp only [C2]; ring))
    let k0 : ℝ := C3 * M
    have hk0_pos : 0 < k0 := mul_pos hC3_pos hM_pos
    let A : ℝ → Set (EuclideanSpace ℝ (Fin d)) :=
      fun k ↦ {x | k < (γ u : EuclideanSpace ℝ (Fin d) → ℝ) x}
    let φ : ℝ → ℝ := fun k ↦ (σ (A k)).toReal
    have hφ_nn (k : ℝ) (_ : k0 ≤ k) : 0 ≤ φ k := ENNReal.toReal_nonneg
    have hφ_anti : AntitoneOn φ (Ici k0) := by
      intro a _ b _ hab
      refine ENNReal.toReal_mono (measure_ne_top σ _) (measure_mono fun x hx ↦ ?_)
      exact lt_of_le_of_lt hab hx
    have hφ_le_S (k : ℝ) : φ k ≤ S := by
      dsimp only [φ, S]
      rw [← hσ_univ_eq]
      exact ENNReal.toReal_mono (measure_ne_top σ _) (measure_mono (subset_univ _))
    have hφ_k0_bound : S⁻¹ ^ 2 * ‖γ‖ ^ 2 * φ k0 ≤ cm / 2 := by
      have hcheb : φ k0 ≤ ‖γ u‖ ^ 2 / k0 ^ 2 :=
        measure_superlevel_toReal_le_norm_sq_div (γ u) hk0_pos
      have hC3_ge : C2 * S⁻¹ * ‖γ‖ * Real.sqrt (2 / cm) ≤ C3 := by
        dsimp only [C3]; linarith only
      have hk0_ge : C2 * M * S⁻¹ * ‖γ‖ * Real.sqrt (2 / cm) ≤ k0 := by
        calc C2 * M * S⁻¹ * ‖γ‖ * Real.sqrt (2 / cm)
            = (C2 * S⁻¹ * ‖γ‖ * Real.sqrt (2 / cm)) * M := by ring
          _ ≤ C3 * M := mul_le_mul_of_nonneg_right hC3_ge hM_pos.le
      exact stampacchia_k0_bound hcm_pos hk0_pos (inv_nonneg.2 hS_pos.le) (norm_nonneg γ)
        (mul_nonneg hC2_nn hM_pos.le) (norm_nonneg _) hγu_le hk0_ge hcheb
    have hw_norm_le {k : ℝ} (hk : k0 ≤ k) (hk0 : 0 ≤ k) :
        ‖W1p.posPartAbove ENNReal.ofNat_ne_top hk0 u‖ ≤ (2 * ‖γ‖ / cm) * M * Real.sqrt (φ k) := by
      have hφ_mono : φ k ≤ φ k0 := hφ_anti (mem_Ici.mpr le_rfl) (mem_Ici.mpr hk) hk
      have hcoeff : S⁻¹ ^ 2 * ‖γ‖ ^ 2 * φ k ≤ cm / 2 :=
        (mul_le_mul_of_nonneg_left hφ_mono (by positivity)).trans hφ_k0_bound
      have hm := weakNeumann_mean_trunc_sq hd hΩ hS_pos hσ_restr u hk0 hcoeff
      exact weakNeumann_trunc_norm_le hd hΩ hcm_pos hM_pos hψ hweak hcoerc hk0 hm
    have hrec : ∀ k h, k0 ≤ k → k < h → φ h ≤ (Mst_coeff * M / (h - k)) ^ q * φ k ^ β :=
      fun k h hk hkh ↦
        weakNeumann_superlevel_rec hd hΩ hcm_pos hM_pos hKq_pos hKq (hk0_pos.le.trans hk) hkh
          (hw_norm_le hk (hk0_pos.le.trans hk))
    have hstamp := apply_add_eq_zero_of_le_div_sub_rpow_mul_rpow (mul_pos hMst_coeff_pos hM_pos)
      hq_pos hβ_gt1 hφ_nn hφ_anti hrec
    have hd_le : k0 + Mst_coeff * M * φ k0 ^ ((β - 1) / q) * (2 : ℝ) ^ (β / (β - 1)) ≤ C * M := by
      have hpow_le : φ k0 ^ ((β - 1) / q) ≤ S ^ ((β - 1) / q) :=
        Real.rpow_le_rpow ENNReal.toReal_nonneg (hφ_le_S k0) (by
          have : 0 < β - 1 := sub_pos.mpr hβ_gt1
          positivity)
      have h1 : Mst_coeff * M * φ k0 ^ ((β - 1) / q) * (2 : ℝ) ^ (β / (β - 1)) ≤ C4 * M := by
        have h2 : Mst_coeff * M * φ k0 ^ ((β - 1) / q) * (2 : ℝ) ^ (β / (β - 1)) ≤
            Mst_coeff * M * S ^ ((β - 1) / q) * (2 : ℝ) ^ (β / (β - 1)) := by
          gcongr
        exact h2.trans_eq (by dsimp only [C4]; ring)
      have hC_eq : C * M = k0 + C4 * M := by dsimp only [C, k0]; ring
      linarith only [h1, hC_eq]
    have hk0_le_d :
        k0 ≤ k0 + Mst_coeff * M * φ k0 ^ ((β - 1) / q) * (2 : ℝ) ^ (β / (β - 1)) := by
      have hnn : 0 ≤ Mst_coeff * M * φ k0 ^ ((β - 1) / q) * (2 : ℝ) ^ (β / (β - 1)) := by
        positivity
      linarith only [hnn]
    have hCM_ge : k0 + Mst_coeff * M * φ k0 ^ ((β - 1) / q) * (2 : ℝ) ^ (β / (β - 1)) ≤ C * M :=
      hd_le
    have hφ_CM : φ (C * M) = 0 := le_antisymm
      ((hφ_anti (mem_Ici.mpr hk0_le_d) (mem_Ici.mpr (hk0_le_d.trans hCM_ge)) hCM_ge).trans_eq
        hstamp)
      ENNReal.toReal_nonneg
    have hσ_CM : σ (A (C * M)) = 0 := by
      rw [ENNReal.toReal_eq_zero_iff] at hφ_CM
      exact hφ_CM.resolve_right (measure_ne_top σ _)
    have hae_not : ∀ᵐ x ∂σ, ¬ (C * M < (γ u : EuclideanSpace ℝ (Fin d) → ℝ) x) :=
      ae_iff.mpr (by simpa only [not_not] using hσ_CM)
    exact hae_not.mono fun x hx ↦ not_lt.mp hx

private theorem ae_value_le_of_ae_frontierTraceEuclidL_le {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    {B : ℝ} (hB : 0 ≤ B) {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    {u : W1p volume Ω 2}
    (hweak : ∀ v : W1p volume Ω 2,
      ⟪W1p.gradient u, W1p.gradient v⟫_ℝ =
        ∫ x, ψ x * (frontierTraceEuclidL hd hΩ v : EuclideanSpace ℝ (Fin d) → ℝ) x
          ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (htr_le : ∀ᵐ x ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))),
      (frontierTraceEuclidL hd hΩ u : EuclideanSpace ℝ (Fin d) → ℝ) x ≤ B) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), W1p.value u x ≤ B := by
  let σ := euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))
  let γ := frontierTraceEuclidL hd hΩ
  have hσ_pos : 0 < σ (frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    euclideanSurfaceMeasure_frontier_pos_of_isBoundedLipschitzDomain hΩ hne
  obtain ⟨cm, hcm_pos, hcm⟩ := isCoercive_meanAugmentedEnergyForm hd hΩ (frontier Ω) hconn hσ_pos
  let w := W1p.posPartAbove ENNReal.ofNat_ne_top hB u
  have hγw0 : γ w = 0 := by
    refine Lp.ext ?_
    filter_upwards [frontierTraceEuclidL_posPartAbove_ae hd hΩ hB u, htr_le,
      Lp.coeFn_zero ℝ 2 σ] with x hx hle h0
    rw [hx, h0, Pi.zero_apply, max_eq_right (sub_nonpos.mpr hle)]
  have hpart_w0 : partialBoundaryTraceL hd hΩ (frontier Ω) w = 0 := by
    have hσ_restr : σ.restrict (frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))) = σ := by
      dsimp only [σ]
      rw [euclideanSurfaceMeasure_def, Measure.restrict_restrict isClosed_frontier.measurableSet,
        inter_self]
    refine Lp.ext ?_
    have hae := partialBoundaryTraceL_ae_eq hd hΩ (frontier Ω) w
    have hγ0 : (γ w : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
        σ.restrict (frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))] fun _ ↦ 0 := by
      rw [hσ_restr]
      exact hγw0 ▸ Lp.coeFn_zero ℝ 2 σ
    filter_upwards [hae, hγ0,
      Lp.coeFn_zero ℝ 2 (σ.restrict (frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))))]
      with x h1 h2 h3
    rw [h1, h2]
    exact h3.symm
  have hmean_w0 : boundaryMeanL hd hΩ (frontier Ω) w = 0 := by
    rw [boundaryMeanL_apply]
    have h0 : (partialBoundaryTraceL hd hΩ (frontier Ω) w : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
        σ.restrict (frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))] fun _ ↦ 0 :=
      hpart_w0 ▸ Lp.coeFn_zero ℝ 2 _
    rw [integral_congr_ae h0, integral_zero, mul_zero]
  have hgrad_w0 : ‖W1p.gradient w‖ ^ 2 = 0 := by
    have heq := inner_gradient_posPartAbove_eq_norm_sq hB u
    rw [hweak w, hγw0] at heq
    have h0 : (fun x ↦ ψ x * ((0 : Lp ℝ 2 σ) : EuclideanSpace ℝ (Fin d) → ℝ) x) =ᵐ[σ]
        fun _ ↦ (0 : ℝ) := by
      filter_upwards [Lp.coeFn_zero ℝ 2 σ] with x hx
      rw [hx, Pi.zero_apply, mul_zero]
    rw [integral_congr_ae h0, integral_zero] at heq
    exact heq
  have hw0 : w = 0 := by
    have h := hcm w
    rw [meanAugmentedEnergyForm_self, hgrad_w0, hmean_w0, zero_pow two_ne_zero, zero_add] at h
    by_contra hne0
    have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hne0
    linarith [mul_pos (mul_pos hcm_pos hpos) hpos]
  have hval0 : W1p.value w = 0 := by rw [hw0, map_zero]
  filter_upwards [W1p.value_posPartAbove_ae ENNReal.ofNat_ne_top hB u,
    (Lp.ext_iff.mp hval0).trans (Lp.coeFn_zero ℝ 2 _)] with x h1 h2
  have hm0 : max (W1p.value u x - B) 0 = 0 := h1.symm.trans h2
  linarith [le_max_left (W1p.value u x - B) 0]

/-- **Global Stampacchia $L^\infty$ Neumann bound**: on a connected bounded Lipschitz domain
`Ω ⊆ ℝ^d` (`0 < d`), there exists `C_∞ > 0` depending only on `d` and `Ω` such that every
zero-boundary-mean weak Neumann solution `u ∈ W^{1,2}(Ω)` to
`⟪W1p.gradient u, W1p.gradient v⟫ = ∫ x, ψ x * γ v x ∂σ_∂` with `|ψ| ≤ M` `σ_∂`-a.e. satisfies
`|γ u| ≤ C_∞ * M` `σ_∂`-a.e. and `|W1p.value u| ≤ C_∞ * M` a.e. on `Ω`. -/
theorem exists_ae_abs_le_of_weakNeumann {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty) :
    ∃ C : ℝ, 0 < C ∧ ∀ {M : ℝ} (_hM : 0 ≤ M) {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
      (_hψ : ∀ᵐ x ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))), |ψ x| ≤ M)
      {u : W1p volume Ω 2} (_hmean : boundaryMeanL hd hΩ (frontier Ω) u = 0)
      (_hweak : ∀ v : W1p volume Ω 2,
        ⟪W1p.gradient u, W1p.gradient v⟫_ℝ =
          ∫ x, ψ x * (frontierTraceEuclidL hd hΩ v : EuclideanSpace ℝ (Fin d) → ℝ) x
            ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))),
      (∀ᵐ x ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))),
        |(frontierTraceEuclidL hd hΩ u : EuclideanSpace ℝ (Fin d) → ℝ) x| ≤ C * M) ∧
      (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), |W1p.value u x| ≤ C * M) := by
  obtain ⟨C, hC_pos, hbd⟩ := exists_ae_frontierTraceEuclidL_le_of_weakNeumann hd hΩ hconn hne
  refine ⟨C, hC_pos, fun {M} hM {ψ} hψ {u} hmean hweak ↦ ?_⟩
  have hneg_ψ : ∀ᵐ x ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))), |-ψ x| ≤ M :=
    hψ.mono fun x hx ↦ by simpa [abs_neg] using hx
  have hneg_mean : boundaryMeanL hd hΩ (frontier Ω) (-u) = 0 := by rw [map_neg, hmean, neg_zero]
  have hneg_weak : ∀ v : W1p volume Ω 2,
      ⟪W1p.gradient (-u), W1p.gradient v⟫_ℝ =
        ∫ x, (-ψ x) * (frontierTraceEuclidL hd hΩ v : EuclideanSpace ℝ (Fin d) → ℝ) x
          ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) := fun v ↦ by
    rw [map_neg, inner_neg_left, hweak v, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
  have htr_pos := hbd hM hψ hmean hweak
  have htr_neg := hbd hM hneg_ψ hneg_mean hneg_weak
  have hTneg : (frontierTraceEuclidL hd hΩ (-u) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
      euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ -((frontierTraceEuclidL hd hΩ u : EuclideanSpace ℝ (Fin d) → ℝ) x) := by
    rw [map_neg]; exact Lp.coeFn_neg _
  have htr_abs : ∀ᵐ x ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))),
      |(frontierTraceEuclidL hd hΩ u : EuclideanSpace ℝ (Fin d) → ℝ) x| ≤ C * M := by
    filter_upwards [htr_pos, htr_neg, hTneg] with x hp hn hxn
    rw [hxn] at hn
    exact abs_le.mpr ⟨by linarith, hp⟩
  have hval_pos := ae_value_le_of_ae_frontierTraceEuclidL_le hd hΩ hconn hne
    (mul_nonneg hC_pos.le hM) hweak htr_pos
  have hval_neg := ae_value_le_of_ae_frontierTraceEuclidL_le hd hΩ hconn hne
    (mul_nonneg hC_pos.le hM) hneg_weak htr_neg
  have hVneg : (W1p.value (-u) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] fun x ↦ -(W1p.value u x) := by
    rw [map_neg]; exact Lp.coeFn_neg _
  have hval_abs : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      |W1p.value u x| ≤ C * M := by
    filter_upwards [hval_pos, hval_neg, hVneg] with x hp hn hvn
    rw [hvn] at hn
    exact abs_le.mpr ⟨by linarith, hp⟩
  exact ⟨htr_abs, hval_abs⟩

end WeakNeumannLinfty

end EllipticBoundarySystems

end
