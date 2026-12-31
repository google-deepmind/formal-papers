/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunqing Liu, Chuyu Liu
-/
module

public import PaperLib.Analysis.Holder.PlanarBiLipschitz.KovalevLine.HalfPlaneGeometry
public import TauCeti.Analysis.Complex.Conformal.Jordan.Unbounded
public import TauCeti.Analysis.Complex.Conformal.Inverse.Function
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Carathéodory correspondence for an unbounded Jordan domain

A conformal bijection has a continuous inverse on the finite closure, with the corresponding
boundary maps.

This is a supporting module for L. V. Kovalev, *Sharp distortion growth for bilipschitz
extension of planar maps*, Conform. Geom. Dyn. **16** (2012), 124–131, Theorem 1.2
(doi:10.1090/s1088-4173-2012-00243-3).
-/

public section

open Set Filter Topology Complex MeasureTheory Metric TauCeti Bornology
open scoped OnePoint

namespace PaperLib.EuclideanSpace.KovalevLine

/-- A conformal bijection with continuous inverse up to the finite boundary. -/
theorem caratheodory_pair
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hc : IsConnected Ω)
    (hJ : IsJordanCurve (insert ∞ (((↑) : ℂ → OnePoint ℂ) '' frontier Ω))) :
    ∃ f g : ℂ → ℂ,
      ContinuousOn f Complex.closedUpperHalfPlane ∧ ContinuousOn g (closure Ω) ∧
      DifferentiableOn ℂ f UpperHalfPlane.upperHalfPlaneSet ∧ DifferentiableOn ℂ g Ω ∧
      BijOn f UpperHalfPlane.upperHalfPlaneSet Ω ∧
      BijOn f Complex.closedUpperHalfPlane (closure Ω) ∧ BijOn f realAxis (frontier Ω) ∧
      MapsTo g Ω UpperHalfPlane.upperHalfPlaneSet ∧ MapsTo g (frontier Ω) realAxis ∧
      LeftInvOn g f Complex.closedUpperHalfPlane ∧ RightInvOn g f (closure Ω) := by
  obtain ⟨f, hfC, hfD, hfB, hfcl, hfr, hinfty⟩ :=
    exists_continuousOn_bijOn_upperHalfPlaneSet_of_isJordanCurve_insert_infty hΩ hc hJ
  have hclosed : {z : ℂ | 0 ≤ z.im} = Complex.closedUpperHalfPlane := by
    ext z
    exact Complex.mem_closedUpperHalfPlane_iff.symm
  have hfC' : ContinuousOn f Complex.closedUpperHalfPlane := by
    simpa only [← hclosed] using hfC
  have hfcl' : BijOn f Complex.closedUpperHalfPlane (closure Ω) := by
    simpa only [← hclosed] using hfcl
  have hinfty' : Tendsto f (cobounded ℂ ⊓ 𝓟 Complex.closedUpperHalfPlane) (cobounded ℂ) := by
    simpa only [← hclosed] using hinfty
  let g := Function.invFunOn f Complex.closedUpperHalfPlane
  let S := Complex.closedUpperHalfPlane
  let fs : S → ℂ := fun z ↦ f z
  have hSc : IsClosed S := Complex.isClosed_closedUpperHalfPlane
  have hfsc : Continuous fs := continuousOn_iff_continuous_domRestrict.mp hfC'
  have hVal : Tendsto (Subtype.val : S → ℂ) (cocompact S)
      (cobounded ℂ ⊓ 𝓟 S) := by
    refine tendsto_inf.2 ⟨?_, tendsto_principal.2 (Eventually.of_forall fun z ↦ z.property)⟩
    rw [Metric.cobounded_eq_cocompact]
    exact hSc.isClosedEmbedding_subtypeVal.tendsto_cocompact
  have hfsP : IsProperMap fs := by
    refine isProperMap_iff_tendsto_cocompact.mpr ⟨hfsc, ?_⟩
    rw [← Metric.cobounded_eq_cocompact (α := ℂ)]
    exact hinfty'.comp hVal
  have hfsI : Function.Injective fs := fun u v h ↦
    Subtype.ext (hfcl'.injOn u.property v.property h)
  have hfsE : IsClosedEmbedding fs :=
    IsClosedEmbedding.of_continuous_injective_isClosedMap hfsc hfsI hfsP.isClosedMap
  have hgcl : MapsTo g (closure Ω) S := hfcl'.surjOn.mapsTo_invFunOn
  have hgl : LeftInvOn g f S := hfcl'.injOn.leftInvOn_invFunOn
  have hgr : RightInvOn g f (closure Ω) := hfcl'.surjOn.rightInvOn_invFunOn
  let gs : closure Ω → S := fun z ↦ ⟨g z, hgcl z.property⟩
  have hComp : fs ∘ gs = (Subtype.val : closure Ω → ℂ) := by
    funext z
    exact hgr z.property
  have hgsC : Continuous gs := hfsE.isEmbedding.continuous_iff.mpr (by
    rw [hComp]
    exact continuous_subtypeVal)
  have hgC : ContinuousOn g (closure Ω) :=
    continuousOn_iff_continuous_domRestrict.mpr (continuous_subtypeVal.comp hgsC)
  have hgU : MapsTo g Ω UpperHalfPlane.upperHalfPlaneSet := by
    intro w hw
    obtain ⟨z, hz, rfl⟩ := hfB.surjOn hw
    rwa [hgl (Complex.upperHalfPlaneSet_subset_closedUpperHalfPlane hz)]
  have hgR : MapsTo g (frontier Ω) realAxis := by
    intro w hw
    obtain ⟨z, hz, rfl⟩ := hfr.surjOn hw
    rwa [hgl (Complex.mem_closedUpperHalfPlane_iff.mpr (le_of_eq hz.symm))]
  have hInvEq : EqOn g (Function.invFunOn f UpperHalfPlane.upperHalfPlaneSet) Ω := by
    intro w hw
    obtain ⟨z, hz, rfl⟩ := hfB.surjOn hw
    exact (hgl (Complex.upperHalfPlaneSet_subset_closedUpperHalfPlane hz)).trans
      (hfB.injOn.leftInvOn_invFunOn hz).symm
  have hgD : DifferentiableOn ℂ g Ω := by
    have hh := hfD.invFunOn UpperHalfPlane.isOpen_upperHalfPlaneSet hfB.injOn
    rw [hfB.image_eq] at hh
    exact hh.congr hInvEq
  exact ⟨f, g, hfC', hgC, hfD, hgD, hfB, hfcl', hfr, hgU, hgR, hgl, hgr⟩


end PaperLib.EuclideanSpace.KovalevLine
