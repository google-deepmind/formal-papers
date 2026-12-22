module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import TauCeti.Geometry.Manifold.Sard.Basic

import PaperLib.Geometry.Manifold.Transversality.MeasureSard
import TauCeti.Geometry.Manifold.MFDeriv.Opens

/-!
# Parametric Sard Transversality on Finite-Dimensional Real Spaces

This module specializes the manifold-general parameterized Sard theorems of
`PaperLib.Geometry.Manifold.Transversality.MeasureSard` to smooth families `φ : E → F → G`
defined on an open product `V ×ˢ U` of finite-dimensional real normed spaces: if `0 : G` is a
regular value of the joint map `Function.uncurry φ` on `V ×ˢ U`, then the set of parameters
`a ∈ V` for which `0` fails to be a regular value of the slice `φ a` on `U` is a null set in the
sense of Sard (`TauCeti.IsNullSet`) and has zero Lebesgue/Haar measure in `V`, so regular
parameters are dense and almost everywhere present in `V`.

## Main declarations

- `ContMDiff.isNullSet_not_isRegularValue_param`: the set of parameters `a ∈ V` for which `0` is
  not a regular value of `φ a` on `U` is a null set (`TauCeti.IsNullSet`).
- `ContMDiff.dense_isRegularValue_param`: parameters `a ∈ V` for which `0` is a regular value of
  `φ a` on `U` are dense in `V`.
- `MeasureTheory.ae_isRegularValue_param`: for `volume`-almost every `a ∈ V`, `0` is a regular
  value of `φ a` on `U`.
-/

public section

open Filter Function Module Set Topology
open scoped ContDiff Manifold Topology

namespace ContMDiff

section ParametricSard

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] in
private lemma contMDiff_prodSwap_opens
    {V : Set E} (hV : IsOpen V) {U : Set F} (hU : IsOpen U) {φ : E → F → G}
    (hφ : ContDiffOn ℝ ⊤ (Function.uncurry φ) (V ×ˢ U)) :
    ContMDiff (𝓘(ℝ, F).prod 𝓘(ℝ, E)) 𝓘(ℝ, G) ∞
      (fun p : (⟨U ×ˢ V, hU.prod hV⟩ : TopologicalSpace.Opens (F × E)) ↦ φ p.val.2 p.val.1) := by
  have hcd : ContDiffOn ℝ ⊤ (fun p : F × E ↦ φ p.2 p.1) (U ×ˢ V) :=
    hφ.comp (ContinuousLinearEquiv.prodComm ℝ F E).contDiff.contDiffOn
      fun _ hp ↦ ⟨hp.2, hp.1⟩
  intro p
  have h1 : ContMDiffAt (𝓘(ℝ, F).prod 𝓘(ℝ, E)) 𝓘(ℝ, G) ⊤
      (fun q : F × E ↦ φ q.2 q.1) p.val := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hcd.contMDiffOn.contMDiffAt ((hU.prod hV).mem_nhds p.property)
  exact (h1.of_le le_top).comp p (contMDiff_subtypeVal p)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] in
private lemma isRegularValue_prodSwap_opens
    {V : Set E} (hV : IsOpen V) {U : Set F} (hU : IsOpen U) {φ : E → F → G}
    (hφ : ContDiffOn ℝ ⊤ (Function.uncurry φ) (V ×ˢ U))
    (hreg : ∀ a ∈ V, ∀ u ∈ U, φ a u = 0 →
      Function.Surjective (fderiv ℝ (Function.uncurry φ) (a, u))) :
    TauCeti.IsRegularValue (𝓘(ℝ, F).prod 𝓘(ℝ, E)) 𝓘(ℝ, G)
      (fun p : (⟨U ×ˢ V, hU.prod hV⟩ : TopologicalSpace.Opens (F × E)) ↦ φ p.val.2 p.val.1) 0 := by
  rw [TauCeti.isRegularValue_iff]
  intro p hp
  rw [TauCeti.isRegularPoint_iff]
  intro g
  obtain ⟨⟨δa, δu⟩, hδ⟩ := hreg p.val.2 p.property.2 p.val.1 p.property.1 hp g
  refine ⟨(δu, δa), ?_⟩
  have hswap : HasFDerivAt (fun q : F × E ↦ φ q.2 q.1)
      ((fderiv ℝ (Function.uncurry φ) (p.val.2, p.val.1)).comp
        (ContinuousLinearEquiv.prodComm ℝ F E : F × E →L[ℝ] E × F)) p.val := by
    have hdiff : DifferentiableAt ℝ (Function.uncurry φ) (p.val.2, p.val.1) :=
      (hφ.differentiableOn WithTop.top_ne_zero).differentiableAt
        ((hV.prod hU).mem_nhds ⟨p.property.2, p.property.1⟩)
    exact hdiff.hasFDerivAt.comp p.val
      (ContinuousLinearEquiv.prodComm ℝ F E : F × E →L[ℝ] E × F).hasFDerivAt
  have hswap_mf : HasMFDerivAt (𝓘(ℝ, F).prod 𝓘(ℝ, E)) 𝓘(ℝ, G)
      (fun q : F × E ↦ φ q.2 q.1) p.val
      ((fderiv ℝ (Function.uncurry φ) (p.val.2, p.val.1)).comp
        (ContinuousLinearEquiv.prodComm ℝ F E : F × E →L[ℝ] E × F)) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hswap.hasMFDerivAt
  have hmf : mfderiv (𝓘(ℝ, F).prod 𝓘(ℝ, E)) 𝓘(ℝ, G)
      (fun q : F × E ↦ φ q.2 q.1) p.val (δu, δa) = g := by
    rw [hswap_mf.mfderiv]
    exact hδ
  exact (TauCeti.Manifold.mfderiv_comp_subtype_val_apply
    (I := 𝓘(ℝ, G)) (J := 𝓘(ℝ, F).prod 𝓘(ℝ, E))
    (f := fun q : F × E ↦ φ q.2 q.1) (δu, δa)).trans hmf

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] in
private lemma isRegularValue_slice_iff
    {U : Set F} (hU : IsOpen U) {φ : E → F → G} (a : E) :
    TauCeti.IsRegularValue 𝓘(ℝ, F) 𝓘(ℝ, G)
        (fun x : (⟨U, hU⟩ : TopologicalSpace.Opens F) ↦ φ a x.val) 0 ↔
      ∀ u ∈ U, φ a u = 0 → Function.Surjective (fderiv ℝ (φ a) u) := by
  rw [TauCeti.isRegularValue_iff]
  constructor
  · intro h u hu hφau g
    obtain ⟨v, hv⟩ := (TauCeti.isRegularPoint_iff.1 (h ⟨u, hu⟩ hφau)) g
    refine ⟨v, ?_⟩
    have heq := TauCeti.Manifold.mfderiv_comp_subtype_val_apply
      (I := 𝓘(ℝ, G)) (J := 𝓘(ℝ, F)) (f := φ a) (x := ⟨u, hu⟩) v
    rw [mfderiv_eq_fderiv] at heq
    exact heq.symm.trans hv
  · intro h x hx
    rw [TauCeti.isRegularPoint_iff]
    intro g
    obtain ⟨v, hv⟩ := h x.val x.property hx g
    refine ⟨v, ?_⟩
    have heq := TauCeti.Manifold.mfderiv_comp_subtype_val_apply
      (I := 𝓘(ℝ, G)) (J := 𝓘(ℝ, F)) (f := φ a) (x := x) v
    rw [mfderiv_eq_fderiv] at heq
    exact heq.trans hv

/-- **Parametric Sard transversality (null critical parameter set).** Let `φ : E → F → G` be a
smooth family on an open product `V ×ˢ U` of finite-dimensional real normed spaces. If `0 : G` is a
regular value of the joint map `Function.uncurry φ` on `V ×ˢ U`, then the set of parameters `a ∈ V`
for which `0` is not a regular value of the slice `φ a` on `U` is a null set in `E`. -/
theorem isNullSet_not_isRegularValue_param
    [MeasurableSpace E] [BorelSpace E]
    {V : Set E} (hV : IsOpen V) {U : Set F} (hU : IsOpen U) {φ : E → F → G}
    (hφ : ContDiffOn ℝ ⊤ (Function.uncurry φ) (V ×ˢ U))
    (hreg : ∀ a ∈ V, ∀ u ∈ U, φ a u = 0 →
      Function.Surjective (fderiv ℝ (Function.uncurry φ) (a, u))) :
    TauCeti.IsNullSet 𝓘(ℝ, E)
      {a ∈ V | ¬ ∀ u ∈ U, φ a u = 0 → Function.Surjective (fderiv ℝ (φ a) u)} := by
  have : ProperSpace F := FiniteDimensional.proper ℝ F
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have hnull := Manifold.isNullSet_not_isRegularValue_prod
    (U_X := ⟨U, hU⟩) (W := ⟨V, hV⟩)
    (contMDiff_prodSwap_opens hV hU hφ)
    (isRegularValue_prodSwap_opens hV hU hφ hreg)
  refine hnull.mono fun a ⟨haV, hnot⟩ ↦ ⟨haV, ?_⟩
  simpa only [mem_ofPred_eq, isRegularValue_slice_iff hU] using hnot

/-- **Parametric Sard transversality (density of regular parameters).** Under the hypotheses of
`ContMDiff.isNullSet_not_isRegularValue_param`, the parameters `a ∈ V` for which `0` is a regular
value of `φ a` on `U` are dense in `V`. -/
theorem dense_isRegularValue_param
    {V : Set E} (hV : IsOpen V) {U : Set F} (hU : IsOpen U) {φ : E → F → G}
    (hφ : ContDiffOn ℝ ⊤ (Function.uncurry φ) (V ×ˢ U))
    (hreg : ∀ a ∈ V, ∀ u ∈ U, φ a u = 0 →
      Function.Surjective (fderiv ℝ (Function.uncurry φ) (a, u))) :
    V ⊆ closure {a ∈ V | ∀ u ∈ U, φ a u = 0 → Function.Surjective (fderiv ℝ (φ a) u)} := by
  let := borel E
  have : BorelSpace E := ⟨rfl⟩
  have : ProperSpace F := FiniteDimensional.proper ℝ F
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have hd := Manifold.dense_setOf_isRegularValue_prod
    (U_X := ⟨U, hU⟩) (W := ⟨V, hV⟩)
    (contMDiff_prodSwap_opens hV hU hφ)
    (isRegularValue_prodSwap_opens hV hU hφ hreg)
  intro a haV
  rw [mem_closure_iff]
  intro s hs has
  have hsW : IsOpen ((Subtype.val : (⟨V, hV⟩ : TopologicalSpace.Opens E) → E) ⁻¹' s) :=
    hs.preimage continuous_subtypeVal
  obtain ⟨b, hbs, hbreg⟩ := hd.inter_open_nonempty _ hsW ⟨⟨a, haV⟩, has⟩
  refine ⟨b.val, hbs, b.property, ?_⟩
  exact (isRegularValue_slice_iff hU b.val).1 hbreg

end ParametricSard

end ContMDiff

namespace MeasureTheory

/-- **Parametric Sard transversality (almost everywhere regular parameters).** For a smooth family
`φ : E → F → G` on an open product `V ×ˢ U` of finite-dimensional real normed spaces, if `0 : G`
is a regular value of `Function.uncurry φ` on `V ×ˢ U`, then for `volume`-almost every `a ∈ V`,
`0` is a regular value of the slice `φ a` on `U`. -/
theorem ae_isRegularValue_param
    {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    {V : Set E} (hV : IsOpen V) {U : Set F} (hU : IsOpen U) {φ : E → F → G}
    (hφ : ContDiffOn ℝ ⊤ (Function.uncurry φ) (V ×ˢ U))
    (hreg : ∀ a ∈ V, ∀ u ∈ U, φ a u = 0 →
      Function.Surjective (fderiv ℝ (Function.uncurry φ) (a, u))) :
    ∀ᵐ a ∂volume.restrict V,
      ∀ u ∈ U, φ a u = 0 → Function.Surjective (fderiv ℝ (φ a) u) := by
  have : ProperSpace F := FiniteDimensional.proper ℝ F
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have hae := Manifold.ae_isRegularValue_prod
    (U_X := ⟨U, hU⟩) (W := ⟨V, hV⟩)
    (ContMDiff.contMDiff_prodSwap_opens hV hU hφ)
    (ContMDiff.isRegularValue_prodSwap_opens hV hU hφ hreg)
  filter_upwards [ae_restrict_mem hV.measurableSet, hae] with a haV hreg_a
  exact (ContMDiff.isRegularValue_slice_iff hU a).1 (hreg_a haV)

end MeasureTheory
