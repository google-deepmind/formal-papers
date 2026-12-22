module

public import PaperLib.Topology.Baire.BaireClassOne
public import Mathlib.Topology.Metrizable.CompletelyMetrizable

import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.ExtendFrom
import TauCeti.Topology.ContinuousOn.Extension

/-!
# Kuratowski's and Lavrentiev's $G_\delta$-Extension Theorems

This module establishes Kuratowski's continuous $G_\delta$-extension theorem and Lavrentiev's
homeomorphism $G_\delta$-extension theorem via the zero-oscillation continuity locus developed in
`PaperLib.Topology.Baire.BaireClassOne`:

1. **Kuratowski's $G_\delta$-extension theorem**: any continuous map from a subset `A ⊆ X` whose
   closure `closure A` is $G_\delta$ in `X` (automatic when `X` is pseudometrizable or perfectly
   normal) into a completely metrizable space `Y` extends via `extendFrom A f` to an intermediate
   $G_\delta$ subset `A ⊆ G ⊆ closure A`.
2. **Lavrentiev's homeomorphism $G_\delta$-extension theorem**: any homeomorphism `e : A ≃ₜ B`
   between arbitrary subsets `A ⊆ X` and `B ⊆ Y` of completely metrizable spaces extends to a
   homeomorphism `ehat : U ≃ₜ V` between $G_\delta$ subsets `A ⊆ U ⊆ closure A` and
   `B ⊆ V ⊆ closure B` (comeagre dense $G_\delta$ subsets when `A` and `B` are dense).
3. **Nontrivial witness on `ℝ`**: extending rational inversion `x ↦ x⁻¹` on `ℚ \ {0} ⊆ ℝ` to a
   homeomorphism `U ≃ₜ V` between comeagre dense $G_\delta$ subsets satisfying `(ℚ \ {0}) ⊂ U ⊂ ℝ`.

## Main declarations

- `ContinuousOn.exists_isGδ_extension`: Kuratowski's $G_\delta$-extension theorem (`ContinuousOn`
  form via `extendFrom`).
- `Continuous.exists_isGδ_subtype_extension`: Kuratowski's $G_\delta$-extension theorem (subtype
  `Continuous` form, handling `A = ∅` cleanly).
- `exists_isGδ_homeomorph_extension`: Lavrentiev's $G_\delta$-homeomorphism extension theorem.
- `exists_dense_isGδ_homeomorph_extension`: Lavrentiev's comeagre dense $G_\delta$ extension
  corollary for dense subsets.
- `exists_strict_isGδ_homeomorph_extension_inv_rat`: nontrivial witness on `ℝ` extending rational
  inversion on `ℚ \ {0}` strictly beyond `ℚ \ {0}` while strictly omitting the pole at `0`.

## References

* Rafał Filipów, Adam Kwela, *Spaces not distinguishing ideal pointwise and $\sigma$-uniform
  convergence*, arXiv:2308.09557 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Metric Set TopologicalSpace
open scoped Topology

section Lavrentiev

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- **Kuratowski's $G_\delta$-Extension Theorem (`ContinuousOn` form)**: let `X` be a topological
space, `Y` a completely metrizable space, `A ⊆ X` a subset whose closure `closure A` is $G_\delta$
(automatic when `[PerfectlyNormalSpace X]`, e.g. `[PseudoMetrizableSpace X]`), and `f : X → Y` a
map continuous on `A`. Then there exist a $G_\delta$ set `G` with `A ⊆ G ⊆ closure A` and a map
`F : X → Y` (explicitly `extendFrom A f`) continuous on `G` and agreeing with `f` on `A`. -/
theorem ContinuousOn.exists_isGδ_extension [IsCompletelyMetrizableSpace Y]
    {A : Set X} (hAcl : IsGδ (closure A)) {f : X → Y} (hf : ContinuousOn f A) :
    ∃ (G : Set X) (F : X → Y), IsGδ G ∧ A ⊆ G ∧ G ⊆ closure A ∧
      ContinuousOn F G ∧ Continuous (G.domRestrict F) ∧ ∀ x ∈ A, F x = f x := by
  let _ := upgradeIsCompletelyMetrizable Y
  let G : Set X := closure A ∩ {x : X | oscillationWithin f A x = 0}
  have hG : IsGδ G := hAcl.inter (isGδ_setOf_oscillationWithin_eq_zero f A)
  have hAG : A ⊆ G := fun x hx ↦ ⟨subset_closure hx, (hf x hx).oscillationWithin_eq_zero⟩
  have hGcl : G ⊆ closure A := inter_subset_left
  have hlim : ∀ x ∈ G, ∃ y : Y, Tendsto f (𝓝[A] x) (𝓝 y) := by
    rintro x ⟨hxcl, hxosc⟩
    have hne : (𝓝[A] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hxcl
    have hmap_ne : (map f (𝓝[A] x)).NeBot := Filter.map_neBot
    have hcauchy : Cauchy ((𝓝[A] x).map f) := by
      refine EMetric.cauchy_iff.2 ⟨hmap_ne.ne, fun ε hε ↦ ?_⟩
      have hosc_lt : oscillationWithin f A x < ε := hxosc.symm ▸ hε
      simp only [oscillationWithin, iInf_lt_iff] at hosc_lt
      obtain ⟨S, hS, hSε⟩ := hosc_lt
      exact ⟨S, hS, fun y hy z hz ↦ (edist_le_ediam_of_mem hy hz).trans_lt hSε⟩
    exact CompleteSpace.complete hcauchy
  have hFcont : ContinuousOn (extendFrom A f) G := continuousOn_extendFrom hGcl hlim
  exact ⟨G, extendFrom A f, hG, hAG, hGcl, hFcont,
    continuousOn_iff_continuous_domRestrict.1 hFcont, extendFrom_extends hf⟩

/-- **Kuratowski's $G_\delta$-Extension Theorem (subtype form)**: any continuous map `f : A → Y`
from a subset `A ⊆ X` with `IsGδ (closure A)` into a completely metrizable space `Y` (possibly
empty when `A = ∅`) extends to a continuous map `F : G → Y` on an intermediate $G_\delta$ subset
`A ⊆ G ⊆ closure A`. -/
theorem Continuous.exists_isGδ_subtype_extension [IsCompletelyMetrizableSpace Y]
    {A : Set X} (hAcl : IsGδ (closure A)) {f : A → Y} (hf : Continuous f) :
    ∃ (G : Set X) (hAG : A ⊆ G) (F : G → Y),
      IsGδ G ∧ G ⊆ closure A ∧ Continuous F ∧ ∀ a : A, F ⟨a.val, hAG a.property⟩ = f a := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨∅, Subset.rfl, IsEmpty.elim inferInstance, IsGδ.empty,
      by simp, continuous_of_discreteTopology, fun a ↦ a.property.elim⟩
  · have : Nonempty Y := ⟨f ⟨x₀, hx₀⟩⟩
    obtain ⟨f₀, hf₀c, hf₀eq⟩ := hf.exists_continuousOn_eq
    obtain ⟨G, F, hG, hAG, hGcl, _, hFrest, hFeq⟩ := hf₀c.exists_isGδ_extension hAcl
    exact ⟨G, hAG, G.domRestrict F, hG, hGcl, hFrest,
      fun a ↦ (hFeq a.val a.property).trans (hf₀eq a)⟩

private lemma isGδ_image_val_of_isGδ {Z : Type*} [TopologicalSpace Z] {G : Set Z}
    (hG : IsGδ G) {S : Set G} (hS : IsGδ S) : IsGδ (((↑) : G → Z) '' S) := by
  obtain ⟨W, hWo, hSW⟩ := hS.eq_iInter_nat
  choose U hUo hUW using fun n ↦ isOpen_induced_iff.1 (hWo n)
  have heq : ((↑) : G → Z) '' S = G ∩ ⋂ n, U n := by
    ext x
    simp only [hSW, mem_image, mem_iInter, Subtype.exists, mem_inter_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨z, hz, hw, rfl⟩
      exact ⟨hz, fun n ↦ mem_preimage.1 (hUW n ▸ hw n)⟩
    · rintro ⟨hx, hU⟩
      exact ⟨x, hx, fun n ↦ (hUW n).symm ▸ mem_preimage.2 (hU n), rfl⟩
  rw [heq]
  exact hG.inter (.iInter_of_isOpen hUo)

private lemma isGδ_involution_locus {Z W : Type*} [TopologicalSpace Z] [TopologicalSpace W]
    [T2Space Z] [PerfectlyNormalSpace Z] {G₁ : Set Z} {G₂ : Set W} {F : Z → W} {H : W → Z}
    (hG₁ : IsGδ G₁) (hG₂ : IsGδ G₂) (hFc : ContinuousOn F G₁) (hHc : ContinuousOn H G₂) :
    IsGδ {x ∈ G₁ | F x ∈ G₂ ∧ H (F x) = x} := by
  let S₁ : Set G₁ := (G₁.domRestrict F) ⁻¹' G₂
  have hS₁ : IsGδ S₁ := hG₂.preimage hFc.domRestrict
  let H₁ : Set Z := ((↑) : G₁ → Z) '' S₁
  have hH₁ : IsGδ H₁ := isGδ_image_val_of_isGδ hG₁ hS₁
  have hmap : MapsTo F H₁ G₂ := by
    rintro _ ⟨z, hz, rfl⟩
    exact hz
  have hHFc : ContinuousOn (H ∘ F) H₁ := hHc.comp (hFc.mono (image_val_subset ..)) hmap
  let S₂ : Set H₁ := {w : H₁ | (H ∘ F) w.val = w.val}
  have hS₂c : IsClosed S₂ := isClosed_eq hHFc.domRestrict continuous_subtypeVal
  obtain ⟨C, hCc, hCS₂⟩ := isClosed_induced_iff.1 hS₂c
  have heq : {x ∈ G₁ | F x ∈ G₂ ∧ H (F x) = x} = H₁ ∩ C := by
    ext x
    constructor
    · rintro ⟨hx₁, hx₂, hx₃⟩
      have hxH₁ : x ∈ H₁ := ⟨⟨x, hx₁⟩, hx₂, rfl⟩
      have hxS₂ : (⟨x, hxH₁⟩ : H₁) ∈ S₂ := hx₃
      exact ⟨hxH₁, mem_preimage.1 (hCS₂ ▸ hxS₂)⟩
    · rintro ⟨hxH₁, hxC⟩
      have hxS₂ : (⟨x, hxH₁⟩ : H₁) ∈ S₂ := hCS₂.symm ▸ mem_preimage.2 hxC
      rcases hxH₁ with ⟨⟨_, hx₁⟩, hx₂, rfl⟩
      exact ⟨hx₁, hx₂, hxS₂⟩
  rw [heq]
  exact hH₁.inter hCc.isGδ

/-- **Lavrentiev's $G_\delta$-Homeomorphism Extension Theorem**: any homeomorphism `e : A ≃ₜ B`
between arbitrary subsets `A ⊆ X` and `B ⊆ Y` of completely metrizable spaces `X` and `Y` extends
to a homeomorphism `ehat : U ≃ₜ V` between $G_\delta$ subsets `U ⊆ X` and `V ⊆ Y` satisfying
`A ⊆ U ⊆ closure A` and `B ⊆ V ⊆ closure B`. -/
theorem exists_isGδ_homeomorph_extension
    [IsCompletelyMetrizableSpace X] [IsCompletelyMetrizableSpace Y]
    {A : Set X} {B : Set Y} (e : A ≃ₜ B) :
    ∃ (U : Set X) (V : Set Y) (hAU : A ⊆ U) (hBV : B ⊆ V) (ehat : U ≃ₜ V),
      U ⊆ closure A ∧ V ⊆ closure B ∧ IsGδ U ∧ IsGδ V ∧
      (∀ a : A, (ehat ⟨a.val, hAU a.property⟩ : Y) = e a) ∧
      (∀ b : B, (ehat.symm ⟨b.val, hBV b.property⟩ : X) = e.symm b) := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
  · have hB : B = ∅ := by
      ext y
      simp only [mem_empty_iff_false, iff_false]
      intro hy
      exact (e.symm ⟨y, hy⟩).property
    subst hB
    let eEmpty : (∅ : Set X) ≃ₜ (∅ : Set Y) :=
      ⟨⟨fun a ↦ a.property.elim, fun b ↦ b.property.elim, fun a ↦ a.property.elim,
        fun b ↦ b.property.elim⟩,
        continuous_of_discreteTopology, continuous_of_discreteTopology⟩
    refine ⟨∅, ∅, Subset.rfl, Subset.rfl, eEmpty,
      by simp, by simp, IsGδ.empty, IsGδ.empty, fun a ↦ a.property.elim, fun b ↦ b.property.elim⟩
  · have : Nonempty X := ⟨a₀⟩
    have : Nonempty Y := ⟨(e ⟨a₀, ha₀⟩).val⟩
    obtain ⟨f₀, hf₀c, hf₀eq⟩ :=
      (continuous_subtypeVal.comp e.continuous).exists_continuousOn_eq
    obtain ⟨g₀, hg₀c, hg₀eq⟩ :=
      (continuous_subtypeVal.comp e.symm.continuous).exists_continuousOn_eq
    obtain ⟨G₁, F, hG₁, hAG₁, hG₁cl, hFc, _, hFeq⟩ :=
      hf₀c.exists_isGδ_extension isClosed_closure.isGδ
    obtain ⟨G₂, H, hG₂, hBG₂, hG₂cl, hHc, _, hHeq⟩ :=
      hg₀c.exists_isGδ_extension isClosed_closure.isGδ
    let U : Set X := {x ∈ G₁ | F x ∈ G₂ ∧ H (F x) = x}
    let V : Set Y := {y ∈ G₂ | H y ∈ G₁ ∧ F (H y) = y}
    have hAU : A ⊆ U := by
      intro x hx
      have hFx : F x = (e ⟨x, hx⟩ : Y) := (hFeq x hx).trans (hf₀eq ⟨x, hx⟩)
      refine ⟨hAG₁ hx, hFx ▸ hBG₂ (e ⟨x, hx⟩).property, ?_⟩
      rw [hFx, hHeq _ (e ⟨x, hx⟩).property, hg₀eq (e ⟨x, hx⟩)]
      simp
    have hBV : B ⊆ V := by
      intro y hy
      have hHy : H y = (e.symm ⟨y, hy⟩ : X) := (hHeq y hy).trans (hg₀eq ⟨y, hy⟩)
      refine ⟨hBG₂ hy, hHy ▸ hAG₁ (e.symm ⟨y, hy⟩).property, ?_⟩
      rw [hHy, hFeq _ (e.symm ⟨y, hy⟩).property, hf₀eq (e.symm ⟨y, hy⟩)]
      simp
    have hFU : MapsTo F U V := fun x ⟨hxG₁, hFxG₂, hHFx⟩ ↦
      ⟨hFxG₂, hHFx.symm ▸ hxG₁, congrArg F hHFx⟩
    have hHV : MapsTo H V U := fun y ⟨hyG₂, hHyG₁, hFHy⟩ ↦
      ⟨hHyG₁, hFHy.symm ▸ hyG₂, congrArg H hFHy⟩
    have hUG₁ : U ⊆ G₁ := fun _ hx ↦ hx.1
    have hVG₂ : V ⊆ G₂ := fun _ hy ↦ hy.1
    let ehat : U ≃ₜ V :=
      { toFun := hFU.restrict F U V
        invFun := hHV.restrict H V U
        left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext hx.2.2
        right_inv := fun ⟨y, hy⟩ ↦ Subtype.ext hy.2.2
        continuous_toFun := (hFc.mono hUG₁).mapsToRestrict hFU
        continuous_invFun := (hHc.mono hVG₂).mapsToRestrict hHV }
    refine ⟨U, V, hAU, hBV, ehat,
      hUG₁.trans hG₁cl, hVG₂.trans hG₂cl,
      isGδ_involution_locus hG₁ hG₂ hFc hHc,
      isGδ_involution_locus hG₂ hG₁ hHc hFc,
      fun a ↦ (hFeq a.val a.property).trans (hf₀eq a),
      fun b ↦ (hHeq b.val b.property).trans (hg₀eq b)⟩

/-- **Lavrentiev's Theorem for dense subsets**: any homeomorphism `e : A ≃ₜ B` between dense
subsets `A ⊆ X` and `B ⊆ Y` of completely metrizable spaces extends to a homeomorphism
`ehat : U ≃ₜ V` between dense $G_\delta$ (hence residual/comeagre) subsets `U ⊆ X` and `V ⊆ Y`. -/
theorem exists_dense_isGδ_homeomorph_extension
    [IsCompletelyMetrizableSpace X] [IsCompletelyMetrizableSpace Y]
    {A : Set X} {B : Set Y} (hAd : Dense A) (hBd : Dense B) (e : A ≃ₜ B) :
    ∃ (U : Set X) (V : Set Y) (hAU : A ⊆ U) (hBV : B ⊆ V) (ehat : U ≃ₜ V),
      Dense U ∧ Dense V ∧ IsGδ U ∧ IsGδ V ∧ U ∈ residual X ∧ V ∈ residual Y ∧
      (∀ a : A, (ehat ⟨a.val, hAU a.property⟩ : Y) = e a) ∧
      (∀ b : B, (ehat.symm ⟨b.val, hBV b.property⟩ : X) = e.symm b) := by
  obtain ⟨U, V, hAU, hBV, ehat, _, _, hUG, hVG, hAeq, hBeq⟩ :=
    exists_isGδ_homeomorph_extension e
  have hUd : Dense U := hAd.mono hAU
  have hVd : Dense V := hBd.mono hBV
  exact ⟨U, V, hAU, hBV, ehat, hUd, hVd, hUG, hVG,
    residual_of_dense_Gδ hUG hUd, residual_of_dense_Gδ hVG hVd, hAeq, hBeq⟩

end Lavrentiev

/-! ### Domain-authentic witness on `ℝ` -/

section Witness

/-- Nontrivial witness for Lavrentiev's theorem on `ℝ`: the inversion homeomorphism `x ↦ x⁻¹` on
the proper dense non-closed subset `A = range ((↑) : ℚ → ℝ) \ {0}` extends via
`exists_isGδ_homeomorph_extension` to a homeomorphism `U ≃ₜ V` between comeagre dense $G_\delta$
subsets of `ℝ` satisfying both `A ⊂ U` and `U ⊂ univ` (as `0 ∉ U`). -/
theorem exists_strict_isGδ_homeomorph_extension_inv_rat :
    ∃ (U V : Set ℝ) (hAU : range ((↑) : ℚ → ℝ) \ {0} ⊆ U)
      (_ : range ((↑) : ℚ → ℝ) \ {0} ⊆ V) (ehat : U ≃ₜ V),
      range ((↑) : ℚ → ℝ) \ {0} ⊂ U ∧ U ⊂ univ ∧
      Dense U ∧ Dense V ∧ IsGδ U ∧ IsGδ V ∧ U ∈ residual ℝ ∧ V ∈ residual ℝ ∧
      ∀ a : ↑(range ((↑) : ℚ → ℝ) \ {(0 : ℝ)}), (ehat ⟨a.val, hAU a.property⟩ : ℝ) = a.val⁻¹ := by
  let A : Set ℝ := range ((↑) : ℚ → ℝ) \ {0}
  have hinv : ∀ x ∈ A, x⁻¹ ∈ A := by
    rintro _ ⟨⟨q, rfl⟩, hx0⟩
    exact ⟨⟨q⁻¹, Rat.cast_inv q⟩, inv_ne_zero hx0⟩
  let e : A ≃ₜ A :=
    { toFun := fun a ↦ ⟨a.val⁻¹, hinv a.val a.property⟩
      invFun := fun a ↦ ⟨a.val⁻¹, hinv a.val a.property⟩
      left_inv := fun a ↦ Subtype.ext (inv_inv a.val)
      right_inv := fun a ↦ Subtype.ext (inv_inv a.val)
      continuous_toFun := Continuous.subtype_mk (continuous_subtypeVal.inv₀ fun a ↦ a.property.2) _
      continuous_invFun :=
        Continuous.subtype_mk (continuous_subtypeVal.inv₀ fun a ↦ a.property.2) _ }
  have hAd : Dense A := by
    rw [Metric.dense_iff]
    intro x ε hε
    obtain ⟨q₁, hq₁a, hq₁b⟩ := exists_rat_btwn (by linarith : x < x + ε / 2)
    obtain ⟨q₂, hq₂a, hq₂b⟩ := exists_rat_btwn (by linarith : x + ε / 2 < x + ε)
    by_cases hq₁0 : (q₁ : ℝ) = 0
    · refine ⟨q₂, ?_, ⟨mem_range_self q₂, ?_⟩⟩
      · rw [mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
        linarith
      · rw [mem_singleton_iff]
        linarith
    · refine ⟨q₁, ?_, ⟨mem_range_self q₁, hq₁0⟩⟩
      rw [mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
      linarith
  obtain ⟨U, V, hAU, hBV, ehat, _, _, hUG, hVG, hAeq, _⟩ :=
    exists_isGδ_homeomorph_extension e
  have hUd : Dense U := hAd.mono hAU
  have hVd : Dense V := hAd.mono hBV
  have hUres : U ∈ residual ℝ := residual_of_dense_Gδ hUG hUd
  have hVres : V ∈ residual ℝ := residual_of_dense_Gδ hVG hVd
  have hAU_ssub : A ⊂ U := by
    refine ssubset_iff_subset_ne.2 ⟨hAU, fun h_eq ↦ ?_⟩
    have hqc_res : (range ((↑) : ℚ → ℝ))ᶜ ∈ residual ℝ := by
      have heq : (range ((↑) : ℚ → ℝ))ᶜ = ⋂ q : ℚ, {(q : ℝ)}ᶜ := by
        ext x
        simp [eq_comm]
      rw [heq]
      exact countable_iInter_mem.2 fun q ↦
        residual_of_dense_open isClosed_singleton.isOpen_compl (dense_compl_singleton (q : ℝ))
    have hinter : ((range ((↑) : ℚ → ℝ))ᶜ ∩ U).Nonempty :=
      (dense_of_mem_residual (inter_mem hqc_res hUres)).nonempty
    obtain ⟨z, hzq, hzU⟩ := hinter
    exact hzq ((h_eq ▸ hzU).1)
  have hU_univ : U ⊂ univ := by
    refine ssubset_iff_subset_ne.2 ⟨subset_univ U, fun h_eq ↦ ?_⟩
    have h0U : (0 : ℝ) ∈ U := h_eq ▸ mem_univ 0
    have hmem_n (n : ℕ) : ((n : ℝ) + 1)⁻¹ ∈ A :=
      ⟨⟨((n : ℚ) + 1)⁻¹, by push_cast; rfl⟩,
        mem_singleton_iff.not.2 (by positivity : (0 : ℝ) < ((n : ℝ) + 1)⁻¹).ne'⟩
    let u : ℕ → U := fun n ↦ ⟨((n : ℝ) + 1)⁻¹, hAU (hmem_n n)⟩
    have hu_lim : Tendsto u atTop (𝓝 ⟨0, h0U⟩) := by
      rw [tendsto_subtype_rng]
      exact tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    have he_lim : Tendsto (fun n ↦ (ehat (u n) : ℝ)) atTop (𝓝 (ehat ⟨0, h0U⟩ : ℝ)) :=
      ((continuous_subtypeVal.comp ehat.continuous).tendsto ⟨0, h0U⟩).comp hu_lim
    have he_eq (n : ℕ) : (ehat (u n) : ℝ) = (n : ℝ) + 1 := by
      have h1 := hAeq ⟨((n : ℝ) + 1)⁻¹, hmem_n n⟩
      simpa [u, e, inv_inv] using h1
    simp only [he_eq] at he_lim
    exact not_tendsto_nhds_of_tendsto_atTop
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop) _ he_lim
  exact ⟨U, V, hAU, hBV, ehat, hAU_ssub, hU_univ, hUd, hVd, hUG, hVG, hUres, hVres,
    fun a ↦ hAeq a⟩

end Witness

end
