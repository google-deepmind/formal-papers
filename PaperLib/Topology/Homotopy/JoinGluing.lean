module

public import PaperLib.AlgebraicTopology.Homotopy.PointedHomotopySet
public import PaperLib.AlgebraicTopology.Homotopy.PointedRetract
public import PaperLib.AlgebraicTopology.Sphere.UnreducedSuspension
public import PaperLib.Topology.CWComplex.Connectedness
public import PaperLib.Topology.CWComplex.SubcomplexLattice
public import PaperLib.Topology.Homotopy.CofiberGluing
public import TauCeti.Topology.CWComplex.Classical.Subcomplex
public import TauCeti.Topology.Homotopy.Extension.CWComplex
public import TauCeti.Topology.Homotopy.Extension.Cube
public import TauCeti.Topology.Homotopy.Extension.Pushout

import TauCeti.AlgebraicTopology.FundamentalGroup.Basic
import TauCeti.AlgebraicTopology.UniversalCover.Circle.NotSimplyConnected
import TauCeti.Topology.Constructions.FiniteGluing
import TauCeti.Topology.Homotopy.Extension.HomotopyEquivRel
import TauCeti.Topology.Homotopy.MappingCylinder

/-!
# Two-Point Gluing, CW Subcomplex Pushouts, and Homotopy Extension Upgrades

This module develops cofibration, pointed-upgrade, and homotopy-gluing machinery identifying
CW subcomplex unions along null-homotopic subcomplexes with two-point gluings and three-fold
wedge sums involving unreduced suspensions.

## Main declarations

- **HEP API and pointed upgrades**:
  `TauCeti.HasHomotopyExtensionProperty.exists_extension_univ`, `.of_isClopen_subset`,
  `.sum`, `.pointedHomotopyEquivOfUnpointed`, `.pointedHomotopyEquivOfHomotopyEquiv`.
- **CW subcomplex and suspension HEP**:
  `Topology.CWComplex.Subcomplex.hasHomotopyExtensionProperty_ofLE`,
  `TauCeti.UnreducedSuspension.hasHomotopyExtensionProperty_poles`,
  `.hasHomotopyExtensionProperty_north`, `.hasHomotopyExtensionProperty_south`,
  `.homeomorphUnitIntervalPUnit`, `.contractibleSpace_of_contractible`, `.homeomorphCircleBool`.
- **Two-point gluing and CW subcomplex gluing**:
  `Topology.Homotopy.TwoPointGluing` (`inl`, `inr`, `susp`, `desc`, `hom_ext`, `instT2Space`,
  `isPushout`, `homeomorphHomotopyPushout`, `wedgeFamily`, `wedgeFinThree`,
  `homotopyEquivWedgeSum`), `Topology.CWComplex.isPushout_subcomplex_sup`,
  `.homotopyEquivTwoPointGluingOfNullhomotopic`, `.homotopyEquivWedgeSumOfNullhomotopic`,
  `.homotopyEquivWedgeSumOfNullhomotopicOfConnected`,
  `.exists_homotopyEquiv_wedgeSum_of_nullhomotopic_of_connected`.
- **Non-vacuity witnesses**: `TauCeti.UnreducedSuspension.not_simplyConnectedSpace_bool`,
  `Topology.CWComplex.twoPointGluing_bool_not_simplyConnectedSpace`,
  `Topology.CWComplex.wedgeCircles_fin_two_subcomplex_gluing_witness`.

## References

* Kengo Okura, *On the Homotopy Type of the Polyhedral Join over the Independence Complex of a
  Forest*, arXiv:2303.11984 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open CategoryTheory Metric Set Topology Topology.RelCWComplex unitInterval
open scoped ContinuousMap

universe u v w u' v' w'

/-! ### 1. Homotopy Extension Property API and Pointed Homotopy Equivalences -/

namespace TauCeti.HasHomotopyExtensionProperty

section ExtensionAPI

/-- Cross-universe extension of homotopies for any subset with the homotopy extension property,
factored through the mapping cylinder of `Subtype.val : A → X` in the universe of `X`. -/
theorem exists_extension_univ {X : Type u} [TopologicalSpace X] {A : Set X}
    (hA : HasHomotopyExtensionProperty A) {Y : Type v} [TopologicalSpace Y]
    (f : C(X, Y)) (H : C(I × A, Y)) (hH : ∀ a : A, H (0, a) = f a) :
    ∃ G : C(I × X, Y), (∀ x, G (0, x) = f x) ∧ ∀ (t : I) (a : A), G (t, a) = H (t, a) := by
  let inclA : C(A, X) := ContinuousMap.subtypeVal A
  let f₀ : C(X, MappingCylinder inclA) := MappingCylinder.mkBase inclA
  let H₀ : C(I × A, MappingCylinder inclA) :=
    (MappingCylinder.mkCyl inclA).comp ⟨fun p ↦ (σ p.1, p.2), by fun_prop⟩
  have hH₀ : ∀ a : A, H₀ (0, a) = f₀ a := fun a ↦ by
    change MappingCylinder.mkCyl inclA (σ 0, a) = MappingCylinder.mkBase inclA (inclA a)
    rw [symm_zero, MappingCylinder.mkCyl_one]
  obtain ⟨R, hR₀, hRA⟩ := hA.exists_extension f₀ H₀ hH₀
  let φ : C(MappingCylinder inclA, Y) :=
    MappingCylinder.lift (H.comp ⟨fun p ↦ (σ p.1, p.2), by fun_prop⟩) f fun a ↦ by
      simpa [inclA] using hH a
  refine ⟨φ.comp R, fun x ↦ ?_, fun t a ↦ ?_⟩
  · change φ (R (0, x)) = f x; rw [hR₀ x]; exact MappingCylinder.lift_mkBase _ x
  · change φ (R (t, a)) = H (t, a); rw [hRA t a]
    change φ (MappingCylinder.mkCyl inclA (σ t, a)) = H (t, a)
    rw [MappingCylinder.lift_mkCyl]; simp

/-- A clopen subset of a subset with the homotopy extension property also has the homotopy
extension property in the ambient space. -/
theorem of_isClopen_subset {X : Type u} [TopologicalSpace X] {A B : Set X}
    (hA : HasHomotopyExtensionProperty A) (hsub : B ⊆ A)
    (hcl : IsClopen (Subtype.val ⁻¹' B : Set A)) :
    HasHomotopyExtensionProperty B := by
  have hrange : Set.range (Subtype.val : A → X) = A := Subtype.range_coe
  have himg : (Subtype.val : A → X) '' (Subtype.val ⁻¹' B) = B := by
    rw [Subtype.image_preimage_coe, inter_eq_right.2 hsub]
  simpa only [himg] using
    hcl.hasHomotopyExtensionProperty.image_of_isEmbedding IsEmbedding.subtypeVal (hrange.symm ▸ hA)

/-- The disjoint union `Sum.inl '' A ∪ Sum.inr '' B` in `X ⊕ Y` has the homotopy extension
property whenever `A ⊆ X` and `B ⊆ Y` do. -/
theorem sum {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (hA : HasHomotopyExtensionProperty A)
    (hB : HasHomotopyExtensionProperty B) :
    HasHomotopyExtensionProperty (Sum.inl '' A ∪ Sum.inr '' B : Set (X ⊕ Y)) := by
  rw [hasHomotopyExtensionProperty_iff]
  intro Z _ f H hH
  let iA : C(A, (Sum.inl '' A ∪ Sum.inr '' B : Set (X ⊕ Y))) :=
    ⟨fun a ↦ ⟨Sum.inl a.val, Or.inl ⟨a.val, a.property, rfl⟩⟩,
      (continuous_inl.comp continuous_subtypeVal).subtype_mk _⟩
  let iB : C(B, (Sum.inl '' A ∪ Sum.inr '' B : Set (X ⊕ Y))) :=
    ⟨fun b ↦ ⟨Sum.inr b.val, Or.inr ⟨b.val, b.property, rfl⟩⟩,
      (continuous_inr.comp continuous_subtypeVal).subtype_mk _⟩
  obtain ⟨GX, hGX₀, hGXA⟩ := hA.exists_extension_univ (f.comp ⟨Sum.inl, continuous_inl⟩)
    (H.comp ⟨fun p ↦ (p.1, iA p.2), by fun_prop⟩) fun a ↦ hH (iA a)
  obtain ⟨GY, hGY₀, hGYB⟩ := hB.exists_extension_univ (f.comp ⟨Sum.inr, continuous_inr⟩)
    (H.comp ⟨fun p ↦ (p.1, iB p.2), by fun_prop⟩) fun b ↦ hH (iB b)
  let GSum : C((I × X) ⊕ (I × Y), Z) := ⟨Sum.elim GX GY, GX.continuous.sumElim GY.continuous⟩
  let ps : C(I × (X ⊕ Y), (I × X) ⊕ (I × Y)) :=
    ⟨Homeomorph.prodSumDistrib (X := I) (Y := X) (Z := Y), Homeomorph.prodSumDistrib.continuous⟩
  have hpsL (t : I) (x : X) : ps (t, .inl x) = .inl (t, x) := rfl
  have hpsR (t : I) (y : Y) : ps (t, .inr y) = .inr (t, y) := rfl
  refine ⟨GSum.comp ps, fun xy ↦ ?_, fun t c ↦ ?_⟩
  · rcases xy with x | y
    · simpa [GSum, hpsL] using hGX₀ x
    · simpa [GSum, hpsR] using hGY₀ y
  · rcases c with ⟨x | y, hc⟩
    · have hxA : x ∈ A := by
        rcases hc with ⟨a, ha, hae⟩ | ⟨_, _, hbe⟩
        · exact (Sum.inl.inj hae) ▸ ha
        · cases hbe
      simpa [GSum, hpsL, iA] using hGXA t ⟨x, hxA⟩
    · have hyB : y ∈ B := by
        rcases hc with ⟨_, _, hae⟩ | ⟨b, hb, hbe⟩
        · cases hae
        · exact (Sum.inr.inj hbe) ▸ hb
      simpa [GSum, hpsR, iB] using hGYB t ⟨y, hyB⟩

end ExtensionAPI

section PointedEquiv

private theorem homotopicRel_leftInverse_of_homotopic_id_univ
    {X : Type u} [TopologicalSpace X] {x₀ : X}
    (hx : HasHomotopyExtensionProperty ({x₀} : Set X)) {φ : C(X, X)}
    (hφ : φ x₀ = x₀) (hφ' : φ.Homotopic (ContinuousMap.id X)) :
    ∃ ψ : C(X, X), ψ x₀ = x₀ ∧ ψ.Homotopic (ContinuousMap.id X) ∧
      (ψ.comp φ).HomotopicRel (ContinuousMap.id X) {x₀} := by
  obtain ⟨ψ, hψfix, hψid, hψφ⟩ := hx.exists_leftInverse_homotopicRel_of_homotopic_id
    (fun x hxmem ↦ by rw [mem_singleton_iff.1 hxmem, hφ]) hφ'
  exact ⟨ψ, hψfix x₀ rfl, hψid, hψφ⟩

/-- Hatcher Proposition 0.19: a based map `f : C(X, Y)` (`f x₀ = y₀`) that is an unpointed
homotopy equivalence (witnessed by `g₀ : C(Y, X)`) upgrades to a bundled `PointedHomotopyEquiv`
whose forward map is `f` whenever `{x₀}` and `{y₀}` have the homotopy extension property. -/
def pointedHomotopyEquivOfUnpointed
    {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {x₀ : X} {y₀ : Y}
    (hx : HasHomotopyExtensionProperty ({x₀} : Set X))
    (hy : HasHomotopyExtensionProperty ({y₀} : Set Y))
    (f : C(X, Y)) (hf : f x₀ = y₀) (g₀ : C(Y, X))
    (hgf : (g₀.comp f).Homotopic (ContinuousMap.id X))
    (hfg : (f.comp g₀).Homotopic (ContinuousMap.id Y)) :
    TauCeti.PointedHomotopyEquiv X x₀ Y y₀ := by
  let Hgf : (g₀.comp f).Homotopy (ContinuousMap.id X) := hgf.some
  let Hpt : C(I × ({y₀} : Set Y), X) :=
    ⟨fun p ↦ Hgf (p.1, x₀), Hgf.continuous.comp (continuous_fst.prodMk continuous_const)⟩
  have hHpt : ∀ a : ({y₀} : Set Y), Hpt (0, a) = g₀ a := fun a ↦ by
    rw [mem_singleton_iff.1 a.property]
    change Hgf (0, x₀) = g₀ y₀
    rw [Hgf.apply_zero, ContinuousMap.comp_apply, hf]
  have hdeform := hy.exists_extension_univ g₀ Hpt hHpt
  let G := hdeform.choose
  have hG := hdeform.choose_spec
  let g₁ : C(Y, X) := ⟨fun y ↦ G (1, y), G.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hg₁y₀ : g₁ y₀ = x₀ := (hG.2 1 ⟨y₀, rfl⟩).trans (Hgf.apply_one x₀)
  have hg₀g₁ : g₀.Homotopic g₁ :=
    ⟨{ toContinuousMap := G, map_zero_left := hG.1, map_one_left := fun _ ↦ rfl }⟩
  have hψex := homotopicRel_leftInverse_of_homotopic_id_univ hx
    (show (g₁.comp f) x₀ = x₀ by simp [hf, hg₁y₀]) ((hg₀g₁.symm.comp (.refl f)).trans hgf)
  let ψ := hψex.choose
  have hψ := hψex.choose_spec
  let g : C(Y, X) := ψ.comp g₁
  have hgy₀ : g y₀ = x₀ := by change ψ (g₁ y₀) = x₀; rw [hg₁y₀]; exact hψ.1
  have hleft : (g.comp f).HomotopicRel (ContinuousMap.id X) {x₀} := by
    simpa [g, ContinuousMap.comp_assoc] using hψ.2.2
  have hfg' : (f.comp g).Homotopic (ContinuousMap.id Y) :=
    ((ContinuousMap.Homotopic.refl f).comp ((hψ.2.1.comp (.refl g₁)).trans hg₀g₁.symm)).trans hfg
  have hφex := homotopicRel_leftInverse_of_homotopic_id_univ hy
    (show (f.comp g) y₀ = y₀ by simp [hgy₀, hf]) hfg'
  let f' : C(X, Y) := hφex.choose.comp f
  have hff' : f.HomotopicRel f' {x₀} := by
    have h1 : (f'.comp (g.comp f)).HomotopicRel f {x₀} := by
      have hp := (hφex.choose_spec.2.2.precomp f).mono fun x hxmem ↦ by
        rw [mem_preimage, mem_singleton_iff.1 hxmem, hf, mem_singleton_iff]
      simpa [f', ContinuousMap.comp_assoc] using hp
    exact h1.symm.trans (hleft.comp_continuousMap f')
  have hright : (f.comp g).HomotopicRel (ContinuousMap.id Y) {y₀} :=
    ((hff'.precomp g).mono fun y hymem ↦ by
      rw [mem_preimage, mem_singleton_iff.1 hymem, hgy₀, mem_singleton_iff]).trans
      (by simpa [f', ContinuousMap.comp_assoc] using hφex.choose_spec.2.2)
  exact ⟨f, hf, g, hgy₀, hleft, hright⟩

@[simp]
theorem pointedHomotopyEquivOfUnpointed_toFun
    {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {x₀ : X} {y₀ : Y}
    (hx : HasHomotopyExtensionProperty ({x₀} : Set X))
    (hy : HasHomotopyExtensionProperty ({y₀} : Set Y))
    (f : C(X, Y)) (hf : f x₀ = y₀) (g₀ : C(Y, X))
    (hgf : (g₀.comp f).Homotopic (ContinuousMap.id X))
    (hfg : (f.comp g₀).Homotopic (ContinuousMap.id Y)) :
    (pointedHomotopyEquivOfUnpointed hx hy f hf g₀ hgf hfg).toFun = f := by rfl

/-- Variant of `pointedHomotopyEquivOfUnpointed` starting from an unpointed homotopy equivalence
`e : X ≃ₕ Y` and a path `p : Path (e x₀) y₀`, first deforming `e.toFun` at `x₀` along `p`. -/
def pointedHomotopyEquivOfHomotopyEquiv
    {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {x₀ : X} {y₀ : Y}
    (hx : HasHomotopyExtensionProperty ({x₀} : Set X))
    (hy : HasHomotopyExtensionProperty ({y₀} : Set Y))
    (e : X ≃ₕ Y) (p : Path (e x₀) y₀) :
    TauCeti.PointedHomotopyEquiv X x₀ Y y₀ := by
  let Hpt : C(I × ({x₀} : Set X), Y) := ⟨fun q ↦ p q.1, p.continuous.comp continuous_fst⟩
  have hdeform := hx.exists_extension_univ e.toFun Hpt fun a ↦ by
    rw [mem_singleton_iff.1 a.property]; exact p.source
  let G := hdeform.choose
  let f : C(X, Y) := ⟨fun x ↦ G (1, x), G.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hef : e.toFun.Homotopic f :=
    ⟨{ toContinuousMap := G, map_zero_left := hdeform.choose_spec.1, map_one_left := fun _ ↦ rfl }⟩
  exact pointedHomotopyEquivOfUnpointed hx hy f ((hdeform.choose_spec.2 1 ⟨x₀, rfl⟩).trans p.target)
    e.invFun (((ContinuousMap.Homotopic.refl e.invFun).comp hef.symm).trans e.left_inv)
    ((hef.symm.comp (ContinuousMap.Homotopic.refl e.invFun)).trans e.right_inv)

end PointedEquiv

end TauCeti.HasHomotopyExtensionProperty

namespace Topology.CWComplex

section CWHEP

variable {X : Type u} [TopologicalSpace X] [T2Space X] {C : Set X} [CWComplex C]

/-- For nested subcomplexes `E ≤ F` of a Hausdorff CW complex `C`, the inclusion `E ⊆ F` has the
homotopy extension property. -/
theorem Subcomplex.hasHomotopyExtensionProperty_ofLE {E F : Subcomplex C} (h : E ≤ F) :
    TauCeti.HasHomotopyExtensionProperty (Subtype.val ⁻¹' (E : Set X) : Set F) := by
  let E' : Subcomplex (F : Set X) := RelCWComplex.Subcomplex.ofLE h
  have hsub := E'.hasHomotopyExtensionProperty
  have hset : (Subtype.val ⁻¹' (E' : Set X) : Set F) = (Subtype.val ⁻¹' (E : Set X) : Set F) := by
    ext y
    simp [E', RelCWComplex.Subcomplex.coe_ofLE]
  exact hset ▸ hsub

end CWHEP

end Topology.CWComplex

namespace TauCeti.UnreducedSuspension

section PolesHEP

private noncomputable def polesRetractionFun {X : Type u} [TopologicalSpace X]
    (r₀ : C(I × I, I × I))
    (hr₀_0 : ∀ s, r₀ (s, 0) = (s, 0)) (hr₀_1 : ∀ s, r₀ (s, 1) = (s, 1)) :
    I × UnreducedSuspension X → I × UnreducedSuspension X :=
  fun ⟨s, z⟩ ↦ Quotient.liftOn z
    (Sum.elim (fun b : Bool ↦ (s, if b then north else south))
      (fun p : I × X ↦ ((r₀ (s, p.1)).1, mk ((r₀ (s, p.1)).2, p.2))))
    (fun a b hab ↦ by
      change TauCeti.unreducedSuspensionSetoid X a b at hab
      rw [TauCeti.unreducedSuspensionSetoid_rel_iff, TauCeti.unreducedSuspensionRel_def] at hab
      rcases hab with rfl | hrel
      · rfl
      · rcases a with ((_ | _) | ⟨t₁, x₁⟩) <;> rcases b with ((_ | _) | ⟨t₂, x₂⟩) <;> dsimp at hrel
        · simp [hrel, hr₀_1, mk_one]
        · simp [hrel, hr₀_0, mk_zero]
        · simp [hrel, hr₀_1, mk_one]
        · simp [hrel, hr₀_0, mk_zero]
        · rcases hrel with ⟨ht₁, ht₂⟩ | ⟨ht₁, ht₂⟩ <;>
            simp [ht₁, ht₂, hr₀_0, hr₀_1, mk_zero, mk_one])

private lemma polesRetractionFun_north {X : Type u} [TopologicalSpace X]
    (r₀ : C(I × I, I × I)) (h₀ : ∀ s, r₀ (s, 0) = (s, 0)) (h₁ : ∀ s, r₀ (s, 1) = (s, 1))
    (s : I) : polesRetractionFun (X := X) r₀ h₀ h₁ (s, north) = (s, north) := by
  (conv_lhs => rw [north_def]); rfl

private lemma polesRetractionFun_south {X : Type u} [TopologicalSpace X]
    (r₀ : C(I × I, I × I)) (h₀ : ∀ s, r₀ (s, 0) = (s, 0)) (h₁ : ∀ s, r₀ (s, 1) = (s, 1))
    (s : I) : polesRetractionFun (X := X) r₀ h₀ h₁ (s, south) = (s, south) := by
  (conv_lhs => rw [south_def]); rfl

private lemma polesRetractionFun_mk {X : Type u} [TopologicalSpace X]
    (r₀ : C(I × I, I × I)) (h₀ : ∀ s, r₀ (s, 0) = (s, 0)) (h₁ : ∀ s, r₀ (s, 1) = (s, 1))
    (s t : I) (x : X) :
    polesRetractionFun (X := X) r₀ h₀ h₁ (s, mk (t, x)) =
      ((r₀ (s, t)).1, mk ((r₀ (s, t)).2, x)) := by
  (conv_lhs => rw [mk_def]); rfl

private lemma continuous_polesRetractionFun {X : Type u} [TopologicalSpace X]
    (r₀ : C(I × I, I × I)) (h₀ : ∀ s, r₀ (s, 0) = (s, 0)) (h₁ : ∀ s, r₀ (s, 1) = (s, 1)) :
    Continuous (polesRetractionFun (X := X) r₀ h₀ h₁) := by
  refine (@isQuotientMap_quot_mk _ _ (unreducedSuspensionSetoid X)).continuous_lift_prod_right ?_
  rw [← (Homeomorph.prodSumDistrib (X := I) (Y := Bool) (Z := I × X)).symm.comp_continuous_iff',
    continuous_sum_dom]
  refine ⟨?_, ?_⟩
  · change Continuous fun p : I × Bool ↦
      (p.1, if p.2 then (north : UnreducedSuspension X) else south)
    exact continuous_fst.prodMk
      ((continuous_of_discreteTopology (f := fun b : Bool ↦
        if b then (north : UnreducedSuspension X) else south)).comp
        (continuous_snd : Continuous (Prod.snd : I × Bool → Bool)))
  · change Continuous fun p : I × (I × X) ↦
      ((r₀ (p.1, p.2.1)).1, mk ((r₀ (p.1, p.2.1)).2, p.2.2))
    have hr : Continuous fun p : I × (I × X) ↦ r₀ (p.1, p.2.1) :=
      r₀.continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
    exact (continuous_fst.comp hr).prodMk
      (mk.continuous.comp ((continuous_snd.comp hr).prodMk (continuous_snd.comp continuous_snd)))

/-- The poles `{north, south}` of the unreduced suspension `TauCeti.UnreducedSuspension X` have
the homotopy extension property, obtained by pushing down the cylinder retraction for
`{0, 1} ⊆ I`. -/
theorem hasHomotopyExtensionProperty_poles (X : Type*) [TopologicalSpace X] :
    TauCeti.HasHomotopyExtensionProperty ({north, south} : Set (UnreducedSuspension X)) := by
  obtain ⟨r₀, hr₀_mem, hr₀_fix⟩ := TauCeti.hasHomotopyExtensionProperty_zero_one.exists_retraction
  have hr₀_0 (s : I) : r₀ (s, 0) = (s, 0) :=
    hr₀_fix (s, 0) (TauCeti.mem_cylinderExtensionDomain_of_mem (A := ({0, 1} : Set I)) (Or.inl rfl))
  have hr₀_1 (s : I) : r₀ (s, 1) = (s, 1) :=
    hr₀_fix (s, 1) (TauCeti.mem_cylinderExtensionDomain_of_mem (A := ({0, 1} : Set I)) (Or.inr rfl))
  have hclosed : IsClosed ({north, south} : Set (UnreducedSuspension X)) := by
    have heq : ({north, south} : Set (UnreducedSuspension X)) = height X ⁻¹' ({0, 1} : Set I) := by
      ext z; simp [mem_insert_iff, mem_singleton_iff, height_eq_zero_iff, height_eq_one_iff]
    exact heq ▸ ({0, 1} : Set I).toFinite.isClosed.preimage (height X).continuous
  let r : C(I × UnreducedSuspension X, I × UnreducedSuspension X) :=
    ⟨polesRetractionFun r₀ hr₀_0 hr₀_1, continuous_polesRetractionFun r₀ hr₀_0 hr₀_1⟩
  refine TauCeti.hasHomotopyExtensionProperty_of_retraction hclosed (r := r) (fun ⟨s, z⟩ ↦ ?_)
    (fun ⟨s, z⟩ hz ↦ ?_)
  · induction z using UnreducedSuspension.inductionOn with
    | north =>
      simp only [r, ContinuousMap.coe_mk, polesRetractionFun_north]
      exact TauCeti.mem_cylinderExtensionDomain_of_mem
        (A := ({north, south} : Set (UnreducedSuspension X))) (Or.inl rfl)
    | south =>
      simp only [r, ContinuousMap.coe_mk, polesRetractionFun_south]
      exact TauCeti.mem_cylinderExtensionDomain_of_mem
        (A := ({north, south} : Set (UnreducedSuspension X))) (Or.inr rfl)
    | mk p =>
      rcases p with ⟨t, x⟩
      simp only [r, ContinuousMap.coe_mk, polesRetractionFun_mk,
        TauCeti.mem_cylinderExtensionDomain_iff, mem_insert_iff, mem_singleton_iff]
      have hm := hr₀_mem (s, t)
      rw [TauCeti.mem_cylinderExtensionDomain_iff, mem_insert_iff, mem_singleton_iff] at hm
      rcases hm with h0 | h0 | h1
      · exact Or.inl h0
      · exact Or.inr (Or.inl (by rw [h0, mk_zero]))
      · exact Or.inr (Or.inr (by rw [h1, mk_one]))
  · rw [TauCeti.mem_cylinderExtensionDomain_iff] at hz
    rcases hz with rfl | (rfl | rfl)
    · induction z using UnreducedSuspension.inductionOn with
      | north => simp [r, polesRetractionFun_north]
      | south => simp [r, polesRetractionFun_south]
      | mk p =>
        rcases p with ⟨t, x⟩
        have h0t : r₀ (0, t) = (0, t) :=
          hr₀_fix (0, t) (TauCeti.zero_mem_cylinderExtensionDomain t)
        simp [r, polesRetractionFun_mk, h0t]
    · simp [r, polesRetractionFun_north]
    · simp [r, polesRetractionFun_south]

/-- The north pole `{north}` has the homotopy extension property in `UnreducedSuspension X`. -/
theorem hasHomotopyExtensionProperty_north (X : Type*) [TopologicalSpace X] :
    TauCeti.HasHomotopyExtensionProperty ({north} : Set (UnreducedSuspension X)) := by
  refine (hasHomotopyExtensionProperty_poles X).of_isClopen_subset (by simp) ?_
  have heq : (Subtype.val ⁻¹' ({north} : Set (UnreducedSuspension X)) :
      Set ({north, south} : Set (UnreducedSuspension X))) =
      (fun a : ({north, south} : Set (UnreducedSuspension X)) ↦
        ((height X a.val : I) : ℝ)) ⁻¹' Iio (1 / 2 : ℝ) := by
    ext ⟨z, hz⟩; rcases hz with rfl | rfl <;> norm_num
  have hpre : (Subtype.val ⁻¹' ({north} : Set (UnreducedSuspension X)) :
      Set ({north, south} : Set (UnreducedSuspension X))) =
      ((height X).comp (ContinuousMap.subtypeVal _)) ⁻¹' {(0 : I)} := by
    ext ⟨z, hz⟩; simp [height_eq_zero_iff]
  exact ⟨hpre ▸ isClosed_singleton.preimage ((height X).continuous.comp continuous_subtypeVal),
    heq ▸ isOpen_Iio.preimage
      (continuous_subtypeVal.comp ((height X).continuous.comp continuous_subtypeVal))⟩

/-- The south pole `{south}` has the homotopy extension property in `UnreducedSuspension X`. -/
theorem hasHomotopyExtensionProperty_south (X : Type*) [TopologicalSpace X] :
    TauCeti.HasHomotopyExtensionProperty ({south} : Set (UnreducedSuspension X)) := by
  convert (hasHomotopyExtensionProperty_north X).image (flip X) using 1
  rw [image_singleton, flip_north]

/-- The unreduced suspension of `PUnit` is homeomorphic to `unitInterval` via `height`. -/
def homeomorphUnitIntervalPUnit : UnreducedSuspension PUnit.{u + 1} ≃ₜ I where
  toFun := height PUnit.{u + 1}
  invFun t := mk (t, PUnit.unit)
  left_inv z := by induction z using UnreducedSuspension.inductionOn <;> simp
  right_inv t := height_mk (t, PUnit.unit)
  continuous_toFun := (height PUnit.{u + 1}).continuous
  continuous_invFun := mk.continuous.comp (continuous_id.prodMk continuous_const)

private lemma contractibleSpace_unitInterval : ContractibleSpace I := by
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨0, ⟨{
    toFun := fun p ↦ ⟨(σ p.1 : ℝ) * (p.2 : ℝ), mul_nonneg (σ p.1).property.1 p.2.property.1,
      (mul_le_of_le_one_left p.2.property.1 (σ p.1).property.2).trans p.2.property.2⟩
    continuous_toFun := ((continuous_subtypeVal.comp (continuous_symm.comp continuous_fst)).mul
      (continuous_subtypeVal.comp continuous_snd)).subtype_mk _
    map_zero_left := fun x ↦ Subtype.ext (by simp)
    map_one_left := fun x ↦ Subtype.ext (by simp) }⟩⟩

/-- The unreduced suspension of any contractible space is contractible. -/
theorem contractibleSpace_of_contractible {X : Type u} [TopologicalSpace X] [ContractibleSpace X] :
    ContractibleSpace (UnreducedSuspension X) := by
  let _ := contractibleSpace_unitInterval
  obtain ⟨e⟩ := ContractibleSpace.hequiv_unit X
  exact (e.unreducedSuspensionCongr.trans
    homeomorphUnitIntervalPUnit.{0}.toHomotopyEquiv).contractibleSpace

private lemma circle_coeHom_exp (t : ℝ) :
    Circle.coeHom (Circle.exp t) = Complex.exp (t * Complex.I) := rfl

private lemma circle_re_sq_add_im_sq (z : Circle) :
    (Circle.coeHom z).re ^ 2 + (Circle.coeHom z).im ^ 2 = 1 := by
  have h : Complex.normSq (Circle.coeHom z) = 1 := Circle.normSq_coe z
  simpa [Complex.normSq_apply, sq] using h

/-- The unreduced suspension of `Bool` is homeomorphic to `Circle`. -/
def homeomorphCircleBool : UnreducedSuspension Bool ≃ₜ Circle := by
  let f₀ : Bool → I → Circle := fun b t ↦
    if b then Circle.exp (Real.pi * t) else Circle.exp (-Real.pi * t)
  have hf₀_cont : Continuous fun p : Bool × I ↦ f₀ p.1 p.2 := by
    rw [continuous_prod_of_discrete_left]
    rintro (_ | _) <;> dsimp only [f₀] <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop
  let f : C(I × Bool, Circle) := ⟨fun p ↦ f₀ p.2 p.1, hf₀_cont.comp continuous_swap⟩
  have hexp_pi : Circle.exp Real.pi = -1 := by
    apply Circle.ext; rw [Circle.coe_exp, Complex.exp_pi_mul_I, Circle.coe_neg, Circle.coe_one]
  let toC : C(UnreducedSuspension Bool, Circle) := desc 1 (-1) f
    (fun b ↦ by cases b <;> simp [f, f₀]) (fun b ↦ by cases b <;> simp [f, f₀, hexp_pi])
  let θ : C(Circle, I) := ⟨fun z ↦ ⟨Real.arccos (Circle.coeHom z).re / Real.pi,
    div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le,
    (div_le_one Real.pi_pos).2 (Real.arccos_le_pi _)⟩,
    ((Real.continuous_arccos.comp
      (Complex.continuous_re.comp continuous_subtypeVal)).div_const _).subtype_mk _⟩
  have hθ1 : θ 1 = 0 := Subtype.ext (by
    change Real.arccos (Circle.coeHom 1).re / Real.pi = 0; simp)
  have hθneg1 : θ (-1) = 1 := Subtype.ext (by
    change Real.arccos (Circle.coeHom (-1)).re / Real.pi = 1
    have hneg : (Circle.coeHom (-1)).re = -1 := rfl
    rw [hneg, Real.arccos_neg_one, div_self Real.pi_ne_zero])
  let g : Circle → UnreducedSuspension Bool := fun z ↦
    if 0 ≤ (Circle.coeHom z).im then mk (θ z, true) else mk (θ z, false)
  have hg_cont : Continuous g := by
    have h1 : ContinuousOn g {z : Circle | 0 ≤ (Circle.coeHom z).im} :=
      (mk.continuous.comp (θ.continuous.prodMk (continuous_const (y := true)))).continuousOn.congr
        fun z hz ↦ by simp [g, show 0 ≤ (Circle.coeHom z).im from hz]
    have h2 : ContinuousOn g {z : Circle | (Circle.coeHom z).im ≤ 0} := by
      refine (mk.continuous.comp
        (θ.continuous.prodMk (continuous_const (y := false)))).continuousOn.congr fun z hz ↦ ?_
      change g z = mk (θ z, false)
      by_cases him : 0 ≤ (Circle.coeHom z).im
      · have h0 : (Circle.coeHom z).im = 0 := le_antisymm hz him
        have hnorm := circle_re_sq_add_im_sq z
        rw [h0, zero_pow two_ne_zero, add_zero, sq_eq_one_iff] at hnorm
        rcases hnorm with hre1 | hre1
        · have hθ : θ z = 0 := Subtype.ext (by
            change Real.arccos (Circle.coeHom z).re / Real.pi = 0; simp [hre1])
          simp [g, him, hθ]
        · have hθ : θ z = 1 := Subtype.ext (by
            change Real.arccos (Circle.coeHom z).re / Real.pi = 1; simp [hre1, Real.pi_ne_zero])
          simp [g, him, hθ]
      · simp [g, him]
    have hcov : {z : Circle | 0 ≤ (Circle.coeHom z).im} ∪
        {z : Circle | (Circle.coeHom z).im ≤ 0} = univ := by
      ext z; simp [le_total]
    rw [← continuousOn_univ, ← hcov]
    exact h1.union_of_isClosed h2
      (isClosed_le continuous_const (Complex.continuous_im.comp continuous_subtypeVal))
      (isClosed_le (Complex.continuous_im.comp continuous_subtypeVal) continuous_const)
  refine ⟨⟨toC, g, fun z ↦ ?_, fun z ↦ ?_⟩, toC.continuous, hg_cont⟩
  · induction z using UnreducedSuspension.inductionOn with
    | north => simp [toC, g, hθ1]
    | south => simp [toC, g, hθneg1]
    | mk p =>
      rcases p with ⟨t, b⟩
      have harccos : Real.arccos (Real.cos (Real.pi * t)) = Real.pi * t :=
        Real.arccos_cos (mul_nonneg Real.pi_pos.le t.property.1)
          (mul_le_of_le_one_right Real.pi_pos.le t.property.2)
      have hθ_exp (s : ℝ) (hs : s = 1 ∨ s = -1) : θ (Circle.exp (s * (Real.pi * t))) = t := by
        ext
        change Real.arccos (Circle.coeHom (Circle.exp (s * (Real.pi * t)))).re / Real.pi = t
        rw [circle_coeHom_exp, Complex.exp_ofReal_mul_I_re]
        rcases hs with rfl | rfl <;> simp [harccos, Real.pi_ne_zero]
      cases b
      · dsimp only [toC]; rw [desc_mk]
        change g (Circle.exp (-Real.pi * t)) = mk (t, false)
        rcases eq_or_lt_of_le t.property.1 with ht0 | ht0
        · simp [show t = 0 from Subtype.ext ht0.symm, g, hθ1]
        · rcases eq_or_lt_of_le t.property.2 with ht1 | ht1
          · simp [show t = 1 from Subtype.ext ht1, g, hexp_pi, hθneg1]
          · have hsin : 0 < Real.sin (Real.pi * t) :=
              Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht0)
                (mul_lt_of_lt_one_right Real.pi_pos ht1)
            have him : (Circle.coeHom (Circle.exp (-Real.pi * t))).im =
                -Real.sin (Real.pi * t) := by
              rw [circle_coeHom_exp, Complex.exp_ofReal_mul_I_im,
                show (-Real.pi * (t : ℝ) : ℝ) = -(Real.pi * t) by ring, Real.sin_neg]
            have hnot : ¬ 0 ≤ (Circle.coeHom (Circle.exp (-Real.pi * t))).im := by linarith
            simp only [g, hnot, ↓reduceIte]
            congr 2; rw [show (-Real.pi * (t : ℝ) : ℝ) = -1 * (Real.pi * t) by ring]
            exact hθ_exp (-1) (Or.inr rfl)
      · dsimp only [toC]; rw [desc_mk]
        change g (Circle.exp (Real.pi * t)) = mk (t, true)
        have hsin : 0 ≤ Real.sin (Real.pi * t) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le t.property.1)
            (mul_le_of_le_one_right Real.pi_pos.le t.property.2)
        have him : (Circle.coeHom (Circle.exp (Real.pi * t))).im = Real.sin (Real.pi * t) := by
          rw [circle_coeHom_exp, Complex.exp_ofReal_mul_I_im]
        simp only [g, him ▸ hsin, ↓reduceIte]
        congr 2; rw [show (Real.pi * (t : ℝ) : ℝ) = 1 * (Real.pi * t) by ring]
        exact hθ_exp 1 (Or.inl rfl)
  · have hnorm := circle_re_sq_add_im_sq z
    have hcos : Real.cos (Real.arccos (Circle.coeHom z).re) = (Circle.coeHom z).re :=
      Real.cos_arccos (by nlinarith [sq_nonneg (Circle.coeHom z).im])
        (by nlinarith [sq_nonneg (Circle.coeHom z).im])
    have hsin_sq : √(1 - (Circle.coeHom z).re ^ 2) = |(Circle.coeHom z).im| := by
      rw [show 1 - (Circle.coeHom z).re ^ 2 = (Circle.coeHom z).im ^ 2 by linarith,
        Real.sqrt_sq_eq_abs]
    have htheta : Real.pi * (θ z : ℝ) = Real.arccos (Circle.coeHom z).re := by
      change Real.pi * (Real.arccos (Circle.coeHom z).re / Real.pi) =
        Real.arccos (Circle.coeHom z).re
      field_simp [Real.pi_ne_zero]
    by_cases him : 0 ≤ (Circle.coeHom z).im <;>
      simp only [g, him, ↓reduceIte, toC, desc_mk] <;> apply Circle.coe_injective
    · refine show Circle.coeHom (f (θ z, true)) = Circle.coeHom z from ?_
      rw [show Circle.coeHom (f (θ z, true)) =
        Circle.coeHom (Circle.exp (Real.pi * (θ z : ℝ))) from rfl, htheta, circle_coeHom_exp]
      exact Complex.ext (by rw [Complex.exp_ofReal_mul_I_re, hcos])
        (by rw [Complex.exp_ofReal_mul_I_im, Real.sin_arccos, hsin_sq, abs_of_nonneg him])
    · refine show Circle.coeHom (f (θ z, false)) = Circle.coeHom z from ?_
      rw [show Circle.coeHom (f (θ z, false)) =
        Circle.coeHom (Circle.exp (-Real.pi * (θ z : ℝ))) from rfl,
        show -Real.pi * (θ z : ℝ) = -Real.arccos (Circle.coeHom z).re by linarith,
        circle_coeHom_exp]
      exact Complex.ext (by rw [Complex.exp_ofReal_mul_I_re, Real.cos_neg, hcos])
        (by rw [Complex.exp_ofReal_mul_I_im, Real.sin_neg, Real.sin_arccos, hsin_sq,
          abs_of_neg (not_le.mp him), neg_neg])

/-- Non-vacuity witness: `UnreducedSuspension Bool` is nontrivial and not simply connected. -/
theorem not_simplyConnectedSpace_bool :
    Nontrivial (UnreducedSuspension Bool) ∧ ¬ SimplyConnectedSpace (UnreducedSuspension Bool) :=
  ⟨inferInstance, fun h ↦ Circle.not_simplyConnectedSpace
    (homeomorphCircleBool.toHomotopyEquiv.simplyConnectedSpace_iff.1 h)⟩

end PolesHEP

end TauCeti.UnreducedSuspension

/-! ### 2. Two-Point Gluing and Null-Homotopic CW Subcomplex Gluing -/

namespace Topology.Homotopy

section TwoPointGluingDef

private def twoPointGluingNormalize {X : Type u} {Y : Type v} {A : Type w}
    (u₀ : X) (v₀ : Y) :
    X ⊕ Y ⊕ TauCeti.UnreducedSuspension A → X ⊕ Y ⊕ TauCeti.UnreducedSuspension A
  | .inl x => .inl x
  | .inr (.inl y) => .inr (.inl y)
  | .inr (.inr z) => by
    classical
    exact if z = TauCeti.UnreducedSuspension.north then .inl u₀
      else if z = TauCeti.UnreducedSuspension.south then .inr (.inl v₀)
      else .inr (.inr z)

/-- Equivalence relation defining the two-point gluing $X \cup_{u_0} \Sigma A \cup_{v_0} Y$. -/
def twoPointGluingSetoid {X : Type u} {Y : Type v} (u₀ : X) (v₀ : Y) (A : Type w) :
    Setoid (X ⊕ Y ⊕ TauCeti.UnreducedSuspension A) :=
  Setoid.ker (twoPointGluingNormalize (A := A) u₀ v₀)

/-- The **two-point gluing** $X \cup_{u_0} \Sigma A \cup_{v_0} Y$, obtained by attaching the
unreduced suspension $\Sigma A$ to $X$ at $u_0$ (via the north pole) and to $Y$ at $v_0$
(via the south pole). -/
@[expose]
def TwoPointGluing {X : Type u} {Y : Type v} (u₀ : X) (v₀ : Y) (A : Type w) :
    Type (max u v w) :=
  Quotient (twoPointGluingSetoid u₀ v₀ A)

namespace TwoPointGluing

section ExplicitA

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- Quotient topology on `TwoPointGluing u₀ v₀ A`. -/
instance instTopologicalSpace (u₀ : X) (v₀ : Y) (A : Type w) [TopologicalSpace A] :
    TopologicalSpace (TwoPointGluing u₀ v₀ A) :=
  inferInstanceAs (TopologicalSpace (Quotient (twoPointGluingSetoid u₀ v₀ A)))

/-- Canonical inclusion of the left piece `X` into `TwoPointGluing u₀ v₀ A`. -/
def inl (u₀ : X) (v₀ : Y) (A : Type w) [TopologicalSpace A] :
    C(X, TwoPointGluing u₀ v₀ A) :=
  ⟨fun x ↦ Quotient.mk (twoPointGluingSetoid u₀ v₀ A) (.inl x),
    continuous_quot_mk.comp continuous_inl⟩

/-- Canonical inclusion of the right piece `Y` into `TwoPointGluing u₀ v₀ A`. -/
def inr (u₀ : X) (v₀ : Y) (A : Type w) [TopologicalSpace A] :
    C(Y, TwoPointGluing u₀ v₀ A) :=
  ⟨fun y ↦ Quotient.mk (twoPointGluingSetoid u₀ v₀ A) (.inr (.inl y)),
    continuous_quot_mk.comp (continuous_inr.comp continuous_inl)⟩

/-- Canonical inclusion of the unreduced suspension `TauCeti.UnreducedSuspension A` into
`TwoPointGluing u₀ v₀ A`. -/
def susp (u₀ : X) (v₀ : Y) (A : Type w) [TopologicalSpace A] :
    C(TauCeti.UnreducedSuspension A, TwoPointGluing u₀ v₀ A) :=
  ⟨fun z ↦ Quotient.mk (twoPointGluingSetoid u₀ v₀ A) (.inr (.inr z)),
    continuous_quot_mk.comp (continuous_inr.comp continuous_inr)⟩

/-- The north pole of `UnreducedSuspension A` is identified with `inl u₀`. -/
@[simp, grind =]
theorem susp_north (u₀ : X) (v₀ : Y) (A : Type w) [TopologicalSpace A] :
    susp u₀ v₀ A TauCeti.UnreducedSuspension.north = inl u₀ v₀ A u₀ :=
  Quotient.sound (by
    classical
    change twoPointGluingNormalize u₀ v₀ _ = _; simp [twoPointGluingNormalize])

/-- The south pole of `UnreducedSuspension A` is identified with `inr v₀`. -/
@[simp, grind =]
theorem susp_south (u₀ : X) (v₀ : Y) (A : Type w) [TopologicalSpace A] :
    susp u₀ v₀ A TauCeti.UnreducedSuspension.south = inr u₀ v₀ A v₀ :=
  Quotient.sound (by
    classical
    change twoPointGluingNormalize u₀ v₀ _ = _
    simp [twoPointGluingNormalize, TauCeti.UnreducedSuspension.south_ne_north])

end ExplicitA

section Basic

variable {X : Type u} {Y : Type v} {A : Type w}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace A]

/-- Injectivity of `TwoPointGluing.inl`. -/
@[simp, grind =]
theorem inl_inj {u₀ : X} {v₀ : Y} {x₁ x₂ : X} :
    inl u₀ v₀ A x₁ = inl u₀ v₀ A x₂ ↔ x₁ = x₂ := by
  change Quotient.mk (twoPointGluingSetoid u₀ v₀ A) (.inl x₁) =
    Quotient.mk (twoPointGluingSetoid u₀ v₀ A) (.inl x₂) ↔ x₁ = x₂
  rw [Quotient.eq]
  change twoPointGluingNormalize u₀ v₀ (.inl x₁) = twoPointGluingNormalize u₀ v₀ (.inl x₂) ↔ _
  simp [twoPointGluingNormalize]

/-- Injectivity of `TwoPointGluing.inr`. -/
@[simp, grind =]
theorem inr_inj {u₀ : X} {v₀ : Y} {y₁ y₂ : Y} :
    inr u₀ v₀ A y₁ = inr u₀ v₀ A y₂ ↔ y₁ = y₂ := by
  change Quotient.mk (twoPointGluingSetoid u₀ v₀ A) (.inr (.inl y₁)) =
    Quotient.mk (twoPointGluingSetoid u₀ v₀ A) (.inr (.inl y₂)) ↔ y₁ = y₂
  rw [Quotient.eq]
  change twoPointGluingNormalize u₀ v₀ (.inr (.inl y₁)) =
    twoPointGluingNormalize u₀ v₀ (.inr (.inl y₂)) ↔ _
  simp [twoPointGluingNormalize]

/-- The inclusions `inl` and `inr` have disjoint ranges. -/
@[simp]
theorem inl_ne_inr {u₀ : X} {v₀ : Y} (x : X) (y : Y) :
    inl u₀ v₀ A x ≠ inr u₀ v₀ A y := fun h ↦ by
  change Quotient.mk (twoPointGluingSetoid u₀ v₀ A) (.inl x) =
    Quotient.mk (twoPointGluingSetoid u₀ v₀ A) (.inr (.inl y)) at h
  rw [Quotient.eq] at h
  change twoPointGluingNormalize u₀ v₀ (.inl x) =
    twoPointGluingNormalize u₀ v₀ (.inr (.inl y)) at h
  simp [twoPointGluingNormalize] at h

/-- Induction principle for points of `TwoPointGluing u₀ v₀ A`. -/
@[elab_as_elim]
theorem ind {u₀ : X} {v₀ : Y} {P : TwoPointGluing u₀ v₀ A → Prop}
    (left : ∀ x : X, P (inl u₀ v₀ A x))
    (right : ∀ y : Y, P (inr u₀ v₀ A y))
    (mid : ∀ z : TauCeti.UnreducedSuspension A, P (susp u₀ v₀ A z))
    (w : TwoPointGluing u₀ v₀ A) : P w := by
  induction w using Quotient.ind with
  | _ a => rcases a with x | (y | z); exacts [left x, right y, mid z]

/-- Universal property of `TwoPointGluing u₀ v₀ A`: maps out of `X`, `Y`, and
`TauCeti.UnreducedSuspension A` matching `north ↦ f u₀` and `south ↦ g v₀` assemble into a
continuous map out of `TwoPointGluing u₀ v₀ A`. -/
def desc {Z : Type*} [TopologicalSpace Z] {u₀ : X} {v₀ : Y}
    (f : C(X, Z)) (g : C(Y, Z)) (h : C(TauCeti.UnreducedSuspension A, Z))
    (h₀ : h TauCeti.UnreducedSuspension.north = f u₀)
    (h₁ : h TauCeti.UnreducedSuspension.south = g v₀) :
    C(TwoPointGluing u₀ v₀ A, Z) :=
  ⟨Quotient.lift (s := twoPointGluingSetoid u₀ v₀ A) (Sum.elim f (Sum.elim g h)) fun a b hab ↦ by
      have norm_eq (c : X ⊕ Y ⊕ TauCeti.UnreducedSuspension A) :
          Sum.elim f (Sum.elim g h) (twoPointGluingNormalize (A := A) u₀ v₀ c) =
            Sum.elim f (Sum.elim g h) c := by
        classical
        rcases c with x | (y | z); { rfl }; { rfl }
        simp only [twoPointGluingNormalize, Sum.elim_inr]
        split_ifs with hzn hzs; { rw [hzn, h₀]; rfl }; { rw [hzs, h₁]; rfl }; rfl
      rw [← norm_eq a, ← norm_eq b]
      exact congrArg (Sum.elim f (Sum.elim g h)) (Setoid.ker_def.1 hab),
    Continuous.quotient_lift (f.continuous.sumElim (g.continuous.sumElim h.continuous)) _⟩

@[simp, grind =]
theorem desc_inl {Z : Type*} [TopologicalSpace Z] {u₀ : X} {v₀ : Y}
    (f : C(X, Z)) (g : C(Y, Z)) (h : C(TauCeti.UnreducedSuspension A, Z))
    (h₀ : h TauCeti.UnreducedSuspension.north = f u₀)
    (h₁ : h TauCeti.UnreducedSuspension.south = g v₀) (x : X) :
    desc f g h h₀ h₁ (inl u₀ v₀ A x) = f x := by rfl

@[simp, grind =]
theorem desc_inr {Z : Type*} [TopologicalSpace Z] {u₀ : X} {v₀ : Y}
    (f : C(X, Z)) (g : C(Y, Z)) (h : C(TauCeti.UnreducedSuspension A, Z))
    (h₀ : h TauCeti.UnreducedSuspension.north = f u₀)
    (h₁ : h TauCeti.UnreducedSuspension.south = g v₀) (y : Y) :
    desc f g h h₀ h₁ (inr u₀ v₀ A y) = g y := by rfl

@[simp, grind =]
theorem desc_susp {Z : Type*} [TopologicalSpace Z] {u₀ : X} {v₀ : Y}
    (f : C(X, Z)) (g : C(Y, Z)) (h : C(TauCeti.UnreducedSuspension A, Z))
    (h₀ : h TauCeti.UnreducedSuspension.north = f u₀)
    (h₁ : h TauCeti.UnreducedSuspension.south = g v₀) (z : TauCeti.UnreducedSuspension A) :
    desc f g h h₀ h₁ (susp u₀ v₀ A z) = h z := by rfl

/-- Extensionality for continuous maps out of `TwoPointGluing u₀ v₀ A`. -/
@[ext]
theorem hom_ext {Z : Type*} [TopologicalSpace Z] {u₀ : X} {v₀ : Y}
    {Φ Ψ : C(TwoPointGluing u₀ v₀ A, Z)}
    (hleft : ∀ x : X, Φ (inl u₀ v₀ A x) = Ψ (inl u₀ v₀ A x))
    (hright : ∀ y : Y, Φ (inr u₀ v₀ A y) = Ψ (inr u₀ v₀ A y))
    (hmid : ∀ z : TauCeti.UnreducedSuspension A, Φ (susp u₀ v₀ A z) = Ψ (susp u₀ v₀ A z)) :
    Φ = Ψ :=
  ContinuousMap.ext fun w ↦ ind hleft hright hmid w

/-- `TwoPointGluing u₀ v₀ A` is Hausdorff whenever `X`, `Y`, and `A` are Hausdorff. -/
instance instT2Space [T2Space X] [T2Space Y] [T2Space A] (u₀ : X) (v₀ : Y) :
    T2Space (TwoPointGluing u₀ v₀ A) := by
  let t : Set (X ⊕ Y ⊕ TauCeti.UnreducedSuspension A) :=
    {.inl u₀, .inr (.inl v₀), .inr (.inr TauCeti.UnreducedSuspension.north),
      .inr (.inr TauCeti.UnreducedSuspension.south)}
  have hnorm_of_notMem {c : X ⊕ Y ⊕ TauCeti.UnreducedSuspension A} (hc : c ∉ t) :
      twoPointGluingNormalize (A := A) u₀ v₀ c = c := by
    classical
    rcases c with x | (y | z); { rfl }; { rfl }
    simp [twoPointGluingNormalize,
      show z ≠ TauCeti.UnreducedSuspension.north from fun h ↦ hc (by simp [t, h]),
      show z ≠ TauCeti.UnreducedSuspension.south from fun h ↦ hc (by simp [t, h])]
  have hst : ∀ ⦃a b⦄, twoPointGluingSetoid u₀ v₀ A a b → a ≠ b → a ∈ t := by
    intro a b hab hne; by_contra ha
    have hnorm : twoPointGluingNormalize (A := A) u₀ v₀ b = a :=
      hab.symm.trans (hnorm_of_notMem ha)
    classical
    rcases b with x' | (y' | z'); { exact hne hnorm.symm }; { exact hne hnorm.symm }
    simp only [twoPointGluingNormalize] at hnorm
    split_ifs at hnorm with h1 h2; { exact ha (by simp [t, hnorm.symm]) }
    { exact ha (by simp [t, hnorm.symm]) }; exact hne hnorm.symm
  let _ : T2Space (Quotient (twoPointGluingSetoid u₀ v₀ A)) :=
    Setoid.t2Space_quotient (twoPointGluingSetoid u₀ v₀ A) (by simp [t]) hst
  exact inferInstanceAs (T2Space (Quotient (twoPointGluingSetoid u₀ v₀ A)))

/-- Homeomorphism between the homotopy pushout of two constant maps and `TwoPointGluing`. -/
def homeomorphHomotopyPushout (u₀ : X) (v₀ : Y) :
    HomotopyPushout (ContinuousMap.const A u₀) (ContinuousMap.const A v₀) ≃ₜ
      TwoPointGluing u₀ v₀ A :=
  let hSusp : ContinuousMap.Homotopy
      ((inl u₀ v₀ A).comp (ContinuousMap.const A u₀))
      ((inr u₀ v₀ A).comp (ContinuousMap.const A v₀)) :=
    { toContinuousMap := (susp u₀ v₀ A).comp TauCeti.UnreducedSuspension.mk
      map_zero_left := fun a ↦
        (congrArg (susp u₀ v₀ A) (TauCeti.UnreducedSuspension.mk_zero a)).trans
          (susp_north u₀ v₀ A)
      map_one_left := fun a ↦
        (congrArg (susp u₀ v₀ A) (TauCeti.UnreducedSuspension.mk_one a)).trans
          (susp_south u₀ v₀ A) }
  let toF := HomotopyPushout.desc (inl u₀ v₀ A) (inr u₀ v₀ A) hSusp
  let invF : C(TwoPointGluing u₀ v₀ A,
      HomotopyPushout (ContinuousMap.const A u₀) (ContinuousMap.const A v₀)) :=
    desc (HomotopyPushout.inl _ _) (HomotopyPushout.inr _ _)
      (TauCeti.UnreducedSuspension.desc (HomotopyPushout.inl _ _ u₀) (HomotopyPushout.inr _ _ v₀)
        (HomotopyPushout.mkCyl _ _) (fun a ↦ HomotopyPushout.mkCyl_zero a)
        (fun a ↦ HomotopyPushout.mkCyl_one a))
      (TauCeti.UnreducedSuspension.desc_north _ _ _ _ _)
      (TauCeti.UnreducedSuspension.desc_south _ _ _ _ _)
  { toFun := toF
    invFun := invF
    left_inv := fun w ↦ by
      induction w using HomotopyPushout.ind with
      | cyl p =>
        simp only [toF, HomotopyPushout.desc_mkCyl]
        change invF (susp u₀ v₀ A (TauCeti.UnreducedSuspension.mk p)) = _
        exact (desc_susp _ _ _ _ _ _).trans (TauCeti.UnreducedSuspension.desc_mk _ _ _ _ _ p)
      | left x | right y => simp [toF, invF]
    right_inv := fun w ↦ by
      induction w using TwoPointGluing.ind with
      | left x | right y => simp [toF, invF]
      | mid z =>
        induction z using TauCeti.UnreducedSuspension.inductionOn with
        | north | south => simp [toF, invF]
        | mk p =>
          have h1 : invF (susp u₀ v₀ A (TauCeti.UnreducedSuspension.mk p)) =
              HomotopyPushout.mkCyl (ContinuousMap.const A u₀) (ContinuousMap.const A v₀) p :=
            (desc_susp _ _ _ _ _ _).trans (TauCeti.UnreducedSuspension.desc_mk _ _ _ _ _ p)
          exact (congrArg toF h1).trans
            (HomotopyPushout.desc_mkCyl (inl u₀ v₀ A) (inr u₀ v₀ A) hSusp p)
    continuous_toFun := toF.continuous
    continuous_invFun := invF.continuous }

@[simp, grind =]
theorem homeomorphHomotopyPushout_inl (u₀ : X) (v₀ : Y) (x : X) :
    homeomorphHomotopyPushout (A := A) u₀ v₀ (HomotopyPushout.inl _ _ x) = inl u₀ v₀ A x := by rfl

@[simp, grind =]
theorem homeomorphHomotopyPushout_inr (u₀ : X) (v₀ : Y) (y : Y) :
    homeomorphHomotopyPushout (A := A) u₀ v₀ (HomotopyPushout.inr _ _ y) = inr u₀ v₀ A y := by rfl

end Basic

section PushoutSquare

/-- Universe-lifting continuous map `ULift.{u} Bool → Bool`. -/
def uliftBool : C(ULift.{u} Bool, Bool) := ⟨ULift.down, Homeomorph.ulift.continuous⟩

@[simp]
theorem uliftBool_apply (b : ULift.{u} Bool) : uliftBool b = b.down := by rfl

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- The attaching map `Bool → X ⊕ Y` sending `true ↦ Sum.inl u₀` and `false ↦ Sum.inr v₀`. -/
def attachLeft (u₀ : X) (v₀ : Y) : C(Bool, X ⊕ Y) :=
  ⟨fun b ↦ if b then .inl u₀ else .inr v₀, continuous_of_discreteTopology⟩

/-- The attaching map `Bool → UnreducedSuspension A` sending `true ↦ north` and
`false ↦ south`. -/
def attachRight (A : Type u) [TopologicalSpace A] :
    C(Bool, TauCeti.UnreducedSuspension A) :=
  ⟨fun b ↦ if b then TauCeti.UnreducedSuspension.north else TauCeti.UnreducedSuspension.south,
    continuous_of_discreteTopology⟩

/-- The canonical inclusion `X ⊕ Y → TwoPointGluing u₀ v₀ A`. -/
def inclSum (u₀ : X) (v₀ : Y) (A : Type u) [TopologicalSpace A] :
    C(X ⊕ Y, TwoPointGluing u₀ v₀ A) :=
  ⟨Sum.elim (inl u₀ v₀ A) (inr u₀ v₀ A), (inl u₀ v₀ A).continuous.sumElim (inr u₀ v₀ A).continuous⟩

private lemma isEmbedding_attachLeft (u₀ : X) (v₀ : Y) : IsEmbedding (attachLeft u₀ v₀) := by
  classical
  have hopen (p : Prop) [Decidable p] {U : Set (X ⊕ Y)} (hU : IsOpen U) :
      IsOpen (if p then U else ∅) := by split_ifs <;> simp [hU]
  refine ⟨⟨TopologicalSpace.ext_iff.2 fun s ↦ ⟨fun _ ↦ ?_, fun _ ↦ isOpen_discrete _⟩⟩, ?_⟩
  · refine isOpen_induced_iff.2 ⟨(if true ∈ s then range Sum.inl else ∅) ∪
      (if false ∈ s then range Sum.inr else ∅),
      (hopen _ isOpen_range_inl).union (hopen _ isOpen_range_inr), ?_⟩
    ext (_ | _) <;> simp [attachLeft]
  · intro a b hab; cases a <;> cases b <;> simp_all [attachLeft]

variable {A : Type u} [TopologicalSpace A]

/-- `TwoPointGluing u₀ v₀ A` is the strict pushout in `TopCat` of `attachLeft u₀ v₀` and
`attachRight A` (universe-lifted via `ULift.{u} Bool`). -/
theorem isPushout (u₀ : X) (v₀ : Y) :
    CategoryTheory.IsPushout
      (TopCat.ofHom ((attachLeft u₀ v₀).comp uliftBool.{u}))
      (TopCat.ofHom ((attachRight A).comp uliftBool.{u}))
      (TopCat.ofHom (inclSum u₀ v₀ A))
      (TopCat.ofHom (susp u₀ v₀ A)) := by
  have hw :
      TopCat.ofHom ((attachLeft u₀ v₀).comp uliftBool.{u}) ≫ TopCat.ofHom (inclSum u₀ v₀ A) =
        TopCat.ofHom ((attachRight A).comp uliftBool.{u}) ≫ TopCat.ofHom (susp u₀ v₀ A) := by
    ext ⟨_ | _⟩ <;> simp [attachLeft, attachRight, inclSum]
  refine IsPushout.of_isColimit' ⟨hw⟩ (Limits.PushoutCocone.IsColimit.mk hw
    (fun s ↦ TopCat.ofHom (desc
      (s.inl.hom.comp ⟨Sum.inl, continuous_inl⟩)
      (s.inl.hom.comp ⟨Sum.inr, continuous_inr⟩)
      s.inr.hom
      (by simpa [attachLeft, attachRight] using
        (ConcreteCategory.congr_hom s.condition ⟨true⟩).symm)
      (by simpa [attachLeft, attachRight] using
        (ConcreteCategory.congr_hom s.condition ⟨false⟩).symm)))
    (fun s ↦ by ext (x | y) <;> simp [inclSum])
    (fun s ↦ by ext z; simp)
    (fun s d h₁ h₂ ↦ TopCat.hom_ext (hom_ext
      (fun x ↦ by simpa [inclSum] using ConcreteCategory.congr_hom h₁ (Sum.inl x))
      (fun y ↦ by simpa [inclSum] using ConcreteCategory.congr_hom h₁ (Sum.inr y))
      (fun z ↦ by simpa using ConcreteCategory.congr_hom h₂ z))))

end PushoutSquare

section WedgeEquiv

/-- The three-summand family `Fin 3 → Type u` given by `X`, `Y`, and
`TauCeti.UnreducedSuspension A`. -/
@[expose]
def wedgeFamily (X Y A : Type u) : Fin 3 → Type u
  | ⟨0, _⟩ => X
  | ⟨1, _⟩ => Y
  | ⟨2, _⟩ => TauCeti.UnreducedSuspension A

/-- Product-wise topological spaces on `TwoPointGluing.wedgeFamily X Y A`. -/
instance instTopologicalSpaceWedgeFamily (X Y A : Type u)
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace A] :
    ∀ i, TopologicalSpace (wedgeFamily X Y A i)
  | ⟨0, _⟩ => inferInstanceAs (TopologicalSpace X)
  | ⟨1, _⟩ => inferInstanceAs (TopologicalSpace Y)
  | ⟨2, _⟩ => inferInstanceAs (TopologicalSpace (TauCeti.UnreducedSuspension A))

/-- Distinguished basepoint tuple `(u₀, v₀, TauCeti.UnreducedSuspension.north)` for the three-fold
wedge sum `TauCeti.WedgeSum (wedgeFinThree (A := A) u₀ v₀)`. -/
@[expose]
def wedgeFinThree {X Y A : Type u} (u₀ : X) (v₀ : Y) : ∀ i, wedgeFamily X Y A i
  | ⟨0, _⟩ => u₀
  | ⟨1, _⟩ => v₀
  | ⟨2, _⟩ => TauCeti.UnreducedSuspension.north

private def inclSumWedge {X Y A : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace A] (u₀ : X) (v₀ : Y) :
    C(X ⊕ Y, TauCeti.WedgeSum (wedgeFinThree (A := A) u₀ v₀)) :=
  ⟨Sum.elim
      (TauCeti.WedgeSum.incl (wedgeFinThree (A := A) u₀ v₀) 0)
      (TauCeti.WedgeSum.incl (wedgeFinThree (A := A) u₀ v₀) 1),
    (TauCeti.WedgeSum.incl (wedgeFinThree (A := A) u₀ v₀) 0).continuous.sumElim
      (TauCeti.WedgeSum.incl (wedgeFinThree (A := A) u₀ v₀) 1).continuous⟩

private lemma isPushout_wedgeSum {X Y A : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace A] (u₀ : X) (v₀ : Y) :
    CategoryTheory.IsPushout
      (TopCat.ofHom ((attachLeft u₀ v₀).comp uliftBool.{u}))
      (TopCat.ofHom (ContinuousMap.const (ULift.{u} Bool)
        (TauCeti.UnreducedSuspension.north : TauCeti.UnreducedSuspension A)))
      (TopCat.ofHom (inclSumWedge (A := A) u₀ v₀))
      (TopCat.ofHom (TauCeti.WedgeSum.incl (wedgeFinThree (A := A) u₀ v₀) 2)) := by
  let p := wedgeFinThree (A := A) u₀ v₀
  have hw :
      TopCat.ofHom ((attachLeft u₀ v₀).comp uliftBool.{u}) ≫
          TopCat.ofHom (inclSumWedge (A := A) u₀ v₀) =
        TopCat.ofHom (ContinuousMap.const (ULift.{u} Bool)
          (TauCeti.UnreducedSuspension.north : TauCeti.UnreducedSuspension A)) ≫
          TopCat.ofHom (TauCeti.WedgeSum.incl p 2) := by
    ext ⟨_ | _⟩
    · exact (TauCeti.WedgeSum.incl_apply_self (x := p) 1).trans
        (TauCeti.WedgeSum.incl_apply_self (x := p) 2).symm
    · exact (TauCeti.WedgeSum.incl_apply_self (x := p) 0).trans
        (TauCeti.WedgeSum.incl_apply_self (x := p) 2).symm
  let legs (s : Limits.PushoutCocone
      (TopCat.ofHom ((attachLeft u₀ v₀).comp uliftBool.{u}))
      (TopCat.ofHom (ContinuousMap.const (ULift.{u} Bool)
        (TauCeti.UnreducedSuspension.north : TauCeti.UnreducedSuspension A)))) :
      ∀ i : Fin 3, C(wedgeFamily X Y A i, s.pt)
    | ⟨0, _⟩ => s.inl.hom.comp ⟨Sum.inl, continuous_inl⟩
    | ⟨1, _⟩ => s.inl.hom.comp ⟨Sum.inr, continuous_inr⟩
    | ⟨2, _⟩ => s.inr.hom
  have hlegs (s) : ∀ i : Fin 3,
      legs s i (p i) = s.inr.hom TauCeti.UnreducedSuspension.north := by
    rintro ⟨i, hi⟩
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · have hc := ConcreteCategory.congr_hom s.condition ⟨true⟩
      change s.inl.hom (Sum.inl u₀) = s.inr.hom TauCeti.UnreducedSuspension.north
      simpa [attachLeft] using hc
    · have hc := ConcreteCategory.congr_hom s.condition ⟨false⟩
      change s.inl.hom (Sum.inr v₀) = s.inr.hom TauCeti.UnreducedSuspension.north
      simpa [attachLeft] using hc
    · rfl
  refine IsPushout.of_isColimit' ⟨hw⟩ (Limits.PushoutCocone.IsColimit.mk hw
    (fun s ↦ TopCat.ofHom
      (TauCeti.WedgeSum.lift (legs s) (s.inr.hom TauCeti.UnreducedSuspension.north) (hlegs s)))
    (fun s ↦ by
      ext (x | y)
      · exact TauCeti.WedgeSum.lift_incl (legs s) _ (hlegs s) 0 x
      · exact TauCeti.WedgeSum.lift_incl (legs s) _ (hlegs s) 1 y)
    (fun s ↦ by ext z; exact TauCeti.WedgeSum.lift_incl (legs s) _ (hlegs s) 2 z)
    (fun s d h₁ h₂ ↦ TopCat.hom_ext (TauCeti.WedgeSum.hom_ext
      (by
        have h2 := ConcreteCategory.congr_hom h₂ TauCeti.UnreducedSuspension.north
        simp only [TopCat.hom_comp, ContinuousMap.comp_apply] at h2
        rw [TopCat.hom_ofHom, TauCeti.WedgeSum.lift_base, ← TauCeti.WedgeSum.incl_apply_self 2]
        exact h2)
      (fun ⟨i, hi⟩ ↦ by
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
        · ext x
          rw [TopCat.hom_ofHom]; dsimp only [ContinuousMap.comp_apply]
          rw [TauCeti.WedgeSum.lift_incl]
          exact ConcreteCategory.congr_hom h₁ (Sum.inl x)
        · ext y
          rw [TopCat.hom_ofHom]; dsimp only [ContinuousMap.comp_apply]
          rw [TauCeti.WedgeSum.lift_incl]
          exact ConcreteCategory.congr_hom h₁ (Sum.inr y)
        · ext z
          rw [TopCat.hom_ofHom]; dsimp only [ContinuousMap.comp_apply]
          rw [TauCeti.WedgeSum.lift_incl]
          exact ConcreteCategory.congr_hom h₂ z))))

/-- When `A` is nonempty and `{u₀} ⊆ X`, `{v₀} ⊆ Y` satisfy the homotopy extension property, the
two-point gluing `X ∪_{u₀} ΣA ∪_{v₀} Y` is homotopy equivalent to the three-fold wedge sum
`TauCeti.WedgeSum (wedgeFinThree u₀ v₀)` of `(X, u₀)`, `(Y, v₀)`, and
`(UnreducedSuspension A, north)`. -/
def homotopyEquivWedgeSum {X Y A : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace A] [Nonempty A] {u₀ : X} {v₀ : Y}
    (hu₀ : TauCeti.HasHomotopyExtensionProperty ({u₀} : Set X))
    (hv₀ : TauCeti.HasHomotopyExtensionProperty ({v₀} : Set Y)) :
    TwoPointGluing u₀ v₀ A ≃ₕ TauCeti.WedgeSum (wedgeFinThree (A := A) u₀ v₀) := by
  let _ : DiscreteTopology (ULift.{u} Bool) := Homeomorph.ulift.symm.discreteTopology
  let aL := (attachLeft u₀ v₀).comp uliftBool.{u}
  let aR := (attachRight A).comp uliftBool.{u}
  have hemb : IsEmbedding aL := (isEmbedding_attachLeft u₀ v₀).comp Homeomorph.ulift.isEmbedding
  have hrange : range aL =
      (Sum.inl '' ({u₀} : Set X) ∪ Sum.inr '' ({v₀} : Set Y) : Set (X ⊕ Y)) := by
    ext w
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨_ | _⟩, rfl⟩
      · exact Or.inr ⟨v₀, rfl, rfl⟩
      · exact Or.inl ⟨u₀, rfl, rfl⟩
    · rintro (⟨a, rfl, rfl⟩ | ⟨b, rfl, rfl⟩)
      · exact ⟨⟨true⟩, rfl⟩
      · exact ⟨⟨false⟩, rfl⟩
  have hhep : TauCeti.HasHomotopyExtensionProperty (range aL) := by rw [hrange]; exact hu₀.sum hv₀
  have hsq₁ : HomotopyPushout aL aR ≃ₕ TwoPointGluing u₀ v₀ A :=
    HomotopyPushout.homotopyEquivPushoutOfLeft (isPushout u₀ v₀) hemb hhep
  have hsq₂ : HomotopyPushout aL (ContinuousMap.const (ULift.{u} Bool)
      (TauCeti.UnreducedSuspension.north : TauCeti.UnreducedSuspension A)) ≃ₕ
      TauCeti.WedgeSum (wedgeFinThree (A := A) u₀ v₀) :=
    HomotopyPushout.homotopyEquivPushoutOfLeft (isPushout_wedgeSum u₀ v₀) hemb hhep
  let a₀ : A := Classical.arbitrary A
  have hcont : Continuous fun q : ULift.{u} Bool × I ↦
      if q.1.down then (TauCeti.UnreducedSuspension.north : TauCeti.UnreducedSuspension A)
      else TauCeti.UnreducedSuspension.mk (σ q.2, a₀) := by
    rw [continuous_prod_of_discrete_left]
    rintro ⟨_ | _⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact TauCeti.UnreducedSuspension.mk.continuous.comp
        ((continuous_symm.comp continuous_id).prodMk continuous_const)
    · simp only [↓reduceIte]; exact continuous_const
  let H : aR.Homotopy (ContinuousMap.const (ULift.{u} Bool)
      (TauCeti.UnreducedSuspension.north : TauCeti.UnreducedSuspension A)) :=
    { toFun := fun p ↦ if p.2.down then TauCeti.UnreducedSuspension.north
        else TauCeti.UnreducedSuspension.mk (σ p.1, a₀)
      continuous_toFun := hcont.comp continuous_swap
      map_zero_left := fun ⟨b⟩ ↦ by cases b <;> simp [aR, attachRight]
      map_one_left := fun ⟨b⟩ ↦ by cases b <;> simp }
  exact (hsq₁.symm.trans
    (HomotopyPushout.congrHomotopyEquiv (ContinuousMap.Homotopy.refl _) H)).trans hsq₂

end WedgeEquiv

end TwoPointGluing

end TwoPointGluingDef

end Topology.Homotopy

namespace Topology.CWComplex

section SubcomplexGluing

variable {X : Type u} [TopologicalSpace X] [T2Space X] {C : Set X} [CWComplex C]

/-- For two subcomplexes `E, F` of a Hausdorff CW complex `C`, the union `E ⊔ F` is the strict
pushout in `TopCat` of the inclusions of `E ⊓ F` into `E` and `F`. -/
theorem isPushout_subcomplex_sup (E F : Subcomplex C) :
    CategoryTheory.IsPushout
      (TopCat.ofHom (ContinuousMap.inclusion (SetLike.coe_subset_coe.2 (inf_le_left : E ⊓ F ≤ E))))
      (TopCat.ofHom (ContinuousMap.inclusion
        (SetLike.coe_subset_coe.2 (inf_le_right : E ⊓ F ≤ F))))
      (TopCat.ofHom (ContinuousMap.inclusion
        (SetLike.coe_subset_coe.2 (le_sup_left : E ≤ E ⊔ F))))
      (TopCat.ofHom (ContinuousMap.inclusion
        (SetLike.coe_subset_coe.2 (le_sup_right : F ≤ E ⊔ F)))) := by
  classical
  have hw :
      TopCat.ofHom (ContinuousMap.inclusion (SetLike.coe_subset_coe.2 (inf_le_left : E ⊓ F ≤ E))) ≫
          TopCat.ofHom (ContinuousMap.inclusion
            (SetLike.coe_subset_coe.2 (le_sup_left : E ≤ E ⊔ F))) =
        TopCat.ofHom (ContinuousMap.inclusion
            (SetLike.coe_subset_coe.2 (inf_le_right : E ⊓ F ≤ F))) ≫
          TopCat.ofHom (ContinuousMap.inclusion
            (SetLike.coe_subset_coe.2 (le_sup_right : F ≤ E ⊔ F))) := by
    ext ⟨x, hx⟩; rfl
  let descFn (s : Limits.PushoutCocone
      (TopCat.ofHom (ContinuousMap.inclusion (SetLike.coe_subset_coe.2 (inf_le_left : E ⊓ F ≤ E))))
      (TopCat.ofHom (ContinuousMap.inclusion
        (SetLike.coe_subset_coe.2 (inf_le_right : E ⊓ F ≤ F))))) : C(↥(E ⊔ F), s.pt) :=
    let f : ↥(E ⊔ F) → s.pt := fun x ↦
      if hx : (x : X) ∈ E then s.inl ⟨x.val, hx⟩
      else s.inr ⟨x.val, (show (x : X) ∈ E ∨ (x : X) ∈ F from x.property).resolve_left hx⟩
    have huniv : (Subtype.val ⁻¹' (E : Set X) : Set ↥(E ⊔ F)) ∪
        (Subtype.val ⁻¹' (F : Set X) : Set ↥(E ⊔ F)) = univ := by
      ext x; exact ⟨fun _ ↦ trivial, fun _ ↦ show (x : X) ∈ E ∨ (x : X) ∈ F from x.property⟩
    have hcont₁ : ContinuousOn f (Subtype.val ⁻¹' (E : Set X) : Set ↥(E ⊔ F)) :=
      continuousOn_iff_continuous_domRestrict.2 <| (s.inl.hom.continuous.comp
        ((continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _)).congr fun y ↦ by
          change s.inl ⟨y.val.val, y.property⟩ = f y.val; dsimp only [f]
          split_ifs with h; { rfl }; exact absurd y.property h
    have hcont₂ : ContinuousOn f (Subtype.val ⁻¹' (F : Set X) : Set ↥(E ⊔ F)) :=
      continuousOn_iff_continuous_domRestrict.2 <| (s.inr.hom.continuous.comp
        ((continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _)).congr fun y ↦ by
          change s.inr ⟨y.val.val, y.property⟩ = f y.val; dsimp only [f]
          split_ifs with h; { exact
              (ConcreteCategory.congr_hom s.condition ⟨y.val.val, h, y.property⟩).symm }
          rfl
    ⟨f, by
      rw [← continuousOn_univ, ← huniv]
      exact hcont₁.union_of_isClosed hcont₂ (E.closed.preimage continuous_subtypeVal)
        (F.closed.preimage continuous_subtypeVal)⟩
  refine IsPushout.of_isColimit' ⟨hw⟩ (Limits.PushoutCocone.IsColimit.mk hw
    (fun s ↦ TopCat.ofHom (descFn s))
    (fun s ↦ by
      ext ⟨x, hx⟩; change (if hx' : x ∈ E then s.inl ⟨x, hx'⟩ else _) = s.inl ⟨x, hx⟩
      split_ifs with h; { rfl }; exact absurd hx h)
    (fun s ↦ by
      ext ⟨x, hx⟩; change (if hx' : x ∈ E then s.inl ⟨x, hx'⟩ else _) = s.inr ⟨x, hx⟩
      split_ifs with h; { exact ConcreteCategory.congr_hom s.condition ⟨x, h, hx⟩ }; rfl)
    (fun s d h₁ h₂ ↦ TopCat.hom_ext (ContinuousMap.ext fun ⟨x, hx⟩ ↦ by
      change d.hom ⟨x, hx⟩ = if hx' : x ∈ E then s.inl ⟨x, hx'⟩ else _
      split_ifs with h; { exact ConcreteCategory.congr_hom h₁ ⟨x, h⟩ }
      exact ConcreteCategory.congr_hom h₂ ⟨x, (show x ∈ E ∨ x ∈ F from hx).resolve_left h⟩)))

/-- **CW subcomplex gluing (two-point form):** if `E, F : Subcomplex C` have inclusions
`E ⊓ F → E` and `E ⊓ F → F` homotopic to constant maps at `u₀ ∈ E` and `v₀ ∈ F` respectively, then
`E ⊔ F` is homotopy equivalent to `TwoPointGluing u₀ v₀ ↥(E ⊓ F)`. This holds even when
`E ⊓ F` is empty. -/
def homotopyEquivTwoPointGluingOfNullhomotopic {E F : Subcomplex C} {u₀ : E} {v₀ : F}
    (hE : (ContinuousMap.inclusion
        (SetLike.coe_subset_coe.2 (inf_le_left : E ⊓ F ≤ E))).Homotopic
      (ContinuousMap.const ↥(E ⊓ F) u₀))
    (hF : (ContinuousMap.inclusion
        (SetLike.coe_subset_coe.2 (inf_le_right : E ⊓ F ≤ F))).Homotopic
      (ContinuousMap.const ↥(E ⊓ F) v₀)) :
    ↥(E ⊔ F) ≃ₕ Topology.Homotopy.TwoPointGluing u₀ v₀ ↥(E ⊓ F) :=
  let hsub : ((E ⊓ F : Subcomplex C) : Set X) ⊆ (E : Set X) :=
    SetLike.coe_subset_coe.2 (inf_le_left : E ⊓ F ≤ E)
  let iE : C(↥(E ⊓ F), E) := ContinuousMap.inclusion hsub
  have hrange : range iE = (Subtype.val ⁻¹' ((E ⊓ F : Subcomplex C) : Set X) : Set E) := by
    ext ⟨x, hx⟩; simp only [iE, mem_range, Subtype.exists, mem_preimage]
    exact ⟨fun ⟨y, hy, hye⟩ ↦ (show y = x from congrArg Subtype.val hye) ▸ hy,
      fun hy ↦ ⟨x, hy, rfl⟩⟩
  have hhep : TauCeti.HasHomotopyExtensionProperty (range (TopCat.ofHom iE)) := by
    change TauCeti.HasHomotopyExtensionProperty (range iE)
    rw [hrange]; exact Subcomplex.hasHomotopyExtensionProperty_ofLE inf_le_left
  let e₁ := (HomotopyPushout.homotopyEquivPushoutOfLeft (isPushout_subcomplex_sup E F)
    (IsEmbedding.inclusion hsub) hhep).symm
  let e₂ := HomotopyPushout.congrHomotopyEquiv (Classical.choice hE) (Classical.choice hF)
  (e₁.trans e₂).trans
    (Topology.Homotopy.TwoPointGluing.homeomorphHomotopyPushout u₀ v₀).toHomotopyEquiv

/-- **Hatcher's CW gluing theorem (explicit basepoints):** if `E ⊓ F` is nonempty, `{u₀} ⊆ E` and
`{v₀} ⊆ F` have the homotopy extension property, and both inclusions `E ⊓ F → E`, `E ⊓ F → F` are
homotopic to `const u₀` and `const v₀`, then `E ⊔ F` is homotopy equivalent to the wedge sum of
`(E, u₀)`, `(F, v₀)`, and `(UnreducedSuspension ↥(E ⊓ F), north)`. -/
def homotopyEquivWedgeSumOfNullhomotopic {E F : Subcomplex C} [Nonempty ↥(E ⊓ F)]
    {u₀ : E} {v₀ : F}
    (hu₀ : TauCeti.HasHomotopyExtensionProperty ({u₀} : Set E))
    (hv₀ : TauCeti.HasHomotopyExtensionProperty ({v₀} : Set F))
    (hE : (ContinuousMap.inclusion
        (SetLike.coe_subset_coe.2 (inf_le_left : E ⊓ F ≤ E))).Homotopic
      (ContinuousMap.const ↥(E ⊓ F) u₀))
    (hF : (ContinuousMap.inclusion
        (SetLike.coe_subset_coe.2 (inf_le_right : E ⊓ F ≤ F))).Homotopic
      (ContinuousMap.const ↥(E ⊓ F) v₀)) :
    ↥(E ⊔ F) ≃ₕ
      TauCeti.WedgeSum (Topology.Homotopy.TwoPointGluing.wedgeFinThree (A := ↥(E ⊓ F)) u₀ v₀) :=
  (homotopyEquivTwoPointGluingOfNullhomotopic hE hF).trans
    (Topology.Homotopy.TwoPointGluing.homotopyEquivWedgeSum hu₀ hv₀)

private lemma homotopic_const_of_joined {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    {z₀ z₁ : Z} (hz : Joined z₀ z₁) :
    (ContinuousMap.const Y z₀).Homotopic (ContinuousMap.const Y z₁) :=
  let γ := hz.somePath
  ⟨{ toFun := fun p ↦ γ p.1, continuous_toFun := γ.continuous.comp continuous_fst
     map_zero_left := fun _ ↦ γ.source, map_one_left := fun _ ↦ γ.target }⟩

/-- **Connected CW subcomplex gluing theorem:** if `E, F : Subcomplex C` are connected with
`E ⊓ F` nonempty and both inclusions `E ⊓ F → E`, `E ⊓ F → F` null-homotopic, then for any
basepoints `e₀ : E` and `f₀ : F`, `E ⊔ F` is homotopy equivalent to the wedge sum of `(E, e₀)`,
`(F, f₀)`, and `(UnreducedSuspension ↥(E ⊓ F), north)`. -/
def homotopyEquivWedgeSumOfNullhomotopicOfConnected {E F : Subcomplex C}
    [ConnectedSpace E] [ConnectedSpace F] [Nonempty ↥(E ⊓ F)]
    (hE : (ContinuousMap.inclusion
        (SetLike.coe_subset_coe.2 (inf_le_left : E ⊓ F ≤ E))).Nullhomotopic)
    (hF : (ContinuousMap.inclusion
        (SetLike.coe_subset_coe.2 (inf_le_right : E ⊓ F ≤ F))).Nullhomotopic)
    (e₀ : E) (f₀ : F) :
    ↥(E ⊔ F) ≃ₕ
      TauCeti.WedgeSum (Topology.Homotopy.TwoPointGluing.wedgeFinThree (A := ↥(E ⊓ F)) e₀ f₀) := by
  have hpcE : PathConnectedSpace E := isPathConnected_iff_pathConnectedSpace.1 <|
    (isConnected_iff_isPathConnected (C := (E : Set X))).1
      (isConnected_iff_connectedSpace.2 inferInstance)
  have hpcF : PathConnectedSpace F := isPathConnected_iff_pathConnectedSpace.1 <|
    (isConnected_iff_isPathConnected (C := (F : Set X))).1
      (isConnected_iff_connectedSpace.2 inferInstance)
  exact homotopyEquivWedgeSumOfNullhomotopic
    (TauCeti.hasHomotopyExtensionProperty_singleton (C := (E : Set X)) (Set.notMem_empty _))
    (TauCeti.hasHomotopyExtensionProperty_singleton (C := (F : Set X)) (Set.notMem_empty _))
    (hE.choose_spec.trans (homotopic_const_of_joined (hpcE.joined hE.choose e₀)))
    (hF.choose_spec.trans (homotopic_const_of_joined (hpcF.joined hF.choose f₀)))

/-- Existence form of `homotopyEquivWedgeSumOfNullhomotopicOfConnected`, producing basepoints
`e₀ ∈ E` and `f₀ ∈ F` automatically when `E` and `F` are connected and `E ⊓ F` is nonempty. -/
theorem exists_homotopyEquiv_wedgeSum_of_nullhomotopic_of_connected {E F : Subcomplex C}
    [ConnectedSpace E] [ConnectedSpace F] [Nonempty ↥(E ⊓ F)]
    (hE : (ContinuousMap.inclusion
        (SetLike.coe_subset_coe.2 (inf_le_left : E ⊓ F ≤ E))).Nullhomotopic)
    (hF : (ContinuousMap.inclusion
        (SetLike.coe_subset_coe.2 (inf_le_right : E ⊓ F ≤ F))).Nullhomotopic) :
    ∃ (e₀ : E) (f₀ : F), Nonempty (↥(E ⊔ F) ≃ₕ
      TauCeti.WedgeSum (Topology.Homotopy.TwoPointGluing.wedgeFinThree (A := ↥(E ⊓ F)) e₀ f₀)) := by
  obtain ⟨e₀⟩ := ‹ConnectedSpace E›.toNonempty
  obtain ⟨f₀⟩ := ‹ConnectedSpace F›.toNonempty
  exact ⟨e₀, f₀, ⟨homotopyEquivWedgeSumOfNullhomotopicOfConnected hE hF e₀ f₀⟩⟩

end SubcomplexGluing

section Witnesses

/-- Concrete `[Nontrivial]` two-point gluing witness: gluing `UnreducedSuspension Bool` (a copy of
`Circle`) and itself along `UnreducedSuspension Bool` via the poles is homotopy equivalent to the
three-fold wedge sum of `Circle` copies, hence nontrivial and not simply connected. -/
theorem twoPointGluing_bool_not_simplyConnectedSpace :
    Nontrivial (Topology.Homotopy.TwoPointGluing
      (TauCeti.UnreducedSuspension.north : TauCeti.UnreducedSuspension Bool)
      (TauCeti.UnreducedSuspension.north : TauCeti.UnreducedSuspension Bool) Bool) ∧
      ¬ SimplyConnectedSpace (Topology.Homotopy.TwoPointGluing
        (TauCeti.UnreducedSuspension.north : TauCeti.UnreducedSuspension Bool)
        (TauCeti.UnreducedSuspension.north : TauCeti.UnreducedSuspension Bool) Bool) := by
  let S1 := TauCeti.UnreducedSuspension Bool
  let eqv := Topology.Homotopy.TwoPointGluing.homotopyEquivWedgeSum (A := Bool)
    (TauCeti.UnreducedSuspension.hasHomotopyExtensionProperty_north Bool)
    (TauCeti.UnreducedSuspension.hasHomotopyExtensionProperty_north Bool)
  have hnsS1 : ¬ SimplyConnectedSpace S1 :=
    TauCeti.UnreducedSuspension.not_simplyConnectedSpace_bool.2
  let pt := Topology.Homotopy.TwoPointGluing.wedgeFinThree (A := Bool)
    (TauCeti.UnreducedSuspension.north : S1) (TauCeti.UnreducedSuspension.north : S1)
  have hnsW : ¬ SimplyConnectedSpace (TauCeti.WedgeSum pt) := by
    intro inst
    let _ := inst
    have hsubS1 : Subsingleton (FundamentalGroup S1 TauCeti.UnreducedSuspension.north) := by
      refine ⟨fun p q ↦ ?_⟩
      have hmap (r : FundamentalGroup S1 TauCeti.UnreducedSuspension.north) :
          FundamentalGroup.mapOfEq (TauCeti.WedgeSum.proj pt 0) (TauCeti.WedgeSum.proj_base 0)
            (FundamentalGroup.mapOfEq (TauCeti.WedgeSum.incl pt 0)
              (TauCeti.WedgeSum.incl_apply_self 0) r) = r :=
        FundamentalGroup.mapOfEq_mapOfEq_of_comp_eq_id (TauCeti.WedgeSum.proj pt 0)
          (TauCeti.WedgeSum.incl pt 0) (TauCeti.WedgeSum.incl_apply_self 0)
          (TauCeti.WedgeSum.proj_base 0) (TauCeti.WedgeSum.proj_comp_incl 0) r
      rw [← hmap p, ← hmap q, Subsingleton.elim (α := FundamentalGroup (TauCeti.WedgeSum pt)
        (TauCeti.WedgeSum.base pt))
        (FundamentalGroup.mapOfEq (TauCeti.WedgeSum.incl pt 0)
          (TauCeti.WedgeSum.incl_apply_self 0) p)
        (FundamentalGroup.mapOfEq (TauCeti.WedgeSum.incl pt 0)
          (TauCeti.WedgeSum.incl_apply_self 0) q)]
    exact hnsS1 (TauCeti.simplyConnectedSpace_of_subsingleton_fundamentalGroup
      TauCeti.UnreducedSuspension.north)
  refine ⟨⟨Topology.Homotopy.TwoPointGluing.inl _ _ Bool TauCeti.UnreducedSuspension.north,
      Topology.Homotopy.TwoPointGluing.inl _ _ Bool TauCeti.UnreducedSuspension.south,
      fun h ↦ TauCeti.UnreducedSuspension.north_ne_south
        (Topology.Homotopy.TwoPointGluing.inl_inj.1 h)⟩,
    fun h ↦ hnsW (eqv.simplyConnectedSpace_iff.1 h)⟩

private noncomputable def wedgeCircleSubI (s : Fin 2) :
    let _ := TauCeti.WedgeSum.circleCWComplex (S := Fin 2)
    ∀ n, Set (cell (univ : Set (TauCeti.WedgeSum fun _ : Fin 2 ↦ (1 : Circle))) n)
  | 0 => univ
  | 1 => {TauCeti.WedgeSum.circleCellOneEquiv.symm s}
  | _ + 2 => ∅

private noncomputable def wedgeCircleSubcomplex (s : Fin 2) :
    let _ := TauCeti.WedgeSum.circleCWComplex (S := Fin 2)
    Subcomplex (univ : Set (TauCeti.WedgeSum fun _ : Fin 2 ↦ (1 : Circle))) :=
  let _ := TauCeti.WedgeSum.circleCWComplex (S := Fin 2)
  let basePt : ∀ _ : Fin 2, Circle := fun _ ↦ 1
  let e := TauCeti.WedgeSum.circleCellOneEquiv.symm s
  have hbase_mem : TauCeti.WedgeSum.base basePt ∈
      closedCell (C := (univ : Set (TauCeti.WedgeSum basePt))) 1 e := by
    rw [TauCeti.WedgeSum.closedCell_one_circleCWComplex]; exact ⟨1, by simp [e, basePt]⟩
  Subcomplex.mk' (univ : Set (TauCeti.WedgeSum basePt))
    (closedCell (C := (univ : Set (TauCeti.WedgeSum basePt))) 1 e) (wedgeCircleSubI s)
    (fun n i ↦ by
      rcases n with _ | _ | k
      · intro w hw
        obtain rfl : w = TauCeti.WedgeSum.base basePt := by
          simpa [closedCell_zero_eq_singleton, TauCeti.WedgeSum.map_zero_circleCWComplex,
            basePt] using hw
        exact hbase_mem
      · have hi : i.val = e := i.property; rw [hi]
      · exact (TauCeti.WedgeSum.isEmpty_cell_circleCWComplex (by omega)).elim i.val)
    (by
      refine subset_antisymm (iUnion₂_subset fun n i ↦ ?_) ?_
      · rcases n with _ | _ | k
        · intro w hw
          obtain rfl : w = TauCeti.WedgeSum.base basePt := by
            simpa [openCell_zero_eq_singleton, TauCeti.WedgeSum.map_zero_circleCWComplex,
              basePt] using hw
          exact hbase_mem
        · have hi : i.val = e := i.property; rw [hi]; exact openCell_subset_closedCell 1 e
        · exact (TauCeti.WedgeSum.isEmpty_cell_circleCWComplex (by omega)).elim i.val
      · rw [TauCeti.WedgeSum.closedCell_one_circleCWComplex]
        intro w hw
        by_cases hbase : w = TauCeti.WedgeSum.base basePt
        · refine mem_iUnion₂.mpr ⟨0, ⟨default, trivial⟩, ?_⟩
          rw [openCell_zero_eq_singleton, mem_singleton_iff,
            TauCeti.WedgeSum.map_zero_circleCWComplex]
          exact hbase
        · refine mem_iUnion₂.mpr ⟨1, ⟨e, rfl⟩, ?_⟩
          rw [TauCeti.WedgeSum.openCell_one_circleCWComplex]
          simpa [e, basePt] using And.intro hw hbase)

/-- Concrete `[Nontrivial]` CW subcomplex gluing witness on the wedge of two circles
`W = WedgeSum fun _ : Fin 2 ↦ (1 : Circle)`: the two distinct `1`-circle subcomplexes `E` and `F`
cover `W`, intersect in the single `0`-cell `{base}`, and satisfy
`exists_homotopyEquiv_wedgeSum_of_nullhomotopic_of_connected`. -/
theorem wedgeCircles_fin_two_subcomplex_gluing_witness :
    let W := TauCeti.WedgeSum fun _ : Fin 2 ↦ (1 : Circle)
    let _ := TauCeti.WedgeSum.circleCWComplex (S := Fin 2)
    ∃ E F : Subcomplex (univ : Set W),
      E ≠ F ∧ (E ⊔ F : Set W) = univ ∧ Nonempty ↥(E ⊓ F) ∧
        ConnectedSpace E ∧ ConnectedSpace F ∧
        ∃ (e₀ : E) (f₀ : F), Nonempty (↥(E ⊔ F) ≃ₕ
          TauCeti.WedgeSum
            (Topology.Homotopy.TwoPointGluing.wedgeFinThree (A := ↥(E ⊓ F)) e₀ f₀)) := by
  let W := TauCeti.WedgeSum fun _ : Fin 2 ↦ (1 : Circle)
  let _ := TauCeti.WedgeSum.circleCWComplex (S := Fin 2)
  let basePt : ∀ _ : Fin 2, Circle := fun _ ↦ 1
  let E := wedgeCircleSubcomplex 0
  let F := wedgeCircleSubcomplex 1
  have hSub (s : Fin 2) :
      (wedgeCircleSubcomplex s : Set W) = range (TauCeti.WedgeSum.incl basePt s) := by
    rw [wedgeCircleSubcomplex, Subcomplex.coe_mk', TauCeti.WedgeSum.closedCell_one_circleCWComplex]
    simp [basePt]
  have hE_eq : (E : Set W) = range (TauCeti.WedgeSum.incl basePt 0) := hSub 0
  have hF_eq : (F : Set W) = range (TauCeti.WedgeSum.incl basePt 1) := hSub 1
  have hne : E ≠ F := by
    intro h
    have hx : TauCeti.WedgeSum.incl basePt 0 (-1) ∈ (F : Set W) := by
      rw [← h, hE_eq]; exact mem_range_self (-1)
    rw [hF_eq] at hx; obtain ⟨c, hc⟩ := hx
    rcases TauCeti.WedgeSum.incl_eq_incl_iff.1 hc with ⟨-, h0⟩ | hpair
    · exact (by norm_num : (-1 : ℂ) ≠ 1) (congrArg Subtype.val h0)
    · simp at hpair
  have hsup : (E ⊔ F : Set W) = univ := by
    ext w; simp only [mem_union, mem_univ, iff_true, hE_eq, hF_eq]
    induction w using TauCeti.WedgeSum.ind with
    | base => exact Or.inl ⟨1, TauCeti.WedgeSum.incl_apply_self 0⟩
    | incl i z =>
      fin_cases i
      · exact Or.inl ⟨z, rfl⟩
      · exact Or.inr ⟨z, rfl⟩
  have hbase_mem : TauCeti.WedgeSum.base basePt ∈ (E ⊓ F : Set W) :=
    ⟨hE_eq ▸ ⟨1, TauCeti.WedgeSum.incl_apply_self 0⟩,
     hF_eq ▸ ⟨1, TauCeti.WedgeSum.incl_apply_self 1⟩⟩
  have hinf_sub : Subsingleton ↥(E ⊓ F) := by
    refine ⟨fun a b ↦ Subtype.ext ?_⟩
    have ha (w : W) (hw : w ∈ (E ⊓ F : Set W)) : w = TauCeti.WedgeSum.base basePt := by
      obtain ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ := And.intro (hE_eq ▸ hw.1) (hF_eq ▸ hw.2)
      rcases TauCeti.WedgeSum.incl_eq_incl_iff.1 (hc.trans hd.symm) with ⟨h1, _⟩ | hpair
      · rw [← hc, h1, TauCeti.WedgeSum.incl_apply_self]
      · simp at hpair
    exact (ha a.val a.property).trans (ha b.val b.property).symm
  have hcE : ConnectedSpace E := isConnected_iff_connectedSpace.1 <| by
    simpa [hE_eq] using isConnected_range (TauCeti.WedgeSum.incl basePt 0).continuous
  have hcF : ConnectedSpace F := isConnected_iff_connectedSpace.1 <| by
    simpa [hF_eq] using isConnected_range (TauCeti.WedgeSum.incl basePt 1).continuous
  have hneInf : Nonempty ↥(E ⊓ F) := ⟨⟨_, hbase_mem⟩⟩
  have hnull (S : Subcomplex (univ : Set W)) (hS : E ⊓ F ≤ S) (hs : _ ∈ S) :
      (ContinuousMap.inclusion (SetLike.coe_subset_coe.2 hS)).Nullhomotopic :=
    ⟨⟨_, hs⟩, ⟨⟨⟨fun _ ↦ ⟨_, hs⟩, continuous_const⟩,
      fun a ↦ by obtain rfl : a = ⟨_, hbase_mem⟩ := Subsingleton.elim _ _; rfl, fun _ ↦ rfl⟩⟩⟩
  exact ⟨E, F, hne, hsup, hneInf, hcE, hcF,
    exists_homotopyEquiv_wedgeSum_of_nullhomotopic_of_connected
      (hnull E inf_le_left hbase_mem.1) (hnull F inf_le_right hbase_mem.2)⟩

end Witnesses

end Topology.CWComplex

end
