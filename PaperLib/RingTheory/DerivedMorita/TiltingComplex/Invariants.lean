module

public import PaperLib.RingTheory.Morita.TiltingComplex.Defs
public import TauCeti.CategoryTheory.GrothendieckGroup.BoundedHomotopy.Basic

import PaperLib.RingTheory.DerivedMorita.TiltingComplex.Morita
import TauCeti.Algebra.Homology.Semisimple

/-!
# Derived Morita Invariants, Division-Ring Rigidity, and Concrete Witnesses

We prove projective Grothendieck group invariance (`SplitK0` and `ExactK0`), central-idempotent
connectedness invariance (`not_isDerivedMoritaEquivalent_of_nontrivial_center_idempotent` and
`not_isDerivedMoritaEquivalent_prod`), unconditional division-ring derived Morita rigidity
(`tfae_divisionRing_derivedMorita`), and concrete positive and negative separation witnesses over
`ℤ`, `ℝ`, `ℂ`, and `ℍ[ℝ]`.

## Main declarations

* `TauCeti.splitToExactProjectiveK0Equiv`,
  `PaperLib.RingTheory.Morita.DerivedMoritaEquivalence.splitK0Equiv`,
  `PaperLib.RingTheory.Morita.DerivedMoritaEquivalence.exactK0Equiv`,
  `PaperLib.RingTheory.Morita.IsDerivedMoritaEquivalent.nonempty_splitK0Equiv`,
  `PaperLib.RingTheory.Morita.IsDerivedMoritaEquivalent.nonempty_exactK0Equiv`: projective `K₀`
  invariance.
* `TauCeti.not_isDerivedMoritaEquivalent_of_nontrivial_center_idempotent`,
  `TauCeti.not_isDerivedMoritaEquivalent_prod`: central-idempotent connectedness invariance.
* `PaperLib.RingTheory.Morita.DerivedMoritaEquivalence.nonempty_algEquiv_of_divisionRing`,
  `PaperLib.RingTheory.Morita.DerivedMoritaEquivalence.toAlgEquivOfDivisionRing`,
  `TauCeti.isDerivedMoritaEquivalent_iff_nonempty_algEquiv_of_divisionRing`,
  `TauCeti.isDerivedMoritaEquivalent_iff_isMoritaEquivalent_of_divisionRing`,
  `TauCeti.tfae_divisionRing_derivedMorita`: unconditional division-ring derived Morita rigidity.
* `TauCeti.not_isDerivedMoritaEquivalent_int_prod_int`,
  `TauCeti.isDerivedMoritaEquivalent_matrix_two_real`,
  `TauCeti.not_isDerivedMoritaEquivalent_real_complex`,
  `TauCeti.not_isDerivedMoritaEquivalent_real_quaternion`: concrete separation witnesses.

## References

* Yanbo Li, Zeren Zheng, *Derivations and Hochschild cohomology of zigzag algebras*,
  arXiv:2303.00349 (2023) (source licensed under CC BY 4.0).
-/

public section

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
  CategoryTheory.Pretriangulated CategoryTheory.Triangulated ZeroObject
open scoped ModuleCat.Algebra Quaternion

universe w u u'

/-! ### 1. Grothendieck Group Invariance, Central Connectedness, and Division-Ring Rigidity -/

namespace TauCeti
open PaperLib.RingTheory.Morita
section GrothendieckGroupInvariance

/-- Canonical abelian group isomorphism `SplitK0 (proj-A) ≃+ ExactK0 (proj-A)` deduced from
`finiteProjectiveModulesExactStructure_eq_split`. -/
@[expose] noncomputable def splitToExactProjectiveK0Equiv (A : Type u) [Ring A] :
    SplitK0.{u} (finiteProjectiveModules A).FullSubcategory ≃+
      ExactK0.{u} (finiteProjectiveModulesExactStructure A) :=
  ExactK0.fromSplitEquiv.{u} fun {S} hS ↦ by
    rwa [finiteProjectiveModulesExactStructure_eq_split, ExactStructure.split_conflation] at hS

theorem splitToExactProjectiveK0Equiv_def (A : Type u) [Ring A] :
    splitToExactProjectiveK0Equiv A = ExactK0.fromSplitEquiv.{u} (fun {S} hS ↦ by
      rwa [finiteProjectiveModulesExactStructure_eq_split,
        ExactStructure.split_conflation] at hS) := rfl

@[simp, grind =] theorem splitToExactProjectiveK0Equiv_of {A : Type u} [Ring A]
    (P : (finiteProjectiveModules A).FullSubcategory) :
    splitToExactProjectiveK0Equiv A (SplitK0.of P) = ExactK0.of P := by
  rw [splitToExactProjectiveK0Equiv_def, ExactK0.fromSplitEquiv_apply, ExactK0.fromSplit_of]

@[simp, grind =] theorem splitToExactProjectiveK0Equiv_symm_of {A : Type u} [Ring A]
    (P : (finiteProjectiveModules A).FullSubcategory) :
    (splitToExactProjectiveK0Equiv A).symm (ExactK0.of P) = SplitK0.of P := by
  rw [splitToExactProjectiveK0Equiv_def, ExactK0.fromSplitEquiv_symm_of]
end GrothendieckGroupInvariance
end TauCeti

namespace PaperLib.RingTheory.Morita
open TauCeti
section GrothendieckGroupInvariance

namespace DerivedMoritaEquivalence
variable {R : Type w} [CommSemiring R] {A : Type u} [Ring A] [Algebra R A]
  {B : Type u'} [Ring B] [Algebra R B]

/-- **Grothendieck Group Invariance (`SplitK0`)**: `E : DerivedMoritaEquivalence R A B` induces
`SplitK0 (proj-A) ≃+ SplitK0 (proj-B)` via Euler characteristic and `TriangulatedK0.mapEquiv`. -/
@[expose] noncomputable def splitK0Equiv (E : DerivedMoritaEquivalence R A B) :
    SplitK0.{u} (finiteProjectiveModules A).FullSubcategory ≃+
      SplitK0.{u'} (finiteProjectiveModules B).FullSubcategory :=
  (SplitK0.boundedHomotopyEquiv.{u} (finiteProjectiveModules A).FullSubcategory).trans
    ((TriangulatedK0.mapEquiv.{u, u'} E.eqv).trans
      (SplitK0.boundedHomotopyEquiv.{u'} (finiteProjectiveModules B).FullSubcategory).symm)

theorem splitK0Equiv_def (E : DerivedMoritaEquivalence R A B) :
    E.splitK0Equiv =
      (SplitK0.boundedHomotopyEquiv.{u} (finiteProjectiveModules A).FullSubcategory).trans
        ((TriangulatedK0.mapEquiv.{u, u'} E.eqv).trans
          (SplitK0.boundedHomotopyEquiv.{u'} (finiteProjectiveModules B).FullSubcategory).symm) :=
  rfl

@[simp, grind =] theorem splitK0Equiv_of (E : DerivedMoritaEquivalence R A B)
    (P : (finiteProjectiveModules A).FullSubcategory) :
    E.splitK0Equiv (SplitK0.of P) =
      (SplitK0.boundedHomotopyEquiv.{u'} (finiteProjectiveModules B).FullSubcategory).symm
        (TriangulatedK0.of (E.eqv.functor.obj ((HomotopyCategory.Bounded.singleFunctor
          (finiteProjectiveModules A).FullSubcategory 0).obj P))) := by
  rw [splitK0Equiv_def, AddEquiv.trans_apply, AddEquiv.trans_apply,
    SplitK0.boundedHomotopyEquiv_of, TriangulatedK0.mapEquiv_of]

/-- **Grothendieck Group Invariance (`ExactK0`)**: `E : DerivedMoritaEquivalence R A B` induces
`ExactK0 (proj-A) ≃+ ExactK0 (proj-B)`. -/
@[expose] noncomputable def exactK0Equiv (E : DerivedMoritaEquivalence R A B) :
    ExactK0.{u} (finiteProjectiveModulesExactStructure A) ≃+
      ExactK0.{u'} (finiteProjectiveModulesExactStructure B) :=
  (splitToExactProjectiveK0Equiv A).symm.trans (E.splitK0Equiv.trans
    (splitToExactProjectiveK0Equiv B))

theorem exactK0Equiv_def (E : DerivedMoritaEquivalence R A B) :
    E.exactK0Equiv = (splitToExactProjectiveK0Equiv A).symm.trans
      (E.splitK0Equiv.trans (splitToExactProjectiveK0Equiv B)) := rfl
end DerivedMoritaEquivalence

namespace IsDerivedMoritaEquivalent
variable {R : Type w} [CommSemiring R] {A : Type u} [Ring A] [Algebra R A]
  {B : Type u'} [Ring B] [Algebra R B]

/-- Derived Morita equivalent algebras have isomorphic split projective Grothendieck groups. -/
theorem nonempty_splitK0Equiv (h : IsDerivedMoritaEquivalent R A B) :
    Nonempty (SplitK0.{u} (finiteProjectiveModules A).FullSubcategory ≃+
      SplitK0.{u'} (finiteProjectiveModules B).FullSubcategory) :=
  h.map DerivedMoritaEquivalence.splitK0Equiv

/-- Derived Morita equivalent algebras have isomorphic exact projective Grothendieck groups. -/
theorem nonempty_exactK0Equiv (h : IsDerivedMoritaEquivalent R A B) :
    Nonempty (ExactK0.{u} (finiteProjectiveModulesExactStructure A) ≃+
      ExactK0.{u'} (finiteProjectiveModulesExactStructure B)) :=
  h.map DerivedMoritaEquivalence.exactK0Equiv
end IsDerivedMoritaEquivalent
end GrothendieckGroupInvariance
end PaperLib.RingTheory.Morita

namespace TauCeti
open PaperLib.RingTheory.Morita
section CentralConnectedness
private instance instCommShiftOneSubCatCenter {T : Type*} [Category* T] [Preadditive T]
    [HasShift T ℤ] [∀ n : ℤ, (shiftFunctor T n).Additive]
    (ε : CatCenter T) [NatTrans.CommShift ε.asHom ℤ] :
    NatTrans.CommShift ((1 - ε : CatCenter T).asHom) ℤ where
  shift_comm n := by
    ext X; have hε := ε.asHom.shift_app_comm n X
    change ((𝟭 T).commShiftIso n).hom.app X ≫ (shiftFunctor T n).map (𝟙 X - ε.app X) =
      (𝟙 (X⟦n⟧) - ε.app (X⟦n⟧)) ≫ ((𝟭 T).commShiftIso n).hom.app X
    rw [(shiftFunctor T n).map_sub, (shiftFunctor T n).map_id, Preadditive.comp_sub,
      Preadditive.sub_comp, hε]; simp

private lemma eq_zero_of_commShift_idempotent_boundedProjective {A : Type u} [Ring A]
    (ε : CatCenter (HomotopyCategory.Bounded (finiteProjectiveModules A).FullSubcategory))
    (hIdem : IsIdempotentElem ε) [NatTrans.CommShift ε.asHom ℤ]
    (hc : boundedProjectiveCatCenterToCenterRingHom A ε = 0) : ε = 0 := by
  let S₀ := HomotopyCategory.Bounded.singleFunctor (finiteProjectiveModules A).FullSubcategory 0
  have hp : S₀.pullbackCatCenterRingHom ε = 0 := (finiteProjectiveCatCenterRingEquiv A).injective
    ((boundedProjectiveCatCenterToCenterRingHom_def A ε).symm.trans (hc.trans (map_zero _).symm))
  have happ0 : ε.app (boundedProjectiveRegularGenerator A) = 0 := by
    rw [boundedProjectiveRegularGenerator_def, ← S₀.map_pullbackCatCenterRingHom_app ε, hp]
    exact S₀.map_zero _ _
  have : (ObjectProperty.singleton (boundedProjectiveRegularGenerator A)).Nonempty :=
    ⟨_, (ObjectProperty.singleton_iff _ _).mpr rfl⟩
  have hGen := (isTilting_boundedProjectiveRegularGenerator A).generates
  rw [ObjectProperty.isClassicalTriangulatedGenerator_iff] at hGen
  refine CatCenter.ext _ _ fun Y ↦ CatCenter.app_eq_zero_of_triangEnvelope
    (P := ObjectProperty.singleton (boundedProjectiveRegularGenerator A)) hIdem
    (fun X hX ↦ by obtain rfl := (ObjectProperty.singleton_iff _ X).mp hX; exact happ0)
    (by rw [hGen]; trivial)

/-- **Central Idempotent Connectedness Invariance**: if `B` admits a nontrivial central idempotent
`e ∈ Z(B) \ {0, 1}` while every idempotent of `Z(A)` is `0` or `1`, then
`¬ IsDerivedMoritaEquivalent R A B`. -/
theorem not_isDerivedMoritaEquivalent_of_nontrivial_center_idempotent
    {R : Type w} [CommSemiring R] {A : Type u} [Ring A] [Algebra R A]
    {B : Type u'} [Ring B] [Algebra R B]
    (hA : ∀ c : Subring.center A, IsIdempotentElem c → c = 0 ∨ c = 1)
    {e : Subring.center B} (he : IsIdempotentElem e) (he0 : e ≠ 0) (he1 : e ≠ 1) :
    ¬ IsDerivedMoritaEquivalent R A B := by
  rintro ⟨E⟩; let σe := centerToBoundedProjectiveCatCenterRingHom B e
  have hσ_ne0 : σe ≠ 0 := fun h0 ↦
    he0 (centerToBoundedProjectiveCatCenterRingHom_injective B (h0.trans (map_zero _).symm))
  have hσ_ne1 : σe ≠ 1 := fun h1 ↦
    he1 (centerToBoundedProjectiveCatCenterRingHom_injective B (h1.trans (map_one _).symm))
  let ε := E.eqv.symm.catCenterRingEquiv σe
  have hε_idem : IsIdempotentElem ε := (E.eqv.symm.isIdempotentElem_catCenterRingEquiv_iff σe).mpr
    (he.map (centerToBoundedProjectiveCatCenterRingHom B))
  have : NatTrans.CommShift ε.asHom ℤ :=
    (E.eqv.symm.commShift_catCenterRingEquiv_iff σe).mpr inferInstance
  rcases hA _ (hε_idem.map (boundedProjectiveCatCenterToCenterRingHom A)) with hc0 | hc1
  · exact hσ_ne0 (E.eqv.symm.catCenterRingEquiv.injective
      ((eq_zero_of_commShift_idempotent_boundedProjective ε hε_idem hc0).trans (map_zero _).symm))
  · have h1_c : boundedProjectiveCatCenterToCenterRingHom A (1 - ε) = 0 := by
      rw [map_sub, map_one, hc1, sub_self]
    have hε1 := (sub_eq_zero.mp
      (eq_zero_of_commShift_idempotent_boundedProjective (1 - ε) hε_idem.one_sub h1_c)).symm
    exact hσ_ne1 (E.eqv.symm.catCenterRingEquiv.injective (hε1.trans (map_one _).symm))

/-- Product specialization of central connectedness invariance: if `Z(A)` has only trivial
idempotents and `B₁, B₂` are nontrivial `R`-algebras, then
`¬ IsDerivedMoritaEquivalent R A (B₁ × B₂)`. -/
theorem not_isDerivedMoritaEquivalent_prod
    {R : Type w} [CommSemiring R] {A : Type u} [Ring A] [Algebra R A]
    {B₁ B₂ : Type u'} [Ring B₁] [Algebra R B₁] [Nontrivial B₁]
    [Ring B₂] [Algebra R B₂] [Nontrivial B₂]
    (hA : ∀ c : Subring.center A, IsIdempotentElem c → c = 0 ∨ c = 1) :
    ¬ IsDerivedMoritaEquivalent R A (B₁ × B₂) :=
  not_isDerivedMoritaEquivalent_of_nontrivial_center_idempotent hA
    (isIdempotentElem_prodFstCenterElem B₁ B₂)
    (fun h0 ↦ one_ne_zero (congrArg (fun z : Subring.center (B₁ × B₂) ↦ z.val.1) h0))
    (fun h1 ↦ zero_ne_one (congrArg (fun z : Subring.center (B₁ × B₂) ↦ z.val.2) h1))
end CentralConnectedness

section DivisionRingRigidity
private lemma exists_linearMap_apply_eq_of_divisionRing {E : Type u'} [DivisionRing E]
    {V W : Type u'} [AddCommGroup V] [Module E V] [AddCommGroup W] [Module E W]
    {v₀ : V} (hv₀ : v₀ ≠ 0) (w₀ : W) : ∃ φ : V →ₗ[E] W, φ v₀ = w₀ := by
  let g : E →ₗ[E] V := LinearMap.toSpanSingleton E V v₀
  have hg_inj : Function.Injective g := fun a b hab ↦
    sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, sub_eq_zero]; exact hab)).resolve_right hv₀)
  obtain ⟨r, hr⟩ := IsSemisimpleModule.extension_property g hg_inj LinearMap.id
  refine ⟨(LinearMap.toSpanSingleton E W w₀).comp r, ?_⟩
  have hrv : r (g 1) = 1 := LinearMap.congr_fun hr 1
  rw [show g 1 = v₀ from one_smul E v₀] at hrv; simp [hrv]

private lemma single_degree_of_isPretilting_zero_diff {E : Type u'} [DivisionRing E]
    (L : CochainComplex (ModuleCat.{u'} E) ℤ) (hd : ∀ i j : ℤ, L.d i j = 0)
    (hPre : IsPretilting ((HomotopyCategory.quotient (ModuleCat.{u'} E) (.up ℤ)).obj L))
    {m₀ m₁ : ℤ} (hm : m₀ ≠ m₁) (h0 : ¬ IsZero (L.X m₀)) : IsZero (L.X m₁) := by
  by_contra h1
  have : Nontrivial (L.X m₀) := by
    by_contra hsub; have := not_nontrivial_iff_subsingleton.mp hsub
    exact h0 (ModuleCat.isZero_of_subsingleton _)
  have : Nontrivial (L.X m₁) := by
    by_contra hsub; have := not_nontrivial_iff_subsingleton.mp hsub
    exact h1 (ModuleCat.isZero_of_subsingleton _)
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : L.X m₀); obtain ⟨w₀, hw₀⟩ := exists_ne (0 : L.X m₁)
  obtain ⟨φ_lin, hφv⟩ := exists_linearMap_apply_eq_of_divisionRing (E := E) hv₀ w₀
  let n : ℤ := m₁ - m₀; have hn : n ≠ 0 := sub_ne_zero.mpr hm.symm
  let eShift : (L⟦n⟧).X m₀ ≅ L.X m₁ := L.shiftFunctorObjXIso n m₀ m₁ (by omega)
  let α : L ⟶ L⟦n⟧ :=
    { f := fun i ↦ if hi : i = m₀ then
          eqToHom (congrArg L.X hi) ≫ ModuleCat.ofHom φ_lin ≫ eShift.inv ≫
            eqToHom (congrArg (L⟦n⟧).X hi.symm) else 0
      comm' := fun i j _ ↦ by
        have hdS : (L⟦n⟧).d i j = 0 := by simp [CochainComplex.shiftFunctor_obj_d', hd]
        rw [hd i j, hdS, comp_zero, zero_comp] }
  let Q₀ := HomotopyCategory.quotient (ModuleCat.{u'} E) (.up ℤ)
  have hα_zero : Q₀.map α = 0 := by
    have hmap := hPre n hn (Q₀.map α ≫ (Q₀.commShiftIso n).hom.app L)
    rwa [← cancel_mono ((Q₀.commShiftIso n).hom.app L), zero_comp]
  have H := HomotopyCategory.homotopyOfEq α 0 (hα_zero.trans (Q₀.map_zero _ _).symm)
  have hc := H.comm m₀
  have hd_next : dNext m₀ H.hom = 0 := by
    rw [dNext_eq H.hom (show (ComplexShape.up ℤ).Rel m₀ (m₀ + 1) by simp), hd, zero_comp]
  have hprev_d : prevD m₀ H.hom = 0 := by
    rw [prevD_eq H.hom (show (ComplexShape.up ℤ).Rel (m₀ - 1) m₀ by simp)]
    have hdS : (L⟦n⟧).d (m₀ - 1) m₀ = 0 := by simp [CochainComplex.shiftFunctor_obj_d', hd]
    rw [hdS, comp_zero]
  rw [hd_next, hprev_d, add_zero, zero_add, HomologicalComplex.zero_f_apply] at hc
  have hαm0 : α.f m₀ = ModuleCat.ofHom φ_lin ≫ eShift.inv := by simp [α]
  rw [hαm0, ← zero_comp (f := eShift.inv), cancel_mono] at hc
  exact hw₀ (hφv.symm.trans (DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp hc) v₀))

private noncomputable def zeroDiffIsoSingle {C : Type*} [Category* C] [Preadditive C]
    [HasZeroObject C] (L : CochainComplex C ℤ) (hd : ∀ i j : ℤ, L.d i j = 0)
    (m₀ : ℤ) (hm : ∀ m : ℤ, m ≠ m₀ → IsZero (L.X m)) :
    L ≅ (CochainComplex.singleFunctor C m₀).obj (L.X m₀) := by
  classical
  exact HomologicalComplex.Hom.isoOfComponents
    (fun i ↦ if hi : i = m₀ then
        eqToIso (congrArg L.X hi) ≪≫
          (HomologicalComplex.singleObjXSelf (.up ℤ) m₀ (L.X m₀)).symm ≪≫
          eqToIso (congrArg ((CochainComplex.singleFunctor C m₀).obj (L.X m₀)).X hi.symm)
      else (hm i hi).iso (HomologicalComplex.isZero_single_obj_X (.up ℤ) m₀ (L.X m₀) i hi))
    fun i j _ ↦ by rw [hd i j, CochainComplex.singleFunctor_obj_d, comp_zero, zero_comp]

private lemma span_singleton_eq_top_of_domain_end {E : Type u'} [DivisionRing E]
    {W : Type u'} [AddCommGroup W] [Module E W]
    [IsDomain (CategoryTheory.End (ModuleCat.of E W))] {w₀ : W} (hw₀ : w₀ ≠ 0) :
    Submodule.span E {w₀} = ⊤ := by
  by_contra hne; set P : Submodule E W := Submodule.span E {w₀}
  obtain ⟨C, hPC⟩ := P.exists_isCompl
  obtain ⟨c₀, hc₀_mem, hc₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (fun hC : C = ⊥ ↦ hne (by simpa [P, hC] using hPC.sup_eq_top))
  let πP : W →ₗ[E] W := P.projection C hPC; let πC : W →ₗ[E] W := C.projection P hPC.symm
  let eP : CategoryTheory.End (ModuleCat.of E W) := .of (ModuleCat.ofHom πP)
  let eC : CategoryTheory.End (ModuleCat.of E W) := .of (ModuleCat.ofHom πC)
  have heP_ne : eP ≠ 0 := fun h0 ↦ hw₀ (by
    have hw : πP w₀ = 0 := congr(($h0).asHom w₀)
    rwa [Submodule.projection_apply_of_mem_left hPC (Submodule.mem_span_singleton_self w₀)] at hw)
  have heC_ne : eC ≠ 0 := fun h0 ↦ hc₀_ne (by
    have hc : πC c₀ = 0 := congr(($h0).asHom c₀)
    rwa [Submodule.projection_apply_of_mem_left hPC.symm hc₀_mem] at hc)
  exact mul_ne_zero heC_ne heP_ne (by
    ext x; exact Submodule.projection_apply_of_mem_right hPC.symm
      (Submodule.projection_apply_mem hPC x))

end DivisionRingRigidity
end TauCeti

namespace PaperLib.RingTheory.Morita
open TauCeti
section DivisionRingRigidity
namespace DerivedMoritaEquivalence
variable {R : Type w} [CommSemiring R] {D : Type u} [DivisionRing D] [Algebra R D]
  {E : Type u'} [DivisionRing E] [Algebra R E]

/-- **Division-Ring Derived Morita Rigidity**: an `R`-linear derived Morita equivalence between two
division rings `D` and `E` over any commutative semiring `R` implies `Nonempty (D ≃ₐ[R] E)`. -/
theorem nonempty_algEquiv_of_divisionRing (F : DerivedMoritaEquivalence R D E) :
    Nonempty (D ≃ₐ[R] E) := by
  let T := F.tiltingObj; have hT_pre : IsPretilting T := F.isTilting_tiltingObj.isPretilting
  let φD : D ≃ₐ[R] (End T)ᵐᵒᵖ := F.endOpAlgEquiv
  have : Nontrivial (End T) := (φD.toEquiv.trans MulOpposite.opEquiv.symm).symm.nontrivial
  have hT_nz : ¬ IsZero T := fun h0 ↦
    let ⟨g₁, g₂, hne⟩ := exists_pair_ne (End T)
    hne (End.ext (h0.eq_of_src g₁.asHom g₂.asHom))
  let Emb := (finiteProjectiveModules E).ι.mapHomotopyCategoryBounded ⋙
    HomotopyCategory.Bounded.ι (ModuleCat.{u'} E)
  have : Emb.Full := Functor.Full.of_iso
    (finiteProjectiveModules E).ι.mapHomotopyCategoryBoundedCompι.symm
  have : Emb.Faithful := Functor.Faithful.of_iso
    (finiteProjectiveModules E).ι.mapHomotopyCategoryBoundedCompι.symm
  have : Emb.Additive := inferInstance; have : Emb.Linear R := inferInstance
  have : Emb.CommShift ℤ := inferInstance
  let Q₀ := HomotopyCategory.quotient (ModuleCat.{u'} E) (.up ℤ)
  let K := ((finiteProjectiveModules E).ι.mapHomologicalComplex (.up ℤ)).obj
    (HomotopyCategory.Bounded.rep T)
  let eKT : Q₀.obj K ≅ Emb.obj T :=
    (((finiteProjectiveModules E).ι.mapHomotopyCategoryFactors (.up ℤ)).symm.app _) ≪≫
      ((finiteProjectiveModules E).ι.mapHomotopyCategory (.up ℤ)).mapIso
        (eqToIso (HomotopyCategory.Bounded.quotient_obj_rep T)) ≪≫
      (finiteProjectiveModules E).ι.mapHomotopyCategoryBoundedCompι.symm.app T
  obtain ⟨L, hdL, ⟨heqv⟩⟩ := K.exists_homotopyEquiv_d_eq_zero
  let eLT : Q₀.obj L ≅ Emb.obj T := (HomotopyCategory.isoOfHomotopyEquiv heqv).symm ≪≫ eKT
  have hL_pre : IsPretilting (Q₀.obj L) :=
    (isPretilting_iff_of_iso eLT).mpr ((isPretilting_map_iff Emb T).mpr hT_pre)
  have hL_nz : ¬ ∀ m : ℤ, IsZero (L.X m) := fun hall ↦ hT_nz
    (IsZero.of_full_of_faithful_of_isZero Emb T ((Q₀.map_isZero
      ((IsZero.iff_id_eq_zero L).mpr (HomologicalComplex.hom_ext _ _ fun m ↦
        (hall m).eq_of_src _ _))).of_iso eLT.symm))
  push Not at hL_nz; obtain ⟨m₀, hm₀_nz⟩ := hL_nz
  have hm_other : ∀ m : ℤ, m ≠ m₀ → IsZero (L.X m) := fun m hm ↦
    single_degree_of_isPretilting_zero_diff L hdL hL_pre hm.symm hm₀_nz
  let V : ModuleCat.{u'} E := L.X m₀
  let Sm₀ := HomotopyCategory.singleFunctor (ModuleCat.{u'} E) m₀
  let eSingle : Emb.obj T ≅ Sm₀.obj V :=
    eLT.symm ≪≫ Q₀.mapIso (zeroDiffIsoSingle L hdL m₀ hm_other) ≪≫
      (HomotopyCategory.singleFunctorPostcompQuotientIso (ModuleCat.{u'} E) m₀).symm.app V
  let eEndEmb := AlgEquiv.ofBijective (Emb.mapEndAlgHom R T)
    ((Emb.mapEndAlgHom_bijective_iff R T).mpr ⟨Emb.map_injective, Emb.map_surjective⟩)
  let eEndSm₀ := AlgEquiv.ofBijective (Sm₀.mapEndAlgHom R V)
    ((Sm₀.mapEndAlgHom_bijective_iff R V).mpr ⟨HomotopyCategory.singleFunctor_map_injective m₀,
      HomotopyCategory.singleFunctor_map_surjective m₀⟩)
  let Φ : Dᵐᵒᵖ ≃ₐ[R] End V := ((AlgEquiv.op φD).trans (AlgEquiv.opOp R (End T)).symm).trans
    ((eEndEmb.trans (eSingle.conjAlgEquiv R)).trans eEndSm₀.symm)
  have : IsDomain (End V) := Function.Injective.isDomain Φ.symm.toRingHom Φ.symm.injective
  have : Nontrivial V := by
    by_contra hsub; have := not_nontrivial_iff_subsingleton.mp hsub
    exact hm₀_nz (ModuleCat.isZero_of_subsingleton _)
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  have hspan : Submodule.span E {v₀} = ⊤ :=
    span_singleton_eq_top_of_domain_end (E := E) (W := V) hv₀
  let flin : E →ₗ[E] V := LinearMap.toSpanSingleton E V v₀
  have hbij : Function.Bijective flin := ⟨fun x₁ x₂ h ↦ sub_eq_zero.mp
      ((smul_eq_zero.mp (by rw [sub_smul, sub_eq_zero]; exact h)).resolve_right hv₀),
    fun v ↦ Submodule.mem_span_singleton.mp (hspan ▸ Submodule.mem_top)⟩
  let isoV : ModuleCat.of E E ≅ V := (LinearEquiv.ofBijective flin hbij).toModuleIso
  exact ⟨AlgEquiv.unop (Φ.trans ((ModuleCat.regularEndAlgEquiv R E).trans
    (ModuleCat.endCongrAlgEquiv R isoV)).symm)⟩

/-- Choice-extracted `R`-algebra isomorphism `D ≃ₐ[R] E` from a derived Morita equivalence between
division rings `D` and `E` over a commutative semiring `R`. -/
noncomputable def toAlgEquivOfDivisionRing (F : DerivedMoritaEquivalence R D E) : D ≃ₐ[R] E :=
  Classical.choice F.nonempty_algEquiv_of_divisionRing
end DerivedMoritaEquivalence
end DivisionRingRigidity
end PaperLib.RingTheory.Morita

namespace TauCeti
open PaperLib.RingTheory.Morita
section DivisionRingRigidity

/-- **Division-Ring Derived Morita Rigidity** (`iff` with `Nonempty (D ≃ₐ[R] E)`). -/
@[simp, grind =] theorem isDerivedMoritaEquivalent_iff_nonempty_algEquiv_of_divisionRing
    {R : Type w} [CommSemiring R] {D : Type u} [DivisionRing D] [Algebra R D]
    {E : Type u'} [DivisionRing E] [Algebra R E] :
    IsDerivedMoritaEquivalent R D E ↔ Nonempty (D ≃ₐ[R] E) :=
  ⟨fun ⟨F⟩ ↦ F.nonempty_algEquiv_of_divisionRing,
   fun ⟨f⟩ ↦ IsDerivedMoritaEquivalent.of_algEquiv f⟩

/-- Over any commutative semiring `R`, two division rings `D` and `E` are derived Morita equivalent
over `R` if and only if they are classically Morita equivalent over `R`. -/
theorem isDerivedMoritaEquivalent_iff_isMoritaEquivalent_of_divisionRing
    {R : Type w} [CommSemiring R] {D : Type u} [DivisionRing D] [Algebra R D]
    {E : Type u'} [DivisionRing E] [Algebra R E] :
    IsDerivedMoritaEquivalent R D E ↔ IsMoritaEquivalent R D E :=
  isDerivedMoritaEquivalent_iff_nonempty_algEquiv_of_divisionRing.trans
    isMoritaEquivalent_iff_nonempty_algEquiv_of_divisionRing.symm

/-- **Three-Way Division-Ring Derived Morita Rigidity (`List.TFAE`)**. -/
theorem tfae_divisionRing_derivedMorita
    (R : Type w) [CommSemiring R] (D : Type u) [DivisionRing D] [Algebra R D]
    (E : Type u') [DivisionRing E] [Algebra R E] :
    List.TFAE
      [IsDerivedMoritaEquivalent R D E, IsMoritaEquivalent R D E, Nonempty (D ≃ₐ[R] E)] := by
  tfae_have 1 ↔ 3 := isDerivedMoritaEquivalent_iff_nonempty_algEquiv_of_divisionRing
  tfae_have 2 ↔ 3 := isMoritaEquivalent_iff_nonempty_algEquiv_of_divisionRing
  tfae_finish
end DivisionRingRigidity

/-! ### 2. Concrete Positive and Negative Separation Witnesses -/

section ConcreteWitnesses
/-- `ℤ` and `ℤ × ℤ` are not derived Morita equivalent over `ℤ` (central connectedness witness). -/
theorem not_isDerivedMoritaEquivalent_int_prod_int :
    ¬ IsDerivedMoritaEquivalent ℤ ℤ (ℤ × ℤ) := by
  refine not_isDerivedMoritaEquivalent_prod fun c hc ↦ ?_
  have hc_int : c.val * c.val = c.val := congrArg Subtype.val hc.eq
  by_cases hc0 : c.val = 0
  · exact Or.inl (Subtype.ext hc0)
  · exact Or.inr (Subtype.ext ((mul_eq_left₀ hc0).mp hc_int))

/-- `ℝ` and `M₂(ℝ)` are `ℝ`-linearly derived Morita equivalent, even though `M₂(ℝ) ≇ₐ[ℝ] ℝ`. -/
theorem isDerivedMoritaEquivalent_matrix_two_real :
    IsDerivedMoritaEquivalent ℝ ℝ (Matrix (Fin 2) (Fin 2) ℝ) :=
  IsDerivedMoritaEquivalent.matrix ℝ ℝ 2

/-- `ℝ` and `ℂ` are not derived Morita equivalent over `ℝ` (division-ring rigidity witness). -/
theorem not_isDerivedMoritaEquivalent_real_complex : ¬ IsDerivedMoritaEquivalent ℝ ℝ ℂ := by
  rw [isDerivedMoritaEquivalent_iff_nonempty_algEquiv_of_divisionRing]; rintro ⟨e⟩
  have h1 : (e.symm Complex.I) * (e.symm Complex.I) = -1 := by
    rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
  exact (mul_self_nonneg (e.symm Complex.I)).not_gt (by linarith)

/-- `ℝ` and Hamilton's quaternion division algebra `ℍ[ℝ]` are not derived Morita equivalent
over `ℝ`. -/
theorem not_isDerivedMoritaEquivalent_real_quaternion : ¬ IsDerivedMoritaEquivalent ℝ ℝ ℍ[ℝ] :=
  fun h ↦ Quaternion.not_isMoritaEquivalent_real
    (isDerivedMoritaEquivalent_iff_isMoritaEquivalent_of_divisionRing.mp h.symm)
end ConcreteWitnesses
end TauCeti
