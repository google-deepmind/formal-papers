module

public import PaperLib.RingTheory.DerivedMorita.BoundedFgDerived.Center
public import PaperLib.RingTheory.DerivedMorita.UpperTriangularAPR

import PaperLib.RingTheory.DerivedMorita.TiltingComplex.Invariants
import TauCeti.Algebra.Homology.Semisimple
import TauCeti.CategoryTheory.Linear.LinearFunctor

/-!
# Zero-Ring Separation, Rickard Base Cases, and Sharpness Counterexamples

This module establishes (under standard Lean axioms) non-equivalence with zero rings across all four
derived levels,
(under standard Lean axioms) Rickard base-case witnesses (self-equivalence, `ℤ` vs `M₂(ℤ)`,
division-ring pretilting
rigidity, and APR central-action bijectivity over `T₂(K)`), and (under standard Lean axioms)
hypothesis-sharpness
counterexamples separating silting from tilting and pretilting from tilting generation.

## Main declarations

* `TauCeti.not_isDerivedMoritaEquivalent_of_nontrivial_of_subsingleton`,
  `TauCeti.not_isUnboundedDerivedEquivalent_of_nontrivial_of_subsingleton`,
  `TauCeti.not_isBoundedDerivedEquivalent_of_nontrivial_of_subsingleton`,
  `TauCeti.not_isBoundedFgDerivedEquivalent_of_nontrivial_of_subsingleton`.
* `TauCeti.rickard_baseCase_self`, `TauCeti.rickard_baseCase_matrix_two_int`,
  `TauCeti.nonempty_algEquiv_of_isPretilting_divisionRing`,
  `TauCeti.rickard_baseCase_divisionRing_iff`,
  `TauCeti.centerToBoundedProjectiveEndCenterAlgHom_aprTilting_bijective`.
* `TauCeti.rickard_sharpness_silting_not_tilting`,
  `TauCeti.rickard_sharpness_pretilting_not_generating`.

## References

* Yanbo Li, Zeren Zheng, *Derivations and Hochschild cohomology of zigzag algebras*,
  arXiv:2303.00349 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated
  CategoryTheory.Pretriangulated ZeroObject
open scoped ModuleCat.Algebra
universe w w₁ w₂ u u' u'' v v' v''
namespace TauCeti
open PaperLib.RingTheory.Morita
/-! #### standard Lean axioms Non-Equivalence with Zero Rings Across All 4 Derived Levels -/
section ZeroRingSeparation
variable {R : Type w} [CommSemiring R]
private lemma isZero_of_subsingleton_derivedCategory {B : Type u} [Ring B] [Subsingleton B]
    [HasDerivedCategory.{w₂} (ModuleCat.{u} B)] (X : DerivedCategory (ModuleCat.{u} B)) :
    IsZero X := by
  have hIso : IsIso (0 : X ⟶ 0) :=
    (DerivedCategory.isIso_iff (C := ModuleCat.{u} B) (0 : X ⟶ 0)).mpr fun n ↦ by
      have : Subsingleton ((DerivedCategory.homologyFunctor (ModuleCat.{u} B) n).obj X) :=
        ⟨fun x y ↦ by rw [← one_smul B x, ← one_smul B y, Subsingleton.elim (1 : B) 0, zero_smul,
          zero_smul]⟩
      exact ⟨⟨0, (ModuleCat.isZero_of_subsingleton _).eq_of_src _ _,
        ((DerivedCategory.homologyFunctor (ModuleCat.{u} B) n).map_isZero
          (Limits.isZero_zero _)).eq_of_src _ _⟩⟩
  exact (Limits.isZero_zero _).of_iso (asIso (0 : X ⟶ 0))
section ZeroRingVars
variable {A B : Type u} [Ring A] [Ring B] [Algebra R A] [Algebra R B]
  [Nontrivial A] [Subsingleton B]
/-- No nontrivial ring is derived Morita equivalent to a zero ring. -/
theorem not_isDerivedMoritaEquivalent_of_nontrivial_of_subsingleton :
    ¬ IsDerivedMoritaEquivalent R A B := by
  rintro ⟨E⟩
  have hZ : IsZero (E.eqv.functor.obj (boundedProjectiveRegularGenerator A)) := by
    let Y := E.eqv.functor.obj (boundedProjectiveRegularGenerator A)
    have hrep : IsZero (HomotopyCategory.Bounded.rep Y) :=
      (IsZero.iff_id_eq_zero _).mpr (HomologicalComplex.hom_ext _ _ fun n ↦ by
        apply ObjectProperty.hom_ext; exact ModuleCat.hom_ext <| LinearMap.ext fun x ↦ by
          change x = 0; rw [← one_smul B x, Subsingleton.elim (1 : B) 0, zero_smul])
    have hQ := (HomotopyCategory.quotient _ _).map_isZero hrep
    exact (IsZero.iff_id_eq_zero Y).mpr (by
      apply ObjectProperty.hom_ext; change 𝟙 Y.obj = 0
      rw [← HomotopyCategory.Bounded.quotient_obj_rep Y]; exact hQ.eq_of_src _ _)
  have hA := IsZero.of_full_of_faithful_of_isZero E.eqv.functor _ hZ
  have : Subsingleton (End (boundedProjectiveRegularGenerator A)) :=
    ⟨fun f g ↦ End.ext (hA.eq_of_src f.asHom g.asHom)⟩
  have : Subsingleton A :=
    ((boundedProjectiveRegularEndOpAlgEquiv A R).toEquiv.trans
      MulOpposite.opEquiv.symm).subsingleton
  exact false_of_nontrivial_of_subsingleton A
section ZeroRingDerived
variable [HasDerivedCategory.{w₁} (ModuleCat.{u} A)] [HasDerivedCategory.{w₂} (ModuleCat.{u} B)]
/-- No nontrivial ring is unbounded derived equivalent to a zero ring. -/
theorem not_isUnboundedDerivedEquivalent_of_nontrivial_of_subsingleton :
    ¬ IsUnboundedDerivedEquivalent R A B := by
  rintro ⟨E⟩; let A0 := (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A)
  have hA := IsZero.of_full_of_faithful_of_isZero E.eqv.functor A0
    (isZero_of_subsingleton_derivedCategory (E.eqv.functor.obj A0))
  have : Subsingleton A := ModuleCat.subsingleton_of_isZero
    (((DerivedCategory.homologyFunctor (ModuleCat.{u} A) 0).map_isZero hA).of_iso
      ((DerivedCategory.singleFunctorCompHomologyFunctorIso (ModuleCat.{u} A) 0).app
        (ModuleCat.of A A)).symm)
  exact false_of_nontrivial_of_subsingleton A

/-- No nontrivial ring is bounded derived equivalent to a zero ring. -/
theorem not_isBoundedDerivedEquivalent_of_nontrivial_of_subsingleton :
    ¬ IsBoundedDerivedEquivalent R A B := by
  rintro ⟨E⟩
  let A0 : DerivedCategory.Bounded (ModuleCat.{u} A) :=
    ⟨(DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A),
      (isBoundedFgDerived_single_zero A (ModuleCat.of A A)).1⟩
  have hA := IsZero.of_full_of_faithful_of_isZero E.eqv.functor A0
    ((IsZero.iff_id_eq_zero _).mpr (by
      apply ObjectProperty.hom_ext
      exact (isZero_of_subsingleton_derivedCategory (E.eqv.functor.obj A0).obj).eq_of_src _ _))
  have hA' : IsZero A0.obj := (IsZero.iff_id_eq_zero _).mpr
    (congrArg (fun f : A0 ⟶ A0 ↦ f.hom) ((IsZero.iff_id_eq_zero A0).mp hA))
  have : Subsingleton A := ModuleCat.subsingleton_of_isZero
    (((DerivedCategory.homologyFunctor (ModuleCat.{u} A) 0).map_isZero hA').of_iso
      ((DerivedCategory.singleFunctorCompHomologyFunctorIso (ModuleCat.{u} A) 0).app
        (ModuleCat.of A A)).symm)
  exact false_of_nontrivial_of_subsingleton A

/-- No nontrivial left Noetherian ring is bounded finitely generated derived equivalent to a zero
ring. -/
theorem not_isBoundedFgDerivedEquivalent_of_nontrivial_of_subsingleton
    [IsNoetherianRing A] [IsNoetherianRing B] : ¬ IsBoundedFgDerivedEquivalent R A B := by
  rintro ⟨E⟩; exact not_isZero_boundedFgDerivedRegularObj A
    (IsZero.of_full_of_faithful_of_isZero E.eqv.functor _ ((IsZero.iff_id_eq_zero _).mpr (by
        apply ObjectProperty.hom_ext; exact (isZero_of_subsingleton_derivedCategory
          (E.eqv.functor.obj (boundedFgDerivedRegularObj A)).obj).eq_of_src _ _)))
end ZeroRingDerived
end ZeroRingVars
end ZeroRingSeparation
/-! #### Base-Case (under standard Lean axioms) Witnesses for Rickard's Theorem -/
/-- **standard Lean axioms Rickard Base Case (Self)**: all derived levels + tilting hold for
`(A, A)`
(with `D^b_{fg}` scoped to left Noetherian `A`). -/
theorem rickard_baseCase_self (R : Type w) [CommSemiring R] (A : Type u) [Ring A]
    [Algebra R A] [HasDerivedCategory.{w₁} (ModuleCat.{u} A)] :
    IsDerivedMoritaEquivalent R A A ∧ IsUnboundedDerivedEquivalent R A A ∧
      IsBoundedDerivedEquivalent R A A ∧
      (∀ [IsNoetherianRing A], IsBoundedFgDerivedEquivalent R A A) ∧
      ∃ T : HomotopyCategory.Bounded (finiteProjectiveModules A).FullSubcategory,
        IsTilting T ∧ Nonempty (A ≃ₐ[R] (End T)ᵐᵒᵖ) :=
  ⟨IsDerivedMoritaEquivalent.refl R A, IsUnboundedDerivedEquivalent.refl A,
    IsBoundedDerivedEquivalent.refl A, fun {_} ↦ IsBoundedFgDerivedEquivalent.refl A,
    ⟨boundedProjectiveRegularGenerator A, isTilting_boundedProjectiveRegularGenerator A,
      ⟨boundedProjectiveRegularEndOpAlgEquiv A R⟩⟩⟩

/-- **standard Lean axioms Rickard Base Case (`ℤ` vs `M₂(ℤ)`)**: `ℤ` and `Matrix (Fin 2) (Fin
2) ℤ` satisfy all
four derived equivalence levels and tilting existence over `ℤ`, despite being non-isomorphic rings.
-/
theorem rickard_baseCase_matrix_two_int [HasDerivedCategory.{w₁} (ModuleCat.{0} ℤ)]
    [HasDerivedCategory.{w₂} (ModuleCat.{0} (Matrix (Fin 2) (Fin 2) ℤ))] :
    IsDerivedMoritaEquivalent ℤ ℤ (Matrix (Fin 2) (Fin 2) ℤ) ∧
      IsUnboundedDerivedEquivalent ℤ ℤ (Matrix (Fin 2) (Fin 2) ℤ) ∧
      IsBoundedDerivedEquivalent ℤ ℤ (Matrix (Fin 2) (Fin 2) ℤ) ∧
      IsBoundedFgDerivedEquivalent ℤ ℤ (Matrix (Fin 2) (Fin 2) ℤ) ∧ (∃ T : HomotopyCategory.Bounded
          (finiteProjectiveModules (Matrix (Fin 2) (Fin 2) ℤ)).FullSubcategory,
        IsTilting T ∧ Nonempty (ℤ ≃ₐ[ℤ] (End T)ᵐᵒᵖ)) ∧
      ¬ Nonempty (ℤ ≃+* Matrix (Fin 2) (Fin 2) ℤ) := by
  refine ⟨IsDerivedMoritaEquivalent.matrix ℤ ℤ 2,
    IsUnboundedDerivedEquivalent.matrix ℤ ℤ (Fin 2), IsBoundedDerivedEquivalent.matrix ℤ ℤ (Fin 2),
    IsBoundedFgDerivedEquivalent.matrix ℤ ℤ (Fin 2), ?_, ?_⟩
  · obtain ⟨T, hT, ⟨⟨fEquiv, hadd, hmul, _⟩⟩⟩ := exists_tilting_matrix ℤ ℤ (Fin 2)
    let fRing : ℤ ≃+* (End T)ᵐᵒᵖ := { toEquiv := fEquiv, map_mul' := hmul, map_add' := hadd }
    exact ⟨T, hT, ⟨{ fRing with
      map_smul' := fun r x ↦ by
        change fRing (r * x) = r • fRing x
        rw [zsmul_eq_mul, map_mul, eq_intCast] }⟩⟩
  · rintro ⟨e⟩; let E₀₁ : Matrix (Fin 2) (Fin 2) ℤ := Matrix.single 0 1 1
    let E₁₀ : Matrix (Fin 2) (Fin 2) ℤ := Matrix.single 1 0 1
    have hcomm : E₀₁ * E₁₀ = E₁₀ * E₀₁ := by
      have h := congrArg e (mul_comm (e.symm E₀₁) (e.symm E₁₀))
      rwa [map_mul, map_mul, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply] at h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M 0 0) hcomm
    simp [E₀₁, E₁₀, Matrix.mul_apply, Matrix.single] at h00
section DivisionRingBaseCase
private lemma exists_linearMap_apply_eq_of_divisionRing_local {E : Type u'} [DivisionRing E]
    {V W : Type u'} [AddCommGroup V] [Module E V] [AddCommGroup W] [Module E W]
    {v₀ : V} (hv₀ : v₀ ≠ 0) (w₀ : W) : ∃ φ : V →ₗ[E] W, φ v₀ = w₀ := by
  let g : E →ₗ[E] V := LinearMap.toSpanSingleton E V v₀
  have hg_inj : Function.Injective g := fun a b hab ↦
    sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, sub_eq_zero]; exact hab)).resolve_right hv₀)
  obtain ⟨r, hr⟩ := IsSemisimpleModule.extension_property g hg_inj LinearMap.id
  refine ⟨(LinearMap.toSpanSingleton E W w₀).comp r, ?_⟩
  have hrv : r (g 1) = 1 := LinearMap.congr_fun hr 1
  rw [show g 1 = v₀ from one_smul E v₀] at hrv; simp [hrv]

private lemma single_degree_of_isPretilting_zero_diff_local {E : Type u'} [DivisionRing E]
    (L : CochainComplex (ModuleCat.{u'} E) ℤ) (hd : ∀ i j : ℤ, L.d i j = 0)
    (hPre : IsPretilting ((HomotopyCategory.quotient (ModuleCat.{u'} E) (.up ℤ)).obj L))
    {m₀ m₁ : ℤ} (hm : m₀ ≠ m₁) (h0 : ¬ IsZero (L.X m₀)) : IsZero (L.X m₁) := by
  by_contra h1
  have : Nontrivial (L.X m₀) := not_subsingleton_iff_nontrivial.mp fun _ ↦
    h0 (ModuleCat.isZero_of_subsingleton _)
  have : Nontrivial (L.X m₁) := not_subsingleton_iff_nontrivial.mp fun _ ↦
    h1 (ModuleCat.isZero_of_subsingleton _)
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : L.X m₀); obtain ⟨w₀, hw₀⟩ := exists_ne (0 : L.X m₁)
  obtain ⟨φ_lin, hφv⟩ := exists_linearMap_apply_eq_of_divisionRing_local (E := E) hv₀ w₀
  let n : ℤ := m₁ - m₀; have hn : n ≠ 0 := sub_ne_zero.mpr hm.symm
  let eShift : (L⟦n⟧).X m₀ ≅ L.X m₁ := L.shiftFunctorObjXIso n m₀ m₁ (by omega)
  let α : L ⟶ L⟦n⟧ :=
    { f := fun i ↦ if hi : i = m₀ then eqToHom (congrArg L.X hi) ≫ ModuleCat.ofHom φ_lin ≫
          eShift.inv ≫ eqToHom (congrArg (L⟦n⟧).X hi.symm) else 0, comm' := fun i j _ ↦ by
        have hdS : (L⟦n⟧).d i j = 0 := by simp [CochainComplex.shiftFunctor_obj_d', hd]
        rw [hd i j, hdS, comp_zero, zero_comp] }
  let Q₀ := HomotopyCategory.quotient (ModuleCat.{u'} E) (.up ℤ)
  have hα_zero : Q₀.map α = 0 := by
    have := hPre n hn (Q₀.map α ≫ (Q₀.commShiftIso n).hom.app L)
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

private lemma span_singleton_eq_top_of_domain_end_local {E : Type u'} [DivisionRing E]
    {W : Type u'} [AddCommGroup W] [Module E W] [IsDomain (End (ModuleCat.of E W))]
    {w₀ : W} (hw₀ : w₀ ≠ 0) : Submodule.span E {w₀} = ⊤ := by
  by_contra hne; set P : Submodule E W := Submodule.span E {w₀}
  obtain ⟨C, hPC⟩ := P.exists_isCompl
  obtain ⟨c₀, hc₀_mem, hc₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (fun hC : C = ⊥ ↦ hne (by simpa [P, hC] using hPC.sup_eq_top))
  let eP : End (ModuleCat.of E W) := .of (ModuleCat.ofHom (P.projection C hPC))
  let eC : End (ModuleCat.of E W) := .of (ModuleCat.ofHom (C.projection P hPC.symm))
  have heP_ne : eP ≠ 0 := fun h0 ↦ hw₀ (by
    have hw : P.projection C hPC w₀ = 0 := congr(($h0).asHom w₀)
    rwa [Submodule.projection_apply_of_mem_left hPC (Submodule.mem_span_singleton_self w₀)] at hw)
  have heC_ne : eC ≠ 0 := fun h0 ↦ hc₀_ne (by
    have hc : C.projection P hPC.symm c₀ = 0 := congr(($h0).asHom c₀)
    rwa [Submodule.projection_apply_of_mem_left hPC.symm hc₀_mem] at hc)
  exact mul_ne_zero heC_ne heP_ne (by
    ext x; exact Submodule.projection_apply_of_mem_right hPC.symm
      (Submodule.projection_apply_mem hPC x))

/-- **Division-Ring Pretilting Rigidity**: over a division ring `E`, if `T ∈ K^b(proj-E)` is
pretilting and `(End T)ᵐᵒᵖ ≃ₐ[R] D` for a division ring `D`, then `Nonempty (D ≃ₐ[R] E)` without
assuming `T` generates `K^b(proj-E)`. -/
theorem nonempty_algEquiv_of_isPretilting_divisionRing {R : Type w} [CommSemiring R]
    {D : Type u} [DivisionRing D] [Algebra R D] {E : Type u'} [DivisionRing E] [Algebra R E]
    (T : HomotopyCategory.Bounded (finiteProjectiveModules E).FullSubcategory)
    (hT : IsPretilting T) (φD : D ≃ₐ[R] (End T)ᵐᵒᵖ) : Nonempty (D ≃ₐ[R] E) := by
  classical
  have : Nontrivial (End T) := (φD.toEquiv.trans MulOpposite.opEquiv.symm).symm.nontrivial
  have hT_nz : ¬ IsZero T := fun h0 ↦
    let ⟨g₁, g₂, hne⟩ := exists_pair_ne (End T); hne (End.ext (h0.eq_of_src g₁.asHom g₂.asHom))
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
    (isPretilting_iff_of_iso eLT).mpr ((isPretilting_map_iff Emb T).mpr hT)
  have hL_nz : ¬ ∀ m : ℤ, IsZero (L.X m) := fun hall ↦ hT_nz
    (IsZero.of_full_of_faithful_of_isZero Emb T ((Q₀.map_isZero ((IsZero.iff_id_eq_zero L).mpr
      (HomologicalComplex.hom_ext _ _ fun m ↦ (hall m).eq_of_src _ _))).of_iso eLT.symm))
  push Not at hL_nz; obtain ⟨m₀, hm₀_nz⟩ := hL_nz
  have hm_other : ∀ m : ℤ, m ≠ m₀ → IsZero (L.X m) := fun m hm ↦
    single_degree_of_isPretilting_zero_diff_local L hdL hL_pre hm.symm hm₀_nz
  let V : ModuleCat.{u'} E := L.X m₀
  let isoSingleL : L ≅ (CochainComplex.singleFunctor (ModuleCat.{u'} E) m₀).obj V :=
    HomologicalComplex.Hom.isoOfComponents (fun i ↦ if hi : i = m₀ then eqToIso (congrArg L.X hi) ≪≫
          (HomologicalComplex.singleObjXSelf (.up ℤ) m₀ V).symm ≪≫
          eqToIso (congrArg ((CochainComplex.singleFunctor _ m₀).obj V).X hi.symm)
        else (hm_other i hi).iso (HomologicalComplex.isZero_single_obj_X (.up ℤ) m₀ V i hi))
      fun i j _ ↦ by rw [hdL i j, CochainComplex.singleFunctor_obj_d, comp_zero, zero_comp]
  let Sm₀ := HomotopyCategory.singleFunctor (ModuleCat.{u'} E) m₀
  let eSingle : Emb.obj T ≅ Sm₀.obj V := eLT.symm ≪≫ Q₀.mapIso isoSingleL ≪≫
    (HomotopyCategory.singleFunctorPostcompQuotientIso (ModuleCat.{u'} E) m₀).symm.app V
  let eEndEmb := AlgEquiv.ofBijective (Emb.mapEndAlgHom R T)
    ((Emb.mapEndAlgHom_bijective_iff R T).mpr ⟨Emb.map_injective, Emb.map_surjective⟩)
  let eEndSm₀ := AlgEquiv.ofBijective (Sm₀.mapEndAlgHom R V)
    ((Sm₀.mapEndAlgHom_bijective_iff R V).mpr ⟨HomotopyCategory.singleFunctor_map_injective m₀,
      HomotopyCategory.singleFunctor_map_surjective m₀⟩)
  let Φ : Dᵐᵒᵖ ≃ₐ[R] End V := ((AlgEquiv.op φD).trans (AlgEquiv.opOp R (End T)).symm).trans
    ((eEndEmb.trans (eSingle.conjAlgEquiv R)).trans eEndSm₀.symm)
  have : IsDomain (End V) := Function.Injective.isDomain Φ.symm.toRingHom Φ.symm.injective
  have : Nontrivial V := not_subsingleton_iff_nontrivial.mp fun _ ↦
    hm₀_nz (ModuleCat.isZero_of_subsingleton _)
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  have hspan := span_singleton_eq_top_of_domain_end_local (E := E) (W := V) hv₀
  let isoV : ModuleCat.of E E ≅ V := (LinearEquiv.ofBijective (LinearMap.toSpanSingleton E V v₀)
    ⟨fun x₁ x₂ h ↦ sub_eq_zero.mp
      ((smul_eq_zero.mp (by rw [sub_smul, sub_eq_zero]; exact h)).resolve_right
      hv₀), fun v ↦ Submodule.mem_span_singleton.mp (hspan ▸ Submodule.mem_top)⟩).toModuleIso
  exact ⟨AlgEquiv.unop (Φ.trans ((ModuleCat.regularEndAlgEquiv R E).trans
    (ModuleCat.endCongrAlgEquiv R isoV)).symm)⟩

/-- **standard Lean axioms Rickard Base Case (Division Rings)**: for division rings `D` and `E`
over `R`,
derived Morita equivalence is unconditionally equivalent to existence of a tilting complex `T ∈
K^b(proj-E)` with `D ≃ₐ[R] (End T)ᵐᵒᵖ`. -/
theorem rickard_baseCase_divisionRing_iff {R : Type w} [CommSemiring R]
    {D : Type u} [DivisionRing D] [Algebra R D] {E : Type u'} [DivisionRing E] [Algebra R E] :
    IsDerivedMoritaEquivalent R D E ↔
      ∃ T : HomotopyCategory.Bounded (finiteProjectiveModules E).FullSubcategory,
        IsTilting T ∧ Nonempty (D ≃ₐ[R] (End T)ᵐᵒᵖ) :=
  ⟨fun ⟨F⟩ ↦ ⟨F.tiltingObj, F.isTilting_tiltingObj, ⟨F.endOpAlgEquiv⟩⟩,
   fun ⟨T, hT, ⟨φ⟩⟩ ↦ isDerivedMoritaEquivalent_iff_nonempty_algEquiv_of_divisionRing.mpr
     (nonempty_algEquiv_of_isPretilting_divisionRing T hT.isPretilting φ)⟩
end DivisionRingBaseCase
/-- **standard Lean axioms APR Central Action**: `Z(T₂(K)) → Z(End(T_APR))` is unconditionally
bijective. -/
theorem centerToBoundedProjectiveEndCenterAlgHom_aprTilting_bijective (K : Type u) [Field K] :
    Function.Bijective (centerToBoundedProjectiveEndCenterAlgHom K (UpperTriangularTwo K)
        (aprTiltingComplex K)) := by
  let A := UpperTriangularTwo K; let T := aprTiltingComplex K
  let φ := centerToBoundedProjectiveEndCenterAlgHom K A T
  let eZ : K ≃ₐ[K] Subalgebra.center K A := upperTriangularTwoCenterAlgEquiv K
  let eEnd : A ≃ₐ[K] (End T)ᵐᵒᵖ := aprTiltingEndOpAlgEquiv K
  let eEndZ : Subalgebra.center K A ≃ₐ[K] Subalgebra.center K (End T) :=
    { toFun := fun z ↦ ⟨(eEnd z.val).unop, Subalgebra.mem_center_iff.mpr fun g ↦ by
        have h := congrArg MulOpposite.unop (congrArg eEnd
          (Subalgebra.mem_center_iff.mp z.property (eEnd.symm (MulOpposite.op g))))
        simpa [map_mul, MulOpposite.unop_mul] using h.symm⟩
      invFun := fun f ↦ ⟨eEnd.symm (MulOpposite.op f.val), Subalgebra.mem_center_iff.mpr fun a ↦ by
        apply eEnd.injective; apply MulOpposite.unop_injective
        simpa [map_mul, MulOpposite.unop_mul] using
          (Subalgebra.mem_center_iff.mp f.property (eEnd a).unop).symm⟩
      left_inv := fun z ↦ Subtype.ext (by simp)
      right_inv := fun f ↦ Subtype.ext (by simp)
      map_mul' := fun z₁ z₂ ↦ Subtype.ext (by
        have h := congrArg MulOpposite.unop
            (map_mul eEnd z₁.val z₂.val); rw [MulOpposite.unop_mul] at h
        have hc : (eEnd z₂.val).unop * (eEnd z₁.val).unop =
            (eEnd z₁.val).unop * (eEnd z₂.val).unop := by
          simpa [map_mul, MulOpposite.unop_mul] using congrArg MulOpposite.unop
            (congrArg eEnd (Subalgebra.mem_center_iff.mp z₂.property z₁.val))
        exact h.trans hc)
      map_add' := fun z₁ z₂ ↦ Subtype.ext (by simp [map_add])
      map_smul' := fun k z ↦ Subtype.ext (by
        change (eEnd (k • z.val)).unop = k • (eEnd z.val).unop
        simp) }
  have hcomp : φ.comp eZ.toAlgHom = eEndZ.toAlgHom.comp eZ.toAlgHom := by
    apply AlgHom.ext; intro k
    have hz : eZ k = algebraMap K (Subalgebra.center K A) k := by
      rw [Algebra.algebraMap_eq_smul_one, ← map_one eZ, ← map_smul, smul_eq_mul, mul_one]
    change φ (eZ k) = eEndZ (eZ k); rw [hz, AlgHom.commutes, AlgEquiv.commutes]
  have heq : φ = eEndZ.toAlgHom := by
    apply AlgHom.ext; intro z
    simpa using congrArg (fun f : K →ₐ[K] Subalgebra.center K (End T) ↦ f (eZ.symm z)) hcomp
  change Function.Bijective φ; rw [heq]; exact eEndZ.bijective

/-! #### Hypothesis (under standard Lean axioms)-Sharpness Counterexamples for Rickard's Theorem -/

/-- **Sharpness Counterexample 1 (Silting ≠ Tilting)**: `strictlySiltingComplex K` is silting with
endomorphism algebra `K × K`, fails pretilting, and `K × K ≄_{der} T₂(K)`. -/
theorem rickard_sharpness_silting_not_tilting (K : Type u) [Field K] :
    ∃ T : HomotopyCategory.Bounded (finiteProjectiveModules (UpperTriangularTwo K)).FullSubcategory,
      IsSilting T ∧ ¬ IsPretilting T ∧ Nonempty ((K × K) ≃ₐ[K] (End T)ᵐᵒᵖ) ∧
        ¬ IsDerivedMoritaEquivalent K (K × K) (UpperTriangularTwo K) :=
  ⟨strictlySiltingComplex K, isSilting_strictlySiltingComplex K,
    not_isPretilting_strictlySiltingComplex K, ⟨strictlySiltingEndOpAlgEquiv K⟩,
    not_isDerivedMoritaEquivalent_prod_upperTriangularTwo K⟩

/-- **Hypothesis-Sharpness Counterexample 2 (Pretilting Without Generation)**: over any field `K`,
the simple projective summand `P₁[0] ∈ K^b(proj-T₂(K))` is a pretilting complex with `(End
P₁[0])ᵐᵒᵖ ≃ₐ[K] K`, yet `P₁[0]` does **not** generate `K^b(proj-T₂(K))` and `K` is **not** derived
Morita equivalent to `T₂(K)`. -/
theorem rickard_sharpness_pretilting_not_generating (K : Type u) [Field K] :
    ∃ T : HomotopyCategory.Bounded (finiteProjectiveModules (UpperTriangularTwo K)).FullSubcategory,
      IsPretilting T ∧ ¬ IsTilting T ∧ Nonempty (K ≃ₐ[K] (End T)ᵐᵒᵖ) ∧
        ¬ IsDerivedMoritaEquivalent K K (UpperTriangularTwo K) := by
  let S₀ := HomotopyCategory.Bounded.singleFunctor
    (finiteProjectiveModules (UpperTriangularTwo K)).FullSubcategory 0
  let P₁ := upperTriangularProjOne K; let P₂ := upperTriangularProjTwo K; let T := S₀.obj P₁
  have hpre : IsPretilting T := by
    rw [← isPretilting_map_iff (HomotopyCategory.Bounded.ι _)]; exact (isPretilting_iff_of_iso
      ((HomotopyCategory.Bounded.singleFunctorCompιIso _ 0).app P₁)).mpr
      (HomotopyCategory.isPretilting_singleFunctor_obj P₁ 0)
  let eEndS₀ : End P₁ ≃ₐ[K] End T := AlgEquiv.ofBijective (S₀.mapEndAlgHom K P₁)
    ((S₀.mapEndAlgHom_bijective_iff K P₁).mpr ⟨S₀.map_injective, S₀.map_surjective⟩)
  let eOpK : K ≃ₐ[K] Kᵐᵒᵖ :=
    { toFun := MulOpposite.op, invFun := MulOpposite.unop, left_inv := fun _ ↦ rfl,
      right_inv := fun _ ↦ rfl, map_mul' := fun a b ↦ by rw [mul_comm, MulOpposite.op_mul],
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let eEnd : K ≃ₐ[K] (End T)ᵐᵒᵖ :=
    eOpK.trans (AlgEquiv.op ((upperTriangularProjOneEndAlgEquiv K).symm.trans eEndS₀))
  have hnot_tilt : ¬ IsTilting T := fun hT ↦ by
    let Q : ObjectProperty (HomotopyCategory.Bounded
        (finiteProjectiveModules (UpperTriangularTwo K)).FullSubcategory) :=
      fun X ↦ ∀ n : ℤ, Subsingleton (S₀.obj P₂ ⟶ X⟦n⟧)
    have : Q.IsClosedUnderIsomorphisms := ⟨fun e hX n ↦
      have := hX n; (Iso.homCongr (Iso.refl _) ((shiftFunctor _ n).mapIso e)).symm.subsingleton⟩
    have : Q.IsStableUnderRetracts := ⟨fun r hY n ↦ ⟨fun f g ↦ by
      have h := @Subsingleton.elim _ (hY n) (f ≫ (shiftFunctor _ n).map r.i)
        (g ≫ (shiftFunctor _ n).map r.i)
      simpa [Category.assoc, ← CategoryTheory.Functor.map_comp, r.retract] using
        congrArg (fun u ↦ u ≫ (shiftFunctor _ n).map r.r) h⟩⟩
    have : Q.ContainsZero := ⟨0, Limits.isZero_zero _, fun n ↦
      ⟨fun f g ↦ ((shiftFunctor _ n).map_isZero (Limits.isZero_zero _)).eq_of_tgt f g⟩⟩
    have : Q.IsStableUnderShift ℤ := ⟨fun a ↦ ⟨fun X hX n ↦ have := hX (a + n)
      (Iso.homCongr (Iso.refl _) ((shiftFunctorAdd' _ a n (a + n) rfl).app X)).symm.subsingleton⟩⟩
    have : Q.IsTriangulatedClosed₂ := ObjectProperty.IsTriangulatedClosed₂.mk' fun Δ hΔ h₁ h₃ n ↦
      ⟨fun f g ↦ by
        obtain ⟨u, hu⟩ := (Triangle.coyoneda_exact₂ _ (Triangle.shift_distinguished Δ hΔ n) (f - g))
          (@Subsingleton.elim _ (h₃ n) _ _)
        have hu0 : u = (0 : S₀.obj P₂ ⟶ Δ⟦n⟧.obj₁) := @Subsingleton.elim _ (h₁ n) u 0
        exact sub_eq_zero.mp (by rw [hu, hu0, zero_comp])⟩
    have : Q.IsTriangulated := ⟨⟩
    have hT_in_Q : Q T := fun n ↦ by
      let ι := HomotopyCategory.Bounded.ι
        (finiteProjectiveModules (UpperTriangularTwo K)).FullSubcategory
      refine ⟨fun f g ↦ ι.map_injective ?_⟩
      let e₁ := (HomotopyCategory.Bounded.singleFunctorCompιIso _ 0).app P₂
      let e₂ := ((ι.commShiftIso n).app T) ≪≫
        (shiftFunctor _ n).mapIso ((HomotopyCategory.Bounded.singleFunctorCompιIso _ 0).app P₁)
      have h0 : ∀ u : S₀.obj P₂ ⟶ T⟦n⟧, e₁.inv ≫ ι.map u ≫ e₂.hom = 0 := fun u ↦ by
        by_cases hn : n = 0
        · subst hn
          let eS0 := (shiftFunctorZero _ ℤ).app ((HomotopyCategory.singleFunctor _ 0).obj P₁)
          obtain ⟨w, hw⟩ := (HomotopyCategory.singleFunctor _ 0).map_surjective
            (e₁.inv ≫ ι.map u ≫ e₂.hom ≫ eS0.hom)
          have hw0 : w = 0 := hom_upperTriangularProjTwo_projOne_eq_zero K w
          exact (cancel_mono eS0.hom).mp (by
            simpa [Category.assoc, hw0, CategoryTheory.Functor.map_zero] using hw.symm)
        · let Q₀ := HomotopyCategory.quotient
            (finiteProjectiveModules (UpperTriangularTwo K)).FullSubcategory (ComplexShape.up ℤ)
          let eA := (HomotopyCategory.singleFunctorPostcompQuotientIso _ 0).app P₂
          let eB := (shiftFunctor _ n).mapIso
            ((HomotopyCategory.singleFunctorPostcompQuotientIso _ 0).app P₁) ≪≫
            (Q₀.commShiftIso n).symm.app ((CochainComplex.singleFunctor _ 0).obj P₁)
          obtain ⟨α, hα⟩ := Q₀.map_surjective (eA.inv ≫ e₁.inv ≫ ι.map u ≫ e₂.hom ≫ eB.hom)
          have hα0 : α = 0 := HomologicalComplex.hom_ext _ _ fun i ↦ by
            by_cases hi : i = 0
            · subst hi
              exact ((HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 P₁ n hn).of_iso
                (((CochainComplex.singleFunctor _ 0).obj P₁).shiftFunctorObjXIso n 0 n
                  (zero_add n).symm)).eq_of_tgt _ _
            · exact (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 P₂ i hi).eq_of_src _ _
          have hcomp0 : eA.inv ≫ e₁.inv ≫ ι.map u ≫ e₂.hom ≫ eB.hom = 0 := by
            rw [← hα, hα0, CategoryTheory.Functor.map_zero]
          exact (cancel_epi eA.inv).mp ((cancel_mono eB.hom).mp (by
            rw [comp_zero, zero_comp, Category.assoc, Category.assoc, Category.assoc]
            exact hcomp0))
      exact (cancel_epi e₁.inv).mp ((cancel_mono e₂.hom).mp
        (by simpa [Category.assoc] using (h0 f).trans (h0 g).symm))
    have hP₂_mem : (ObjectProperty.singleton T).triangEnvelope (S₀.obj P₂) := by
      rw [(ObjectProperty.isClassicalTriangulatedGenerator_iff _).mp hT.generates]; trivial
    have hP₂_in_Q : Q (S₀.obj P₂) := ((ObjectProperty.triangEnvelope_le_iff
      (ObjectProperty.singleton T)).mpr fun Y hY ↦ by
        rcases (ObjectProperty.singleton_iff _ _).mp hY with rfl; exact hT_in_Q) _ hP₂_mem
    have hzero : 𝟙 (S₀.obj P₂) = 0 := by
      let e0 := (shiftFunctorZero _ ℤ).app (S₀.obj P₂)
      exact (cancel_mono e0.inv).mp (by
        simpa using @Subsingleton.elim _ (hP₂_in_Q 0) (𝟙 (S₀.obj P₂) ≫ e0.inv) (0 ≫ e0.inv))
    exact not_isZero_upperTriangularProjTwo K ((IsZero.iff_id_eq_zero P₂).mpr (S₀.map_injective
      (by rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_zero, hzero])))
  have hnot_eqv : ¬ IsDerivedMoritaEquivalent K K (UpperTriangularTwo K) := by
    rintro ⟨E⟩; let eZZ := E.splitK0Equiv.trans (splitK0FiniteProjectiveUpperTriangularEquiv K)
    have hcyc : ∀ x : SplitK0 (finiteProjectiveModules K).FullSubcategory,
        ∃ z : ℤ, x = z • SplitK0.of (finiteProjectiveRegularObj K) := fun x ↦ by
      refine SplitK0.induction_on x ⟨0, by simp⟩ (fun P ↦ ?_)
        (fun x y ⟨a, ha⟩ ⟨b, hb⟩ ↦ ⟨a + b, by rw [ha, hb, add_zsmul]⟩)
        (fun x ⟨a, ha⟩ ↦ ⟨-a, by rw [ha, neg_zsmul]⟩)
      have : Module.Finite K P.obj := (finiteProjectiveModules_iff.mp P.property).1
      let n := Module.finrank K P.obj
      let isoP : P ≅ ⨁ (fun _ : Fin n ↦ finiteProjectiveRegularObj K) :=
        ObjectProperty.isoMk _ ((Module.finBasis K P.obj).equivFun.toModuleIso ≪≫
          (ModuleCat.biproductIsoPi fun _ : Fin n ↦ ModuleCat.of K K).symm ≪≫
          ((finiteProjectiveModules K).ι.mapBiproduct fun _ : Fin n ↦
            finiteProjectiveRegularObj K).symm)
      refine ⟨(n : ℤ), ?_⟩
      rw [SplitK0.of_congr isoP, SplitK0.of_biproduct]; simp [Finset.sum_const, natCast_zsmul]
    obtain ⟨a, ha⟩ := hcyc (eZZ.symm (1, 0)); obtain ⟨b, hb⟩ := hcyc (eZZ.symm (0, 1))
    let v := eZZ (SplitK0.of (finiteProjectiveRegularObj K))
    have ha' : (1, 0) = a • v := by simpa [v] using congrArg eZZ ha
    have hb' : (0, 1) = b • v := by simpa [v] using congrArg eZZ hb
    have h1 : (1 : ℤ) = a * v.1 := congrArg Prod.fst ha'
    have h2 : (0 : ℤ) = a * v.2 := congrArg Prod.snd ha'
    have h4 : (1 : ℤ) = b * v.2 := congrArg Prod.snd hb'
    have hne : v.2 ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at h4; omega
    have ha0 : a = 0 := (mul_eq_zero.mp h2.symm).resolve_right hne; rw [ha0, zero_mul] at h1; omega
  exact ⟨T, hpre, hnot_tilt, ⟨eEnd⟩, hnot_eqv⟩
end TauCeti
