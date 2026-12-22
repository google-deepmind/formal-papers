module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.AdmissibleModulus.Ramification
public import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.GaloisModule
public import TauCeti.NumberTheory.ClassFieldTheory.GlobalExistence.Correspondence

import TauCeti.GroupTheory.Abelianization.Basic
import TauCeti.NumberTheory.ClassFieldTheory.Brauer.CharacterFormula
import TauCeti.NumberTheory.ClassFieldTheory.Formation.Character
import TauCeti.NumberTheory.ClassFieldTheory.Formation.Layer.Hom
import TauCeti.NumberTheory.ClassFieldTheory.Formation.Layer.Inflation
import TauCeti.NumberTheory.ClassFieldTheory.Global.CharacterCarry
import TauCeti.NumberTheory.ClassFieldTheory.Global.CorestrictionLocalization
import TauCeti.NumberTheory.ClassFieldTheory.Global.PrescribedInvariant
import TauCeti.NumberTheory.ClassFieldTheory.GlobalExistence.NormLimitation
import TauCeti.NumberTheory.NumberField.Global.Ideles.Ray.ClassQuotient
import TauCeti.NumberTheory.NumberField.Global.Ideles.Ray.OpenSubgroup
import TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.Conjugation

/-!
# Restricted-Layer Global Artin Comparison and Galois Norm Descent

This module provides two foundational class-field-theoretic comparison and descent results for
J. Sonn's theorem (*$\mathbb{Q}$-admissibility of solvable groups*, Journal of Algebra **84**
(1983), 411–419):

1. `artinMap_restrictedLayer_eq_ideleClassArtinMap`: for finite Galois subextensions `K ≤ L` of
   `SeparableClosure F` over a number field `F` with `L/K` abelian, if a normal layer `Lay` of
   `AbsoluteGaloisGroup F` has ground fixed field `K` and top fixed field `L`, then the abstract
   formation Artin map `(globalClassFormation F).artinMap Lay` transported along
   `ideleClassLevelEquiv` and `galEquivOfFixedField` coincides with the global Artin map
   `ideleClassArtinMap K L`.
2. `exists_intermediateField_normSubgroup_eq_of_open` and
   `normal_of_galois_invariant_ideleClassNorm_range`: realization of any finite-index open subgroup
   `N ≤ IdeleClassGroup (𝓞 E) E` inside a separably closed `E`-algebra, together with normality
   of `L/F` whenever `N_{L/K}(C_L)` is `Gal(K/F)`-invariant.

## Main declarations

- `TauCeti.Algebra.SchacherSonnProof.artinMap_restrictedLayer_eq_ideleClassArtinMap`
- `TauCeti.Algebra.SchacherSonnProof.exists_intermediateField_normSubgroup_eq_of_open`
- `TauCeti.Algebra.SchacherSonnProof.normal_of_galois_invariant_ideleClassNorm_range`
-/

public section
noncomputable section

open IntermediateField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
open scoped NumberField AdeleGaloisAction AdicCompletionExtension TensorProduct

namespace TauCeti.Algebra.SchacherSonnProof

open TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields

section RestrictedLayerArtin

variable {F : Type} [Field F] [NumberField F]

private theorem adicCompletion_algHom_ext_of_eq_on_field
    {E : Type} [Field E] [NumberField E] [_root_.Algebra F E]
    {v : HeightOneSpectrum (𝓞 F)} (w : HeightOneSpectrum (𝓞 E)) [w.asIdeal.LiesOver v.asIdeal]
    {R : Type*} [CommSemiring R] [_root_.Algebra (v.adicCompletion F) R]
    (φ₁ φ₂ : w.adicCompletion E →ₐ[v.adicCompletion F] R)
    (hE : ∀ x : E, φ₁ (algebraMap E (w.adicCompletion E) x) =
      φ₂ (algebraMap E (w.adicCompletion E) x)) :
    φ₁ = φ₂ := by
  classical
  ext y
  obtain ⟨z, hz⟩ := AlgEquiv.surjective (v.adicCompletionSemilocalEquiv F (𝓞 E) E)
    (fun w' : {w' : HeightOneSpectrum (𝓞 E) // w'.asIdeal.LiesOver v.asIdeal} ↦
      if h : w'.val = w then h ▸ y else 0)
  have hy : v.adicCompletionSemilocalEquiv F (𝓞 E) E z ⟨w, ‹_›⟩ = y := by
    have hfun := congrFun hz ⟨w, ‹_›⟩
    simpa using hfun
  rw [← hy]
  clear hz hy
  refine TensorProduct.inductionOn z (fun a x ↦ ?_) (fun x₁ x₂ hx₁ hx₂ ↦ ?_)
  · rw [adicCompletionSemilocalEquiv_tmul, map_mul, map_mul, AlgHom.commutes, AlgHom.commutes,
      hE x]
  · rw [map_add, Pi.add_apply, map_add, map_add, hx₁, hx₂]

private theorem comap_fixingSubgroup_eq_fixingSubgroup_fieldRange
    {K : IntermediateField F (SeparableClosure F)} [NumberField K]
    {v : HeightOneSpectrum (𝓞 F)} (w : HeightOneSpectrum (𝓞 K)) [w.asIdeal.LiesOver v.asIdeal]
    (τ' : w.adicCompletion K →ₐ[v.adicCompletion F] SeparableClosure (v.adicCompletion F))
    (τ : SeparableClosure F →ₐ[F] SeparableClosure (v.adicCompletion F))
    (hτ : ∀ x : K, τ x = τ' (algebraMap K (w.adicCompletion K) x)) :
    K.fixingSubgroup.comap (TauCeti.absoluteGaloisGroupMap τ :
        AbsoluteGaloisGroup (v.adicCompletion F) →* AbsoluteGaloisGroup F) =
      τ'.fieldRange.fixingSubgroup := by
  ext g
  rw [Subgroup.mem_comap, IntermediateField.mem_fixingSubgroup_iff,
    IntermediateField.mem_fixingSubgroup_iff]
  refine ⟨fun hg y hy ↦ ?_, fun hg x hx ↦ ?_⟩
  · obtain ⟨z, rfl⟩ := hy
    let φ₁ : w.adicCompletion K →ₐ[v.adicCompletion F]
        SeparableClosure (v.adicCompletion F) :=
      (g : SeparableClosure (v.adicCompletion F) →ₐ[v.adicCompletion F]
        SeparableClosure (v.adicCompletion F)).comp τ'
    have hφ : φ₁ = τ' := adicCompletion_algHom_ext_of_eq_on_field w φ₁ τ' fun x ↦ by
      have hcomm := TauCeti.absoluteGaloisGroupMap_commutes τ g x
      have hgx : TauCeti.absoluteGaloisGroupMap τ g x = x := hg x x.property
      change g (τ' (algebraMap K (w.adicCompletion K) x)) =
        τ' (algebraMap K (w.adicCompletion K) x)
      rw [← hτ x, ← hcomm, hgx]
    exact DFunLike.congr_fun hφ z
  · apply τ.injective
    have hcomm := TauCeti.absoluteGaloisGroupMap_commutes τ g x
    have h1 : τ (TauCeti.absoluteGaloisGroupMap τ g x) =
        g (τ' (algebraMap K (w.adicCompletion K) ⟨x, hx⟩)) :=
      hcomm.trans (congrArg g (hτ ⟨x, hx⟩))
    have h2 : g (τ' (algebraMap K (w.adicCompletion K) ⟨x, hx⟩)) = τ x :=
      (hg _ ⟨algebraMap K (w.adicCompletion K) ⟨x, hx⟩, rfl⟩).trans (hτ ⟨x, hx⟩).symm
    exact h1.trans h2

private theorem ideleBrLocalization_explicitCor2_carry_eq_zero
    (U : Subgroup (AbsoluteGaloisGroup F)) [U.FiniteIndex]
    (hU : IsOpen (U : Set (AbsoluteGaloisGroup F)))
    (ψ : Additive U →+ AddCircle (1 : ℚ)) (hψ : IsOpen (ψ.ker : Set (Additive U)))
    (a₀ : ContCohomology.H0 U (IdeleCoeff F)) {v' : HeightOneSpectrum (𝓞 F)}
    (ha : ∀ τ₁ : SeparableClosure F →ₐ[F] SeparableClosure (v'.adicCompletion F),
      ideleCoeffComponent τ₁ (a₀ : IdeleCoeff F) = 0) :
    ideleBrLocalization v' (ContCohomology.explicitCor2 (AbsoluteGaloisGroup F) (IdeleCoeff F) U hU
      (ContCohomology.characterCarryCocycle ψ hψ a₀ :
        ContCohomology.H2 U (IdeleCoeff F))) = 0 := by
  obtain ⟨τ₁⟩ : Nonempty (SeparableClosure F →ₐ[F]
      SeparableClosure (v'.adicCompletion F)) := ⟨IsSepClosed.lift⟩
  rw [ideleBrLocalization_explicitCor2 U hU τ₁ (fun D ↦ Quotient.out D)
    (fun D ↦ DoubleCoset.out_eq' D)]
  refine Finset.sum_eq_zero fun D _ ↦ ?_
  rw [ContCohomology.explicitMap2_characterCarryCocycle_eq_zero _ _ _ _ ψ hψ a₀ (ha _),
    AddMonoidHom.map_zero, AddEquiv.map_zero]

private theorem ideleInfiniteBrLocalization_explicitCor2_carry_eq_zero
    (U : Subgroup (AbsoluteGaloisGroup F)) [U.FiniteIndex]
    (hU : IsOpen (U : Set (AbsoluteGaloisGroup F)))
    (ψ : Additive U →+ AddCircle (1 : ℚ)) (hψ : IsOpen (ψ.ker : Set (Additive U)))
    (a₀ : ContCohomology.H0 U (IdeleCoeff F)) {u : InfinitePlace F}
    (ha : ∀ τ₁ : SeparableClosure F →ₐ[F] SeparableClosure u.Completion,
      ideleCoeffInfiniteComponent τ₁ (a₀ : IdeleCoeff F) = 0) :
    ideleInfiniteBrLocalization u (ContCohomology.explicitCor2 (AbsoluteGaloisGroup F)
      (IdeleCoeff F) U hU (ContCohomology.characterCarryCocycle ψ hψ a₀ :
        ContCohomology.H2 U (IdeleCoeff F))) = 0 := by
  obtain ⟨τ₁⟩ : Nonempty (SeparableClosure F →ₐ[F] SeparableClosure u.Completion) :=
    ⟨IsSepClosed.lift⟩
  refine (ideleInfiniteBrLocalization_explicitCor2 U hU τ₁ (fun D ↦ Quotient.out D)
    (fun D ↦ DoubleCoset.out_eq' D) _).trans <| Finset.sum_eq_zero fun D _ ↦ ?_
  exact (congrArg _ <| (congrArg _ <|
    ContCohomology.explicitMap2_characterCarryCocycle_eq_zero _ _ _ _ ψ hψ a₀ (ha _)).trans
      (AddMonoidHom.map_zero _)).trans (AddEquiv.map_zero _)

private theorem subgroupInvMap_explicitMap2_carry_congr
    (U : Subgroup (AbsoluteGaloisGroup F)) [U.FiniteIndex]
    (hU : IsOpen (U : Set (AbsoluteGaloisGroup F)))
    (ψ : Additive U →+ AddCircle (1 : ℚ)) (hψ : IsOpen (ψ.ker : Set (Additive U)))
    (a₀ : ContCohomology.H0 U (IdeleCoeff F)) {v : HeightOneSpectrum (𝓞 F)}
    {τ₁ τ : SeparableClosure F →ₐ[F] SeparableClosure (v.adicCompletion F)}
    (h : τ₁ = τ) :
    subgroupInvMap (v.adicCompletion F)
      (U.comap (TauCeti.absoluteGaloisGroupMap τ₁ :
        AbsoluteGaloisGroup (v.adicCompletion F) →* AbsoluteGaloisGroup F))
      (hU.preimage (TauCeti.absoluteGaloisGroupMap τ₁).continuous)
      (ContCohomology.explicitMap2 U (IdeleCoeff F) _ (UnitsCoeff (v.adicCompletion F))
        ((TauCeti.absoluteGaloisGroupMap τ₁).subgroupComap U) (ideleCoeffComponent τ₁)
        continuous_of_discreteTopology (fun y m ↦
          ContinuousMonoidHom.subgroupComap_smul _ U y m ▸ ideleCoeffComponent_smul _ y.val m)
        (ContCohomology.characterCarryCocycle ψ hψ a₀ : ContCohomology.H2 U (IdeleCoeff F))) =
    subgroupInvMap (v.adicCompletion F)
      (U.comap (TauCeti.absoluteGaloisGroupMap τ :
        AbsoluteGaloisGroup (v.adicCompletion F) →* AbsoluteGaloisGroup F))
      (hU.preimage (TauCeti.absoluteGaloisGroupMap τ).continuous)
      (ContCohomology.explicitMap2 U (IdeleCoeff F) _ (UnitsCoeff (v.adicCompletion F))
        ((TauCeti.absoluteGaloisGroupMap τ).subgroupComap U) (ideleCoeffComponent τ)
        continuous_of_discreteTopology (fun y m ↦
          ContinuousMonoidHom.subgroupComap_smul _ U y m ▸ ideleCoeffComponent_smul _ y.val m)
        (ContCohomology.characterCarryCocycle ψ hψ a₀ :
          ContCohomology.H2 U (IdeleCoeff F))) := by
  subst h; rfl

private theorem invMap_ideleBrLocalization_explicitCor2_carry
    (U : Subgroup (AbsoluteGaloisGroup F)) [U.FiniteIndex]
    (hU : IsOpen (U : Set (AbsoluteGaloisGroup F)))
    (ψ : Additive U →+ AddCircle (1 : ℚ)) (hψ : IsOpen (ψ.ker : Set (Additive U)))
    (a₀ : ContCohomology.H0 U (IdeleCoeff F)) {v : HeightOneSpectrum (𝓞 F)}
    (τ : SeparableClosure F →ₐ[F] SeparableClosure (v.adicCompletion F))
    (ha : ∀ s : AbsoluteGaloisGroup F,
      DoubleCoset.mk (TauCeti.absoluteGaloisGroupMap τ :
        AbsoluteGaloisGroup (v.adicCompletion F) →* AbsoluteGaloisGroup F).range U s ≠
        DoubleCoset.mk _ U 1 →
      ideleCoeffComponent (τ.comp (s : SeparableClosure F →ₐ[F] SeparableClosure F))
        (a₀ : IdeleCoeff F) = 0) :
    invMap (v.adicCompletion F) (ideleBrLocalization v
      (ContCohomology.explicitCor2 (AbsoluteGaloisGroup F) (IdeleCoeff F) U hU
        (ContCohomology.characterCarryCocycle ψ hψ a₀ : ContCohomology.H2 U (IdeleCoeff F)))) =
    subgroupInvMap (v.adicCompletion F)
      (U.comap (TauCeti.absoluteGaloisGroupMap τ :
        AbsoluteGaloisGroup (v.adicCompletion F) →* AbsoluteGaloisGroup F))
      (hU.preimage (TauCeti.absoluteGaloisGroupMap τ).continuous)
      (ContCohomology.explicitMap2 U (IdeleCoeff F) _ (UnitsCoeff (v.adicCompletion F))
        ((TauCeti.absoluteGaloisGroupMap τ).subgroupComap U) (ideleCoeffComponent τ)
        continuous_of_discreteTopology (fun y m ↦
          ContinuousMonoidHom.subgroupComap_smul _ U y m ▸ ideleCoeffComponent_smul _ y.val m)
        (ContCohomology.characterCarryCocycle ψ hψ a₀ :
          ContCohomology.H2 U (IdeleCoeff F))) := by
  classical
  let r : DoubleCoset.Quotient ((TauCeti.absoluteGaloisGroupMap τ :
      AbsoluteGaloisGroup (v.adicCompletion F) →* AbsoluteGaloisGroup F).range :
        Set (AbsoluteGaloisGroup F)) (U : Set (AbsoluteGaloisGroup F)) → AbsoluteGaloisGroup F :=
    fun D ↦ if D = DoubleCoset.mk _ U 1 then 1 else Quotient.out D
  have hr (D) : DoubleCoset.mk _ U (r D) = D := by
    by_cases hD : D = DoubleCoset.mk _ U 1
    · simp only [r, hD, ↓reduceIte]
    · simp only [r, hD, ↓reduceIte]; exact DoubleCoset.out_eq' D
  have hr₀ : r (DoubleCoset.mk _ U 1) = 1 := by simp only [r, ↓reduceIte]
  let _ := Fintype.ofFinite (DoubleCoset.Quotient ((TauCeti.absoluteGaloisGroupMap τ :
    AbsoluteGaloisGroup (v.adicCompletion F) →* AbsoluteGaloisGroup F).range :
      Set (AbsoluteGaloisGroup F)) (U : Set (AbsoluteGaloisGroup F)))
  refine (invMap_ideleBrLocalization_explicitCor2 U hU τ r hr _).trans <|
    (Fintype.sum_eq_single (DoubleCoset.mk _ U 1) fun D hD ↦ ?_).trans ?_
  · exact (congrArg _ (ContCohomology.explicitMap2_characterCarryCocycle_eq_zero _ _ _ _
      ψ hψ a₀ (ha _ (by rw [hr]; exact hD)))).trans (AddEquiv.map_zero _)
  · have hτ₁ : τ.comp ((r (DoubleCoset.mk _ U 1) : AbsoluteGaloisGroup F) :
        SeparableClosure F →ₐ[F] SeparableClosure F) = τ := by
      rw [hr₀]; rfl
    exact subgroupInvMap_explicitMap2_carry_congr U hU ψ hψ a₀ hτ₁

private theorem ideleSumLocalInv_eq_subgroupInvMap_of_infl_eq
    (Lay : NormalLayer (AbsoluteGaloisGroup F))
    (ψ : Additive Lay.ground.toSubgroup →+ AddCircle (1 : ℚ))
    (hψ : IsOpen (ψ.ker : Set (Additive Lay.ground.toSubgroup)))
    (a₀ : ContCohomology.H0 Lay.ground.toSubgroup (IdeleCoeff F)) {v : HeightOneSpectrum (𝓞 F)}
    (τ : SeparableClosure F →ₐ[F] SeparableClosure (v.adicCompletion F))
    (hfin : ∀ v' ≠ v,
      ∀ τ₁ : SeparableClosure F →ₐ[F] SeparableClosure (v'.adicCompletion F),
        ideleCoeffComponent τ₁ (a₀ : IdeleCoeff F) = 0)
    (hinf : ∀ (u : InfinitePlace F)
      (τ₁ : SeparableClosure F →ₐ[F] SeparableClosure u.Completion),
        ideleCoeffInfiniteComponent τ₁ (a₀ : IdeleCoeff F) = 0)
    (hv : ∀ s : AbsoluteGaloisGroup F,
      DoubleCoset.mk (TauCeti.absoluteGaloisGroupMap τ :
        AbsoluteGaloisGroup (v.adicCompletion F) →* AbsoluteGaloisGroup F).range
          Lay.ground.toSubgroup s ≠ DoubleCoset.mk _ _ 1 →
      ideleCoeffComponent (τ.comp (s : SeparableClosure F →ₐ[F] SeparableClosure F))
        (a₀ : IdeleCoeff F) = 0)
    (y : Lay.H (ideleFormation F) 2)
    (hy : Lay.explicitInfl2 (ideleCoeffEquivIdeleFormation F)
      (ideleCoeffEquivIdeleFormation_smul F) y =
        (ContCohomology.characterCarryCocycle ψ hψ a₀ :
          ContCohomology.H2 Lay.ground.toSubgroup (IdeleCoeff F))) :
    ideleSumLocalInv F Lay y =
      subgroupInvMap (v.adicCompletion F)
        (Lay.ground.toSubgroup.comap (TauCeti.absoluteGaloisGroupMap τ :
          AbsoluteGaloisGroup (v.adicCompletion F) →* AbsoluteGaloisGroup F))
        (Lay.ground.isOpen.preimage (TauCeti.absoluteGaloisGroupMap τ).continuous)
        (ContCohomology.explicitMap2 Lay.ground.toSubgroup (IdeleCoeff F) _
          (UnitsCoeff (v.adicCompletion F))
          ((TauCeti.absoluteGaloisGroupMap τ).subgroupComap Lay.ground.toSubgroup)
          (ideleCoeffComponent τ)
          continuous_of_discreteTopology (fun y m ↦
            ContinuousMonoidHom.subgroupComap_smul _ _ y m ▸ ideleCoeffComponent_smul _ y.val m)
          (ContCohomology.characterCarryCocycle ψ hψ a₀ :
            ContCohomology.H2 Lay.ground.toSubgroup (IdeleCoeff F))) := by
  have hfin' (v' : HeightOneSpectrum (𝓞 F)) (hv' : v' ≠ v) :
      ideleLocalInvAt F Lay v' y = 0 := by
    rw [ideleLocalInvAt_apply, ideleLayerCorInfl_apply, hy,
      ideleBrLocalization_explicitCor2_carry_eq_zero _ _ _ _ a₀ (hfin v' hv'),
      AddEquiv.map_zero]
  have hinf' (u : InfinitePlace F) : ideleInfiniteInvAt F Lay u y = 0 := by
    rw [ideleInfiniteInvAt_apply, ideleLayerCorInfl_apply, hy,
      ideleInfiniteBrLocalization_explicitCor2_carry_eq_zero _ _ _ _ a₀ (hinf u),
      AddMonoidHom.map_zero]
  have hsum : ideleSumLocalInv F Lay y = ideleLocalInvAt F Lay v y := by
    rw [ideleSumLocalInv_eq_sum F Lay y (S := {v}) fun v' hv' ↦ ?_, Finset.sum_singleton,
      Finset.sum_eq_zero fun u _ ↦ hinf' u, add_zero]
    rw [mem_ideleSupport] at hv'
    exact Finset.mem_singleton.2 (by_contra fun h ↦ hv' (hfin' v' h))
  have h2 : ideleLocalInvAt F Lay v y = invMap (v.adicCompletion F) (ideleBrLocalization v
      (ContCohomology.explicitCor2 (AbsoluteGaloisGroup F) (IdeleCoeff F)
        Lay.ground.toSubgroup Lay.ground.isOpen
        (ContCohomology.characterCarryCocycle ψ hψ a₀ :
          ContCohomology.H2 Lay.ground.toSubgroup (IdeleCoeff F)))) := by
    rw [ideleLocalInvAt_apply, ideleLayerCorInfl_apply, hy]
  exact hsum.trans (h2.trans (invMap_ideleBrLocalization_explicitCor2_carry _ _ _ _ a₀ τ hv))

private theorem globalClassFormation_inv_cohomologyMap_repMapLayerHom
    (Lay : NormalLayer (AbsoluteGaloisGroup F))
    (y : Lay.H (ideleFormation F) 2) :
    (globalClassFormation F).inv Lay
      ((Lay.repMapLayerHom (ideleClassHom F)).cohomologyMap 2 y) =
    ideleSumLocalInv F Lay y := by
  have h1 : (Lay.repMapLayerHom (ideleClassHom F)).cohomologyMap 2 y = ideleToClassH2 F Lay y := by
    have hmap := NormalLayer.cohomologyMap_repMapLayerHom Lay (ideleClassHom F) 2
    have h2 : (Lay.repMapLayerHom (ideleClassHom F)).cohomologyMap 2 y =
        (groupCohomology.map (MonoidHom.id Lay.Gal) (Lay.repMap (ideleClassHom F)) 2) y := by
      rw [hmap, groupCohomology.functor_map]
    exact h2.trans (ideleToClassH2_apply F Lay y).symm
  rw [h1, globalClassFormation_inv, globalInv_ideleToClassH2]

private theorem character_artinMap_eq_ideleSumLocalInv_of_groundMap
    (Lay : NormalLayer (AbsoluteGaloisGroup F))
    (a_id : (ideleFormation F).level Lay.ground)
    (χ' : Additive (Group.Abelianization Lay.Gal) →+ AddCircle (1 : ℚ)) :
    χ' ((globalClassFormation F).artinMap Lay
      ((Lay.repMapLayerHom (ideleClassHom F)).groundMap a_id)) =
    ideleSumLocalInv F Lay (Lay.artinCharacterCup (ideleFormation F) a_id χ') := by
  have hχ'' : χ'.comp (((Lay.repMapLayerHom (ideleClassHom F)).galEquiv
      |>.abelianizationCongr :
        Group.Abelianization Lay.Gal →* Group.Abelianization Lay.Gal).toAdditive) =
      χ' := by
    rw [NormalLayer.repMapLayerHom_galEquiv, Group.abelianizationCongr_refl]; rfl
  have h := (congrArg (fun χ'' ↦
    (Lay.repMapLayerHom (ideleClassHom F)).cohomologyMap 2
      (Lay.artinCharacterCup (ideleFormation F) a_id χ'')) hχ'').symm.trans
    ((Lay.repMapLayerHom (ideleClassHom F)).cohomologyMap_artinCharacterCup a_id χ')
  exact ((globalClassFormation F).character_artinMap _ _ _).symm.trans
    ((congrArg ((globalClassFormation F).inv Lay) h.symm).trans
      (globalClassFormation_inv_cohomologyMap_repMapLayerHom Lay _))

private theorem character_artinMap_eq_ideleSumLocalInv
    {K : IntermediateField F (SeparableClosure F)} [NumberField K]
    (Lay : NormalLayer (AbsoluteGaloisGroup F))
    (hK : fixedField Lay.ground.toSubgroup = K)
    (a_K : IdeleGroup (𝓞 K) K)
    (χ' : Additive (Group.Abelianization Lay.Gal) →+ AddCircle (1 : ℚ)) :
    χ' ((globalClassFormation F).artinMap Lay
      (ideleClassLevelEquiv hK (.ofMul (a_K : IdeleClassGroup (𝓞 K) K)))) =
    ideleSumLocalInv F Lay
      (Lay.artinCharacterCup (ideleFormation F) (ideleLevelEquiv hK (.ofMul a_K)) χ') := by
  have hground_map : (Lay.repMapLayerHom (ideleClassHom F)).groundMap
      (ideleLevelEquiv hK (.ofMul a_K)) =
      ideleClassLevelEquiv hK (.ofMul (a_K : IdeleClassGroup (𝓞 K) K)) := by
    apply Subtype.ext
    rw [LayerHom.groundMap_apply_coe, NormalLayer.repMapLayerHom_coeffMap,
      Representation.IntertwiningMap.coe_toLinearMap, NormalLayer.repMap_hom_apply_coe,
      Submodule.coe_inclusion, ← ideleClassHom_ideleLevelEquiv hK a_K]
  rw [← hground_map]
  exact character_artinMap_eq_ideleSumLocalInv_of_groundMap Lay _ χ'

private theorem ideleCoeffComponent_ofAdicCompletion_eq_zero_of_ne_under
    {K : IntermediateField F (SeparableClosure F)} [NumberField K]
    {v v' : HeightOneSpectrum (𝓞 F)} (hv' : v' ≠ v)
    (w : HeightOneSpectrum (𝓞 K)) [w.asIdeal.LiesOver v.asIdeal]
    (b : (w.adicCompletion K)ˣ)
    (τ₁ : SeparableClosure F →ₐ[F] SeparableClosure (v'.adicCompletion F))
    (w₁ : HeightOneSpectrum (𝓞 K)) [w₁.asIdeal.LiesOver v'.asIdeal]
    (τ'₁ : w₁.adicCompletion K →ₐ[v'.adicCompletion F]
      SeparableClosure (v'.adicCompletion F))
    (hτ₁ : ∀ x : K, τ₁ x = τ'₁ (algebraMap K (w₁.adicCompletion K) x)) :
    ideleCoeffComponent τ₁
      (ideleCoeffOfIntermediateField F K
        (.ofMul (IdeleGroup.ofAdicCompletion (𝓞 K) K w b))) = 0 := by
  have hw₁ : w₁ ≠ w := fun heq ↦ hv' <| by
    subst heq
    exact HeightOneSpectrum.ext
      ((Ideal.LiesOver.over (P := w₁.asIdeal) (p := v'.asIdeal)).trans
        (Ideal.LiesOver.over (P := w₁.asIdeal) (p := v.asIdeal)).symm)
  refine Additive.toMul.injective
    ((toMul_ideleCoeffComponent_ideleCoeffOfIntermediateField_eq_map_ideleFiniteCoord w₁ τ'₁ _
      hτ₁ _).trans ?_)
  rw [HeightOneSpectrum.ideleFiniteCoord_ofAdicCompletion_of_ne w₁ hw₁, map_one]; rfl

private theorem ideleCoeffComponent_ofAdicCompletion_eq_zero_of_doubleCoset_ne
    {K : IntermediateField F (SeparableClosure F)} [NumberField K]
    {U : Subgroup (AbsoluteGaloisGroup F)} (hU_fix : U = K.fixingSubgroup)
    {v : HeightOneSpectrum (𝓞 F)} (w : HeightOneSpectrum (𝓞 K)) [w.asIdeal.LiesOver v.asIdeal]
    (τ' : w.adicCompletion K →ₐ[v.adicCompletion F] SeparableClosure (v.adicCompletion F))
    (τ : SeparableClosure F →ₐ[F] SeparableClosure (v.adicCompletion F))
    (hτ : ∀ x : K, τ x = τ' (algebraMap K (w.adicCompletion K) x))
    (b : (w.adicCompletion K)ˣ) (s : AbsoluteGaloisGroup F)
    (hs : DoubleCoset.mk (TauCeti.absoluteGaloisGroupMap τ :
      AbsoluteGaloisGroup (v.adicCompletion F) →* AbsoluteGaloisGroup F).range U s ≠
        DoubleCoset.mk _ U 1) :
    ideleCoeffComponent (τ.comp (s : SeparableClosure F →ₐ[F] SeparableClosure F))
      (ideleCoeffOfIntermediateField F K
        (.ofMul (IdeleGroup.ofAdicCompletion (𝓞 K) K w b))) = 0 := by
  obtain ⟨w₁, _, τ'₁, hτ₁⟩ := exists_algHom_adicCompletion_eq K v
    ((τ.comp (s : SeparableClosure F →ₐ[F] SeparableClosure F)).comp
      (IsScalarTower.toAlgHom F K _))
  by_cases hw₁ : w₁ = w
  · subst hw₁; exfalso; apply hs
    let g₀ : AbsoluteGaloisGroup (v.adicCompletion F) :=
      (τ'.equivFieldRange.symm.trans τ'₁.equivFieldRange).liftNormal _
    have hg₀ (y : w₁.adicCompletion K) : g₀ (τ' y) = τ'₁ y :=
      AlgHom.liftNormal_equivFieldRange_apply τ' τ'₁ y
    have hmem : (TauCeti.absoluteGaloisGroupMap τ g₀)⁻¹ * s ∈ U := by
      rw [hU_fix, IntermediateField.mem_fixingSubgroup_iff]; intro x hx
      have h' : τ (s x) = τ (TauCeti.absoluteGaloisGroupMap τ g₀ x) := by
        rw [TauCeti.absoluteGaloisGroupMap_commutes]
        have h1 : τ (s x) = τ'₁ (algebraMap K (w₁.adicCompletion K) ⟨x, hx⟩) :=
          hτ₁ ⟨x, hx⟩
        rw [h1, ← hg₀]
        exact congrArg g₀ (hτ ⟨x, hx⟩).symm
      rw [AlgEquiv.mul_apply, τ.injective h', ← AlgEquiv.mul_apply, inv_mul_cancel,
        AlgEquiv.one_apply]
    rw [eq_comm, DoubleCoset.eq]
    exact ⟨_, ⟨g₀, rfl⟩, _, hmem, by rw [mul_one]; exact (mul_inv_cancel_left _ _).symm⟩
  · refine Additive.toMul.injective
      ((toMul_ideleCoeffComponent_ideleCoeffOfIntermediateField_eq_map_ideleFiniteCoord w₁
        τ'₁ _ hτ₁ _).trans ?_)
    rw [HeightOneSpectrum.ideleFiniteCoord_ofAdicCompletion_of_ne w₁ hw₁, map_one]; rfl

private theorem ideleCoeffInfiniteComponent_ofAdicCompletion_eq_zero
    {K : IntermediateField F (SeparableClosure F)} [NumberField K]
    (w : HeightOneSpectrum (𝓞 K))
    (b : (w.adicCompletion K)ˣ) {u : InfinitePlace F}
    (τ₁ : SeparableClosure F →ₐ[F] SeparableClosure u.Completion) :
    ideleCoeffInfiniteComponent τ₁
      (ideleCoeffOfIntermediateField F K
        (.ofMul (IdeleGroup.ofAdicCompletion (𝓞 K) K w b))) = 0 := by
  have h1 : (((IdeleGroup.ofAdicCompletion (𝓞 K) K w b : IdeleGroup (𝓞 K) K) :
      AdeleRing (𝓞 K) K)).1 = 1 := rfl
  refine Additive.toMul.injective (Units.ext
    ((toMul_ideleCoeffInfiniteComponent_ideleCoeffOfIntermediateField _ K _).trans ?_))
  simp only [h1, map_one, toMul_zero, Units.val_one]

private theorem explicitMap0_ideleCoeff_ofAdicCompletion_eq
    {K : IntermediateField F (SeparableClosure F)} [NumberField K]
    (U : Subgroup (AbsoluteGaloisGroup F))
    {v : HeightOneSpectrum (𝓞 F)} (w : HeightOneSpectrum (𝓞 K)) [w.asIdeal.LiesOver v.asIdeal]
    (τ' : w.adicCompletion K →ₐ[v.adicCompletion F] SeparableClosure (v.adicCompletion F))
    (τ : SeparableClosure F →ₐ[F] SeparableClosure (v.adicCompletion F))
    (hτ : ∀ x : K, τ x = τ' (algebraMap K (w.adicCompletion K) x))
    (b : (w.adicCompletion K)ˣ)
    (a₀ : ContCohomology.H0 U (IdeleCoeff F))
    (ha₀ : (a₀ : IdeleCoeff F) =
      ideleCoeffOfIntermediateField F K (.ofMul (IdeleGroup.ofAdicCompletion (𝓞 K) K w b)))
    (c : ContCohomology.H0 (U.comap (TauCeti.absoluteGaloisGroupMap τ :
      AbsoluteGaloisGroup (v.adicCompletion F) →* AbsoluteGaloisGroup F))
        (UnitsCoeff (v.adicCompletion F)))
    (hcb : (c : UnitsCoeff (v.adicCompletion F)) =
      .ofMul (Units.map (τ'.toRingHom : w.adicCompletion K →*
        SeparableClosure (v.adicCompletion F)) b)) :
    ContCohomology.explicitMap0 U (IdeleCoeff F)
      ((TauCeti.absoluteGaloisGroupMap τ).subgroupComap U)
      (ideleCoeffComponent τ)
      (fun y m ↦
        ContinuousMonoidHom.subgroupComap_smul _ _ y m ▸ ideleCoeffComponent_smul _ y.val m)
      a₀ = c := by
  apply Subtype.ext
  rw [ContCohomology.coe_explicitMap0, ha₀, hcb]
  refine Additive.toMul.injective (Units.ext ?_)
  have h1 := congrArg Units.val
    (toMul_ideleCoeffComponent_ideleCoeffOfIntermediateField_eq_map_ideleFiniteCoord w τ' τ hτ
      (IdeleGroup.ofAdicCompletion (𝓞 K) K w b))
  rw [HeightOneSpectrum.ideleFiniteCoord_ofAdicCompletion_self] at h1
  exact h1

private theorem ideleCoeffComponent_ofAdicCompletion_eq_zero_of_ne_under_any
    {K : IntermediateField F (SeparableClosure F)} [NumberField K]
    {v v' : HeightOneSpectrum (𝓞 F)} (hv' : v' ≠ v)
    (w : HeightOneSpectrum (𝓞 K)) [w.asIdeal.LiesOver v.asIdeal]
    (b : (w.adicCompletion K)ˣ)
    (τ₁ : SeparableClosure F →ₐ[F] SeparableClosure (v'.adicCompletion F)) :
    ideleCoeffComponent τ₁
      (ideleCoeffOfIntermediateField F K
        (.ofMul (IdeleGroup.ofAdicCompletion (𝓞 K) K w b))) = 0 := by
  obtain ⟨w₁, _, τ'₁, hτ₁⟩ :=
    exists_algHom_adicCompletion_eq K v' (τ₁.comp (IsScalarTower.toAlgHom F K _))
  exact ideleCoeffComponent_ofAdicCompletion_eq_zero_of_ne_under hv' w b τ₁ w₁ τ'₁ hτ₁

private theorem ideleLevelEquiv_artinCharacterCup_infl
    {K : IntermediateField F (SeparableClosure F)} [NumberField K]
    (Lay : NormalLayer (AbsoluteGaloisGroup F))
    (hK : fixedField Lay.ground.toSubgroup = K)
    (hU_fix : Lay.ground.toSubgroup = K.fixingSubgroup)
    (a_K : IdeleGroup (𝓞 K) K)
    (χ' : Additive (Group.Abelianization Lay.Gal) →+ AddCircle (1 : ℚ))
    (ψ : Additive Lay.ground.toSubgroup →+ AddCircle (1 : ℚ))
    (hψ : IsOpen (ψ.ker : Set (Additive Lay.ground.toSubgroup)))
    (hψχ' : ∀ u : Lay.ground.toSubgroup,
      ψ (.ofMul u) = χ' (.ofMul (Group.Abelianization.of (u : Lay.Gal)))) :
    Lay.explicitInfl2 (ideleCoeffEquivIdeleFormation F)
      (ideleCoeffEquivIdeleFormation_smul F)
      (Lay.artinCharacterCup (ideleFormation F) (ideleLevelEquiv hK (.ofMul a_K)) χ') =
    (ContCohomology.characterCarryCocycle ψ hψ
      ⟨ideleCoeffOfIntermediateField F K (.ofMul a_K),
        (FixedPoints.mem_addSubgroup _ _ _).2 fun u ↦
          smul_ideleCoeffOfIntermediateField_of_mem_fixingSubgroup (hU_fix ▸ u.property) _⟩ :
      ContCohomology.H2 Lay.ground.toSubgroup (IdeleCoeff F)) :=
  Lay.explicitInfl2_artinCharacterCup (ideleCoeffEquivIdeleFormation F)
    (ideleCoeffEquivIdeleFormation_smul F) (ideleLevelEquiv hK (.ofMul a_K)) χ' ψ hψ
    hψχ' _ (ideleLevelEquiv_apply_coe hK (.ofMul a_K)).symm

private theorem ideleSumLocalInv_artinCharacterCup_ofAdicCompletion
    {K : IntermediateField F (SeparableClosure F)} [NumberField K]
    (Lay : NormalLayer (AbsoluteGaloisGroup F))
    (hK : fixedField Lay.ground.toSubgroup = K)
    {v : HeightOneSpectrum (𝓞 F)} (w : HeightOneSpectrum (𝓞 K)) [w.asIdeal.LiesOver v.asIdeal]
    (τ' : w.adicCompletion K →ₐ[v.adicCompletion F] SeparableClosure (v.adicCompletion F))
    (τ : SeparableClosure F →ₐ[F] SeparableClosure (v.adicCompletion F))
    (hτ : ∀ x : K, τ x = τ' (algebraMap K (w.adicCompletion K) x))
    (b : (w.adicCompletion K)ˣ)
    (χ' : Additive (Group.Abelianization Lay.Gal) →+ AddCircle (1 : ℚ))
    (ψ : Additive Lay.ground.toSubgroup →+ AddCircle (1 : ℚ))
    (hψ : IsOpen (ψ.ker : Set (Additive Lay.ground.toSubgroup)))
    (hψχ' : ∀ u : Lay.ground.toSubgroup,
      ψ (.ofMul u) = χ' (.ofMul (Group.Abelianization.of (u : Lay.Gal))))
    (c : ContCohomology.H0 (Lay.ground.toSubgroup.comap (TauCeti.absoluteGaloisGroupMap τ :
      AbsoluteGaloisGroup (v.adicCompletion F) →* AbsoluteGaloisGroup F))
        (UnitsCoeff (v.adicCompletion F)))
    (hcb : (c : UnitsCoeff (v.adicCompletion F)) =
      .ofMul (Units.map (τ'.toRingHom : w.adicCompletion K →*
        SeparableClosure (v.adicCompletion F)) b)) :
    ideleSumLocalInv F Lay
      (Lay.artinCharacterCup (ideleFormation F)
        (ideleLevelEquiv hK (.ofMul (IdeleGroup.ofAdicCompletion (𝓞 K) K w b))) χ') =
    subgroupInvMap (v.adicCompletion F)
      (Lay.ground.toSubgroup.comap (TauCeti.absoluteGaloisGroupMap τ :
        AbsoluteGaloisGroup (v.adicCompletion F) →* AbsoluteGaloisGroup F))
      (Lay.ground.isOpen.preimage (TauCeti.absoluteGaloisGroupMap τ).continuous)
      (ContCohomology.characterCarryCocycle
        (ψ.comp ((TauCeti.absoluteGaloisGroupMap τ).subgroupComap
          Lay.ground.toSubgroup).toAdditive)
        (by
          rw [← AddMonoidHom.comap_ker, AddSubgroup.coe_comap]
          exact hψ.preimage (continuous_ofMul.comp
            (((TauCeti.absoluteGaloisGroupMap τ).subgroupComap
              Lay.ground.toSubgroup).continuous.comp continuous_toMul))) c :
        ContCohomology.H2 _ (UnitsCoeff (v.adicCompletion F))) := by
  have hU_fix : Lay.ground.toSubgroup = K.fixingSubgroup :=
    toSubgroup_eq_fixingSubgroup_of_fixedField_eq hK
  let a₀ : ContCohomology.H0 Lay.ground.toSubgroup (IdeleCoeff F) :=
    ⟨ideleCoeffOfIntermediateField F K (.ofMul (IdeleGroup.ofAdicCompletion (𝓞 K) K w b)),
      (FixedPoints.mem_addSubgroup _ _ _).2 fun u ↦
        smul_ideleCoeffOfIntermediateField_of_mem_fixingSubgroup (hU_fix ▸ u.property) _⟩
  have hsum := ideleSumLocalInv_eq_subgroupInvMap_of_infl_eq Lay ψ hψ a₀ τ
    (fun v' hv' τ₁ ↦
      ideleCoeffComponent_ofAdicCompletion_eq_zero_of_ne_under_any hv' w b τ₁)
    (fun u τ₁ ↦
      ideleCoeffInfiniteComponent_ofAdicCompletion_eq_zero w b (u := u) τ₁)
    (fun s hs ↦
      ideleCoeffComponent_ofAdicCompletion_eq_zero_of_doubleCoset_ne hU_fix w τ' τ hτ b s hs)
    _ (ideleLevelEquiv_artinCharacterCup_infl Lay hK hU_fix _ χ' ψ hψ hψχ')
  have hc := explicitMap0_ideleCoeff_ofAdicCompletion_eq Lay.ground.toSubgroup w τ' τ hτ b a₀
    rfl c hcb
  exact hsum.trans ((congrArg _ (ContCohomology.explicitMap2_characterCarryCocycle _ _ _ _ _ _
    _)).trans (congrArg _ (congrArg _ (congrArg _ hc))))

private theorem local_subgroupInvMap_carry_eq_apply
    {E_v E_w : Type} [Field E_v] [ValuativeRel E_v] [TopologicalSpace E_v]
    [IsNonarchimedeanLocalField E_v]
    [Field E_w] [ValuativeRel E_w] [TopologicalSpace E_w]
    [_root_.Algebra E_v E_w] [FiniteDimensional E_v E_w] [IsNonarchimedeanLocalField E_w]
    [ValuativeExtension E_v E_w]
    (H : Subgroup (AbsoluteGaloisGroup E_v)) [H.FiniteIndex]
    (hH_open : IsOpen (H : Set (AbsoluteGaloisGroup E_v)))
    (τ' : E_w →ₐ[E_v] SeparableClosure E_v)
    (hH_eq : H = τ'.fieldRange.fixingSubgroup)
    (ψ_H : Additive H →+ AddCircle (1 : ℚ))
    (hψ_H : IsOpen (ψ_H.ker : Set (Additive H)))
    (c : ContCohomology.H0 H (UnitsCoeff E_v))
    (b : E_wˣ)
    (hcb : (c : UnitsCoeff E_v) =
      .ofMul (Units.map (τ'.toRingHom : E_w →* SeparableClosure E_v) b))
    (ρ : Field.absoluteGaloisGroup E_w)
    (hρ : (ρ : Field.absoluteGaloisGroupAbelianization E_w) = artinMap E_w b) :
    subgroupInvMap E_v H hH_open
      (ContCohomology.characterCarryCocycle ψ_H hψ_H c :
        ContCohomology.H2 H (UnitsCoeff E_v)) =
    ψ_H (.ofMul ⟨(absoluteGaloisGroupEquivFixingSubgroup E_v E_w τ'
      (absoluteGaloisGroupRestrictEquiv E_w ρ)).val,
      hH_eq ▸ (absoluteGaloisGroupEquivFixingSubgroup E_v E_w τ'
        (absoluteGaloisGroupRestrictEquiv E_w ρ)).property⟩) := by
  subst hH_eq
  have hc_eq : c = embeddedUnitsInvariants E_v E_w τ' b :=
    Subtype.ext (hcb.trans (Additive.toMul.injective
      (by rw [toMul_ofMul, toMul_coe_embeddedUnitsInvariants]; exact Units.ext rfl)))
  subst hc_eq
  exact subgroupInvMap_characterCarryCocycle_of_mk_eq_artinMap τ' ψ_H hψ_H b ρ hρ

private theorem unitsCoeff_mem_fixedPoints_of_fixingSubgroup
    {E_v E_w : Type} [Field E_v] [Field E_w] [_root_.Algebra E_v E_w]
    {H : Subgroup (AbsoluteGaloisGroup E_v)}
    (τ' : E_w →ₐ[E_v] SeparableClosure E_v)
    (hH_eq : H = τ'.fieldRange.fixingSubgroup) (b : E_wˣ) :
    Additive.ofMul (Units.map (τ'.toRingHom : E_w →* SeparableClosure E_v) b) ∈
      FixedPoints.addSubgroup H (UnitsCoeff E_v) := by
  rw [FixedPoints.mem_addSubgroup]
  intro g
  have hg : g.val ∈ τ'.fieldRange.fixingSubgroup := hH_eq ▸ g.property
  have hemb : (embeddedUnitsInvariants E_v E_w τ' b : UnitsCoeff E_v) =
      .ofMul (Units.map (τ'.toRingHom : E_w →* SeparableClosure E_v) b) :=
    Additive.toMul.injective
      (by rw [toMul_coe_embeddedUnitsInvariants, toMul_ofMul]; exact Units.ext rfl)
  have hfix := (FixedPoints.mem_addSubgroup _ _ _).1
    (embeddedUnitsInvariants E_v E_w τ' b).property ⟨g.val, hg⟩
  rw [hemb] at hfix
  exact hfix

private theorem isOpen_ker_layerGroundCharacter
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] (Lay : NormalLayer G)
    (χ' : Additive (Group.Abelianization Lay.Gal) →+ AddCircle (1 : ℚ)) :
    IsOpen (((χ'.comp Group.Abelianization.of.toAdditive).comp
      (QuotientGroup.mk' Lay.relativeTop : Lay.ground.toSubgroup →* Lay.Gal).toAdditive).ker :
        Set (Additive Lay.ground.toSubgroup)) :=
  AddSubgroup.isOpen_mono
    (H₁ := Subgroup.toAddSubgroup (G := Lay.ground.toSubgroup) Lay.relativeTop)
    (fun u hu ↦ by simp [(QuotientGroup.eq_one_iff u.toMul).2 hu])
    ((Lay.ground.toSubgroup.subgroupOf_isOpen Lay.top.toSubgroup Lay.top.isOpen).preimage
      continuous_toMul)

private theorem character_artinMap_ofAdicCompletion_eq_apply
    {K : IntermediateField F (SeparableClosure F)} [NumberField K]
    (Lay : NormalLayer (AbsoluteGaloisGroup F))
    (hK : fixedField Lay.ground.toSubgroup = K)
    {v : HeightOneSpectrum (𝓞 F)} (w : HeightOneSpectrum (𝓞 K)) [w.asIdeal.LiesOver v.asIdeal]
    (τ' : w.adicCompletion K →ₐ[v.adicCompletion F] SeparableClosure (v.adicCompletion F))
    (τ : SeparableClosure F →ₐ[F] SeparableClosure (v.adicCompletion F))
    (hτ : ∀ x : K, τ x = τ' (algebraMap K (w.adicCompletion K) x))
    (b : (w.adicCompletion K)ˣ) (ρ : Field.absoluteGaloisGroup (w.adicCompletion K))
    (hρ : (ρ : Field.absoluteGaloisGroupAbelianization (w.adicCompletion K)) =
      artinMap (w.adicCompletion K) b)
    (u_F : Lay.ground)
    (hu_F : (u_F : AbsoluteGaloisGroup F) = TauCeti.absoluteGaloisGroupMap τ
      (absoluteGaloisGroupEquivFixingSubgroup (v.adicCompletion F) (w.adicCompletion K) τ'
        (absoluteGaloisGroupRestrictEquiv (w.adicCompletion K) ρ)).val)
    (χ' : Additive (Group.Abelianization Lay.Gal) →+ AddCircle (1 : ℚ)) :
    χ' ((globalClassFormation F).artinMap Lay
      (ideleClassLevelEquiv hK
        (.ofMul (IdeleGroup.ofAdicCompletion (𝓞 K) K w b : IdeleClassGroup (𝓞 K) K)))) =
    χ' (.ofMul (Group.Abelianization.of (u_F : Lay.Gal))) := by
  have hH_eq : Lay.ground.toSubgroup.comap (TauCeti.absoluteGaloisGroupMap τ :
      AbsoluteGaloisGroup (v.adicCompletion F) →* AbsoluteGaloisGroup F) =
      τ'.fieldRange.fixingSubgroup :=
    (toSubgroup_eq_fixingSubgroup_of_fixedField_eq hK) ▸
      comap_fixingSubgroup_eq_fixingSubgroup_fieldRange w τ' τ hτ
  let c : ContCohomology.H0 (Lay.ground.toSubgroup.comap (TauCeti.absoluteGaloisGroupMap τ :
      AbsoluteGaloisGroup (v.adicCompletion F) →* AbsoluteGaloisGroup F))
        (UnitsCoeff (v.adicCompletion F)) :=
    ⟨_, unitsCoeff_mem_fixedPoints_of_fixingSubgroup τ' hH_eq b⟩
  refine (character_artinMap_eq_ideleSumLocalInv Lay hK _ χ').trans <|
    (ideleSumLocalInv_artinCharacterCup_ofAdicCompletion Lay hK w τ' τ hτ b χ' _
      (isOpen_ker_layerGroundCharacter Lay χ') (fun _ ↦ rfl) c rfl).trans <|
    (local_subgroupInvMap_carry_eq_apply _ _ τ' hH_eq _ _ c b rfl ρ hρ).trans ?_
  have hu_eq : ((TauCeti.absoluteGaloisGroupMap τ).subgroupComap Lay.ground.toSubgroup).toMonoidHom
      ⟨(absoluteGaloisGroupEquivFixingSubgroup (v.adicCompletion F) (w.adicCompletion K) τ'
        (absoluteGaloisGroupRestrictEquiv (w.adicCompletion K) ρ)).val,
      hH_eq.symm.le (absoluteGaloisGroupEquivFixingSubgroup (v.adicCompletion F)
        (w.adicCompletion K) τ' (absoluteGaloisGroupRestrictEquiv
          (w.adicCompletion K) ρ)).property⟩ =
      u_F :=
    Subtype.ext ((ContinuousMonoidHom.subgroupComap_apply_coe _ _ _).trans hu_F.symm)
  simp only [AddMonoidHom.comp_apply, MonoidHom.toAdditive_apply_apply,
    QuotientGroup.mk'_apply]
  exact congrArg (fun x : Lay.ground ↦ χ' (.ofMul (Group.Abelianization.of (x : Lay.Gal)))) hu_eq

private def localCompletionAlgHomOfIntermediateField
    {K L : IntermediateField F (SeparableClosure F)} [NumberField K]
    [_root_.Algebra K L] [IsScalarTower K L (SeparableClosure F)]
    {v : HeightOneSpectrum (𝓞 F)} (w : HeightOneSpectrum (𝓞 K)) [w.asIdeal.LiesOver v.asIdeal]
    (τ' : w.adicCompletion K →ₐ[v.adicCompletion F] SeparableClosure (v.adicCompletion F))
    (τ : SeparableClosure F →ₐ[F] SeparableClosure (v.adicCompletion F))
    (hτ : ∀ x : K, τ x = τ' (algebraMap K (w.adicCompletion K) x)) :
    L →ₐ[K] AlgebraicClosure (w.adicCompletion K) :=
  let φ_sep := TauCeti.separableClosureRingEquiv (v.adicCompletion F) (w.adicCompletion K) τ'
  { ((separableClosure _ (AlgebraicClosure (w.adicCompletion K))).val.toRingHom.comp
      (φ_sep.symm.toRingHom.comp (τ.comp L.val).toRingHom)) with
    commutes' := fun x ↦ by
      have hx : ((algebraMap K L x : L) : SeparableClosure F) = x.val :=
        (IsScalarTower.algebraMap_apply K L (SeparableClosure F) x).symm
      change ((φ_sep.symm (τ ((algebraMap K L x : L) : SeparableClosure F)) :
          SeparableClosure (w.adicCompletion K)) : AlgebraicClosure (w.adicCompletion K)) =
        algebraMap K (AlgebraicClosure (w.adicCompletion K)) x
      rw [hx, hτ x, TauCeti.separableClosureRingEquiv_symm_apply_eq_algebraMap]
      rfl }

private theorem localCompletionAlgHomOfIntermediateField_apply
    {K L : IntermediateField F (SeparableClosure F)} [NumberField K]
    [_root_.Algebra K L] [IsScalarTower K L (SeparableClosure F)]
    {v : HeightOneSpectrum (𝓞 F)} (w : HeightOneSpectrum (𝓞 K)) [w.asIdeal.LiesOver v.asIdeal]
    (τ' : w.adicCompletion K →ₐ[v.adicCompletion F] SeparableClosure (v.adicCompletion F))
    (τ : SeparableClosure F →ₐ[F] SeparableClosure (v.adicCompletion F))
    (hτ : ∀ x : K, τ x = τ' (algebraMap K (w.adicCompletion K) x)) (z : L) :
    localCompletionAlgHomOfIntermediateField w τ' τ hτ z =
      (((TauCeti.separableClosureRingEquiv (v.adicCompletion F) (w.adicCompletion K) τ').symm
          (τ z.val) : SeparableClosure (w.adicCompletion K)) :
        AlgebraicClosure (w.adicCompletion K)) := (rfl)

private theorem localArtinAt_eq_of_algHom_commutes
    {E M : Type} [Field E] [NumberField E] [Field M] [NumberField M]
    [_root_.Algebra E M] [IsAbelianGalois E M]
    (w : HeightOneSpectrum (𝓞 E)) (b : (w.adicCompletion E)ˣ)
    (ρ : Field.absoluteGaloisGroup (w.adicCompletion E))
    (hρ : (ρ : Field.absoluteGaloisGroupAbelianization (w.adicCompletion E)) =
      artinMap (w.adicCompletion E) b)
    (jL : M →ₐ[E] AlgebraicClosure (w.adicCompletion E)) (σ : Gal(M/E))
    (hcomm : ∀ y : M, jL (σ y) = ρ.toRingEquiv (jL y)) :
    localArtinAt E M w b = Group.Abelianization.of σ :=
  localArtinAt_eq_of_mk_eq_artinMap w ρ hρ jL σ hcomm

private theorem separableClosureRingEquiv_symm_extend_apply
    {E_v E_w : Type} [Field E_v] [Field E_w] [_root_.Algebra E_v E_w]
    (τ' : E_w →ₐ[E_v] SeparableClosure E_v)
    (ρ : Field.absoluteGaloisGroup E_w) (x : SeparableClosure E_v) :
    ((((TauCeti.separableClosureRingEquiv E_v E_w τ').symm
        ((absoluteGaloisGroupEquivFixingSubgroup E_v E_w τ'
          (absoluteGaloisGroupRestrictEquiv E_w ρ)).val x)) :
      SeparableClosure E_w) : AlgebraicClosure E_w) =
    ρ.toRingEquiv
      ((((TauCeti.separableClosureRingEquiv E_v E_w τ').symm x) : SeparableClosure E_w) :
        AlgebraicClosure E_w) := by
  have hg := TauCeti.absoluteGaloisGroupEquivFixingSubgroup_apply E_v E_w τ'
    (absoluteGaloisGroupRestrictEquiv E_w ρ) x
  rw [hg, (TauCeti.separableClosureRingEquiv E_v E_w τ').symm_apply_apply]
  exact TauCeti.coe_absoluteGaloisGroupRestrictEquiv_apply _ ρ _

private theorem localCompletionAlgHom_commutes_of_restrictedLayer
    {K L : IntermediateField F (SeparableClosure F)} [NumberField K]
    [_root_.Algebra K L] [IsScalarTower K L (SeparableClosure F)]
    {v : HeightOneSpectrum (𝓞 F)} (w : HeightOneSpectrum (𝓞 K)) [w.asIdeal.LiesOver v.asIdeal]
    (τ' : w.adicCompletion K →ₐ[v.adicCompletion F] SeparableClosure (v.adicCompletion F))
    (τ : SeparableClosure F →ₐ[F] SeparableClosure (v.adicCompletion F))
    (hτ : ∀ x : K, τ x = τ' (algebraMap K (w.adicCompletion K) x))
    (ρ : Field.absoluteGaloisGroup (w.adicCompletion K))
    (u_F : AbsoluteGaloisGroup F)
    (hu_F : u_F = TauCeti.absoluteGaloisGroupMap τ
      (absoluteGaloisGroupEquivFixingSubgroup (v.adicCompletion F) (w.adicCompletion K) τ'
        (absoluteGaloisGroupRestrictEquiv (w.adicCompletion K) ρ)).val)
    (y z : L) (hz : z.val = u_F y.val) :
    localCompletionAlgHomOfIntermediateField w τ' τ hτ z =
      ρ.toRingEquiv (localCompletionAlgHomOfIntermediateField w τ' τ hτ y) := by
  have hj1 := localCompletionAlgHomOfIntermediateField_apply w τ' τ hτ z
  have hj2 := localCompletionAlgHomOfIntermediateField_apply w τ' τ hτ y
  have htz : τ z.val = (absoluteGaloisGroupEquivFixingSubgroup (v.adicCompletion F)
      (w.adicCompletion K) τ' (absoluteGaloisGroupRestrictEquiv (w.adicCompletion K) ρ)).val
        (τ y.val) := by
    rw [hz, hu_F]
    exact TauCeti.absoluteGaloisGroupMap_commutes τ _ y.val
  rw [hj1, hj2, htz]
  exact separableClosureRingEquiv_symm_extend_apply τ' ρ (τ y.val)

private theorem of_ideleClassArtinMap_ofAdicCompletion
    {E M : Type} [Field E] [NumberField E] [Field M] [NumberField M]
    [_root_.Algebra E M] [IsAbelianGalois E M]
    (w : HeightOneSpectrum (𝓞 E)) (b : (w.adicCompletion E)ˣ) :
    Group.Abelianization.of (ideleClassArtinMap E M (IdeleClassGroup.ofAdicCompletion (𝓞 E) E w b))
      =
      localArtinAt E M w b := by
  rw [of_ideleClassArtinMap E M IsSepClosed.lift, IdeleClassGroup.ofAdicCompletion_apply,
    globalArtinMap_local, toMul_ofMul]

private theorem artinMap_restrictedLayer_ofAdicCompletion_eq_of
    {K : IntermediateField F (SeparableClosure F)} [NumberField K]
    (Lay : NormalLayer (AbsoluteGaloisGroup F))
    (hK : fixedField Lay.ground.toSubgroup = K)
    {v : HeightOneSpectrum (𝓞 F)} (w : HeightOneSpectrum (𝓞 K)) [w.asIdeal.LiesOver v.asIdeal]
    (τ' : w.adicCompletion K →ₐ[v.adicCompletion F] SeparableClosure (v.adicCompletion F))
    (τ : SeparableClosure F →ₐ[F] SeparableClosure (v.adicCompletion F))
    (hτ : ∀ x : K, τ x = τ' (algebraMap K (w.adicCompletion K) x))
    (b : (w.adicCompletion K)ˣ) (ρ : Field.absoluteGaloisGroup (w.adicCompletion K))
    (hρ : (ρ : Field.absoluteGaloisGroupAbelianization (w.adicCompletion K)) =
      artinMap (w.adicCompletion K) b)
    (u_F : Lay.ground)
    (hu_F : (u_F : AbsoluteGaloisGroup F) = TauCeti.absoluteGaloisGroupMap τ
      (absoluteGaloisGroupEquivFixingSubgroup (v.adicCompletion F) (w.adicCompletion K) τ'
        (absoluteGaloisGroupRestrictEquiv (w.adicCompletion K) ρ)).val) :
    ((globalClassFormation F).artinMap Lay
      (ideleClassLevelEquiv hK
        (.ofMul (IdeleClassGroup.ofAdicCompletion (𝓞 K) K w b)))).toMul =
      Group.Abelianization.of (u_F : Lay.Gal) := by
  apply Additive.ofMul.injective
  refine sub_eq_zero.mp (CharacterModule.eq_zero_of_character_apply fun χ₀ ↦ ?_)
  let χ' : Additive (Group.Abelianization Lay.Gal) →+ AddCircle (1 : ℚ) := χ₀
  rw [map_sub, sub_eq_zero, ofMul_toMul, IdeleClassGroup.ofAdicCompletion_apply]
  exact character_artinMap_ofAdicCompletion_eq_apply Lay hK w τ' τ hτ b ρ hρ u_F hu_F χ'

private theorem exists_algHom_extending_subfield
    {E M : Type} [Field E] [Field M] [_root_.Algebra E M] [IsSepClosed M]
    (K : IntermediateField E (SeparableClosure E)) (φK : K →ₐ[E] M) :
    ∃ τ : SeparableClosure E →ₐ[E] M, ∀ x : K, τ x = φK x := by
  have _ : Algebra.IsSeparable K (SeparableClosure E) :=
    Algebra.isSeparable_tower_top_of_isSeparable E K (SeparableClosure E)
  let _ : _root_.Algebra K M := φK.toRingHom.toAlgebra
  let ψ : SeparableClosure E →ₐ[K] M := IsSepClosed.lift
  refine ⟨{ ψ.toRingHom with commutes' := fun r ↦ ?_ }, fun x ↦ ψ.commutes x⟩
  have hr : algebraMap E (SeparableClosure E) r =
      algebraMap K (SeparableClosure E) (algebraMap E K r) :=
    IsScalarTower.algebraMap_apply E K (SeparableClosure E) r
  have h1 : ψ (algebraMap E (SeparableClosure E) r) = φK (algebraMap E K r) := by
    rw [hr, ψ.commutes]; rfl
  exact h1.trans (φK.commutes r)

private theorem exists_tau_extending_adicCompletion
    {K : IntermediateField F (SeparableClosure F)} [NumberField K]
    {v : HeightOneSpectrum (𝓞 F)} (w : HeightOneSpectrum (𝓞 K))
    [w.asIdeal.LiesOver v.asIdeal] :
    ∃ (τ' : w.adicCompletion K →ₐ[v.adicCompletion F] SeparableClosure (v.adicCompletion F))
      (τ : SeparableClosure F →ₐ[F] SeparableClosure (v.adicCompletion F)),
      ∀ x : K, τ x = τ' (algebraMap K (w.adicCompletion K) x) := by
  let τ' : w.adicCompletion K →ₐ[v.adicCompletion F] SeparableClosure (v.adicCompletion F) :=
    IsSepClosed.lift
  let φK : K →ₐ[F] SeparableClosure (v.adicCompletion F) :=
    (τ'.restrictScalars F).comp (IsScalarTower.toAlgHom F K (w.adicCompletion K))
  obtain ⟨τ, hτ⟩ := exists_algHom_extending_subfield K φK
  exact ⟨τ', τ, hτ⟩

private theorem mem_layerGround_of_fixingSubgroup
    {K : IntermediateField F (SeparableClosure F)} [NumberField K]
    (Lay : NormalLayer (AbsoluteGaloisGroup F))
    (hK : fixedField Lay.ground.toSubgroup = K)
    {v : HeightOneSpectrum (𝓞 F)} (w : HeightOneSpectrum (𝓞 K)) [w.asIdeal.LiesOver v.asIdeal]
    (τ' : w.adicCompletion K →ₐ[v.adicCompletion F] SeparableClosure (v.adicCompletion F))
    (τ : SeparableClosure F →ₐ[F] SeparableClosure (v.adicCompletion F))
    (hτ : ∀ x : K, τ x = τ' (algebraMap K (w.adicCompletion K) x))
    (g : AbsoluteGaloisGroup (v.adicCompletion F)) (hg : g ∈ τ'.fieldRange.fixingSubgroup) :
    TauCeti.absoluteGaloisGroupMap τ g ∈ Lay.ground.toSubgroup := by
  rw [toSubgroup_eq_fixingSubgroup_of_fixedField_eq hK]
  change g ∈ K.fixingSubgroup.comap (TauCeti.absoluteGaloisGroupMap τ :
    AbsoluteGaloisGroup (v.adicCompletion F) →* AbsoluteGaloisGroup F)
  rw [comap_fixingSubgroup_eq_fixingSubgroup_fieldRange w τ' τ hτ]
  exact hg

private theorem localArtinAt_eq_of_restrictedLayer_elem
    {K L : IntermediateField F (SeparableClosure F)} [NumberField K] [NumberField L]
    [_root_.Algebra K L] [IsScalarTower K L (SeparableClosure F)] [IsAbelianGalois K L]
    (Lay : NormalLayer (AbsoluteGaloisGroup F))
    (hK : fixedField Lay.ground.toSubgroup = K)
    (hL : fixedField Lay.top.toSubgroup = L)
    {v : HeightOneSpectrum (𝓞 F)} (w : HeightOneSpectrum (𝓞 K)) [w.asIdeal.LiesOver v.asIdeal]
    (τ' : w.adicCompletion K →ₐ[v.adicCompletion F] SeparableClosure (v.adicCompletion F))
    (τ : SeparableClosure F →ₐ[F] SeparableClosure (v.adicCompletion F))
    (hτ : ∀ x : K, τ x = τ' (algebraMap K (w.adicCompletion K) x))
    (b : (w.adicCompletion K)ˣ) (ρ : Field.absoluteGaloisGroup (w.adicCompletion K))
    (hρ : (ρ : Field.absoluteGaloisGroupAbelianization (w.adicCompletion K)) =
      artinMap (w.adicCompletion K) b)
    (u_F : Lay.ground)
    (hu_F : (u_F : AbsoluteGaloisGroup F) = TauCeti.absoluteGaloisGroupMap τ
      (absoluteGaloisGroupEquivFixingSubgroup (v.adicCompletion F) (w.adicCompletion K) τ'
        (absoluteGaloisGroupRestrictEquiv (w.adicCompletion K) ρ)).val) :
    localArtinAt K L w b =
      Group.Abelianization.of (Lay.galEquivOfFixedField hK hL (u_F : Lay.Gal)) :=
  localArtinAt_eq_of_algHom_commutes w b ρ hρ
    (localCompletionAlgHomOfIntermediateField w τ' τ hτ (L := L))
    (Lay.galEquivOfFixedField hK hL (u_F : Lay.Gal)) fun y ↦
      localCompletionAlgHom_commutes_of_restrictedLayer w τ' τ hτ ρ u_F.val hu_F y _
        (Lay.coe_galEquivOfFixedField_mk_apply hK hL u_F y)

private theorem artinMap_restrictedLayer_ofAdicCompletion_under
    {K L : IntermediateField F (SeparableClosure F)} [NumberField K] [NumberField L]
    [_root_.Algebra K L] [IsScalarTower K L (SeparableClosure F)] [IsAbelianGalois K L]
    (Lay : NormalLayer (AbsoluteGaloisGroup F))
    (hK : fixedField Lay.ground.toSubgroup = K)
    (hL : fixedField Lay.top.toSubgroup = L)
    {v : HeightOneSpectrum (𝓞 F)} (w : HeightOneSpectrum (𝓞 K)) [w.asIdeal.LiesOver v.asIdeal]
    (b : (w.adicCompletion K)ˣ) :
    (Lay.galEquivOfFixedField hK hL).abelianizationCongr (((globalClassFormation F).artinMap Lay
      (ideleClassLevelEquiv hK
        (.ofMul (IdeleClassGroup.ofAdicCompletion (𝓞 K) K w b)))).toMul) =
    Group.Abelianization.of
      (ideleClassArtinMap K L (IdeleClassGroup.ofAdicCompletion (𝓞 K) K w b)) := by
  obtain ⟨τ', τ, hτ⟩ := exists_tau_extending_adicCompletion w (v := v)
  obtain ⟨ρ, hρ⟩ := QuotientGroup.mk_surjective (artinMap (w.adicCompletion K) b)
  let g_fix : τ'.fieldRange.fixingSubgroup :=
    absoluteGaloisGroupEquivFixingSubgroup (v.adicCompletion F)
      (w.adicCompletion K) τ' (absoluteGaloisGroupRestrictEquiv (w.adicCompletion K) ρ)
  have hmem := mem_layerGround_of_fixingSubgroup Lay hK w τ' τ hτ
  let u_F : Lay.ground :=
    ⟨TauCeti.absoluteGaloisGroupMap τ g_fix.val, hmem g_fix.val g_fix.property⟩
  rw [of_ideleClassArtinMap_ofAdicCompletion w b,
    artinMap_restrictedLayer_ofAdicCompletion_eq_of Lay hK w τ' τ hτ b ρ hρ u_F rfl,
    Group.abelianizationCongr_of]
  exact (localArtinAt_eq_of_restrictedLayer_elem Lay hK hL w τ' τ hτ b ρ hρ u_F rfl).symm

private theorem artinMap_restrictedLayer_ofAdicCompletion
    {K L : IntermediateField F (SeparableClosure F)} [NumberField K] [NumberField L]
    [_root_.Algebra K L] [IsScalarTower K L (SeparableClosure F)] [IsAbelianGalois K L]
    (Lay : NormalLayer (AbsoluteGaloisGroup F))
    (hK : fixedField Lay.ground.toSubgroup = K)
    (hL : fixedField Lay.top.toSubgroup = L)
    (w : HeightOneSpectrum (𝓞 K)) (b : (w.adicCompletion K)ˣ) :
    (Lay.galEquivOfFixedField hK hL).abelianizationCongr (((globalClassFormation F).artinMap Lay
      (ideleClassLevelEquiv hK
        (.ofMul (IdeleClassGroup.ofAdicCompletion (𝓞 K) K w b)))).toMul) =
    Group.Abelianization.of (ideleClassArtinMap K L (IdeleClassGroup.ofAdicCompletion (𝓞 K) K w b))
      :=
  artinMap_restrictedLayer_ofAdicCompletion_under Lay hK hL w b (v := w.under (𝓞 F))

/-- **Restricted-layer global Artin comparison**: for finite Galois subextensions `K ≤ L` of
`SeparableClosure F` over a number field `F` with `L/K` abelian, if `Lay` has ground fixed field `K`
and top fixed field `L`, then `(globalClassFormation F).artinMap Lay` transported along
`ideleClassLevelEquiv` and `galEquivOfFixedField` coincides with `ideleClassArtinMap K L`. -/
theorem artinMap_restrictedLayer_eq_ideleClassArtinMap
    {K L : IntermediateField F (SeparableClosure F)} [NumberField K] [NumberField L]
    [_root_.Algebra K L] [IsScalarTower K L (SeparableClosure F)] [IsAbelianGalois K L]
    (Lay : NormalLayer (AbsoluteGaloisGroup F))
    (hK : fixedField Lay.ground.toSubgroup = K)
    (hL : fixedField Lay.top.toSubgroup = L)
    (c : IdeleClassGroup (𝓞 K) K) :
    (Lay.galEquivOfFixedField hK hL).abelianizationCongr (((globalClassFormation F).artinMap Lay
      (ideleClassLevelEquiv hK (.ofMul c))).toMul) =
    Group.Abelianization.of (ideleClassArtinMap K L c) := by
  let eGal := Lay.galEquivOfFixedField hK hL
  let f₁ : IdeleClassGroup (𝓞 K) K →* Group.Abelianization Gal(L/K) :=
    eGal.abelianizationCongr.toMonoidHom.comp <|
      (AddMonoidHom.toMultiplicativeLeft ((globalClassFormation F).artinMap Lay)).comp <|
        AddMonoidHom.toMultiplicativeRight (ideleClassLevelEquiv hK).toAddMonoidHom
  let f₂ : IdeleClassGroup (𝓞 K) K →* Group.Abelianization Gal(L/K) :=
    (Group.Abelianization.of (G := Gal(L/K))).comp (ideleClassArtinMap K L)
  suffices hf : f₁ = f₂ from DFunLike.congr_fun hf c
  have hker₁ : f₁.ker = (ideleClassNormMap K L :
      IdeleClassGroup (𝓞 L) L →* IdeleClassGroup (𝓞 K) K).range := by
    ext d; rw [MonoidHom.mem_ker]
    change eGal.abelianizationCongr (((globalClassFormation F).artinMap Lay
      (ideleClassLevelEquiv hK (.ofMul d))).toMul) = 1 ↔ _
    rw [EmbeddingLike.map_eq_one_iff, toMul_eq_one, ClassFormation.artinMap_eq_zero_iff,
      Lay.ideleClassLevelEquiv_mem_normSubgroup_iff hK hL]
  have hker₂ : f₂.ker = (ideleClassNormMap K L :
      IdeleClassGroup (𝓞 L) L →* IdeleClassGroup (𝓞 K) K).range := by
    open scoped IsMulCommutative in
    rw [← ker_ideleClassArtinMap K L]; ext d; rw [MonoidHom.mem_ker, MonoidHom.mem_ker]
    change Group.Abelianization.of (ideleClassArtinMap K L d) = 1 ↔ ideleClassArtinMap K L d = 1
    rw [← map_one (Group.Abelianization.of (G := Gal(L/K)))]
    exact Group.Abelianization.of_injective.eq_iff
  obtain ⟨𝔪, h𝔪⟩ := exists_raySubgroup_le_of_isOpen _ (isOpen_range_ideleClassNormMap K L)
  exact ideleClassGroup_hom_ext_of_raySubgroup_le (hker₁.symm ▸ h𝔪) (hker₂.symm ▸ h𝔪)
    fun w _ b _ ↦ artinMap_restrictedLayer_ofAdicCompletion Lay hK hL w b

end RestrictedLayerArtin

/-! ### Norm-subgroup realization and Galois-invariance descent -/

/-- Realization of a finite-index open norm subgroup of `C_E` as a finite abelian extension of `E`
inside any separably closed `E`-algebra `Ω`. -/
theorem exists_intermediateField_normSubgroup_eq_of_open
    (E Ω : Type) [Field E] [NumberField E] [Field Ω] [_root_.Algebra E Ω] [IsSepClosed Ω]
    (N : Subgroup (IdeleClassGroup (𝓞 E) E))
    (hopen : IsOpen (N : Set (IdeleClassGroup (𝓞 E) E))) [hfin : N.FiniteIndex] :
    ∃ (L₀ : IntermediateField E Ω) (_ : FiniteDimensional E L₀) (_ : NumberField L₀)
      (_ : IsAbelianGalois E L₀),
      (ideleClassNormMap E L₀ :
        IdeleClassGroup (𝓞 L₀) L₀ →* IdeleClassGroup (𝓞 E) E).range = N := by
  let N_E : GlobalNormSubgroups E := ⟨⟨N, hopen⟩, hfin⟩
  let V₀ := globalClassField N_E
  have _ : IsAbelianGalois E (classField E V₀.val) := isAbelianGalois_classField_iff.mpr V₀.property
  have hnorm₀ : (ideleClassNormMap E (classField E V₀.val) :
      IdeleClassGroup (𝓞 (classField E V₀.val)) (classField E V₀.val) →*
        IdeleClassGroup (𝓞 E) E).range = N := by
    rw [← globalNormSubgroup_eq_range_classField E V₀.val]
    exact globalClassField_normSubgroup N_E
  let ι : classField E V₀.val →ₐ[E] Ω := IsSepClosed.lift
  have _ : FiniteDimensional E ι.fieldRange := ι.toLinearMap.finiteDimensional_range
  have _ : NumberField ι.fieldRange := .of_module_finite E _
  have _ : IsAbelianGalois E ι.fieldRange :=
    IsAbelianGalois.of_algHom ι.equivFieldRange.symm.toAlgHom
  refine ⟨ι.fieldRange, inferInstance, inferInstance, inferInstance, ?_⟩
  exact (range_ideleClassNormMap_eq_of_algEquiv ι.equivFieldRange).symm.trans hnorm₀

private theorem ideleClassEquiv_ideleClassNormMap_of_ringEquiv
    {K K' L L' : Type} [Field K] [NumberField K] [Field K'] [NumberField K']
    [Field L] [NumberField L] [Field L'] [NumberField L']
    [_root_.Algebra K L] [_root_.Algebra K' L']
    (eK : K ≃+* K') (eL : L ≃+* L')
    (hcomm : ∀ x : K, eL (algebraMap K L x) = algebraMap K' L' (eK x))
    (c : IdeleClassGroup (𝓞 L) L) :
    ideleClassEquiv eK (ideleClassNormMap K L c) =
      ideleClassNormMap K' L' (ideleClassEquiv eL c) := by
  have hnorm_elem (x : L) : eK (Algebra.norm K x) = Algebra.norm K' (eL x) := by
    rw [Algebra.norm_eq_of_equiv_equiv eK eL (RingHom.ext fun k ↦ (hcomm k).symm) x,
      RingEquiv.apply_symm_apply]
  have hadele (a : AdeleRing (𝓞 L) L) :
      adeleEquiv K K' eK (adeleNorm K L a) = adeleNorm K' L' (adeleEquiv L L' eL a) := by
    refine Prod.ext ?_ ?_
    · rw [adeleEquiv_fst, adeleNorm_fst, adeleNorm_fst, adeleEquiv_fst]
      refine congrFun ((InfiniteAdeleRing.denseRange_algebraMap L).equalizer
        ((continuous_infiniteAdeleEquiv K K' eK).comp (continuous_infiniteAdeleNorm K L))
        ((continuous_infiniteAdeleNorm K' L').comp (continuous_infiniteAdeleEquiv L L' eL))
        (funext fun x ↦ ?_)) a.1
      simp only [Function.comp_apply, infiniteAdeleNorm_algebraMap,
        infiniteAdeleEquiv_algebraMap, hnorm_elem]
    · rw [adeleEquiv_snd, adeleNorm_snd, adeleNorm_snd, adeleEquiv_snd]
      refine congrFun ((FiniteAdeleRing.denseRange_algebraMap (𝓞 L) L).equalizer
        ((continuous_finiteAdeleEquiv K K' eK).comp (continuous_finiteAdeleNorm K L))
        ((continuous_finiteAdeleNorm K' L').comp (continuous_finiteAdeleEquiv L L' eL))
        (funext fun x ↦ ?_)) a.2
      simp only [Function.comp_apply, finiteAdeleNorm_algebraMap,
        finiteAdeleEquiv_algebraMap, hnorm_elem]
  induction c using QuotientGroup.induction_on with
  | H a =>
    rw [ideleClassNormMap_mk, ideleClassEquiv_mk, ideleClassEquiv_mk, ideleClassNormMap_mk]
    refine congrArg QuotientGroup.mk (Units.ext ?_)
    rw [Units.coe_map, coe_ideleNormMap, coe_ideleNormMap, Units.coe_map]
    exact hadele a

private theorem isAbelianGalois_of_semilinear_ringEquiv
    {K L L' : Type} [Field K] [Field L] [Field L']
    [_root_.Algebra K L] [_root_.Algebra K L'] [IsGalois K L'] [IsAbelianGalois K L]
    (eK : K ≃+* K) (eL : L ≃+* L')
    (hcomm : ∀ x : K, eL (algebraMap K L x) = algebraMap K L' (eK x)) :
    IsAbelianGalois K L' := by
  let φ_aut : Gal(L'/K) →* Gal(L/K) :=
    { toFun := fun τ ↦
        AlgEquiv.ofCommutes (eL.trans (τ.toRingEquiv.trans eL.symm)) fun x ↦ by
          change eL.symm (τ (eL (algebraMap K L x))) = algebraMap K L x
          rw [hcomm x, τ.commutes (eK x), ← hcomm x]
          exact eL.symm_apply_apply _
      map_one' := AlgEquiv.ext fun x ↦ eL.symm_apply_apply x
      map_mul' := fun τ₁ τ₂ ↦ AlgEquiv.ext fun x ↦ by
        change eL.symm (τ₁ (τ₂ (eL x))) = eL.symm (τ₁ (eL (eL.symm (τ₂ (eL x)))))
        rw [eL.apply_symm_apply] }
  have hφ_inj : Function.Injective φ_aut := fun τ₁ τ₂ h ↦ AlgEquiv.ext fun z ↦ by
    obtain ⟨w, rfl⟩ := eL.surjective z
    exact eL.symm.injective (DFunLike.congr_fun h w)
  exact { toIsMulCommutative :=
    ⟨⟨fun a b ↦ hφ_inj <| by
      rw [map_mul, map_mul]
      exact (TauCeti.algEquiv_commute_of_isAbelianGalois (K := K) (L := L) _ _).eq⟩⟩ }

private theorem nonempty_algHom_of_galois_invariant_ideleClassNorm_range
    {K L L' : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field L'] [NumberField L'] [_root_.Algebra K L] [_root_.Algebra K L']
    [IsAbelianGalois K L] [IsGalois K L']
    (σ₀ : K ≃+* K) (eLL' : L ≃+* L')
    (hcomm_K : ∀ x : K, eLL' (algebraMap K L x) = algebraMap K L' (σ₀ x))
    (hpre : ∀ c : IdeleClassGroup (𝓞 K) K,
      c ∈ (ideleClassNormMap K L :
        IdeleClassGroup (𝓞 L) L →* IdeleClassGroup (𝓞 K) K).range →
      ∃ cL : IdeleClassGroup (𝓞 L) L,
        ideleClassEquiv σ₀ (ideleClassNormMap K L cL) = c) :
    Nonempty (L' →ₐ[K] L) := by
  have _ : IsAbelianGalois K L' :=
    isAbelianGalois_of_semilinear_ringEquiv σ₀ eLL' hcomm_K
  refine (range_ideleClassNormMap_le_iff_nonempty_algHom L L').mp fun c hc ↦ ?_
  obtain ⟨cL, hcL⟩ := hpre c hc
  refine ⟨ideleClassEquiv eLL' cL, ?_⟩
  change ideleClassNormMap K L' (ideleClassEquiv eLL' cL) = c
  rw [← ideleClassEquiv_ideleClassNormMap_of_ringEquiv σ₀ eLL' hcomm_K]
  exact hcL

private theorem mem_of_algHom_subfield
    {F : Type} [Field F]
    {K L L' : IntermediateField F (SeparableClosure F)}
    [_root_.Algebra K L] [_root_.Algebra K L']
    [IsScalarTower K L (SeparableClosure F)] [IsScalarTower K L' (SeparableClosure F)]
    [Normal K L] (f : L' →ₐ[K] L) {y : SeparableClosure F} (hy : y ∈ L') :
    y ∈ L := by
  let f_emb : L' →ₐ[K] SeparableClosure F :=
    (IsScalarTower.toAlgHom K L (SeparableClosure F)).comp f
  let j_emb : L' →ₐ[K] SeparableClosure F := IsScalarTower.toAlgHom K L' (SeparableClosure F)
  let τ_K : Gal(SeparableClosure F/K) :=
    (f_emb.equivFieldRange.symm.trans j_emb.equivFieldRange).liftNormal (SeparableClosure F)
  have hy_eq : y = τ_K (algebraMap L (SeparableClosure F) (f ⟨y, hy⟩)) :=
    (AlgHom.liftNormal_equivFieldRange_apply f_emb j_emb ⟨y, hy⟩).symm
  have hcomm := AlgEquiv.restrictNormal_commutes τ_K L (f ⟨y, hy⟩)
  have hcomm' : ((τ_K.restrictNormal L (f ⟨y, hy⟩) : L) : SeparableClosure F) =
      τ_K (algebraMap L (SeparableClosure F) (f ⟨y, hy⟩)) := hcomm
  rw [hy_eq, ← hcomm']
  exact (τ_K.restrictNormal L (f ⟨y, hy⟩)).property

private theorem exists_conjugate_algHom
    {F : Type} [Field F] [NumberField F]
    {K L : IntermediateField F (SeparableClosure F)} [IsGalois F K]
    [NumberField K] [NumberField L]
    [_root_.Algebra K L] [IsScalarTower K L (SeparableClosure F)]
    [IsAbelianGalois K L]
    (hinv : ∀ (σ : Gal(K/F)) (c : IdeleClassGroup (𝓞 K) K),
      @HSMul.hSMul _ _ _ (@instHSMul _ _ (ideleClassMulDistribMulAction F K).toSMul) σ c ∈
        (ideleClassNormMap K L :
          IdeleClassGroup (𝓞 L) L →* IdeleClassGroup (𝓞 K) K).range ↔
      c ∈ (ideleClassNormMap K L :
        IdeleClassGroup (𝓞 L) L →* IdeleClassGroup (𝓞 K) K).range)
    (g : Gal(SeparableClosure F/F))
    (L' : IntermediateField F (SeparableClosure F))
    (hL' : L' = L.map g.toAlgHom) (hKL' : K ≤ L') :
    let _ : _root_.Algebra K L' := (IntermediateField.inclusion hKL').toAlgebra
    Nonempty (L' →ₐ[K] L) := by
  intro _
  have _ : IsScalarTower K L' (SeparableClosure F) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let eLL' : L ≃ₐ[F] L' := hL' ▸ IntermediateField.equivMap L g.toAlgHom
  have _ : FiniteDimensional F L' := LinearEquiv.finiteDimensional eLL'.toLinearEquiv
  have _ : NumberField L' := NumberField.of_module_finite F L'
  let σ₀ : Gal(K/F) := g.restrictNormal K
  have hcomm_K (x : K) : eLL' (algebraMap K L x) = algebraMap K L' (σ₀ x) := by
    subst hL'
    apply Subtype.ext
    have hx1 : ((algebraMap K L x : L) : SeparableClosure F) = x.val :=
      (IsScalarTower.algebraMap_apply K L (SeparableClosure F) x).symm
    have hx2 : ((algebraMap K (L.map g.toAlgHom) (σ₀ x) : L.map g.toAlgHom) :
        SeparableClosure F) = (σ₀ x).val :=
      (IsScalarTower.algebraMap_apply K (L.map g.toAlgHom) (SeparableClosure F) (σ₀ x)).symm
    change g ((algebraMap K L x : L) : SeparableClosure F) =
      ((algebraMap K (L.map g.toAlgHom) (σ₀ x) : L.map g.toAlgHom) : SeparableClosure F)
    rw [hx1, hx2]
    exact (AlgEquiv.restrictNormal_commutes g K x).symm
  have _ : Normal K L' :=
    Normal.of_equiv_equiv (f := σ₀.toRingEquiv) (g := eLL'.toRingEquiv)
      (RingHom.ext fun x ↦ (hcomm_K x).symm)
  have _ : Algebra.IsSeparable K L' := Algebra.isSeparable_tower_top_of_isSeparable F K L'
  have _ : IsGalois K L' := ⟨⟩
  let _ : SMul Gal(K/F) (IdeleClassGroup (𝓞 K) K) := (ideleClassMulDistribMulAction F K).toSMul
  have hsmul (d : IdeleClassGroup (𝓞 K) K) :
      ideleClassEquiv σ₀.toRingEquiv d = σ₀ • d := by
    induction d using QuotientGroup.induction_on with
    | H a =>
      rw [ideleClassEquiv_mk, ideleClass_smul_mk, idele_smul_def]
      exact congrArg QuotientGroup.mk (Units.ext (adeleGaloisAction_apply F K σ₀ a).symm)
  exact nonempty_algHom_of_galois_invariant_ideleClassNorm_range
    σ₀.toRingEquiv eLL'.toRingEquiv hcomm_K fun c hc ↦ by
      obtain ⟨cL, hcL⟩ := (hinv σ₀⁻¹ c).mpr hc
      refine ⟨cL, ?_⟩
      change ideleClassEquiv σ₀.toRingEquiv ((ideleClassNormMap K L :
        IdeleClassGroup (𝓞 L) L →* IdeleClassGroup (𝓞 K) K) cL) = c
      rw [hcL, hsmul, smul_inv_smul]

/-- **Normality from Galois-invariant norm subgroup**: if `K/F` is Galois and `L/K` is an abelian
extension inside `SeparableClosure F` whose norm subgroup `N_{L/K}(C_L)` is `Gal(K/F)`-invariant,
then `L` is normal over `F`. -/
theorem normal_of_galois_invariant_ideleClassNorm_range
    {F : Type} [Field F] [NumberField F]
    {K L : IntermediateField F (SeparableClosure F)} [IsGalois F K]
    [NumberField K] [NumberField L]
    (hKL : K ≤ L) [_root_.Algebra K L] [IsScalarTower K L (SeparableClosure F)]
    [IsAbelianGalois K L]
    (hinv : ∀ (σ : Gal(K/F)) (c : IdeleClassGroup (𝓞 K) K),
      @HSMul.hSMul _ _ _ (@instHSMul _ _ (ideleClassMulDistribMulAction F K).toSMul) σ c ∈
        (ideleClassNormMap K L :
          IdeleClassGroup (𝓞 L) L →* IdeleClassGroup (𝓞 K) K).range ↔
      c ∈ (ideleClassNormMap K L :
        IdeleClassGroup (𝓞 L) L →* IdeleClassGroup (𝓞 K) K).range) :
    Normal F L := by
  refine normal_iff_forall_map_le'.mpr fun g y hy ↦ ?_
  have hKL' : K ≤ L.map g.toAlgHom := by
    rw [← normal_iff_forall_map_eq'.mp (inferInstance : Normal F K) g]
    exact IntermediateField.map_mono g.toAlgHom hKL
  let _ : _root_.Algebra K (L.map g.toAlgHom) := (IntermediateField.inclusion hKL').toAlgebra
  have _ : IsScalarTower K (L.map g.toAlgHom) (SeparableClosure F) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨f⟩ := exists_conjugate_algHom hinv g (L.map g.toAlgHom) rfl hKL'
  exact mem_of_algHom_subfield f hy

end TauCeti.Algebra.SchacherSonnProof
