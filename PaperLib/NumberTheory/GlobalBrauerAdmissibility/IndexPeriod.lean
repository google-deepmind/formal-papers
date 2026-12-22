module

public import PaperLib.NumberTheory.ClassFieldTheory.GlobalBrauerAdmissibility.SchurIndex
public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.BaseChange
public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.CentralSimple.Basic

import TauCeti.Algebra.BrauerGroup.Division
import TauCeti.Algebra.CentralSimple.FiniteGalois
import TauCeti.Algebra.CrossedProduct.BaseChange.Algebra

/-!
# Brauer Period, Cohomological Base-Change Naturality, and Brauer's Prime-Divisor Theorem

This module proves scalar-extension naturality of the cohomological Brauer comparison isomorphism
along arbitrary field extensions, and deduces period--index divisibility, coprime index
multiplicativity, division-algebra tensor product closure, and Brauer's prime-divisor theorem:

1. **Scalar-extension naturality of the cohomological Brauer comparison**:
   `TauCeti.ClassFieldTheory.brauerGroupEquivBr_baseChange` for arbitrary (not necessarily finite
   or algebraic) field extensions `F/K`.
2. **Period--index relations, coprime multiplicativity, and Brauer's prime-divisor theorem**:
   `TauCeti.BrauerGroup.pow_index_eq_one`, `TauCeti.BrauerGroup.isOfFinOrder`,
   `TauCeti.BrauerGroup.orderOf_dvd_index`, `TauCeti.BrauerGroup.index_mul_dvd`,
   `TauCeti.BrauerGroup.index_pow_dvd`, `TauCeti.BrauerGroup.index_mul_of_coprime`,
   `TauCeti.BrauerGroup.index_finset_prod_of_pairwise_coprime`,
   `TauCeti.Algebra.forall_isUnit_tensorProduct_of_coprime_deg`,
   `TauCeti.BrauerGroup.prime_dvd_index_iff_dvd_orderOf`, and the active nontrivial witness
   `TauCeti.BrauerGroup.orderOf_mk_real_quaternion` on `ℍ[ℝ]`.

## Main declarations

* `TauCeti.ClassFieldTheory.brauerGroupEquivBr_baseChange`: naturality of `brauerGroupEquivBr`
  with respect to `BrauerGroup.baseChange` and `brBaseChange` along arbitrary field extensions.
* `TauCeti.BrauerGroup.pow_finrank_eq_one_of_isSeparable_of_baseChange_eq_one`,
  `TauCeti.BrauerGroup.pow_index_eq_one`, `TauCeti.BrauerGroup.isOfFinOrder`,
  `TauCeti.BrauerGroup.orderOf_pos`, `TauCeti.BrauerGroup.orderOf_dvd_index`,
  `TauCeti.BrauerGroup.index_mul_dvd`, `TauCeti.BrauerGroup.index_pow_dvd`: period--index
  divisibility and submultiplicativity.
* `TauCeti.BrauerGroup.index_mul_of_coprime`,
  `TauCeti.BrauerGroup.index_finset_prod_of_pairwise_coprime`,
  `TauCeti.Algebra.forall_isUnit_tensorProduct_of_coprime_deg`: coprime index multiplicativity and
  division-algebra tensor product closure.
* `TauCeti.BrauerGroup.prime_dvd_index_iff_dvd_orderOf`: Brauer's prime-divisor theorem equating
  the prime divisors of the Schur index and the period.
* `TauCeti.BrauerGroup.orderOf_mk_real_quaternion`: active nontrivial witness on `ℍ[ℝ]`.
-/

public section

namespace TauCeti

open Module
open scoped TensorProduct

universe u

/-! ### Base-change naturality of the cohomological Brauer comparison -/

namespace ClassFieldTheory

open IntermediateField ContCohomology

private noncomputable def scalarExtendCrossedProduct
    {L F E M : Type u} [Field L] [Field F] [Field E] [Field M]
    [Algebra L F] [Algebra L E] [Algebra F M]
    (ιE : E →+* M) (hcomm : ∀ x : L, ιE (algebraMap L E x) = algebraMap F M (algebraMap L F x))
    [FiniteDimensional L E] [IsGalois L E] [FiniteDimensional F M] [IsGalois F M]
    (π : (M ≃ₐ[F] M) ≃* (E ≃ₐ[L] E))
    (hπ : ∀ (σ : M ≃ₐ[F] M) (a : E), ιE (π σ a) = σ (ιE a))
    (c : TwoCocycle L E) :
    F ⊗[L] CrossedProduct c ≃ₐ[F]
      CrossedProduct (c.comap (π : (M ≃ₐ[F] M) →* (E ≃ₐ[L] E)) ιE hπ) := by
  let d : TwoCocycle F M := c.comap (π : (M ≃ₐ[F] M) →* (E ≃ₐ[L] E)) ιE hπ
  let _ : Algebra L (CrossedProduct d) := Algebra.restrictScalars L F (CrossedProduct d)
  have _ : IsScalarTower L F (CrossedProduct d) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let fE : E →ₐ[L] CrossedProduct d :=
    { ((CrossedProduct.inc d).toRingHom.comp ιE) with
      commutes' := fun x ↦ by
        change CrossedProduct.inc d (ιE (algebraMap L E x)) =
          algebraMap F (CrossedProduct d) (algebraMap L F x)
        rw [hcomm x, (CrossedProduct.inc d).commutes] }
  have hfE (a : E) : fE a = CrossedProduct.inc d (ιE a) := rfl
  have hf1 : ∀ (γ : E ≃ₐ[L] E) (x : E),
      CrossedProduct.basis d (π.symm γ) * fE x = fE (γ x) * CrossedProduct.basis d (π.symm γ) := by
    intro γ x
    rw [hfE, hfE, CrossedProduct.basis_mul_inc, ← hπ, MulEquiv.apply_symm_apply]
  have hf2 : ∀ γ δ : E ≃ₐ[L] E,
      CrossedProduct.basis d (π.symm γ) * CrossedProduct.basis d (π.symm δ) =
        fE (c.toFun γ δ) * CrossedProduct.basis d (π.symm (γ * δ)) := by
    intro γ δ
    rw [map_mul π.symm, CrossedProduct.basis_mul_basis, hfE]
    have hval : ((d.toFun (π.symm γ) (π.symm δ) : Mˣ) : M) = ιE (c.toFun γ δ) := by
      dsimp only [d]
      rw [TwoCocycle.comap_toFun]
      simp only [MulEquiv.apply_symm_apply, Units.coe_map, MonoidHom.coe_ofClass]
    rw [hval]
  have hf3 : CrossedProduct.basis d (π.symm 1) = fE (c.toFun 1 1) := by
    rw [map_one, CrossedProduct.basis_one, hfE]
    have hval : ((d.toFun 1 1 : Mˣ) : M) = ιE (c.toFun 1 1) := by
      dsimp only [d]
      rw [TwoCocycle.comap_toFun, map_one]
      rfl
    rw [hval]
  let ψ : CrossedProduct c →ₐ[L] CrossedProduct d :=
    CrossedProduct.lift ⟨(fE, fun γ ↦ CrossedProduct.basis d (π.symm γ)), hf1, hf2, hf3⟩
  let Φ : F ⊗[L] CrossedProduct c →ₐ[F] CrossedProduct d :=
    Algebra.TensorProduct.lift (Algebra.ofId F (CrossedProduct d)) ψ
      (fun r a ↦ Algebra.commutes r (ψ a))
  have hinj : Function.Injective Φ := Φ.toRingHom.injective
  have hcard : finrank F M = finrank L E := by
    rw [← IsGalois.card_aut_eq_finrank F M, ← IsGalois.card_aut_eq_finrank L E]
    exact Nat.card_congr π.toEquiv
  have hdim : finrank F (F ⊗[L] CrossedProduct c) = finrank F (CrossedProduct d) := by
    rw [Module.finrank_baseChange, CrossedProduct.finrank_eq_finrank_sq,
      CrossedProduct.finrank_eq_finrank_sq, hcard]
  exact AlgEquiv.ofBijective Φ ⟨hinj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩

private lemma baseChange_crossedProductClass_tower
    {K F : Type u} [Field K] [Field F] [Algebra K F]
    {L : Type u} [Field L] [Algebra K L] [Algebra L F] [IsScalarTower K L F]
    {E M : Type u} [Field E] [Field M] [Algebra K E] [Algebra L E] [IsScalarTower K L E]
    [Algebra F M] [FiniteDimensional K E] [IsGalois K E]
    [FiniteDimensional L E] [IsGalois L E] [FiniteDimensional F M] [IsGalois F M]
    (ιE : E →+* M) (hcomm : ∀ x : L, ιE (algebraMap L E x) = algebraMap F M (algebraMap L F x))
    (π : (M ≃ₐ[F] M) ≃* (E ≃ₐ[L] E))
    (hπ : ∀ (σ : M ≃ₐ[F] M) (a : E), ιE (π σ a) = σ (ιE a))
    (c : TwoCocycle K E) :
    BrauerGroup.baseChange K F (BrauerGroup.crossedProductClass c) =
      BrauerGroup.crossedProductClass
        ((c.restrict L).comap (π : (M ≃ₐ[F] M) →* (E ≃ₐ[L] E)) ιE hπ) := by
  rw [← BrauerGroup.baseChange_comp K L F, MonoidHom.comp_apply,
    BrauerGroup.baseChange_crossedProductClass, BrauerGroup.crossedProductClass_def,
    BrauerGroup.baseChange_mk, BrauerGroup.crossedProductClass_def]
  exact BrauerGroup.mk_eq_mk_of_algEquiv
    (scalarExtendCrossedProduct ιE hcomm π hπ (c.restrict L))

private lemma finiteGalois_adjoin_map
    {K F : Type u} [Field K] [Field F] [Algebra K F]
    (E : IntermediateField K (SeparableClosure K)) [FiniteDimensional K E] [IsGalois K E]
    (τ : SeparableClosure K →ₐ[K] SeparableClosure F) :
    let M : IntermediateField F (SeparableClosure F) :=
      adjoin F (E.map τ : Set (SeparableClosure F))
    FiniteDimensional F M ∧ IsGalois F M := by
  classical
  intro M
  have hM_fin : FiniteDimensional F M := by
    suffices Algebra.EssFiniteType F M from Algebra.finite_of_essFiniteType_of_isAlgebraic
    have hE : Algebra.EssFiniteType K E := inferInstance
    rw [essFiniteType_iff] at hE ⊢
    obtain ⟨s, hs⟩ := hE
    refine ⟨s.image τ, ?_⟩
    dsimp only [M]
    rw [← hs, adjoin_map, adjoin_adjoin_right, Finset.coe_image]
  let _ := hM_fin
  have hM_norm : Normal F M := by
    rw [normal_iff_forall_map_le']
    rintro σ y ⟨z, hz, rfl⟩
    induction hz using adjoin_induction with
    | mem w hw =>
      obtain ⟨e, he, rfl⟩ := hw
      let γ : Gal(SeparableClosure K/K) := τ.restrictNormalHom (σ.restrictScalars K)
      have hγ : τ (γ e) = σ (τ e) := τ.restrictNormalHom_commutes (σ.restrictScalars K) e
      change σ (τ e) ∈ M
      rw [← hγ]
      exact subset_adjoin F _
        ⟨γ e, (E.normal_iff_forall_map_le'.mp inferInstance γ) ⟨e, he, rfl⟩, rfl⟩
    | algebraMap r =>
      change (σ : SeparableClosure F →ₐ[F] SeparableClosure F) (algebraMap F _ r) ∈ M
      rw [AlgHom.commutes]
      exact M.algebraMap_mem r
    | add a b _ _ ha hb =>
      change σ (a + b) ∈ M
      rw [map_add]
      exact M.add_mem ha hb
    | mul a b _ _ ha hb =>
      change σ (a * b) ∈ M
      rw [map_mul]
      exact M.mul_mem ha hb
    | inv a _ ha =>
      change σ a⁻¹ ∈ M
      rw [map_inv₀]
      exact M.inv_mem ha
  let _ := hM_norm
  exact ⟨hM_fin, IsGalois.mk⟩

private lemma exists_tower_for_baseChange
    {K F : Type u} [Field K] [Field F] [Algebra K F]
    (E : IntermediateField K (SeparableClosure K)) [FiniteDimensional K E] [IsGalois K E]
    (τ : SeparableClosure K →ₐ[K] SeparableClosure F)
    (M : IntermediateField F (SeparableClosure F)) [IsGalois F M]
    (hM : M = adjoin F (E.map τ : Set (SeparableClosure F))) :
    ∃ (L : IntermediateField K E) (fLF : L →ₐ[K] F) (ιE : E →ₐ[K] M)
      (πL : (M ≃ₐ[F] M) ≃* (E ≃ₐ[L] E)),
      (∀ a : E, M.val (ιE a) = τ (E.val a)) ∧
      (∀ x : L, M.val (ιE (L.val x)) = M.val (algebraMap F M (fLF x))) ∧
      (∀ (σ : M ≃ₐ[F] M) (a : E), ιE (πL σ a) = σ (ιE a)) := by
  have hsub : (E.map τ : Set (SeparableClosure F)) ⊆ (M : Set (SeparableClosure F)) := by
    rw [hM]
    exact subset_adjoin F _
  let ιE : E →ₐ[K] M :=
    { toFun := fun a ↦ ⟨τ a, hsub ⟨a, a.property, rfl⟩⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b ↦ Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a b ↦ Subtype.ext (map_add _ _ _)
      commutes' := fun k ↦ Subtype.ext (τ.commutes k) }
  let π : (M ≃ₐ[F] M) →* (E ≃ₐ[K] E) :=
    ιE.restrictNormalHom.comp (AlgEquiv.restrictScalarsHom K)
  have hπ (σ : M ≃ₐ[F] M) (a : E) : ιE (π σ a) = σ (ιE a) :=
    ιE.restrictNormalHom_commutes (σ.restrictScalars K) a
  have hπ_inj : Function.Injective π := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro σ hσ
    rw [MonoidHom.mem_ker] at hσ
    have hfix : ∀ y ∈ (E.map τ : Set (SeparableClosure F)),
        ∀ h : y ∈ M, σ ⟨y, h⟩ = ⟨y, h⟩ := by
      rintro _ ⟨a, ha, rfl⟩ _
      have := hπ σ ⟨a, ha⟩
      rw [hσ, AlgEquiv.one_apply] at this
      exact Subtype.ext (congrArg Subtype.val this).symm
    refine AlgEquiv.ext fun ⟨z, hz⟩ ↦ Subtype.ext ?_
    have hz' : z ∈ adjoin F (E.map τ : Set (SeparableClosure F)) := hM ▸ hz
    change (σ ⟨z, hz⟩ : SeparableClosure F) = z
    revert hz
    induction hz' using adjoin_induction with
    | mem w hw =>
      intro hz
      exact congrArg Subtype.val (hfix w hw hz)
    | algebraMap r =>
      intro hz
      exact congrArg Subtype.val (σ.commutes r)
    | add a b ha hb iha ihb =>
      intro hz
      have haM : a ∈ M := hM.symm ▸ ha
      have hbM : b ∈ M := hM.symm ▸ hb
      have h1 : σ (⟨a, haM⟩ + ⟨b, hbM⟩) = σ ⟨a, haM⟩ + σ ⟨b, hbM⟩ := map_add σ _ _
      exact (congrArg Subtype.val h1).trans (congrArg₂ (· + ·) (iha haM) (ihb hbM))
    | mul a b ha hb iha ihb =>
      intro hz
      have haM : a ∈ M := hM.symm ▸ ha
      have hbM : b ∈ M := hM.symm ▸ hb
      have h1 : σ (⟨a, haM⟩ * ⟨b, hbM⟩) = σ ⟨a, haM⟩ * σ ⟨b, hbM⟩ := map_mul σ _ _
      exact (congrArg Subtype.val h1).trans (congrArg₂ (· * ·) (iha haM) (ihb hbM))
    | inv a ha iha =>
      intro hz
      have haM : a ∈ M := hM.symm ▸ ha
      have h1 : σ (⟨a, haM⟩⁻¹) = (σ ⟨a, haM⟩)⁻¹ := map_inv₀ σ _
      exact (congrArg Subtype.val h1).trans (congrArg Inv.inv (iha haM))
  let H : Subgroup (E ≃ₐ[K] E) := π.range
  let L : IntermediateField K E := fixedField H
  let τL : L →ₐ[K] SeparableClosure F := τ.comp (E.val.comp L.val)
  have hL_in_F : ∀ x : L, ∃ y : F, τL x = algebraMap F (SeparableClosure F) y := by
    intro x
    have hfixM : ∀ σ : M ≃ₐ[F] M, σ (ιE x) = ιE x := by
      intro σ
      rw [← hπ σ x]
      exact congrArg ιE (x.property ⟨π σ, ⟨σ, rfl⟩⟩)
    obtain ⟨y, hy⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (ιE x)).mpr hfixM
    exact ⟨y, (congrArg (M.val : M → SeparableClosure F) hy).symm⟩
  choose gLF hgLF using hL_in_F
  let fLF : L →ₐ[K] F :=
    { toFun := gLF
      map_one' := (algebraMap F (SeparableClosure F)).injective <| by
        rw [← hgLF 1, map_one, map_one]
      map_mul' := fun x y ↦ (algebraMap F (SeparableClosure F)).injective <| by
        rw [← hgLF (x * y), map_mul, map_mul, hgLF x, hgLF y]
      map_zero' := (algebraMap F (SeparableClosure F)).injective <| by
        rw [← hgLF 0, map_zero, map_zero]
      map_add' := fun x y ↦ (algebraMap F (SeparableClosure F)).injective <| by
        rw [← hgLF (x + y), map_add, map_add, hgLF x, hgLF y]
      commutes' := fun k ↦ (algebraMap F (SeparableClosure F)).injective <| by
        rw [← hgLF (algebraMap K L k), τL.commutes,
          IsScalarTower.algebraMap_apply K F (SeparableClosure F)] }
  have hfixH : L.fixingSubgroup = H := IntermediateField.fixingSubgroup_fixedField H
  let πL_hom : (M ≃ₐ[F] M) →* (E ≃ₐ[L] E) :=
    (L.fixingSubgroupEquiv).toMonoidHom.comp
      ((MulEquiv.subgroupCongr hfixH.symm).toMonoidHom.comp π.rangeRestrict)
  have hπL_bij : Function.Bijective πL_hom := by
    refine L.fixingSubgroupEquiv.bijective.comp <|
      (MulEquiv.subgroupCongr hfixH.symm).bijective.comp ?_
    exact ⟨fun σ₁ σ₂ h ↦ hπ_inj (congrArg Subtype.val h),
      fun y ↦ ⟨y.property.choose, Subtype.ext y.property.choose_spec⟩⟩
  let πL : (M ≃ₐ[F] M) ≃* (E ≃ₐ[L] E) := MulEquiv.ofBijective πL_hom hπL_bij
  exact ⟨L, fLF, ιE, πL, fun _ ↦ rfl, fun x ↦ hgLF x, hπ⟩

private lemma inflateH2_comap_restrict_eq
    {K F : Type u} [Field K] [Field F] [Algebra K F]
    (E : IntermediateField K (SeparableClosure K)) [FiniteDimensional K E] [IsGalois K E]
    (τ : SeparableClosure K →ₐ[K] SeparableClosure F)
    (M : IntermediateField F (SeparableClosure F)) [FiniteDimensional F M] [IsGalois F M]
    (L : IntermediateField K E)
    (ιE : E →ₐ[K] M) (πL : (M ≃ₐ[F] M) ≃* (E ≃ₐ[L] E))
    (hιE : ∀ a : E, M.val (ιE a) = τ (E.val a))
    (hπL : ∀ (σ : M ≃ₐ[F] M) (a : E), ιE.toRingHom (πL σ a) = σ (ιE.toRingHom a))
    (c : TwoCocycle K E) :
    ((c.restrict L).comap (πL : (M ≃ₐ[F] M) →* (E ≃ₐ[L] E)) ιE.toRingHom hπL).inflateH2 M =
      explicitMap2 (AbsoluteGaloisGroup K) (UnitsCoeff K)
        (AbsoluteGaloisGroup F) (UnitsCoeff F) (absoluteGaloisGroupMap τ)
        (unitsCoeffBaseChange τ) continuous_of_discreteTopology (unitsCoeffBaseChange_smul τ)
        (c.inflateH2 E) := by
  let d : TwoCocycle F M :=
    (c.restrict L).comap (πL : (M ≃ₐ[F] M) →* (E ≃ₐ[L] E)) ιE.toRingHom hπL
  have hres (γ : AbsoluteGaloisGroup F) :
      (πL (AlgEquiv.restrictNormalHom M γ)).restrictScalars K =
        AlgEquiv.restrictNormalHom E (absoluteGaloisGroupMap τ γ) := by
    refine AlgEquiv.ext fun a ↦ E.val.injective (τ.injective ?_)
    change τ (E.val ((πL (AlgEquiv.restrictNormalHom M γ)).restrictScalars K a)) =
      τ (E.val (AlgEquiv.restrictNormalHom E (absoluteGaloisGroupMap τ γ) a))
    have h1 : τ (E.val (πL (AlgEquiv.restrictNormalHom M γ) a)) =
        M.val (ιE (πL (AlgEquiv.restrictNormalHom M γ) a)) := (hιE _).symm
    have h2 : ιE (πL (AlgEquiv.restrictNormalHom M γ) a) =
        AlgEquiv.restrictNormalHom M γ (ιE a) := hπL (AlgEquiv.restrictNormalHom M γ) a
    have h3 : M.val (AlgEquiv.restrictNormalHom M γ (ιE a)) = γ (M.val (ιE a)) :=
      AlgEquiv.restrictNormal_commutes γ M (ιE a)
    have h4 : E.val (AlgEquiv.restrictNormalHom E (absoluteGaloisGroupMap τ γ) a) =
        absoluteGaloisGroupMap τ γ (E.val a) :=
      AlgEquiv.restrictNormal_commutes (absoluteGaloisGroupMap τ γ) E a
    rw [AlgEquiv.restrictScalars_apply, h1, h2, h3, h4,
      absoluteGaloisGroupMap_commutes, hιE]
  rw [TwoCocycle.inflateH2_def, TwoCocycle.inflateH2_def]
  have hmk : explicitMap2 (AbsoluteGaloisGroup K) (UnitsCoeff K)
      (AbsoluteGaloisGroup F) (UnitsCoeff F) (absoluteGaloisGroupMap τ)
      (unitsCoeffBaseChange τ) continuous_of_discreteTopology (unitsCoeffBaseChange_smul τ)
      (H2pi (AbsoluteGaloisGroup K) (UnitsCoeff K) (c.inflateZ2 E)) =
    H2pi (AbsoluteGaloisGroup F) (UnitsCoeff F)
      (cocyclesMap2 (AbsoluteGaloisGroup K) (UnitsCoeff K)
        (AbsoluteGaloisGroup F) (UnitsCoeff F) (absoluteGaloisGroupMap τ)
        (unitsCoeffBaseChange τ) continuous_of_discreteTopology (unitsCoeffBaseChange_smul τ)
        (c.inflateZ2 E)) :=
    explicitMap2_mk (AbsoluteGaloisGroup K) (UnitsCoeff K)
      (AbsoluteGaloisGroup F) (UnitsCoeff F) (absoluteGaloisGroupMap τ)
      (unitsCoeffBaseChange τ) continuous_of_discreteTopology (unitsCoeffBaseChange_smul τ)
      (c.inflateZ2 E)
  rw [hmk]
  apply congrArg (H2pi (AbsoluteGaloisGroup F) (UnitsCoeff F))
  apply Subtype.ext
  funext ⟨g₁, g₂⟩
  symm
  refine (cocyclesMap2_apply (AbsoluteGaloisGroup K) (UnitsCoeff K)
    (AbsoluteGaloisGroup F) (UnitsCoeff F) (absoluteGaloisGroupMap τ)
    (unitsCoeffBaseChange τ) continuous_of_discreteTopology (unitsCoeffBaseChange_smul τ)
    (c.inflateZ2 E) g₁ g₂).trans ?_
  apply Additive.toMul.injective
  apply Units.ext
  simp only [toMul_unitsCoeffBaseChange, TwoCocycle.coe_inflateZ2, TwoCocycle.inflate_toFun,
    toMul_ofMul, Units.coe_map, MonoidHom.coe_ofClass]
  have hd_eval : ((d.toFun (AlgEquiv.restrictNormalHom M g₁)
      (AlgEquiv.restrictNormalHom M g₂) : Mˣ) : M) =
      ιE (c.toFun (AlgEquiv.restrictNormalHom E (absoluteGaloisGroupMap τ g₁))
        (AlgEquiv.restrictNormalHom E (absoluteGaloisGroupMap τ g₂))) := by
    dsimp only [d]
    rw [TwoCocycle.comap_toFun]
    simp only [Units.coe_map, MonoidHom.coe_ofClass,
      TwoCocycle.restrict_toFun, hres g₁, hres g₂]
    rfl
  exact (hιE _).symm.trans (congrArg M.val hd_eval.symm)

/-- **Scalar-extension naturality of the cohomological Brauer comparison**: for any field
extension `F/K` (not necessarily finite or algebraic) and any `x : BrauerGroup K`, scalar
extension of central simple algebras corresponds under `brauerGroupEquivBr` to `brBaseChange K F`
on continuous Galois cohomology. -/
theorem brauerGroupEquivBr_baseChange (K F : Type u) [Field K] [Field F] [Algebra K F]
    (x : BrauerGroup.{u, u} K) :
    brauerGroupEquivBr F (Additive.ofMul (BrauerGroup.baseChange K F x)) =
      brBaseChange K F (brauerGroupEquivBr K (Additive.ofMul x)) := by
  obtain ⟨g, rfl⟩ := BrauerGroup.exists_galoisCocycle_brauerClass_eq x
  rw [GaloisCocycle.brauerClass_def]
  set E := g.extension
  set c := g.cocycle
  let τ : SeparableClosure K →ₐ[K] SeparableClosure F := IsSepClosed.lift
  let M : IntermediateField F (SeparableClosure F) :=
    adjoin F (E.map τ : Set (SeparableClosure F))
  obtain ⟨hM_fin, hM_gal⟩ := finiteGalois_adjoin_map E τ
  let _ := hM_fin
  let _ := hM_gal
  obtain ⟨L, fLF, ιE, πL, hιE, hfLF, hπ⟩ := exists_tower_for_baseChange E τ M rfl
  let _ : Algebra L F := fLF.toRingHom.toAlgebra
  have _ : IsScalarTower K L F := IsScalarTower.of_algebraMap_eq fun k ↦ (fLF.commutes k).symm
  have _ : FiniteDimensional L E := FiniteDimensional.right K L E
  have _ : IsGalois L E := IsGalois.tower_top_of_isGalois K L E
  have hcomm (z : L) : ιE.toRingHom (algebraMap L E z) = algebraMap F M (algebraMap L F z) :=
    M.val.injective (hfLF z)
  have hπL (σ : M ≃ₐ[F] M) (a : E) : ιE.toRingHom (πL σ a) = σ (ιE.toRingHom a) :=
    hπ σ a
  have hbase := baseChange_crossedProductClass_tower (F := F) ιE.toRingHom hcomm πL hπL c
  rw [hbase, brauerGroupEquivBr_apply, brauerGroupEquivBr_apply,
    brauerExplicitH2Equiv_crossedProductClass, brauerExplicitH2Equiv_crossedProductClass,
    brBaseChange_apply K F τ, AddEquiv.symm_apply_apply]
  exact congrArg (unitsRepH2Equiv F) (inflateH2_comap_restrict_eq E τ M L ιE πL hιE hπL c)

end ClassFieldTheory

/-! ### Period--index relations, coprime multiplicativity, and Brauer's prime-divisor theorem -/

namespace BrauerGroup

section TorsionAndCoprime

open PaperLib.BrauerGroup (index index_mk index_pos index_inv
  exists_isSeparable_finrank_eq_index_and_baseChange_eq_one
  index_dvd_finrank_of_baseChange_eq_one)

variable {K : Type u} [Field K]

/-- If a finite separable extension `L/K` splits `x : BrauerGroup K`, then `x ^ [L : K] = 1`. -/
theorem pow_finrank_eq_one_of_isSeparable_of_baseChange_eq_one
    {L : Type u} [Field L] [Algebra K L] [FiniteDimensional K L] [Algebra.IsSeparable K L]
    {x : BrauerGroup.{u, u} K} (hx : baseChange K L x = 1) :
    x ^ finrank K L = 1 := by
  let σ : L →ₐ[K] SeparableClosure K := IsSepClosed.lift
  apply Additive.ofMul.injective
  apply (ClassFieldTheory.brauerGroupEquivBr K).injective
  rw [ofMul_one, map_zero, ofMul_pow, map_nsmul,
    ← ClassFieldTheory.brCor_brRes K L σ,
    ← ClassFieldTheory.brBaseChange_eq_brRes K L σ,
    ← DFunLike.congr_fun rfl,
    ← ClassFieldTheory.brauerGroupEquivBr_baseChange K L x,
    hx, ofMul_one, map_zero, map_zero]

/-- Raising any Brauer class `x` to its Schur index yields `1`. -/
@[simp]
theorem pow_index_eq_one (x : BrauerGroup.{u, u} K) : x ^ index x = 1 := by
  obtain ⟨L, hLf, hLa, hLfin, hLsep, hLdeg, hLsplit⟩ :=
    exists_isSeparable_finrank_eq_index_and_baseChange_eq_one x
  let _ := hLf
  let _ := hLa
  rw [← hLdeg]
  exact pow_finrank_eq_one_of_isSeparable_of_baseChange_eq_one hLsplit

/-- Every element of the Brauer group of a field has finite multiplicative order. -/
theorem isOfFinOrder (x : BrauerGroup.{u, u} K) : IsOfFinOrder x :=
  isOfFinOrder_iff_pow_eq_one.mpr ⟨index x, index_pos x, pow_index_eq_one x⟩

/-- The period `orderOf x` of every Brauer class `x` is positive. -/
theorem orderOf_pos (x : BrauerGroup.{u, u} K) : 0 < _root_.orderOf x :=
  (isOfFinOrder x).orderOf_pos

/-- **Period divides index**: for every Brauer class `x`, `orderOf x ∣ index x`. -/
theorem orderOf_dvd_index (x : BrauerGroup.{u, u} K) : _root_.orderOf x ∣ index x :=
  orderOf_dvd_of_pow_eq_one (pow_index_eq_one x)

/-- Submultiplicativity of the Schur index on products in `BrauerGroup K`:
`index (x * y) ∣ index x * index y`. -/
theorem index_mul_dvd (x y : BrauerGroup.{u, u} K) :
    index (x * y) ∣ index x * index y := by
  obtain ⟨D₁, hD₁div, hD₁alg, hD₁cent, hD₁fin, rfl⟩ := exists_eq_mk_centralDivisionRing K x
  obtain ⟨D₂, hD₂div, hD₂alg, hD₂cent, hD₂fin, rfl⟩ := exists_eq_mk_centralDivisionRing K y
  let _ := hD₁div; let _ := hD₁alg; let _ := hD₁cent; let _ := hD₁fin
  let _ := hD₂div; let _ := hD₂alg; let _ := hD₂cent; let _ := hD₂fin
  rw [← mk_tensorProduct, index_mk, index_mk, index_mk,
    Algebra.index_eq_deg_of_divisionRing D₁, Algebra.index_eq_deg_of_divisionRing D₂,
    ← Algebra.deg_tensorProduct K D₁ D₂]
  exact Algebra.index_dvd_deg K (D₁ ⊗[K] D₂)

/-- Taking powers divides the Schur index: `index (x ^ n) ∣ index x` for every `n : ℕ`. -/
theorem index_pow_dvd (x : BrauerGroup.{u, u} K) (n : ℕ) :
    index (x ^ n) ∣ index x := by
  obtain ⟨L, hLf, hLa, hLfin, -, hLdeg, hLsplit⟩ :=
    exists_isSeparable_finrank_eq_index_and_baseChange_eq_one x
  let _ := hLf
  let _ := hLa
  rw [← hLdeg]
  refine index_dvd_finrank_of_baseChange_eq_one ?_
  rw [map_pow, hLsplit, one_pow]

/-- **Coprime index multiplicativity**: if `index x` and `index y` are coprime, then
`index (x * y) = index x * index y`. -/
theorem index_mul_of_coprime {x y : BrauerGroup.{u, u} K}
    (hcop : Nat.Coprime (index x) (index y)) :
    index (x * y) = index x * index y := by
  apply Nat.dvd_antisymm (index_mul_dvd x y)
  have hdvd₁ : index x ∣ index (x * y) := by
    have h1 : index x ∣ index (x * y) * index y := by
      simpa only [mul_inv_cancel_right, index_inv] using index_mul_dvd (x * y) y⁻¹
    exact hcop.dvd_of_dvd_mul_right h1
  have hdvd₂ : index y ∣ index (x * y) := by
    have h2 : index y ∣ index (x * y) * index x := by
      have hx_inv := index_mul_dvd x⁻¹ (x * y)
      rw [inv_mul_cancel_left, index_inv, mul_comm] at hx_inv
      exact hx_inv
    exact hcop.symm.dvd_of_dvd_mul_right h2
  exact hcop.mul_dvd_of_dvd_of_dvd hdvd₁ hdvd₂

/-- **Coprime index multiplicativity for finite products**: for a `Finset` family whose Schur
indices are pairwise coprime on `s`, the Schur index of the product is the product of the Schur
indices. -/
theorem index_finset_prod_of_pairwise_coprime {ι : Type*} (s : Finset ι)
    (f : ι → BrauerGroup.{u, u} K)
    (hcop : (s : Set ι).Pairwise fun i j ↦ Nat.Coprime (index (f i)) (index (f j))) :
    index (∏ i ∈ s, f i) = ∏ i ∈ s, index (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hs : (s : Set ι).Pairwise fun i j ↦ Nat.Coprime (index (f i)) (index (f j)) :=
      hcop.mono (by simp)
    have hcop_prod : Nat.Coprime (index (f a)) (index (∏ i ∈ s, f i)) := by
      rw [ih hs]
      refine Nat.coprime_prod_right_iff.mpr fun b hb ↦ ?_
      exact hcop (by simp) (by simp [hb]) (fun h ↦ ha (h ▸ hb))
    rw [index_mul_of_coprime hcop_prod, ih hs]

/-- **Brauer's Prime-Divisor Theorem**: for any prime `p` and any `x : BrauerGroup K`,
`p ∣ index x ↔ p ∣ orderOf x`. -/
theorem prime_dvd_index_iff_dvd_orderOf {p : ℕ} (hp : p.Prime) (x : BrauerGroup.{u, u} K) :
    p ∣ index x ↔ p ∣ _root_.orderOf x := by
  refine ⟨fun hp_idx ↦ ?_, fun hp_ord ↦ hp_ord.trans (orderOf_dvd_index x)⟩
  by_contra hp_not_ord
  have _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨A, rfl⟩ : ∃ A : CSA.{u, u} K, mk A = x := by
    induction x using BrauerGroup.inductionOn with
    | h A => exact ⟨A, rfl⟩
  obtain ⟨E, hEfin, hEgal, hEsplit⟩ := Algebra.exists_finiteGalois_splittingField K A
  let _ := hEfin
  let _ := hEgal
  let P : Sylow p (E ≃ₐ[K] E) := Classical.arbitrary (Sylow p (E ≃ₐ[K] E))
  let F : IntermediateField K E := IntermediateField.fixedField (P : Subgroup (E ≃ₐ[K] E))
  have _ : FiniteDimensional K F := Module.Finite.left K F E
  have _ : FiniteDimensional F E := inferInstance
  have _ : IsGalois F E := inferInstance
  have _ : Algebra.IsSeparable K F := Algebra.isSeparable_tower_bot_of_isSeparable K F E
  have hFK_not_dvd : ¬ p ∣ finrank K F := by
    have hmul : finrank K F * finrank F E = finrank K E := finrank_mul_finrank K F E
    have hFE_card : finrank F E = Nat.card (P : Subgroup (E ≃ₐ[K] E)) :=
      IntermediateField.finrank_fixedField_eq_card (P : Subgroup (E ≃ₐ[K] E))
    have hKE_card : finrank K E = (P : Subgroup (E ≃ₐ[K] E)).index *
        Nat.card (P : Subgroup (E ≃ₐ[K] E)) := by
      rw [← IsGalois.card_aut_eq_finrank K E, ← Subgroup.index_mul_card (P : Subgroup (E ≃ₐ[K] E))]
    have hFK_eq : finrank K F = (P : Subgroup (E ≃ₐ[K] E)).index := by
      apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := (P : Subgroup (E ≃ₐ[K] E))))
      rw [← hFE_card, hmul, hKE_card, hFE_card]
    rw [hFK_eq]
    exact Sylow.not_dvd_index P
  obtain ⟨r, hFE_pow⟩ : ∃ r : ℕ, finrank F E = p ^ r := by
    rw [IntermediateField.finrank_fixedField_eq_card (P : Subgroup (E ≃ₐ[K] E)),
      Sylow.card_eq_multiplicity P]
    exact ⟨_, rfl⟩
  have hEF_split : baseChange F E (baseChange K F (mk A)) = 1 := by
    rw [← MonoidHom.comp_apply, baseChange_comp K F E]
    rw [← MonoidHom.mem_ker]
    exact (mk_mem_ker_baseChange_iff_isSplittingField K E).mpr hEsplit
  have hpow_pr : (baseChange K F (mk A)) ^ (p ^ r) = 1 := by
    rw [← hFE_pow]
    exact pow_finrank_eq_one_of_isSeparable_of_baseChange_eq_one hEF_split
  have hpow_ord : (baseChange K F (mk A)) ^ (_root_.orderOf (mk A)) = 1 := by
    rw [← map_pow, pow_orderOf_eq_one, map_one]
  have hcop : Nat.Coprime (_root_.orderOf (mk A)) (p ^ r) :=
    (hp.coprime_iff_not_dvd.mpr hp_not_ord).symm.pow_right r
  have hF_split : baseChange K F (mk A) = 1 := by
    have h1 : _root_.orderOf (baseChange K F (mk A)) ∣ 1 := by
      rw [← hcop.gcd_eq_one]
      exact Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hpow_ord)
        (orderOf_dvd_of_pow_eq_one hpow_pr)
    exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp h1)
  have hdvd_FK : index (mk A) ∣ finrank K F :=
    index_dvd_finrank_of_baseChange_eq_one hF_split
  exact hFK_not_dvd (hp_idx.trans hdvd_FK)

end TorsionAndCoprime

end BrauerGroup

namespace Algebra

/-- **Tensor product of central division algebras of coprime degrees**: if `D₁` and `D₂` are
finite-dimensional central division `K`-algebras with `Nat.Coprime (deg K D₁) (deg K D₂)`, then
every nonzero element of `D₁ ⊗[K] D₂` is invertible (so `D₁ ⊗[K] D₂` is a division ring). -/
theorem forall_isUnit_tensorProduct_of_coprime_deg
    {K D₁ D₂ : Type u} [Field K]
    [DivisionRing D₁] [_root_.Algebra K D₁] [Algebra.IsCentral K D₁] [FiniteDimensional K D₁]
    [DivisionRing D₂] [_root_.Algebra K D₂] [Algebra.IsCentral K D₂] [FiniteDimensional K D₂]
    (hcop : Nat.Coprime (deg K D₁) (deg K D₂)) :
    ∀ z : D₁ ⊗[K] D₂, z ≠ 0 → IsUnit z := by
  rw [PaperLib.Algebra.forall_isUnit_of_ne_zero_iff_index_eq_deg K (D₁ ⊗[K] D₂),
    deg_tensorProduct]
  have hx : PaperLib.BrauerGroup.index (BrauerGroup.mk (CSA.of K D₁)) = deg K D₁ := by
    rw [PaperLib.BrauerGroup.index_mk, index_eq_deg_of_divisionRing]
  have hy : PaperLib.BrauerGroup.index (BrauerGroup.mk (CSA.of K D₂)) = deg K D₂ := by
    rw [PaperLib.BrauerGroup.index_mk, index_eq_deg_of_divisionRing]
  have hmul := BrauerGroup.index_mul_of_coprime (x := BrauerGroup.mk (CSA.of K D₁))
    (y := BrauerGroup.mk (CSA.of K D₂)) (by rwa [hx, hy])
  rw [← BrauerGroup.mk_tensorProduct, PaperLib.BrauerGroup.index_mk, hx, hy] at hmul
  exact hmul

end Algebra

/-! ### Active nontrivial witness over `ℝ` -/

namespace BrauerGroup

open scoped _root_.Quaternion

/-- Active nontrivial witness: Hamilton's real quaternion algebra `ℍ[ℝ]` has period `2` in
`BrauerGroup ℝ`, matching its Schur index `2`. -/
theorem orderOf_mk_real_quaternion :
    _root_.orderOf (mk (CSA.of ℝ ℍ[ℝ])) = 2 :=
  TauCeti.Quaternion.orderOf_mk_eq_two

end BrauerGroup

end TauCeti
