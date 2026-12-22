/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.FunctionFieldIdele
public import PaperLib.NumberTheory.ClassFieldHecke.FunctionFieldTwist

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.AdjoinRoot
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Basis
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Unramified
import TauCeti.FieldTheory.FunctionField.ConstantField
import TauCeti.FieldTheory.FunctionField.Different.Divisor
import TauCeti.FieldTheory.FunctionField.Place.BoundedDegree
import TauCeti.FieldTheory.FunctionField.Place.ConstantField
import TauCeti.FieldTheory.FunctionField.Place.Extension.Degree
import TauCeti.FieldTheory.FunctionField.Place.Extension.Fibre
import TauCeti.FieldTheory.FunctionField.Place.Extension.Tower

/-!
# Fiber-Product Galois Groups and Place-Counting Helpers for Function Fields

standard Lean axioms Galois-theoretic and place-counting infrastructure supporting the
effective Chebotarev
density theorem (`FunctionFieldChebotarev`):

1. Conjugacy-class orbit–stabilizer identity (`card_conjClass_mul_centralizer`), constant-field
   place change (`placeChangeConst`), finiteness of branch places (`finite_branchPlaces`), and
   general-degree unramified fiber counting (`card_fixingSubgroup_mul_ncard_degree_eq_fiber`).
2. Fiber-product Galois group `Γ ≃* Gal(L' / K)` for `L' = L · K'` built via a primitive
   element of `K' / k_L` and `AdjoinRoot.lift` (`constantCompositum_galois_fiberProd`).
3. Frobenius lifting in `L' / K` (`frobenius_fiberProd_eq`) and the Hasse–Weil bound on strict
   divisors of `n` (`sum_strict_divisors_degree_le`).
-/

public section

open scoped BigOperators IntermediateField

namespace TauCeti.FunctionField

/-! ### 1. Group-theoretic and place-restriction helpers -/

section Helpers

/-- Orbit–stabilizer identity for conjugacy classes in a finite group:
`|C_σ| · |C_G(σ)| = |G|`. -/
lemma card_conjClass_mul_centralizer {G : Type*} [Group G] (σ : G) :
    Nat.card (ConjClasses.carrier (ConjClasses.mk σ)) *
        ({g : G | g * σ * g⁻¹ = σ}).ncard = Nat.card G := by
  let Z : Subgroup G := Subgroup.centralizer {σ}
  have hmemZ (g : G) : g ∈ Z ↔ g * σ * g⁻¹ = σ := by
    simp only [Z, Subgroup.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq]
    exact ⟨fun h ↦ by rw [← h, mul_inv_cancel_right],
      fun h ↦ by calc σ * g = (g * σ * g⁻¹) * g := by rw [h]
        _ = g * σ := inv_mul_cancel_right _ _⟩
  have hZ_card : Nat.card Z = ({g : G | g * σ * g⁻¹ = σ}).ncard := by
    have h1 : Nat.card (Z : Set G) = (Z : Set G).ncard := Nat.card_coe_set_eq (Z : Set G)
    change Nat.card (Z : Set G) = _
    rw [h1]
    congr 1
    ext g
    exact hmemZ g
  let f : G ⧸ Z → ConjClasses.carrier (ConjClasses.mk σ) := fun x ↦
    Quotient.liftOn' x (fun g : G ↦
      (⟨g * σ * g⁻¹, ConjClasses.mem_carrier_iff_mk_eq.mpr
        (ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨g, rfl⟩)).symm⟩ :
        ConjClasses.carrier (ConjClasses.mk σ)))
      fun g₁ g₂ hrel ↦ by
        have hmem : g₁⁻¹ * g₂ ∈ Z := QuotientGroup.leftRel_apply.mp hrel
        have hcomm : (g₁⁻¹ * g₂) * σ = σ * (g₁⁻¹ * g₂) := by
          have := (hmemZ (g₁⁻¹ * g₂)).mp hmem
          calc (g₁⁻¹ * g₂) * σ
              = (g₁⁻¹ * g₂) * σ * (g₁⁻¹ * g₂)⁻¹ * (g₁⁻¹ * g₂) := by
                rw [inv_mul_cancel_right]
            _ = σ * (g₁⁻¹ * g₂) := by rw [this]
        apply Subtype.ext
        change g₁ * σ * g₁⁻¹ = g₂ * σ * g₂⁻¹
        have h1 : g₂ * σ = g₁ * σ * (g₁⁻¹ * g₂) := by
          calc g₂ * σ = g₁ * ((g₁⁻¹ * g₂) * σ) := by group
            _ = g₁ * (σ * (g₁⁻¹ * g₂)) := by rw [hcomm]
            _ = g₁ * σ * (g₁⁻¹ * g₂) := by group
        calc g₁ * σ * g₁⁻¹ = g₁ * σ * (g₁⁻¹ * g₂) * g₂⁻¹ := by group
          _ = g₂ * σ * g₂⁻¹ := by rw [← h1]
  have hf_bij : Function.Bijective f := by
    constructor
    · intro x y hxy
      refine Quotient.inductionOn₂ x y (fun g₁ g₂ h ↦ ?_) hxy
      have heq : g₁ * σ * g₁⁻¹ = g₂ * σ * g₂⁻¹ := congrArg Subtype.val h
      apply Quotient.sound'
      rw [QuotientGroup.leftRel_apply, hmemZ]
      calc (g₁⁻¹ * g₂) * σ * (g₁⁻¹ * g₂)⁻¹
          = g₁⁻¹ * (g₂ * σ * g₂⁻¹) * g₁ := by group
        _ = g₁⁻¹ * (g₁ * σ * g₁⁻¹) * g₁ := by rw [← heq]
        _ = σ := by group
    · rintro ⟨τ, hτ⟩
      have hconj : IsConj σ τ :=
        (ConjClasses.mk_eq_mk_iff_isConj.mp (ConjClasses.mem_carrier_iff_mk_eq.mp hτ)).symm
      obtain ⟨g, hg⟩ := isConj_iff.mp hconj
      exact ⟨QuotientGroup.mk g, Subtype.ext hg⟩
  have hidx : Z.index = Nat.card (ConjClasses.carrier (ConjClasses.mk σ)) := by
    rw [Subgroup.index_eq_card]
    exact Nat.card_congr (Equiv.ofBijective f hf_bij)
  rw [← hidx, ← hZ_card]
  exact Subgroup.index_mul_card Z

/-- Extending an algebraic constant field `k ≤ k' ≤ F` induces a bijection
`Place k F ≃ Place k' F` preserving the underlying normalized valuation. -/
noncomputable def placeChangeConst {k : Type*} (k' : Type*) {F : Type*}
    [Field k] [Field k'] [Field F] [Algebra k k'] [Algebra k F] [Algebra k' F]
    [IsScalarTower k k' F] [Algebra.IsAlgebraic k k'] : Place k F ≃ Place k' F where
  toFun P :=
    { valuation := P.valuation
      valuation_surjective := P.valuation_surjective
      isTrivialOn := ⟨fun c hc ↦
        P.valuation_eq_one_of_isAlgebraic
          ((Algebra.IsAlgebraic.isAlgebraic (R := k) c).algebraMap)
          ((map_ne_zero_iff _ (algebraMap k' F).injective).mpr hc)⟩ }
  invFun P' :=
    { valuation := P'.valuation
      valuation_surjective := P'.valuation_surjective
      isTrivialOn := ⟨fun c hc ↦ by
        rw [IsScalarTower.algebraMap_apply k k' F]
        exact P'.isTrivialOn.eq_one _
          ((map_ne_zero_iff _ (algebraMap k k').injective).mpr hc)⟩ }
  left_inv P := Place.ext rfl
  right_inv P' := Place.ext rfl

private lemma mem_integers_placeChangeConst_iff {k : Type*} (k' : Type*) {F : Type*}
    [Field k] [Field k'] [Field F] [Algebra k k'] [Algebra k F] [Algebra k' F]
    [IsScalarTower k k' F] [Algebra.IsAlgebraic k k'] (P : Place k F) (x : F) :
    x ∈ (placeChangeConst k' P).integers ↔ x ∈ P.integers := by
  rw [Place.mem_integers_iff, Place.mem_integers_iff]
  rfl

lemma placeChangeConst_restrict {k : Type*} (k' : Type*) {F : Type*}
    [Field k] [Field k'] [Field F] [Algebra k k'] [Algebra k F] [Algebra k' F]
    [IsScalarTower k k' F] [Algebra.IsAlgebraic k k'] (P : Place k F) :
    (placeChangeConst k' P).restrict k F = P := by
  apply Place.integers_injective
  ext x
  rw [Place.mem_integers_restrict_iff, mem_integers_placeChangeConst_iff]
  rfl

lemma placeChangeConst_restrict_field {k k₁ k₂ F₁ F₂ : Type*}
    [Field k] [Field k₁] [Field k₂] [Field F₁] [Field F₂]
    [Algebra k k₁] [Algebra k k₂] [Algebra k₁ k₂]
    [Algebra k F₁] [Algebra k₁ F₁] [IsScalarTower k k₁ F₁]
    [Algebra k F₂] [Algebra k₂ F₂] [IsScalarTower k k₂ F₂]
    [Algebra F₁ F₂] [IsScalarTower k F₁ F₂] [Algebra k₁ F₂]
    [IsScalarTower k₁ F₁ F₂] [IsScalarTower k₁ k₂ F₂]
    [Algebra.IsAlgebraic k k₁] [Algebra.IsAlgebraic k k₂]
    [Algebra.IsIntegral F₁ F₂] (Q : Place k F₂) :
    (placeChangeConst k₂ Q).restrict k₁ F₁ = placeChangeConst k₁ (Q.restrict k F₁) := by
  apply Place.integers_injective
  ext x
  rw [Place.mem_integers_restrict_iff, mem_integers_placeChangeConst_iff,
    mem_integers_placeChangeConst_iff, Place.mem_integers_restrict_iff]

lemma placeChangeConst_ramificationIdx {k k₁ k₂ F₁ F₂ : Type*}
    [Field k] [Field k₁] [Field k₂] [Field F₁] [Field F₂]
    [Algebra k k₁] [Algebra k k₂] [Algebra k₁ k₂]
    [Algebra k F₁] [Algebra k₁ F₁] [IsScalarTower k k₁ F₁]
    [Algebra k F₂] [Algebra k₂ F₂] [IsScalarTower k k₂ F₂]
    [Algebra F₁ F₂] [IsScalarTower k F₁ F₂] [Algebra k₁ F₂]
    [IsScalarTower k₁ F₁ F₂] [IsScalarTower k₁ k₂ F₂]
    [Algebra.IsAlgebraic k k₁] [Algebra.IsAlgebraic k k₂]
    [Algebra.IsIntegral F₁ F₂] (Q : Place k F₂) :
    Place.ramificationIdx F₁ (placeChangeConst k₂ Q) = Place.ramificationIdx F₁ Q := by
  obtain ⟨t, ht⟩ := (Q.restrict k F₁).ord_surjective 1
  have ht_ne : t ≠ 0 := by intro h0; rw [h0, Place.ord_zero] at ht; omega
  have ht_val : (Q.restrict k F₁).valuation t = WithZero.exp (-1 : ℤ) := by
    rw [Place.valuation_eq_exp_neg_ord (Q.restrict k F₁) ht_ne, ht]
  have h1 := Place.valuation_algebraMap_restrict k F₁ Q t
  have h2 := Place.valuation_algebraMap_restrict k₁ F₁ (placeChangeConst k₂ Q) t
  rw [placeChangeConst_restrict_field (k := k) (k₁ := k₁) (k₂ := k₂) Q] at h2
  have hpow :
      (Q.restrict k F₁).valuation t ^ Place.ramificationIdx F₁ (placeChangeConst k₂ Q) =
        (Q.restrict k F₁).valuation t ^ Place.ramificationIdx F₁ Q := by
    calc (Q.restrict k F₁).valuation t ^ Place.ramificationIdx F₁ (placeChangeConst k₂ Q)
        = (placeChangeConst k₂ Q).valuation (algebraMap F₁ F₂ t) := h2.symm
      _ = Q.valuation (algebraMap F₁ F₂ t) := rfl
      _ = (Q.restrict k F₁).valuation t ^ Place.ramificationIdx F₁ Q := h1
  rw [ht_val, ← WithZero.exp_nsmul, ← WithZero.exp_nsmul] at hpow
  have hmul := WithZero.exp_injective hpow
  simp only [nsmul_eq_mul, mul_neg, mul_one, neg_inj] at hmul
  exact_mod_cast hmul

lemma placeChangeConst_degree {k : Type*} (k' : Type*) {F : Type*}
    [Field k] [Field k'] [Field F] [Algebra k k'] [Algebra k F] [Algebra k' F]
    [IsScalarTower k k' F] [Algebra.IsAlgebraic k k'] (P : Place k F) :
    Module.finrank k k' * (placeChangeConst k' P).degree = P.degree := by
  have h := Place.finrank_mul_degree_eq_relativeDegree_mul_degree_restrict
    (k := k) (k' := k') (F := F) (F' := F) (placeChangeConst k' P)
  have hres : (placeChangeConst k' P).restrict k F = P := placeChangeConst_restrict k' P
  have hrel : Place.relativeDegree k F (placeChangeConst k' P) = 1 := by
    let _ := Place.integersAlgebraBase k (placeChangeConst k' P)
    have _ := Place.isScalarTower_integersAlgebraBase k (placeChangeConst k' P)
    have _ := Place.isScalarTower_integers_restrict k F (placeChangeConst k' P)
    rw [Place.relativeDegree_def]
    let f : ((placeChangeConst k' P).restrict k F).ResidueField →ₐ[k]
        (placeChangeConst k' P).ResidueField :=
      IsScalarTower.toAlgHom k _ _
    have hbij : Function.Bijective f := by
      refine ⟨f.injective, fun y ↦ ?_⟩
      obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective
        (R := (placeChangeConst k' P).integers) y
      have hx : (x : F) ∈ ((placeChangeConst k' P).restrict k F).integers := by
        rw [hres]
        exact (mem_integers_placeChangeConst_iff k' P x.val).mp x.property
      exact ⟨IsLocalRing.residue _ ⟨x.val, hx⟩, rfl⟩
    let e := AlgEquiv.ofBijective f hbij
    have hcard : Module.finrank ((placeChangeConst k' P).restrict k F).ResidueField
        (placeChangeConst k' P).ResidueField = 1 := by
      let eL : ((placeChangeConst k' P).restrict k F).ResidueField ≃ₗ[
          ((placeChangeConst k' P).restrict k F).ResidueField]
          (placeChangeConst k' P).ResidueField :=
        { toFun := e
          invFun := e.symm
          left_inv := e.left_inv
          right_inv := e.right_inv
          map_add' := e.map_add
          map_smul' := fun r x ↦ by
            change algebraMap _ _ (r * x) = r • algebraMap _ _ x
            rw [map_mul, Algebra.smul_def] }
      exact eL.finrank_eq.symm.trans (Module.finrank_self _)
    exact hcard
  rw [h, hrel, one_mul, hres]

/-- Only finitely many places of `K / Fq` branch in a finite separable extension `L / K`. -/
lemma finite_branchPlaces {Fq K L : Type*} [Field Fq] [Finite Fq] [Field K] [Field L]
    [Algebra Fq K] [Algebra Fq L] [Algebra K L] [IsScalarTower Fq K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] (hK : IsFunctionField Fq K) :
    (Place.branchPlaces (k := Fq) (F := K) Fq L).Finite := by
  have hL : IsFunctionField Fq L := hK.finite_extension
  have hfin : {Q : Place Fq L | Place.ramificationIdx K Q ≠ 1}.Finite :=
    Place.finite_setOf_ramificationIdx_ne_one (k := Fq) (k' := Fq) (F := K) (F' := L) hK
  refine (hfin.image (fun Q : Place Fq L ↦ Q.restrict Fq K)).subset fun P hP ↦ ?_
  rw [Place.mem_branchPlaces_iff, Place.isUnramified_iff] at hP
  obtain ⟨Q₀, hQ₀⟩ :=
    Place.restrict_surjective_of_finiteDimensional (k := Fq) (k' := Fq) hK hL P
  by_contra hnot
  apply hP
  refine ⟨⟨Q₀, hQ₀⟩, fun Q hQ ↦ ⟨?_, ?_⟩⟩
  · by_contra hne
    exact hnot ⟨Q, hne, hQ⟩
  · have _ : FiniteDimensional Fq Q.ResidueField := Q.finiteDimensional_residueField hL
    have _ : FiniteDimensional Fq (Q.restrict Fq K).ResidueField :=
      hQ ▸ P.finiteDimensional_residueField hK
    have _ : Algebra.IsAlgebraic Fq Q.ResidueField :=
      Algebra.IsAlgebraic.of_finite Fq Q.ResidueField
    exact Algebra.isSeparable_tower_top_of_isSeparable Fq (Q.restrict Fq K).ResidueField
      Q.ResidueField

private lemma decompositionSubgroup_eq_zpowers_unramified {K M E : Type*}
    [Field K] [Finite K] [Field M] [Field E] [Algebra K M] [Algebra K E] [Algebra M E]
    [IsScalarTower K M E] [FiniteDimensional M E] [IsGalois M E]
    (hM : IsFunctionField K M) {P : Place K M}
    (hP_unram : P.IsUnramified (k' := K) (F' := E)) {Q₀ : Place K E}
    (hQ₀ : Q₀.restrict K M = P) {φ₀ : E ≃ₐ[M] E}
    (hφ₀ : φ₀ ∈ Q₀.integers.decompositionSubgroup M)
    (hfrob : ∀ x : Q₀.ResidueField,
      Place.residueAut M Q₀ ⟨φ₀, hφ₀⟩ x = x ^ (Nat.card K ^ P.degree)) :
    Q₀.integers.decompositionSubgroup M = Subgroup.zpowers φ₀ := by
  have hE : IsFunctionField K E := hM.finite_extension
  have _ : FiniteDimensional K (Q₀.restrict K M).ResidueField :=
    hQ₀ ▸ P.finiteDimensional_residueField hM
  have _ : FiniteDimensional K Q₀.ResidueField := Q₀.finiteDimensional_residueField hE
  have _ : Finite (Q₀.restrict K M).ResidueField := Module.finite_of_finite K
  have _ : Finite Q₀.ResidueField := Module.finite_of_finite K
  let _ : Fintype K := Fintype.ofFinite K
  let _ : Fintype (Q₀.restrict K M).ResidueField := Fintype.ofFinite _
  have hcard_res : Fintype.card (Q₀.restrict K M).ResidueField = Nat.card K ^ P.degree := by
    rw [Module.card_eq_pow_finrank (K := K) (V := (Q₀.restrict K M).ResidueField),
      ← Place.degree_eq_finrank, hQ₀, Nat.card_eq_fintype_card]
  have hres_eq : Place.residueAut M Q₀ ⟨φ₀, hφ₀⟩ =
      FiniteField.frobeniusAlgEquivOfAlgebraic
        (Q₀.restrict K M).ResidueField Q₀.ResidueField := by
    ext x
    rw [hfrob, FiniteField.frobeniusAlgEquivOfAlgebraic_apply, hcard_res]
  have _ : Algebra.IsSeparable (Q₀.restrict K M).ResidueField Q₀.ResidueField :=
    hP_unram.isSeparable hQ₀
  have hinertia : Nat.card (Q₀.integers.inertiaSubgroup M) = 1 := by
    rw [Place.card_inertiaSubgroup M Q₀, hP_unram.ramificationIdx_eq_one hQ₀]
  have hinj : Function.Injective (Place.residueAut M Q₀) := by
    rw [← MonoidHom.ker_eq_bot_iff, Place.ker_residueAut]
    ext g
    simp only [Subgroup.mem_bot]
    refine ⟨fun hg ↦ ?_, fun hg ↦ hg ▸ Subgroup.one_mem _⟩
    exact congrArg Subtype.val ((Nat.card_eq_one_iff_unique.mp hinertia).1.elim ⟨g, hg⟩ 1)
  ext g
  constructor
  · intro hg
    obtain ⟨n, hn⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow
      (Q₀.restrict K M).ResidueField Q₀.ResidueField).2 (Place.residueAut M Q₀ ⟨g, hg⟩)
    have heq :
        (⟨φ₀, hφ₀⟩ : Q₀.integers.decompositionSubgroup M) ^ n.val = ⟨g, hg⟩ := by
      apply hinj
      rw [map_pow, hres_eq]
      exact hn
    have hval : φ₀ ^ n.val = g := congrArg Subtype.val heq
    exact ⟨(n.val : ℤ), by simpa [zpow_natCast] using hval⟩
  · rintro ⟨k, rfl⟩
    exact Subgroup.zpow_mem _ hφ₀ k

/-- For any intermediate field `F` of a finite Galois extension `E / M` over a finite field `K`,
and any unramified place `P` of `M / K` with Frobenius `φ₀` at `Q₀ | P`, the number of places
of `F / K` above `P` of degree equal to `P.degree` satisfies
`|Gal(E/F)| · |{R | R ∩ M = P, deg R = deg P}|`
`= |{g ∈ Gal(E/M) | g φ₀ g⁻¹ ∈ Gal(E/F)}|`. -/
lemma card_fixingSubgroup_mul_ncard_degree_eq_fiber {K M E : Type*}
    [Field K] [Finite K] [Field M] [Field E] [Algebra K M] [Algebra K E] [Algebra M E]
    [IsScalarTower K M E] [FiniteDimensional M E] [IsGalois M E]
    (hM : IsFunctionField K M) (F : IntermediateField M E)
    {P : Place K M} (hP_unram : P.IsUnramified (k' := K) (F' := E))
    {Q₀ : Place K E} (hQ₀ : Q₀.restrict K M = P) {φ₀ : E ≃ₐ[M] E}
    (hφ₀ : φ₀ ∈ Q₀.integers.decompositionSubgroup M)
    (hfrob : ∀ x : Q₀.ResidueField,
      Place.residueAut M Q₀ ⟨φ₀, hφ₀⟩ x = x ^ (Nat.card K ^ P.degree)) :
    Nat.card F.fixingSubgroup *
        ({R : Place K F | R.restrict K M = P ∧ R.degree = P.degree}).ncard =
      ({g : E ≃ₐ[M] E | g * φ₀ * g⁻¹ ∈ F.fixingSubgroup}).ncard := by
  classical
  have hE : IsFunctionField K E := hM.finite_extension
  have hF : IsFunctionField K F := hM.finite_extension
  have hD₀ : Q₀.integers.decompositionSubgroup M = Subgroup.zpowers φ₀ :=
    decompositionSubgroup_eq_zpowers_unramified hM hP_unram hQ₀ hφ₀ hfrob
  have hD_smul (g : E ≃ₐ[M] E) :
      (g • Q₀).integers.decompositionSubgroup M = Subgroup.zpowers (g * φ₀ * g⁻¹) := by
    ext x
    rw [Place.decompositionSubgroup_integers_smul, hD₀]
    simp only [Subgroup.mem_map, Subgroup.mem_zpowers_iff]
    constructor
    · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
      exact ⟨k, by rw [conj_zpow]; rfl⟩
    · rintro ⟨k, rfl⟩
      exact ⟨φ₀ ^ k, ⟨k, rfl⟩, by rw [conj_zpow]; rfl⟩
  let π : (E ≃ₐ[M] E) → Place K F := fun g ↦ (g • Q₀).restrict K F
  let W : Set (E ≃ₐ[M] E) := {g : E ≃ₐ[M] E | g * φ₀ * g⁻¹ ∈ F.fixingSubgroup}
  let T : Set (Place K F) := {R : Place K F | R.restrict K M = P ∧ R.degree = P.degree}
  have hP_pos : 0 < P.degree := P.one_le_degree_of_isFunctionField hM
  have hmem_iff (g : E ≃ₐ[M] E) : g ∈ W ↔ π g ∈ T := by
    have hR_res : (π g).restrict K M = P := by
      simp [π, Place.restrict_restrict, Place.restrict_smul, hQ₀]
    have hram_E : Place.ramificationIdx M (g • Q₀) = 1 := by
      rw [Place.ramificationIdx_smul]
      exact hP_unram.ramificationIdx_eq_one hQ₀
    have hram_F : Place.ramificationIdx M (π g) = 1 := by
      have hmul :=
        Place.ramificationIdx_restrict_mul (k₁ := K) (F₀ := M) (F₁ := F) (g • Q₀)
      rw [hram_E] at hmul
      exact (mul_eq_one.mp hmul.symm).2
    have hdeg_eq : (π g).degree = P.degree * Place.relativeDegree K M (π g) := by
      rw [Place.degree_eq_degree_restrict_mul_relativeDegree K M (π g), hR_res]
    have hrel := Place.ramificationIdx_mul_relativeDegree_restrict_eq_relIndex M (g • Q₀) F
    rw [hram_F, one_mul] at hrel
    have hdeg_iff : (π g).degree = P.degree ↔
        (g • Q₀).integers.decompositionSubgroup M ≤ F.fixingSubgroup := by
      rw [hdeg_eq, Nat.mul_eq_left hP_pos.ne', hrel, Subgroup.relIndex_eq_one]
    simp only [W, T, Set.mem_ofPred_eq, hR_res, true_and, hdeg_iff, hD_smul,
      Subgroup.zpowers_le]
  have hsurj : ∀ R ∈ T, ∃ g ∈ W, π g = R := by
    intro R hR
    obtain ⟨Q, hQ⟩ := Place.restrict_surjective_of_finiteDimensional (k := K) (k' := K) hF hE R
    change Q.restrict K F = R at hQ
    have hQM : Q.restrict K M = Q₀.restrict K M := by
      rw [← Place.restrict_restrict (k₁ := K) (F₁ := F) Q, hQ, hR.1, hQ₀]
    obtain ⟨g, hg⟩ := Place.exists_smul_eq_of_restrict_eq hQM.symm
    have hπg : π g = R := by simp [π, hg, hQ]
    exact ⟨g, (hmem_iff g).mpr (hπg ▸ hR), hπg⟩
  have hW_fin : W.Finite := Set.toFinite W
  have hT_fin : T.Finite := (Place.finite_setOf_degree_le hF P.degree).subset fun _ h ↦ h.2.le
  rw [Set.ncard_eq_toFinset_card W hW_fin, Set.ncard_eq_toFinset_card T hT_fin]
  have hfib_sum : hW_fin.toFinset.card =
      ∑ R ∈ hT_fin.toFinset, (hW_fin.toFinset.filter fun g ↦ π g = R).card := by
    rw [← Finset.card_eq_sum_card_fiberwise (f := π) (t := hT_fin.toFinset)]
    intro g hg
    rw [Finset.mem_coe, hT_fin.mem_toFinset]
    exact (hmem_iff g).mp (hW_fin.mem_toFinset.mp hg)
  rw [hfib_sum]
  have hfib_card : ∀ R ∈ hT_fin.toFinset,
      (hW_fin.toFinset.filter fun g ↦ π g = R).card = Nat.card F.fixingSubgroup := by
    intro R hR
    have hRT : R ∈ T := hT_fin.mem_toFinset.mp hR
    obtain ⟨g₁, hg₁W, hg₁π⟩ := hsurj R hRT
    have hD₁_le : (g₁ • Q₀).integers.decompositionSubgroup M ≤ F.fixingSubgroup := by
      rw [hD_smul, Subgroup.zpowers_le]
      exact hg₁W
    have hfib_eq (g : E ≃ₐ[M] E) :
        g ∈ hW_fin.toFinset.filter (fun g ↦ π g = R) ↔
          ∃ h : F.fixingSubgroup, (h : E ≃ₐ[M] E) * g₁ = g := by
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset]
      constructor
      · rintro ⟨_, hπg⟩
        have hres : (g • Q₀).restrict K F = (g₁ • Q₀).restrict K F :=
          hπg.trans hg₁π.symm
        obtain ⟨η, hη⟩ := Place.exists_smul_eq_of_restrict_eq hres.symm
        let η' : E ≃ₐ[M] E := η.restrictScalars M
        have hη'_mem : η' ∈ F.fixingSubgroup :=
          (IntermediateField.mem_fixingSubgroup_iff _ _).mpr fun x hx ↦ η.commutes ⟨x, hx⟩
        have hη'_smul : η' • (g₁ • Q₀) = g • Q₀ := by
          simpa [η', Place.restrictScalars_smul] using hη
        have hstab : (η'⁻¹ * (g * g₁⁻¹)) • (g₁ • Q₀) = g₁ • Q₀ := by
          rw [mul_smul, mul_smul, inv_smul_smul, ← hη'_smul, inv_smul_smul]
        have hstab_mem :
            η'⁻¹ * (g * g₁⁻¹) ∈ (g₁ • Q₀).integers.decompositionSubgroup M := by
          rw [← Place.stabilizer_eq_decompositionSubgroup, MulAction.mem_stabilizer_iff]
          exact hstab
        have hmem : g * g₁⁻¹ ∈ F.fixingSubgroup := by
          have hmul := F.fixingSubgroup.mul_mem hη'_mem (hD₁_le hstab_mem)
          simpa [mul_assoc] using hmul
        exact ⟨⟨g * g₁⁻¹, hmem⟩, by simp [mul_assoc]⟩
      · rintro ⟨h, rfl⟩
        have hπ_eq : π ((h : E ≃ₐ[M] E) * g₁) = R := by
          let η : E ≃ₐ[F] E := F.fixingSubgroupEquiv h
          have hη_res : η.restrictScalars M = (h : E ≃ₐ[M] E) := by
            ext x
            exact congrFun (IntermediateField.coe_fixingSubgroupEquiv_apply F h) x
          calc π ((h : E ≃ₐ[M] E) * g₁)
              = (η • (g₁ • Q₀)).restrict K F := by
                simp only [π, mul_smul, ← hη_res, Place.restrictScalars_smul]
            _ = (g₁ • Q₀).restrict K F := Place.restrict_smul η (g₁ • Q₀)
            _ = R := hg₁π
        exact ⟨(hmem_iff _).mpr (hπ_eq ▸ hRT), hπ_eq⟩
    let φ : F.fixingSubgroup → (hW_fin.toFinset.filter fun g ↦ π g = R) :=
      fun h ↦ ⟨(h : E ≃ₐ[M] E) * g₁, (hfib_eq _).mpr ⟨h, rfl⟩⟩
    have hφ_bij : Function.Bijective φ := by
      refine ⟨fun h₁ h₂ heq ↦ ?_, fun ⟨g, hg⟩ ↦ ?_⟩
      · exact Subtype.ext (mul_right_cancel (congrArg Subtype.val heq))
      · obtain ⟨h, hh⟩ := (hfib_eq g).mp hg
        exact ⟨h, Subtype.ext hh⟩
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    exact (Nat.card_congr (Equiv.ofBijective φ hφ_bij)).symm
  rw [Finset.sum_congr rfl hfib_card, Finset.sum_const, smul_eq_mul, mul_comm]

end Helpers

/-! ### 2. Fiber-product Galois group of a constant compositum -/

section FiberProductGalois

/-- For a finite Galois extension `L / K` of function fields with exact constant fields `k_K` and
`k_L` (`k_K ≤ k_L ≤ K'`), the compositum `L' = L · K'` is finite Galois over `K` with Galois
group canonically isomorphic to the fiber product
`Γ = {(α, g) ∈ Gal(K'/k_K) × Gal(L/K) | α|_{k_L} = g|_{k_L}}`, and every `g ∈ Gal(L/K)` has
exactly `[K' : k_L]` lifts in `Γ`. -/
lemma constantCompositum_galois_fiberProd
    {k_K k_L K' K L L' : Type*}
    [Field k_K] [Finite k_K] [Field k_L] [Finite k_L] [Field K'] [Finite K']
    [Field K] [Field L] [Field L']
    [Algebra k_K k_L] [Algebra k_K K'] [Algebra k_L K'] [IsScalarTower k_K k_L K']
    [Algebra k_K K] [Algebra k_K L] [Algebra k_L L] [Algebra K L]
    [IsScalarTower k_K k_L L] [IsScalarTower k_K K L]
    [Algebra K L'] [Algebra L L'] [Algebra K' L'] [Algebra k_L L']
    [IsScalarTower K L L'] [IsScalarTower k_L L L'] [IsScalarTower k_L K' L']
    [FiniteDimensional K L] [IsGalois K L]
    (hexL : IsIntegrallyClosedIn k_L L)
    (hL'_top : constantCompositum L K' L' = ⊤) :
    let Γ : Subgroup ((K' ≃ₐ[k_K] K') × (L ≃ₐ[K] L)) :=
      { carrier := {p | ∀ c : k_L,
          algebraMap K' L' (p.1 (algebraMap k_L K' c)) =
            algebraMap L L' (p.2 (algebraMap k_L L c))}
        one_mem' := fun c ↦ by
          simp only [Prod.fst_one, Prod.snd_one, AlgEquiv.one_apply]
          rw [← IsScalarTower.algebraMap_apply k_L K' L',
            ← IsScalarTower.algebraMap_apply k_L L L']
        mul_mem' := fun {p₁ p₂} h₁ h₂ c ↦ by
          simp only [Prod.fst_mul, Prod.snd_mul, AlgEquiv.mul_apply]
          have hc2 : ∃ c' : k_L, p₂.1 (algebraMap k_L K' c) = algebraMap k_L K' c' ∧
              p₂.2 (algebraMap k_L L c) = algebraMap k_L L c' := by
            have hgal : IsIntegral k_L (p₂.2 (algebraMap k_L L c)) := by
              have h1 : IsIntegral k_K (p₂.2 (algebraMap k_L L c)) := by
                have halg : IsIntegral k_K (algebraMap k_L L c) :=
                  (Algebra.IsIntegral.isIntegral (R := k_K) c).algebraMap
                exact halg.map (p₂.2.restrictScalars k_K).toAlgHom
              exact IsIntegral.tower_top h1
            obtain ⟨c', hc'⟩ := hexL.isIntegral_iff.mp hgal
            refine ⟨c', (algebraMap K' L').injective ?_, hc'.symm⟩
            rw [h₂ c, ← hc', ← IsScalarTower.algebraMap_apply k_L L L',
              ← IsScalarTower.algebraMap_apply k_L K' L']
          obtain ⟨c', hc'1, hc'2⟩ := hc2
          rw [hc'1, hc'2, h₁ c']
        inv_mem' := fun {p} hp c ↦ by
          have hgal : IsIntegral k_L (p.2⁻¹ (algebraMap k_L L c)) := by
            have h1 : IsIntegral k_K (p.2⁻¹ (algebraMap k_L L c)) := by
              have halg : IsIntegral k_K (algebraMap k_L L c) :=
                (Algebra.IsIntegral.isIntegral (R := k_K) c).algebraMap
              exact halg.map (p.2⁻¹.restrictScalars k_K).toAlgHom
            exact IsIntegral.tower_top h1
          obtain ⟨c', hc'⟩ := hexL.isIntegral_iff.mp hgal
          have hpc' : p.2 (algebraMap k_L L c') = algebraMap k_L L c := by
            rw [hc']; exact p.2.apply_symm_apply _
          have hp1 : p.1 (algebraMap k_L K' c') = algebraMap k_L K' c :=
            (algebraMap K' L').injective <| by
              rw [hp c', hpc', ← IsScalarTower.algebraMap_apply k_L L L',
                ← IsScalarTower.algebraMap_apply k_L K' L']
          have hinv1 : p.1⁻¹ (algebraMap k_L K' c) = algebraMap k_L K' c' := by
            rw [← hp1]; exact p.1.symm_apply_apply _
          simp only [Prod.fst_inv, Prod.snd_inv]
          rw [hinv1, ← hc', ← IsScalarTower.algebraMap_apply k_L K' L',
            ← IsScalarTower.algebraMap_apply k_L L L'] }
    ∃ (act : Γ ≃* (L' ≃ₐ[K] L')),
      FiniteDimensional K L' ∧ IsGalois K L' ∧
      (∀ p : Γ, ∀ e : L, act p (algebraMap L L' e) = algebraMap L L' (p.val.2 e)) ∧
      (∀ p : Γ, ∀ c : K', act p (algebraMap K' L' c) = algebraMap K' L' (p.val.1 c)) ∧
      (∀ g : L ≃ₐ[K] L, ({p : Γ | p.val.2 = g}).ncard = Module.finrank k_L K') := by
  classical
  intro Γ
  have _ : FiniteDimensional k_K k_L := Module.Finite.of_finite
  have _ : FiniteDimensional k_K K' := Module.Finite.of_finite
  have _ : FiniteDimensional k_L K' := Module.Finite.of_finite
  have _ : Algebra.IsSeparable k_K k_L := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have _ : Algebra.IsSeparable k_L K' := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have _ : IsGalois k_K k_L := isGalois_of_finite
  have _ : IsGalois k_L K' := isGalois_of_finite
  have _ : IsGalois k_K K' := isGalois_of_finite
  have hL'_fd_L : FiniteDimensional L L' :=
    finiteDimensional_of_constantCompositum_eq_top (k := k_L) hL'_top
  have hL'_fd_K : FiniteDimensional K L' := Module.Finite.trans L L'
  have hL'_rank_L : Module.finrank L L' = Module.finrank k_L K' := by
    have htop := (IntermediateField.topEquiv (F := L) (E := L')).toLinearEquiv.finrank_eq
    rw [← htop, ← hL'_top]
    exact finrank_constantCompositum_eq_finrank_of_isSeparable (k := k_L) L K' L' hexL
  have hL'_rank_K : Module.finrank K L' = Module.finrank K L * Module.finrank k_L K' := by
    rw [← Module.finrank_mul_finrank K L L', hL'_rank_L]
  obtain ⟨γ, hγ_gen⟩ := Field.exists_primitive_element k_L K'
  have hγ_int : IsIntegral k_L γ := Algebra.IsIntegral.isIntegral γ
  let γ' : L' := algebraMap K' L' γ
  have hγ'_int : IsIntegral L γ' := by
    have h1 : IsIntegral k_L γ' := hγ_int.map (IsScalarTower.toAlgHom k_L K' L')
    exact IsIntegral.tower_top h1
  have hγ'_sub : L⟮γ'⟯ = ⊤ := by
    refine eq_top_iff.mpr ?_
    rw [← hL'_top, constantCompositum_le_iff]
    intro c
    have hc_mem : c ∈ Algebra.adjoin k_L ({γ} : Set K') := by
      have h1 : c ∈ (k_L⟮γ⟯).toSubalgebra := hγ_gen.symm ▸ IntermediateField.mem_top
      rwa [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hγ_int.isAlgebraic] at h1
    refine Algebra.adjoin_induction (fun x hx ↦ ?_) (fun r ↦ ?_)
      (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact add_mem ha hb)
      (fun _ _ _ _ ha hb ↦ by rw [map_mul]; exact mul_mem ha hb) hc_mem
    · rw [Set.mem_singleton_iff.mp hx]
      exact IntermediateField.mem_adjoin_simple_self L γ'
    · rw [← IsScalarTower.algebraMap_apply k_L K' L', IsScalarTower.algebraMap_apply k_L L L']
      exact IntermediateField.algebraMap_mem _ _
  have hγ'_adjoin : Algebra.adjoin L ({γ'} : Set L') = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hγ'_int.isAlgebraic,
      hγ'_sub]
    rfl
  have hmin_eq : minpoly L γ' = (minpoly k_L γ).map (algebraMap k_L L) := by
    have hmonL : (minpoly L γ').Monic := minpoly.monic hγ'_int
    have hmon_map : ((minpoly k_L γ).map (algebraMap k_L L)).Monic :=
      (minpoly.monic hγ_int).map _
    have hdvd : minpoly L γ' ∣ (minpoly k_L γ).map (algebraMap k_L L) := by
      refine minpoly.dvd L γ' ?_
      rw [Polynomial.aeval_map_algebraMap,
        show γ' = (IsScalarTower.toAlgHom k_L K' L') γ from rfl,
        Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
    have hdeg_L : (minpoly L γ').natDegree = Module.finrank L L' := by
      have h1 := IntermediateField.adjoin.finrank hγ'_int
      rw [hγ'_sub] at h1
      have htop := (IntermediateField.topEquiv (F := L) (E := L')).toLinearEquiv.finrank_eq
      rw [← htop, ← h1]
    have hdeg_kL : (minpoly k_L γ).natDegree = Module.finrank k_L K' := by
      have h1 := IntermediateField.adjoin.finrank hγ_int
      rw [hγ_gen] at h1
      have htop := (IntermediateField.topEquiv (F := k_L) (E := K')).toLinearEquiv.finrank_eq
      rw [← htop, ← h1]
    have hdeg_map : ((minpoly k_L γ).map (algebraMap k_L L)).natDegree =
        (minpoly L γ').natDegree := by
      rw [Polynomial.natDegree_map_eq_of_injective (algebraMap k_L L).injective,
        hdeg_kL, hdeg_L, hL'_rank_L]
    exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le hmonL hmon_map hdvd hdeg_map.le).symm
  let eAdj : AdjoinRoot (minpoly L γ') ≃ₐ[L] L' :=
    (minpoly.equivAdjoin hγ'_int).trans
      ((Subalgebra.equivOfEq _ _ hγ'_adjoin).trans Subalgebra.topEquiv)
  have heAdj_root : eAdj (AdjoinRoot.root (minpoly L γ')) = γ' :=
    congrArg Subtype.val (Algebra.adjoin.powerBasis'_gen hγ'_int)
  have heAdj_of (e : L) : eAdj (AdjoinRoot.of (minpoly L γ') e) = algebraMap L L' e := by
    change eAdj (algebraMap L (AdjoinRoot (minpoly L γ')) e) = algebraMap L L' e
    exact eAdj.commutes e
  have hlift_eval (p : Γ) :
      (minpoly L γ').eval₂ ((algebraMap L L').comp p.val.2.toRingHom)
        (algebraMap K' L' (p.val.1 γ)) = 0 := by
    rw [hmin_eq, Polynomial.eval₂_map]
    have hcomp : ((algebraMap L L').comp p.val.2.toRingHom).comp (algebraMap k_L L) =
        ((algebraMap K' L').comp p.val.1.toRingHom).comp (algebraMap k_L K') := by
      ext c
      exact (p.property c).symm
    rw [hcomp]
    change Polynomial.eval₂
      (((algebraMap K' L').comp p.val.1.toRingHom).comp (algebraMap k_L K'))
      (((algebraMap K' L').comp p.val.1.toRingHom) γ) (minpoly k_L γ) = 0
    rw [← Polynomial.hom_eval₂ (minpoly k_L γ) (algebraMap k_L K')
      ((algebraMap K' L').comp p.val.1.toRingHom) γ]
    have hev : Polynomial.eval₂ (algebraMap k_L K') γ (minpoly k_L γ) = 0 :=
      minpoly.aeval k_L γ
    rw [hev, map_zero]
  let actHom (p : Γ) : L' →+* L' :=
    (AdjoinRoot.lift ((algebraMap L L').comp p.val.2.toRingHom)
      (algebraMap K' L' (p.val.1 γ)) (hlift_eval p)).comp eAdj.symm.toRingHom
  have hactHom_L (p : Γ) (e : L) : actHom p (algebraMap L L' e) = algebraMap L L' (p.val.2 e) := by
    have harg : eAdj.symm (algebraMap L L' e) = AdjoinRoot.of (minpoly L γ') e :=
      eAdj.injective (by rw [AlgEquiv.apply_symm_apply, heAdj_of])
    change AdjoinRoot.lift _ _ (hlift_eval p) (eAdj.symm (algebraMap L L' e)) = _
    rw [harg, AdjoinRoot.lift_of]
    rfl
  have hactHom_γ (p : Γ) : actHom p γ' = algebraMap K' L' (p.val.1 γ) := by
    have harg : eAdj.symm γ' = AdjoinRoot.root (minpoly L γ') :=
      eAdj.injective (by rw [AlgEquiv.apply_symm_apply, heAdj_root])
    change AdjoinRoot.lift _ _ (hlift_eval p) (eAdj.symm γ') = _
    rw [harg, AdjoinRoot.lift_root]
  have hactHom_K' (p : Γ) (c : K') :
      actHom p (algebraMap K' L' c) = algebraMap K' L' (p.val.1 c) := by
    have hc_mem : c ∈ Algebra.adjoin k_L ({γ} : Set K') := by
      have h1 : c ∈ (k_L⟮γ⟯).toSubalgebra := hγ_gen.symm ▸ IntermediateField.mem_top
      rwa [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hγ_int.isAlgebraic] at h1
    refine Algebra.adjoin_induction (fun x hx ↦ ?_) (fun r ↦ ?_)
      (fun a b _ _ ha hb ↦ by rw [map_add, map_add, map_add, map_add, ha, hb])
      (fun a b _ _ ha hb ↦ by rw [map_mul, map_mul, map_mul, map_mul, ha, hb]) hc_mem
    · rw [Set.mem_singleton_iff.mp hx]
      exact hactHom_γ p
    · rw [← IsScalarTower.algebraMap_apply k_L K' L', IsScalarTower.algebraMap_apply k_L L L',
        hactHom_L p, ← p.property r]
  have hactHom_comp (p₁ p₂ : Γ) : (actHom p₁).comp (actHom p₂) = actHom (p₁ * p₂) := by
    refine RingHom.ext fun z ↦ ?_
    have hz : z ∈ Algebra.adjoin L ({γ'} : Set L') := hγ'_adjoin.symm ▸ trivial
    refine Algebra.adjoin_induction (fun x hx ↦ ?_) (fun e ↦ ?_)
      (fun a b _ _ ha hb ↦ by
        simp only [RingHom.comp_apply] at ha hb ⊢
        rw [map_add, map_add, map_add, ha, hb])
      (fun a b _ _ ha hb ↦ by
        simp only [RingHom.comp_apply] at ha hb ⊢
        rw [map_mul, map_mul, map_mul, ha, hb]) hz
    · rw [Set.mem_singleton_iff.mp hx, RingHom.comp_apply, hactHom_γ p₂, hactHom_K' p₁,
        hactHom_γ (p₁ * p₂)]
      rfl
    · rw [RingHom.comp_apply, hactHom_L p₂, hactHom_L p₁, hactHom_L (p₁ * p₂)]
      rfl
  have hactHom_one : actHom 1 = RingHom.id L' := by
    refine RingHom.ext fun z ↦ ?_
    have hz : z ∈ Algebra.adjoin L ({γ'} : Set L') := hγ'_adjoin.symm ▸ trivial
    refine Algebra.adjoin_induction (fun x hx ↦ ?_) (fun e ↦ ?_)
      (fun a b _ _ ha hb ↦ by rw [map_add, ha, hb]; rfl)
      (fun a b _ _ ha hb ↦ by rw [map_mul, ha, hb]; rfl) hz
    · rw [Set.mem_singleton_iff.mp hx, hactHom_γ 1]
      rfl
    · rw [hactHom_L 1]
      rfl
  let actFun (p : Γ) : L' ≃ₐ[K] L' :=
    { toFun := actHom p
      invFun := actHom p⁻¹
      left_inv := fun z ↦ by
        have h := congrFun (congrArg DFunLike.coe (hactHom_comp p⁻¹ p)) z
        rw [inv_mul_cancel, hactHom_one] at h
        exact h
      right_inv := fun z ↦ by
        have h := congrFun (congrArg DFunLike.coe (hactHom_comp p p⁻¹)) z
        rw [mul_inv_cancel, hactHom_one] at h
        exact h
      map_mul' := (actHom p).map_mul
      map_add' := (actHom p).map_add
      map_smul' := fun x z ↦ by
        simp only [Algebra.smul_def, map_mul]
        rw [IsScalarTower.algebraMap_apply K L L', hactHom_L p, AlgEquiv.commutes] }
  let actMon : Γ →* (L' ≃ₐ[K] L') :=
    { toFun := actFun
      map_one' := AlgEquiv.ext fun z ↦ congrFun (congrArg DFunLike.coe hactHom_one) z
      map_mul' := fun p₁ p₂ ↦ AlgEquiv.ext fun z ↦
        (congrFun (congrArg DFunLike.coe (hactHom_comp p₁ p₂)) z).symm }
  have hactMon_inj : Function.Injective actMon := fun p₁ p₂ h ↦ by
    apply Subtype.ext
    apply Prod.ext
    · ext c
      apply (algebraMap K' L').injective
      rw [← hactHom_K' p₁ c, ← hactHom_K' p₂ c]
      exact congrFun (congrArg DFunLike.coe h) (algebraMap K' L' c)
    · ext e
      apply (algebraMap L L').injective
      rw [← hactHom_L p₁ e, ← hactHom_L p₂ e]
      exact congrFun (congrArg DFunLike.coe h) (algebraMap L L' e)
  have hfib_card (g : L ≃ₐ[K] L) : ({p : Γ | p.val.2 = g}).ncard = Module.finrank k_L K' := by
    let _ : Fintype k_K := Fintype.ofFinite k_K
    have hex_lift (h : L ≃ₐ[K] L) (c : k_L) :
        ∃ c' : k_L, algebraMap k_L L c' = h (algebraMap k_L L c) :=
      hexL.isIntegral_iff.mp
        (IsIntegral.tower_top ((Algebra.IsIntegral.isIntegral (R := k_K) c).algebraMap.map
          (h.restrictScalars k_K).toAlgHom))
    let liftFun (h : L ≃ₐ[K] L) (c : k_L) : k_L := Classical.choose (hex_lift h c)
    have hlift_spec (h : L ≃ₐ[K] L) (c : k_L) :
        algebraMap k_L L (liftFun h c) = h (algebraMap k_L L c) :=
      Classical.choose_spec (hex_lift h c)
    let τ_L : k_L ≃ₐ[k_K] k_L :=
      { toFun := liftFun g
        invFun := liftFun g.symm
        left_inv := fun c ↦ (algebraMap k_L L).injective <| by
          rw [hlift_spec g.symm, hlift_spec g, g.symm_apply_apply]
        right_inv := fun c ↦ (algebraMap k_L L).injective <| by
          rw [hlift_spec g, hlift_spec g.symm, g.apply_symm_apply]
        map_mul' := fun a b ↦ (algebraMap k_L L).injective <| by
          rw [hlift_spec g, map_mul, map_mul, map_mul, hlift_spec g, hlift_spec g]
        map_add' := fun a b ↦ (algebraMap k_L L).injective <| by
          rw [hlift_spec g, map_add, map_add, map_add, hlift_spec g, hlift_spec g]
        map_smul' := fun r c ↦ (algebraMap k_L L).injective <| by
          rw [hlift_spec g]
          simp only [Algebra.smul_def, map_mul]
          rw [← IsScalarTower.algebraMap_apply k_K k_L L,
            IsScalarTower.algebraMap_apply k_K K L, g.commutes, hlift_spec g] }
    have hτ_L_spec (c : k_L) : algebraMap k_L L (τ_L c) = g (algebraMap k_L L c) :=
      hlift_spec g c
    obtain ⟨j, hj⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow k_K k_L).2 τ_L
    change (FiniteField.frobeniusAlgEquivOfAlgebraic k_K k_L) ^ j.val = τ_L at hj
    let α₀ : K' ≃ₐ[k_K] K' := (FiniteField.frobeniusAlgEquivOfAlgebraic k_K K') ^ j.val
    have hα₀_spec (c : k_L) : α₀ (algebraMap k_L K' c) = algebraMap k_L K' (τ_L c) := by
      have hpow : ∀ m : ℕ, ∀ c : k_L,
          ((FiniteField.frobeniusAlgEquivOfAlgebraic k_K K') ^ m) (algebraMap k_L K' c) =
            algebraMap k_L K'
              (((FiniteField.frobeniusAlgEquivOfAlgebraic k_K k_L) ^ m) c) := by
        intro m
        induction m with
        | zero => intro c; simp
        | succ m ih =>
          intro c
          rw [pow_succ', AlgEquiv.mul_apply, ih, pow_succ', AlgEquiv.mul_apply]
          change (algebraMap k_L K' _) ^ Fintype.card k_K =
            algebraMap k_L K' (_ ^ Fintype.card k_K)
          rw [map_pow]
      rw [hpow j.val c, hj]
    let ψ : (K' ≃ₐ[k_L] K') → {p : Γ | p.val.2 = g} := fun β ↦
      ⟨⟨(α₀ * β.restrictScalars k_K, g), fun c ↦ by
        simp only [AlgEquiv.mul_apply, AlgEquiv.restrictScalars_apply, β.commutes, hα₀_spec c]
        rw [← IsScalarTower.algebraMap_apply k_L K' L', IsScalarTower.algebraMap_apply k_L L L',
          hτ_L_spec c]⟩, rfl⟩
    have hψ_bij : Function.Bijective ψ := by
      constructor
      · intro β₁ β₂ h
        have h1 : α₀ * β₁.restrictScalars k_K = α₀ * β₂.restrictScalars k_K :=
          congrArg (fun x : {p : Γ | p.val.2 = g} ↦ x.val.val.1) h
        have h2 : β₁.restrictScalars k_K = β₂.restrictScalars k_K := mul_left_cancel h1
        exact AlgEquiv.ext fun c ↦ congrFun (congrArg DFunLike.coe h2) c
      · rintro ⟨⟨⟨α, g'⟩, hmem⟩, rfl⟩
        have hcomm (c : k_L) : (α₀⁻¹ * α) (algebraMap k_L K' c) = algebraMap k_L K' c := by
          have hαc : α (algebraMap k_L K' c) = algebraMap k_L K' (τ_L c) :=
            (algebraMap K' L').injective <| by
              rw [hmem c, ← hτ_L_spec c, ← IsScalarTower.algebraMap_apply k_L L L',
                ← IsScalarTower.algebraMap_apply k_L K' L']
          rw [AlgEquiv.mul_apply, hαc, ← hα₀_spec c]
          exact α₀.symm_apply_apply _
        let β : K' ≃ₐ[k_L] K' := AlgEquiv.ofCommutes (α₀⁻¹ * α).toRingEquiv hcomm
        refine ⟨β, Subtype.ext (Subtype.ext (Prod.ext ?_ rfl))⟩
        ext c
        change (α₀ * (α₀⁻¹ * α)) c = α c
        rw [← mul_assoc, mul_inv_cancel, one_mul]
    rw [← Nat.card_coe_set_eq, ← Nat.card_congr (Equiv.ofBijective ψ hψ_bij),
      IsGalois.card_aut_eq_finrank k_L K']
  have hcard_Γ : Nat.card Γ = Module.finrank K L' := by
    have hΓ_fin : (Set.univ : Set Γ).Finite := Set.toFinite _
    have hG_fin : (Set.univ : Set (L ≃ₐ[K] L)).Finite := Set.toFinite _
    have hsum : hΓ_fin.toFinset.card =
        ∑ g ∈ hG_fin.toFinset, (hΓ_fin.toFinset.filter fun p : Γ ↦ p.val.2 = g).card := by
      rw [← Finset.card_eq_sum_card_fiberwise (f := fun p : Γ ↦ p.val.2) (t := hG_fin.toFinset)]
      intro _ _
      simp
    have hterm : ∀ g ∈ hG_fin.toFinset,
        (hΓ_fin.toFinset.filter fun p : Γ ↦ p.val.2 = g).card = Module.finrank k_L K' := by
      intro g _
      rw [← hfib_card g, Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
      congr 1
      ext p
      simp
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ,
      show (Finset.univ : Finset Γ) = hΓ_fin.toFinset by ext; simp,
      hsum, Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul,
      show hG_fin.toFinset.card = Nat.card (L ≃ₐ[K] L) by
        rw [Nat.card_eq_fintype_card, ← Finset.card_univ]; congr 1; ext; simp,
      IsGalois.card_aut_eq_finrank K L, hL'_rank_K]
  have hcard_aut : Nat.card (L' ≃ₐ[K] L') = Module.finrank K L' := by
    refine le_antisymm ?_ ?_
    · have hle := card_algHom_le_finrank K L' L'
      have hcard_le : Nat.card (L' ≃ₐ[K] L') ≤ Nat.card (L' →ₐ[K] L') :=
        Nat.card_le_card_of_injective (fun f ↦ f.toAlgHom) fun f₁ f₂ h ↦
          AlgEquiv.ext fun x ↦ DFunLike.congr_fun h x
      exact hcard_le.trans hle
    · rw [← hcard_Γ]
      exact Nat.card_le_card_of_injective actMon hactMon_inj
  have hL'_gal : IsGalois K L' := IsGalois.of_card_aut_eq_finrank (F := K) (E := L') hcard_aut
  have hactMon_bij : Function.Bijective actMon :=
    hactMon_inj.bijective_of_nat_card_le (by rw [hcard_Γ, hcard_aut])
  exact ⟨MulEquiv.ofBijective actMon hactMon_bij, hL'_fd_K, hL'_gal,
    hactHom_L, hactHom_K', hfib_card⟩

end FiberProductGalois

/-! ### 3. Frobenius identification and strict-divisor bound -/

section FrobeniusAndBounds

/-- Lifting an unramified place `P` of `K / Fq` through `L' = L · K'`: `P` stays unramified in
`L' / K`, and at any `Q''₀ | Q₀ | P` the Frobenius automorphism equals
`act ⟨(φ_P, φ₀), hpair⟩`. -/
lemma frobenius_fiberProd_eq
    {Fq k_K k_L K' K L L' : Type*}
    [Field Fq] [Finite Fq] [Field k_K] [Field k_L] [Finite k_L]
    [Field K'] [Finite K'] [Field K] [Field L] [Field L']
    [Algebra Fq k_L] [Algebra Fq K'] [Algebra Fq K] [Algebra Fq L] [Algebra Fq L']
    [Algebra k_K K'] [Algebra k_L K']
    [Algebra k_L L] [Algebra K L]
    [IsScalarTower Fq k_L L] [IsScalarTower Fq K L]
    [Algebra K L'] [Algebra L L'] [Algebra K' L'] [Algebra k_L L']
    [IsScalarTower Fq K L'] [IsScalarTower Fq L L'] [IsScalarTower Fq K' L']
    [IsScalarTower K L L'] [IsScalarTower k_L L L'] [IsScalarTower k_L K' L']
    [FiniteDimensional K L] [IsGalois K L] [FiniteDimensional K L'] [IsGalois K L']
    (hK : IsFunctionField Fq K) (hL'_top : constantCompositum L K' L' = ⊤)
    {Γ : Subgroup ((K' ≃ₐ[k_K] K') × (L ≃ₐ[K] L))}
    (act : Γ ≃* (L' ≃ₐ[K] L'))
    (hact_L : ∀ p : Γ, ∀ e : L, act p (algebraMap L L' e) = algebraMap L L' (p.val.2 e))
    (hact_K' : ∀ p : Γ, ∀ c : K', act p (algebraMap K' L' c) = algebraMap K' L' (p.val.1 c))
    {P : Place Fq K} (hP_unram : P.IsUnramified (k' := Fq) (F' := L))
    {Q₀ : Place Fq L} (hQ₀ : Q₀.restrict Fq K = P)
    {φ₀ : L ≃ₐ[K] L} (hφ₀ : φ₀ ∈ Q₀.integers.decompositionSubgroup K)
    (hfrob : ∀ x : Q₀.ResidueField,
      Place.residueAut K Q₀ ⟨φ₀, hφ₀⟩ x = x ^ (Nat.card Fq ^ P.degree))
    {φ_P : K' ≃ₐ[k_K] K'} (hφ_P : ∀ c : K', φ_P c = c ^ (Nat.card Fq ^ P.degree))
    (hpair : (φ_P, φ₀) ∈ Γ) :
    ∃ (Q''₀ : Place Fq L'), Q''₀.restrict Fq K = P ∧
      P.IsUnramified (k' := Fq) (F' := L') ∧
      ∃ (hτ : act ⟨(φ_P, φ₀), hpair⟩ ∈ Q''₀.integers.decompositionSubgroup K),
        ∀ x : Q''₀.ResidueField,
          Place.residueAut K Q''₀ ⟨act ⟨(φ_P, φ₀), hpair⟩, hτ⟩ x =
            x ^ (Nat.card Fq ^ P.degree) := by
  have hL : IsFunctionField Fq L := hK.finite_extension
  have hL' : IsFunctionField Fq L' := hK.finite_extension
  have _ : FiniteDimensional L L' := Module.Finite.of_restrictScalars_finite K L L'
  have _ : FiniteDimensional k_L K' := Module.Finite.of_finite
  have _ : Algebra.IsSeparable k_L K' := Algebra.IsAlgebraic.isSeparable_of_perfectField
  obtain ⟨Q''₀, hQ''₀_L⟩ :=
    Place.restrict_surjective_of_finiteDimensional (k := Fq) (k' := Fq) hL hL' Q₀
  change Q''₀.restrict Fq L = Q₀ at hQ''₀_L
  have hQ''₀_K : Q''₀.restrict Fq K = P := by
    rw [← Place.restrict_restrict (k₁ := Fq) (F₁ := L) Q''₀, hQ''₀_L, hQ₀]
  have hP_unram_L' : P.IsUnramified (k' := Fq) (F' := L') := by
    rw [Place.isUnramified_iff]
    refine ⟨⟨Q''₀, hQ''₀_K⟩, fun Q'' hQ'' ↦ ?_⟩
    have hres_K : (Q''.restrict Fq L).restrict Fq K = P := by
      rw [Place.restrict_restrict, hQ'']
    have hram_L : Place.ramificationIdx K (Q''.restrict Fq L) = 1 :=
      hP_unram.ramificationIdx_eq_one hres_K
    have hram_L' : Place.ramificationIdx L Q'' = 1 := by
      rw [← placeChangeConst_ramificationIdx (k := Fq) (k₁ := k_L) (k₂ := K') Q'']
      exact Place.ramificationIdx_eq_one_of_constantCompositum_eq_top (k := k_L) hL'_top
        (placeChangeConst K' Q'')
    refine ⟨?_, ?_⟩
    · have hmul := Place.ramificationIdx_restrict_mul (k₁ := Fq) (F₀ := K) (F₁ := L) Q''
      rw [hram_L', hram_L, one_mul] at hmul
      exact hmul
    · have _ : FiniteDimensional Fq Q''.ResidueField := Q''.finiteDimensional_residueField hL'
      have _ : FiniteDimensional Fq (Q''.restrict Fq K).ResidueField :=
        hQ'' ▸ P.finiteDimensional_residueField hK
      have _ : Algebra.IsAlgebraic Fq Q''.ResidueField :=
        Algebra.IsAlgebraic.of_finite Fq Q''.ResidueField
      exact Algebra.isSeparable_tower_top_of_isSeparable Fq (Q''.restrict Fq K).ResidueField
        Q''.ResidueField
  have hres_frob_exists :
      ∃ τ : Q''₀.integers.decompositionSubgroup K,
        ∀ x : Q''₀.ResidueField,
          Place.residueAut K Q''₀ τ x = x ^ (Nat.card Fq ^ P.degree) := by
    let _ : Fintype Fq := Fintype.ofFinite Fq
    have _ : FiniteDimensional Fq (Q''₀.restrict Fq K).ResidueField :=
      hQ''₀_K ▸ P.finiteDimensional_residueField hK
    have _ : Finite (Q''₀.restrict Fq K).ResidueField := Module.finite_of_finite Fq
    let _ : Fintype (Q''₀.restrict Fq K).ResidueField := Fintype.ofFinite _
    have hcardP' : Fintype.card (Q''₀.restrict Fq K).ResidueField =
        Nat.card Fq ^ P.degree := by
      rw [Module.card_eq_pow_finrank (K := Fq) (V := (Q''₀.restrict Fq K).ResidueField),
        ← Place.degree_eq_finrank, hQ''₀_K, Nat.card_eq_fintype_card]
    obtain ⟨τ, hτ⟩ := Place.residueAut_surjective K Q''₀
      (FiniteField.frobeniusAlgEquivOfAlgebraic
        (Q''₀.restrict Fq K).ResidueField Q''₀.ResidueField)
    refine ⟨τ, fun x ↦ ?_⟩
    rw [hτ, FiniteField.frobeniusAlgEquivOfAlgebraic_apply, hcardP']
  obtain ⟨τ, hτ_frob⟩ := hres_frob_exists
  obtain ⟨p, hp⟩ := act.surjective (τ : L' ≃ₐ[K] L')
  have hα_eq : p.val.1 = φ_P := by
    refine AlgEquiv.ext fun c ↦ ?_
    have hc_int : algebraMap K' L' c ∈ Q''₀.integers :=
      Q''₀.mem_integers_of_mem_algebraicClosure
        (mem_algebraicClosure_iff.mpr (Algebra.IsAlgebraic.isAlgebraic c).algebraMap)
    let c' : Q''₀.integers := ⟨algebraMap K' L' c, hc_int⟩
    have hres_zero :
        IsLocalRing.residue Q''₀.integers (τ • c' - c' ^ (Nat.card Fq ^ P.degree)) = 0 := by
      rw [map_sub, map_pow, ← Place.residueAut_residue K Q''₀ τ c', hτ_frob, sub_self]
    have hlt : Q''₀.valuation ((τ : L' ≃ₐ[K] L') (algebraMap K' L' c) -
        (algebraMap K' L' c) ^ (Nat.card Fq ^ P.degree)) < 1 := by
      simpa [c', ValuationSubring.coe_decompositionSubgroup_smul] using
        Q''₀.residue_eq_zero_iff_valuation_lt_one.mp hres_zero
    have hsub_eq : (τ : L' ≃ₐ[K] L') (algebraMap K' L' c) -
        (algebraMap K' L' c) ^ (Nat.card Fq ^ P.degree) =
        algebraMap K' L' (p.val.1 c - φ_P c) := by
      rw [← hp, map_sub, hact_K' p c, ← map_pow, hφ_P c]
    rw [hsub_eq] at hlt
    by_contra hne
    have hne0 : algebraMap K' L' (p.val.1 c - φ_P c) ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap K' L').injective).mpr (sub_ne_zero.mpr hne)
    have halg : IsAlgebraic Fq (algebraMap K' L' (p.val.1 c - φ_P c)) :=
      (Algebra.IsAlgebraic.isAlgebraic (p.val.1 c - φ_P c)).algebraMap
    exact lt_irrefl 1 (Q''₀.valuation_eq_one_of_isAlgebraic halg hne0 ▸ hlt)
  have hg_eq : p.val.2 = φ₀ := by
    have hact_res : (act p • Q''₀).restrict Fq L = p.val.2 • Q₀ := by
      apply Place.integers_injective
      ext e
      have hinv : (act p).symm (algebraMap L L' e) = algebraMap L L' (p.val.2.symm e) := by
        apply (act p).injective
        rw [AlgEquiv.apply_symm_apply, hact_L, AlgEquiv.apply_symm_apply]
      rw [Place.mem_integers_restrict_iff, Place.mem_integers_smul_iff,
        Place.mem_integers_smul_iff, hinv, ← Place.mem_integers_restrict_iff Fq L Q''₀,
        hQ''₀_L]
    have hg_fix : p.val.2 • Q₀ = Q₀ := by
      have hτ_fix : act p • Q''₀ = Q''₀ := by
        rw [hp]
        exact MulAction.mem_stabilizer_iff.mp
          ((Place.stabilizer_eq_decompositionSubgroup (F := K) Q''₀).symm ▸ τ.property)
      rw [← hact_res, hτ_fix, hQ''₀_L]
    have hg_mem : p.val.2 ∈ Q₀.integers.decompositionSubgroup K := by
      rw [← Place.stabilizer_eq_decompositionSubgroup, MulAction.mem_stabilizer_iff]
      exact hg_fix
    have hres_g :
        Place.residueAut K Q₀ ⟨p.val.2, hg_mem⟩ =
          Place.residueAut K Q₀ ⟨φ₀, hφ₀⟩ := by
      ext z
      obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective (R := Q₀.integers) z
      rw [hfrob, Place.residueAut_residue]
      have hx_int : algebraMap L L' (x : L) ∈ Q''₀.integers := by
        rw [← Place.mem_integers_restrict_iff Fq L Q''₀, hQ''₀_L]
        exact x.property
      let x' : Q''₀.integers := ⟨algebraMap L L' (x : L), hx_int⟩
      have hres0 :
          IsLocalRing.residue Q''₀.integers (τ • x' - x' ^ (Nat.card Fq ^ P.degree)) = 0 := by
        rw [map_sub, map_pow, ← Place.residueAut_residue K Q''₀ τ x', hτ_frob, sub_self]
      have hlt : Q''₀.valuation ((τ : L' ≃ₐ[K] L') (algebraMap L L' (x : L)) -
          (algebraMap L L' (x : L)) ^ (Nat.card Fq ^ P.degree)) < 1 := by
        simpa [x', ValuationSubring.coe_decompositionSubgroup_smul] using
          Q''₀.residue_eq_zero_iff_valuation_lt_one.mp hres0
      have hlt₀ : Q₀.valuation (p.val.2 (x : L) - (x : L) ^ (Nat.card Fq ^ P.degree)) < 1 := by
        let d : L := p.val.2 (x : L) - (x : L) ^ (Nat.card Fq ^ P.degree)
        have hd : Q''₀.valuation (algebraMap L L' d) < 1 := by
          simpa only [d, map_sub, map_pow, ← hact_L p (x : L), hp] using hlt
        rw [Place.valuation_algebraMap_restrict Fq L Q''₀ d, hQ''₀_L] at hd
        by_contra hge
        exact not_lt.mpr (one_le_pow₀ (not_lt.mp hge)) hd
      have hres₀ : IsLocalRing.residue Q₀.integers
          ((⟨p.val.2, hg_mem⟩ : Q₀.integers.decompositionSubgroup K) • x -
            x ^ (Nat.card Fq ^ P.degree)) = 0 := by
        rw [Q₀.residue_eq_zero_iff_valuation_lt_one]
        simpa [ValuationSubring.coe_decompositionSubgroup_smul] using hlt₀
      rw [map_sub, map_pow, sub_eq_zero] at hres₀
      exact hres₀
    have _ : Algebra.IsSeparable (Q₀.restrict Fq K).ResidueField Q₀.ResidueField :=
      hP_unram.isSeparable hQ₀
    have hinertia : Nat.card (Q₀.integers.inertiaSubgroup K) = 1 := by
      rw [Place.card_inertiaSubgroup K Q₀, hP_unram.ramificationIdx_eq_one hQ₀]
    have hker :
        (⟨p.val.2, hg_mem⟩ : Q₀.integers.decompositionSubgroup K)⁻¹ * ⟨φ₀, hφ₀⟩ ∈
          Q₀.integers.inertiaSubgroup K := by
      rw [← Place.ker_residueAut K Q₀, MonoidHom.mem_ker, map_mul, map_inv, hres_g,
        inv_mul_cancel]
    have h1 :
        (⟨p.val.2, hg_mem⟩ : Q₀.integers.decompositionSubgroup K)⁻¹ *
          ⟨φ₀, hφ₀⟩ = 1 :=
      congrArg Subtype.val ((Nat.card_eq_one_iff_unique.mp hinertia).1.elim ⟨_, hker⟩ 1)
    exact congrArg Subtype.val (inv_mul_eq_one.mp h1)
  have hp_eq : p = ⟨(φ_P, φ₀), hpair⟩ := Subtype.ext (Prod.ext hα_eq hg_eq)
  have hτ_eq : (τ : L' ≃ₐ[K] L') = act ⟨(φ_P, φ₀), hpair⟩ := by rw [← hp, hp_eq]
  have hτ_mem :
      act ⟨(φ_P, φ₀), hpair⟩ ∈ Q''₀.integers.decompositionSubgroup K :=
    hτ_eq ▸ τ.property
  have hτ_sub_eq :
      (⟨act ⟨(φ_P, φ₀), hpair⟩, hτ_mem⟩ :
        Q''₀.integers.decompositionSubgroup K) = τ :=
    Subtype.ext hτ_eq.symm
  exact ⟨Q''₀, hQ''₀_K, hP_unram_L', hτ_mem,
    fun x ↦ by rw [hτ_sub_eq]; exact hτ_frob x⟩

private lemma sum_Icc_pow_le_two_mul_pow {Q : ℝ} (hQ : 2 ≤ Q) (M : ℕ) :
    ∑ t ∈ Finset.Icc 1 M, Q ^ t ≤ 2 * Q ^ M := by
  induction M with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [hIcc, Finset.sum_insert hnot]
    have hQpos : 0 ≤ Q ^ m := by positivity
    have h1 : 2 * Q ^ m ≤ Q * Q ^ m := mul_le_mul_of_nonneg_right hQ hQpos
    have h2 : Q ^ (m + 1) = Q * Q ^ m := by rw [pow_succ']
    linarith

/-- Hasse–Weil upper bound on the sum of degrees of places of `K / Fq` whose degree strictly
divides `n`. -/
lemma sum_strict_divisors_degree_le {Fq K : Type*} [Field Fq] [Finite Fq]
    [Field K] [Algebra Fq K] (hK : IsFunctionField Fq K)
    {n : ℕ} (hn : 1 ≤ n) (hf_dvd : Module.finrank Fq (algebraicClosure Fq K) ∣ n)
    (hS_fin : ({P : Place Fq K | P.degree ∣ n ∧ P.degree < n}).Finite) :
    ∑ P ∈ hS_fin.toFinset, (P.degree : ℝ) ≤
      2 * (Module.finrank Fq (algebraicClosure Fq K) : ℝ) *
        (2 + 2 * (genus (algebraicClosure Fq K) K : ℝ)) *
        (Nat.card Fq : ℝ) ^ ((n : ℝ) / 2) := by
  classical
  let k_K := algebraicClosure Fq K
  have _ : FiniteDimensional Fq k_K := hK.finiteDimensional_algebraicClosure
  have _ : Finite k_K := Module.finite_of_finite Fq
  have _ : Algebra.IsAlgebraic Fq k_K := Algebra.IsAlgebraic.of_finite Fq k_K
  have hK_kK : IsFunctionField k_K K := hK.of_isAlgebraic
  have hex_kK : IsIntegrallyClosedIn k_K K := isIntegrallyClosedIn_algebraicClosure
  let f_K : ℕ := Module.finrank Fq k_K
  have hf_pos : 0 < f_K := Module.finrank_pos
  let m : ℕ := n / f_K
  have hm_eq : f_K * m = n := Nat.mul_div_cancel' hf_dvd
  have hm_pos : 1 ≤ m := by
    by_contra h0
    have hm0 : m = 0 := Nat.lt_one_iff.mp (Nat.not_le.mp h0)
    rw [hm0, mul_zero] at hm_eq
    exact absurd hm_eq.symm (by omega)
  let M : ℕ := m / 2
  let e := placeChangeConst (k := Fq) k_K (F := K)
  let T : Finset (Place k_K K) := hS_fin.toFinset.image e
  have hsum_img : ∑ P ∈ hS_fin.toFinset, (P.degree : ℝ) =
      (f_K : ℝ) * ∑ Q ∈ T, (Q.degree : ℝ) := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ e.injective h), Finset.mul_sum]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    have hdeg := placeChangeConst_degree (k := Fq) k_K P
    exact_mod_cast hdeg.symm
  have hT_le : ∀ Q ∈ T, 1 ≤ Q.degree ∧ Q.degree ≤ M := by
    intro Q hQ
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hQ
    have hPmem := hS_fin.mem_toFinset.mp hP
    have hdeg : f_K * (e P).degree = P.degree := placeChangeConst_degree k_K P
    have h1 : 1 ≤ (e P).degree := (e P).one_le_degree_of_isFunctionField hK_kK
    have hdvd_m : (e P).degree ∣ m := by
      obtain ⟨c, hc⟩ := hPmem.1
      refine ⟨c, ?_⟩
      have hmul : f_K * ((e P).degree * c) = f_K * m := by
        rw [← mul_assoc, hdeg, ← hc, hm_eq]
      exact Nat.eq_of_mul_eq_mul_left hf_pos hmul.symm
    have hlt_m : (e P).degree < m := by
      by_contra hge
      have hle : f_K * m ≤ f_K * (e P).degree := Nat.mul_le_mul_left f_K (not_lt.mp hge)
      rw [hm_eq, hdeg] at hle
      exact hPmem.2.not_ge hle
    obtain ⟨c, hc⟩ := hdvd_m
    have hc2 : 2 ≤ c := by
      by_contra hlt2
      have : c = 0 ∨ c = 1 := by omega
      rcases this with rfl | rfl
      · simp at hc; omega
      · simp at hc; omega
    have h2 : 2 * (e P).degree ≤ m := by nlinarith
    exact ⟨h1, by omega⟩
  have hT_sum : ∑ Q ∈ T, (Q.degree : ℝ) ≤
      ∑ t ∈ Finset.Icc 1 M, (weightedPlaceCount k_K K t : ℝ) := by
    have hpart : ∑ Q ∈ T, (Q.degree : ℝ) =
        ∑ t ∈ Finset.Icc 1 M,
          ∑ Q ∈ T.filter (fun Q ↦ Q.degree = t), (Q.degree : ℝ) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun Q : Place k_K K ↦ Q.degree)
        (t := Finset.Icc 1 M)]
      intro Q hQ
      rw [Finset.mem_Icc]
      exact hT_le Q hQ
    rw [hpart]
    refine Finset.sum_le_sum fun t ht ↦ ?_
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have hfilt_sum : ∑ Q ∈ T.filter (fun Q ↦ Q.degree = t), (Q.degree : ℝ) =
        (t : ℝ) * ((T.filter (fun Q ↦ Q.degree = t)).card : ℝ) := by
      have hcongr : ∑ Q ∈ T.filter (fun Q ↦ Q.degree = t), (Q.degree : ℝ) =
          ∑ _ ∈ T.filter (fun Q ↦ Q.degree = t), (t : ℝ) :=
        Finset.sum_congr rfl fun Q hQ ↦ by rw [(Finset.mem_filter.mp hQ).2]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hfilt_sum]
    have hcard_le : (T.filter (fun Q ↦ Q.degree = t)).card ≤
        ({Q : Place k_K K | Q.degree = t}).ncard := by
      have hfin : ({Q : Place k_K K | Q.degree = t}).Finite :=
        (Place.finite_setOf_degree_le hK_kK t).subset fun _ h ↦ h.le
      rw [Set.ncard_eq_toFinset_card _ hfin]
      exact Finset.card_le_card fun Q hQ ↦ hfin.mem_toFinset.mpr (Finset.mem_filter.mp hQ).2
    have hsingle : t * ({Q : Place k_K K | Q.degree = t}).ncard ≤ weightedPlaceCount k_K K t := by
      rw [weightedPlaceCount_def]
      exact Finset.single_le_sum (f := fun d ↦ d * ({Q : Place k_K K | Q.degree = d}).ncard)
        (fun _ _ ↦ Nat.zero_le _) (Nat.mem_divisors.mpr ⟨dvd_refl t, by omega⟩)
    exact_mod_cast (Nat.mul_le_mul_left t hcard_le).trans hsingle
  let Q_K : ℝ := (Nat.card k_K : ℝ)
  have hQK_eq : Q_K = (Nat.card Fq : ℝ) ^ f_K := by
    dsimp only [Q_K, f_K]
    let _ : Fintype Fq := Fintype.ofFinite Fq
    let _ : Fintype k_K := Fintype.ofFinite k_K
    have hcard := Module.card_eq_pow_finrank (K := Fq) (V := k_K)
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hcard]
    push_cast
    rfl
  have hQK2 : (2 : ℝ) ≤ Q_K := by
    dsimp only [Q_K]
    exact_mod_cast (Finite.one_lt_card (α := k_K))
  have hterm_le : ∀ t ∈ Finset.Icc 1 M,
      (weightedPlaceCount k_K K t : ℝ) ≤
        (2 + 2 * (genus k_K K : ℝ)) * Q_K ^ t := by
    intro t ht
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have hhw := abs_weightedPlaceCount_sub_le hK_kK hex_kK ht1
    have hle1 := (abs_le.mp hhw).2
    have h1_le : (1 : ℝ) ≤ Q_K ^ t := one_le_pow₀ (by linarith)
    have hhalf_le : Q_K ^ ((t : ℝ) / 2) ≤ Q_K ^ t := by
      rw [← Real.rpow_natCast Q_K t]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hmul_le : 2 * (genus k_K K : ℝ) * Q_K ^ ((t : ℝ) / 2) ≤
        2 * (genus k_K K : ℝ) * Q_K ^ t :=
      mul_le_mul_of_nonneg_left hhalf_le (by positivity)
    dsimp only [Q_K] at h1_le hhalf_le hmul_le ⊢
    linarith
  have hpow_M : Q_K ^ M ≤ (Nat.card Fq : ℝ) ^ ((n : ℝ) / 2) := by
    rw [hQK_eq, ← pow_mul, ← Real.rpow_natCast]
    have hq1 : (1 : ℝ) ≤ (Nat.card Fq : ℝ) := by
      exact_mod_cast (Finite.one_lt_card (α := Fq)).le
    refine Real.rpow_le_rpow_of_exponent_le hq1 ?_
    have h2M : 2 * (f_K * M) ≤ n := by
      have : 2 * M ≤ m := Nat.mul_div_le m 2
      calc 2 * (f_K * M) = f_K * (2 * M) := by ring
        _ ≤ f_K * m := Nat.mul_le_mul_left f_K this
        _ = n := hm_eq
    have h2Mr : (2 : ℝ) * ((f_K * M : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2M
    linarith
  have hsum_le : ∑ t ∈ Finset.Icc 1 M, (weightedPlaceCount k_K K t : ℝ) ≤
      (2 + 2 * (genus k_K K : ℝ)) * (2 * (Nat.card Fq : ℝ) ^ ((n : ℝ) / 2)) := by
    calc ∑ t ∈ Finset.Icc 1 M, (weightedPlaceCount k_K K t : ℝ)
        ≤ ∑ t ∈ Finset.Icc 1 M, (2 + 2 * (genus k_K K : ℝ)) * Q_K ^ t :=
          Finset.sum_le_sum hterm_le
      _ = (2 + 2 * (genus k_K K : ℝ)) * ∑ t ∈ Finset.Icc 1 M, Q_K ^ t :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (2 + 2 * (genus k_K K : ℝ)) * (2 * Q_K ^ M) :=
          mul_le_mul_of_nonneg_left (sum_Icc_pow_le_two_mul_pow hQK2 M) (by positivity)
      _ ≤ (2 + 2 * (genus k_K K : ℝ)) * (2 * (Nat.card Fq : ℝ) ^ ((n : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hpow_M (by positivity)) (by positivity)
  rw [hsum_img]
  have hfinal := mul_le_mul_of_nonneg_left (hT_sum.trans hsum_le) (Nat.cast_nonneg f_K)
  linarith

end FrobeniusAndBounds

end TauCeti.FunctionField
