module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.NumberTheory.NumberField.Basic

import PaperLib.NumberTheory.NumberField.KummerCyclotomicSplitting
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.NumberTheory.NumberField.Units.Basic
import Mathlib.NumberTheory.RamificationInertia.Unramified
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
import Mathlib.RingTheory.Frobenius
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Norm.Basic
import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
import TauCeti.FieldTheory.Galois.FiberProduct
import TauCeti.FieldTheory.Galois.Restriction
import TauCeti.FieldTheory.Kummer.Cyclic
import TauCeti.FieldTheory.Kummer.Degree
import TauCeti.NumberTheory.Chebotarev.Density.Chebotarev
import TauCeti.NumberTheory.Chebotarev.FrobeniusPrimeSet
import TauCeti.NumberTheory.Cyclotomic.Adjoin
import TauCeti.NumberTheory.Cyclotomic.Irreducible
import TauCeti.NumberTheory.NumberField.Cyclotomic.Finrank
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Norm

/-!
# Kummer-Theoretic Multiset Divisibility over Number Fields

This module proves that if two multisets `A, B` of algebraic integers in a number field `K`
have `‖σ α‖ = √q` (`q ≥ 2`) at every embedding `K →+* ℂ`, and for every `n ≥ 1` the products
`∏ α ∈ A, (1 - α^n)` and `∏ β ∈ B, (1 - β^n)` equal integers `hE, hF > 0` with
`v_ℓ(hE) ≤ v_ℓ(hF)` for all primes `ℓ > D`, then `A ≤ B`.

All results depend only on standard Lean axioms.

## References

* Xubin Hu, Liming Ma, *The automorphism groups of a maximal function field with the second
  largest genus and its algebraic geometry codes*, arXiv:2511.21292 (2025) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open scoped NumberField IntermediateField
universe u

namespace PaperLib.NumberTheory

open IntermediateField
open NumberField (RingOfIntegers InfinitePlace isUnit_iff_norm prod_norm_embedding_eq_abs_norm)

/-! ### Section 1: Composita of pairwise coprime-degree Galois extensions -/

private theorem finiteDimensional_sup {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω]
    (L₁ L₂ : IntermediateField F Ω) [FiniteDimensional F L₁] [FiniteDimensional F L₂] :
    FiniteDimensional F ↥(L₁ ⊔ L₂) := by
  classical
  let E := adjoin F ((Finset.univ.image (fun i ↦ (Module.finBasis F L₁ i : Ω)) ∪
    Finset.univ.image (fun i ↦ (Module.finBasis F L₂ i : Ω)) : Finset Ω) : Set Ω)
  have hfin : FiniteDimensional F E := finiteDimensional_adjoin fun x hx ↦ by
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with hx | hx <;>
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    · exact (Algebra.IsIntegral.isIntegral (R := F) (Module.finBasis F L₁ i)).map L₁.val
    · exact (Algebra.IsIntegral.isIntegral (R := F) (Module.finBasis F L₂ i)).map L₂.val
  have hmem : ∀ (M : IntermediateField F Ω) [FiniteDimensional F M],
      (∀ i, (Module.finBasis F M i : Ω) ∈ E) → M ≤ E := fun M _ hsub x hx ↦ by
    let b := Module.finBasis F M
    have hs := congrArg M.val (b.sum_repr ⟨x, hx⟩); rw [map_sum] at hs
    rw [← show (∑ i, M.val (b.repr ⟨x, hx⟩ i • b i)) = x from hs]
    refine E.sum_mem fun i _ ↦ ?_
    rw [map_smul, Algebra.smul_def]; exact E.mul_mem (E.algebraMap_mem _) (hsub i)
  have hle : L₁ ⊔ L₂ ≤ E := sup_le
    (hmem L₁ fun i ↦ subset_adjoin F _ <| Finset.mem_coe.mpr <|
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    (hmem L₂ fun i ↦ subset_adjoin F _ <| Finset.mem_coe.mpr <|
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  exact Module.Finite.of_injective (IntermediateField.inclusion hle).toLinearMap
    (IntermediateField.inclusion hle).injective

private theorem finrank_mul_restrict {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω]
    {L M : IntermediateField F Ω} (h : L ≤ M)
    [FiniteDimensional F L] [FiniteDimensional F M] :
    Module.finrank F L * Module.finrank (IntermediateField.restrict h) M = Module.finrank F M := by
  have _ : FiniteDimensional F (IntermediateField.restrict h) :=
    (IntermediateField.restrictAlgEquiv h).toLinearEquiv.finiteDimensional
  rw [(IntermediateField.restrictAlgEquiv h).toLinearEquiv.finrank_eq]
  exact Module.finrank_mul_finrank F (IntermediateField.restrict h) M

private theorem inf_eq_bot_of_coprime_finrank {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω]
    (L₁ L₂ : IntermediateField F Ω) [FiniteDimensional F L₁] [FiniteDimensional F L₂]
    (hcop : Nat.Coprime (Module.finrank F L₁) (Module.finrank F L₂)) :
    L₁ ⊓ L₂ = ⊥ := by
  rw [← IntermediateField.finrank_eq_one_iff]
  exact Nat.eq_one_of_dvd_coprimes hcop
    ⟨_, (finrank_mul_restrict (inf_le_left : L₁ ⊓ L₂ ≤ L₁)).symm⟩
    ⟨_, (finrank_mul_restrict (inf_le_right : L₁ ⊓ L₂ ≤ L₂)).symm⟩

private theorem finrank_restrict_sup_right_dvd {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω]
    (L₁ L₂ : IntermediateField F Ω) [FiniteDimensional F L₁] [FiniteDimensional F L₂]
    [IsGalois F L₁] [IsGalois F L₂] :
    Module.finrank (IntermediateField.restrict (le_sup_right : L₂ ≤ L₁ ⊔ L₂)) ↥(L₁ ⊔ L₂) ∣
      Module.finrank F L₁ := by
  have : FiniteDimensional F ↥(L₁ ⊔ L₂) := finiteDimensional_sup L₁ L₂
  let L₂_in := IntermediateField.restrict (le_sup_right : L₂ ≤ L₁ ⊔ L₂)
  have : Normal F ↥(L₁ ⊔ L₂) := inferInstance
  have : Normal L₂_in ↥(L₁ ⊔ L₂) := Normal.tower_top_of_normal F L₂_in ↥(L₁ ⊔ L₂)
  have : IsGalois L₂_in ↥(L₁ ⊔ L₂) := ⟨⟩
  let : Algebra L₁ ↥(L₁ ⊔ L₂) := (IntermediateField.inclusion le_sup_left).toAlgebra
  let : Algebra L₂ ↥(L₁ ⊔ L₂) := (IntermediateField.inclusion le_sup_right).toAlgebra
  have : IsScalarTower F L₁ ↥(L₁ ⊔ L₂) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower F L₂ ↥(L₁ ⊔ L₂) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let ψ : (↥(L₁ ⊔ L₂) ≃ₐ[L₂_in] ↥(L₁ ⊔ L₂)) →* (L₁ ≃ₐ[F] L₁) :=
    (AlgEquiv.restrictNormalHom (F := F) (K₁ := ↥(L₁ ⊔ L₂)) L₁).comp
      (AlgEquiv.restrictScalarsHom F)
  have hψ_inj : Function.Injective ψ := fun σ₁ σ₂ h ↦ by
    have hF : (σ₁ * σ₂⁻¹).restrictScalars F = 1 :=
      IntermediateField.restrictNormalHomSupProd_injective L₁ L₂ <| by
        rw [map_one]
        refine Prod.ext (by change ψ (σ₁ * σ₂⁻¹) = 1; rw [map_mul, map_inv, h, mul_inv_cancel])
          (AlgEquiv.ext fun x ↦ Subtype.ext ?_)
        have hx := congrArg (fun z : ↥(L₁ ⊔ L₂) ↦ (z : Ω)) ((σ₁ * σ₂⁻¹).commutes
          ⟨⟨x.val, (le_sup_right : L₂ ≤ L₁ ⊔ L₂) x.property⟩, (mem_restrict _ _).mpr x.property⟩)
        exact (congrArg (fun z : ↥(L₁ ⊔ L₂) ↦ (z : Ω))
          (AlgEquiv.restrictNormal_commutes ((σ₁ * σ₂⁻¹).restrictScalars F) L₂ x)).trans hx
    exact mul_inv_eq_one.mp (AlgEquiv.ext fun x ↦ AlgEquiv.ext_iff.mp hF x)
  have hcard := Subgroup.card_dvd_of_injective ψ hψ_inj
  rwa [IsGalois.card_aut_eq_finrank, IsGalois.card_aut_eq_finrank] at hcard

private theorem inf_eq_bot_of_finrank_le_restrict_sup
    {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω]
    (L₁ L₂ : IntermediateField F Ω) [FiniteDimensional F L₁] [FiniteDimensional F L₂]
    [IsGalois F L₁] [IsGalois F L₂]
    (hle : Module.finrank F L₂ ≤
      Module.finrank (IntermediateField.restrict (le_sup_left : L₁ ≤ L₁ ⊔ L₂)) ↥(L₁ ⊔ L₂)) :
    L₁ ⊓ L₂ = ⊥ := by
  have : FiniteDimensional F ↥(L₁ ⊔ L₂) := finiteDimensional_sup L₁ L₂
  let L₁_in := IntermediateField.restrict (le_sup_left : L₁ ≤ L₁ ⊔ L₂)
  let I_in := IntermediateField.restrict (inf_le_right : L₁ ⊓ L₂ ≤ L₂)
  have : Normal F ↥(L₁ ⊔ L₂) := inferInstance
  have : Normal L₁_in ↥(L₁ ⊔ L₂) := Normal.tower_top_of_normal F L₁_in ↥(L₁ ⊔ L₂)
  have : IsGalois L₁_in ↥(L₁ ⊔ L₂) := ⟨⟩
  have : Normal I_in L₂ := Normal.tower_top_of_normal F I_in L₂
  have : IsGalois I_in L₂ := ⟨⟩
  let : Algebra L₁ ↥(L₁ ⊔ L₂) := (IntermediateField.inclusion le_sup_left).toAlgebra
  let : Algebra L₂ ↥(L₁ ⊔ L₂) := (IntermediateField.inclusion le_sup_right).toAlgebra
  have : IsScalarTower F L₁ ↥(L₁ ⊔ L₂) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower F L₂ ↥(L₁ ⊔ L₂) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let r : (↥(L₁ ⊔ L₂) ≃ₐ[L₁_in] ↥(L₁ ⊔ L₂)) →* (L₂ ≃ₐ[F] L₂) :=
    (AlgEquiv.restrictNormalHom (F := F) (K₁ := ↥(L₁ ⊔ L₂)) L₂).comp
      (AlgEquiv.restrictScalarsHom F)
  let φ : (↥(L₁ ⊔ L₂) ≃ₐ[L₁_in] ↥(L₁ ⊔ L₂)) →* (L₂ ≃ₐ[I_in] L₂) :=
    { toFun := fun σ ↦ AlgEquiv.ofCommutes (r σ).toRingEquiv fun y ↦ Subtype.ext <| by
        have hyM : (y.val : Ω) ∈ L₁ := ((mem_restrict _ _).mp y.property).1
        exact (congrArg (fun z : ↥(L₁ ⊔ L₂) ↦ (z : Ω)) (AlgEquiv.restrictNormal_commutes
          (σ.restrictScalars F) L₂ y.val)).trans (congrArg (fun z : ↥(L₁ ⊔ L₂) ↦ (z : Ω))
            (σ.commutes ⟨⟨y.val.val, (le_sup_left : L₁ ≤ L₁ ⊔ L₂) hyM⟩,
              (mem_restrict _ _).mpr hyM⟩))
      map_one' := AlgEquiv.ext fun x ↦ AlgEquiv.ext_iff.mp (map_one r) x
      map_mul' := fun σ₁ σ₂ ↦ AlgEquiv.ext fun x ↦ AlgEquiv.ext_iff.mp (map_mul r σ₁ σ₂) x }
  have hφ_inj : Function.Injective φ := fun σ₁ σ₂ h ↦ by
    have hF : (σ₁ * σ₂⁻¹).restrictScalars F = 1 :=
      IntermediateField.restrictNormalHomSupProd_injective L₁ L₂ <| by
        have h' : φ (σ₁ * σ₂⁻¹) = 1 := by rw [map_mul, map_inv, h, mul_inv_cancel]
        rw [map_one]
        refine Prod.ext (AlgEquiv.ext fun x ↦ Subtype.ext ?_) (AlgEquiv.ext fun x ↦ Subtype.ext <|
          congrArg (fun z : L₂ ↦ (z : Ω)) (AlgEquiv.ext_iff.mp h' x))
        have hx := congrArg (fun z : ↥(L₁ ⊔ L₂) ↦ (z : Ω)) ((σ₁ * σ₂⁻¹).commutes
          ⟨⟨x.val, (le_sup_left : L₁ ≤ L₁ ⊔ L₂) x.property⟩, (mem_restrict _ _).mpr x.property⟩)
        exact (congrArg (fun z : ↥(L₁ ⊔ L₂) ↦ (z : Ω))
          (AlgEquiv.restrictNormal_commutes ((σ₁ * σ₂⁻¹).restrictScalars F) L₁ x)).trans hx
    exact mul_inv_eq_one.mp (AlgEquiv.ext fun x ↦ AlgEquiv.ext_iff.mp hF x)
  have hcard := Subgroup.card_dvd_of_injective φ hφ_inj
  rw [IsGalois.card_aut_eq_finrank, IsGalois.card_aut_eq_finrank] at hcard
  have hle_I := hle.trans (Nat.le_of_dvd Module.finrank_pos hcard)
  rw [← IntermediateField.finrank_eq_one_iff]
  have htower := finrank_mul_restrict (inf_le_right : L₁ ⊓ L₂ ≤ L₂)
  nlinarith [show 0 < Module.finrank F ↥(L₁ ⊓ L₂) from Module.finrank_pos,
    show 0 < Module.finrank I_in L₂ from Module.finrank_pos]

private theorem restrictNormalHom_eq_of_inf_eq_bot
    {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω]
    (L₁ L₂ : IntermediateField F Ω) [Normal F L₁] [Normal F L₂]
    (hinf : L₁ ⊓ L₂ = ⊥) (σ₁ : L₁ ≃ₐ[F] L₁) (σ₂ : L₂ ≃ₐ[F] L₂) :
    (IntermediateField.inclusion (inf_le_left : L₁ ⊓ L₂ ≤ L₁)).restrictNormalHom σ₁ =
      (IntermediateField.inclusion (inf_le_right : L₁ ⊓ L₂ ≤ L₂)).restrictNormalHom σ₂ := by
  ext ⟨x, hx⟩; obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp (hinf ▸ hx)
  have hL : (⟨x, hx⟩ : ↥(L₁ ⊓ L₂)) = algebraMap F ↥(L₁ ⊓ L₂) c := Subtype.ext hc.symm
  rw [hL, AlgEquiv.commutes, AlgEquiv.commutes]

private theorem exists_sup_aut_of_inf_eq_bot {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω]
    (L₁ L₂ : IntermediateField F Ω) [FiniteDimensional F L₁] [FiniteDimensional F L₂]
    [IsGalois F L₁] [IsGalois F L₂] (hinf : L₁ ⊓ L₂ = ⊥)
    (σ₁ : L₁ ≃ₐ[F] L₁) (σ₂ : L₂ ≃ₐ[F] L₂) :
    ∃ τ : ↥(L₁ ⊔ L₂) ≃ₐ[F] ↥(L₁ ⊔ L₂),
      FiniteDimensional F ↥(L₁ ⊔ L₂) ∧ IsGalois F ↥(L₁ ⊔ L₂) ∧
      (∀ (x : Ω) (hx : x ∈ L₁),
        (τ ⟨x, (le_sup_left : L₁ ≤ L₁ ⊔ L₂) hx⟩ : Ω) = (σ₁ ⟨x, hx⟩ : Ω)) ∧
      (∀ (x : Ω) (hx : x ∈ L₂),
        (τ ⟨x, (le_sup_right : L₂ ≤ L₁ ⊔ L₂) hx⟩ : Ω) = (σ₂ ⟨x, hx⟩ : Ω)) := by
  have hfinSup : FiniteDimensional F ↥(L₁ ⊔ L₂) := finiteDimensional_sup L₁ L₂
  let : Algebra L₁ ↥(L₁ ⊔ L₂) := (IntermediateField.inclusion le_sup_left).toAlgebra
  let : Algebra L₂ ↥(L₁ ⊔ L₂) := (IntermediateField.inclusion le_sup_right).toAlgebra
  have : IsScalarTower F L₁ ↥(L₁ ⊔ L₂) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower F L₂ ↥(L₁ ⊔ L₂) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hgalSup : IsGalois F ↥(L₁ ⊔ L₂) := ⟨⟩
  obtain ⟨τ, hτ⟩ := (IntermediateField.mem_range_restrictNormalHomSupProd_iff L₁ L₂ σ₁ σ₂).mpr
    (restrictNormalHom_eq_of_inf_eq_bot L₁ L₂ hinf σ₁ σ₂)
  refine ⟨τ, hfinSup, hgalSup, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hcomm := congrArg (fun z : ↥(L₁ ⊔ L₂) ↦ (z : Ω))
      (AlgEquiv.restrictNormal_commutes τ L₁ ⟨x, hx⟩)
    rw [show τ.restrictNormal L₁ = σ₁ from congrArg Prod.fst hτ] at hcomm; exact hcomm.symm
  · have hcomm := congrArg (fun z : ↥(L₁ ⊔ L₂) ↦ (z : Ω))
      (AlgEquiv.restrictNormal_commutes τ L₂ ⟨x, hx⟩)
    rw [show τ.restrictNormal L₂ = σ₂ from congrArg Prod.snd hτ] at hcomm; exact hcomm.symm

/-- Given a finite family of Galois intermediate fields `M i / F` with pairwise coprime degrees
and automorphisms `σ i ∈ Gal(M i / F)`, there exists a compositum Galois extension `L / F`
whose degree divides `∏ i ∈ s, [M i : F]` and an automorphism `τ ∈ Gal(L / F)` extending each
`σ i`. -/
theorem exists_compositum_aut_of_pairwise_coprime_finrank
    {F Ω ι : Type*} [Field F] [Field Ω] [Algebra F Ω]
    (s : Finset ι) (M : ι → IntermediateField F Ω) (σ : ∀ i, M i ≃ₐ[F] M i)
    [∀ i, FiniteDimensional F (M i)] [∀ i, IsGalois F (M i)]
    (hcop : (s : Set ι).Pairwise fun i j ↦
      Nat.Coprime (Module.finrank F (M i)) (Module.finrank F (M j))) :
    ∃ (L : IntermediateField F Ω) (τ : L ≃ₐ[F] L),
      FiniteDimensional F L ∧ IsGalois F L ∧
      Module.finrank F L ∣ ∏ i ∈ s, Module.finrank F (M i) ∧
      ∀ i ∈ s, ∃ h : M i ≤ L,
        ∀ (x : Ω) (hx : x ∈ M i), (τ ⟨x, h hx⟩ : Ω) = (σ i ⟨x, hx⟩ : Ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨⊥, 1, inferInstance, inferInstance, by simp, fun i hi ↦ by simp at hi⟩
  | @insert i t hi ih =>
    obtain ⟨L₀, τ₀, hfin₀, hgal₀, hdvd₀, hmem₀⟩ :=
      ih (hcop.mono (Finset.coe_subset.mpr (Finset.subset_insert i t)))
    have hcop_prod : Nat.Coprime (Module.finrank F (M i)) (∏ j ∈ t, Module.finrank F (M j)) :=
      Nat.Coprime.prod_right fun j hj ↦
        hcop (Finset.mem_coe.mpr (Finset.mem_insert_self i t))
          (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hj)) (fun hji ↦ hi (hji ▸ hj))
    have hinf := inf_eq_bot_of_coprime_finrank (M i) L₀ (hcop_prod.coprime_dvd_right hdvd₀)
    obtain ⟨τ, hfinSup, hgalSup, hτ₁, hτ₂⟩ := exists_sup_aut_of_inf_eq_bot (M i) L₀ hinf (σ i) τ₀
    have hdvd_sup : Module.finrank F ↥(M i ⊔ L₀) ∣ ∏ j ∈ insert i t, Module.finrank F (M j) := by
      have hcard := Subgroup.card_dvd_of_injective
        (IntermediateField.restrictNormalHomSupProd (M i) L₀)
        (IntermediateField.restrictNormalHomSupProd_injective (M i) L₀)
      rw [IsGalois.card_aut_eq_finrank, Nat.card_prod, IsGalois.card_aut_eq_finrank,
        IsGalois.card_aut_eq_finrank] at hcard
      rw [Finset.prod_insert hi]; exact hcard.trans (Nat.mul_dvd_mul_left _ hdvd₀)
    refine ⟨M i ⊔ L₀, τ, hfinSup, hgalSup, hdvd_sup, fun j hj ↦ ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hjt
    · exact ⟨le_sup_left, hτ₁⟩
    · obtain ⟨h₀, hτ₀⟩ := hmem₀ j hjt
      exact ⟨le_trans h₀ le_sup_right, fun x hx ↦ (hτ₂ x (h₀ hx)).trans (hτ₀ x hx)⟩

/-! ### Section 2: Lifting into `SeparableClosure ℚ`, torsion roots, and valuations -/

private theorem multiset_le_of_map_injective {α β : Type*} {f : α → β}
    (hf : Function.Injective f) {A B : Multiset α} (h : A.map f ≤ B.map f) : A ≤ B := by
  classical
  rw [Multiset.le_iff_count]; intro a
  have hcount := (Multiset.le_iff_count.mp h) (f a)
  rwa [Multiset.count_map_eq_count' f A hf, Multiset.count_map_eq_count' f B hf] at hcount

private theorem hasEnoughRootsOfUnity_of_isPrimitiveRoot {K : Type*} [Field K]
    {n : ℕ} [NeZero n] {ζ : K} (hζ : IsPrimitiveRoot ζ n) : HasEnoughRootsOfUnity K n :=
  ⟨⟨ζ, hζ⟩, rootsOfUnity.isCyclic K n⟩

private theorem exists_isPrimitiveRoot_separableClosure (n : ℕ) [NeZero n] :
    ∃ ζ : SeparableClosure ℚ, IsPrimitiveRoot ζ n :=
  (IsSepClosed.isCyclotomicExtension (S := {n}) (K := SeparableClosure ℚ) fun a ha _ ↦ by
    simp only [Set.mem_singleton_iff] at ha; subst ha; infer_instance).exists_isPrimitiveRoot
    (Set.mem_singleton n) (NeZero.ne n)

private theorem four_dvd_torsionOrder_of_hasEnoughRootsOfUnity
    (K : IntermediateField ℚ (SeparableClosure ℚ)) [FiniteDimensional ℚ K]
    (hroot : HasEnoughRootsOfUnity K 4) : 4 ∣ NumberField.Units.torsionOrder K := by
  have : NumberField K := ⟨⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K 4
  let ζO : 𝓞 K := ⟨ζ, IsIntegral.of_pow (by decide : 0 < 4) (hζ.pow_eq_one ▸ isIntegral_one)⟩
  let ζO_inv : 𝓞 K := ⟨ζ⁻¹, IsIntegral.of_pow (by decide : 0 < 4)
    (by rw [inv_pow, hζ.pow_eq_one, inv_one]; exact isIntegral_one)⟩
  have hmul : ζO * ζO_inv = 1 := Subtype.ext <| mul_inv_cancel₀ (hζ.ne_zero (by decide))
  let u : (𝓞 K)ˣ := ⟨ζO, ζO_inv, hmul, mul_comm ζO ζO_inv ▸ hmul⟩
  have hu_mem : u ∈ NumberField.Units.torsion K := (CommGroup.mem_torsion u).mpr
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨4, by decide, Units.ext (Subtype.ext hζ.pow_eq_one)⟩)
  have hord : orderOf (⟨u, hu_mem⟩ : NumberField.Units.torsion K) = 4 := by
    rw [← orderOf_submonoid (⟨u, hu_mem⟩ : NumberField.Units.torsion K), ← orderOf_units]
    exact (orderOf_injective (algebraMap (𝓞 K) K).toMonoidHom RingOfIntegers.coe_injective
      ζO).symm.trans hζ.eq_orderOf.symm
  exact hord ▸ orderOf_dvd_natCard _

private theorem hasEnoughRootsOfUnity_prime_of_dvd_torsionOrder
    (K : IntermediateField ℚ (SeparableClosure ℚ)) [FiniteDimensional ℚ K]
    (hroot : HasEnoughRootsOfUnity K 4) {p : ℕ} (hp : p.Prime)
    (hdvd : p ∣ NumberField.Units.torsionOrder K) :
    HasEnoughRootsOfUnity K (if p = 2 then 4 else p) := by
  have : NumberField K := ⟨⟩
  by_cases hp2 : p = 2
  · simp [hp2, hroot]
  · simp only [hp2, ↓reduceIte]; have : Fact p.Prime := ⟨hp⟩; have : NeZero p := ⟨hp.ne_zero⟩
    obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' (G := NumberField.Units.torsion K) p hdvd
    have hord : orderOf ((u.val : 𝓞 K) : K) = p := by
      have h1 : orderOf (u.val : (𝓞 K)ˣ) = p := by rwa [← orderOf_submonoid u] at hu
      rw [← h1, ← orderOf_units]
      exact orderOf_injective (algebraMap (𝓞 K) K).toMonoidHom RingOfIntegers.coe_injective _
    exact hasEnoughRootsOfUnity_of_isPrimitiveRoot (IsPrimitiveRoot.iff_orderOf.mpr hord)

private theorem norm_sqrt_ne_zero_and_not_isUnit
    {K : Type*} [Field K] [NumberField K] {q : ℕ} (hq : 2 ≤ q) {α : 𝓞 K}
    (hnorm : ∀ σ : K →+* ℂ, ‖σ (α : K)‖ = Real.sqrt q) : α ≠ 0 ∧ ¬ IsUnit α := by
  have hq_gt1 : (1 : ℝ) < Real.sqrt q := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by exact_mod_cast (by omega : 1 < q))
  have hne0 : α ≠ 0 := fun h0 ↦ (lt_trans zero_lt_one hq_gt1).ne <| by
    have := hnorm (InfinitePlace.embedding (Classical.arbitrary (InfinitePlace K)))
    rwa [h0, RingOfIntegers.coe_eq_algebraMap, map_zero, map_zero, norm_zero] at this
  have hnorm_gt1 : (1 : ℝ) < |(Algebra.norm ℚ (α : K) : ℝ)| := by
    rw [← prod_norm_embedding_eq_abs_norm (α : K)]
    simp_rw [hnorm, Finset.prod_const, Finset.card_univ, NumberField.Embeddings.card]
    exact one_lt_pow₀ hq_gt1 Module.finrank_pos.ne'
  refine ⟨hne0, fun hu ↦ ?_⟩
  have h1 := isUnit_iff_norm.mp hu; rw [NumberField.RingOfIntegers.coe_norm] at h1
  linarith [show |(Algebra.norm ℚ (α : K) : ℝ)| = 1 by exact_mod_cast h1]

/-! ### Section 3: Cyclotomic disjointness `M_W ⊓ E_P = ⊥` and compositum -/

private theorem cyclotomic_inf_eq_bot_of_discr_lt
    (K' : IntermediateField ℚ (SeparableClosure ℚ))
    (M_W : IntermediateField K' (SeparableClosure ℚ))
    [FiniteDimensional K' M_W] [IsGalois K' M_W]
    {P : ℕ} (hP : P.Prime)
    [NumberField ↥(M_W.restrictScalars ℚ)]
    (hP_discr : (NumberField.discr ↥(M_W.restrictScalars ℚ)).natAbs < P) :
    let E_P : IntermediateField K' (SeparableClosure ℚ) :=
      adjoin K' {x : SeparableClosure ℚ | x ^ P = 1}
    M_W ⊓ E_P = ⊥ ∧ Module.finrank K' E_P ≤ P - 1 := by
  intro E_P
  have : NeZero P := ⟨hP.ne_zero⟩
  obtain ⟨ζP, hζP⟩ := exists_isPrimitiveRoot_separableClosure P
  have hcyc_EP : IsCyclotomicExtension {P} K' E_P := hζP.isCyclotomicExtension_adjoin_nth_roots
  have : FiniteDimensional K' E_P := IsCyclotomicExtension.finiteDimensional {P} K' E_P
  have : IsGalois K' E_P := IsCyclotomicExtension.isGalois {P} K' E_P
  have hrank_EP_le : Module.finrank K' E_P ≤ P - 1 := by
    rw [← Nat.totient_prime hP]; exact IsCyclotomicExtension.finrank_le_totient (n := P) K' E_P
  let M_W_Q := M_W.restrictScalars ℚ
  have hcop_discr : (NumberField.discr ↥M_W_Q).natAbs.Coprime P :=
    (hP.coprime_iff_not_dvd.mpr fun h ↦ Nat.lt_le_asymm hP_discr (Nat.le_of_dvd
      (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero M_W_Q))) h)).symm
  let F_P : IntermediateField ↥M_W_Q (SeparableClosure ℚ) := adjoin ↥M_W_Q {ζP}
  have : IsCyclotomicExtension {P} ↥M_W_Q F_P :=
    hζP.intermediateField_adjoin_isCyclotomicExtension ↥M_W_Q
  have : FiniteDimensional ↥M_W_Q F_P := IsCyclotomicExtension.finiteDimensional {P} _ F_P
  have hrank_FP : Module.finrank ↥M_W_Q F_P = P - 1 := by
    rw [← Nat.totient_prime hP]
    exact IsCyclotomicExtension.finrank_eq_totient ↥M_W_Q F_P P hcop_discr
  let M_in_sup := IntermediateField.restrict (le_sup_left : M_W ≤ M_W ⊔ E_P)
  have hmem_iff : ∀ x : SeparableClosure ℚ, x ∈ F_P ↔ x ∈ M_W ⊔ E_P := fun x ↦ ⟨fun hx ↦ by
    have hle : F_P ≤ IntermediateField.extendScalars
        (show M_W_Q ≤ (M_W ⊔ E_P).restrictScalars ℚ from fun _ hy ↦
          (le_sup_left : M_W ≤ M_W ⊔ E_P) hy) :=
      adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr
        ((le_sup_right : E_P ≤ M_W ⊔ E_P) (subset_adjoin K' _ hζP.pow_eq_one)))
    exact hle hx, fun hx ↦ by
    have hsup : M_W ⊔ E_P ≤ IntermediateField.extendScalars
        (show K' ≤ F_P.restrictScalars ℚ from fun y hy ↦
          F_P.algebraMap_mem ⟨y, M_W.algebraMap_mem ⟨y, hy⟩⟩) := by
      refine sup_le (fun _ hy ↦ F_P.algebraMap_mem ⟨_, hy⟩) ?_
      dsimp only [E_P]; rw [← hζP.adjoin_singleton_eq_adjoin_nth_roots, adjoin_le_iff,
        Set.singleton_subset_iff]; exact subset_adjoin ↥M_W_Q _ rfl
    exact hsup hx⟩
  have hrank_MW_sup : Module.finrank M_in_sup ↥(M_W ⊔ E_P) = P - 1 := by
    let e₁ : ↥M_W_Q ≃+* ↥M_in_sup :=
      { toFun := fun x ↦ ⟨⟨x.val, (le_sup_left : M_W ≤ M_W ⊔ E_P) x.property⟩,
          (mem_restrict _ _).mpr x.property⟩
        invFun := fun x ↦ ⟨x.val.val, (mem_restrict _ _).mp x.property⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl,
        map_add' := fun _ _ ↦ rfl }
    let e₂ : ↥F_P ≃+* ↥(M_W ⊔ E_P) :=
      { toFun := fun x ↦ ⟨x.val, (hmem_iff x.val).mp x.property⟩, invFun :=
        fun x ↦ ⟨x.val, (hmem_iff x.val).mpr x.property⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl,
        map_add' := fun _ _ ↦ rfl }
    rw [← hrank_FP]
    exact (Algebra.finrank_eq_of_equiv_equiv e₁ e₂ (RingHom.ext fun _ ↦ Subtype.ext rfl)).symm
  exact ⟨inf_eq_bot_of_finrank_le_restrict_sup M_W E_P (hrank_EP_le.trans_eq hrank_MW_sup.symm),
    hrank_EP_le⟩

private theorem cyclotomic_disjoint_and_aut
    (K' : IntermediateField ℚ (SeparableClosure ℚ))
    (M_W : IntermediateField K' (SeparableClosure ℚ))
    [FiniteDimensional K' M_W] [IsGalois K' M_W]
    (σ_W : M_W ≃ₐ[K'] M_W)
    {P : ℕ} (hP : P.Prime)
    [NumberField ↥(M_W.restrictScalars ℚ)]
    (hP_discr : (NumberField.discr ↥(M_W.restrictScalars ℚ)).natAbs < P) :
    let E_P : IntermediateField K' (SeparableClosure ℚ) :=
      adjoin K' {x : SeparableClosure ℚ | x ^ P = 1}
    FiniteDimensional K' E_P ∧ IsGalois K' E_P ∧
    HasEnoughRootsOfUnity E_P P ∧
    Module.finrank K' E_P ≤ P - 1 ∧
    ∃ σ_WE : ↥(M_W ⊔ E_P) ≃ₐ[K'] ↥(M_W ⊔ E_P),
      FiniteDimensional K' ↥(M_W ⊔ E_P) ∧ IsGalois K' ↥(M_W ⊔ E_P) ∧
      (∀ (x : SeparableClosure ℚ) (hx : x ∈ M_W),
        (σ_WE ⟨x, (le_sup_left : M_W ≤ M_W ⊔ E_P) hx⟩ : SeparableClosure ℚ) =
          (σ_W ⟨x, hx⟩ : SeparableClosure ℚ)) ∧
      (∀ (x : SeparableClosure ℚ) (hx : x ∈ E_P),
        (σ_WE ⟨x, (le_sup_right : E_P ≤ M_W ⊔ E_P) hx⟩ : SeparableClosure ℚ) = x) ∧
      Module.finrank (IntermediateField.restrict (le_sup_right : E_P ≤ M_W ⊔ E_P)) ↥(M_W ⊔ E_P) ∣
        Module.finrank K' M_W := by
  intro E_P; have : NeZero P := ⟨hP.ne_zero⟩
  obtain ⟨ζP, hζP⟩ := exists_isPrimitiveRoot_separableClosure P
  have : IsCyclotomicExtension {P} K' E_P := hζP.isCyclotomicExtension_adjoin_nth_roots
  have hfin_EP : FiniteDimensional K' E_P := IsCyclotomicExtension.finiteDimensional {P} K' E_P
  have hgal_EP : IsGalois K' E_P := IsCyclotomicExtension.isGalois {P} K' E_P
  obtain ⟨hinf_bot, hrank_EP_le⟩ := cyclotomic_inf_eq_bot_of_discr_lt K' M_W hP hP_discr
  obtain ⟨σ_WE, hfin_sup, hgal_sup, hσ₁, hσ₂⟩ :=
    exists_sup_aut_of_inf_eq_bot M_W E_P hinf_bot σ_W 1
  exact ⟨hfin_EP, hgal_EP, hasEnoughRootsOfUnity_of_isPrimitiveRoot
      ((IsPrimitiveRoot.map_iff_of_injective (algebraMap E_P (SeparableClosure ℚ)).injective).mp
        hζP : IsPrimitiveRoot (⟨ζP, subset_adjoin K' _ hζP.pow_eq_one⟩ : E_P) P),
    hrank_EP_le, σ_WE, hfin_sup, hgal_sup, hσ₁, hσ₂, finrank_restrict_sup_right_dvd M_W E_P⟩

/-! ### Section 4: Kummer separation of non-cyclotomic elements at prime `P` -/

private def TwoValDet {K' : Type*} [Field K'] [NumberField K'] (α₀ β : 𝓞 K') (B : ℕ) : Prop :=
  ∃ (v₁ v₂ : IsDedekindDomain.HeightOneSpectrum (𝓞 K')) (a₁ b₁ a₂ b₂ : ℕ),
    v₁.intValuation α₀ = WithZero.exp (-(a₁ : ℤ)) ∧
    v₁.intValuation β = WithZero.exp (-(b₁ : ℤ)) ∧
    v₂.intValuation α₀ = WithZero.exp (-(a₂ : ℤ)) ∧
    v₂.intValuation β = WithZero.exp (-(b₂ : ℤ)) ∧
    (a₁ : ℤ) * b₂ - (a₂ : ℤ) * b₁ ≠ 0 ∧ ((a₁ : ℤ) * b₂ - (a₂ : ℤ) * b₁).natAbs < B

private theorem TwoValDet.mono {K' : Type*} [Field K'] [NumberField K'] {α₀ β : 𝓞 K'}
    {B₁ B₂ : ℕ} (h : TwoValDet α₀ β B₁) (hle : B₁ ≤ B₂) : TwoValDet α₀ β B₂ :=
  let ⟨v₁, v₂, a₁, b₁, a₂, b₂, h1, h2, h3, h4, hne, hlt⟩ := h
  ⟨v₁, v₂, a₁, b₁, a₂, b₂, h1, h2, h3, h4, hne, hlt.trans_le hle⟩

private theorem exists_pow_mul_pow_eq_of_mem_adjoin
    (E : Type*) [Field E] [Algebra E (SeparableClosure ℚ)]
    {P : ℕ} (hP : P.Prime) [HasEnoughRootsOfUnity E P]
    {a b : E} (ha0 : a ≠ 0) (hb0 : b ≠ 0) {y₀ z : SeparableClosure ℚ}
    (hy₀ : y₀ ^ P = algebraMap E (SeparableClosure ℚ) a)
    (hz : z ^ P = algebraMap E (SeparableClosure ℚ) b) (hz_mem : z ∈ adjoin E {y₀}) :
    ∃ (x : E) (c : ℕ), x ^ P * a ^ c = b := by
  have : NeZero P := ⟨hP.ne_zero⟩
  by_cases hy₀_E : y₀ ∈ (⊥ : IntermediateField E (SeparableClosure ℚ))
  · obtain ⟨x, hx⟩ := mem_bot.mp ((adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hy₀_E)) hz_mem)
    refine ⟨x, 0, ?_⟩
    rw [pow_zero, mul_one]
    exact (algebraMap E (SeparableClosure ℚ)).injective (by rw [map_pow, hx, hz])
  · let F := adjoin E {y₀}
    have : FiniteDimensional E F := finiteDimensional_adjoin fun _ hmem ↦
      Set.mem_singleton_iff.mp hmem ▸ IsIntegral.of_pow hP.pos (hy₀ ▸ isIntegral_algebraMap)
    let yF : F := ⟨y₀, subset_adjoin E _ rfl⟩; let zF : F := ⟨z, hz_mem⟩
    have hgen : E⟮yF⟯ = ⊤ := eq_top_iff.mpr fun ⟨u, hu⟩ _ ↦ by
      obtain ⟨w, hw, hwu⟩ := (adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr
        ⟨yF, subset_adjoin E _ rfl, rfl⟩) : F ≤ (E⟮yF⟯).map F.val) hu
      exact (show w = ⟨u, hu⟩ from Subtype.ext hwu) ▸ hw
    have hyF : yF ^ P = algebraMap E F a := Subtype.ext hy₀
    have hzF : zF ^ P = algebraMap E F b := Subtype.ext hz
    have hyF0 : yF ≠ 0 := fun h0 ↦
      ha0 ((algebraMap E F).injective (by rw [← hyF, h0, zero_pow hP.ne_zero, map_zero]))
    have hzF0 : zF ≠ 0 := fun h0 ↦
      hb0 ((algebraMap E F).injective (by rw [← hzF, h0, zero_pow hP.ne_zero, map_zero]))
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot E P
    have : IsGalois E F := TauCeti.isGalois_of_pow_eq_of_adjoin_eq_top hζ hyF hgen
    obtain ⟨g, hg, hdvd, hgy⟩ := TauCeti.exists_forall_mem_zpowers_apply_eq hζ hyF hgen
    have hrankF : Module.finrank E F = P := (hP.eq_one_or_self_of_dvd _ hdvd).resolve_left fun h1 ↦
      hy₀_E ((IntermediateField.finrank_eq_one_iff.mp h1).le (subset_adjoin E _ rfl))
    rw [hrankF, Nat.div_self hP.pos, pow_one] at hgy
    obtain ⟨w, hw⟩ := g.exists_apply_eq_algebraMap_mul_of_pow_eq hzF
    have hw_pow : (w : E) ^ P = 1 := (algebraMap E F).injective <| by
      rw [map_one]; refine mul_right_cancel₀ (pow_ne_zero P hzF0) ?_
      rw [one_mul, map_pow, ← mul_pow, ← hw, ← map_pow, hzF, AlgEquiv.commutes]
    obtain ⟨c, _, hc⟩ := hζ.eq_pow_of_pow_eq_one hw_pow
    let xF : F := zF / yF ^ c
    have hgx : g xF = xF := by
      dsimp only [xF]; rw [map_div₀, map_pow, hw, hgy, mul_pow, ← map_pow, hc]
      exact mul_div_mul_left _ _ ((map_ne_zero (algebraMap E F)).mpr w.ne_zero)
    obtain ⟨x, hx⟩ := (IsGalois.mem_range_algebraMap_iff_fixed xF).mpr fun σ ↦
      (Subgroup.zpowers_le.mpr (show g ∈ MulAction.stabilizer (F ≃ₐ[E] F) xF from hgx)) (hg σ)
    refine ⟨x, c, (algebraMap E F).injective ?_⟩
    rw [map_mul, map_pow, map_pow, hx, ← hyF, ← hzF]
    dsimp only [xF]; rw [div_pow, ← pow_mul, mul_comm c P, pow_mul,
      div_mul_cancel₀ _ (pow_ne_zero c (pow_ne_zero P hyF0))]

private theorem not_mem_pow_adjoin_of_two_det
    (K' : IntermediateField ℚ (SeparableClosure ℚ)) [NumberField ↥K']
    (E_P : IntermediateField K' (SeparableClosure ℚ))
    {P : ℕ} (hP : P.Prime) [HasEnoughRootsOfUnity E_P P]
    (hEP_ndvd : ¬ P ∣ Module.finrank K' E_P)
    {α₀ β : 𝓞 K'} (hα₀ : α₀ ≠ 0) (hβ : β ≠ 0) (hdet : TwoValDet α₀ β P)
    {y₀ z : SeparableClosure ℚ}
    (hy₀ : y₀ ^ P = algebraMap (↥K') (SeparableClosure ℚ) (α₀ : K'))
    (hz : z ^ P = algebraMap (↥K') (SeparableClosure ℚ) (β : K')) :
    z ∉ adjoin E_P {y₀} := by
  intro hz_mem
  obtain ⟨v₁, v₂, a₁, b₁, a₂, b₂, hv₁α, hv₁β, hv₂α, hv₂β, hdet_ne, hP_det⟩ := hdet
  obtain ⟨x, c, hx_eq⟩ := exists_pow_mul_pow_eq_of_mem_adjoin E_P hP
    ((map_ne_zero (algebraMap (↥K') E_P)).mpr (RingOfIntegers.coe_ne_zero_iff.mpr hα₀))
    ((map_ne_zero (algebraMap (↥K') E_P)).mpr (RingOfIntegers.coe_ne_zero_iff.mpr hβ))
    (hy₀.trans (IsScalarTower.algebraMap_apply (↥K') E_P (SeparableClosure ℚ) _))
    (hz.trans (IsScalarTower.algebraMap_apply (↥K') E_P (SeparableClosure ℚ) _)) hz_mem
  let d := Module.finrank (↥K') E_P
  have : Module.Free (↥K') E_P := Module.Free.of_divisionRing (↥K') E_P
  have hnorm_eq : (Algebra.norm (↥K') x) ^ P * (α₀ : K') ^ (c * d) = (β : K') ^ d := by
    have h1 := congrArg (Algebra.norm (↥K')) hx_eq
    rwa [map_mul, map_pow, map_pow, Algebra.norm_algebraMap, Algebra.norm_algebraMap,
      ← pow_mul, mul_comm d c] at h1
  have hNx_ne : Algebra.norm (↥K') x ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow hP.ne_zero, zero_mul] at hnorm_eq
    exact pow_ne_zero d (RingOfIntegers.coe_ne_zero_iff.mpr hβ) hnorm_eq.symm
  have hdvd_fn : ∀ (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K')) (a b : ℕ),
      v.intValuation α₀ = WithZero.exp (-(a : ℤ)) → v.intValuation β = WithZero.exp (-(b : ℤ)) →
      (P : ℤ) ∣ (d : ℤ) * b - (c * d : ℤ) * a := fun v a b hvα hvβ ↦ by
    have hval := congrArg (v.valuation (↥K')) hnorm_eq
    rw [map_mul, map_pow, map_pow, map_pow,
      IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
      IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap, hvα, hvβ] at hval
    have hlog := congrArg WithZero.log hval
    rw [WithZero.log_mul (pow_ne_zero P ((Valuation.ne_zero_iff _).mpr hNx_ne))
        (pow_ne_zero _ WithZero.exp_ne_zero), WithZero.log_pow, WithZero.log_pow, WithZero.log_pow,
      WithZero.log_exp, WithZero.log_exp, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul] at hlog
    exact ⟨-WithZero.log (v.valuation (↥K') (Algebra.norm (↥K') x)),
      by push_cast at hlog ⊢; linarith⟩
  have hdvd_comb : (P : ℤ) ∣ (d : ℤ) * ((a₁ : ℤ) * b₂ - (a₂ : ℤ) * b₁) := by
    have heq : (d : ℤ) * ((a₁ : ℤ) * b₂ - (a₂ : ℤ) * b₁) =
        (a₁ : ℤ) * ((d : ℤ) * b₂ - (c * d : ℤ) * a₂) -
        (a₂ : ℤ) * ((d : ℤ) * b₁ - (c * d : ℤ) * a₁) := by ring
    exact heq ▸ dvd_sub (dvd_mul_of_dvd_right (hdvd_fn v₂ a₂ b₂ hv₂α hv₂β) _)
      (dvd_mul_of_dvd_right (hdvd_fn v₁ a₁ b₁ hv₁α hv₁β) _)
  have hdvd_det := ((Nat.prime_iff_prime_int.mp hP).dvd_or_dvd hdvd_comb).resolve_left fun h ↦
    hEP_ndvd (Int.natCast_dvd_natCast.mp h)
  exact Nat.lt_le_asymm hP_det
    (Nat.le_of_dvd (Int.natAbs_pos.mpr hdet_ne) (Int.natCast_dvd.mp hdvd_det))

private theorem kummerField_finrank_eq_pow
    (E : Type*) [Field E] [Algebra E (SeparableClosure ℚ)]
    {P : ℕ} (hP : P.Prime) [HasEnoughRootsOfUnity E P]
    (Δ : Subgroup Eˣ) [(powMonoidHom P : Eˣ →* Eˣ).range.IsFiniteRelIndex Δ] :
    ∃ e : ℕ, Module.finrank E (TauCeti.kummerField (SeparableClosure ℚ) P Δ) = P ^ e := by
  have : NeZero P := ⟨hP.ne_zero⟩
  let M_P := TauCeti.kummerField (SeparableClosure ℚ) P Δ
  have : FiniteDimensional E M_P := TauCeti.finiteDimensional_kummerField
  have : IsAbelianGalois E M_P := TauCeti.isAbelianGalois_kummerField
  let m := Module.finrank E M_P; have hm0 : m ≠ 0 := Module.finrank_pos.ne'
  have hsub : m.primeFactors ⊆ {P} := fun r hr ↦ Finset.mem_singleton.mpr <| by
    have hr_p := Nat.prime_of_mem_primeFactors hr; have : Fact r.Prime := ⟨hr_p⟩
    obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' (G := M_P ≃ₐ[E] M_P) r
      (by rw [IsGalois.card_aut_eq_finrank E M_P]; exact Nat.dvd_of_mem_primeFactors hr)
    exact ((hP.dvd_iff_eq hr_p.ne_one).mp (hg ▸ (Monoid.order_dvd_exponent g).trans
      TauCeti.exponent_algEquiv_kummerField_dvd)).symm
  rcases Finset.subset_singleton_iff.mp hsub with h_emp | h_sing
  · exact ⟨0, by
      rw [pow_zero]; change m = 1
      rw [Nat.prod_primeFactors_pow_factorization hm0, h_emp, Finset.prod_empty]⟩
  · exact ⟨m.factorization P, by
      change m = P ^ m.factorization P
      conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hm0, h_sing, Finset.prod_singleton]⟩

private theorem exists_aut_fixing_subfield_moving_elements
    {E ι : Type*} [Field E] [Algebra E (SeparableClosure ℚ)]
    (F M : IntermediateField E (SeparableClosure ℚ))
    [FiniteDimensional E M] [IsGalois E M] (hF_le : F ≤ M)
    {P e : ℕ} (hP : P.Prime) (hM_rank : Module.finrank E M = P ^ e)
    (s : Finset ι) (hs_card : s.card < P) (z : ι → SeparableClosure ℚ)
    (hz_mem : ∀ i ∈ s, z i ∈ M) (hz_nmem : ∀ i ∈ s, z i ∉ F) :
    ∃ σ : M ≃ₐ[E] M,
      (∀ (x : SeparableClosure ℚ) (hx : x ∈ F), σ ⟨x, hF_le hx⟩ = ⟨x, hF_le hx⟩) ∧
      (∀ i ∈ s, ∀ hi : z i ∈ M, σ ⟨z i, hi⟩ ≠ ⟨z i, hi⟩) := by
  classical
  by_cases hs_emp : s = ∅
  · exact ⟨1, fun _ _ ↦ rfl, fun i hi ↦ by simp [hs_emp] at hi⟩
  · have hs_ne : s.Nonempty := Finset.ne_empty_iff_nonempty.mp hs_emp
    have : FiniteDimensional E F := Module.Finite.of_injective
      (IntermediateField.inclusion hF_le).toLinearMap (IntermediateField.inclusion hF_le).injective
    let F_in := IntermediateField.restrict hF_le
    have : FiniteDimensional E F_in :=
      (IntermediateField.restrictAlgEquiv hF_le).toLinearEquiv.finiteDimensional
    have : Normal F_in M := Normal.tower_top_of_normal E F_in M
    have : Algebra.IsSeparable F_in M := Algebra.isSeparable_tower_top_of_isSeparable E F_in M
    have : IsGalois F_in M := ⟨⟩
    have : FiniteDimensional F_in M := Module.Finite.of_restrictScalars_finite E F_in M
    let G := M ≃ₐ[F_in] M; have : Fintype G := Fintype.ofFinite G
    have hcardG_dvd : Nat.card G ∣ P ^ e := by
      rw [IsGalois.card_aut_eq_finrank, ← hM_rank]
      exact ⟨Module.finrank E F, by rw [mul_comm, finrank_mul_restrict hF_le]⟩
    let H : ∀ i : s, Subgroup G := fun i ↦
      MulAction.stabilizer G (⟨z i.val, hz_mem i.val i.property⟩ : M)
    have hP_dvd_idx : ∀ i : s, P ∣ (H i).index := fun i ↦ by
      have hH_proper : H i ≠ ⊤ := fun htop ↦ by
        obtain ⟨w, hw⟩ := (IsGalois.mem_range_algebraMap_iff_fixed
          (⟨z i.val, hz_mem i.val i.property⟩ : M)).mpr fun σ ↦ (htop ▸ trivial : σ ∈ H i)
        exact hz_nmem i.val i.property ((show (w.val : SeparableClosure ℚ) = z i.val from
          congrArg Subtype.val hw) ▸ (mem_restrict hF_le _).mp w.property)
      have hmin_p := Nat.minFac_prime (mt Subgroup.index_eq_one.mp hH_proper)
      have hdvd_p : (H i).index.minFac ∣ P := hmin_p.dvd_of_dvd_pow
        ((Nat.minFac_dvd _).trans ((H i).index_dvd_card.trans hcardG_dvd))
      exact ((hP.dvd_iff_eq hmin_p.ne_one).mp hdvd_p).symm ▸ Nat.minFac_dvd _
    obtain ⟨i₀, hi₀⟩ := hs_ne
    have hP_dvd_G : P ∣ Nat.card G := (hP_dvd_idx ⟨i₀, hi₀⟩).trans (H ⟨i₀, hi₀⟩).index_dvd_card
    have hH_card_le : ∀ i : s, Nat.card (H i) ≤ Nat.card G / P := fun i ↦ by
      rw [Nat.le_div_iff_mul_le hP.pos]
      have hmul := Nat.mul_le_mul_right (Nat.card (H i))
        (Nat.le_of_dvd Subgroup.index_pos (hP_dvd_idx i))
      rwa [mul_comm (H i).index, Subgroup.card_mul_index, mul_comm] at hmul
    let bad : Finset G := s.attach.biUnion fun i ↦ Finset.univ.filter (· ∈ H i)
    have hbad_lt : bad.card < Fintype.card G := by
      rw [← Nat.card_eq_fintype_card]
      calc bad.card ≤ ∑ i ∈ s.attach, (Finset.univ.filter fun σ : G ↦ σ ∈ H i).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _i ∈ s.attach, (Nat.card G / P) := Finset.sum_le_sum fun i _ ↦ by
            rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]; exact hH_card_le i
        _ = s.card * (Nat.card G / P) := by
            rw [Finset.sum_const, Finset.card_attach, smul_eq_mul]
        _ ≤ (P - 1) * (Nat.card G / P) := Nat.mul_le_mul_right _ (Nat.le_pred_of_lt hs_card)
        _ < P * (Nat.card G / P) := Nat.mul_lt_mul_of_pos_right (Nat.sub_lt hP.pos zero_lt_one)
            (Nat.div_pos (Nat.le_of_dvd Nat.card_pos hP_dvd_G) hP.pos)
        _ = Nat.card G := Nat.mul_div_cancel' hP_dvd_G
    obtain ⟨σ₀, hσ₀⟩ : ∃ σ₀ : G, σ₀ ∉ bad := by
      by_contra h_all; push Not at h_all
      exact (Finset.card_le_card (fun σ _ ↦ h_all σ : Finset.univ ⊆ bad)).not_gt hbad_lt
    exact ⟨σ₀.restrictScalars E, fun _ hx ↦ σ₀.commutes ⟨⟨_, hF_le hx⟩,
      (mem_restrict hF_le _).mpr hx⟩,
      fun i hi _ hfeq ↦ hσ₀ <| Finset.mem_biUnion.mpr ⟨⟨i, hi⟩, Finset.mem_attach _ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfeq⟩⟩⟩

private theorem mul_aut_pow_eq_fix {E : Type*} [Field E] [Algebra E (SeparableClosure ℚ)]
    {P : ℕ} [NeZero P] [HasEnoughRootsOfUnity E P]
    (M : IntermediateField E (SeparableClosure ℚ))
    (σ : M ≃ₐ[E] M) {x y : M} (hpow : x ^ P = y ^ P) (hfix : σ y = y) : σ x = x := by
  obtain ⟨c, hc⟩ := TauCeti.exists_eq_algebraMap_mul_of_pow_eq (K := E) (n := P) (F := M) hpow
  rw [hc, map_mul, σ.commutes, hfix]

private theorem mul_aut_pow_ne_move {E : Type*} [Field E] [Algebra E (SeparableClosure ℚ)]
    {P : ℕ} [NeZero P] [HasEnoughRootsOfUnity E P]
    (M : IntermediateField E (SeparableClosure ℚ))
    (σ : M ≃ₐ[E] M) {x y : M} (hpow : x ^ P = y ^ P) (hmove : σ y ≠ y) :
    σ x ≠ x := fun hfix ↦ hmove <| by
  obtain ⟨c, hc⟩ := TauCeti.exists_eq_algebraMap_mul_of_pow_eq (K := E) (n := P) (F := M) hpow
  have hmul : algebraMap E M (c : E) * σ y = algebraMap E M (c : E) * y := by
    calc algebraMap E M (c : E) * σ y = σ (algebraMap E M (c : E) * y) := by
          rw [map_mul, σ.commutes]
      _ = x := by rw [← hc, hfix]
      _ = algebraMap E M (c : E) * y := hc
  exact mul_left_cancel₀ ((map_ne_zero (algebraMap E M)).mpr c.ne_zero) hmul

private theorem exists_kummer_extension_and_aut
    (K' : IntermediateField ℚ (SeparableClosure ℚ)) [NumberField ↥K']
    (E_P : IntermediateField K' (SeparableClosure ℚ))
    {P : ℕ} (hP : P.Prime) [HasEnoughRootsOfUnity E_P P]
    (hEP_ndvd : ¬ P ∣ Module.finrank K' E_P)
    {q : ℕ} (hq : 2 ≤ q) {α₀ : 𝓞 K'}
    (hα₀_norm : ∀ σ : K' →+* ℂ, ‖σ (α₀ : K')‖ = Real.sqrt q)
    {S₂ : Finset (𝓞 K')} (hS₂_card : S₂.card < P)
    (hS₂_norm : ∀ β ∈ S₂, ∀ σ : K' →+* ℂ, ‖σ (β : K')‖ = Real.sqrt q)
    (hS₂_det : ∀ β ∈ S₂, TwoValDet α₀ β P) :
    ∃ (M_P : IntermediateField E_P (SeparableClosure ℚ)) (σ_P : M_P ≃ₐ[E_P] M_P),
      FiniteDimensional E_P M_P ∧ IsGalois E_P M_P ∧
      (∃ e : ℕ, Module.finrank E_P M_P = P ^ e) ∧
      (∀ y : SeparableClosure ℚ,
        y ^ P = algebraMap (↥K') (SeparableClosure ℚ) (α₀ : K') →
        ∃ hy : y ∈ M_P, σ_P ⟨y, hy⟩ = ⟨y, hy⟩) ∧
      (∀ β ∈ S₂, ∀ z : SeparableClosure ℚ,
        z ^ P = algebraMap (↥K') (SeparableClosure ℚ) (β : K') →
        ∃ hz : z ∈ M_P, σ_P ⟨z, hz⟩ ≠ ⟨z, hz⟩) := by
  classical
  have : NeZero P := ⟨hP.ne_zero⟩
  have : NeZero (P : SeparableClosure ℚ) := ⟨Nat.cast_ne_zero.mpr hP.ne_zero⟩
  have hα₀_ne : α₀ ≠ 0 := (norm_sqrt_ne_zero_and_not_isUnit hq hα₀_norm).1
  have hS₂_ne : ∀ β ∈ S₂, β ≠ 0 := fun β hβ ↦
    (norm_sqrt_ne_zero_and_not_isUnit hq (hS₂_norm β hβ)).1
  let toUnit : 𝓞 K' → E_Pˣ := fun γ ↦ if h : γ ≠ 0 then Units.mk0 (algebraMap (↥K') E_P (γ : K'))
    ((map_ne_zero (algebraMap (↥K') E_P)).mpr (RingOfIntegers.coe_ne_zero_iff.mpr h)) else 1
  let S_all := insert α₀ S₂
  let Δ := Subgroup.closure ((S_all.image toUnit : Finset E_Pˣ) : Set E_Pˣ)
  have hΔ_fg : Δ.FG := (Subgroup.fg_iff Δ).mpr ⟨_, rfl, Finset.finite_toSet _⟩
  have : (Δ.map (powMonoidHom P)).IsFiniteRelIndex Δ :=
    Subgroup.isFiniteRelIndex_map_powMonoidHom_of_fg hΔ_fg hP.ne_zero
  have : (powMonoidHom P : E_Pˣ →* E_Pˣ).range.IsFiniteRelIndex Δ :=
    Subgroup.isFiniteRelIndex_of_le_left Δ
      (show Δ.map (powMonoidHom P) ≤ _ by rintro _ ⟨u, _, rfl⟩; exact ⟨u, rfl⟩)
  let M_P := TauCeti.kummerField (SeparableClosure ℚ) P Δ
  have hfin_MP : FiniteDimensional E_P M_P := TauCeti.finiteDimensional_kummerField
  have : IsAbelianGalois E_P M_P := TauCeti.isAbelianGalois_kummerField
  have hgal_MP : IsGalois E_P M_P := inferInstance
  obtain ⟨e, he⟩ := kummerField_finrank_eq_pow E_P hP Δ
  have hmem_S : ∀ {γ : 𝓞 K'}, γ ∈ S_all → ∀ {x : SeparableClosure ℚ},
      x ^ P = algebraMap (↥K') (SeparableClosure ℚ) (γ : K') → x ∈ M_P := fun {γ} hγ {x} hx ↦ by
    have hγ0 : γ ≠ 0 := (Finset.mem_insert.mp hγ).elim (fun h ↦ h ▸ hα₀_ne) (hS₂_ne γ)
    refine TauCeti.mem_kummerField_of_pow_eq (Subgroup.subset_closure
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hγ))) ?_
    have hto : (toUnit γ : E_P) = algebraMap (↥K') E_P (γ : K') := by
      dsimp only [toUnit]; split_ifs; rfl
    rwa [hto, ← IsScalarTower.algebraMap_apply (↥K') E_P (SeparableClosure ℚ)]
  let φK := algebraMap (↥K') (SeparableClosure ℚ)
  obtain ⟨y₀, hy₀⟩ := IsSepClosed.exists_pow_nat_eq (φK (α₀ : K')) P
  let F_α₀ := adjoin E_P {y₀}
  have hF_le : F_α₀ ≤ M_P := adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr
    (hmem_S (Finset.mem_insert_self α₀ S₂) hy₀))
  let z_ex (β : 𝓞 K') := IsSepClosed.exists_pow_nat_eq (φK (β : K')) P
  let z_of : 𝓞 K' → SeparableClosure ℚ := fun β ↦ Classical.choose (z_ex β)
  have hz_pow : ∀ β : 𝓞 K', (z_of β) ^ P = φK (β : K') := fun β ↦ Classical.choose_spec (z_ex β)
  have hz_mem : ∀ β ∈ S₂, z_of β ∈ M_P :=
    fun β hβ ↦ hmem_S (Finset.mem_insert_of_mem hβ) (hz_pow β)
  obtain ⟨σ_P, hσ_fix, hσ_move⟩ := exists_aut_fixing_subfield_moving_elements
    F_α₀ M_P hF_le hP he S₂ hS₂_card z_of hz_mem fun β hβ ↦
      not_mem_pow_adjoin_of_two_det K' E_P hP hEP_ndvd hα₀_ne (hS₂_ne β hβ)
        (hS₂_det β hβ) hy₀ (hz_pow β)
  exact ⟨M_P, σ_P, hfin_MP, hgal_MP, ⟨e, he⟩,
    fun y hy ↦ ⟨hmem_S (Finset.mem_insert_self α₀ S₂) hy, mul_aut_pow_eq_fix M_P σ_P
      (Subtype.ext (hy.trans hy₀.symm)) (hσ_fix y₀ (subset_adjoin E_P _ rfl))⟩,
    fun β hβ z hz ↦ ⟨hmem_S (Finset.mem_insert_of_mem hβ) hz, mul_aut_pow_ne_move M_P σ_P
      (Subtype.ext (hz.trans (hz_pow β).symm)) (hσ_move β hβ (hz_mem β hβ))⟩⟩

/-! ### Section 5: Main multiset divisibility theorem via Chebotarev density -/

private theorem finiteDimensional_restrictScalars_rat
    (K' : Type*) [Field K'] [Algebra ℚ K'] [FiniteDimensional ℚ K']
    [Algebra K' (SeparableClosure ℚ)] [IsScalarTower ℚ K' (SeparableClosure ℚ)]
    (M : IntermediateField K' (SeparableClosure ℚ)) [FiniteDimensional K' M] :
    FiniteDimensional ℚ ↥(M.restrictScalars ℚ) := by
  have : FiniteDimensional ℚ M := Module.Finite.trans K' M
  let e : M ≃ₗ[ℚ] M.restrictScalars ℚ :=
    { toFun := fun x ↦ ⟨x.val, x.property⟩, invFun := fun x ↦ ⟨x.val, x.property⟩,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  exact e.finiteDimensional

private theorem exists_normal_closure_aut_lift
    (E : Type*) [Field E] [Algebra ℚ E] [FiniteDimensional ℚ E]
    [Algebra E (SeparableClosure ℚ)] [IsScalarTower ℚ E (SeparableClosure ℚ)]
    (M : IntermediateField E (SeparableClosure ℚ)) [FiniteDimensional E M] [IsGalois E M]
    (σ : M ≃ₐ[E] M) :
    ∃ (L : IntermediateField ℚ (SeparableClosure ℚ)) (ρ : L ≃ₐ[ℚ] L),
      FiniteDimensional ℚ L ∧ IsGalois ℚ L ∧
      (∀ x : E, ∃ hxL : algebraMap E (SeparableClosure ℚ) x ∈ L,
        (ρ ⟨algebraMap E (SeparableClosure ℚ) x, hxL⟩ : SeparableClosure ℚ) =
          algebraMap E (SeparableClosure ℚ) x) ∧
      (∀ (x : SeparableClosure ℚ) (hx : x ∈ M),
        ∃ hxL : x ∈ L, (ρ ⟨x, hxL⟩ : SeparableClosure ℚ) = (σ ⟨x, hx⟩ : SeparableClosure ℚ)) := by
  let M_Q := M.restrictScalars ℚ
  have : FiniteDimensional ℚ M_Q := finiteDimensional_restrictScalars_rat E M
  let L := IntermediateField.normalClosure ℚ M_Q (SeparableClosure ℚ)
  have hfin_L : FiniteDimensional ℚ L := inferInstance
  have : Normal ℚ L := inferInstance; have hgal_L : IsGalois ℚ L := ⟨⟩
  have hML : M_Q ≤ L := IntermediateField.le_normalClosure M_Q
  have hEL : ∀ x : E, algebraMap E (SeparableClosure ℚ) x ∈ L := fun x ↦ hML (M.algebraMap_mem x)
  let : Algebra E L := RingHom.toAlgebra
    { toFun := fun x ↦ ⟨algebraMap E (SeparableClosure ℚ) x, hEL x⟩,
      map_one' := Subtype.ext (map_one _), map_mul' := fun x y ↦ Subtype.ext (map_mul _ x y),
      map_zero' := Subtype.ext (map_zero _), map_add' := fun x y ↦ Subtype.ext (map_add _ x y) }
  have : IsScalarTower ℚ E L := IsScalarTower.of_algebraMap_eq fun q ↦ Subtype.ext <|
    IsScalarTower.algebraMap_apply ℚ E (SeparableClosure ℚ) q
  have : Normal E L := Normal.tower_top_of_normal ℚ E L
  let incl : M →ₐ[E] L :=
    { toFun := fun x ↦ ⟨x.val, hML x.property⟩, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
  obtain ⟨ρ_E, hρ_E⟩ := AlgHom.restrictNormalHom_surjective incl σ
  refine ⟨L, ρ_E.restrictScalars ℚ, hfin_L, hgal_L,
    fun x ↦ ⟨hEL x, congrArg (fun z : L ↦ (z : SeparableClosure ℚ)) (ρ_E.commutes x)⟩,
    fun x hx ↦ ⟨hML hx, ?_⟩⟩
  have hcomm := congrArg (fun z : L ↦ (z : SeparableClosure ℚ))
    (AlgHom.restrictNormalHom_commutes incl ρ_E ⟨x, hx⟩)
  rw [hρ_E] at hcomm; exact hcomm.symm

private theorem finset_gcd_div_eq_one
    (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (a : ℕ → ℕ)
    {P : ℕ} (hP : P.Prime) (hP_nmem : P ∉ s) :
    let m := (∏ p ∈ s, p ^ a p) * P
    0 < m ∧ (insert (m / P) (s.image fun p ↦ m / p ^ a p)).gcd id = 1 := by
  intro m
  have hprod_pos : 0 < ∏ p ∈ s, p ^ a p := Finset.prod_pos fun p hp ↦ pow_pos (hs p hp).pos _
  refine ⟨Nat.mul_pos hprod_pos hP.pos, ?_⟩
  let g := (insert (m / P) (s.image fun p ↦ m / p ^ a p)).gcd id
  have hmP_eq : m / P = ∏ p ∈ s, p ^ a p := Nat.mul_div_cancel _ hP.pos
  have hg_dvd_mP : g ∣ m / P := Finset.gcd_dvd (Finset.mem_insert_self _ _)
  by_contra hg_ne1
  have hr_p := Nat.minFac_prime hg_ne1; have hr_dvd_g := Nat.minFac_dvd g
  obtain ⟨p, hp, hr_dvd_pow⟩ := hr_p.prime.exists_mem_finset_dvd
    (hmP_eq ▸ hr_dvd_g.trans hg_dvd_mP)
  have hr_eq_p : g.minFac = p :=
    (((hs p hp).dvd_iff_eq hr_p.ne_one).mp (hr_p.dvd_of_dvd_pow hr_dvd_pow)).symm
  subst hr_eq_p
  have hr_dvd_div : g.minFac ∣ m / g.minFac ^ a g.minFac :=
    hr_dvd_g.trans (Finset.gcd_dvd (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hp)))
  have hdiv_eq : m / g.minFac ^ a g.minFac = (∏ q ∈ s.erase g.minFac, q ^ a q) * P := by
    have hm_split : m = g.minFac ^ a g.minFac * ((∏ q ∈ s.erase g.minFac, q ^ a q) * P) := by
      dsimp only [m]; rw [← Finset.mul_prod_erase s (fun q ↦ q ^ a q) hp, mul_assoc]
    rw [hm_split]; exact Nat.mul_div_cancel_left _ (pow_pos hr_p.pos _)
  rcases hr_p.dvd_mul.mp (hdiv_eq ▸ hr_dvd_div) with h_prod | h_P
  · obtain ⟨q, hq, hq_dvd⟩ := hr_p.prime.exists_mem_finset_dvd h_prod
    have hq_mem := Finset.mem_erase.mp hq
    exact hq_mem.1 (((hs q hq_mem.2).dvd_iff_eq hr_p.ne_one).mp (hr_p.dvd_of_dvd_pow hq_dvd))
  · exact hP_nmem (((hP.dvd_iff_eq hr_p.ne_one).mp h_P) ▸ hp)

private theorem intValuation_natCast_eq_exp_neg_factorization
    {L : Type*} [Field L] [NumberField L]
    (w : IsDedekindDomain.HeightOneSpectrum (𝓞 L))
    {ℓ : ℕ} (hℓ : ℓ.Prime) [w.asIdeal.LiesOver (Ideal.span {(ℓ : ℤ)})]
    (hram : w.asIdeal.ramificationIdx ℤ = 1) {k : ℕ} (hk : 0 < k) :
    w.intValuation (k : 𝓞 L) = WithZero.exp (-(k.factorization ℓ : ℤ)) := by
  let c := ordCompl[ℓ] k
  have hc_not_mem : (c : 𝓞 L) ∉ w.asIdeal := fun hmem ↦ by
    have hz : ((c : ℕ) : ℤ) ∈ w.asIdeal.under ℤ := by simpa [Ideal.mem_comap] using hmem
    rw [← w.asIdeal.over_def (Ideal.span {(ℓ : ℤ)}), Ideal.mem_span_singleton] at hz
    exact Nat.not_dvd_ordCompl hℓ hk.ne' (Int.natCast_dvd.mp hz)
  have hvℓ : w.intValuation (ℓ : 𝓞 L) = WithZero.exp (-1) := by
    rw [IsDedekindDomain.HeightOneSpectrum.intValuation_natCast_eq_exp_neg_ramificationIdx w,
      hram]; rfl
  conv_lhs => rw [(Nat.ordProj_mul_ordCompl_eq_self k ℓ).symm, Nat.cast_mul, Nat.cast_pow]
  rw [map_mul, map_pow, hvℓ, w.intValuation_eq_one_iff.mpr hc_not_mem, mul_one,
    ← WithZero.exp_nsmul, smul_neg, nsmul_eq_mul, mul_one]

private theorem intValuation_prod_one_sub_pow_eq
    {K' L : Type*} [Field K'] [Field L] [IsDedekindDomain (𝓞 L)] [DecidableEq (𝓞 K')]
    (fL : 𝓞 K' →+* 𝓞 L) (w : IsDedekindDomain.HeightOneSpectrum (𝓞 L))
    (A' : Multiset (𝓞 K')) (n : ℕ) {α₀ : 𝓞 K'}
    (hother : ∀ α ∈ A', α ≠ α₀ → 1 - (fL α) ^ n ∉ w.asIdeal) :
    w.intValuation (fL (A'.map fun α ↦ 1 - α ^ n).prod) =
      (w.intValuation (1 - (fL α₀) ^ n)) ^ (A'.count α₀) := by
  have hmap : fL (A'.map fun α ↦ 1 - α ^ n).prod = (A'.map fun α ↦ 1 - (fL α) ^ n).prod := by
    rw [map_multiset_prod, Multiset.map_map]
    exact congrArg _ (Multiset.map_congr rfl fun _ _ ↦ by simp)
  rw [hmap]
  conv_lhs => rw [← Multiset.filter_add_not (· = α₀) A', Multiset.map_add, Multiset.prod_add]
  have hpart2 :
      w.intValuation ((A'.filter fun x ↦ ¬ x = α₀).map fun α ↦ 1 - (fL α) ^ n).prod = 1 := by
    rw [map_multiset_prod, Multiset.map_map]
    refine Multiset.prod_eq_one fun y hy ↦ ?_
    obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.mp hy
    exact w.intValuation_eq_one_iff.mpr
      (hother α (Multiset.mem_filter.mp hα).1 (Multiset.mem_filter.mp hα).2)
  rw [map_mul, hpart2, mul_one, Multiset.filter_eq', Multiset.map_replicate,
    Multiset.prod_replicate, map_pow]

private theorem exists_fin_order_unit_of_pow_eq_one
    {K' : Type*} [Field K'] [NumberField K']
    {α₀ γ : 𝓞 K'} (hne : γ ≠ α₀) (hα₀ : α₀ ≠ 0)
    {m : ℕ} (hm : 1 ≤ m) (hpow : ((γ : K') / (α₀ : K')) ^ m = 1) :
    ∃ u : NumberField.Units.torsion K',
      (u : (𝓞 K')ˣ) ≠ 1 ∧ ((u.val : 𝓞 K') : K') = (γ : K') / (α₀ : K') := by
  let x : K' := (γ : K') / (α₀ : K')
  have hx0 : x ≠ 0 := fun h0 ↦ by simp [x, h0, zero_pow (by omega : m ≠ 0)] at hpow
  let xO : 𝓞 K' := ⟨x, IsIntegral.of_pow (by omega : 0 < m) (hpow ▸ isIntegral_one)⟩
  let xO_inv : 𝓞 K' := ⟨x⁻¹, IsIntegral.of_pow (by omega : 0 < m)
    (by rw [inv_pow, hpow, inv_one]; exact isIntegral_one)⟩
  have hmul : xO * xO_inv = 1 := Subtype.ext (mul_inv_cancel₀ hx0)
  let u : (𝓞 K')ˣ := ⟨xO, xO_inv, hmul, mul_comm xO xO_inv ▸ hmul⟩
  have hu_mem : u ∈ NumberField.Units.torsion K' := (CommGroup.mem_torsion u).mpr
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨m, by omega, Units.ext (Subtype.ext hpow)⟩)
  refine ⟨⟨u, hu_mem⟩, fun hu1 ↦ hne ?_, rfl⟩
  exact RingOfIntegers.coe_injective <|
    (div_eq_one_iff_eq (RingOfIntegers.coe_ne_zero_iff.mpr hα₀)).mp
      (congrArg (fun v : (𝓞 K')ˣ ↦ ((v : 𝓞 K') : K')) hu1)

private theorem prim_root_dvd_pred_of_arithFrob
    {L : Type*} [Field L] [NumberField L]
    (w : IsDedekindDomain.HeightOneSpectrum (𝓞 L))
    {ℓ : ℕ} (hℓ : ℓ.Prime) (ρ : L ≃ₐ[ℚ] L) (hFrob : IsArithFrobAt ℤ ρ w.asIdeal)
    (hcard : Nat.card (ℤ ⧸ w.asIdeal.under ℤ) = ℓ)
    {k : ℕ} (hk0 : 0 < k) (hk_not : (k : 𝓞 L) ∉ w.asIdeal)
    {zL : L} (hzL_pow : zL ^ k = 1) (hzL_prim : IsPrimitiveRoot zL k) (hρz : ρ zL = zL) :
    k ∣ ℓ - 1 := by
  let ζO : 𝓞 L := ⟨zL, IsIntegral.of_pow hk0 (hzL_pow ▸ isIntegral_one)⟩
  have hfrob := hFrob.apply_of_pow_eq_one (RingOfIntegers.coe_injective hzL_pow : ζO ^ k = 1) hk_not
  rw [hcard, MulSemiringAction.toAlgHom_apply,
    show ρ • ζO = ζO from RingOfIntegers.coe_injective hρz] at hfrob
  have hζO_prim : IsPrimitiveRoot ζO k :=
    (IsPrimitiveRoot.map_iff_of_injective (RingOfIntegers.coe_injective (K := L))).mp hzL_prim
  rw [hζO_prim.eq_orderOf]
  exact orderOf_dvd_iff_pow_eq_one.mpr <| mul_right_cancel₀ (hζO_prim.ne_zero hk0.ne')
    (by rw [one_mul, ← pow_succ, Nat.sub_add_cancel hℓ.pos, ← hfrob])

private theorem not_dvd_pred_of_arithFrob_ne
    {L : Type*} [Field L] [NumberField L]
    (w : IsDedekindDomain.HeightOneSpectrum (𝓞 L))
    {ℓ : ℕ} (hℓ : ℓ.Prime) (ρ : L ≃ₐ[ℚ] L) (hFrob : IsArithFrobAt ℤ ρ w.asIdeal)
    (hcard : Nat.card (ℤ ⧸ w.asIdeal.under ℤ) = ℓ)
    {k : ℕ} (hk0 : 0 < k) (hk_not : (k : 𝓞 L) ∉ w.asIdeal)
    {zL : L} (hzL_pow : zL ^ k = 1) (hρz : ρ zL ≠ zL) : ¬ k ∣ ℓ - 1 := fun ⟨t, ht⟩ ↦ by
  let ζO : 𝓞 L := ⟨zL, IsIntegral.of_pow hk0 (hzL_pow ▸ isIntegral_one)⟩
  have hζO_pow : ζO ^ k = 1 := RingOfIntegers.coe_injective hzL_pow
  have hfrob := hFrob.apply_of_pow_eq_one hζO_pow hk_not
  rw [hcard, MulSemiringAction.toAlgHom_apply] at hfrob
  have hζO_ℓ : ζO ^ ℓ = ζO := by
    rw [← Nat.sub_add_cancel hℓ.pos, pow_succ, ht, pow_mul, hζO_pow, one_pow, one_mul]
  exact hρz (congrArg (fun u : 𝓞 L ↦ (u : L)) (hζO_ℓ ▸ hfrob))

private theorem one_sub_pow_notMem_of_p_root
    {L : Type*} [Field L] [NumberField L]
    (w : IsDedekindDomain.HeightOneSpectrum (𝓞 L))
    {ℓ P : ℕ} (hℓ : ℓ.Prime) (hP : P.Prime) (hP_lt : P < ℓ)
    (ρ : L ≃ₐ[ℚ] L) (hFrob : IsArithFrobAt ℤ ρ w.asIdeal)
    (hcard : Nat.card (ℤ ⧸ w.asIdeal.under ℤ) = ℓ)
    (hnat_notMem : ∀ k : ℕ, 0 < k → k < ℓ → (k : 𝓞 L) ∉ w.asIdeal)
    {gO : 𝓞 L} (hg_not : gO ∉ w.asIdeal)
    {zL : L} (hz_pow : zL ^ P = (gO : L)) (hρz : ρ zL ≠ zL)
    (hρg : ρ (gO : L) = (gO : L)) {n q : ℕ} (hq_eq : P * (n * q) = ℓ - 1) :
    1 - gO ^ n ∉ w.asIdeal := by
  let zO : 𝓞 L := ⟨zL, IsIntegral.of_pow hP.pos (hz_pow ▸ gO.property)⟩
  have hzO_pow : zO ^ P = gO := RingOfIntegers.coe_injective hz_pow
  have hzO_not : zO ∉ w.asIdeal := fun hm ↦ hg_not (hzO_pow ▸ w.asIdeal.pow_mem_of_mem hm P hP.pos)
  have hz0 : zL ≠ 0 := fun h0 ↦
    hzO_not ((show zO = 0 from RingOfIntegers.coe_injective h0) ▸ w.asIdeal.zero_mem)
  let ηL : L := (ρ zL) / zL
  have hη_pow : ηL ^ P = 1 := by
    dsimp only [ηL]; rw [div_pow, ← map_pow, hz_pow, hρg, ← hz_pow, div_self (pow_ne_zero P hz0)]
  let ηO : 𝓞 L := ⟨ηL, IsIntegral.of_pow hP.pos (hη_pow ▸ isIntegral_one)⟩
  have hηO_ne1 : ηO ≠ 1 := fun h1 ↦
    hρz ((div_eq_one_iff_eq hz0).mp (congrArg (fun u : 𝓞 L ↦ (u : L)) h1))
  have hsum0 : ∑ i ∈ Finset.range P, ηO ^ i = 0 := by
    have hmul : (ηO - 1) * ∑ i ∈ Finset.range P, ηO ^ i = ηO ^ P - 1 := mul_geom_sum ηO P
    rw [show ηO ^ P = 1 from RingOfIntegers.coe_injective hη_pow, sub_self] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hηO_ne1)
  have hη_not_sub : ηO - 1 ∉ w.asIdeal := fun hmem ↦ by
    have hmk1 : Ideal.Quotient.mk w.asIdeal ηO = 1 := sub_eq_zero.mp <| by
      rw [← map_one (Ideal.Quotient.mk w.asIdeal), ← map_sub]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    have hmk_sum : Ideal.Quotient.mk w.asIdeal (∑ i ∈ Finset.range P, ηO ^ i) =
        (P : 𝓞 L ⧸ w.asIdeal) := by rw [map_sum]; simp [hmk1]
    rw [hsum0, map_zero, ← map_natCast (Ideal.Quotient.mk w.asIdeal)] at hmk_sum
    exact hnat_notMem P hP.pos hP_lt (Ideal.Quotient.eq_zero_iff_mem.mp hmk_sum.symm)
  have hρzO : ρ • zO = ηO * zO := RingOfIntegers.coe_injective <| by
    change ρ zL = ηL * zL; dsimp only [ηL]; rw [div_mul_cancel₀ _ hz0]
  let zbar := Ideal.Quotient.mk w.asIdeal zO; let ηbar := Ideal.Quotient.mk w.asIdeal ηO
  have hzbar_pred : zbar ^ (ℓ - 1) = ηbar :=
    mul_right_cancel₀ (mt Ideal.Quotient.eq_zero_iff_mem.mp hzO_not) <| by
      have : IsDomain (𝓞 L ⧸ w.asIdeal) := Ideal.Quotient.isDomain w.asIdeal
      rw [← pow_succ, Nat.sub_add_cancel hℓ.pos]
      dsimp only [zbar, ηbar]; rw [← hcard, ← hFrob.mk_apply zO, MulSemiringAction.toAlgHom_apply,
        hρzO, map_mul]
  intro hmem
  have hmk_gn : Ideal.Quotient.mk w.asIdeal (gO ^ n) = 1 := Eq.symm <| sub_eq_zero.mp <| by
    rw [← map_one (Ideal.Quotient.mk w.asIdeal), ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  have hpow_eq : (Ideal.Quotient.mk w.asIdeal (gO ^ n)) ^ q = zbar ^ (ℓ - 1) := by
    dsimp only [zbar]; rw [← hzO_pow, ← pow_mul, ← map_pow, ← pow_mul, mul_assoc, hq_eq, map_pow]
  rw [hmk_gn, one_pow, hzbar_pred] at hpow_eq
  exact hη_not_sub <| by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one]; exact sub_eq_zero.mpr hpow_eq.symm

private theorem exists_det_bound_finset
    (K' : IntermediateField ℚ (SeparableClosure ℚ)) [NumberField ↥K']
    {q : ℕ} (hq : 2 ≤ q) {α₀ : 𝓞 K'}
    (hα₀_norm : ∀ σ : K' →+* ℂ, ‖σ (α₀ : K')‖ = Real.sqrt q)
    (S₂ : Finset (𝓞 K'))
    (hS₂_norm : ∀ β ∈ S₂, ∀ σ : K' →+* ℂ, ‖σ (β : K')‖ = Real.sqrt q)
    (hS₂_not_root : ∀ β ∈ S₂, ∀ m : ℕ, 1 ≤ m → ((β : K') / (α₀ : K')) ^ m ≠ 1) :
    ∃ B_det : ℕ, ∀ β ∈ S₂, TwoValDet α₀ β B_det := by
  classical
  induction S₂ using Finset.induction_on with
  | empty => exact ⟨0, fun _ h ↦ by simp at h⟩
  | @insert β U _ ih =>
    obtain ⟨B_U, hB_U⟩ := ih (fun γ hγ ↦ hS₂_norm γ (Finset.mem_insert_of_mem hγ))
      (fun γ hγ ↦ hS₂_not_root γ (Finset.mem_insert_of_mem hγ))
    obtain ⟨v₁, v₂, a₁, b₁, a₂, b₂, h1, h2, h3, h4, hne⟩ :=
      exists_two_heightOneSpectrum_det_ne_zero hq hα₀_norm
        (hS₂_norm β (Finset.mem_insert_self β U)) (hS₂_not_root β (Finset.mem_insert_self β U))
    refine ⟨max B_U (((a₁ : ℤ) * b₂ - (a₂ : ℤ) * b₁).natAbs + 1), fun γ hγ ↦ ?_⟩
    rcases Finset.mem_insert.mp hγ with rfl | hγU
    · exact ⟨v₁, v₂, a₁, b₁, a₂, b₂, h1, h2, h3, h4, hne,
        Nat.lt_succ_of_le (le_refl _) |>.trans_le (le_max_right _ _)⟩
    · exact (hB_U γ hγU).mono (le_max_left _ _)

private theorem extendScalars_finiteDimensional_isGalois_finrank
    {K' Ω : Type*} [Field K'] [Field Ω] [Algebra K' Ω]
    (L M : IntermediateField K' Ω) (h : L ≤ M)
    [FiniteDimensional K' L] [FiniteDimensional K' M] [IsGalois K' M] :
    FiniteDimensional L (IntermediateField.extendScalars h) ∧
    IsGalois L (IntermediateField.extendScalars h) ∧
    Module.finrank L (IntermediateField.extendScalars h) =
      Module.finrank (IntermediateField.restrict h) M := by
  let E := IntermediateField.extendScalars h
  let eWE : M ≃ₐ[K'] E :=
    { toFun := fun x ↦ ⟨x.val, x.property⟩, invFun := fun x ↦ ⟨x.val, x.property⟩,
      map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have : FiniteDimensional K' E := eWE.toLinearEquiv.finiteDimensional
  have : IsGalois K' E := IsGalois.of_algEquiv eWE
  have : Normal L E := Normal.tower_top_of_normal K' L E
  have : Algebra.IsSeparable L E := Algebra.isSeparable_tower_top_of_isSeparable K' L E
  refine ⟨Module.Finite.of_restrictScalars_finite K' L E, ⟨⟩, ?_⟩
  have : Module.Free K' L := Module.Free.of_divisionRing K' L
  have : Module.Free L E := Module.Free.of_divisionRing L E
  apply Nat.eq_of_mul_eq_mul_left (Module.finrank_pos (R := K') (M := L))
  rw [Module.finrank_mul_finrank K' L E, ← eWE.toLinearEquiv.finrank_eq, ← finrank_mul_restrict h]

private theorem extendScalars_sup_aut
    (K' : IntermediateField ℚ (SeparableClosure ℚ))
    (M_W E_P : IntermediateField K' (SeparableClosure ℚ))
    [FiniteDimensional K' M_W] [IsGalois K' M_W] [FiniteDimensional K' E_P] [IsGalois K' E_P]
    (σ_WE : ↥(M_W ⊔ E_P) ≃ₐ[K'] ↥(M_W ⊔ E_P))
    (hσ_WE_EP : ∀ (x : SeparableClosure ℚ) (hx : x ∈ E_P),
      (σ_WE ⟨x, (le_sup_right : E_P ≤ M_W ⊔ E_P) hx⟩ : SeparableClosure ℚ) = x)
    (hrank_WE_dvd : Module.finrank (IntermediateField.restrict (le_sup_right : E_P ≤ M_W ⊔ E_P))
      ↥(M_W ⊔ E_P) ∣ Module.finrank K' M_W)
    (M_P : IntermediateField E_P (SeparableClosure ℚ))
    [FiniteDimensional E_P M_P] [IsGalois E_P M_P] (σ_P : M_P ≃ₐ[E_P] M_P)
    (hcop : Nat.Coprime (Module.finrank K' M_W) (Module.finrank E_P M_P)) :
    let M_WE_EP := IntermediateField.extendScalars (le_sup_right : E_P ≤ M_W ⊔ E_P)
    ∃ σ_total : ↥(M_WE_EP ⊔ M_P) ≃ₐ[E_P] ↥(M_WE_EP ⊔ M_P),
      FiniteDimensional E_P ↥(M_WE_EP ⊔ M_P) ∧ IsGalois E_P ↥(M_WE_EP ⊔ M_P) ∧
      (∀ (x : SeparableClosure ℚ) (hx : x ∈ M_W), (σ_total ⟨x, (le_sup_left : M_WE_EP ≤
        M_WE_EP ⊔ M_P) ((le_sup_left : M_W ≤ M_W ⊔ E_P) hx)⟩ : SeparableClosure ℚ) =
          (σ_WE ⟨x, (le_sup_left : M_W ≤ M_W ⊔ E_P) hx⟩ : SeparableClosure ℚ)) ∧
      (∀ (x : SeparableClosure ℚ) (hx : x ∈ M_P), (σ_total ⟨x, (le_sup_right : M_P ≤
        M_WE_EP ⊔ M_P) hx⟩ : SeparableClosure ℚ) = (σ_P ⟨x, hx⟩ : SeparableClosure ℚ)) := by
  intro M_WE_EP
  have : FiniteDimensional K' ↥(M_W ⊔ E_P) := finiteDimensional_sup M_W E_P
  have : IsGalois K' ↥(M_W ⊔ E_P) := ⟨⟩
  obtain ⟨hfin_WE_EP, hgal_WE_EP, hrank_eq⟩ := extendScalars_finiteDimensional_isGalois_finrank
    E_P (M_W ⊔ E_P) (le_sup_right : E_P ≤ M_W ⊔ E_P)
  let σ_WE_EP : M_WE_EP ≃ₐ[E_P] M_WE_EP :=
    AlgEquiv.ofCommutes σ_WE.toRingEquiv fun y ↦ Subtype.ext (hσ_WE_EP y.val y.property)
  have hinf := inf_eq_bot_of_coprime_finrank M_WE_EP M_P
    (hcop.coprime_dvd_left (hrank_eq ▸ hrank_WE_dvd))
  obtain ⟨σ_total, hfin_total, hgal_total, htot_WE, htot_P⟩ :=
    exists_sup_aut_of_inf_eq_bot M_WE_EP M_P hinf σ_WE_EP σ_P
  exact ⟨σ_total, hfin_total, hgal_total, fun x hx ↦ htot_WE x _, htot_P⟩

private theorem exists_normal_closure_lift_of_cyclotomic_sup
    (K' : IntermediateField ℚ (SeparableClosure ℚ)) [FiniteDimensional ℚ K']
    (M_W E_P : IntermediateField K' (SeparableClosure ℚ))
    [FiniteDimensional K' M_W] [IsGalois K' M_W] [FiniteDimensional K' E_P] [IsGalois K' E_P]
    (σ_WE : ↥(M_W ⊔ E_P) ≃ₐ[K'] ↥(M_W ⊔ E_P))
    (hσ_WE_EP : ∀ (x : SeparableClosure ℚ) (hx : x ∈ E_P),
      (σ_WE ⟨x, (le_sup_right : E_P ≤ M_W ⊔ E_P) hx⟩ : SeparableClosure ℚ) = x)
    (hrank_WE_dvd : Module.finrank (IntermediateField.restrict (le_sup_right : E_P ≤ M_W ⊔ E_P))
      ↥(M_W ⊔ E_P) ∣ Module.finrank K' M_W)
    (M_P : IntermediateField E_P (SeparableClosure ℚ))
    [FiniteDimensional E_P M_P] [IsGalois E_P M_P] (σ_P : M_P ≃ₐ[E_P] M_P)
    (hcop : Nat.Coprime (Module.finrank K' M_W) (Module.finrank E_P M_P)) :
    ∃ (L : IntermediateField ℚ (SeparableClosure ℚ)) (ρ : L ≃ₐ[ℚ] L),
      FiniteDimensional ℚ L ∧ IsGalois ℚ L ∧
      (∀ x : SeparableClosure ℚ, x ∈ E_P → ∃ hxL : x ∈ L,
        (ρ ⟨x, hxL⟩ : SeparableClosure ℚ) = x) ∧
      (∀ (x : SeparableClosure ℚ) (hx : x ∈ M_W), ∃ hxL : x ∈ L,
        (ρ ⟨x, hxL⟩ : SeparableClosure ℚ) =
          (σ_WE ⟨x, (le_sup_left : M_W ≤ M_W ⊔ E_P) hx⟩ : SeparableClosure ℚ)) ∧
      (∀ {x : SeparableClosure ℚ} (hx : x ∈ M_P), ∃ hxL : x ∈ L,
        (ρ ⟨x, hxL⟩ : SeparableClosure ℚ) = (σ_P ⟨x, hx⟩ : SeparableClosure ℚ)) := by
  let M_WE_EP := IntermediateField.extendScalars (le_sup_right : E_P ≤ M_W ⊔ E_P)
  obtain ⟨σ_total, _, _, htot_WE, htot_P⟩ :=
    extendScalars_sup_aut K' M_W E_P σ_WE hσ_WE_EP hrank_WE_dvd M_P σ_P hcop
  have : IsScalarTower ℚ K' E_P := IsScalarTower.of_algebraMap_eq fun q ↦ Subtype.ext <| by
    rw [eq_ratCast, eq_ratCast, map_ratCast]
  have : IsScalarTower ℚ E_P (SeparableClosure ℚ) := IsScalarTower.of_algebraMap_eq fun q ↦ by
    rw [eq_ratCast, eq_ratCast, map_ratCast]
  have : FiniteDimensional ℚ E_P := Module.Finite.trans K' E_P
  obtain ⟨L, ρ, hfin_L, hgal_L, hρ_fix_E, hρ_Mtot⟩ :=
    exists_normal_closure_aut_lift E_P (M_WE_EP ⊔ M_P) σ_total
  refine ⟨L, ρ, hfin_L, hgal_L, fun x hx ↦ hρ_fix_E ⟨x, hx⟩, fun x hx ↦ ?_, fun hx ↦ ?_⟩
  · obtain ⟨hxL, hρx⟩ := hρ_Mtot x
      ((le_sup_left : M_WE_EP ≤ M_WE_EP ⊔ M_P) ((le_sup_left : M_W ≤ M_W ⊔ E_P) hx))
    exact ⟨hxL, hρx.trans (htot_WE x hx)⟩
  · obtain ⟨hxL, hρx⟩ := hρ_Mtot _ ((le_sup_right : M_P ≤ M_WE_EP ⊔ M_P) hx)
    exact ⟨hxL, hρx.trans (htot_P _ hx)⟩

private def IsKummerPowerAt (K' : IntermediateField ℚ (SeparableClosure ℚ))
    (α₀ : 𝓞 K') (p a : ℕ) (M : IntermediateField K' (SeparableClosure ℚ))
    (σ : M ≃ₐ[K'] M) : Prop :=
  (∃ e : ℕ, Module.finrank K' M = p ^ e) ∧
  (∀ (ζ : SeparableClosure ℚ) (hζ : ζ ∈ M), ζ ^ (p ^ a) = 1 → σ ⟨ζ, hζ⟩ = ⟨ζ, hζ⟩) ∧
  (∀ ζ : SeparableClosure ℚ, ζ ^ (p ^ a) = 1 → ζ ∈ M) ∧
  (∀ (x : SeparableClosure ℚ) (hx : x ∈ M),
    x ^ (p ^ a) = algebraMap (↥K') (SeparableClosure ℚ) (α₀ : K') → σ ⟨x, hx⟩ = ⟨x, hx⟩) ∧
  (∀ x : SeparableClosure ℚ,
    x ^ (p ^ a) = algebraMap (↥K') (SeparableClosure ℚ) (α₀ : K') → x ∈ M) ∧
  (∀ ζ : SeparableClosure ℚ, IsPrimitiveRoot ζ (p ^ (a + 1)) →
    ∃ hζ : ζ ∈ M, σ ⟨ζ, hζ⟩ ≠ ⟨ζ, hζ⟩)

private theorem exists_compositum_kummer_power_of_torsion
    (K' : IntermediateField ℚ (SeparableClosure ℚ)) [FiniteDimensional ℚ K']
    (hroot₄ : HasEnoughRootsOfUnity K' 4) {α₀ : 𝓞 K'} (hα₀_ne : α₀ ≠ 0) (hα₀_nunit : ¬ IsUnit α₀) :
    let W := NumberField.Units.torsionOrder ↥K'
    ∃ (a_p : ℕ → ℕ) (M_p : ℕ → IntermediateField K' (SeparableClosure ℚ))
      (σ_p : ∀ p, M_p p ≃ₐ[K'] M_p p)
      (M_W : IntermediateField K' (SeparableClosure ℚ)) (σ_W : M_W ≃ₐ[K'] M_W),
      FiniteDimensional K' M_W ∧ IsGalois K' M_W ∧
      Module.finrank K' M_W ∣ ∏ p ∈ W.primeFactors, Module.finrank K' (M_p p) ∧
      (∀ p ∈ W.primeFactors, IsKummerPowerAt K' α₀ p (a_p p) (M_p p) (σ_p p) ∧
        (∃ h : M_p p ≤ M_W, ∀ (x : SeparableClosure ℚ) (hx : x ∈ M_p p),
          (σ_W ⟨x, h hx⟩ : SeparableClosure ℚ) = (σ_p p ⟨x, hx⟩ : SeparableClosure ℚ))) := by
  classical
  intro W
  let Pack (p : ℕ) :=
    { d : Σ' (a : ℕ) (M : IntermediateField ↥K' (SeparableClosure ℚ)), M ≃ₐ[↥K'] M //
      FiniteDimensional ↥K' d.2.1 ∧ IsGalois ↥K' d.2.1 ∧
      (p ∈ W.primeFactors → IsKummerPowerAt K' α₀ p d.1 d.2.1 d.2.2) }
  have hex_pack : ∀ p : ℕ, Nonempty (Pack p) := fun p ↦ by
    by_cases hpW : p ∈ W.primeFactors
    · have hp := Nat.prime_of_mem_primeFactors hpW
      obtain ⟨a, M, σ, _, hfin, hgal, he, hfixζ, hmemζ, hfixx, hmemx, hmove⟩ :=
        exists_pow_cyclotomic_not_mem_kummerField K' hp
          (hasEnoughRootsOfUnity_prime_of_dvd_torsionOrder K' hroot₄ hp
            (Nat.dvd_of_mem_primeFactors hpW)) hα₀_ne hα₀_nunit
      exact ⟨⟨⟨a, M, σ⟩, hfin, hgal, fun _ ↦ ⟨he, hfixζ, hmemζ, hfixx, hmemx, hmove⟩⟩⟩
    · exact ⟨⟨⟨0, ⊥, 1⟩, inferInstance, inferInstance, fun h ↦ absurd h hpW⟩⟩
  let pk := fun p ↦ Classical.choice (hex_pack p)
  let a_p (p : ℕ) : ℕ := (pk p).val.1; let M_p (p : ℕ) := (pk p).val.2.1
  let σ_p : ∀ p, M_p p ≃ₐ[↥K'] M_p p := fun p ↦ (pk p).val.2.2
  have : ∀ p, FiniteDimensional ↥K' (M_p p) := fun p ↦ (pk p).property.1
  have : ∀ p, IsGalois ↥K' (M_p p) := fun p ↦ (pk p).property.2.1
  have hcop_MW : (W.primeFactors : Set ℕ).Pairwise fun p₁ p₂ ↦
      Nat.Coprime (Module.finrank ↥K' (M_p p₁)) (Module.finrank ↥K' (M_p p₂)) := by
    intro p₁ hp₁ p₂ hp₂ hne
    obtain ⟨⟨e₁, he₁⟩, _⟩ := (pk p₁).property.2.2 (Finset.mem_coe.mp hp₁)
    obtain ⟨⟨e₂, he₂⟩, _⟩ := (pk p₂).property.2.2 (Finset.mem_coe.mp hp₂)
    rw [he₁, he₂]
    exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp₁)
      (Nat.prime_of_mem_primeFactors hp₂)).mpr hne).pow e₁ e₂
  obtain ⟨M_W, σ_W, hfin_MW, hgal_MW, hdvd_MW, hmem_MW⟩ :=
    exists_compositum_aut_of_pairwise_coprime_finrank W.primeFactors M_p σ_p hcop_MW
  exact ⟨a_p, M_p, σ_p, M_W, σ_W, hfin_MW, hgal_MW, hdvd_MW,
    fun p hpW ↦ ⟨(pk p).property.2.2 hpW, hmem_MW p hpW⟩⟩

private theorem count_le_of_prod_factorization_le
    {K' L : Type*} [Field K'] [Field L] [NumberField L] [DecidableEq (𝓞 K')]
    (fL : 𝓞 K' →+* 𝓞 L) (w : IsDedekindDomain.HeightOneSpectrum (𝓞 L))
    {ℓ D : ℕ} (hℓ : ℓ.Prime) (hD_lt : D < ℓ)
    [w.asIdeal.LiesOver (Ideal.span {(ℓ : ℤ)})] (hram : w.asIdeal.ramificationIdx ℤ = 1)
    (A' B' : Multiset (𝓞 K')) {α₀ : 𝓞 K'} (n : ℕ)
    (h1_sub_ne : 1 - (fL α₀) ^ n ≠ 0) (hα₀_sub_mem : 1 - (fL α₀) ^ n ∈ w.asIdeal)
    (hother_A : ∀ α ∈ A', α ≠ α₀ → 1 - (fL α) ^ n ∉ w.asIdeal)
    (hother_B : ∀ β ∈ B', β ≠ α₀ → 1 - (fL β) ^ n ∉ w.asIdeal)
    {hE hF : ℕ} (hhE_pos : 0 < hE) (hhF_pos : 0 < hF)
    (hprodE : fL (A'.map fun α ↦ 1 - α ^ n).prod = (hE : 𝓞 L))
    (hprodF : fL (B'.map fun β ↦ 1 - β ^ n).prod = (hF : 𝓞 L))
    (hfac : ∀ p : ℕ, p.Prime → D < p → hE.factorization p ≤ hF.factorization p) :
    A'.count α₀ ≤ B'.count α₀ := by
  let t := (Associates.mk w.asIdeal).count (Associates.mk (Ideal.span {1 - (fL α₀) ^ n})).factors
  have ht_val : w.intValuation (1 - (fL α₀) ^ n) = WithZero.exp (-(t : ℤ)) :=
    w.intValuation_if_neg h1_sub_ne
  have ht_pos : 1 ≤ t := by
    have hlt : WithZero.exp (-(t : ℤ)) < WithZero.exp 0 :=
      ht_val ▸ (w.intValuation_lt_one_iff_mem _).mpr hα₀_sub_mem
    rw [WithZero.exp_lt_exp] at hlt; omega
  have hfac_eq : ∀ (M : Multiset (𝓞 K')) (hM : ∀ γ ∈ M, γ ≠ α₀ → 1 - (fL γ) ^ n ∉ w.asIdeal)
      {k : ℕ} (hk : 0 < k) (hprod : fL (M.map fun γ ↦ 1 - γ ^ n).prod = (k : 𝓞 L)),
      k.factorization ℓ = M.count α₀ * t := fun M hM k hk hprod ↦ by
    have hval := intValuation_prod_one_sub_pow_eq fL w M n hM
    rw [hprod, intValuation_natCast_eq_exp_neg_factorization w hℓ hram hk, ht_val,
      ← WithZero.exp_nsmul] at hval
    have hinj := WithZero.exp_injective hval; simp only [smul_neg, nsmul_eq_mul] at hinj; omega
  have hle_fac := hfac ℓ hℓ hD_lt
  rw [hfac_eq A' hother_A hhE_pos hprodE, hfac_eq B' hother_B hhF_pos hprodF] at hle_fac; nlinarith

/-- If two multisets `A, B : Multiset (𝓞 K)` of algebraic integers in a number field `K` satisfy
`|σ(α)| = √q` (`q ≥ 2`) at every complex embedding `σ : K →+* ℂ`, and for every `n ≥ 1` the
products `∏ α ∈ A, (1 - α^n)` and `∏ β ∈ B, (1 - β^n)` equal positive natural numbers `hE, hF`
with `hE.factorization ℓ ≤ hF.factorization ℓ` for every prime `ℓ > D`, then `A ≤ B`. -/
theorem le_of_forall_prod_one_sub_pow_factorization_le
    {K : Type u} [Field K] [NumberField K] {q D : ℕ} (hq : 2 ≤ q)
    {A B : Multiset (𝓞 K)}
    (hA_norm : ∀ α ∈ A, ∀ σ : K →+* ℂ, ‖σ (α : K)‖ = Real.sqrt q)
    (hB_norm : ∀ β ∈ B, ∀ σ : K →+* ℂ, ‖σ (β : K)‖ = Real.sqrt q)
    (h_dvd : ∀ n : ℕ, 1 ≤ n → ∃ hE hF : ℕ, 0 < hE ∧ 0 < hF ∧
      (A.map fun α ↦ 1 - α ^ n).prod = (hE : 𝓞 K) ∧
      (B.map fun β ↦ 1 - β ^ n).prod = (hF : 𝓞 K) ∧
      ∀ ℓ : ℕ, ℓ.Prime → D < ℓ → hE.factorization ℓ ≤ hF.factorization ℓ) :
    A ≤ B := by
  classical
  let ι₀ : K →ₐ[ℚ] SeparableClosure ℚ := IsSepClosed.lift
  let C₄ : IntermediateField ℚ (SeparableClosure ℚ) := adjoin ℚ {x : SeparableClosure ℚ | x ^ 4 = 1}
  have : NeZero (4 : ℕ) := ⟨by decide⟩
  obtain ⟨ζ₄, hζ₄⟩ := exists_isPrimitiveRoot_separableClosure 4
  have hcyc₄ : IsCyclotomicExtension {4} ℚ C₄ := hζ₄.isCyclotomicExtension_adjoin_nth_roots
  have : FiniteDimensional ℚ C₄ := IsCyclotomicExtension.finiteDimensional {4} ℚ C₄
  have : FiniteDimensional ℚ ι₀.fieldRange :=
    (AlgEquiv.ofInjectiveField ι₀).toLinearEquiv.finiteDimensional
  let K' : IntermediateField ℚ (SeparableClosure ℚ) := ι₀.fieldRange ⊔ C₄
  have hfin_K' : FiniteDimensional ℚ K' := finiteDimensional_sup ι₀.fieldRange C₄
  have : NumberField ↥K' := ⟨⟩
  have hroot₄ : HasEnoughRootsOfUnity K' 4 := hasEnoughRootsOfUnity_of_isPrimitiveRoot
    ((IsPrimitiveRoot.map_iff_of_injective (algebraMap K' (SeparableClosure ℚ)).injective).mp hζ₄ :
      IsPrimitiveRoot (⟨ζ₄, (le_sup_right : C₄ ≤ K') (subset_adjoin ℚ _ hζ₄.pow_eq_one)⟩ : K') 4)
  let ι : K →+* ↥K' :=
    (IntermediateField.inclusion (le_sup_left : ι₀.fieldRange ≤ K')).toRingHom.comp
      ι₀.rangeRestrict.toRingHom
  let fO : 𝓞 K →+* 𝓞 ↥K' := NumberField.RingOfIntegers.mapRingHom ι
  have hfO_inj : Function.Injective fO := fun _ _ hxy ↦
    RingOfIntegers.coe_injective <| RingHom.injective ι <| by
      have h1 := congrArg (fun z : 𝓞 ↥K' ↦ (z : ↥K')) hxy
      rwa [NumberField.RingOfIntegers.mapRingHom_apply,
        NumberField.RingOfIntegers.mapRingHom_apply] at h1
  let A' := A.map fO; let B' := B.map fO
  suffices hle' : A' ≤ B' from multiset_le_of_map_injective hfO_inj hle'
  have hnorm_K' : ∀ (M : Multiset (𝓞 K)),
      (∀ γ ∈ M, ∀ σ : K →+* ℂ, ‖σ (γ : K)‖ = Real.sqrt q) →
      ∀ γ ∈ M.map fO, ∀ σ : ↥K' →+* ℂ, ‖σ (γ : ↥K')‖ = Real.sqrt q := fun M hM γ hγ σ ↦ by
    obtain ⟨γ₀, hγ₀, rfl⟩ := Multiset.mem_map.mp hγ
    rw [NumberField.RingOfIntegers.mapRingHom_apply]; exact hM γ₀ hγ₀ (σ.comp ι)
  have hA'_norm := hnorm_K' A hA_norm; have hB'_norm := hnorm_K' B hB_norm
  have h_dvd' : ∀ n : ℕ, 1 ≤ n → ∃ hE hF : ℕ, 0 < hE ∧ 0 < hF ∧
      (A'.map fun α ↦ 1 - α ^ n).prod = (hE : 𝓞 ↥K') ∧
      (B'.map fun β ↦ 1 - β ^ n).prod = (hF : 𝓞 ↥K') ∧
      ∀ ℓ : ℕ, ℓ.Prime → D < ℓ → hE.factorization ℓ ≤ hF.factorization ℓ := fun n hn ↦ by
    obtain ⟨hE, hF, hhE, hhF, hpE, hpF, hfac⟩ := h_dvd n hn
    have hmap : ∀ M : Multiset (𝓞 K),
        ((M.map fO).map fun x ↦ 1 - x ^ n).prod = fO (M.map fun x ↦ 1 - x ^ n).prod := fun M ↦ by
      rw [Multiset.map_map, map_multiset_prod, Multiset.map_map]
      exact congrArg Multiset.prod (Multiset.map_congr rfl fun _ _ ↦ by simp)
    exact ⟨hE, hF, hhE, hhF, by rw [hmap A, hpE, map_natCast], by rw [hmap B, hpF, map_natCast],
      hfac⟩
  by_contra hnot_le; rw [Multiset.le_iff_count] at hnot_le; push Not at hnot_le
  obtain ⟨α₀, hcount⟩ := hnot_le
  have hα₀_memA' : α₀ ∈ A' := Multiset.count_pos.mp (by omega)
  have hα₀_norm : ∀ σ : ↥K' →+* ℂ, ‖σ (α₀ : ↥K')‖ = Real.sqrt q := hA'_norm α₀ hα₀_memA'
  obtain ⟨hα₀_ne, hα₀_nunit⟩ := norm_sqrt_ne_zero_and_not_isUnit hq hα₀_norm
  let S : Finset (𝓞 ↥K') := (A' + B').toFinset
  have hS_norm : ∀ γ ∈ S, ∀ σ : ↥K' →+* ℂ, ‖σ (γ : ↥K')‖ = Real.sqrt q := fun γ hγ σ ↦
    (Multiset.mem_add.mp (Multiset.mem_toFinset.mp hγ)).elim (hA'_norm γ · σ) (hB'_norm γ · σ)
  let S₁ : Finset (𝓞 ↥K') :=
    (S.erase α₀).filter fun γ ↦ ∃ m : ℕ, 1 ≤ m ∧ ((γ : ↥K') / (α₀ : ↥K')) ^ m = 1
  let S₂ : Finset (𝓞 ↥K') := S.erase α₀ \ S₁
  have hS₂_sub : S₂ ⊆ S := Finset.sdiff_subset.trans (Finset.erase_subset _ _)
  let W := NumberField.Units.torsionOrder ↥K'; have hW_pos : 0 < W := Nat.card_pos
  obtain ⟨a_p, M_p, σ_p, M_W, σ_W, hfin_MW, hgal_MW, hdvd_MW, hprop_MW⟩ :=
    exists_compositum_kummer_power_of_torsion K' hroot₄ hα₀_ne hα₀_nunit
  obtain ⟨detBound, hdet_le⟩ := exists_det_bound_finset K' hq hα₀_norm S₂
    (fun β hβ ↦ hS_norm β (hS₂_sub hβ)) fun β hβ m hm hpow ↦
      (Finset.mem_sdiff.mp hβ).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hβ).1, m, hm, hpow⟩)
  have : FiniteDimensional ℚ ↥(M_W.restrictScalars ℚ) :=
    finiteDimensional_restrictScalars_rat K' M_W
  have : NumberField ↥(M_W.restrictScalars ℚ) := ⟨⟩
  let P_bound := max (max 2 W) (max S₂.card
    (max (NumberField.discr ↥(M_W.restrictScalars ℚ)).natAbs detBound))
  obtain ⟨P, hP_ge, hP⟩ := Nat.exists_infinite_primes (P_bound + 1)
  have ⟨hP_W, hP_S₂, hP_discr, hP_det⟩ : W < P ∧ S₂.card < P ∧
      (NumberField.discr ↥(M_W.restrictScalars ℚ)).natAbs < P ∧ detBound < P :=
    ⟨by omega, by omega, by omega, by omega⟩
  obtain ⟨_, _, _, hrank_EP_le, σ_WE, _, _, hσ_WE_MW, hσ_WE_EP, hrank_WE_dvd⟩ :=
    cyclotomic_disjoint_and_aut K' M_W σ_W hP hP_discr
  let E_P : IntermediateField ↥K' (SeparableClosure ℚ) :=
    adjoin ↥K' {x : SeparableClosure ℚ | x ^ P = 1}
  have hEP_ndvd : ¬ P ∣ Module.finrank ↥K' E_P := fun hdvd ↦ Nat.lt_le_asymm (by omega : P - 1 < P)
    ((Nat.le_of_dvd Module.finrank_pos hdvd).trans hrank_EP_le)
  obtain ⟨M_P, σ_P, hfin_MP, hgal_MP, ⟨eP, heP⟩, hσ_P_α₀, hσ_P_S₂⟩ :=
    exists_kummer_extension_and_aut K' E_P hP hEP_ndvd hq hα₀_norm hP_S₂
      (fun β hβ ↦ hS_norm β (hS₂_sub hβ)) fun β hβ ↦ (hdet_le β hβ).mono hP_det.le
  have hcop_total : Nat.Coprime (Module.finrank ↥K' M_W) (Module.finrank E_P M_P) := by
    rw [heP]; refine Nat.Coprime.pow_right eP (hP.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_).symm
    obtain ⟨p, hpW, hPp⟩ := hP.prime.exists_mem_finset_dvd (hdvd.trans hdvd_MW)
    obtain ⟨⟨ep, hep⟩, _⟩ := (hprop_MW p hpW).1; rw [hep] at hPp
    have := ((Nat.prime_of_mem_primeFactors hpW).dvd_iff_eq hP.ne_one).mp (hP.dvd_of_dvd_pow hPp)
    have := Nat.le_of_mem_primeFactors hpW; omega
  obtain ⟨L, ρ, hfin_L, hgal_L, hρ_fix_E, hρ_MW, hρ_MP⟩ :=
    exists_normal_closure_lift_of_cyclotomic_sup K' M_W E_P σ_WE hσ_WE_EP hrank_WE_dvd M_P σ_P
      hcop_total
  have : NumberField L := ⟨⟩
  let prod_pa := ∏ p ∈ W.primeFactors, p ^ (a_p p + 1)
  let m := (∏ p ∈ W.primeFactors, p ^ a_p p) * P
  have hm_gcd := finset_gcd_div_eq_one W.primeFactors (fun _ h ↦ Nat.prime_of_mem_primeFactors h)
    a_p hP fun hmem ↦ Nat.lt_le_asymm hP_W (Nat.le_of_mem_primeFactors hmem)
  have : Fintype (NumberField.Units.torsion ↥K') := Fintype.ofFinite _
  let torsBound := Finset.univ.sup fun u : NumberField.Units.torsion ↥K' ↦
    if (u : (𝓞 ↥K')ˣ) ≠ 1 then (Algebra.norm ℤ (1 - (u.val : 𝓞 ↥K'))).natAbs else 0
  let sBound := S.sup fun γ ↦ (Algebra.norm ℤ γ).natAbs
  let B := max (max (max D W) (max P m)) (max prod_pa (max torsBound sBound))
  obtain ⟨𝔭, h𝔭_frob, h𝔭_gt⟩ :=
    ((NumberField.Chebotarev.infinite_frobeniusPrimeSet ℚ L (ConjClasses.mk ρ)).sdiff
      (Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le B)).nonempty
  have hB_lt : B < Ideal.absNorm 𝔭.asIdeal := by by_contra hle; exact h𝔭_gt (not_lt.mp hle)
  let ℓ := Ideal.absNorm 𝔭.asIdeal
  have hℓ_prime : ℓ.Prime := by
    rw [show ℓ = Rat.HeightOneSpectrum.natGenerator 𝔭 from Rat.HeightOneSpectrum.absNorm_asIdeal 𝔭]
    exact Rat.HeightOneSpectrum.prime_natGenerator 𝔭
  have ⟨hD_lt, _, hP_lt, _, hprod_pa_lt, htors_lt, hsB_lt⟩ :
      D < ℓ ∧ W < ℓ ∧ P < ℓ ∧ m < ℓ ∧ prod_pa < ℓ ∧ torsBound < ℓ ∧ sBound < ℓ :=
    ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  obtain ⟨Q, hQ_frob⟩ :=
    NumberField.Chebotarev.exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk h𝔭_frob
  have : Q.val.IsPrime := Q.property.1
  let w : IsDedekindDomain.HeightOneSpectrum (𝓞 L) := ⟨Q.val, inferInstance, fun h0 ↦ 𝔭.ne_bot <|
    by have := Q.val.over_def 𝔭.asIdeal; rwa [h0, Ideal.under_bot] at this⟩
  have : w.asIdeal.LiesOver 𝔭.asIdeal := Q.property.2
  have : w.asIdeal.LiesOver (Ideal.span {(ℓ : ℤ)}) :=
    Rat.HeightOneSpectrum.liesOver_span_absNorm 𝔭 Q.val
  have : Algebra.IsUnramifiedAt (𝓞 ℚ) w.asIdeal :=
    NumberField.Chebotarev.isUnramifiedAt_of_mem_frobeniusPrimeSet h𝔭_frob w.asIdeal
  have hram : w.asIdeal.ramificationIdx ℤ = 1 :=
    (Ideal.ramificationIdx_ringOfIntegers_rat_eq_int w.asIdeal).symm ▸
      Ideal.ramificationIdx_eq_one_of_isUnramifiedAt
  have hQ_frobZ : IsArithFrobAt ℤ ρ w.asIdeal :=
    (Ideal.isArithFrobAt_ringOfIntegers_rat_iff ρ w.asIdeal).mp hQ_frob
  have hcard_Z : Nat.card (ℤ ⧸ w.asIdeal.under ℤ) = ℓ := by
    rw [← w.asIdeal.over_def (Ideal.span {(ℓ : ℤ)}), ← Ideal.absNorm_eq_natCard,
      Ideal.absNorm_span_singleton, show (ℓ : ℤ) = algebraMap ℤ ℤ ℓ from rfl,
      Algebra.norm_algebraMap, Module.finrank_self, pow_one, Int.natAbs_natCast]
  have hnat_notMem : ∀ k : ℕ, 0 < k → k < ℓ → (k : 𝓞 L) ∉ w.asIdeal := fun k hk0 hkℓ hmem ↦ by
    have hz : (k : ℤ) ∈ w.asIdeal.under ℤ := by simpa [Ideal.mem_comap] using hmem
    rw [← w.asIdeal.over_def (Ideal.span {(ℓ : ℤ)}), Ideal.mem_span_singleton] at hz
    exact Nat.lt_le_asymm hkℓ (Nat.le_of_dvd hk0 (Int.natCast_dvd.mp hz))
  let ι_KL : ↥K' →+* L :=
    { toFun := fun x ↦ ⟨x.val, (hρ_fix_E x.val (E_P.algebraMap_mem x)).1⟩,
      map_one' := Subtype.ext rfl, map_mul' := fun _ _ ↦ Subtype.ext rfl,
      map_zero' := Subtype.ext rfl, map_add' := fun _ _ ↦ Subtype.ext rfl }
  let fL := NumberField.RingOfIntegers.mapRingHom ι_KL
  have hρ_fL : ∀ x : 𝓞 ↥K', ρ • fL x = fL x := fun x ↦
    RingOfIntegers.coe_injective (Subtype.ext (hρ_fix_E (x : ↥K') (E_P.algebraMap_mem x)).2)
  have hnorm_notMem : ∀ x : 𝓞 ↥K', x ≠ 0 → (Algebra.norm ℤ x).natAbs < ℓ → fL x ∉ w.asIdeal :=
    fun x hx0 hx_lt hmem ↦ by
      have : Module.Free ℤ (𝓞 ↥K') := inferInstance
      obtain ⟨c, hc⟩ := map_dvd fL (NumberField.RingOfIntegers.dvd_natAbs_norm x)
      exact hnat_notMem _ (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr
        (Algebra.norm_ne_zero_iff.mpr hx0))) hx_lt
        (map_natCast fL _ ▸ hc ▸ w.asIdeal.mul_mem_right c hmem)
  have hρ_Mp : ∀ {p : ℕ} (x : SeparableClosure ℚ) (hx : x ∈ M_p p), p ∈ W.primeFactors →
      ∃ hxL : x ∈ L, (ρ ⟨x, hxL⟩ : SeparableClosure ℚ) = (σ_p p ⟨x, hx⟩ : SeparableClosure ℚ) :=
    fun x hx hpW ↦ by
      obtain ⟨hMW, hσW⟩ := (hprop_MW _ hpW).2; obtain ⟨hxL, hρx⟩ := hρ_MW x (hMW hx)
      exact ⟨hxL, hρx.trans ((hσ_WE_MW x (hMW hx)).trans (hσW x hx))⟩
  have hprod_pos : 0 < prod_pa :=
    Finset.prod_pos fun q hq ↦ pow_pos (Nat.prime_of_mem_primeFactors hq).pos _
  have hp_dvd_pred : ∀ p ∈ W.primeFactors, p ^ a_p p ∣ ℓ - 1 := fun p hpW ↦ by
    have hp := Nat.prime_of_mem_primeFactors hpW
    obtain ⟨_, hfixζ, hmemζ, _, _, _⟩ := (hprop_MW p hpW).1
    have : NeZero (p ^ a_p p) := ⟨pow_ne_zero _ hp.ne_zero⟩
    obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_separableClosure (p ^ a_p p)
    have hζ_Mp := hmemζ ζ hζ.pow_eq_one; obtain ⟨hζL, hρζ⟩ := hρ_Mp ζ hζ_Mp hpW
    have hk_le : p ^ a_p p ≤ prod_pa := (Nat.pow_le_pow_right hp.pos (Nat.le_succ _)).trans
      (Nat.le_of_dvd hprod_pos (Finset.dvd_prod_of_mem _ hpW))
    exact prim_root_dvd_pred_of_arithFrob w hℓ_prime ρ hQ_frobZ hcard_Z (pow_pos hp.pos _)
      (hnat_notMem _ (pow_pos hp.pos _) (hk_le.trans_lt hprod_pa_lt)) (Subtype.ext hζ.pow_eq_one)
      ((IsPrimitiveRoot.map_iff_of_injective L.val.injective).mp
        (show IsPrimitiveRoot (L.val.toRingHom ⟨ζ, hζL⟩) _ from hζ))
      (Subtype.ext (hρζ.trans (congrArg Subtype.val (hfixζ ζ hζ_Mp hζ.pow_eq_one))))
  have hp_ndvd_pred : ∀ p ∈ W.primeFactors, ¬ p ^ (a_p p + 1) ∣ ℓ - 1 := fun p hpW ↦ by
    have hp := Nat.prime_of_mem_primeFactors hpW
    obtain ⟨_, _, _, _, _, hmove⟩ := (hprop_MW p hpW).1
    have : NeZero (p ^ (a_p p + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
    obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_separableClosure (p ^ (a_p p + 1))
    obtain ⟨hζ_Mp, hσ_ne⟩ := hmove ζ hζ; obtain ⟨hζL, hρζ⟩ := hρ_Mp ζ hζ_Mp hpW
    have hk_le : p ^ (a_p p + 1) ≤ prod_pa := Nat.le_of_dvd hprod_pos (Finset.dvd_prod_of_mem _ hpW)
    exact not_dvd_pred_of_arithFrob_ne w hℓ_prime ρ hQ_frobZ hcard_Z (pow_pos hp.pos _)
      (hnat_notMem _ (pow_pos hp.pos _) (hk_le.trans_lt hprod_pa_lt)) (Subtype.ext hζ.pow_eq_one)
      fun heq ↦ hσ_ne <| Subtype.ext <| hρζ.symm.trans (congrArg Subtype.val heq)
  have hP_dvd_pred : P ∣ ℓ - 1 := by
    have : NeZero P := ⟨hP.ne_zero⟩; obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_separableClosure P
    obtain ⟨hζL, hρζ⟩ := hρ_fix_E ζ (subset_adjoin ↥K' _ hζ.pow_eq_one)
    exact prim_root_dvd_pred_of_arithFrob w hℓ_prime ρ hQ_frobZ hcard_Z hP.pos
      (hnat_notMem P hP.pos hP_lt) (Subtype.ext hζ.pow_eq_one)
      ((IsPrimitiveRoot.map_iff_of_injective L.val.injective).mp
        (show IsPrimitiveRoot (L.val.toRingHom ⟨ζ, hζL⟩) P from hζ)) (Subtype.ext hρζ)
  have hm_dvd_pred : m ∣ ℓ - 1 := by
    suffices h : ∀ s ⊆ W.primeFactors, (∏ p ∈ s, p ^ a_p p) ∣ ℓ - 1 from
      (Nat.Coprime.prod_left fun p hpW ↦ ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors
        hpW) hP).mpr (by have := Nat.le_of_mem_primeFactors hpW; omega)).pow_left
        _).mul_dvd_of_dvd_of_dvd (h W.primeFactors Finset.Subset.rfl) hP_dvd_pred
    intro s hs; induction s using Finset.induction_on with | empty => simp | @insert p t hpt ih =>
    rw [Finset.prod_insert hpt]
    exact (Nat.Coprime.prod_right fun q hqt ↦ ((Nat.coprime_primes
      (Nat.prime_of_mem_primeFactors (hs (Finset.mem_insert_self p t)))
      (Nat.prime_of_mem_primeFactors (hs (Finset.mem_insert_of_mem hqt)))).mpr
      (fun h ↦ hpt (h ▸ hqt))).pow _ _).mul_dvd_of_dvd_of_dvd
      (hp_dvd_pred p (hs (Finset.mem_insert_self p t)))
      (ih (Finset.Subset.trans (Finset.subset_insert p t) hs))
  let n := (ℓ - 1) / m
  have hn_pos : 1 ≤ n := Nat.div_pos (by omega : m ≤ ℓ - 1) hm_gcd.1
  have hmn : m * n = ℓ - 1 := Nat.mul_div_cancel' hm_dvd_pred
  have hn_cop_W : Nat.Coprime n W := Nat.coprime_of_dvd fun p hp hpn hpW ↦ by
    have hp_mem := Nat.mem_primeFactors.mpr ⟨hp, hpW, hW_pos.ne'⟩
    refine hp_ndvd_pred p hp_mem ?_
    rw [← hmn, pow_succ]
    exact mul_dvd_mul ((Finset.dvd_prod_of_mem _ hp_mem).trans (dvd_mul_right _ P)) hpn
  have hα₀_notMem : fL α₀ ∉ w.asIdeal := hnorm_notMem α₀ hα₀_ne <| (Finset.le_sup
    (f := fun γ ↦ (Algebra.norm ℤ γ).natAbs) (Multiset.mem_toFinset.mpr
      (Multiset.mem_add.mpr (.inl hα₀_memA')))).trans_lt hsB_lt
  have : IsDomain (𝓞 L ⧸ w.asIdeal) := Ideal.Quotient.isDomain w.asIdeal
  have hfield := (Ideal.Quotient.maximal_ideal_iff_isField_quotient w.asIdeal).mp w.isMaximal
  let φK := algebraMap (↥K') (SeparableClosure ℚ)
  have hα₀_sub_mem : 1 - (fL α₀) ^ n ∈ w.asIdeal := by
    let xbar := Ideal.Quotient.mk w.asIdeal (fL α₀)
    obtain ⟨z_inv, hz_inv⟩ :=
      hfield.mul_inv_cancel (mt Ideal.Quotient.eq_zero_iff_mem.mp hα₀_notMem)
    let u₀ : (𝓞 L ⧸ w.asIdeal)ˣ := ⟨xbar, z_inv, hz_inv, mul_comm z_inv xbar ▸ hz_inv⟩
    have hfrom_root : ∀ (q : ℕ) (hq_pos : 0 < q) (hq_dvd : q ∣ m) (y : SeparableClosure ℚ)
        (hyL : y ∈ L) (hy_pow : y ^ q = φK (α₀ : ↥K'))
        (hy_fix : (ρ ⟨y, hyL⟩ : SeparableClosure ℚ) = y), (u₀ ^ n) ^ (m / q) = 1 :=
      fun q hq_pos hq_dvd y hyL hy_pow hy_fix ↦ by
        have hy_eq : (⟨y, hyL⟩ : L) ^ q = (fL α₀ : L) := Subtype.ext <|
          hy_pow.trans (congrArg Subtype.val (RingOfIntegers.mapRingHom_apply ι_KL α₀)).symm
        let yO : 𝓞 L := ⟨⟨y, hyL⟩, IsIntegral.of_pow hq_pos (hy_eq ▸ (fL α₀).property)⟩
        have hyO_pow : yO ^ q = fL α₀ := RingOfIntegers.coe_injective hy_eq
        let ybar := Ideal.Quotient.mk w.asIdeal yO
        have hybar_pred : ybar ^ (ℓ - 1) = 1 := mul_right_cancel₀
          (mt Ideal.Quotient.eq_zero_iff_mem.mp fun hm ↦
            hα₀_notMem (hyO_pow ▸ w.asIdeal.pow_mem_of_mem hm q hq_pos)) <| by
          rw [one_mul, ← pow_succ, Nat.sub_add_cancel hℓ_prime.pos]; dsimp only [ybar]
          rw [← hcard_Z, ← hQ_frobZ.mk_apply yO, MulSemiringAction.toAlgHom_apply,
            show ρ • yO = yO from RingOfIntegers.coe_injective (Subtype.ext hy_fix)]
        apply Units.ext; rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, Units.val_one]
        change (xbar ^ n) ^ (m / q) = 1
        rw [← pow_mul, show xbar = ybar ^ q from by dsimp [xbar, ybar]; rw [← map_pow, hyO_pow],
          ← pow_mul, show q * (n * (m / q)) = ℓ - 1 by
            rw [mul_left_comm, Nat.mul_div_cancel' hq_dvd, mul_comm, hmn], hybar_pred]
    have hord_dvd : orderOf (u₀ ^ n) ∣
        (insert (m / P) (W.primeFactors.image fun p ↦ m / p ^ a_p p)).gcd id := by
      refine Finset.dvd_gcd fun d hd ↦ orderOf_dvd_iff_pow_eq_one.mpr ?_
      rcases Finset.mem_insert.mp hd with rfl | hd_img
      · have : NeZero (P : SeparableClosure ℚ) := ⟨Nat.cast_ne_zero.mpr hP.ne_zero⟩
        obtain ⟨y, hy⟩ := IsSepClosed.exists_pow_nat_eq (φK (α₀ : ↥K')) P
        obtain ⟨hy_MP, hσy⟩ := hσ_P_α₀ y hy; obtain ⟨hyL, hρy⟩ := hρ_MP hy_MP
        exact hfrom_root P hP.pos (dvd_mul_left P _) y hyL hy (hρy.trans (congrArg Subtype.val hσy))
      · obtain ⟨p, hpW, rfl⟩ := Finset.mem_image.mp hd_img
        have hp := Nat.prime_of_mem_primeFactors hpW
        have : NeZero ((p ^ a_p p : ℕ) : SeparableClosure ℚ) :=
          ⟨Nat.cast_ne_zero.mpr (pow_ne_zero _ hp.ne_zero)⟩
        obtain ⟨_, _, _, hfixx, hmemx, _⟩ := (hprop_MW p hpW).1
        obtain ⟨y, hy⟩ := IsSepClosed.exists_pow_nat_eq (φK (α₀ : ↥K')) (p ^ a_p p)
        obtain ⟨hyL, hρy⟩ := hρ_Mp y (hmemx y hy) hpW
        exact hfrom_root _ (pow_pos hp.pos _)
          ((Finset.dvd_prod_of_mem _ hpW).trans (dvd_mul_right _ P)) y hyL hy
          (hρy.trans (congrArg Subtype.val (hfixx y (hmemx y hy) hy)))
    rw [hm_gcd.2, Nat.dvd_one] at hord_dvd
    have hxbar_n : xbar ^ n = 1 := congrArg Units.val (show u₀ ^ n = 1 by
      have h1 := pow_orderOf_eq_one (u₀ ^ n); rw [hord_dvd, pow_one] at h1; exact h1)
    exact Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, map_one, map_pow, hxbar_n, sub_self])
  have hother_notMem : ∀ γ ∈ S, γ ≠ α₀ → 1 - (fL γ) ^ n ∉ w.asIdeal := fun γ hγS hγα₀ ↦ by
    by_cases hγS₁ : γ ∈ S₁
    · obtain ⟨m₁, hm₁_pos, hm₁_pow⟩ := (Finset.mem_filter.mp hγS₁).2
      obtain ⟨u, hu_ne1, hu_eq⟩ := exists_fin_order_unit_of_pow_eq_one hγα₀ hα₀_ne hm₁_pos hm₁_pow
      let v := u ^ n
      have hv_ne1 : (v : (𝓞 ↥K')ˣ) ≠ 1 := fun hv1 ↦ hu_ne1 <| by
        have hord : orderOf u = 1 := Nat.dvd_one.mp <| hn_cop_W ▸ Nat.dvd_gcd
          (orderOf_dvd_iff_pow_eq_one.mpr (Subtype.ext hv1))
          (orderOf_dvd_iff_pow_eq_one.mpr (pow_card_eq_one' : u ^ W = 1))
        exact congrArg Subtype.val (show u = 1 by rw [← pow_one u, ← hord, pow_orderOf_eq_one])
      have hv_norm_lt : (Algebra.norm ℤ (1 - (v.val : 𝓞 ↥K'))).natAbs < ℓ := by
        have hle := Finset.le_sup (f := fun x : NumberField.Units.torsion ↥K' ↦
          if (x : (𝓞 ↥K')ˣ) ≠ 1 then (Algebra.norm ℤ (1 - (x.val : 𝓞 ↥K'))).natAbs else 0)
          (Finset.mem_univ v)
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hv_ne1 h] at hle; exact hle.trans_lt htors_lt
      have hv_notMem : 1 - fL (v.val : 𝓞 ↥K') ∉ w.asIdeal := by
        have h1 := hnorm_notMem (1 - (v.val : 𝓞 ↥K')) (sub_ne_zero.mpr fun h1 ↦
          hv_ne1 (Units.ext (h1.symm.trans Units.val_one.symm))) hv_norm_lt
        rwa [map_sub, map_one] at h1
      have hγ_eq : γ = α₀ * (u.val : 𝓞 ↥K') := RingOfIntegers.coe_injective <| by
        change (γ : ↥K') = (α₀ : ↥K') * ((u.val : 𝓞 ↥K') : ↥K')
        rw [hu_eq, mul_div_cancel₀ _ (RingOfIntegers.coe_ne_zero_iff.mpr hα₀_ne)]
      have hsplit : 1 - (fL γ) ^ n =
          (1 - (fL α₀) ^ n) + (fL α₀) ^ n * (1 - fL (v.val : 𝓞 ↥K')) := by
        rw [hγ_eq, map_mul, mul_pow, show (fL (u.val : 𝓞 ↥K')) ^ n = fL (v.val : 𝓞 ↥K') by
          rw [← map_pow]; rfl]; ring
      intro hmem; have hmul_mem : (fL α₀) ^ n * (1 - fL (v.val : 𝓞 ↥K')) ∈ w.asIdeal := by
        have h1 := w.asIdeal.sub_mem hmem hα₀_sub_mem; rwa [hsplit, add_sub_cancel_left] at h1
      exact (w.isPrime.mem_or_mem hmul_mem).elim
        (fun hpow ↦ hα₀_notMem (w.isPrime.mem_of_pow_mem n hpow)) hv_notMem
    · have hγ_notMem : fL γ ∉ w.asIdeal := hnorm_notMem γ
        (norm_sqrt_ne_zero_and_not_isUnit hq (hS_norm γ hγS)).1
        ((Finset.le_sup (f := fun x ↦ (Algebra.norm ℤ x).natAbs) hγS).trans_lt hsB_lt)
      have : NeZero (P : SeparableClosure ℚ) := ⟨Nat.cast_ne_zero.mpr hP.ne_zero⟩
      obtain ⟨z, hz⟩ := IsSepClosed.exists_pow_nat_eq (φK (γ : ↥K')) P
      obtain ⟨hz_MP, hσz⟩ := hσ_P_S₂ γ
        (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hγα₀, hγS⟩, hγS₁⟩) z hz
      obtain ⟨hzL, hρz⟩ := hρ_MP hz_MP
      exact one_sub_pow_notMem_of_p_root w hℓ_prime hP hP_lt ρ hQ_frobZ hcard_Z hnat_notMem
        hγ_notMem (Subtype.ext <| hz.trans
          (congrArg Subtype.val (RingOfIntegers.mapRingHom_apply ι_KL γ)).symm)
        (fun heq ↦ hσz (Subtype.ext (hρz.symm.trans (congrArg Subtype.val heq))))
        (congrArg (fun u : 𝓞 L ↦ (u : L)) (hρ_fL γ))
        (by rw [mul_left_comm, Nat.mul_div_cancel' (dvd_mul_left P _), mul_comm, hmn])
  obtain ⟨hE, hF, hhE_pos, hhF_pos, hprodE, hprodF, hfac⟩ := h_dvd' n hn_pos
  have h1_sub_ne : 1 - (fL α₀) ^ n ≠ 0 := fun h0 ↦ by
    have hα₀_pow1 : α₀ ^ n = 1 := RingOfIntegers.coe_injective <| ι_KL.injective <| by
      have h1 := congrArg (fun u : 𝓞 L ↦ (u : L)) (sub_eq_zero.mp h0).symm
      rwa [← map_pow, ← map_one fL, NumberField.RingOfIntegers.mapRingHom_apply,
        NumberField.RingOfIntegers.mapRingHom_apply] at h1
    let σ := InfinitePlace.embedding (Classical.arbitrary (InfinitePlace ↥K'))
    have h1 : ‖σ (α₀ : ↥K')‖ ^ n = 1 := by rw [← norm_pow, ← map_pow,
      RingOfIntegers.coe_eq_algebraMap, ← map_pow, hα₀_pow1, map_one, map_one, norm_one]
    have hgt1 : (1 : ℝ) < ‖σ (α₀ : ↥K')‖ := by
      rw [hα₀_norm, ← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one (by exact_mod_cast (by omega : 1 < q))
    exact (one_lt_pow₀ hgt1 (by omega : n ≠ 0)).ne' h1
  have hle_count := count_le_of_prod_factorization_le fL w hℓ_prime hD_lt hram A' B' n h1_sub_ne
    hα₀_sub_mem (fun α hα hne ↦ hother_notMem α (Multiset.mem_toFinset.mpr
      (Multiset.mem_add.mpr (.inl hα))) hne)
    (fun β hβ hne ↦ hother_notMem β (Multiset.mem_toFinset.mpr
      (Multiset.mem_add.mpr (.inr hβ))) hne)
    hhE_pos hhF_pos (by rw [hprodE, map_natCast]) (by rw [hprodF, map_natCast]) hfac
  omega

end PaperLib.NumberTheory
