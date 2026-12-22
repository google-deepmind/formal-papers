/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Affine
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.ClosedImmersion
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.FrobeniusEndomorphism
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.GeneralLinear
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Points
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Power
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Scaling
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Translation
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.TwistingSheaf.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.TwistingSheaf.Power

import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.TensorProduct.Basic
import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic
import TauCeti.AlgebraicGeometry.Curves.ProjectiveLine.Basic
import TauCeti.AlgebraicGeometry.Curves.ProjectiveLine.ClosedPoints
import TauCeti.AlgebraicGeometry.Curves.ProjectiveLine.EffectiveDivisors
import TauCeti.AlgebraicGeometry.Curves.ProjectiveLine.FiniteCover
import TauCeti.AlgebraicGeometry.Curves.ProjectiveLine.PointedPrestable
import TauCeti.AlgebraicGeometry.Curves.ProjectiveLine.Prestable
import TauCeti.AlgebraicGeometry.Curves.ProjectiveLine.SeparatingCover
import TauCeti.AlgebraicGeometry.Curves.Smooth
import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.Classification
import TauCeti.AlgebraicGeometry.IrreducibleOfConnectedDomainStalk
import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Basic
import TauCeti.AlgebraicGeometry.LineBundle.LocalBasis
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.FunctionField
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.PrincipalParts.RepartitionCohomology
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.ResidueSequence.Basic
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.SerreDuality
import TauCeti.FieldTheory.FunctionField.Consequences.Nonspecial
import TauCeti.FieldTheory.FunctionField.Place.Existence
import TauCeti.FieldTheory.RatFunc.Transcendental
import TauCeti.RingTheory.IntegralClosure.IntegrallyClosed

/-!
# Nonspecial Curve Divisors and Localization of Rank-One Evaluation Maps

This module supplies the elementary building blocks for the curve Theorem of the Cube:

1. **Triviality on one-point schemes** (`lineBundleClass_eq_one_of_subsingleton`).
2. **Openness of bijectivity for linear functionals** (`exists_notMem_bijective_baseChange_away`):
   for a finitely generated `R`-module `M`, an `R`-linear map `φ : M →ₗ[R] R`, and a prime `p`,
   if the base change `κ(p) ⊗_R M → κ(p)` is bijective, then there exists `g ∉ p` such that the
   base change `R_g ⊗_R M → R_g` is bijective.
3. **Finite map to `ℙ¹`** (`exists_isFinite_to_projectiveLine_of_smooth_curve`) and **nonspecial
   divisor avoiding a rational point** (`exists_divisor_h0_one_h1_zero_avoiding`): on any smooth
   proper connected curve `C` of relative dimension one over an algebraically closed field `Ω`
   with a rational point `c₀ : Spec Ω ⟶ C`, there exists an invertible sheaf `L_D` with a global
   section `s_D` such that `H¹(C, L_D) = 0`, `dim_Ω H⁰(C, L_D) = 1`, and `s_D` does not vanish
   at `c₀`.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite Order TopologicalSpace AlgebraicGeometry
open TensorProduct TauCeti TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry.AbelianVariety

/-! ### Section 1: Triviality of line bundles on one-point schemes -/

/-- Every line-bundle class on a one-point scheme (such as `Spec K` for a field `K`) is trivial. -/
theorem lineBundleClass_eq_one_of_subsingleton {X : Scheme.{u}} [Subsingleton X]
    (L : LineBundleClass X) : L = 1 := by
  obtain ⟨M, rfl⟩ := LineBundleClass.mk_surjective L
  rw [LineBundleClass.mk_eq_one_iff]
  by_cases hX : Nonempty X
  · obtain ⟨x⟩ := hX
    obtain ⟨V, t, hxV⟩ := Scheme.Modules.exists_mem_trivialization M.obj x
    have hVtop : V = ⊤ := by
      ext y
      exact iff_of_true ((Subsingleton.elim x y) ▸ hxV) (Opens.mem_top y)
    have hgen : M.obj.nonvanishingLocus (Scheme.Modules.trivializationGenerator M.obj t) = ⊤ := by
      rw [Scheme.Modules.nonvanishingLocus_trivializationGenerator, hVtop]
    let s : Γ(M.obj, ⊤) := M.obj.presheaf.map (eqToHom hVtop.symm).op
      (Scheme.Modules.trivializationGenerator M.obj t)
    have hs : M.obj.nonvanishingLocus s = ⊤ := by
      subst hVtop
      simp [s]
    let φ : (𝟙_ X.Modules : X.Modules) ⟶ M.obj := M.obj.unitHomEquivTop.symm s
    have hφ_app : ∀ (W : X.Opens) (r : Γ(X, W)),
        φ.app W r = r • M.obj.presheaf.map W.leTop.op s := fun W r ↦
      M.obj.unitHomEquivTop_symm_val_app s W r
    have hφ_one : φ.app ⊤ (1 : Γ(X, ⊤)) = s := by
      rw [hφ_app ⊤ 1, one_smul]
      exact M.obj.presheaf.map_id (op ⊤) ▸ rfl
    have hiso : IsIso φ :=
      Scheme.Modules.isIso_of_forall_exists_bijective_smul φ fun y ↦ by
        refine ⟨⊤, Opens.mem_top y, (1 : Γ(X, ⊤)), fun W i ↦ ?_⟩
        rw [hφ_one]
        exact (Scheme.Modules.le_nonvanishingLocus_iff (M := M.obj) s (𝟙 ⊤)).mp hs.ge W i
    exact ⟨(asIso φ).symm⟩
  · have : IsEmpty X := not_nonempty_iff.mp hX
    let φ : (𝟙_ X.Modules : X.Modules) ⟶ M.obj := 0
    have hiso : IsIso φ :=
      Scheme.Modules.isIso_of_forall_exists_bijective_smul φ fun y ↦ IsEmpty.elim this y
    exact ⟨(asIso φ).symm⟩

/-! ### Section 2: Openness of bijectivity for linear maps `M →ₗ[R] R` -/

/-- Nakayama step: if `N₁` is a finitely generated module over `R₁ = Localization.Away g₁` (where
`g₁ ∉ p`) such that `κ(p) ⊗_{R₁} N₁` is trivial, then some `g₂ ∉ p` annihilates `N₁`. -/
private theorem exists_notMem_smul_eq_zero_of_subsingleton_tensor
    {R : Type u} [CommRing R] (p : PrimeSpectrum R) {g₁ : R} (hg₁ : g₁ ∉ p.asIdeal)
    [Algebra (Localization.Away g₁) p.asIdeal.ResidueField]
    [IsScalarTower R (Localization.Away g₁) p.asIdeal.ResidueField]
    {N₁ : Type u} [AddCommGroup N₁] [Module (Localization.Away g₁) N₁]
    [Module.Finite (Localization.Away g₁) N₁]
    (hsub : Subsingleton (p.asIdeal.ResidueField ⊗[Localization.Away g₁] N₁)) :
    ∃ g₂ ∉ p.asIdeal, ∀ y : N₁, algebraMap R (Localization.Away g₁) g₂ • y = 0 := by
  let κ := p.asIdeal.ResidueField
  let R₁ := Localization.Away g₁
  have hu₁ : IsUnit (algebraMap R R₁ g₁) := IsLocalization.Away.algebraMap_isUnit g₁
  let u₁ : R₁ˣ := hu₁.unit
  have hu₁_val : (u₁ : R₁) = algebraMap R R₁ g₁ := hu₁.unit_spec
  have hg₁_unit_κ : IsUnit (algebraMap R κ g₁) :=
    isUnit_iff_ne_zero.mpr (mt Ideal.algebraMap_residueField_eq_zero.mp hg₁)
  let p₁ : Ideal R₁ := Ideal.map (algebraMap R R₁) p.asIdeal
  have hdisj : Disjoint (Submonoid.powers g₁ : Set R) (p.asIdeal : Set R) := by
    rw [Set.disjoint_left]
    rintro _ ⟨n, rfl⟩ hmem
    exact hg₁ (p.isPrime.mem_of_pow_mem n hmem)
  have hp₁_prime : p₁.IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers g₁) R₁ p.asIdeal p.isPrime hdisj
  have hker_fR₁κ : ∀ r₁ : R₁, algebraMap R₁ κ r₁ = 0 ↔ r₁ ∈ p₁ := fun r₁ ↦ by
    obtain ⟨⟨r, ⟨s, ⟨n, hn⟩⟩⟩, hr⟩ := IsLocalization.surj (Submonoid.powers g₁) r₁
    dsimp only at hn hr
    have hmul : algebraMap R₁ κ r₁ * algebraMap R κ (g₁ ^ n) = algebraMap R κ r := by
      have h1 := congrArg (algebraMap R₁ κ) hr
      simp only [map_mul, ← IsScalarTower.algebraMap_apply R R₁ κ, ← hn] at h1
      exact h1
    have hgn_ne : algebraMap R κ (g₁ ^ n) ≠ 0 := by
      rw [map_pow]
      exact pow_ne_zero n hg₁_unit_κ.ne_zero
    constructor
    · intro h0
      rw [h0, zero_mul] at hmul
      have hrp : r ∈ p.asIdeal := Ideal.algebraMap_residueField_eq_zero.mp hmul.symm
      have hr₁_eq : r₁ = algebraMap R R₁ r * ((u₁⁻¹ : R₁ˣ) : R₁) ^ n := by
        apply (hu₁.pow n).mul_left_cancel
        calc (algebraMap R R₁ g₁) ^ n * r₁
            = r₁ * algebraMap R R₁ (g₁ ^ n) := by rw [map_pow, mul_comm]
          _ = algebraMap R R₁ r := by rw [hn]; exact hr
          _ = algebraMap R R₁ r * ((u₁ : R₁) * (u₁⁻¹ : R₁ˣ)) ^ n := by
              rw [Units.mul_inv, one_pow, mul_one]
          _ = (algebraMap R R₁ g₁) ^ n * (algebraMap R R₁ r * ((u₁⁻¹ : R₁ˣ) : R₁) ^ n) := by
              rw [mul_pow, hu₁_val]; ring
      rw [hr₁_eq]
      exact p₁.mul_mem_right _ (Ideal.mem_map_of_mem _ hrp)
    · intro hmem
      have hsub_le : p₁ ≤ RingHom.ker (algebraMap R₁ κ) := by
        rw [Ideal.map_le_iff_le_comap]
        intro x hx
        rw [Ideal.mem_comap, RingHom.mem_ker, ← IsScalarTower.algebraMap_apply R R₁ κ]
        exact Ideal.algebraMap_residueField_eq_zero.mpr hx
      exact RingHom.mem_ker.mp (hsub_le hmem)
  let A := Localization.AtPrime p₁
  have hunit_A : ∀ t : p₁.primeCompl, IsUnit (algebraMap R₁ κ t.val) := fun t ↦
    isUnit_iff_ne_zero.mpr fun h0 ↦ t.property ((hker_fR₁κ t.val).mp h0)
  let fAκ : A →+* κ := IsLocalization.lift hunit_A
  let : Algebra A κ := fAκ.toAlgebra
  have : IsScalarTower R₁ A κ := IsScalarTower.of_algebraMap_eq fun r₁ ↦ by
    change algebraMap R₁ κ r₁ = fAκ (algebraMap R₁ A r₁)
    exact (IsLocalization.lift_eq hunit_A r₁).symm
  let M_A := A ⊗[R₁] N₁
  have : Module.Finite A M_A := inferInstance
  -- Show `M_A ≤ m_A • M_A` by contradiction using a nonzero `k_A`-linear functional.
  have hle_max : (⊤ : Submodule A M_A) ≤ IsLocalRing.maximalIdeal A • (⊤ : Submodule A M_A) := by
    by_contra hnot
    let mA : Ideal A := IsLocalRing.maximalIdeal A
    let kA := IsLocalRing.ResidueField A
    let Q := M_A ⧸ (mA • (⊤ : Submodule A M_A))
    have hQ_nontriv : Nontrivial Q := by
      rw [Submodule.Quotient.nontrivial_iff]
      intro htop
      exact hnot htop.ge
    have hker_max : mA ≤ RingHom.ker fAκ := by
      intro a ha
      rw [RingHom.mem_ker]
      obtain ⟨⟨r₁, s⟩, ha_eq⟩ := IsLocalization.surj p₁.primeCompl a
      have hr₁p : r₁ ∈ p₁ := by
        by_contra hr₁
        have hu : IsUnit (algebraMap R₁ A r₁) :=
          IsLocalization.map_units A (⟨r₁, hr₁⟩ : p₁.primeCompl)
        rw [← ha_eq] at hu
        have hau : IsUnit a := isUnit_of_mul_isUnit_left hu
        exact IsLocalRing.notMem_maximalIdeal.mpr hau ha
      have h1 := congrArg fAκ ha_eq
      rw [map_mul, IsLocalization.lift_eq hunit_A, IsLocalization.lift_eq hunit_A,
        (hker_fR₁κ r₁).mpr hr₁p] at h1
      exact (mul_eq_zero.mp h1).resolve_right (hunit_A s).ne_zero
    let fkAκ : kA →+* κ := Ideal.Quotient.lift mA fAκ hker_max
    have hfkA_inj : Function.Injective fkAκ := fkAκ.injective
    let smulQ : SMul kA Q :=
      { smul := fun c q ↦ Quotient.liftOn c (· • q) fun b₁ b₂ h ↦ by
          induction q using Submodule.Quotient.induction_on with
          | _ x =>
            have hmem : b₁ - b₂ ∈ (mA : Submodule A A) := (Submodule.quotientRel_def mA).mp h
            rw [← sub_eq_zero, ← sub_smul, ← Submodule.Quotient.mk_smul,
              Submodule.Quotient.mk_eq_zero]
            exact Submodule.smul_mem_smul hmem Submodule.mem_top }
    let modQ : Module kA Q :=
      Function.Surjective.moduleLeft (Ideal.Quotient.mk mA) Ideal.Quotient.mk_surjective
        (fun _ _ ↦ rfl)
    obtain ⟨q₀, hq₀⟩ := exists_ne (0 : Q)
    let B := Module.Basis.ofVectorSpace kA Q
    have hB_ne : ∃ i, (B.repr q₀) i ≠ 0 := by
      by_contra h0
      push Not at h0
      exact hq₀ (B.repr.injective (by ext i; rw [map_zero]; exact h0 i))
    obtain ⟨i₀, hi₀⟩ := hB_ne
    let ψQ : Q →ₗ[kA] kA := B.coord i₀
    have hψQ_ne : ψQ q₀ ≠ 0 := hi₀
    let qMap : M_A →ₗ[A] Q := Submodule.mkQ _
    have hsmul_ψ : ∀ (a : A) (q : Q), ψQ (a • q) = IsLocalRing.residue A a * ψQ q := by
      intro a q
      have hact : a • q = IsLocalRing.residue A a • q := rfl
      rw [hact, LinearMap.map_smul, smul_eq_mul]
    let Λ : N₁ →ₗ[R₁] κ :=
      { toFun := fun y ↦ fkAκ (ψQ (qMap ((1 : A) ⊗ₜ[R₁] y)))
        map_add' := fun y₁ y₂ ↦ by rw [tmul_add, map_add, map_add, map_add]
        map_smul' := fun r₁ y ↦ by
          have htmul : (1 : A) ⊗ₜ[R₁] (r₁ • y) = algebraMap R₁ A r₁ • ((1 : A) ⊗ₜ[R₁] y) := by
            rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one, smul_tmul', smul_eq_mul,
              mul_one]
          simp only [RingHom.id_apply, htmul, LinearMap.map_smul, hsmul_ψ, map_mul,
            Algebra.smul_def]
          congr 1
          exact IsLocalization.lift_eq hunit_A r₁ }
    have hΛ_zero : ∀ y : N₁, Λ y = 0 := fun y ↦ by
      have h0 : ((1 : κ) ⊗ₜ[R₁] y : κ ⊗[R₁] N₁) = 0 := Subsingleton.elim _ _
      have h1 := congrArg (LinearMap.liftBaseChange κ Λ) h0
      rw [LinearMap.liftBaseChange_tmul, one_smul, map_zero] at h1
      exact h1
    have hψ_all : ∀ x : M_A, ψQ (qMap x) = 0 := fun x ↦ by
      induction x using TensorProduct.inductionOn with
      | tmul a y =>
        have hact : a ⊗ₜ[R₁] y = a • ((1 : A) ⊗ₜ[R₁] y) := by rw [smul_tmul', smul_eq_mul, mul_one]
        rw [hact, LinearMap.map_smul, hsmul_ψ]
        have hy0 : ψQ (qMap ((1 : A) ⊗ₜ[R₁] y)) = 0 := hfkA_inj (by rw [map_zero]; exact hΛ_zero y)
        rw [hy0, mul_zero]
      | add x₁ x₂ hx₁ hx₂ => rw [map_add, map_add, hx₁, hx₂, add_zero]
    obtain ⟨x₀, rfl⟩ := Submodule.Quotient.mk_surjective _ q₀
    exact hψQ_ne (hψ_all x₀)
  have hM_A_bot : (⊤ : Submodule A M_A) = ⊥ :=
    Submodule.eq_bot_of_le_smul_of_le_jacobson (IsLocalRing.maximalIdeal A) ⊤
      (Module.Finite.fg_top (R := A)) hle_max (IsLocalRing.ringJacobson_eq_maximalIdeal (R := A)).ge
  obtain ⟨S, hS⟩ := (Module.Finite.fg_top (R := R₁) (M := N₁))
  have hall_ann : ∀ y : N₁, ∃ t ∈ p₁.primeCompl, t • y = 0 := fun y ↦ by
    have hzeroA : (TensorProduct.mk R₁ A N₁ 1) y = 0 := by
      have hmem : ((1 : A) ⊗ₜ[R₁] y : M_A) ∈ (⊥ : Submodule A M_A) := by
        rw [← hM_A_bot]; trivial
      exact (Submodule.mem_bot A).mp hmem
    obtain ⟨t, ht⟩ := (IsLocalizedModule.eq_zero_iff p₁.primeCompl
      (TensorProduct.mk R₁ A N₁ 1)).mp hzeroA
    exact ⟨t.val, t.property, ht⟩
  choose t ht_mem ht_kill using hall_ann
  let tProd : R₁ := ∏ y ∈ S, t y
  have htProd_mem : tProd ∈ p₁.primeCompl :=
    Submonoid.prod_mem p₁.primeCompl fun y _ ↦ ht_mem y
  have htProd_kill : ∀ y : N₁, tProd • y = 0 := by
    have hspan : ∀ y ∈ Submodule.span R₁ (S : Set N₁), tProd • y = 0 := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem t hx
        change (∏ y ∈ S, t y) • x = 0
        rw [hc, mul_comm, mul_smul, ht_kill x, smul_zero]
      | zero => exact smul_zero tProd
      | add x₁ x₂ _ _ h₁ h₂ => rw [smul_add, h₁, h₂, add_zero]
      | smul r x _ hx => rw [smul_comm, hx, smul_zero]
    intro y
    exact hspan y (hS.symm ▸ Submodule.mem_top)
  obtain ⟨⟨g₂, ⟨s, ⟨k, hk⟩⟩⟩, hg₂_eq⟩ := IsLocalization.surj (Submonoid.powers g₁) tProd
  dsimp only at hk hg₂_eq
  have hg₂_notMem : g₂ ∉ p.asIdeal := by
    intro hmem
    have hprod_mem : tProd * algebraMap R R₁ (g₁ ^ k) ∈ p₁ := by
      rw [hk, hg₂_eq]
      exact Ideal.mem_map_of_mem _ hmem
    rcases hp₁_prime.mem_or_mem hprod_mem with ht | hgk
    · exact htProd_mem ht
    · have h0 : algebraMap R₁ κ (algebraMap R R₁ (g₁ ^ k)) = 0 := (hker_fR₁κ _).mpr hgk
      rw [← IsScalarTower.algebraMap_apply R R₁ κ, map_pow] at h0
      exact pow_ne_zero k hg₁_unit_κ.ne_zero h0
  have hg₂_kill : ∀ y : N₁, algebraMap R R₁ g₂ • y = 0 := fun y ↦ by
    rw [← hg₂_eq, mul_comm, mul_smul, htProd_kill y, smul_zero]
  exact ⟨g₂, hg₂_notMem, hg₂_kill⟩

/-- If `M` is a finitely generated `R`-module and `φ : M →ₗ[R] R` becomes bijective after base
change to the residue field `κ(p)` at a prime `p`, then there exists `g ∉ p` such that the base
change of `φ` to `Localization.Away g` is bijective. -/
theorem exists_notMem_bijective_baseChange_away
    {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M] [Module R M] [Module.Finite R M]
    (φ : M →ₗ[R] R) (p : PrimeSpectrum R)
    (hbij : Function.Bijective (LinearMap.liftBaseChange p.asIdeal.ResidueField
      ((Algebra.linearMap R p.asIdeal.ResidueField).comp φ))) :
    ∃ g ∉ p.asIdeal,
      Function.Bijective (LinearMap.liftBaseChange (Localization.Away g)
        ((Algebra.linearMap R (Localization.Away g)).comp φ)) := by
  let κ := p.asIdeal.ResidueField
  let φκ : κ ⊗[R] M →ₗ[κ] κ := LinearMap.liftBaseChange κ ((Algebra.linearMap R κ).comp φ)
  -- Step 1: Surjectivity at `κ(p)` yields `m₀ : M` with `g₁ := φ m₀ ∉ p`.
  have hex : ∃ m₀ : M, φ m₀ ∉ p.asIdeal := by
    by_contra hall
    push Not at hall
    obtain ⟨z, hz⟩ := hbij.2 (1 : κ)
    have hzero : ∀ w : κ ⊗[R] M, φκ w = 0 := fun w ↦ by
      induction w using TensorProduct.inductionOn with
      | tmul c m =>
        change c * algebraMap R κ (φ m) = 0
        have hmem : algebraMap R κ (φ m) = 0 :=
          (Ideal.algebraMap_residueField_eq_zero).mpr (hall m)
        rw [hmem, mul_zero]
      | add x y hx hy => rw [map_add, hx, hy, add_zero]
    exact one_ne_zero (hz.symm.trans (hzero z))
  obtain ⟨m₀, hg₁⟩ := hex
  let g₁ : R := φ m₀
  let R₁ := Localization.Away g₁
  let φ₁ : R₁ ⊗[R] M →ₗ[R₁] R₁ := LinearMap.liftBaseChange R₁ ((Algebra.linearMap R R₁).comp φ)
  have hu₁ : IsUnit (algebraMap R R₁ g₁) := IsLocalization.Away.algebraMap_isUnit g₁
  let u₁ : R₁ˣ := hu₁.unit
  have hu₁_val : (u₁ : R₁) = algebraMap R R₁ g₁ := hu₁.unit_spec
  let s₁ : R₁ →ₗ[R₁] R₁ ⊗[R] M :=
    { toFun := fun r ↦ (r * (u₁⁻¹ : R₁ˣ)) • ((1 : R₁) ⊗ₜ[R] m₀)
      map_add' := fun r₁ r₂ ↦ by rw [add_mul, add_smul]
      map_smul' := fun c r ↦ by
        simp only [RingHom.id_apply, smul_eq_mul, mul_assoc, mul_smul] }
  have hφ₁_s₁ : ∀ r : R₁, φ₁ (s₁ r) = r := fun r ↦ by
    change φ₁ ((r * (u₁⁻¹ : R₁ˣ)) • ((1 : R₁) ⊗ₜ[R] m₀)) = r
    rw [LinearMap.map_smul, LinearMap.liftBaseChange_tmul, LinearMap.comp_apply,
      Algebra.linearMap_apply, one_smul, smul_eq_mul, ← hu₁_val, mul_assoc, Units.inv_mul, mul_one]
  let N₁ : Submodule R₁ (R₁ ⊗[R] M) := LinearMap.ker φ₁
  let π₁ : R₁ ⊗[R] M →ₗ[R₁] N₁ :=
    { toFun := fun x ↦ ⟨x - s₁ (φ₁ x), by
        rw [LinearMap.mem_ker, map_sub, hφ₁_s₁, sub_self]⟩
      map_add' := fun x y ↦ by
        ext
        simp only [map_add, Submodule.coe_add]
        abel
      map_smul' := fun c x ↦ by
        ext
        simp only [RingHom.id_apply, LinearMap.map_smul, Submodule.coe_smul_of_tower, smul_sub] }
  have hπ₁_comp_sub : ∀ y : N₁, π₁ y.val = y := fun y ↦ by
    ext
    change y.val - s₁ (φ₁ y.val) = y.val
    rw [LinearMap.mem_ker.mp y.property, map_zero, sub_zero]
  have hπ₁_surj : Function.Surjective π₁ := fun y ↦ ⟨y.val, hπ₁_comp_sub y⟩
  have : Module.Finite R₁ (R₁ ⊗[R] M) := inferInstance
  have : Module.Finite R₁ N₁ := Module.Finite.of_surjective π₁ hπ₁_surj
  -- Step 2: Lift `R → κ(p)` to `R₁ → κ(p)` and show `κ(p) ⊗_{R₁} N₁ = 0`.
  have hg₁_unit_κ : IsUnit (algebraMap R κ g₁) :=
    isUnit_iff_ne_zero.mpr (mt Ideal.algebraMap_residueField_eq_zero.mp hg₁)
  let fR₁κ : R₁ →+* κ := IsLocalization.Away.lift g₁ hg₁_unit_κ
  let : Algebra R₁ κ := fR₁κ.toAlgebra
  have : IsScalarTower R R₁ κ := IsScalarTower.of_algebraMap_eq fun r ↦ by
    change algebraMap R κ r = fR₁κ (algebraMap R R₁ r)
    exact (IsLocalization.Away.lift_eq g₁ hg₁_unit_κ r).symm
  have hsub_N₁κ : Subsingleton (κ ⊗[R₁] N₁) := by
    let ι : N₁ →ₗ[R₁] R₁ ⊗[R] M := N₁.subtype
    have hcomp_id : (π₁.baseChange κ).comp (ι.baseChange κ) = LinearMap.id := by
      refine LinearMap.ext fun w ↦ ?_
      induction w using TensorProduct.inductionOn with
      | tmul c y =>
        simp only [LinearMap.comp_apply, LinearMap.baseChange_tmul, LinearMap.id_apply]
        change c ⊗ₜ[R₁] π₁ y.val = c ⊗ₜ[R₁] y
        rw [hπ₁_comp_sub]
      | add a b ha hb => rw [map_add, map_add, ha, hb]
    have hinj_ι : Function.Injective (ι.baseChange κ) :=
      Function.LeftInverse.injective fun w ↦ by
        simpa only [LinearMap.comp_apply, LinearMap.id_apply] using
          LinearMap.congr_fun hcomp_id w
    let eT : κ ⊗[R₁] (R₁ ⊗[R] M) ≃ₗ[κ] κ ⊗[R] M :=
      AlgebraTensorModule.cancelBaseChange R R₁ κ κ M
    have hzero : ∀ w : κ ⊗[R₁] N₁, φκ (eT ((ι.baseChange κ) w)) = 0 := fun w ↦ by
      induction w using TensorProduct.inductionOn with
      | tmul c y =>
        rw [LinearMap.baseChange_tmul]
        have hstep : ∀ x : R₁ ⊗[R] M, φκ (eT (c ⊗ₜ[R₁] x)) = c * algebraMap R₁ κ (φ₁ x) := by
          intro x
          induction x using TensorProduct.inductionOn with
          | tmul r₁ m =>
            rw [AlgebraTensorModule.cancelBaseChange_tmul, Algebra.smul_def,
              LinearMap.liftBaseChange_tmul, LinearMap.liftBaseChange_tmul,
              LinearMap.comp_apply, LinearMap.comp_apply, Algebra.linearMap_apply,
              Algebra.linearMap_apply, smul_eq_mul, smul_eq_mul, map_mul,
              ← IsScalarTower.algebraMap_apply R R₁ κ]
            ring
          | add a b ha hb => rw [tmul_add, map_add, map_add, map_add, map_add, mul_add, ha, hb]
        change φκ (eT (c ⊗ₜ[R₁] y.val)) = 0
        rw [hstep y.val, LinearMap.mem_ker.mp y.property, map_zero, mul_zero]
      | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, add_zero]
    refine ⟨fun a b ↦ ?_⟩
    apply hinj_ι
    apply eT.injective
    apply hbij.1
    rw [hzero a, hzero b]
  -- Step 3: Obtain `g₂ ∉ p` annihilating `N₁` via Nakayama at `p · R₁`.
  obtain ⟨g₂, hg₂_notMem, hg₂_kill⟩ :=
    exists_notMem_smul_eq_zero_of_subsingleton_tensor p hg₁ hsub_N₁κ
  -- Step 4: Set `g := g₁ * g₂ ∉ p` and conclude `φ₂` is bijective over `R₂ := Localization.Away g`.
  let g : R := g₁ * g₂
  have hg_notMem : g ∉ p.asIdeal := fun hmem ↦
    (p.isPrime.mem_or_mem hmem).elim hg₁ hg₂_notMem
  let R₂ := Localization.Away g
  let φ₂ : R₂ ⊗[R] M →ₗ[R₂] R₂ := LinearMap.liftBaseChange R₂ ((Algebra.linearMap R R₂).comp φ)
  have hu_g : IsUnit (algebraMap R R₂ g) := IsLocalization.Away.algebraMap_isUnit g
  have hu₁₂ : IsUnit (algebraMap R R₂ g₁) :=
    isUnit_of_mul_isUnit_left (by rwa [← map_mul])
  have hu₂₂ : IsUnit (algebraMap R R₂ g₂) :=
    isUnit_of_mul_isUnit_right (by rwa [← map_mul])
  let fR₁R₂ : R₁ →+* R₂ := IsLocalization.Away.lift g₁ hu₁₂
  let : Algebra R₁ R₂ := fR₁R₂.toAlgebra
  have : IsScalarTower R R₁ R₂ := IsScalarTower.of_algebraMap_eq fun r ↦ by
    change algebraMap R R₂ r = fR₁R₂ (algebraMap R R₁ r)
    exact (IsLocalization.Away.lift_eq g₁ hu₁₂ r).symm
  refine ⟨g, hg_notMem, ?_, ?_⟩
  · -- Injectivity of `φ₂`.
    rw [injective_iff_map_eq_zero]
    intro w hw
    let eT₂ : R₂ ⊗[R₁] (R₁ ⊗[R] M) ≃ₗ[R₂] R₂ ⊗[R] M :=
      AlgebraTensorModule.cancelBaseChange R R₁ R₂ R₂ M
    have hsplit : LinearMap.id (R := R₁) (M := R₁ ⊗[R] M) =
        s₁.comp φ₁ + N₁.subtype.comp π₁ := by
      refine LinearMap.ext fun x ↦ ?_
      change x = s₁ (φ₁ x) + (x - s₁ (φ₁ x))
      abel
    have hsplit₂ : ∀ z : R₂ ⊗[R₁] (R₁ ⊗[R] M),
        z = (s₁.baseChange R₂) ((φ₁.baseChange R₂) z) +
          (N₁.subtype.baseChange R₂) ((π₁.baseChange R₂) z) := fun z ↦ by
      have h1 := LinearMap.congr_fun (congrArg (LinearMap.baseChange R₂) hsplit) z
      simpa only [LinearMap.baseChange_id, LinearMap.id_apply, LinearMap.baseChange_add,
        LinearMap.add_apply, LinearMap.baseChange_comp, LinearMap.comp_apply] using h1
    have hN₁R₂_zero : ∀ u : R₂ ⊗[R₁] N₁, u = 0 := fun u ↦ by
      induction u using TensorProduct.inductionOn with
      | tmul r₂ y =>
        let u₂ : R₂ˣ := hu₂₂.unit
        have hu₂_val : (u₂ : R₂) = algebraMap R R₂ g₂ := hu₂₂.unit_spec
        calc r₂ ⊗ₜ[R₁] y
            = (r₂ * (u₂⁻¹ : R₂ˣ) * algebraMap R₁ R₂ (algebraMap R R₁ g₂)) ⊗ₜ[R₁] y := by
                rw [← IsScalarTower.algebraMap_apply R R₁ R₂, ← hu₂_val, mul_assoc,
                  Units.inv_mul, mul_one]
          _ = (r₂ * (u₂⁻¹ : R₂ˣ)) ⊗ₜ[R₁] (algebraMap R R₁ g₂ • y) := by
                rw [mul_comm (r₂ * (u₂⁻¹ : R₂ˣ)), ← Algebra.smul_def, TensorProduct.smul_tmul]
          _ = 0 := by rw [hg₂_kill y, tmul_zero]
      | add a b ha hb => rw [ha, hb, add_zero]
    have hφ₁₂_eq : ∀ z : R₂ ⊗[R₁] (R₁ ⊗[R] M),
        (TensorProduct.rid R₁ R₂) ((φ₁.baseChange R₂) z) = φ₂ (eT₂ z) := fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul r₂ x =>
        rw [LinearMap.baseChange_tmul, TensorProduct.rid_tmul]
        induction x using TensorProduct.inductionOn with
        | tmul r₁ m =>
          rw [AlgebraTensorModule.cancelBaseChange_tmul, Algebra.smul_def,
            LinearMap.liftBaseChange_tmul, LinearMap.liftBaseChange_tmul,
            LinearMap.comp_apply, LinearMap.comp_apply, Algebra.linearMap_apply,
            Algebra.linearMap_apply, smul_eq_mul, smul_eq_mul, Algebra.smul_def, map_mul,
            ← IsScalarTower.algebraMap_apply R R₁ R₂]
          ring
        | add a b ha hb =>
          rw [map_add, add_smul, tmul_add, map_add, map_add, ha, hb]
      | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
    have hφ₁₂_zero : (φ₁.baseChange R₂) (eT₂.symm w) = 0 := by
      apply (TensorProduct.rid R₁ R₂).injective
      rw [map_zero, hφ₁₂_eq, LinearEquiv.apply_symm_apply, hw]
    have hz0 : eT₂.symm w = 0 := by
      rw [hsplit₂ (eT₂.symm w), hφ₁₂_zero, map_zero,
        hN₁R₂_zero ((π₁.baseChange R₂) (eT₂.symm w)), map_zero, add_zero]
    exact eT₂.symm.injective (hz0.trans (map_zero _).symm)
  · -- Surjectivity of `φ₂`: `φ₂ (1 ⊗ₜ m₀) = algebraMap R R₂ g₁` is a unit in `R₂`.
    intro r₂
    let u₁₂ : R₂ˣ := hu₁₂.unit
    have hu₁₂_val : (u₁₂ : R₂) = algebraMap R R₂ g₁ := hu₁₂.unit_spec
    refine ⟨(r₂ * (u₁₂⁻¹ : R₂ˣ)) • ((1 : R₂) ⊗ₜ[R] m₀), ?_⟩
    rw [LinearMap.map_smul, LinearMap.liftBaseChange_tmul, LinearMap.comp_apply,
      Algebra.linearMap_apply, one_smul, smul_eq_mul]
    change r₂ * (u₁₂⁻¹ : R₂ˣ) * algebraMap R R₂ g₁ = r₂
    rw [← hu₁₂_val, mul_assoc, Units.inv_mul, mul_one]

/-! ### Section 3: Nonspecial divisor on a smooth proper curve avoiding a rational point -/

/-- A smooth proper connected curve of relative dimension one over a field admits a finite
morphism over that field to the projective line. -/
theorem exists_isFinite_to_projectiveLine_of_smooth_curve
    {k : Type u} [Field k] (C : Scheme.{u}) [C.Over (Spec (.of k))]
    [IsProper (C ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))]
    [ConnectedSpace C] :
    ∃ (ν : C ⟶ projectiveLine k), IsFinite ν ∧ ν.IsOver (Spec (.of k)) := by
  have := SmoothOfRelativeDimension.smooth 1 (C ↘ Spec (.of k))
  have : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian (C ↘ Spec (.of k))
  have : ∀ x : C, IsRegularLocalRing (C.presheaf.stalk x) :=
    isRegularLocalRing_stalk_of_smooth (C ↘ Spec (.of k))
  have : IsIntegral C := isIntegral_of_connected_of_isRegularLocalRing_stalk C
  have := Scheme.IsCurveOver.of_smooth k C
  have hF := Scheme.IsCurveOver.isFunctionField (k := k) (X := C)
  obtain ⟨x, hx⟩ := hF.exists_transcendental
  let : Algebra (RatFunc k) C.functionField := ratFuncAlgebraOfTranscendental hx
  have := isScalarTower_ratFuncAlgebraOfTranscendental hx
  have := hF.finiteDimensional_adjoin hx
  have := finiteDimensional_ratFuncAlgebraOfTranscendental hx
  have hX := algebraMap_ratFuncAlgebraOfTranscendental_X hx
  let ν : C ⟶ projectiveLine k :=
    (C.isoTwoChartModel (hX ▸ hx.ne_zero) (hX ▸ hx)).hom ≫
      twoChartModel.toProjectiveLine hF (hX ▸ hx.ne_zero)
  exact ⟨ν, inferInstance, inferInstance⟩

/-- **Nonspecial divisor avoiding a rational point.** On a smooth proper connected curve `C` of
relative dimension one over an algebraically closed field `Ω` with a rational point `c₀`, there
exists an invertible sheaf `L_D` and a global section `s_D` such that `H¹(C, L_D) = 0`,
`dim_Ω H⁰(C, L_D) = 1`, and `s_D` does not vanish at `c₀`. -/
theorem exists_divisor_h0_one_h1_zero_avoiding
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (C : Scheme.{u}) [C.Over (Spec (.of Ω))]
    [IsProper (C ↘ Spec (.of Ω))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of Ω))]
    [ConnectedSpace C]
    (c₀ : Spec (.of Ω) ⟶ C) (hc₀ : c₀ ≫ (C ↘ Spec (.of Ω)) = 𝟙 _) :
    ∃ (L_D : InvertibleSheaf C) (s_D : Γ(L_D.obj, ⊤)),
      Subsingleton (Cohomology L_D.obj 1) ∧
      Module.finrank Ω (Cohomology L_D.obj 0) = 1 ∧
      c₀ (IsLocalRing.closedPoint Ω) ∈ L_D.obj.nonvanishingLocus s_D := by
  have := SmoothOfRelativeDimension.smooth 1 (C ↘ Spec (.of Ω))
  have : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian (C ↘ Spec (.of Ω))
  have : CompactSpace C := compactSpace_of_universallyClosed (C ↘ Spec (.of Ω))
  have : AlgebraicGeometry.IsNoetherian C := {}
  have : C.IsSeparated := ⟨by rw [← Limits.terminal.comp_from (C ↘ Spec (.of Ω))]; infer_instance⟩
  have : ∀ x : C, IsRegularLocalRing (C.presheaf.stalk x) :=
    isRegularLocalRing_stalk_of_smooth (C ↘ Spec (.of Ω))
  have : IsIntegral C := isIntegral_of_connected_of_isRegularLocalRing_stalk C
  have := Scheme.IsCurveOver.of_smooth Ω C
  have hF : IsFunctionField Ω C.functionField :=
    Scheme.IsCurveOver.isFunctionField (k := Ω) (X := C)
  have hk : IsIntegrallyClosedIn Ω C.functionField := isIntegrallyClosedIn_of_isAlgClosed
  have hex : ValuativeCriterion.Existence (C ↘ Spec (.of Ω)) :=
    (UniversallyClosed.eq_valuativeCriterion ▸
      (inferInstance : UniversallyClosed (C ↘ Spec (.of Ω)))).1
  have hkrull : topologicalKrullDim C = 1 :=
    Scheme.IsCurveOver.topologicalKrullDim_eq_one Ω
  have hdim : ∀ x : C, coheight x ≤ 1 := fun x ↦ by
    exact_mod_cast (coheight_le_topologicalKrullDim x).trans hkrull.le
  have : ∀ y : CodimensionOnePoint C, IsDiscreteValuationRing (C.presheaf.stalk (y : C)) :=
    fun y ↦ isDiscreteValuationRing_stalk_of_smooth Ω y
  -- The image `p₀` of `c₀` is a closed point of `C`, hence has coheight `1`.
  let p₀ : C := c₀ (IsLocalRing.closedPoint Ω)
  have hc₀_closed : IsClosedImmersion c₀ :=
    AlgebraicGeometry.isClosedImmersion_of_comp_eq_id (C ↘ Spec (.of Ω)) c₀ hc₀
  have hp₀_closed : IsClosed ({p₀} : Set C) := by
    have hrange : Set.range c₀ = {p₀} := by
      ext x
      simp only [Set.mem_range, Set.mem_singleton_iff, p₀]
      exact ⟨fun ⟨a, ha⟩ ↦ by
        rw [Subsingleton.elim a (IsLocalRing.closedPoint Ω)] at ha
        exact ha.symm, fun h ↦ ⟨IsLocalRing.closedPoint Ω, h.symm⟩⟩
    rw [← hrange]
    exact hc₀_closed.isClosedEmbedding.isClosed_range
  have hp₀_coheight : coheight p₀ = 1 := by
    have hle := hdim p₀
    have hne0 : coheight p₀ ≠ 0 := by
      intro h0
      have hmax : IsMax p₀ := coheight_eq_zero.mp h0
      have heq_gen : p₀ = genericPoint C := Scheme.eq_genericPoint_of_isMax hmax
      have huniv : ({p₀} : Set C) = Set.univ := by
        rw [← hp₀_closed.closure_eq, heq_gen, genericPoint_spec C]
      have hsub : Subsingleton C := by
        refine ⟨fun a b ↦ ?_⟩
        have ha : a ∈ ({p₀} : Set C) := huniv ▸ Set.mem_univ a
        have hb : b ∈ ({p₀} : Set C) := huniv ▸ Set.mem_univ b
        exact (Set.mem_singleton_iff.mp ha).trans (Set.mem_singleton_iff.mp hb).symm
      have hsub_irr : Subsingleton (IrreducibleCloseds C) := by
        refine ⟨fun I J ↦ ?_⟩
        ext x
        obtain ⟨a, ha⟩ := I.isIrreducible.nonempty
        obtain ⟨b, hb⟩ := J.isIrreducible.nonempty
        exact ⟨fun _ ↦ Subsingleton.elim b x ▸ hb, fun _ ↦ Subsingleton.elim a x ▸ ha⟩
      have hkrull_le : topologicalKrullDim C ≤ 0 := Order.krullDim_nonpos_of_subsingleton
      rw [hkrull] at hkrull_le
      exact not_le_of_gt (show (0 : WithBot ℕ∞) < 1 by decide) hkrull_le
    exact le_antisymm hle (Order.one_le_iff_ne_zero.mpr hne0)
  let y₀ : CodimensionOnePoint C := ⟨p₀, hp₀_coheight⟩
  let P₀ : Place Ω C.functionField := C.toPlace (y₀ : C)
  -- Apply Stichtenoth's nonspecial divisor theorem on degree-1 places avoiding `P₀`.
  let T : Set (Place Ω C.functionField) :=
    {P : Place Ω C.functionField | P.degree = 1} \ {P₀}
  have hT_inf : T.Infinite :=
    (Place.infinite_setOf_degree_eq_one hF).sdiff (Set.finite_singleton P₀)
  have hT_card : (genus Ω C.functionField : ℕ∞) ≤ T.encard := by
    rw [hT_inf.encard_eq]
    exact le_top
  obtain ⟨B, hB0, hBT, -, hBdim, hBspec⟩ :=
    Divisor.exists_degree_eq_genus_dim_eq_one hF hk (T := T) (fun P hP ↦ hP.1) hT_card
  have hBP₀ : WeilDivisor.coeff B P₀ = 0 := by
    by_contra hne
    exact (hBT (Finsupp.mem_support_iff.mpr hne)).2 rfl
  -- Transport `B` to a Weil divisor `D` on `C`.
  let D : SchemeWeilDivisor C := (SchemeWeilDivisor.equivFunctionFieldDivisor hex hdim).symm B
  have hDB : SchemeWeilDivisor.equivFunctionFieldDivisor hex hdim D = B :=
    (SchemeWeilDivisor.equivFunctionFieldDivisor hex hdim).apply_symm_apply B
  have hDy₀ : WeilDivisor.coeff D y₀ = 0 := by
    have h1 := SchemeWeilDivisor.coeff_equivFunctionFieldDivisor_toPlace (k := Ω) hex hdim D y₀
    rw [hDB] at h1
    exact h1.symm.trans hBP₀
  let L_D : InvertibleSheaf C := SchemeWeilDivisor.toInvertibleSheaf hdim D
  let eLD : L_D.obj ≅ SchemeWeilDivisor.sheaf D :=
    eqToIso (SchemeWeilDivisor.toInvertibleSheaf_obj hdim D)
  have : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible C (SchemeWeilDivisor.sheaf D) :=
    SchemeWeilDivisor.toInvertibleSheaf_obj hdim D ▸ L_D.property
  -- Compute `h⁰(L_D) = 1` and `h¹(L_D) = 0`.
  have hh0 : Module.finrank Ω (Cohomology L_D.obj 0) = 1 := by
    rw [Scheme.Modules.finrank_cohomology_congr Ω eLD 0,
      SchemeWeilDivisor.finrank_cohomology_zero_sheaf_eq_dim hex hdim D, hDB, hBdim]
  have hsub1 : Subsingleton (Cohomology L_D.obj 1) := by
    have hdimzero := finrank_weilDifferentialFiltration hF hk
      (SchemeWeilDivisor.equivFunctionFieldDivisor hex hdim D)
    rw [hDB, hBspec] at hdimzero
    have := SchemeWeilDivisor.finiteDimensional_cohomology_one_sheaf_of_isFunctionField
      hex hdim hF D
    have hdual := (SchemeWeilDivisor.cohomologyOneDualEquivWeilDifferentialFiltration
      hex hdim hF D).finrank_eq
    rw [Subspace.dual_finrank_eq, hDB] at hdual
    have hDzero : Module.finrank Ω (Cohomology (SchemeWeilDivisor.sheaf D) 1) = 0 := by omega
    have hLzero : Module.finrank Ω (Cohomology L_D.obj 1) = 0 :=
      (Scheme.Modules.finrank_cohomology_congr Ω eLD 1).trans hDzero
    have := (Scheme.Modules.finiteDimensional_cohomology_congr Ω eLD 1).mpr inferInstance
    exact Module.finrank_zero_iff.mp hLzero
  -- Construct `s₀` on `D.sheaf` corresponding to `1 ∈ riemannRochSpace B`, verify nonvanishing
  -- at `p₀`, then transport along `eLD.symm` to `L_D`.
  have h1_mem : (1 : C.functionField) ∈ riemannRochSpace
      (SchemeWeilDivisor.equivFunctionFieldDivisor hex hdim D) := by
    rw [hDB]
    exact one_mem_riemannRochSpace_iff.mpr hB0
  let s₀ : Γ(SchemeWeilDivisor.sheaf D, ⊤) :=
    (SchemeWeilDivisor.globalSectionsEquivRiemannRochSpace hex hdim D).symm ⟨1, h1_mem⟩
  have hs₀_val : Scheme.rationalFunctionsEquiv ⊤
      ((SchemeWeilDivisor.sheafι D).app ⊤ s₀) = (1 : C.functionField) := by
    have h1 := SchemeWeilDivisor.coe_globalSectionsEquivRiemannRochSpace_apply hex hdim D s₀
    dsimp only [s₀] at h1
    rw [LinearEquiv.apply_symm_apply] at h1
    exact h1.symm
  have hp₀_mem_sheaf : p₀ ∈ (SchemeWeilDivisor.sheaf D).nonvanishingLocus s₀ := by
    let E : SchemeWeilDivisor C := D - WeilDivisor.ofPoint y₀
    have hED : E + WeilDivisor.ofPoint y₀ = D := sub_add_cancel _ _
    have hord1 : C.ord ((1 : C.functionFieldˣ) : C.functionField) y₀ =
        WeilDivisor.coeff E y₀ + 1 := by
      simp [E, hDy₀]
    let φ : SchemeWeilDivisor.sheaf (E + WeilDivisor.ofPoint y₀) ⟶
        Scheme.skyscraperResidueField (y₀ : C) :=
      SchemeWeilDivisor.toSkyscraperResidueField (1 : C.functionFieldˣ) hord1
    let eED : SchemeWeilDivisor.sheaf D ≅
        SchemeWeilDivisor.sheaf (E + WeilDivisor.ofPoint y₀) :=
      eqToIso (congrArg SchemeWeilDivisor.sheaf hED.symm)
    have hι_gen : ∀ (D₁ D₂ : SchemeWeilDivisor C) (h : D₁ = D₂) (s : Γ(D₁.sheaf, ⊤)),
        (D₂.sheafι).app ⊤ ((eqToIso (congrArg SchemeWeilDivisor.sheaf h)).hom.app ⊤ s) =
          (D₁.sheafι).app ⊤ s := by
      rintro D₁ _ rfl s
      rfl
    have hι : (SchemeWeilDivisor.sheafι (E + WeilDivisor.ofPoint y₀)).app ⊤
        (eED.hom.app ⊤ s₀) = (SchemeWeilDivisor.sheafι D).app ⊤ s₀ :=
      hι_gen D (E + WeilDivisor.ofPoint y₀) hED.symm s₀
    have hne : (eED.hom ≫ φ).app ⊤ s₀ ≠ 0 := by
      intro h0
      have hres := SchemeWeilDivisor.skyscraperResidueFieldEquiv_toSkyscraperResidueField_app
        hord1 (Opens.mem_top (y₀ : C)) (eED.hom.app ⊤ s₀)
        (r := (1 : C.presheaf.stalk (y₀ : C))) (by
          rw [map_one, Units.val_one, one_mul, hι, hs₀_val])
      have hres0 : Scheme.skyscraperResidueFieldEquiv (y₀ : C) (Opens.mem_top (y₀ : C))
          (φ.app ⊤ (eED.hom.app ⊤ s₀)) = 0 := by
        change Scheme.skyscraperResidueFieldEquiv (y₀ : C) (Opens.mem_top (y₀ : C))
          ((eED.hom ≫ φ).app ⊤ s₀) = 0
        rw [h0, map_zero]
      rw [hres, map_one] at hres0
      exact one_ne_zero hres0
    exact mem_nonvanishingLocus_of_app_ne_zero (Opens.mem_top p₀) (eED.hom ≫ φ) s₀ hne
  let s_D : Γ(L_D.obj, ⊤) := eLD.inv.app ⊤ s₀
  have hp₀_mem : p₀ ∈ L_D.obj.nonvanishingLocus s_D := by
    change p₀ ∈ L_D.obj.nonvanishingLocus (eLD.symm.hom.app ⊤ s₀)
    rwa [Scheme.Modules.nonvanishingLocus_hom_app eLD.symm s₀]
  exact ⟨L_D, s_D, hsub1, hh0, hp₀_mem⟩

end TauCeti.AlgebraicGeometry.AbelianVariety
