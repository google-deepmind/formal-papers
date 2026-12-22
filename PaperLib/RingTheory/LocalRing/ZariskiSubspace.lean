module

public import PaperLib.RingTheory.LocalRing.KrullSubspace
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.SetTheory.Cardinal.ENat

import PaperLib.RingTheory.AdicCompletion.Dimension
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
import Mathlib.RingTheory.PowerSeries.Inverse
import TauCeti.RingTheory.AdicCompletion.Flat.Basic
import TauCeti.RingTheory.AdicCompletion.Noetherian
import TauCeti.RingTheory.AlgebraicIndependent.TranscendenceBasis
import TauCeti.RingTheory.KrullDimension.Fiber
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.RingTheory.KrullDimension.Polynomial
import TauCeti.RingTheory.KrullDimension.Quotient
import TauCeti.RingTheory.PowerSeries.Adic.Complete

/-!
# Analytic Irreducibility, Dimension Inequality, and Zariski's Subspace Theorem

This module develops analytic irreducibility for local rings, relative and residual transcendence
degrees for extensions of domains and local rings, the dimension inequality for finitely generated
algebras over Noetherian domains, and Zariski's subspace theorem, together with concrete
`[Nontrivial]` positive and sharpness witnesses (`PowerSeries ℚ ↪ (PowerSeries ℚ)[Y]_{(X, Y)}`
and the nodal cubic localization).

## Main declarations

- `IsLocalRing.IsAnalyticallyIrreducible`, `IsLocalRing.isAnalyticallyIrreducible_def`,
  `IsLocalRing.isAnalyticallyIrreducible_iff`, `IsLocalRing.IsAnalyticallyIrreducible.isDomain`,
  `IsLocalRing.isAnalyticallyIrreducible_of_isAdicComplete_of_isDomain`,
  `IsLocalRing.isAnalyticallyIrreducible_of_ringEquiv`,
  `IsLocalRing.isAnalyticallyIrreducible_congr`
- `IsLocalRing.relTrdeg`, `IsLocalRing.relTrdeg_def`, `IsLocalRing.relTrdeg_self`,
  `IsLocalRing.enatRelTrdeg`, `IsLocalRing.enatRelTrdeg_def`, `IsLocalRing.enatRelTrdeg_self`,
  `IsLocalRing.natRelTrdeg`, `IsLocalRing.natRelTrdeg_def`, `IsLocalRing.natRelTrdeg_self`,
  `IsLocalRing.HasFiniteRelTrdeg`, `IsLocalRing.hasFiniteRelTrdeg_def`,
  `IsLocalRing.hasFiniteRelTrdeg_iff`, `IsLocalRing.hasFiniteRelTrdeg_iff_enatRelTrdeg_lt_top`,
  `IsLocalRing.enatRelTrdeg_eq_natRelTrdeg`, `IsLocalRing.relTrdeg_eq_trdeg_fractionRing`
- `IsLocalRing.resTrdeg`, `IsLocalRing.resTrdeg_def`, `IsLocalRing.resTrdeg_self`,
  `IsLocalRing.resTrdeg_eq_trdeg_map`, `IsLocalRing.enatResTrdeg`, `IsLocalRing.enatResTrdeg_def`,
  `IsLocalRing.enatResTrdeg_self`, `IsLocalRing.natResTrdeg`, `IsLocalRing.natResTrdeg_def`,
  `IsLocalRing.natResTrdeg_self`, `IsLocalRing.enatResTrdeg_eq_natResTrdeg`,
  `IsLocalRing.fieldRange_residueField_map_subring`, `IsLocalRing.resTrdeg_subring_eq_trdeg_map`
- `Ideal.height_add_trdeg_quotient_le_of_finiteType`,
  `Ideal.height_add_trdeg_residueField_le_of_finiteType`,
  `IsLocalRing.ringKrullDim_localization_add_enatResTrdeg_le_of_finiteType`
- `IsLocalRing.isKrullSubspace_of_ringKrullDim_add_eq`,
  `IsLocalRing.isKrullSubspace_of_natKrullDim_add_eq`,
  `IsLocalRing.isKrullSubspace_subring_of_ringKrullDim_add_eq`
- `IsLocalRing.exists_nontrivial_isAnalyticallyIrreducible_and_isKrullSubspace_powerSeries_rat`,
  `IsLocalRing.exists_nontrivial_not_isAnalyticallyIrreducible_and_not_isKrullSubspace`

## References

* Osamu Fujino, *Log canonical inversion of adjunction*, arXiv:2308.03498 (2023) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

section PrivateHelpers

private lemma trdeg_eq_zero_of_surjective {R A : Type*} [CommRing R] [CommRing A] [Nontrivial R]
    [Algebra R A] (h : Function.Surjective (algebraMap R A)) : Algebra.trdeg R A = 0 := by
  have : Algebra.IsIntegral R A := Algebra.isIntegral_of_surjective h
  have : Algebra.IsAlgebraic R A := Algebra.IsIntegral.isAlgebraic
  exact trdeg_eq_zero

private lemma trdeg_eq_of_ringEquiv_left {R S A : Type*} [CommRing R] [CommRing S] [CommRing A]
    [Algebra R A] [Algebra S A] (e : R ≃+* S)
    (hcomm : (algebraMap S A).comp e.toRingHom = algebraMap R A) :
    Algebra.trdeg R A = Algebra.trdeg S A := by
  have hiff (s : Set A) : AlgebraicIndepOn R id s ↔ AlgebraicIndepOn S id s :=
    (algebraicIndependent_ringHom_iff_of_comp_eq e (RingHom.id A) Function.injective_id
      (RingHom.ext fun x ↦ RingHom.congr_fun hcomm x)).symm
  refine le_antisymm
    (ciSup_le' fun s ↦ le_ciSup_of_le Cardinal.bddAbove_of_small
      ⟨s.val, (hiff s.val).mp s.property⟩ le_rfl)
    (ciSup_le' fun s ↦ le_ciSup_of_le Cardinal.bddAbove_of_small
      ⟨s.val, (hiff s.val).mpr s.property⟩ le_rfl)

private lemma trdeg_toENat_eq_of_ringEquiv {R₁ R₂ S₁ S₂ : Type*} [CommRing R₁] [CommRing R₂]
    [CommRing S₁] [CommRing S₂] [Algebra R₁ R₂] [Algebra S₁ S₂] (e₁ : R₁ ≃+* S₁) (e₂ : R₂ ≃+* S₂)
    (hcomm : (algebraMap S₁ S₂).comp e₁.toRingHom = e₂.toRingHom.comp (algebraMap R₁ R₂)) :
    Cardinal.toENat (Algebra.trdeg R₁ R₂) = Cardinal.toENat (Algebra.trdeg S₁ S₂) := by
  let _ : Algebra R₁ S₂ := ((algebraMap S₁ S₂).comp e₁.toRingHom).toAlgebra
  have h1 :
      Cardinal.toENat (Algebra.trdeg R₁ R₂) = Cardinal.toENat (Algebra.trdeg R₁ S₂) := by
    let e₂' : R₂ ≃ₐ[R₁] S₂ :=
      AlgEquiv.ofCommutes e₂ fun r ↦ by
        change e₂ (algebraMap R₁ R₂ r) = algebraMap S₁ S₂ (e₁ r)
        exact (RingHom.congr_fun hcomm r).symm
    rw [← Cardinal.toENat_lift, e₂'.lift_trdeg_eq, Cardinal.toENat_lift]
  rw [h1, trdeg_eq_of_ringEquiv_left e₁ rfl]

private lemma quotient_algebraMap_injective_of_liesOver {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] (p : Ideal A) (P : Ideal B) [P.LiesOver p] :
    Function.Injective (algebraMap (A ⧸ p) (B ⧸ P)) := by
  rw [RingHom.injective_iff_ker_eq_bot, eq_bot_iff]
  intro z hz
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem]
  exact (Ideal.mem_of_liesOver P p a).mpr
    (Ideal.Quotient.eq_zero_iff_mem.mp (RingHom.mem_ker.mp hz))

private lemma adjoin_finset_top {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (s : Finset B) :
    ∃ t : Finset (Algebra.adjoin A (s : Set B)),
      t.card = s.card ∧ Algebra.adjoin A (t : Set (Algebra.adjoin A (s : Set B))) = ⊤ := by
  classical
  let C := Algebra.adjoin A (s : Set B)
  let f : {y : B // y ∈ s} → C := fun y ↦ ⟨y.val, Algebra.subset_adjoin y.property⟩
  have hf : Function.Injective f := fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : C → B) h)
  refine ⟨s.attach.image f, by rw [Finset.card_image_of_injective _ hf, Finset.card_attach], ?_⟩
  rw [eq_top_iff]
  rintro ⟨b, hb⟩ _
  refine Algebra.adjoin_induction (s := (s : Set B))
    (p := fun y hy ↦
      (⟨y, hy⟩ : C) ∈ Algebra.adjoin A ((s.attach.image f : Finset C) : Set C))
    (fun y hy ↦ Algebra.subset_adjoin (Finset.mem_coe.mpr
      (Finset.mem_image.mpr ⟨⟨y, hy⟩, Finset.mem_attach _ _, rfl⟩)))
    (fun a ↦ Subalgebra.algebraMap_mem _ a)
    (fun _ _ _ _ hu hv ↦ Subalgebra.add_mem _ hu hv)
    (fun _ _ _ _ hu hv ↦ Subalgebra.mul_mem _ hu hv) hb

end PrivateHelpers

namespace IsLocalRing

/-! ### 1. Analytic irreducibility -/

section AnalyticIrreducibility

/-- A local ring `R` is analytically irreducible if its maximal-ideal adic completion
`AdicCompletion (maximalIdeal R) R` is an integral domain. -/
def IsAnalyticallyIrreducible (R : Type*) [CommRing R] [IsLocalRing R] : Prop :=
  IsDomain (AdicCompletion (maximalIdeal R) R)

variable (R : Type*) [CommRing R] [IsLocalRing R]

/-- Definitional unfolding of `IsLocalRing.IsAnalyticallyIrreducible`. -/
lemma isAnalyticallyIrreducible_def :
    IsAnalyticallyIrreducible R = IsDomain (AdicCompletion (maximalIdeal R) R) := rfl

/-- Logical characterization of `IsLocalRing.IsAnalyticallyIrreducible`. -/
@[simp, grind =]
lemma isAnalyticallyIrreducible_iff :
    IsAnalyticallyIrreducible R ↔ IsDomain (AdicCompletion (maximalIdeal R) R) := Iff.rfl

variable {R}

/-- Every Noetherian analytically irreducible local ring is an integral domain. -/
theorem IsAnalyticallyIrreducible.isDomain [IsNoetherianRing R]
    (h : IsAnalyticallyIrreducible R) : IsDomain R := by
  have : IsDomain (AdicCompletion (maximalIdeal R) R) := h
  exact (AdicCompletion.of_injective (maximalIdeal R) R).isDomain
    (algebraMap R (AdicCompletion (maximalIdeal R) R))

/-- Every complete local integral domain is analytically irreducible. -/
theorem isAnalyticallyIrreducible_of_isAdicComplete_of_isDomain [IsDomain R]
    [IsAdicComplete (maximalIdeal R) R] : IsAnalyticallyIrreducible R := by
  let e : R ≃+* AdicCompletion (maximalIdeal R) R :=
    RingEquiv.ofBijective (algebraMap R (AdicCompletion (maximalIdeal R) R))
      (AdicCompletion.of_bijective (maximalIdeal R) R)
  exact e.symm.injective.isDomain e.symm.toRingHom

/-- Analytic irreducibility transfers along a ring equivalence between local rings. -/
theorem isAnalyticallyIrreducible_of_ringEquiv {S : Type*} [CommRing S] [IsLocalRing S]
    (e : R ≃+* S) (h : IsAnalyticallyIrreducible R) : IsAnalyticallyIrreducible S := by
  have : IsDomain (AdicCompletion (maximalIdeal R) R) := h
  let _ : Algebra R S := e.toRingHom.toAlgebra
  have : IsLocalHom (algebraMap R S) := IsLocalHom.of_surjective _ e.surjective
  let _ : Algebra S R := e.symm.toRingHom.toAlgebra
  have : IsLocalHom (algebraMap S R) := IsLocalHom.of_surjective _ e.symm.surjective
  have hinj : Function.Injective (adicCompletionMap S R) := by
    have hcomp : (adicCompletionMap R S).comp (adicCompletionMap S R) = RingHom.id _ := by
      refine RingHom.ext fun x ↦ AdicCompletion.ext_evalₐ fun n ↦ ?_
      obtain ⟨y, hy⟩ :=
        Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (maximalIdeal S) n x)
      rw [RingHom.comp_apply, evalₐ_adicCompletionMap, evalₐ_adicCompletionMap, ← hy,
        Ideal.quotientMap_mk, Ideal.quotientMap_mk, RingHom.id_apply]
      change Ideal.Quotient.mk (maximalIdeal S ^ n) (e (e.symm y)) = _
      rw [e.apply_symm_apply]
      exact hy
    exact Function.LeftInverse.injective (f := adicCompletionMap S R) (g := adicCompletionMap R S)
      (fun x ↦ congrArg (fun f ↦ f x) hcomp)
  exact hinj.isDomain (adicCompletionMap S R)

/-- Analytic irreducibility is preserved by ring equivalences between local rings. -/
theorem isAnalyticallyIrreducible_congr {S : Type*} [CommRing S] [IsLocalRing S]
    (e : R ≃+* S) : IsAnalyticallyIrreducible R ↔ IsAnalyticallyIrreducible S :=
  ⟨isAnalyticallyIrreducible_of_ringEquiv e, isAnalyticallyIrreducible_of_ringEquiv e.symm⟩

end AnalyticIrreducibility

/-! ### 2. Relative and residual transcendence degree -/

section RelTrdeg

variable (R₁ R₂ : Type*) [CommRing R₁] [CommRing R₂] [Algebra R₁ R₂]

/-- The relative transcendence degree of `R₂` over `R₁` (`Algebra.trdeg R₁ R₂`). -/
noncomputable def relTrdeg : Cardinal := Algebra.trdeg R₁ R₂

/-- Definitional unfolding of `IsLocalRing.relTrdeg`. -/
lemma relTrdeg_def : relTrdeg R₁ R₂ = Algebra.trdeg R₁ R₂ := rfl

/-- The relative transcendence degree of a ring over itself is zero. -/
@[simp]
lemma relTrdeg_self (R : Type*) [CommRing R] [Nontrivial R] : relTrdeg R R = 0 := trdeg_eq_zero

/-- The relative transcendence degree of `R₂` over `R₁` in `ℕ∞` (`⊤` when infinite). -/
noncomputable def enatRelTrdeg : ℕ∞ := Cardinal.toENat (relTrdeg R₁ R₂)

/-- Definitional unfolding of `IsLocalRing.enatRelTrdeg`. -/
lemma enatRelTrdeg_def : enatRelTrdeg R₁ R₂ = Cardinal.toENat (Algebra.trdeg R₁ R₂) := rfl

/-- The `ℕ∞`-valued relative transcendence degree of a ring over itself is zero. -/
@[simp]
lemma enatRelTrdeg_self (R : Type*) [CommRing R] [Nontrivial R] : enatRelTrdeg R R = 0 := by
  rw [enatRelTrdeg_def, trdeg_eq_zero, map_zero]

/-- The relative transcendence degree of `R₂` over `R₁` in `ℕ` (`0` when infinite). -/
noncomputable def natRelTrdeg : ℕ := (relTrdeg R₁ R₂).toNat

/-- Definitional unfolding of `IsLocalRing.natRelTrdeg`. -/
lemma natRelTrdeg_def : natRelTrdeg R₁ R₂ = (Algebra.trdeg R₁ R₂).toNat := rfl

/-- The `ℕ`-valued relative transcendence degree of a ring over itself is zero. -/
@[simp]
lemma natRelTrdeg_self (R : Type*) [CommRing R] [Nontrivial R] : natRelTrdeg R R = 0 := by
  rw [natRelTrdeg_def, trdeg_eq_zero, map_zero]

/-- `R₂` has finite relative transcendence degree over `R₁` (`Algebra.trdeg R₁ R₂ < ℵ₀`). -/
def HasFiniteRelTrdeg : Prop := Algebra.trdeg R₁ R₂ < Cardinal.aleph0

/-- Definitional unfolding of `IsLocalRing.HasFiniteRelTrdeg`. -/
lemma hasFiniteRelTrdeg_def :
    HasFiniteRelTrdeg R₁ R₂ = (Algebra.trdeg R₁ R₂ < Cardinal.aleph0) := rfl

/-- Logical characterization of `IsLocalRing.HasFiniteRelTrdeg`. -/
@[simp, grind =]
lemma hasFiniteRelTrdeg_iff :
    HasFiniteRelTrdeg R₁ R₂ ↔ Algebra.trdeg R₁ R₂ < Cardinal.aleph0 := Iff.rfl

/-- Finite relative transcendence degree is equivalent to `enatRelTrdeg R₁ R₂ < ⊤`. -/
lemma hasFiniteRelTrdeg_iff_enatRelTrdeg_lt_top :
    HasFiniteRelTrdeg R₁ R₂ ↔ enatRelTrdeg R₁ R₂ < ⊤ := by
  rw [hasFiniteRelTrdeg_iff, enatRelTrdeg_def, Cardinal.toENat_lt_top]

variable {R₁ R₂}

/-- Under `HasFiniteRelTrdeg R₁ R₂`, `enatRelTrdeg R₁ R₂` equals the coercion of
`natRelTrdeg R₁ R₂`. -/
lemma enatRelTrdeg_eq_natRelTrdeg (hfin : HasFiniteRelTrdeg R₁ R₂) :
    enatRelTrdeg R₁ R₂ = (natRelTrdeg R₁ R₂ : ℕ∞) := by
  rw [enatRelTrdeg_def, natRelTrdeg_def, Cardinal.toENat_eq_natCast]
  exact (Cardinal.cast_toNat_of_lt_aleph0 hfin).symm

/-- For an injective extension `R₁ → R₂` of integral domains, `relTrdeg R₁ R₂` coincides with
the transcendence degree of `FractionRing R₂` over `FractionRing R₁`. -/
theorem relTrdeg_eq_trdeg_fractionRing [IsDomain R₁] [IsDomain R₂]
    (hinj : Function.Injective (algebraMap R₁ R₂)) :
    relTrdeg R₁ R₂ =
      @Algebra.trdeg (FractionRing R₁) (FractionRing R₂) _ _
        (IsFractionRing.map (K := FractionRing R₁) (L := FractionRing R₂) hinj).toAlgebra := by
  let _ : Algebra (FractionRing R₁) (FractionRing R₂) :=
    (IsFractionRing.map (K := FractionRing R₁) (L := FractionRing R₂) hinj).toAlgebra
  have : IsScalarTower R₁ (FractionRing R₁) (FractionRing R₂) := by
    refine IsScalarTower.of_algebraMap_eq fun x ↦ ?_
    change algebraMap R₁ (FractionRing R₂) x =
      IsFractionRing.map (K := FractionRing R₁) (L := FractionRing R₂) hinj
        (algebraMap R₁ (FractionRing R₁) x)
    rw [IsFractionRing.map, IsLocalization.map_eq, IsScalarTower.algebraMap_apply R₁ R₂]
  have : FaithfulSMul R₁ R₂ := (faithfulSMul_iff_algebraMap_injective R₁ R₂).mpr hinj
  have : FaithfulSMul R₁ (FractionRing R₁) := (faithfulSMul_iff_algebraMap_injective _ _).mpr
    (IsFractionRing.injective R₁ (FractionRing R₁))
  have : FaithfulSMul R₂ (FractionRing R₂) := (faithfulSMul_iff_algebraMap_injective _ _).mpr
    (IsFractionRing.injective R₂ (FractionRing R₂))
  have : Algebra.IsAlgebraic R₁ (FractionRing R₁) :=
    IsLocalization.isAlgebraic (FractionRing R₁) (nonZeroDivisors R₁)
  have : Algebra.IsAlgebraic R₂ (FractionRing R₂) :=
    IsLocalization.isAlgebraic (FractionRing R₂) (nonZeroDivisors R₂)
  rw [relTrdeg_def, TauCeti.trdeg_eq_of_isAlgebraic_base (R := R₁) (S := FractionRing R₁)]
  have hadd := trdeg_add_eq R₁ R₂ (A := FractionRing R₂)
  rw [trdeg_eq_zero (R := R₂) (A := FractionRing R₂), add_zero] at hadd
  exact hadd

end RelTrdeg

section ResTrdeg

variable (R₁ R₂ : Type*) [CommRing R₁] [CommRing R₂] [IsLocalRing R₁] [IsLocalRing R₂]
  [Algebra R₁ R₂] [IsLocalHom (algebraMap R₁ R₂)]

/-- The residual transcendence degree of a local algebra `R₁ → R₂` as a cardinal: the
transcendence degree of `ResidueField R₂` over `ResidueField R₁`. -/
noncomputable def resTrdeg : Cardinal := Algebra.trdeg (ResidueField R₁) (ResidueField R₂)

/-- Definitional unfolding of `IsLocalRing.resTrdeg`. -/
lemma resTrdeg_def :
    resTrdeg R₁ R₂ = Algebra.trdeg (ResidueField R₁) (ResidueField R₂) := rfl

/-- The residual transcendence degree of a local ring over itself is zero. -/
@[simp]
lemma resTrdeg_self (R : Type*) [CommRing R] [IsLocalRing R] : resTrdeg R R = 0 :=
  @trdeg_eq_zero_of_surjective (ResidueField R) (ResidueField R) _ _ _ ResidueField.instAlgebra
    fun x ↦ by
      obtain ⟨a, rfl⟩ := residue_surjective x
      exact ⟨residue R a, ResidueField.algebraMap_residue a⟩

/-- `resTrdeg R₁ R₂` coincides with the transcendence degree computed using the algebra
structure induced directly by `ResidueField.map (algebraMap R₁ R₂)`. -/
lemma resTrdeg_eq_trdeg_map :
    resTrdeg R₁ R₂ =
      @Algebra.trdeg (ResidueField R₁) (ResidueField R₂) _ _
        (ResidueField.map (algebraMap R₁ R₂)).toAlgebra := by
  let alg₂ : Algebra (ResidueField R₁) (ResidueField R₂) :=
    (ResidueField.map (algebraMap R₁ R₂)).toAlgebra
  have hcomp :
      (@algebraMap (ResidueField R₁) (ResidueField R₂) _ _ alg₂).comp
          (RingEquiv.refl (ResidueField R₁)).toRingHom =
        algebraMap (ResidueField R₁) (ResidueField R₂) := by
    refine RingHom.ext fun x ↦ ?_
    obtain ⟨a, rfl⟩ := residue_surjective x
    change ResidueField.map (algebraMap R₁ R₂) (residue R₁ a) = _
    rw [ResidueField.map_residue]
    rfl
  exact @trdeg_eq_of_ringEquiv_left (ResidueField R₁) (ResidueField R₁) (ResidueField R₂)
    _ _ _ _ alg₂ (RingEquiv.refl _) hcomp

/-- The residual transcendence degree of `R₁ → R₂` in `ℕ∞` (`⊤` when infinite). -/
noncomputable def enatResTrdeg : ℕ∞ := Cardinal.toENat (resTrdeg R₁ R₂)

/-- Definitional unfolding of `IsLocalRing.enatResTrdeg`. -/
lemma enatResTrdeg_def :
    enatResTrdeg R₁ R₂ =
      Cardinal.toENat (Algebra.trdeg (ResidueField R₁) (ResidueField R₂)) := rfl

/-- The `ℕ∞`-valued residual transcendence degree of a local ring over itself is zero. -/
@[simp]
lemma enatResTrdeg_self (R : Type*) [CommRing R] [IsLocalRing R] : enatResTrdeg R R = 0 := by
  rw [enatResTrdeg, resTrdeg_self, map_zero]

/-- The residual transcendence degree of `R₁ → R₂` in `ℕ` (`0` when infinite). -/
noncomputable def natResTrdeg : ℕ := (resTrdeg R₁ R₂).toNat

/-- Definitional unfolding of `IsLocalRing.natResTrdeg`. -/
lemma natResTrdeg_def :
    natResTrdeg R₁ R₂ = (Algebra.trdeg (ResidueField R₁) (ResidueField R₂)).toNat := rfl

/-- The `ℕ`-valued residual transcendence degree of a local ring over itself is zero. -/
@[simp]
lemma natResTrdeg_self (R : Type*) [CommRing R] [IsLocalRing R] : natResTrdeg R R = 0 := by
  rw [natResTrdeg, resTrdeg_self, map_zero]

variable {R₁ R₂}

/-- Under `resTrdeg R₁ R₂ < ℵ₀`, `enatResTrdeg R₁ R₂` equals `(natResTrdeg R₁ R₂ : ℕ∞)`. -/
lemma enatResTrdeg_eq_natResTrdeg (hfin : resTrdeg R₁ R₂ < Cardinal.aleph0) :
    enatResTrdeg R₁ R₂ = (natResTrdeg R₁ R₂ : ℕ∞) := by
  rw [enatResTrdeg_def, natResTrdeg_def, Cardinal.toENat_eq_natCast]
  exact (Cardinal.cast_toNat_of_lt_aleph0 hfin).symm

end ResTrdeg

section ResTrdegSubring

variable {R₂ : Type*} [CommRing R₂] [IsLocalRing R₂]

/-- For a local subring `R₁ : Subring R₂` with local inclusion, the image subfield of
`ResidueField.map (algebraMap R₁ R₂)` inside `ResidueField R₂` has underlying subring equal to
`R₁.map (residue R₂)`. -/
theorem fieldRange_residueField_map_subring (R₁ : Subring R₂) [IsLocalRing R₁]
    [IsLocalHom (algebraMap R₁ R₂)] :
    (ResidueField.map (algebraMap R₁ R₂)).fieldRange.toSubring = R₁.map (residue R₂) := by
  ext y
  simp only [Subfield.mem_toSubring, RingHom.mem_fieldRange, Subring.mem_map]
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨a, rfl⟩ := residue_surjective x
    exact ⟨a.val, a.property, (ResidueField.map_residue (algebraMap R₁ R₂) a).symm⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨residue R₁ ⟨r, hr⟩, ResidueField.map_residue (algebraMap R₁ R₂) ⟨r, hr⟩⟩

/-- For a local subring `R₁ : Subring R₂` with local inclusion, `resTrdeg R₁ R₂` equals the
transcendence degree of `ResidueField R₂` over the image subring `R₁.map (residue R₂)`. -/
theorem resTrdeg_subring_eq_trdeg_map (R₁ : Subring R₂) [IsLocalRing R₁]
    [IsLocalHom (algebraMap R₁ R₂)] :
    resTrdeg R₁ R₂ = Algebra.trdeg (R₁.map (residue R₂)) (ResidueField R₂) := by
  let f : ResidueField R₁ →+* R₁.map (residue R₂) :=
    (ResidueField.map (algebraMap R₁ R₂)).codRestrict (R₁.map (residue R₂)) fun x ↦ by
      rw [← fieldRange_residueField_map_subring R₁]
      exact ⟨x, rfl⟩
  have hf_bij : Function.Bijective f := by
    refine ⟨fun _ _ h ↦ (ResidueField.map _).injective (congrArg Subtype.val h),
      fun ⟨y, hy⟩ ↦ ?_⟩
    rw [← fieldRange_residueField_map_subring R₁] at hy
    obtain ⟨x, hx⟩ := hy
    exact ⟨x, Subtype.ext hx⟩
  let e : ResidueField R₁ ≃+* R₁.map (residue R₂) := RingEquiv.ofBijective f hf_bij
  refine trdeg_eq_of_ringEquiv_left e (RingHom.ext fun x ↦ ?_)
  obtain ⟨a, rfl⟩ := residue_surjective x
  change ResidueField.map (algebraMap R₁ R₂) (residue R₁ a) = _
  rw [ResidueField.map_residue, ResidueField.algebraMap_residue]

end ResTrdegSubring

end IsLocalRing

/-! ### 3. Dimension inequality for finitely generated algebras over Noetherian domains -/

section DimensionInequality

private lemma height_add_trdeg_quotient_le_of_surjective_aeval {A B : Type*}
    [CommRing A] [CommRing B] [IsNoetherianRing A] [IsDomain A]
    [Algebra A B] {x : B} (hsurj : Function.Surjective (Polynomial.aeval (R := A) x))
    (p : Ideal A) [p.IsPrime] (P : Ideal B) [P.IsPrime] [P.LiesOver p] :
    P.height + Cardinal.toENat (Algebra.trdeg (A ⧸ p) (B ⧸ P)) ≤
      p.height + Cardinal.toENat (Algebra.trdeg A B) := by
  let φ : Polynomial A →ₐ[A] B := Polynomial.aeval x
  let K : Ideal (Polynomial A) := RingHom.ker φ.toRingHom
  let Ptilde : Ideal (Polynomial A) := P.comap φ.toRingHom
  have hKP : K ≤ Ptilde := fun f hf ↦ by
    have h0 : φ f = 0 := RingHom.mem_ker.mp hf; change φ f ∈ P; rw [h0]; exact P.zero_mem
  have : Ptilde.IsPrime := Ideal.IsPrime.comap φ.toRingHom
  have : Ptilde.LiesOver p := ⟨by
    change p = Ptilde.comap Polynomial.C
    rw [Ideal.comap_comap, show φ.toRingHom.comp Polynomial.C = algebraMap A B from
      RingHom.ext (Polynomial.aeval_C x)]
    exact P.over_def p⟩
  let Q : Ideal (Polynomial A) := p.map (algebraMap A (Polynomial A))
  have hQP : Q ≤ Ptilde := Ideal.map_le_iff_le_comap.mpr (Ptilde.over_def p).le
  have : Nontrivial (Polynomial A ⧸ Q) :=
    Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top Ideal.IsPrime.ne_top' hQP)
  have hPtilde_ht : Ptilde.height = p.height + (Ptilde.map (Ideal.Quotient.mk Q)).height :=
    Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown p Ptilde
  have hQ_ht_le : (Ptilde.map (Ideal.Quotient.mk Q)).height ≤ 1 := by
    have hfib := Ideal.height_map_quotientMk_le_ringKrullDim_fiber p Ptilde
    have hdim : ringKrullDim (p.Fiber (Polynomial A)) = 1 := by
      rw [ringKrullDim_eq_of_ringEquiv (polyEquivTensor A p.ResidueField).symm.toRingEquiv,
        Polynomial.ringKrullDim_of_isNoetherianRing,
        ringKrullDim_eq_zero_of_field (F := p.ResidueField), zero_add]
    rw [hdim] at hfib; exact WithBot.coe_le_coe.mp hfib
  have hsq : (algebraMap (A ⧸ p) (B ⧸ P)).comp (Ideal.Quotient.mk p) =
      (Ideal.Quotient.mk P).comp (algebraMap A B) := RingHom.ext fun _ ↦ rfl
  have heval (g : Polynomial A) :
      Polynomial.aeval (R := A ⧸ p) (Ideal.Quotient.mk P x) (g.map (Ideal.Quotient.mk p)) =
        Ideal.Quotient.mk P (φ g) := by
    change Polynomial.eval₂ (algebraMap (A ⧸ p) (B ⧸ P)) (Ideal.Quotient.mk P x)
        (g.map (Ideal.Quotient.mk p)) = Ideal.Quotient.mk P (Polynomial.aeval x g)
    rw [Polynomial.eval₂_map, Polynomial.aeval_def, hsq, ← Polynomial.hom_eval₂]
  have htrdeg_bound :
      Ptilde.height + Cardinal.toENat (Algebra.trdeg (A ⧸ p) (B ⧸ P)) ≤ p.height + 1 := by
    rcases eq_or_lt_of_le hQP with hQeq | hQlt
    · rw [hPtilde_ht, ← hQeq, Ideal.map_quotient_self, Ideal.height_bot, add_zero]
      gcongr
      let ψ : Polynomial (A ⧸ p) →ₐ[A ⧸ p] B ⧸ P := Polynomial.aeval (Ideal.Quotient.mk P x)
      have hψ_surj : Function.Surjective ψ := fun y ↦ by
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y; obtain ⟨f, rfl⟩ := hsurj b
        exact ⟨f.map (Ideal.Quotient.mk p), heval f⟩
      have hmono := OrderHomClass.mono Cardinal.toENat (lift_trdeg_le_of_surjective ψ hψ_surj)
      rw [Cardinal.toENat_lift, Cardinal.toENat_lift, Polynomial.trdeg_of_isDomain, map_one]
        at hmono
      exact hmono
    · obtain ⟨f, hfP, hfQ⟩ := exists_mem_notMem_of_lt hQlt
      have hf_ne : f.map (Ideal.Quotient.mk p) ≠ 0 := fun h0 ↦ hfQ <| by
        rw [f.as_sum_range_C_mul_X_pow]
        refine Ideal.sum_mem _ fun n _ ↦ Ideal.mul_mem_right _ _ ?_
        have hc : (f.map (Ideal.Quotient.mk p)).coeff n = 0 := by rw [h0]; simp
        rw [Polynomial.coeff_map] at hc
        exact Ideal.mem_map_of_mem _ (Ideal.Quotient.eq_zero_iff_mem.mp hc)
      have hx_alg : IsAlgebraic (A ⧸ p) (Ideal.Quotient.mk P x) :=
        ⟨f.map (Ideal.Quotient.mk p), hf_ne, by
          simpa [Polynomial.aeval_def] using
            (heval f).trans (Ideal.Quotient.eq_zero_iff_mem.mpr hfP)⟩
      have hB_alg : Algebra.IsAlgebraic (A ⧸ p) (B ⧸ P) := ⟨fun y ↦ by
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y; obtain ⟨g, rfl⟩ := hsurj b
        have hmem : Ideal.Quotient.mk P (φ g) ∈
            Algebra.adjoin (A ⧸ p) ({Ideal.Quotient.mk P x} : Set (B ⧸ P)) := by
          rw [Algebra.adjoin_singleton_eq_range_aeval]
          exact ⟨g.map (Ideal.Quotient.mk p), heval g⟩
        have halg_adj : Algebra.IsAlgebraic (A ⧸ p)
            (Algebra.adjoin (A ⧸ p) ({Ideal.Quotient.mk P x} : Set (B ⧸ P))) := by
          rw [← Subalgebra.isAlgebraic_iff, Algebra.isAlgebraic_adjoin_iff]
          rintro _ rfl; exact hx_alg
        exact (halg_adj.isAlgebraic ⟨_, hmem⟩).algHom (Subalgebra.val _)⟩
      rw [trdeg_eq_zero, map_zero, add_zero, hPtilde_ht]
      exact add_le_add_right hQ_ht_le p.height
  have hP_ht : P.height = (Ptilde.map (Ideal.Quotient.mk K)).height := by
    let e : (Polynomial A ⧸ K) ≃+* B :=
      (Ideal.quotientKerAlgEquivOfSurjective hsurj).toRingEquiv
    have hmap_eq : P.comap e = Ptilde.map (Ideal.Quotient.mk K) := by
      have hcomap : (P.comap e).comap (Ideal.Quotient.mk K) = Ptilde := Ideal.ext fun _ ↦ Iff.rfl
      rw [← hcomap, Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective]
    rw [← RingEquiv.height_comap e P, hmap_eq]
  rcases eq_or_ne K ⊥ with hK | hK
  · have hφ_inj : Function.Injective φ := (RingHom.injective_iff_ker_eq_bot φ.toRingHom).mpr hK
    let e : Polynomial A ≃ₐ[A] B := AlgEquiv.ofBijective φ ⟨hφ_inj, hsurj⟩
    have hP_eq : P.height = Ptilde.height := by rw [← RingEquiv.height_comap e.toRingEquiv P]; rfl
    have htrdeg_B : Cardinal.toENat (Algebra.trdeg A B) = 1 := by
      have h := congrArg Cardinal.toENat e.lift_trdeg_eq
      rw [Cardinal.toENat_lift, Cardinal.toENat_lift, Polynomial.trdeg_of_isDomain, map_one] at h
      exact h.symm
    rw [hP_eq, htrdeg_B]; exact htrdeg_bound
  · have hdrop : P.height + 1 ≤ Ptilde.height := by
      rw [hP_ht]
      refine Ideal.height_map_quotientMk_add_one_le hKP fun m hm hKm ↦ ?_
      rw [IsDomain.minimalPrimes_eq_singleton_bot, Set.mem_singleton_iff] at hm
      exact hK (le_bot_iff.mp (hm ▸ hKm))
    have hstep : (P.height + Cardinal.toENat (Algebra.trdeg (A ⧸ p) (B ⧸ P))) + 1 ≤
        p.height + 1 := by
      calc (P.height + Cardinal.toENat (Algebra.trdeg (A ⧸ p) (B ⧸ P))) + 1
          = (P.height + 1) + Cardinal.toENat (Algebra.trdeg (A ⧸ p) (B ⧸ P)) := add_right_comm ..
        _ ≤ Ptilde.height + Cardinal.toENat (Algebra.trdeg (A ⧸ p) (B ⧸ P)) :=
            add_le_add_left hdrop _
        _ ≤ p.height + 1 := htrdeg_bound
    have hcancel : P.height + Cardinal.toENat (Algebra.trdeg (A ⧸ p) (B ⧸ P)) ≤ p.height :=
      (WithTop.add_le_add_iff_right (by simp : (1 : ℕ∞) ≠ ⊤)).mp hstep
    exact hcancel.trans le_self_add

private lemma height_add_trdeg_quotient_le_of_adjoin_finset {n : ℕ} :
    ∀ {A B : Type*} [CommRing A] [CommRing B] [IsNoetherianRing A] [IsDomain A] [IsDomain B]
      [Algebra A B] (_ : Function.Injective (algebraMap A B))
      (s : Finset B) (_ : s.card = n) (_ : Algebra.adjoin A (s : Set B) = ⊤)
      (p : Ideal A) [p.IsPrime] (P : Ideal B) [P.IsPrime] [P.LiesOver p],
      P.height + Cardinal.toENat (Algebra.trdeg (A ⧸ p) (B ⧸ P)) ≤
        p.height + Cardinal.toENat (Algebra.trdeg A B) := by
  induction n with
  | zero =>
    intro A B _ _ _ _ _ _ hinj s hcard hadj p _ P _ _
    have hs : s = ∅ := Finset.card_eq_zero.mp hcard
    subst hs; rw [Finset.coe_empty, Algebra.adjoin_empty] at hadj
    have hsurj : Function.Surjective (algebraMap A B) := fun b ↦
      Algebra.mem_bot.mp (hadj.symm ▸ (trivial : b ∈ (⊤ : Subalgebra A B)))
    let e : A ≃+* B := RingEquiv.ofBijective (algebraMap A B) ⟨hinj, hsurj⟩
    have hht : P.height = p.height := by
      rw [P.over_def p]; exact (RingEquiv.height_comap e P).symm
    have htr : Algebra.trdeg (A ⧸ p) (B ⧸ P) = 0 :=
      trdeg_eq_zero_of_surjective fun y ↦ by
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
        obtain ⟨a, rfl⟩ := hsurj b
        exact ⟨Ideal.Quotient.mk p a, rfl⟩
    rw [hht, htr, map_zero, add_zero]
    exact le_self_add
  | succ n ih =>
    intro A B _ _ _ _ _ _ hinj s hcard hadj p _ P _ _
    classical
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
    let s' : Finset B := s.erase x
    have hs'_card : s'.card = n := by rw [Finset.card_erase_of_mem hx, hcard]; omega
    let C : Subalgebra A B := Algebra.adjoin A (s' : Set B)
    have hAC_inj : Function.Injective (algebraMap A C) :=
      Function.Injective.of_comp (f := C.val) hinj
    have : FaithfulSMul A C := (faithfulSMul_iff_algebraMap_injective A C).mpr hAC_inj
    have : FaithfulSMul C B := (faithfulSMul_iff_algebraMap_injective C B).mpr Subtype.val_injective
    obtain ⟨t, ht_card, ht_adj⟩ := adjoin_finset_top (A := A) s'
    have : Algebra.FiniteType A C := ⟨⟨t, ht_adj⟩⟩
    have : IsNoetherianRing C := Algebra.FiniteType.isNoetherianRing A C
    let q : Ideal C := P.under C
    have : q.IsPrime := Ideal.IsPrime.under C P
    have : q.LiesOver p := ⟨by rw [Ideal.under_under, P.over_def p]⟩
    have hIH := ih hAC_inj t (ht_card.trans hs'_card) ht_adj p q
    have hCB_surj : Function.Surjective (Polynomial.aeval (R := C) x) := by
      rw [← AlgHom.range_eq_top, ← Algebra.adjoin_singleton_eq_range_aeval, eq_top_iff]
      intro b _
      have hb : b ∈ Algebra.adjoin A (insert x (s' : Set B)) := by
        have hss : (s : Set B) = insert x (s' : Set B) := by
          ext y; simp only [s', Finset.mem_coe, Set.mem_insert_iff, Finset.mem_erase]
          exact ⟨fun hy ↦ by by_cases h : y = x <;> tauto,
            fun hy ↦ by rcases hy with rfl | ⟨_, hy⟩ <;> assumption⟩
        rw [← hss, hadj]; trivial
      exact Algebra.adjoin_induction
        (by rintro y (rfl | hy)
            · exact Algebra.subset_adjoin (Set.mem_singleton y)
            · exact Subalgebra.algebraMap_mem _ (⟨y, Algebra.subset_adjoin hy⟩ : C))
        (fun a ↦ Subalgebra.algebraMap_mem _ (algebraMap A C a))
        (fun _ _ _ _ hu hv ↦ Subalgebra.add_mem _ hu hv)
        (fun _ _ _ _ hu hv ↦ Subalgebra.mul_mem _ hu hv) hb
    have hStep := height_add_trdeg_quotient_le_of_surjective_aeval hCB_surj q P
    have : FaithfulSMul (A ⧸ p) (C ⧸ q) :=
      (faithfulSMul_iff_algebraMap_injective _ _).mpr
        (quotient_algebraMap_injective_of_liesOver p q)
    have : FaithfulSMul (C ⧸ q) (B ⧸ P) :=
      (faithfulSMul_iff_algebraMap_injective _ _).mpr
        (quotient_algebraMap_injective_of_liesOver q P)
    have : IsScalarTower (A ⧸ p) (C ⧸ q) (B ⧸ P) := IsScalarTower.of_algebraMap_eq fun z ↦ by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z; rfl
    have htr_base :
        Cardinal.toENat (Algebra.trdeg A C) + Cardinal.toENat (Algebra.trdeg C B) =
          Cardinal.toENat (Algebra.trdeg A B) := by
      simpa only [map_add, Cardinal.toENat_lift] using
        congrArg Cardinal.toENat (lift_trdeg_add_eq A C B)
    have htr_quot :
        Cardinal.toENat (Algebra.trdeg (A ⧸ p) (C ⧸ q)) +
          Cardinal.toENat (Algebra.trdeg (C ⧸ q) (B ⧸ P)) =
          Cardinal.toENat (Algebra.trdeg (A ⧸ p) (B ⧸ P)) := by
      simpa only [map_add, Cardinal.toENat_lift] using
        congrArg Cardinal.toENat (lift_trdeg_add_eq (A ⧸ p) (C ⧸ q) (B ⧸ P))
    have hsum : (P.height + Cardinal.toENat (Algebra.trdeg (A ⧸ p) (B ⧸ P))) + q.height ≤
        (p.height + Cardinal.toENat (Algebra.trdeg A B)) + q.height := by
      calc (P.height + Cardinal.toENat (Algebra.trdeg (A ⧸ p) (B ⧸ P))) + q.height
          = (P.height + Cardinal.toENat (Algebra.trdeg (C ⧸ q) (B ⧸ P))) +
              (q.height + Cardinal.toENat (Algebra.trdeg (A ⧸ p) (C ⧸ q))) := by
            rw [← htr_quot]; ac_rfl
        _ ≤ (q.height + Cardinal.toENat (Algebra.trdeg C B)) +
              (p.height + Cardinal.toENat (Algebra.trdeg A C)) := add_le_add hStep hIH
        _ = (p.height + Cardinal.toENat (Algebra.trdeg A B)) + q.height := by
            rw [← htr_base]; ac_rfl
    exact (WithTop.add_le_add_iff_right (q.height_ne_top Ideal.IsPrime.ne_top')).mp hsum

namespace Ideal

/-- **Dimension inequality (quotient form)** for finitely generated algebras over Noetherian
domains: if `A → B` is an injective finite-type algebra of integral domains with `A` Noetherian
and `P` is a prime ideal of `B` lying over `p` of `A`, then
`P.height + toENat (trdeg (A ⧸ p) (B ⧸ P)) ≤ p.height + toENat (trdeg A B)`. -/
theorem height_add_trdeg_quotient_le_of_finiteType {A B : Type*} [CommRing A] [CommRing B]
    [IsNoetherianRing A] [IsDomain A] [IsDomain B] [Algebra A B] [Algebra.FiniteType A B]
    (hinj : Function.Injective (algebraMap A B))
    (p : Ideal A) [p.IsPrime] (P : Ideal B) [P.IsPrime] [P.LiesOver p] :
    P.height + Cardinal.toENat (Algebra.trdeg (A ⧸ p) (B ⧸ P)) ≤
      p.height + Cardinal.toENat (Algebra.trdeg A B) := by
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := A) (A := B)
  exact height_add_trdeg_quotient_le_of_adjoin_finset hinj s rfl hs p P

/-- **Dimension inequality** for finitely generated algebras over Noetherian domains: if `A → B`
is an injective finite-type algebra of integral domains with `A` Noetherian and `P` is a prime
ideal of `B` lying over `p` of `A`, then
`P.height + toENat (trdeg p.ResidueField P.ResidueField) ≤ p.height + toENat (trdeg A B)`. -/
theorem height_add_trdeg_residueField_le_of_finiteType {A B : Type*} [CommRing A] [CommRing B]
    [IsNoetherianRing A] [IsDomain A] [IsDomain B] [Algebra A B] [Algebra.FiniteType A B]
    (hinj : Function.Injective (algebraMap A B))
    (p : Ideal A) [p.IsPrime] (P : Ideal B) [P.IsPrime] [P.LiesOver p]
    [Algebra (Localization.AtPrime p) (Localization.AtPrime P)]
    [IsScalarTower A (Localization.AtPrime p) (Localization.AtPrime P)] :
    P.height + Cardinal.toENat (Algebra.trdeg p.ResidueField P.ResidueField) ≤
      p.height + Cardinal.toENat (Algebra.trdeg A B) := by
  have htr : Cardinal.toENat (Algebra.trdeg p.ResidueField P.ResidueField) =
      Cardinal.toENat (Algebra.trdeg (A ⧸ p) (B ⧸ P)) := by
    have : FaithfulSMul (A ⧸ p) (B ⧸ P) :=
      (faithfulSMul_iff_algebraMap_injective _ _).mpr
        (quotient_algebraMap_injective_of_liesOver p P)
    have : FaithfulSMul (A ⧸ p) p.ResidueField :=
      (faithfulSMul_iff_algebraMap_injective _ _).mpr p.injective_algebraMap_quotient_residueField
    have : FaithfulSMul (B ⧸ P) P.ResidueField :=
      (faithfulSMul_iff_algebraMap_injective _ _).mpr P.injective_algebraMap_quotient_residueField
    have : Algebra.IsAlgebraic (A ⧸ p) p.ResidueField :=
      IsLocalization.isAlgebraic p.ResidueField (nonZeroDivisors (A ⧸ p))
    have : Algebra.IsAlgebraic (B ⧸ P) P.ResidueField :=
      IsLocalization.isAlgebraic P.ResidueField (nonZeroDivisors (B ⧸ P))
    let algQ : Algebra (A ⧸ p) P.ResidueField :=
      ((algebraMap (B ⧸ P) P.ResidueField).comp (algebraMap (A ⧸ p) (B ⧸ P))).toAlgebra
    have : @IsScalarTower (A ⧸ p) (B ⧸ P) P.ResidueField _ _ algQ.toSMul := by
      let _ := algQ; exact IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have : @IsScalarTower (A ⧸ p) p.ResidueField P.ResidueField _ _ algQ.toSMul := by
      let _ := algQ
      refine IsScalarTower.of_algebraMap_eq fun z ↦ ?_
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
      change algebraMap (B ⧸ P) P.ResidueField (algebraMap (A ⧸ p) (B ⧸ P) (Ideal.Quotient.mk p a))
        = algebraMap p.ResidueField P.ResidueField (algebraMap (A ⧸ p) p.ResidueField
          (Ideal.Quotient.mk p a))
      rw [Ideal.algebraMap_quotient_residueField_mk,
        IsScalarTower.algebraMap_apply A (Localization.AtPrime p) p.ResidueField,
        IsLocalRing.ResidueField.algebraMap_eq, IsLocalRing.ResidueField.algebraMap_residue,
        ← IsScalarTower.algebraMap_apply A (Localization.AtPrime p) (Localization.AtPrime P),
        IsScalarTower.algebraMap_apply A B (Localization.AtPrime P)]
      rfl
    let _ := algQ
    rw [TauCeti.trdeg_eq_of_isAlgebraic_base (R := A ⧸ p) (S := p.ResidueField)]
    have hadd := congrArg Cardinal.toENat (lift_trdeg_add_eq (A ⧸ p) (B ⧸ P) P.ResidueField)
    rw [trdeg_eq_zero (R := B ⧸ P) (A := P.ResidueField), Cardinal.lift_zero, add_zero,
      Cardinal.toENat_lift, Cardinal.toENat_lift] at hadd
    exact hadd.symm
  rw [htr]
  exact height_add_trdeg_quotient_le_of_finiteType hinj p P

end Ideal

namespace IsLocalRing

/-- Local form of the dimension inequality: for a Noetherian local domain `R₁`, an injective
finite-type domain `B` over `R₁`, and a prime `P` of `B` lying over `maximalIdeal R₁`,
`ringKrullDim (Localization.AtPrime P) + enatResTrdeg R₁ (Localization.AtPrime P) ≤
ringKrullDim R₁ + enatRelTrdeg R₁ B`. -/
theorem ringKrullDim_localization_add_enatResTrdeg_le_of_finiteType {R₁ B : Type*}
    [CommRing R₁] [CommRing B] [IsLocalRing R₁] [IsNoetherianRing R₁] [IsDomain R₁] [IsDomain B]
    [Algebra R₁ B] [Algebra.FiniteType R₁ B] (hinj : Function.Injective (algebraMap R₁ B))
    (P : Ideal B) [P.IsPrime] [P.LiesOver (maximalIdeal R₁)]
    [IsLocalHom (algebraMap R₁ (Localization.AtPrime P))] :
    ringKrullDim (Localization.AtPrime P) +
        (enatResTrdeg R₁ (Localization.AtPrime P) : WithBot ℕ∞) ≤
      ringKrullDim R₁ + (enatRelTrdeg R₁ B : WithBot ℕ∞) := by
  let _ := Localization.AtPrime.algebraOfLiesOver (maximalIdeal R₁) P
  have hineq := Ideal.height_add_trdeg_residueField_le_of_finiteType hinj (maximalIdeal R₁) P
  let e : R₁ ≃+* Localization.AtPrime (maximalIdeal R₁) :=
    (IsLocalization.atUnits R₁ (maximalIdeal R₁).primeCompl
      fun _ hx ↦ notMem_maximalIdeal.mp hx).toRingEquiv
  have : IsLocalHom e.toRingHom := IsLocalHom.of_surjective _ e.surjective
  have hres : Cardinal.toENat (Algebra.trdeg (maximalIdeal R₁).ResidueField P.ResidueField) =
      enatResTrdeg R₁ (Localization.AtPrime P) := by
    rw [enatResTrdeg_def]
    refine (trdeg_toENat_eq_of_ringEquiv (ResidueField.mapEquiv e) (RingEquiv.refl _)
      (RingHom.ext fun x ↦ ?_)).symm
    obtain ⟨a, rfl⟩ := residue_surjective x
    change algebraMap (maximalIdeal R₁).ResidueField P.ResidueField
        (ResidueField.map e.toRingHom (residue R₁ a)) =
      algebraMap (ResidueField R₁) (ResidueField (Localization.AtPrime P)) (residue R₁ a)
    rw [ResidueField.map_residue, ResidueField.algebraMap_residue, ResidueField.algebraMap_residue]
    change residue (Localization.AtPrime P)
        (Localization.localRingHom (maximalIdeal R₁) P (algebraMap R₁ B) (P.over_def _)
          (algebraMap R₁ (Localization.AtPrime (maximalIdeal R₁)) a)) =
      residue (Localization.AtPrime P) (algebraMap R₁ (Localization.AtPrime P) a)
    rw [Localization.localRingHom_to_map, ← IsScalarTower.algebraMap_apply R₁ B]
  rw [hres] at hineq
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height P, ← maximalIdeal_height_eq_ringKrullDim,
    ← WithBot.coe_add, ← WithBot.coe_add, WithBot.coe_le_coe]
  exact hineq

end IsLocalRing

end DimensionInequality

/-! ### 4. Zariski's subspace theorem -/

namespace IsLocalRing

section ZariskiSubspaceHelpers

private lemma ringKrullDim_le_of_map_maximalIdeal_eq {A D : Type*} [CommRing A] [CommRing D]
    [IsLocalRing A] [IsLocalRing D] [IsNoetherianRing A] [IsNoetherianRing D]
    [Algebra A D] [IsLocalHom (algebraMap A D)]
    (hmax : (maximalIdeal A).map (algebraMap A D) = maximalIdeal D) :
    ringKrullDim D ≤ ringKrullDim A := by
  have hle := TauCeti.ringKrullDim_le_ringKrullDim_add_ringKrullDim_quotient_map_maximalIdeal
    (R := A) (S := D)
  rw [hmax, ringKrullDim_eq_zero_of_isField
      ((Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mp (maximalIdeal.isMaximal D)),
    add_zero] at hle
  exact hle

private lemma ringKrullDim_le_height_of_subring_generating_maximalIdeal {D : Type*}
    [CommRing D] [IsLocalRing D] [IsNoetherianRing D] (S : Subring D) [IsNoetherianRing S]
    (E₁ : Set D) (hE₁S : E₁ ⊆ S) (hE₁ : Ideal.span E₁ = maximalIdeal D) :
    ringKrullDim D ≤ (((maximalIdeal D).comap S.subtype).height : WithBot ℕ∞) := by
  let M : Ideal S := (maximalIdeal D).comap S.subtype
  have : M.IsPrime := Ideal.IsPrime.comap S.subtype
  let locMap : Localization.AtPrime M →+* D :=
    IsLocalization.lift (M := M.primeCompl) (g :=
        S.subtype) fun y ↦ notMem_maximalIdeal.mp y.property
  have hlift_eq (x : S) : locMap (algebraMap S (Localization.AtPrime M) x) = x.val :=
    IsLocalization.lift_eq (M := M.primeCompl) (S := Localization.AtPrime M)
      (fun y ↦ notMem_maximalIdeal.mp y.property) x
  have hloc : IsLocalHom locMap := by
    refine ⟨fun x hx ↦ ?_⟩
    obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq M.primeCompl x
    have ha_unit : IsUnit (a.val : D) := by
      have hspec : (s.val : D) * locMap (IsLocalization.mk' (Localization.AtPrime M) a s) =
          a.val := by
        rw [← hlift_eq s, ← hlift_eq a, ← map_mul, IsLocalization.mk'_spec']
      rw [← hspec]
      exact (notMem_maximalIdeal.mp s.property).mul hx
    have haM : a ∈ M.primeCompl := fun ha ↦ notMem_maximalIdeal.mpr ha_unit ha
    have hs_inv : IsUnit (IsLocalization.mk' (Localization.AtPrime M) 1 s) :=
      ⟨⟨IsLocalization.mk' (Localization.AtPrime M) 1 s, algebraMap S _ s,
        by rw [mul_comm, IsLocalization.mk'_spec', map_one],
        by rw [IsLocalization.mk'_spec', map_one]⟩, rfl⟩
    rw [IsLocalization.mk'_eq_mul_mk'_one]
    exact (IsLocalization.map_units (Localization.AtPrime M) ⟨a, haM⟩).mul hs_inv
  have hmax : (maximalIdeal (Localization.AtPrime M)).map locMap = maximalIdeal D := by
    refine le_antisymm (map_maximalIdeal_le locMap) ?_
    rw [← hE₁, Ideal.span_le]
    intro x hx
    have hxM : (⟨x, hE₁S hx⟩ : S) ∈ M := show x ∈ maximalIdeal D from hE₁ ▸ Ideal.subset_span hx
    have hxloc : algebraMap S (Localization.AtPrime M) ⟨x, hE₁S hx⟩ ∈
        maximalIdeal (Localization.AtPrime M) := by
      rw [← Localization.AtPrime.map_eq_maximalIdeal]
      exact Ideal.mem_map_of_mem _ hxM
    have hval : locMap (algebraMap S (Localization.AtPrime M) ⟨x, hE₁S hx⟩) = x :=
      hlift_eq ⟨x, hE₁S hx⟩
    rw [← hval]
    exact Ideal.mem_map_of_mem locMap hxloc
  have hle := @ringKrullDim_le_of_map_maximalIdeal_eq (Localization.AtPrime M) D _ _ _ _ _ _
    locMap.toAlgebra hloc hmax
  rwa [IsLocalization.AtPrime.ringKrullDim_eq_height (A := Localization.AtPrime M) M] at hle

private lemma trdeg_adjoin_le_of_ringHom {R₁ R₂ A₀ D : Type*}
    [CommRing R₁] [CommRing R₂] [CommRing A₀] [CommRing D]
    [IsDomain R₁] [IsDomain A₀] [IsDomain D]
    [Algebra R₁ R₂] [Algebra A₀ D]
    (i : R₁ →+* A₀) (hi : Function.Injective i)
    (ψ : R₂ →+* D) (hcomm : ψ.comp (algebraMap R₁ R₂) = (algebraMap A₀ D).comp i)
    (hA₀D : Function.Injective (algebraMap A₀ D)) (E : Set R₂) :
    Cardinal.toENat (Algebra.trdeg A₀ (Algebra.adjoin A₀ (ψ '' E))) ≤
      Cardinal.toENat (Algebra.trdeg R₁ R₂) := by
  classical
  let S : Subalgebra A₀ D := Algebra.adjoin A₀ (ψ '' E)
  have : FaithfulSMul A₀ S := (faithfulSMul_iff_algebraMap_injective A₀ S).mpr
    (Function.Injective.of_comp (f := S.val) hA₀D)
  let u : Set S := {z : S | z.val ∈ ψ '' E}
  have hu_top : Algebra.adjoin A₀ u = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨d, hd⟩ _
    exact Algebra.adjoin_induction (s := ψ '' E)
      (p := fun y hy ↦ (⟨y, hy⟩ : S) ∈ Algebra.adjoin A₀ u)
      (fun _ hy ↦ Algebra.subset_adjoin hy) (fun a ↦ Subalgebra.algebraMap_mem _ a)
      (fun _ _ _ _ hx hy ↦ Subalgebra.add_mem _ hx hy)
      (fun _ _ _ _ hx hy ↦ Subalgebra.mul_mem _ hx hy) hd
  have : Algebra.IsAlgebraic (Algebra.adjoin A₀ u) S :=
    ⟨fun z ↦ isAlgebraic_algebraMap (⟨z, hu_top.symm ▸ trivial⟩ : Algebra.adjoin A₀ u)⟩
  obtain ⟨U, hUu, hU_tb⟩ := exists_isTranscendenceBasis_subset (R := A₀) u
  have hU_D : AlgebraicIndependent A₀ (fun z : U ↦ z.val.val) :=
    hU_tb.1.map' (f := S.val) Subtype.val_injective
  choose g hg using fun z : U ↦ hUu z.property
  have hU_R₁ : AlgebraicIndependent R₁ g := by
    refine AlgebraicIndependent.of_ringHom_of_comp_eq (H := ?_) i ψ hi hcomm.symm
    convert hU_D using 1; ext z; exact (hg z).2
  have hmono := OrderHomClass.mono Cardinal.toENat hU_R₁.lift_cardinalMk_le_trdeg
  rw [Cardinal.toENat_lift, Cardinal.toENat_lift, hU_tb.cardinalMk_eq_trdeg] at hmono
  exact hmono

private lemma residueField_map_bijective_of_surjective {R S : Type*}
    [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
    (f : R →+* S) (hf : Function.Surjective f) :
    have : IsLocalHom f := IsLocalHom.of_surjective f hf
    Function.Bijective (ResidueField.map f) := by
  have : IsLocalHom f := IsLocalHom.of_surjective f hf
  refine ⟨(ResidueField.map f).injective, fun y ↦ ?_⟩
  obtain ⟨s, rfl⟩ := residue_surjective y
  obtain ⟨r, rfl⟩ := hf s
  exact ⟨residue R r, ResidueField.map_residue f r⟩

private lemma exists_nat_ringKrullDim_of_isLocalRing (R : Type*) [CommRing R]
    [IsLocalRing R] [IsNoetherianRing R] : ∃ d : ℕ, ringKrullDim R = d := by
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp
    ((maximalIdeal R).height_ne_top (maximalIdeal.isMaximal R).ne_top)
  exact ⟨d, by rw [← maximalIdeal_height_eq_ringKrullDim, ← hd]; rfl⟩

private lemma enatResTrdeg_le_trdeg_quotient_adjoin {R₁ R₂ A₀ D : Type*}
    [CommRing R₁] [CommRing R₂] [CommRing A₀] [CommRing D]
    [IsLocalRing R₁] [IsLocalRing R₂] [IsLocalRing A₀] [IsLocalRing D]
    [Algebra R₁ R₂] [IsLocalHom (algebraMap R₁ R₂)] [Algebra A₀ D]
    [IsLocalHom (algebraMap A₀ D)]
    (i : R₁ →+* A₀) [IsLocalHom i] (hi : Function.Bijective (ResidueField.map i))
    (ψ : R₂ →+* D) [IsLocalHom ψ] (hψ : Function.Bijective (ResidueField.map ψ))
    (hcomm : ψ.comp (algebraMap R₁ R₂) = (algebraMap A₀ D).comp i)
    {s : Set (ResidueField R₂)}
    (hs_tb : IsTranscendenceBasis (ResidueField R₁) (Subtype.val : s → _))
    (hs_fin : s.Finite) (lift : ResidueField R₂ → R₂) (hlift : ∀ y, residue R₂ (lift y) = y)
    {E : Finset R₂} (hE : ∀ y ∈ hs_fin.toFinset, lift y ∈ E) :
    let S : Subalgebra A₀ D := Algebra.adjoin A₀ (ψ '' (E : Set R₂))
    let M : Ideal S := (maximalIdeal D).comap S.val.toRingHom
    have : M.LiesOver (maximalIdeal A₀) := ⟨(maximalIdeal_comap (algebraMap A₀ D)).symm⟩
    enatResTrdeg R₁ R₂ ≤ Cardinal.toENat (Algebra.trdeg (A₀ ⧸ maximalIdeal A₀) (S ⧸ M)) := by
  intro S M _
  let sfin : Finset (ResidueField R₂) := hs_fin.toFinset
  let j : S ⧸ M →+* ResidueField D :=
    Ideal.Quotient.lift M ((residue D).comp S.val.toRingHom) fun _ hz ↦
      (residue_eq_zero_iff _).mpr hz
  let z : sfin → S ⧸ M := fun y ↦
    Ideal.Quotient.mk M ⟨ψ
        (lift y.val), Algebra.subset_adjoin ⟨lift y.val, hE y.val y.property, rfl⟩⟩
  have hsq_res : (algebraMap (ResidueField A₀) (ResidueField D)).comp (ResidueField.map i) =
      (ResidueField.map ψ).comp (algebraMap (ResidueField R₁) (ResidueField R₂)) := by
    refine RingHom.ext fun x ↦ ?_
    obtain ⟨r, rfl⟩ := residue_surjective x
    change residue D (((algebraMap A₀ D).comp i) r) =
      ResidueField.map ψ (residue R₂ (algebraMap R₁ R₂ r))
    rw [← hcomm, ResidueField.map_residue]
    rfl
  have hs_ind_fin : AlgebraicIndependent (ResidueField R₁) (Subtype.val : sfin → ResidueField R₂) :=
    hs_tb.1.comp (fun y : sfin ↦ ⟨y.val, hs_fin.mem_toFinset.mp y.property⟩)
      (fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : s → ResidueField R₂) h))
  have hD_ind : AlgebraicIndependent (ResidueField A₀)
      (ResidueField.map ψ ∘ (Subtype.val : sfin → ResidueField R₂)) :=
    hs_ind_fin.ringHom_of_comp_eq (ResidueField.map i) (ResidueField.map ψ) hi.2 hψ.1 hsq_res
  have hj_comp : j ∘ z = ResidueField.map ψ ∘ (Subtype.val : sfin → ResidueField R₂) := by
    ext y
    change residue D (ψ (lift y.val)) = ResidueField.map ψ y.val
    rw [← ResidueField.map_residue ψ (lift y.val), hlift y.val]
  have hz_ind : AlgebraicIndependent (A₀ ⧸ maximalIdeal A₀) z := by
    have hj_alg : (algebraMap (ResidueField A₀) (ResidueField D)).comp
        (RingHom.id (A₀ ⧸ maximalIdeal A₀)) =
        j.comp (algebraMap (A₀ ⧸ maximalIdeal A₀) (S ⧸ M)) :=
      RingHom.ext fun x ↦ by obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x; rfl
    exact (hj_comp ▸ hD_ind).of_ringHom_of_comp_eq
      (RingHom.id (A₀ ⧸ maximalIdeal A₀)) j Function.injective_id hj_alg
  have hmono := OrderHomClass.mono Cardinal.toENat hz_ind.lift_cardinalMk_le_trdeg
  rw [Cardinal.toENat_lift, Cardinal.toENat_lift] at hmono
  have hsfin_eq : Cardinal.toENat (Cardinal.mk sfin) = enatResTrdeg R₁ R₂ := by
    rw [enatResTrdeg_def, ← hs_tb.cardinalMk_eq_trdeg]
    exact congrArg Cardinal.toENat
      (Cardinal.mk_congr (Equiv.subtypeEquivRight fun _ ↦ hs_fin.mem_toFinset))
  rwa [hsfin_eq] at hmono

private lemma resTrdeg_lt_aleph0_of_ringKrullDim_add_eq {R₁ R₂ : Type*}
    [CommRing R₁] [CommRing R₂] [IsLocalRing R₁] [IsLocalRing R₂]
    [IsNoetherianRing R₁] [IsNoetherianRing R₂] [Algebra R₁ R₂] [IsLocalHom (algebraMap R₁ R₂)]
    (hfin : HasFiniteRelTrdeg R₁ R₂)
    (heq : ringKrullDim R₁ + (enatRelTrdeg R₁ R₂ : WithBot ℕ∞) =
      ringKrullDim R₂ + (enatResTrdeg R₁ R₂ : WithBot ℕ∞)) :
    resTrdeg R₁ R₂ < Cardinal.aleph0 := by
  obtain ⟨d₁, hd₁⟩ := exists_nat_ringKrullDim_of_isLocalRing R₁
  obtain ⟨d₂, hd₂⟩ := exists_nat_ringKrullDim_of_isLocalRing R₂
  rw [← Cardinal.toENat_lt_top]
  refine lt_top_iff_ne_top.mpr fun htop ↦ ?_
  change enatResTrdeg R₁ R₂ = ⊤ at htop
  rw [hd₁, hd₂, enatRelTrdeg_eq_natRelTrdeg hfin, htop] at heq
  have hbot : (((d₁ + natRelTrdeg R₁ R₂ : ℕ) : ℕ∞) : WithBot ℕ∞) = ((⊤ : ℕ∞) : WithBot ℕ∞) := by
    calc (((d₁ + natRelTrdeg R₁ R₂ : ℕ) : ℕ∞) : WithBot ℕ∞)
        = (d₁ : WithBot ℕ∞) + ((natRelTrdeg R₁ R₂ : ℕ∞) : WithBot ℕ∞) := by push_cast; rfl
      _ = (d₂ : WithBot ℕ∞) + ((⊤ : ℕ∞) : WithBot ℕ∞) := heq
      _ = ((⊤ : ℕ∞) : WithBot ℕ∞) := by
          rw [← WithBot.coe_natCast, ← WithBot.coe_add, WithBot.coe_inj]; exact add_top _
  exact ENat.natCast_ne_top (d₁ + natRelTrdeg R₁ R₂) (WithBot.coe_inj.mp hbot)

end ZariskiSubspaceHelpers

section ZariskiSubspaceTheorem

/-- **Zariski's subspace theorem**: let `R₁ → R₂` be a dominating local algebra of Noetherian
local integral domains such that `R₁` is analytically irreducible, `R₂` has finite relative
transcendence degree over `R₁`, and
`ringKrullDim R₁ + enatRelTrdeg R₁ R₂ = ringKrullDim R₂ + enatResTrdeg R₁ R₂`.
Then `R₁` is a Krull subspace of `R₂`. -/
theorem isKrullSubspace_of_ringKrullDim_add_eq {R₁ R₂ : Type*}
    [CommRing R₁] [CommRing R₂] [IsLocalRing R₁] [IsLocalRing R₂]
    [IsNoetherianRing R₁] [IsNoetherianRing R₂] [IsDomain R₁] [IsDomain R₂]
    [Algebra R₁ R₂] [IsLocalHom (algebraMap R₁ R₂)]
    (hdom : Dominates R₁ R₂) (hirr : IsAnalyticallyIrreducible R₁)
    (hfin : HasFiniteRelTrdeg R₁ R₂)
    (heq : ringKrullDim R₁ + (enatRelTrdeg R₁ R₂ : WithBot ℕ∞) =
      ringKrullDim R₂ + (enatResTrdeg R₁ R₂ : WithBot ℕ∞)) :
    IsKrullSubspace R₁ R₂ := by
  classical
  refine isKrullSubspace_of_injective_adicCompletionMap ?_
  have : IsDomain (AdicCompletion (maximalIdeal R₁) R₁) := hirr
  set R₁hat := AdicCompletion (maximalIdeal R₁) R₁
  set R₂hat := AdicCompletion (maximalIdeal R₂) R₂
  let φ : R₁hat →+* R₂hat := adicCompletionMap R₁ R₂
  obtain ⟨d₁, hd₁⟩ := exists_nat_ringKrullDim_of_isLocalRing R₁
  obtain ⟨E₁, hE₁⟩ := IsNoetherian.noetherian (maximalIdeal R₂)
  obtain ⟨s, hs_tb⟩ := exists_isTranscendenceBasis (ResidueField R₁) (ResidueField R₂)
  have hs_fin : s.Finite := Cardinal.mk_set_lt_aleph0_iff.mp
    (hs_tb.cardinalMk_eq_trdeg.symm ▸ resTrdeg_lt_aleph0_of_ringKrullDim_add_eq hfin heq)
  choose lift hlift using fun y : ResidueField R₂ ↦ residue_surjective y
  let E : Finset R₂ := E₁ ∪ hs_fin.toFinset.image lift
  obtain ⟨q, hq_min, _, hq_ht⟩ :=
    (maximalIdeal R₂hat).exists_mem_minimalPrimes_height_map_quotientMk_eq
  have : q.IsPrime := hq_min.1.1
  let D := R₂hat ⧸ q
  have : IsDomain D := (Ideal.Quotient.isDomain_iff_prime q).mpr inferInstance
  have : IsLocalRing D :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk q) Ideal.Quotient.mk_surjective
  have hdim_D : ringKrullDim D = ringKrullDim R₂ := by
    rw [← maximalIdeal_height_eq_ringKrullDim,
      ← map_maximalIdeal_of_surjective (Ideal.Quotient.mk q) Ideal.Quotient.mk_surjective,
      hq_ht, maximalIdeal_height_eq_ringKrullDim,
      AdicCompletion.ringKrullDim_eq_of_le_jacobson (maximalIdeal_le_jacobson ⊥)]
  have hq_under : q.under R₂ = ⊥ := by
    have hu0 : (q.under R₂).height = 0 := nonpos_iff_eq_zero.mp
      ((AdicCompletion.height_under_le q).trans (Ideal.height_eq_zero_iff.mpr hq_min).le)
    have hmin : q.under R₂ ∈ minimalPrimes R₂ := Ideal.height_eq_zero_iff.mp hu0
    rwa [IsDomain.minimalPrimes_eq_singleton_bot, Set.mem_singleton_iff] at hmin
  let P₁ : Ideal R₁hat := q.comap φ
  have : P₁.IsPrime := Ideal.IsPrime.comap φ
  let A₀ := R₁hat ⧸ P₁
  have : IsDomain A₀ := (Ideal.Quotient.isDomain_iff_prime P₁).mpr inferInstance
  have : IsLocalRing A₀ :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk P₁) Ideal.Quotient.mk_surjective
  let φbar : A₀ →+* D := Ideal.Quotient.lift P₁ ((Ideal.Quotient.mk q).comp φ) fun _ hx ↦
    Ideal.Quotient.eq_zero_iff_mem.mpr hx
  have hφbar_inj : Function.Injective φbar := by
    rw [RingHom.injective_iff_ker_eq_bot, eq_bot_iff]; intro z hz
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z; rw [RingHom.mem_ker] at hz
    have hxq : φ x ∈ q := Ideal.Quotient.eq_zero_iff_mem.mp hz
    rw [Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem]; exact hxq
  have hφbar_loc : IsLocalHom φbar := by
    refine ((local_hom_tfae φbar).out 3 1).mp ?_
    rw [← map_maximalIdeal_of_surjective (Ideal.Quotient.mk P₁) Ideal.Quotient.mk_surjective,
      Ideal.map_map,
      show φbar.comp (Ideal.Quotient.mk P₁) = (Ideal.Quotient.mk q).comp φ from rfl,
      ← Ideal.map_map,
      ← map_maximalIdeal_of_surjective (Ideal.Quotient.mk q) Ideal.Quotient.mk_surjective]
    exact Ideal.map_mono (map_maximalIdeal_le φ)
  let i : R₁ →+* A₀ := (Ideal.Quotient.mk P₁).comp (algebraMap R₁ R₁hat)
  let ψ : R₂ →+* D := (Ideal.Quotient.mk q).comp (algebraMap R₂ R₂hat)
  have hcomm : ψ.comp (algebraMap R₁ R₂) = φbar.comp i := RingHom.ext fun x ↦ by
    change Ideal.Quotient.mk q (algebraMap R₂ R₂hat (algebraMap R₁ R₂ x)) =
      Ideal.Quotient.mk q (φ (algebraMap R₁ R₁hat x))
    rw [adicCompletionMap_algebraMap]
  have hi_inj : Function.Injective i := by
    rw [RingHom.injective_iff_ker_eq_bot, eq_bot_iff]; intro x hx; rw [RingHom.mem_ker] at hx
    have hxP : algebraMap R₁ R₁hat x ∈ P₁ := Ideal.Quotient.eq_zero_iff_mem.mp hx
    have hx2 : algebraMap R₁ R₂ x ∈ q.under R₂ := by
      rw [Ideal.under_def, Ideal.mem_comap, ← adicCompletionMap_algebraMap]; exact hxP
    rw [hq_under, Ideal.mem_bot] at hx2
    exact Ideal.mem_bot.mpr (hdom.injective (hx2.trans (map_zero _).symm))
  let _ : Algebra A₀ D := φbar.toAlgebra
  let S : Subalgebra A₀ D := Algebra.adjoin A₀ (ψ '' (E : Set R₂))
  have hA₀S_inj : Function.Injective (algebraMap A₀ S) :=
    Function.Injective.of_comp (f := S.val) hφbar_inj
  have : Algebra.FiniteType A₀ S := by
    have hS_eq : S = Algebra.adjoin A₀ ((E.image ψ : Finset D) : Set D) := by
      simp [S, Finset.coe_image]
    obtain ⟨t, _, ht⟩ := adjoin_finset_top (A := A₀) (E.image ψ)
    exact hS_eq ▸ ⟨⟨t, ht⟩⟩
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing A₀ S
  have htr_rel_le : Cardinal.toENat (Algebra.trdeg A₀ S) ≤ enatRelTrdeg R₁ R₂ :=
    trdeg_adjoin_le_of_ringHom i hi_inj ψ hcomm hφbar_inj (E : Set R₂)
  let M : Ideal S := (maximalIdeal D).comap S.val.toRingHom
  have : M.IsPrime := Ideal.IsPrime.comap _
  have : M.LiesOver (maximalIdeal A₀) := ⟨(maximalIdeal_comap φbar).symm⟩
  have hdim_D_le_M : ringKrullDim D ≤ (M.height : WithBot ℕ∞) := by
    have hE₁D : Ideal.span (ψ '' (E₁ : Set R₂)) = maximalIdeal D := by
      rw [← Ideal.map_span]
      change Ideal.map ψ (Submodule.span R₂ (E₁ : Set R₂)) = maximalIdeal D
      rw [hE₁, ← map_maximalIdeal_of_surjective (Ideal.Quotient.mk q)
          Ideal.Quotient.mk_surjective, AdicCompletion.maximalIdeal_eq_map, Ideal.map_map]
    refine ringKrullDim_le_height_of_subring_generating_maximalIdeal S.toSubring
      (ψ '' (E₁ : Set R₂)) ?_ hE₁D
    rintro _ ⟨e, he, rfl⟩
    exact Algebra.subset_adjoin ⟨e, Finset.mem_coe.mpr (Finset.mem_union_left _ he), rfl⟩
  have : IsLocalHom (Ideal.Quotient.mk P₁) :=
    IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
  have : IsLocalHom (Ideal.Quotient.mk q) :=
    IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
  have : IsLocalHom i := RingHom.isLocalHom_comp _ _
  have : IsLocalHom ψ := RingHom.isLocalHom_comp _ _
  have htr_res_le :
      enatResTrdeg R₁ R₂ ≤ Cardinal.toENat (Algebra.trdeg (A₀ ⧸ maximalIdeal A₀) (S ⧸ M)) :=
    enatResTrdeg_le_trdeg_quotient_adjoin i
      (by rw [ResidueField.map_comp]
          exact (residueField_map_bijective_of_surjective (Ideal.Quotient.mk P₁)
            Ideal.Quotient.mk_surjective).comp (AdicCompletion.residueField_map_bijective R₁))
      ψ
      (by rw [ResidueField.map_comp]
          exact (residueField_map_bijective_of_surjective (Ideal.Quotient.mk q)
            Ideal.Quotient.mk_surjective).comp (AdicCompletion.residueField_map_bijective R₂))
      hcomm hs_tb hs_fin lift hlift fun y hy ↦
        Finset.mem_union_right E₁ (Finset.mem_image_of_mem lift hy)
  have hchain : ringKrullDim R₁ + (enatRelTrdeg R₁ R₂ : WithBot ℕ∞) ≤
      ringKrullDim A₀ + (enatRelTrdeg R₁ R₂ : WithBot ℕ∞) := by
    calc ringKrullDim R₁ + (enatRelTrdeg R₁ R₂ : WithBot ℕ∞)
        = ringKrullDim D + (enatResTrdeg R₁ R₂ : WithBot ℕ∞) := by rw [heq, hdim_D]
      _ ≤ (M.height : WithBot ℕ∞) +
            (Cardinal.toENat (Algebra.trdeg (A₀ ⧸ maximalIdeal A₀) (S ⧸ M)) : WithBot ℕ∞) :=
          add_le_add hdim_D_le_M (WithBot.coe_le_coe.mpr htr_res_le)
      _ = ((M.height + Cardinal.toENat (Algebra.trdeg (A₀ ⧸ maximalIdeal A₀) (S ⧸ M)) : ℕ∞) :
            WithBot ℕ∞) := (WithBot.coe_add _ _).symm
      _ ≤ (((maximalIdeal A₀).height + Cardinal.toENat (Algebra.trdeg A₀ S) : ℕ∞) :
            WithBot ℕ∞) := WithBot.coe_le_coe.mpr
            (Ideal.height_add_trdeg_quotient_le_of_finiteType hA₀S_inj (maximalIdeal A₀) M)
      _ = ringKrullDim A₀ + (Cardinal.toENat (Algebra.trdeg A₀ S) : WithBot ℕ∞) := by
          rw [WithBot.coe_add, maximalIdeal_height_eq_ringKrullDim]
      _ ≤ ringKrullDim A₀ + (enatRelTrdeg R₁ R₂ : WithBot ℕ∞) :=
          add_le_add_right (WithBot.coe_le_coe.mpr htr_rel_le) _
  obtain ⟨d₀, hd₀⟩ := exists_nat_ringKrullDim_of_isLocalRing A₀
  have hd1_le_d0 : d₁ ≤ d₀ := by
    rw [hd₁, hd₀, enatRelTrdeg_eq_natRelTrdeg hfin] at hchain
    have hnat : ((d₁ + natRelTrdeg R₁ R₂ : ℕ) : WithBot ℕ∞) ≤
        ((d₀ + natRelTrdeg R₁ R₂ : ℕ) : WithBot ℕ∞) := by rwa [Nat.cast_add, Nat.cast_add]
    have hnat' : d₁ + natRelTrdeg R₁ R₂ ≤ d₀ + natRelTrdeg R₁ R₂ := by exact_mod_cast hnat
    omega
  have hP₁_bot : P₁ = ⊥ := by
    by_contra hP₁_ne
    have hdrop := TauCeti.ringKrullDim_quotient_add_one_le_of_lt (bot_lt_iff_ne_bot.mpr hP₁_ne)
    rw [ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot R₁hat),
      AdicCompletion.ringKrullDim_eq_of_le_jacobson (maximalIdeal_le_jacobson ⊥), hd₁] at hdrop
    change ringKrullDim A₀ + 1 ≤ (d₁ : WithBot ℕ∞) at hdrop; rw [hd₀] at hdrop
    have hnat : d₀ + 1 ≤ d₁ := by exact_mod_cast hdrop
    omega
  rw [RingHom.injective_iff_ker_eq_bot, eq_bot_iff]; intro x hx
  have hxP : x ∈ P₁ := by change φ x ∈ q; rw [RingHom.mem_ker.mp hx]; exact q.zero_mem
  rwa [hP₁_bot] at hxP

/-- Natural-number form of Zariski's subspace theorem: if `R₁ → R₂` is a dominating local
algebra of Noetherian local domains with `IsAnalyticallyIrreducible R₁`, finite relative and
residual transcendence degrees, and `d₁ + natRelTrdeg R₁ R₂ = d₂ + natResTrdeg R₁ R₂` where
`ringKrullDim R₁ = d₁` and `ringKrullDim R₂ = d₂`, then `IsKrullSubspace R₁ R₂`. -/
theorem isKrullSubspace_of_natKrullDim_add_eq {R₁ R₂ : Type*}
    [CommRing R₁] [CommRing R₂] [IsLocalRing R₁] [IsLocalRing R₂]
    [IsNoetherianRing R₁] [IsNoetherianRing R₂] [IsDomain R₁] [IsDomain R₂]
    [Algebra R₁ R₂] [IsLocalHom (algebraMap R₁ R₂)]
    {d₁ d₂ : ℕ} (hd₁ : ringKrullDim R₁ = d₁) (hd₂ : ringKrullDim R₂ = d₂)
    (hdom : Dominates R₁ R₂) (hirr : IsAnalyticallyIrreducible R₁)
    (hfin : HasFiniteRelTrdeg R₁ R₂) (hres_fin : resTrdeg R₁ R₂ < Cardinal.aleph0)
    (heq : d₁ + natRelTrdeg R₁ R₂ = d₂ + natResTrdeg R₁ R₂) :
    IsKrullSubspace R₁ R₂ := by
  refine isKrullSubspace_of_ringKrullDim_add_eq hdom hirr hfin ?_
  rw [hd₁, hd₂, enatRelTrdeg_eq_natRelTrdeg hfin, enatResTrdeg_eq_natResTrdeg hres_fin]
  exact_mod_cast heq

/-- Local-subring form of Zariski's subspace theorem: if `R₁ : Subring R₂` is an analytically
irreducible Noetherian local subring dominated by a Noetherian local domain `R₂` with finite
relative transcendence degree and `ringKrullDim R₁ + enatRelTrdeg R₁ R₂ = ringKrullDim R₂ +
enatResTrdeg R₁ R₂`, then `IsKrullSubspace R₁ R₂`. -/
theorem isKrullSubspace_subring_of_ringKrullDim_add_eq {R₂ : Type*}
    [CommRing R₂] [IsLocalRing R₂] [IsNoetherianRing R₂] [IsDomain R₂]
    (R₁ : Subring R₂) [IsLocalRing R₁] [IsNoetherianRing R₁]
    [IsLocalHom (algebraMap R₁ R₂)]
    (hdom : Dominates R₁ R₂) (hirr : IsAnalyticallyIrreducible R₁)
    (hfin : HasFiniteRelTrdeg R₁ R₂)
    (heq : ringKrullDim R₁ + (enatRelTrdeg R₁ R₂ : WithBot ℕ∞) =
      ringKrullDim R₂ + (enatResTrdeg R₁ R₂ : WithBot ℕ∞)) :
    IsKrullSubspace R₁ R₂ :=
  isKrullSubspace_of_ringKrullDim_add_eq hdom hirr hfin heq

end ZariskiSubspaceTheorem

/-! ### 5. Concrete `[Nontrivial]` positive and sharpness witnesses -/

section Witnesses

/-- Concrete `[Nontrivial]` positive witness to analytic irreducibility and Zariski's subspace
theorem: `PowerSeries ℚ` embeds properly as a Krull subspace into the 2-dimensional local ring
`(PowerSeries ℚ)[Y]_{(X, Y)}`, with `dim 1 + trdeg 1 = dim 2 + resTrdeg 0`. -/
theorem exists_nontrivial_isAnalyticallyIrreducible_and_isKrullSubspace_powerSeries_rat :
    let R₁ := PowerSeries ℚ
    let P : Ideal (MvPolynomial (Fin 1) R₁) :=
      (maximalIdeal R₁).comap (MvPolynomial.constantCoeff : MvPolynomial (Fin 1) R₁ →+* R₁)
    let _ : P.IsPrime := Ideal.IsPrime.comap _
    let R₂ := Localization.AtPrime P
    Nontrivial R₁ ∧ Nontrivial R₂ ∧ IsAnalyticallyIrreducible R₁ ∧ Dominates R₁ R₂ ∧
      ¬ Function.Surjective (algebraMap R₁ R₂) ∧ HasFiniteRelTrdeg R₁ R₂ ∧
      (∃ _ : IsLocalHom (algebraMap R₁ R₂),
        ringKrullDim R₁ + (enatRelTrdeg R₁ R₂ : WithBot ℕ∞) =
          ringKrullDim R₂ + (enatResTrdeg R₁ R₂ : WithBot ℕ∞)) ∧
      IsKrullSubspace R₁ R₂ := by
  intro R₁ P _ R₂
  have : IsAdicComplete (maximalIdeal ℚ) ℚ := by
    rw [maximalIdeal_eq_bot]; exact IsAdicComplete.bot ℚ
  have hirr : IsAnalyticallyIrreducible R₁ :=
    isAnalyticallyIrreducible_of_isAdicComplete_of_isDomain
  have hinj : Function.Injective (algebraMap R₁ R₂) := by
    rw [IsScalarTower.algebraMap_eq R₁ (MvPolynomial (Fin 1) R₁) R₂]
    exact (IsLocalization.injective R₂ P.primeCompl_le_nonZeroDivisors).comp
      (MvPolynomial.C_injective (Fin 1) R₁)
  have hloc : IsLocalHom (algebraMap R₁ R₂) := by
    refine ((local_hom_tfae (algebraMap R₁ R₂)).out 5 1).mp ?_
    ext r
    rw [Ideal.mem_comap, IsScalarTower.algebraMap_apply R₁ (MvPolynomial (Fin 1) R₁) R₂,
      IsLocalization.AtPrime.to_map_mem_maximal_iff R₂ P]
    simp [P]
  have hdom : Dominates R₁ R₂ := ⟨hinj, hloc⟩
  have hdim : ringKrullDim R₂ = ringKrullDim R₁ + 1 := by
    simpa [R₂, P] using
      TauCeti.ringKrullDim_localization_comap_mvPolynomial_constantCoeff (R := R₁) (σ := Fin 1)
  have hrel : relTrdeg R₁ R₂ = 1 := by
    have : FaithfulSMul R₁ (MvPolynomial (Fin 1) R₁) :=
      (faithfulSMul_iff_algebraMap_injective _ _).mpr (MvPolynomial.C_injective (Fin 1) R₁)
    have : FaithfulSMul (MvPolynomial (Fin 1) R₁) R₂ :=
      (faithfulSMul_iff_algebraMap_injective _ _).mpr
        (IsLocalization.injective R₂ P.primeCompl_le_nonZeroDivisors)
    have : Algebra.IsAlgebraic (MvPolynomial (Fin 1) R₁) R₂ :=
      IsLocalization.isAlgebraic R₂ P.primeCompl
    have hadd := trdeg_add_eq R₁ (MvPolynomial (Fin 1) R₁) (A := R₂)
    rw [MvPolynomial.trdeg_of_isDomain, trdeg_eq_zero (R := MvPolynomial (Fin 1) R₁) (A := R₂),
      add_zero] at hadd
    simpa [relTrdeg_def] using hadd.symm
  have hfin : HasFiniteRelTrdeg R₁ R₂ := by
    rw [hasFiniteRelTrdeg_iff, ← relTrdeg_def, hrel]; exact Cardinal.one_lt_aleph0
  have hres : resTrdeg R₁ R₂ = 0 := trdeg_eq_zero_of_surjective fun y ↦ by
    obtain ⟨z, rfl⟩ := residue_surjective y
    obtain ⟨f, ⟨s, hs⟩, rfl⟩ := IsLocalization.exists_mk'_eq P.primeCompl z
    obtain ⟨u, hu⟩ := notMem_maximalIdeal.mp (hs : MvPolynomial.constantCoeff s ∉ maximalIdeal R₁)
    refine ⟨residue R₁ (MvPolynomial.constantCoeff f * (u⁻¹ : R₁ˣ)), ?_⟩
    rw [ResidueField.algebraMap_residue, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
    have hmul : algebraMap (MvPolynomial (Fin 1) R₁) R₂ s *
        (algebraMap R₁ R₂ (MvPolynomial.constantCoeff f * (u⁻¹ : R₁ˣ)) -
          IsLocalization.mk' R₂ f ⟨s, hs⟩) ∈ maximalIdeal R₂ := by
      rw [mul_sub, IsLocalization.mk'_spec' R₂ f ⟨s, hs⟩,
        IsScalarTower.algebraMap_apply R₁ (MvPolynomial (Fin 1) R₁) R₂, ← map_mul, ← map_sub,
        IsLocalization.AtPrime.to_map_mem_maximal_iff R₂ P]
      change MvPolynomial.constantCoeff _ ∈ maximalIdeal R₁
      simp only [map_sub, map_mul]
      rw [MvPolynomial.algebraMap_eq, MvPolynomial.constantCoeff_C, MvPolynomial.constantCoeff_C,
        ← hu, mul_left_comm, Units.mul_inv, mul_one, sub_self]
      exact (maximalIdeal R₁).zero_mem
    rcases (maximalIdeal.isMaximal R₂).isPrime.mem_or_mem hmul with hsM | hsubM
    · exact absurd ((IsLocalization.AtPrime.to_map_mem_maximal_iff R₂ P s).mp hsM) hs
    · exact hsubM
  have heq : ringKrullDim R₁ + (enatRelTrdeg R₁ R₂ : WithBot ℕ∞) =
      ringKrullDim R₂ + (enatResTrdeg R₁ R₂ : WithBot ℕ∞) := by
    rw [enatRelTrdeg, hrel, map_one, enatResTrdeg, hres, map_zero, hdim, WithBot.coe_zero,
      add_zero, WithBot.coe_one]
  have hnot_surj : ¬ Function.Surjective (algebraMap R₁ R₂) := fun hsurj ↦
    one_ne_zero (hrel.symm.trans (trdeg_eq_zero_of_surjective hsurj))
  exact ⟨inferInstance, inferInstance, hirr, hdom, hnot_surj, hfin, ⟨hloc, heq⟩,
    isKrullSubspace_of_ringKrullDim_add_eq hdom hirr hfin heq⟩

private def nodalCubicSubalgebra : Subalgebra ℚ (Polynomial ℚ) where
  carrier := {f : Polynomial ℚ | f.eval 1 = f.eval (-1)}
  mul_mem' {f g} hf hg := by
    change f.eval 1 = f.eval (-1) at hf; change g.eval 1 = g.eval (-1) at hg
    change (f * g).eval 1 = (f * g).eval (-1); simp [Polynomial.eval_mul, hf, hg]
  one_mem' := by simp
  add_mem' {f g} hf hg := by
    change f.eval 1 = f.eval (-1) at hf; change g.eval 1 = g.eval (-1) at hg
    change (f + g).eval 1 = (f + g).eval (-1); simp [Polynomial.eval_add, hf, hg]
  zero_mem' := by simp
  algebraMap_mem' q := by simp

private lemma nodalCubicSubalgebra_eq_adjoin :
    nodalCubicSubalgebra = Algebra.adjoin ℚ
      ({(Polynomial.X ^ 2 - 1 : Polynomial ℚ), Polynomial.X * (Polynomial.X ^ 2 - 1)} :
        Set (Polynomial ℚ)) := by
  have hX2 : (Polynomial.X ^ 2 - 1 : Polynomial ℚ) ∈ nodalCubicSubalgebra := by
    change Polynomial.eval 1 _ = Polynomial.eval (-1) _; norm_num
  have hX3 : (Polynomial.X * (Polynomial.X ^ 2 - 1) : Polynomial ℚ) ∈ nodalCubicSubalgebra := by
    change Polynomial.eval 1 _ = Polynomial.eval (-1) _; norm_num
  refine le_antisymm ?_ (Algebra.adjoin_le (by rintro _ (rfl | rfl) <;> assumption))
  intro f hf
  have hdiv : (Polynomial.X ^ 2 - 1 : Polynomial ℚ) ∣ f - Polynomial.C (f.eval 1) := by
    have h1 : (Polynomial.X - Polynomial.C (1 : ℚ)) ∣ f - Polynomial.C (f.eval 1) := by
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_C,
        sub_self]
    obtain ⟨q, hq⟩ := h1
    have hneg1 : q.eval (-1) = 0 := by
      have hev := congrArg (Polynomial.eval (-1)) hq
      simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X]
        at hev
      have hf' : f.eval 1 = f.eval (-1) := hf
      linarith
    obtain ⟨r, rfl⟩ := (Polynomial.dvd_iff_isRoot (p := q) (a := -1)).mpr hneg1
    exact ⟨r, by rw [hq, Polynomial.C_1, Polynomial.C_neg, Polynomial.C_1]; ring⟩
  obtain ⟨g, hg⟩ := hdiv
  rw [show f = Polynomial.C (f.eval 1) + (Polynomial.X ^ 2 - 1) * g by rw [← hg]; ring]
  refine Subalgebra.add_mem _ (Subalgebra.algebraMap_mem _ _) ?_
  clear hg hf
  set T := Algebra.adjoin ℚ
    ({(Polynomial.X ^ 2 - 1 : Polynomial ℚ), Polynomial.X * (Polynomial.X ^ 2 - 1)} :
      Set (Polynomial ℚ))
  have hu : (Polynomial.X ^ 2 - 1 : Polynomial ℚ) ∈ T :=
    Algebra.subset_adjoin (Set.mem_insert _ _)
  have hv : (Polynomial.X * (Polynomial.X ^ 2 - 1) : Polynomial ℚ) ∈ T :=
    Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hX2_T : (Polynomial.X ^ 2 : Polynomial ℚ) ∈ T := by
    rw [show (Polynomial.X ^ 2 : Polynomial ℚ) = (Polynomial.X ^ 2 - 1) + 1 by ring]
    exact Subalgebra.add_mem _ hu (Subalgebra.one_mem _)
  induction g using Polynomial.induction_on' with
  | add p q hp hq => rw [mul_add]; exact Subalgebra.add_mem _ hp hq
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    have hC : Polynomial.C a ∈ T := Subalgebra.algebraMap_mem _ a
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [show (Polynomial.X ^ 2 - 1) * (Polynomial.C a * Polynomial.X ^ (k + k)) =
        Polynomial.C a * ((Polynomial.X ^ 2 - 1) * (Polynomial.X ^ 2) ^ k) by
        rw [← pow_mul, two_mul]; ring]
      exact Subalgebra.mul_mem _ hC (Subalgebra.mul_mem _ hu (Subalgebra.pow_mem _ hX2_T k))
    · rw [show (Polynomial.X ^ 2 - 1) * (Polynomial.C a * Polynomial.X ^ (2 * k + 1)) =
        Polynomial.C a * ((Polynomial.X * (Polynomial.X ^ 2 - 1)) * (Polynomial.X ^ 2) ^ k) by
        rw [pow_succ (Polynomial.X : Polynomial ℚ) (2 * k), pow_mul]; ring]
      exact Subalgebra.mul_mem _ hC (Subalgebra.mul_mem _ hv (Subalgebra.pow_mem _ hX2_T k))

private lemma nodalCubic_not_isKrullSubspace
    (m₂ : Ideal (Polynomial ℚ)) (hm₂ : m₂ = Ideal.span {Polynomial.X - 1}) [m₂.IsPrime]
    (m₁ : Ideal nodalCubicSubalgebra) (hm₁ : m₁ = m₂.comap nodalCubicSubalgebra.val.toRingHom)
    [m₁.IsPrime] [m₂.LiesOver m₁] :
    let _ : Algebra (Localization.AtPrime m₁) (Localization.AtPrime m₂) :=
      Localization.AtPrime.algebraOfLiesOver m₁ m₂
    ¬ IsKrullSubspace (Localization.AtPrime m₁) (Localization.AtPrime m₂) := by
  intro _
  let A := nodalCubicSubalgebra
  let R₁ := Localization.AtPrime m₁
  let R₂ := Localization.AtPrime m₂
  have : IsScalarTower A R₁ R₂ := by
    refine IsScalarTower.of_algebraMap_eq fun x ↦ ?_
    rw [IsScalarTower.algebraMap_apply A (Polynomial ℚ) R₂]
    exact (Localization.localRingHom_to_map m₁ m₂ A.val.toRingHom Ideal.LiesOver.over x).symm
  rw [isKrullSubspace_iff_dominates_and_exists_le]
  rintro ⟨_, hcof⟩
  obtain ⟨n, hn⟩ := hcof 2
  let f : Polynomial ℚ := (Polynomial.X - 1) ^ (n + 1) * (Polynomial.X + 1)
  have hfA : f ∈ A := by change f.eval 1 = f.eval (-1); simp [f]
  have hf_m₂ : algebraMap R₁ R₂ (algebraMap A R₁ ⟨f, hfA⟩) ∈ maximalIdeal R₂ ^ n := by
    rw [← IsScalarTower.algebraMap_apply A R₁ R₂,
      IsScalarTower.algebraMap_apply A (Polynomial ℚ) R₂,
      ← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow]
    refine Ideal.mem_map_of_mem _ ?_
    change f ∈ m₂ ^ n
    rw [hm₂, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    exact ⟨(Polynomial.X - 1) * (Polynomial.X + 1), by simp only [f, pow_succ]; ring⟩
  have hf_m₁2 : algebraMap A R₁ ⟨f, hfA⟩ ∈ maximalIdeal R₁ ^ 2 := hn hf_m₂
  have hm₁_iff (a : A) : a ∈ m₁ ↔ a.val ∈ Ideal.span {Polynomial.X - 1} := by
    rw [hm₁, hm₂, Ideal.mem_comap]; rfl
  have hm₁_dvd : ∀ a ∈ m₁, (Polynomial.X + 1 : Polynomial ℚ) ∣ a.val := by
    intro a ha
    have ha1 : a.val.eval 1 = 0 := by
      have ha' : a.val ∈ Ideal.span {Polynomial.X - 1} := (hm₁_iff a).mp ha
      rwa [Ideal.mem_span_singleton, ← Polynomial.C_1, Polynomial.dvd_iff_isRoot] at ha'
    have ha_ev : a.val.eval 1 = a.val.eval (-1) := a.property
    rw [show (Polynomial.X + 1 : Polynomial ℚ) = Polynomial.X - Polynomial.C (-1) by
      simp [sub_neg_eq_add], Polynomial.dvd_iff_isRoot]
    exact ha_ev.symm.trans ha1
  have hm₁2_dvd : ∀ b ∈ m₁ ^ 2, (Polynomial.X + 1 : Polynomial ℚ) ^ 2 ∣ b.val := by
    intro b hb
    rw [pow_two] at hb ⊢
    exact Submodule.mul_induction_on hb
      (fun x hx y hy ↦ mul_dvd_mul (hm₁_dvd x hx) (hm₁_dvd y hy))
      (fun _ _ hu hv ↦ dvd_add hu hv)
  rw [← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow] at hf_m₁2
  obtain ⟨⟨b, s⟩, hsb⟩ :=
    (IsLocalization.mem_map_algebraMap_iff m₁.primeCompl R₁).mp hf_m₁2
  have heq_A : (s : A) * ⟨f, hfA⟩ = b :=
    IsLocalization.injective R₁ m₁.primeCompl_le_nonZeroDivisors (by rw [map_mul, mul_comm, hsb])
  have hdvd2 : (Polynomial.X + 1 : Polynomial ℚ) ^ 2 ∣ (s : A).val * f := by
    rw [show (s : A).val * f = b.val from congrArg Subtype.val heq_A]; exact hm₁2_dvd b b.property
  have hX1_ne : (Polynomial.X + 1 : Polynomial ℚ) ≠ 0 := fun h0 ↦ by
    have := congrArg (Polynomial.eval 0) h0; norm_num at this
  obtain ⟨q, hq⟩ := hdvd2
  have hq1 : (s : A).val * (Polynomial.X - 1) ^ (n + 1) = (Polynomial.X + 1) * q :=
    mul_right_cancel₀ hX1_ne (by
      calc (s : A).val * (Polynomial.X - 1) ^ (n + 1) * (Polynomial.X + 1)
          = (s : A).val * f := by simp only [f]; ring
        _ = (Polynomial.X + 1) ^ 2 * q := hq
        _ = (Polynomial.X + 1) * q * (Polynomial.X + 1) := by ring)
  have hev := congrArg (Polynomial.eval (-1)) hq1
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one] at hev
  have hs_neg1 : (s : A).val.eval (-1) = 0 :=
    (mul_eq_zero.mp (by linarith :
      (s : A).val.eval (-1) * ((-1 : ℚ) - 1) ^ (n + 1) = 0)).resolve_right
      (pow_ne_zero _ (by norm_num))
  have hs_ev : (s : A).val.eval 1 = (s : A).val.eval (-1) := (s : A).property
  have hs_dvd : (Polynomial.X - 1 : Polynomial ℚ) ∣ (s : A).val := by
    rw [← Polynomial.C_1, Polynomial.dvd_iff_isRoot]; exact hs_ev.trans hs_neg1
  exact s.property ((hm₁_iff s).mpr (Ideal.mem_span_singleton.mpr hs_dvd))

/-- Concrete `[Nontrivial]` sharpness witness for Zariski's subspace theorem on the nodal cubic
`A = {f ∈ ℚ[X] | f(1) = f(-1)}` localized at `(X - 1) ∩ A` inside `ℚ[X]_{(X - 1)}`: domination,
finite relative transcendence degree, and the dimension equality `1 + 0 = 1 + 0` all hold, yet
analytic irreducibility fails and the inclusion is not a Krull subspace. -/
theorem exists_nontrivial_not_isAnalyticallyIrreducible_and_not_isKrullSubspace :
    let A : Subalgebra ℚ (Polynomial ℚ) :=
      { carrier := {f : Polynomial ℚ | f.eval 1 = f.eval (-1)}
        mul_mem' := fun {f g} hf hg ↦ by
          change f.eval 1 = f.eval (-1) at hf; change g.eval 1 = g.eval (-1) at hg
          change (f * g).eval 1 = (f * g).eval (-1); simp [Polynomial.eval_mul, hf, hg]
        one_mem' := by simp
        add_mem' := fun {f g} hf hg ↦ by
          change f.eval 1 = f.eval (-1) at hf; change g.eval 1 = g.eval (-1) at hg
          change (f + g).eval 1 = (f + g).eval (-1); simp [Polynomial.eval_add, hf, hg]
        zero_mem' := by simp
        algebraMap_mem' := fun q ↦ by simp }
    let m₂ : Ideal (Polynomial ℚ) := Ideal.span {Polynomial.X - 1}
    have hm₂ : m₂.IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible (Polynomial.irreducible_X_sub_C (1 : ℚ))
    let m₁ : Ideal A := m₂.comap A.val.toRingHom
    have : m₁.IsPrime := Ideal.IsPrime.comap _
    have : m₂.LiesOver m₁ := ⟨rfl⟩
    let R₁ := Localization.AtPrime m₁
    let R₂ := Localization.AtPrime m₂
    let _ : Algebra R₁ R₂ := Localization.AtPrime.algebraOfLiesOver m₁ m₂
    Nontrivial R₁ ∧ Nontrivial R₂ ∧ IsNoetherianRing R₁ ∧ IsNoetherianRing R₂ ∧
      Dominates R₁ R₂ ∧ HasFiniteRelTrdeg R₁ R₂ ∧
      (∃ _ : IsLocalHom (algebraMap R₁ R₂),
        ringKrullDim R₁ + (enatRelTrdeg R₁ R₂ : WithBot ℕ∞) =
          ringKrullDim R₂ + (enatResTrdeg R₁ R₂ : WithBot ℕ∞)) ∧
      ¬ IsAnalyticallyIrreducible R₁ ∧ ¬ IsKrullSubspace R₁ R₂ := by
  intro A m₂ hm₂ m₁ _ _ R₁ R₂ _
  have hA_def : A = nodalCubicSubalgebra := by ext; rfl
  have hX2 : (Polynomial.X ^ 2 - 1 : Polynomial ℚ) ∈ A := by
    change Polynomial.eval 1 _ = Polynomial.eval (-1) _; norm_num
  have : Algebra.FiniteType ℚ A := by
    have hA : A = Algebra.adjoin ℚ (({(Polynomial.X ^ 2 - 1 : Polynomial ℚ),
        Polynomial.X * (Polynomial.X ^ 2 - 1)} : Finset (Polynomial ℚ)) :
        Set (Polynomial ℚ)) := by
      rw [hA_def]
      simpa [Finset.coe_insert, Finset.coe_singleton] using nodalCubicSubalgebra_eq_adjoin
    obtain ⟨t, _, ht⟩ := adjoin_finset_top (A := ℚ)
      ({(Polynomial.X ^ 2 - 1 : Polynomial ℚ), Polynomial.X * (Polynomial.X ^ 2 - 1)} :
        Finset (Polynomial ℚ))
    exact hA ▸ ⟨⟨t, ht⟩⟩
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℚ A
  have : IsScalarTower A R₁ R₂ := by
    refine IsScalarTower.of_algebraMap_eq fun x ↦ ?_
    rw [IsScalarTower.algebraMap_apply A (Polynomial ℚ) R₂]
    exact (Localization.localRingHom_to_map m₁ m₂ A.val.toRingHom rfl x).symm
  have hA_int : Algebra.IsIntegral A (Polynomial ℚ) := by
    refine ⟨fun f ↦ ?_⟩
    have hX_int : IsIntegral A (Polynomial.X : Polynomial ℚ) := by
      refine ⟨Polynomial.X ^ 2 - Polynomial.C (⟨Polynomial.X ^ 2 - 1, hX2⟩ + 1 : A),
        Polynomial.monic_X_pow_sub_C _ (by norm_num), ?_⟩
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
      change (Polynomial.X : Polynomial ℚ) ^ 2 - ((Polynomial.X ^ 2 - 1) + 1) = 0; ring
    induction f using Polynomial.induction_on' with
    | add p q hp hq => exact hp.add hq
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      exact (isIntegral_algebraMap (x := (⟨Polynomial.C a, by simp [A]⟩ : A))).mul
        (hX_int.pow n)
  have hR₁R₂_inj : Function.Injective (algebraMap R₁ R₂) := by
    rw [RingHom.injective_iff_ker_eq_bot, eq_bot_iff]
    intro z hz
    obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq m₁.primeCompl z
    have ha0 : algebraMap A R₂ a = 0 := by
      have hspec : algebraMap R₁ R₂ (algebraMap A R₁ s) *
          algebraMap R₁ R₂ (IsLocalization.mk' R₁ a s) = algebraMap A R₂ a := by
        rw [← map_mul, IsLocalization.mk'_spec', ← IsScalarTower.algebraMap_apply A R₁ R₂]
      rw [RingHom.mem_ker.mp hz, mul_zero] at hspec; exact hspec.symm
    have hAR₂_inj : Function.Injective (algebraMap A R₂) := by
      rw [IsScalarTower.algebraMap_eq A (Polynomial ℚ) R₂]
      exact (IsLocalization.injective R₂ m₂.primeCompl_le_nonZeroDivisors).comp
        Subtype.val_injective
    rw [Ideal.mem_bot, hAR₂_inj (ha0.trans (map_zero _).symm), IsLocalization.mk'_zero]
  have hloc : IsLocalHom (algebraMap R₁ R₂) :=
    Localization.isLocalHom_localRingHom m₁ m₂ A.val.toRingHom rfl
  have hdom : Dominates R₁ R₂ := ⟨hR₁R₂_inj, hloc⟩
  have hm₂_ht : m₂.height = 1 :=
    IsPrincipalIdealRing.height_eq_one_of_isMaximal m₂ (Polynomial.not_isField ℚ)
  have hm₁_ht : m₁.height = 1 := by
    have : FaithfulSMul A (Polynomial ℚ) :=
      (faithfulSMul_iff_algebraMap_injective _ _).mpr Subtype.val_injective
    have heq_ht := Ideal.height_eq_height_under_of_isIntegral_of_finiteType (R := A) ℚ m₂
    rw [hm₂_ht] at heq_ht; exact heq_ht.symm
  have hdim₁ : ringKrullDim R₁ = 1 := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height m₁, hm₁_ht]; rfl
  have hdim₂ : ringKrullDim R₂ = 1 := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height m₂, hm₂_ht]; rfl
  have hrel0 : relTrdeg R₁ R₂ = 0 := by
    have : Algebra.IsAlgebraic (Polynomial ℚ) R₂ := IsLocalization.isAlgebraic R₂ m₂.primeCompl
    have : Algebra.IsAlgebraic A R₂ := Algebra.IsAlgebraic.trans A (Polynomial ℚ) R₂
    have : Algebra.IsAlgebraic R₁ R₂ := Algebra.IsAlgebraic.extendScalars (R := A)
      (IsLocalization.injective R₁ m₁.primeCompl_le_nonZeroDivisors)
    exact trdeg_eq_zero
  have hfin : HasFiniteRelTrdeg R₁ R₂ := by
    rw [hasFiniteRelTrdeg_iff, ← relTrdeg_def, hrel0]; exact Cardinal.aleph0_pos
  have hres0 : resTrdeg R₁ R₂ = 0 := trdeg_eq_zero_of_surjective fun y ↦ by
    obtain ⟨z, rfl⟩ := residue_surjective y
    obtain ⟨f, ⟨s, hs⟩, rfl⟩ := IsLocalization.exists_mk'_eq m₂.primeCompl z
    have hs1 : s.eval 1 ≠ 0 := fun h0 ↦ hs <| by
      change s ∈ Ideal.span {Polynomial.X - 1}
      rw [Ideal.mem_span_singleton, ← Polynomial.C_1, Polynomial.dvd_iff_isRoot]; exact h0
    refine ⟨residue R₁ (algebraMap A R₁
      ⟨Polynomial.C (f.eval 1 / s.eval 1), by simp [A]⟩), ?_⟩
    rw [ResidueField.algebraMap_residue, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
    have hmul : algebraMap (Polynomial ℚ) R₂ s *
        (algebraMap R₁ R₂ (algebraMap A R₁
          ⟨Polynomial.C (f.eval 1 / s.eval 1), by simp [A]⟩) -
          IsLocalization.mk' R₂ f ⟨s, hs⟩) ∈ maximalIdeal R₂ := by
      rw [mul_sub, IsLocalization.mk'_spec' R₂ f ⟨s, hs⟩,
        ← IsScalarTower.algebraMap_apply A R₁ R₂,
        IsScalarTower.algebraMap_apply A (Polynomial ℚ) R₂, ← map_mul, ← map_sub,
        IsLocalization.AtPrime.to_map_mem_maximal_iff R₂ m₂]
      change _ ∈ Ideal.span {Polynomial.X - 1}
      rw [Ideal.mem_span_singleton, ← Polynomial.C_1, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]
      change Polynomial.eval 1 (s * Polynomial.C (f.eval 1 / s.eval 1) - f) = 0
      rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, mul_div_cancel₀ _ hs1,
        sub_self]
    rcases (maximalIdeal.isMaximal R₂).isPrime.mem_or_mem hmul with hsM | hsubM
    · exact absurd ((IsLocalization.AtPrime.to_map_mem_maximal_iff R₂ m₂ s).mp hsM) hs
    · exact hsubM
  have heq : ringKrullDim R₁ + (enatRelTrdeg R₁ R₂ : WithBot ℕ∞) =
      ringKrullDim R₂ + (enatResTrdeg R₁ R₂ : WithBot ℕ∞) := by
    rw [hdim₁, hdim₂, enatRelTrdeg, hrel0, map_zero, enatResTrdeg, hres0, map_zero]
  have hnot_krull : ¬ IsKrullSubspace R₁ R₂ := by
    let m₁' : Ideal nodalCubicSubalgebra := m₂.comap nodalCubicSubalgebra.val.toRingHom
    have : m₁'.IsPrime := Ideal.IsPrime.comap _
    have : m₂.LiesOver m₁' := ⟨rfl⟩
    exact nodalCubic_not_isKrullSubspace m₂ rfl m₁' rfl
  have hnot_irr : ¬ IsAnalyticallyIrreducible R₁ := fun hirr ↦
    hnot_krull (isKrullSubspace_of_ringKrullDim_add_eq hdom hirr hfin heq)
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance, hdom, hfin, ⟨hloc, heq⟩,
    hnot_irr, hnot_krull⟩

end Witnesses

end IsLocalRing
