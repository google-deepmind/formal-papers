module

public import PaperLib.RingTheory.AdicCompletion.Dimension
public import PaperLib.RingTheory.CohenMacaulay.Permanence.Basic
public import TauCeti.RingTheory.UniversallyCatenary

import PaperLib.RingTheory.CohenMacaulay.Permanence.Flat
import PaperLib.RingTheory.KrullDimension.PowerSeries
import Mathlib.Algebra.Polynomial.Basis
import TauCeti.RingTheory.AdicCompletion.LocalRing
import TauCeti.RingTheory.CohenMacaulay.Catenary
import TauCeti.RingTheory.CohenMacaulay.Flat
import TauCeti.RingTheory.Jacobson.Basic
import TauCeti.RingTheory.KrullDimension.Module
import TauCeti.RingTheory.Localization.Module

/-!
# Completion, Polynomial, Power Series, and Product Permanence for Cohen–Macaulay Rings

Establishes `𝔪`-adic completion invariance (`AdicCompletion.isCohenMacaulayRing_maximalIdeal_iff`,
re-exporting module-level completion results from
`PaperLib.RingTheory.AdicCompletion.Dimension`), unconditional two-way Cohen–Macaulay
equivalences for univariate and multivariate polynomial rings, Laurent polynomial rings, univariate
and multivariate formal power series rings (via maximal ideal classification and local quotient
`R⟦X⟧_M ⧸ X R⟦X⟧_M ≃+* R_m`), binary and finite Cartesian products, universal catenarity of
Cohen–Macaulay rings, and `[Nontrivial]` positive and negative witnesses.

## Main declarations

* `AdicCompletion.depth_maximalIdeal_eq`, `AdicCompletion.depth_self_maximalIdeal_eq`,
  `AdicCompletion.supportDim_maximalIdeal_eq`, `AdicCompletion.isCohenMacaulay_maximalIdeal_iff`,
  `AdicCompletion.isCohenMacaulayRing_maximalIdeal_iff`,
  `AdicCompletion.instIsCohenMacaulayMaximalIdeal`.
* `Polynomial.isCohenMacaulay_iff`, `Polynomial.instIsCohenMacaulay`,
  `MvPolynomial.isCohenMacaulay_iff`, `MvPolynomial.instIsCohenMacaulay`,
  `LaurentPolynomial.isCohenMacaulay_iff`, `LaurentPolynomial.instIsCohenMacaulay`.
* `PowerSeries.coeffIdeal`, `PowerSeries.coeffIdeal_def`, `PowerSeries.mem_coeffIdeal_iff`,
  `PowerSeries.comap_constantCoeff_eq_map_C_sup_span_X`,
  `PowerSeries.comap_constantCoeff_eq_coeffIdeal_sup_span_X`,
  `PowerSeries.isMaximal_iff_X_mem_and_isMaximal_map`,
  `PowerSeries.isMaximal_comap_constantCoeff_iff`,
  `PowerSeries.isMaximal_iff_existsUnique_comap_constantCoeff`,
  `PowerSeries.instIsPrimeComapConstantCoeff`,
  `PowerSeries.algebraMap_X_mem_maximalIdeal_localization`,
  `PowerSeries.isSMulRegular_algebraMap_X_localization`,
  `PowerSeries.localizationQuotientSpanXEquiv`,
  `PowerSeries.localizationQuotientSpanXEquiv_mk_algebraMap`,
  `PowerSeries.localizationQuotientSpanXEquiv_symm_algebraMap`,
  `PowerSeries.isCohenMacaulay_iff`, `PowerSeries.instIsCohenMacaulay`,
  `MvPowerSeries.isCohenMacaulay_iff`, `MvPowerSeries.instIsCohenMacaulay`.
* `Ideal.prodLocalizationInlEquiv`, `Ideal.prodLocalizationInlEquiv_algebraMap`,
  `Ideal.prodLocalizationInlEquiv_symm_algebraMap`, `Ideal.prodLocalizationInrEquiv`,
  `Ideal.prodLocalizationInrEquiv_algebraMap`, `Ideal.prodLocalizationInrEquiv_symm_algebraMap`,
  `TauCeti.Ring.isCohenMacaulay_prod_iff`, `TauCeti.Ring.instIsCohenMacaulayProd`,
  `TauCeti.Ring.isCohenMacaulay_pi_iff`, `TauCeti.Ring.instIsCohenMacaulayPi`,
  `TauCeti.Ring.IsCohenMacaulay.instIsUniversallyCatenary`.
* `Module.isGloballyCohenMacaulay_int_quotient_span_six`,
  `TauCeti.Ring.isCohenMacaulay_powerSeries_zmod_four`,
  `TauCeti.Ring.isCohenMacaulay_laurentPolynomial_int`,
  `Module.not_isGloballyCohenMacaulay_int_prod_zmod_two`.
-/

public section
universe u v
open IsLocalRing
open scoped PowerSeries LaurentPolynomial

/-! ### 1. Completion, polynomial, and Laurent polynomial permanence -/

namespace AdicCompletion
section MaximalIdealCompletion
variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

/-- The `𝔪`-adic completion of a Noetherian local ring `R` is Cohen–Macaulay iff `R` is. -/
theorem isCohenMacaulayRing_maximalIdeal_iff :
    TauCeti.Ring.IsCohenMacaulay (AdicCompletion (maximalIdeal R) R) ↔
      TauCeti.Ring.IsCohenMacaulay R := by
  rw [TauCeti.Ring.isCohenMacaulay_iff_of_isLocalRing,
    TauCeti.Ring.isCohenMacaulay_iff_of_isLocalRing,
    Module.isCohenMacaulay_iff_depth_eq, Module.isCohenMacaulay_iff_depth_eq,
    Module.supportDim_self_eq_ringKrullDim, Module.supportDim_self_eq_ringKrullDim,
    depth_self_maximalIdeal_eq, TauCeti.AdicCompletion.ringKrullDim_eq le_rfl]

/-- The `𝔪`-adic completion of a Cohen–Macaulay local ring is a Cohen–Macaulay ring. -/
instance instIsCohenMacaulayMaximalIdeal {A : Type u} [CommRing A] [IsLocalRing A]
    [TauCeti.Ring.IsCohenMacaulay A] :
    TauCeti.Ring.IsCohenMacaulay (AdicCompletion (maximalIdeal A) A) :=
  isCohenMacaulayRing_maximalIdeal_iff.mpr inferInstance
end MaximalIdealCompletion
end AdicCompletion

section PolynomialAndLaurent
private theorem faithfullyFlat_of_free_or_subsingleton {R : Type u} (S : Type v) [CommRing R]
    [CommRing S] [Algebra R S] (hfree : Nontrivial R → Module.Free R S ∧ Nontrivial S) :
    Module.FaithfullyFlat R S := by
  rcases subsingleton_or_nontrivial R with _ | hR
  · rw [Module.FaithfullyFlat.iff_flat_and_lTensor_reflects_triviality]
    have : Subsingleton S := Algebra.subsingleton R S
    refine ⟨Module.Flat.iff_rTensor_injective'.mpr fun _ _ _ _ ↦ Subsingleton.elim _ _,
      fun N _ _ _ ↦ ⟨fun x y ↦ ?_⟩⟩
    rw [← one_smul R x, ← one_smul R y, Subsingleton.elim (1 : R) 0, zero_smul, zero_smul]
  · obtain ⟨_, _⟩ := hfree hR; infer_instance

namespace Polynomial
/-- For any commutative ring `R`, `Polynomial R` is Cohen–Macaulay iff `R` is Cohen–Macaulay. -/
@[simp] theorem isCohenMacaulay_iff {R : Type u} [CommRing R] :
    TauCeti.Ring.IsCohenMacaulay (Polynomial R) ↔ TauCeti.Ring.IsCohenMacaulay R := by
  have : Module.FaithfullyFlat R (Polynomial R) :=
    faithfullyFlat_of_free_or_subsingleton (Polynomial R) fun _ ↦
      ⟨Module.Free.of_basis (Polynomial.basisMonomials R), inferInstance⟩
  exact ⟨fun _ ↦ .of_faithfullyFlat (Polynomial R), fun h ↦
    TauCeti.Ring.isCohenMacaulay_iff_forall_localization.mpr
      (Polynomial.isCohenMacaulay_localization_atPrime h.isCohenMacaulay_localization)⟩

/-- Univariate polynomial rings over Cohen–Macaulay rings are Cohen–Macaulay. -/
instance instIsCohenMacaulay {R : Type u} [CommRing R] [TauCeti.Ring.IsCohenMacaulay R] :
    TauCeti.Ring.IsCohenMacaulay (Polynomial R) := isCohenMacaulay_iff.mpr inferInstance
end Polynomial

namespace MvPolynomial
/-- For any commutative ring `R` and finite `σ`, `MvPolynomial σ R` is Cohen–Macaulay iff `R` is. -/
@[simp] theorem isCohenMacaulay_iff {R : Type u} {σ : Type v} [CommRing R] [Finite σ] :
    TauCeti.Ring.IsCohenMacaulay (MvPolynomial σ R) ↔ TauCeti.Ring.IsCohenMacaulay R := by
  have : Module.FaithfullyFlat R (MvPolynomial σ R) :=
    faithfullyFlat_of_free_or_subsingleton (MvPolynomial σ R) fun _ ↦
      ⟨Module.Free.of_basis (MvPolynomial.basisMonomials σ R), inferInstance⟩
  exact ⟨fun _ ↦ .of_faithfullyFlat (MvPolynomial σ R), fun h ↦
    TauCeti.Ring.isCohenMacaulay_iff_forall_localization.mpr
      (MvPolynomial.isCohenMacaulay_localization_atPrime h.isCohenMacaulay_localization)⟩

/-- Multivariate polynomial rings in finitely many variables over Cohen–Macaulay rings are
Cohen–Macaulay. -/
instance instIsCohenMacaulay {R : Type u} {σ : Type v} [CommRing R] [Finite σ]
    [TauCeti.Ring.IsCohenMacaulay R] : TauCeti.Ring.IsCohenMacaulay (MvPolynomial σ R) :=
  isCohenMacaulay_iff.mpr inferInstance
end MvPolynomial

namespace LaurentPolynomial
/-- For any commutative ring `R`, `R[T;T⁻¹]` is Cohen–Macaulay iff `R` is Cohen–Macaulay. -/
@[simp] theorem isCohenMacaulay_iff {R : Type u} [CommRing R] :
    TauCeti.Ring.IsCohenMacaulay R[T;T⁻¹] ↔ TauCeti.Ring.IsCohenMacaulay R := by
  have : Module.FaithfullyFlat R R[T;T⁻¹] :=
    faithfullyFlat_of_free_or_subsingleton R[T;T⁻¹] fun _ ↦ ⟨inferInstance, inferInstance⟩
  exact ⟨fun _ ↦ .of_faithfullyFlat R[T;T⁻¹], fun _ ↦
    TauCeti.Ring.IsCohenMacaulay.of_isLocalization
      (Submonoid.powers (Polynomial.X : Polynomial R)) R[T;T⁻¹]⟩

/-- Laurent polynomial rings over Cohen–Macaulay rings are Cohen–Macaulay. -/
instance instIsCohenMacaulay {R : Type u} [CommRing R] [TauCeti.Ring.IsCohenMacaulay R] :
    TauCeti.Ring.IsCohenMacaulay R[T;T⁻¹] := isCohenMacaulay_iff.mpr inferInstance
end LaurentPolynomial
end PolynomialAndLaurent

/-! ### 2. Formal power series rings -/

namespace PowerSeries
section CoeffIdeal
variable {R : Type u} [Semiring R]
/-- The ideal of formal power series in `R⟦X⟧` all of whose coefficients lie in `I : Ideal R`. -/
@[expose] def coeffIdeal (I : Ideal R) : Ideal R⟦X⟧ where
  carrier := {f : R⟦X⟧ | ∀ n : ℕ, coeff n f ∈ I}
  zero_mem' n := by rw [map_zero]; exact I.zero_mem
  add_mem' hf hg n := by rw [map_add]; exact I.add_mem (hf n) (hg n)
  smul_mem' c _ hf n := by
    rw [smul_eq_mul, coeff_mul]; exact I.sum_mem fun p _ ↦ I.mul_mem_left _ (hf p.2)

/-- Definitional carrier equality for `PowerSeries.coeffIdeal I`. -/
theorem coeffIdeal_def (I : Ideal R) : (coeffIdeal I : Set R⟦X⟧) = {f | ∀ n, coeff n f ∈ I} := rfl

/-- A formal power series belongs to `PowerSeries.coeffIdeal I` iff all its coefficients lie in
`I`. -/
@[grind =] theorem mem_coeffIdeal_iff {I : Ideal R} {f : R⟦X⟧} :
    f ∈ coeffIdeal I ↔ ∀ n : ℕ, coeff n f ∈ I := Iff.rfl

/-- For every ideal `m` of `R`, the preimage `m.comap PowerSeries.constantCoeff` equals
`coeffIdeal m ⊔ Ideal.span {PowerSeries.X}`. -/
theorem comap_constantCoeff_eq_coeffIdeal_sup_span_X (m : Ideal R) :
    m.comap (constantCoeff (R := R)) = coeffIdeal m ⊔ Ideal.span {X} := by
  refine le_antisymm ?_ (sup_le (fun f hf ↦ ?_) ?_)
  · rw [comap_constantCoeff_eq_map_C_sup_span_X]
    refine sup_le_sup_right (show m.map (C (R := R)) ≤ coeffIdeal m from
      Ideal.map_le_iff_le_comap.mpr fun _ hr n ↦ ?_) _
    rw [coeff_C]; split_ifs <;> [exact hr; exact m.zero_mem]
  · rw [Ideal.mem_comap, ← coeff_zero_eq_constantCoeff]; exact hf 0
  · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, constantCoeff_X]; exact m.zero_mem
end CoeffIdeal

section MaximalAndLocalization
variable {R : Type u} [CommRing R]
private theorem X_mem_of_isMaximal (M : Ideal R⟦X⟧) [hM : M.IsMaximal] : (X : R⟦X⟧) ∈ M := by
  have hjac : (X : R⟦X⟧) ∈ (⊥ : Ideal R⟦X⟧).jacobson := by
    rw [Ideal.jacobson_bot, TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
    exact fun _ ↦ isUnit_iff_constantCoeff.mpr (by simp)
  exact sInf_le (s := {I : Ideal R⟦X⟧ | ⊥ ≤ I ∧ I.IsMaximal}) ⟨bot_le, hM⟩ hjac

private theorem comap_map_constantCoeff_of_X_mem {M : Ideal R⟦X⟧} (hXM : (X : R⟦X⟧) ∈ M) :
    (M.map (constantCoeff (R := R))).comap (constantCoeff (R := R)) = M := by
  have hker : RingHom.ker (constantCoeff (R := R)) ≤ M := by
    rw [PowerSeries.ker_constantCoeff, Ideal.span_singleton_le_iff_mem]; exact hXM
  rw [Ideal.comap_map_of_surjective (constantCoeff (R := R)) constantCoeff_surj,
    ← RingHom.ker_eq_comap_bot, sup_eq_left.mpr hker]

/-- An ideal `M` of `R⟦X⟧` is maximal iff `PowerSeries.X ∈ M` and `M.map PowerSeries.constantCoeff`
is maximal in `R`. -/
theorem isMaximal_iff_X_mem_and_isMaximal_map {M : Ideal R⟦X⟧} :
    M.IsMaximal ↔ (X : R⟦X⟧) ∈ M ∧ (M.map (constantCoeff (R := R))).IsMaximal := by
  refine ⟨fun _ ↦ ?_, fun ⟨hXM, _⟩ ↦ ?_⟩
  · have hX := X_mem_of_isMaximal M
    have hker : RingHom.ker (constantCoeff (R := R)) ≤ M := by
      rw [PowerSeries.ker_constantCoeff, Ideal.span_singleton_le_iff_mem]; exact hX
    exact ⟨hX, Ideal.IsMaximal.map_of_surjective_of_ker_le constantCoeff_surj hker⟩
  · exact comap_map_constantCoeff_of_X_mem hXM ▸
      Ideal.comap_isMaximal_of_surjective (constantCoeff (R := R)) constantCoeff_surj

/-- The preimage `m.comap PowerSeries.constantCoeff` is maximal in `R⟦X⟧` if and only if `m` is
maximal in `R`. -/
@[simp, grind =] theorem isMaximal_comap_constantCoeff_iff {m : Ideal R} :
    (m.comap (constantCoeff (R := R))).IsMaximal ↔ m.IsMaximal :=
  ⟨fun hM ↦ Ideal.map_comap_of_surjective (constantCoeff (R := R)) constantCoeff_surj m ▸
      (isMaximal_iff_X_mem_and_isMaximal_map.mp hM).2,
    fun _ ↦ Ideal.comap_isMaximal_of_surjective (constantCoeff (R := R)) constantCoeff_surj⟩

/-- An ideal `M` of `R⟦X⟧` is maximal if and only if `M = m.comap PowerSeries.constantCoeff` for a
unique maximal ideal `m` of `R`. -/
theorem isMaximal_iff_existsUnique_comap_constantCoeff {M : Ideal R⟦X⟧} :
    M.IsMaximal ↔ ∃! m : Ideal R, m.IsMaximal ∧ M = m.comap (constantCoeff (R := R)) := by
  refine ⟨fun hM ↦ ?_, fun h ↦ let ⟨m, hm⟩ := h.exists;
    hm.2 ▸ isMaximal_comap_constantCoeff_iff.mpr hm.1⟩
  obtain ⟨hXM, hm⟩ := isMaximal_iff_X_mem_and_isMaximal_map.mp hM
  refine ⟨M.map (constantCoeff (R := R)), ⟨hm, (comap_map_constantCoeff_of_X_mem hXM).symm⟩,
    fun m' hm' ↦ ?_⟩
  rw [hm'.2, Ideal.map_comap_of_surjective (constantCoeff (R := R)) constantCoeff_surj]

/-- Preimages of prime ideals of `R` under `PowerSeries.constantCoeff` are prime in `R⟦X⟧`. -/
instance instIsPrimeComapConstantCoeff (m : Ideal R) [m.IsPrime] :
    (m.comap (constantCoeff (R := R))).IsPrime :=
  Ideal.IsPrime.comap (constantCoeff (R := R))

/-- For any prime `m` of `R`, `PowerSeries.X` maps into the maximal ideal of `R⟦X⟧_M`. -/
theorem algebraMap_X_mem_maximalIdeal_localization (m : Ideal R) [m.IsPrime] :
    algebraMap R⟦X⟧ (Localization.AtPrime (m.comap (constantCoeff (R := R)))) X ∈
      maximalIdeal (Localization.AtPrime (m.comap (constantCoeff (R := R)))) :=
  (IsLocalization.AtPrime.to_map_mem_maximal_iff _ (m.comap (constantCoeff (R := R))) X).mpr
    (by simp)

/-- For any prime `m` of `R`, `PowerSeries.X` maps to a nonzerodivisor in `R⟦X⟧_M`. -/
theorem isSMulRegular_algebraMap_X_localization (m : Ideal R) [m.IsPrime] :
    IsSMulRegular (Localization.AtPrime (m.comap (PowerSeries.constantCoeff (R := R))))
      (algebraMap R⟦X⟧
        (Localization.AtPrime (m.comap (PowerSeries.constantCoeff (R := R)))) PowerSeries.X) := by
  let M : Ideal R⟦X⟧ := m.comap (PowerSeries.constantCoeff (R := R))
  have hXmem : (PowerSeries.X : R⟦X⟧) ∈ nonZeroDivisors R⟦X⟧ := MvPowerSeries.X_mem_nonZeroDivisors
  have hX : IsSMulRegular R⟦X⟧ (PowerSeries.X : R⟦X⟧) := fun f g hfg ↦ sub_eq_zero.mp <|
    (mem_nonZeroDivisors_iff.mp hXmem).2 (f - g) (by simpa [sub_mul, smul_eq_mul, mul_comm,
      sub_eq_zero] using hfg)
  exact (LocalizedModule.equivLocalization M.primeCompl).isSMulRegular_congr' _ |>.mp <|
    IsSMulRegular.of_isLocalizedModule (S := Localization.AtPrime M) M.primeCompl
      (LocalizedModule.mkLinearMap M.primeCompl R⟦X⟧) hX

private noncomputable def locToBase (m : Ideal R) [m.IsPrime] :
    Localization.AtPrime (m.comap (PowerSeries.constantCoeff (R := R))) →+*
      Localization.AtPrime m :=
  IsLocalization.lift (M := (m.comap (PowerSeries.constantCoeff (R := R))).primeCompl)
    (g := (algebraMap R (Localization.AtPrime m)).comp (PowerSeries.constantCoeff (R := R)))
    fun s ↦ IsLocalization.map_units (Localization.AtPrime m)
      (⟨PowerSeries.constantCoeff s.val, s.property⟩ : m.primeCompl)

private theorem locToBase_surjective (m : Ideal R) [m.IsPrime] :
    Function.Surjective (locToBase m) := fun z ↦ by
  obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.surj m.primeCompl z
  have hsM : PowerSeries.C (s : R) ∈ (m.comap (PowerSeries.constantCoeff (R := R))).primeCompl := by
    change PowerSeries.constantCoeff (PowerSeries.C (s : R)) ∉ m
    rw [PowerSeries.constantCoeff_C]; exact s.property
  refine ⟨IsLocalization.mk' _ (PowerSeries.C r) ⟨PowerSeries.C (s : R), hsM⟩, ?_⟩
  rw [locToBase, IsLocalization.lift_mk'_spec]
  simpa [RingHom.comp_apply, PowerSeries.constantCoeff_C, mul_comm] using hrs.symm

private theorem ker_locToBase (m : Ideal R) [m.IsPrime] :
    RingHom.ker (locToBase m) = Ideal.span {algebraMap R⟦X⟧ _ PowerSeries.X} := by
  let M : Ideal R⟦X⟧ := m.comap (PowerSeries.constantCoeff (R := R))
  let A := Localization.AtPrime M
  refine le_antisymm (fun x hx ↦ ?_) ?_
  · obtain ⟨⟨f, s⟩, hfs⟩ := IsLocalization.surj M.primeCompl x
    have h0 : algebraMap R (Localization.AtPrime m) (PowerSeries.constantCoeff f) = 0 := by
      have h1 := congrArg (locToBase m) hfs
      rw [map_mul, RingHom.mem_ker.mp hx, zero_mul, locToBase, IsLocalization.lift_eq] at h1
      exact h1.symm
    obtain ⟨c, hc⟩ := (IsLocalization.map_eq_zero_iff m.primeCompl (Localization.AtPrime m) _).mp h0
    obtain ⟨g, hg⟩ := PowerSeries.X_dvd_iff.mpr
      (by simpa [map_mul, PowerSeries.constantCoeff_C] using hc :
        PowerSeries.constantCoeff (PowerSeries.C (c : R) * f) = 0)
    have hcM : PowerSeries.C (c : R) ∈ M.primeCompl := by
      change PowerSeries.constantCoeff (PowerSeries.C (c : R)) ∉ m
      rw [PowerSeries.constantCoeff_C]; exact c.property
    have hsM : PowerSeries.C (c : R) * (s : R⟦X⟧) ∈ M.primeCompl :=
        M.primeCompl.mul_mem hcM s.property
    refine (?_ : x = IsLocalization.mk' A g ⟨_, hsM⟩ * algebraMap R⟦X⟧ A PowerSeries.X) ▸
      Ideal.mem_span_singleton.mpr ⟨_, mul_comm _ _⟩
    refine (IsLocalization.map_units A ⟨_, hsM⟩).mul_left_inj.mp ?_
    calc
      x * algebraMap R⟦X⟧ A (PowerSeries.C (c : R) * (s : R⟦X⟧))
          = (x * algebraMap R⟦X⟧ A s) * algebraMap R⟦X⟧ A (PowerSeries.C (c : R)) := by
            rw [map_mul]; ring
      _ = algebraMap R⟦X⟧ A (PowerSeries.C (c : R) * f) := by rw [hfs, ← map_mul, mul_comm]
      _ = IsLocalization.mk' A g ⟨_, hsM⟩ * algebraMap R⟦X⟧ A PowerSeries.X *
            algebraMap R⟦X⟧ A (PowerSeries.C (c : R) * (s : R⟦X⟧)) := by
            rw [mul_right_comm, IsLocalization.mk'_spec, hg, map_mul, mul_comm]
  · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, locToBase, IsLocalization.lift_eq,
      RingHom.comp_apply, PowerSeries.constantCoeff_X, map_zero]

/-- Canonical ring isomorphism `R⟦X⟧_M ⧸ X R⟦X⟧_M ≃+* R_m` for `M = m.comap constantCoeff`. -/
noncomputable def localizationQuotientSpanXEquiv (m : Ideal R) [m.IsPrime] :
    (Localization.AtPrime (m.comap (PowerSeries.constantCoeff (R := R))) ⧸
        Ideal.span (Set.singleton (algebraMap R⟦X⟧
          (Localization.AtPrime (m.comap (PowerSeries.constantCoeff (R := R)))) PowerSeries.X)))
      ≃+* Localization.AtPrime m :=
  (Ideal.quotEquivOfEq (ker_locToBase m).symm).trans
    (RingHom.quotientKerEquivOfSurjective (locToBase_surjective m))

/-- Evaluation of `localizationQuotientSpanXEquiv` on images from `R⟦X⟧`. -/
theorem localizationQuotientSpanXEquiv_mk_algebraMap (m : Ideal R) [m.IsPrime] (f : R⟦X⟧) :
    localizationQuotientSpanXEquiv m (Ideal.Quotient.mk _ (algebraMap R⟦X⟧ _ f)) =
      algebraMap R (Localization.AtPrime m) (PowerSeries.constantCoeff f) := by
  change RingHom.quotientKerEquivOfSurjective (locToBase_surjective m)
      (Ideal.Quotient.mk _ (algebraMap R⟦X⟧ _ f)) = _
  rw [RingHom.quotientKerEquivOfSurjective_apply_mk, locToBase, IsLocalization.lift_eq,
    RingHom.comp_apply]

/-- Evaluation of `(localizationQuotientSpanXEquiv m).symm` on images from `R`. -/
@[simp] theorem localizationQuotientSpanXEquiv_symm_algebraMap (m : Ideal R) [m.IsPrime] (r : R) :
    (localizationQuotientSpanXEquiv m).symm (algebraMap R (Localization.AtPrime m) r) =
      Ideal.Quotient.mk _ (algebraMap R⟦X⟧ _ (PowerSeries.C r)) := by
  apply (localizationQuotientSpanXEquiv m).injective
  rw [RingEquiv.apply_symm_apply, localizationQuotientSpanXEquiv_mk_algebraMap,
    PowerSeries.constantCoeff_C]
end MaximalAndLocalization

/-- For any commutative ring `R`, `R⟦X⟧` is Cohen–Macaulay iff `R` is Cohen–Macaulay. -/
theorem isCohenMacaulay_iff {R : Type u} [CommRing R] :
    TauCeti.Ring.IsCohenMacaulay R⟦X⟧ ↔ TauCeti.Ring.IsCohenMacaulay R := by
  have hnoeth : IsNoetherianRing R⟦X⟧ ↔ IsNoetherianRing R :=
    ⟨fun _ ↦ isNoetherianRing_of_surjective R⟦X⟧ R
      (PowerSeries.constantCoeff (R := R)) PowerSeries.constantCoeff_surj, fun _ ↦ inferInstance⟩
  have hloc (m : Ideal R) [m.IsMaximal] [IsNoetherianRing R] :
      Module.IsCohenMacaulay
          (Localization.AtPrime (m.comap (PowerSeries.constantCoeff (R := R))))
          (Localization.AtPrime (m.comap (PowerSeries.constantCoeff (R := R)))) ↔
        Module.IsCohenMacaulay (Localization.AtPrime m) (Localization.AtPrime m) := by
    have : IsNoetherianRing R⟦X⟧ := inferInstance
    let A := Localization.AtPrime (m.comap (PowerSeries.constantCoeff (R := R)))
    set x := algebraMap R⟦X⟧ A PowerSeries.X
    have hx_reg : @IsSMulRegular A A DistribMulAction.toDistribSMul.toSMul x :=
      isSMulRegular_algebraMap_X_localization m
    let eQuot : QuotSMulTop x A ≃ₗ[A] A ⧸ Ideal.span {x} := Submodule.quotEquivOfEq _ _
      (by rw [← Submodule.ideal_span_singleton_smul, Ideal.smul_eq_mul, Ideal.mul_top])
    have : Nontrivial (A ⧸ Ideal.span {x}) :=
      (localizationQuotientSpanXEquiv m).toEquiv.nontrivial
    have : IsLocalRing (A ⧸ Ideal.span {x}) := .of_surjective' _ Ideal.Quotient.mk_surjective
    have : IsNoetherianRing (A ⧸ Ideal.span {x}) :=
      isNoetherianRing_of_surjective A _ _ Ideal.Quotient.mk_surjective
    rw [← Module.isCohenMacaulay_quotSMulTop_iff (M := A) hx_reg
        (algebraMap_X_mem_maximalIdeal_localization m), eQuot.isCohenMacaulay_iff,
      Module.isCohenMacaulay_iff_isCohenMacaulay_of_surjective
        (R := A) (T := A ⧸ Ideal.span {x}) Ideal.Quotient.mk_surjective]
    exact (localizationQuotientSpanXEquiv m).isCohenMacaulay_self_iff
  refine ⟨fun hS ↦ ?_, fun hR ↦ ?_⟩
  · have : IsNoetherianRing R := hnoeth.mp inferInstance
    exact TauCeti.Ring.isCohenMacaulay_iff_forall_isMaximal.mpr fun m _ ↦
      (hloc m).mp (hS.isCohenMacaulay_localization _)
  · have : IsNoetherianRing R⟦X⟧ := hnoeth.mpr inferInstance
    refine TauCeti.Ring.isCohenMacaulay_iff_forall_isMaximal.mpr fun M hM ↦ ?_
    obtain ⟨m, ⟨hm, rfl⟩, -⟩ := isMaximal_iff_existsUnique_comap_constantCoeff.mp hM
    exact (hloc m).mpr (hR.isCohenMacaulay_localization m)

/-- Univariate formal power series over a Cohen–Macaulay ring form a Cohen–Macaulay ring. -/
instance instIsCohenMacaulay {R : Type u} [CommRing R] [TauCeti.Ring.IsCohenMacaulay R] :
    TauCeti.Ring.IsCohenMacaulay R⟦X⟧ := isCohenMacaulay_iff.mpr inferInstance
end PowerSeries

namespace MvPowerSeries
/-- For any commutative ring `R` and finite `σ`, `MvPowerSeries σ R` is Cohen–Macaulay iff
`R` is. -/
@[simp] theorem isCohenMacaulay_iff {R : Type u} {σ : Type v} [CommRing R] [Finite σ] :
    TauCeti.Ring.IsCohenMacaulay (MvPowerSeries σ R) ↔ TauCeti.Ring.IsCohenMacaulay R := by
  induction σ using Finite.induction_empty_option with
  | of_equiv e ih =>
    exact (MvPowerSeries.renameEquiv R e).toRingEquiv.symm.isCohenMacaulay_iff.trans ih
  | h_empty => exact (MvPowerSeries.isEmptyEquiv _ R).toRingEquiv.isCohenMacaulay_iff
  | h_option ih =>
    exact (MvPowerSeries.optionEquivLeft _ R).toRingEquiv.isCohenMacaulay_iff.trans
      (PowerSeries.isCohenMacaulay_iff.trans ih)

/-- Multivariate formal power series in finitely many variables over a Cohen–Macaulay ring form a
Cohen–Macaulay ring. -/
instance instIsCohenMacaulay {R : Type u} {σ : Type v} [CommRing R] [Finite σ]
    [TauCeti.Ring.IsCohenMacaulay R] : TauCeti.Ring.IsCohenMacaulay (MvPowerSeries σ R) :=
  isCohenMacaulay_iff.mpr inferInstance
end MvPowerSeries

/-! ### 3. Finite Cartesian products, universal catenarity, and nontrivial witnesses -/

namespace Ideal
section ProdLocalization
variable {R : Type u} {S : Type v} [CommSemiring R] [CommSemiring S]
private theorem isLocalization_prod_top (p : Ideal R) [p.IsPrime] [(prod p (⊤ : Ideal S)).IsPrime] :
    @IsLocalization (R × S) _ (prod p (⊤ : Ideal S)).primeCompl (Localization.AtPrime p) _
      ((algebraMap R (Localization.AtPrime p)).comp (RingHom.fst R S)).toAlgebra := by
  let _ : Algebra (R × S) (Localization.AtPrime p) :=
    ((algebraMap R (Localization.AtPrime p)).comp (RingHom.fst R S)).toAlgebra
  exact ⟨fun ⟨x, hx⟩ ↦ IsLocalization.map_units _ (⟨x.1, fun h1 ↦ hx ⟨h1, trivial⟩⟩ : p.primeCompl),
    fun z ↦ let ⟨⟨r, s⟩, hrs⟩ := IsLocalization.surj p.primeCompl z
      ⟨((r, 0), ⟨(s, 1), fun h ↦ s.property h.1⟩), hrs⟩,
    fun hxy ↦ let ⟨c, hc⟩ := (IsLocalization.eq_iff_exists p.primeCompl _).mp hxy
      ⟨⟨(c, 0), fun h ↦ c.property h.1⟩, Prod.ext hc (by simp)⟩⟩

/-- Canonical ring isomorphism `(R × S)_{p × S} ≃+* R_p` for any prime ideal `p` of `R`. -/
noncomputable def prodLocalizationInlEquiv (p : Ideal R) [p.IsPrime]
    [(prod p (⊤ : Ideal S)).IsPrime] :
    Localization.AtPrime (prod p (⊤ : Ideal S)) ≃+* Localization.AtPrime p :=
  let _ : Algebra (R × S) (Localization.AtPrime p) :=
    ((algebraMap R (Localization.AtPrime p)).comp (RingHom.fst R S)).toAlgebra
  have := isLocalization_prod_top (S := S) p
  (IsLocalization.algEquiv (prod p (⊤ : Ideal S)).primeCompl _ _).toRingEquiv

/-- Evaluation of `Ideal.prodLocalizationInlEquiv` on images from `R × S`. -/
@[simp, grind =] theorem prodLocalizationInlEquiv_algebraMap (p : Ideal R) [p.IsPrime]
    [(prod p (⊤ : Ideal S)).IsPrime] (x : R × S) :
    prodLocalizationInlEquiv p
        (algebraMap (R × S) (Localization.AtPrime (prod p (⊤ : Ideal S))) x) =
      algebraMap R (Localization.AtPrime p) x.1 :=
  let _ : Algebra (R × S) (Localization.AtPrime p) :=
    ((algebraMap R (Localization.AtPrime p)).comp (RingHom.fst R S)).toAlgebra
  have := isLocalization_prod_top (S := S) p
  (IsLocalization.algEquiv (prod p (⊤ : Ideal S)).primeCompl _ _).commutes x

/-- Evaluation of `(Ideal.prodLocalizationInlEquiv p).symm` on images from `R`. -/
@[simp, grind =] theorem prodLocalizationInlEquiv_symm_algebraMap (p : Ideal R) [p.IsPrime]
    [(prod p (⊤ : Ideal S)).IsPrime] (r : R) :
    (prodLocalizationInlEquiv (S := S) p).symm (algebraMap R (Localization.AtPrime p) r) =
      algebraMap (R × S) (Localization.AtPrime (prod p (⊤ : Ideal S))) (r, 0) := by
  apply (prodLocalizationInlEquiv (S := S) p).injective
  rw [RingEquiv.apply_symm_apply, prodLocalizationInlEquiv_algebraMap]

private theorem isLocalization_top_prod (q : Ideal S) [q.IsPrime] [(prod (⊤ : Ideal R) q).IsPrime] :
    @IsLocalization (R × S) _ (prod (⊤ : Ideal R) q).primeCompl (Localization.AtPrime q) _
      ((algebraMap S (Localization.AtPrime q)).comp (RingHom.snd R S)).toAlgebra := by
  let _ : Algebra (R × S) (Localization.AtPrime q) :=
    ((algebraMap S (Localization.AtPrime q)).comp (RingHom.snd R S)).toAlgebra
  exact ⟨fun ⟨x, hx⟩ ↦ IsLocalization.map_units _ (⟨x.2, fun h2 ↦ hx ⟨trivial, h2⟩⟩ : q.primeCompl),
    fun z ↦ let ⟨⟨r, s⟩, hrs⟩ := IsLocalization.surj q.primeCompl z
      ⟨((0, r), ⟨(1, s), fun h ↦ s.property h.2⟩), hrs⟩,
    fun hxy ↦ let ⟨c, hc⟩ := (IsLocalization.eq_iff_exists q.primeCompl _).mp hxy
      ⟨⟨(0, c), fun h ↦ c.property h.2⟩, Prod.ext (by simp) hc⟩⟩

/-- Canonical ring isomorphism `(R × S)_{R × q} ≃+* S_q` for any prime ideal `q` of `S`. -/
noncomputable def prodLocalizationInrEquiv (q : Ideal S) [q.IsPrime]
    [(prod (⊤ : Ideal R) q).IsPrime] :
    Localization.AtPrime (prod (⊤ : Ideal R) q) ≃+* Localization.AtPrime q :=
  let _ : Algebra (R × S) (Localization.AtPrime q) :=
    ((algebraMap S (Localization.AtPrime q)).comp (RingHom.snd R S)).toAlgebra
  have := isLocalization_top_prod (R := R) q
  (IsLocalization.algEquiv (prod (⊤ : Ideal R) q).primeCompl _ _).toRingEquiv

/-- Evaluation of `Ideal.prodLocalizationInrEquiv` on images from `R × S`. -/
@[simp, grind =] theorem prodLocalizationInrEquiv_algebraMap (q : Ideal S) [q.IsPrime]
    [(prod (⊤ : Ideal R) q).IsPrime] (x : R × S) :
    prodLocalizationInrEquiv q
        (algebraMap (R × S) (Localization.AtPrime (prod (⊤ : Ideal R) q)) x) =
      algebraMap S (Localization.AtPrime q) x.2 :=
  let _ : Algebra (R × S) (Localization.AtPrime q) :=
    ((algebraMap S (Localization.AtPrime q)).comp (RingHom.snd R S)).toAlgebra
  have := isLocalization_top_prod (R := R) q
  (IsLocalization.algEquiv (prod (⊤ : Ideal R) q).primeCompl _ _).commutes x

/-- Evaluation of `(Ideal.prodLocalizationInrEquiv q).symm` on images from `S`. -/
@[simp, grind =] theorem prodLocalizationInrEquiv_symm_algebraMap (q : Ideal S) [q.IsPrime]
    [(prod (⊤ : Ideal R) q).IsPrime] (s : S) :
    (prodLocalizationInrEquiv (R := R) q).symm (algebraMap S (Localization.AtPrime q) s) =
      algebraMap (R × S) (Localization.AtPrime (prod (⊤ : Ideal R) q)) (0, s) := by
  apply (prodLocalizationInrEquiv (R := R) q).injective
  rw [RingEquiv.apply_symm_apply, prodLocalizationInrEquiv_algebraMap]
end ProdLocalization
end Ideal

namespace TauCeti.Ring
/-- `R × S` is Cohen–Macaulay iff both `R` and `S` are Cohen–Macaulay. -/
@[simp] theorem isCohenMacaulay_prod_iff {R : Type u} {S : Type v} [CommRing R] [CommRing S] :
    IsCohenMacaulay (R × S) ↔ IsCohenMacaulay R ∧ IsCohenMacaulay S := by
  refine ⟨fun hRS ↦ ?_, fun ⟨hR, hS⟩ ↦ isCohenMacaulay_iff_forall_localization.mpr fun P hP ↦ ?_⟩
  · have : IsNoetherianRing R :=
      isNoetherianRing_of_surjective (R × S) R (RingHom.fst R S) Prod.fst_surjective
    have : IsNoetherianRing S :=
      isNoetherianRing_of_surjective (R × S) S (RingHom.snd R S) Prod.snd_surjective
    refine ⟨isCohenMacaulay_iff_forall_localization.mpr fun p _ ↦ ?_,
      isCohenMacaulay_iff_forall_localization.mpr fun q _ ↦ ?_⟩
    · have : (Ideal.prod p (⊤ : Ideal S)).IsPrime := Ideal.isPrime_ideal_prod_top
      exact (Ideal.prodLocalizationInlEquiv (S := S) p).isCohenMacaulay_self_iff.mp
        (hRS.isCohenMacaulay_localization _)
    · have : (Ideal.prod (⊤ : Ideal R) q).IsPrime := Ideal.isPrime_ideal_prod_top'
      exact (Ideal.prodLocalizationInrEquiv (R := R) q).isCohenMacaulay_self_iff.mp
        (hRS.isCohenMacaulay_localization _)
  · rcases (Ideal.ideal_prod_prime P).mp hP with ⟨p, _, rfl⟩ | ⟨q, _, rfl⟩
    · exact (Ideal.prodLocalizationInlEquiv (S := S) p).isCohenMacaulay_self_iff.mpr
        (hR.isCohenMacaulay_localization p)
    · exact (Ideal.prodLocalizationInrEquiv (R := R) q).isCohenMacaulay_self_iff.mpr
        (hS.isCohenMacaulay_localization q)

/-- Binary Cartesian products of Cohen–Macaulay rings are Cohen–Macaulay. -/
instance instIsCohenMacaulayProd {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    [IsCohenMacaulay R] [IsCohenMacaulay S] : IsCohenMacaulay (R × S) :=
  isCohenMacaulay_prod_iff.mpr ⟨inferInstance, inferInstance⟩

/-- For finite `ι`, `∀ i, R i` is Cohen–Macaulay iff every factor `R i` is Cohen–Macaulay. -/
@[simp] theorem isCohenMacaulay_pi_iff {ι : Type u} [Finite ι] {R : ι → Type v}
    [∀ i, CommRing (R i)] : IsCohenMacaulay (∀ i, R i) ↔ ∀ i, IsCohenMacaulay (R i) := by
  induction ι using Finite.induction_empty_option with
  | of_equiv e ih =>
    rw [(RingEquiv.piCongrLeft' R e.symm).isCohenMacaulay_iff, ih]
    exact ⟨fun h j ↦ e.apply_symm_apply j ▸ h (e.symm j), fun h i ↦ e.symm_apply_apply i ▸ h (e i)⟩
  | h_empty =>
    have : Ring.KrullDimLE 0 (∀ i : PEmpty, R i) := by
      rw [Ring.krullDimLE_iff, ringKrullDim_eq_bot_of_subsingleton]; exact bot_le
    exact ⟨fun _ i ↦ i.elim, fun _ ↦ IsCohenMacaulay.of_krullDimLE_zero⟩
  | h_option ih =>
    rw [(RingEquiv.piOptionEquivProd (R := R)).isCohenMacaulay_iff, isCohenMacaulay_prod_iff,
      ih, Option.forall]

/-- Finite Cartesian products of Cohen–Macaulay rings are Cohen–Macaulay. -/
instance instIsCohenMacaulayPi {ι : Type u} [Finite ι] {R : ι → Type v}
    [∀ i, CommRing (R i)] [∀ i, IsCohenMacaulay (R i)] : IsCohenMacaulay (∀ i, R i) :=
  isCohenMacaulay_pi_iff.mpr inferInstance

namespace IsCohenMacaulay
/-- Every Cohen–Macaulay ring is universally catenary. -/
instance instIsUniversallyCatenary {R : Type u} [CommRing R]
    [h : IsCohenMacaulay R] : TauCeti.Excellence.IsUniversallyCatenary R :=
  TauCeti.Excellence.isUniversallyCatenary_of_forall_isCohenMacaulay h.isCohenMacaulay_localization
end IsCohenMacaulay
end TauCeti.Ring

section Witnesses
/-- Positive `[Nontrivial]` module witness: `ℤ ⧸ Ideal.span {(6 : ℤ)}` is nontrivial and globally
Cohen–Macaulay over `ℤ`. -/
theorem Module.isGloballyCohenMacaulay_int_quotient_span_six :
    Nontrivial (ℤ ⧸ Ideal.span {(6 : ℤ)}) ∧
      Module.IsGloballyCohenMacaulay ℤ (ℤ ⧸ Ideal.span {(6 : ℤ)}) := by
  have hnt : Nontrivial (ℤ ⧸ Ideal.span {(6 : ℤ)}) :=
    Ideal.Quotient.nontrivial_iff.mpr fun htop ↦ by
      obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp ((Ideal.eq_top_iff_one _).mp htop); omega
  have : Ring.KrullDimLE 0 (ℤ ⧸ Ideal.span {(6 : ℤ)}) := Ring.krullDimLE_zero_iff.mpr fun J hJ ↦ by
    let p := J.comap (Ideal.Quotient.mk _); have hp : p.IsPrime := hJ.comap _
    have h6 : (6 : ℤ) ∈ p := by
      rw [Ideal.mem_comap, (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.mem_span_singleton_self 6)]
      exact J.zero_mem
    have : p.IsMaximal := hp.isMaximal fun h ↦ by rw [h, Ideal.mem_bot] at h6; omega
    rw [← Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective J]
    exact Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective
      (Ideal.ker_le_comap _)
  have : TauCeti.Ring.IsCohenMacaulay (ℤ ⧸ Ideal.span {(6 : ℤ)}) := .of_krullDimLE_zero
  exact ⟨hnt, (Module.isGloballyCohenMacaulay_restrictScalars_iff_of_surjective
    (R := ℤ) (T := ℤ ⧸ Ideal.span {(6 : ℤ)}) Ideal.Quotient.mk_surjective).mpr
    (Module.isGloballyCohenMacaulay_self_iff.mpr this)⟩

/-- Positive nonreduced power-series witness: `(ZMod 4)⟦X⟧` is a nontrivial nonreduced
Cohen–Macaulay ring. -/
theorem TauCeti.Ring.isCohenMacaulay_powerSeries_zmod_four :
    Nontrivial (ZMod 4)⟦X⟧ ∧ ¬ IsReduced (ZMod 4)⟦X⟧ ∧
      TauCeti.Ring.IsCohenMacaulay (ZMod 4)⟦X⟧ := by
  have : TauCeti.Ring.IsCohenMacaulay (ZMod 4) := .of_krullDimLE_zero
  have hnt : Nontrivial (ZMod 4)⟦X⟧ := ⟨0, 1, fun h01 ↦ (by decide : (0 : ZMod 4) ≠ 1)
    (by simpa using congrArg PowerSeries.constantCoeff h01)⟩
  refine ⟨hnt, fun _ ↦ ?_, inferInstance⟩
  have hsq : (2 : ZMod 4) ^ 2 = 0 := by decide
  have hnil : IsNilpotent (PowerSeries.C (2 : ZMod 4)) := ⟨2, by rw [← map_pow, hsq, map_zero]⟩
  exact (by decide : (2 : ZMod 4) ≠ 0)
    (by simpa using congrArg PowerSeries.constantCoeff hnil.eq_zero)

/-- Positive Laurent-polynomial witness: `ℤ[T;T⁻¹]` is a nontrivial Cohen–Macaulay ring. -/
theorem TauCeti.Ring.isCohenMacaulay_laurentPolynomial_int :
    Nontrivial ℤ[T;T⁻¹] ∧ TauCeti.Ring.IsCohenMacaulay ℤ[T;T⁻¹] := ⟨inferInstance, inferInstance⟩

/-- Negative `[Nontrivial]` module witness: `ℤ × ZMod 2` is a finitely generated nontrivial
`ℤ`-module with embedded associated prime `(2) ⊋ (0)`, hence not globally Cohen–Macaulay. -/
theorem Module.not_isGloballyCohenMacaulay_int_prod_zmod_two :
    Nontrivial (ℤ × ZMod 2) ∧ ¬ Module.IsGloballyCohenMacaulay ℤ (ℤ × ZMod 2) := by
  refine ⟨inferInstance, fun hCM ↦ ?_⟩
  have hp : (Ideal.span {(2 : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by decide)).mpr Int.prime_two
  have hann : Module.annihilator ℤ (ℤ × ZMod 2) = ⊥ := eq_bot_iff.mpr fun n hn ↦ by
    simpa using (Prod.ext_iff.mp (Module.mem_annihilator.mp hn (1, 0))).1
  have hcol : Submodule.colon (⊥ : Submodule ℤ (ℤ × ZMod 2)) {(0, (1 : ZMod 2))} =
      Ideal.span {(2 : ℤ)} := by
    ext n; simp [Submodule.mem_colon_singleton, Prod.ext_iff, zsmul_eq_mul,
      ZMod.intCast_zmod_eq_zero_iff_dvd, Ideal.mem_span_singleton]
  have hass : Ideal.span {(2 : ℤ)} ∈ associatedPrimes ℤ (ℤ × ZMod 2) :=
    ⟨hp, (0, 1), by rw [hcol, hp.radical]⟩
  rw [hCM.associatedPrimes_eq_minimalPrimes, hann] at hass
  have hle : Ideal.span {(2 : ℤ)} ≤ (⊥ : Ideal ℤ) := hass.2 ⟨inferInstance, bot_le⟩ bot_le
  exact (by decide : (2 : ℤ) ≠ 0) (Ideal.mem_bot.mp (hle (Ideal.mem_span_singleton_self 2)))
end Witnesses
end
