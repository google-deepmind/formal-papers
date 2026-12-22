module

public import PaperLib.RingTheory.DedekindDomain.Steinitz
public import PaperLib.RingTheory.Ideal.FractionalIdeal.Norm
public import TauCeti.RingTheory.DedekindDomain.Discriminant.Basic

/-!
# Extension Steinitz Classes and Artin's Discriminant–Steinitz Theorem

This file constructs the relative extension lattice `Algebra.extensionLattice`, its Steinitz class
`Algebra.steinitzClass` (specialized to `NumberField.steinitzClass`), and Artin's
discriminant–Steinitz formula `relDiscr A B = (discr_K(b) A) · det_b(Λ)^2` for finite separable
extensions of Dedekind domains and number fields.

## Main declarations

* `Algebra.extensionLattice`, `Algebra.steinitzClass`, `Algebra.free_iff_steinitzClass_eq_one`:
  integral-closure lattice and relative integral basis criterion over Dedekind domains.
* `Algebra.coeIdeal_relDiscr_eq_spanSingleton_discr_mul_det_sq`,
  `Algebra.exists_detUnit_relDiscr_eq`: Artin's discriminant–Steinitz theorem over Dedekind domains.
* `NumberField.steinitzClass`, `NumberField.free_ringOfIntegers_iff_steinitzClass_eq_one`,
  `NumberField.coeIdeal_relDiscr_eq_spanSingleton_discr_mul_det_sq`,
  `NumberField.artinDiscriminant_sqrtNegFive`: number-field specializations and `ℚ(√-5)` witness.

## References

* Brody Lynch, *Equidistribution of realizable Steinitz classes for cyclic Kummer extensions*,
  arXiv:2506.12999 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Module
open scoped nonZeroDivisors Pointwise

namespace FractionalIdeal

private lemma fg_restrictScalars (R : Type*) {S L : Type*} [CommRing R] [CommRing S]
    [IsDedekindDomain S] [Field L] [Algebra S L] [IsFractionRing S L]
    [Algebra R S] [Algebra R L] [IsScalarTower R S L] [Module.Finite R S]
    (J : FractionalIdeal S⁰ L) : ((J : Submodule S L).restrictScalars R).FG :=
  (J.fg_of_isNoetherianRing le_rfl).restrictScalars

theorem isLattice_restrictScalars (R K : Type*) {S L : Type*}
    [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    [CommRing S] [IsDedekindDomain S] [Field L] [Algebra S L] [IsFractionRing S L]
    [Algebra R S] [Algebra K L] [Algebra R L] [IsScalarTower R S L] [IsScalarTower R K L]
    [FiniteDimensional K L] [Module.Finite R S]
    {J : FractionalIdeal S⁰ L} (hJ : J ≠ 0) :
    Submodule.IsFullLattice K ((J : Submodule S L).restrictScalars R) := by
  have : Submodule.IsLattice K ((J : Submodule S L).restrictScalars R) :=
    Submodule.IsLattice.of_fg K (fg_restrictScalars R J)
  refine ⟨?_⟩
  rw [eq_top_iff]; rintro x -
  obtain ⟨y, hyJ, hy0⟩ := (J : Submodule S L).ne_bot_iff.mp
    (FractionalIdeal.coeToSubmodule_ne_bot.mpr hJ)
  have : Algebra.IsAlgebraic K L := inferInstance
  have : IsLocalization (Algebra.algebraMapSubmonoid S R⁰) L :=
    IsIntegralClosure.isLocalization R K L S
  obtain ⟨⟨s, ⟨_, r, hr, rfl⟩⟩, hsr⟩ :=
    IsLocalization.surj (Algebra.algebraMapSubmonoid S R⁰) (x * y⁻¹)
  have h1 : algebraMap R K r • x = s • y := by
    rw [Algebra.smul_def, Algebra.smul_def, ← IsScalarTower.algebraMap_apply R K L,
      IsScalarTower.algebraMap_apply R S L, mul_comm _ y]
    calc algebraMap S L (algebraMap R S r) * x
      _ = (x * y⁻¹ * algebraMap S L (algebraMap R S r)) * y := by
        rw [mul_right_comm, inv_mul_cancel_right₀ hy0, mul_comm]
      _ = y * algebraMap S L s := by rw [hsr, mul_comm]
  have hr0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K := K) hr
  rw [show x = (algebraMap R K r)⁻¹ • (s • y) by
    rw [← h1, ← smul_assoc, smul_eq_mul, inv_mul_cancel₀ hr0, one_smul]]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (J.coeToSubmodule.smul_mem s hyJ))

private lemma detSubmodule_restrictScalars_spanSingleton_mul (R K : Type*) {S L ι : Type*}
    [CommRing R] [Field K] [Algebra R K] [CommRing S] [Field L] [Algebra S L] [IsFractionRing S L]
    [Algebra R S] [Algebra K L] [Algebra R L] [IsScalarTower R S L] [IsScalarTower R K L]
    [Fintype ι] [DecidableEq ι] (β : Basis ι K L) (x : L) (J : FractionalIdeal S⁰ L) :
    (((FractionalIdeal.spanSingleton S⁰ x * J : FractionalIdeal S⁰ L) :
      Submodule S L).restrictScalars R).detSubmodule β =
      Algebra.norm K x • ((J : Submodule S L).restrictScalars R).detSubmodule β := by
  have hmap : ((FractionalIdeal.spanSingleton S⁰ x * J : FractionalIdeal S⁰ L) :
      Submodule S L).restrictScalars R =
      ((J : Submodule S L).restrictScalars R).map ((Algebra.lmul K L x).restrictScalars R) := by
    ext y; simp [coeToSubmodule_spanSingleton, Submodule.mem_span_singleton_mul]
  rw [hmap, Submodule.detSubmodule_map, ← Algebra.norm_apply]

theorem det_restrictScalars_spanSingleton_mul (R K : Type*) {S L ι : Type*}
    [CommRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    [CommRing S] [IsDedekindDomain S] [Field L] [Algebra S L] [IsFractionRing S L]
    [Algebra R S] [Algebra K L] [Algebra R L] [IsScalarTower R S L] [IsScalarTower R K L]
    [Module.Finite R S] [Fintype ι] [DecidableEq ι]
    (β : Basis ι K L) (x : L) (J : FractionalIdeal S⁰ L) :
    (((FractionalIdeal.spanSingleton S⁰ x * J : FractionalIdeal S⁰ L) :
      Submodule S L).restrictScalars R).det β =
      FractionalIdeal.spanSingleton R⁰ (Algebra.norm K x) *
        ((J : Submodule S L).restrictScalars R).det β := by
  apply FractionalIdeal.coeToSubmodule_injective; dsimp only
  rw [Submodule.coe_det_of_fg β (fg_restrictScalars R _),
    detSubmodule_restrictScalars_spanSingleton_mul, FractionalIdeal.coeToSubmodule_mul,
    FractionalIdeal.coeToSubmodule_spanSingleton, Submodule.span_singleton_mul,
    Submodule.coe_det_of_fg β (fg_restrictScalars R _)]

section RestrictScalarsDet

variable (R K : Type*) {S L : Type*}
  [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
  [CommRing S] [IsDedekindDomain S] [Field L] [Algebra S L] [IsFractionRing S L]
  [Algebra R S] [Algebra K L] [Algebra R L] [IsScalarTower R S L] [IsScalarTower R K L]
  [Module.Finite R S] [Module.IsTorsionFree R S]

private lemma coeIdeal_relNorm_span_singleton [FiniteDimensional K L] (s : S) :
    (Ideal.relNorm R (Ideal.span {s}) : FractionalIdeal R⁰ K) =
      FractionalIdeal.spanSingleton R⁰ (Algebra.norm K (algebraMap S L s)) := by
  have : Algebra.IsAlgebraic K L := inferInstance
  have : Algebra.IsIntegral R S := IsIntegralClosure.isIntegral_algebra R L
  rw [Ideal.relNorm_singleton, FractionalIdeal.coeIdeal_span_singleton,
    Algebra.algebraMap_intNorm (L := L)]

private lemma relNorm_mul_det_restrictScalars_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (β : Basis ι K L) (I₁ I₂ : Ideal S) :
    (Ideal.relNorm R I₁ : FractionalIdeal R⁰ K) *
      (((I₂ : FractionalIdeal S⁰ L) : Submodule S L).restrictScalars R).det β ≤
      ((((I₁ * I₂ : Ideal S) : FractionalIdeal S⁰ L) :
        Submodule S L).restrictScalars R).det β := by
  have : FiniteDimensional K L := Module.Finite.of_basis β
  have : Algebra.IsAlgebraic K L := inferInstance
  have : Algebra.IsIntegral R S := IsIntegralClosure.isIntegral_algebra R L
  rw [← FractionalIdeal.coeToSubmodule_le_coeToSubmodule, FractionalIdeal.coeToSubmodule_mul,
    FractionalIdeal.coeToSubmodule_coeIdeal,
    Ideal.relNorm_apply, IsLocalization.coeSubmodule_span,
    Submodule.coe_det_of_fg β (fg_restrictScalars R _),
    Submodule.coe_det_of_fg β (fg_restrictScalars R _), Submodule.mul_le]
  intro m hm n hn
  induction hm using Submodule.span_induction with
  | mem _ hu =>
    rcases hu with ⟨_, ⟨x, hx, rfl⟩, rfl⟩; rw [Algebra.algebraMap_intNorm (L := L)]
    have hmem : Algebra.norm K (algebraMap S L x) * n ∈
        Algebra.norm K (algebraMap S L x) •
          (((I₂ : FractionalIdeal S⁰ L) : Submodule S L).restrictScalars R).detSubmodule β :=
      Submodule.smul_mem_pointwise_smul n _ _ hn
    rw [← detSubmodule_restrictScalars_spanSingleton_mul] at hmem
    refine Submodule.detSubmodule_mono β (fun z hz ↦ ?_) hmem
    have hle : FractionalIdeal.spanSingleton S⁰ (algebraMap S L x) * (I₂ : FractionalIdeal S⁰ L) ≤
        ((I₁ * I₂ : Ideal S) : FractionalIdeal S⁰ L) := by
      rw [← FractionalIdeal.coeIdeal_span_singleton, ← FractionalIdeal.coeIdeal_mul,
        FractionalIdeal.coeIdeal_le_coeIdeal]
      exact Ideal.mul_mono_left ((Ideal.span_singleton_le_iff_mem I₁).mpr hx)
    exact hle hz
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add _ _ _ _ hu hv => rw [add_mul]; exact Submodule.add_mem _ hu hv
  | smul a _ _ hu => rw [smul_mul_assoc]; exact Submodule.smul_mem _ a hu

theorem det_restrictScalars_coeIdeal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (β : Basis ι K L) (I : Ideal S) :
    (((I : FractionalIdeal S⁰ L) : Submodule S L).restrictScalars R).det β =
      (Ideal.relNorm R I : FractionalIdeal R⁰ K) *
        (((1 : FractionalIdeal S⁰ L) : Submodule S L).restrictScalars R).det β := by
  have : FiniteDimensional K L := Module.Finite.of_basis β
  have hprin : ∀ s : S,
      ((((Ideal.span {s} : Ideal S) : FractionalIdeal S⁰ L) :
        Submodule S L).restrictScalars R).det β =
        (Ideal.relNorm R (Ideal.span {s}) : FractionalIdeal R⁰ K) *
          (((1 : FractionalIdeal S⁰ L) : Submodule S L).restrictScalars R).det β := fun s ↦ by
    rw [show ((Ideal.span {s} : Ideal S) : FractionalIdeal S⁰ L) =
        FractionalIdeal.spanSingleton S⁰ (algebraMap S L s) * 1 by
        rw [mul_one, FractionalIdeal.coeIdeal_span_singleton],
      det_restrictScalars_spanSingleton_mul, coeIdeal_relNorm_span_singleton R K (L := L)]
  by_cases hI : I = ⊥
  · subst hI; rw [← Ideal.span_singleton_eq_bot.mpr rfl]; exact hprin 0
  · refine le_antisymm ?_ (by simpa using relNorm_mul_det_restrictScalars_le R K β I ⊤)
    let J : FractionalIdeal S⁰ L := (I : FractionalIdeal S⁰ L)⁻¹
    have hmul : J.num * I = Ideal.span {(J.den : S)} :=
      FractionalIdeal.coeIdeal_injective (K := L) <| by
        dsimp only
        rw [FractionalIdeal.coeIdeal_mul, ← J.den_mul_self_eq_num', mul_assoc,
          show J * (I : FractionalIdeal S⁰ L) = 1 from
            inv_mul_cancel₀ (FractionalIdeal.coeIdeal_ne_zero.mpr hI),
          mul_one, FractionalIdeal.coeIdeal_span_singleton]
    have hI'_ne : J.num ≠ ⊥ := fun h0 ↦ by
      rw [h0, Submodule.bot_mul, eq_comm, Ideal.span_singleton_eq_bot] at hmul
      exact mem_nonZeroDivisors_iff_ne_zero.mp J.den.property hmul
    have hN'_ne : (Ideal.relNorm R J.num : FractionalIdeal R⁰ K) ≠ 0 := by
      rwa [FractionalIdeal.coeIdeal_ne_zero, ne_eq, Ideal.relNorm_eq_bot_iff]
    have hle2 := (relNorm_mul_det_restrictScalars_le R K β J.num I).trans_eq <| by
      rw [hmul, hprin (J.den : S), ← hmul, map_mul (Ideal.relNorm R), FractionalIdeal.coeIdeal_mul,
        mul_assoc]
    have h := mul_le_mul_right hle2 (Ideal.relNorm R J.num : FractionalIdeal R⁰ K)⁻¹
    rwa [← mul_assoc, inv_mul_cancel₀ hN'_ne, one_mul, ← mul_assoc,
      inv_mul_cancel₀ hN'_ne, one_mul] at h

theorem det_restrictScalars_eq_relNorm_mul_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (β : Basis ι K L) (J : FractionalIdeal S⁰ L) :
    ((J : Submodule S L).restrictScalars R).det β =
      PaperLib.FractionalIdeal.relNorm R K J *
        (((1 : FractionalIdeal S⁰ L) : Submodule S L).restrictScalars R).det β := by
  have : FiniteDimensional K L := Module.Finite.of_basis β
  have h1 := det_restrictScalars_spanSingleton_mul R K β (algebraMap S L J.den) J
  rw [J.den_mul_self_eq_num', det_restrictScalars_coeIdeal R K β J.num] at h1
  have hden_ne : (Ideal.span {Algebra.intNorm R S (J.den : S)} : FractionalIdeal R⁰ K) ≠ 0 := by
    let _ := FractionRing.liftAlgebra R (FractionRing S)
    have : FiniteDimensional (FractionRing R) (FractionRing S) :=
      Module.Finite.of_isLocalization R S R⁰
    simp [Algebra.intNorm_eq_zero, nonZeroDivisors.coe_ne_zero]
  have hspan : (Ideal.span {Algebra.intNorm R S (J.den : S)} : FractionalIdeal R⁰ K) =
      FractionalIdeal.spanSingleton R⁰ (Algebra.norm K (algebraMap S L J.den)) := by
    rw [← Ideal.relNorm_singleton, coeIdeal_relNorm_span_singleton R K (L := L)]
  rw [PaperLib.FractionalIdeal.relNorm_def, div_mul_eq_mul_div, eq_comm, div_eq_iff hden_ne, hspan,
    mul_comm _ (FractionalIdeal.spanSingleton R⁰ _), h1]

theorem steinitzClass_restrictScalars [FiniteDimensional K L]
    {J : FractionalIdeal S⁰ L} (hJ : J ≠ 0) :
    ((J : Submodule S L).restrictScalars R).steinitzClass K =
      ClassGroup.mk K (Units.mk0 (PaperLib.FractionalIdeal.relNorm R K J)
        (PaperLib.FractionalIdeal.relNorm_ne_zero_iff.mpr hJ)) *
        (((1 : FractionalIdeal S⁰ L) : Submodule S L).restrictScalars R).steinitzClass K := by
  let β := Module.finBasis K L
  rw [Submodule.IsLattice.steinitzClass_eq_mk (isLattice_restrictScalars R K hJ) β,
    Submodule.IsLattice.steinitzClass_eq_mk
      (isLattice_restrictScalars R K (one_ne_zero (α := FractionalIdeal S⁰ L))) β,
    ← map_mul]
  exact congr_arg (ClassGroup.mk K) (Units.ext (by
    simp only [Units.val_mul, Units.val_mk0, Submodule.IsLattice.coe_detUnit]
    exact det_restrictScalars_eq_relNorm_mul_det R K β J))

end RestrictScalarsDet

end FractionalIdeal

namespace Algebra

section ExtensionLattice

variable {A B L : Type*} [CommRing A] [CommRing B] [CommRing L]
  [Algebra A B] [Algebra B L] [Algebra A L] [IsScalarTower A B L]

variable (A B L) in
/-- The `A`-submodule of `L` obtained as the image of `B` in `L`. -/
noncomputable def extensionLattice : Submodule A L :=
  ((1 : FractionalIdeal B⁰ L) : Submodule B L).restrictScalars A

variable (A B L) in
theorem extensionLattice_def :
    extensionLattice A B L = ((1 : FractionalIdeal B⁰ L) : Submodule B L).restrictScalars A := rfl

@[simp, grind =]
theorem mem_extensionLattice_iff {x : L} :
    x ∈ extensionLattice A B L ↔ ∃ b : B, algebraMap B L b = x :=
  FractionalIdeal.mem_one_iff B⁰

variable (A B L) in
/-- The canonical `A`-linear isomorphism from `B` to the extension lattice `extensionLattice A B
L`. -/
noncomputable def extensionLatticeEquiv [FaithfulSMul B L] : B ≃ₗ[A] extensionLattice A B L :=
  LinearEquiv.ofBijective
    (((IsScalarTower.toAlgHom A B L).toLinearMap).codRestrict
      (extensionLattice A B L) (fun b ↦ mem_extensionLattice_iff.mpr ⟨b, rfl⟩))
    ⟨fun _ _ h ↦ FaithfulSMul.algebraMap_injective B L (Subtype.ext_iff.mp h),
     fun ⟨_, hx⟩ ↦ let ⟨b, hb⟩ := mem_extensionLattice_iff.mp hx; ⟨b, Subtype.ext hb⟩⟩

@[simp]
theorem coe_extensionLatticeEquiv_apply [FaithfulSMul B L] (b : B) :
    (extensionLatticeEquiv A B L b : L) = algebraMap B L b := rfl

@[simp]
theorem algebraMap_extensionLatticeEquiv_symm_apply [FaithfulSMul B L]
    (x : extensionLattice A B L) :
    algebraMap B L ((extensionLatticeEquiv A B L).symm x) = (x : L) := by
  rw [← coe_extensionLatticeEquiv_apply (A := A) (B := B) (L := L), LinearEquiv.apply_symm_apply]

@[simp]
theorem extensionLatticeEquiv_symm_apply [FaithfulSMul B L] (b : B)
    (hb : algebraMap B L b ∈ extensionLattice A B L) :
    (extensionLatticeEquiv A B L).symm ⟨algebraMap B L b, hb⟩ = b :=
  (extensionLatticeEquiv A B L).symm_apply_eq.mpr rfl

end ExtensionLattice

theorem isLattice_extensionLattice (A K B L : Type*) [CommRing A] [IsDomain A] [Field K]
    [Algebra A K] [IsFractionRing A K] [CommRing B] [IsDedekindDomain B] [Field L] [Algebra B L]
    [IsFractionRing B L] [Algebra A B] [Algebra K L] [Algebra A L] [IsScalarTower A B L]
    [IsScalarTower A K L] [FiniteDimensional K L] [Module.Finite A B] :
    Submodule.IsFullLattice K (extensionLattice A B L) :=
  FractionalIdeal.isLattice_restrictScalars A K one_ne_zero

/-- Steinitz class in `ClassGroup A` of `Algebra.extensionLattice A B L`. -/
noncomputable def steinitzClass (A K B L : Type*) [CommRing A] [IsDedekindDomain A] [Field K]
    [Algebra A K] [IsFractionRing A K] [CommRing B] [Field L] [Algebra A B] [Algebra B L]
    [Algebra A L] [Algebra K L] [IsScalarTower A B L] [IsScalarTower A K L]
    [FiniteDimensional K L] : ClassGroup A :=
  (extensionLattice A B L).steinitzClass K

theorem steinitzClass_def (A K B L : Type*) [CommRing A] [IsDedekindDomain A] [Field K]
    [Algebra A K] [IsFractionRing A K] [CommRing B] [Field L] [Algebra A B] [Algebra B L]
    [Algebra A L] [Algebra K L] [IsScalarTower A B L] [IsScalarTower A K L]
    [FiniteDimensional K L] :
    steinitzClass A K B L = (extensionLattice A B L).steinitzClass K := rfl

theorem free_iff_steinitzClass_eq_one (A K B L : Type*) [CommRing A] [IsDedekindDomain A]
    [Field K] [Algebra A K] [IsFractionRing A K] [CommRing B] [IsDedekindDomain B] [Field L]
    [Algebra B L] [IsFractionRing B L] [Algebra A B] [Algebra K L] [Algebra A L]
    [IsScalarTower A B L] [IsScalarTower A K L] [FiniteDimensional K L] [Module.Finite A B] :
    Module.Free A B ↔ steinitzClass A K B L = 1 := by
  rw [steinitzClass_def,
    ← Submodule.IsLattice.isFreeFullLattice_iff_steinitzClass_eq_one
      (isLattice_extensionLattice A K B L),
    Submodule.isFreeFullLattice_iff, and_iff_right (isLattice_extensionLattice A K B L)]
  exact ⟨fun _ ↦ Module.Free.of_equiv (extensionLatticeEquiv A B L),
    fun _ ↦ Module.Free.of_equiv (extensionLatticeEquiv A B L).symm⟩

@[simp]
theorem steinitzClass_self (A K : Type*) [CommRing A] [IsDedekindDomain A] [Field K]
    [Algebra A K] [IsFractionRing A K] :
    steinitzClass A K A K = 1 :=
  (free_iff_steinitzClass_eq_one A K A K).mp inferInstance

section ArtinDiscriminant

private lemma det_traceDual_self {K L ι : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] [Fintype ι] [DecidableEq ι]
    (e : Basis ι K L) : e.det e.traceDual = (Algebra.discr K e)⁻¹ := by
  have hmat : (Algebra.traceMatrix K e) * (e.toMatrix e.traceDual) = 1 := by
    ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
    have hterm : ∀ k : ι, Algebra.traceMatrix K e i k * e.toMatrix e.traceDual k j =
        (e.repr (e.traceDual j) k) * Algebra.trace K L (e k * e i) := fun k ↦ by
      rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply, Basis.toMatrix_apply, mul_comm,
        mul_comm (e i) (e k)]
    simp_rw [hterm]
    have hlin : ∑ k : ι, (e.repr (e.traceDual j) k) * Algebra.trace K L (e k * e i) =
        Algebra.trace K L ((∑ k : ι, (e.repr (e.traceDual j) k) • e k) * e i) := by
      rw [Finset.sum_mul, map_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [Algebra.smul_mul_assoc, LinearMap.map_smul, smul_eq_mul]
    rw [hlin, e.sum_repr, Basis.trace_traceDual_mul]
  exact eq_inv_of_mul_eq_one_right <| by
    rw [Algebra.discr_def, Basis.det_apply, ← Matrix.det_mul, hmat, Matrix.det_one]

theorem isPseudoBasis_traceDual_one {A K B L ι : Type*} [CommRing A] [IsDomain A]
    [IsIntegrallyClosed A] [Field K] [Algebra A K] [IsFractionRing A K]
    [CommRing B] [IsDedekindDomain B]
    [Field L] [Algebra B L] [IsFractionRing B L] [Algebra A B] [Algebra K L] [Algebra A L]
    [IsScalarTower A B L] [IsScalarTower A K L] [IsIntegralClosure B A L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] [Finite ι] [DecidableEq ι]
    {e : Basis ι K L} {I : ι → (FractionalIdeal A⁰ K)ˣ}
    (hP : Submodule.IsPseudoBasis e (fun i ↦ (I i : Submodule A K)) (extensionLattice A B L)) :
    Submodule.IsPseudoBasis e.traceDual
      (fun i ↦ ((↑(I i)⁻¹ : FractionalIdeal A⁰ K) : Submodule A K))
      (((FractionalIdeal.dual A K (1 : FractionalIdeal B⁰ L)) :
        Submodule B L).restrictScalars A) := by
  cases nonempty_fintype ι
  refine Submodule.isPseudoBasis_iff.mpr fun x ↦ ?_
  have hmem_dual : x ∈ ((FractionalIdeal.dual A K (1 : FractionalIdeal B⁰ L) :
        Submodule B L).restrictScalars A) ↔
      ∀ y ∈ extensionLattice A B L, Algebra.traceForm K L x y ∈ (1 : Submodule A K) := by
    change x ∈ FractionalIdeal.dual A K (1 : FractionalIdeal B⁰ L) ↔ _
    rw [FractionalIdeal.mem_dual one_ne_zero]
    exact forall₂_congr fun y _ ↦ by
      rw [Submodule.mem_one]; exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, ha⟩, fun ⟨a, ha⟩ ↦ ⟨a, ha⟩⟩
  rw [hmem_dual]; constructor
  · intro hx i
    have hmul_le : FractionalIdeal.spanSingleton A⁰ (e.traceDual.repr x i) *
        (I i : FractionalIdeal A⁰ K) ≤ 1 := by
      rw [FractionalIdeal.spanSingleton_mul_le_iff]; intro c hc
      have hy : c • e i ∈ extensionLattice A B L :=
        (Submodule.isPseudoBasis_iff.mp hP (c • e i)).mpr fun j ↦ by
          rw [map_smul, Basis.repr_self, Finsupp.smul_single_one, Finsupp.single_apply]
          split_ifs with h
          · subst h; exact hc
          · exact Submodule.zero_mem _
      have htr := hx (c • e i) hy
      rwa [map_smul, smul_eq_mul, ← Basis.traceDual_repr_apply, mul_comm,
        ← FractionalIdeal.coeToSubmodule_one,
        FractionalIdeal.mem_coeToSubmodule] at htr
    rw [FractionalIdeal.mem_coeToSubmodule, ← FractionalIdeal.spanSingleton_le_iff_mem]
    calc FractionalIdeal.spanSingleton A⁰ (e.traceDual.repr x i)
      _ = FractionalIdeal.spanSingleton A⁰ (e.traceDual.repr x i) *
            (I i : FractionalIdeal A⁰ K) * ↑(I i)⁻¹ := by rw [mul_assoc, Units.mul_inv, mul_one]
      _ ≤ ↑(I i)⁻¹ := by simpa using mul_le_mul_left hmul_le (↑(I i)⁻¹ : FractionalIdeal A⁰ K)
  · intro hx y hy; rw [← e.sum_repr y, map_sum]; refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul, ← Basis.traceDual_repr_apply]
    have hprod : (e.repr y i) * (e.traceDual.repr x i) ∈
        (((I i : FractionalIdeal A⁰ K) * ↑(I i)⁻¹ : FractionalIdeal A⁰ K) : Submodule A K) := by
      rw [FractionalIdeal.coeToSubmodule_mul]
      exact Submodule.mul_mem_mul ((Submodule.isPseudoBasis_iff.mp hP y).mp hy i) (hx i)
    rwa [Units.mul_inv, FractionalIdeal.coeToSubmodule_one] at hprod

/-- Artin's discriminant–Steinitz formula relating relative discriminant and determinant. -/
theorem coeIdeal_relDiscr_eq_spanSingleton_discr_mul_det_sq (A K B L : Type*)
    [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
    [CommRing B] [IsDedekindDomain B] [Field L] [Algebra B L] [IsFractionRing B L]
    [Algebra A B] [Algebra K L] [Algebra A L] [IsScalarTower A B L] [IsScalarTower A K L]
    [IsIntegralClosure B A L] [Algebra.IsSeparable K L] [Module.Finite A B]
    [Module.IsTorsionFree A B] {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι K L) :
    ((TauCeti.relDiscr A B : Ideal A) : FractionalIdeal A⁰ K) =
      FractionalIdeal.spanSingleton A⁰ (Algebra.discr K b) *
        ((extensionLattice A B L).det b) ^ 2 := by
  have : FiniteDimensional K L := Module.Finite.of_basis b
  have hΛ : Submodule.IsFullLattice K (extensionLattice A B L) := isLattice_extensionLattice A K B L
  obtain ⟨e, I, hP⟩ :=
    Submodule.IsLattice.exists_isPseudoBasis hΛ (Module.finrank_eq_card_basis b).symm
  let D : FractionalIdeal B⁰ L := FractionalIdeal.dual A K (1 : FractionalIdeal B⁰ L)
  have hP_dual := isPseudoBasis_traceDual_one hP
  have hdet_e : (extensionLattice A B L).det e = ∏ i : ι, (I i : FractionalIdeal A⁰ K) :=
    hP.det_eq_prod hΛ.fg
  have hdet_dual_estar : ((D : Submodule B L).restrictScalars A).det e.traceDual =
      ((extensionLattice A B L).det e)⁻¹ := by
    rw [hP_dual.det_eq_prod (FractionalIdeal.fg_restrictScalars A D), hdet_e,
      ← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ Units.val_inv_eq_inv_val (I i)
  have hdiscr_change : Algebra.discr K b = (e.det b) ^ 2 * Algebra.discr K e := by
    conv_lhs => rw [← e.toMatrix_map_vecMul b]
    rw [Algebra.discr_of_matrix_vecMul, Basis.det_apply]
  have hdet_dual_b1 : ((D : Submodule B L).restrictScalars A).det b =
      (FractionalIdeal.spanSingleton A⁰ (Algebra.discr K b) *
        (extensionLattice A B L).det b)⁻¹ := by
    have hdet_b_edual : b.det e.traceDual = (b.det e)⁻¹ * (Algebra.discr K b)⁻¹ := by
      have hm1 : b.det e.traceDual = b.det e * e.det e.traceDual :=
        (b.det_mul_det e e.traceDual).symm
      have hm2 : b.det e * e.det b = 1 := by rw [b.det_mul_det e b, b.det_self]
      have hbe_ne : b.det e ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hm2; exact zero_ne_one hm2
      have hde_ne : Algebra.discr K e ≠ 0 := Algebra.discr_not_zero_of_basis K e
      rw [hm1, det_traceDual_self e, hdiscr_change, eq_inv_of_mul_eq_one_right hm2]
      field_simp [hbe_ne, hde_ne]
    rw [Submodule.det_changeBasis e.traceDual b, hdet_dual_estar,
      Submodule.det_changeBasis e b (extensionLattice A B L), hdet_b_edual,
      map_mul (FractionalIdeal.spanSingleton A⁰), ← FractionalIdeal.spanSingleton_inv,
      ← FractionalIdeal.spanSingleton_inv, mul_inv, mul_inv, mul_assoc,
      mul_left_comm ((FractionalIdeal.spanSingleton A⁰ (Algebra.discr K b))⁻¹)]
  have hdet_dual_b2 : ((D : Submodule B L).restrictScalars A).det b =
      ((TauCeti.relDiscr A B : Ideal A) : FractionalIdeal A⁰ K)⁻¹ *
        (extensionLattice A B L).det b := by
    rw [FractionalIdeal.det_restrictScalars_eq_relNorm_mul_det A K b D,
      show D = (differentIdeal A B : FractionalIdeal B⁰ L)⁻¹ by
        rw [coeIdeal_differentIdeal A K L B, inv_inv],
      map_inv₀, PaperLib.FractionalIdeal.relNorm_coeIdeal, TauCeti.relDiscr_def,
        extensionLattice_def]
  have hdet_ne : (extensionLattice A B L).det b ≠ 0 := Submodule.IsLattice.det_ne_zero hΛ b
  apply inv_injective
  calc (((TauCeti.relDiscr A B : Ideal A) : FractionalIdeal A⁰ K))⁻¹
    _ = (((TauCeti.relDiscr A B : Ideal A) : FractionalIdeal A⁰ K))⁻¹ *
          (extensionLattice A B L).det b * ((extensionLattice A B L).det b)⁻¹ := by
        rw [mul_assoc, mul_inv_cancel₀ hdet_ne, mul_one]
    _ = (FractionalIdeal.spanSingleton A⁰ (Algebra.discr K b) *
          (extensionLattice A B L).det b)⁻¹ * ((extensionLattice A B L).det b)⁻¹ := by
        rw [hdet_dual_b2.symm.trans hdet_dual_b1]
    _ = (FractionalIdeal.spanSingleton A⁰ (Algebra.discr K b) *
          ((extensionLattice A B L).det b) ^ 2)⁻¹ := by
        rw [← mul_inv, mul_assoc, ← sq]

theorem exists_detUnit_relDiscr_eq (A K B L : Type*)
    [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
    [CommRing B] [IsDedekindDomain B] [Field L] [Algebra B L] [IsFractionRing B L]
    [Algebra A B] [Algebra K L] [Algebra A L] [IsScalarTower A B L] [IsScalarTower A K L]
    [IsIntegralClosure B A L] [Algebra.IsSeparable K L] [Module.Finite A B]
    [Module.IsTorsionFree A B] [FiniteDimensional K L] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι K L) :
    ∃ a : (FractionalIdeal A⁰ K)ˣ,
      ((TauCeti.relDiscr A B : Ideal A) : FractionalIdeal A⁰ K) =
        FractionalIdeal.spanSingleton A⁰ (Algebra.discr K b) * (a : FractionalIdeal A⁰ K) ^ 2 ∧
      ClassGroup.mk K a = steinitzClass A K B L := by
  have hΛ : Submodule.IsFullLattice K (extensionLattice A B L) := isLattice_extensionLattice A K B L
  refine ⟨Submodule.IsLattice.detUnit hΛ b,
    coeIdeal_relDiscr_eq_spanSingleton_discr_mul_det_sq A K B L b, ?_⟩
  rw [steinitzClass_def, Submodule.IsLattice.steinitzClass_eq_mk hΛ b]

end ArtinDiscriminant

end Algebra

namespace NumberField

open scoped NumberField

variable (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

/-- Relative Steinitz class of `𝓞 L` as a lattice over `𝓞 K`. -/
noncomputable def steinitzClass : ClassGroup (𝓞 K) :=
  Algebra.steinitzClass (𝓞 K) K (𝓞 L) L

theorem steinitzClass_def : steinitzClass K L = Algebra.steinitzClass (𝓞 K) K (𝓞 L) L := rfl

theorem free_ringOfIntegers_iff_steinitzClass_eq_one :
    Module.Free (𝓞 K) (𝓞 L) ↔ steinitzClass K L = 1 :=
  Algebra.free_iff_steinitzClass_eq_one (𝓞 K) K (𝓞 L) L

@[simp]
theorem steinitzClass_self : steinitzClass K K = 1 :=
  Algebra.steinitzClass_self (𝓞 K) K

/-- Artin's discriminant–Steinitz formula for a finite extension of number fields. -/
theorem coeIdeal_relDiscr_eq_spanSingleton_discr_mul_det_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι K L) :
    ((TauCeti.relDiscr (𝓞 K) (𝓞 L) : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.spanSingleton (𝓞 K)⁰ (Algebra.discr K b) *
        ((Algebra.extensionLattice (𝓞 K) (𝓞 L) L).det b) ^ 2 :=
  Algebra.coeIdeal_relDiscr_eq_spanSingleton_discr_mul_det_sq (𝓞 K) K (𝓞 L) L b

end NumberField

section Witnesses

open scoped NumberField

private lemma discr_basis_sqrtNegFive :
    Algebra.discr ℚ (QuadraticAlgebra.basis ((-5 : ℤ) : ℚ) 0) = -20 := by
  let L := QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0
  let β : Basis (Fin 2) ℚ L := QuadraticAlgebra.basis ((-5 : ℤ) : ℚ) 0
  have hb0 : β 0 = 1 := QuadraticAlgebra.basis_apply_zero ((-5 : ℤ) : ℚ) 0
  have hb1 : β 1 = QuadraticAlgebra.omega := β.repr.injective <| by
    ext i
    have hω : (β.repr QuadraticAlgebra.omega : Fin 2 → ℚ) i = (![0, 1] : Fin 2 → ℚ) i := rfl
    rw [hω]
    fin_cases i <;> simp [Basis.repr_self]
  rw [Algebra.discr_def, Matrix.det_fin_two]
  have h00 : Algebra.traceMatrix ℚ β 0 0 = 2 := by
    rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply, hb0, mul_one,
      show (1 : L) = algebraMap ℚ L 1 from (map_one _).symm, Algebra.trace_algebraMap,
      QuadraticAlgebra.finrank_eq_two]
    norm_num
  have h01 : Algebra.traceMatrix ℚ β 0 1 = 0 := by
    rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply, hb0, hb1, one_mul,
      Algebra.trace_quadraticAlgebra_apply, QuadraticAlgebra.trace_def]
    norm_num
  have h10 : Algebra.traceMatrix ℚ β 1 0 = 0 := by
    rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply, hb1, hb0, mul_one,
      Algebra.trace_quadraticAlgebra_apply, QuadraticAlgebra.trace_def]
    norm_num
  have h11 : Algebra.traceMatrix ℚ β 1 1 = -10 := by
    rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply, hb1, ← sq,
      QuadraticAlgebra.omega_sq_eq_algebraMap_int (d := -5),
      show algebraMap ℤ L (-5) = algebraMap ℚ L (-5) by simp, Algebra.trace_algebraMap,
      QuadraticAlgebra.finrank_eq_two]
    norm_num
  rw [h00, h01, h10, h11]; norm_num

private lemma sq_and_relNorm_prime_two_sqrtNegFive :
    let L := QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0
    let 𝔭 : Ideal (𝓞 L) := Ideal.span {(2 : 𝓞 L),
      NumberField.integralSqrt (QuadraticAlgebra.omega_sq_eq_algebraMap_int (d := -5)) - 1}
    𝔭 ^ 2 = Ideal.span {(2 : 𝓞 L)} ∧ Ideal.relNorm ℤ 𝔭 = Ideal.span {(2 : ℤ)} := by
  intro L 𝔭
  let θ : 𝓞 L := NumberField.integralSqrt (QuadraticAlgebra.omega_sq_eq_algebraMap_int (d := -5))
  have hθ2 : θ ^ 2 = -5 := by
    rw [show (-5 : 𝓞 L) = algebraMap ℤ (𝓞 L) (-5) by simp]
    exact NumberField.integralSqrt_sq (QuadraticAlgebra.omega_sq_eq_algebraMap_int (d := -5))
  have h𝔭sq : 𝔭 ^ 2 = Ideal.span {(2 : 𝓞 L)} := by
    refine le_antisymm ?_ ?_
    · rw [sq, Ideal.mul_le]
      intro r hr s hs
      have hpair : ∀ x ∈ ({(2 : 𝓞 L), θ - 1} : Set (𝓞 L)),
          ∀ y ∈ ({(2 : 𝓞 L), θ - 1} : Set (𝓞 L)), x * y ∈ Ideal.span {(2 : 𝓞 L)} := by
        rintro x (rfl | rfl) y (rfl | rfl)
        · exact Ideal.mem_span_singleton.mpr ⟨2, rfl⟩
        · exact Ideal.mem_span_singleton.mpr ⟨θ - 1, rfl⟩
        · exact Ideal.mem_span_singleton.mpr ⟨θ - 1, mul_comm _ _⟩
        · exact Ideal.mem_span_singleton.mpr ⟨-2 - θ, by linear_combination hθ2⟩
      induction hr using Submodule.span_induction with
      | mem x hx =>
        induction hs using Submodule.span_induction with
        | mem y hy => exact hpair x hx y hy
        | zero => simp
        | add _ _ _ _ h1 h2 => rw [mul_add]; exact Submodule.add_mem _ h1 h2
        | smul c _ _ h1 => rw [mul_smul_comm]; exact Submodule.smul_mem _ c h1
      | zero => simp
      | add _ _ _ _ h1 h2 => rw [add_mul]; exact Submodule.add_mem _ h1 h2
      | smul c _ _ h1 => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c h1
    · rw [Ideal.span_singleton_le_iff_mem, sq]
      have h2_in : (2 : 𝓞 L) ∈ 𝔭 := Ideal.subset_span (Or.inl rfl)
      have hθ_in : θ - 1 ∈ 𝔭 := Ideal.subset_span (Or.inr rfl)
      have hlin : (2 : 𝓞 L) = -((θ - 1) * ((θ - 1) + 2)) - 2 * 2 := by linear_combination hθ2
      rw [hlin]
      exact Submodule.sub_mem _
        (Submodule.neg_mem _ (Ideal.mul_mem_mul hθ_in (Submodule.add_mem _ hθ_in h2_in)))
        (Ideal.mul_mem_mul h2_in h2_in)
  refine ⟨h𝔭sq, ?_⟩
  let g : ℤ := Submodule.IsPrincipal.generator (Ideal.relNorm ℤ 𝔭)
  have hg : Ideal.span {g} = Ideal.relNorm ℤ 𝔭 :=
    Submodule.IsPrincipal.span_singleton_generator _
  have hsq_frac : (((Ideal.relNorm ℤ 𝔭 ^ 2 : Ideal ℤ) : FractionalIdeal ℤ⁰ ℚ)) =
      ((Ideal.span {(4 : ℤ)} : Ideal ℤ) : FractionalIdeal ℤ⁰ ℚ) := by
    rw [← map_pow, h𝔭sq, FractionalIdeal.coeIdeal_relNorm_span_singleton ℤ ℚ (L := L),
      FractionalIdeal.coeIdeal_span_singleton, map_ofNat,
      show (2 : L) = algebraMap ℚ L 2 by simp, Algebra.norm_algebraMap,
      QuadraticAlgebra.finrank_eq_two]
    norm_num
  have hspan_g : Ideal.span {g ^ 2} = Ideal.span {(4 : ℤ)} := by
    rw [sq, ← Ideal.span_singleton_mul_span_singleton, ← sq, hg]
    exact FractionalIdeal.coeIdeal_injective (K := ℚ) hsq_frac
  rcases Ideal.span_singleton_eq_span_singleton.mp hspan_g with ⟨u, hu⟩
  rcases Int.units_eq_one_or u with hu1 | hu1
  · rw [hu1, Units.val_one, mul_one, show (4 : ℤ) = 2 ^ 2 by norm_num,
      sq_eq_sq_iff_eq_or_eq_neg] at hu
    rcases hu with hg2 | hg2
    · rw [← hg, hg2]
    · rw [← hg, hg2, Ideal.span_singleton_neg]
  · exfalso; rw [hu1, Units.val_neg, Units.val_one] at hu; nlinarith [sq_nonneg g]

theorem NumberField.artinDiscriminant_sqrtNegFive :
    let L := QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0
    let β : Basis (Fin 2) ℚ L := QuadraticAlgebra.basis ((-5 : ℤ) : ℚ) 0
    let 𝔭 : Ideal (𝓞 L) := Ideal.span {(2 : 𝓞 L),
      NumberField.integralSqrt (QuadraticAlgebra.omega_sq_eq_algebraMap_int (d := -5)) - 1}
    Nontrivial (Algebra.extensionLattice ℤ (𝓞 L) L) ∧
      Algebra.steinitzClass ℤ ℚ (𝓞 L) L = 1 ∧
      NumberField.steinitzClass ℚ L = 1 ∧
      Module.Free ℤ (𝓞 L) ∧
      (Algebra.extensionLattice ℤ (𝓞 L) L).det β = 1 ∧
      TauCeti.relDiscr ℤ (𝓞 L) = Ideal.span {(20 : ℤ)} ∧
      ((𝔭 : FractionalIdeal (𝓞 L)⁰ L) : Submodule (𝓞 L) L).steinitzClass L ≠ 1 ∧
      (((𝔭 : FractionalIdeal (𝓞 L)⁰ L) : Submodule (𝓞 L) L).restrictScalars ℤ).steinitzClass ℚ =
        1 ∧
      (((𝔭 : FractionalIdeal (𝓞 L)⁰ L) : Submodule (𝓞 L) L).restrictScalars ℤ).det β =
        FractionalIdeal.spanSingleton ℤ⁰ (2 : ℚ) ∧
      ((((𝔭 : FractionalIdeal (𝓞 L)⁰ L)⁻¹ : FractionalIdeal (𝓞 L)⁰ L) :
        Submodule (𝓞 L) L).restrictScalars ℤ).det β =
        FractionalIdeal.spanSingleton ℤ⁰ (2⁻¹ : ℚ) := by
  intro L β 𝔭
  have hsq : Squarefree (-5 : ℤ) :=
    (Int.prime_iff_natAbs_prime.mpr (by simpa using Nat.prime_five)).squarefree
  have hd4 : (-5 : ℤ) % 4 ≠ 1 := by decide
  have hnt : Nontrivial (Algebra.extensionLattice ℤ (𝓞 L) L) :=
    ⟨⟨0, ⟨1, Algebra.mem_extensionLattice_iff.mpr ⟨1, map_one _⟩⟩,
      fun h ↦ zero_ne_one (Subtype.ext_iff.mp h)⟩⟩
  have hfree : Module.Free ℤ (𝓞 L) := inferInstance
  have hclsZ : Algebra.steinitzClass ℤ ℚ (𝓞 L) L = 1 :=
    (Algebra.free_iff_steinitzClass_eq_one ℤ ℚ (𝓞 L) L).mp hfree
  have hclsQ0 : NumberField.steinitzClass ℚ L = 1 := by
    have : IsPrincipalIdealRing (𝓞 ℚ) :=
      IsPrincipalIdealRing.of_surjective
        Rat.ringOfIntegersEquiv.symm Rat.ringOfIntegersEquiv.symm.surjective
    obtain ⟨⟨I, hI⟩, hmk⟩ := ClassGroup.mk0_surjective (NumberField.steinitzClass ℚ L)
    rw [← hmk, ClassGroup.mk0_eq_one_iff]
    exact IsPrincipalIdealRing.principal I
  have hP : Submodule.IsPseudoBasis β (fun _ ↦ (1 : FractionalIdeal ℤ⁰ ℚ))
      (Algebra.extensionLattice ℤ (𝓞 L) L) := by
    refine Submodule.isPseudoBasis_iff.mpr fun x ↦ ?_
    rw [Algebra.mem_extensionLattice_iff,
      show (∃ b : 𝓞 L, algebraMap (𝓞 L) L b = x) ↔ IsIntegral ℤ x from
        ⟨fun ⟨b, hb⟩ ↦ hb ▸ NumberField.RingOfIntegers.isIntegral_coe b,
         fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩,
      QuadraticAlgebra.isIntegral_iff_of_mod_four_ne_one hsq hd4, Fin.forall_fin_two]
    have hrepr : (β.repr x : Fin 2 → ℚ) = ![x.re, x.im] := rfl
    simp only [FractionalIdeal.coeToSubmodule_one, Submodule.mem_one,
      Algebra.algebraMap_eq_smul_one, zsmul_one, hrepr, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact and_congr (exists_congr fun _ ↦ eq_comm) (exists_congr fun _ ↦ eq_comm)
  have hΛ : Submodule.IsFullLattice ℚ (Algebra.extensionLattice ℤ (𝓞 L) L) :=
    Algebra.isLattice_extensionLattice ℤ ℚ (𝓞 L) L
  have hdet1 : (Algebra.extensionLattice ℤ (𝓞 L) L).det β = 1 := by
    rw [hP.det_eq_prod hΛ.fg, Finset.prod_const_one]
  have hrelDiscr : TauCeti.relDiscr ℤ (𝓞 L) = Ideal.span {(20 : ℤ)} := by
    have hcoe := Algebra.coeIdeal_relDiscr_eq_spanSingleton_discr_mul_det_sq ℤ ℚ (𝓞 L) L β
    rw [hdet1, one_pow, mul_one, discr_basis_sqrtNegFive] at hcoe
    have hspan : FractionalIdeal.spanSingleton ℤ⁰ (-20 : ℚ) =
        ((Ideal.span {(20 : ℤ)} : Ideal ℤ) : FractionalIdeal ℤ⁰ ℚ) := by
      rw [show (-20 : ℚ) = algebraMap ℤ ℚ (-20 : ℤ) by norm_num,
        ← FractionalIdeal.coeIdeal_span_singleton, Ideal.span_singleton_neg]
    exact FractionalIdeal.coeIdeal_injective (K := ℚ) (hcoe.trans hspan)
  obtain ⟨h𝔭sq, hN𝔭⟩ : 𝔭 ^ 2 = Ideal.span {(2 : 𝓞 L)} ∧ Ideal.relNorm ℤ 𝔭 = Ideal.span {(2 : ℤ)} :=
    sq_and_relNorm_prime_two_sqrtNegFive
  have h𝔭_ne : 𝔭 ≠ ⊥ := fun h ↦ by
    rw [h, sq, Ideal.bot_mul, eq_comm, Ideal.span_singleton_eq_bot] at h𝔭sq
    exact two_ne_zero h𝔭sq
  have hJ_ne : (𝔭 : FractionalIdeal (𝓞 L)⁰ L) ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.mpr h𝔭_ne
  have hlatL : Submodule.IsFullLattice L ((𝔭 : FractionalIdeal (𝓞 L)⁰ L) : Submodule (𝓞 L) L) :=
    FractionalIdeal.isLattice_restrictScalars (𝓞 L) L hJ_ne
  have hclsL_ne :
      ((𝔭 : FractionalIdeal (𝓞 L)⁰ L) : Submodule (𝓞 L) L).steinitzClass L ≠ 1 := by
    intro h1
    let u : Basis Unit L L := Basis.singleton Unit L
    have hPu : Submodule.IsPseudoBasis u
        (fun _ ↦ (𝔭 : FractionalIdeal (𝓞 L)⁰ L))
        ((𝔭 : FractionalIdeal (𝓞 L)⁰ L) : Submodule (𝓞 L) L) :=
      Submodule.isPseudoBasis_iff.mpr fun x ↦ by simp [u, Basis.singleton_repr]
    have hdetu : ((𝔭 : FractionalIdeal (𝓞 L)⁰ L) : Submodule (𝓞 L) L).det u =
        (𝔭 : FractionalIdeal (𝓞 L)⁰ L) := by
      rw [hPu.det_eq_prod hlatL.fg, Finset.univ_unique, PUnit.default_eq_unit,
        Finset.prod_singleton]
    have hI0 : 𝔭 ∈ (Ideal (𝓞 L))⁰ := mem_nonZeroDivisors_of_ne_zero h𝔭_ne
    have hmk : ClassGroup.mk L (Submodule.IsLattice.detUnit hlatL u) =
        ClassGroup.mk0 ⟨𝔭, hI0⟩ := by
      rw [← ClassGroup.mk_mk0 L ⟨𝔭, hI0⟩]
      exact congr_arg (ClassGroup.mk L) (Units.ext hdetu)
    rw [Submodule.IsLattice.steinitzClass_eq_mk hlatL u, hmk, ClassGroup.mk0_eq_one_iff] at h1
    exact TauCeti.NumberField.SqrtNegFive.not_isPrincipal_span_two_integralSqrt_sub_one h1
  have hdet𝔭 : (((𝔭 : FractionalIdeal (𝓞 L)⁰ L) : Submodule (𝓞 L) L).restrictScalars ℤ).det β =
      FractionalIdeal.spanSingleton ℤ⁰ (2 : ℚ) := by
    rw [FractionalIdeal.det_restrictScalars_coeIdeal ℤ ℚ β 𝔭,
      show (((1 : FractionalIdeal (𝓞 L)⁰ L) : Submodule (𝓞 L) L).restrictScalars ℤ) =
        Algebra.extensionLattice ℤ (𝓞 L) L from rfl,
      hdet1, mul_one, hN𝔭, FractionalIdeal.coeIdeal_span_singleton]
    rfl
  have hclsQ :
      (((𝔭 : FractionalIdeal (𝓞 L)⁰ L) : Submodule (𝓞 L) L).restrictScalars ℤ).steinitzClass ℚ =
        1 := by
    rw [FractionalIdeal.steinitzClass_restrictScalars ℤ ℚ hJ_ne,
      show (((1 : FractionalIdeal (𝓞 L)⁰ L) :
          Submodule (𝓞 L) L).restrictScalars ℤ).steinitzClass ℚ =
        Algebra.steinitzClass ℤ ℚ (𝓞 L) L from rfl,
      hclsZ, mul_one, ClassGroup.mk_eq_one_iff]
    rw [Units.val_mk0, PaperLib.FractionalIdeal.relNorm_coeIdeal, hN𝔭,
      FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.coeToSubmodule_spanSingleton]
    exact ⟨⟨2, rfl⟩⟩
  have hdet𝔭_inv :
      ((((𝔭 : FractionalIdeal (𝓞 L)⁰ L)⁻¹ : FractionalIdeal (𝓞 L)⁰ L) :
        Submodule (𝓞 L) L).restrictScalars ℤ).det β =
        FractionalIdeal.spanSingleton ℤ⁰ (2⁻¹ : ℚ) := by
    rw [FractionalIdeal.det_restrictScalars_eq_relNorm_mul_det ℤ ℚ β _,
      show (((1 : FractionalIdeal (𝓞 L)⁰ L) : Submodule (𝓞 L) L).restrictScalars ℤ) =
        Algebra.extensionLattice ℤ (𝓞 L) L from rfl,
      hdet1, mul_one, map_inv₀, PaperLib.FractionalIdeal.relNorm_coeIdeal, hN𝔭,
      FractionalIdeal.coeIdeal_span_singleton, ← FractionalIdeal.spanSingleton_inv]
    rfl
  exact ⟨hnt, hclsZ, hclsQ0, hfree, hdet1, hrelDiscr, hclsL_ne, hclsQ, hdet𝔭, hdet𝔭_inv⟩

end Witnesses
