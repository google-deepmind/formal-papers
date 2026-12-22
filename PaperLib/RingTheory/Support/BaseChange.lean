module

public import PaperLib.Topology.Sets.SpecializationClosure.Defs
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.RingTheory.Support

import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Spectrum.Prime.Module
import TauCeti.RingTheory.Spectrum.Prime.FiberDimension

/-!
# Support of Modules under Localization, Tensor Products, and Base Change

This module develops the behavior of `Module.support` under module localization, restriction of
scalars along localization and surjective algebra maps, tensor products over a commutative ring, and
arbitrary base change of finite modules (Stacks Tag 0BUR), together with sharpness counterexamples
over `ℤ`.

## Main declarations

- `IsLocalizedModule.mem_support_iff`, `IsLocalizedModule.support_eq_preimage_comap`,
  `LocalizedModule.support_eq_preimage_comap`: over a localized ring `R'` of `R` at a submonoid
  `S`, the support of an `S`-localized module `M'` over `R'` is the preimage of `Module.support R M`
  under `PrimeSpectrum.comap (algebraMap R R')`.
- `IsLocalizedModule.mem_support_restrictScalars_iff`,
  `IsLocalizedModule.support_restrictScalars_eq_specializationClosure`,
  `IsLocalizedModule.support_restrictScalars_eq_specializationClosure_image_comap`: viewing an
  `S`-localized module `M'` as an `R`-module by restriction of scalars, its `R`-support equals the
  specialization closure of the set of primes in `Module.support R M` disjoint from `S`.
- `Module.support_tensorProduct_subset`, `Module.support_tensorProduct`,
  `Module.support_tensorProduct_of_finite_of_flat`,
  `Module.support_tensorProduct_of_finitePresentation_of_flat`: inclusion
  `Module.support R (M ⊗[R] N) ⊆ Module.support R M ∩ Module.support R N` for arbitrary modules,
  and equality when both factors are finite or when one factor is finite (or finitely presented) and
  flat.
- `Module.support_baseChange_subset_preimage_comap`, `Module.mem_support_baseChange_iff`,
  `Module.support_baseChange`, `IsBaseChange.support_eq_preimage_comap`: Stacks Tag 0BUR,
  identifying `Module.support A (A ⊗[R] M)` with
  `PrimeSpectrum.comap (algebraMap R A) ⁻¹' Module.support R M`
  for any finite `R`-module `M` and arbitrary commutative `R`-algebra `A`.
- `Module.mem_support_of_surjective_algebraMap_iff`,
  `Module.support_eq_preimage_comap_of_surjective`,
  `Module.support_restrictScalars_eq_image_comap_of_surjective`: invariance of module support under
  surjective scalar restriction.
- `Module.subsingleton_quotient_span_two_tensorProduct_rat`, `Module.support_rat_int`,
  `Module.support_quotient_span_two_tensorProduct_rat_ne_inter`,
  `Module.finitePresentation_and_flat_support_quotient_span_two_tensorProduct_rat`,
  `Module.support_baseChange_quotient_span_two_rat`,
  `Module.nonempty_preimage_comap_quotient_span_two_support_rat`,
  `Module.support_baseChange_quotient_span_two_rat_ne_preimage_comap`: over `ℤ`, the tensor product
  `(ℤ ⧸ Ideal.span {2}) ⊗[ℤ] ℚ` vanishes even though `Module.support ℤ ℚ = Set.univ` and both the
  intersection of the two factor supports and the `PrimeSpectrum.comap` preimage of
  `Module.support ℤ ℚ` along `ℤ → ℤ ⧸ Ideal.span {2}` are nonempty, showing that finiteness and
  flatness cannot be split across tensor factors and that `[Module.Finite R M]` cannot be dropped
  in `Module.support_baseChange`.
-/

public section

open TensorProduct

/-! ### Support under localization and restriction of scalars -/

section LocalizationOverLocalizedRing

variable {R R' M M' : Type*} [CommRing R] [CommRing R'] [Algebra R R']
  [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M'] [Module R' M']
  [IsScalarTower R R' M']

/-- If `R'` is a localization of `R` at a submonoid `S` and `f : M →ₗ[R] M'` exhibits `M'` as an
`S`-localized module with compatible `R'`-module structure, then a prime `q` of `R'` belongs to
`Module.support R' M'` if and only if its contraction to `R` belongs to `Module.support R M`. -/
theorem IsLocalizedModule.mem_support_iff (S : Submonoid R) [IsLocalization S R']
    (f : M →ₗ[R] M') [IsLocalizedModule S f] {q : PrimeSpectrum R'} :
    q ∈ Module.support R' M' ↔
      PrimeSpectrum.comap (algebraMap R R') q ∈ Module.support R M := by
  rw [Module.mem_support_iff', Module.mem_support_iff']
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun ⟨m, hm⟩ ↦ ?_⟩
  · obtain ⟨⟨m, s⟩, hms⟩ := IsLocalizedModule.surj S f x
    refine ⟨m, fun a ha ham ↦ ?_⟩
    have ha' : algebraMap R R' a ∉ q.asIdeal := ha
    have hs' : algebraMap R R' s ∉ q.asIdeal :=
      fun hs_mem ↦ q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem q.asIdeal hs_mem
        (IsLocalization.map_units R' s))
    have has' : algebraMap R R' (a * s) ∉ q.asIdeal := by
      rw [map_mul]
      exact fun hmem ↦ (q.isPrime.mem_or_mem hmem).elim ha' hs'
    refine hx (algebraMap R R' (a * s)) has' ?_
    rw [algebraMap_smul, mul_smul, Submonoid.smul_def] at *
    rw [hms, ← f.map_smul, ham, map_zero]
  · refine ⟨f m, fun b hb hbm ↦ ?_⟩
    obtain ⟨r, t, rfl⟩ := IsLocalization.exists_mk'_eq S b
    have hr : r ∉ (PrimeSpectrum.comap (algebraMap R R') q).asIdeal := by
      intro hr_mem
      apply hb
      rw [IsLocalization.mk'_eq_mul_mk'_one]
      exact Ideal.mul_mem_right _ q.asIdeal hr_mem
    have hfm : f (r • m) = 0 := by
      rw [f.map_smul, ← algebraMap_smul R' r (f m), ← IsLocalization.mk'_spec' R' r t,
        mul_smul, hbm, smul_zero]
    obtain ⟨u, hu⟩ := IsLocalizedModule.exists_of_eq (S := S) (f := f) (hfm.trans f.map_zero.symm)
    rw [smul_zero, Submonoid.smul_def, ← mul_smul] at hu
    have hu' : (u : R) ∉ (PrimeSpectrum.comap (algebraMap R R') q).asIdeal :=
      fun hu_mem ↦ q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem q.asIdeal hu_mem
        (IsLocalization.map_units R' u))
    have hur : (u : R) * r ∉ (PrimeSpectrum.comap (algebraMap R R') q).asIdeal :=
      fun hmem ↦ ((PrimeSpectrum.comap (algebraMap R R') q).isPrime.mem_or_mem hmem).elim hu' hr
    exact hm ((u : R) * r) hur hu

/-- If `R'` is a localization of `R` at `S` and `f : M →ₗ[R] M'` is an `S`-localization of `M`
equipped with a compatible `R'`-action, then `Module.support R' M'` is the preimage of
`Module.support R M` under `PrimeSpectrum.comap (algebraMap R R')`. -/
theorem IsLocalizedModule.support_eq_preimage_comap (S : Submonoid R) [IsLocalization S R']
    (f : M →ₗ[R] M') [IsLocalizedModule S f] :
    Module.support R' M' = PrimeSpectrum.comap (algebraMap R R') ⁻¹' Module.support R M :=
  Set.ext fun _ ↦ IsLocalizedModule.mem_support_iff S f

end LocalizationOverLocalizedRing

section CanonicalLocalizedModule

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Membership in the support of `LocalizedModule S M` over `Localization S` is equivalent to
membership of the contracted prime in `Module.support R M`. -/
theorem LocalizedModule.mem_support_iff (S : Submonoid R)
    {q : PrimeSpectrum (Localization S)} :
    q ∈ Module.support (Localization S) (LocalizedModule S M) ↔
      PrimeSpectrum.comap (algebraMap R (Localization S)) q ∈ Module.support R M :=
  IsLocalizedModule.mem_support_iff S (LocalizedModule.mkLinearMap S M)

/-- The support of `LocalizedModule S M` over `Localization S` is the preimage of
`Module.support R M` under `PrimeSpectrum.comap (algebraMap R (Localization S))`. -/
@[simp]
theorem LocalizedModule.support_eq_preimage_comap (S : Submonoid R) :
    Module.support (Localization S) (LocalizedModule S M) =
      PrimeSpectrum.comap (algebraMap R (Localization S)) ⁻¹' Module.support R M :=
  IsLocalizedModule.support_eq_preimage_comap S (LocalizedModule.mkLinearMap S M)

/-- The support of `LocalizedModule.Away r M` over `Localization.Away r` is the preimage of
`Module.support R M` under `PrimeSpectrum.comap (algebraMap R (Localization.Away r))`. -/
theorem LocalizedModule.support_away_eq_preimage_comap (r : R) :
    Module.support (Localization.Away r) (LocalizedModule.Away r M) =
      PrimeSpectrum.comap (algebraMap R (Localization.Away r)) ⁻¹' Module.support R M :=
  LocalizedModule.support_eq_preimage_comap (Submonoid.powers r)

/-- For a prime ideal `p` of `R`, the support of `LocalizedModule p.primeCompl M` over
`Localization.AtPrime p` is the preimage of `Module.support R M` under
`PrimeSpectrum.comap (algebraMap R (Localization.AtPrime p))`. -/
theorem LocalizedModule.support_atPrime_eq_preimage_comap (p : Ideal R) [p.IsPrime] :
    Module.support (Localization.AtPrime p) (LocalizedModule p.primeCompl M) =
      PrimeSpectrum.comap (algebraMap R (Localization.AtPrime p)) ⁻¹' Module.support R M :=
  LocalizedModule.support_eq_preimage_comap p.primeCompl

end CanonicalLocalizedModule

section LocalizationRestrictScalars

variable {R M M' : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup M'] [Module R M']

/-- Viewing an `S`-localized module `M'` as an `R`-module, a prime `p` of `R` belongs to
`Module.support R M'` if and only if `p` contains a prime `q ∈ Module.support R M` disjoint from
`S`. -/
theorem IsLocalizedModule.mem_support_restrictScalars_iff (S : Submonoid R)
    (f : M →ₗ[R] M') [IsLocalizedModule S f] {p : PrimeSpectrum R} :
    p ∈ Module.support R M' ↔
      ∃ q ∈ Module.support R M, q ≤ p ∧ Disjoint (q.asIdeal : Set R) (S : Set R) := by
  refine ⟨fun hp ↦ ?_, fun ⟨q, hqM, hqp, hdisj⟩ ↦ ?_⟩
  · obtain ⟨x, hx⟩ := Module.mem_support_iff'.mp hp
    obtain ⟨⟨m, s⟩, hms⟩ := IsLocalizedModule.surj S f x
    let I : Ideal R := (Submodule.span R {m}).annihilator
    let T : Submonoid R := S ⊔ p.asIdeal.primeCompl
    have hIT : Disjoint (I : Set R) (T : Set R) := by
      rw [Set.disjoint_left]
      intro t htI htT
      obtain ⟨u, huS, v, hvP, rfl⟩ := Submonoid.mem_sup.mp htT
      have huvm : (u * v) • m = 0 := (Submodule.mem_annihilator_span_singleton m (u * v)).mp htI
      have hvx : v • x = 0 := by
        let us : S := ⟨u, huS⟩ * s
        have hunit : Function.Injective (algebraMap R (Module.End R M') us) :=
          ((Module.End.isUnit_iff _).mp (IsLocalizedModule.map_units f us)).1
        apply hunit
        rw [map_zero, Module.algebraMap_end_apply]
        calc (us : R) • (v • x)
          _ = u • ((s : R) • (v • x)) := by simp [us, mul_smul]
          _ = u • (v • ((s : R) • x)) := by rw [smul_comm (s : R) v x]
          _ = (u * v) • f m := by rw [← Submonoid.smul_def, hms, mul_smul]
          _ = f ((u * v) • m) := (f.map_smul (u * v) m).symm
          _ = 0 := by rw [huvm, map_zero]
      exact hx v hvP hvx
    obtain ⟨q, hqPrime, hIq, hqT⟩ := Ideal.exists_le_prime_disjoint I T hIT
    refine ⟨⟨q, hqPrime⟩, Module.mem_support_iff_exists_annihilator.mpr ⟨m, hIq⟩, ?_, ?_⟩
    · intro r hrq
      by_contra hrp
      exact Set.disjoint_left.mp hqT hrq (Submonoid.mem_sup_right hrp)
    · exact hqT.mono_right (SetLike.coe_subset_coe.mpr le_sup_left)
  · obtain ⟨m, hm⟩ := Module.mem_support_iff'.mp hqM
    refine Module.mem_support_iff'.mpr ⟨f m, fun r hr hrfm ↦ ?_⟩
    have hfrm : f (r • m) = 0 := by rw [f.map_smul, hrfm]
    obtain ⟨s, hs⟩ :=
      IsLocalizedModule.exists_of_eq (S := S) (f := f) (hfrm.trans f.map_zero.symm)
    rw [smul_zero, Submonoid.smul_def, ← mul_smul] at hs
    have hrq : r ∉ q.asIdeal := fun hmem ↦ hr (hqp hmem)
    have hsq : (s : R) ∉ q.asIdeal := fun hmem ↦ Set.disjoint_left.mp hdisj hmem s.property
    have hsrq : (s : R) * r ∉ q.asIdeal :=
      fun hmem ↦ (q.isPrime.mem_or_mem hmem).elim hsq hrq
    exact hm ((s : R) * r) hsrq hs

/-- Viewing an `S`-localized module `M'` as an `R`-module, its `R`-support is contained in
`Module.support R M`. -/
theorem IsLocalizedModule.support_restrictScalars_subset (S : Submonoid R)
    (f : M →ₗ[R] M') [IsLocalizedModule S f] :
    Module.support R M' ⊆ Module.support R M := by
  intro p hp
  obtain ⟨q, hqM, hqp, -⟩ := (IsLocalizedModule.mem_support_restrictScalars_iff S f).mp hp
  exact Module.mem_support_mono hqp hqM

/-- At any prime `p` of `R` disjoint from `S`, membership in `Module.support R M'` agrees with
membership in `Module.support R M`. -/
theorem IsLocalizedModule.mem_support_restrictScalars_iff_of_disjoint (S : Submonoid R)
    (f : M →ₗ[R] M') [IsLocalizedModule S f] {p : PrimeSpectrum R}
    (hp : Disjoint (p.asIdeal : Set R) (S : Set R)) :
    p ∈ Module.support R M' ↔ p ∈ Module.support R M :=
  ⟨fun h ↦ IsLocalizedModule.support_restrictScalars_subset S f h,
    fun h ↦ (IsLocalizedModule.mem_support_restrictScalars_iff S f).mpr ⟨p, h, le_rfl, hp⟩⟩

/-- Intersecting `Module.support R M'` with the locus of primes disjoint from `S` recovers the
intersection of `Module.support R M` with the same locus. -/
theorem IsLocalizedModule.support_restrictScalars_inter_disjoint (S : Submonoid R)
    (f : M →ₗ[R] M') [IsLocalizedModule S f] :
    Module.support R M' ∩ {p : PrimeSpectrum R | Disjoint (p.asIdeal : Set R) (S : Set R)} =
      Module.support R M ∩ {p : PrimeSpectrum R | Disjoint (p.asIdeal : Set R) (S : Set R)} := by
  ext p
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, and_congr_left_iff]
  exact IsLocalizedModule.mem_support_restrictScalars_iff_of_disjoint S f

/-- Viewing an `S`-localized module `M'` as an `R`-module, `Module.support R M'` equals the
specialization closure in `PrimeSpectrum R` of the set of primes in `Module.support R M` disjoint
from `S`. -/
theorem IsLocalizedModule.support_restrictScalars_eq_specializationClosure (S : Submonoid R)
    (f : M →ₗ[R] M') [IsLocalizedModule S f] :
    Module.support R M' =
      PaperLib.TopologicalSpace.specializationClosure
        (Module.support R M ∩
          {q : PrimeSpectrum R | Disjoint (q.asIdeal : Set R) (S : Set R)}) := by
  ext p
  rw [IsLocalizedModule.mem_support_restrictScalars_iff S f,
    PaperLib.TopologicalSpace.mem_specializationClosure_iff]
  refine ⟨fun ⟨q, hqM, hqp, hdisj⟩ ↦
      ⟨q, ⟨hqM, hdisj⟩, (PrimeSpectrum.le_iff_specializes q p).mp hqp⟩,
    fun ⟨q, ⟨hqM, hdisj⟩, hqp⟩ ↦
      ⟨q, hqM, (PrimeSpectrum.le_iff_specializes q p).mpr hqp, hdisj⟩⟩

/-- A prime `p` of `R` belongs to `Module.support R (LocalizedModule S M)` if and only if `p`
contains a prime `q ∈ Module.support R M` disjoint from `S`. -/
theorem LocalizedModule.mem_support_restrictScalars_iff (S : Submonoid R)
    {p : PrimeSpectrum R} :
    p ∈ Module.support R (LocalizedModule S M) ↔
      ∃ q ∈ Module.support R M, q ≤ p ∧ Disjoint (q.asIdeal : Set R) (S : Set R) :=
  IsLocalizedModule.mem_support_restrictScalars_iff S (LocalizedModule.mkLinearMap S M)

/-- Viewed as an `R`-module, `LocalizedModule S M` has support equal to the specialization closure
of the primes in `Module.support R M` disjoint from `S`. -/
theorem LocalizedModule.support_restrictScalars_eq_specializationClosure (S : Submonoid R) :
    Module.support R (LocalizedModule S M) =
      PaperLib.TopologicalSpace.specializationClosure
        (Module.support R M ∩
          {q : PrimeSpectrum R | Disjoint (q.asIdeal : Set R) (S : Set R)}) :=
  IsLocalizedModule.support_restrictScalars_eq_specializationClosure S
    (LocalizedModule.mkLinearMap S M)

end LocalizationRestrictScalars

section LocalizationRestrictScalarsImage

variable {R R' M M' : Type*} [CommRing R] [CommRing R'] [Algebra R R']
  [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M'] [Module R' M']
  [IsScalarTower R R' M']

/-- When `R'` is an `S`-localization of `R` and `M'` is an `S`-localized module with compatible
`R'`-action, `Module.support R M'` equals the specialization closure of the image of
`Module.support R' M'` under `PrimeSpectrum.comap (algebraMap R R')`. -/
theorem IsLocalizedModule.support_restrictScalars_eq_specializationClosure_image_comap
    (S : Submonoid R) [IsLocalization S R'] (f : M →ₗ[R] M') [IsLocalizedModule S f] :
    Module.support R M' =
      PaperLib.TopologicalSpace.specializationClosure
        (PrimeSpectrum.comap (algebraMap R R') '' Module.support R' M') := by
  rw [IsLocalizedModule.support_eq_preimage_comap (R' := R') S f,
    Set.image_preimage_eq_inter_range,
    PrimeSpectrum.localization_comap_range R' S,
    IsLocalizedModule.support_restrictScalars_eq_specializationClosure S f]
  congr 2
  ext q
  exact disjoint_comm

end LocalizationRestrictScalarsImage

/-! ### Support of tensor products over a commutative ring -/

section TensorProductSupport

private lemma nontrivial_tensorProduct_of_free {A P Q : Type*} [CommSemiring A]
    [AddCommMonoid P] [Module A P] [Module.Free A P] [Nontrivial P]
    [AddCommMonoid Q] [Module A Q] [Nontrivial Q] :
    Nontrivial (P ⊗[A] Q) := by
  let b := Module.Free.chooseBasis A P
  have hι : Nonempty (Module.Free.ChooseBasisIndex A P) := by
    by_contra! h
    exact not_subsingleton P b.repr.subsingleton
  obtain ⟨i⟩ := hι
  obtain ⟨q, hq⟩ := exists_ne (0 : Q)
  refine ⟨b i ⊗ₜ[A] q, 0, fun hzero ↦ hq ?_⟩
  have h1 : (TensorProduct.lid A Q) (((b.coord i).rTensor Q) (b i ⊗ₜ[A] q)) = q := by
    simp
  rw [hzero, map_zero, map_zero] at h1
  exact h1.symm

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

private lemma support_tensorProduct_subset_left :
    Module.support R (M ⊗[R] N) ⊆ Module.support R M := by
  intro p
  contrapose
  rw [Module.notMem_support_iff', Module.notMem_support_iff']
  intro h z
  induction z using TensorProduct.inductionOn with
  | tmul m n =>
    obtain ⟨r, hr, hrm⟩ := h m
    exact ⟨r, hr, by rw [TensorProduct.smul_tmul', hrm, TensorProduct.zero_tmul]⟩
  | add x y ihx ihy =>
    obtain ⟨r, hr, hrx⟩ := ihx
    obtain ⟨s, hs, hsy⟩ := ihy
    refine ⟨r * s, p.asIdeal.primeCompl.mul_mem hr hs, ?_⟩
    rw [smul_add, mul_comm r s, mul_smul, hrx, smul_zero, mul_comm s r, mul_smul, hsy,
      smul_zero, add_zero]

/-- For arbitrary `R`-modules `M` and `N`, the support of `M ⊗[R] N` is contained in the
intersection of `Module.support R M` and `Module.support R N`. -/
theorem Module.support_tensorProduct_subset :
    Module.support R (M ⊗[R] N) ⊆ Module.support R M ∩ Module.support R N :=
  Set.subset_inter support_tensorProduct_subset_left
    ((TensorProduct.comm R M N).support_eq.subset.trans support_tensorProduct_subset_left)

/-- If `M` and `N` are finite `R`-modules, a prime `p` belongs to `Module.support R (M ⊗[R] N)` if
and only if `p` belongs to both `Module.support R M` and `Module.support R N`. -/
theorem Module.mem_support_tensorProduct_iff [Module.Finite R M] [Module.Finite R N]
    {p : PrimeSpectrum R} :
    p ∈ Module.support R (M ⊗[R] N) ↔
      p ∈ Module.support R M ∧ p ∈ Module.support R N := by
  refine ⟨fun hp ↦ Module.support_tensorProduct_subset hp, fun ⟨hpM, hpN⟩ ↦ ?_⟩
  rw [Module.mem_support_iff_nontrivial_residueField_tensorProduct] at hpM hpN ⊢
  let k := p.asIdeal.ResidueField
  have hk : Nontrivial ((k ⊗[R] M) ⊗[k] (k ⊗[R] N)) := nontrivial_tensorProduct_of_free
  exact (AlgebraTensorModule.distribBaseChange R k M N).nontrivial

/-- For finite `R`-modules `M` and `N`, the support of `M ⊗[R] N` equals the intersection
`Module.support R M ∩ Module.support R N`. -/
@[simp]
theorem Module.support_tensorProduct [Module.Finite R M] [Module.Finite R N] :
    Module.support R (M ⊗[R] N) = Module.support R M ∩ Module.support R N :=
  Set.ext fun _ ↦ Module.mem_support_tensorProduct_iff

/-- If `M` is a finite flat `R`-module and `N` is an arbitrary `R`-module, then the support of
`M ⊗[R] N` equals `Module.support R M ∩ Module.support R N`. -/
theorem Module.support_tensorProduct_of_finite_of_flat [Module.Finite R M] [Module.Flat R M] :
    Module.support R (M ⊗[R] N) = Module.support R M ∩ Module.support R N := by
  refine Module.support_tensorProduct_subset.antisymm fun p ⟨hpM, hpN⟩ ↦ ?_
  rw [Module.mem_support_iff] at hpM hpN ⊢
  let S := p.asIdeal.primeCompl
  let Rₚ := Localization.AtPrime p.asIdeal
  have hMₚ : Nontrivial (Rₚ ⊗[R] M) := (LocalizedModule.equivTensorProduct S M).symm.nontrivial
  have hNₚ : Nontrivial (Rₚ ⊗[R] N) := (LocalizedModule.equivTensorProduct S N).symm.nontrivial
  have hFree : Module.Free Rₚ (Rₚ ⊗[R] M) := Module.free_of_flat_of_isLocalRing
  have hTensor : Nontrivial ((Rₚ ⊗[R] M) ⊗[Rₚ] (Rₚ ⊗[R] N)) := nontrivial_tensorProduct_of_free
  have hBase : Nontrivial (Rₚ ⊗[R] (M ⊗[R] N)) :=
    (AlgebraTensorModule.distribBaseChange R Rₚ M N).nontrivial
  exact (LocalizedModule.equivTensorProduct S (M ⊗[R] N)).nontrivial

/-- If `N` is a finite flat `R`-module and `M` is an arbitrary `R`-module, then the support of
`M ⊗[R] N` equals `Module.support R M ∩ Module.support R N`. -/
theorem Module.support_tensorProduct_of_flat_of_finite [Module.Finite R N] [Module.Flat R N] :
    Module.support R (M ⊗[R] N) = Module.support R M ∩ Module.support R N := by
  rw [(TensorProduct.comm R M N).support_eq, Module.support_tensorProduct_of_finite_of_flat,
    Set.inter_comm]

/-- If `M` is a finitely presented flat `R`-module and `N` is an arbitrary `R`-module, then the
support of `M ⊗[R] N` equals `Module.support R M ∩ Module.support R N`. -/
theorem Module.support_tensorProduct_of_finitePresentation_of_flat [Module.FinitePresentation R M]
    [Module.Flat R M] :
    Module.support R (M ⊗[R] N) = Module.support R M ∩ Module.support R N :=
  Module.support_tensorProduct_of_finite_of_flat

/-- If `N` is a finitely presented flat `R`-module and `M` is an arbitrary `R`-module, then the
support of `M ⊗[R] N` equals `Module.support R M ∩ Module.support R N`. -/
theorem Module.support_tensorProduct_of_flat_of_finitePresentation [Module.FinitePresentation R N]
    [Module.Flat R N] :
    Module.support R (M ⊗[R] N) = Module.support R M ∩ Module.support R N :=
  Module.support_tensorProduct_of_flat_of_finite

end TensorProductSupport

section IsTensorProductSupport

variable {R M N P : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
  {f : M →ₗ[R] N →ₗ[R] P}

/-- If `f : M →ₗ[R] N →ₗ[R] P` exhibits `P` as a tensor product of `M` and `N` over `R`, then
`Module.support R P ⊆ Module.support R M ∩ Module.support R N`. -/
theorem IsTensorProduct.support_subset (hf : IsTensorProduct f) :
    Module.support R P ⊆ Module.support R M ∩ Module.support R N :=
  hf.equiv.symm.support_eq.subset.trans Module.support_tensorProduct_subset

/-- If `f : M →ₗ[R] N →ₗ[R] P` exhibits `P` as a tensor product of finite `R`-modules `M` and `N`,
then `Module.support R P = Module.support R M ∩ Module.support R N`. -/
theorem IsTensorProduct.support_eq [Module.Finite R M] [Module.Finite R N]
    (hf : IsTensorProduct f) :
    Module.support R P = Module.support R M ∩ Module.support R N :=
  hf.equiv.symm.support_eq.trans Module.support_tensorProduct

end IsTensorProductSupport

/-! ### Support under base change (Stacks Tag 0BUR) and surjective scalar restriction -/

section BaseChange

variable {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module R M]

/-- For any `R`-module `M` and commutative `R`-algebra `A`, the support of `A ⊗[R] M` over `A` is
contained in the preimage of `Module.support R M` under `PrimeSpectrum.comap (algebraMap R A)`. -/
theorem Module.support_baseChange_subset_preimage_comap :
    Module.support A (A ⊗[R] M) ⊆
      PrimeSpectrum.comap (algebraMap R A) ⁻¹' Module.support R M :=
  Module.support_subset_preimage_comap.trans
    (Set.preimage_mono (Module.support_tensorProduct_subset.trans Set.inter_subset_right))

/-- **Stacks Tag 0BUR** (pointwise form): for a finite `R`-module `M` and an arbitrary commutative
`R`-algebra `A`, a prime `q` of `A` lies in `Module.support A (A ⊗[R] M)` if and only if
`PrimeSpectrum.comap (algebraMap R A) q` lies in `Module.support R M`. -/
theorem Module.mem_support_baseChange_iff [Module.Finite R M] {q : PrimeSpectrum A} :
    q ∈ Module.support A (A ⊗[R] M) ↔
      PrimeSpectrum.comap (algebraMap R A) q ∈ Module.support R M := by
  rw [Module.mem_support_iff_nontrivial_residueField_tensorProduct,
    Module.mem_support_iff_nontrivial_residueField_tensorProduct,
    ← Module.finrank_pos_iff (R := q.asIdeal.ResidueField),
    ← Module.finrank_pos_iff (R := (PrimeSpectrum.comap (algebraMap R A) q).asIdeal.ResidueField)]
  exact Eq.to_iff (congrArg (0 < ·) (Ideal.finrank_fiber_baseChange q.asIdeal))

/-- **Stacks Tag 0BUR**: for a finite `R`-module `M` and an arbitrary commutative `R`-algebra `A`,
the support of `A ⊗[R] M` over `A` equals the preimage of `Module.support R M` under
`PrimeSpectrum.comap (algebraMap R A)`. -/
@[simp]
theorem Module.support_baseChange [Module.Finite R M] :
    Module.support A (A ⊗[R] M) =
      PrimeSpectrum.comap (algebraMap R A) ⁻¹' Module.support R M :=
  Set.ext fun _ ↦ Module.mem_support_baseChange_iff

end BaseChange

section IsBaseChangeSupport

variable {R A M M' : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M'] [Module A M']
  [IsScalarTower R A M'] {g : M →ₗ[R] M'}

/-- If `g : M →ₗ[R] M'` exhibits `M'` as the base change of `M` to `A`, then `Module.support A M'`
is contained in `PrimeSpectrum.comap (algebraMap R A) ⁻¹' Module.support R M`. -/
theorem IsBaseChange.support_subset_preimage_comap (hg : IsBaseChange A g) :
    Module.support A M' ⊆ PrimeSpectrum.comap (algebraMap R A) ⁻¹' Module.support R M :=
  hg.equiv.symm.support_eq.subset.trans Module.support_baseChange_subset_preimage_comap

/-- If `g : M →ₗ[R] M'` exhibits `M'` as the base change to `A` of a finite `R`-module `M`, then a
prime `q` of `A` belongs to `Module.support A M'` if and only if its contraction to `R` belongs to
`Module.support R M`. -/
theorem IsBaseChange.mem_support_iff [Module.Finite R M] {q : PrimeSpectrum A}
    (hg : IsBaseChange A g) :
    q ∈ Module.support A M' ↔ PrimeSpectrum.comap (algebraMap R A) q ∈ Module.support R M := by
  rw [← hg.equiv.support_eq, Module.mem_support_baseChange_iff]

/-- If `g : M →ₗ[R] M'` exhibits `M'` as the base change to `A` of a finite `R`-module `M`, then
`Module.support A M'` equals `PrimeSpectrum.comap (algebraMap R A) ⁻¹' Module.support R M`. -/
theorem IsBaseChange.support_eq_preimage_comap [Module.Finite R M] (hg : IsBaseChange A g) :
    Module.support A M' = PrimeSpectrum.comap (algebraMap R A) ⁻¹' Module.support R M :=
  hg.equiv.symm.support_eq.trans Module.support_baseChange

end IsBaseChangeSupport

section SurjectiveAlgebraMap

variable {R A N : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower R A N]

/-- Along a surjective algebra map `R → A`, a prime `q` of `A` belongs to `Module.support A N` for
an arbitrary `A`-module `N` if and only if its contraction to `R` belongs to
`Module.support R N`. -/
theorem Module.mem_support_of_surjective_algebraMap_iff {q : PrimeSpectrum A}
    (hf : Function.Surjective (algebraMap R A)) :
    q ∈ Module.support A N ↔ PrimeSpectrum.comap (algebraMap R A) q ∈ Module.support R N := by
  refine ⟨fun hq ↦ Module.support_subset_preimage_comap (R := R) (A := A) hq, fun hp ↦ ?_⟩
  obtain ⟨x, hx⟩ := Module.mem_support_iff'.mp hp
  refine Module.mem_support_iff'.mpr ⟨x, fun a ha hax ↦ ?_⟩
  obtain ⟨r, rfl⟩ := hf a
  rw [algebraMap_smul] at hax
  exact hx r ha hax

/-- Along a surjective algebra map `R → A`, the `A`-support of any `A`-module `N` equals the
preimage of `Module.support R N` under `PrimeSpectrum.comap (algebraMap R A)`. -/
theorem Module.support_eq_preimage_comap_of_surjective
    (hf : Function.Surjective (algebraMap R A)) :
    Module.support A N = PrimeSpectrum.comap (algebraMap R A) ⁻¹' Module.support R N :=
  Set.ext fun _ ↦ Module.mem_support_of_surjective_algebraMap_iff hf

/-- Along a surjective algebra map `R → A`, the `R`-support of any `A`-module `N` equals the image
of `Module.support A N` under `PrimeSpectrum.comap (algebraMap R A)`. -/
theorem Module.support_restrictScalars_eq_image_comap_of_surjective
    (hf : Function.Surjective (algebraMap R A)) :
    Module.support R N = PrimeSpectrum.comap (algebraMap R A) '' Module.support A N := by
  rw [Module.support_eq_preimage_comap_of_surjective hf, Set.image_preimage_eq_inter_range,
    range_comap_of_surjective A (algebraMap R A) hf]
  symm
  refine Set.inter_eq_self_of_subset_left fun p hp ↦ ?_
  rw [PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe]
  refine le_trans ?_ (Module.annihilator_le_of_mem_support hp)
  intro r hr
  rw [RingHom.mem_ker] at hr
  rw [Module.mem_annihilator]
  intro x
  rw [← algebraMap_smul A r x, hr, zero_smul]

end SurjectiveAlgebraMap

/-! ### Sharpness counterexample for arbitrary tensor products over `ℤ` -/

section Counterexample

namespace Module

/-- Over `ℤ`, the tensor product `(ℤ ⧸ Ideal.span {2}) ⊗[ℤ] ℚ` is a subsingleton because every
element of `ℤ ⧸ Ideal.span {2}` is `2`-torsion while `ℚ` is `2`-divisible. -/
theorem subsingleton_quotient_span_two_tensorProduct_rat :
    Subsingleton ((ℤ ⧸ Ideal.span {(2 : ℤ)}) ⊗[ℤ] ℚ) := by
  refine (subsingleton_iff_forall_eq 0).mpr fun z ↦ ?_
  induction z using TensorProduct.inductionOn with
  | tmul x q =>
    have hq : q = (2 : ℤ) • (q / 2) := by
      rw [zsmul_eq_mul, Int.cast_ofNat, mul_div_cancel₀ _ (two_ne_zero' ℚ)]
    obtain ⟨n, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hx : (2 : ℤ) • Ideal.Quotient.mk (Ideal.span {(2 : ℤ)}) n = 0 := by
      rw [zsmul_eq_mul, ← map_intCast (Ideal.Quotient.mk (Ideal.span {(2 : ℤ)})), Int.cast_ofNat,
        ← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      exact ⟨n, rfl⟩
    rw [hq, TensorProduct.tmul_smul, TensorProduct.smul_tmul', hx, TensorProduct.zero_tmul]
  | add u v ihu ihv => rw [ihu, ihv, add_zero]

/-- Over `ℤ`, the support of `(ℤ ⧸ Ideal.span {2}) ⊗[ℤ] ℚ` is empty. -/
theorem support_quotient_span_two_tensorProduct_rat :
    Module.support ℤ ((ℤ ⧸ Ideal.span {(2 : ℤ)}) ⊗[ℤ] ℚ) = ∅ := by
  have := subsingleton_quotient_span_two_tensorProduct_rat
  exact Module.support_eq_empty

/-- Over `ℤ`, the intersection of `Module.support ℤ (ℤ ⧸ Ideal.span {2})` and `Module.support ℤ ℚ`
is nonempty, witnessed by the prime ideal `Ideal.span {(2 : ℤ)}`. -/
theorem nonempty_support_quotient_span_two_inter_support_rat :
    (Module.support ℤ (ℤ ⧸ Ideal.span {(2 : ℤ)}) ∩ Module.support ℤ ℚ).Nonempty := by
  have hprime : (Ideal.span {(2 : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by decide)).mpr Int.prime_two
  refine ⟨⟨Ideal.span {(2 : ℤ)}, hprime⟩, ?_, ?_⟩
  · rw [Module.support_of_algebra, PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe,
      Ideal.Quotient.algebraMap_eq, Ideal.mk_ker]
  · rw [Module.support_of_isTorsionFree]
    exact Set.mem_univ _

/-- Over `ℤ`, `Module.support ℤ ((ℤ ⧸ Ideal.span {2}) ⊗[ℤ] ℚ)` is strictly smaller than
`Module.support ℤ (ℤ ⧸ Ideal.span {2}) ∩ Module.support ℤ ℚ`. -/
theorem support_quotient_span_two_tensorProduct_rat_ne_inter :
    Module.support ℤ ((ℤ ⧸ Ideal.span {(2 : ℤ)}) ⊗[ℤ] ℚ) ≠
      Module.support ℤ (ℤ ⧸ Ideal.span {(2 : ℤ)}) ∩ Module.support ℤ ℚ := by
  rw [support_quotient_span_two_tensorProduct_rat]
  exact nonempty_support_quotient_span_two_inter_support_rat.ne_empty.symm

/-- Over `ℤ`, `ℤ ⧸ Ideal.span {2}` is finitely presented and `ℚ` is flat, yet the support of their
tensor product does not equal the intersection of their supports, showing that the
finite-presentation and flatness hypotheses in
`Module.support_tensorProduct_of_finitePresentation_of_flat` cannot be placed on separate
factors. -/
theorem finitePresentation_and_flat_support_quotient_span_two_tensorProduct_rat :
    Module.FinitePresentation ℤ (ℤ ⧸ Ideal.span {(2 : ℤ)}) ∧
      Module.Flat ℤ ℚ ∧
      Module.support ℤ ((ℤ ⧸ Ideal.span {(2 : ℤ)}) ⊗[ℤ] ℚ) ≠
        Module.support ℤ (ℤ ⧸ Ideal.span {(2 : ℤ)}) ∩ Module.support ℤ ℚ :=
  ⟨Module.finitePresentation_of_finite ℤ (ℤ ⧸ Ideal.span {(2 : ℤ)}),
    IsLocalization.flat ℚ (nonZeroDivisors ℤ),
    support_quotient_span_two_tensorProduct_rat_ne_inter⟩

/-- Over `ℤ`, the support of the torsion-free module `ℚ` is the entire prime spectrum
`Set.univ`. -/
theorem support_rat_int : Module.support ℤ ℚ = Set.univ :=
  Module.support_of_isTorsionFree

/-- Viewing `(ℤ ⧸ Ideal.span {2}) ⊗[ℤ] ℚ` as a base-changed module over `ℤ ⧸ Ideal.span {2}`, its
`(ℤ ⧸ Ideal.span {2})`-support is empty. -/
theorem support_baseChange_quotient_span_two_rat :
    Module.support (ℤ ⧸ Ideal.span {(2 : ℤ)}) ((ℤ ⧸ Ideal.span {(2 : ℤ)}) ⊗[ℤ] ℚ) = ∅ := by
  have := subsingleton_quotient_span_two_tensorProduct_rat
  exact Module.support_eq_empty

/-- The preimage of `Module.support ℤ ℚ` under
`PrimeSpectrum.comap (algebraMap ℤ (ℤ ⧸ Ideal.span {2}))` is nonempty because
`Module.support ℤ ℚ = Set.univ` and `ℤ ⧸ Ideal.span {2}` is nontrivial. -/
theorem nonempty_preimage_comap_quotient_span_two_support_rat :
    (PrimeSpectrum.comap (algebraMap ℤ (ℤ ⧸ Ideal.span {(2 : ℤ)})) ⁻¹'
      Module.support ℤ ℚ).Nonempty := by
  have hprime : (Ideal.span {(2 : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by decide)).mpr Int.prime_two
  have : Nontrivial (ℤ ⧸ Ideal.span {(2 : ℤ)}) :=
    Ideal.Quotient.nontrivial_iff.mpr hprime.ne_top
  rw [support_rat_int, Set.preimage_univ]
  exact Set.univ_nonempty

/-- Along the surjective algebra map `ℤ → ℤ ⧸ Ideal.span {2}`, the base-change support of the flat
torsion-free module `ℚ` is strictly smaller than the `PrimeSpectrum.comap` preimage of
`Module.support ℤ ℚ`, showing that `[Module.Finite R M]` cannot be dropped in
`Module.support_baseChange`. -/
theorem support_baseChange_quotient_span_two_rat_ne_preimage_comap :
    Module.support (ℤ ⧸ Ideal.span {(2 : ℤ)}) ((ℤ ⧸ Ideal.span {(2 : ℤ)}) ⊗[ℤ] ℚ) ≠
      PrimeSpectrum.comap (algebraMap ℤ (ℤ ⧸ Ideal.span {(2 : ℤ)})) ⁻¹'
        Module.support ℤ ℚ := by
  rw [support_baseChange_quotient_span_two_rat]
  exact nonempty_preimage_comap_quotient_span_two_support_rat.ne_empty.symm

end Module

end Counterexample
