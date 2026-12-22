module

public import PaperLib.RingTheory.Depth.LocalCohomology
public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.Algebra.Module.LocalizedModule.Away
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import TauCeti.Algebra.Homology.ModuleCat.Basic

import PaperLib.RingTheory.LocalCohomology.RightDerived
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Algebra.Module.LocalizedModule.Exact

/-!
# Ordered Algebraic Čech Complexes

Constructs the ordered algebraic Čech cochain complex $\check{C}^\bullet(f; M)$ and Čech
cohomology functors $\check{H}^p(f; M)$ for a linearly ordered family $f : J \to R$ over a
commutative ring $R$, develops divisibility localization transitions and iterated away localization
$M_{ab} \simeq_R (M_b)_a$, and proves functoriality, exactness on short exact sequences, vanishing
above $|J|$, unconditional degree-zero identification with $\Gamma_{(f)}(M)$, and cochain
contractibility under an invertible generator.

## Main declarations

- `LocalizedModule.awayMapOfDvd`, `IsLocalizedModule.Away.mul`,
  `LocalizedModule.mulAwayLinearEquiv`: localization transition maps along divisibility and
  iterated away localization $M_{ab} \simeq_R (M_b)_a$.
- `localCohomology.cechProd`, `localCohomology.cechSubmonoid`, `localCohomology.cechTransition`,
  `localCohomology.CechCochain`, `localCohomology.cechDiff`,
  `localCohomology.cechDiff_comp_cechDiff`, `localCohomology.cechComplex`,
  `localCohomology.cechCohomology`: the ordered algebraic Čech cochain complex and Čech cohomology
  functors.
- `localCohomology.cechComplex_map_shortExact`, `localCohomology.cechδ`,
  `localCohomology.cechδ_def`, `localCohomology.cechCohomology_exact_map_f_map_g`,
  `localCohomology.cechCohomology_exact_map_g_δ`, `localCohomology.cechCohomology_exact_δ_map_f`,
  `localCohomology.cechCohomology_mono_map_f_zero`,
  `localCohomology.isZero_cechComplex_X_of_card_lt`,
  `localCohomology.isZero_cechCohomology_of_card_lt`, `localCohomology.cechCochainZeroEquiv`,
  `localCohomology.cechZeroLinearEquiv`, `localCohomology.cechZeroIsoPowerTorsion`,
  `localCohomology.cechContractingHomotopy`,
  `localCohomology.isZero_cechCohomology_of_bijective_smul`: long exact Čech sequence, degree
  bound, degree-zero torsion isomorphism, and contractibility under an invertible scalar.

## References

* Majid Eghbali, *A note on the Annihilator of local cohomology modules in characteristic zero*,
  arXiv:1501.00718 (2015) (source licensed under CC BY 3.0).
-/

public section

universe u

open CategoryTheory Limits Opposite

/-! ### 1. Divisibility transition maps and iterated away localization -/

namespace LocalizedModule

section AwayDvd

variable {R : Type*} [CommRing R]

private lemma isUnit_end_of_mul_isUnit {N : Type*} [AddCommGroup N] [Module R N] {a c : R}
    (hu : IsUnit (algebraMap R (Module.End R N) (a * c))) :
    IsUnit (algebraMap R (Module.End R N) a) := by
  obtain ⟨u, hu⟩ := hu
  let invA : Module.End R N := algebraMap R (Module.End R N) c * ↑u⁻¹
  have hcomm : ∀ f : Module.End R N, ∀ r : R,
      f * algebraMap R (Module.End R N) r = algebraMap R (Module.End R N) r * f := fun f r ↦ by
    ext x; exact f.map_smul r x
  refine ⟨⟨algebraMap R (Module.End R N) a, invA, ?_, ?_⟩, rfl⟩
  · change (algebraMap R (Module.End R N) a * algebraMap R (Module.End R N) c) * ↑u⁻¹ = 1
    rw [← map_mul, ← hu, Units.mul_inv]
  · change algebraMap R (Module.End R N) c * (↑u⁻¹ * algebraMap R (Module.End R N) a) = 1
    rw [hcomm (↑u⁻¹) a, ← mul_assoc, hcomm (algebraMap R _ c) a, ← map_mul, ← hu, Units.mul_inv]

/-- If `a ∣ b`, every power of `a` acts as an `R`-linear unit on any module where `b` acts as a
unit; in particular on `LocalizedModule (Submonoid.powers b) M`. -/
theorem isUnit_algebraMap_end_of_dvd {a b : R} (hab : a ∣ b) (M : Type*) [AddCommGroup M]
    [Module R M] (x : Submonoid.powers a) :
    IsUnit (algebraMap R (Module.End R (LocalizedModule (Submonoid.powers b) M)) x) := by
  obtain ⟨c, rfl⟩ := hab
  obtain ⟨n, hn⟩ := x.property
  change IsUnit (algebraMap R _ (x : R))
  rw [← hn, map_pow]
  exact (isUnit_end_of_mul_isUnit (IsLocalizedModule.map_units
    (LocalizedModule.mkLinearMap (Submonoid.powers (a * c)) M)
    ⟨a * c, Submonoid.mem_powers (a * c)⟩)).pow n

/-- Canonical `R`-linear localization map `M_a →ₗ[R] M_b` induced by divisibility `a ∣ b`. -/
noncomputable def awayMapOfDvd {a b : R} (hab : a ∣ b) (M : Type*) [AddCommGroup M] [Module R M] :
    LocalizedModule (Submonoid.powers a) M →ₗ[R] LocalizedModule (Submonoid.powers b) M :=
  LocalizedModule.lift (Submonoid.powers a) (LocalizedModule.mkLinearMap (Submonoid.powers b) M)
    (isUnit_algebraMap_end_of_dvd hab M)

/-- Equational unfolding of `LocalizedModule.awayMapOfDvd`. -/
theorem awayMapOfDvd_def {a b : R} (hab : a ∣ b) (M : Type*) [AddCommGroup M] [Module R M] :
    awayMapOfDvd hab M = LocalizedModule.lift (Submonoid.powers a)
      (LocalizedModule.mkLinearMap (Submonoid.powers b) M)
      (isUnit_algebraMap_end_of_dvd hab M) := by rfl

/-- `awayMapOfDvd` commutes with the canonical localization maps `mkLinearMap`. -/
@[simp]
theorem awayMapOfDvd_comp_mkLinearMap {a b : R} (hab : a ∣ b) (M : Type*) [AddCommGroup M]
    [Module R M] :
    (awayMapOfDvd hab M).comp (LocalizedModule.mkLinearMap (Submonoid.powers a) M) =
      LocalizedModule.mkLinearMap (Submonoid.powers b) M :=
  LocalizedModule.lift_comp _ _ _

/-- Pointwise evaluation of `awayMapOfDvd` on `mkLinearMap`. -/
@[grind =]
theorem awayMapOfDvd_mkLinearMap {a b : R} (hab : a ∣ b) (M : Type*) [AddCommGroup M] [Module R M]
    (m : M) :
    awayMapOfDvd hab M (LocalizedModule.mkLinearMap (Submonoid.powers a) M m) =
      LocalizedModule.mkLinearMap (Submonoid.powers b) M m :=
  LinearMap.congr_fun (awayMapOfDvd_comp_mkLinearMap hab M) m

/-- Pointwise evaluation of `awayMapOfDvd` on `mk m 1`. -/
@[simp, grind =]
theorem awayMapOfDvd_mk_one {a b : R} (hab : a ∣ b) (M : Type*) [AddCommGroup M] [Module R M]
    (m : M) :
    awayMapOfDvd hab M (LocalizedModule.mk m 1) = LocalizedModule.mk m 1 :=
  awayMapOfDvd_mkLinearMap hab M m

/-- Explicit fraction formula for `awayMapOfDvd` when `b = a * c`. -/
theorem awayMapOfDvd_mk_pow {a b c : R} (hab : a ∣ b) (hbc : b = a * c) (M : Type*)
    [AddCommGroup M] [Module R M] (m : M) (n : ℕ) :
    awayMapOfDvd hab M
        (LocalizedModule.mk m ⟨a ^ n, (Submonoid.mem_powers_iff _ _).mpr ⟨n, rfl⟩⟩) =
      LocalizedModule.mk ((c ^ n) • m)
        ⟨b ^ n, (Submonoid.mem_powers_iff _ _).mpr ⟨n, rfl⟩⟩ := by
  rw [awayMapOfDvd_def, LocalizedModule.lift_mk, Module.End.algebraMap_isUnit_inv_apply_eq_iff,
    LocalizedModule.mkLinearMap_apply]
  change LocalizedModule.mk m 1 = (a ^ n) • LocalizedModule.mk ((c ^ n) • m) ⟨b ^ n, _⟩
  rw [LocalizedModule.smul'_mk, smul_smul, ← mul_pow, ← hbc, LocalizedModule.mk_eq]
  exact ⟨1, by simp [Submonoid.smul_def]⟩

/-- Reflexivity of `awayMapOfDvd`. -/
@[simp]
theorem awayMapOfDvd_refl {a : R} (ha : a ∣ a) (M : Type*) [AddCommGroup M] [Module R M] :
    awayMapOfDvd ha M = LinearMap.id :=
  LocalizedModule.lift_unique _ _ _ LinearMap.id (LinearMap.id_comp _)

/-- Transitivity (functoriality) of `awayMapOfDvd` along `a ∣ b` and `b ∣ c`. -/
@[simp]
theorem awayMapOfDvd_comp {a b c : R} (hab : a ∣ b) (hbc : b ∣ c) (hac : a ∣ c) (M : Type*)
    [AddCommGroup M] [Module R M] :
    (awayMapOfDvd hbc M).comp (awayMapOfDvd hab M) = awayMapOfDvd hac M :=
  (LocalizedModule.lift_unique _ _ _ ((awayMapOfDvd hbc M).comp (awayMapOfDvd hab M)) (by
    rw [LinearMap.comp_assoc, awayMapOfDvd_comp_mkLinearMap, awayMapOfDvd_comp_mkLinearMap])).symm

/-- Pointwise composition of `awayMapOfDvd`. -/
@[simp]
theorem awayMapOfDvd_awayMapOfDvd {a b c : R} (hab : a ∣ b) (hbc : b ∣ c) (M : Type*)
    [AddCommGroup M] [Module R M] (x : LocalizedModule (Submonoid.powers a) M) :
    awayMapOfDvd hbc M (awayMapOfDvd hab M x) = awayMapOfDvd (hab.trans hbc) M x :=
  LinearMap.congr_fun (awayMapOfDvd_comp hab hbc (hab.trans hbc) M) x

/-- Naturality of `awayMapOfDvd` with respect to `LocalizedModule.map`. -/
theorem map_comp_awayMapOfDvd {a b : R} (hab : a ∣ b) {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (φ : M →ₗ[R] N) :
    ((LocalizedModule.map (Submonoid.powers b) φ).restrictScalars R).comp (awayMapOfDvd hab M) =
      (awayMapOfDvd hab N).comp
        ((LocalizedModule.map (Submonoid.powers a) φ).restrictScalars R) := by
  refine IsLocalizedModule.ext (Submonoid.powers a)
    (LocalizedModule.mkLinearMap (Submonoid.powers a) M)
    (isUnit_algebraMap_end_of_dvd hab N) ?_
  ext m
  simp [LocalizedModule.mkLinearMap_apply]

/-- Pointwise naturality of `awayMapOfDvd` with respect to `LocalizedModule.map`. -/
@[simp]
theorem map_awayMapOfDvd {a b : R} (hab : a ∣ b) {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (φ : M →ₗ[R] N) (x : LocalizedModule (Submonoid.powers a) M) :
    LocalizedModule.map (Submonoid.powers b) φ (awayMapOfDvd hab M x) =
      awayMapOfDvd hab N (LocalizedModule.map (Submonoid.powers a) φ x) :=
  LinearMap.congr_fun (map_comp_awayMapOfDvd hab φ) x

end AwayDvd

end LocalizedModule

section IteratedAway

variable {R : Type*} [CommRing R]

/-- **Iterated away localization.** Localizing `M` away from `b` and then away from `a` exhibits
`(M_b)_a` as a localization of `M` away from `a * b`. -/
theorem IsLocalizedModule.Away.mul (a b : R) (M : Type*) [AddCommGroup M] [Module R M] :
    IsLocalizedModule.Away (a * b)
      ((LocalizedModule.mkLinearMap (Submonoid.powers a)
        (LocalizedModule (Submonoid.powers b) M)).comp
        (LocalizedModule.mkLinearMap (Submonoid.powers b) M)) := by
  let Mb := LocalizedModule (Submonoid.powers b) M
  let Mba := LocalizedModule (Submonoid.powers a) Mb
  let fb := LocalizedModule.mkLinearMap (Submonoid.powers b) M
  let fa := LocalizedModule.mkLinearMap (Submonoid.powers a) Mb
  refine IsLocalizedModule.Away.mk_of_addCommGroup ?_ ?_ ?_
  · rw [map_mul]
    refine IsUnit.mul (IsLocalizedModule.Away.isUnit_algebraMap fa a) ?_
    obtain ⟨ub, hub⟩ := IsLocalizedModule.Away.isUnit_algebraMap fb b
    let invB : Module.End R Mba := LocalizedModule.map (Submonoid.powers a) (↑ub⁻¹ : Mb →ₗ[R] Mb)
    refine ⟨⟨algebraMap R (Module.End R Mba) b, invB, ?_, ?_⟩, rfl⟩
    · ext x; induction x using LocalizedModule.induction_on with | h z s => ?_
      change algebraMap R (Module.End R Mba) b (invB (LocalizedModule.mk z s)) =
        LocalizedModule.mk z s
      change b • LocalizedModule.map (Submonoid.powers a) (↑ub⁻¹ : Mb →ₗ[R] Mb)
          (LocalizedModule.mk z s) = LocalizedModule.mk z s
      rw [LocalizedModule.map_mk, LocalizedModule.smul'_mk]
      have hz : b • (↑ub⁻¹ : Mb →ₗ[R] Mb) z = z :=
        LinearMap.congr_fun (hub ▸ ub.mul_inv) z
      rw [hz]
    · ext x; induction x using LocalizedModule.induction_on with | h z s => ?_
      change invB (algebraMap R (Module.End R Mba) b (LocalizedModule.mk z s)) =
        LocalizedModule.mk z s
      change LocalizedModule.map (Submonoid.powers a) (↑ub⁻¹ : Mb →ₗ[R] Mb)
          (b • LocalizedModule.mk z s) = LocalizedModule.mk z s
      rw [LocalizedModule.smul'_mk, LocalizedModule.map_mk]
      have hz : (↑ub⁻¹ : Mb →ₗ[R] Mb) (b • z) = z :=
        LinearMap.congr_fun (hub ▸ ub.inv_mul) z
      rw [hz]
  · intro x
    obtain ⟨k, z, hkz⟩ := IsLocalizedModule.Away.surj fa a x
    obtain ⟨l, m, hlm⟩ := IsLocalizedModule.Away.surj fb b z
    refine ⟨k + l, (a ^ l * b ^ k) • m, ?_⟩
    have h1 : (a * b) ^ (k + l) • x = (b ^ (k + l) * a ^ l) • (a ^ k • x) := by
      rw [smul_smul]; congr 1; ring
    have h2 : (b ^ (k + l) * a ^ l) • z = (a ^ l * b ^ k) • (b ^ l • z) := by
      rw [smul_smul]; congr 1; ring
    rw [h1, hkz, ← map_smul, h2, hlm, ← map_smul]; rfl
  · intro m hm
    have ha0 : fa (fb m) = 0 := hm
    rw [← map_zero fa] at ha0
    obtain ⟨k, hk⟩ := IsLocalizedModule.Away.exists_of_eq a ha0
    rw [smul_zero, ← map_smul] at hk
    have hb0 : fb (a ^ k • m) = fb 0 := by rwa [map_zero]
    obtain ⟨l, hl⟩ := IsLocalizedModule.Away.exists_of_eq b hb0
    rw [smul_zero, smul_smul] at hl
    refine ⟨k + l, ?_⟩
    have h1 : (a * b) ^ (k + l) • m = (a ^ l * b ^ k) • ((b ^ l * a ^ k) • m) := by
      rw [smul_smul]; congr 1; ring
    rw [h1, hl, smul_zero]

namespace LocalizedModule

/-- Canonical `R`-linear equivalence `M_{ab} ≃ₗ[R] (M_b)_a` identifying localization away from a
product `a * b` with iterated away localization. -/
noncomputable def mulAwayLinearEquiv (a b : R) (M : Type*) [AddCommGroup M] [Module R M] :
    LocalizedModule (Submonoid.powers (a * b)) M ≃ₗ[R]
      LocalizedModule (Submonoid.powers a) (LocalizedModule (Submonoid.powers b) M) :=
  have : IsLocalizedModule (Submonoid.powers (a * b))
      ((LocalizedModule.mkLinearMap (Submonoid.powers a)
        (LocalizedModule (Submonoid.powers b) M)).comp
        (LocalizedModule.mkLinearMap (Submonoid.powers b) M)) :=
    IsLocalizedModule.Away.mul a b M
  IsLocalizedModule.iso (Submonoid.powers (a * b))
    ((LocalizedModule.mkLinearMap (Submonoid.powers a)
      (LocalizedModule (Submonoid.powers b) M)).comp
      (LocalizedModule.mkLinearMap (Submonoid.powers b) M))

/-- Equational unfolding of `LocalizedModule.mulAwayLinearEquiv`. -/
theorem mulAwayLinearEquiv_def (a b : R) (M : Type*) [AddCommGroup M] [Module R M] :
    mulAwayLinearEquiv a b M =
      have : IsLocalizedModule (Submonoid.powers (a * b))
          ((LocalizedModule.mkLinearMap (Submonoid.powers a)
            (LocalizedModule (Submonoid.powers b) M)).comp
            (LocalizedModule.mkLinearMap (Submonoid.powers b) M)) :=
        IsLocalizedModule.Away.mul a b M
      IsLocalizedModule.iso (Submonoid.powers (a * b))
        ((LocalizedModule.mkLinearMap (Submonoid.powers a)
          (LocalizedModule (Submonoid.powers b) M)).comp
          (LocalizedModule.mkLinearMap (Submonoid.powers b) M)) := by rfl

/-- `mulAwayLinearEquiv` sends `mkLinearMap (powers (a * b)) M m` to `mk (mk m 1) 1`. -/
@[grind =]
theorem mulAwayLinearEquiv_mkLinearMap (a b : R) (M : Type*) [AddCommGroup M] [Module R M]
    (m : M) :
    mulAwayLinearEquiv a b M (LocalizedModule.mkLinearMap (Submonoid.powers (a * b)) M m) =
      LocalizedModule.mk (LocalizedModule.mk m 1) 1 := by
  have : IsLocalizedModule (Submonoid.powers (a * b))
      ((LocalizedModule.mkLinearMap (Submonoid.powers a)
        (LocalizedModule (Submonoid.powers b) M)).comp
        (LocalizedModule.mkLinearMap (Submonoid.powers b) M)) :=
    IsLocalizedModule.Away.mul a b M
  exact IsLocalizedModule.iso_mk_one (Submonoid.powers (a * b))
    ((LocalizedModule.mkLinearMap (Submonoid.powers a)
      (LocalizedModule (Submonoid.powers b) M)).comp
      (LocalizedModule.mkLinearMap (Submonoid.powers b) M)) m

/-- `mulAwayLinearEquiv` sends `mk m 1` to `mk (mk m 1) 1`. -/
@[simp, grind =]
theorem mulAwayLinearEquiv_mk_one (a b : R) (M : Type*) [AddCommGroup M] [Module R M] (m : M) :
    mulAwayLinearEquiv a b M (LocalizedModule.mk m 1) =
      LocalizedModule.mk (LocalizedModule.mk m 1) 1 :=
  mulAwayLinearEquiv_mkLinearMap a b M m

/-- `(mulAwayLinearEquiv a b M).symm` on `mk (mk m ⟨b ^ l, _⟩) ⟨a ^ k, _⟩`. -/
theorem mulAwayLinearEquiv_symm_mk_pow (a b : R) (M : Type*) [AddCommGroup M] [Module R M]
    (m : M) (k l : ℕ) :
    (mulAwayLinearEquiv a b M).symm
      (LocalizedModule.mk
        (LocalizedModule.mk m ⟨b ^ l, (Submonoid.mem_powers_iff _ _).mpr ⟨l, rfl⟩⟩)
        ⟨a ^ k, (Submonoid.mem_powers_iff _ _).mpr ⟨k, rfl⟩⟩) =
      LocalizedModule.mk ((a ^ l * b ^ k) • m)
        ⟨(a * b) ^ (k + l), (Submonoid.mem_powers_iff _ _).mpr ⟨k + l, rfl⟩⟩ := by
  apply (mulAwayLinearEquiv a b M).injective
  rw [LinearEquiv.apply_symm_apply]
  have hcheck : ((a * b) ^ (k + l)) • mulAwayLinearEquiv a b M
      (LocalizedModule.mk ((a ^ l * b ^ k) • m)
        ⟨(a * b) ^ (k + l), (Submonoid.mem_powers_iff _ _).mpr ⟨k + l, rfl⟩⟩) =
      ((a * b) ^ (k + l)) •
        LocalizedModule.mk
          (LocalizedModule.mk m ⟨b ^ l, (Submonoid.mem_powers_iff _ _).mpr ⟨l, rfl⟩⟩)
          ⟨a ^ k, (Submonoid.mem_powers_iff _ _).mpr ⟨k, rfl⟩⟩ := by
    rw [← map_smul]
    have h1 : ((a * b) ^ (k + l)) •
        LocalizedModule.mk ((a ^ l * b ^ k) • m)
          ⟨(a * b) ^ (k + l), (Submonoid.mem_powers_iff _ _).mpr ⟨k + l, rfl⟩⟩ =
        LocalizedModule.mkLinearMap (Submonoid.powers (a * b)) M ((a ^ l * b ^ k) • m) := by
      rw [LocalizedModule.smul'_mk, LocalizedModule.mkLinearMap_apply, LocalizedModule.mk_eq]
      exact ⟨1, by simp [Submonoid.smul_def]⟩
    rw [h1, mulAwayLinearEquiv_mkLinearMap]
    have h2 : ((a * b) ^ (k + l)) •
        LocalizedModule.mk
          (LocalizedModule.mk m ⟨b ^ l, (Submonoid.mem_powers_iff _ _).mpr ⟨l, rfl⟩⟩)
          ⟨a ^ k, (Submonoid.mem_powers_iff _ _).mpr ⟨k, rfl⟩⟩ =
        (b ^ (k + l) * a ^ l) • ((a ^ k) •
          LocalizedModule.mk
            (LocalizedModule.mk m ⟨b ^ l, (Submonoid.mem_powers_iff _ _).mpr ⟨l, rfl⟩⟩)
            ⟨a ^ k, (Submonoid.mem_powers_iff _ _).mpr ⟨k, rfl⟩⟩) := by
      rw [smul_smul]; congr 1; ring
    rw [h2, LocalizedModule.smul'_mk]
    have h3 : LocalizedModule.mk
          (a ^ k • LocalizedModule.mk m
            ⟨b ^ l, (Submonoid.mem_powers_iff _ _).mpr ⟨l, rfl⟩⟩)
          ⟨a ^ k, (Submonoid.mem_powers_iff _ _).mpr ⟨k, rfl⟩⟩ =
        LocalizedModule.mk
          (LocalizedModule.mk m ⟨b ^ l, (Submonoid.mem_powers_iff _ _).mpr ⟨l, rfl⟩⟩) 1 := by
      rw [LocalizedModule.mk_eq]; exact ⟨1, by simp [Submonoid.smul_def]⟩
    have hpow : b ^ (k + l) * a ^ l = (a ^ l * b ^ k) * b ^ l := by ring
    rw [h3, LocalizedModule.smul'_mk, hpow, LocalizedModule.smul'_mk]
    congr 1
    rw [LocalizedModule.mk_eq]
    exact ⟨1, by
      simp only [one_smul, Submonoid.smul_def, ← mul_smul]
      congr 1
      ring⟩
  have : IsLocalizedModule (Submonoid.powers (a * b))
      ((LocalizedModule.mkLinearMap (Submonoid.powers a)
        (LocalizedModule (Submonoid.powers b) M)).comp
        (LocalizedModule.mkLinearMap (Submonoid.powers b) M)) :=
    IsLocalizedModule.Away.mul a b M
  exact (IsLocalizedModule.smul_injective
    ((LocalizedModule.mkLinearMap (Submonoid.powers a)
      (LocalizedModule (Submonoid.powers b) M)).comp
      (LocalizedModule.mkLinearMap (Submonoid.powers b) M))
    ⟨(a * b) ^ (k + l), (Submonoid.mem_powers_iff _ _).mpr ⟨k + l, rfl⟩⟩ hcheck).symm

/-- Naturality of `mulAwayLinearEquiv` with respect to `LocalizedModule.map`. -/
theorem map_mulAwayLinearEquiv (a b : R) {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (φ : M →ₗ[R] N) :
    ((LocalizedModule.map (Submonoid.powers a)
        (LocalizedModule.map (Submonoid.powers b) φ)).restrictScalars R).comp
      (mulAwayLinearEquiv a b M).toLinearMap =
      (mulAwayLinearEquiv a b N).toLinearMap.comp
        ((LocalizedModule.map (Submonoid.powers (a * b)) φ).restrictScalars R) := by
  have : IsLocalizedModule (Submonoid.powers (a * b))
      ((LocalizedModule.mkLinearMap (Submonoid.powers a)
        (LocalizedModule (Submonoid.powers b) N)).comp
        (LocalizedModule.mkLinearMap (Submonoid.powers b) N)) :=
    IsLocalizedModule.Away.mul a b N
  apply IsLocalizedModule.linearMap_ext (Submonoid.powers (a * b))
    (LocalizedModule.mkLinearMap (Submonoid.powers (a * b)) M)
    ((LocalizedModule.mkLinearMap (Submonoid.powers a)
      (LocalizedModule (Submonoid.powers b) N)).comp
      (LocalizedModule.mkLinearMap (Submonoid.powers b) N))
  ext m
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.restrictScalars_apply]
  rw [mulAwayLinearEquiv_mkLinearMap, LocalizedModule.mkLinearMap_apply,
    LocalizedModule.map_mk, LocalizedModule.map_mk,
    ← LocalizedModule.mkLinearMap_apply (Submonoid.powers (a * b)) N (φ m),
    mulAwayLinearEquiv_mkLinearMap]
  simp [LinearMap.restrictScalars_apply, LocalizedModule.map_mk]

end LocalizedModule

end IteratedAway

/-! ### 2. Ordered algebraic Čech cochain complex and $d^{p+1} \circ d^p = 0$ -/

namespace localCohomology

section CechDefs

variable {R : Type*} [CommRing R] {J : Type*} (f : J → R)

/-- Product `∏ j ∈ S, f j` of generators indexed by a finite subset `S : Finset J`. -/
def cechProd (S : Finset J) : R :=
  ∏ j ∈ S, f j

/-- Equational unfolding of `localCohomology.cechProd`. -/
theorem cechProd_def (S : Finset J) : cechProd f S = ∏ j ∈ S, f j := by rfl

/-- `cechProd f ∅ = 1`. -/
@[simp, grind =]
theorem cechProd_empty : cechProd f ∅ = 1 := Finset.prod_empty

/-- `cechProd f {j} = f j`. -/
@[simp, grind =]
theorem cechProd_singleton (j : J) : cechProd f {j} = f j := Finset.prod_singleton f j

/-- Multiplicative splitting of `cechProd` under `Finset.insert`. -/
theorem cechProd_insert [DecidableEq J] {j : J} {S : Finset J} (hj : j ∉ S) :
    cechProd f (insert j S) = f j * cechProd f S :=
  Finset.prod_insert hj

/-- Subset inclusion `T ⊆ S` implies divisibility `cechProd f T ∣ cechProd f S`. -/
theorem cechProd_dvd_of_subset {T S : Finset J} (hTS : T ⊆ S) :
    cechProd f T ∣ cechProd f S :=
  Finset.prod_dvd_prod_of_subset T S f hTS

/-- Multiplicative submonoid `Submonoid.powers (cechProd f S)` attached to `S : Finset J`. -/
@[expose]
def cechSubmonoid (S : Finset J) : Submonoid R :=
  Submonoid.powers (cechProd f S)

/-- Equational unfolding of `localCohomology.cechSubmonoid`. -/
theorem cechSubmonoid_def (S : Finset J) :
    cechSubmonoid f S = Submonoid.powers (cechProd f S) := rfl

/-- Canonical `R`-linear localization map `M_{f_T} →ₗ[R] M_{f_S}` for `T ⊆ S`. -/
noncomputable def cechTransition {T S : Finset J} (hTS : T ⊆ S) (M : Type*) [AddCommGroup M]
    [Module R M] :
    LocalizedModule (cechSubmonoid f T) M →ₗ[R] LocalizedModule (cechSubmonoid f S) M :=
  LocalizedModule.awayMapOfDvd (cechProd_dvd_of_subset f hTS) M

/-- Equational unfolding of `localCohomology.cechTransition`. -/
theorem cechTransition_def {T S : Finset J} (hTS : T ⊆ S) (M : Type*) [AddCommGroup M]
    [Module R M] :
    cechTransition f hTS M =
      LocalizedModule.awayMapOfDvd (cechProd_dvd_of_subset f hTS) M := by rfl

/-- `cechTransition` commutes with `LocalizedModule.mkLinearMap`. -/
@[grind =]
theorem cechTransition_mkLinearMap {T S : Finset J} (hTS : T ⊆ S) (M : Type*) [AddCommGroup M]
    [Module R M] (m : M) :
    cechTransition f hTS M (LocalizedModule.mkLinearMap (cechSubmonoid f T) M m) =
      LocalizedModule.mkLinearMap (cechSubmonoid f S) M m :=
  LocalizedModule.awayMapOfDvd_mkLinearMap _ M m

/-- Pointwise evaluation of `cechTransition` on `mk m 1`. -/
@[simp, grind =]
theorem cechTransition_mk_one {T S : Finset J} (hTS : T ⊆ S) (M : Type*) [AddCommGroup M]
    [Module R M] (m : M) :
    cechTransition f hTS M (LocalizedModule.mk m 1) = LocalizedModule.mk m 1 :=
  cechTransition_mkLinearMap f hTS M m

/-- Identity law `ρ^T_T = id` for `cechTransition`. -/
@[simp]
theorem cechTransition_id {T : Finset J} (hTT : T ⊆ T) (M : Type*) [AddCommGroup M]
    [Module R M] :
    cechTransition f hTT M = LinearMap.id :=
  LocalizedModule.awayMapOfDvd_refl _ M

/-- Composition law `ρ^{T₂}_{T₃} ∘ ρ^{T₁}_{T₂} = ρ^{T₁}_{T₃}` for `cechTransition`. -/
@[simp]
theorem cechTransition_comp {T₁ T₂ T₃ : Finset J} (h₁₂ : T₁ ⊆ T₂) (h₂₃ : T₂ ⊆ T₃) (M : Type*)
    [AddCommGroup M] [Module R M] :
    (cechTransition f h₂₃ M).comp (cechTransition f h₁₂ M) =
      cechTransition f (h₁₂.trans h₂₃) M :=
  LocalizedModule.awayMapOfDvd_comp _ _ _ M

/-- Pointwise composition law for `cechTransition`. -/
@[simp]
theorem cechTransition_cechTransition {T₁ T₂ T₃ : Finset J} (h₁₂ : T₁ ⊆ T₂) (h₂₃ : T₂ ⊆ T₃)
    (M : Type*) [AddCommGroup M] [Module R M] (x : LocalizedModule (cechSubmonoid f T₁) M) :
    cechTransition f h₂₃ M (cechTransition f h₁₂ M x) =
      cechTransition f (h₁₂.trans h₂₃) M x :=
  LinearMap.congr_fun (cechTransition_comp f h₁₂ h₂₃ M) x

/-- Naturality of `cechTransition` with respect to `LocalizedModule.map`. -/
@[simp]
theorem map_cechTransition {T S : Finset J} (hTS : T ⊆ S) {M N : Type*} [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] (φ : M →ₗ[R] N)
    (x : LocalizedModule (cechSubmonoid f T) M) :
    LocalizedModule.map (cechSubmonoid f S) φ (cechTransition f hTS M x) =
      cechTransition f hTS N (LocalizedModule.map (cechSubmonoid f T) φ x) :=
  LocalizedModule.map_awayMapOfDvd _ φ x

/-- Congruence along equality of source subsets for `cechTransition`. -/
theorem cechTransition_congr_src {T₁ T₂ S : Finset J} (hT : T₁ = T₂) (h₁ : T₁ ⊆ S) (h₂ : T₂ ⊆ S)
    (M : Type*) [AddCommGroup M] [Module R M] {p : ℕ} (hp₁ : T₁.card = p) (hp₂ : T₂.card = p)
    (c : ∀ U : {U : Finset J // U.card = p}, LocalizedModule (cechSubmonoid f U.val) M) :
    cechTransition f h₁ M (c ⟨T₁, hp₁⟩) = cechTransition f h₂ M (c ⟨T₂, hp₂⟩) := by
  subst hT; rfl

end CechDefs

section CechSignExp

variable {J : Type*}

/-- Ordered Koszul sign exponent `|{k ∈ S | k < j}|` for deleting `j` from `S`. -/
def cechSignExp [LinearOrder J] (S : Finset J) (j : J) : ℕ :=
  (S.filter (· < j)).card

/-- Equational unfolding of `localCohomology.cechSignExp`. -/
theorem cechSignExp_def [LinearOrder J] (S : Finset J) (j : J) :
    cechSignExp S j = (S.filter (· < j)).card := by rfl

/-- Erasing an element `j ∈ S` from a `(p + 1)`-element finset `S` yields cardinality `p`. -/
theorem card_erase_eq [DecidableEq J] {S : Finset J} {p : ℕ} (hS : S.card = p + 1) {j : J}
    (hj : j ∈ S) :
    (S.erase j).card = p := by
  have := Finset.card_erase_add_one hj
  omega

/-- Deleting an element `j > k` from `U` preserves the Koszul sign exponent at `k`. -/
theorem cechSignExp_erase_of_lt [LinearOrder J] {U : Finset J} {j k : J} (hkj : k < j) :
    cechSignExp (U.erase j) k = cechSignExp U k := by
  rw [cechSignExp_def, cechSignExp_def]
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_erase]
  exact ⟨fun ⟨⟨_, hxU⟩, hxk⟩ ↦ ⟨hxU, hxk⟩,
    fun ⟨hxU, hxk⟩ ↦ ⟨⟨fun hxj ↦ (hxj ▸ hxk).not_gt hkj, hxU⟩, hxk⟩⟩

private lemma cechSignExp_erase_add_one_of_lt [LinearOrder J] {U : Finset J} {j k : J}
    (hkU : k ∈ U) (hkj : k < j) :
    cechSignExp (U.erase k) j + 1 = cechSignExp U j := by
  rw [cechSignExp_def, cechSignExp_def]
  have heq : (U.erase k).filter (· < j) = (U.filter (· < j)).erase k := by
    ext x; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
  rw [heq]
  exact Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨hkU, hkj⟩)

end CechSignExp

section CechComplex

variable {R : Type u} [CommRing R] {J : Type} [LinearOrder J] (f : J → R)

/-- Degree-`p` Čech cochain `R`-module `∏_{S ⊆ J, |S| = p} M_{f_S}`. -/
abbrev CechCochain (M : Type u) [AddCommGroup M] [Module R M] (p : ℕ) : Type u :=
  ∀ S : {S : Finset J // S.card = p}, LocalizedModule (cechSubmonoid f S.val) M

/-- Degree-`p` coboundary `d^p : CechCochain f M p →ₗ[R] CechCochain f M (p + 1)` of the ordered
algebraic Čech complex. -/
noncomputable def cechDiff (M : Type u) [AddCommGroup M] [Module R M] (p : ℕ) :
    CechCochain f M p →ₗ[R] CechCochain f M (p + 1) where
  toFun c S := ∑ j ∈ S.val.attach,
    ((-1 : R) ^ cechSignExp S.val j.val) •
      cechTransition f (Finset.erase_subset j.val S.val) M
        (c ⟨S.val.erase j.val, card_erase_eq S.property j.property⟩)
  map_add' c₁ c₂ := funext fun S ↦ by
    simp only [Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib]
  map_smul' r c := funext fun S ↦ by
    simp only [Pi.smul_apply, RingHom.id_apply, map_smul, Finset.smul_sum, smul_comm r]

/-- Pointwise evaluation formula for `localCohomology.cechDiff`. -/
@[simp, grind =]
theorem cechDiff_apply (M : Type u) [AddCommGroup M] [Module R M] (p : ℕ) (c : CechCochain f M p)
    (S : {S : Finset J // S.card = p + 1}) :
    cechDiff f M p c S = ∑ j ∈ S.val.attach,
      ((-1 : R) ^ cechSignExp S.val j.val) •
        cechTransition f (Finset.erase_subset j.val S.val) M
          (c ⟨S.val.erase j.val, card_erase_eq S.property j.property⟩) := by rfl

/-- **Cochain axiom $d^{p+1} \circ d^p = 0$** for the ordered algebraic Čech complex. -/
theorem cechDiff_comp_cechDiff (M : Type u) [AddCommGroup M] [Module R M] (p : ℕ) :
    (cechDiff f M (p + 1)).comp (cechDiff f M p) = 0 := by
  refine LinearMap.ext fun c ↦ funext fun U ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, Pi.zero_apply, cechDiff_apply]
  simp only [map_sum, map_smul, Finset.smul_sum, smul_smul, ← pow_add,
    cechTransition_cechTransition]
  let term : J × J → LocalizedModule (cechSubmonoid f U.val) M := fun x ↦
    if hj : x.1 ∈ U.val then
      if hk : x.2 ∈ U.val.erase x.1 then
        ((-1 : R) ^ (cechSignExp U.val x.1 + cechSignExp (U.val.erase x.1) x.2)) •
          cechTransition f ((Finset.erase_subset x.2 (U.val.erase x.1)).trans
            (Finset.erase_subset x.1 U.val)) M
            (c ⟨(U.val.erase x.1).erase x.2, card_erase_eq (card_erase_eq U.property hj) hk⟩)
      else 0
    else 0
  have hrew : (∑ j ∈ U.val.attach, ∑ k ∈ (U.val.erase j.val).attach,
      ((-1 : R) ^ (cechSignExp U.val j.val + cechSignExp (U.val.erase j.val) k.val)) •
        cechTransition f ((Finset.erase_subset k.val (U.val.erase j.val)).trans
          (Finset.erase_subset j.val U.val)) M
          (c ⟨(U.val.erase j.val).erase k.val, card_erase_eq
              (card_erase_eq U.property j.property) k.property⟩)) =
      ∑ x ∈ U.val ×ˢ U.val, term x := by
    rw [Finset.sum_product, ← Finset.sum_attach U.val]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hin : ∑ y ∈ U.val, term (j.val, y) = ∑ y ∈ U.val.erase j.val, term (j.val, y) := by
      refine (Finset.sum_subset (Finset.erase_subset j.val U.val) fun y _ hy ↦ ?_).symm
      dsimp only [term]; rw [dite_eq_left j.property, dite_eq_right hy]
    rw [hin, ← Finset.sum_attach (U.val.erase j.val)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [term]; rw [dite_eq_left j.property, dite_eq_left k.property]
  rw [hrew]
  have hpair : ∀ j k : J, k < j → term (j, k) + term (k, j) = 0 := fun j k hkj ↦ by
    by_cases hj : j ∈ U.val
    · by_cases hk : k ∈ U.val
      · have hkj_ne : k ≠ j := hkj.ne
        have hk_er : k ∈ U.val.erase j := Finset.mem_erase.mpr ⟨hkj_ne, hk⟩
        have hj_er : j ∈ U.val.erase k := Finset.mem_erase.mpr ⟨hkj_ne.symm, hj⟩
        dsimp only [term]
        rw [dite_eq_left hj, dite_eq_left hk_er, dite_eq_left hk, dite_eq_left hj_er]
        have hv : cechTransition f ((Finset.erase_subset k (U.val.erase j)).trans
              (Finset.erase_subset j U.val)) M
              (c ⟨(U.val.erase j).erase k, card_erase_eq (card_erase_eq U.property hj) hk_er⟩) =
            cechTransition f ((Finset.erase_subset j (U.val.erase k)).trans
              (Finset.erase_subset k U.val)) M
              (c ⟨(U.val.erase k).erase j, card_erase_eq (card_erase_eq U.property hk) hj_er⟩) :=
          cechTransition_congr_src f Finset.erase_right_comm _ _ M _ _ c
        rw [hv, ← add_smul, cechSignExp_erase_of_lt hkj,
          ← cechSignExp_erase_add_one_of_lt hk hkj]
        have hsign : (-1 : R) ^ (cechSignExp (U.val.erase k) j + 1 + cechSignExp U.val k) +
            (-1 : R) ^ (cechSignExp U.val k + cechSignExp (U.val.erase k) j) = 0 := by
          have hexp : cechSignExp (U.val.erase k) j + 1 + cechSignExp U.val k =
              (cechSignExp U.val k + cechSignExp (U.val.erase k) j) + 1 := by omega
          rw [hexp, pow_succ]; ring
        rw [hsign, zero_smul]
      · have hk_er : k ∉ U.val.erase j := fun h ↦ hk (Finset.erase_subset j U.val h)
        dsimp only [term]
        rw [dite_eq_left hj, dite_eq_right hk_er, dite_eq_right hk, add_zero]
    · have hj_er : j ∉ U.val.erase k := fun h ↦ hj (Finset.erase_subset k U.val h)
      dsimp only [term]
      by_cases hk : k ∈ U.val
      · rw [dite_eq_right hj, dite_eq_left hk, dite_eq_right hj_er, add_zero]
      · rw [dite_eq_right hj, dite_eq_right hk, add_zero]
  refine Finset.sum_involution (fun x _ ↦ x.swap) (fun x _ ↦ ?_) (fun x _ hne hswap ↦ ?_)
    (fun x hx ↦ ?_) (fun x _ ↦ Prod.swap_swap x)
  · rcases lt_trichotomy x.1 x.2 with hlt | heq | hgt
    · rw [add_comm (term x) (term x.swap)]; exact hpair x.2 x.1 hlt
    · have h0 : term x = 0 := by
        dsimp only [term]
        split_ifs with hj hk
        · exact absurd heq.symm (Finset.mem_erase.mp hk).1
        · rfl
        · rfl
      have hxs : x.swap = x := Prod.ext heq.symm heq
      rw [hxs, h0, add_zero]
    · exact hpair x.1 x.2 hgt
  · have h12 : x.2 = x.1 := congrArg Prod.fst hswap
    apply hne
    dsimp only [term]
    split_ifs with hj hk
    · exact absurd h12 (Finset.mem_erase.mp hk).1
    · rfl
    · rfl
  · exact Finset.mem_product.mpr (Finset.mem_product.mp hx).symm

/-- Induced `R`-linear map on degree-`p` Čech cochains from `φ : M →ₗ[R] N`. -/
noncomputable def cechCochainMap {M N : Type u} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (φ : M →ₗ[R] N) (p : ℕ) :
    CechCochain f M p →ₗ[R] CechCochain f N p where
  toFun c S := LocalizedModule.map (cechSubmonoid f S.val) φ (c S)
  map_add' _ _ := funext fun _ ↦ map_add _ _ _
  map_smul' r c := funext fun S ↦ LinearMap.map_smul_of_tower _ r (c S)

omit [LinearOrder J] in
/-- Pointwise evaluation formula for `localCohomology.cechCochainMap`. -/
@[simp, grind =]
theorem cechCochainMap_apply {M N : Type u} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (φ : M →ₗ[R] N) (p : ℕ) (c : CechCochain f M p)
    (S : {S : Finset J // S.card = p}) :
    cechCochainMap f φ p c S = LocalizedModule.map (cechSubmonoid f S.val) φ (c S) := by rfl

/-- Naturality of the Čech coboundary `cechDiff` with respect to `cechCochainMap`. -/
theorem cechDiff_comp_cechCochainMap {M N : Type u} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (φ : M →ₗ[R] N) (p : ℕ) :
    (cechCochainMap f φ (p + 1)).comp (cechDiff f M p) =
      (cechDiff f N p).comp (cechCochainMap f φ p) := by
  refine LinearMap.ext fun c ↦ funext fun S ↦ ?_
  simp only [LinearMap.comp_apply, cechCochainMap_apply, cechDiff_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [LinearMap.map_smul_of_tower, map_cechTransition]

/-- **Ordered algebraic Čech cochain complex functor**
`ModuleCat.{u} R ⥤ CochainComplex (ModuleCat.{u} R) ℕ` attached to `f : J → R`. -/
@[expose]
noncomputable def cechComplex : ModuleCat.{u} R ⥤ CochainComplex (ModuleCat.{u} R) ℕ where
  obj M := CochainComplex.of (fun p ↦ ModuleCat.of R (CechCochain f M p))
    (fun p ↦ ModuleCat.ofHom (cechDiff f M p))
    (fun p ↦ ModuleCat.hom_ext (cechDiff_comp_cechDiff f M p))
  map φ :=
    { f p := ModuleCat.ofHom (cechCochainMap f φ.hom p)
      comm' := by
        rintro p _ rfl
        apply ModuleCat.hom_ext
        simp only [CochainComplex.of_d, ModuleCat.hom_comp, ModuleCat.hom_ofHom]
        exact (cechDiff_comp_cechCochainMap f φ.hom p).symm }
  map_id M := by
    ext p : 1; apply ModuleCat.hom_ext
    refine LinearMap.ext fun c ↦ funext fun S ↦ ?_
    change LocalizedModule.map (cechSubmonoid f S.val) (ModuleCat.Hom.hom (𝟙 M)) (c S) = c S
    rw [ModuleCat.hom_id]
    induction c S using LocalizedModule.induction_on with | h m s => simp
  map_comp φ ψ := by
    ext p : 1; apply ModuleCat.hom_ext
    refine LinearMap.ext fun c ↦ funext fun S ↦ ?_
    change LocalizedModule.map (cechSubmonoid f S.val) (φ ≫ ψ).hom (c S) =
      LocalizedModule.map (cechSubmonoid f S.val) ψ.hom
        (LocalizedModule.map (cechSubmonoid f S.val) φ.hom (c S))
    rw [ModuleCat.hom_comp]
    induction c S using LocalizedModule.induction_on with | h m s => simp

/-- Degree-`p` object of `(cechComplex f).obj M`. -/
theorem cechComplex_obj_X (M : ModuleCat.{u} R) (p : ℕ) :
    ((cechComplex f).obj M).X p = ModuleCat.of R (CechCochain f M p) := rfl

/-- Canonical `R`-linear equivalence between degree-`p` objects of `(cechComplex f).obj M` and
`CechCochain f M p`. -/
@[expose]
def cechComplexXEquiv (M : ModuleCat.{u} R) (p : ℕ) :
    ((cechComplex f).obj M).X p ≃ₗ[R] CechCochain f M p where
  toFun := id
  invFun := id
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- Outgoing differential `p → p + 1` of `(cechComplex f).obj M`. -/
@[simp]
theorem cechComplex_obj_d (M : ModuleCat.{u} R) (p : ℕ) :
    ((cechComplex f).obj M).d p (p + 1) = ModuleCat.ofHom (cechDiff f M p) := by
  dsimp only [cechComplex]
  exact CochainComplex.of_d _ _ p

/-- Degree-`p` component of `(cechComplex f).map φ`. -/
@[simp]
theorem cechComplex_map_f {M N : ModuleCat.{u} R} (φ : M ⟶ N) (p : ℕ) :
    ((cechComplex f).map φ).f p = ModuleCat.ofHom (cechCochainMap f φ.hom p) := rfl

/-- `cechComplex f` is an additive functor. -/
instance instAdditiveCechComplex : (cechComplex f).Additive where
  map_add {M N} φ ψ := by
    ext p : 1; apply ModuleCat.hom_ext
    refine LinearMap.ext fun c ↦ funext fun S ↦ ?_
    change LocalizedModule.map (cechSubmonoid f S.val) (φ + ψ).hom (c S) =
      LocalizedModule.map (cechSubmonoid f S.val) φ.hom (c S) +
        LocalizedModule.map (cechSubmonoid f S.val) ψ.hom (c S)
    rw [ModuleCat.hom_add]
    induction c S using LocalizedModule.induction_on with | h m s =>
    simp only [LocalizedModule.map_mk, LinearMap.add_apply, LocalizedModule.mk_add_mk]
    exact LocalizedModule.mk_eq.mpr ⟨1, by simp [Submonoid.smul_def, smul_add, mul_smul]⟩

/-- `cechComplex f` is an `R`-linear functor. -/
instance instLinearCechComplex : (cechComplex f).Linear R where
  map_smul {M N} φ r := by
    ext p : 1; apply ModuleCat.hom_ext
    refine LinearMap.ext fun c ↦ funext fun S ↦ ?_
    change LocalizedModule.map (cechSubmonoid f S.val) (r • φ).hom (c S) =
      r • LocalizedModule.map (cechSubmonoid f S.val) φ.hom (c S)
    rw [ModuleCat.hom_smul]
    induction c S using LocalizedModule.induction_on with | h m s =>
    simp [LocalizedModule.smul'_mk]

/-- **Ordered algebraic Čech cohomology functor** $\check{H}^p(f; -)$ in degree `p : ℕ`. -/
@[expose]
noncomputable def cechCohomology (p : ℕ) : ModuleCat.{u} R ⥤ ModuleCat.{u} R :=
  cechComplex f ⋙ HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℕ) p

/-- Equational unfolding of `localCohomology.cechCohomology`. -/
theorem cechCohomology_def (p : ℕ) :
    cechCohomology f p =
      cechComplex f ⋙ HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℕ) p :=
  rfl

/-- `cechCohomology f p` is an additive endofunctor on `ModuleCat.{u} R`. -/
instance instAdditiveCechCohomology (p : ℕ) : (cechCohomology f p).Additive := by
  rw [cechCohomology_def]; infer_instance

/-- `cechCohomology f p` is an `R`-linear endofunctor on `ModuleCat.{u} R`. -/
instance instLinearCechCohomology (p : ℕ) : (cechCohomology f p).Linear R where
  map_smul {M N} φ r := by
    change HomologicalComplex.homologyMap ((cechComplex f).map (r • φ)) p =
      r • HomologicalComplex.homologyMap ((cechComplex f).map φ) p
    rw [Functor.map_smul]
    have hcyc : HomologicalComplex.cyclesMap (r • (cechComplex f).map φ) p =
        r • HomologicalComplex.cyclesMap ((cechComplex f).map φ) p := by
      rw [← cancel_mono (((cechComplex f).obj N).iCycles p), HomologicalComplex.cyclesMap_i,
        HomologicalComplex.smul_f_apply, Linear.comp_smul, Linear.smul_comp,
        HomologicalComplex.cyclesMap_i]
    rw [← cancel_epi (((cechComplex f).obj M).homologyπ p),
      HomologicalComplex.homologyπ_naturality, hcyc, Linear.comp_smul, Linear.smul_comp,
      HomologicalComplex.homologyπ_naturality]

end CechComplex

/-! ### 3. Exactness, degree bound, degree-zero torsion, and contractibility -/

section ExactZeroContractible

variable {R : Type u} [CommRing R] {J : Type} [LinearOrder J] (f : J → R)

omit [LinearOrder J] in
private lemma injective_cechCochainMap {M N : Type u} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {φ : M →ₗ[R] N} (hφ : Function.Injective φ) (p : ℕ) :
    Function.Injective (cechCochainMap f φ p) := by
  intro c₁ c₂ hcc
  funext T
  have h0 : Function.Exact (0 : PUnit.{1} →ₗ[R] M) φ := fun x ↦
    ⟨fun hx ↦ ⟨0, by rw [map_zero]; exact (hφ (hx.trans (map_zero _).symm)).symm⟩,
     fun ⟨_, hy⟩ ↦ by rw [← hy, LinearMap.zero_apply, map_zero]⟩
  have hinjT : Function.Injective (LocalizedModule.map (cechSubmonoid f T.val) φ) := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨y, rfl⟩ :=
      (LocalizedModule.map_exact (cechSubmonoid f T.val) (0 : PUnit.{1} →ₗ[R] M) φ h0 z).mp hz
    simp
  exact hinjT (congr_fun hcc T)

/-- `cechComplex f` maps every short exact sequence in `ModuleCat.{u} R` to a short exact sequence
of cochain complexes. -/
theorem cechComplex_map_shortExact {S : ShortComplex (ModuleCat.{u} R)} (hS : S.ShortExact) :
    (S.map (cechComplex f)).ShortExact := by
  have hinj : Function.Injective S.f.hom := hS.moduleCat_injective_f
  have hsurj : Function.Surjective S.g.hom := (ModuleCat.epi_iff_surjective S.g).mp hS.epi_g
  have hex : Function.Exact S.f.hom S.g.hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mp hS.exact
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun p ↦ ?_
  refine ModuleCat.shortComplex_shortExact _ (fun c₂ ↦ ?_)
    (injective_cechCochainMap f hinj p) (fun c₃ ↦ ?_)
  · refine ⟨fun hc₂ ↦ ?_, ?_⟩
    · have hpt : ∀ T : {T : Finset J // T.card = p},
          ∃ x₁, LocalizedModule.map (cechSubmonoid f T.val) S.f.hom x₁ = c₂ T := fun T ↦
        (LocalizedModule.map_exact (cechSubmonoid f T.val) S.f.hom S.g.hom hex (c₂ T)).mp
          (congr_fun hc₂ T)
      choose c₁ hc₁ using hpt
      exact ⟨c₁, funext hc₁⟩
    · rintro ⟨c₁, rfl⟩
      funext T
      exact (LocalizedModule.map_exact (cechSubmonoid f T.val) S.f.hom S.g.hom hex _).mpr
        ⟨c₁ T, rfl⟩
  · choose c₂ hc₂ using fun T : {T : Finset J // T.card = p} ↦
      LocalizedModule.map_surjective (cechSubmonoid f T.val) S.g.hom hsurj (c₃ T)
    exact ⟨c₂, funext hc₂⟩

/-- **Connecting homomorphism** $\delta^p_{\check{C}} : \check{H}^p(f; X_3) \to
\check{H}^{p+1}(f; X_1)$ attached to a short exact sequence in `ModuleCat.{u} R`. -/
noncomputable def cechδ {S : ShortComplex (ModuleCat.{u} R)} (hS : S.ShortExact) (p : ℕ) :
    (cechCohomology f p).obj S.X₃ ⟶ (cechCohomology f (p + 1)).obj S.X₁ :=
  (cechComplex_map_shortExact f hS).δ p (p + 1) rfl

/-- Equational unfolding of `localCohomology.cechδ`. -/
theorem cechδ_def {S : ShortComplex (ModuleCat.{u} R)} (hS : S.ShortExact) (p : ℕ) :
    cechδ f hS p = (cechComplex_map_shortExact f hS).δ p (p + 1) rfl := by rfl

/-- Composition of `cechCohomology f p` map on `S.g` with `cechδ` vanishes. -/
@[reassoc (attr := simp)]
theorem cechCohomology_map_g_comp_δ {S : ShortComplex (ModuleCat.{u} R)} (hS : S.ShortExact)
    (p : ℕ) :
    (cechCohomology f p).map S.g ≫ cechδ f hS p = 0 :=
  (cechComplex_map_shortExact f hS).comp_δ p (p + 1) rfl

/-- Composition of `cechδ` with `cechCohomology f (p + 1)` map on `S.f` vanishes. -/
@[reassoc (attr := simp)]
theorem cechCohomology_δ_comp_map_f {S : ShortComplex (ModuleCat.{u} R)} (hS : S.ShortExact)
    (p : ℕ) :
    cechδ f hS p ≫ (cechCohomology f (p + 1)).map S.f = 0 :=
  (cechComplex_map_shortExact f hS).δ_comp p (p + 1) rfl

/-- Exactness of $\check{H}^p(f; X_1) \to \check{H}^p(f; X_2) \to \check{H}^p(f; X_3)$. -/
theorem cechCohomology_exact_map_f_map_g {S : ShortComplex (ModuleCat.{u} R)} (hS : S.ShortExact)
    (p : ℕ) :
    (ShortComplex.mk ((cechCohomology f p).map S.f) ((cechCohomology f p).map S.g)
      (by rw [← Functor.map_comp, S.zero, Functor.map_zero])).Exact :=
  (cechComplex_map_shortExact f hS).homology_exact₂ p

/-- Exactness of $\check{H}^p(f; X_2) \to \check{H}^p(f; X_3) \xrightarrow{\delta^p}
\check{H}^{p+1}(f; X_1)$. -/
theorem cechCohomology_exact_map_g_δ {S : ShortComplex (ModuleCat.{u} R)} (hS : S.ShortExact)
    (p : ℕ) :
    (ShortComplex.mk ((cechCohomology f p).map S.g) (cechδ f hS p)
      (cechCohomology_map_g_comp_δ f hS p)).Exact :=
  (cechComplex_map_shortExact f hS).homology_exact₃ p (p + 1) rfl

/-- Exactness of $\check{H}^p(f; X_3) \xrightarrow{\delta^p} \check{H}^{p+1}(f; X_1) \to
\check{H}^{p+1}(f; X_2)$. -/
theorem cechCohomology_exact_δ_map_f {S : ShortComplex (ModuleCat.{u} R)} (hS : S.ShortExact)
    (p : ℕ) :
    (ShortComplex.mk (cechδ f hS p) ((cechCohomology f (p + 1)).map S.f)
      (cechCohomology_δ_comp_map_f f hS p)).Exact :=
  (cechComplex_map_shortExact f hS).homology_exact₁ p (p + 1) rfl

/-- Left-exactness at degree `0`: `(cechCohomology f 0).map S.f` is a monomorphism. -/
theorem cechCohomology_mono_map_f_zero {S : ShortComplex (ModuleCat.{u} R)} (hS : S.ShortExact) :
    Mono ((cechCohomology f 0).map S.f) := by
  let SC := S.map (cechComplex f)
  change Mono (HomologicalComplex.homologyMap SC.f 0)
  have : Mono (SC.f.f 0) :=
    (ModuleCat.mono_iff_injective (SC.f.f 0)).mpr
      (injective_cechCochainMap f hS.moduleCat_injective_f 0)
  have : Mono (HomologicalComplex.cyclesMap SC.f 0) := inferInstance
  have hfact : HomologicalComplex.homologyMap SC.f 0 =
      (CochainComplex.isoHomologyπ₀ SC.X₁).inv ≫
        HomologicalComplex.cyclesMap SC.f 0 ≫
          (CochainComplex.isoHomologyπ₀ SC.X₂).hom := by
    rw [← cancel_mono (CochainComplex.isoHomologyπ₀ SC.X₂).inv]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    exact CochainComplex.isoHomologyπ₀_inv_naturality SC.f
  rw [hfact]
  exact mono_comp _ _

/-- Naturality of `cechδ` with respect to morphisms of short exact sequences. -/
@[reassoc]
theorem cechδ_naturality {S₁ S₂ : ShortComplex (ModuleCat.{u} R)} (φ : S₁ ⟶ S₂)
    (hS₁ : S₁.ShortExact) (hS₂ : S₂.ShortExact) (p : ℕ) :
    cechδ f hS₁ p ≫ (cechCohomology f (p + 1)).map φ.τ₁ =
      (cechCohomology f p).map φ.τ₃ ≫ cechδ f hS₂ p :=
  HomologicalComplex.HomologySequence.δ_naturality ((cechComplex f).mapShortComplex.map φ)
    (cechComplex_map_shortExact f hS₁) (cechComplex_map_shortExact f hS₂) p (p + 1) rfl

/-- **Vanishing of Čech cochains above `Fintype.card J`.** -/
theorem isZero_cechComplex_X_of_card_lt [Fintype J] {p : ℕ} (hp : Fintype.card J < p)
    (M : ModuleCat.{u} R) :
    IsZero (((cechComplex f).obj M).X p) := by
  rw [ModuleCat.isZero_iff_subsingleton]
  refine ⟨fun c₁ c₂ ↦ funext fun S ↦ ?_⟩
  exact absurd (S.property ▸ S.val.card_le_univ) (not_le_of_gt hp)

/-- **Vanishing of Čech cohomology above `Fintype.card J`.** -/
theorem isZero_cechCohomology_of_card_lt [Fintype J] {p : ℕ} (hp : Fintype.card J < p)
    (M : ModuleCat.{u} R) :
    IsZero ((cechCohomology f p).obj M) := by
  change IsZero (((cechComplex f).obj M).homology p)
  rw [← HomologicalComplex.exactAt_iff_isZero_homology, HomologicalComplex.exactAt_iff]
  exact ShortComplex.exact_of_isZero_X₂ _ (isZero_cechComplex_X_of_card_lt f hp M)

private lemma isLocalizedModule_id_powers_one (M : Type u) [AddCommGroup M] [Module R M] :
    IsLocalizedModule (Submonoid.powers (1 : R)) (LinearMap.id : M →ₗ[R] M) :=
  IsLocalizedModule.Away.mk_of_addCommGroup (by rw [map_one]; exact isUnit_one)
    (fun m ↦ ⟨0, m, by simp⟩) (fun m hm ↦ ⟨0, by simpa using hm⟩)

/-- Canonical `R`-linear equivalence `CechCochain f M 0 ≃ₗ[R] M`. -/
noncomputable def cechCochainZeroEquiv (M : Type u) [AddCommGroup M] [Module R M] :
    CechCochain f M 0 ≃ₗ[R] M :=
  have : IsLocalizedModule (cechSubmonoid f (∅ : Finset J)) (LinearMap.id : M →ₗ[R] M) := by
    rw [cechSubmonoid_def, cechProd_empty]; exact isLocalizedModule_id_powers_one M
  let e0 : LocalizedModule (cechSubmonoid f ∅) M ≃ₗ[R] M :=
    IsLocalizedModule.iso (cechSubmonoid f ∅) (LinearMap.id : M →ₗ[R] M)
  { toFun c := e0 (c ⟨∅, Finset.card_empty⟩)
    invFun m S :=
      cast (congrArg (fun T ↦ LocalizedModule (cechSubmonoid f T) M)
        (Finset.card_eq_zero.mp S.property).symm)
        (LocalizedModule.mkLinearMap (cechSubmonoid f ∅) M m)
    map_add' c₁ c₂ := map_add e0 (c₁ ⟨∅, Finset.card_empty⟩) (c₂ ⟨∅, Finset.card_empty⟩)
    map_smul' r c := map_smul e0 r (c ⟨∅, Finset.card_empty⟩)
    left_inv c := funext fun ⟨S, hS⟩ ↦ by
      obtain rfl := Finset.card_eq_zero.mp hS
      dsimp only
      rw [cast_eq, LocalizedModule.mkLinearMap_apply,
        ← IsLocalizedModule.iso_symm_apply (cechSubmonoid f ∅) (LinearMap.id : M →ₗ[R] M),
        LinearMap.id_apply]
      exact e0.symm_apply_apply (c ⟨∅, Finset.card_empty⟩)
    right_inv m := IsLocalizedModule.iso_mk_one (cechSubmonoid f ∅) (LinearMap.id : M →ₗ[R] M) m }

omit [LinearOrder J] in
/-- Evaluation of `(cechCochainZeroEquiv f M).symm m` at the empty subset. -/
@[simp, grind =]
theorem cechCochainZeroEquiv_symm_apply_empty (M : Type u) [AddCommGroup M] [Module R M] (m : M) :
    (cechCochainZeroEquiv f M).symm m ⟨∅, Finset.card_empty⟩ =
      LocalizedModule.mkLinearMap (cechSubmonoid f ∅) M m := by
  simp [cechCochainZeroEquiv]

/-- Evaluation of `cechDiff f M 0 ((cechCochainZeroEquiv f M).symm m)` at a singleton `{j}`. -/
theorem cechDiff_zero_symm_apply (M : Type u) [AddCommGroup M] [Module R M] (m : M) (j : J) :
    cechDiff f M 0 ((cechCochainZeroEquiv f M).symm m) ⟨{j}, Finset.card_singleton j⟩ =
      LocalizedModule.mkLinearMap (cechSubmonoid f {j}) M m := by
  rw [cechDiff_apply]
  have hatt : ({j} : Finset J).attach = {⟨j, Finset.mem_singleton_self j⟩} := by
    ext ⟨x, hx⟩; simp [Finset.mem_singleton.mp hx]
  rw [hatt, Finset.sum_singleton]
  have hsign : cechSignExp ({j} : Finset J) j = 0 := by
    rw [cechSignExp_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x hx; rw [Finset.mem_singleton.mp hx]; exact lt_irrefl j
  rw [hsign, pow_zero, one_smul,
    cechTransition_congr_src f (Finset.erase_singleton j) _ (Finset.empty_subset {j}) M _
      Finset.card_empty ((cechCochainZeroEquiv f M).symm m),
    cechCochainZeroEquiv_symm_apply_empty, cechTransition_mkLinearMap]

/-- Characterization of the kernel of `cechDiff f M 0` as ideal-power torsion. -/
theorem ker_cechDiff_zero_iff [Finite J] (M : Type u) [AddCommGroup M] [Module R M] (m : M) :
    cechDiff f M 0 ((cechCochainZeroEquiv f M).symm m) = 0 ↔
      m ∈ (Ideal.span (Set.range f)).powerTorsion M := by
  classical
  have := Fintype.ofFinite J
  have hspan : Ideal.span (Set.range f) = Ideal.span ((Finset.univ.image f : Finset R) : Set R) :=
    by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
  rw [Ideal.powerTorsion_eq_primaryComponent, hspan, Ideal.mem_primaryComponent_span_iff]
  refine ⟨fun h g hg ↦ ?_, fun h ↦ funext fun ⟨S, hS⟩ ↦ ?_⟩
  · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hg
    have hj : LocalizedModule.mkLinearMap (cechSubmonoid f {j}) M m = 0 := by
      rw [← cechDiff_zero_symm_apply f M m j]; exact congr_fun h ⟨{j}, Finset.card_singleton j⟩
    have : IsLocalizedModule.Away (f j)
        (LocalizedModule.mkLinearMap (cechSubmonoid f {j}) M) := by
      rw [cechSubmonoid_def, cechProd_singleton]; infer_instance
    obtain ⟨n, hn⟩ := IsLocalizedModule.Away.exists_of_eq (f j) (hj.trans (map_zero _).symm)
    exact ⟨n, by simpa using hn⟩
  · obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp hS
    rw [Pi.zero_apply, cechDiff_zero_symm_apply]
    obtain ⟨n, hn⟩ := h (f j) (Finset.mem_image_of_mem f (Finset.mem_univ j))
    rw [LocalizedModule.mkLinearMap_apply, ← LocalizedModule.zero_mk 1, LocalizedModule.mk_eq]
    refine ⟨⟨cechProd f {j} ^ n, (Submonoid.mem_powers_iff _ _).mpr ⟨n, rfl⟩⟩, ?_⟩
    simpa [Submonoid.smul_def, cechProd_singleton] using hn

/-- Canonical `0`-cocycle in `(cechComplex f).obj M` representing `m ∈ Γ_{(f)}(M)`. -/
noncomputable def cechZeroCycle [Finite J] (M : ModuleCat.{u} R)
    (m : (Ideal.span (Set.range f)).powerTorsion M) :
    ((cechComplex f).obj M).cycles 0 :=
  ((cechComplex f).obj M).moduleCatCyclesMk
    ((cechComplexXEquiv f M 0).symm ((cechCochainZeroEquiv f M).symm m.val)) 1 (by simp)
    (by
      change cechDiff f M 0 ((cechCochainZeroEquiv f M).symm m.val) = 0
      exact (ker_cechDiff_zero_iff f M m.val).mpr m.property)

/-- Evaluation of `iCycles 0` on `cechZeroCycle`. -/
@[simp]
theorem iCycles_cechZeroCycle [Finite J] (M : ModuleCat.{u} R)
    (m : (Ideal.span (Set.range f)).powerTorsion M) :
    (((cechComplex f).obj M).iCycles 0) (cechZeroCycle f M m) =
      (cechComplexXEquiv f M 0).symm ((cechCochainZeroEquiv f M).symm m.val) :=
  ((cechComplex f).obj M).iCycles_moduleCatCyclesMk (n := 0) _ 1 (by simp) _

/-- **Unconditional degree-zero Čech cohomology equivalence**:
$\check{H}^0(f; M) \simeq_R \Gamma_{(f)}(M)$. -/
noncomputable def cechZeroLinearEquiv [Finite J] (M : ModuleCat.{u} R) :
    ((cechCohomology f 0).obj M) ≃ₗ[R] (Ideal.span (Set.range f)).powerTorsion M := by
  let K := (cechComplex f).obj M
  let eX0 := cechComplexXEquiv f M 0
  let toTors : K.cycles 0 →ₗ[R] (Ideal.span (Set.range f)).powerTorsion M :=
    { toFun z := ⟨cechCochainZeroEquiv f M (eX0 ((K.iCycles 0).hom z)), by
        rw [← ker_cechDiff_zero_iff f M]
        have hker : cechDiff f M 0 (eX0 ((K.iCycles 0).hom z)) = 0 := by
          change ((K.d 0 1).hom) ((K.iCycles 0).hom z) = 0
          exact K.iCycles_d_apply 0 1 z
        rw [LinearEquiv.symm_apply_apply]
        exact hker⟩
      map_add' x y := Subtype.ext (by
        change cechCochainZeroEquiv f M (eX0 ((K.iCycles 0).hom (x + y))) =
          cechCochainZeroEquiv f M (eX0 ((K.iCycles 0).hom x)) +
            cechCochainZeroEquiv f M (eX0 ((K.iCycles 0).hom y))
        rw [map_add, map_add, map_add])
      map_smul' r x := Subtype.ext (by
        change cechCochainZeroEquiv f M (eX0 ((K.iCycles 0).hom (r • x))) =
          r • cechCochainZeroEquiv f M (eX0 ((K.iCycles 0).hom x))
        rw [map_smul, map_smul, map_smul]) }
  refine (CochainComplex.isoHomologyπ₀ K).symm.toLinearEquiv.trans
    (LinearEquiv.ofBijective toTors ⟨fun x y hxy ↦ ?_, fun m ↦ ?_⟩)
  · exact K.moduleCat_iCycles_injective 0
      (eX0.injective ((cechCochainZeroEquiv f M).injective (congrArg Subtype.val hxy)))
  · refine ⟨cechZeroCycle f M m, Subtype.ext ?_⟩
    change cechCochainZeroEquiv f M (eX0 (((cechComplex f).obj M).iCycles 0
      (cechZeroCycle f M m))) = m.val
    rw [iCycles_cechZeroCycle, eX0.apply_symm_apply,
      (cechCochainZeroEquiv f M).apply_symm_apply]

/-- Explicit evaluation of `(cechZeroLinearEquiv f M).symm` via `homologyπ 0`. -/
theorem cechZeroLinearEquiv_symm_apply [Finite J] (M : ModuleCat.{u} R)
    (m : (Ideal.span (Set.range f)).powerTorsion M) :
    (cechZeroLinearEquiv f M).symm m =
      (((cechComplex f).obj M).homologyπ 0) (cechZeroCycle f M m) := by
  apply (cechZeroLinearEquiv f M).injective
  rw [LinearEquiv.apply_symm_apply]
  apply Subtype.ext
  change m.val = cechCochainZeroEquiv f M (cechComplexXEquiv f M 0
    ((((cechComplex f).obj M).iCycles 0)
      ((CochainComplex.isoHomologyπ₀ ((cechComplex f).obj M)).inv
        ((((cechComplex f).obj M).homologyπ 0) (cechZeroCycle f M m)))))
  have hπ : (CochainComplex.isoHomologyπ₀ ((cechComplex f).obj M)).inv
      ((((cechComplex f).obj M).homologyπ 0) (cechZeroCycle f M m)) =
      cechZeroCycle f M m :=
    LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp
      (CochainComplex.isoHomologyπ₀ ((cechComplex f).obj M)).hom_inv_id) _
  rw [hπ, iCycles_cechZeroCycle, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]

/-- **Natural isomorphism $\check{H}^0(f; -) \cong \Gamma_{(f)}(-)$** over arbitrary `[CommRing R]`.
-/
@[expose]
noncomputable def cechZeroIsoPowerTorsion [Finite J] :
    cechCohomology f 0 ≅ (Ideal.span (Set.range f)).powerTorsionFunctor :=
  NatIso.ofComponents (fun M ↦ (cechZeroLinearEquiv f M).toModuleIso) fun {M N} φ ↦ by
    apply ModuleCat.hom_ext
    ext m
    have hm : ∃ m₀ : (Ideal.span (Set.range f)).powerTorsion M,
        (cechZeroLinearEquiv f M).symm m₀ = m :=
      ⟨cechZeroLinearEquiv f M m, (cechZeroLinearEquiv f M).symm_apply_apply m⟩
    obtain ⟨m₀, rfl⟩ := hm
    let m₁ : (Ideal.span (Set.range f)).powerTorsion N :=
      ⟨φ m₀.val, (Ideal.span (Set.range f)).map_powerTorsion_le φ.hom
        (Submodule.mem_map_of_mem m₀.property)⟩
    apply Subtype.ext
    have hlhs : ((((cechCohomology f 0).map φ ≫
        ((cechZeroLinearEquiv f N).toModuleIso :
          (cechCohomology f 0).obj N ≅
            (Ideal.span (Set.range f)).powerTorsionFunctor.obj N).hom).hom)
        ((cechZeroLinearEquiv f M).symm m₀)).val =
      (cechZeroLinearEquiv f N
        (HomologicalComplex.homologyMap ((cechComplex f).map φ) 0
          ((cechZeroLinearEquiv f M).symm m₀))).val := rfl
    have hrhs : (((((cechZeroLinearEquiv f M).toModuleIso :
          (cechCohomology f 0).obj M ≅
            (Ideal.span (Set.range f)).powerTorsionFunctor.obj M).hom ≫
        (Ideal.span (Set.range f)).powerTorsionFunctor.map φ).hom)
        ((cechZeroLinearEquiv f M).symm m₀)).val = m₁.val := by
      change ((((Ideal.span (Set.range f)).powerTorsionFunctor.map φ).hom)
        (cechZeroLinearEquiv f M ((cechZeroLinearEquiv f M).symm m₀))).val = m₁.val
      rw [LinearEquiv.apply_symm_apply]
      rfl
    refine hlhs.trans (Eq.trans ?_ hrhs.symm)
    rw [cechZeroLinearEquiv_symm_apply, HomologicalComplex.moduleCat_homologyMap_homologyπ]
    have hcyc : HomologicalComplex.cyclesMap ((cechComplex f).map φ) 0
        (cechZeroCycle f M m₀) = cechZeroCycle f N m₁ := by
      apply ((cechComplex f).obj N).moduleCat_iCycles_injective 0
      have h1 := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp
        (HomologicalComplex.cyclesMap_i ((cechComplex f).map φ) 0)) (cechZeroCycle f M m₀)
      refine h1.trans ?_
      change (((cechComplex f).map φ).f 0)
        ((((cechComplex f).obj M).iCycles 0) (cechZeroCycle f M m₀)) =
        (((cechComplex f).obj N).iCycles 0) (cechZeroCycle f N m₁)
      rw [iCycles_cechZeroCycle, iCycles_cechZeroCycle]
      apply (cechComplexXEquiv f N 0).injective
      rw [LinearEquiv.apply_symm_apply]
      change cechCochainMap f φ.hom 0 ((cechCochainZeroEquiv f M).symm m₀.val) =
        (cechCochainZeroEquiv f N).symm m₁.val
      funext ⟨S, hS⟩
      obtain rfl := Finset.card_eq_zero.mp hS
      simp [m₁, cechCochainMap_apply, LocalizedModule.mkLinearMap_apply]
    rw [hcyc, ← cechZeroLinearEquiv_symm_apply f N m₁, LinearEquiv.apply_symm_apply]

private lemma bijective_cechTransition_insert {j₀ : J} {M : Type u} [AddCommGroup M] [Module R M]
    (hbij : Function.Bijective (fun m : M ↦ f j₀ • m)) {T : Finset J} (hj₀ : j₀ ∉ T) :
    Function.Bijective (cechTransition f (Finset.subset_insert j₀ T) M) := by
  let eM : M ≃ₗ[R] M := LinearEquiv.ofBijective (DistribSMul.toLinearMap R M (f j₀)) hbij
  let MT := LocalizedModule (cechSubmonoid f T) M
  have hu : IsUnit (algebraMap R (Module.End R MT) (f j₀)) := by
    refine (Module.End.isUnit_iff _).mpr ⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩
    · induction x using LocalizedModule.induction_on with | h mx sx => ?_
      induction y using LocalizedModule.induction_on with | h my sy => ?_
      change f j₀ • LocalizedModule.mk mx sx = f j₀ • LocalizedModule.mk my sy at hxy
      rw [LocalizedModule.smul'_mk, LocalizedModule.smul'_mk, LocalizedModule.mk_eq] at hxy
      obtain ⟨u, hu⟩ := hxy
      rw [LocalizedModule.mk_eq]
      refine ⟨u, eM.injective ?_⟩
      change f j₀ • ((u : R) • ((sy : R) • mx)) = f j₀ • ((u : R) • ((sx : R) • my))
      simpa only [smul_comm (f j₀), Submonoid.smul_def] using hu
    · induction y using LocalizedModule.induction_on with | h my sy => ?_
      refine ⟨LocalizedModule.mk (eM.symm my) sy, ?_⟩
      change f j₀ • LocalizedModule.mk (eM.symm my) sy = LocalizedModule.mk my sy
      rw [LocalizedModule.smul'_mk]
      congr 1
      exact eM.apply_symm_apply my
  have : IsLocalizedModule.Away (cechProd f T)
      (LocalizedModule.mkLinearMap (cechSubmonoid f T) M) := by
    rw [cechSubmonoid_def]; infer_instance
  have hiso : IsLocalizedModule (cechSubmonoid f (insert j₀ T))
      (LocalizedModule.mkLinearMap (cechSubmonoid f T) M) := by
    rw [cechSubmonoid_def f (insert j₀ T), cechProd_insert f hj₀]
    refine IsLocalizedModule.Away.mk_of_addCommGroup ?_ ?_ ?_
    · rw [map_mul]
      exact hu.mul (IsLocalizedModule.Away.isUnit_algebraMap
        (LocalizedModule.mkLinearMap (cechSubmonoid f T) M) (cechProd f T))
    · intro x
      obtain ⟨n, m, hm⟩ := IsLocalizedModule.Away.surj
        (LocalizedModule.mkLinearMap (cechSubmonoid f T) M) (cechProd f T) x
      refine ⟨n, (f j₀ ^ n) • m, ?_⟩
      rw [mul_pow, mul_smul, hm, map_smul]
    · intro m hm
      obtain ⟨n, hn⟩ := IsLocalizedModule.Away.exists_of_eq (cechProd f T)
        (hm.trans (map_zero _).symm)
      rw [smul_zero] at hn
      exact ⟨n, by rw [mul_pow, mul_smul, hn, smul_zero]⟩
  have : IsLocalizedModule (cechSubmonoid f (insert j₀ T))
      (LocalizedModule.mkLinearMap (cechSubmonoid f T) M) := hiso
  let eqv := (IsLocalizedModule.iso (cechSubmonoid f (insert j₀ T))
    (LocalizedModule.mkLinearMap (cechSubmonoid f T) M)).symm
  have heq : cechTransition f (Finset.subset_insert j₀ T) M = eqv.toLinearMap := by
    rw [cechTransition_def, LocalizedModule.awayMapOfDvd_def]
    refine LocalizedModule.lift_unique _ _ _ eqv.toLinearMap ?_
    ext m
    change eqv (LocalizedModule.mkLinearMap (cechSubmonoid f T) M m) =
      LocalizedModule.mkLinearMap (cechSubmonoid f (insert j₀ T)) M m
    rw [LocalizedModule.mkLinearMap_apply (cechSubmonoid f (insert j₀ T)) M m]
    exact IsLocalizedModule.iso_symm_apply (cechSubmonoid f (insert j₀ T))
      (LocalizedModule.mkLinearMap (cechSubmonoid f T) M) m
  rw [heq]
  exact eqv.bijective

private noncomputable def cechInsertEquiv {j₀ : J} {M : Type u} [AddCommGroup M] [Module R M]
    (hbij : Function.Bijective (fun m : M ↦ f j₀ • m)) {T : Finset J} (hj₀ : j₀ ∉ T) :
    LocalizedModule (cechSubmonoid f T) M ≃ₗ[R]
      LocalizedModule (cechSubmonoid f (insert j₀ T)) M :=
  LinearEquiv.ofBijective (cechTransition f (Finset.subset_insert j₀ T) M)
    (bijective_cechTransition_insert f hbij hj₀)

private noncomputable def cechHomotopyStep {j₀ : J} {M : Type u} [AddCommGroup M] [Module R M]
    (hbij : Function.Bijective (fun m : M ↦ f j₀ • m)) (p : ℕ) :
    CechCochain f M (p + 1) →ₗ[R] CechCochain f M p where
  toFun c T :=
    if hj₀ : j₀ ∈ T.val then 0
    else ((-1 : R) ^ cechSignExp (insert j₀ T.val) j₀) •
      (cechInsertEquiv f hbij hj₀).symm
        (c ⟨insert j₀ T.val, (Finset.card_insert_of_notMem hj₀).trans (congrArg (· +
            1) T.property)⟩)
  map_add' c₁ c₂ := funext fun T ↦ by
    by_cases hj₀ : j₀ ∈ T.val
    · simp [hj₀]
    · simp [hj₀, smul_add]
  map_smul' r c := funext fun T ↦ by
    by_cases hj₀ : j₀ ∈ T.val
    · simp [hj₀]
    · simp [hj₀, smul_comm r]

private lemma cechHomotopy_zero {j₀ : J} {M : Type u} [AddCommGroup M] [Module R M]
    (hbij : Function.Bijective (fun m : M ↦ f j₀ • m)) :
    (cechHomotopyStep f hbij 0).comp (cechDiff f M 0) = LinearMap.id := by
  refine LinearMap.ext fun c ↦ funext fun ⟨T, hT⟩ ↦ ?_
  obtain rfl := Finset.card_eq_zero.mp hT
  have hj₀ : j₀ ∉ (∅ : Finset J) := Finset.notMem_empty j₀
  simp only [LinearMap.comp_apply, LinearMap.id_apply, cechHomotopyStep, LinearMap.coe_mk,
    AddHom.coe_mk, dite_eq_right hj₀]
  have hins : insert j₀ (∅ : Finset J) = {j₀} := rfl
  have hsign : cechSignExp (insert j₀ (∅ : Finset J)) j₀ = 0 := by
    rw [hins, cechSignExp_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x hx; rw [Finset.mem_singleton.mp hx]; exact lt_irrefl j₀
  rw [hsign, pow_zero, one_smul]
  apply (cechInsertEquiv f hbij hj₀).injective
  rw [LinearEquiv.apply_symm_apply]
  change cechDiff f M 0 c ⟨{j₀}, Finset.card_singleton j₀⟩ =
    cechTransition f (Finset.subset_insert j₀ ∅) M (c ⟨∅, Finset.card_empty⟩)
  rw [cechDiff_apply]
  have hatt : ({j₀} : Finset J).attach = {⟨j₀, Finset.mem_singleton_self j₀⟩} := by
    ext ⟨x, hx⟩; simp [Finset.mem_singleton.mp hx]
  rw [hatt, Finset.sum_singleton]
  have hsign' : cechSignExp ({j₀} : Finset J) j₀ = 0 := by
    rw [cechSignExp_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x hx; rw [Finset.mem_singleton.mp hx]; exact lt_irrefl j₀
  rw [hsign', pow_zero, one_smul]
  exact cechTransition_congr_src f (Finset.erase_singleton j₀) _ _ M _ _ c

omit [LinearOrder J] in
private lemma cechTransition_congr_tgt_eq {T S₁ S₂ : Finset J} (hS : S₁ = S₂)
    (h₁ : T ⊆ S₁) (h₂ : T ⊆ S₂) (M : Type u) [AddCommGroup M] [Module R M]
    {x : LocalizedModule (cechSubmonoid f T) M} {p : ℕ} (hp₁ : S₁.card = p) (hp₂ : S₂.card = p)
    (c : CechCochain f M p) (heq : cechTransition f h₁ M x = c ⟨S₁, hp₁⟩) :
    cechTransition f h₂ M x = c ⟨S₂, hp₂⟩ := by
  subst hS; exact heq

private lemma cechHomotopy_succ {j₀ : J} {M : Type u} [AddCommGroup M] [Module R M]
    (hbij : Function.Bijective (fun m : M ↦ f j₀ • m)) (p : ℕ) :
    (cechDiff f M p).comp (cechHomotopyStep f hbij p) +
      (cechHomotopyStep f hbij (p + 1)).comp (cechDiff f M (p + 1)) = LinearMap.id := by
  refine LinearMap.ext fun c ↦ funext fun S ↦ ?_
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, Pi.add_apply]
  by_cases hj₀ : j₀ ∈ S.val
  · have hrhs : cechHomotopyStep f hbij (p + 1) (cechDiff f M (p + 1) c) S = 0 := by
      simp only [cechHomotopyStep, LinearMap.coe_mk, AddHom.coe_mk, dite_eq_left hj₀]
    rw [hrhs, add_zero, cechDiff_apply]
    have hsum : ∀ j ∈ S.val.attach, j ≠ ⟨j₀, hj₀⟩ →
        ((-1 : R) ^ cechSignExp S.val j.val) • cechTransition f (Finset.erase_subset j.val S.val) M
          (cechHomotopyStep f hbij p c ⟨S.val.erase j.val, card_erase_eq S.property j.property⟩) =
              0 := by
      intro j _ hjne
      have hmem : j₀ ∈ S.val.erase j.val :=
        Finset.mem_erase.mpr ⟨fun h ↦ hjne (Subtype.ext h.symm), hj₀⟩
      simp only [cechHomotopyStep, LinearMap.coe_mk, AddHom.coe_mk, dite_eq_left hmem,
        map_zero, smul_zero]
    rw [Finset.sum_eq_single ⟨j₀, hj₀⟩ hsum (fun h ↦ absurd (Finset.mem_attach _ _) h)]
    have hnot : j₀ ∉ S.val.erase j₀ := Finset.notMem_erase j₀ S.val
    simp only [cechHomotopyStep, LinearMap.coe_mk, AddHom.coe_mk, dite_eq_right hnot, map_smul,
      smul_smul, ← pow_add]
    have hins : insert j₀ (S.val.erase j₀) = S.val := Finset.insert_erase hj₀
    have hsign : (-1 : R) ^ (cechSignExp S.val j₀ +
        cechSignExp (insert j₀ (S.val.erase j₀)) j₀) = 1 :=
      by rw [hins, ← two_mul, pow_mul, neg_one_sq, one_pow]
    rw [hsign, one_smul]
    let u := (cechInsertEquiv f hbij hnot).symm
      (c ⟨insert j₀ (S.val.erase j₀), (Finset.card_insert_of_notMem hnot).trans
        (congrArg (· + 1) (card_erase_eq S.property hj₀))⟩)
    have hu : cechTransition f (Finset.subset_insert j₀ (S.val.erase j₀)) M u =
        c ⟨insert j₀ (S.val.erase j₀), (Finset.card_insert_of_notMem hnot).trans
          (congrArg (· + 1) (card_erase_eq S.property hj₀))⟩ :=
      (cechInsertEquiv f hbij hnot).apply_symm_apply _
    exact cechTransition_congr_tgt_eq f hins _ _ M _ S.property c hu
  · simp only [cechHomotopyStep, LinearMap.coe_mk, AddHom.coe_mk, dite_eq_right hj₀]
    apply (cechInsertEquiv f hbij hj₀).injective
    rw [map_add, map_smul, LinearEquiv.apply_symm_apply]
    let hcard : (insert j₀ S.val).card = p + 1 + 1 :=
      (Finset.card_insert_of_notMem hj₀).trans (congrArg (· + 1) S.property)
    change cechTransition f (Finset.subset_insert j₀ S.val) M
        (cechDiff f M p (cechHomotopyStep f hbij p c) S) +
      ((-1 : R) ^ cechSignExp (insert j₀ S.val) j₀) •
        cechDiff f M (p + 1) c ⟨insert j₀ S.val, hcard⟩ =
      cechTransition f (Finset.subset_insert j₀ S.val) M (c S)
    rw [cechDiff_apply, cechDiff_apply, map_sum, Finset.smul_sum]
    let emb : {x // x ∈ S.val} ↪ {x // x ∈ insert j₀ S.val} :=
      ⟨fun j ↦ ⟨j.val, Finset.mem_insert_of_mem j.property⟩,
        fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : {x // x ∈ insert j₀ S.val} → J) h)⟩
    have hattach : (insert j₀ S.val).attach =
        insert ⟨j₀, Finset.mem_insert_self j₀ S.val⟩ (S.val.attach.map emb) := by
      ext ⟨x, hx⟩
      simp only [Finset.mem_attach, Finset.mem_insert, Finset.mem_map, emb,
        Subtype.mk.injEq, true_iff]
      rcases Finset.mem_insert.mp hx with rfl | hxS
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨x, hxS⟩, trivial, rfl⟩
    have hnot_att : (⟨j₀, Finset.mem_insert_self j₀ S.val⟩ : {x // x ∈ insert j₀ S.val}) ∉
        S.val.attach.map emb := by
      simp only [Finset.mem_map, emb, not_exists, not_and]
      rintro ⟨x, hxS⟩ _ h
      have hx_eq : x = j₀ := congrArg (Subtype.val : {x // x ∈ insert j₀ S.val} → J) h
      exact hj₀ (hx_eq ▸ hxS)
    rw [hattach, Finset.sum_insert hnot_att, Finset.sum_map]
    have hmain : ((-1 : R) ^ cechSignExp (insert j₀ S.val) j₀) •
        (((-1 : R) ^ cechSignExp (insert j₀ S.val) j₀) •
          cechTransition f (Finset.erase_subset j₀ (insert j₀ S.val)) M
            (c ⟨(insert j₀ S.val).erase j₀, card_erase_eq hcard
                (Finset.mem_insert_self j₀ S.val)⟩)) =
        cechTransition f (Finset.subset_insert j₀ S.val) M (c S) := by
      rw [smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]
      exact cechTransition_congr_src f (Finset.erase_insert hj₀) _ _ M _ S.property c
    rw [hmain, add_left_comm]
    suffices hcancel : (∑ j ∈ S.val.attach,
        cechTransition f (Finset.subset_insert j₀ S.val) M
          (((-1 : R) ^ cechSignExp S.val j.val) • cechTransition f
              (Finset.erase_subset j.val S.val) M
            (cechHomotopyStep f hbij p c ⟨S.val.erase j.val, card_erase_eq S.property
                j.property⟩))) +
      ∑ j ∈ S.val.attach, ((-1 : R) ^ cechSignExp (insert j₀ S.val) j₀) •
        (((-1 : R) ^ cechSignExp (insert j₀ S.val) (emb j).val) •
          cechTransition f (Finset.erase_subset (emb j).val (insert j₀ S.val)) M
            (c ⟨(insert j₀ S.val).erase (emb j).val,
              card_erase_eq hcard (emb j).property⟩)) = 0 by
      rw [hcancel, add_zero]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    change cechTransition f (Finset.subset_insert j₀ S.val) M
        (((-1 : R) ^ cechSignExp S.val j.val) • cechTransition f (Finset.erase_subset j.val S.val) M
          (cechHomotopyStep f hbij p c ⟨S.val.erase j.val, card_erase_eq S.property j.property⟩)) +
      ((-1 : R) ^ cechSignExp (insert j₀ S.val) j₀) •
        (((-1 : R) ^ cechSignExp (insert j₀ S.val) j.val) •
          cechTransition f (Finset.erase_subset j.val (insert j₀ S.val)) M
            (c ⟨(insert j₀ S.val).erase j.val,
              card_erase_eq hcard (Finset.mem_insert_of_mem j.property)⟩)) = 0
    have hj_ne : j.val ≠ j₀ := fun h ↦ hj₀ (h ▸ j.property)
    have hj₀_er : j₀ ∉ S.val.erase j.val := fun h ↦ hj₀ (Finset.erase_subset j.val S.val h)
    simp only [cechHomotopyStep, LinearMap.coe_mk, AddHom.coe_mk, dite_eq_right hj₀_er,
      map_smul, cechTransition_cechTransition, smul_smul, ← pow_add]
    have hins_er : insert j₀ (S.val.erase j.val) = (insert j₀ S.val).erase j.val := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_erase]
      exact ⟨fun h ↦ h.elim (fun hx ↦ ⟨hx ▸ hj_ne.symm, Or.inl hx⟩)
          (fun hx ↦ ⟨hx.1, Or.inr hx.2⟩),
        fun ⟨hx, h⟩ ↦ h.elim Or.inl (fun hxS ↦ Or.inr ⟨hx, hxS⟩)⟩
    let hcard_er : (insert j₀ (S.val.erase j.val)).card = p + 1 :=
      (Finset.card_insert_of_notMem hj₀_er).trans (congrArg (· +
          1) (card_erase_eq S.property j.property))
    let u_er := (cechInsertEquiv f hbij hj₀_er).symm (c ⟨insert j₀ (S.val.erase j.val), hcard_er⟩)
    have htrans_eq : cechTransition f ((Finset.erase_subset j.val S.val).trans
          (Finset.subset_insert j₀ S.val)) M u_er =
        cechTransition f (Finset.erase_subset j.val (insert j₀ S.val)) M
          (c ⟨(insert j₀ S.val).erase j.val,
            card_erase_eq hcard (Finset.mem_insert_of_mem j.property)⟩) := by
      have hsub₂ : insert j₀ (S.val.erase j.val) ⊆ insert j₀ S.val :=
        hins_er.symm ▸ Finset.erase_subset j.val (insert j₀ S.val)
      have hcomp := (cechTransition_cechTransition f
        (Finset.subset_insert j₀ (S.val.erase j.val)) hsub₂ M u_er).symm
      refine hcomp.trans ?_
      have hu : cechTransition f (Finset.subset_insert j₀ (S.val.erase j.val)) M u_er =
          c ⟨insert j₀ (S.val.erase j.val), hcard_er⟩ :=
        (cechInsertEquiv f hbij hj₀_er).apply_symm_apply _
      rw [hu]
      exact cechTransition_congr_src f hins_er hsub₂
        (Finset.erase_subset j.val (insert j₀ S.val)) M hcard_er _ c
    rw [htrans_eq, ← add_smul, hins_er]
    have hsign : (-1 : R) ^ (cechSignExp S.val j.val +
        cechSignExp ((insert j₀ S.val).erase j.val) j₀) +
        (-1 : R) ^ (cechSignExp (insert j₀ S.val) j₀ + cechSignExp (insert j₀ S.val) j.val) =
            0 := by
      have hS_sig : cechSignExp S.val j.val = cechSignExp ((insert j₀ S.val).erase j₀) j.val :=
        congrArg (fun T ↦ cechSignExp T j.val) (Finset.erase_insert hj₀).symm
      rw [hS_sig]
      rcases lt_or_gt_of_ne hj_ne with hlt | hgt
      · rw [cechSignExp_erase_of_lt hlt,
          ← cechSignExp_erase_add_one_of_lt (Finset.mem_insert_of_mem j.property) hlt]
        have hexp : cechSignExp ((insert j₀ S.val).erase j.val) j₀ + 1 +
            cechSignExp (insert j₀ S.val) j.val =
            (cechSignExp (insert j₀ S.val) j.val +
              cechSignExp ((insert j₀ S.val).erase j.val) j₀) + 1 := by omega
        rw [hexp, pow_succ]; ring
      · rw [cechSignExp_erase_of_lt hgt,
          ← cechSignExp_erase_add_one_of_lt (Finset.mem_insert_self j₀ S.val) hgt]
        have hexp : cechSignExp ((insert j₀ S.val).erase j₀) j.val + 1 +
            cechSignExp (insert j₀ S.val) j₀ =
            (cechSignExp ((insert j₀ S.val).erase j₀) j.val +
              cechSignExp (insert j₀ S.val) j₀) + 1 := by omega
        rw [add_comm (cechSignExp (insert j₀ S.val) j₀), hexp, pow_succ]; ring
    rw [hsign, zero_smul]

/-- **Contracting homotopy on $\check{C}^\bullet(f; M)$** when some generator `f j₀` acts
bijectively on `M`. -/
noncomputable def cechContractingHomotopy {j₀ : J} (M : ModuleCat.{u} R)
    (hbij : Function.Bijective (fun m : M ↦ f j₀ • m)) :
    Homotopy (𝟙 ((cechComplex f).obj M)) (0 : (cechComplex f).obj M ⟶ (cechComplex f).obj M) where
  hom p q := if h : q + 1 = p then
      eqToHom (congrArg ((cechComplex f).obj M).X h.symm) ≫
        (ModuleCat.ofHom (cechHomotopyStep f hbij q) :
          ((cechComplex f).obj M).X (q + 1) ⟶ ((cechComplex f).obj M).X q)
    else 0
  zero p q hpq := dite_eq_right (by simpa [ComplexShape.up_Rel] using hpq)
  comm p := by
    cases p with
    | zero =>
      rw [Homotopy.prevD_zero_cochainComplex,
        dNext_eq _ (by simp : (ComplexShape.up ℕ).Rel 0 1)]
      simp only [HomologicalComplex.id_f, HomologicalComplex.zero_f, add_zero, dite_eq_left rfl,
        eqToHom_refl]
      apply ModuleCat.hom_ext
      refine LinearMap.ext fun c ↦ ?_
      have hd : (((cechComplex f).obj M).d 0 1).hom c = cechDiff f M 0 c := by
        rw [cechComplex_obj_d]; rfl
      change c = cechHomotopyStep f hbij 0 ((((cechComplex f).obj M).d 0 1).hom c)
      rw [hd]
      exact (LinearMap.congr_fun (cechHomotopy_zero f hbij) c).symm
    | succ p =>
      rw [prevD_eq _ (by simp : (ComplexShape.up ℕ).Rel p (p + 1)),
        dNext_eq _ (by simp : (ComplexShape.up ℕ).Rel (p + 1) (p + 2))]
      simp only [HomologicalComplex.id_f, HomologicalComplex.zero_f, add_zero, dite_eq_left rfl,
        eqToHom_refl]
      apply ModuleCat.hom_ext
      refine LinearMap.ext fun c ↦ ?_
      let c' : CechCochain f M (p + 1) := cechComplexXEquiv f M (p + 1) c
      have hd₁ : (((cechComplex f).obj M).d (p + 1) (p + 2)).hom c =
          (cechComplexXEquiv f M (p + 2)).symm (cechDiff f M (p + 1) c') := by
        rw [cechComplex_obj_d]; rfl
      have hd₀ : ∀ x, (((cechComplex f).obj M).d p (p + 1)).hom
          ((cechComplexXEquiv f M p).symm x) =
          (cechComplexXEquiv f M (p + 1)).symm (cechDiff f M p x) := fun x ↦ by
        rw [cechComplex_obj_d]; rfl
      change c = (cechComplexXEquiv f M (p + 1)).symm
          (cechHomotopyStep f hbij (p + 1) (cechComplexXEquiv f M (p + 2)
            ((((cechComplex f).obj M).d (p + 1) (p + 2)).hom c))) +
        (((cechComplex f).obj M).d p (p + 1)).hom
          ((cechComplexXEquiv f M p).symm (cechHomotopyStep f hbij p c'))
      rw [hd₁, hd₀]
      apply (cechComplexXEquiv f M (p + 1)).injective
      change c' = cechHomotopyStep f hbij (p + 1) (cechDiff f M (p + 1) c') +
        cechDiff f M p (cechHomotopyStep f hbij p c')
      exact (LinearMap.congr_fun (cechHomotopy_succ f hbij p) c').symm.trans (add_comm _ _)

/-- Outside super-diagonal degrees `q + 1 = p`, `cechContractingHomotopy` vanishes. -/
theorem cechContractingHomotopy_hom_of_ne {j₀ : J} (M : ModuleCat.{u} R)
    (hbij : Function.Bijective (fun m : M ↦ f j₀ • m)) {p q : ℕ} (hpq : q + 1 ≠ p) :
    (cechContractingHomotopy f M hbij).hom p q = 0 :=
  (cechContractingHomotopy f M hbij).zero p q (by simpa [ComplexShape.up_Rel] using hpq)

/-- **Acyclicity of Čech cohomology under an invertible generator.** If `m ↦ f j₀ • m` is bijective
on `M`, then $\check{H}^p(f; M) = 0$ in every degree `p ≥ 0`. -/
theorem isZero_cechCohomology_of_bijective_smul (j₀ : J) (M : ModuleCat.{u} R)
    (hbij : Function.Bijective (fun m : M ↦ f j₀ • m)) (p : ℕ) :
    IsZero ((cechCohomology f p).obj M) := by
  rw [IsZero.iff_id_eq_zero]
  have h := (cechContractingHomotopy f M hbij).homologyMap_eq p
  simp only [HomologicalComplex.homologyMap_id, HomologicalComplex.homologyMap_zero] at h
  exact h

/-- Special case: if `IsUnit (f j₀)`, then $\check{H}^p(f; M) = 0$ for all `p` and `M`. -/
theorem isZero_cechCohomology_of_isUnit {j₀ : J} (hu : IsUnit (f j₀)) (M : ModuleCat.{u} R)
    (p : ℕ) :
    IsZero ((cechCohomology f p).obj M) := by
  obtain ⟨u, hu⟩ := hu
  refine isZero_cechCohomology_of_bijective_smul f j₀ M
    ⟨fun x y hxy ↦ ?_, fun y ↦ ⟨((u⁻¹ : Rˣ) : R) • y, ?_⟩⟩ p
  · have := congrArg (((u⁻¹ : Rˣ) : R) • ·) hxy
    simpa [← hu, smul_smul] using this
  · dsimp only
    rw [← hu, smul_smul, Units.mul_inv, one_smul]

end ExactZeroContractible

end localCohomology
