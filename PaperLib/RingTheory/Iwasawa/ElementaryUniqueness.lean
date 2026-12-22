module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import TauCeti.RingTheory.Iwasawa.LambdaInvariant

import Mathlib.Algebra.Module.LocalizedModule.Exact
import Mathlib.Data.Multiset.Fintype
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.OrderOfVanishing.Noetherian
import TauCeti.NumberTheory.Padics.PowerSeriesIdeal
import TauCeti.RingTheory.DiscreteValuationRing.IntegrallyClosed
import TauCeti.RingTheory.Localization.Module
import TauCeti.RingTheory.Polynomial.Distinguished
import TauCeti.RingTheory.RegularLocalRing.PowerSeries
import TauCeti.RingTheory.RegularLocalRing.UniqueFactorization
import TauCeti.RingTheory.Support.BaseChange
import TauCeti.RingTheory.Support.Basic

/-!
# Torsion-Free Rank and Uniqueness of Elementary Decompositions

Reducing `Submodule.torsion A M` modulo successive powers `𝔭 ^ k` refines `charDivisor A M` to a
complete system of pseudo-isomorphism invariants determining generic rank and all height-one
primary block multiplicities in elementary decompositions over Noetherian integrally closed domains
and Iwasawa algebras `O⟦X⟧`.

## Main declarations

* `torsionFreeRank`, `IsPseudoIsomorphism.torsionFreeRank_eq`, `torsionFreeRank_eq_zero_iff`,
  `torsionFreeRank_eq_add_of_exact`, `torsionFreeRank_elementary`.
* `truncatedCharLength`, `truncatedCharStep`, `elementaryMultiplicity`,
  `IsPseudoIsomorphism.mapQ_smul_top`, `IsPseudoIsomorphism.elementaryMultiplicity_eq`,
  `elementaryMultiplicity_pi_quotient_pow`.
* `uniqueness_isPseudoIsomorphism_prod_pi_quotient_pow`,
  `uniqueness_isPseudoIsomorphism_pi_quotient_pow`, `uniqueness_isPseudoIsomorphism_elementary`.
* `coarse_invariants_eq_not_isPseudoIsomorphism_C_p_sq`,
  `coarse_invariants_eq_not_isPseudoIsomorphism_X_sq`.
-/

public section

open IsLocalRing PowerSeries
open scoped Polynomial PowerSeries

universe u v

namespace TauCeti.Iwasawa
section TorsionFreeRankCommRing
variable (A : Type*) [CommRing A] (M : Type*) [AddCommGroup M] [Module A M]

/-- The *generic torsion-free rank* `rank_A(M) = dim_{Frac(A)}((A⁰)⁻¹ M)` of an `A`-module `M`. -/
noncomputable def torsionFreeRank : ℕ :=
  Module.finrank (FractionRing A) (LocalizedModule (nonZeroDivisors A) M)

/-- Definitional expansion of `TauCeti.Iwasawa.torsionFreeRank`. -/
theorem torsionFreeRank_def :
    torsionFreeRank A M =
      Module.finrank (FractionRing A) (LocalizedModule (nonZeroDivisors A) M) := (rfl)
variable {A M}

/-- Linearly equivalent modules have equal `torsionFreeRank`. -/
theorem _root_.LinearEquiv.torsionFreeRank_eq {N : Type*} [AddCommGroup N] [Module A N]
    (e : M ≃ₗ[A] N) : torsionFreeRank A M = torsionFreeRank A N := by
  rw [torsionFreeRank_def, torsionFreeRank_def]
  exact (LinearEquiv.ofBijective (LocalizedModule.map (nonZeroDivisors A) e.toLinearMap)
    (Function.bijective_iff_has_inverse.mpr ⟨LocalizedModule.map _ e.symm.toLinearMap,
      fun x ↦ by induction x using LocalizedModule.induction_on with | h m s => simp,
      fun y ↦ by induction y using LocalizedModule.induction_on with | h n s => simp⟩)).finrank_eq

/-- Taking a product with a torsion module on the right preserves `torsionFreeRank`. -/
theorem torsionFreeRank_prod_right_of_isTorsion {T : Type*} [AddCommGroup T] [Module A T]
    (hT : Module.IsTorsion A T) : torsionFreeRank A (M × T) = torsionFreeRank A M := by
  have hbij : Function.Bijective (LocalizedModule.map (nonZeroDivisors A) (.fst A M T)) := by
    refine ⟨(injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_,
      LocalizedModule.map_surjective _ _ LinearMap.fst_surjective⟩
    induction x using LocalizedModule.induction_on with | h mt s =>
    rw [LocalizedModule.map_mk, LinearMap.fst_apply, ← LocalizedModule.zero_mk 1] at hx
    obtain ⟨u, hu⟩ := LocalizedModule.mk_eq.mp hx; obtain ⟨v, hv⟩ := @hT mt.2
    rw [← LocalizedModule.zero_mk 1]; refine LocalizedModule.mk_eq.mpr ⟨v * u, Prod.ext ?_ ?_⟩
    · simp only [Submonoid.smul_def, Submonoid.coe_mul, smul_zero, one_smul] at hu ⊢
      simp [mul_smul, hu]
    · simp only [Submonoid.smul_def, Submonoid.coe_mul, smul_zero, one_smul] at hv ⊢
      rw [Prod.smul_snd, mul_comm, mul_smul, hv, smul_zero, Prod.snd_zero]
  rw [torsionFreeRank_def, torsionFreeRank_def]
  exact (LinearEquiv.ofBijective _ hbij).finrank_eq

end TorsionFreeRankCommRing
section TorsionFreeRankDomain
variable {A : Type*} [CommRing A] [IsDomain A] {M N : Type*} [AddCommGroup M] [Module A M]
  [AddCommGroup N] [Module A N]

/-- Over an integral domain `A`, a torsion module has generic torsion-free rank zero. -/
theorem _root_.Module.IsTorsion.torsionFreeRank_eq_zero (hM : Module.IsTorsion A M) :
    torsionFreeRank A M = 0 := by
  have : Subsingleton (LocalizedModule (nonZeroDivisors A) M) :=
    LocalizedModule.subsingleton_iff.mpr fun m ↦ let ⟨a, ha⟩ := @hM m; ⟨a.val, a.property, ha⟩
  rw [torsionFreeRank_def, Module.finrank_zero_of_subsingleton]

/-- Every subsingleton module over an integral domain has generic torsion-free rank zero. -/
@[simp] theorem torsionFreeRank_of_subsingleton [Subsingleton M] : torsionFreeRank A M = 0 :=
  Module.IsTorsion.torsionFreeRank_eq_zero fun _ ↦ ⟨1, Subsingleton.elim _ _⟩

/-- The torsion submodule of any module over an integral domain has generic rank zero. -/
@[simp] theorem torsionFreeRank_torsion : torsionFreeRank A (Submodule.torsion A M) = 0 :=
  Submodule.torsion_isTorsion.torsionFreeRank_eq_zero

/-- Over an integral domain `A`, every pseudo-isomorphism `f : M →ₗ[A] N` becomes bijective after
localizing at `nonZeroDivisors A`. -/
theorem IsPseudoIsomorphism.localizedModule_nonZeroDivisors_bijective {f : M →ₗ[A] N}
    (hf : IsPseudoIsomorphism f) :
    Function.Bijective (LocalizedModule.map (nonZeroDivisors A) f) := by
  have hcompl : (⊥ : PrimeSpectrum A).asIdeal.primeCompl = nonZeroDivisors A := by
    ext x; simp [PrimeSpectrum.asIdeal_bot, mem_nonZeroDivisors_iff_ne_zero]
  exact hcompl ▸ hf.bijective_localizedModule_map ⊥
    (by simp [PrimeSpectrum.asIdeal_bot, Ideal.height_bot])

/-- The `FractionRing A`-linear equivalence `(A⁰)⁻¹ M ≃ₗ[Frac(A)] (A⁰)⁻¹ N` induced by a
pseudo-isomorphism `f : M →ₗ[A] N` over an integral domain `A`. -/
noncomputable def IsPseudoIsomorphism.localizedModuleNonZeroDivisorsLinearEquiv {f : M →ₗ[A] N}
    (hf : IsPseudoIsomorphism f) :
    LocalizedModule (nonZeroDivisors A) M ≃ₗ[FractionRing A]
      LocalizedModule (nonZeroDivisors A) N :=
  LinearEquiv.ofBijective (LocalizedModule.map (nonZeroDivisors A) f)
    hf.localizedModule_nonZeroDivisors_bijective

/-- Evaluation of `localizedModuleNonZeroDivisorsLinearEquiv` equals `LocalizedModule.map`. -/
@[simp] theorem IsPseudoIsomorphism.localizedModuleNonZeroDivisorsLinearEquiv_apply
    {f : M →ₗ[A] N} (hf : IsPseudoIsomorphism f) (x : LocalizedModule (nonZeroDivisors A) M) :
    hf.localizedModuleNonZeroDivisorsLinearEquiv x = LocalizedModule.map (nonZeroDivisors A) f x :=
  (rfl)

/-- Over an integral domain `A`, `torsionFreeRank` is invariant under pseudo-isomorphisms. -/
theorem IsPseudoIsomorphism.torsionFreeRank_eq {f : M →ₗ[A] N} (hf : IsPseudoIsomorphism f) :
    torsionFreeRank A M = torsionFreeRank A N :=
  torsionFreeRank_def A M ▸ torsionFreeRank_def A N ▸
    hf.localizedModuleNonZeroDivisorsLinearEquiv.finrank_eq

/-- For a finitely generated module `M` over an integral domain `A`, `torsionFreeRank A M = 0` iff
`M` is torsion over `A`. -/
@[simp] theorem torsionFreeRank_eq_zero_iff [Module.Finite A M] :
    torsionFreeRank A M = 0 ↔ Module.IsTorsion A M := by
  refine ⟨fun h m ↦ ?_, fun h ↦ h.torsionFreeRank_eq_zero⟩
  rw [torsionFreeRank_def] at h
  obtain ⟨r, hr, hrm⟩ := LocalizedModule.subsingleton_iff.mp (Module.finrank_zero_iff.mp h) m
  exact ⟨⟨r, hr⟩, hrm⟩

/-- **Additivity of generic torsion-free rank in short exact sequences.** -/
theorem torsionFreeRank_eq_add_of_exact {M₁ M₂ M₃ : Type*} [AddCommGroup M₁] [Module A M₁]
    [AddCommGroup M₂] [Module A M₂] [Module.Finite A M₂] [AddCommGroup M₃] [Module A M₃]
    {f : M₁ →ₗ[A] M₂} {g : M₂ →ₗ[A] M₃} (hf : Function.Injective f) (hfg : Function.Exact f g)
    (hg : Function.Surjective g) :
    torsionFreeRank A M₂ = torsionFreeRank A M₁ + torsionFreeRank A M₃ := by
  let S := nonZeroDivisors A; let fS := LocalizedModule.map S f; let gS := LocalizedModule.map S g
  have hker : LinearMap.ker gS = LinearMap.range fS :=
    LinearMap.exact_iff.mp (LocalizedModule.map_exact S f g hfg)
  have hran : LinearMap.range gS = ⊤ :=
    LinearMap.range_eq_top.mpr (LocalizedModule.map_surjective S g hg)
  have hdim := LinearMap.finrank_range_add_finrank_ker gS
  rw [(LinearEquiv.ofTop _ hran).finrank_eq, (LinearEquiv.ofEq _ _ hker).finrank_eq,
    ← (LinearEquiv.ofInjective fS (LocalizedModule.map_injective S f hf)).finrank_eq,
    add_comm] at hdim
  simpa only [torsionFreeRank_def] using hdim.symm

/-- Generic torsion-free rank is additive on binary products of finitely generated modules over an
integral domain. -/
@[simp] theorem torsionFreeRank_prod [Module.Finite A M] [Module.Finite A N] :
    torsionFreeRank A (M × N) = torsionFreeRank A M + torsionFreeRank A N :=
  torsionFreeRank_eq_add_of_exact LinearMap.inl_injective .inl_snd LinearMap.snd_surjective

/-- Generic torsion-free rank is additive on finite indexed products of finitely generated modules
over an integral domain. -/
@[simp] theorem torsionFreeRank_pi {ι : Type*} [Fintype ι] (M : ι → Type v)
    [∀ i, AddCommGroup (M i)] [∀ i, Module A (M i)] [∀ i, Module.Finite A (M i)] :
    torsionFreeRank A (∀ i, M i) = ∑ i, torsionFreeRank A (M i) := by
  suffices h : ∀ (k : ℕ) (E : Fin k → Type v) [∀ i, AddCommGroup (E i)] [∀ i, Module A (E i)]
      [∀ i, Module.Finite A (E i)], torsionFreeRank A (∀ i, E i) = ∑ i, torsionFreeRank A (E i) by
    let e := (Fintype.equivFin ι).symm
    rw [← (LinearEquiv.piCongrLeft A M e).torsionFreeRank_eq, h]
    exact e.sum_comp fun i ↦ torsionFreeRank A (M i)
  intro k; induction k with
  | zero => intro E _ _ _; simp
  | succ k ih => intro E _ _ _; rw [← (Fin.consLinearEquiv A E).torsionFreeRank_eq,
      torsionFreeRank_prod, ih, Fin.sum_univ_succ]

/-- An integral domain `A` has generic torsion-free rank `1` as a module over itself. -/
@[simp] theorem torsionFreeRank_self : torsionFreeRank A A = 1 := by
  rw [torsionFreeRank_def, (LocalizedModule.equivLocalization _).finrank_eq, Module.finrank_self]

/-- The generic torsion-free rank of `Fin r → A` over an integral domain `A` is `r`. -/
theorem torsionFreeRank_fin_fun (r : ℕ) : torsionFreeRank A (Fin r → A) = r := by simp

/-- Over an integral domain `A`, `torsionFreeRank A ((Fin r → A) × T) = r` for torsion `T`. -/
theorem torsionFreeRank_fin_fun_prod_of_isTorsion {T : Type*} [AddCommGroup T] [Module A T]
    (r : ℕ) (hT : Module.IsTorsion A T) : torsionFreeRank A ((Fin r → A) × T) = r :=
  (torsionFreeRank_prod_right_of_isTorsion hT).trans (torsionFreeRank_fin_fun r)

end TorsionFreeRankDomain
section TorsionFreeRankElementary
private theorem isTorsion_pi_of_forall {A : Type*} [CommRing A] {ι : Type*} [Finite ι]
    {E : ι → Type*} [∀ i, AddCommGroup (E i)] [∀ i, Module A (E i)]
    (hE : ∀ i, Module.IsTorsion A (E i)) : Module.IsTorsion A (∀ i, E i) := by
  classical
  have := Fintype.ofFinite ι
  intro x; choose s hs using fun i ↦ @hE i (x i)
  refine ⟨∏ i, s i, funext fun i ↦ ?_⟩
  rw [Pi.smul_apply, Pi.zero_apply, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_smul,
    hs i, smul_zero]

/-- The generic torsion-free rank of `Elementary O ϖ r m F n` with `ϖ ≠ 0` and `Fⱼ ≠ 0` is `r`. -/
theorem torsionFreeRank_elementary {O : Type*} [CommRing O] [IsDomain O] {ϖ : O}
    (hϖ : ϖ ≠ 0) (r : ℕ) {a b : ℕ} (m : Fin a → ℕ) {F : Fin b → O[X]} (hF : ∀ j, F j ≠ 0)
    (n : Fin b → ℕ) : torsionFreeRank O⟦X⟧ (Elementary O ϖ r m F n) = r := by
  have hV : Module.IsTorsion O⟦X⟧ (∀ i : Fin a, O⟦X⟧ ⧸ Ideal.span {C (ϖ ^ m i)}) :=
    isTorsion_pi_of_forall fun i ↦ Ideal.isTorsion_quotient_of_mem (Ideal.mem_span_singleton_self _)
      (mem_nonZeroDivisors_of_ne_zero ((map_ne_zero_iff _ C_injective).mpr (pow_ne_zero _ hϖ)))
  have hH : Module.IsTorsion O⟦X⟧ (∀ j : Fin b, O⟦X⟧ ⧸ Ideal.span {((F j ^ n j : O[X]) : O⟦X⟧)}) :=
    isTorsion_pi_of_forall fun j ↦ Ideal.isTorsion_quotient_of_mem (Ideal.mem_span_singleton_self _)
      (mem_nonZeroDivisors_of_ne_zero (Polynomial.coe_eq_zero_iff.not.mpr (pow_ne_zero _ (hF j))))
  exact torsionFreeRank_fin_fun_prod_of_isTorsion r (hV.prod hH)

end TorsionFreeRankElementary
section TruncatedDefs
variable (A : Type*) [CommRing A] (M : Type*) [AddCommGroup M] [Module A M]

/-- The *`k`-th truncated characteristic length* `c_𝔭(M, k) = div_A(T_A(M) ⧸ 𝔭 ^ k T_A(M))(𝔭)`. -/
noncomputable def truncatedCharLength (𝔭 : PrimeSpectrum A) (k : ℕ) : ℕ :=
  charDivisor A
    (Submodule.torsion A M ⧸ ((𝔭.asIdeal ^ k) • (⊤ : Submodule A (Submodule.torsion A M)))) 𝔭

/-- The first difference `Δ_𝔭(M, k) = c_𝔭(M, k + 1) - c_𝔭(M, k)` of `truncatedCharLength`. -/
noncomputable def truncatedCharStep (𝔭 : PrimeSpectrum A) (k : ℕ) : ℕ :=
  truncatedCharLength A M 𝔭 (k + 1) - truncatedCharLength A M 𝔭 k

/-- The *primary elementary multiplicity* `ν_{𝔭, m}(M)` of `(𝔭, m)` in `M`. -/
noncomputable def elementaryMultiplicity (𝔭 : PrimeSpectrum A) : ℕ → ℕ
  | 0 => 0
  | m + 1 => truncatedCharStep A M 𝔭 m - truncatedCharStep A M 𝔭 (m + 1)

variable {A M}

/-- Definitional expansion of `TauCeti.Iwasawa.truncatedCharLength`. -/
theorem truncatedCharLength_def (𝔭 : PrimeSpectrum A) (k : ℕ) :
    truncatedCharLength A M 𝔭 k = charDivisor A
      (Submodule.torsion A M ⧸ ((𝔭.asIdeal ^ k) • (⊤ : Submodule A (Submodule.torsion A M)))) 𝔭 :=
  (rfl)

/-- Definitional expansion of `TauCeti.Iwasawa.truncatedCharStep`. -/
theorem truncatedCharStep_def (𝔭 : PrimeSpectrum A) (k : ℕ) :
    truncatedCharStep A M 𝔭 k = truncatedCharLength A M 𝔭 (k + 1) - truncatedCharLength A M 𝔭 k :=
  (rfl)

/-- Definitional case split of `TauCeti.Iwasawa.elementaryMultiplicity`. -/
theorem elementaryMultiplicity_def (𝔭 : PrimeSpectrum A) (m : ℕ) :
    elementaryMultiplicity A M 𝔭 m = match m with
      | 0 => 0 | k + 1 => truncatedCharStep A M 𝔭 k - truncatedCharStep A M 𝔭 (k + 1) := by
  cases m <;> exact (rfl)

/-- The primary elementary multiplicity at exponent `0` is `0`. -/
@[simp] theorem elementaryMultiplicity_zero (𝔭 : PrimeSpectrum A) :
    elementaryMultiplicity A M 𝔭 0 = 0 := (rfl)

/-- For `m + 1`, `elementaryMultiplicity` is the step difference at `m` minus `m + 1`. -/
@[simp] theorem elementaryMultiplicity_succ (𝔭 : PrimeSpectrum A) (m : ℕ) :
    elementaryMultiplicity A M 𝔭 (m + 1) =
      truncatedCharStep A M 𝔭 m - truncatedCharStep A M 𝔭 (m + 1) := (rfl)

/-- For `m ≠ 0`, `elementaryMultiplicity A M 𝔭 m` is `truncatedCharStep` at `m - 1` minus `m`. -/
theorem elementaryMultiplicity_of_ne_zero (𝔭 : PrimeSpectrum A) {m : ℕ} (hm : m ≠ 0) :
    elementaryMultiplicity A M 𝔭 m =
      truncatedCharStep A M 𝔭 (m - 1) - truncatedCharStep A M 𝔭 m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm; exact (rfl)

/-- The `0`-th truncated characteristic length vanishes at every prime `𝔭`. -/
@[simp] theorem truncatedCharLength_zero (𝔭 : PrimeSpectrum A) :
    truncatedCharLength A M 𝔭 0 = 0 := by
  have : Subsingleton
      (Submodule.torsion A M ⧸ ((𝔭.asIdeal ^ 0) • (⊤ : Submodule A (Submodule.torsion A M)))) := by
    rw [Submodule.Quotient.subsingleton_iff, pow_zero, one_smul]
  rw [truncatedCharLength_def, charDivisor_of_subsingleton, FunLike.coe_zero, Pi.zero_apply]

/-- Truncated characteristic length vanishes for any subsingleton module. -/
@[simp] theorem truncatedCharLength_of_subsingleton [Subsingleton M] (𝔭 : PrimeSpectrum A) (k : ℕ) :
    truncatedCharLength A M 𝔭 k = 0 := by
  rw [truncatedCharLength_def, charDivisor_of_subsingleton, FunLike.coe_zero, Pi.zero_apply]

/-- The first difference `truncatedCharStep` vanishes for any subsingleton module. -/
@[simp] theorem truncatedCharStep_of_subsingleton [Subsingleton M] (𝔭 : PrimeSpectrum A) (k : ℕ) :
    truncatedCharStep A M 𝔭 k = 0 := by simp [truncatedCharStep_def]

/-- Primary elementary multiplicity vanishes for any subsingleton module. -/
@[simp] theorem elementaryMultiplicity_of_subsingleton [Subsingleton M] (𝔭 : PrimeSpectrum A)
    (m : ℕ) : elementaryMultiplicity A M 𝔭 m = 0 := by
  cases m <;> simp [elementaryMultiplicity_succ]

/-- Truncated characteristic length vanishes at primes of height different from `1`. -/
@[simp] theorem truncatedCharLength_of_height_ne_one {𝔭 : PrimeSpectrum A}
    (h : 𝔭.asIdeal.height ≠ 1) (k : ℕ) : truncatedCharLength A M 𝔭 k = 0 :=
  charDivisor_apply_of_height_ne_one h

/-- The first difference `truncatedCharStep` vanishes at primes of height different from `1`. -/
@[simp] theorem truncatedCharStep_of_height_ne_one {𝔭 : PrimeSpectrum A} (h : 𝔭.asIdeal.height ≠ 1)
    (k : ℕ) : truncatedCharStep A M 𝔭 k = 0 := by simp [truncatedCharStep_def, h]

/-- Primary elementary multiplicity vanishes at primes of height different from `1`. -/
@[simp] theorem elementaryMultiplicity_of_height_ne_one {𝔭 : PrimeSpectrum A}
    (h : 𝔭.asIdeal.height ≠ 1) (m : ℕ) : elementaryMultiplicity A M 𝔭 m = 0 := by
  cases m <;> simp [elementaryMultiplicity_succ, h]

private noncomputable def quotSMulTopIdealCongr {P Q : Type*} [AddCommGroup P] [Module A P]
    [AddCommGroup Q] [Module A Q] (I : Ideal A) (e : P ≃ₗ[A] Q) :
    (P ⧸ (I • (⊤ : Submodule A P))) ≃ₗ[A] (Q ⧸ (I • (⊤ : Submodule A Q))) :=
  Submodule.Quotient.equiv (I • ⊤) (I • ⊤) e <| by
    rw [Submodule.map_smul'', Submodule.map_top, LinearEquiv.range]

/-- Linearly equivalent modules have equal `truncatedCharLength`. -/
theorem _root_.LinearEquiv.truncatedCharLength_eq {N : Type*} [AddCommGroup N] [Module A N]
    (e : M ≃ₗ[A] N) (𝔭 : PrimeSpectrum A) (k : ℕ) :
    truncatedCharLength A M 𝔭 k = truncatedCharLength A N 𝔭 k := by
  have hmap : (Submodule.torsion A M).map (e : M →ₗ[A] N) = Submodule.torsion A N :=
    le_antisymm (Submodule.map_le_iff_le_comap.mpr e.toLinearMap.le_comap_torsion) fun x hx ↦
      ⟨e.symm x, e.symm.toLinearMap.le_comap_torsion hx, e.apply_symm_apply x⟩
  rw [truncatedCharLength_def, truncatedCharLength_def,
    (quotSMulTopIdealCongr (𝔭.asIdeal ^ k) (e.ofSubmodules _ _ hmap)).charDivisor_eq]

/-- Linearly equivalent modules have equal `truncatedCharStep`. -/
theorem _root_.LinearEquiv.truncatedCharStep_eq {N : Type*} [AddCommGroup N] [Module A N]
    (e : M ≃ₗ[A] N) (𝔭 : PrimeSpectrum A) (k : ℕ) :
    truncatedCharStep A M 𝔭 k = truncatedCharStep A N 𝔭 k := by
  rw [truncatedCharStep_def, truncatedCharStep_def, e.truncatedCharLength_eq,
    e.truncatedCharLength_eq]

/-- Linearly equivalent modules have equal `elementaryMultiplicity`. -/
theorem _root_.LinearEquiv.elementaryMultiplicity_eq {N : Type*} [AddCommGroup N] [Module A N]
    (e : M ≃ₗ[A] N) (𝔭 : PrimeSpectrum A) (m : ℕ) :
    elementaryMultiplicity A M 𝔭 m = elementaryMultiplicity A N 𝔭 m := by
  cases m <;> simp [elementaryMultiplicity_succ, e.truncatedCharStep_eq]

/-- For torsion `M`, `truncatedCharLength A M 𝔭 k` equals `charDivisor A (M ⧸ 𝔭 ^ k • ⊤) 𝔭`. -/
theorem truncatedCharLength_eq_charDivisor_of_isTorsion (hM : Module.IsTorsion A M)
    (𝔭 : PrimeSpectrum A) (k : ℕ) :
    truncatedCharLength A M 𝔭 k =
      charDivisor A (M ⧸ ((𝔭.asIdeal ^ k) • (⊤ : Submodule A M))) 𝔭 := by
  let e := LinearEquiv.ofTop (Submodule.torsion A M)
    (eq_top_iff.mpr fun x _ ↦ (Submodule.mem_torsion_iff x).mpr (@hM x))
  rw [truncatedCharLength_def, (quotSMulTopIdealCongr (𝔭.asIdeal ^ k) e).charDivisor_eq]

/-- Passing to `Submodule.torsion A M` preserves `truncatedCharLength`. -/
@[simp] theorem truncatedCharLength_torsion (𝔭 : PrimeSpectrum A) (k : ℕ) :
    truncatedCharLength A (Submodule.torsion A M) 𝔭 k = truncatedCharLength A M 𝔭 k := by
  rw [truncatedCharLength_eq_charDivisor_of_isTorsion Submodule.torsion_isTorsion,
    truncatedCharLength_def]

/-- Passing to `Submodule.torsion A M` preserves `truncatedCharStep`. -/
@[simp] theorem truncatedCharStep_torsion (𝔭 : PrimeSpectrum A) (k : ℕ) :
    truncatedCharStep A (Submodule.torsion A M) 𝔭 k = truncatedCharStep A M 𝔭 k := by
  simp [truncatedCharStep_def]

/-- Passing to `Submodule.torsion A M` preserves `elementaryMultiplicity`. -/
@[simp] theorem elementaryMultiplicity_torsion (𝔭 : PrimeSpectrum A) (m : ℕ) :
    elementaryMultiplicity A (Submodule.torsion A M) 𝔭 m = elementaryMultiplicity A M 𝔭 m := by
  cases m <;> simp [elementaryMultiplicity_succ]

/-- Over an integral domain, every torsion-free module has zero `truncatedCharLength`. -/
@[simp] theorem truncatedCharLength_eq_zero_of_isTorsionFree [IsDomain A] [Module.IsTorsionFree A M]
    (𝔭 : PrimeSpectrum A) (k : ℕ) : truncatedCharLength A M 𝔭 k = 0 := by
  have : Subsingleton (Submodule.torsion A M) :=
    Submodule.subsingleton_iff_eq_bot.mpr
      ((Submodule.isTorsionFree_iff_torsion_eq_bot (R := A) (M := M)).mp inferInstance)
  rw [← truncatedCharLength_torsion, truncatedCharLength_of_subsingleton]

/-- Over an integral domain, every torsion-free module has zero `truncatedCharStep`. -/
@[simp] theorem truncatedCharStep_eq_zero_of_isTorsionFree [IsDomain A] [Module.IsTorsionFree A M]
    (𝔭 : PrimeSpectrum A) (k : ℕ) : truncatedCharStep A M 𝔭 k = 0 := by simp [truncatedCharStep_def]

/-- Over an integral domain, every torsion-free module has zero `elementaryMultiplicity`. -/
@[simp] theorem elementaryMultiplicity_eq_zero_of_isTorsionFree [IsDomain A]
    [Module.IsTorsionFree A M] (𝔭 : PrimeSpectrum A) (m : ℕ) :
    elementaryMultiplicity A M 𝔭 m = 0 := by
  cases m <;> simp [elementaryMultiplicity_succ]

end TruncatedDefs
section ModuloIDescent
private theorem localizedModule_mk_eq_smul {A : Type*} [CommRing A] {S : Submonoid A}
    {P : Type*} [AddCommGroup P] [Module A P] (p : P) (s : S) :
    LocalizedModule.mk p s = Localization.mk (1 : A) s • LocalizedModule.mk p 1 := by
  rw [LocalizedModule.mk_smul_mk, one_smul, mul_one]

private theorem smul_top_le_comap {A M N : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] (I : Ideal A) (f : M →ₗ[A] N) :
    (I • (⊤ : Submodule A M)) ≤ (I • (⊤ : Submodule A N)).comap f := by
  rw [← Submodule.map_le_iff_le_comap, Submodule.map_smul'']
  exact Submodule.smul_le.mpr fun _ hr _ _ ↦ Submodule.smul_mem_smul hr trivial
variable {A : Type*} [CommRing A] {M N : Type*} [AddCommGroup M] [Module A M]
  [AddCommGroup N] [Module A N]
private theorem localizedModule_map_mapQ_smul_top_bijective (S : Submonoid A) (I : Ideal A)
    {f : M →ₗ[A] N} (hf : Function.Bijective (LocalizedModule.map S f))
    (hI : (I • (⊤ : Submodule A M)) ≤ (I • (⊤ : Submodule A N)).comap f) :
    Function.Bijective
      (LocalizedModule.map S
        (Submodule.mapQ (I • (⊤ : Submodule A M)) (I • (⊤ : Submodule A N)) f hI)) := by
  let M' : Submodule A M := I • ⊤; let N' : Submodule A N := I • ⊤
  let fQ : (M ⧸ M') →ₗ[A] (N ⧸ N') := Submodule.mapQ M' N' f hI
  let ef := LinearEquiv.ofBijective (LocalizedModule.map S f) hf
  let IS := I.localized' (Localization S) S (Algebra.linearMap A (Localization S))
  have hM' : M'.localized S = IS • (⊤ : Submodule (Localization S) (LocalizedModule S M)) := by
    rw [Submodule.localized, Submodule.localized'_smul, Submodule.localized'_top]
  have hN' : N'.localized S = IS • (⊤ : Submodule (Localization S) (LocalizedModule S N)) := by
    rw [Submodule.localized, Submodule.localized'_smul, Submodule.localized'_top]
  let eqvQ := Submodule.quotEquivOfEq _ _ hM' ≪≫ₗ quotSMulTopIdealCongr IS ef ≪≫ₗ
    Submodule.quotEquivOfEq _ _ hN'.symm
  let total := (localizedQuotientEquiv S M').symm ≪≫ₗ eqvQ ≪≫ₗ localizedQuotientEquiv S N'
  suffices hmap : LocalizedModule.map S fQ = total.toLinearMap by rw [hmap]; exact total.bijective
  ext x; induction x using LocalizedModule.induction_on with
  | h q s =>
    obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective M' q
    rw [LocalizedModule.map_mk, localizedModule_mk_eq_smul (fQ (M'.mkQ m)) s,
      localizedModule_mk_eq_smul (M'.mkQ m) s, map_smul]
    congr 1
    have h1 : (localizedQuotientEquiv S M').symm (LocalizedModule.mk (M'.mkQ m) 1) =
        Submodule.Quotient.mk (LocalizedModule.mk m 1) :=
      IsLocalizedModule.linearEquiv_symm_apply S (M'.toLocalizedQuotient S)
        (LocalizedModule.mkLinearMap S (M ⧸ M')) (M'.mkQ m)
    have h2 : (localizedQuotientEquiv S N').symm (LocalizedModule.mk (N'.mkQ (f m)) 1) =
        Submodule.Quotient.mk (LocalizedModule.mk (f m) 1) :=
      IsLocalizedModule.linearEquiv_symm_apply S (N'.toLocalizedQuotient S)
        (LocalizedModule.mkLinearMap S (N ⧸ N')) (N'.mkQ (f m))
    apply (localizedQuotientEquiv S N').symm.injective
    rw [show fQ (M'.mkQ m) = N'.mkQ (f m) from rfl, h2]
    simp only [total, eqvQ, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
      LinearEquiv.symm_apply_apply, h1, Submodule.quotEquivOfEq_mk, quotSMulTopIdealCongr,
      Submodule.Quotient.equiv_apply, Submodule.mapQ_apply, ef, LinearEquiv.ofBijective_apply,
      LocalizedModule.map_mk]

/-- **Modulo-`I` descent of pseudo-isomorphisms.** Over a Noetherian ring `A`, any
pseudo-isomorphism `f : M →ₗ[A] N` with `M` finitely generated induces a pseudo-isomorphism
`(M ⧸ I • ⊤) →ₗ[A] (N ⧸ I • ⊤)`. -/
theorem IsPseudoIsomorphism.mapQ_smul_top [IsNoetherianRing A] [Module.Finite A M] (I : Ideal A)
    {f : M →ₗ[A] N} (hf : IsPseudoIsomorphism f)
    (hI : (I • (⊤ : Submodule A M)) ≤ (I • (⊤ : Submodule A N)).comap f := by
      rw [← Submodule.map_le_iff_le_comap, Submodule.map_smul'']
      exact Submodule.smul_le.mpr fun _ hr _ _ ↦ Submodule.smul_mem_smul hr trivial) :
    IsPseudoIsomorphism
      (Submodule.mapQ (I • (⊤ : Submodule A M)) (I • (⊤ : Submodule A N)) f hI) := by
  have : Module.Finite A N := hf.finite_iff.mp inferInstance
  exact .of_bijective_localizedModule_map fun 𝔮 h𝔮 ↦
    localizedModule_map_mapQ_smul_top_bijective 𝔮.asIdeal.primeCompl I
      (hf.bijective_localizedModule_map 𝔮 h𝔮) hI

/-- Over a Noetherian domain `A`, `truncatedCharLength` is invariant under pseudo-isomorphisms. -/
theorem IsPseudoIsomorphism.truncatedCharLength_eq [IsDomain A] [IsNoetherianRing A]
    [Module.Finite A M] {f : M →ₗ[A] N} (hf : IsPseudoIsomorphism f) (𝔭 : PrimeSpectrum A)
    (k : ℕ) : truncatedCharLength A M 𝔭 k = truncatedCharLength A N 𝔭 k := by
  have : Module.Finite A (Submodule.torsion A M) :=
    Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
  rw [truncatedCharLength_def, truncatedCharLength_def,
    (hf.restrict_torsion.mapQ_smul_top (𝔭.asIdeal ^ k)).charDivisor_eq]

/-- Over a Noetherian domain `A`, `truncatedCharStep` is invariant under pseudo-isomorphisms. -/
theorem IsPseudoIsomorphism.truncatedCharStep_eq [IsDomain A] [IsNoetherianRing A]
    [Module.Finite A M] {f : M →ₗ[A] N} (hf : IsPseudoIsomorphism f) (𝔭 : PrimeSpectrum A)
    (k : ℕ) : truncatedCharStep A M 𝔭 k = truncatedCharStep A N 𝔭 k := by
  rw [truncatedCharStep_def, truncatedCharStep_def, hf.truncatedCharLength_eq,
    hf.truncatedCharLength_eq]

/-- Over a Noetherian domain `A`, pseudo-isomorphisms preserve `elementaryMultiplicity`. -/
theorem IsPseudoIsomorphism.elementaryMultiplicity_eq [IsDomain A] [IsNoetherianRing A]
    [Module.Finite A M] {f : M →ₗ[A] N} (hf : IsPseudoIsomorphism f) (𝔭 : PrimeSpectrum A)
    (m : ℕ) : elementaryMultiplicity A M 𝔭 m = elementaryMultiplicity A N 𝔭 m := by
  cases m <;> simp [elementaryMultiplicity_succ, hf.truncatedCharStep_eq]

end ModuloIDescent
section EvaluationProductsGeneral
variable {A : Type*} [CommRing A] [IsNoetherianRing A]
private noncomputable def prodQuotSMulTopIdealEquiv (I : Ideal A) (P Q : Type*) [AddCommGroup P]
    [Module A P] [AddCommGroup Q] [Module A Q] :
    ((P × Q) ⧸ (I • (⊤ : Submodule A (P × Q)))) ≃ₗ[A]
      (P ⧸ (I • (⊤ : Submodule A P))) × (Q ⧸ (I • (⊤ : Submodule A Q))) := by
  let φ : P × Q →ₗ[A] (P ⧸ (I • (⊤ : Submodule A P))) × (Q ⧸ (I • (⊤ : Submodule A Q))) :=
    (I • (⊤ : Submodule A P)).mkQ.prodMap (I • (⊤ : Submodule A Q)).mkQ
  have hker : LinearMap.ker φ = I • (⊤ : Submodule A (P × Q)) := by
    ext ⟨p, q⟩; simp only [φ, LinearMap.ker_prodMap, Submodule.mem_prod, Submodule.ker_mkQ]
    refine ⟨fun ⟨hp, hq⟩ ↦ ?_, fun h ↦ ⟨smul_top_le_comap I (LinearMap.fst A P Q) h,
      smul_top_le_comap I (LinearMap.snd A P Q) h⟩⟩
    simpa using add_mem (Submodule.mem_comap.mp (smul_top_le_comap I (LinearMap.inl A P Q) hp))
      (Submodule.mem_comap.mp (smul_top_le_comap I (LinearMap.inr A P Q) hq))
  exact (Submodule.quotEquivOfEq _ _ hker).symm ≪≫ₗ LinearMap.quotKerEquivOfSurjective φ
    ((Submodule.mkQ_surjective _).prodMap (Submodule.mkQ_surjective _))

/-- Truncated characteristic length is additive on binary products of finitely generated modules
over a Noetherian ring. -/
@[simp] theorem truncatedCharLength_prod {M N : Type*} [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] [Module.Finite A M] [Module.Finite A N] (𝔭 : PrimeSpectrum A)
    (k : ℕ) :
    truncatedCharLength A (M × N) 𝔭 k =
      truncatedCharLength A M 𝔭 k + truncatedCharLength A N 𝔭 k := by
  have : Module.Finite A (Submodule.torsion A M) :=
    Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
  have : Module.Finite A (Submodule.torsion A N) :=
    Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
  let I := 𝔭.asIdeal ^ k
  let eqv := quotSMulTopIdealCongr I (TauCeti.Submodule.torsionProdEquiv A M N) ≪≫ₗ
    prodQuotSMulTopIdealEquiv I (Submodule.torsion A M) (Submodule.torsion A N)
  rw [truncatedCharLength_def, eqv.charDivisor_eq, charDivisor_prod
      (Submodule.torsion_isTorsion.of_surjective (Submodule.mkQ_surjective _))
      (Submodule.torsion_isTorsion.of_surjective (Submodule.mkQ_surjective _)),
    add_apply, truncatedCharLength_def, truncatedCharLength_def]

/-- Truncated characteristic length is additive on finite indexed products of finitely generated
modules over a Noetherian ring. -/
@[simp] theorem truncatedCharLength_pi {ι : Type*} [Fintype ι] (M : ι → Type u)
    [∀ i, AddCommGroup (M i)] [∀ i, Module A (M i)] [∀ i, Module.Finite A (M i)]
    (𝔭 : PrimeSpectrum A) (k : ℕ) :
    truncatedCharLength A (∀ i, M i) 𝔭 k = ∑ i, truncatedCharLength A (M i) 𝔭 k := by
  suffices h : ∀ (d : ℕ) (E : Fin d → Type u) [∀ i, AddCommGroup (E i)] [∀ i, Module A (E i)]
      [∀ i, Module.Finite A (E i)],
      truncatedCharLength A (∀ i, E i) 𝔭 k = ∑ i, truncatedCharLength A (E i) 𝔭 k by
    let e := (Fintype.equivFin ι).symm
    rw [← (LinearEquiv.piCongrLeft A M e).truncatedCharLength_eq, h]
    exact e.sum_comp fun i ↦ truncatedCharLength A (M i) 𝔭 k
  intro d; induction d with
  | zero => intro E _ _ _; simp
  | succ d ih => intro E _ _ _; rw [← (Fin.consLinearEquiv A E).truncatedCharLength_eq,
      truncatedCharLength_prod, ih, Fin.sum_univ_succ]

/-- Left product with `Fin r → A` preserves `truncatedCharLength` over a Noetherian domain. -/
theorem truncatedCharLength_fin_fun_prod [IsDomain A] {M : Type*} [AddCommGroup M] [Module A M]
    [Module.Finite A M] (r : ℕ) (𝔭 : PrimeSpectrum A) (k : ℕ) :
    truncatedCharLength A ((Fin r → A) × M) 𝔭 k = truncatedCharLength A M 𝔭 k := by
  rw [truncatedCharLength_prod, truncatedCharLength_eq_zero_of_isTorsionFree, zero_add]

/-- Left product with `Fin r → A` preserves `truncatedCharStep` over a Noetherian domain. -/
theorem truncatedCharStep_fin_fun_prod [IsDomain A] {M : Type*} [AddCommGroup M] [Module A M]
    [Module.Finite A M] (r : ℕ) (𝔭 : PrimeSpectrum A) (k : ℕ) :
    truncatedCharStep A ((Fin r → A) × M) 𝔭 k = truncatedCharStep A M 𝔭 k := by
  rw [truncatedCharStep_def, truncatedCharStep_def, truncatedCharLength_fin_fun_prod,
    truncatedCharLength_fin_fun_prod]

/-- Left product with `Fin r → A` preserves `elementaryMultiplicity` over a Noetherian domain. -/
theorem elementaryMultiplicity_fin_fun_prod [IsDomain A] {M : Type*} [AddCommGroup M] [Module A M]
    [Module.Finite A M] (r : ℕ) (𝔭 : PrimeSpectrum A) (m : ℕ) :
    elementaryMultiplicity A ((Fin r → A) × M) 𝔭 m = elementaryMultiplicity A M 𝔭 m := by
  cases m <;> simp [elementaryMultiplicity_succ, truncatedCharStep_fin_fun_prod]

end EvaluationProductsGeneral
section EvaluationNID
variable {A : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]
private noncomputable def quotientQuotSMulTopEquivQuotSup (J I : Ideal A) :
    ((A ⧸ J) ⧸ (I • (⊤ : Submodule A (A ⧸ J)))) ≃ₗ[A] A ⧸ (J ⊔ I) := by
  have hEq : I • (⊤ : Submodule A (A ⧸ J)) = Submodule.map J.mkQ I := by
    rw [← LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective J), ← Submodule.map_top,
      ← Submodule.map_smul'', smul_eq_mul, Ideal.mul_top]
  exact Submodule.quotEquivOfEq _ _ hEq ≪≫ₗ Submodule.quotientQuotientEquivQuotientSup J I

omit [IsNoetherianRing A] [IsIntegrallyClosed A] in
private theorem isTorsion_quotient_pow_of_height_eq_one {𝔭 : PrimeSpectrum A}
    (h𝔭 : 𝔭.asIdeal.height = 1) (n : ℕ) : Module.IsTorsion A (A ⧸ 𝔭.asIdeal ^ n) := by
  obtain ⟨x, hx𝔭, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (𝔭.asIdeal.ne_bot_of_height_eq_one h𝔭)
  exact Ideal.isTorsion_quotient_of_mem (Ideal.pow_mem_pow hx𝔭 n)
    (mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n hx0))

omit [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A] in
private theorem charDivisor_apply_quotient_eq_zero_of_height_eq_one_of_ne {𝔮 𝔭 : PrimeSpectrum A}
    (h𝔮 : 𝔮.asIdeal.height = 1) (hne : 𝔮 ≠ 𝔭) {I : Ideal A} {n : ℕ}
    (hle : 𝔮.asIdeal ^ n ≤ I) : charDivisor A (A ⧸ I) 𝔭 = 0 := by
  by_cases hht : 𝔭.asIdeal.height = 1
  · refine charDivisor_apply_eq_zero_of_notMem_support fun hmem ↦ hne ?_
    rw [Module.mem_support_iff_of_finite, Ideal.annihilator_quotient] at hmem
    have : 𝔮.asIdeal.FiniteHeight := by simp [𝔮.asIdeal.finiteHeight_iff, h𝔮]
    exact PrimeSpectrum.ext
      (𝔮.asIdeal.eq_of_le_of_height_le (𝔭.isPrime.le_of_pow_le (hle.trans hmem))
        (hht.trans h𝔮.symm).le)
  · exact charDivisor_apply_of_height_ne_one hht

/-- For height-one `𝔭`, `charDivisor A (A ⧸ 𝔭 ^ n) = n • Finsupp.single 𝔭 1`. -/
theorem charDivisor_quotient_pow_of_height_eq_one {𝔭 : PrimeSpectrum A}
    (h𝔭 : 𝔭.asIdeal.height = 1) (n : ℕ) :
    charDivisor A (A ⧸ 𝔭.asIdeal ^ n) = n • Finsupp.single 𝔭 1 := by
  ext 𝔮; by_cases h𝔮𝔭 : 𝔮 = 𝔭
  · subst h𝔮𝔭
    rw [smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one, ← Nat.cast_inj (R := ℕ∞),
      coe_charDivisor_apply (isTorsion_quotient_pow_of_height_eq_one h𝔭 n) h𝔭]
    let Aₚ := Localization.AtPrime 𝔮.asIdeal
    have := IsLocalization.AtPrime.isDiscreteValuationRing_of_height_eq_one h𝔭 Aₚ
    have := IsLocalization.linearMap_compatibleSMul 𝔮.asIdeal.primeCompl Aₚ
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible Aₚ
    have hI : (𝔮.asIdeal ^ n).localized' Aₚ 𝔮.asIdeal.primeCompl (Algebra.linearMap A Aₚ) =
        Ideal.span {ϖ ^ n} := by
      rw [Ideal.localized'_eq_map, Ideal.map_pow, Localization.AtPrime.map_eq_maximalIdeal,
        (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp hϖ, Ideal.span_singleton_pow]
    let e := (IsLocalizedModule.linearEquiv 𝔮.asIdeal.primeCompl
      ((𝔮.asIdeal ^ n).toLocalizedQuotient' Aₚ 𝔮.asIdeal.primeCompl (Algebra.linearMap A Aₚ))
      (LocalizedModule.mkLinearMap 𝔮.asIdeal.primeCompl
        (A ⧸ 𝔮.asIdeal ^ n))).symm.restrictScalars Aₚ ≪≫ₗ Submodule.quotEquivOfEq _ _ hI
    rw [e.length_eq, ← Ring.ord, Ring.ord_eq_addVal, hϖ.addVal_pow]
  · rw [smul_apply, Finsupp.single_eq_of_ne h𝔮𝔭, smul_zero]
    exact charDivisor_apply_quotient_eq_zero_of_height_eq_one_of_ne h𝔭 (Ne.symm h𝔮𝔭) le_rfl

/-- At height-one `𝔮`, `truncatedCharLength` of `A ⧸ 𝔮 ^ n` is the indicator of `min n k` at `𝔭`. -/
theorem truncatedCharLength_quotient_pow {𝔮 : PrimeSpectrum A} (h𝔮 : 𝔮.asIdeal.height = 1)
    (n : ℕ) (𝔭 : PrimeSpectrum A) (k : ℕ) :
    truncatedCharLength A (A ⧸ 𝔮.asIdeal ^ n) 𝔭 k =
      ({𝔭} : Set (PrimeSpectrum A)).indicator (fun _ ↦ min n k) 𝔮 := by
  rw [truncatedCharLength_eq_charDivisor_of_isTorsion
    (isTorsion_quotient_pow_of_height_eq_one h𝔮 n),
    (quotientQuotSMulTopEquivQuotSup (𝔮.asIdeal ^ n) (𝔭.asIdeal ^ k)).charDivisor_eq]
  by_cases h𝔮𝔭 : 𝔮 = 𝔭
  · subst h𝔮𝔭
    have hsup : 𝔮.asIdeal ^ n ⊔ 𝔮.asIdeal ^ k = 𝔮.asIdeal ^ min n k := by
      refine le_antisymm (sup_le (Ideal.pow_le_pow_right (min_le_left n k))
        (Ideal.pow_le_pow_right (min_le_right n k))) ?_
      rcases min_cases n k with ⟨hEq, -⟩ | ⟨hEq, -⟩ <;> rw [hEq]
      exacts [le_sup_left, le_sup_right]
    rw [Set.indicator_of_mem (Set.mem_singleton 𝔮),
      (Submodule.quotEquivOfEq _ _ hsup).charDivisor_eq,
      charDivisor_quotient_pow_of_height_eq_one h𝔮, smul_apply, Finsupp.single_eq_same,
      smul_eq_mul, mul_one]
  · rw [Set.indicator_of_notMem h𝔮𝔭]
    exact charDivisor_apply_quotient_eq_zero_of_height_eq_one_of_ne h𝔮 h𝔮𝔭 le_sup_left

/-- At height-one `𝔭`, the `k`-th truncated characteristic length of `A ⧸ 𝔭 ^ n` at `𝔭` is
`min n k`. -/
@[simp] theorem truncatedCharLength_quotient_pow_same {𝔭 : PrimeSpectrum A}
    (h𝔭 : 𝔭.asIdeal.height = 1) (n k : ℕ) :
    truncatedCharLength A (A ⧸ 𝔭.asIdeal ^ n) 𝔭 k = min n k := by
  rw [truncatedCharLength_quotient_pow h𝔭, Set.indicator_of_mem (Set.mem_singleton 𝔭)]

/-- At height-one `𝔮`, `truncatedCharStep` of `A ⧸ 𝔮 ^ n` indicates `𝔮 = 𝔭 ∧ k < n`. -/
theorem truncatedCharStep_quotient_pow {𝔮 : PrimeSpectrum A} (h𝔮 : 𝔮.asIdeal.height = 1) (n : ℕ)
    (𝔭 : PrimeSpectrum A) (k : ℕ) :
    truncatedCharStep A (A ⧸ 𝔮.asIdeal ^ n) 𝔭 k =
      ({q : PrimeSpectrum A × ℕ | q.1 = 𝔭 ∧ q.2 < n}).indicator 1 (𝔮, k) := by
  classical
  rw [truncatedCharStep_def, truncatedCharLength_quotient_pow h𝔮,
    truncatedCharLength_quotient_pow h𝔮, Set.indicator_apply, Set.indicator_apply,
    Set.indicator_apply]
  have hmem : (𝔮, k) ∈ {q : PrimeSpectrum A × ℕ | q.1 = 𝔭 ∧ q.2 < n} ↔ 𝔮 = 𝔭 ∧ k < n := .rfl
  rw [if_congr hmem rfl rfl]
  by_cases h𝔮𝔭 : 𝔮 = 𝔭
  · simp only [Set.mem_singleton_iff, Pi.one_apply, h𝔮𝔭, true_and, ↓reduceIte]; split_ifs <;> omega
  · simp [h𝔮𝔭]

/-- At height-one `𝔮` and `m ≠ 0`, `elementaryMultiplicity` of `A ⧸ 𝔮 ^ n` indicates `(𝔭, m)`. -/
theorem elementaryMultiplicity_quotient_pow {𝔮 : PrimeSpectrum A} (h𝔮 : 𝔮.asIdeal.height = 1)
    (n : ℕ) (𝔭 : PrimeSpectrum A) {m : ℕ} (hm : m ≠ 0) :
    elementaryMultiplicity A (A ⧸ 𝔮.asIdeal ^ n) 𝔭 m =
      ({(𝔭, m)} : Set (PrimeSpectrum A × ℕ)).indicator 1 (𝔮, n) := by
  classical
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  rw [elementaryMultiplicity_succ, truncatedCharStep_quotient_pow h𝔮,
    truncatedCharStep_quotient_pow h𝔮, Set.indicator_apply, Set.indicator_apply,
    Set.indicator_apply]
  have h₁ : (𝔮, k) ∈ {q : PrimeSpectrum A × ℕ | q.1 = 𝔭 ∧ q.2 < n} ↔ 𝔮 = 𝔭 ∧ k < n := .rfl
  have h₂ : (𝔮, k + 1) ∈ {q : PrimeSpectrum A × ℕ | q.1 = 𝔭 ∧ q.2 < n} ↔ 𝔮 = 𝔭 ∧ k + 1 < n := .rfl
  rw [if_congr h₁ rfl rfl, if_congr h₂ rfl rfl]
  by_cases h𝔮𝔭 : 𝔮 = 𝔭
  · simp only [Set.mem_singleton_iff, Prod.mk.injEq, Pi.one_apply, h𝔮𝔭, true_and]
    split_ifs <;> omega
  · simp [h𝔮𝔭]

/-- **Truncated characteristic length of a finite primary product.** -/
theorem truncatedCharLength_pi_quotient_pow {ι : Type*} [Fintype ι] {𝔮 : ι → PrimeSpectrum A}
    (h𝔮 : ∀ i, (𝔮 i).asIdeal.height = 1) (n : ι → ℕ) (𝔭 : PrimeSpectrum A) (k : ℕ) :
    truncatedCharLength A (∀ i, A ⧸ (𝔮 i).asIdeal ^ n i) 𝔭 k =
      ∑ i, ({𝔭} : Set (PrimeSpectrum A)).indicator (fun _ ↦ min (n i) k) (𝔮 i) := by
  rw [truncatedCharLength_pi]
  exact Finset.sum_congr rfl fun i _ ↦ truncatedCharLength_quotient_pow (h𝔮 i) (n i) 𝔭 k

/-- **First difference of truncated characteristic length on a finite primary product.** -/
theorem truncatedCharStep_pi_quotient_pow {ι : Type*} [Finite ι] {𝔮 : ι → PrimeSpectrum A}
    (h𝔮 : ∀ i, (𝔮 i).asIdeal.height = 1) (n : ι → ℕ) (𝔭 : PrimeSpectrum A) (k : ℕ) :
    truncatedCharStep A (∀ i, A ⧸ (𝔮 i).asIdeal ^ n i) 𝔭 k =
      Nat.card {i : ι // 𝔮 i = 𝔭 ∧ k < n i} := by
  classical
  have := Fintype.ofFinite ι; let S := Finset.univ.filter fun i : ι ↦ 𝔮 i = 𝔭
  have hsum (c : ℕ) : (∑ i, ({𝔭} : Set (PrimeSpectrum A)).indicator (fun _ ↦ min (n i) c) (𝔮 i)) =
      ∑ i ∈ S, min (n i) c :=
    (Finset.sum_congr rfl fun i _ ↦ by by_cases h : 𝔮 i = 𝔭 <;> simp [h]).trans
      (Finset.sum_filter _ _).symm
  have hsub : (∑ i ∈ S, min (n i) (k + 1)) - ∑ i ∈ S, min (n i) k =
      ∑ i ∈ S, (min (n i) (k + 1) - min (n i) k) := by
    have hadd : (∑ i ∈ S, min (n i) k) + ∑ i ∈ S, (min (n i) (k + 1) - min (n i) k) =
        ∑ i ∈ S, min (n i) (k + 1) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ Nat.add_sub_of_le (min_le_min le_rfl k.le_succ)
    omega
  rw [truncatedCharStep_def, truncatedCharLength_pi_quotient_pow h𝔮,
    truncatedCharLength_pi_quotient_pow h𝔮, hsum, hsum, hsub, Nat.card_eq_fintype_card,
    Fintype.card_of_subtype (Finset.univ.filter fun i : ι ↦ 𝔮 i = 𝔭 ∧ k < n i) (by simp)]
  have hfilter : (Finset.univ.filter fun i : ι ↦ 𝔮 i = 𝔭 ∧ k < n i) =
      S.filter (fun i ↦ k < n i) := by ext i; simp [S]
  rw [hfilter, Finset.card_filter]; refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs <;> omega

/-- **Primary elementary multiplicity on a finite primary product.** -/
theorem elementaryMultiplicity_pi_quotient_pow {ι : Type*} [Finite ι]
    {𝔮 : ι → PrimeSpectrum A} (h𝔮 : ∀ i, (𝔮 i).asIdeal.height = 1) (n : ι → ℕ)
    (𝔭 : PrimeSpectrum A) {m : ℕ} (hm : m ≠ 0) :
    elementaryMultiplicity A (∀ i, A ⧸ (𝔮 i).asIdeal ^ n i) 𝔭 m =
      Nat.card {i : ι // 𝔮 i = 𝔭 ∧ n i = m} := by
  classical
  have := Fintype.ofFinite ι; obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  rw [elementaryMultiplicity_succ, truncatedCharStep_pi_quotient_pow h𝔮,
    truncatedCharStep_pi_quotient_pow h𝔮]; simp_rw [Nat.card_eq_fintype_card]
  rw [Fintype.card_of_subtype (Finset.univ.filter fun i : ι ↦ 𝔮 i = 𝔭 ∧ k < n i) (by simp),
    Fintype.card_of_subtype (Finset.univ.filter fun i : ι ↦ 𝔮 i = 𝔭 ∧ k + 1 < n i) (by simp),
    Fintype.card_of_subtype (Finset.univ.filter fun i : ι ↦ 𝔮 i = 𝔭 ∧ n i = k + 1) (by simp)]
  have hsub : (Finset.univ.filter fun i : ι ↦ 𝔮 i = 𝔭 ∧ k + 1 < n i) ⊆
      Finset.univ.filter fun i : ι ↦ 𝔮 i = 𝔭 ∧ k < n i := fun i hi ↦ by
    rw [Finset.mem_filter] at hi ⊢; exact ⟨hi.1, hi.2.1, Nat.lt_of_succ_lt hi.2.2⟩
  rw [← Finset.card_sdiff_of_subset hsub]
  congr 1; ext i
  simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨⟨hp, hk1⟩, hk2⟩ ↦ ⟨hp, by have : ¬ (k + 1 < n i) := fun h ↦ hk2 ⟨hp, h⟩; omega⟩,
    fun ⟨hp, hEq⟩ ↦ ⟨⟨hp, by omega⟩, fun ⟨_, hk2⟩ ↦ by omega⟩⟩

/-- **Primary elementary multiplicity on `(Fin r → A) × ∀ i, A ⧸ 𝔭ᵢ ^ nᵢ`.** -/
theorem elementaryMultiplicity_fin_fun_prod_pi_quotient_pow (r : ℕ) {ι : Type*} [Finite ι]
    {𝔮 : ι → PrimeSpectrum A} (h𝔮 : ∀ i, (𝔮 i).asIdeal.height = 1) (n : ι → ℕ)
    (𝔭 : PrimeSpectrum A) {m : ℕ} (hm : m ≠ 0) :
    elementaryMultiplicity A ((Fin r → A) × ∀ i, A ⧸ (𝔮 i).asIdeal ^ n i) 𝔭 m =
      Nat.card {i : ι // 𝔮 i = 𝔭 ∧ n i = m} := by
  have := Fintype.ofFinite ι
  exact (elementaryMultiplicity_fin_fun_prod r 𝔭 m).trans
    (elementaryMultiplicity_pi_quotient_pow h𝔮 n 𝔭 hm)

end EvaluationNID
section UniquenessNID
private theorem multiset_map_univ_eq_and_exists_equiv {ι₁ ι₂ α : Type*} [Fintype ι₁] [Fintype ι₂]
    {g₁ : ι₁ → α} {g₂ : ι₂ → α}
    (hcard : ∀ a, Nat.card {i : ι₁ // g₁ i = a} = Nat.card {j : ι₂ // g₂ j = a}) :
    Finset.univ.val.map g₁ = Finset.univ.val.map g₂ ∧ ∃ σ : ι₁ ≃ ι₂, ∀ i, g₁ i = g₂ (σ i) := by
  classical
  have hfib (a : α) : Fintype.card {i : ι₁ // g₁ i = a} = Fintype.card {j : ι₂ // g₂ j = a} := by
    simpa only [Nat.card_eq_fintype_card] using hcard a
  let σ : ι₁ ≃ ι₂ := Equiv.ofFiberEquiv fun a ↦ Fintype.equivOfCardEq (hfib a)
  have hσ (i : ι₁) : g₁ i = g₂ (σ i) := (Equiv.ofFiberEquiv_map _ i).symm
  have huniv : (Finset.univ : Finset ι₂).val = Finset.univ.val.map σ := by simp
  exact ⟨by rw [huniv, Multiset.map_map]; exact Multiset.map_congr rfl fun i _ ↦ hσ i, σ, hσ⟩

/-- **Uniqueness of elementary decompositions over Noetherian integrally closed domains.** -/
theorem uniqueness_isPseudoIsomorphism_prod_pi_quotient_pow {A : Type*} [CommRing A] [IsDomain A]
    [IsNoetherianRing A] [IsIntegrallyClosed A] {M : Type*} [AddCommGroup M] [Module A M]
    {r₁ r₂ : ℕ} {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {𝔭₁ : ι₁ → PrimeSpectrum A} {n₁ : ι₁ → ℕ} {𝔭₂ : ι₂ → PrimeSpectrum A} {n₂ : ι₂ → ℕ}
    (h₁ : ∀ i, (𝔭₁ i).asIdeal.height = 1 ∧ n₁ i ≠ 0)
    (h₂ : ∀ j, (𝔭₂ j).asIdeal.height = 1 ∧ n₂ j ≠ 0)
    {f₁ : M →ₗ[A] (Fin r₁ → A) × ∀ i, A ⧸ (𝔭₁ i).asIdeal ^ n₁ i} (hf₁ : IsPseudoIsomorphism f₁)
    {f₂ : M →ₗ[A] (Fin r₂ → A) × ∀ j, A ⧸ (𝔭₂ j).asIdeal ^ n₂ j} (hf₂ : IsPseudoIsomorphism f₂) :
    r₁ = r₂ ∧
      Finset.univ.val.map (fun i ↦ (𝔭₁ i, n₁ i)) = Finset.univ.val.map (fun j ↦ (𝔭₂ j, n₂ j)) ∧
      ∃ σ : ι₁ ≃ ι₂, ∀ i, 𝔭₁ i = 𝔭₂ (σ i) ∧ n₁ i = n₂ (σ i) := by
  classical
  have : Module.Finite A M := hf₁.finite_iff.mpr inferInstance
  have hT₁ : Module.IsTorsion A (∀ i, A ⧸ (𝔭₁ i).asIdeal ^ n₁ i) :=
    isTorsion_pi_of_forall fun i ↦ isTorsion_quotient_pow_of_height_eq_one (h₁ i).1 (n₁ i)
  have hT₂ : Module.IsTorsion A (∀ j, A ⧸ (𝔭₂ j).asIdeal ^ n₂ j) :=
    isTorsion_pi_of_forall fun j ↦ isTorsion_quotient_pow_of_height_eq_one (h₂ j).1 (n₂ j)
  have hr : r₁ = r₂ := by
    rw [← torsionFreeRank_fin_fun_prod_of_isTorsion r₁ hT₁, ← hf₁.torsionFreeRank_eq,
      hf₂.torsionFreeRank_eq, torsionFreeRank_fin_fun_prod_of_isTorsion r₂ hT₂]
  obtain ⟨hms, σ, hσ⟩ := multiset_map_univ_eq_and_exists_equiv
    (g₁ := fun i ↦ (𝔭₁ i, n₁ i)) (g₂ := fun j ↦ (𝔭₂ j, n₂ j)) fun ⟨𝔭, m⟩ ↦ by
      rcases eq_or_ne m 0 with rfl | hm
      · have he₁ : ∀ i, ¬ (𝔭₁ i, n₁ i) = (𝔭, 0) := fun i hEq ↦ (h₁ i).2 (Prod.mk.inj hEq).2
        have he₂ : ∀ j, ¬ (𝔭₂ j, n₂ j) = (𝔭, 0) := fun j hEq ↦ (h₂ j).2 (Prod.mk.inj hEq).2
        simp [he₁, he₂]
      · simp_rw [Prod.mk.injEq]
        rw [← elementaryMultiplicity_fin_fun_prod_pi_quotient_pow r₁ (fun i ↦ (h₁ i).1) n₁ 𝔭 hm,
          ← elementaryMultiplicity_fin_fun_prod_pi_quotient_pow r₂ (fun j ↦ (h₂ j).1) n₂ 𝔭 hm,
          ← hf₁.elementaryMultiplicity_eq 𝔭 m, hf₂.elementaryMultiplicity_eq 𝔭 m]
  exact ⟨hr, hms, σ, fun i ↦ Prod.mk.inj (hσ i)⟩

/-- **Uniqueness of torsion primary decompositions over Noetherian integrally closed domains.** -/
theorem uniqueness_isPseudoIsomorphism_pi_quotient_pow {A : Type*} [CommRing A] [IsDomain A]
    [IsNoetherianRing A] [IsIntegrallyClosed A] {M : Type*} [AddCommGroup M] [Module A M]
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {𝔭₁ : ι₁ → PrimeSpectrum A} {n₁ : ι₁ → ℕ} {𝔭₂ : ι₂ → PrimeSpectrum A} {n₂ : ι₂ → ℕ}
    (h₁ : ∀ i, (𝔭₁ i).asIdeal.height = 1 ∧ n₁ i ≠ 0)
    (h₂ : ∀ j, (𝔭₂ j).asIdeal.height = 1 ∧ n₂ j ≠ 0)
    {f₁ : M →ₗ[A] ∀ i, A ⧸ (𝔭₁ i).asIdeal ^ n₁ i} (hf₁ : IsPseudoIsomorphism f₁)
    {f₂ : M →ₗ[A] ∀ j, A ⧸ (𝔭₂ j).asIdeal ^ n₂ j} (hf₂ : IsPseudoIsomorphism f₂) :
    Finset.univ.val.map (fun i ↦ (𝔭₁ i, n₁ i)) = Finset.univ.val.map (fun j ↦ (𝔭₂ j, n₂ j)) ∧
      ∃ σ : ι₁ ≃ ι₂, ∀ i, 𝔭₁ i = 𝔭₂ (σ i) ∧ n₁ i = n₂ (σ i) := by
  have hbij₁ : Function.Bijective (LinearMap.inr A (Fin 0 → A) (∀ i, A ⧸ (𝔭₁ i).asIdeal ^ n₁ i)) :=
    ⟨LinearMap.inr_injective, fun x ↦ ⟨x.2, Prod.ext (Subsingleton.elim _ _) rfl⟩⟩
  have hbij₂ : Function.Bijective (LinearMap.inr A (Fin 0 → A) (∀ j, A ⧸ (𝔭₂ j).asIdeal ^ n₂ j)) :=
    ⟨LinearMap.inr_injective, fun x ↦ ⟨x.2, Prod.ext (Subsingleton.elim _ _) rfl⟩⟩
  exact (uniqueness_isPseudoIsomorphism_prod_pi_quotient_pow h₁ h₂
    ((IsPseudoIsomorphism.of_bijective hbij₁).comp hf₁)
    ((IsPseudoIsomorphism.of_bijective hbij₂).comp hf₂)).2

end UniquenessNID
section UniquenessElementary
private theorem sum_equiv_split {a₁ b₁ a₂ b₂ : ℕ} (σ : Fin a₁ ⊕ Fin b₁ ≃ Fin a₂ ⊕ Fin b₂)
    (hL : ∀ i j, σ (.inl i) ≠ .inr j) (hR : ∀ j i, σ (.inr j) ≠ .inl i) :
    ∃ (σV : Fin a₁ ≃ Fin a₂) (σH : Fin b₁ ≃ Fin b₂),
      (∀ i, σ (.inl i) = .inl (σV i)) ∧ ∀ j, σ (.inr j) = .inr (σH j) := by
  have hinl₁ (i : Fin a₁) : ∃ i' : Fin a₂, σ (.inl i) = .inl i' := by
    rcases h : σ (.inl i) with i' | j'; exacts [⟨i', rfl⟩, (hL i j' h).elim]
  have hinl₂ (i' : Fin a₂) : ∃ i : Fin a₁, σ.symm (.inl i') = .inl i := by
    rcases h : σ.symm (.inl i') with i | j
    exacts [⟨i, rfl⟩, (hR j i' (σ.symm_apply_eq.mp h).symm).elim]
  have hinr₁ (j : Fin b₁) : ∃ j' : Fin b₂, σ (.inr j) = .inr j' := by
    rcases h : σ (.inr j) with i' | j'; exacts [(hR j i' h).elim, ⟨j', rfl⟩]
  have hinr₂ (j' : Fin b₂) : ∃ j : Fin b₁, σ.symm (.inr j') = .inr j := by
    rcases h : σ.symm (.inr j') with i | j
    exacts [(hL i j' (σ.symm_apply_eq.mp h).symm).elim, ⟨j, rfl⟩]
  choose fV hfV using hinl₁; choose gV hgV using hinl₂
  choose fH hfH using hinr₁; choose gH hgH using hinr₂
  exact ⟨⟨fV, gV, fun i ↦ Sum.inl_injective (by rw [← hgV, ← hfV, σ.symm_apply_apply]),
      fun i' ↦ Sum.inl_injective (by rw [← hfV, ← hgV, σ.apply_symm_apply])⟩,
    ⟨fH, gH, fun j ↦ Sum.inr_injective (by rw [← hgH, ← hfH, σ.symm_apply_apply]),
      fun j' ↦ Sum.inr_injective (by rw [← hfH, ← hgH, σ.apply_symm_apply])⟩,
    hfV, hfH⟩

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (maximalIdeal O) O]
private noncomputable def horizontalPrime {F : O[X]} (hF : F.IsDistinguishedAt (maximalIdeal O))
    (hirr : Irreducible F) : PrimeSpectrum O⟦X⟧ :=
  have hF' : Prime (F : O⟦X⟧) := hF.prime_coe_iff.mpr hirr.prime
  ⟨Ideal.span {(F : O⟦X⟧)}, (Ideal.span_singleton_prime hF'.ne_zero).mpr hF'⟩

private theorem horizontalPrime_asIdeal {F : O[X]} (hF : F.IsDistinguishedAt (maximalIdeal O))
    (hirr : Irreducible F) : (horizontalPrime hF hirr).asIdeal = Ideal.span {(F : O⟦X⟧)} := rfl

private theorem height_horizontalPrime {F : O[X]} (hF : F.IsDistinguishedAt (maximalIdeal O))
    (hirr : Irreducible F) : (horizontalPrime hF hirr).asIdeal.height = 1 := by
  have hF' : Prime (F : O⟦X⟧) := hF.prime_coe_iff.mpr hirr.prime
  exact Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_of_ne_zero hF'.ne_zero) hF'.not_isUnit

private theorem horizontalPrime_ne_verticalPrime {F : O[X]}
    (hF : F.IsDistinguishedAt (maximalIdeal O)) (hirr : Irreducible F) :
    horizontalPrime hF hirr ≠ verticalPrime O := fun h ↦
  coe_notMem_verticalPrime_of_monic hF.monic
    (congrArg PrimeSpectrum.asIdeal h ▸ Ideal.mem_span_singleton_self (F : O⟦X⟧))

private noncomputable def elementaryToSumPiEquiv {ϖ : O} (hϖ : Irreducible ϖ) (r : ℕ) {a b : ℕ}
    (m : Fin a → ℕ) {F : Fin b → O[X]} (n : Fin b → ℕ)
    (hF : ∀ j, (F j).IsDistinguishedAt (maximalIdeal O) ∧ Irreducible (F j) ∧ n j ≠ 0) :
    Elementary O ϖ r m F n ≃ₗ[O⟦X⟧]
      (Fin r → O⟦X⟧) × ∀ s : Fin a ⊕ Fin b,
        O⟦X⟧ ⧸ (Sum.elim (fun _ ↦ verticalPrime O)
          (fun j ↦ horizontalPrime (hF j).1 (hF j).2.1) s).asIdeal ^ Sum.elim m n s := by
  let eVert := LinearEquiv.piCongrRight fun i : Fin a ↦ Submodule.quotEquivOfEq
    (Ideal.span {C (ϖ ^ m i)}) ((verticalPrime O).asIdeal ^ m i)
    (by rw [verticalPrime_asIdeal_eq_span hϖ, Ideal.span_singleton_pow, map_pow])
  let eHor := LinearEquiv.piCongrRight fun j : Fin b ↦ Submodule.quotEquivOfEq
    (Ideal.span {((F j ^ n j : O[X]) : O⟦X⟧)})
    ((horizontalPrime (hF j).1 (hF j).2.1).asIdeal ^ n j)
    (by rw [horizontalPrime_asIdeal, Ideal.span_singleton_pow, Polynomial.coe_pow])
  let eSum : ((∀ i : Fin a, O⟦X⟧ ⧸ (verticalPrime O).asIdeal ^ m i) ×
      ∀ j : Fin b, O⟦X⟧ ⧸ (horizontalPrime (hF j).1 (hF j).2.1).asIdeal ^ n j) ≃ₗ[O⟦X⟧]
      ∀ s : Fin a ⊕ Fin b, O⟦X⟧ ⧸ (Sum.elim (fun _ ↦ verticalPrime O)
        (fun j ↦ horizontalPrime (hF j).1 (hF j).2.1) s).asIdeal ^ Sum.elim m n s :=
    { (Equiv.sumPiEquivProdPi _).symm with
      map_add' := fun _ _ ↦ by ext (_ | _) <;> rfl, map_smul' := fun _ _ ↦ by ext (_ | _) <;> rfl }
  exact (LinearEquiv.refl O⟦X⟧ (Fin r → O⟦X⟧)).prodCongr ((eVert.prodCongr eHor) ≪≫ₗ eSum)

/-- **Uniqueness of elementary decompositions over `O⟦X⟧`.** -/
theorem uniqueness_isPseudoIsomorphism_elementary {M : Type*} [AddCommGroup M] [Module O⟦X⟧ M]
    {ϖ : O} (hϖ : Irreducible ϖ) {r₁ r₂ a₁ a₂ b₁ b₂ : ℕ}
    {m₁ : Fin a₁ → ℕ} {m₂ : Fin a₂ → ℕ} {F₁ : Fin b₁ → O[X]} {F₂ : Fin b₂ → O[X]}
    {n₁ : Fin b₁ → ℕ} {n₂ : Fin b₂ → ℕ}
    (hm₁ : ∀ i, m₁ i ≠ 0) (hm₂ : ∀ i, m₂ i ≠ 0)
    (hF₁ : ∀ j, (F₁ j).IsDistinguishedAt (maximalIdeal O) ∧ Irreducible (F₁ j) ∧ n₁ j ≠ 0)
    (hF₂ : ∀ j, (F₂ j).IsDistinguishedAt (maximalIdeal O) ∧ Irreducible (F₂ j) ∧ n₂ j ≠ 0)
    {f₁ : M →ₗ[O⟦X⟧] Elementary O ϖ r₁ m₁ F₁ n₁} (hf₁ : IsPseudoIsomorphism f₁)
    {f₂ : M →ₗ[O⟦X⟧] Elementary O ϖ r₂ m₂ F₂ n₂} (hf₂ : IsPseudoIsomorphism f₂) :
    r₁ = r₂ ∧
      a₁ = a₂ ∧ Finset.univ.val.map m₁ = Finset.univ.val.map m₂ ∧
      b₁ = b₂ ∧
      Finset.univ.val.map (fun j ↦ (F₁ j, n₁ j)) = Finset.univ.val.map (fun j ↦ (F₂ j, n₂ j)) ∧
      (∃ σV : Fin a₁ ≃ Fin a₂, ∀ i, m₁ i = m₂ (σV i)) ∧
      ∃ σH : Fin b₁ ≃ Fin b₂, ∀ j, F₁ j = F₂ (σH j) ∧ n₁ j = n₂ (σH j) := by
  have := TauCeti.IsRegularLocalRing.uniqueFactorizationMonoid (R := O⟦X⟧)
  let 𝔭₁ : Fin a₁ ⊕ Fin b₁ → PrimeSpectrum O⟦X⟧ :=
    Sum.elim (fun _ ↦ verticalPrime O) fun j ↦ horizontalPrime (hF₁ j).1 (hF₁ j).2.1
  let 𝔭₂ : Fin a₂ ⊕ Fin b₂ → PrimeSpectrum O⟦X⟧ :=
    Sum.elim (fun _ ↦ verticalPrime O) fun j ↦ horizontalPrime (hF₂ j).1 (hF₂ j).2.1
  have h₁ : ∀ s, (𝔭₁ s).asIdeal.height = 1 ∧ Sum.elim m₁ n₁ s ≠ 0
    | .inl i => ⟨height_verticalPrime, hm₁ i⟩
    | .inr j => ⟨height_horizontalPrime (hF₁ j).1 (hF₁ j).2.1, (hF₁ j).2.2⟩
  have h₂ : ∀ s, (𝔭₂ s).asIdeal.height = 1 ∧ Sum.elim m₂ n₂ s ≠ 0
    | .inl i => ⟨height_verticalPrime, hm₂ i⟩
    | .inr j => ⟨height_horizontalPrime (hF₂ j).1 (hF₂ j).2.1, (hF₂ j).2.2⟩
  let e₁ := elementaryToSumPiEquiv hϖ r₁ m₁ n₁ hF₁
  let e₂ := elementaryToSumPiEquiv hϖ r₂ m₂ n₂ hF₂
  obtain ⟨hr, -, σ, hσ⟩ := uniqueness_isPseudoIsomorphism_prod_pi_quotient_pow h₁ h₂
    ((IsPseudoIsomorphism.of_bijective e₁.bijective).comp hf₁)
    ((IsPseudoIsomorphism.of_bijective e₂.bijective).comp hf₂)
  obtain ⟨σV, σH, hfV, hfH⟩ := sum_equiv_split σ
    (fun i j' h ↦ horizontalPrime_ne_verticalPrime (hF₂ j').1 (hF₂ j').2.1
      (by have hp := (hσ (.inl i)).1; rw [h] at hp; exact hp.symm))
    (fun j i' h ↦ horizontalPrime_ne_verticalPrime (hF₁ j).1 (hF₁ j).2.1
      (by have hp := (hσ (.inr j)).1; rw [h] at hp; exact hp))
  have hσV (i : Fin a₁) : m₁ i = m₂ (σV i) := by simpa [hfV i] using (hσ (.inl i)).2
  have hσH (j : Fin b₁) : F₁ j = F₂ (σH j) ∧ n₁ j = n₂ (σH j) := by
    obtain ⟨hp, he⟩ := hσ (.inr j); rw [hfH j] at hp he
    have hd := congrArg PrimeSpectrum.distinguishedGenerator hp
    rw [PrimeSpectrum.distinguishedGenerator_eq (hF₁ j).1 rfl,
      PrimeSpectrum.distinguishedGenerator_eq (hF₂ (σH j)).1 rfl] at hd
    exact ⟨hd, he⟩
  have hmsV : Finset.univ.val.map m₁ = Finset.univ.val.map m₂ := by
    rw [show (Finset.univ : Finset (Fin a₂)).val = Finset.univ.val.map σV by simp, Multiset.map_map]
    exact Multiset.map_congr rfl fun i _ ↦ hσV i
  have hmsH : Finset.univ.val.map (fun j ↦ (F₁ j, n₁ j)) =
      Finset.univ.val.map (fun j ↦ (F₂ j, n₂ j)) := by
    rw [show (Finset.univ : Finset (Fin b₂)).val = Finset.univ.val.map σH by simp, Multiset.map_map]
    exact Multiset.map_congr rfl fun j _ ↦ Prod.ext (hσH j).1 (hσH j).2
  exact ⟨hr, by simpa using Fintype.card_congr σV, hmsV, by simpa using Fintype.card_congr σH,
    hmsH, ⟨σV, hσV⟩, ⟨σH, hσH⟩⟩

end UniquenessElementary
section SeparationWitnesses
private theorem sq_vs_prod_invariants {A : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A]
    [UniqueFactorizationMonoid A] {x : A} (hx : Prime x) :
    torsionFreeRank A (A ⧸ Ideal.span {x ^ 2}) = 0 ∧
      torsionFreeRank A ((A ⧸ Ideal.span {x}) × (A ⧸ Ideal.span {x})) = 0 ∧
      charIdeal A (A ⧸ Ideal.span {x ^ 2}) = Ideal.span {x ^ 2} ∧
      charIdeal A ((A ⧸ Ideal.span {x}) × (A ⧸ Ideal.span {x})) = Ideal.span {x ^ 2} ∧
      (∀ f : (A ⧸ Ideal.span {x ^ 2}) →ₗ[A] (A ⧸ Ideal.span {x}) × (A ⧸ Ideal.span {x}),
        ¬ IsPseudoIsomorphism f) ∧
      ∀ g : (A ⧸ Ideal.span {x}) × (A ⧸ Ideal.span {x}) →ₗ[A] (A ⧸ Ideal.span {x ^ 2}),
        ¬ IsPseudoIsomorphism g := by
  classical
  have hx0 := hx.ne_zero; have hx20 := pow_ne_zero 2 hx0
  have hT_blk := Ideal.isTorsion_quotient_of_mem (Ideal.mem_span_singleton_self x)
    (mem_nonZeroDivisors_of_ne_zero hx0)
  have hT₁ := Ideal.isTorsion_quotient_of_mem (Ideal.mem_span_singleton_self (x ^ 2))
    (mem_nonZeroDivisors_of_ne_zero hx20)
  have hT₂ := hT_blk.prod hT_blk
  have hchar₂ : charIdeal A ((A ⧸ Ideal.span {x}) × (A ⧸ Ideal.span {x})) =
      Ideal.span {x ^ 2} := by
    rw [charIdeal_eq_mul_of_exact hT₂ .inl_snd LinearMap.inl_injective LinearMap.snd_surjective,
      charIdeal_quotient_span_singleton hx0, Ideal.span_singleton_mul_span_singleton, ← sq]
  let 𝔭 : PrimeSpectrum A := ⟨Ideal.span {x}, (Ideal.span_singleton_prime hx0).mpr hx⟩
  have h𝔭 : 𝔭.asIdeal.height = 1 :=
    Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero hx0) hx.not_isUnit
  have hν₁ : elementaryMultiplicity A (A ⧸ Ideal.span {x ^ 2}) 𝔭 2 = 1 := by
    rw [(Submodule.quotEquivOfEq _ _ (Ideal.span_singleton_pow x 2).symm).elementaryMultiplicity_eq,
      elementaryMultiplicity_quotient_pow h𝔭 2 𝔭 (by norm_num)]; simp
  have hν₂ : elementaryMultiplicity A ((A ⧸ Ideal.span {x}) × (A ⧸ Ideal.span {x})) 𝔭 2 = 0 := by
    have hEq₁ : Ideal.span {x} = 𝔭.asIdeal ^ 1 := (pow_one 𝔭.asIdeal).symm
    have hstep (k : ℕ) : truncatedCharStep A ((A ⧸ Ideal.span {x}) × (A ⧸ Ideal.span {x})) 𝔭 k =
        if k < 1 then 2 else 0 := by
      rw [truncatedCharStep_def, truncatedCharLength_prod, truncatedCharLength_prod]
      simp_rw [(Submodule.quotEquivOfEq _ _ hEq₁).truncatedCharLength_eq,
        truncatedCharLength_quotient_pow_same h𝔭]; split_ifs <;> omega
    rw [elementaryMultiplicity_succ, hstep 1, hstep 2]; norm_num
  refine ⟨hT₁.torsionFreeRank_eq_zero, hT₂.torsionFreeRank_eq_zero,
    charIdeal_quotient_span_singleton hx20, hchar₂, fun f hf ↦ ?_, fun g hg ↦ ?_⟩
  · have h := hf.elementaryMultiplicity_eq 𝔭 2; omega
  · have h := hg.elementaryMultiplicity_eq 𝔭 2; omega

/-- **Vertical coarse-invariant separation over `ℤ_[p]⟦X⟧`.** -/
theorem coarse_invariants_eq_not_isPseudoIsomorphism_C_p_sq (p : ℕ) [Fact p.Prime] :
    let M₁ := ℤ_[p]⟦X⟧ ⧸ Ideal.span {C ((p : ℤ_[p]) ^ 2)}
    let M₂ := (ℤ_[p]⟦X⟧ ⧸ Ideal.span {C (p : ℤ_[p])}) × (ℤ_[p]⟦X⟧ ⧸ Ideal.span {C (p : ℤ_[p])})
    torsionFreeRank ℤ_[p]⟦X⟧ M₁ = 0 ∧ torsionFreeRank ℤ_[p]⟦X⟧ M₂ = 0 ∧
      muInvariant ℤ_[p] M₁ = 2 ∧ muInvariant ℤ_[p] M₂ = 2 ∧
      lambdaInvariant ℤ_[p] M₁ = 0 ∧ lambdaInvariant ℤ_[p] M₂ = 0 ∧
      charPoly ℤ_[p] M₁ = 1 ∧ charPoly ℤ_[p] M₂ = 1 ∧
      charIdeal ℤ_[p]⟦X⟧ M₁ = Ideal.span {C ((p : ℤ_[p]) ^ 2)} ∧
      charIdeal ℤ_[p]⟦X⟧ M₂ = Ideal.span {C ((p : ℤ_[p]) ^ 2)} ∧
      (∀ f : M₁ →ₗ[ℤ_[p]⟦X⟧] M₂, ¬ IsPseudoIsomorphism f) ∧
      ∀ g : M₂ →ₗ[ℤ_[p]⟦X⟧] M₁, ¬ IsPseudoIsomorphism g := by
  intro M₁ M₂
  have := TauCeti.IsRegularLocalRing.uniqueFactorizationMonoid (R := ℤ_[p]⟦X⟧)
  have hϖ : Irreducible (p : ℤ_[p]) := PadicInt.irreducible_p
  have hp1 : C ((p : ℤ_[p]) ^ 1) = C (p : ℤ_[p]) := by rw [pow_one]
  have hmu_blk := hp1 ▸ muInvariant_quotient_span_C_pow hϖ 1
  have hlam_blk := hp1 ▸ lambdaInvariant_quotient_span_C_pow hϖ 1
  have hP_blk := hp1 ▸ charPoly_quotient_span_C_pow hϖ 1
  obtain ⟨hr₁, hr₂, hc₁, hc₂, hnf, hng⟩ := sq_vs_prod_invariants (prime_C_iff.mpr hϖ.prime)
  rw [← map_pow] at hr₁ hc₁ hc₂ hnf hng
  exact ⟨hr₁, hr₂, muInvariant_quotient_span_C_pow hϖ 2, by rw [muInvariant_prod, hmu_blk],
    lambdaInvariant_quotient_span_C_pow hϖ 2, by rw [lambdaInvariant_prod, hlam_blk, add_zero],
    charPoly_quotient_span_C_pow hϖ 2, by rw [charPoly_prod, hP_blk, mul_one],
    hc₁, hc₂, hnf, hng⟩

/-- **Horizontal coarse-invariant separation over `ℤ_[p]⟦X⟧`.** -/
theorem coarse_invariants_eq_not_isPseudoIsomorphism_X_sq (p : ℕ) [Fact p.Prime] :
    let N₁ := ℤ_[p]⟦X⟧ ⧸ Ideal.span {(X : ℤ_[p]⟦X⟧) ^ 2}
    let N₂ := (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(X : ℤ_[p]⟦X⟧)}) × (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(X : ℤ_[p]⟦X⟧)})
    torsionFreeRank ℤ_[p]⟦X⟧ N₁ = 0 ∧ torsionFreeRank ℤ_[p]⟦X⟧ N₂ = 0 ∧
      muInvariant ℤ_[p] N₁ = 0 ∧ muInvariant ℤ_[p] N₂ = 0 ∧
      lambdaInvariant ℤ_[p] N₁ = 2 ∧ lambdaInvariant ℤ_[p] N₂ = 2 ∧
      charPoly ℤ_[p] N₁ = Polynomial.X ^ 2 ∧ charPoly ℤ_[p] N₂ = Polynomial.X ^ 2 ∧
      charIdeal ℤ_[p]⟦X⟧ N₁ = Ideal.span {(X : ℤ_[p]⟦X⟧) ^ 2} ∧
      charIdeal ℤ_[p]⟦X⟧ N₂ = Ideal.span {(X : ℤ_[p]⟦X⟧) ^ 2} ∧
      (∀ f : N₁ →ₗ[ℤ_[p]⟦X⟧] N₂, ¬ IsPseudoIsomorphism f) ∧
      ∀ g : N₂ →ₗ[ℤ_[p]⟦X⟧] N₁, ¬ IsPseudoIsomorphism g := by
  intro N₁ N₂
  have := TauCeti.IsRegularLocalRing.uniqueFactorizationMonoid (R := ℤ_[p]⟦X⟧)
  have hX_dist : (Polynomial.X : ℤ_[p][X]).IsDistinguishedAt (maximalIdeal ℤ_[p]) :=
    ⟨⟨fun {k} hk ↦ by rw [Polynomial.natDegree_X] at hk; obtain rfl : k = 0 := by omega
                      simp⟩, Polynomial.monic_X⟩
  have hX_irr : Irreducible (Polynomial.X : ℤ_[p][X]) := Polynomial.irreducible_X
  have hX_prime : Prime (X : ℤ_[p]⟦X⟧) := by
    simpa only [Polynomial.coe_X] using hX_dist.prime_coe_iff.mpr hX_irr.prime
  have hX_notMem : (X : ℤ_[p]⟦X⟧) ∉ (verticalPrime ℤ_[p]).asIdeal := fun h ↦ by
    simpa using mem_verticalPrime_iff.mp h 1
  have hmu₁ : muInvariant ℤ_[p] N₁ = 0 := muInvariant_quotient_eq_zero fun h ↦
    hX_notMem ((verticalPrime ℤ_[p]).isPrime.mem_of_pow_mem 2 (h (Ideal.mem_span_singleton_self _)))
  have hmu_blk : muInvariant ℤ_[p] (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(X : ℤ_[p]⟦X⟧)}) = 0 :=
    muInvariant_quotient_eq_zero fun h ↦ hX_notMem (h (Ideal.mem_span_singleton_self _))
  have hcoe₁ : (((Polynomial.X ^ 1 : ℤ_[p][X]) : ℤ_[p]⟦X⟧)) = X := by simp
  have hcoe₂ : (((Polynomial.X ^ 2 : ℤ_[p][X]) : ℤ_[p]⟦X⟧)) = X ^ 2 := by simp
  have hP₁ := hcoe₂ ▸ charPoly_quotient_span_pow hX_dist hX_irr 2
  have hP_blk : charPoly ℤ_[p] (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(X : ℤ_[p]⟦X⟧)}) = Polynomial.X := by
    have h := hcoe₁ ▸ charPoly_quotient_span_pow hX_dist hX_irr 1; rwa [pow_one] at h
  have hlam₁ : lambdaInvariant ℤ_[p] N₁ = 2 := by
    have h := hcoe₂ ▸ lambdaInvariant_quotient_span_pow hX_dist hX_irr 2
    simpa [Polynomial.natDegree_X] using h
  have hlam_blk : lambdaInvariant ℤ_[p] (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(X : ℤ_[p]⟦X⟧)}) = 1 := by
    have h := hcoe₁ ▸ lambdaInvariant_quotient_span_pow hX_dist hX_irr 1
    simpa [Polynomial.natDegree_X] using h
  obtain ⟨hr₁, hr₂, hc₁, hc₂, hnf, hng⟩ := sq_vs_prod_invariants hX_prime
  exact ⟨hr₁, hr₂, hmu₁, by rw [muInvariant_prod, hmu_blk, add_zero],
    hlam₁, by rw [lambdaInvariant_prod, hlam_blk],
    hP₁, by rw [charPoly_prod, hP_blk, ← sq], hc₁, hc₂, hnf, hng⟩

end SeparationWitnesses
end TauCeti.Iwasawa
