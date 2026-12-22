module

public import PaperLib.RingTheory.Ideal.MultiplicationModule.Basic

import PaperLib.RingTheory.Ideal.MultiplicationModule.LocalGlobal
import Mathlib.RingTheory.DedekindDomain.Ideal.Basic
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Int.Basic

/-!
# Minimal Primes, Mott's Theorem, the Alsuraiheed--Bavula Decomposition, and Module Classification

This module determines the global structure of commutative multiplication rings with finitely many
minimal prime ideals and classifies all multiplication modules over commutative local rings and
Dedekind domains:

1. **Dichotomy for local multiplication rings and multiplication domains**:
   - Over a commutative local multiplication ring $(A, \mathfrak{m})$, every nonzero ideal has the
     form $\mathfrak{m}^k$ (`IsMultiplicationRing.exists_eq_maximalIdeal_pow_of_ne_bot`), splitting
     into an exclusive dichotomy (`IsMultiplicationRing.local_dichotomy`): either $\mathfrak{m}$ is
     not nilpotent and $A$ is a Dedekind domain (and principal ideal domain) with
     $\mathrm{Min}(A) = \{\bot\}$, or $\mathfrak{m}$ is nilpotent and $A$ is an Artinian local
     principal ideal ring with unique prime ideal $\mathfrak{m}$ and
     $\mathrm{Min}(A) = \{\mathfrak{m}\}$. In both cases $A$ has a unique minimal prime ideal
     (`IsMultiplicationRing.existsUnique_mem_minimalPrimes_of_isLocalRing`).
   - Every commutative integral domain that is a multiplication ring is a Dedekind domain
     (`IsMultiplicationRing.isDedekindDomain_of_isDomain`,
     `isDedekindDomain_iff_isDomain_and_isMultiplicationRing`).
2. **Mott's theorem and the Alsuraiheed--Bavula product decomposition**:
   - A commutative multiplication ring $R$ has finitely many minimal prime ideals if and only if $R$
     is Noetherian (`IsMultiplicationRing.minimalPrimes_finite_iff_isNoetherianRing`).
   - Assuming $\mathrm{Min}(R)$ is finite, $R$ is a multiplication ring if and only if $R$ is
     ring-isomorphic to a finite direct product $\prod_{i=1}^n D_i$ in which each factor $D_i$ is
     either a Dedekind domain or an Artinian local principal ideal ring
     (`isMultiplicationRing_iff_exists_pi_dedekind_or_artinian_local_pir`,
     `RingEquiv.isMultiplicationRing_and_isNoetherianRing_of_pi`).
3. **Classification of multiplication modules over local rings and Dedekind domains**:
   - Over a commutative local ring $D$, an arbitrary $D$-module $M$ is a multiplication $D$-module
     if and only if either $M \simeq_D D$ or $M \simeq_D D / I$ for some nonzero ideal $I \ne \bot$
     (`isMultiplicationModule_iff_of_isLocalRing`), and is a faithful multiplication $D$-module if
     and only if $M \simeq_D D$ (`faithfulSMul_and_isMultiplicationModule_iff_of_isLocalRing`).
   - Over a Dedekind domain $D$, an arbitrary $D$-module $M$ is a multiplication $D$-module if and
     only if $M \simeq_D D$, or $M \simeq_D D / I$ for some nonzero ideal $I \ne \bot$, or
     $M \simeq_D J$ for some nonzero ideal $J \ne \bot$
     (`isMultiplicationModule_iff_of_isDedekindDomain`), and is a faithful multiplication $D$-module
     if and only if $M \simeq_D D$ or $M \simeq_D J$ for some nonzero ideal $J \ne \bot$
     (`faithfulSMul_and_isMultiplicationModule_iff_of_isDedekindDomain`).
4. **Concrete examples**: applications to $\mathbb{Z}$, $\mathbb{Z}/4\mathbb{Z}$, and
   $\mathbb{Z} \times \mathbb{Z}/4\mathbb{Z}$.

## Main declarations

- `IsMultiplicationRing.exists_eq_maximalIdeal_pow_of_ne_bot`,
  `IsMultiplicationRing.isDomain_of_isLocalRing_of_not_isNilpotent`,
  `IsMultiplicationRing.isDedekindDomain_of_isLocalRing_of_not_isNilpotent`,
  `IsMultiplicationRing.minimalPrimes_eq_singleton_bot_of_not_isNilpotent`,
  `IsMultiplicationRing.isArtinianRing_of_isLocalRing_of_isNilpotent`,
  `IsMultiplicationRing.minimalPrimes_eq_singleton_maximalIdeal_of_isNilpotent`,
  `IsMultiplicationRing.local_dichotomy`,
  `IsMultiplicationRing.existsUnique_mem_minimalPrimes_of_isLocalRing`:
  structure and minimal-prime uniqueness for commutative local multiplication rings.
- `IsMultiplicationRing.isDedekindDomain_of_isDomain`,
  `isDedekindDomain_iff_isDomain_and_isMultiplicationRing`:
  equivalence between Dedekind domains and multiplication integral domains.
- `RingEquiv.isMultiplicationRing_and_isNoetherianRing_of_pi`,
  `isMultiplicationRing_iff_exists_pi_dedekind_or_artinian_local_pir`,
  `IsMultiplicationRing.minimalPrimes_finite_iff_isNoetherianRing`:
  the Alsuraiheed--Bavula product decomposition and Mott's theorem.
- `isMultiplicationModule_iff_of_isLocalRing`,
  `faithfulSMul_and_isMultiplicationModule_iff_of_isLocalRing`,
  `faithfulSMul_and_isMultiplicationModule_iff_of_isDedekindDomain`,
  `isMultiplicationModule_iff_of_isDedekindDomain`:
  complete classification of multiplication modules over local rings and Dedekind domains.
- `isDedekindDomain_and_minimalPrimes_eq_singleton_bot_int`,
  `minimalPrimes_zmod_four`,
  `isMultiplicationRing_and_isArtinianRing_and_isPrincipalIdealRing_zmod_four`,
  `exists_pi_dedekind_and_artinian_local_pir_int_prod_zmod_four`,
  `isMultiplicationModule_int_quotient_span_four_and_span_two`:
  concrete examples on $\mathbb{Z}$, $\mathbb{Z}/4\mathbb{Z}$, and
  $\mathbb{Z} \times \mathbb{Z}/4\mathbb{Z}$.
-/

public section

namespace PaperLib

universe u

open scoped nonZeroDivisors

/-! ### Dichotomy for local multiplication rings and multiplication domains -/

section LocalMultiplicationRing

private lemma isPrime_iff_eq_maximalIdeal_of_isNilpotent {B : Type*} [CommRing B] [IsLocalRing B]
    (h : IsNilpotent (IsLocalRing.maximalIdeal B)) (p : Ideal B) :
    p.IsPrime ↔ p = IsLocalRing.maximalIdeal B := by
  refine ⟨fun hp ↦ le_antisymm (IsLocalRing.le_maximalIdeal hp.ne_top) ?_, ?_⟩
  · obtain ⟨N, hN⟩ := h
    rw [Ideal.zero_eq_bot] at hN
    intro x hx
    have hxN : x ^ N ∈ p := by
      have hmem : x ^ N ∈ IsLocalRing.maximalIdeal B ^ N := Ideal.pow_mem_pow hx N
      rw [hN, Submodule.mem_bot] at hmem
      exact hmem ▸ p.zero_mem
    exact hp.mem_of_pow_mem N hxN
  · rintro rfl
    exact (IsLocalRing.maximalIdeal.isMaximal B).isPrime

variable {A : Type*} [CommRing A] [IsLocalRing A] [IsMultiplicationRing A]

/-- In a commutative local multiplication ring `A`, every nonzero ideal `I ≠ ⊥` is a power
`IsLocalRing.maximalIdeal A ^ k` of the maximal ideal for some `k : ℕ`. -/
theorem IsMultiplicationRing.exists_eq_maximalIdeal_pow_of_ne_bot {I : Ideal A} (hI : I ≠ ⊥) :
    ∃ k : ℕ, I = IsLocalRing.maximalIdeal A ^ k := by
  classical
  have hpir : IsPrincipalIdealRing A := IsMultiplicationRing.isPrincipalIdealRing_of_isLocalRing
  have hnoeth : IsNoetherianRing A := IsMultiplicationRing.isNoetherianRing_of_isLocalRing
  let m := IsLocalRing.maximalIdeal A
  let p : A := Submodule.IsPrincipal.generator m
  let a : A := Submodule.IsPrincipal.generator I
  have hm_span : Ideal.span {p} = m := Ideal.span_singleton_generator m
  have hI_span : Ideal.span {a} = I := Ideal.span_singleton_generator I
  have ha0 : a ≠ 0 := by
    intro ha0
    rw [ha0, Ideal.span_singleton_zero] at hI_span
    exact hI hI_span.symm
  have hiInf : ⨅ k : ℕ, m ^ k = ⊥ :=
    Ideal.iInf_pow_eq_bot_of_isLocalRing m (IsLocalRing.maximalIdeal.isMaximal A).ne_top
  have hex_not_mem : ∃ n : ℕ, a ∉ m ^ n := by
    by_contra! hall
    have ha_bot : a ∈ (⊥ : Ideal A) := by
      rw [← hiInf, Ideal.mem_iInf]
      exact hall
    exact ha0 ((Submodule.mem_bot A).mp ha_bot)
  have hn0 : Nat.find hex_not_mem ≠ 0 := by
    intro h0
    have hspec := Nat.find_spec hex_not_mem
    rw [h0, pow_zero, Ideal.one_eq_top] at hspec
    exact hspec Submodule.mem_top
  obtain ⟨k, hn_eq⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  have ha_mem : a ∈ m ^ k := by
    by_contra hnot
    have hk_lt : k < Nat.find hex_not_mem := by omega
    exact Nat.find_min hex_not_mem hk_lt hnot
  have ha_not_succ : a ∉ m ^ (k + 1) := by
    have hspec := Nat.find_spec hex_not_mem
    rwa [hn_eq] at hspec
  rw [← hm_span, Ideal.span_singleton_pow] at ha_mem ha_not_succ
  obtain ⟨u, ha_eq⟩ := Ideal.mem_span_singleton.mp ha_mem
  have hu_not_m : u ∉ m := by
    intro hum
    rw [← hm_span] at hum
    obtain ⟨v, rfl⟩ := Ideal.mem_span_singleton.mp hum
    apply ha_not_succ
    rw [ha_eq, ← mul_assoc, ← pow_succ]
    exact Ideal.mem_span_singleton.mpr ⟨v, rfl⟩
  have hu_unit : IsUnit u := IsLocalRing.notMem_maximalIdeal.mp hu_not_m
  refine ⟨k, ?_⟩
  change I = m ^ k
  rw [← hm_span, Ideal.span_singleton_pow, ← hI_span, ha_eq,
    Ideal.span_singleton_mul_right_unit hu_unit]

/-- If the maximal ideal of a commutative local multiplication ring `A` is not nilpotent, then `A`
is an integral domain. -/
theorem IsMultiplicationRing.isDomain_of_isLocalRing_of_not_isNilpotent
    (h : ¬ IsNilpotent (IsLocalRing.maximalIdeal A)) : IsDomain A := by
  have hnozero : NoZeroDivisors A :=
    { eq_zero_or_eq_zero_of_mul_eq_zero := fun {x y} hxy ↦ by
        by_contra! hne
        obtain ⟨hx0, hy0⟩ := hne
        have hx_ne : Ideal.span {x} ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hx0
        have hy_ne : Ideal.span {y} ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hy0
        obtain ⟨j, hj⟩ := IsMultiplicationRing.exists_eq_maximalIdeal_pow_of_ne_bot hx_ne
        obtain ⟨k, hk⟩ := IsMultiplicationRing.exists_eq_maximalIdeal_pow_of_ne_bot hy_ne
        apply h
        refine ⟨j + k, ?_⟩
        rw [pow_add, ← hj, ← hk, Ideal.span_singleton_mul_span_singleton, hxy,
          Ideal.span_singleton_zero, Ideal.zero_eq_bot] }
  exact NoZeroDivisors.to_isDomain A

/-- If the maximal ideal of a commutative local multiplication ring `A` is not nilpotent, then `A`
is a Dedekind domain. -/
theorem IsMultiplicationRing.isDedekindDomain_of_isLocalRing_of_not_isNilpotent
    (h : ¬ IsNilpotent (IsLocalRing.maximalIdeal A)) : IsDedekindDomain A := by
  have : IsDomain A := IsMultiplicationRing.isDomain_of_isLocalRing_of_not_isNilpotent h
  have : IsPrincipalIdealRing A := IsMultiplicationRing.isPrincipalIdealRing_of_isLocalRing
  exact inferInstance

/-- If the maximal ideal of a commutative local multiplication ring `A` is not nilpotent, then `⊥`
is the unique minimal prime ideal of `A`. -/
theorem IsMultiplicationRing.minimalPrimes_eq_singleton_bot_of_not_isNilpotent
    (h : ¬ IsNilpotent (IsLocalRing.maximalIdeal A)) :
    minimalPrimes A = {⊥} := by
  have : IsDomain A := IsMultiplicationRing.isDomain_of_isLocalRing_of_not_isNilpotent h
  exact IsDomain.minimalPrimes_eq_singleton_bot A

/-- If the maximal ideal of a commutative local multiplication ring `A` is nilpotent, then `A` is
an Artinian ring. -/
theorem IsMultiplicationRing.isArtinianRing_of_isLocalRing_of_isNilpotent
    (h : IsNilpotent (IsLocalRing.maximalIdeal A)) : IsArtinianRing A := by
  obtain ⟨N, hN⟩ := h
  rw [Ideal.zero_eq_bot] at hN
  let S : Set (Ideal A) :=
    Set.range (fun k : Fin N ↦ IsLocalRing.maximalIdeal A ^ (k : ℕ)) ∪ {⊥}
  have hcov : (Set.univ : Set (Ideal A)) ⊆ S := by
    intro I _
    rcases eq_or_ne I ⊥ with rfl | hI
    · exact Or.inr rfl
    · obtain ⟨k, rfl⟩ := IsMultiplicationRing.exists_eq_maximalIdeal_pow_of_ne_bot hI
      have hk : k < N := by
        by_contra! hNk
        exact hI (le_bot_iff.mp (hN ▸ Ideal.pow_le_pow_right hNk))
      exact Or.inl ⟨⟨k, hk⟩, rfl⟩
  have hfin_univ : (Set.univ : Set (Ideal A)).Finite :=
    ((Set.finite_range _).union (Set.finite_singleton ⊥)).subset hcov
  have : Finite (Submodule A A) := Set.finite_univ_iff.mp hfin_univ
  exact Finite.wellFounded_of_trans_of_irrefl _

omit [IsMultiplicationRing A] in
/-- If the maximal ideal of a commutative local ring `A` is nilpotent, then
`IsLocalRing.maximalIdeal A` is the unique minimal prime ideal of `A`. -/
theorem IsMultiplicationRing.minimalPrimes_eq_singleton_maximalIdeal_of_isNilpotent
    (h : IsNilpotent (IsLocalRing.maximalIdeal A)) :
    minimalPrimes A = {IsLocalRing.maximalIdeal A} := by
  ext p
  rw [minimalPrimes_eq_minimals, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  refine ⟨fun hp ↦ (isPrime_iff_eq_maximalIdeal_of_isNilpotent h p).mp hp.prop, ?_⟩
  rintro rfl
  refine ⟨(IsLocalRing.maximalIdeal.isMaximal A).isPrime, fun q hq _ ↦ ?_⟩
  rw [(isPrime_iff_eq_maximalIdeal_of_isNilpotent h q).mp hq]

/-- **Dichotomy for commutative local multiplication rings**: every commutative local multiplication
ring `A` is a principal ideal ring, and either its maximal ideal is non-nilpotent (making `A` a
Dedekind domain with `minimalPrimes A = {⊥}`) or its maximal ideal is nilpotent (making `A` an
Artinian ring whose unique prime and minimal prime ideal is `IsLocalRing.maximalIdeal A`). -/
theorem IsMultiplicationRing.local_dichotomy :
    IsPrincipalIdealRing A ∧
      Xor
        (¬ IsNilpotent (IsLocalRing.maximalIdeal A) ∧
          IsDomain A ∧ IsDedekindDomain A ∧ minimalPrimes A = {⊥})
        (IsNilpotent (IsLocalRing.maximalIdeal A) ∧
          IsArtinianRing A ∧
          (∀ p : Ideal A, p.IsPrime ↔ p = IsLocalRing.maximalIdeal A) ∧
          minimalPrimes A = {IsLocalRing.maximalIdeal A}) := by
  refine ⟨IsMultiplicationRing.isPrincipalIdealRing_of_isLocalRing, ?_⟩
  by_cases h : IsNilpotent (IsLocalRing.maximalIdeal A)
  · exact Or.inr ⟨⟨h, IsMultiplicationRing.isArtinianRing_of_isLocalRing_of_isNilpotent h,
      isPrime_iff_eq_maximalIdeal_of_isNilpotent h,
      IsMultiplicationRing.minimalPrimes_eq_singleton_maximalIdeal_of_isNilpotent h⟩,
      fun hnot ↦ hnot.1 h⟩
  · exact Or.inl ⟨⟨h, IsMultiplicationRing.isDomain_of_isLocalRing_of_not_isNilpotent h,
      IsMultiplicationRing.isDedekindDomain_of_isLocalRing_of_not_isNilpotent h,
      IsMultiplicationRing.minimalPrimes_eq_singleton_bot_of_not_isNilpotent h⟩,
      fun hnil ↦ h hnil.1⟩

/-- Every commutative local multiplication ring possesses a unique minimal prime ideal. -/
theorem IsMultiplicationRing.existsUnique_mem_minimalPrimes_of_isLocalRing :
    ∃! p : Ideal A, p ∈ minimalPrimes A := by
  by_cases h : IsNilpotent (IsLocalRing.maximalIdeal A)
  · rw [IsMultiplicationRing.minimalPrimes_eq_singleton_maximalIdeal_of_isNilpotent h]
    exact ⟨IsLocalRing.maximalIdeal A, rfl, fun _ hp ↦ hp⟩
  · rw [IsMultiplicationRing.minimalPrimes_eq_singleton_bot_of_not_isNilpotent h]
    exact ⟨⊥, rfl, fun _ hp ↦ hp⟩

end LocalMultiplicationRing

section MultiplicationDomain

/-- Every commutative integral domain that is a multiplication ring is a Dedekind domain. -/
theorem IsMultiplicationRing.isDedekindDomain_of_isDomain {D : Type*} [CommRing D] [IsDomain D]
    [IsMultiplicationRing D] : IsDedekindDomain D := by
  rw [isDedekindDomain_iff_mul_inv_cancel (K := FractionRing D)]
  intro F hF
  obtain ⟨a, J, ha, hFJ⟩ := FractionalIdeal.exists_eq_spanSingleton_mul F
  have hF0 : F ≠ 0 := hF
  have hJ_coe0 : (J : FractionalIdeal D⁰ (FractionRing D)) ≠ 0 := by
    intro hJ0
    apply hF0
    rw [hFJ, hJ0, mul_zero]
  have hJ0 : J ≠ ⊥ := FractionalIdeal.coeIdeal_ne_zero.mp hJ_coe0
  obtain ⟨b, hbJ, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ0
  obtain ⟨L, hL⟩ :=
    IsMultiplicationRing.exists_mul_eq_of_le ((Ideal.span_singleton_le_iff_mem J).mpr hbJ)
  have haK : algebraMap D (FractionRing D) a ≠ 0 :=
    mt IsFractionRing.to_map_eq_zero_iff.mp ha
  have ha_inv_ne : (algebraMap D (FractionRing D) a)⁻¹ ≠ 0 := inv_ne_zero haK
  have hunit_a :
      IsUnit (FractionalIdeal.spanSingleton D⁰ (algebraMap D (FractionRing D) a)⁻¹) :=
    (FractionalIdeal.mul_inv_cancel_iff_isUnit (FractionRing D)).mp
      (FractionalIdeal.spanSingleton_mul_inv (FractionRing D) ha_inv_ne)
  have hunit_J : IsUnit (J : FractionalIdeal D⁰ (FractionRing D)) := by
    refine isUnit_iff_exists_inv.mpr
      ⟨(Ideal.span ({b} : Set D) : FractionalIdeal D⁰ (FractionRing D))⁻¹ * L, ?_⟩
    have hcoe : (Ideal.span ({b} : Set D) : FractionalIdeal D⁰ (FractionRing D)) =
        (L : FractionalIdeal D⁰ (FractionRing D)) * J := by
      rw [← FractionalIdeal.coeIdeal_mul, ← hL]
    calc
      (J : FractionalIdeal D⁰ (FractionRing D)) *
          ((Ideal.span ({b} : Set D) : FractionalIdeal D⁰ (FractionRing D))⁻¹ * L)
        = (Ideal.span ({b} : Set D) : FractionalIdeal D⁰ (FractionRing D))⁻¹ *
            ((L : FractionalIdeal D⁰ (FractionRing D)) * J) := by
          rw [mul_comm (J : FractionalIdeal D⁰ (FractionRing D)), mul_assoc]
      _ = (Ideal.span ({b} : Set D) : FractionalIdeal D⁰ (FractionRing D))⁻¹ *
            Ideal.span ({b} : Set D) := by
          rw [← hcoe]
      _ = 1 := FractionalIdeal.coeIdeal_span_singleton_inv_mul (FractionRing D) hb0
  exact (FractionalIdeal.mul_inv_cancel_iff_isUnit (FractionRing D)).mpr
    (hFJ ▸ hunit_a.mul hunit_J)

/-- A commutative ring `D` is a Dedekind domain if and only if `D` is an integral domain and a
multiplication ring. -/
theorem isDedekindDomain_iff_isDomain_and_isMultiplicationRing {D : Type*} [CommRing D] :
    IsDedekindDomain D ↔ IsDomain D ∧ IsMultiplicationRing D :=
  ⟨fun _ ↦ ⟨inferInstance, inferInstance⟩,
    fun ⟨_, _⟩ ↦ IsMultiplicationRing.isDedekindDomain_of_isDomain⟩

end MultiplicationDomain

/-! ### Mott's theorem and the Alsuraiheed--Bavula product decomposition -/

section MottAlsuraiheedBavula

/-- Any ring isomorphic to a finite product `∀ i, D i` in which each factor `D i` is either a
Dedekind domain or an Artinian local principal ideal ring is a Noetherian multiplication ring with
finitely many minimal prime ideals. -/
theorem RingEquiv.isMultiplicationRing_and_isNoetherianRing_of_pi {R : Type*} [CommRing R]
    {ι : Type*} [Finite ι] {D : ι → Type*} [∀ i, CommRing (D i)] (e : R ≃+* ∀ i, D i)
    (hD : ∀ i, IsDedekindDomain (D i) ∨
      (IsArtinianRing (D i) ∧ IsLocalRing (D i) ∧ IsPrincipalIdealRing (D i))) :
    IsMultiplicationRing R ∧ IsNoetherianRing R ∧ (minimalPrimes R).Finite := by
  have hmult_i : ∀ i, IsMultiplicationRing (D i) := fun i ↦ by
    rcases hD i with hded | ⟨_, _, hpir⟩
    · exact inferInstance
    · exact inferInstance
  have hnoeth_i : ∀ i, IsNoetherianRing (D i) := fun i ↦ by
    rcases hD i with hded | ⟨_, _, hpir⟩
    · exact inferInstance
    · exact inferInstance
  have hmult_R : IsMultiplicationRing R := RingEquiv.isMultiplicationRing e.symm
  have hnoeth_R : IsNoetherianRing R := isNoetherianRing_of_ringEquiv _ e.symm
  exact ⟨hmult_R, hnoeth_R, minimalPrimes.finite_of_isNoetherianRing R⟩

private lemma pow_mem_ker_localization_of_mem_minimalPrimes {R : Type*} [CommRing R]
    {p : Ideal R} [p.IsPrime] (hp : p ∈ minimalPrimes R) {a : R} (ha : a ∈ p) :
    ∃ N : ℕ, a ^ N ∈ RingHom.ker (algebraMap R (Localization.AtPrime p)) := by
  have hrad :
      ((⊥ : Ideal R).map (algebraMap R (Localization.AtPrime p))).radical =
        p.map (algebraMap R (Localization.AtPrime p)) :=
    IsLocalization.AtPrime.radical_map_of_mem_minimalPrimes (Localization.AtPrime p) p ⊥ hp
  rw [Ideal.map_bot] at hrad
  have hmem : algebraMap R (Localization.AtPrime p) a ∈
      (⊥ : Ideal (Localization.AtPrime p)).radical := by
    rw [hrad]
    exact Ideal.mem_map_of_mem _ ha
  obtain ⟨N, hN⟩ := hmem
  refine ⟨N, ?_⟩
  rw [RingHom.mem_ker, map_pow]
  exact (Submodule.mem_bot _).mp hN

private lemma ker_localization_le_self {R : Type*} [CommRing R] (p : Ideal R) [p.IsPrime] :
    RingHom.ker (algebraMap R (Localization.AtPrime p)) ≤ p := by
  intro x hx
  rw [RingHom.mem_ker, IsLocalization.map_eq_zero_iff p.primeCompl] at hx
  obtain ⟨⟨s, hs⟩, hsx⟩ := hx
  have hmem : s * x ∈ p := by
    change (⟨s, hs⟩ : p.primeCompl).val * x ∈ p
    rw [hsx]
    exact p.zero_mem
  exact (Ideal.IsPrime.mem_or_mem ‹_› hmem).resolve_left hs

private lemma eq_of_le_maximal_of_mem_minimalPrimes {R : Type*} [CommRing R]
    [IsMultiplicationRing R] {m p₁ p₂ : Ideal R} [m.IsMaximal]
    (hp₁ : p₁ ∈ minimalPrimes R) (hp₂ : p₂ ∈ minimalPrimes R) (h₁ : p₁ ≤ m) (h₂ : p₂ ≤ m) :
    p₁ = p₂ := by
  let Rₘ := Localization.AtPrime m
  have hp₁_prime : p₁.IsPrime := hp₁.isPrime
  have hp₂_prime : p₂.IsPrime := hp₂.isPrime
  have hdisj₁ : Disjoint (m.primeCompl : Set R) p₁ :=
    Set.disjoint_compl_left_iff_subset.mpr h₁
  have hdisj₂ : Disjoint (m.primeCompl : Set R) p₂ :=
    Set.disjoint_compl_left_iff_subset.mpr h₂
  have hunder₁ : (p₁.map (algebraMap R Rₘ)).under R = p₁ :=
    IsLocalization.under_map_of_isPrime_disjoint m.primeCompl Rₘ hp₁_prime hdisj₁
  have hunder₂ : (p₂.map (algebraMap R Rₘ)).under R = p₂ :=
    IsLocalization.under_map_of_isPrime_disjoint m.primeCompl Rₘ hp₂_prime hdisj₂
  have hmin_map : minimalPrimes Rₘ = Ideal.under R ⁻¹' minimalPrimes R := by
    simpa only [Ideal.map_bot] using IsLocalization.minimalPrimes_map m.primeCompl Rₘ (⊥ : Ideal R)
  have hmem₁ : p₁.map (algebraMap R Rₘ) ∈ minimalPrimes Rₘ := by
    rw [hmin_map, Set.mem_preimage, hunder₁]
    exact hp₁
  have hmem₂ : p₂.map (algebraMap R Rₘ) ∈ minimalPrimes Rₘ := by
    rw [hmin_map, Set.mem_preimage, hunder₂]
    exact hp₂
  obtain ⟨Q, _, hQuniq⟩ := IsMultiplicationRing.existsUnique_mem_minimalPrimes_of_isLocalRing
    (A := Rₘ)
  have heq : p₁.map (algebraMap R Rₘ) = p₂.map (algebraMap R Rₘ) :=
    (hQuniq _ hmem₁).trans (hQuniq _ hmem₂).symm
  rw [← hunder₁, ← hunder₂, heq]

private lemma exists_mem_minimalPrimes_ker_le_ker_atMaximal {R : Type*} [CommRing R]
    [IsMultiplicationRing R] (m : Ideal R) [m.IsMaximal] :
    ∃ (q : Ideal R) (_ : q.IsPrime), q ∈ minimalPrimes R ∧
      RingHom.ker (algebraMap R (Localization.AtPrime q)) ≤
        RingHom.ker (algebraMap R (Localization.AtPrime m)) := by
  let Rₘ := Localization.AtPrime m
  have hmin_map : minimalPrimes Rₘ = Ideal.under R ⁻¹' minimalPrimes R := by
    simpa only [Ideal.map_bot] using IsLocalization.minimalPrimes_map m.primeCompl Rₘ (⊥ : Ideal R)
  by_cases hnil : IsNilpotent (IsLocalRing.maximalIdeal Rₘ)
  · have hm_min_Rₘ : IsLocalRing.maximalIdeal Rₘ ∈ minimalPrimes Rₘ := by
      rw [IsMultiplicationRing.minimalPrimes_eq_singleton_maximalIdeal_of_isNilpotent hnil]
      exact Set.mem_singleton _
    have hm_min : m ∈ minimalPrimes R := by
      rw [hmin_map, Set.mem_preimage, IsLocalization.AtPrime.under_maximalIdeal Rₘ m] at hm_min_Rₘ
      exact hm_min_Rₘ
    exact ⟨m, inferInstance, hm_min, le_rfl⟩
  · have hdom : IsDomain Rₘ :=
      IsMultiplicationRing.isDomain_of_isLocalRing_of_not_isNilpotent hnil
    have hbot_min_Rₘ : (⊥ : Ideal Rₘ) ∈ minimalPrimes Rₘ := by
      rw [IsMultiplicationRing.minimalPrimes_eq_singleton_bot_of_not_isNilpotent hnil]
      exact Set.mem_singleton _
    let q : Ideal R := (⊥ : Ideal Rₘ).under R
    have hq_min : q ∈ minimalPrimes R := by
      rwa [hmin_map, Set.mem_preimage] at hbot_min_Rₘ
    have hq_prime : q.IsPrime := hq_min.isPrime
    refine ⟨q, hq_prime, hq_min, fun x hx ↦ ?_⟩
    rw [RingHom.mem_ker, IsLocalization.map_eq_zero_iff q.primeCompl] at hx
    obtain ⟨⟨s, hs⟩, hsx⟩ := hx
    have hs_ne : algebraMap R Rₘ s ≠ 0 := by
      intro hs0
      apply hs
      change s ∈ (⊥ : Ideal Rₘ).comap (algebraMap R Rₘ)
      rw [Ideal.mem_comap, Submodule.mem_bot]
      exact hs0
    have hmul0 : algebraMap R Rₘ s * algebraMap R Rₘ x = 0 := by
      rw [← map_mul]
      change algebraMap R Rₘ ((⟨s, hs⟩ : q.primeCompl).val * x) = 0
      rw [hsx, map_zero]
    exact RingHom.mem_ker.mpr ((mul_eq_zero.mp hmul0).resolve_left hs_ne)

private lemma quotient_ker_dedekind_or_artinian_local_pir {R : Type*} [CommRing R]
    [IsMultiplicationRing R] {p : Ideal R} [p.IsPrime] (hp : p ∈ minimalPrimes R) :
    IsDedekindDomain (R ⧸ RingHom.ker (algebraMap R (Localization.AtPrime p))) ∨
      (IsArtinianRing (R ⧸ RingHom.ker (algebraMap R (Localization.AtPrime p))) ∧
        IsLocalRing (R ⧸ RingHom.ker (algebraMap R (Localization.AtPrime p))) ∧
        IsPrincipalIdealRing (R ⧸ RingHom.ker (algebraMap R (Localization.AtPrime p)))) := by
  set K : Ideal R := RingHom.ker (algebraMap R (Localization.AtPrime p)) with hK_def
  let D := R ⧸ K
  let π : R →+* D := Ideal.Quotient.mk K
  have hK_le : K ≤ p := ker_localization_le_self p
  have hK_ne_top : K ≠ ⊤ := fun htop ↦ Ideal.IsPrime.ne_top ‹_› (top_unique (htop ▸ hK_le))
  have : Nontrivial D := Ideal.Quotient.nontrivial_iff.mpr hK_ne_top
  let q : Ideal D := p.map π
  have hq_prime : q.IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
      (by simpa [Ideal.mk_ker] using hK_le)
  have hq_comap : q.comap π = p := by
    rw [Ideal.comap_map_of_surjective π Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
      Ideal.mk_ker, sup_eq_left.mpr hK_le]
  have hq_nil : ∀ z ∈ q, IsNilpotent z := by
    intro z hz
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    have ha : a ∈ p := hq_comap ▸ hz
    obtain ⟨N, hN⟩ := pow_mem_ker_localization_of_mem_minimalPrimes hp ha
    refine ⟨N, ?_⟩
    rw [← map_pow]
    exact (Ideal.Quotient.eq_zero_iff_mem).mpr hN
  have hreg_outside : ∀ {z w : D}, z ∉ q → z * w = 0 → w = 0 := by
    intro z w hz hzw
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective w
    have hc : c ∉ p := fun hcp ↦ hz (Ideal.mem_map_of_mem π hcp)
    have hcy_K : c * y ∈ K := (Ideal.Quotient.eq_zero_iff_mem).mp (map_mul π c y ▸ hzw)
    rw [hK_def, RingHom.mem_ker, IsLocalization.map_eq_zero_iff p.primeCompl] at hcy_K
    obtain ⟨⟨s, hs⟩, hscy⟩ := hcy_K
    have hsc_not_p : s * c ∉ p := fun hscp ↦
      (Ideal.IsPrime.mem_or_mem ‹_› hscp).elim hs hc
    have hy_K : y ∈ K := by
      rw [hK_def, RingHom.mem_ker, IsLocalization.map_eq_zero_iff p.primeCompl]
      refine ⟨⟨s * c, hsc_not_p⟩, ?_⟩
      change (s * c) * y = 0
      rw [mul_assoc]
      exact hscy
    exact (Ideal.Quotient.eq_zero_iff_mem).mpr hy_K
  rcases eq_or_ne q ⊥ with hq_bot | hq_ne_bot
  · have hnozero : NoZeroDivisors D :=
      { eq_zero_or_eq_zero_of_mul_eq_zero := fun {z w} hzw ↦ by
          by_cases hz : z = 0
          · exact Or.inl hz
          · have hz_not_q : z ∉ q := by
              rw [hq_bot, Submodule.mem_bot]
              exact hz
            exact Or.inr (hreg_outside hz_not_q hzw) }
    have : IsDomain D := NoZeroDivisors.to_isDomain D
    exact Or.inl IsMultiplicationRing.isDedekindDomain_of_isDomain
  · have hall_max_eq : ∀ (n_max : Ideal D), n_max.IsMaximal → n_max = q := by
      intro n_max hn_max
      have hn_prime : n_max.IsPrime := hn_max.isPrime
      have hq_le_n : q ≤ n_max := by
        intro z hz
        obtain ⟨N, hN⟩ := hq_nil z hz
        exact hn_prime.mem_of_pow_mem N (hN.symm ▸ n_max.zero_mem)
      let Dₙ := Localization.AtPrime n_max
      have hinj : Function.Injective (algebraMap D Dₙ) := by
        rw [RingHom.injective_iff_ker_eq_bot, eq_bot_iff]
        intro z hz
        rw [RingHom.mem_ker, IsLocalization.map_eq_zero_iff n_max.primeCompl] at hz
        obtain ⟨⟨s, hs⟩, hsz⟩ := hz
        have hs_not_q : s ∉ q := fun hsq ↦ hs (hq_le_n hsq)
        exact (Submodule.mem_bot D).mpr (hreg_outside hs_not_q hsz)
      obtain ⟨z₀, hz₀_q, hz₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hq_ne_bot
      obtain ⟨N₀, hz₀_pow⟩ := hq_nil z₀ hz₀_q
      have hnot_dom : ¬ IsDomain Dₙ := by
        intro hdom
        have hw0 : algebraMap D Dₙ z₀ ≠ 0 := fun h0 ↦
          hz₀_ne (hinj (h0.trans (map_zero _).symm))
        have hw_nil : IsNilpotent (algebraMap D Dₙ z₀) :=
          ⟨N₀, by rw [← map_pow, hz₀_pow, map_zero]⟩
        exact hw0 hw_nil.eq_zero
      have hnil_Dₙ : IsNilpotent (IsLocalRing.maximalIdeal Dₙ) := by
        by_contra hnot_nil
        exact hnot_dom (IsMultiplicationRing.isDomain_of_isLocalRing_of_not_isNilpotent hnot_nil)
      have hdisj : Disjoint (n_max.primeCompl : Set D) q :=
        Set.disjoint_compl_left_iff_subset.mpr hq_le_n
      have hq_map_prime : (q.map (algebraMap D Dₙ)).IsPrime :=
        IsLocalization.isPrime_of_isPrime_disjoint n_max.primeCompl Dₙ q hq_prime hdisj
      have hq_map_eq : q.map (algebraMap D Dₙ) = IsLocalRing.maximalIdeal Dₙ :=
        (isPrime_iff_eq_maximalIdeal_of_isNilpotent hnil_Dₙ _).mp hq_map_prime
      have hunder_q : (q.map (algebraMap D Dₙ)).under D = q :=
        IsLocalization.under_map_of_isPrime_disjoint n_max.primeCompl Dₙ hq_prime hdisj
      have hunder_m : (IsLocalRing.maximalIdeal Dₙ).under D = n_max :=
        IsLocalization.AtPrime.under_maximalIdeal Dₙ n_max
      rw [← hunder_m, ← hq_map_eq, hunder_q]
    obtain ⟨n₀, hn₀⟩ := Ideal.exists_maximal D
    have hq_max : q.IsMaximal := hall_max_eq n₀ hn₀ ▸ hn₀
    have hloc : IsLocalRing D :=
      IsLocalRing.of_unique_max_ideal ⟨q, hq_max, hall_max_eq⟩
    have hpir : IsPrincipalIdealRing D := IsMultiplicationRing.isPrincipalIdealRing_of_isLocalRing
    have hm_eq_q : IsLocalRing.maximalIdeal D = q := (IsLocalRing.eq_maximalIdeal hq_max).symm
    let g : D := Submodule.IsPrincipal.generator q
    have hg_span : Ideal.span {g} = q := Ideal.span_singleton_generator q
    have hg_mem : g ∈ q := Submodule.IsPrincipal.generator_mem q
    obtain ⟨N, hgN⟩ := hq_nil g hg_mem
    have hnil_m : IsNilpotent (IsLocalRing.maximalIdeal D) := by
      refine ⟨N, ?_⟩
      rw [hm_eq_q, ← hg_span, Ideal.span_singleton_pow, hgN, Ideal.span_singleton_zero,
        Ideal.zero_eq_bot]
    exact Or.inr
      ⟨IsMultiplicationRing.isArtinianRing_of_isLocalRing_of_isNilpotent hnil_m, hloc, hpir⟩

/-- **Alsuraiheed--Bavula structure theorem**: a commutative ring `R` with finitely many minimal
prime ideals is a multiplication ring if and only if there exist `n : ℕ` and commutative rings
`D : Fin n → Type u` such that `R ≃+* ∀ i, D i` and each `D i` is either a Dedekind domain or an
Artinian local principal ideal ring. -/
theorem isMultiplicationRing_iff_exists_pi_dedekind_or_artinian_local_pir {R : Type u} [CommRing R]
    (hmin : (minimalPrimes R).Finite) :
    IsMultiplicationRing R ↔
      ∃ (n : ℕ) (D : Fin n → Type u) (_ : ∀ i, CommRing (D i)),
        (∀ i, IsDedekindDomain (D i) ∨
          (IsArtinianRing (D i) ∧ IsLocalRing (D i) ∧ IsPrincipalIdealRing (D i))) ∧
        Nonempty (R ≃+* ∀ i, D i) := by
  refine ⟨fun hmult ↦ ?_, ?_⟩
  · rcases subsingleton_or_nontrivial R with hsub | _
    · refine ⟨0, fun _ ↦ R, inferInstance, fun i ↦ i.elim0, ⟨?_⟩⟩
      exact
        { toFun := fun _ _ ↦ 0
          invFun := fun _ ↦ 0
          left_inv := fun _ ↦ Subsingleton.elim _ _
          right_inv := fun f ↦ funext fun i ↦ i.elim0
          map_mul' := fun _ _ ↦ funext fun i ↦ i.elim0
          map_add' := fun _ _ ↦ funext fun i ↦ i.elim0 }
    · classical
      let s : Finset (Ideal R) := hmin.toFinset
      let n : ℕ := s.card
      let eFin : Fin n ≃ s := s.equivFin.symm
      let p : Fin n → Ideal R := fun i ↦ (eFin i : Ideal R)
      have hp_mem : ∀ i : Fin n, p i ∈ minimalPrimes R := fun i ↦
        hmin.mem_toFinset.mp (eFin i).property
      have hp_prime : ∀ i : Fin n, (p i).IsPrime := fun i ↦ (hp_mem i).isPrime
      have hp_inj : Function.Injective p := Subtype.val_injective.comp eFin.injective
      have hp_surj : ∀ q ∈ minimalPrimes R, ∃ i : Fin n, p i = q := fun q hq ↦
        ⟨eFin.symm ⟨q, hmin.mem_toFinset.mpr hq⟩, by simp [p]⟩
      let K : Fin n → Ideal R := fun i ↦
        RingHom.ker (algebraMap R (Localization.AtPrime (p i)))
      have hinf_bot : (⨅ i : Fin n, K i) = ⊥ := by
        rw [eq_bot_iff]
        intro x hx
        rw [Submodule.mem_bot]
        let ann_x : Ideal R := (⊥ : Ideal R).colon {x}
        have hann_top : ann_x = ⊤ := by
          by_contra hne_top
          obtain ⟨m, hm_max, hle_m⟩ := Ideal.exists_le_maximal ann_x hne_top
          obtain ⟨q, hq_prime, hq_min, hker_le⟩ :=
            exists_mem_minimalPrimes_ker_le_ker_atMaximal m
          obtain ⟨r, hpr⟩ := hp_surj q hq_min
          subst hpr
          have hx_Kr : x ∈ K r := (Ideal.mem_iInf.mp hx) r
          have hx_m : x ∈ RingHom.ker (algebraMap R (Localization.AtPrime m)) := hker_le hx_Kr
          rw [RingHom.mem_ker, IsLocalization.map_eq_zero_iff m.primeCompl] at hx_m
          obtain ⟨⟨t, ht⟩, htx⟩ := hx_m
          have ht_ann : t ∈ ann_x := by
            rw [Submodule.mem_colon]
            intro y hy
            rw [Set.mem_singleton_iff.mp hy, smul_eq_mul, Submodule.mem_bot]
            exact htx
          exact ht (hle_m ht_ann)
        have h1 : (1 : R) ∈ ann_x := hann_top ▸ Submodule.mem_top
        have h1x := Submodule.mem_colon.mp h1 x (Set.mem_singleton x)
        rwa [one_smul, Submodule.mem_bot] at h1x
      have hcoprime : Pairwise (Function.onFun IsCoprime K) := by
        intro i j hij
        rw [Function.onFun, Ideal.isCoprime_iff_sup_eq]
        by_contra hne_top
        obtain ⟨m, hm_max, hle_m⟩ := Ideal.exists_le_maximal (K i ⊔ K j) hne_top
        have hm_prime : m.IsPrime := hm_max.isPrime
        have hnot_both : ¬ (p i ≤ m ∧ p j ≤ m) := fun ⟨h₁, h₂⟩ ↦
          hij (hp_inj (eq_of_le_maximal_of_mem_minimalPrimes (hp_mem i) (hp_mem j) h₁ h₂))
        by_cases hpi_m : p i ≤ m
        · have hpj_not : ¬ p j ≤ m := fun hpj_m ↦ hnot_both ⟨hpi_m, hpj_m⟩
          obtain ⟨b, hbp, hbm⟩ := Set.not_subset.mp hpj_not
          obtain ⟨N, hbN⟩ := pow_mem_ker_localization_of_mem_minimalPrimes (hp_mem j) hbp
          exact hbm (hm_prime.mem_of_pow_mem N (hle_m (Submodule.mem_sup_right hbN)))
        · obtain ⟨b, hbp, hbm⟩ := Set.not_subset.mp hpi_m
          obtain ⟨N, hbN⟩ := pow_mem_ker_localization_of_mem_minimalPrimes (hp_mem i) hbp
          exact hbm (hm_prime.mem_of_pow_mem N (hle_m (Submodule.mem_sup_left hbN)))
      let eCRT : R ≃+* ∀ i : Fin n, R ⧸ K i :=
        (RingEquiv.quotientBot R).symm.trans
          ((Ideal.quotEquivOfEq hinf_bot.symm).trans
            (Ideal.quotientInfRingEquivPiQuotient K hcoprime))
      exact ⟨n, fun i ↦ R ⧸ K i, inferInstance,
        fun i ↦ quotient_ker_dedekind_or_artinian_local_pir (hp_mem i), ⟨eCRT⟩⟩
  · rintro ⟨n, D, hcomm, hD, ⟨e⟩⟩
    exact (RingEquiv.isMultiplicationRing_and_isNoetherianRing_of_pi e hD).1

/-- **Mott's theorem**: a commutative multiplication ring `R` has finitely many minimal prime ideals
if and only if `R` is a Noetherian ring. -/
theorem IsMultiplicationRing.minimalPrimes_finite_iff_isNoetherianRing {R : Type*} [CommRing R]
    [IsMultiplicationRing R] :
    (minimalPrimes R).Finite ↔ IsNoetherianRing R := by
  refine ⟨fun hmin ↦ ?_, fun _ ↦ minimalPrimes.finite_of_isNoetherianRing R⟩
  obtain ⟨n, D, hcomm, hD, ⟨e⟩⟩ :=
    (isMultiplicationRing_iff_exists_pi_dedekind_or_artinian_local_pir hmin).mp ‹_›
  exact (RingEquiv.isMultiplicationRing_and_isNoetherianRing_of_pi e hD).2.1

end MottAlsuraiheedBavula

/-! ### Classification of multiplication modules over local rings and Dedekind domains -/

section ClassificationLocal

variable {D M : Type*} [CommRing D] [IsLocalRing D] [AddCommGroup M] [Module D M]

/-- Over a commutative local ring `D`, a `D`-module `M` is a multiplication `D`-module if and only
if either `M ≃ₗ[D] D` or `M ≃ₗ[D] D ⧸ I` for some nonzero ideal `I ≠ ⊥` of `D`. -/
theorem isMultiplicationModule_iff_of_isLocalRing :
    IsMultiplicationModule D M ↔
      Nonempty (M ≃ₗ[D] D) ∨ ∃ I : Ideal D, I ≠ ⊥ ∧ Nonempty (M ≃ₗ[D] D ⧸ I) := by
  refine ⟨fun _ ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨e⟩ :=
      IsMultiplicationModule.nonempty_quotientAnnihilator_linearEquiv_of_isLocalRing (A := D)
        (M := M)
    rcases eq_or_ne (Module.annihilator D M) ⊥ with hann | hann
    · exact Or.inl ⟨e.symm.trans (Submodule.quotEquivOfEqBot _ hann)⟩
    · exact Or.inr ⟨Module.annihilator D M, hann, ⟨e.symm⟩⟩
  · rcases h with hD | ⟨I, _, ⟨e⟩⟩
    · obtain ⟨e⟩ := hD
      exact LinearEquiv.isMultiplicationModule e.symm
    · exact LinearEquiv.isMultiplicationModule e.symm

/-- Over a commutative local ring `D`, a `D`-module `M` is a faithful multiplication `D`-module if
and only if `M ≃ₗ[D] D`. -/
theorem faithfulSMul_and_isMultiplicationModule_iff_of_isLocalRing :
    FaithfulSMul D M ∧ IsMultiplicationModule D M ↔ Nonempty (M ≃ₗ[D] D) := by
  refine ⟨fun ⟨_, _⟩ ↦ ?_, fun ⟨e⟩ ↦ ?_⟩
  · obtain ⟨e⟩ :=
      IsMultiplicationModule.nonempty_linearEquiv_self_of_isLocalRing (A := D) (M := M)
    exact ⟨e.symm⟩
  · refine ⟨⟨fun {r₁ r₂} h ↦ ?_⟩, LinearEquiv.isMultiplicationModule e.symm⟩
    simpa only [map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one] using
      congrArg e (h (e.symm 1))

end ClassificationLocal

section PiFaithfulLocalHelper

private def piIdem {n : ℕ} (S : Fin n → Type*) [∀ i, Semiring (S i)] (i : Fin n) :
    ∀ j, S j :=
  Pi.single i 1

private lemma piIdem_mul_self {n : ℕ} (S : Fin n → Type*) [∀ i, Semiring (S i)] (i : Fin n) :
    piIdem S i * piIdem S i = piIdem S i := by
  ext j
  rcases eq_or_ne j i with rfl | hne <;> simp [piIdem, *]

private lemma piIdem_mul_of_ne {n : ℕ} (S : Fin n → Type*) [∀ i, Semiring (S i)] {i j : Fin n}
    (hij : i ≠ j) : piIdem S i * piIdem S j = 0 := by
  ext k
  rcases eq_or_ne k i with rfl | hki
  · simp [piIdem, hij]
  · simp [piIdem, hki]

private lemma sum_piIdem {n : ℕ} (S : Fin n → Type*) [∀ i, Semiring (S i)] :
    ∑ i : Fin n, piIdem S i = 1 := by
  ext j
  rw [Finset.sum_apply, Fintype.sum_eq_single j]
  · simp [piIdem]
  · intro i hij
    exact Pi.single_eq_of_ne' hij 1

private lemma mul_piIdem_eq_single {n : ℕ} (S : Fin n → Type*) [∀ i, Semiring (S i)]
    (r : ∀ j, S j) (i : Fin n) :
    r * piIdem S i = Pi.single i (r i) := by
  ext j
  rcases eq_or_ne j i with rfl | hne <;> simp [piIdem, *]

private lemma piIdem_mul_eq_single {n : ℕ} (S : Fin n → Type*) [∀ i, Semiring (S i)]
    (r : ∀ j, S j) (i : Fin n) :
    piIdem S i * r = Pi.single i (r i) := by
  ext j
  rcases eq_or_ne j i with rfl | hne <;> simp [piIdem, *]

private def piCoordCarrier {n : ℕ} (S : Fin n → Type*) [∀ i, CommRing (S i)] (N : Type*)
    [AddCommGroup N] [Module (∀ j, S j) N] (i : Fin n) : Type _ :=
  { x : N // piIdem S i • x = x }

private instance {n : ℕ} (S : Fin n → Type*) [∀ i, CommRing (S i)] (N : Type*)
    [AddCommGroup N] [Module (∀ j, S j) N] (i : Fin n) :
    AddCommGroup (piCoordCarrier S N i) where
  add x y := ⟨x.val + y.val, by rw [smul_add, x.property, y.property]⟩
  zero := ⟨0, smul_zero _⟩
  neg x := ⟨-x.val, by rw [smul_neg, x.property]⟩
  sub x y := ⟨x.val - y.val, by rw [smul_sub, x.property, y.property]⟩
  nsmul k x := ⟨k • x.val, by rw [smul_comm, x.property]⟩
  zsmul k x := ⟨k • x.val, by rw [smul_comm, x.property]⟩
  add_assoc _ _ _ := Subtype.ext (add_assoc _ _ _)
  zero_add _ := Subtype.ext (zero_add _)
  add_zero _ := Subtype.ext (add_zero _)
  neg_add_cancel _ := Subtype.ext (neg_add_cancel _)
  add_comm _ _ := Subtype.ext (add_comm _ _)
  sub_eq_add_neg _ _ := Subtype.ext (sub_eq_add_neg _ _)
  nsmul_zero _ := Subtype.ext (zero_nsmul _)
  nsmul_succ _ _ := Subtype.ext (succ_nsmul _ _)
  zsmul_zero' _ := Subtype.ext (zero_zsmul _)
  zsmul_succ' _ _ := Subtype.ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := Subtype.ext (SubNegMonoid.zsmul_neg' _ _)

private instance {n : ℕ} (S : Fin n → Type*) [∀ i, CommRing (S i)] (N : Type*)
    [AddCommGroup N] [Module (∀ j, S j) N] (i : Fin n) :
    Module (S i) (piCoordCarrier S N i) where
  smul c x := ⟨Pi.single (M := S) i c • x.val, by
    rw [← mul_smul, piIdem_mul_eq_single, Pi.single_eq_same]⟩
  one_smul x := Subtype.ext x.property
  mul_smul c₁ c₂ x := Subtype.ext <| by
    change Pi.single (M := S) i (c₁ * c₂) • x.val =
      Pi.single (M := S) i c₁ • (Pi.single (M := S) i c₂ • x.val)
    rw [← mul_smul, Pi.single_mul]
  smul_zero _ := Subtype.ext (smul_zero _)
  smul_add _ _ _ := Subtype.ext (smul_add _ _ _)
  add_smul c₁ c₂ x := Subtype.ext <| by
    change Pi.single (M := S) i (c₁ + c₂) • x.val =
      Pi.single (M := S) i c₁ • x.val + Pi.single (M := S) i c₂ • x.val
    rw [Pi.single_add, add_smul]
  zero_smul x := Subtype.ext <| by
    change Pi.single (M := S) i (0 : S i) • x.val = 0
    rw [Pi.single_zero, zero_smul]

private def piModuleDecompEquiv {n : ℕ} (S : Fin n → Type*) [∀ i, CommRing (S i)] (N : Type*)
    [AddCommGroup N] [Module (∀ j, S j) N] :
    N ≃ₗ[∀ j, S j] ∀ i, piCoordCarrier S N i where
  toFun x i := ⟨piIdem S i • x, by rw [← mul_smul, piIdem_mul_self]⟩
  invFun g := ∑ i : Fin n, (g i).val
  left_inv x := by
    dsimp only
    rw [← Finset.sum_smul, sum_piIdem, one_smul]
  right_inv g := by
    ext i : 1
    apply Subtype.ext
    dsimp only
    rw [Finset.smul_sum, Fintype.sum_eq_single i]
    · exact (g i).property
    · intro j hij
      rw [← (g j).property, ← mul_smul, piIdem_mul_of_ne S hij.symm, zero_smul]
  map_add' x y := by
    ext i : 1
    exact Subtype.ext (smul_add (piIdem S i) x y)
  map_smul' r x := by
    ext i : 1
    apply Subtype.ext
    change piIdem S i • (r • x) = Pi.single (M := S) i (r i) • (piIdem S i • x)
    rw [← mul_smul, ← mul_smul, piIdem_mul_eq_single, mul_piIdem_eq_single, Pi.single_eq_same]

private lemma nonempty_linearEquiv_self_of_pi_local {n : ℕ} (S : Fin n → Type*)
    [∀ i, CommRing (S i)] [∀ i, IsLocalRing (S i)] (N : Type*) [AddCommGroup N]
    [Module (∀ j, S j) N] [FaithfulSMul (∀ j, S j) N] [IsMultiplicationModule (∀ j, S j) N] :
    Nonempty (N ≃ₗ[∀ j, S j] ∀ j, S j) := by
  let eDecomp := piModuleDecompEquiv S N
  have hmult_pi : IsMultiplicationModule (∀ j, S j) (∀ i, piCoordCarrier S N i) :=
    LinearEquiv.isMultiplicationModule eDecomp
  have hmult_i : ∀ i, IsMultiplicationModule (S i) (piCoordCarrier S N i) :=
    isMultiplicationModule_pi_iff.mp hmult_pi
  have hfaith_i : ∀ i, FaithfulSMul (S i) (piCoordCarrier S N i) := fun i ↦
    { eq_of_smul_eq_smul := fun {c₁ c₂} hc ↦ by
        have hsingle : Pi.single (M := S) i c₁ = Pi.single (M := S) i c₂ := by
          refine eq_of_smul_eq_smul (α := N) fun x ↦ ?_
          have hx_eq := congrArg Subtype.val (hc (eDecomp x i))
          change Pi.single (M := S) i c₁ • (piIdem S i • x) =
            Pi.single (M := S) i c₂ • (piIdem S i • x) at hx_eq
          rwa [← mul_smul, ← mul_smul, mul_piIdem_eq_single, mul_piIdem_eq_single,
            Pi.single_eq_same, Pi.single_eq_same] at hx_eq
        simpa using congrFun hsingle i }
  have hex_i : ∀ i, Nonempty (piCoordCarrier S N i ≃ₗ[S i] S i) := fun i ↦
    faithfulSMul_and_isMultiplicationModule_iff_of_isLocalRing.mp ⟨hfaith_i i, hmult_i i⟩
  let φ : ∀ i, piCoordCarrier S N i ≃ₗ[S i] S i := fun i ↦ Classical.choice (hex_i i)
  refine ⟨eDecomp.trans
    { toFun := fun g i ↦ φ i (g i)
      invFun := fun r i ↦ (φ i).symm (r i)
      left_inv := fun g ↦ funext fun i ↦ (φ i).symm_apply_apply (g i)
      right_inv := fun r ↦ funext fun i ↦ (φ i).apply_symm_apply (r i)
      map_add' := fun g₁ g₂ ↦ funext fun i ↦ map_add (φ i) (g₁ i) (g₂ i)
      map_smul' := fun r g ↦ funext fun i ↦ (φ i).map_smul (r i) (g i) }⟩

end PiFaithfulLocalHelper

section ClassificationDedekind

variable {D M : Type*} [CommRing D] [IsDedekindDomain D] [AddCommGroup M] [Module D M]

/-- Over a Dedekind domain `D`, a `D`-module `M` is a faithful multiplication `D`-module if and
only if either `M ≃ₗ[D] D` or `M ≃ₗ[D] J` for some nonzero ideal `J ≠ ⊥` of `D`. -/
theorem faithfulSMul_and_isMultiplicationModule_iff_of_isDedekindDomain :
    FaithfulSMul D M ∧ IsMultiplicationModule D M ↔
      Nonempty (M ≃ₗ[D] D) ∨ ∃ J : Ideal D, J ≠ ⊥ ∧ Nonempty (M ≃ₗ[D] J) := by
  refine ⟨fun ⟨hfaith, hmult⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hfin : Module.Finite D M := IsMultiplicationModule.finite_of_isNoetherianRing
    have hnoeth : IsNoetherian D M := IsMultiplicationModule.isNoetherian_of_isNoetherianRing
    let T : Submodule D M :=
      { carrier := { x : M | ∃ d : D, d ≠ 0 ∧ d • x = 0 }
        zero_mem' := ⟨1, one_ne_zero, smul_zero 1⟩
        add_mem' := fun {x₁ x₂} ⟨d₁, hd₁0, h₁⟩ ⟨d₂, hd₂0, h₂⟩ ↦
          ⟨d₁ * d₂, mul_ne_zero hd₁0 hd₂0, by
            have h₁' : (d₁ * d₂) • x₁ = 0 := by
              rw [mul_comm, mul_smul, h₁, smul_zero]
            have h₂' : (d₁ * d₂) • x₂ = 0 := by
              rw [mul_smul, h₂, smul_zero]
            rw [smul_add, h₁', h₂', add_zero]⟩
        smul_mem' := fun r x ⟨d, hd0, hx⟩ ↦
          ⟨d, hd0, by rw [smul_comm d r x, hx, smul_zero]⟩ }
    obtain ⟨sT, hsT⟩ := IsNoetherian.noetherian T
    have hex_d : ∀ x : sT, ∃ d : D, d ≠ 0 ∧ d • (x : M) = 0 := fun x ↦ by
      have hxT : (x : M) ∈ T := hsT ▸ Submodule.subset_span x.property
      exact hxT
    choose d hd0 hdx using hex_d
    let d₀ : D := ∏ x ∈ sT.attach, d x
    have hd₀_ne : d₀ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun x _ ↦ hd0 x
    have hd₀_T : ∀ y ∈ T, d₀ • y = 0 := by
      intro y hy
      rw [← hsT] at hy
      refine Submodule.span_induction (fun x hx ↦ ?_) (smul_zero d₀)
        (fun u v _ _ hu hv ↦ by rw [smul_add, hu, hv, add_zero])
        (fun r u _ hu ↦ by rw [smul_comm d₀ r u, hu, smul_zero]) hy
      obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem d (Finset.mem_attach sT ⟨x, hx⟩)
      have hc_eq : d₀ = c * d ⟨x, hx⟩ := by
        change ∏ i ∈ sT.attach, d i = c * d ⟨x, hx⟩
        rw [hc, mul_comm]
      rw [hc_eq, mul_smul, hdx ⟨x, hx⟩, smul_zero]
    obtain ⟨A, hA⟩ := IsMultiplicationModule.exists_smul_top_eq T
    have hsmul_bot : (Ideal.span {d₀} * A) • (⊤ : Submodule D M) =
        (⊥ : Ideal D) • (⊤ : Submodule D M) := by
      rw [Submodule.bot_smul, mul_smul, ← hA, eq_bot_iff]
      refine Submodule.smul_le.mpr fun r hr y hy ↦ ?_
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hr
      rw [mul_comm d₀ c, mul_smul, hd₀_T y hy, smul_zero]
      exact Submodule.zero_mem _
    have hmul_bot : Ideal.span {d₀} * A = ⊥ :=
      (IsMultiplicationModule.smul_top_eq_smul_top_iff (R := D) (M := M)).mp hsmul_bot
    have hA_bot : A = ⊥ := by
      rw [eq_bot_iff]
      intro a ha
      have hmem : d₀ * a ∈ (⊥ : Ideal D) :=
        hmul_bot ▸ Ideal.mul_mem_mul (Ideal.mem_span_singleton_self d₀) ha
      exact (Submodule.mem_bot D).mpr
        ((mul_eq_zero.mp ((Submodule.mem_bot D).mp hmem)).resolve_left hd₀_ne)
    have hT_bot : T = ⊥ := by
      rw [hA, hA_bot, Submodule.bot_smul]
    let K := FractionRing D
    let M_K := LocalizedModule D⁰ M
    let f₀ : M →ₗ[D] M_K := LocalizedModule.mkLinearMap D⁰ M
    have hfaith_K : FaithfulSMul K M_K := IsLocalizedModule.faithfulSMul_of_finite K D⁰ f₀
    have hmult_K : IsMultiplicationModule K M_K :=
      IsLocalizedModule.isMultiplicationModule (S := K) D⁰ (f := f₀)
    obtain ⟨eK⟩ :=
      IsMultiplicationModule.nonempty_linearEquiv_self_of_isLocalRing (A := K) (M := M_K)
    let ψ : M →ₗ[D] K := (eK.symm.restrictScalars D).toLinearMap.comp f₀
    have hψ_inj : Function.Injective ψ := by
      refine eK.symm.injective.comp (LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr fun x hx ↦ ?_))
      rw [LinearMap.mem_ker] at hx
      have hmk_eq : IsLocalizedModule.mk' f₀ x (1 : D⁰) = IsLocalizedModule.mk' f₀ 0 (1 : D⁰) := by
        rw [IsLocalizedModule.mk'_one, IsLocalizedModule.mk'_one, map_zero, hx]
      obtain ⟨u, hu⟩ := (IsLocalizedModule.mk'_eq_mk'_iff f₀ x 0 1 1).mp hmk_eq
      have hu_smul : (u : D) • x = 0 := by
        simpa only [Submonoid.smul_def, one_smul, smul_zero] using hu.symm
      have hxT : x ∈ T := ⟨(u : D), mem_nonZeroDivisors_iff_ne_zero.mp u.property, hu_smul⟩
      rwa [hT_bot] at hxT
    obtain ⟨sM, hsM⟩ := hfin
    have hex_frac : ∀ x : sM, ∃ (num : D) (den : D⁰),
        IsLocalization.mk' K num den = ψ (x : M) := fun x ↦ by
      obtain ⟨⟨num, den⟩, hnd⟩ := IsLocalization.mk'_surjective D⁰ (ψ (x : M))
      exact ⟨num, den, hnd⟩
    choose num den hnd using hex_frac
    let u₀ : D⁰ := ∏ x ∈ sM.attach, den x
    have hu₀_ne : (u₀ : D) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp u₀.property
    let φ : M →ₗ[D] K := (u₀ : D) • ψ
    have hφ_inj : Function.Injective φ := fun x₁ x₂ hx ↦ by
      have huK_ne : algebraMap D K (u₀ : D) ≠ 0 :=
        mt IsFractionRing.to_map_eq_zero_iff.mp hu₀_ne
      have hsmul_eq : (u₀ : D) • ψ x₁ = (u₀ : D) • ψ x₂ := hx
      rw [Algebra.smul_def, Algebra.smul_def] at hsmul_eq
      exact hψ_inj (mul_left_cancel₀ huK_ne hsmul_eq)
    have hφ_mem : ∀ m : M, φ m ∈ LinearMap.range (Algebra.linearMap D K) := by
      intro m
      have hm_span : m ∈ Submodule.span D (sM : Set M) := hsM.symm ▸ Submodule.mem_top
      refine Submodule.span_induction (fun x hx ↦ ?_) (by simp)
        (fun x y _ _ hx hy ↦ by rw [map_add]; exact add_mem hx hy)
        (fun r x _ hx ↦ by rw [map_smul]; exact Submodule.smul_mem _ r hx) hm_span
      obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem den (Finset.mem_attach sM ⟨x, hx⟩)
      refine ⟨(c : D) * num ⟨x, hx⟩, ?_⟩
      change algebraMap D K ((c : D) * num ⟨x, hx⟩) = (u₀ : D) • ψ x
      have hval : (u₀ : D) = (c : D) * (den ⟨x, hx⟩ : D) := by
        rw [mul_comm]
        exact congrArg Subtype.val hc
      calc
        algebraMap D K ((c : D) * num ⟨x, hx⟩)
          = algebraMap D K (c : D) *
              (algebraMap D K (den ⟨x, hx⟩ : D) *
                IsLocalization.mk' K (num ⟨x, hx⟩) (den ⟨x, hx⟩)) := by
            rw [IsLocalization.mk'_spec', map_mul]
        _ = algebraMap D K ((c : D) * (den ⟨x, hx⟩ : D)) * ψ x := by
            rw [hnd ⟨x, hx⟩, map_mul, mul_assoc]
        _ = (u₀ : D) • ψ x := by
            rw [← hval, Algebra.smul_def]
    let eRange : D ≃ₗ[D] LinearMap.range (Algebra.linearMap D K) :=
      LinearEquiv.ofInjective (Algebra.linearMap D K) (IsFractionRing.injective D K)
    let φ' : M →ₗ[D] D :=
      eRange.symm.toLinearMap.comp (φ.codRestrict (LinearMap.range (Algebra.linearMap D K)) hφ_mem)
    have hφ'_inj : Function.Injective φ' :=
      eRange.symm.injective.comp fun x₁ x₂ h ↦ hφ_inj (congrArg Subtype.val h)
    let J : Ideal D := LinearMap.range φ'
    have hMJ : M ≃ₗ[D] J := LinearEquiv.ofInjective φ' hφ'_inj
    have hnontriv_M : Nontrivial M := by
      by_contra hnot
      rw [not_nontrivial_iff_subsingleton] at hnot
      exact one_ne_zero (α := D) (eq_of_smul_eq_smul (α := M) fun _ ↦ Subsingleton.elim _ _)
    have hJ_ne : J ≠ ⊥ := by
      intro hJ_bot
      obtain ⟨m, hm0⟩ := exists_ne (0 : M)
      have hmem : φ' m ∈ J := LinearMap.mem_range_self φ' m
      rw [hJ_bot, Submodule.mem_bot] at hmem
      exact hm0 (hφ'_inj (hmem.trans (map_zero φ').symm))
    exact Or.inr ⟨J, hJ_ne, ⟨hMJ⟩⟩
  · rcases h with hD | ⟨J, hJ_ne, ⟨e⟩⟩
    · obtain ⟨e⟩ := hD
      refine ⟨⟨fun {r₁ r₂} h ↦ ?_⟩, LinearEquiv.isMultiplicationModule e.symm⟩
      simpa only [map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one] using
        congrArg e (h (e.symm 1))
    · refine ⟨⟨fun {r₁ r₂} h ↦ ?_⟩, LinearEquiv.isMultiplicationModule e.symm⟩
      obtain ⟨b, hbJ, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ_ne
      have heq : (r₁ • (⟨b, hbJ⟩ : J)).val = (r₂ • (⟨b, hbJ⟩ : J)).val := by
        have h_app := congrArg e (h (e.symm ⟨b, hbJ⟩))
        rw [map_smul, map_smul, LinearEquiv.apply_symm_apply] at h_app
        exact congrArg Subtype.val h_app
      exact mul_right_cancel₀ hb0 heq

@[instance_reducible]
private def quotientAnnihilatorModule {R N : Type*} [CommRing R] [AddCommGroup N] [Module R N] :
    Module (R ⧸ Module.annihilator R N) N where
  smul q x :=
    Quotient.liftOn' q (fun r ↦ r • x) fun r₁ r₂ h ↦ by
      have hsub : r₁ - r₂ ∈ Module.annihilator R N :=
        (Submodule.quotientRel_def _).mp h
      have h0 : (r₁ - r₂) • x = 0 := by
        simpa only [neg_sub, neg_smul, neg_eq_zero] using
          Module.mem_annihilator.mp hsub x
      exact sub_eq_zero.mp (by rwa [sub_smul] at h0)
  one_smul := one_smul R
  mul_smul q₁ q₂ x := by
    obtain ⟨r₁, rfl⟩ := Ideal.Quotient.mk_surjective q₁
    obtain ⟨r₂, rfl⟩ := Ideal.Quotient.mk_surjective q₂
    exact mul_smul r₁ r₂ x
  smul_zero q := by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact smul_zero r
  smul_add q x y := by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact smul_add r x y
  add_smul q₁ q₂ x := by
    obtain ⟨r₁, rfl⟩ := Ideal.Quotient.mk_surjective q₁
    obtain ⟨r₂, rfl⟩ := Ideal.Quotient.mk_surjective q₂
    exact add_smul r₁ r₂ x
  zero_smul := zero_smul R

/-- Over a Dedekind domain `D`, a `D`-module `M` is a multiplication `D`-module if and only if
`M ≃ₗ[D] D`, or `M ≃ₗ[D] D ⧸ I` for some nonzero ideal `I ≠ ⊥` of `D`, or `M ≃ₗ[D] J` for some
nonzero ideal `J ≠ ⊥` of `D`. -/
theorem isMultiplicationModule_iff_of_isDedekindDomain :
    IsMultiplicationModule D M ↔
      Nonempty (M ≃ₗ[D] D) ∨
        (∃ I : Ideal D, I ≠ ⊥ ∧ Nonempty (M ≃ₗ[D] D ⧸ I)) ∨
        ∃ J : Ideal D, J ≠ ⊥ ∧ Nonempty (M ≃ₗ[D] J) := by
  refine ⟨fun hmult ↦ ?_, fun h ↦ ?_⟩
  · let I : Ideal D := Module.annihilator D M
    rcases eq_or_ne I ⊥ with hI_bot | hI_ne_bot
    · have hfaith : FaithfulSMul D M := Module.annihilator_eq_bot.mp hI_bot
      rcases faithfulSMul_and_isMultiplicationModule_iff_of_isDedekindDomain.mp ⟨hfaith, hmult⟩ with
        hD | hJ
      · exact Or.inl hD
      · exact Or.inr (Or.inr hJ)
    · rcases eq_or_ne I ⊤ with hI_top | _
      · have hsub_M : Subsingleton M := subsingleton_of_forall_eq 0 fun m ↦ by
          have h1 : (1 : D) ∈ I := hI_top ▸ Submodule.mem_top
          simpa only [one_smul] using Module.mem_annihilator.mp h1 m
        have hsub_Q : Subsingleton (D ⧸ I) := Ideal.Quotient.subsingleton_iff.mpr hI_top
        refine Or.inr (Or.inl ⟨I, hI_ne_bot, ⟨?_⟩⟩)
        exact
          { toFun := fun _ ↦ 0
            invFun := fun _ ↦ 0
            left_inv := fun _ ↦ Subsingleton.elim _ _
            right_inv := fun _ ↦ Subsingleton.elim _ _
            map_add' := fun _ _ ↦ Subsingleton.elim _ _
            map_smul' := fun _ _ ↦ Subsingleton.elim _ _ }
      · let B := D ⧸ I
        let _ : Module B M := quotientAnnihilatorModule
        have hsmul_mk : ∀ (d : D) (m : M), Ideal.Quotient.mk I d • m = d • m := fun _ _ ↦ rfl
        have : IsScalarTower D B M :=
          { smul_assoc := fun d b m ↦ by
              obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective b
              change Ideal.Quotient.mk I (d * r) • m = d • (Ideal.Quotient.mk I r • m)
              rw [hsmul_mk, hsmul_mk, mul_smul] }
        have hfaith_B : FaithfulSMul B M :=
          { eq_of_smul_eq_smul := fun {b₁ b₂} hb ↦ by
              obtain ⟨r₁, rfl⟩ := Ideal.Quotient.mk_surjective b₁
              obtain ⟨r₂, rfl⟩ := Ideal.Quotient.mk_surjective b₂
              refine Ideal.Quotient.eq.mpr (Module.mem_annihilator.mpr fun m ↦ ?_)
              rw [sub_smul, sub_eq_zero]
              exact hb m }
        have hmult_B : IsMultiplicationModule B M :=
          (Ideal.Quotient.isMultiplicationModule_iff I).mp hmult
        have hnoeth_B : IsNoetherianRing B :=
          isNoetherianRing_of_surjective D B (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
        have hmin_B : (minimalPrimes B).Finite := minimalPrimes.finite_of_isNoetherianRing B
        have hall_prime_max_B : ∀ P : Ideal B, P.IsPrime → P.IsMaximal := by
          intro P hP
          have hp_prime : (P.comap (Ideal.Quotient.mk I)).IsPrime := hP.comap _
          have hI_le_p : I ≤ P.comap (Ideal.Quotient.mk I) := fun x hx ↦ by
            rw [Ideal.mem_comap, (Ideal.Quotient.eq_zero_iff_mem).mpr hx]
            exact P.zero_mem
          have hp_ne_bot : P.comap (Ideal.Quotient.mk I) ≠ ⊥ := fun hp0 ↦
            hI_ne_bot (le_bot_iff.mp (hp0 ▸ hI_le_p))
          have hp_max : (P.comap (Ideal.Quotient.mk I)).IsMaximal := hp_prime.isMaximal hp_ne_bot
          refine Ideal.isMaximal_def.mpr ⟨hP.ne_top, fun Q hPQ ↦ ?_⟩
          have hlt_comap : P.comap (Ideal.Quotient.mk I) < Q.comap (Ideal.Quotient.mk I) := by
            refine lt_of_le_of_ne (Ideal.comap_mono hPQ.le) fun heq ↦ hPQ.ne ?_
            rw [← Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective P,
              ← Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective Q, heq]
          have htop : Q.comap (Ideal.Quotient.mk I) = ⊤ :=
            (Ideal.isMaximal_def.mp hp_max).2 _ hlt_comap
          rw [← Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective Q, htop, Ideal.map_top]
        obtain ⟨n, B_i, hcomm_i, hB_i, ⟨eB⟩⟩ :=
          (isMultiplicationRing_iff_exists_pi_dedekind_or_artinian_local_pir hmin_B).mp
            inferInstance
        have hloc_i : ∀ i : Fin n, IsLocalRing (B_i i) := fun i ↦ by
          rcases hB_i i with hded | ⟨_, hloc, _⟩
          · let π_i : B →+* B_i i := (Pi.evalRingHom B_i i).comp eB.toRingHom
            have hπ_surj : Function.Surjective π_i :=
              (Function.surjective_eval i).comp eB.surjective
            have hbot_prime : (⊥ : Ideal (B_i i)).IsPrime := inferInstance
            have hcomap_max : ((⊥ : Ideal (B_i i)).comap π_i).IsMaximal :=
              hall_prime_max_B _ (hbot_prime.comap π_i)
            have hbot_max : (⊥ : Ideal (B_i i)).IsMaximal := by
              refine Ideal.isMaximal_def.mpr ⟨bot_ne_top, fun Q hQ ↦ ?_⟩
              have hlt : (⊥ : Ideal (B_i i)).comap π_i < Q.comap π_i := by
                refine lt_of_le_of_ne (Ideal.comap_mono hQ.le) fun heq ↦ hQ.ne ?_
                rw [← Ideal.map_comap_of_surjective π_i hπ_surj ⊥,
                  ← Ideal.map_comap_of_surjective π_i hπ_surj Q, heq]
              have htop : Q.comap π_i = ⊤ := (Ideal.isMaximal_def.mp hcomap_max).2 _ hlt
              rw [← Ideal.map_comap_of_surjective π_i hπ_surj Q, htop, Ideal.map_top]
            refine IsLocalRing.of_unique_max_ideal ⟨⊥, hbot_max, fun Q hQ ↦ ?_⟩
            by_contra hQ_ne
            exact hQ.ne_top ((Ideal.isMaximal_def.mp hbot_max).2 Q (Ne.bot_lt hQ_ne))
          · exact hloc
        let M_pi : Type _ := M
        let _ : AddCommGroup M_pi := ‹AddCommGroup M›
        let _ : Module (∀ i, B_i i) M_pi := Module.compHom M eB.symm.toRingHom
        have hsmul_pi : ∀ (r : ∀ i, B_i i) (m : M_pi), r • m = (eB.symm r : B) • (m : M) :=
          fun _ _ ↦ rfl
        have hmult_pi : IsMultiplicationModule (∀ i, B_i i) M_pi :=
          (RingHom.isMultiplicationModule_iff_of_surjective
            (f := eB.symm.toRingHom) eB.symm.surjective
            fun r m ↦ (hsmul_pi r m).symm).mpr hmult_B
        have hfaith_pi : FaithfulSMul (∀ i, B_i i) M_pi :=
          { eq_of_smul_eq_smul := fun {r₁ r₂} hr ↦
              eB.symm.injective (eq_of_smul_eq_smul (α := M) hr) }
        obtain ⟨e_pi⟩ := nonempty_linearEquiv_self_of_pi_local B_i M_pi
        let e_BM : M ≃ₗ[B] B :=
          { toFun := fun m ↦ eB.symm (e_pi m)
            invFun := fun b ↦ e_pi.symm (eB b)
            left_inv := fun m ↦ by simp
            right_inv := fun b ↦ by simp
            map_add' := fun m₁ m₂ ↦ by rw [map_add, map_add]
            map_smul' := fun b m ↦ by
              have hbm : (b • m : M) = (eB b : ∀ i, B_i i) • (m : M_pi) := by
                change b • m = (eB.symm (eB b) : B) • m
                rw [eB.symm_apply_apply]
              change eB.symm (e_pi (b • m)) = b * eB.symm (e_pi m)
              rw [hbm, e_pi.map_smul, smul_eq_mul, map_mul, eB.symm_apply_apply] }
        exact Or.inr (Or.inl ⟨I, hI_ne_bot, ⟨e_BM.restrictScalars D⟩⟩)
  · rcases h with hD | ⟨I, _, ⟨e⟩⟩ | ⟨J, _, ⟨e⟩⟩
    · obtain ⟨e⟩ := hD
      exact LinearEquiv.isMultiplicationModule e.symm
    · exact LinearEquiv.isMultiplicationModule e.symm
    · exact LinearEquiv.isMultiplicationModule e.symm

end ClassificationDedekind

/-! ### Concrete benchmark witnesses on `ℤ`, `ZMod 4`, and `ℤ × ZMod 4` -/

section Benchmarks

/-- Positive benchmark on `ℤ`: the ring of integers is a Dedekind domain and a multiplication ring
with unique minimal prime ideal `⊥`. -/
theorem isDedekindDomain_and_minimalPrimes_eq_singleton_bot_int :
    IsDedekindDomain ℤ ∧ IsMultiplicationRing ℤ ∧ minimalPrimes ℤ = {⊥} :=
  ⟨inferInstance, inferInstance, IsDomain.minimalPrimes_eq_singleton_bot ℤ⟩

private lemma zmod_four_cases (x : ZMod 4) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
  rw [← one_mul x]
  fin_cases x <;> decide

private lemma zmod_four_isUnit_iff (x : ZMod 4) : IsUnit x ↔ x = 1 ∨ x = 3 := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · obtain ⟨y, hy⟩ := hx.exists_right_inv
    rcases zmod_four_cases x with rfl | rfl | rfl | rfl
    · exfalso
      rcases zmod_four_cases y with rfl | rfl | rfl | rfl <;> revert hy <;> decide
    · exact Or.inl rfl
    · exfalso
      rcases zmod_four_cases y with rfl | rfl | rfl | rfl <;> revert hy <;> decide
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact isUnit_one
    · exact ⟨⟨3, 3, by decide, by decide⟩, rfl⟩

private lemma zmod_four_mem_span_two_iff (x : ZMod 4) :
    x ∈ Ideal.span {(2 : ZMod 4)} ↔ x = 0 ∨ x = 2 := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hx
    fin_cases c <;> decide
  · rintro (rfl | rfl)
    · exact Submodule.zero_mem _
    · exact Ideal.mem_span_singleton_self 2

private lemma isLocalRing_zmod_four : IsLocalRing (ZMod 4) := by
  have : Fact (1 < 4) := ⟨by decide⟩
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a ↦ ?_
  rw [zmod_four_isUnit_iff, zmod_four_isUnit_iff]
  rcases zmod_four_cases a with rfl | rfl | rfl | rfl <;> decide

/-- The `4`-element ring `ZMod 4` is an Artinian local principal ideal multiplication ring. -/
theorem isMultiplicationRing_and_isArtinianRing_and_isPrincipalIdealRing_zmod_four :
    IsMultiplicationRing (ZMod 4) ∧ IsArtinianRing (ZMod 4) ∧
      IsLocalRing (ZMod 4) ∧ IsPrincipalIdealRing (ZMod 4) := by
  let _ : IsLocalRing (ZMod 4) := isLocalRing_zmod_four
  have hmult : IsMultiplicationRing (ZMod 4) :=
    RingHom.isMultiplicationRing_of_surjective
      (f := Int.castRingHom (ZMod 4)) ZMod.intCast_surjective
  have hpir : IsPrincipalIdealRing (ZMod 4) :=
    IsMultiplicationRing.isPrincipalIdealRing_of_isLocalRing
  have hart : IsArtinianRing (ZMod 4) := Finite.wellFounded_of_trans_of_irrefl _
  exact ⟨hmult, hart, isLocalRing_zmod_four, hpir⟩

/-- The unique minimal prime ideal of `ZMod 4` is the principal ideal `(2)`. -/
theorem minimalPrimes_zmod_four :
    minimalPrimes (ZMod 4) = {Ideal.span {(2 : ZMod 4)}} := by
  let _ : IsLocalRing (ZMod 4) := isLocalRing_zmod_four
  have hmult : IsMultiplicationRing (ZMod 4) :=
    isMultiplicationRing_and_isArtinianRing_and_isPrincipalIdealRing_zmod_four.1
  have hm_eq : IsLocalRing.maximalIdeal (ZMod 4) = Ideal.span {(2 : ZMod 4)} := by
    ext x
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, zmod_four_isUnit_iff,
      zmod_four_mem_span_two_iff]
    rcases zmod_four_cases x with rfl | rfl | rfl | rfl <;> decide
  have hnil : IsNilpotent (IsLocalRing.maximalIdeal (ZMod 4)) := by
    refine ⟨2, ?_⟩
    rw [hm_eq, Ideal.span_singleton_pow, show (2 : ZMod 4) ^ 2 = 0 by decide,
      Ideal.span_singleton_zero, Ideal.zero_eq_bot]
  rw [IsMultiplicationRing.minimalPrimes_eq_singleton_maximalIdeal_of_isNilpotent hnil, hm_eq]

/-- Mixed Alsuraiheed--Bavula benchmark on `ℤ × ZMod 4`: the ring `ℤ × ZMod 4` is a Noetherian
multiplication ring with finitely many minimal prime ideals, decomposing into the Dedekind domain
`ℤ` and the Artinian local principal ideal ring `ZMod 4`. -/
theorem exists_pi_dedekind_and_artinian_local_pir_int_prod_zmod_four :
    IsMultiplicationRing (ℤ × ZMod 4) ∧
      IsNoetherianRing (ℤ × ZMod 4) ∧
      (minimalPrimes (ℤ × ZMod 4)).Finite ∧
      ∃ (D : Fin 2 → Type) (_ : ∀ i, CommRing (D i)),
        IsDedekindDomain (D 0) ∧
        (IsArtinianRing (D 1) ∧ IsLocalRing (D 1) ∧ IsPrincipalIdealRing (D 1)) ∧
        Nonempty ((ℤ × ZMod 4) ≃+* ∀ i : Fin 2, D i) := by
  let D : Fin 2 → Type := Fin.cases ℤ (fun _ ↦ ZMod 4)
  let instComm : ∀ i : Fin 2, CommRing (D i) := fun i ↦
    Fin.cases (inferInstance : CommRing ℤ) (fun _ ↦ (inferInstance : CommRing (ZMod 4))) i
  let _ : ∀ i : Fin 2, CommRing (D i) := instComm
  have hZMod := isMultiplicationRing_and_isArtinianRing_and_isPrincipalIdealRing_zmod_four
  have hD : ∀ i : Fin 2, IsDedekindDomain (D i) ∨
      (IsArtinianRing (D i) ∧ IsLocalRing (D i) ∧ IsPrincipalIdealRing (D i)) :=
    Fin.cases (Or.inl (show IsDedekindDomain ℤ from inferInstance))
      (fun _ ↦ Or.inr ⟨hZMod.2.1, hZMod.2.2.1, hZMod.2.2.2⟩)
  let e : (ℤ × ZMod 4) ≃+* ∀ i : Fin 2, D i := (RingEquiv.piFinTwo D).symm
  obtain ⟨hmult, hnoeth, hmin⟩ :=
    RingEquiv.isMultiplicationRing_and_isNoetherianRing_of_pi e hD
  exact ⟨hmult, hnoeth, hmin, D, instComm, show IsDedekindDomain ℤ from inferInstance,
    ⟨hZMod.2.1, hZMod.2.2.1, hZMod.2.2.2⟩, ⟨e⟩⟩

/-- Module classification benchmark over the Dedekind domain `ℤ`: `ℤ ⧸ (4)` is an unfaithful
multiplication `ℤ`-module, while `(2) ≤ ℤ` is a faithful multiplication `ℤ`-module. -/
theorem isMultiplicationModule_int_quotient_span_four_and_span_two :
    IsMultiplicationModule ℤ (ℤ ⧸ Ideal.span {(4 : ℤ)}) ∧
      ¬ FaithfulSMul ℤ (ℤ ⧸ Ideal.span {(4 : ℤ)}) ∧
      FaithfulSMul ℤ (Ideal.span {(2 : ℤ)}) ∧
      IsMultiplicationModule ℤ (Ideal.span {(2 : ℤ)}) := by
  refine ⟨inferInstance, fun hfaith ↦ ?_, ?_, inferInstance⟩
  · have h40 : (4 : ℤ) = 0 :=
      eq_of_smul_eq_smul (α := ℤ ⧸ Ideal.span {(4 : ℤ)}) fun q ↦ by
        obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective q
        rw [zero_smul]
        change Ideal.Quotient.mk (Ideal.span {(4 : ℤ)}) (4 * z) = 0
        exact (Ideal.Quotient.eq_zero_iff_mem).mpr
          (Ideal.mem_span_singleton.mpr ⟨z, rfl⟩)
    omega
  · exact
      (faithfulSMul_and_isMultiplicationModule_iff_of_isDedekindDomain
        (D := ℤ) (M := Ideal.span {(2 : ℤ)})).mpr
        (Or.inr ⟨Ideal.span {(2 : ℤ)},
          mt Ideal.span_singleton_eq_bot.mp (by decide), ⟨LinearEquiv.refl ℤ _⟩⟩) |>.1

end Benchmarks

end PaperLib
