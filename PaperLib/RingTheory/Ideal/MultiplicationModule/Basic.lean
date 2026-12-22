module

public import Mathlib.RingTheory.DedekindDomain.Basic

import Mathlib.RingTheory.DedekindDomain.Ideal.Basic
import Mathlib.RingTheory.Int.Basic

/-!
# Multiplication Rings, Multiplication Modules, Permanence Laws, and the Companion Ideal

Over a semiring $R$, $R$ is a **multiplication ring** (`IsMultiplicationRing R`) if whenever
$J \le I$ are left ideals of $R$, there exists a left ideal $K \le R$ with $J = K \cdot I$; and a
left $R$-module $M$ is a **multiplication module** (`IsMultiplicationModule R M`) if every
submodule $N \le M$ has the form $N = I \cdot \top$ for some left ideal $I \le R$.

This module establishes the foundational characterization and permanence theory of multiplication
rings and multiplication modules, together with the companion ideal $\theta_R(M)$
(`Module.companionIdeal`) and its Noetherian finiteness consequences:

1. **Ideal-as-module characterization**: $R$ is a multiplication ring if and only if every left
   ideal $I \le R$ is a multiplication $R$-module
   (`isMultiplicationRing_iff_forall_ideal_isMultiplicationModule`).
2. **Colon-ideal characterization and cyclic modules**: over a commutative semiring $R$, $M$ is a
   multiplication $R$-module if and only if $(N :_R M) \cdot \top = N$ for every submodule
   $N \le M$ (`isMultiplicationModule_iff_colon_univ_smul_top`), and every cyclic $R$-module is a
   multiplication module (`IsMultiplicationModule.of_span_singleton_eq_top`).
3. **Permanence and classical examples**: stability of multiplication rings under ring equivalences,
   surjective ring homomorphisms, quotient rings, localizations, finite products, commutative
   principal ideal rings, and Dedekind domains; and stability of multiplication modules under linear
   equivalences, surjective linear maps, quotient modules, scalar change along surjective ring
   homomorphisms, module localizations, and componentwise actions over finite product semirings.
4. **Companion ideal $\theta_R(M)$ and Noetherian finite generation**: for
   $\theta_R(M) = \bigsqcup_{x \in M} (R x :_R M)$, one has
   $\mathrm{ann}_R(M) \le \theta_R(M)$, $I \le \theta_R(I)$ for ideals $I \le R$, and when $M$ is a
   multiplication $R$-module, $\theta_R(M) \cdot \top = \top$, so finite generation of
   $\theta_R(M)$ (in particular, $R$ Noetherian) forces $M$ to be finitely generated and Noetherian.

## Main declarations

- `IsMultiplicationRing`, `isMultiplicationRing_def`, `isMultiplicationRing_iff`,
  `IsMultiplicationRing.exists_mul_eq_of_le`, `IsMultiplicationRing.instOfSubsingleton`:
  multiplication rings and basic API.
- `IsMultiplicationModule`, `isMultiplicationModule_def`, `isMultiplicationModule_iff`,
  `IsMultiplicationModule.exists_smul_top_eq`, `IsMultiplicationModule.instOfSubsingleton`:
  multiplication modules and basic API.
- `Ideal.map_subtype_smul_top`, `Ideal.instIsMultiplicationModule`,
  `isMultiplicationRing_iff_forall_ideal_isMultiplicationModule`:
  characterization of multiplication rings via left ideals viewed as modules.
- `IsMultiplicationModule.colon_univ_smul_top`,
  `isMultiplicationModule_iff_colon_univ_smul_top`,
  `Submodule.colon_univ_eq_annihilator_quotient`, `Submodule.annihilator_le_colon_univ`,
  `IsMultiplicationModule.of_span_singleton_eq_top`,
  `IsMultiplicationModule.of_exists_span_singleton_eq_top`, `IsMultiplicationModule.instSelf`,
  `Ideal.Quotient.instIsMultiplicationModule`:
  colon-ideal characterization and cyclic module instances.
- `RingHom.isMultiplicationRing_of_surjective`, `RingEquiv.isMultiplicationRing`,
  `RingEquiv.isMultiplicationRing_iff`, `Ideal.Quotient.instIsMultiplicationRing`,
  `IsLocalization.isMultiplicationRing`, `Localization.instIsMultiplicationRing`,
  `Localization.AtPrime.instIsMultiplicationRing`, `Pi.instIsMultiplicationRing`,
  `isMultiplicationRing_pi_iff`, `Prod.instIsMultiplicationRing`,
  `isMultiplicationRing_prod_iff`, `IsPrincipalIdealRing.isMultiplicationRing`,
  `IsDedekindDomain.isMultiplicationRing`:
  permanence laws and standard examples for multiplication rings.
- `LinearMap.isMultiplicationModule_of_surjective`, `LinearEquiv.isMultiplicationModule`,
  `LinearEquiv.isMultiplicationModule_iff`, `Submodule.Quotient.instIsMultiplicationModule`,
  `RingHom.isMultiplicationModule_iff_of_surjective`,
  `Algebra.isMultiplicationModule_iff_of_surjective`,
  `Ideal.Quotient.isMultiplicationModule_iff`, `IsLocalizedModule.isMultiplicationModule`,
  `LocalizedModule.instIsMultiplicationModule`, `Pi.instIsMultiplicationModule`,
  `isMultiplicationModule_pi_iff`:
  permanence laws for multiplication modules.
- `Submodule.cyclicSubmodules`, `Module.companionIdeal`,
  `Module.companionIdeal_eq_sSup_cyclicSubmodules`, `Module.annihilator_le_companionIdeal`,
  `Ideal.le_companionIdeal`, `IsMultiplicationModule.companionIdeal_smul_top`,
  `IsMultiplicationModule.finite_of_fg_companionIdeal`,
  `IsMultiplicationModule.finite_of_isNoetherianRing`,
  `IsMultiplicationModule.isNoetherian_of_isNoetherianRing`:
  cyclic submodules, the companion ideal $\theta_R(M)$, and Noetherian finite generation.
- `isMultiplicationRing_int`, `isMultiplicationRing_int_prod_zmod_four`,
  `isMultiplicationModule_int_span_two`, `not_isMultiplicationModule_int_prod_int`:
  concrete non-vacuity and sharpness witnesses.

## References

* Volodymyr Bavula, *Classification of multiplication modules over multiplication rings with
  finitely many minimal primes*, arXiv:2312.17170 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

/-! ### Core classes and definitional API -/

/-- A semiring `R` is a **multiplication ring** if whenever `J ≤ I` are left ideals of `R`, there
exists a left ideal `K` of `R` such that `J = K * I`. -/
class IsMultiplicationRing (R : Type*) [Semiring R] : Prop where
  /-- Every containment `J ≤ I` of left ideals of `R` is witnessed by a left ideal factor `K` with
  `J = K * I`. -/
  exists_ideal_mul_eq : ∀ ⦃I J : Ideal R⦄, J ≤ I → ∃ K : Ideal R, J = K * I

/-- Definitional characterization of `IsMultiplicationRing`. -/
theorem isMultiplicationRing_def {R : Type*} [Semiring R] :
    IsMultiplicationRing R ↔ ∀ ⦃I J : Ideal R⦄, J ≤ I → ∃ K : Ideal R, J = K * I :=
  ⟨fun h ↦ h.exists_ideal_mul_eq, fun h ↦ ⟨h⟩⟩

/-- Equivalence unfolding `IsMultiplicationRing R` to ideal factorization under containment. -/
@[grind =]
theorem isMultiplicationRing_iff {R : Type*} [Semiring R] :
    IsMultiplicationRing R ↔ ∀ ⦃I J : Ideal R⦄, J ≤ I → ∃ K : Ideal R, J = K * I :=
  isMultiplicationRing_def

/-- In a multiplication ring `R`, if `J ≤ I` are left ideals, then `J = K * I` for some left ideal
`K` of `R`. -/
theorem IsMultiplicationRing.exists_mul_eq_of_le {R : Type*} [Semiring R]
    [IsMultiplicationRing R] {I J : Ideal R} (hJI : J ≤ I) :
    ∃ K : Ideal R, J = K * I :=
  IsMultiplicationRing.exists_ideal_mul_eq hJI

/-- Any subsingleton semiring is a multiplication ring. -/
instance IsMultiplicationRing.instOfSubsingleton {R : Type*} [Semiring R] [Subsingleton R] :
    IsMultiplicationRing R where
  exists_ideal_mul_eq {_ _} _ := ⟨⊥, Subsingleton.elim _ _⟩

/-- A left `R`-module `M` over a semiring `R` is a **multiplication module** if every submodule
`N` of `M` equals `I • (⊤ : Submodule R M)` for some left ideal `I` of `R`. -/
class IsMultiplicationModule (R M : Type*) [Semiring R] [AddCommMonoid M] [Module R M] : Prop where
  /-- Every submodule `N` of `M` is generated by scaling `⊤` by some left ideal `I` of `R`. -/
  exists_ideal_smul_top_eq : ∀ N : Submodule R M, ∃ I : Ideal R, N = I • (⊤ : Submodule R M)

/-- Definitional characterization of `IsMultiplicationModule`. -/
theorem isMultiplicationModule_def {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] :
    IsMultiplicationModule R M ↔
      ∀ N : Submodule R M, ∃ I : Ideal R, N = I • (⊤ : Submodule R M) :=
  ⟨fun h ↦ h.exists_ideal_smul_top_eq, fun h ↦ ⟨h⟩⟩

/-- Equivalence unfolding `IsMultiplicationModule R M` to ideal-multiple generation of every
submodule. -/
@[grind =]
theorem isMultiplicationModule_iff {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] :
    IsMultiplicationModule R M ↔
      ∀ N : Submodule R M, ∃ I : Ideal R, N = I • (⊤ : Submodule R M) :=
  isMultiplicationModule_def

/-- Every submodule `N` of a multiplication `R`-module `M` satisfies `N = I • ⊤` for some left
ideal `I` of `R`. -/
theorem IsMultiplicationModule.exists_smul_top_eq {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] [IsMultiplicationModule R M] (N : Submodule R M) :
    ∃ I : Ideal R, N = I • (⊤ : Submodule R M) :=
  IsMultiplicationModule.exists_ideal_smul_top_eq N

/-- Any subsingleton module is a multiplication module. -/
instance IsMultiplicationModule.instOfSubsingleton {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] [Subsingleton M] : IsMultiplicationModule R M where
  exists_ideal_smul_top_eq _ := ⟨⊥, Subsingleton.elim _ _⟩

/-! ### Ideal-as-module characterization -/

section IdealAsModule

variable {R : Type*} [Semiring R]

/-- Viewing a left ideal `I` of `R` as a left `R`-module, pushing forward `K • ⊤` along `I.subtype`
recovers the ideal product `K * I`. -/
theorem Ideal.map_subtype_smul_top (K I : Ideal R) :
    (K • (⊤ : Submodule R I)).map I.subtype = K * I := by
  rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype, Ideal.smul_eq_mul]

/-- Every left ideal of a multiplication semiring `R`, viewed as a left `R`-module, is a
multiplication `R`-module. -/
instance Ideal.instIsMultiplicationModule [IsMultiplicationRing R] (I : Ideal R) :
    IsMultiplicationModule R I where
  exists_ideal_smul_top_eq N := by
    obtain ⟨K, hK⟩ := IsMultiplicationRing.exists_mul_eq_of_le (Submodule.map_subtype_le I N)
    refine ⟨K, Submodule.map_injective_of_injective I.injective_subtype ?_⟩
    rw [Ideal.map_subtype_smul_top, hK]

/-- A semiring `R` is a multiplication ring if and only if every left ideal `I` of `R` is a
multiplication `R`-module. -/
theorem isMultiplicationRing_iff_forall_ideal_isMultiplicationModule :
    IsMultiplicationRing R ↔ ∀ I : Ideal R, IsMultiplicationModule R I := by
  refine ⟨fun _ I ↦ inferInstance, fun h ↦ ⟨fun {I J} hJI ↦ ?_⟩⟩
  have hI := h I
  obtain ⟨K, hK⟩ := IsMultiplicationModule.exists_smul_top_eq (Submodule.comap I.subtype J)
  refine ⟨K, ?_⟩
  have hmap : (Submodule.comap I.subtype J).map I.subtype = J :=
    Submodule.map_comap_eq_self (I.range_subtype.symm ▸ hJI)
  rw [← hmap, hK, Ideal.map_subtype_smul_top]

end IdealAsModule

/-! ### Colon characterization and cyclic modules -/

section ColonCommSemiring

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

private lemma colon_univ_smul_top_le (N : Submodule R M) :
    (N.colon Set.univ) • (⊤ : Submodule R M) ≤ N :=
  Submodule.smul_le.mpr fun _ hr m _ ↦ Submodule.mem_colon.mp hr m (Set.mem_univ m)

/-- Over a commutative semiring `R`, every submodule `N` of a multiplication `R`-module `M` equals
`(N.colon Set.univ) • ⊤`. -/
@[simp, grind =]
theorem IsMultiplicationModule.colon_univ_smul_top [IsMultiplicationModule R M]
    (N : Submodule R M) :
    (N.colon Set.univ) • (⊤ : Submodule R M) = N := by
  refine le_antisymm (colon_univ_smul_top_le N) ?_
  obtain ⟨I, hI⟩ := IsMultiplicationModule.exists_smul_top_eq N
  have hle : I ≤ N.colon Set.univ := by
    intro r hr
    rw [Submodule.mem_colon]
    intro m _
    rw [hI]
    exact Submodule.smul_mem_smul hr Submodule.mem_top
  exact hI.trans_le (Submodule.smul_mono_left hle)

/-- Over a commutative semiring `R`, `M` is a multiplication `R`-module if and only if
`(N.colon Set.univ) • ⊤ = N` for every submodule `N` of `M`. -/
theorem isMultiplicationModule_iff_colon_univ_smul_top :
    IsMultiplicationModule R M ↔
      ∀ N : Submodule R M, (N.colon Set.univ) • (⊤ : Submodule R M) = N :=
  ⟨fun _ N ↦ IsMultiplicationModule.colon_univ_smul_top N, fun h ↦ ⟨fun N ↦ ⟨_, (h N).symm⟩⟩⟩

/-- The module annihilator `Module.annihilator R M` is contained in the full-module colon ideal
`N.colon Set.univ` of every submodule `N` of `M`. -/
theorem Submodule.annihilator_le_colon_univ (N : Submodule R M) :
    Module.annihilator R M ≤ N.colon Set.univ := by
  intro r hr
  rw [Submodule.mem_colon]
  intro m _
  rw [Module.mem_annihilator.mp hr m]
  exact N.zero_mem

/-- Over a commutative semiring `R`, any module generated by a single element `x` (`R ∙ x = ⊤`) is
a multiplication `R`-module. -/
theorem IsMultiplicationModule.of_span_singleton_eq_top {x : M}
    (hx : Submodule.span R {x} = ⊤) : IsMultiplicationModule R M := by
  refine isMultiplicationModule_iff_colon_univ_smul_top.mpr fun N ↦ ?_
  refine le_antisymm (colon_univ_smul_top_le N) fun y hy ↦ ?_
  have hy_span : y ∈ Submodule.span R {x} := hx.symm ▸ Submodule.mem_top
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hy_span
  have hr : r ∈ N.colon Set.univ := by
    rw [Submodule.mem_colon]
    intro m _
    have hm_span : m ∈ Submodule.span R {x} := hx.symm ▸ Submodule.mem_top
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hm_span
    rw [smul_comm r s x]
    exact N.smul_mem s hy
  exact Submodule.smul_mem_smul hr Submodule.mem_top

/-- Over a commutative semiring `R`, every cyclic `R`-module (`∃ x : M, R ∙ x = ⊤`) is a
multiplication `R`-module. -/
theorem IsMultiplicationModule.of_exists_span_singleton_eq_top
    (h : ∃ x : M, Submodule.span R {x} = ⊤) : IsMultiplicationModule R M := by
  obtain ⟨x, hx⟩ := h
  exact IsMultiplicationModule.of_span_singleton_eq_top hx

/-- Every commutative semiring `R` is a multiplication module over itself. -/
instance IsMultiplicationModule.instSelf : IsMultiplicationModule R R :=
  IsMultiplicationModule.of_span_singleton_eq_top (x := (1 : R)) Ideal.span_singleton_one

end ColonCommSemiring

section ColonCommRing

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- For a submodule `N` of an `R`-module `M` over a commutative ring `R`, the colon ideal
`N.colon Set.univ` equals the module annihilator `Module.annihilator R (M ⧸ N)` of the quotient. -/
theorem Submodule.colon_univ_eq_annihilator_quotient (N : Submodule R M) :
    N.colon Set.univ = Module.annihilator R (M ⧸ N) :=
  Submodule.annihilator_quotient.symm

/-- For any ideal `I` of a commutative ring `R`, the quotient `R ⧸ I` is a multiplication
`R`-module. -/
instance Ideal.Quotient.instIsMultiplicationModule (I : Ideal R) :
    IsMultiplicationModule R (R ⧸ I) := by
  refine IsMultiplicationModule.of_span_singleton_eq_top (x := Ideal.Quotient.mk I 1) ?_
  rw [eq_top_iff]
  intro q _
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
  refine Submodule.mem_span_singleton.mpr ⟨r, ?_⟩
  rw [← Ideal.Quotient.mk_eq_mk, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one,
    Ideal.Quotient.mk_eq_mk]

end ColonCommRing

/-! ### Permanence laws and standard examples for multiplication rings -/

section RingPermanence

private lemma ideal_map_mul_of_surjective {R S : Type*} [Semiring R] [Semiring S] {f : R →+* S}
    (hf : Function.Surjective f) (I J : Ideal R) :
    (I * J).map f = I.map f * J.map f := by
  refine le_antisymm ?_ ?_
  · rw [Ideal.map_le_iff_le_comap, Ideal.mul_le]
    intro r hr s hs
    rw [Ideal.mem_comap, map_mul]
    exact Ideal.mul_mem_mul (Ideal.mem_map_of_mem f hr) (Ideal.mem_map_of_mem f hs)
  · rw [Ideal.mul_le]
    intro x hx y hy
    obtain ⟨r, hr, rfl⟩ := (Ideal.mem_map_iff_of_surjective f hf).mp hx
    obtain ⟨s, hs, rfl⟩ := (Ideal.mem_map_iff_of_surjective f hf).mp hy
    rw [← map_mul]
    exact Ideal.mem_map_of_mem f (Ideal.mul_mem_mul hr hs)

/-- Any surjective ring homomorphism `f : R →+* S` carries a multiplication semiring `R` to a
multiplication semiring `S`. -/
theorem RingHom.isMultiplicationRing_of_surjective {R S : Type*} [Semiring R] [Semiring S]
    [IsMultiplicationRing R] {f : R →+* S} (hf : Function.Surjective f) :
    IsMultiplicationRing S where
  exists_ideal_mul_eq {I J} hJI := by
    obtain ⟨K, hK⟩ := IsMultiplicationRing.exists_mul_eq_of_le (Ideal.comap_mono (f := f) hJI)
    refine ⟨K.map f, ?_⟩
    rw [← Ideal.map_comap_of_surjective f hf J, hK, ideal_map_mul_of_surjective hf,
      Ideal.map_comap_of_surjective f hf I]

/-- A ring isomorphism `R ≃+* S` transports `IsMultiplicationRing` from `R` to `S`. -/
theorem RingEquiv.isMultiplicationRing {R S : Type*} [Semiring R] [Semiring S]
    [IsMultiplicationRing R] (e : R ≃+* S) : IsMultiplicationRing S :=
  RingHom.isMultiplicationRing_of_surjective (f := e.toRingHom) e.surjective

/-- Ring-isomorphic semirings satisfy `IsMultiplicationRing` simultaneously. -/
theorem RingEquiv.isMultiplicationRing_iff {R S : Type*} [Semiring R] [Semiring S]
    (e : R ≃+* S) : IsMultiplicationRing R ↔ IsMultiplicationRing S :=
  ⟨fun _ ↦ RingEquiv.isMultiplicationRing e, fun _ ↦ RingEquiv.isMultiplicationRing e.symm⟩

/-- The quotient of a multiplication ring `R` by any two-sided ideal `I` is a multiplication
ring. -/
instance Ideal.Quotient.instIsMultiplicationRing {R : Type*} [Ring R] [IsMultiplicationRing R]
    (I : Ideal R) [I.IsTwoSided] : IsMultiplicationRing (R ⧸ I) :=
  RingHom.isMultiplicationRing_of_surjective (f := Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective

/-- Localization at a multiplicative submonoid `U` preserves multiplication commutative
semirings. -/
theorem IsLocalization.isMultiplicationRing {R : Type*} [CommSemiring R] (U : Submonoid R)
    (S : Type*) [CommSemiring S] [Algebra R S] [IsLocalization U S] [IsMultiplicationRing R] :
    IsMultiplicationRing S where
  exists_ideal_mul_eq {I J} hJI := by
    obtain ⟨K, hK⟩ := IsMultiplicationRing.exists_mul_eq_of_le
      (Ideal.comap_mono (f := algebraMap R S) hJI)
    refine ⟨K.map (algebraMap R S), ?_⟩
    have hJ : (J.comap (algebraMap R S)).map (algebraMap R S) = J :=
      IsLocalization.map_under U S J
    have hI : (I.comap (algebraMap R S)).map (algebraMap R S) = I :=
      IsLocalization.map_under U S I
    rw [← hJ, hK, Ideal.map_mul, hI]

/-- The canonical localization `Localization U` of a commutative multiplication semiring `R` is a
multiplication ring. -/
instance Localization.instIsMultiplicationRing {R : Type*} [CommSemiring R]
    [IsMultiplicationRing R] (U : Submonoid R) : IsMultiplicationRing (Localization U) :=
  IsLocalization.isMultiplicationRing U (Localization U)

/-- The localization `Localization.AtPrime p` of a commutative multiplication semiring `R` at a
prime ideal `p` is a multiplication ring. -/
instance Localization.AtPrime.instIsMultiplicationRing {R : Type*} [CommSemiring R]
    [IsMultiplicationRing R] (p : Ideal R) [p.IsPrime] :
    IsMultiplicationRing (Localization.AtPrime p) :=
  IsLocalization.isMultiplicationRing p.primeCompl (Localization.AtPrime p)

/-- A finite product `∀ i, R i` of multiplication semirings is a multiplication semiring. -/
instance Pi.instIsMultiplicationRing {ι : Type*} [Finite ι] {R : ι → Type*} [∀ i, Semiring (R i)]
    [∀ i, IsMultiplicationRing (R i)] : IsMultiplicationRing (∀ i, R i) where
  exists_ideal_mul_eq {I J} hJI := by
    have hle : ∀ i, Ideal.piOrderIso J i ≤ Ideal.piOrderIso I i := fun i ↦
      (Ideal.piOrderIso.monotone hJI) i
    choose K hK using fun i ↦ IsMultiplicationRing.exists_mul_eq_of_le (hle i)
    refine ⟨Ideal.piOrderIso.symm K, Ideal.piOrderIso.injective ?_⟩
    ext i : 1
    change (Ideal.piOrderIso J i) = ((Ideal.piOrderIso.symm K * I).map (Pi.evalRingHom R i))
    rw [ideal_map_mul_of_surjective (Function.surjective_eval i)]
    change Ideal.piOrderIso J i =
      Ideal.piOrderIso (Ideal.piOrderIso.symm K) i * Ideal.piOrderIso I i
    rw [Ideal.piOrderIso.apply_symm_apply, hK i]

/-- A finite product `∀ i, R i` of semirings is a multiplication ring if and only if each factor
`R i` is a multiplication ring. -/
theorem isMultiplicationRing_pi_iff {ι : Type*} [Finite ι] {R : ι → Type*}
    [∀ i, Semiring (R i)] :
    IsMultiplicationRing (∀ i, R i) ↔ ∀ i, IsMultiplicationRing (R i) :=
  ⟨fun _ i ↦
      RingHom.isMultiplicationRing_of_surjective (f := Pi.evalRingHom R i)
        (Function.surjective_eval i),
    fun _ ↦ inferInstance⟩

/-- The binary product `R × S` of multiplication semirings is a multiplication semiring. -/
instance Prod.instIsMultiplicationRing {R S : Type*} [Semiring R] [Semiring S]
    [IsMultiplicationRing R] [IsMultiplicationRing S] : IsMultiplicationRing (R × S) where
  exists_ideal_mul_eq {I J} hJI := by
    obtain ⟨K₁, hK₁⟩ := IsMultiplicationRing.exists_mul_eq_of_le
      (Ideal.map_mono (f := RingHom.fst R S) hJI)
    obtain ⟨K₂, hK₂⟩ := IsMultiplicationRing.exists_mul_eq_of_le
      (Ideal.map_mono (f := RingHom.snd R S) hJI)
    refine ⟨Ideal.prod K₁ K₂, Ideal.idealProdEquiv.injective ?_⟩
    ext1
    · change J.map (RingHom.fst R S) = (Ideal.prod K₁ K₂ * I).map (RingHom.fst R S)
      rw [ideal_map_mul_of_surjective Prod.fst_surjective, Ideal.map_fst_prod, hK₁]
    · change J.map (RingHom.snd R S) = (Ideal.prod K₁ K₂ * I).map (RingHom.snd R S)
      rw [ideal_map_mul_of_surjective Prod.snd_surjective, Ideal.map_snd_prod, hK₂]

/-- A binary product `R × S` of semirings is a multiplication ring if and only if both `R` and `S`
are multiplication rings. -/
theorem isMultiplicationRing_prod_iff {R S : Type*} [Semiring R] [Semiring S] :
    IsMultiplicationRing (R × S) ↔ IsMultiplicationRing R ∧ IsMultiplicationRing S :=
  ⟨fun _ ↦
      ⟨RingHom.isMultiplicationRing_of_surjective (f := RingHom.fst R S) Prod.fst_surjective,
        RingHom.isMultiplicationRing_of_surjective (f := RingHom.snd R S) Prod.snd_surjective⟩,
    fun ⟨_, _⟩ ↦ inferInstance⟩

/-- Every commutative principal ideal ring is a multiplication ring. -/
instance (priority := 100) IsPrincipalIdealRing.isMultiplicationRing {R : Type*} [CommRing R]
    [IsPrincipalIdealRing R] : IsMultiplicationRing R where
  exists_ideal_mul_eq {I J} hJI := by
    set a := Submodule.IsPrincipal.generator I
    set b := Submodule.IsPrincipal.generator J
    have hI : Ideal.span {a} = I := Ideal.span_singleton_generator I
    have hJ : Ideal.span {b} = J := Ideal.span_singleton_generator J
    have hbI : b ∈ Ideal.span {a} := hI.symm ▸ hJI (Submodule.IsPrincipal.generator_mem J)
    obtain ⟨c, hbc⟩ := Ideal.mem_span_singleton.mp hbI
    refine ⟨Ideal.span {c}, ?_⟩
    rw [← hJ, hbc, mul_comm a c, ← Ideal.span_singleton_mul_span_singleton, hI]

/-- Every Dedekind domain is a multiplication ring: ideal containment coincides with ideal
divisibility. -/
instance (priority := 100) IsDedekindDomain.isMultiplicationRing {R : Type*} [CommRing R]
    [IsDedekindDomain R] : IsMultiplicationRing R where
  exists_ideal_mul_eq {I J} hJI := by
    obtain ⟨K, rfl⟩ := Ideal.dvd_iff_le.mpr hJI
    exact ⟨K, Ideal.mul_comm I K⟩

end RingPermanence

/-! ### Permanence laws for multiplication modules -/

section ModulePermanence

/-- Any surjective `R`-linear map `f : M →ₗ[R] N` carries a multiplication `R`-module `M` to a
multiplication `R`-module `N`. -/
theorem LinearMap.isMultiplicationModule_of_surjective {R M N : Type*} [Semiring R]
    [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N] [IsMultiplicationModule R M]
    {f : M →ₗ[R] N} (hf : Function.Surjective f) :
    IsMultiplicationModule R N where
  exists_ideal_smul_top_eq Q := by
    obtain ⟨I, hI⟩ := IsMultiplicationModule.exists_smul_top_eq (Q.comap f)
    refine ⟨I, ?_⟩
    rw [← Submodule.map_comap_eq_of_surjective hf Q, hI, Submodule.map_smul'', Submodule.map_top,
      LinearMap.range_eq_top.mpr hf]

/-- An `R`-linear equivalence `M ≃ₗ[R] N` transports `IsMultiplicationModule` from `M` to `N`. -/
theorem LinearEquiv.isMultiplicationModule {R M N : Type*} [Semiring R] [AddCommMonoid M]
    [AddCommMonoid N] [Module R M] [Module R N] [IsMultiplicationModule R M] (e : M ≃ₗ[R] N) :
    IsMultiplicationModule R N :=
  LinearMap.isMultiplicationModule_of_surjective (f := e.toLinearMap) e.surjective

/-- Linearly equivalent `R`-modules satisfy `IsMultiplicationModule` simultaneously. -/
theorem LinearEquiv.isMultiplicationModule_iff {R M N : Type*} [Semiring R] [AddCommMonoid M]
    [AddCommMonoid N] [Module R M] [Module R N] (e : M ≃ₗ[R] N) :
    IsMultiplicationModule R M ↔ IsMultiplicationModule R N :=
  ⟨fun _ ↦ LinearEquiv.isMultiplicationModule e, fun _ ↦ LinearEquiv.isMultiplicationModule e.symm⟩

/-- Every quotient `M ⧸ N` of a multiplication `R`-module `M` over a ring `R` is a multiplication
`R`-module. -/
instance Submodule.Quotient.instIsMultiplicationModule {R M : Type*} [Ring R] [AddCommGroup M]
    [Module R M] [IsMultiplicationModule R M] (N : Submodule R M) :
    IsMultiplicationModule R (M ⧸ N) :=
  LinearMap.isMultiplicationModule_of_surjective (f := N.mkQ) (Submodule.mkQ_surjective N)

/-- If `f : R →+* S` is a surjective semiring homomorphism compatible with the `R`- and `S`-module
actions on `M` (`∀ r m, f r • m = r • m`), then `M` is a multiplication `R`-module if and only if
`M` is a multiplication `S`-module. -/
theorem RingHom.isMultiplicationModule_iff_of_surjective {R S M : Type*} [Semiring R] [Semiring S]
    [AddCommMonoid M] [Module R M] [Module S M] {f : R →+* S} (hf : Function.Surjective f)
    (hsmul : ∀ (r : R) (m : M), f r • m = r • m) :
    IsMultiplicationModule R M ↔ IsMultiplicationModule S M := by
  have hsmul_ideal : ∀ (I : Ideal R),
      ((I.map f • (⊤ : Submodule S M) : Submodule S M) : Set M) =
        ((I • (⊤ : Submodule R M) : Submodule R M) : Set M) := by
    intro I
    ext x
    constructor
    · intro hx
      refine Submodule.smul_induction_on hx (fun s hs m _ ↦ ?_) fun _ _ ↦ add_mem
      obtain ⟨r, hr, rfl⟩ := (Ideal.mem_map_iff_of_surjective f hf).mp hs
      rw [hsmul]
      exact Submodule.smul_mem_smul hr Submodule.mem_top
    · intro hx
      refine Submodule.smul_induction_on hx (fun r hr m _ ↦ ?_) fun _ _ ↦ add_mem
      rw [← hsmul]
      exact Submodule.smul_mem_smul (Ideal.mem_map_of_mem f hr) Submodule.mem_top
  refine ⟨fun hR ↦ ⟨fun P ↦ ?_⟩, fun hS ↦ ⟨fun N ↦ ?_⟩⟩
  · let P_R : Submodule R M :=
      { carrier := P
        add_mem' := P.add_mem
        zero_mem' := P.zero_mem
        smul_mem' := fun r _ hx ↦ hsmul r _ ▸ P.smul_mem (f r) hx }
    obtain ⟨I, hI⟩ := IsMultiplicationModule.exists_smul_top_eq P_R
    refine ⟨I.map f, SetLike.coe_injective ?_⟩
    rw [hsmul_ideal]
    exact congrArg SetLike.coe hI
  · let N_S : Submodule S M :=
      { carrier := N
        add_mem' := N.add_mem
        zero_mem' := N.zero_mem
        smul_mem' := fun s _ hx ↦ by
          obtain ⟨r, rfl⟩ := hf s
          rw [hsmul]
          exact N.smul_mem r hx }
    obtain ⟨J, hJ⟩ := IsMultiplicationModule.exists_smul_top_eq N_S
    refine ⟨J.comap f, SetLike.coe_injective ?_⟩
    rw [← hsmul_ideal, Ideal.map_comap_of_surjective f hf J]
    exact congrArg SetLike.coe hJ

/-- Along a surjective `algebraMap R S`, an `S`-module `M` equipped with a compatible `R`-action is
a multiplication `R`-module if and only if it is a multiplication `S`-module. -/
theorem Algebra.isMultiplicationModule_iff_of_surjective {R S M : Type*} [CommSemiring R]
    [Semiring S] [Algebra R S] [AddCommMonoid M] [Module R M] [Module S M] [IsScalarTower R S M]
    (hf : Function.Surjective (algebraMap R S)) :
    IsMultiplicationModule R M ↔ IsMultiplicationModule S M :=
  RingHom.isMultiplicationModule_iff_of_surjective hf (algebraMap_smul S)

/-- For a two-sided ideal `I` of a ring `R` and an `(R ⧸ I)`-module `M` with compatible `R`-action,
`M` is a multiplication `R`-module if and only if `M` is a multiplication `(R ⧸ I)`-module. -/
theorem Ideal.Quotient.isMultiplicationModule_iff {R M : Type*} [Ring R] (I : Ideal R)
    [I.IsTwoSided] [AddCommMonoid M] [Module R M] [Module (R ⧸ I) M]
    [IsScalarTower R (R ⧸ I) M] :
    IsMultiplicationModule R M ↔ IsMultiplicationModule (R ⧸ I) M := by
  refine RingHom.isMultiplicationModule_iff_of_surjective Ideal.Quotient.mk_surjective
    fun r m ↦ ?_
  have hmk : Ideal.Quotient.mk I r = r • (1 : R ⧸ I) := by
    change Submodule.Quotient.mk r = r • (Submodule.Quotient.mk 1 : R ⧸ I)
    rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
  rw [hmk, smul_assoc, one_smul]

/-- Module localization at a multiplicative submonoid `U` over a commutative semiring `R` preserves
multiplication modules. -/
theorem IsLocalizedModule.isMultiplicationModule {R S M N : Type*} [CommSemiring R]
    [CommSemiring S] [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N] [Algebra R S]
    [Module S N] [IsScalarTower R S N] (U : Submonoid R) [IsLocalization U S] {f : M →ₗ[R] N}
    [IsLocalizedModule U f] [IsMultiplicationModule R M] :
    IsMultiplicationModule S N where
  exists_ideal_smul_top_eq Q' := by
    obtain ⟨I, hI⟩ := IsMultiplicationModule.exists_smul_top_eq ((Q'.restrictScalars R).comap f)
    refine ⟨I.localized' S U (Algebra.linearMap R S), ?_⟩
    rw [← (Submodule.localized'gi S U f).l_u_eq Q', hI, Submodule.localized'_smul,
      Submodule.localized'_top]

/-- The canonical localized module `LocalizedModule U M` of a multiplication `R`-module `M` is a
multiplication `(Localization U)`-module. -/
instance LocalizedModule.instIsMultiplicationModule {R M : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] [IsMultiplicationModule R M] (U : Submonoid R) :
    IsMultiplicationModule (Localization U) (LocalizedModule U M) :=
  IsLocalizedModule.isMultiplicationModule (S := Localization U) U
    (f := LocalizedModule.mkLinearMap U M)

end ModulePermanence

/-! ### Componentwise action of finite product semirings -/

section PiModule

variable {ι : Type*} {R : ι → Type*} {M : ι → Type*} [∀ i, Semiring (R i)]
  [∀ i, AddCommMonoid (M i)] [∀ i, Module (R i) (M i)]

private def piSubmodule (P : ∀ i, Submodule (R i) (M i)) : Submodule (∀ i, R i) (∀ i, M i) where
  carrier := { x | ∀ i, x i ∈ P i }
  add_mem' hx hy i := (P i).add_mem (hx i) (hy i)
  zero_mem' i := (P i).zero_mem
  smul_mem' r _ hx i := (P i).smul_mem (r i) (hx i)

private def projSubmodule [DecidableEq ι] (N : Submodule (∀ i, R i) (∀ i, M i)) (i : ι) :
    Submodule (R i) (M i) where
  carrier := { y | Pi.single i y ∈ N }
  add_mem' {y₁ y₂} h₁ h₂ := by
    change Pi.single i (y₁ + y₂) ∈ N
    rw [Pi.single_add]
    exact N.add_mem h₁ h₂
  zero_mem' := by
    change Pi.single i 0 ∈ N
    rw [Pi.single_zero]
    exact N.zero_mem
  smul_mem' c y hy := by
    change Pi.single i (c • y) ∈ N
    have hmul : Pi.single i (c • y) = Pi.single (M := R) i c • Pi.single i y := by
      ext j
      rcases eq_or_ne j i with rfl | hne
      · simp
      · simp [hne]
    rw [hmul]
    exact N.smul_mem (Pi.single i c) hy

private lemma pi_eq_sum_single [Fintype ι] [DecidableEq ι] (x : ∀ i, M i) :
    x = ∑ i : ι, Pi.single i (x i) := by
  ext j
  rw [Finset.sum_apply, Fintype.sum_eq_single j]
  · simp
  · intro i hne
    exact Pi.single_eq_of_ne' hne (x i)

private lemma eq_piSubmodule_projSubmodule [Finite ι] [DecidableEq ι]
    (N : Submodule (∀ i, R i) (∀ i, M i)) :
    N = piSubmodule (projSubmodule N) := by
  have := Fintype.ofFinite ι
  ext x
  refine ⟨fun hx i ↦ ?_, fun hx ↦ ?_⟩
  · change Pi.single i (x i) ∈ N
    have hsingle : Pi.single i (x i) = Pi.single (M := R) i (1 : R i) • x := by
      ext j
      rcases eq_or_ne j i with rfl | hne <;> simp [*]
    rw [hsingle]
    exact N.smul_mem _ hx
  · rw [pi_eq_sum_single x]
    exact N.sum_mem fun i _ ↦ hx i

private lemma ideal_pi_smul_top_eq_piSubmodule [Finite ι] (K : ∀ i, Ideal (R i)) :
    Ideal.pi K • (⊤ : Submodule (∀ i, R i) (∀ i, M i)) =
      piSubmodule (fun i ↦ K i • (⊤ : Submodule (R i) (M i))) := by
  have := Fintype.ofFinite ι
  classical
  refine le_antisymm (Submodule.smul_le.mpr fun r hr _ _ i ↦
    Submodule.smul_mem_smul (hr i) Submodule.mem_top) fun x hx ↦ ?_
  rw [pi_eq_sum_single x]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  refine Submodule.smul_induction_on (hx i) (fun c hc m _ ↦ ?_) fun _ _ h₁ h₂ ↦ ?_
  · have hsingle : Pi.single i (c • m) = Pi.single (M := R) i c • Pi.single i m := by
      ext j
      rcases eq_or_ne j i with rfl | hne <;> simp [*]
    rw [hsingle]
    exact Submodule.smul_mem_smul (Ideal.single_mem_pi hc) Submodule.mem_top
  · rw [Pi.single_add]
    exact add_mem h₁ h₂

/-- Over a finite product semiring `∀ i, R i` acting componentwise on `∀ i, M i`, the product module
is a multiplication module whenever each factor `M i` is a multiplication `(R i)`-module. -/
instance Pi.instIsMultiplicationModule [Finite ι] [∀ i, IsMultiplicationModule (R i) (M i)] :
    IsMultiplicationModule (∀ i, R i) (∀ i, M i) where
  exists_ideal_smul_top_eq N := by
    classical
    choose K hK using fun i ↦ IsMultiplicationModule.exists_smul_top_eq (projSubmodule N i)
    refine ⟨Ideal.pi K, ?_⟩
    rw [ideal_pi_smul_top_eq_piSubmodule, eq_piSubmodule_projSubmodule N]
    exact congrArg piSubmodule (funext hK)

/-- Over a finite index type `ι`, `∀ i, M i` is a multiplication `(∀ i, R i)`-module if and only if
each coordinate `M i` is a multiplication `(R i)`-module. -/
theorem isMultiplicationModule_pi_iff [Finite ι] :
    IsMultiplicationModule (∀ i, R i) (∀ i, M i) ↔
      ∀ i, IsMultiplicationModule (R i) (M i) := by
  refine ⟨fun h i ↦ ⟨fun P ↦ ?_⟩, fun _ ↦ inferInstance⟩
  classical
  let Q : ∀ j, Submodule (R j) (M j) := Function.update (fun _ ↦ ⊥) i P
  obtain ⟨I, hI⟩ := IsMultiplicationModule.exists_smul_top_eq (piSubmodule Q)
  let K : ∀ j, Ideal (R j) := Ideal.piOrderIso I
  have hIK : I = Ideal.pi K := (Ideal.piOrderIso.symm_apply_apply I).symm
  rw [hIK, ideal_pi_smul_top_eq_piSubmodule] at hI
  refine ⟨K i, ?_⟩
  ext y
  have hmem : Pi.single i y ∈ piSubmodule Q ↔
      Pi.single i y ∈ piSubmodule (fun j ↦ K j • (⊤ : Submodule (R j) (M j))) := by
    rw [hI]
  have hlhs : Pi.single i y ∈ piSubmodule Q ↔ y ∈ P := by
    refine ⟨fun hy ↦ ?_, fun hy j ↦ ?_⟩
    · simpa [Q] using hy i
    · rcases eq_or_ne j i with rfl | hne
      · simpa [Q] using hy
      · simp [Q, hne]
  have hrhs : Pi.single i y ∈ piSubmodule (fun j ↦ K j • (⊤ : Submodule (R j) (M j))) ↔
      y ∈ K i • (⊤ : Submodule (R i) (M i)) := by
    refine ⟨fun hy ↦ by simpa using hy i, fun hy j ↦ ?_⟩
    rcases eq_or_ne j i with rfl | hne
    · simpa using hy
    · simp [hne]
  exact hlhs.symm.trans (hmem.trans hrhs)

end PiModule

/-! ### Cyclic submodules, the companion ideal `θ_R(M)`, and Noetherian finite generation -/

/-- The set `Cyc_R(M)` of cyclic `R`-submodules `{ R ∙ x | x : M }` of a module `M`. -/
def Submodule.cyclicSubmodules (R M : Type*) [Semiring R] [AddCommMonoid M] [Module R M] :
    Set (Submodule R M) :=
  Set.range fun x : M ↦ Submodule.span R {x}

/-- Definitional expansion of `Submodule.cyclicSubmodules`. -/
theorem Submodule.cyclicSubmodules_def (R M : Type*) [Semiring R] [AddCommMonoid M]
    [Module R M] :
    Submodule.cyclicSubmodules R M = Set.range fun x : M ↦ Submodule.span R {x} := by
  rfl

/-- A submodule `C` belongs to `Submodule.cyclicSubmodules R M` if and only if `C = R ∙ x` for some
`x : M`. -/
@[grind =]
theorem Submodule.mem_cyclicSubmodules_iff {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] {C : Submodule R M} :
    C ∈ Submodule.cyclicSubmodules R M ↔ ∃ x : M, Submodule.span R {x} = C := by
  exact Set.mem_range

/-- For a module `M` over a commutative semiring `R`, the **companion ideal**
`Module.companionIdeal R M` ($\theta_R(M)$) is the supremum `⨆ x : M, (R ∙ x :_R M)` of the colon
ideals of all cyclic submodules of `M`. -/
def Module.companionIdeal (R M : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M] :
    Ideal R :=
  ⨆ x : M, (Submodule.span R {x}).colon Set.univ

/-- Definitional expansion of `Module.companionIdeal`. -/
theorem Module.companionIdeal_def (R M : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M] :
    Module.companionIdeal R M = ⨆ x : M, (Submodule.span R {x}).colon Set.univ := by
  rfl

/-- The companion ideal `Module.companionIdeal R M` equals the supremum of `C.colon Set.univ`
indexed over `C ∈ Submodule.cyclicSubmodules R M`. -/
theorem Module.companionIdeal_eq_sSup_cyclicSubmodules (R M : Type*) [CommSemiring R]
    [AddCommMonoid M] [Module R M] :
    Module.companionIdeal R M =
      ⨆ C ∈ Submodule.cyclicSubmodules R M, C.colon Set.univ := by
  rw [Module.companionIdeal_def, Submodule.cyclicSubmodules_def, iSup_range]

section CompanionIdeal

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- The annihilator `Module.annihilator R M` is always contained in `Module.companionIdeal R M`. -/
theorem Module.annihilator_le_companionIdeal :
    Module.annihilator R M ≤ Module.companionIdeal R M :=
  (Submodule.annihilator_le_colon_univ (Submodule.span R {(0 : M)})).trans
    (le_iSup (fun x : M ↦ (Submodule.span R {x}).colon Set.univ) 0)

/-- Every ideal `I` of a commutative semiring `R` is contained in the companion ideal
`Module.companionIdeal R I` of `I` viewed as an `R`-module. -/
theorem Ideal.le_companionIdeal (I : Ideal R) :
    I ≤ Module.companionIdeal R I := by
  intro a ha
  refine le_iSup (fun x : I ↦ (Submodule.span R {x}).colon Set.univ) ⟨a, ha⟩ ?_
  rw [Submodule.mem_colon]
  intro y _
  refine Submodule.mem_span_singleton.mpr ⟨(y : R), ?_⟩
  ext
  exact mul_comm (y : R) a

/-- If `M` is a multiplication `R`-module over a commutative semiring `R`, then scaling `⊤` by the
companion ideal `Module.companionIdeal R M` yields `⊤`. -/
@[simp, grind =]
theorem IsMultiplicationModule.companionIdeal_smul_top [IsMultiplicationModule R M] :
    Module.companionIdeal R M • (⊤ : Submodule R M) = ⊤ := by
  rw [Module.companionIdeal_def, Submodule.iSup_smul]
  simp_rw [IsMultiplicationModule.colon_univ_smul_top]
  exact eq_top_iff.mpr fun x _ ↦ Submodule.mem_iSup_of_mem x (Submodule.mem_span_singleton_self x)

private lemma exists_finset_smul_mem_span_of_mem_companionIdeal {r : R}
    (hr : r ∈ Module.companionIdeal R M) :
    ∃ s : Finset M, ∀ m : M, r • m ∈ Submodule.span R (s : Set M) := by
  rw [Module.companionIdeal_def] at hr
  refine Submodule.iSup_induction (fun x : M ↦ (Submodule.span R {x}).colon Set.univ)
    (motive := fun c ↦ ∃ s : Finset M, ∀ m : M, c • m ∈ Submodule.span R (s : Set M))
    hr (fun x c hc ↦ ?_) ⟨∅, fun m ↦ ?_⟩ fun c₁ c₂ ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩ ↦ ?_
  · refine ⟨{x}, fun m ↦ ?_⟩
    simpa only [Finset.coe_singleton] using Submodule.mem_colon.mp hc m (Set.mem_univ m)
  · rw [zero_smul]
    exact Submodule.zero_mem _
  · classical
    refine ⟨s₁ ∪ s₂, fun m ↦ ?_⟩
    rw [add_smul, Finset.coe_union, Submodule.span_union]
    exact Submodule.add_mem_sup (hs₁ m) (hs₂ m)

private lemma exists_finset_smul_top_le_span_of_fg {K : Ideal R} (hK : K.FG)
    (hle : K ≤ Module.companionIdeal R M) :
    ∃ s : Finset M, K • (⊤ : Submodule R M) ≤ Submodule.span R (s : Set M) := by
  induction K, hK using Submodule.fg_induction with
  | singleton r =>
    obtain ⟨s, hs⟩ := exists_finset_smul_mem_span_of_mem_companionIdeal
      (hle (Ideal.mem_span_singleton_self r))
    refine ⟨s, Submodule.smul_le.mpr fun c hc m _ ↦ ?_⟩
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.mp hc
    rw [mul_comm r a, mul_smul]
    exact (Submodule.span R (s : Set M)).smul_mem a (hs m)
  | sup K₁ K₂ _ _ ih₁ ih₂ =>
    obtain ⟨s₁, hs₁⟩ := ih₁ (le_sup_left.trans hle)
    obtain ⟨s₂, hs₂⟩ := ih₂ (le_sup_right.trans hle)
    classical
    refine ⟨s₁ ∪ s₂, ?_⟩
    rw [Submodule.sup_smul, Finset.coe_union, Submodule.span_union]
    exact sup_le_sup hs₁ hs₂

/-- If `M` is a multiplication `R`-module over a commutative semiring `R` whose companion ideal
`Module.companionIdeal R M` is finitely generated, then `M` is a finitely generated `R`-module. -/
theorem IsMultiplicationModule.finite_of_fg_companionIdeal [IsMultiplicationModule R M]
    (hθ : (Module.companionIdeal R M).FG) : Module.Finite R M := by
  obtain ⟨s, hs⟩ := exists_finset_smul_top_le_span_of_fg hθ le_rfl
  rw [IsMultiplicationModule.companionIdeal_smul_top] at hs
  exact Module.Finite.of_fg_top ⟨s, top_unique hs⟩

end CompanionIdeal

section NoetherianCompanion

variable {R M : Type*} [CommRing R] [IsNoetherianRing R] [AddCommGroup M] [Module R M]
  [IsMultiplicationModule R M]

/-- Every multiplication module over a Noetherian commutative ring is finitely generated. -/
theorem IsMultiplicationModule.finite_of_isNoetherianRing : Module.Finite R M :=
  IsMultiplicationModule.finite_of_fg_companionIdeal
    (IsNoetherian.noetherian (Module.companionIdeal R M))

/-- Every multiplication module over a Noetherian commutative ring is a Noetherian module. -/
theorem IsMultiplicationModule.isNoetherian_of_isNoetherianRing : IsNoetherian R M := by
  have : Module.Finite R M := IsMultiplicationModule.finite_of_isNoetherianRing
  exact inferInstance

end NoetherianCompanion

/-! ### Concrete non-vacuity and sharpness witnesses -/

/-- The ring of integers `ℤ` is a multiplication ring. -/
theorem isMultiplicationRing_int : IsMultiplicationRing ℤ :=
  inferInstance

/-- The mixed Dedekind-and-Artinian-PIR product `ℤ × ZMod 4` is a multiplication ring. -/
theorem isMultiplicationRing_int_prod_zmod_four : IsMultiplicationRing (ℤ × ZMod 4) := by
  have hZMod : IsMultiplicationRing (ZMod 4) :=
    RingHom.isMultiplicationRing_of_surjective (f := Int.castRingHom (ZMod 4))
      ZMod.intCast_surjective
  exact inferInstance

/-- The nonzero ideal `2ℤ` of `ℤ`, viewed as a `ℤ`-module, is a multiplication `ℤ`-module. -/
theorem isMultiplicationModule_int_span_two :
    IsMultiplicationModule ℤ (Ideal.span {(2 : ℤ)}) :=
  inferInstance

/-- Sharpness witness: the rank-`2` free module `ℤ × ℤ` over the multiplication ring `ℤ` is not a
multiplication `ℤ`-module. -/
theorem not_isMultiplicationModule_int_prod_int :
    ¬ IsMultiplicationModule ℤ (ℤ × ℤ) := by
  intro h
  let N : Submodule ℤ (ℤ × ℤ) := Submodule.span ℤ {(1, 0)}
  have hcol : N.colon Set.univ = ⊥ := by
    rw [eq_bot_iff]
    intro r hr
    have h01 : r • ((0, 1) : ℤ × ℤ) ∈ N := Submodule.mem_colon.mp hr (0, 1) (Set.mem_univ _)
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h01
    have hr0 : (0 : ℤ) = r := by
      simpa only [Prod.smul_mk, smul_eq_mul, mul_zero, mul_one] using congrArg Prod.snd hc
    exact (Submodule.mem_bot ℤ).mpr hr0.symm
  have hbot : N = ⊥ := by
    have hsmul := IsMultiplicationModule.colon_univ_smul_top N
    rw [hcol] at hsmul
    rw [← hsmul, eq_bot_iff]
    exact Submodule.smul_le.mpr fun r hr _ _ ↦ by
      rw [(Submodule.mem_bot ℤ).mp hr, zero_smul]
      exact Submodule.zero_mem _
  have h10 : ((1, 0) : ℤ × ℤ) ∈ N := Submodule.mem_span_singleton_self (1, 0)
  rw [hbot] at h10
  have h10_eq : ((1, 0) : ℤ × ℤ) = (0, 0) := (Submodule.mem_bot ℤ).mp h10
  exact one_ne_zero (congrArg Prod.fst h10_eq)

end PaperLib
