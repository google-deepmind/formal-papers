module

public import PaperLib.RingTheory.DedekindDomain.BoundaryValuation
public import PaperLib.RingTheory.DedekindDomain.DavenportConstant
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas

import Mathlib.Basic.ENNReal.Inv
import Mathlib.RingTheory.DedekindDomain.PID
import Mathlib.RingTheory.Int.Basic

/-!
# Dedekind Domain Elasticity, the Valenza–Narkiewicz Formula, and Carlitz's Theorem

Building on `IsDedekindDomain.idealClass`, `IsDedekindDomain.primeIdealWeight`,
`IsDedekindDomain.spanWeight`, and `davenportConst`, this module develops the class-group
elasticity theory of Dedekind domains:

1. **UFD characterizations and unconditional elasticity upper bounds**
   (`IsDedekindDomain.tfae_uniqueFactorizationMonoid`,
   `IsDedekindDomain.elementElasticity_le_max_davenportConst`,
   `IsDedekindDomain.monoidElasticity_le_max_davenportConst`): equivalence of UFD, PID,
   $|\mathrm{Cl}(R)| = 1$, and $D(\mathrm{Cl}(R)) = 1$ for Dedekind domains with finite class
   group, multiset multiplicativity of `IsDedekindDomain.idealClass`, the prime-factor multiplicity
   bound $|\mathrm{normalizedFactors}(\pi R)| \le D(\mathrm{Cl}(R))$ for irreducibles $\pi \in R$,
   and the unconditional upper bound $\rho(R) \le \max(1, D(\mathrm{Cl}(R)) / 2)$.
2. **Nontrivial principal ideals and the Olson–Halter-Koch zero-sum dictionary**
   (`Ideal.IsNontrivialPrincipalIdeal`, `IsDedekindDomain.HeightOneSpectrum.primeIdealClass`,
   `IsDedekindDomain.HeightOneSpectrum.irreducible_iff_not_splitsIntoTwoZeroSumSubseqs`,
   `IsDedekindDomain.HeightOneSpectrum.nonempty_irreducible_span_eq_prod`,
   `IsDedekindDomain.HeightOneSpectrum.bddAbove_irreducible_span_eq_prod`,
   `davenportConst_classGroup_eq_sSup_irreducible`): correspondence between factorizations of
   height-one prime-ideal products into nontrivial principal ideals and splittable zero-sum
   sequences in $\mathrm{Cl}^+(R)$, irreducibility of generators of minimal zero-sum products, and
   the certified `sSup` formula for $D(\mathrm{Cl}(R))$.
3. **Valenza–Narkiewicz elasticity formula, Carlitz's theorem, and concrete $\mathbb{Z}$ witnesses**
   (`IsDedekindDomain.exists_factorizationLengths_davenportConst`,
   `IsDedekindDomain.monoidElasticity_eq_max_davenportConst`,
   `IsDedekindDomain.isHalfFactorialMonoid_iff_card_classGroup_le_two`,
   `isHalfFactorialMonoid_int`, `monoidElasticity_int`): realization of
   $\{2, D(\mathrm{Cl}(R))\} \subseteq \mathsf{L}(x)$ when $D(\mathrm{Cl}(R)) \ge 2$ and every
   nonzero ideal class contains a height-one prime, the exact formula
   $\rho(R) = \max(1, D(\mathrm{Cl}(R)) / 2)$, Carlitz's characterization
   `IsHalfFactorialMonoid R ↔ Nat.card (ClassGroup R) ≤ 2`, and active Dedekind witnesses on
   $\mathbb{Z}$.

## Main declarations

- `Ideal.IsNontrivialPrincipalIdeal`, `IsDedekindDomain.HeightOneSpectrum.primeIdealClass`:
  nontrivial principal ideals and height-one additive prime-ideal classes.
- `IsDedekindDomain.tfae_uniqueFactorizationMonoid`,
  `IsDedekindDomain.elementElasticity_le_max_davenportConst`,
  `IsDedekindDomain.monoidElasticity_le_max_davenportConst`: UFD `TFAE` characterization and
  unconditional Davenport-constant upper bounds on element and monoid elasticities.
- `IsDedekindDomain.HeightOneSpectrum.exists_mul_isNontrivialPrincipal_eq_prod_iff`,
  `IsDedekindDomain.HeightOneSpectrum.irreducible_iff_not_splitsIntoTwoZeroSumSubseqs`,
  `IsDedekindDomain.HeightOneSpectrum.nonempty_irreducible_span_eq_prod`,
  `IsDedekindDomain.HeightOneSpectrum.bddAbove_irreducible_span_eq_prod`,
  `davenportConst_classGroup_eq_sSup_irreducible`: Olson–Halter-Koch zero-sum dictionary and
  nonempty bounded-above `sSup` characterization of $D(\mathrm{Cl}(R))$.
- `IsDedekindDomain.exists_factorizationLengths_davenportConst_of_ne_zero`,
  `IsDedekindDomain.monoidElasticity_eq_max_davenportConst`,
  `IsDedekindDomain.isHalfFactorialMonoid_iff_card_classGroup_le_two`: Valenza–Narkiewicz
  elasticity formula and Carlitz's half-factoriality theorem.
- `IsDedekindDomain.HeightOneSpectrum.primeIdealClass_surjective_int`,
  `isHalfFactorialMonoid_int`, `monoidElasticity_int`: concrete `[Nontrivial]` Dedekind witnesses
  on $\mathbb{Z}$.
-/

@[expose] public section

section NontrivialPrincipalIdeal

namespace Ideal

variable {S : Type*} [CommSemiring S]

/-- An ideal $I$ of a commutative semiring $S$ divides the top ideal $\top$ if and only if
$I = \top$. -/
@[simp, grind =] theorem dvd_top_iff {I : Ideal S} : I ∣ (⊤ : Ideal S) ↔ I = ⊤ := by
  rw [← Ideal.one_eq_top, ← isUnit_iff_dvd_one, Ideal.isUnit_iff, Ideal.one_eq_top]

/-- An ideal $I$ of a commutative semiring $S$ is a *nontrivial principal ideal* if $I$ is
principal, nonzero ($I \ne \bot$), and proper ($I \ne \top$). -/
def IsNontrivialPrincipalIdeal (I : Ideal S) : Prop := I.IsPrincipal ∧ I ≠ ⊥ ∧ I ≠ ⊤

/-- Characterization of `Ideal.IsNontrivialPrincipalIdeal`. -/
@[simp, grind =] theorem isNontrivialPrincipalIdeal_iff {I : Ideal S} :
    I.IsNontrivialPrincipalIdeal ↔ I.IsPrincipal ∧ I ≠ ⊥ ∧ I ≠ ⊤ := Iff.rfl

/-- The bottom ideal $\bot$ of a commutative semiring is not a nontrivial principal ideal. -/
theorem not_isNontrivialPrincipalIdeal_bot : ¬ (⊥ : Ideal S).IsNontrivialPrincipalIdeal :=
  fun ⟨_, h, _⟩ ↦ h rfl

/-- The top ideal $\top$ of a commutative semiring is not a nontrivial principal ideal. -/
theorem not_isNontrivialPrincipalIdeal_top : ¬ (⊤ : Ideal S).IsNontrivialPrincipalIdeal :=
  fun ⟨_, _, h⟩ ↦ h rfl

/-- In a commutative semiring $S$, a principal ideal $\mathrm{span}\{x\}$ is a nontrivial principal
ideal if and only if $x \ne 0$ and $x$ is not a unit. -/
theorem isNontrivialPrincipalIdeal_span_singleton_iff {x : S} :
    (Ideal.span ({x} : Set S)).IsNontrivialPrincipalIdeal ↔ x ≠ 0 ∧ ¬ IsUnit x := by
  have hprinc : (Ideal.span ({x} : Set S)).IsPrincipal := ⟨⟨x, rfl⟩⟩
  simp only [isNontrivialPrincipalIdeal_iff, hprinc, true_and, ne_eq,
    Ideal.span_singleton_eq_bot, Ideal.span_singleton_eq_top]

/-- Ring isomorphisms between commutative semirings preserve and reflect nontrivial principal
ideals. -/
theorem isNontrivialPrincipalIdeal_map_iff {S' : Type*} [CommSemiring S'] (e : S ≃+* S')
    {I : Ideal S} :
    (I.map (e : S →+* S')).IsNontrivialPrincipalIdeal ↔ I.IsNontrivialPrincipalIdeal := by
  have hsymm : (I.map (e : S →+* S')).map (e.symm : S' →+* S) = I := by
    rw [Ideal.map_symm, Ideal.comap_map_of_bijective _ e.bijective]
  refine ⟨fun ⟨⟨x, hx⟩, hbot, htop⟩ ↦ ?_, fun ⟨⟨x, hx⟩, hbot, htop⟩ ↦ ?_⟩
  · exact ⟨⟨e.symm x, by rw [← hsymm, hx, Ideal.map_span, Set.image_singleton, RingHom.coe_coe]⟩,
      fun h ↦ hbot (by rw [h, Ideal.map_bot]), fun h ↦ htop (by rw [h, Ideal.map_top])⟩
  · exact ⟨⟨e x, by rw [hx, Ideal.map_span, Set.image_singleton, RingHom.coe_coe]⟩,
      fun h ↦ hbot (by rw [← hsymm, h, Ideal.map_bot]),
      fun h ↦ htop (by rw [← hsymm, h, Ideal.map_top])⟩

end Ideal

end NontrivialPrincipalIdeal

section NontrivialPrincipalIdealWitnesses

namespace Ideal

/-- The ideal $2\mathbb{Z} = \mathrm{span}\{2\}$ in $\mathbb{Z}$ is a nontrivial principal
ideal. -/
theorem isNontrivialPrincipalIdeal_span_two_int :
    (Ideal.span ({(2 : ℤ)} : Set ℤ)).IsNontrivialPrincipalIdeal := by
  rw [isNontrivialPrincipalIdeal_span_singleton_iff, Int.isUnit_iff]; decide

/-- Non-vacuity witness for `Ideal.IsNontrivialPrincipalIdeal` on an integral domain. -/
theorem exists_isNontrivialPrincipalIdeal :
    ∃ (S : Type) (_ : CommRing S) (_ : IsDomain S) (I : Ideal S), I.IsNontrivialPrincipalIdeal :=
  ⟨ℤ, inferInstance, inferInstance, Ideal.span {(2 : ℤ)}, isNontrivialPrincipalIdeal_span_two_int⟩

/-- Non-tautology witness for `Ideal.IsNontrivialPrincipalIdeal` on an integral domain. -/
theorem exists_not_isNontrivialPrincipalIdeal :
    ∃ (S : Type) (_ : CommRing S) (_ : IsDomain S) (I : Ideal S), ¬ I.IsNontrivialPrincipalIdeal :=
  ⟨ℤ, inferInstance, inferInstance, ⊥, not_isNontrivialPrincipalIdeal_bot⟩

end Ideal

end NontrivialPrincipalIdealWitnesses

section CommRingPreliminaries

variable {R : Type*} [CommRing R]

/-- A finite product of height-one prime ideals of a commutative ring $R$ equals $\top$ if and only
if the index set is empty. -/
theorem IsDedekindDomain.HeightOneSpectrum.prod_asIdeal_eq_top_iff {ι : Type*} (s : Finset ι)
    (v : ι → IsDedekindDomain.HeightOneSpectrum R) :
    (∏ i ∈ s, (v i).asIdeal) = ⊤ ↔ s = ∅ := by
  refine ⟨fun htop ↦ Finset.eq_empty_of_forall_notMem fun i hi ↦ (v i).isPrime.ne_top ?_, ?_⟩
  · rw [← Ideal.dvd_top_iff, ← htop]; exact Finset.dvd_prod_of_mem _ hi
  · rintro rfl; simp

/-- A nontrivial commutative ring $R$ possesses at least one nonzero nonunit if and only if $R$ is
not a field. -/
theorem exists_ne_zero_not_isUnit_iff_not_isField [Nontrivial R] :
    (∃ x : R, x ≠ 0 ∧ ¬ IsUnit x) ↔ ¬ IsField R := by
  refine ⟨fun ⟨x, hx0, hxu⟩ hfield ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨y, hy⟩ := hfield.mul_inv_cancel hx0
    exact hxu (isUnit_iff_exists_inv.mpr ⟨y, hy⟩)
  · obtain ⟨x, hx0, hxu⟩ := Ring.exists_not_isUnit_of_not_isField h
    exact ⟨x, hx0, hxu⟩

/-- Any commutative ring $R$ admitting a height-one prime ideal is not a field. -/
theorem IsDedekindDomain.HeightOneSpectrum.not_isField
    (v : IsDedekindDomain.HeightOneSpectrum R) : ¬ IsField R := by
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
  have : Nontrivial R := ⟨⟨x, 0, hx0⟩⟩
  exact exists_ne_zero_not_isUnit_iff_not_isField.mp
    ⟨x, hx0, fun hu ↦ v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem v.asIdeal hx hu)⟩

/-- In a commutative ring $R$, if $\pi \in R$ is irreducible and $P \subseteq R$ is a principal
prime ideal dividing $\mathrm{span}\{\pi\}$, then $\mathrm{span}\{\pi\} = P$. -/
theorem Ideal.span_singleton_eq_of_irreducible_of_dvd_of_isPrincipal {π : R} (hπ : Irreducible π)
    {P : Ideal R} (hP : P.IsPrime) (hdvd : P ∣ Ideal.span ({π} : Set R)) (hprin : P.IsPrincipal) :
    Ideal.span ({π} : Set R) = P := by
  have hle : Ideal.span ({π} : Set R) ≤ P := Ideal.le_of_dvd hdvd
  obtain ⟨p, rfl⟩ := hprin.principal
  obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton.mp (hle (Ideal.mem_span_singleton_self π))
  rcases hπ.isUnit_or_isUnit rfl with hpu | hu
  · exact absurd (Ideal.span_singleton_eq_top.mpr hpu) hP.ne_top
  · refine le_antisymm hle ((Submodule.span_singleton_le_iff_mem p _).mpr ?_)
    obtain ⟨v, huv⟩ := hu.exists_right_inv
    exact Ideal.mem_span_singleton.mpr ⟨v, by rw [mul_assoc, huv, mul_one]⟩

end CommRingPreliminaries

section DedekindElasticity

open scoped ENNReal
open Ideal UniqueFactorizationMonoid

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

namespace IsDedekindDomain

/-- Every non-field Dedekind domain $R$ has global elasticity $\rho(R) \ge 1$. -/
theorem one_le_monoidElasticity (h : ¬ IsField R) : 1 ≤ monoidElasticity R :=
  IsAtomicMonoid.one_le_monoidElasticity (exists_ne_zero_not_isUnit_iff_not_isField.mpr h)

/-- A Dedekind domain $R$ is a half-factorial domain if and only if $\rho(R) \le 1$. -/
theorem isHalfFactorialMonoid_iff_monoidElasticity_le_one :
    IsHalfFactorialMonoid R ↔ monoidElasticity R ≤ 1 := by
  rw [_root_.isHalfFactorialMonoid_iff_monoidElasticity_le_one]; exact and_iff_right inferInstance

/-- A non-field Dedekind domain $R$ is a half-factorial domain if and only if $\rho(R) = 1$. -/
theorem isHalfFactorialMonoid_iff_monoidElasticity_eq_one (h : ¬ IsField R) :
    IsHalfFactorialMonoid R ↔ monoidElasticity R = 1 := by
  rw [_root_.isHalfFactorialMonoid_iff_monoidElasticity_eq_one
    (exists_ne_zero_not_isUnit_iff_not_isField.mpr h)]; exact and_iff_right inferInstance

/-- A Dedekind domain $R$ is a unique factorization domain if and only if it is a principal ideal
domain. -/
theorem uniqueFactorizationMonoid_iff_isPrincipalIdealRing :
    UniqueFactorizationMonoid R ↔ IsPrincipalIdealRing R :=
  ⟨fun _ ↦ IsPrincipalIdealRing.of_isDedekindDomain_of_uniqueFactorizationMonoid R,
   fun _ ↦ inferInstance⟩

/-- A Dedekind domain $R$ is a unique factorization domain if and only if its ideal class group
`ClassGroup R` is a subsingleton. -/
theorem uniqueFactorizationMonoid_iff_subsingleton_classGroup :
    UniqueFactorizationMonoid R ↔ Subsingleton (ClassGroup R) := by
  rw [uniqueFactorizationMonoid_iff_isPrincipalIdealRing]
  refine ⟨fun _ ↦ Fintype.card_le_one_iff_subsingleton.mp card_classGroup_eq_one.le,
    fun h ↦ ⟨fun I ↦ ?_⟩⟩
  by_cases hI : I = ⊥
  · exact hI ▸ bot_isPrincipal
  · exact (ClassGroup.mk0_eq_one_iff (mem_nonZeroDivisors_iff_ne_zero.mpr hI)).mp
      (Subsingleton.elim _ 1)

/-- A Dedekind domain $R$ with finite class group is a unique factorization domain if and only if
`Nat.card (ClassGroup R) = 1`. -/
theorem uniqueFactorizationMonoid_iff_card_classGroup_eq_one [Finite (ClassGroup R)] :
    UniqueFactorizationMonoid R ↔ Nat.card (ClassGroup R) = 1 := by
  rw [uniqueFactorizationMonoid_iff_subsingleton_classGroup, ← Finite.card_le_one_iff_subsingleton]
  have := Nat.card_pos (α := ClassGroup R); omega

/-- A Dedekind domain $R$ with finite class group is a unique factorization domain if and only if
`davenportConst (Additive (ClassGroup R)) = 1`. -/
theorem uniqueFactorizationMonoid_iff_davenportConst_classGroup_eq_one [Finite (ClassGroup R)] :
    UniqueFactorizationMonoid R ↔ davenportConst (Additive (ClassGroup R)) = 1 := by
  rw [uniqueFactorizationMonoid_iff_subsingleton_classGroup, davenportConst_eq_one_iff]
  exact ⟨fun _ ↦ inferInstance, fun h ↦
    ⟨fun a b ↦ Additive.ofMul.injective (@Subsingleton.elim (Additive (ClassGroup R)) h _ _)⟩⟩

/-- For a Dedekind domain $R$ with finite class group, the following conditions are equivalent:
(1) `UniqueFactorizationMonoid R`; (2) `IsPrincipalIdealRing R`; (3) `Nat.card (ClassGroup R) = 1`;
(4) `davenportConst (Additive (ClassGroup R)) = 1`. -/
theorem tfae_uniqueFactorizationMonoid [Finite (ClassGroup R)] :
    List.TFAE [UniqueFactorizationMonoid R, IsPrincipalIdealRing R, Nat.card (ClassGroup R) = 1,
      davenportConst (Additive (ClassGroup R)) = 1] := by
  tfae_have 1 ↔ 2 := uniqueFactorizationMonoid_iff_isPrincipalIdealRing
  tfae_have 1 ↔ 3 := uniqueFactorizationMonoid_iff_card_classGroup_eq_one
  tfae_have 1 ↔ 4 := uniqueFactorizationMonoid_iff_davenportConst_classGroup_eq_one
  tfae_finish

/-- `IsDedekindDomain.idealClass` commutes with multiset products of nonzero ideals of a Dedekind
domain $R$. -/
theorem prod_map_idealClass {T : Multiset (Ideal R)} (hT : ∀ I ∈ T, I ≠ ⊥) :
    (T.map idealClass).prod = idealClass T.prod := by
  induction T using Multiset.induction_on with
  | empty => rw [Multiset.map_zero, Multiset.prod_zero, Multiset.prod_zero, idealClass_one]
  | cons a s ih =>
    have hs : ∀ I ∈ s, I ≠ ⊥ := fun I hI ↦ hT I (Multiset.mem_cons_of_mem hI)
    rw [Multiset.map_cons, Multiset.prod_cons, ih hs, Multiset.prod_cons,
      idealClass_mul (hT a (Multiset.mem_cons_self a s))
        (Multiset.prod_ne_zero (fun h0 ↦ hs 0 h0 rfl))]

/-- A multiset $T$ of nonzero ideals of a Dedekind domain $R$ has principal product if and only if
the product of the ideal classes of its elements is $1$. -/
theorem prod_map_idealClass_eq_one_iff_isPrincipal {T : Multiset (Ideal R)} (hT : ∀ I ∈ T, I ≠ ⊥) :
    (T.map idealClass).prod = 1 ↔ T.prod.IsPrincipal := by
  rw [prod_map_idealClass hT, idealClass_eq_one_iff (Multiset.prod_ne_zero (fun h0 ↦ hT 0 h0 rfl))]

/-- In a Dedekind domain $R$, if $\pi \in R$ is irreducible and
$P \in \mathrm{normalizedFactors}(\mathrm{span}\{\pi\})$ is principal, then
$\mathrm{normalizedFactors}(\mathrm{span}\{\pi\}) = \{P\}$. -/
theorem normalizedFactors_span_eq_singleton_of_isPrincipal {π : R} (hπ : Irreducible π)
    {P : Ideal R} (hP : P ∈ normalizedFactors (Ideal.span ({π} : Set R))) (hprin : P.IsPrincipal) :
    normalizedFactors (Ideal.span ({π} : Set R)) = {P} :=
  (eq_normalizedFactors_span_of_le_of_isPrincipal hπ
    (Multiset.singleton_le.mpr hP) (Multiset.singleton_ne_zero P) (by simpa using hprin)).symm

/-- In a Dedekind domain $R$, if $\pi \in R$ is irreducible and
$P \in \mathrm{normalizedFactors}(\mathrm{span}\{\pi\})$ is principal, then
$\mathrm{span}\{\pi\} = P$. -/
theorem span_singleton_eq_of_mem_normalizedFactors_of_isPrincipal {π : R} (hπ : Irreducible π)
    {P : Ideal R} (hP : P ∈ normalizedFactors (Ideal.span ({π} : Set R))) (hprin : P.IsPrincipal) :
    Ideal.span ({π} : Set R) = P :=
  Ideal.span_singleton_eq_of_irreducible_of_dvd_of_isPrincipal hπ
    (Ideal.isPrime_of_prime (prime_of_normalized_factor P hP))
    (dvd_of_mem_normalizedFactors hP) hprin

/-- For any irreducible $\pi \in R$ in a Dedekind domain $R$ with finite class group, the number of
prime-ideal factors of $\mathrm{span}\{\pi\}$ counted with multiplicity is at most
`davenportConst (Additive (ClassGroup R))`. -/
theorem card_normalizedFactors_span_le_davenportConst [Finite (ClassGroup R)] {π : R}
    (hπ : Irreducible π) :
    (normalizedFactors (Ideal.span ({π} : Set R))).card ≤
      davenportConst (Additive (ClassGroup R)) := by
  set S := normalizedFactors (Ideal.span ({π} : Set R))
  by_contra! hlt
  obtain ⟨P, hP⟩ := Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp (Nat.zero_lt_of_lt hlt))
  obtain ⟨S', hS'⟩ := Multiset.exists_cons_of_mem hP
  let L := S'.toList
  have hLlen : davenportConst (Additive (ClassGroup R)) ≤ L.length := by
    have h1 := congrArg Multiset.card hS'
    rw [Multiset.card_cons, ← Multiset.length_toList S'] at h1; dsimp [L]; omega
  obtain ⟨I, ⟨i₀, hi₀⟩, hsumI⟩ := hasZeroSumSubseq_of_davenportConst_le hLlen
    (fun i : Fin L.length ↦ Additive.ofMul (idealClass (L.get i)))
  let T : Multiset (Ideal R) := I.val.map L.get
  have hTS' : T ≤ S' := by
    have h1 : I.val ≤ (Finset.univ : Finset (Fin L.length)).val :=
      (Multiset.le_iff_subset I.nodup).mpr (Finset.subset_univ I)
    have h2 : (Finset.univ : Finset (Fin L.length)).val.map L.get = S' := by
      change (↑(List.finRange L.length) : Multiset _).map L.get = S'
      rw [Multiset.map_coe, List.map_get_finRange, Multiset.coe_toList]
    exact h2 ▸ Multiset.map_le_map h1
  have hTS : T ≤ S := hS' ▸ hTS'.trans (Multiset.le_cons_self S' P)
  have hT0 : T ≠ 0 :=
    Multiset.card_pos.mp (by rw [Multiset.card_map]; exact Finset.card_pos.mpr ⟨i₀, hi₀⟩)
  have hTne0 : ∀ Q ∈ T, Q ≠ ⊥ := fun Q hQ ↦
    ne_zero_of_mem_normalizedFactors (Multiset.mem_of_le hTS hQ)
  have hTprod1 : (T.map idealClass).prod = 1 := Additive.ofMul.injective <| by
    rw [ofMul_one, ← hsumI, ofMul_multiset_prod, Multiset.map_map, Multiset.map_map]; rfl
  have hTeq : T = S := eq_normalizedFactors_span_of_le_of_isPrincipal hπ hTS hT0
    ((prod_map_idealClass_eq_one_iff_isPrincipal hTne0).mp hTprod1)
  have hle : S.card ≤ S'.card := hTeq ▸ Multiset.card_le_card hTS'
  have hScard : S.card = S'.card + 1 := by rw [hS', Multiset.card_cons]
  omega

/-- Associated elements in a Dedekind domain $R$ have equal `IsDedekindDomain.spanWeight`. -/
theorem spanWeight_eq_of_associated {a b : R} (h : Associated a b) :
    spanWeight a = spanWeight b := by
  simp only [spanWeight_def, Ideal.span_singleton_eq_span_singleton.mpr h]

/-- For any irreducible $\pi \in R$ in a Dedekind domain $R$ with finite class group, its weighted
prime-ideal factor count satisfies $\mathrm{spanWeight}(\pi) \le \max(2, D(\mathrm{Cl}(R)))$. -/
theorem spanWeight_le_max_of_irreducible [Finite (ClassGroup R)] {π : R} (hπ : Irreducible π) :
    spanWeight π ≤ max 2 (davenportConst (Additive (ClassGroup R))) := by
  rcases spanWeight_eq_two_or_card_of_irreducible hπ with h2 | ⟨_, hcard⟩
  · exact h2.trans_le (le_max_left 2 _)
  · exact hcard.trans_le
      ((card_normalizedFactors_span_le_davenportConst hπ).trans (le_max_right 2 _))

/-- For any two irreducible factorizations $L_1, L_2$ of $x \in R$ in a Dedekind domain $R$ with
finite class group, $2 |L_1| \le \max(2, D(\mathrm{Cl}(R))) |L_2|$. -/
theorem two_mul_card_le_max_mul_card_of_isIrreducibleFactorization [Finite (ClassGroup R)] {x : R}
    {L₁ L₂ : Multiset R} (h₁ : IsIrreducibleFactorization x L₁)
    (h₂ : IsIrreducibleFactorization x L₂) :
    2 * L₁.card ≤ max 2 (davenportConst (Additive (ClassGroup R))) * L₂.card := by
  have hlow : 2 * L₁.card ≤ spanWeight x := by
    rw [← spanWeight_eq_of_associated h₁.2, spanWeight_prod (fun p hp ↦ (h₁.1 p hp).ne_zero),
      mul_comm]
    simpa [smul_eq_mul] using Multiset.card_nsmul_le_sum (s := L₁.map spanWeight) (a := 2)
      fun y hy ↦ by
        rcases Multiset.mem_map.mp hy with ⟨p, hp, rfl⟩
        exact two_le_spanWeight_of_irreducible (h₁.1 p hp)
  have hhigh : spanWeight x ≤ max 2 (davenportConst (Additive (ClassGroup R))) * L₂.card := by
    rw [← spanWeight_eq_of_associated h₂.2, spanWeight_prod (fun q hq ↦ (h₂.1 q hq).ne_zero),
      mul_comm]
    simpa [smul_eq_mul] using Multiset.sum_le_card_nsmul (L₂.map spanWeight)
      (max 2 (davenportConst (Additive (ClassGroup R)))) fun y hy ↦ by
        rcases Multiset.mem_map.mp hy with ⟨q, hq, rfl⟩
        exact spanWeight_le_max_of_irreducible (h₂.1 q hq)
  exact hlow.trans hhigh

/-- For any element $x$ of a Dedekind domain $R$ with finite class group,
$\rho(x) \le \max(1, D(\mathrm{Cl}(R)) / 2)$. -/
theorem elementElasticity_le_max_davenportConst [Finite (ClassGroup R)] (x : R) :
    elementElasticity x ≤ max 1 ((davenportConst (Additive (ClassGroup R)) : ℝ≥0∞) / 2) := by
  rw [elementElasticity_le_iff]
  rintro n ⟨L₁, h₁, rfl⟩ m ⟨L₂, h₂, rfl⟩
  have hineq := two_mul_card_le_max_mul_card_of_isIrreducibleFactorization h₁ h₂
  by_cases hm0 : L₂.card = 0
  · rw [hm0, mul_zero] at hineq; have hn0 : L₁.card = 0 := by omega
    simp [hm0, hn0]
  · set D := davenportConst (Additive (ClassGroup R))
    have hmax : max 1 ((D : ℝ≥0∞) / 2) = ((max 2 D : ℕ) : ℝ≥0∞) / 2 := by
      rcases le_total 2 D with hle | hle
      · rw [max_eq_right hle, max_eq_right]
        rw [ENNReal.le_div_iff_mul_le (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), one_mul]
        exact_mod_cast hle
      · rw [max_eq_left hle, max_eq_left, Nat.cast_two,
          ENNReal.div_self two_ne_zero ENNReal.ofNat_ne_top]
        rw [ENNReal.div_le_iff_le_mul (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), one_mul]
        exact_mod_cast hle
    rw [hmax, ENNReal.div_le_iff_le_mul (Or.inl (Nat.cast_ne_zero.mpr hm0))
      (Or.inl (ENNReal.natCast_ne_top L₂.card)), div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv,
      ENNReal.le_div_iff_mul_le (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), mul_comm]
    exact_mod_cast hineq

/-- For any Dedekind domain $R$ with finite class group,
$\rho(R) \le \max(1, D(\mathrm{Cl}(R)) / 2)$. -/
theorem monoidElasticity_le_max_davenportConst [Finite (ClassGroup R)] :
    monoidElasticity R ≤ max 1 ((davenportConst (Additive (ClassGroup R)) : ℝ≥0∞) / 2) :=
  monoidElasticity_le_iff.mpr fun x _ _ ↦ elementElasticity_le_max_davenportConst x

/-- For any Dedekind domain $R$ with finite class group that is not a unique factorization domain,
$\rho(R) \le D(\mathrm{Cl}(R)) / 2$. -/
theorem monoidElasticity_le_div_two_of_not_uniqueFactorizationMonoid [Finite (ClassGroup R)]
    (h : ¬ UniqueFactorizationMonoid R) :
    monoidElasticity R ≤ (davenportConst (Additive (ClassGroup R)) : ℝ≥0∞) / 2 := by
  have hD1 := mt uniqueFactorizationMonoid_iff_davenportConst_classGroup_eq_one.mpr h
  have hDpos := davenportConst_pos (Additive (ClassGroup R))
  refine monoidElasticity_le_max_davenportConst.trans ?_
  rw [max_eq_right]
  rw [ENNReal.le_div_iff_mul_le (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), one_mul]
  exact_mod_cast (by omega : 2 ≤ davenportConst (Additive (ClassGroup R)))

/-- Any Dedekind domain $R$ with finite class group satisfying $D(\mathrm{Cl}(R)) \le 2$ is a
half-factorial domain. -/
theorem isHalfFactorialMonoid_of_davenportConst_classGroup_le_two [Finite (ClassGroup R)]
    (hD : davenportConst (Additive (ClassGroup R)) ≤ 2) : IsHalfFactorialMonoid R := by
  rw [isHalfFactorialMonoid_iff_monoidElasticity_le_one]
  refine monoidElasticity_le_max_davenportConst.trans ?_
  rw [max_le_iff, ENNReal.div_le_iff_le_mul (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top),
    one_mul]
  exact ⟨le_rfl, by exact_mod_cast hD⟩

namespace HeightOneSpectrum

/-- The additive ideal class $[\mathfrak{p}_v] \in \mathrm{Additive}(\mathrm{ClassGroup}\,R)$ of a
height-one prime ideal $v$ of a Dedekind domain $R$. -/
noncomputable def primeIdealClass (v : HeightOneSpectrum R) : Additive (ClassGroup R) :=
  Additive.ofMul (ClassGroup.mk0 ⟨v.asIdeal, mem_nonZeroDivisors_iff_ne_zero.mpr v.ne_bot⟩)

/-- Unfolding equation for `IsDedekindDomain.HeightOneSpectrum.primeIdealClass`. -/
theorem primeIdealClass_def (v : HeightOneSpectrum R) : v.primeIdealClass =
    Additive.ofMul (ClassGroup.mk0 ⟨v.asIdeal, mem_nonZeroDivisors_iff_ne_zero.mpr v.ne_bot⟩) :=
  rfl

/-- `primeIdealClass v` agrees with `Additive.ofMul (IsDedekindDomain.idealClass v.asIdeal)`. -/
theorem primeIdealClass_eq_idealClass (v : HeightOneSpectrum R) :
    v.primeIdealClass = Additive.ofMul (idealClass v.asIdeal) := by
  rw [primeIdealClass_def, idealClass_eq_mk0 v.ne_bot]

/-- A height-one prime ideal $v$ of a Dedekind domain $R$ has zero additive ideal class if and only
if `v.asIdeal` is principal. -/
@[simp, grind =] theorem primeIdealClass_eq_zero_iff (v : HeightOneSpectrum R) :
    v.primeIdealClass = 0 ↔ v.asIdeal.IsPrincipal := by
  rw [primeIdealClass_eq_idealClass, ← ofMul_one, Additive.ofMul.injective.eq_iff,
    idealClass_eq_one_iff v.ne_bot]

/-- A finite product of height-one prime ideals in a Dedekind domain $R$ is nonzero. -/
theorem prod_asIdeal_ne_bot {ι : Type*} (s : Finset ι) (v : ι → HeightOneSpectrum R) :
    (∏ i ∈ s, (v i).asIdeal) ≠ ⊥ :=
  Finset.prod_ne_zero_iff.mpr fun i _ ↦ (v i).ne_bot

/-- A finite product $\prod_{i \in s} \mathfrak{p}_{v_i}$ of height-one prime ideals in a Dedekind
domain $R$ is principal if and only if $\sum_{i \in s} \mathrm{cl}^+(v_i) = 0$ in
`Additive (ClassGroup R)`. -/
theorem isPrincipal_prod_asIdeal_iff {ι : Type*} (s : Finset ι) (v : ι → HeightOneSpectrum R) :
    (∏ i ∈ s, (v i).asIdeal).IsPrincipal ↔ ∑ i ∈ s, (v i).primeIdealClass = 0 := by
  have h := prod_map_idealClass_eq_one_iff_isPrincipal (T := s.val.map fun i ↦ (v i).asIdeal)
    fun I hI ↦ by rcases Multiset.mem_map.mp hI with ⟨i, _, rfl⟩; exact (v i).ne_bot
  simp only [primeIdealClass_eq_idealClass, ← ofMul_prod, ← ofMul_one,
    Additive.ofMul.injective.eq_iff]
  rw [Finset.prod, Finset.prod, ← h, Multiset.map_map]; rfl

/-- A finite product $\prod_{i \in S} \mathfrak{p}_{v_i}$ of height-one prime ideals in a Dedekind
domain $R$ is a nontrivial principal ideal if and only if $S$ is nonempty and
$\sum_{i \in S} \mathrm{cl}^+(v_i) = 0$ in `Additive (ClassGroup R)`. -/
theorem isNontrivialPrincipalIdeal_prod_asIdeal_iff {ι : Type*} (S : Finset ι)
    (v : ι → HeightOneSpectrum R) :
    (∏ i ∈ S, (v i).asIdeal).IsNontrivialPrincipalIdeal ↔
      S.Nonempty ∧ ∑ i ∈ S, (v i).primeIdealClass = 0 := by
  simp only [Ideal.isNontrivialPrincipalIdeal_iff, isPrincipal_prod_asIdeal_iff, ne_eq,
    prod_asIdeal_eq_top_iff, prod_asIdeal_ne_bot S v, not_false_eq_true, true_and,
    ← Finset.ne_empty_iff_nonempty, and_comm]

/-- An ideal $J$ of a Dedekind domain $R$ divides a finite product
$\prod_{i \in s} \mathfrak{p}_{v_i}$ of height-one prime ideals if and only if
$J = \prod_{i \in I} \mathfrak{p}_{v_i}$ for some subset $I \subseteq s$. -/
theorem dvd_prod_asIdeal_iff {ι : Type*} (s : Finset ι) (v : ι → HeightOneSpectrum R)
    (J : Ideal R) : J ∣ (∏ i ∈ s, (v i).asIdeal) ↔ ∃ I ⊆ s, J = ∏ i ∈ I, (v i).asIdeal := by
  classical
  refine ⟨?_, fun ⟨I, hI, hJ⟩ ↦ hJ ▸ Finset.prod_dvd_prod_of_subset _ _ _ hI⟩
  induction s using Finset.induction_on generalizing J with
  | empty =>
    intro hdvd; simp only [Finset.prod_empty, Ideal.one_eq_top, Ideal.dvd_top_iff] at hdvd
    exact ⟨∅, Finset.empty_subset _, hdvd.trans Ideal.one_eq_top.symm⟩
  | insert a s ha ih =>
    intro hdvd; rw [Finset.prod_insert ha, dvd_mul] at hdvd
    rcases hdvd with ⟨d₁, d₂, hd₁, hd₂, rfl⟩
    rcases ih d₂ hd₂ with ⟨I, hI, rfl⟩
    rcases (v a).prime.irreducible.dvd_iff.mp hd₁ with hd₁_unit | hd₁_assoc
    · refine ⟨I, subset_trans hI (Finset.subset_insert a s), ?_⟩
      rw [Ideal.isUnit_iff.mp hd₁_unit, ← Ideal.one_eq_top, one_mul]
    · have haI : a ∉ I := fun h ↦ ha (hI h)
      refine ⟨insert a I, Finset.insert_subset_insert a hI, ?_⟩
      rw [Finset.prod_insert haI, associated_iff_eq.mp hd₁_assoc.symm]

/-- A product $\prod_{i=1}^\ell \mathfrak{p}_{v_i}$ of height-one prime ideals in a Dedekind domain
$R$ factors as a product of two nontrivial principal ideals if and only if
$(\mathrm{cl}^+(v_1), \dots, \mathrm{cl}^+(v_\ell))$ is a zero-sum sequence that splits into two
disjoint nonempty zero-sum subsequences. -/
theorem exists_mul_isNontrivialPrincipal_eq_prod_iff {ℓ : ℕ} (v : Fin ℓ → HeightOneSpectrum R) :
    (∃ J₁ J₂ : Ideal R, J₁.IsNontrivialPrincipalIdeal ∧ J₂.IsNontrivialPrincipalIdeal ∧
      (∏ i, (v i).asIdeal) = J₁ * J₂) ↔
      IsZeroSumSeq (fun i ↦ (v i).primeIdealClass) ∧
        SplitsIntoTwoZeroSumSubseqs (fun i ↦ (v i).primeIdealClass) := by
  classical
  refine ⟨?_, ?_⟩
  · rintro ⟨J₁, J₂, hJ₁, hJ₂, heq⟩
    obtain ⟨I₁, -, rfl⟩ := (dvd_prod_asIdeal_iff Finset.univ v J₁).mp ⟨J₂, heq⟩
    let I₂ : Finset (Fin ℓ) := Finset.univ \ I₁
    have hdisj : Disjoint I₁ I₂ := disjoint_sdiff_self_right
    have hunion : I₁ ∪ I₂ = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ I₁)
    have hJ₂_eq : J₂ = ∏ i ∈ I₂, (v i).asIdeal :=
      mul_left_cancel₀ (prod_asIdeal_ne_bot I₁ v) (by rw [← heq, ← Finset.prod_union hdisj, hunion])
    subst hJ₂_eq
    rw [isNontrivialPrincipalIdeal_prod_asIdeal_iff] at hJ₁ hJ₂
    refine ⟨?_, I₁, I₂, hdisj, hJ₁, hJ₂⟩
    rw [isZeroSumSeq_iff, ← hunion, Finset.sum_union hdisj, hJ₁.2, hJ₂.2, add_zero]
  · rintro ⟨hzero_seq, I₁, _, hdisj, hI₁, ⟨j₀, hj₀⟩, _⟩
    let S₂ : Finset (Fin ℓ) := Finset.univ \ I₁
    have hS₂_ne : S₂.Nonempty :=
      ⟨j₀, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j₀, Finset.disjoint_right.mp hdisj hj₀⟩⟩
    have hS₂_sum : ∑ i ∈ S₂, (v i).primeIdealClass = 0 := by
      rw [Finset.sum_sdiff_eq_sub (Finset.subset_univ I₁), isZeroSumSeq_iff.mp hzero_seq, hI₁.2,
        sub_zero]
    exact ⟨∏ i ∈ I₁, (v i).asIdeal, ∏ i ∈ S₂, (v i).asIdeal,
      (isNontrivialPrincipalIdeal_prod_asIdeal_iff I₁ v).mpr hI₁,
      (isNontrivialPrincipalIdeal_prod_asIdeal_iff S₂ v).mpr ⟨hS₂_ne, hS₂_sum⟩,
      by rw [← Finset.prod_union disjoint_sdiff_self_right,
        Finset.union_sdiff_of_subset (Finset.subset_univ I₁)]⟩

/-- If $\mathrm{span}\{\beta\} = \prod_{i=1}^\ell \mathfrak{p}_{v_i}$ is a nonempty product of
height-one prime ideals in a Dedekind domain $R$ ($\ell \ge 1$), then $\beta \in R$ is irreducible
if and only if $(\mathrm{cl}^+(v_1), \dots, \mathrm{cl}^+(v_\ell))$ does not split into two
disjoint nonempty zero-sum subsequences. -/
theorem irreducible_iff_not_splitsIntoTwoZeroSumSubseqs {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (v : Fin ℓ → HeightOneSpectrum R) {β : R} (hβ : Ideal.span {β} = ∏ i, (v i).asIdeal) :
    Irreducible β ↔ ¬ SplitsIntoTwoZeroSumSubseqs (fun i ↦ (v i).primeIdealClass) := by
  have hzero_seq : IsZeroSumSeq (fun i ↦ (v i).primeIdealClass) :=
    (isPrincipal_prod_asIdeal_iff Finset.univ v).mp (hβ ▸ ⟨⟨β, rfl⟩⟩)
  have hβ_nontriv : (Ideal.span {β}).IsNontrivialPrincipalIdeal := by
    rw [hβ, isNontrivialPrincipalIdeal_prod_asIdeal_iff]
    exact ⟨⟨⟨0, hℓ⟩, Finset.mem_univ _⟩, hzero_seq⟩
  have hirr_iff : Irreducible β ↔
      ¬ ∃ J₁ J₂ : Ideal R, J₁.IsNontrivialPrincipalIdeal ∧ J₂.IsNontrivialPrincipalIdeal ∧
        Ideal.span {β} = J₁ * J₂ := by
    rw [Ideal.isNontrivialPrincipalIdeal_span_singleton_iff] at hβ_nontriv
    refine ⟨fun hirr ⟨J₁, J₂, hJ₁, hJ₂, heq⟩ ↦ ?_, fun hnot ↦ ⟨hβ_nontriv.2, fun a b hab ↦ ?_⟩⟩
    · rcases hJ₁.1 with ⟨⟨a, rfl⟩⟩; rcases hJ₂.1 with ⟨⟨b, rfl⟩⟩
      rw [Ideal.isNontrivialPrincipalIdeal_span_singleton_iff] at hJ₁ hJ₂
      rw [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_eq_span_singleton] at heq
      rcases heq.symm with ⟨u, hu⟩
      rcases hirr.isUnit_or_isUnit (a := a) (b := b * u) (by rw [← mul_assoc, hu]) with ha | hbu
      · exact hJ₁.2 ha
      · exact hJ₂.2 ((IsUnit.mul_right_iff u.isUnit).mp hbu)
    · by_contra! hunit
      exact hnot ⟨Ideal.span {a}, Ideal.span {b},
        Ideal.isNontrivialPrincipalIdeal_span_singleton_iff.mpr
          ⟨fun ha0 ↦ hβ_nontriv.1 (by rw [hab, ha0, zero_mul]), hunit.1⟩,
        Ideal.isNontrivialPrincipalIdeal_span_singleton_iff.mpr
          ⟨fun hb0 ↦ hβ_nontriv.1 (by rw [hab, hb0, mul_zero]), hunit.2⟩,
        by rw [Ideal.span_singleton_mul_span_singleton, hab]⟩
  rw [hirr_iff, hβ, exists_mul_isNontrivialPrincipal_eq_prod_iff]
  simp only [hzero_seq, true_and]

/-- Every minimal zero-sum sequence of height-one prime ideal classes of length $\ell \ge 1$ in a
Dedekind domain $R$ is realized by an irreducible generator $\beta \in R$. -/
theorem exists_irreducible_span_eq_prod {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (v : Fin ℓ → HeightOneSpectrum R)
    (hmin : IsMinimalZeroSumSeq (fun i ↦ (v i).primeIdealClass)) :
    ∃ β : R, Irreducible β ∧ Ideal.span ({β} : Set R) = ∏ i, (v i).asIdeal := by
  obtain ⟨⟨β, hβ⟩⟩ := (isPrincipal_prod_asIdeal_iff Finset.univ v).mpr hmin.isZeroSumSeq
  exact ⟨β, (irreducible_iff_not_splitsIntoTwoZeroSumSubseqs hℓ v hβ.symm).mpr
    hmin.not_splitsIntoTwoZeroSumSubseqs, hβ.symm⟩

private lemma irreducible_span_eq_prod_subset_minimalZeroSumSeq :
    {ℓ : ℕ | ∃ (v : Fin ℓ → HeightOneSpectrum R) (β : R),
      Irreducible β ∧ Ideal.span {β} = ∏ i, (v i).asIdeal} ⊆
    {ℓ : ℕ | 1 ≤ ℓ ∧ ∃ a : Fin ℓ → Additive (ClassGroup R), IsMinimalZeroSumSeq a} := by
  rintro ℓ ⟨v, β, hirr, hβ⟩
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · simp only [Finset.univ_eq_empty, Finset.prod_empty, Ideal.one_eq_top,
      Ideal.span_singleton_eq_top] at hβ
    exact (hirr.not_isUnit hβ).elim
  · exact ⟨hℓ, fun i ↦ (v i).primeIdealClass,
      (isPrincipal_prod_asIdeal_iff Finset.univ v).mp (hβ ▸ ⟨⟨β, rfl⟩⟩),
      (irreducible_iff_not_splitsIntoTwoZeroSumSubseqs hℓ v hβ).mp hirr⟩

private lemma irreducible_span_eq_prod_eq_minimalZeroSumSeq
    (hsurj : Function.Surjective (primeIdealClass (R := R))) :
    {ℓ : ℕ | ∃ (v : Fin ℓ → HeightOneSpectrum R) (β : R),
      Irreducible β ∧ Ideal.span {β} = ∏ i, (v i).asIdeal} =
    {ℓ : ℕ | 1 ≤ ℓ ∧ ∃ a : Fin ℓ → Additive (ClassGroup R), IsMinimalZeroSumSeq a} := by
  refine Set.Subset.antisymm irreducible_span_eq_prod_subset_minimalZeroSumSeq ?_
  rintro ℓ ⟨hℓ, a, hmin⟩
  let v : Fin ℓ → HeightOneSpectrum R := fun i ↦ Function.surjInv hsurj (a i)
  have hv : (fun i ↦ (v i).primeIdealClass) = a := funext fun i ↦ Function.surjInv_eq hsurj (a i)
  obtain ⟨β, hβirr, hβ⟩ := exists_irreducible_span_eq_prod hℓ v (hv.symm ▸ hmin)
  exact ⟨v, β, hβirr, hβ⟩

/-- If `IsDedekindDomain.HeightOneSpectrum.primeIdealClass` is surjective, the set of height-one
prime-ideal factorization lengths $\ell \in \mathbb{N}$ of principal ideals
$\mathrm{span}\{\beta\}$ generated by irreducible elements $\beta \in R$ is nonempty. -/
theorem nonempty_irreducible_span_eq_prod
    (hsurj : Function.Surjective (primeIdealClass (R := R))) :
    {ℓ : ℕ | ∃ (v : Fin ℓ → HeightOneSpectrum R) (β : R),
      Irreducible β ∧ Ideal.span {β} = ∏ i, (v i).asIdeal}.Nonempty := by
  rw [irreducible_span_eq_prod_eq_minimalZeroSumSeq hsurj]
  exact nonempty_isMinimalZeroSumSeq_lengths (Additive (ClassGroup R))

/-- In a Dedekind domain $R$ with finite class group, the set of height-one prime-ideal
factorization lengths $\ell \in \mathbb{N}$ of principal ideals $\mathrm{span}\{\beta\}$ generated
by irreducible elements $\beta \in R$ is bounded above (by $D(\mathrm{Cl}(R))$). -/
theorem bddAbove_irreducible_span_eq_prod [Finite (ClassGroup R)] :
    BddAbove {ℓ : ℕ | ∃ (v : Fin ℓ → HeightOneSpectrum R) (β : R),
      Irreducible β ∧ Ideal.span {β} = ∏ i, (v i).asIdeal} :=
  (bddAbove_isMinimalZeroSumSeq_lengths (Additive (ClassGroup R))).mono
    irreducible_span_eq_prod_subset_minimalZeroSumSeq

end HeightOneSpectrum

end IsDedekindDomain

/-- For a Dedekind domain $R$ with finite class group in which every ideal class contains a
height-one prime ideal, the Davenport constant $D(\mathrm{Cl}(R))$ equals the supremum of the
nonempty, bounded-above set of height-one prime-ideal factorization lengths of principal ideals
$\mathrm{span}\{\beta\}$ generated by irreducible elements $\beta \in R$. -/
theorem davenportConst_classGroup_eq_sSup_irreducible [Finite (ClassGroup R)]
    (hsurj : Function.Surjective (IsDedekindDomain.HeightOneSpectrum.primeIdealClass (R := R))) :
    davenportConst (Additive (ClassGroup R)) =
      sSup {ℓ : ℕ | ∃ (v : Fin ℓ → IsDedekindDomain.HeightOneSpectrum R) (β : R),
        Irreducible β ∧ Ideal.span {β} = ∏ i, (v i).asIdeal} := by
  rw [davenportConst_def,
    IsDedekindDomain.HeightOneSpectrum.irreducible_span_eq_prod_eq_minimalZeroSumSeq hsurj]

namespace IsDedekindDomain

/-- In a Dedekind domain $R$ with finite class group, if every nonzero ideal class $c \ne 0$ in
`Additive (ClassGroup R)` contains a height-one prime ideal and $2 \le D(\mathrm{Cl}(R))$, then
there exists a nonzero nonunit $x \in R$ satisfying $\{2, D(\mathrm{Cl}(R))\} \subseteq
\mathsf{L}(x)$. -/
theorem exists_factorizationLengths_davenportConst_of_ne_zero [Finite (ClassGroup R)]
    (hsurj : ∀ c : Additive (ClassGroup R), c ≠ 0 →
      ∃ v : HeightOneSpectrum R, v.primeIdealClass = c)
    (hD2 : 2 ≤ davenportConst (Additive (ClassGroup R))) :
    ∃ x : R, x ≠ 0 ∧ ¬ IsUnit x ∧
      ({2, davenportConst (Additive (ClassGroup R))} : Set ℕ) ⊆ factorizationLengths x := by
  set D := davenportConst (Additive (ClassGroup R))
  obtain ⟨a, hmin⟩ := exists_isMinimalZeroSumSeq_davenportConst (Additive (ClassGroup R))
  have ha0 : ∀ i : Fin D, a i ≠ 0 := fun i ↦ hmin.ne_zero hD2 i
  choose v₁ hv₁ using fun i : Fin D ↦ hsurj (a i) (ha0 i)
  choose v₂ hv₂ using fun i : Fin D ↦ hsurj (-a i) (neg_ne_zero.mpr (ha0 i))
  have hva : (fun i ↦ (v₁ i).primeIdealClass) = a := funext hv₁
  have hvna : (fun i ↦ (v₂ i).primeIdealClass) = (AddEquiv.neg _ ∘ a) := funext hv₂
  obtain ⟨α, hα, hαspan⟩ := HeightOneSpectrum.exists_irreducible_span_eq_prod (by omega) v₁
    (hva.symm ▸ hmin)
  obtain ⟨β, hβ, hβspan⟩ := HeightOneSpectrum.exists_irreducible_span_eq_prod (by omega) v₂
    (hvna.symm ▸ (AddEquiv.neg _).isMinimalZeroSumSeq_comp_iff.mpr hmin)
  have hγex : ∀ i : Fin D, ∃ γ : R, Irreducible γ ∧
      Ideal.span ({γ} : Set R) = (v₁ i).asIdeal * (v₂ i).asIdeal := fun i ↦ by
    let w : Fin 2 → HeightOneSpectrum R := ![v₁ i, v₂ i]
    have hw : (fun j ↦ (w j).primeIdealClass) = ![a i, -a i] := by
      ext j; fin_cases j <;> simp [w, hv₁ i, hv₂ i]
    obtain ⟨γ, hγ, hγspan⟩ := HeightOneSpectrum.exists_irreducible_span_eq_prod (by decide) w
      (hw.symm ▸ isMinimalZeroSumSeq_pair_neg (ha0 i))
    exact ⟨γ, hγ, by simpa [w, Fin.prod_univ_two] using hγspan⟩
  choose γ hγ_irr hγ_span using hγex
  have hspan_prod : ∀ s : Finset (Fin D),
      Ideal.span ({∏ i ∈ s, γ i} : Set R) = ∏ i ∈ s, Ideal.span ({γ i} : Set R) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      rw [Finset.prod_insert hj, Finset.prod_insert hj, ← ih,
        Ideal.span_singleton_mul_span_singleton]
  have hspan_eq : Ideal.span ({∏ i : Fin D, γ i} : Set R) = Ideal.span ({α * β} : Set R) := by
    rw [hspan_prod Finset.univ, Finset.prod_congr rfl (fun i _ ↦ hγ_span i),
      Finset.prod_mul_distrib, ← hαspan, ← hβspan, Ideal.span_singleton_mul_span_singleton]
  let L : Multiset R := (Finset.univ : Finset (Fin D)).val.map γ
  have hLprod : L.prod = ∏ i : Fin D, γ i := rfl
  refine ⟨α * β, mul_ne_zero hα.ne_zero hβ.ne_zero,
    fun hu ↦ hα.not_isUnit (isUnit_of_mul_isUnit_left hu),
    Set.insert_subset_iff.mpr ⟨⟨{α, β}, ⟨?_, by simp⟩, by simp⟩,
      Set.singleton_subset_iff.mpr
        ⟨L, ⟨?_, hLprod ▸ Ideal.span_singleton_eq_span_singleton.mp hspan_eq⟩, by simp [L]⟩⟩⟩
  · rintro x hx; rcases Multiset.mem_cons.mp hx with rfl | hx
    · exact hα
    · exact (Multiset.mem_singleton.mp hx) ▸ hβ
  · rintro x hx; rcases Multiset.mem_map.mp hx with ⟨i, _, rfl⟩; exact hγ_irr i

/-- In a Dedekind domain $R$ with finite class group that is not a unique factorization domain, if
every nonzero ideal class $c \ne 0$ in `Additive (ClassGroup R)` contains a height-one prime ideal,
there exists a nonzero nonunit $x \in R$ satisfying $\{2, D(\mathrm{Cl}(R))\} \subseteq
\mathsf{L}(x)$. -/
theorem exists_factorizationLengths_davenportConst [Finite (ClassGroup R)]
    (hsurj : ∀ c : Additive (ClassGroup R), c ≠ 0 →
      ∃ v : HeightOneSpectrum R, v.primeIdealClass = c)
    (h : ¬ UniqueFactorizationMonoid R) :
    ∃ x : R, x ≠ 0 ∧ ¬ IsUnit x ∧
      ({2, davenportConst (Additive (ClassGroup R))} : Set ℕ) ⊆ factorizationLengths x := by
  have hD1 := mt uniqueFactorizationMonoid_iff_davenportConst_classGroup_eq_one.mpr h
  have hDpos := davenportConst_pos (Additive (ClassGroup R))
  exact exists_factorizationLengths_davenportConst_of_ne_zero hsurj (by omega)

/-- **Valenza–Narkiewicz formula**: let $R$ be a non-field Dedekind domain with finite class group
in which every nonzero ideal class $c \ne 0$ in `Additive (ClassGroup R)` contains a height-one
prime ideal. Then $\rho(R) = \max(1, D(\mathrm{Cl}(R)) / 2)$. -/
theorem monoidElasticity_eq_max_davenportConst [Finite (ClassGroup R)]
    (hsurj : ∀ c : Additive (ClassGroup R), c ≠ 0 →
      ∃ v : HeightOneSpectrum R, v.primeIdealClass = c)
    (hR : ¬ IsField R) :
    monoidElasticity R = max 1 ((davenportConst (Additive (ClassGroup R)) : ℝ≥0∞) / 2) := by
  refine le_antisymm monoidElasticity_le_max_davenportConst
    (max_le (one_le_monoidElasticity hR) ?_)
  by_cases hufd : UniqueFactorizationMonoid R
  · rw [uniqueFactorizationMonoid_iff_davenportConst_classGroup_eq_one.mp hufd, Nat.cast_one]
    exact ENNReal.half_le_self.trans (one_le_monoidElasticity hR)
  · obtain ⟨x, hx0, hxu, hx⟩ := exists_factorizationLengths_davenportConst hsurj hufd
    obtain ⟨h2, hD⟩ := Set.insert_subset_iff.mp hx
    rw [Set.singleton_subset_iff] at hD
    exact (div_le_elementElasticity hD h2).trans (elementElasticity_le_monoidElasticity hx0 hxu)

/-- **Valenza–Narkiewicz formula** when `IsDedekindDomain.HeightOneSpectrum.primeIdealClass` is
surjective onto `Additive (ClassGroup R)`. -/
theorem monoidElasticity_eq_max_davenportConst_of_surjective [Finite (ClassGroup R)]
    (hsurj : Function.Surjective (HeightOneSpectrum.primeIdealClass (R := R))) :
    monoidElasticity R = max 1 ((davenportConst (Additive (ClassGroup R)) : ℝ≥0∞) / 2) :=
  monoidElasticity_eq_max_davenportConst (fun c _ ↦ hsurj c) (hsurj 0).choose.not_isField

/-- If $R$ is a half-factorial Dedekind domain with finite class group in which every nonzero ideal
class $c \ne 0$ in `Additive (ClassGroup R)` contains a height-one prime ideal, then
$|\mathrm{Cl}(R)| \le 2$. -/
theorem card_classGroup_le_two_of_isHalfFactorialMonoid [Finite (ClassGroup R)]
    [IsHalfFactorialMonoid R]
    (hsurj : ∀ c : Additive (ClassGroup R), c ≠ 0 →
      ∃ v : HeightOneSpectrum R, v.primeIdealClass = c) :
    Nat.card (ClassGroup R) ≤ 2 := by
  rw [← Nat.card_congr Additive.toMul, ← davenportConst_le_two_iff_card_le_two]
  by_contra! hlt
  obtain ⟨x, _, _, hx⟩ := exists_factorizationLengths_davenportConst_of_ne_zero hsurj (by omega)
  obtain ⟨h2len, hDlen⟩ := Set.insert_subset_iff.mp hx
  rw [Set.singleton_subset_iff] at hDlen
  have := IsHalfFactorialMonoid.subsingleton_factorizationLengths x hDlen h2len
  omega

/-- **Carlitz's theorem**: let $R$ be a Dedekind domain with finite class group in which every
nonzero ideal class $c \ne 0$ in `Additive (ClassGroup R)` contains a height-one prime ideal. Then
$R$ is a half-factorial domain if and only if $|\mathrm{Cl}(R)| \le 2$. -/
theorem isHalfFactorialMonoid_iff_card_classGroup_le_two [Finite (ClassGroup R)]
    (hsurj : ∀ c : Additive (ClassGroup R), c ≠ 0 →
      ∃ v : HeightOneSpectrum R, v.primeIdealClass = c) :
    IsHalfFactorialMonoid R ↔ Nat.card (ClassGroup R) ≤ 2 :=
  ⟨fun _ ↦ card_classGroup_le_two_of_isHalfFactorialMonoid hsurj,
   isHalfFactorialMonoid_of_card_classGroup_le_two⟩

/-- **Carlitz's theorem** when `IsDedekindDomain.HeightOneSpectrum.primeIdealClass` is surjective
onto `Additive (ClassGroup R)`. -/
theorem isHalfFactorialMonoid_iff_card_classGroup_le_two_of_surjective [Finite (ClassGroup R)]
    (hsurj : Function.Surjective (HeightOneSpectrum.primeIdealClass (R := R))) :
    IsHalfFactorialMonoid R ↔ Nat.card (ClassGroup R) ≤ 2 :=
  isHalfFactorialMonoid_iff_card_classGroup_le_two (fun c _ ↦ hsurj c)

end IsDedekindDomain

end DedekindElasticity

section IntWitnesses

private def twoHeightOneSpectrumInt : IsDedekindDomain.HeightOneSpectrum ℤ where
  asIdeal := Ideal.span {(2 : ℤ)}
  isPrime := (Ideal.span_singleton_prime (by decide : (2 : ℤ) ≠ 0)).mpr
    (Nat.prime_iff_prime_int.mp Nat.prime_two)
  ne_bot := mt Ideal.span_singleton_eq_bot.mp (by decide)

/-- On the Dedekind domain $\mathbb{Z}$, the additive height-one prime-ideal class map
`IsDedekindDomain.HeightOneSpectrum.primeIdealClass` is surjective onto
`Additive (ClassGroup ℤ)`. -/
theorem IsDedekindDomain.HeightOneSpectrum.primeIdealClass_surjective_int :
    Function.Surjective (IsDedekindDomain.HeightOneSpectrum.primeIdealClass (R := ℤ)) := by
  have hsub : Subsingleton (ClassGroup ℤ) :=
    IsDedekindDomain.uniqueFactorizationMonoid_iff_subsingleton_classGroup.mp inferInstance
  intro c
  exact ⟨twoHeightOneSpectrumInt, Additive.toMul.injective (Subsingleton.elim _ _)⟩

/-- Concrete Dedekind witness on $\mathbb{Z}$: the ring of integers $\mathbb{Z}$ is a
half-factorial domain. -/
theorem isHalfFactorialMonoid_int : IsHalfFactorialMonoid ℤ :=
  (IsDedekindDomain.isHalfFactorialMonoid_iff_card_classGroup_le_two_of_surjective
    IsDedekindDomain.HeightOneSpectrum.primeIdealClass_surjective_int).mpr <| by
    rw [Nat.card_eq_fintype_card, card_classGroup_eq_one]; decide

/-- Concrete Dedekind witness on $\mathbb{Z}$: the global elasticity of $\mathbb{Z}$ is
$\rho(\mathbb{Z}) = 1$. -/
theorem monoidElasticity_int : monoidElasticity ℤ = 1 := by
  rw [IsDedekindDomain.monoidElasticity_eq_max_davenportConst_of_surjective
      IsDedekindDomain.HeightOneSpectrum.primeIdealClass_surjective_int,
    IsDedekindDomain.uniqueFactorizationMonoid_iff_davenportConst_classGroup_eq_one.mp
      (inferInstance : UniqueFactorizationMonoid ℤ)]
  simp

end IntWitnesses
