module

public import PaperLib.NumberTheory.QuadraticForm.BinaryRepresentation.Defs
public import PaperLib.NumberTheory.QuadraticOrder.ConductorLattice.Discriminant
public import TauCeti.NumberTheory.BinaryQuadraticForm.Ideal.Class
public import TauCeti.NumberTheory.NumberField.Global.Orders.RayClass
public import TauCeti.NumberTheory.NumberField.QuadraticAlgebra
public import TauCeti.RingTheory.Ideal.Norm.AbsNorm

import PaperLib.NumberTheory.QuadraticForm.MeanSquare.ConductorDescent
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.NumberTheory.RamificationInertia.Unramified
import Mathlib.RingTheory.Ideal.Norm.RelNorm
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.BinaryQuadraticForm.Ideal.Norm
import TauCeti.NumberTheory.NumberField.RamifiedPrimes
import TauCeti.RingTheory.Ideal.Conductor
import TauCeti.RingTheory.Ideal.Quotient.Coprime

/-!
# Representation-Ideal Bijection and Prime Splitting in Quadratic Orders

This module establishes the exact correspondence between integer representations of positive
integers coprime to the conductor by primitive positive-definite binary quadratic forms and ideals
of the maximal order in a given Picard class of the quadratic order, together with the triviality
of Picard classes of rational primes coprime to the conductor and the prime splitting trichotomy
in quadratic number fields, under standard Lean axioms.

## Main declarations

* `ModularForm.mem_integralIdealsPrimeTo_conductorModulus_iff_coprime`: a nonzero ideal of `𝓞 K`
  is coprime to the conductor modulus of the quadratic order of discriminant `D` if and only if
  its absolute norm is coprime to `D.conductorPart`.
* `ModularForm.absNorm_integralIdealsAwayConductorEquiv`: extending an ideal of an order coprime
  to the conductor to `𝓞 K` preserves its quotient cardinality (absolute norm).
* `TauCeti.BinaryQuadraticForm.reprCount_eq_orderUnitCount_mul_card_ideals`: for a primitive
  positive-definite binary quadratic form `f` of discriminant `-q` and any `n ≥ 1` coprime to
  `(-q).conductorPart`, `f.reprCount n` equals `orderUnitCount (-q)` times the number of nonzero
  ideals of `𝓞 K` of absolute norm `n` that are prime to the conductor and lie in the inverse
  Picard class of `f`.
* `ModularForm.span_natPrime_mem_integralIdealsPrimeTo_conductorModulus` and
  `ModularForm.picClass_span_natPrime`: for a rational prime `p` not dividing `D.conductorPart`,
  the ideal `p 𝓞 K` is prime to the conductor and has trivial Picard class in `Pic O`.
* `ModularForm.quadratic_prime_splitting_cases`: for a quadratic number field
  `K = QuadraticAlgebra ℚ (D : ℚ) 0` and a rational prime `p`, the ideal `p 𝓞 K` is split, inert,
  or ramified, with ramification occurring if and only if `p ∣ D.fundamentalDiscrPart`.

## References

* Zhipeng Lu, Xianchang Meng, *Asymptotic estimate on the distance energy of lattices*,
  arXiv:2211.12682 (2022) (source licensed under CC0 1.0).
-/

public section

open Finset NumberField
open scoped MatrixGroups nonZeroDivisors

namespace ModularForm

open TauCeti TauCeti.GlobalNumberFields TauCeti.QuadraticOrder

/-! ### Ideals prime to the conductor and quotient norms -/

/-- A nonzero ideal `J` of `𝓞 K` (where `K = QuadraticAlgebra ℚ (D : ℚ) 0`) is prime to the
conductor modulus of the quadratic order `O` of discriminant `D` if and only if its absolute norm
is coprime to `D.conductorPart`. -/
theorem mem_integralIdealsPrimeTo_conductorModulus_iff_coprime
    {D : ℤ} (hD : D % 4 = 0 ∨ D % 4 = 1) [Fact (¬ IsSquare D)]
    (J : (Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)))⁰) :
    (J : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) ∈
        integralIdealsPrimeTo (numberFieldOrder D hD).conductorModulus ↔
      (Ideal.absNorm (J : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)))).Coprime D.conductorPart := by
  set K := QuadraticAlgebra ℚ (D : ℚ) 0
  set O := numberFieldOrder D hD
  have hJ0 : (J : Ideal (𝓞 K)) ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.mp J.property
  rw [O.mem_integralIdealsPrimeTo_conductorModulus_iff, conductor_numberFieldOrder D hD]
  constructor
  · rintro ⟨-, hsup⟩
    exact Ideal.absNorm_coprime_of_isCoprime_span_natCast (Ideal.isCoprime_iff_sup_eq.mpr hsup)
  · intro hcop
    refine ⟨hJ0, (Ideal.eq_top_iff_one _).mpr ?_⟩
    have hcopZ : IsCoprime (Ideal.absNorm (J : Ideal (𝓞 K)) : ℤ) (D.conductorPart : ℤ) :=
      Int.isCoprime_iff_gcd_eq_one.mpr
        (by simpa [Int.gcd_natCast_natCast] using hcop.gcd_eq_one)
    obtain ⟨u, v, huv⟩ := hcopZ
    have h1 : (1 : 𝓞 K) =
        (u : 𝓞 K) * (Ideal.absNorm (J : Ideal (𝓞 K)) : 𝓞 K) +
          (v : 𝓞 K) * (D.conductorPart : 𝓞 K) := by
      have hcast := congrArg (Int.cast (R := 𝓞 K)) huv
      simpa [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one] using hcast.symm
    rw [h1]
    exact Submodule.add_mem_sup
      ((J : Ideal (𝓞 K)).mul_mem_left (u : 𝓞 K) (Ideal.absNorm_mem (J : Ideal (𝓞 K))))
      ((Ideal.span {(D.conductorPart : 𝓞 K)}).mul_mem_left (v : 𝓞 K)
        (Ideal.subset_span rfl))

/-- Extending an ideal of an order `O` coprime to the conductor to the maximal order `𝓞 K`
preserves its quotient cardinality, which equals the absolute norm of the extended ideal. -/
theorem absNorm_integralIdealsAwayConductorEquiv
    {K : Type*} [Field K] [NumberField K] (O : NumberFieldOrder K)
    (I : O.integralIdealsAwayConductor) :
    Ideal.absNorm (O.integralIdealsAwayConductorEquiv I : Ideal (𝓞 K)) =
      Nat.card (O.toRingOfIntegers ⧸ (I : Ideal O.toRingOfIntegers)) := by
  set J := O.integralIdealsAwayConductorEquiv I
  have hJ := (O.mem_integralIdealsPrimeTo_conductorModulus_iff).mp J.property
  have hcomap : (J : Ideal (𝓞 K)).comap O.toRingOfIntegers.toSubring.subtype =
      (I : Ideal O.toRingOfIntegers) := by
    have h := congrArg Subtype.val (O.integralIdealsAwayConductorEquiv.symm_apply_apply I)
    rwa [O.coe_integralIdealsAwayConductorEquiv_symm_apply] at h
  have e : O.toRingOfIntegers ⧸ (J : Ideal (𝓞 K)).comap O.toRingOfIntegers.toSubring.subtype ≃+*
      𝓞 K ⧸ (J : Ideal (𝓞 K)) :=
    TauCeti.quotientComapEquivOfCoprime (S := O.toRingOfIntegers.toSubring)
      O.conductor_le_toRingOfIntegers hJ.2
  rw [← hcomap, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  exact (Nat.card_congr e.toEquiv).symm

/-! ### Trivial Picard class of rational primes coprime to the conductor -/

/-- For a rational prime `p` not dividing the conductor `D.conductorPart`, the ideal `p 𝓞 K` is
prime to the conductor modulus of the quadratic order of discriminant `D`. -/
theorem span_natPrime_mem_integralIdealsPrimeTo_conductorModulus
    {D : ℤ} (hD : D % 4 = 0 ∨ D % 4 = 1) [Fact (¬ IsSquare D)]
    {p : ℕ} (hp : p.Prime) (hpc : ¬ p ∣ D.conductorPart) :
    Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))} ∈
      integralIdealsPrimeTo (numberFieldOrder D hD).conductorModulus := by
  set K := QuadraticAlgebra ℚ (D : ℚ) 0
  set O := numberFieldOrder D hD
  have hp0 : (p : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hJ0 : Ideal.span {(p : 𝓞 K)} ≠ ⊥ := by
    rw [ne_eq, Ideal.span_singleton_eq_bot]; exact hp0
  rw [O.mem_integralIdealsPrimeTo_conductorModulus_iff, conductor_numberFieldOrder D hD]
  refine ⟨hJ0, (Ideal.eq_top_iff_one _).mpr ?_⟩
  have hcop : Nat.Coprime p D.conductorPart := hp.coprime_iff_not_dvd.mpr hpc
  have hcopZ : IsCoprime (p : ℤ) (D.conductorPart : ℤ) :=
    Int.isCoprime_iff_gcd_eq_one.mpr
      (by simpa [Int.gcd_natCast_natCast] using hcop.gcd_eq_one)
  obtain ⟨u, v, huv⟩ := hcopZ
  have h1 : (1 : 𝓞 K) = (u : 𝓞 K) * (p : 𝓞 K) + (v : 𝓞 K) * (D.conductorPart : 𝓞 K) := by
    have hcast := congrArg (Int.cast (R := 𝓞 K)) huv
    simpa [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one] using hcast.symm
  rw [h1]
  exact Submodule.add_mem_sup
    ((Ideal.span {(p : 𝓞 K)}).mul_mem_left (u : 𝓞 K) (Ideal.subset_span rfl))
    ((Ideal.span {(D.conductorPart : 𝓞 K)}).mul_mem_left (v : 𝓞 K) (Ideal.subset_span rfl))

/-- For a rational prime `p` not dividing `D.conductorPart`, the ideal `p 𝓞 K` has trivial Picard
class in `Pic O`. -/
theorem picClass_span_natPrime
    {D : ℤ} (hD : D % 4 = 0 ∨ D % 4 = 1) [Fact (¬ IsSquare D)]
    {p : ℕ} (hp : p.Prime) (hpc : ¬ p ∣ D.conductorPart) :
    (numberFieldOrder D hD).picClass
      ⟨Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))},
        span_natPrime_mem_integralIdealsPrimeTo_conductorModulus hD hp hpc⟩ = 1 := by
  rw [(numberFieldOrder D hD).picClass_eq_one_iff]
  exact ⟨(p : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)), natCast_mem _ p, rfl⟩

/-! ### Prime splitting trichotomy in quadratic number fields -/

private theorem absNorm_span_nat_quadratic
    {D : ℤ} [Fact (¬ IsSquare D)] (m : ℕ) :
    Ideal.absNorm (Ideal.span {(m : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))}) = m ^ 2 := by
  set K := QuadraticAlgebra ℚ (D : ℚ) 0
  have hmap : Ideal.span {(m : 𝓞 K)} =
      (Ideal.span {(m : ℤ)}).map (algebraMap ℤ (𝓞 K)) := by
    rw [Ideal.map_span, Set.image_singleton]
    simp
  rw [hmap, Ideal.absNorm_algebraMap, Int.absNorm_span_singleton, Int.natAbs_natCast]
  have hr : Module.finrank ℤ (𝓞 K) = 2 := by
    rw [RingOfIntegers.rank, QuadraticAlgebra.finrank_eq_two]
  rw [hr]

private theorem multiplicity_prime_eq_one_of_ne
    {R : Type*} [CommRing R] [IsDedekindDomain R] {P Q : Ideal R}
    (hP : P.IsPrime) (hQ : Q.IsPrime) (hP0 : P ≠ ⊥) (hQ0 : Q ≠ ⊥) (hne : P ≠ Q) :
    multiplicity P (P * Q) = 1 := by
  have hPp : Prime P := Ideal.prime_of_isPrime hP0 hP
  have hndvd : ¬ P ∣ Q := fun hd ↦
    hne ((hQ.isMaximal hQ0).eq_of_le hP.ne_top (Ideal.le_of_dvd hd)).symm
  have hPQ0 : P * Q ≠ 0 := mul_ne_zero hP0 hQ0
  have hfin : FiniteMultiplicity P (P * Q) := FiniteMultiplicity.of_prime_left hPp hPQ0
  rw [hfin.multiplicity_eq_iff]
  refine ⟨by simp, fun h2 ↦ ?_⟩
  rw [sq] at h2
  exact hndvd ((mul_dvd_mul_iff_left hP0).mp h2)

private theorem pow_card_le_prod_of_le (p : ℕ) :
    ∀ t : Multiset ℕ, (∀ a ∈ t, p ≤ a) → p ^ t.card ≤ t.prod := by
  intro t
  induction t using Multiset.induction_on with
  | empty => intro _; simp
  | cons a t ih =>
    intro h
    simp only [Multiset.card_cons, pow_succ', Multiset.prod_cons]
    exact Nat.mul_le_mul (h a (Multiset.mem_cons_self a t))
      (ih fun b hb ↦ h b (Multiset.mem_cons_of_mem hb))

/-- **Quadratic prime splitting trichotomy**: in `K = QuadraticAlgebra ℚ (D : ℚ) 0` (with
`D ≡ 0, 1 (mod 4)` nonsquare), for every rational prime `p`, the ideal `P_p = p 𝓞 K` satisfies
exactly one of the following mutually exclusive conditions:
1. **Split**: `P_p = 𝔭₁ * 𝔭₂` with distinct prime ideals `𝔭₁ ≠ 𝔭₂` of norm `p`, and
   `p ∤ D.fundamentalDiscrPart`;
2. **Inert**: `P_p` is prime of norm `p ^ 2`, and `p ∤ D.fundamentalDiscrPart`;
3. **Ramified**: `P_p = 𝔭 ^ 2` with a prime ideal `𝔭` of norm `p`, and
   `p ∣ D.fundamentalDiscrPart`. -/
theorem quadratic_prime_splitting_cases
    {D : ℤ} (hD : D % 4 = 0 ∨ D % 4 = 1) [Fact (¬ IsSquare D)]
    {p : ℕ} (hp : p.Prime) :
    let K := QuadraticAlgebra ℚ (D : ℚ) 0
    let P_p : Ideal (𝓞 K) := Ideal.span {(p : 𝓞 K)}
    (∃ 𝔭₁ 𝔭₂ : Ideal (𝓞 K), 𝔭₁.IsPrime ∧ 𝔭₂.IsPrime ∧ 𝔭₁ ≠ 𝔭₂ ∧
        𝔭₁ * 𝔭₂ = P_p ∧ Ideal.absNorm 𝔭₁ = p ∧ Ideal.absNorm 𝔭₂ = p ∧
        ¬ (p : ℤ) ∣ D.fundamentalDiscrPart) ∨
      (P_p.IsPrime ∧ Ideal.absNorm P_p = p ^ 2 ∧ ¬ (p : ℤ) ∣ D.fundamentalDiscrPart) ∨
      (∃ 𝔭 : Ideal (𝓞 K), 𝔭.IsPrime ∧ 𝔭 ^ 2 = P_p ∧ Ideal.absNorm 𝔭 = p ∧
        (p : ℤ) ∣ D.fundamentalDiscrPart) := by
  intro K P_p
  have hP_norm : Ideal.absNorm P_p = p ^ 2 := absNorm_span_nat_quadratic p
  have hP0 : P_p ≠ ⊥ := by
    intro h
    have h0 := h ▸ hP_norm
    rw [Ideal.absNorm_bot] at h0
    exact hp.ne_zero (eq_zero_of_pow_eq_zero h0.symm)
  have hPmap : (Ideal.span {(p : ℤ)}).map (algebraMap ℤ (𝓞 K)) = P_p := by
    rw [Ideal.map_span, Set.image_singleton]; simp [P_p]
  have hPmap_ne : (Ideal.span {(p : ℤ)}).map (algebraMap ℤ (𝓞 K)) ≠ ⊥ := by
    rwa [hPmap]
  have hdiscr : (p : ℤ) ∣ D.fundamentalDiscrPart ↔
      ¬ Algebra.IsUnramifiedIn (𝓞 K) (Ideal.span {(p : ℤ)}) := by
    rw [← discr_quadraticAlgebra_eq_fundamentalDiscrPart D hD,
      ← NumberField.mem_ramifiedPrimes_iff_dvd_discr hp,
      NumberField.mem_ramifiedPrimes_iff]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hp, h⟩⟩
  have hunr_iff : Algebra.IsUnramifiedIn (𝓞 K) (Ideal.span {(p : ℤ)}) ↔
      ∀ (𝔓 : Ideal (𝓞 K)) [𝔓.IsPrime], 𝔓.LiesOver (Ideal.span {(p : ℤ)}) →
        Ideal.ramificationIdx 𝔓 ℤ = 1 :=
    Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one
  have hlies_iff : ∀ (𝔓 : Ideal (𝓞 K)) [𝔓.IsPrime],
      𝔓.LiesOver (Ideal.span {(p : ℤ)}) ↔ 𝔓 ∣ P_p := by
    intro 𝔓 h𝔓
    have hZprime : (Ideal.span {(p : ℤ)}).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp).irreducible
    constructor
    · intro hlo
      rw [Ideal.dvd_iff_le, ← hPmap, Ideal.map_le_iff_le_comap]
      exact le_of_eq hlo.over
    · intro hdvd
      refine ⟨?_⟩
      have hle : Ideal.span {(p : ℤ)} ≤ 𝔓.comap (algebraMap ℤ (𝓞 K)) := by
        rw [← Ideal.map_le_iff_le_comap, hPmap]
        exact Ideal.le_of_dvd hdvd
      have hne_top : 𝔓.comap (algebraMap ℤ (𝓞 K)) ≠ ⊤ := by
        intro htop
        have h1 : (1 : 𝓞 K) ∈ 𝔓 := by
          have : (1 : ℤ) ∈ 𝔓.comap (algebraMap ℤ (𝓞 K)) := htop ▸ Submodule.mem_top
          simpa using this
        exact h𝔓.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
      exact hZprime.eq_of_le hne_top hle
  set s := UniqueFactorizationMonoid.normalizedFactors P_p
  have hs_prod : s.prod = P_p := Ideal.prod_normalizedFactors_eq_self hP0
  have hs_prime : ∀ 𝔭 ∈ s, 𝔭.IsPrime ∧ 𝔭 ≠ ⊥ := by
    intro 𝔭 h𝔭
    have hp' := UniqueFactorizationMonoid.prime_of_normalized_factor 𝔭 h𝔭
    exact ⟨Ideal.isPrime_of_prime hp', hp'.ne_zero⟩
  have hs_norm : ∀ 𝔭 ∈ s, Ideal.absNorm 𝔭 = p ∨ Ideal.absNorm 𝔭 = p ^ 2 := by
    intro 𝔭 h𝔭
    obtain ⟨h𝔭p, -⟩ := hs_prime 𝔭 h𝔭
    have hdvd : Ideal.absNorm 𝔭 ∣ p ^ 2 := by
      rw [← hP_norm, ← hs_prod]
      exact map_dvd Ideal.absNorm (Multiset.dvd_prod h𝔭)
    have hne1 : Ideal.absNorm 𝔭 ≠ 1 := by
      rw [ne_eq, Ideal.absNorm_eq_one_iff]
      exact h𝔭p.ne_top
    rcases (Nat.dvd_prime_pow hp).mp hdvd with ⟨k, hk2, hkeq⟩
    interval_cases k
    · exact absurd hkeq hne1
    · left; simpa using hkeq
    · right; exact hkeq
  have hprod_norm : (s.map Ideal.absNorm).prod = p ^ 2 := by
    rw [← map_multiset_prod, hs_prod, hP_norm]
  have hs_card : s.card = 1 ∨ s.card = 2 := by
    have hge2 : ∀ a ∈ s.map Ideal.absNorm, p ≤ a := by
      intro a ha
      obtain ⟨𝔭, h𝔭, rfl⟩ := Multiset.mem_map.mp ha
      rcases hs_norm 𝔭 h𝔭 with h | h
      · omega
      · nlinarith [hp.two_le]
    have hpow_le : p ^ s.card ≤ p ^ 2 := by
      rw [← hprod_norm, ← Multiset.card_map Ideal.absNorm s]
      exact pow_card_le_prod_of_le p (s.map Ideal.absNorm) hge2
    have hle2 : s.card ≤ 2 := (Nat.pow_le_pow_iff_right hp.one_lt).mp hpow_le
    have hne0 : s.card ≠ 0 := by
      intro h0
      have hs0 : s = 0 := Multiset.card_eq_zero.mp h0
      rw [hs0, Multiset.map_zero, Multiset.prod_zero] at hprod_norm
      nlinarith [hp.two_le]
    omega
  rcases hs_card with h1 | h2
  · -- Inert case
    right; left
    obtain ⟨𝔭, hs1⟩ := Multiset.card_eq_one.mp h1
    rw [hs1, Multiset.prod_singleton] at hs_prod
    have hPprime : P_p.IsPrime :=
      (hs_prime P_p (hs1.symm ▸ hs_prod ▸ Multiset.mem_singleton_self 𝔭)).1
    refine ⟨hPprime, hP_norm, fun hdvd ↦ hdiscr.mp hdvd (hunr_iff.mpr ?_)⟩
    intro 𝔓 h𝔓 hlo
    have : 𝔓.LiesOver (Ideal.span {(p : ℤ)}) := hlo
    have h𝔓dvd : 𝔓 ∣ P_p := (hlies_iff 𝔓).mp hlo
    have h𝔓0 : 𝔓 ≠ ⊥ := fun h0 ↦ hP0 (by
      rw [h0, ← Ideal.zero_eq_bot, zero_dvd_iff, Ideal.zero_eq_bot] at h𝔓dvd; exact h𝔓dvd)
    have hEq : 𝔓 = P_p :=
      (hPprime.isMaximal hP0).eq_of_le h𝔓.ne_top (Ideal.le_of_dvd h𝔓dvd) |>.symm
    rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity (Ideal.span {(p : ℤ)}) 𝔓 hPmap_ne,
      hPmap, hEq]
    exact multiplicity_self
      (FiniteMultiplicity.of_prime_left (Ideal.prime_of_isPrime hP0 hPprime) hP0)
  · -- Split or Ramified case
    obtain ⟨𝔭₁, 𝔭₂, hs2⟩ := Multiset.card_eq_two.mp h2
    rw [hs2, Multiset.prod_pair] at hs_prod
    have h1mem : 𝔭₁ ∈ s := by rw [hs2]; simp
    have h2mem : 𝔭₂ ∈ s := by rw [hs2]; simp
    obtain ⟨h1p, h10⟩ := hs_prime 𝔭₁ h1mem
    obtain ⟨h2p, h20⟩ := hs_prime 𝔭₂ h2mem
    have h12norm : Ideal.absNorm 𝔭₁ * Ideal.absNorm 𝔭₂ = p ^ 2 := by
      rw [← map_mul, hs_prod, hP_norm]
    have hn1 : Ideal.absNorm 𝔭₁ = p := by
      rcases hs_norm 𝔭₁ h1mem with h | h
      · exact h
      · exfalso
        have h2eq1 : Ideal.absNorm 𝔭₂ = 1 := by
          have : p ^ 2 * Ideal.absNorm 𝔭₂ = p ^ 2 * 1 :=
            calc p ^ 2 * Ideal.absNorm 𝔭₂
                = Ideal.absNorm 𝔭₁ * Ideal.absNorm 𝔭₂ := by rw [h]
              _ = p ^ 2 * 1 := by rw [h12norm, mul_one]
          exact mul_left_cancel₀ (pow_ne_zero 2 hp.ne_zero) this
        exact h2p.ne_top (Ideal.absNorm_eq_one_iff.mp h2eq1)
    have hn2 : Ideal.absNorm 𝔭₂ = p := by
      have : p * Ideal.absNorm 𝔭₂ = p * p :=
        calc p * Ideal.absNorm 𝔭₂
            = Ideal.absNorm 𝔭₁ * Ideal.absNorm 𝔭₂ := by rw [hn1]
          _ = p * p := by rw [h12norm, sq]
      exact mul_left_cancel₀ hp.ne_zero this
    by_cases heq : 𝔭₁ = 𝔭₂
    · -- Ramified case
      right; right
      subst heq
      have hsq : 𝔭₁ ^ 2 = P_p := by rw [sq]; exact hs_prod
      refine ⟨𝔭₁, h1p, hsq, hn1, hdiscr.mpr fun hunr ↦ ?_⟩
      have hlo : 𝔭₁.LiesOver (Ideal.span {(p : ℤ)}) :=
        (hlies_iff 𝔭₁).mpr ⟨𝔭₁, hs_prod.symm⟩
      have : 𝔭₁.LiesOver (Ideal.span {(p : ℤ)}) := hlo
      have hram1 : Ideal.ramificationIdx 𝔭₁ ℤ = 1 := hunr_iff.mp hunr 𝔭₁ hlo
      rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity (Ideal.span {(p : ℤ)}) 𝔭₁
        hPmap_ne, hPmap, ← hsq] at hram1
      have hram2 : multiplicity 𝔭₁ (𝔭₁ ^ 2) = 2 := by
        rw [multiplicity_pow_self h10 (Ideal.prime_of_isPrime h10 h1p).not_isUnit]
      omega
    · -- Split case
      left
      refine ⟨𝔭₁, 𝔭₂, h1p, h2p, heq, hs_prod, hn1, hn2,
        fun hdvd ↦ hdiscr.mp hdvd (hunr_iff.mpr ?_)⟩
      intro 𝔓 h𝔓 hlo
      have : 𝔓.LiesOver (Ideal.span {(p : ℤ)}) := hlo
      have h𝔓dvd : 𝔓 ∣ 𝔭₁ * 𝔭₂ := hs_prod ▸ (hlies_iff 𝔓).mp hlo
      have h𝔓0 : 𝔓 ≠ ⊥ := fun h0 ↦ hP0 (by
        rw [hs_prod, h0, ← Ideal.zero_eq_bot, zero_dvd_iff, Ideal.zero_eq_bot] at h𝔓dvd
        exact h𝔓dvd)
      have h𝔓p : Prime 𝔓 := Ideal.prime_of_isPrime h𝔓0 h𝔓
      rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity (Ideal.span {(p : ℤ)}) 𝔓
        hPmap_ne, hPmap, ← hs_prod]
      rcases h𝔓p.dvd_or_dvd h𝔓dvd with h | h
      · have hEq : 𝔓 = 𝔭₁ :=
          (h1p.isMaximal h10).eq_of_le h𝔓.ne_top (Ideal.le_of_dvd h) |>.symm
        rw [hEq]
        exact multiplicity_prime_eq_one_of_ne h1p h2p h10 h20 heq
      · have hEq : 𝔓 = 𝔭₂ :=
          (h2p.isMaximal h20).eq_of_le h𝔓.ne_top (Ideal.le_of_dvd h) |>.symm
        rw [hEq, mul_comm]
        exact multiplicity_prime_eq_one_of_ne h2p h1p h20 h10 (Ne.symm heq)

end ModularForm

namespace TauCeti.BinaryQuadraticForm

open TauCeti TauCeti.GlobalNumberFields TauCeti.QuadraticOrder

/-! ### Representation-ideal bijection for positive-definite forms away from the conductor -/

private theorem algebraNorm_eq_quadraticAlgebraNorm
    {D : ℤ} [Fact (¬ IsSquare D)] (z : QuadraticAlgebra ℚ (D : ℚ) 0) :
    _root_.Algebra.norm ℚ z = QuadraticAlgebra.norm z := by
  let b := QuadraticAlgebra.basis (R := ℚ) (a := (D : ℚ)) (b := (0 : ℚ))
  rw [_root_.Algebra.norm_eq_matrix_det b]
  have hm : _root_.Algebra.leftMulMatrix b z = !![z.re, (D : ℚ) * z.im; z.im, z.re] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [_root_.Algebra.leftMulMatrix_eq_repr_mul, b, QuadraticAlgebra.basis,
        QuadraticAlgebra.linearEquivTuple, QuadraticAlgebra.equivProd]
  rw [hm, Matrix.det_fin_two, QuadraticAlgebra.norm_def]
  simp

private theorem algebraNorm_ringOfIntegers_eq_quadraticAlgebraNorm
    {D : ℤ} [Fact (¬ IsSquare D)] (x : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) :
    (_root_.Algebra.norm ℤ x : ℚ) = QuadraticAlgebra.norm (x : QuadraticAlgebra ℚ (D : ℚ) 0) := by
  rw [Algebra.coe_norm_int, algebraNorm_eq_quadraticAlgebraNorm]

private theorem quadraticAlgebraNorm_nonneg_of_neg
    {D : ℤ} (hD : D < 0) (z : QuadraticAlgebra ℚ (D : ℚ) 0) :
    0 ≤ QuadraticAlgebra.norm z := by
  rw [QuadraticAlgebra.norm_def]
  have hDq : (D : ℚ) < 0 := Int.cast_lt_zero.mpr hD
  nlinarith [sq_nonneg z.re, sq_nonneg z.im]

private theorem relIndex_eq_card_quotient_ideal
    {K : Type*} [Field K] [NumberField K] (O : NumberFieldOrder K)
    (I : Ideal O.toSubalgebra) :
    Nat.card (O.toSubalgebra ⧸ I) =
      (((I : FractionalIdeal O.toSubalgebra⁰ K) :
        Submodule O.toSubalgebra K).restrictScalars ℤ).toAddSubgroup.relIndex
        O.toSubalgebra.toSubmodule.toAddSubgroup := by
  set H : AddSubgroup K :=
    (((I : FractionalIdeal O.toSubalgebra⁰ K) :
      Submodule O.toSubalgebra K).restrictScalars ℤ).toAddSubgroup
  set L : AddSubgroup K := O.toSubalgebra.toSubmodule.toAddSubgroup
  rw [AddSubgroup.relIndex]
  have hsub : H.addSubgroupOf L = I.toAddSubgroup := by
    ext x
    simp only [AddSubgroup.mem_addSubgroupOf, H, L, Submodule.mem_toAddSubgroup,
      Submodule.restrictScalars_mem, FractionalIdeal.mem_coeToSubmodule,
      FractionalIdeal.mem_coeIdeal]
    constructor
    · rintro ⟨y, hy, hyx⟩
      have : y = x := Subtype.ext hyx
      exact this ▸ hy
    · intro hx
      exact ⟨x, hx, rfl⟩
  change Nat.card (O.toSubalgebra ⧸ I.toAddSubgroup) = (H.addSubgroupOf L).index
  rw [hsub, AddSubgroup.index_eq_card]
  rfl

private theorem natCard_quotient_map {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (I : Ideal R) :
    Nat.card (R ⧸ I) = Nat.card (S ⧸ I.map (e : R →+* S)) :=
  Nat.card_congr (Ideal.quotientEquiv I (I.map (e : R →+* S)) e rfl).toEquiv

private theorem assoc_of_span_eq_away_conductor
    {K : Type*} [Field K] [NumberField K] (O : NumberFieldOrder K)
    {J : integralIdealsPrimeTo O.conductorModulus}
    {α β : O.toRingOfIntegers}
    (hα : (J : Ideal (𝓞 K)) = Ideal.span {(α : 𝓞 K)})
    (hβ : (J : Ideal (𝓞 K)) = Ideal.span {(β : 𝓞 K)}) :
    ∃ u : O.toRingOfIntegersˣ, α * (u : O.toRingOfIntegers) = β := by
  have hJ := (O.mem_integralIdealsPrimeTo_conductorModulus_iff).mp J.property
  have : Finite (𝓞 K ⧸ O.conductor) :=
    Ideal.finiteQuotientOfFreeOfNeBot _ O.conductor_ne_bot
  have hα_cop : Ideal.span {α} ⊔
      O.conductor.comap (O.toRingOfIntegers.val : O.toRingOfIntegers →+* 𝓞 K) = ⊤ :=
    Ideal.span_singleton_sup_comap_eq_top isMulTorsion_of_finite
      (O.toRingOfIntegers.val : O.toRingOfIntegers →+* 𝓞 K) (hα ▸ hJ.2)
  have hβ_cop : Ideal.span {β} ⊔
      O.conductor.comap (O.toRingOfIntegers.val : O.toRingOfIntegers →+* 𝓞 K) = ⊤ :=
    Ideal.span_singleton_sup_comap_eq_top isMulTorsion_of_finite
      (O.toRingOfIntegers.val : O.toRingOfIntegers →+* 𝓞 K) (hβ ▸ hJ.2)
  have hmapα : (Ideal.span {α}).map O.toRingOfIntegers.toSubring.subtype = (J : Ideal (𝓞 K)) := by
    rw [Ideal.map_span, Set.image_singleton, hα]; rfl
  have hmapβ : (Ideal.span {β}).map O.toRingOfIntegers.toSubring.subtype = (J : Ideal (𝓞 K)) := by
    rw [Ideal.map_span, Set.image_singleton, hβ]; rfl
  have hspan_eq : Ideal.span {α} = Ideal.span {β} := by
    have h1 := TauCeti.comap_map_of_coprime_comap (S := O.toRingOfIntegers.toSubring)
      O.conductor_le_toRingOfIntegers hα_cop
    have h2 := TauCeti.comap_map_of_coprime_comap (S := O.toRingOfIntegers.toSubring)
      O.conductor_le_toRingOfIntegers hβ_cop
    rw [hmapα] at h1
    rw [hmapβ] at h2
    exact h1.symm.trans h2
  exact Ideal.span_singleton_eq_span_singleton.mp hspan_eq

private theorem reprCount_eq_orderUnitCount_mul_card_ideals_of_coprime_a
    {q : ℕ} [NeZero q] (hq4 : (-(q : ℤ)) % 4 = 0 ∨ (-(q : ℤ)) % 4 = 1)
    {f : BinaryQuadraticForm ℤ} (ha : 0 < f.a) (hfD : f.discrim = -(q : ℤ))
    (hprim : f.IsPrimitive) (hacop : f.a.natAbs.Coprime (-(q : ℤ)).conductorPart)
    {n : ℕ} (hn : 1 ≤ n) (hcop : n.Coprime (-(q : ℤ)).conductorPart) :
    let D : ℤ := -(q : ℤ)
    let K := QuadraticAlgebra ℚ (D : ℚ) 0
    let O := numberFieldOrder D hq4
    f.reprCount n =
      orderUnitCount D *
        #(@Finset.filter _ (fun J : (Ideal (𝓞 K))⁰ ↦
          ∃ hJ : (J : Ideal (𝓞 K)) ∈ integralIdealsPrimeTo O.conductorModulus,
            O.picClass ⟨(J : Ideal (𝓞 K)), hJ⟩ =
              (picClass D hq4 ⟨f, (mem_primitiveForms D f).mpr ⟨hfD, hprim⟩⟩)⁻¹)
          (Classical.decPred _) (Ideal.absNormFiber (𝓞 K) n)) := by
  intro D K O
  classical
  have hDneg : D < 0 := by have := NeZero.pos q; omega
  have hfD_neg : f.discrim < 0 := hfD ▸ hDneg
  have hfa_ne : f.a ≠ 0 := ha.ne'
  have hfa_nat : (f.a.natAbs : ℤ) = f.a := Int.natAbs_of_nonneg ha.le
  -- Construct the order ideal `I_f` inside `O.toRingOfIntegers` matching `f.fractionalIdeal D hfD`.
  set If_frac : FractionalIdeal O.toSubalgebra⁰ K := f.fractionalIdeal D hfD
  set If_sub : Ideal O.toSubalgebra :=
    (If_frac : Submodule O.toSubalgebra K).comap (Algebra.linearMap O.toSubalgebra K)
  set If : Ideal O.toRingOfIntegers := If_sub.comap O.toRingOfIntegersEquiv
  have hIf_map : If.map O.toRingOfIntegersEquiv = If_sub :=
    Ideal.map_comap_of_surjective _ O.toRingOfIntegersEquiv.surjective _
  have hIf_coe : ((If.map O.toRingOfIntegersEquiv : Ideal O.toSubalgebra) :
      FractionalIdeal O.toSubalgebra⁰ K) = If_frac := by
    rw [hIf_map]
    ext y
    constructor
    · intro hy
      obtain ⟨x, hx, rfl⟩ := (FractionalIdeal.mem_coeIdeal O.toSubalgebra⁰).mp hy
      exact hx
    · intro hy
      have hy1 : y ∈ (1 : FractionalIdeal O.toSubalgebra⁰ K) :=
        f.fractionalIdeal_le_one D hfD hy
      obtain ⟨x, rfl⟩ := (FractionalIdeal.mem_one_iff O.toSubalgebra⁰).mp hy1
      exact (FractionalIdeal.mem_coeIdeal O.toSubalgebra⁰).mpr ⟨x, hy, rfl⟩
  have hfa_mem_If : (f.a.natAbs : O.toRingOfIntegers) ∈ If := by
    change ((O.toRingOfIntegersEquiv (f.a.natAbs : O.toRingOfIntegers) : O.toSubalgebra) : K) ∈
      If_frac
    rw [O.coe_toRingOfIntegersEquiv]
    have hcast : (((f.a.natAbs : O.toRingOfIntegers) : 𝓞 K) : K) = (f.a : K) := by
      have h1 : ((f.a.natAbs : O.toRingOfIntegers) : 𝓞 K) = (f.a.natAbs : 𝓞 K) := by simp
      have h2 : ((f.a.natAbs : 𝓞 K) : K) = (f.a.natAbs : K) := map_natCast (algebraMap (𝓞 K) K) _
      rw [h1, h2, ← Int.cast_natCast (R := K), hfa_nat]
    rw [hcast]
    exact f.a_mem_fractionalIdeal D hfD
  have hIf_away : If ∈ O.integralIdealsAwayConductor := by
    rw [O.mem_integralIdealsAwayConductor_iff, conductor_numberFieldOrder D hq4]
    refine ⟨?_, (Ideal.eq_top_iff_one _).mpr ?_⟩
    · intro hbot
      have h0 : (f.a.natAbs : O.toRingOfIntegers) = 0 := by
        simpa [hbot] using hfa_mem_If
      exact (Int.natAbs_ne_zero.mpr hfa_ne) (Nat.cast_eq_zero.mp h0)
    · have hacop' : f.a.natAbs.Coprime D.conductorPart := hacop
      have hcopZ : IsCoprime (f.a.natAbs : ℤ) (D.conductorPart : ℤ) :=
        Int.isCoprime_iff_gcd_eq_one.mpr
          (by rw [Int.gcd_natCast_natCast]; exact hacop'.gcd_eq_one)
      obtain ⟨u, v, huv⟩ := hcopZ
      have h1 : (1 : O.toRingOfIntegers) =
          (u : O.toRingOfIntegers) * (f.a.natAbs : O.toRingOfIntegers) +
            (v : O.toRingOfIntegers) * (D.conductorPart : O.toRingOfIntegers) := by
        have hcast := congrArg (Int.cast (R := O.toRingOfIntegers)) huv
        simpa [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one] using hcast.symm
      rw [h1]
      refine Submodule.add_mem_sup (If.mul_mem_left _ hfa_mem_If) ?_
      refine Ideal.mul_mem_left _ _ ?_
      change ((D.conductorPart : O.toRingOfIntegers) : 𝓞 K) ∈
        Ideal.span {(D.conductorPart : 𝓞 K)}
      simp
  set If' : O.integralIdealsAwayConductor := ⟨If, hIf_away⟩
  set Jf : integralIdealsPrimeTo O.conductorModulus := O.integralIdealsAwayConductorEquiv If'
  have hJf_ne : (Jf : Ideal (𝓞 K)) ≠ ⊥ :=
    ((O.mem_integralIdealsPrimeTo_conductorModulus_iff).mp Jf.property).1
  have hJf_pic : O.picClass Jf =
      picClass D hq4 ⟨f, (mem_primitiveForms D f).mpr ⟨hfD, hprim⟩⟩ := by
    rw [O.picClass_integralIdealsAwayConductorEquiv, picClass_def]
    congr 1
    apply Units.ext
    rw [O.coe_integralIdealsAwayConductorToInvertible_apply, coe_invertibleFractionalIdeal]
    exact hIf_coe
  have hJf_norm : Ideal.absNorm (Jf : Ideal (𝓞 K)) = f.a.natAbs := by
    rw [ModularForm.absNorm_integralIdealsAwayConductorEquiv O If']
    have hcard : Nat.card (O.toRingOfIntegers ⧸ If) = Nat.card (O.toSubalgebra ⧸ If_sub) := by
      rw [← hIf_map]
      exact natCard_quotient_map O.toRingOfIntegersEquiv If
    rw [hcard, relIndex_eq_card_quotient_ideal O If_sub]
    have heq_frac : (If_sub : FractionalIdeal O.toSubalgebra⁰ K) = If_frac := by
      rw [← hIf_map]; exact hIf_coe
    rw [heq_frac]
    exact f.relIndex_fractionalIdeal D hfD
  -- Set up the target finset `S` of ideals in `Ideal.absNormFiber (𝓞 K) n` with the inverse Picard
  -- class.
  set S : Finset (Ideal (𝓞 K))⁰ := @Finset.filter _ (fun J : (Ideal (𝓞 K))⁰ ↦
    ∃ hJ : (J : Ideal (𝓞 K)) ∈ integralIdealsPrimeTo O.conductorModulus,
      O.picClass ⟨(J : Ideal (𝓞 K)), hJ⟩ =
        (picClass D hq4 ⟨f, (mem_primitiveForms D f).mpr ⟨hfD, hprim⟩⟩)⁻¹)
    (Classical.decPred _) (Ideal.absNormFiber (𝓞 K) n)
  -- Associate to each `(m, k) ∈ ℤ × ℤ` the element `α(m, k) ∈ If ⊆ O.toRingOfIntegers`.
  have hmem_If : ∀ v : ℤ × ℤ,
      v.1 • (f.a : K) + (-v.2) • f.idealGenerator D ∈ If_frac :=
    fun v ↦ (f.mem_fractionalIdeal_iff D hfD _).mpr ⟨v.1, -v.2, rfl⟩
  let toO : ℤ × ℤ → O.toRingOfIntegers := fun v ↦
    O.toRingOfIntegersEquiv.symm
      ⟨v.1 • (f.a : K) + (-v.2) • f.idealGenerator D,
        (FractionalIdeal.mem_one_iff O.toSubalgebra⁰).mp
          (f.fractionalIdeal_le_one D hfD (hmem_If v)) |>.choose_spec ▸
          ((FractionalIdeal.mem_one_iff O.toSubalgebra⁰).mp
            (f.fractionalIdeal_le_one D hfD (hmem_If v))).choose.property⟩
  have htoO_coe : ∀ v : ℤ × ℤ, ((toO v : 𝓞 K) : K) =
      v.1 • (f.a : K) + (-v.2) • f.idealGenerator D := by
    intro v
    simp only [toO, O.coe_toRingOfIntegersEquiv_symm]
  have htoO_mem_If : ∀ v : ℤ × ℤ, toO v ∈ If := by
    intro v
    change ((O.toRingOfIntegersEquiv (toO v) : O.toSubalgebra) : K) ∈ If_frac
    rw [O.coe_toRingOfIntegersEquiv, htoO_coe]
    exact hmem_If v
  have htoO_inj : Function.Injective toO := by
    intro v₁ v₂ h
    have hK : v₁.1 • (f.a : K) + (-v₁.2) • f.idealGenerator D =
        v₂.1 • (f.a : K) + (-v₂.2) • f.idealGenerator D := by
      rw [← htoO_coe v₁, ← htoO_coe v₂, h]
    have hlin := f.linearIndependent_idealGenerators D hfa_ne
    have h0 : (v₁.1 - v₂.1) • (f.a : K) + ((-v₁.2) - (-v₂.2)) • f.idealGenerator D = 0 := by
      rw [sub_smul, sub_smul]
      have hsub : v₁.1 • (f.a : K) + (-v₁.2) • f.idealGenerator D -
          (v₂.1 • (f.a : K) + (-v₂.2) • f.idealGenerator D) = 0 := sub_eq_zero.mpr hK
      abel_nf at hsub ⊢
      exact hsub
    have hsum : ∑ i : Fin 2, (![v₁.1 - v₂.1, (-v₁.2) - (-v₂.2)] i) •
        ![(f.a : K), f.idealGenerator D] i = 0 := by
      simpa [Fin.sum_univ_two] using h0
    have hzero := Fintype.linearIndependent_iff.mp hlin _ hsum
    have h1 : v₁.1 - v₂.1 = 0 := hzero 0
    have h2 : (-v₁.2) - (-v₂.2) = 0 := hzero 1
    exact Prod.ext (by omega) (by omega)
  have htoO_norm : ∀ v : ℤ × ℤ,
      _root_.Algebra.norm ℤ (toO v : 𝓞 K) = f.a * f.eval v.1 v.2 := by
    intro v
    have hq : (_root_.Algebra.norm ℤ (toO v : 𝓞 K) : ℚ) = ((f.a * f.eval v.1 v.2 : ℤ) : ℚ) := by
      rw [algebraNorm_ringOfIntegers_eq_quadraticAlgebraNorm, htoO_coe,
        f.norm_idealGenerators D hfD v.1 (-v.2), neg_neg, Int.cast_mul]
    exact_mod_cast hq
  have htoO_absNorm : ∀ v : ℤ × ℤ, v ∈ f.reprShell n →
      Ideal.absNorm (Ideal.span {(toO v : 𝓞 K)}) = f.a.natAbs * n := by
    intro v hv
    have heval : f.eval v.1 v.2 = (n : ℤ) := (mem_reprShell_iff_of_posDef ha hfD_neg).mp hv
    rw [Ideal.absNorm_span_singleton, htoO_norm v, heval, Int.natAbs_mul, Int.natAbs_natCast]
  have htoO_dvd : ∀ v : ℤ × ℤ, (Jf : Ideal (𝓞 K)) ∣ Ideal.span {(toO v : 𝓞 K)} := by
    intro v
    rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem,
      O.coe_integralIdealsAwayConductorEquiv_apply]
    exact Ideal.mem_map_of_mem _ (htoO_mem_If v)
  -- Define the fiber map `Φ : ℤ × ℤ → (Ideal (𝓞 K))⁰` sending `v ∈ reprShell n` to `(α(v))/J_f`.
  let Φ : ℤ × ℤ → (Ideal (𝓞 K))⁰ := fun v ↦
    if hv : v ∈ f.reprShell n then
      ⟨(htoO_dvd v).choose, mem_nonZeroDivisors_iff_ne_zero.mpr fun hbot ↦ by
        have hmul := (htoO_dvd v).choose_spec
        rw [hbot, mul_zero] at hmul
        have hN := htoO_absNorm v hv
        rw [hmul, Ideal.zero_eq_bot, Ideal.absNorm_bot] at hN
        have hpos : 0 < f.a.natAbs * n := Nat.mul_pos (Int.natAbs_pos.mpr hfa_ne) (by omega)
        omega⟩
    else 1
  have hΦ_spec : ∀ v ∈ f.reprShell n,
      (Jf : Ideal (𝓞 K)) * (Φ v : Ideal (𝓞 K)) = Ideal.span {(toO v : 𝓞 K)} := by
    intro v hv
    have hΦv : (Φ v : Ideal (𝓞 K)) = (htoO_dvd v).choose := by
      simp only [Φ]
      split_ifs
      rfl
    rw [hΦv]
    exact (htoO_dvd v).choose_spec.symm
  have hΦ_mem : ∀ v ∈ f.reprShell n, Φ v ∈ S := by
    intro v hv
    have hmul : (Jf : Ideal (𝓞 K)) * (Φ v : Ideal (𝓞 K)) = Ideal.span {(toO v : 𝓞 K)} :=
      hΦ_spec v hv
    have hNmul : f.a.natAbs * Ideal.absNorm (Φ v : Ideal (𝓞 K)) = f.a.natAbs * n := by
      have h1 := congrArg Ideal.absNorm hmul
      rw [map_mul, hJf_norm, htoO_absNorm v hv] at h1
      exact h1
    have hN : Ideal.absNorm (Φ v : Ideal (𝓞 K)) = n :=
      mul_left_cancel₀ (Int.natAbs_ne_zero.mpr hfa_ne) hNmul
    have hJprime : (Φ v : Ideal (𝓞 K)) ∈ integralIdealsPrimeTo O.conductorModulus :=
      (ModularForm.mem_integralIdealsPrimeTo_conductorModulus_iff_coprime hq4 (Φ v)).mpr
        (hN ▸ hcop)
    have hα_nz : Ideal.span {(toO v : 𝓞 K)} ≠ ⊥ := by
      intro hbot
      have h1 := htoO_absNorm v hv
      rw [hbot, Ideal.absNorm_bot] at h1
      have : 0 < f.a.natAbs * n := Nat.mul_pos (Int.natAbs_pos.mpr hfa_ne) (by omega)
      omega
    have hα_prime : Ideal.span {(toO v : 𝓞 K)} ∈ integralIdealsPrimeTo O.conductorModulus :=
      (ModularForm.mem_integralIdealsPrimeTo_conductorModulus_iff_coprime hq4
        ⟨Ideal.span {(toO v : 𝓞 K)}, mem_nonZeroDivisors_iff_ne_zero.mpr hα_nz⟩).mpr
        (by rw [htoO_absNorm v hv]; exact hacop.mul_left hcop)
    have hprod_eq : Jf * ⟨(Φ v : Ideal (𝓞 K)), hJprime⟩ =
        ⟨Ideal.span {(toO v : 𝓞 K)}, hα_prime⟩ := Subtype.ext hmul
    have hpic_mul := congrArg O.picClass hprod_eq
    rw [map_mul, hJf_pic] at hpic_mul
    have hpic_one : O.picClass ⟨Ideal.span {(toO v : 𝓞 K)}, hα_prime⟩ = 1 :=
      (O.picClass_eq_one_iff _).mpr ⟨(toO v : 𝓞 K), (toO v).property, rfl⟩
    rw [hpic_one] at hpic_mul
    refine (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
      ⟨Ideal.mem_absNormFiber.mpr hN, hJprime, ?_⟩
    exact eq_inv_of_mul_eq_one_right hpic_mul
  -- Count each fiber `{v ∈ f.reprShell n | Φ v = J}` for `J ∈ S` via a bijection with `Oˣ`.
  have hfiber_card : ∀ J ∈ S, #{v ∈ f.reprShell n | Φ v = J} = orderUnitCount D := by
    intro J hJS
    obtain ⟨hJfib, hJprime, hJpic⟩ := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hJS
    have hJN : Ideal.absNorm (J : Ideal (𝓞 K)) = n := Ideal.mem_absNormFiber.mp hJfib
    set J' : integralIdealsPrimeTo O.conductorModulus := ⟨(J : Ideal (𝓞 K)), hJprime⟩
    have hprod_pic : O.picClass (Jf * J') = 1 := by
      rw [map_mul, hJf_pic, hJpic, mul_inv_cancel]
    obtain ⟨α₀, hα₀O, hα₀span⟩ := (O.picClass_eq_one_iff (Jf * J')).mp hprod_pic
    have hα₀span' : (Jf : Ideal (𝓞 K)) * (J : Ideal (𝓞 K)) = Ideal.span {α₀} := by
      simpa only [Submonoid.coe_mul] using hα₀span
    set α₀' : O.toRingOfIntegers := ⟨α₀, hα₀O⟩
    have hα₀_ne : α₀' ≠ 0 := by
      intro h0
      have h0' : α₀ = 0 := congrArg Subtype.val h0
      have hbot : (Jf : Ideal (𝓞 K)) * (J : Ideal (𝓞 K)) = ⊥ := by
        simpa [h0'] using hα₀span'
      have hN := congrArg Ideal.absNorm hbot
      rw [map_mul, hJf_norm, hJN, Ideal.absNorm_bot] at hN
      have : 0 < f.a.natAbs * n := Nat.mul_pos (Int.natAbs_pos.mpr hfa_ne) (by omega)
      omega
    have hα₀_mem_If : α₀' ∈ If := by
      have hle : Ideal.span {α₀} ≤ (Jf : Ideal (𝓞 K)) := by
        rw [← hα₀span']; exact Ideal.mul_le_left
      have hmemJ : α₀ ∈ (Jf : Ideal (𝓞 K)) := hle (Ideal.subset_span rfl)
      have hcomap : (Jf : Ideal (𝓞 K)).comap (O.toRingOfIntegers.val : O.toRingOfIntegers →+* 𝓞 K) =
          If := by
        have h := congrArg Subtype.val (O.integralIdealsAwayConductorEquiv.symm_apply_apply If')
        rwa [O.coe_integralIdealsAwayConductorEquiv_symm_apply] at h
      rw [← hcomap]
      exact hmemJ
    -- Every `α ∈ If` comes from a unique `v ∈ ℤ × ℤ` via `toO`.
    have hsurj_If : ∀ α : O.toRingOfIntegers, α ∈ If → ∃ v : ℤ × ℤ, toO v = α := by
      intro α hα
      have hK : ((α : 𝓞 K) : K) ∈ If_frac := by
        have h1 : O.toRingOfIntegersEquiv α ∈ If_sub := by
          rw [← hIf_map]; exact Ideal.mem_map_of_mem _ hα
        have h2 : (O.toRingOfIntegersEquiv α : K) ∈ If_frac := h1
        rwa [O.coe_toRingOfIntegersEquiv] at h2
      obtain ⟨m, r, hmr⟩ := (f.mem_fractionalIdeal_iff D hfD _).mp hK
      refine ⟨(m, -r), ?_⟩
      apply Subtype.ext
      apply Subtype.ext
      change ((toO (m, -r) : 𝓞 K) : K) = ((α : 𝓞 K) : K)
      rw [htoO_coe, neg_neg, hmr]
    -- Show every unit multiple `α₀' * u` corresponds to a point in the fiber over `J`.
    have hunit_mem : ∀ u : O.toRingOfIntegersˣ,
        ∃ v : ℤ × ℤ, toO v = α₀' * (u : O.toRingOfIntegers) ∧
          v ∈ f.reprShell n ∧ Φ v = J := by
      intro u
      obtain ⟨v, hv⟩ := hsurj_If (α₀' * (u : O.toRingOfIntegers)) (If.mul_mem_right _ hα₀_mem_If)
      have hspan_v : Ideal.span {(toO v : 𝓞 K)} = (Jf : Ideal (𝓞 K)) * (J : Ideal (𝓞 K)) := by
        rw [hv, Subalgebra.coe_mul, hα₀span']
        have hu : IsUnit ((u : O.toRingOfIntegers) : 𝓞 K) :=
          (u.isUnit.map (O.toRingOfIntegers.val : O.toRingOfIntegers →+* 𝓞 K))
        exact Ideal.span_singleton_mul_right_unit hu α₀
      have hnorm_v : _root_.Algebra.norm ℤ (toO v : 𝓞 K) = f.a * (n : ℤ) := by
        have hnonneg : 0 ≤ _root_.Algebra.norm ℤ (toO v : 𝓞 K) := by
          have hq : (0 : ℚ) ≤ (_root_.Algebra.norm ℤ (toO v : 𝓞 K) : ℚ) := by
            rw [algebraNorm_ringOfIntegers_eq_quadraticAlgebraNorm]
            exact quadraticAlgebraNorm_nonneg_of_neg hDneg _
          exact_mod_cast hq
        have habs : (_root_.Algebra.norm ℤ (toO v : 𝓞 K)).natAbs = f.a.natAbs * n := by
          rw [← Ideal.absNorm_span_singleton, hspan_v, map_mul, hJf_norm, hJN]
        have h1 : _root_.Algebra.norm ℤ (toO v : 𝓞 K) =
            ((_root_.Algebra.norm ℤ (toO v : 𝓞 K)).natAbs : ℤ) :=
          (Int.natAbs_of_nonneg hnonneg).symm
        rw [h1, habs, Nat.cast_mul, hfa_nat]
      have hv_shell : v ∈ f.reprShell n := by
        rw [mem_reprShell_iff_of_posDef ha hfD_neg]
        have h1 := htoO_norm v
        rw [hnorm_v] at h1
        exact mul_left_cancel₀ hfa_ne h1.symm
      have hv_Φ : Φ v = J := by
        apply Subtype.ext
        have hmul : (Jf : Ideal (𝓞 K)) * (Φ v : Ideal (𝓞 K)) =
            (Jf : Ideal (𝓞 K)) * (J : Ideal (𝓞 K)) :=
          (hΦ_spec v hv_shell).trans hspan_v
        exact mul_left_cancel₀ hJf_ne hmul
      exact ⟨v, hv, hv_shell, hv_Φ⟩
    -- Build an explicit equivalence `O.toRingOfIntegersˣ ≃ {v ∈ f.reprShell n | Φ v = J}`.
    let ψ : O.toRingOfIntegersˣ → {v : ℤ × ℤ // v ∈ (f.reprShell n).filter fun v ↦ Φ v = J} :=
      fun u ↦ ⟨(hunit_mem u).choose,
        mem_filter.mpr ⟨(hunit_mem u).choose_spec.2.1, (hunit_mem u).choose_spec.2.2⟩⟩
    have hψ_bij : Function.Bijective ψ := by
      constructor
      · intro u₁ u₂ h
        have hv_eq : (hunit_mem u₁).choose = (hunit_mem u₂).choose := congrArg Subtype.val h
        have hmul_eq : α₀' * (u₁ : O.toRingOfIntegers) = α₀' * (u₂ : O.toRingOfIntegers) := by
          rw [← (hunit_mem u₁).choose_spec.1, ← (hunit_mem u₂).choose_spec.1, hv_eq]
        exact Units.ext (mul_left_cancel₀ hα₀_ne hmul_eq)
      · rintro ⟨v, hv⟩
        obtain ⟨hv_shell, hv_Φ⟩ := mem_filter.mp hv
        have hspan_v : ((Jf * J' : integralIdealsPrimeTo O.conductorModulus) : Ideal (𝓞 K)) =
            Ideal.span {(toO v : 𝓞 K)} := by
          rw [Submonoid.coe_mul]
          change (Jf : Ideal (𝓞 K)) * (J : Ideal (𝓞 K)) = Ideal.span {(toO v : 𝓞 K)}
          rw [← hv_Φ]; exact hΦ_spec v hv_shell
        obtain ⟨u, hu⟩ := assoc_of_span_eq_away_conductor O (J := Jf * J') (α := α₀') (β := toO v)
          hα₀span hspan_v
        refine ⟨u, Subtype.ext ?_⟩
        exact htoO_inj ((hunit_mem u).choose_spec.1.trans hu)
    have hcard_units : Nat.card O.toRingOfIntegersˣ = orderUnitCount D := by
      have e1 : O.toRingOfIntegersˣ ≃ (QuadraticOrder.toSubalgebra D hq4)ˣ :=
        (Units.mapEquiv O.toRingOfIntegersEquiv.toMulEquiv).toEquiv.trans
          (Equiv.cast (congrArg (fun S : Subalgebra ℤ K ↦ Sˣ)
            (QuadraticOrder.numberFieldOrder_toSubalgebra D hq4)))
      rw [Nat.card_congr e1]
      exact card_units_toSubalgebra_eq_orderUnitCount hq4 hDneg
    have hcard_eq : Nat.card O.toRingOfIntegersˣ =
        Nat.card {v : ℤ × ℤ // v ∈ (f.reprShell n).filter fun v ↦ Φ v = J} :=
      Nat.card_congr (Equiv.ofBijective ψ hψ_bij)
    rw [← hcard_units, hcard_eq, Nat.card_eq_fintype_card, Fintype.card_coe]
  -- Sum the constant fiber size over `J ∈ S`.
  rw [reprCount_def, Finset.card_eq_sum_card_fiberwise hΦ_mem]
  calc ∑ J ∈ S, #{v ∈ f.reprShell n | Φ v = J}
      = ∑ _J ∈ S, orderUnitCount D := Finset.sum_congr rfl hfiber_card
    _ = #S * orderUnitCount D := by simp
    _ = orderUnitCount D * #S := mul_comm _ _

/-- **Representation-ideal bijection away from the conductor**: for a primitive positive-definite
binary quadratic form `f` of discriminant `-q` and any `n ≥ 1` coprime to `(-q).conductorPart`,
the representation count `f.reprCount n` equals `orderUnitCount (-q)` times the number of nonzero
ideals of `𝓞 K` of absolute norm `n` that are prime to the conductor and lie in the inverse
Picard class of `f`. -/
theorem reprCount_eq_orderUnitCount_mul_card_ideals
    {q : ℕ} [NeZero q] (hq4 : (-(q : ℤ)) % 4 = 0 ∨ (-(q : ℤ)) % 4 = 1)
    {f : BinaryQuadraticForm ℤ} (ha : 0 < f.a) (hfD : f.discrim = -(q : ℤ))
    (hprim : f.IsPrimitive) {n : ℕ} (hn : 1 ≤ n)
    (hcop : n.Coprime (-(q : ℤ)).conductorPart) :
    let D : ℤ := -(q : ℤ)
    let K := QuadraticAlgebra ℚ (D : ℚ) 0
    let O := numberFieldOrder D hq4
    f.reprCount n =
      orderUnitCount D *
        #(@Finset.filter _ (fun J : (Ideal (𝓞 K))⁰ ↦
          ∃ hJ : (J : Ideal (𝓞 K)) ∈ integralIdealsPrimeTo O.conductorModulus,
            O.picClass ⟨(J : Ideal (𝓞 K)), hJ⟩ =
              (picClass D hq4 ⟨f, (mem_primitiveForms D f).mpr ⟨hfD, hprim⟩⟩)⁻¹)
          (Classical.decPred _) (Ideal.absNormFiber (𝓞 K) n)) := by
  classical
  have hD0 : (-(q : ℤ)) ≠ 0 := by have := NeZero.pos q; omega
  have hDneg : f.discrim < 0 := by have := NeZero.pos q; omega
  have hc0 : (-(q : ℤ)).conductorPart ≠ 0 :=
    Int.conductorPart_ne_zero (Int.isQuadraticDiscr_iff.mpr hq4) hD0
  obtain ⟨γ, hγcop⟩ := exists_smul_coprime_a_nat hprim hc0
  have ha' : 0 < (γ • f).a :=
    (mem_posDef.mp ((posDef q).smul_mem γ (mem_posDef.mpr ⟨hfD, ha⟩))).2
  have hfD' : (γ • f).discrim = -(q : ℤ) := by rw [discrim_smul, hfD]
  have hprim' : (γ • f).IsPrimitive :=
    ((mem_primitiveForms (-(q : ℤ)) (γ • f)).mp
      ((primitiveForms (-(q : ℤ))).smul_mem γ ((mem_primitiveForms _ f).mpr ⟨hfD, hprim⟩))).2
  have hrepr : (γ • f).reprCount n = f.reprCount n := reprCount_smul ha hDneg γ n
  have hpic : picClass (-(q : ℤ)) hq4 ⟨γ • f, (mem_primitiveForms _ _).mpr ⟨hfD', hprim'⟩⟩ =
      picClass (-(q : ℤ)) hq4 ⟨f, (mem_primitiveForms _ _).mpr ⟨hfD, hprim⟩⟩ :=
    picClass_smul (-(q : ℤ)) hq4 γ ⟨f, (mem_primitiveForms _ _).mpr ⟨hfD, hprim⟩⟩
  rw [← hrepr,
    reprCount_eq_orderUnitCount_mul_card_ideals_of_coprime_a hq4 ha' hfD' hprim' hγcop hn hcop]
  congr 2
  refine @Finset.filter_congr _ _ _ (Classical.decPred _) (Classical.decPred _) _ fun J _ ↦ ?_
  simp only [hpic]

end TauCeti.BinaryQuadraticForm
