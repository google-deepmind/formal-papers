/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RingTheory.Regular.RegularSequence
public import PaperLib.RingTheory.Artinian.PolynomialZeroDivisor
public import PaperLib.RingTheory.Ideal.ZZeroIdeal
public import TauCeti.Algebra.Module.Submodule.Essential

import Mathlib.Data.Nat.Prime.Int

/-!
# Essential Ideals, Reduced $z^\circ$-Ideal Completions, Property A, and Sequential Depth

This module develops three interconnected ideal-theoretic tools over associative rings and reduced
commutative rings, proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Essential ideals (`Ideal.IsEssential`)**: defines essentiality of left ideals `E : Ideal R`
   over an arbitrary ring `R`, bridges it directly to `TauCeti.IsEssential`, establishes lattice,
   ring-isomorphism, and nonzero-ideal properties, proves the reduced-ring annihilator
   characterization `E.IsEssential ↔ (⊥ : Ideal R).colon (E : Set R) = ⊥`, and records concrete
   witnesses on `ℤ`.
2. **Reduced $z^\circ$-ideal completions and Property A (`Ring.HasPropertyA`)**: establishes the
   four-way `List.TFAE` characterization of `Ideal.IsZZeroIdeal` via minimal-prime intersections
   and double annihilators, proves that every minimal prime over a $z^\circ$-ideal in a reduced
   commutative ring is again a $z^\circ$-ideal, defines Huckaba–Keller's Property A
   (`Ring.HasPropertyA`), proves ring-isomorphism invariance, shows that over a reduced ring with
   Property A every ideal consisting of zero divisors is contained in a proper $z^\circ$-ideal, and
   verifies `Int.hasPropertyA`.
3. **Sequential depth (`Module.seqDepth`) and reduced-ring regular elements**: defines the
   regular-sequence depth `Module.seqDepth R M` in `ℕ∞`, characterizes `Module.seqDepth R M = 0`
   and `Module.seqDepth R I = 0` for nonzero ideals `I`, proves the reduced-ring characterization
   `IsSMulRegular I a ↔ I ≤ minimalPrimeInter a`, specializes to `maximalIdealInter b` under
   `Ring.jacobson R = ⊥`, and constructs a sharp counterexample on
   `Localization.AtPrime (Ideal.span {(2 : ℤ)})` demonstrating that `Ring.jacobson R = ⊥` cannot
   be omitted.

## Main definitions

* `Ideal.IsEssential`: essential (large) left ideals of a ring `R`.
* `Ring.HasPropertyA`: Huckaba–Keller's Property A for commutative rings.
* `Module.seqDepth`: regular-sequence depth of an `R`-module in `ℕ∞`.

## Main results

* `Ideal.isEssential_iff_tauCeti`, `Ideal.isEssential_iff_colon_bot_eq_bot`,
  `RingEquiv.isEssential_map_iff`: bridge to `TauCeti.IsEssential`, reduced-ring annihilator
  criterion, and ring-isomorphism invariance.
* `Ideal.isZZeroIdeal_tfae`, `Ideal.IsZZeroIdeal.of_minimalPrime_over`,
  `Ideal.IsZZeroIdeal.of_mem_ideal_minimalPrimes`: four-way characterization of $z^\circ$-ideals
  and closure under taking minimal primes over a $z^\circ$-ideal.
* `Ring.HasPropertyA.exists_isZZeroIdeal_le_of_subset_zeroDivisors`,
  `RingEquiv.hasPropertyA_iff`: existence of a proper $z^\circ$-ideal over any ideal of zero
  divisors in a reduced ring with Property A, and ring-isomorphism invariance.
* `Module.seqDepth_eq_zero_iff`, `Ideal.seqDepth_eq_zero_iff`,
  `Ideal.isSMulRegular_iff_le_minimalPrimeInter`, `Ideal.isSMulRegular_maximalIdealInter_iff`,
  `Localization.exists_mem_minimalPrimeInter_not_isSMulRegular_two_int`: zero sequential depth,
  reduced-ring regularity characterizations, and sharpness of the trivial-Jacobson hypothesis.

## References

* M. Henriksen and M. Jerison, *The space of minimal prime ideals of a commutative ring*, Trans.
  Amer. Math. Soc. **115** (1965), 110–130, `doi:10.1090/s0002-9947-1965-0194880-9`.
* G. Mason, *z-Ideals and prime ideals*, J. Algebra **26** (1973), no. 2, 280–297,
  `doi:10.1016/0021-8693(73)90024-0`.
* J. A. Huckaba and J. M. Keller, *Annihilation of ideals in commutative rings*, Pacific J. Math.
  **83** (1979), no. 2, 375–379, `doi:10.2140/pjm.1979.83.375`.
* H. Matsumura, *Commutative Ring Theory*, Cambridge University Press, 1987,
  `ISBN 978-0-521-25916-3`, `doi:10.1017/cbo9781139171762`.
* Amrita Dey, Sagarmoy Bag, Dhananjoy Mandal, *Algebraic properties of the ring
  $C(X)_\mathcal{P}$*, arXiv:2402.01356 (2024) (source licensed under CC BY 4.0).

## Tags

essential ideal, z-zero ideal, reduced ring, Property A, regular sequence, depth
-/

public section

open scoped Pointwise

/-! ### 1. Essential Ideals and Reduced-Ring Annihilators -/

namespace Ideal

section Ring

variable {R : Type*} [Ring R]

/-- An ideal `E` of a ring `R` is *essential* (or *large*) if `E ⊓ K = ⊥` implies `K = ⊥`
for every ideal `K : Ideal R`. -/
@[expose]
def IsEssential (E : Ideal R) : Prop :=
  ∀ K : Ideal R, E ⊓ K = ⊥ → K = ⊥

/-- Explicit definitional unfolding of `Ideal.IsEssential`. -/
lemma isEssential_def (E : Ideal R) :
    E.IsEssential = (∀ K : Ideal R, E ⊓ K = ⊥ → K = ⊥) :=
  rfl

/-- Equivalence characterization of `Ideal.IsEssential`. -/
@[simp, grind =]
theorem isEssential_iff {E : Ideal R} :
    E.IsEssential ↔ ∀ K : Ideal R, E ⊓ K = ⊥ → K = ⊥ :=
  Iff.rfl

/-- An ideal `E : Ideal R` is essential as an ideal if and only if `(E : Submodule R R)` is an
essential submodule in the sense of `TauCeti.IsEssential`. -/
theorem isEssential_iff_tauCeti {E : Ideal R} :
    E.IsEssential ↔ TauCeti.IsEssential (E : Submodule R R) := by
  rw [isEssential_iff, TauCeti.isEssential_iff]

/-- The unit ideal `⊤` is essential in `R`. -/
theorem isEssential_top : (⊤ : Ideal R).IsEssential :=
  isEssential_iff_tauCeti.mpr TauCeti.isEssential_top

/-- Any ideal containing an essential ideal is essential. -/
theorem IsEssential.mono {E E' : Ideal R} (hE : E.IsEssential) (h : E ≤ E') :
    E'.IsEssential :=
  isEssential_iff_tauCeti.mpr ((isEssential_iff_tauCeti.mp hE).mono h)

/-- The intersection of two essential ideals is essential. -/
theorem IsEssential.inf {E E' : Ideal R} (hE : E.IsEssential) (hE' : E'.IsEssential) :
    (E ⊓ E').IsEssential :=
  isEssential_iff_tauCeti.mpr ((isEssential_iff_tauCeti.mp hE).inf (isEssential_iff_tauCeti.mp hE'))

/-- An intersection `E ⊓ E'` is essential if and only if both `E` and `E'` are essential. -/
theorem isEssential_inf_iff {E E' : Ideal R} :
    (E ⊓ E').IsEssential ↔ E.IsEssential ∧ E'.IsEssential := by
  simp only [isEssential_iff_tauCeti, TauCeti.isEssential_inf_iff]

/-- In a nontrivial ring, every essential ideal is nonzero. -/
theorem IsEssential.ne_bot [Nontrivial R] {E : Ideal R} (hE : E.IsEssential) : E ≠ ⊥ :=
  (isEssential_iff_tauCeti.mp hE).ne_bot

end Ring

section CommRingReduced

variable {R : Type*} [CommRing R] [IsReduced R]

/-- In a reduced commutative ring, an ideal `E` is essential if and only if its annihilator ideal
`(⊥ : Ideal R).colon (E : Set R)` vanishes. -/
theorem isEssential_iff_colon_bot_eq_bot {E : Ideal R} :
    E.IsEssential ↔ (⊥ : Ideal R).colon (E : Set R) = ⊥ := by
  refine ⟨fun hE ↦ hE _ ((Submodule.eq_bot_iff _).mpr fun x ⟨hxE, hxann⟩ ↦ ?_),
    fun hann K hEK ↦ ?_⟩
  · have hxx : x * x = 0 := by
      simpa [Submodule.mem_colon, smul_eq_mul, Submodule.mem_bot] using
        Submodule.mem_colon.mp hxann x hxE
    exact eq_zero_of_pow_eq_zero (n := 2) (by rw [sq]; exact hxx)
  · refine (Submodule.eq_bot_iff K).mpr fun k hk ↦ ?_
    rw [← Submodule.mem_bot R, ← hann, Submodule.mem_colon]
    intro x hx
    rw [Submodule.mem_bot, smul_eq_mul]
    exact (Submodule.eq_bot_iff _).mp hEK (k * x)
      ⟨Ideal.mul_mem_left E k hx, Ideal.mul_mem_right x K hk⟩

/-- Elementwise annihilator characterization of essential ideals in a reduced commutative ring:
`E` is essential if and only if `0` is the only element annihilating all of `E`. -/
theorem isEssential_iff_forall_mul_eq_zero {E : Ideal R} :
    E.IsEssential ↔ ∀ r : R, (∀ x ∈ E, r * x = 0) → r = 0 := by
  rw [isEssential_iff_colon_bot_eq_bot, Submodule.eq_bot_iff]
  simp only [Submodule.mem_colon, SetLike.mem_coe, smul_eq_mul, Submodule.mem_bot]

end CommRingReduced

end Ideal

private lemma isEssential_map_of_ringEquiv {A B : Type*} [Ring A] [Ring B] (φ : A ≃+* B)
    {E : Ideal A} (hE : E.IsEssential) : (E.map (φ : A →+* B)).IsEssential := by
  rw [Ideal.isEssential_iff]
  intro K hEK
  have hcomap : E ⊓ K.comap (φ : A →+* B) = ⊥ := by
    have hinf := congrArg (Ideal.comap (φ : A →+* B)) hEK
    have hEeq : (E.map (φ : A →+* B)).comap (φ : A →+* B) = E :=
      Ideal.ext fun x ↦ by simp [Ideal.map_comap_of_equiv φ]
    rwa [Ideal.comap_inf, Ideal.comap_bot_of_injective (φ : A →+* B) φ.injective, hEeq] at hinf
  have hK0 : K.comap (φ : A →+* B) = ⊥ := hE _ hcomap
  have hK' := congrArg (Ideal.map (φ : A →+* B)) hK0
  rwa [Ideal.map_comap_of_surjective (φ : A →+* B) φ.surjective, Ideal.map_bot] at hK'

/-- Ring isomorphisms preserve essential ideals. -/
theorem RingEquiv.isEssential_map_iff {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S)
    {E : Ideal R} : (E.map e.toRingHom).IsEssential ↔ E.IsEssential :=
  ⟨fun h ↦ by
    have h' : ((E.map (e : R →+* S)).map (e.symm : S →+* R)).IsEssential :=
      isEssential_map_of_ringEquiv e.symm (by simpa [RingEquiv.toRingHom_eq_coe] using h)
    rwa [Ideal.map_of_equiv e] at h',
    fun h ↦ by
      simpa [RingEquiv.toRingHom_eq_coe] using isEssential_map_of_ringEquiv e h⟩

section EssentialWitnesses

/-- In `ℤ`, the principal ideal `(2)` is essential. -/
theorem Int.isEssential_span_two : (Ideal.span {(2 : ℤ)}).IsEssential := by
  rw [Ideal.isEssential_iff_forall_mul_eq_zero]
  intro r hr
  have h2 : r * 2 = 0 := hr 2 (Ideal.subset_span (Set.mem_singleton 2))
  omega

/-- In `ℤ`, the zero ideal `⊥` is not essential. -/
theorem Int.not_isEssential_bot : ¬ (⊥ : Ideal ℤ).IsEssential :=
  fun h ↦ h.ne_bot rfl

end EssentialWitnesses

/-! ### 2. Reduced $z^\circ$-Ideal Completions and Property A -/

namespace Ideal

section CommRingReducedZZero

variable {R : Type*} [CommRing R] [IsReduced R]

/-- In a reduced commutative ring, two elements have the same minimal-prime intersection
`minimalPrimeInter` if and only if they have the same annihilator ideal `(⊥ : Ideal R).colon {·}`.
-/
theorem minimalPrimeInter_eq_iff_colon_bot_eq {a b : R} :
    minimalPrimeInter a = minimalPrimeInter b ↔
      (⊥ : Ideal R).colon {a} = (⊥ : Ideal R).colon {b} := by
  refine ⟨fun h ↦ le_antisymm ?_ ?_, fun h ↦ ?_⟩
  · exact mem_minimalPrimeInter_iff_colon_bot_le.mp (h ▸ mem_minimalPrimeInter_self b)
  · exact mem_minimalPrimeInter_iff_colon_bot_le.mp (h.symm ▸ mem_minimalPrimeInter_self a)
  · rw [minimalPrimeInter_eq_colon_bot_colon_bot a, minimalPrimeInter_eq_colon_bot_colon_bot b, h]

/-- Four-way characterization of $z^\circ$-ideals in a reduced commutative ring, via
minimal-prime intersections, annihilator equality, and double-annihilator containment. -/
theorem isZZeroIdeal_tfae (I : Ideal R) :
    [I.IsZZeroIdeal,
      ∀ ⦃a b : R⦄, b ∈ I → minimalPrimeInter a = minimalPrimeInter b → a ∈ I,
      ∀ ⦃a b : R⦄, b ∈ I → (⊥ : Ideal R).colon {a} = (⊥ : Ideal R).colon {b} → a ∈ I,
      ∀ a ∈ I, (⊥ : Ideal R).colon ((⊥ : Ideal R).colon {a} : Set R) ≤ I].TFAE := by
  tfae_have 1 ↔ 4 := by
    rw [isZZeroIdeal_iff_minimalPrimeInter_le]
    simp only [minimalPrimeInter_eq_colon_bot_colon_bot]
  tfae_have 1 → 2 := fun hI a b hb heq ↦
    isZZeroIdeal_iff_minimalPrimeInter_le.mp hI b hb (heq ▸ mem_minimalPrimeInter_self a)
  tfae_have 2 → 1 := fun h ↦ isZZeroIdeal_iff_minimalPrimeInter_le.mpr fun b hb a ha ↦ by
    refine h (I.mul_mem_left a hb) ?_
    ext c
    simp only [mem_minimalPrimeInter_iff]
    refine ⟨fun hc 𝔭 h𝔭 h𝔭ab ↦ ?_, fun hc 𝔭 h𝔭 h𝔭a ↦ hc h𝔭 (𝔭.mul_mem_right b h𝔭a)⟩
    exact hc h𝔭 ((h𝔭.isPrime.mem_or_mem h𝔭ab).elim id fun h𝔭b ↦
      mem_minimalPrimeInter_iff.mp ha h𝔭 h𝔭b)
  tfae_have 2 ↔ 3 := by
    simp only [minimalPrimeInter_eq_iff_colon_bot_eq]
  tfae_finish

/-- In a reduced commutative ring, every minimal prime ideal over a $z^\circ$-ideal is itself a
$z^\circ$-ideal. -/
theorem IsZZeroIdeal.of_minimalPrime_over {I P : Ideal R} (hI : I.IsZZeroIdeal)
    (hP : P.IsPrime) (hIP : I ≤ P)
    (hmin : ∀ Q : Ideal R, Q.IsPrime → I ≤ Q → Q ≤ P → Q = P) : P.IsZZeroIdeal := by
  rw [isZZeroIdeal_iff_annihilator_le]
  intro a b ha hann
  have h1 : (1 : R) ∉ P := P.ne_top_iff_one.mp hP.ne_top
  -- Step 1: Show `I` meets the multiplicative set `S = {s * a^n | s ∉ P, n ∈ ℕ}`.
  let S : Submonoid R :=
    { carrier := {x : R | ∃ s ∉ P, ∃ n : ℕ, x = s * a ^ n}
      one_mem' := ⟨1, h1, 0, by simp⟩
      mul_mem' := fun ⟨s₁, hs₁, n₁, hx₁⟩ ⟨s₂, hs₂, n₂, hx₂⟩ ↦
        ⟨s₁ * s₂, fun hmul ↦ (hP.mem_or_mem hmul).elim hs₁ hs₂, n₁ + n₂, by
          rw [hx₁, hx₂]; ring⟩ }
  have hnot_disj : ¬ Disjoint (I : Set R) S := by
    intro hdisj
    obtain ⟨Q, hQ_prime, hIQ, hQS⟩ := Ideal.exists_le_prime_disjoint I S hdisj
    have hQP : Q ≤ P := fun x hxQ ↦ by
      by_contra hxP
      exact Set.disjoint_left.mp hQS hxQ ⟨x, hxP, 0, by simp⟩
    have hQ_eq : Q = P := hmin Q hQ_prime hIQ hQP
    exact Set.disjoint_left.mp hQS (hQ_eq ▸ ha) ⟨1, h1, 1, by simp⟩
  rw [Set.not_disjoint_iff] at hnot_disj
  obtain ⟨x, hxI, s, hsP, n, rfl⟩ := hnot_disj
  -- Step 2: Use reducedness and the z°-property of `I` to conclude `s * b ∈ I ≤ P`, hence `b ∈ P`.
  cases n with
  | zero =>
    simp only [pow_zero, mul_one] at hxI
    exact False.elim (hsP (hIP hxI))
  | succ k =>
    have hsbI : s * b ∈ I := by
      refine isZZeroIdeal_iff_annihilator_le.mp hI hxI fun r hr ↦ ?_
      have hpow : (r * s * a) ^ (k + 1) = 0 := by
        calc (r * s * a) ^ (k + 1) = r ^ k * s ^ k * (r * (s * a ^ (k + 1))) := by ring
          _ = 0 := by rw [hr, mul_zero]
      have hrsa : (r * s) * a = 0 := eq_zero_of_pow_eq_zero hpow
      simpa [mul_assoc] using hann (r * s) hrsa
    exact (hP.mem_or_mem (hIP hsbI)).resolve_left hsP

/-- In a reduced commutative ring, every element of `I.minimalPrimes` over a $z^\circ$-ideal `I`
is a $z^\circ$-ideal. -/
theorem IsZZeroIdeal.of_mem_ideal_minimalPrimes {I P : Ideal R} (hI : I.IsZZeroIdeal)
    (hP : P ∈ I.minimalPrimes) : P.IsZZeroIdeal :=
  hI.of_minimalPrime_over hP.isPrime hP.le fun _ hQ hIQ hQP ↦ (hP.2 ⟨hQ, hIQ⟩ hQP).antisymm' hQP

end CommRingReducedZZero

end Ideal

namespace Ring

/-- A commutative ring `R` has *Property A* (in the sense of Huckaba and Keller) if every finitely
generated ideal `I` of `R` whose elements are all zero divisors (`↑I ⊆ Ring.zeroDivisors R`) has
a nonzero annihilator `(⊥ : Ideal R).colon (I : Set R) ≠ ⊥`. -/
class HasPropertyA (R : Type*) [CommRing R] : Prop where
  /-- Every finitely generated ideal contained in `Ring.zeroDivisors R` has nonzero annihilator. -/
  colon_ne_bot_of_fg :
    ∀ I : Ideal R, I.FG → (↑I ⊆ Ring.zeroDivisors R) → (⊥ : Ideal R).colon (I : Set R) ≠ ⊥

/-- Equivalence characterization of `Ring.HasPropertyA`. -/
@[grind =]
theorem hasPropertyA_iff {R : Type*} [CommRing R] :
    HasPropertyA R ↔
      ∀ I : Ideal R, I.FG → (↑I ⊆ Ring.zeroDivisors R) → (⊥ : Ideal R).colon (I : Set R) ≠ ⊥ :=
  ⟨fun h ↦ h.colon_ne_bot_of_fg, fun h ↦ ⟨h⟩⟩

/-- Definitional propositional equality characterization of `Ring.HasPropertyA`. -/
lemma hasPropertyA_def (R : Type*) [CommRing R] :
    HasPropertyA R =
      (∀ I : Ideal R, I.FG → (↑I ⊆ Ring.zeroDivisors R) → (⊥ : Ideal R).colon (I : Set R) ≠ ⊥) :=
  propext hasPropertyA_iff

/-- Every nontrivial commutative ring without nonzero zero divisors (in particular, every integral
domain) satisfies Property A. -/
theorem HasPropertyA.of_noZeroDivisors (R : Type*) [CommRing R] [NoZeroDivisors R] [Nontrivial R] :
    HasPropertyA R := by
  refine ⟨fun I _ hI ↦ ?_⟩
  have hIbot : I = ⊥ := (Submodule.eq_bot_iff I).mpr fun x hx ↦ by
    have hzx : x ∈ Ring.zeroDivisors R := hI hx
    rwa [Ring.zeroDivisors_eq_singleton_zero] at hzx
  subst hIbot
  rw [Submodule.bot_coe, Submodule.colon_singleton_zero]
  exact top_ne_bot

/-- In a reduced commutative ring satisfying Property A, every ideal consisting of zero
divisors is contained in a proper $z^\circ$-ideal. -/
theorem HasPropertyA.exists_isZZeroIdeal_le_of_subset_zeroDivisors {R : Type*} [CommRing R]
    [IsReduced R] [HasPropertyA R] {I : Ideal R}
    (hI : (I : Set R) ⊆ Ring.zeroDivisors R) :
    ∃ M : Ideal R, I ≤ M ∧ M ≠ ⊤ ∧ M.IsZZeroIdeal := by
  classical
  -- Step 1: Choose a maximal ideal `M ≥ I` consisting entirely of zero divisors via Zorn's lemma.
  let S : Set (Ideal R) := {J : Ideal R | I ≤ J ∧ (J : Set R) ⊆ Ring.zeroDivisors R}
  have hzorn : ∀ c ⊆ S, IsChain (· ≤ ·) c → ∀ J₀ ∈ c, ∃ ub ∈ S, ∀ J ∈ c, J ≤ ub := by
    intro c hc hc_chain J₀ hJ₀
    refine ⟨sSup c, ⟨le_sSup_of_le hJ₀ (hc hJ₀).1, fun x hx ↦ ?_⟩, fun J hJ ↦ le_sSup hJ⟩
    obtain ⟨J, hJc, hxJ⟩ :=
      (Submodule.mem_sSup_of_directed ⟨J₀, hJ₀⟩ hc_chain.directedOn).mp hx
    exact (hc hJc).2 hxJ
  obtain ⟨M, hIM, hMmax⟩ := zorn_le_nonempty₀ S hzorn I ⟨le_rfl, hI⟩
  have hMsub : (M : Set R) ⊆ Ring.zeroDivisors R := hMmax.prop.2
  have hM_ne_top : M ≠ ⊤ := fun htop ↦
    Ring.notMem_zeroDivisors_of_isUnit isUnit_one (hMsub (htop ▸ Submodule.mem_top))
  -- Step 2: Verify `M` is a z°-ideal by showing `M ⊔ span {b} ⊆ zeroDivisors R` when
  -- `Ann(a) ⊆ Ann(b)` for some `a ∈ M`.
  refine ⟨M, hIM, hM_ne_top, Ideal.isZZeroIdeal_iff_annihilator_le.mpr fun a b haM hann ↦ ?_⟩
  let M' : Ideal R := M ⊔ Ideal.span {b}
  have hM'_sub : (M' : Set R) ⊆ Ring.zeroDivisors R := by
    intro x hx
    obtain ⟨m, hmM, y, hyb, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton.mp hyb
    let J₀ : Ideal R := Ideal.span ({a, m} : Set R)
    have hJ₀_fg : J₀.FG := ⟨{a, m}, by simp [J₀]⟩
    have hJ₀_sub : (J₀ : Set R) ⊆ Ring.zeroDivisors R := by
      refine Set.Subset.trans (Ideal.span_le.mpr ?_) hMsub
      rintro z (rfl | rfl) <;> assumption
    have hcolon_ne : (⊥ : Ideal R).colon (J₀ : Set R) ≠ ⊥ :=
      HasPropertyA.colon_ne_bot_of_fg J₀ hJ₀_fg hJ₀_sub
    obtain ⟨r, hr_mem, hr0⟩ := (Submodule.ne_bot_iff _).mp hcolon_ne
    rw [Submodule.mem_colon] at hr_mem
    have hra : r * a = 0 := by
      simpa [smul_eq_mul, Submodule.mem_bot] using
        hr_mem a (Ideal.subset_span (Set.mem_insert a {m}))
    have hrm : r * m = 0 := by
      simpa [smul_eq_mul, Submodule.mem_bot] using
        hr_mem m (Ideal.subset_span (Set.mem_insert_of_mem a (Set.mem_singleton m)))
    have hrb : r * b = 0 := hann r hra
    refine Ring.mem_zeroDivisors_iff.mpr ⟨r, hr0, ?_⟩
    calc (m + b * t) * r = r * m + t * (r * b) := by ring
      _ = 0 := by rw [hrm, hrb, mul_zero, add_zero]
  have hM_eq : M = M' := hMmax.eq_of_le ⟨hIM.trans le_sup_left, hM'_sub⟩ le_sup_left
  exact hM_eq ▸ Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton b))

end Ring

private lemma hasPropertyA_of_ringEquiv {A B : Type*} [CommRing A] [CommRing B] (φ : A ≃+* B)
    (hA : Ring.HasPropertyA A) : Ring.HasPropertyA B := by
  rw [Ring.hasPropertyA_iff]
  intro J hJ_fg hJ_zd
  let I : Ideal A := J.map (φ.symm : B →+* A)
  have hI_fg : I.FG := hJ_fg.map (φ.symm : B →+* A)
  have hI_zd : (I : Set A) ⊆ Ring.zeroDivisors A := by
    intro a ha
    dsimp only [I] at ha
    rw [SetLike.mem_coe, Ideal.mem_map_iff_of_surjective (φ.symm : B →+* A) φ.symm.surjective] at ha
    obtain ⟨b, hbJ, rfl⟩ := ha
    exact (MulEquiv.mem_zeroDivisors_iff (φ.symm : B ≃* A)).mpr (hJ_zd hbJ)
  obtain ⟨r, hr_mem, hr0⟩ := (Submodule.ne_bot_iff _).mp (hA.colon_ne_bot_of_fg I hI_fg hI_zd)
  rw [Submodule.mem_colon] at hr_mem
  refine (Submodule.ne_bot_iff _).mpr ⟨φ r, ?_, fun h0 ↦ hr0 (φ.injective (by simpa using h0))⟩
  rw [Submodule.mem_colon]
  intro b hbJ
  rw [Submodule.mem_bot, smul_eq_mul]
  have hrb := hr_mem (φ.symm b)
    ((Ideal.mem_map_iff_of_surjective (φ.symm : B →+* A) φ.symm.surjective).mpr ⟨b, hbJ, rfl⟩)
  rw [Submodule.mem_bot, smul_eq_mul] at hrb
  calc φ r * b = φ r * φ (φ.symm b) := by rw [φ.apply_symm_apply]
    _ = φ (r * φ.symm b) := (map_mul φ r _).symm
    _ = 0 := by rw [hrb, map_zero]

/-- Ring isomorphisms preserve `Ring.HasPropertyA`. -/
theorem RingEquiv.hasPropertyA_iff {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) :
    Ring.HasPropertyA R ↔ Ring.HasPropertyA S :=
  ⟨hasPropertyA_of_ringEquiv e, hasPropertyA_of_ringEquiv e.symm⟩

/-- The ring of integers `ℤ` satisfies Property A. -/
theorem Int.hasPropertyA : Ring.HasPropertyA ℤ :=
  Ring.HasPropertyA.of_noZeroDivisors ℤ

/-! ### 3. Sequential Depth and Reduced-Ring Regular Elements -/

namespace Module

section CommRing

variable (R : Type*) [CommRing R] (M : Type*) [AddCommGroup M] [Module R M]

/-- The *regular-sequence depth* (`Module.seqDepth R M`) of an `R`-module `M`, defined in `ℕ∞` as
the supremum of lengths of `M`-regular sequences in `R`. -/
@[expose]
noncomputable def seqDepth : ℕ∞ :=
  sSup {(rs.length : ℕ∞) | (rs : List R) (_ : RingTheory.Sequence.IsRegular M rs)}

/-- Explicit supremum unfolding of `Module.seqDepth`. -/
lemma seqDepth_def :
    seqDepth R M =
      sSup {(rs.length : ℕ∞) | (rs : List R) (_ : RingTheory.Sequence.IsRegular M rs)} :=
  rfl

variable {R M}

/-- Every `M`-regular sequence `rs` bounds `Module.seqDepth R M` below by `rs.length`. -/
theorem le_seqDepth_of_isRegular {rs : List R} (hrs : RingTheory.Sequence.IsRegular M rs) :
    (rs.length : ℕ∞) ≤ seqDepth R M :=
  le_sSup ⟨rs, hrs, rfl⟩

/-- Upper-bound characterization of `Module.seqDepth R M`. -/
theorem seqDepth_le_iff {n : ℕ∞} :
    seqDepth R M ≤ n ↔
      ∀ rs : List R, RingTheory.Sequence.IsRegular M rs → (rs.length : ℕ∞) ≤ n := by
  rw [seqDepth_def, sSup_le_iff]
  exact ⟨fun h rs hrs ↦ h _ ⟨rs, hrs, rfl⟩, fun h _ ⟨rs, hrs, hlen⟩ ↦ hlen ▸ h rs hrs⟩

/-- A subsingleton module has sequential depth `0` (as no regular sequence exists). -/
@[simp]
theorem seqDepth_of_subsingleton [Subsingleton M] : seqDepth R M = 0 := by
  rw [← nonpos_iff_eq_zero, seqDepth_le_iff]
  intro rs hrs
  exact False.elim (not_nontrivial_iff_subsingleton.mpr ‹_› hrs.nontrivial)

/-- A nontrivial module `M` has sequential depth `0` if and only if every `M`-regular element
`a : R` acts surjectively (`a • (⊤ : Submodule R M) = ⊤`). -/
theorem seqDepth_eq_zero_iff [Nontrivial M] :
    seqDepth R M = 0 ↔ ∀ a : R, IsSMulRegular M a → a • (⊤ : Submodule R M) = ⊤ := by
  refine ⟨fun h a ha ↦ by_contra fun hne ↦ ?_, fun h ↦ le_antisymm ?_ ?_⟩
  · have hq : Nontrivial (QuotSMulTop a M) := Submodule.Quotient.nontrivial_iff.mpr hne
    have hreg : RingTheory.Sequence.IsRegular M [a] :=
      RingTheory.Sequence.IsRegular.cons ha (RingTheory.Sequence.IsRegular.nil R _)
    have hle : (1 : ℕ∞) ≤ seqDepth R M := by
      simpa using le_seqDepth_of_isRegular hreg
    rw [h] at hle
    exact not_le_of_gt (by simp : (0 : ℕ∞) < 1) hle
  · rw [seqDepth_le_iff]
    intro rs hrs
    cases rs with
    | nil => simp
    | cons a rs' =>
      rw [RingTheory.Sequence.isRegular_cons_iff] at hrs
      have htop : a • (⊤ : Submodule R M) = ⊤ := h a hrs.1
      have hsub : Subsingleton (QuotSMulTop a M) :=
        Submodule.Quotient.subsingleton_iff.mpr htop
      exact False.elim (not_nontrivial_iff_subsingleton.mpr hsub hrs.2.nontrivial)
  · exact le_seqDepth_of_isRegular (RingTheory.Sequence.IsRegular.nil R M)

end CommRing

end Module

/-- `R`-linear equivalences preserve `Module.seqDepth`. -/
theorem LinearEquiv.seqDepth_eq {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) :
    Module.seqDepth R M = Module.seqDepth R N := by
  simp only [Module.seqDepth_def]
  congr 1
  ext n
  simp only [Set.mem_ofPred_eq, exists_prop]
  exact exists_congr fun rs ↦ and_congr_left' (e.isRegular_congr rs)

namespace Ideal

section CommRing

variable {R : Type*} [CommRing R]

private lemma mem_span_singleton_mul_iff {I : Ideal R} {a x : R} :
    x ∈ Ideal.span {a} * I ↔ ∃ y ∈ I, a * y = x := by
  rw [← Ideal.smul_eq_mul, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists]
  rfl

/-- A nonzero ideal `I` of a commutative ring `R` has sequential depth `0` if and only if every
`I`-regular element `a : R` satisfies `Ideal.span {a} * I = I`. -/
theorem seqDepth_eq_zero_iff {I : Ideal R} (hI : I ≠ ⊥) :
    Module.seqDepth R I = 0 ↔ ∀ a : R, IsSMulRegular I a → Ideal.span {a} * I = I := by
  have : Nontrivial I := Submodule.nontrivial_iff_ne_bot.mpr hI
  rw [Module.seqDepth_eq_zero_iff]
  refine forall_congr' fun a ↦ imp_congr_right fun _ ↦ ?_
  constructor
  · intro htop
    refine le_antisymm Ideal.mul_le_right fun x hx ↦ ?_
    have hx_mem : (⟨x, hx⟩ : I) ∈ a • (⊤ : Submodule R I) := htop.symm ▸ Submodule.mem_top
    rw [Submodule.mem_smul_pointwise_iff_exists] at hx_mem
    obtain ⟨⟨y, hy⟩, _, hyx⟩ := hx_mem
    exact mem_span_singleton_mul_iff.mpr ⟨y, hy, congrArg Subtype.val hyx⟩
  · intro hmul
    rw [eq_top_iff]
    rintro ⟨x, hx⟩ _
    obtain ⟨y, hy, hyx⟩ := mem_span_singleton_mul_iff.mp (hmul.symm ▸ hx)
    exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
      ⟨⟨y, hy⟩, Submodule.mem_top, Subtype.ext hyx⟩

/-- Elementwise characterization of `Module.seqDepth R I = 0` for a nonzero ideal `I`: every
`I`-regular element `a : R` acts surjectively on `I` (`∀ x ∈ I, ∃ y ∈ I, a * y = x`). -/
theorem seqDepth_eq_zero_iff_forall_exists_mul {I : Ideal R} (hI : I ≠ ⊥) :
    Module.seqDepth R I = 0 ↔ ∀ a : R, IsSMulRegular I a → ∀ x ∈ I, ∃ y ∈ I, a * y = x := by
  rw [seqDepth_eq_zero_iff hI]
  refine forall_congr' fun a ↦ imp_congr_right fun _ ↦ ?_
  constructor
  · intro hmul x hx
    exact mem_span_singleton_mul_iff.mp (hmul.symm ▸ hx)
  · intro hsurj
    refine le_antisymm Ideal.mul_le_right fun x hx ↦ mem_span_singleton_mul_iff.mpr (hsurj x hx)

end CommRing

section CommRingReduced

variable {R : Type*} [CommRing R] [IsReduced R]

/-- In a reduced commutative ring, an element `a : R` is regular on an ideal `I` if and only if
`I ≤ minimalPrimeInter a`. -/
theorem isSMulRegular_iff_le_minimalPrimeInter {I : Ideal R} {a : R} :
    IsSMulRegular I a ↔ I ≤ minimalPrimeInter a := by
  rw [isSMulRegular_submodule_iff_right_eq_zero_of_smul]
  refine ⟨fun h x hx ↦ mem_minimalPrimeInter_iff_annihilator_le.mpr fun r hra ↦ ?_,
    fun h x hx hax ↦ ?_⟩
  · refine h (r * x) (I.mul_mem_left r hx) ?_
    change a * (r * x) = 0
    calc a * (r * x) = (r * a) * x := by ring
      _ = 0 := by rw [hra, zero_mul]
  · have hxx : x * x = 0 :=
      (mem_minimalPrimeInter_iff_annihilator_le.mp (h hx)) x (by
        change a * x = 0 at hax
        rwa [mul_comm])
    exact eq_zero_of_pow_eq_zero (n := 2) (by rw [sq]; exact hxx)

/-- In a reduced commutative ring with trivial Jacobson radical (`Ring.jacobson R = ⊥`), `a : R`
is regular on `maximalIdealInter b` if and only if `b ∈ minimalPrimeInter a`. -/
theorem isSMulRegular_maximalIdealInter_iff (hjac : Ring.jacobson R = ⊥) {a b : R} :
    IsSMulRegular (maximalIdealInter b) a ↔ b ∈ minimalPrimeInter a := by
  refine ⟨fun h ↦ (isSMulRegular_iff_le_minimalPrimeInter.mp h) (mem_maximalIdealInter_self b),
    fun hb ↦ (isSMulRegular_submodule_iff_right_eq_zero_of_smul _ _).mpr fun x hx hax ↦ ?_⟩
  have hxb : x * b = 0 := mem_minimalPrimeInter_iff_annihilator_le.mp hb x (by
    change a * x = 0 at hax
    rwa [mul_comm])
  have hx_jac : x ∈ Ring.jacobson R := by
    rw [Ring.jacobson_eq_sInf_isMaximal, Submodule.mem_sInf]
    intro 𝔪 h𝔪
    by_cases hb𝔪 : b ∈ 𝔪
    · exact mem_maximalIdealInter_iff.mp hx h𝔪 hb𝔪
    · exact (h𝔪.isPrime.mem_or_mem (by rw [hxb]; exact 𝔪.zero_mem)).resolve_right hb𝔪
  rwa [hjac, Submodule.mem_bot] at hx_jac

end CommRingReduced

end Ideal

section LocalizationCounterexample

local instance instIsPrimeSpanTwo : (Ideal.span {(2 : ℤ)}).IsPrime :=
  Ideal.isPrime_span_singleton_of_prime Int.prime_two

private lemma algebraMap_two_mem_maximalIdeal_atPrime_two :
    algebraMap ℤ (Localization.AtPrime (Ideal.span {(2 : ℤ)})) 2 ∈
      IsLocalRing.maximalIdeal (Localization.AtPrime (Ideal.span {(2 : ℤ)})) :=
  (IsLocalization.AtPrime.to_map_mem_maximal_iff _ (Ideal.span {(2 : ℤ)}) 2).mpr
    (Ideal.subset_span (Set.mem_singleton 2))

private lemma algebraMap_two_ne_zero_atPrime_two :
    algebraMap ℤ (Localization.AtPrime (Ideal.span {(2 : ℤ)})) 2 ≠ 0 := by
  intro h0
  have h2 : (2 : ℤ) = 0 :=
    FaithfulSMul.algebraMap_injective ℤ (Localization.AtPrime (Ideal.span {(2 : ℤ)}))
      (by simpa using h0)
  omega

namespace Localization

/-- In `Localization.AtPrime (Ideal.span {(2 : ℤ)})`, the Jacobson radical is nonzero (it equals
the unique maximal ideal `(2)`). -/
theorem jacobson_ne_bot_two_int :
    Ring.jacobson (Localization.AtPrime (Ideal.span {(2 : ℤ)})) ≠ ⊥ := by
  intro hbot
  have hx_jac : algebraMap ℤ (Localization.AtPrime (Ideal.span {(2 : ℤ)})) 2 ∈
      Ring.jacobson (Localization.AtPrime (Ideal.span {(2 : ℤ)})) := by
    rw [Ring.jacobson_eq_sInf_isMaximal, Submodule.mem_sInf]
    intro 𝔪 h𝔪
    rw [IsLocalRing.eq_maximalIdeal h𝔪]
    exact algebraMap_two_mem_maximalIdeal_atPrime_two
  rw [hbot, Submodule.mem_bot] at hx_jac
  exact algebraMap_two_ne_zero_atPrime_two hx_jac

/-- Sharp counterexample showing that `Ring.jacobson R = ⊥` cannot be omitted in
`Ideal.isSMulRegular_maximalIdealInter_iff`: in the reduced local domain
`Localization.AtPrime (Ideal.span {(2 : ℤ)})`, `(0 : R)` is not regular on
`Ideal.maximalIdealInter (0 : R)` even though `0 ∈ Ideal.minimalPrimeInter 0`. -/
theorem not_isSMulRegular_maximalIdealInter_two_int :
    ¬ IsSMulRegular (Ideal.maximalIdealInter (0 : Localization.AtPrime (Ideal.span {(2 : ℤ)})))
      (0 : Localization.AtPrime (Ideal.span {(2 : ℤ)})) := by
  intro hreg
  have hx_mem : algebraMap ℤ (Localization.AtPrime (Ideal.span {(2 : ℤ)})) 2 ∈
      Ideal.maximalIdealInter (0 : Localization.AtPrime (Ideal.span {(2 : ℤ)})) := by
    rw [Ideal.mem_maximalIdealInter_iff]
    intro 𝔪 h𝔪 _
    rw [IsLocalRing.eq_maximalIdeal h𝔪]
    exact algebraMap_two_mem_maximalIdeal_atPrime_two
  exact algebraMap_two_ne_zero_atPrime_two
    ((isSMulRegular_submodule_iff_right_eq_zero_of_smul _ _).mp hreg _ hx_mem (zero_smul _ _))

/-- Full existential form of the `Localization.AtPrime (Ideal.span {(2 : ℤ)})` counterexample:
there exist `a, b` with `b ∈ Ideal.minimalPrimeInter a` yet
`¬ IsSMulRegular (Ideal.maximalIdealInter b) a`. -/
theorem exists_mem_minimalPrimeInter_not_isSMulRegular_two_int :
    ∃ a b : Localization.AtPrime (Ideal.span {(2 : ℤ)}),
      b ∈ Ideal.minimalPrimeInter a ∧ ¬ IsSMulRegular (Ideal.maximalIdealInter b) a :=
  ⟨0, 0, Ideal.mem_minimalPrimeInter_self 0, not_isSMulRegular_maximalIdealInter_two_int⟩

end Localization

end LocalizationCounterexample
